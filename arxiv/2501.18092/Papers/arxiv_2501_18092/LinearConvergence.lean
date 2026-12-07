module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qingyu Song, Wei Lin, and Hong Xu, "Learning Provably Improves the Convergence of Gradient
Descent", arXiv:2501.18092 (v6), https://arxiv.org/abs/2501.18092v6. Original paper copyright (c)
2025 Qingyu Song, Wei Lin, and Hong Xu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2501_18092.Convergence
public import Papers.arxiv_2501_18092.GradientsAndAlignment

/-!
# Repaired Training Induction and Linear Convergence Rate

Formalizes `lemma:rate_induction`, `theorem:linear_convergence`, Section 3.2 GD baseline
alignment (`eq:l2o_gd_rate`), and Section 4.3 LR scaling bounds for Song, Lin, and Xu, *"Learning
Provably Improves the Convergence of Gradient Descent"* (`arXiv:2501.18092v6`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `quadStepErrCoeff`, `linStepErrCoeff`, `symmDescCoeff`, `one_step_loss_decay`: one-step loss
  contraction combining Appendix A.5 target estimates.
* `linear_convergence_invariant`, `linear_convergence`: repaired `lemma:rate_induction` and
  `theorem:linear_convergence`.
* `linear_convergence_aligned_gd`: combined Section 3.2 + Section 4.2 rate (`eq:l2o_gd_rate`).
* `repaired_lr_ub1_of_lambdaBounds`, `paper_lr_ub1_le_of_lambdaBounds`,
  `lr_ub2_case1_le`–`lr_ub2_case4_le`, `learningRateBound_pos`: Section 4.3 LR bounds.

## Source correspondence

* `lemma:rate_induction` (`sec/appendix.tex:1323-1496`): `linear_convergence_invariant`.
* `theorem:linear_convergence` (`sec/4_method_rate.tex:99-161`; `sec/appendix.tex:2364-2460`):
  `one_step_loss_decay`, `linear_convergence`.
* `eq:l2o_gd_rate` (`sec/3_method_train_gain.tex:105-107`): `linear_convergence_aligned_gd`.
* Section 4.3 (`sec/4_method_rate.tex:174-195`; `sec/appendix.tex:31-44`): Section 3 declarations.
-/

public section

open scoped BigOperators Matrix
namespace Papers.arxiv_2501_18092

/-! ### Section 1: One-Step Loss Decay Coefficients and Inequality -/

/-- Quadratic-in-$\eta$ error coefficient from `half_norm_sub_trainStep_sq_le`. -/
@[expose] noncomputable def quadStepErrCoeff {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L T : ℕ) : ℝ :=
  (β ^ 2 / 16) * (repDelta1 M Y β X₀ lambdaBar L T) ^ 2 * (repSumLambda M Y β X₀ T) ^ 2 *
    (thetaProd lambdaBar L ^ 2 * sumInvLambdaSq lambdaBar L) ^ 2

theorem quadStepErrCoeff_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L T : ℕ) :
    quadStepErrCoeff M Y β X₀ lambdaBar L T =
      (β ^ 2 / 16) * (repDelta1 M Y β X₀ lambdaBar L T) ^ 2 * (repSumLambda M Y β X₀ T) ^ 2 *
        (thetaProd lambdaBar L ^ 2 * sumInvLambdaSq lambdaBar L) ^ 2 := by rfl

theorem quadStepErrCoeff_nonneg {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L T : ℕ) :
    0 ≤ quadStepErrCoeff M Y β X₀ lambdaBar L T := by
  rw [quadStepErrCoeff_def]; positivity

/-- Linear-in-$\eta$ perturbation coefficient combining `inner_trainStep_sub_hybridTargetStep_le`
and the $t < T$ remainder of `inner_hybridTargetStep_sub_le`. -/
@[expose] noncomputable def linStepErrCoeff {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L T : ℕ) : ℝ :=
  (β / 2) * (repDelta2 M Y β X₀ lambdaBar L T *
      (thetaProd lambdaBar L ^ 2 * sumInvLambdaSq lambdaBar L) +
    repLambdaStep M Y β X₀ T * (thetaProd lambdaBar L ^ 2 * sumInvLambdaSqPred lambdaBar L)) *
    repSumLambda M Y β X₀ T +
  (β / 2) * (thetaProd lambdaBar (L - 1)) ^ 2 * repLambdaStep M Y β X₀ T *
    repSumLambdaPred M Y β X₀ T

theorem linStepErrCoeff_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L T : ℕ) :
    linStepErrCoeff M Y β X₀ lambdaBar L T =
      (β / 2) * (repDelta2 M Y β X₀ lambdaBar L T *
          (thetaProd lambdaBar L ^ 2 * sumInvLambdaSq lambdaBar L) +
        repLambdaStep M Y β X₀ T *
          (thetaProd lambdaBar L ^ 2 * sumInvLambdaSqPred lambdaBar L)) *
        repSumLambda M Y β X₀ T +
      (β / 2) * (thetaProd lambdaBar (L - 1)) ^ 2 * repLambdaStep M Y β X₀ T *
        repSumLambdaPred M Y β X₀ T := by rfl

theorem linStepErrCoeff_nonneg {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) (X₀ : EuclideanSpace ℝ (Fin d))
    {lambdaBar : ℕ → ℝ} {L : ℕ} (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ lambdaBar ℓ) (T : ℕ) :
    0 ≤ linStepErrCoeff M Y β X₀ lambdaBar L T := by
  rw [linStepErrCoeff_def]
  have hd2 := repDelta2_nonneg M Y hβ X₀ hlb T
  have hlam := repLambdaStep_nonneg M Y hβ X₀ T
  have hsum := repSumLambda_nonneg M Y hβ X₀ T
  have hpred := repSumLambdaPred_nonneg M Y hβ X₀ T
  have hinv := sumInvLambdaSq_nonneg lambdaBar L
  have hinvp := sumInvLambdaSqPred_nonneg lambdaBar L
  positivity

@[simp] theorem linStepErrCoeff_one {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : β ≠ 0) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L : ℕ) :
    linStepErrCoeff M Y β X₀ lambdaBar L 1 =
      (β / 2) * (lambdaStep M Y β X₀ 1) ^ 2 *
        (thetaProd lambdaBar L ^ 2 * sumInvLambdaSqPred lambdaBar L) := by
  rw [linStepErrCoeff_def, repDelta2_one, repSumLambdaPred_one, repLambdaStep_one M Y hβ X₀,
    repSumLambda_one M Y hβ X₀, sumLambda_def]
  simp only [Finset.Icc_self, Finset.sum_singleton]
  ring

/-- Symmetric NTK descent coefficient $8(\beta_0/\beta^2)\delta_{4,\mathrm{rep}}^2
(\alpha_0/2)^2 (\gamma_0/2)^2 = \frac{1}{2}(\beta_0/\beta^2)\delta_{4,\mathrm{rep}}^2
\alpha_0^2 \gamma_0^2$. -/
@[expose] noncomputable def symmDescCoeff {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β β₀ : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L T : ℕ) (α₀ γ₀ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (β₀ / β ^ 2) * (repDelta4 M Y β X₀ lambdaBar L T) ^ 2 * α₀ ^ 2 * γ₀ ^ 2

theorem symmDescCoeff_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β β₀ : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L T : ℕ) (α₀ γ₀ : ℝ) :
    symmDescCoeff M Y β β₀ X₀ lambdaBar L T α₀ γ₀ =
      (1 / 2 : ℝ) * (β₀ / β ^ 2) * (repDelta4 M Y β X₀ lambdaBar L T) ^ 2 *
        α₀ ^ 2 * γ₀ ^ 2 := by rfl

theorem symmDescCoeff_pos {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β β₀ : ℝ} (hβ : 0 < β) (hβ₀ : 0 < β₀)
    (X₀ : EuclideanSpace ℝ (Fin d)) (lambdaBar : ℕ → ℝ) (L T : ℕ)
    {α₀ γ₀ : ℝ} (hα₀ : 0 < α₀) (hγ₀ : 0 < γ₀) :
    0 < symmDescCoeff M Y β β₀ X₀ lambdaBar L T α₀ γ₀ := by
  rw [symmDescCoeff_def]
  have hd4 := repDelta4_pos M Y β X₀ lambdaBar L T
  positivity

/-- One-step training loss contraction inequality combining `half_norm_sub_trainStep_sq_le`,
`inner_trainStep_sub_hybridTargetStep_le`, and `inner_hybridTargetStep_sub_le`. -/
theorem one_step_loss_decay {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 1 ≤ L) (hT : 1 ≤ T) {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b))
    {β β₀ : ℝ} (hβ : IsBetaSmooth M β) (hRank : HasFullRowRank M β₀)
    (X₀ : EuclideanSpace ℝ (Fin d)) (W : MathL2OWeights hiddenWidth L)
    (lambdaBar : ℕ → ℝ) (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ)
    {η α_k γ_k resBound : ℝ} (hη : 0 ≤ η)
    (hW : (∀ m < L - 1, spectralNorm (W.hidden m) ≤ lambdaBar (m + 1)) ∧
      spectralNorm W.output ≤ lambdaBar L)
    (hW' : (∀ m < L - 1, spectralNorm ((mathL2OTrainStep M Y β T X₀ η W).hidden m) ≤
        lambdaBar (m + 1)) ∧
      spectralNorm (mathL2OTrainStep M Y β T X₀ η W).output ≤ lambdaBar L)
    (hα_nn : 0 ≤ α_k)
    (hα : α_k ≤ (mathL2OInnerOutput M Y β W X₀ (L - 1) T).minSingularValue)
    (hγ_nn : 0 ≤ γ_k)
    (hγ : γ_k ≤ minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W X₀ (T - 1))))
    (hres : ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W X₀ T) - Y‖ ≤ resBound) :
    mathL2OTrainingLoss M Y β T X₀ (mathL2OTrainStep M Y β T X₀ η W) ≤
      (1 - 8 * (β₀ / β ^ 2) * (repDelta4 M Y β X₀ lambdaBar L T) ^ 2 * α_k ^ 2 * γ_k ^ 2 * η +
        linStepErrCoeff M Y β X₀ lambdaBar L T * η +
        (quadStepErrCoeff M Y β X₀ lambdaBar L T +
          asymErrorCoeff M Y β X₀ lambdaBar L T * resBound) * η ^ 2) *
        mathL2OTrainingLoss M Y β T X₀ W := by
  set W' := mathL2OTrainStep M Y β T X₀ η W
  set X' := mathL2OIterate M Y β W' X₀ T
  set X := mathL2OIterate M Y β W X₀ T
  set Z := hybridTargetStep M Y β T X₀ W' W
  have hexp := leastSquaresObj_eq_add_inner_add_half_sq M Y X X'
  have hinner_split : inner ℝ (Matrix.toEuclideanLin M X' - Matrix.toEuclideanLin M X)
      (Matrix.toEuclideanLin M X - Y) =
      inner ℝ (Matrix.toEuclideanLin M X' - Matrix.toEuclideanLin M Z)
        (Matrix.toEuclideanLin M X - Y) +
      inner ℝ (Matrix.toEuclideanLin M Z - Matrix.toEuclideanLin M X)
        (Matrix.toEuclideanLin M X - Y) := by
    rw [← inner_add_left]; congr 1; abel
  have h1 := half_norm_sub_trainStep_sq_le hL Y hβ W X₀ lambdaBar T hη hlb hW hW'
  have h2 := inner_trainStep_sub_hybridTargetStep_le hL hT Y hβ W X₀ lambdaBar hη hlb hW hW'
  have h3 := inner_hybridTargetStep_sub_le hL hT Y hβ hRank X₀ W lambdaBar hlb hη hW hW'.2
    hα_nn hα hγ_nn hγ hres
  rw [mathL2OTrainingLoss_def, mathL2OTrainingLoss_def]
  calc leastSquaresObj M Y X'
      = leastSquaresObj M Y X +
          (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin M X' - Matrix.toEuclideanLin M X‖ ^ 2 +
          inner ℝ (Matrix.toEuclideanLin M X' - Matrix.toEuclideanLin M Z)
            (Matrix.toEuclideanLin M X - Y) +
          inner ℝ (Matrix.toEuclideanLin M Z - Matrix.toEuclideanLin M X)
            (Matrix.toEuclideanLin M X - Y) := by
          rw [hexp, hinner_split]; ring
    _ ≤ leastSquaresObj M Y X +
          quadStepErrCoeff M Y β X₀ lambdaBar L T * η ^ 2 * leastSquaresObj M Y X +
          (β * η / 2) * (repDelta2 M Y β X₀ lambdaBar L T *
              (thetaProd lambdaBar L ^ 2 * sumInvLambdaSq lambdaBar L) +
            repLambdaStep M Y β X₀ T *
              (thetaProd lambdaBar L ^ 2 * sumInvLambdaSqPred lambdaBar L)) *
            repSumLambda M Y β X₀ T * leastSquaresObj M Y X +
          (-8 * (β₀ / β ^ 2) * (repDelta4 M Y β X₀ lambdaBar L T) ^ 2 * α_k ^ 2 * γ_k ^ 2 * η +
            asymErrorCoeff M Y β X₀ lambdaBar L T * resBound * η ^ 2 +
            (β / 2) * (thetaProd lambdaBar (L - 1)) ^ 2 * repLambdaStep M Y β X₀ T *
              repSumLambdaPred M Y β X₀ T * η) * leastSquaresObj M Y X := by
          refine add_le_add (add_le_add (add_le_add le_rfl ?_) h2) h3
          exact h1.trans_eq (by rw [quadStepErrCoeff_def, mathL2OTrainingLoss_def]; ring)
    _ = _ := by rw [linStepErrCoeff_def]; ring

/-! ### Section 2: Repaired Induction and Linear Convergence Theorem -/

/-- Upper bound constant $B_W = \frac{\sqrt{\beta}\Theta_L S_{\Lambda,T,\mathrm{rep}}
\mathrm{res}_0}{c_{\mathrm{desc}}}$ controlling cumulative layer perturbations
$\sum_{s=0}^k \|W_\ell^{s+1} - W_\ell^s\|_2 \le B_W \bar{\lambda}_\ell^{-1}$. -/
@[expose] noncomputable def weightStepSumFactor {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L T : ℕ) (res₀ c_desc : ℝ) : ℝ :=
  Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T * res₀ / c_desc

theorem weightStepSumFactor_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L T : ℕ) (res₀ c_desc : ℝ) :
    weightStepSumFactor M Y β X₀ lambdaBar L T res₀ c_desc =
      Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T * res₀ / c_desc := by rfl

private theorem geom_sqrt_sum_le {η c : ℝ} (hcη_pos : 0 < c * η) (hcη_lt : c * η < 1) (n : ℕ) :
    ∑ s ∈ Finset.range n, (Real.sqrt (1 - c * η)) ^ s ≤ 2 / (c * η) := by
  set u := Real.sqrt (1 - c * η)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = 1 - c * η := Real.sq_sqrt (by linarith)
  have hu_lt : u < 1 := by nlinarith
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu_lt
  have hgeom : ∑ s ∈ Finset.range n, u ^ s = (1 - u ^ n) / (1 - u) := by
    have h := geom_sum_eq hu_lt.ne n
    calc ∑ s ∈ Finset.range n, u ^ s = (u ^ n - 1) / (u - 1) := h
      _ = (1 - u ^ n) / (1 - u) := by
          have hne : u - 1 ≠ 0 := sub_ne_zero.mpr hu_lt.ne
          have hne' : 1 - u ≠ 0 := h1u_pos.ne'
          field_simp; ring
  have hle1 : (1 - u ^ n) / (1 - u) ≤ 1 / (1 - u) :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg hu_nn n]) h1u_pos.le
  have hle2 : 1 / (1 - u) ≤ 2 / (c * η) := by
    have hmul : (1 + u) * (1 - u) = c * η := by linarith
    have hdiv : 1 / (1 - u) = (1 + u) / (c * η) := by
      rw [← hmul]; field_simp
    rw [hdiv]
    exact div_le_div_of_nonneg_right (by linarith) hcη_pos.le
  exact hgeom.trans_le (hle1.trans hle2)

private theorem spectralNorm_hidden_sub_init_le {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    {M : Matrix (Fin b) (Fin d) ℝ} {Y : EuclideanSpace ℝ (Fin b)} {β : ℝ} (hβ : IsBetaSmooth M β)
    {X₀ : EuclideanSpace ℝ (Fin d)} {W₀ : MathL2OWeights hiddenWidth L}
    {lambdaBar : ℕ → ℝ} (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ)
    {η c_desc res₀ : ℝ} (hη : 0 ≤ η) (hcη_pos : 0 < c_desc * η) (hcη_lt : c_desc * η < 1)
    (hres₀ : ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W₀ X₀ T) - Y‖ = res₀)
    {k : ℕ}
    (hW_ih : ∀ s ≤ k, (∀ m < L - 1,
        spectralNorm ((mathL2OTrainSeq M Y β T X₀ η W₀ s).hidden m) ≤ lambdaBar (m + 1)) ∧
      spectralNorm (mathL2OTrainSeq M Y β T X₀ η W₀ s).output ≤ lambdaBar L)
    (hF_ih : ∀ s ≤ k, mathL2OTrainingLoss M Y β T X₀ (mathL2OTrainSeq M Y β T X₀ η W₀ s) ≤
      (1 - c_desc * η) ^ s * mathL2OTrainingLoss M Y β T X₀ W₀)
    {m : ℕ} (hm : m < L - 1) :
    ∑ s ∈ Finset.range (k + 1),
        spectralNorm ((mathL2OTrainSeq M Y β T X₀ η W₀ (s + 1)).hidden m -
          (mathL2OTrainSeq M Y β T X₀ η W₀ s).hidden m) ≤
      weightStepSumFactor M Y β X₀ lambdaBar L T res₀ c_desc / lambdaBar (m + 1) := by
  set W := mathL2OTrainSeq M Y β T X₀ η W₀
  set u := Real.sqrt (1 - c_desc * η)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = 1 - c_desc * η := Real.sq_sqrt (by linarith)
  have hm_pos : 0 < lambdaBar (m + 1) := hlb (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hstep : ∀ s ∈ Finset.range (k + 1),
      spectralNorm ((W (s + 1)).hidden m - (W s).hidden m) ≤
        (η * (Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T /
          (2 * lambdaBar (m + 1))) * res₀) * u ^ s := by
    intro s hs
    have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [show (W (s + 1)).hidden m = (mathL2OTrainStep M Y β T X₀ η (W s)).hidden m from rfl,
      mathL2OTrainStep_hidden, sub_sub_cancel_left, spectralNorm_neg, spectralNorm_smul,
      abs_of_nonneg hη]
    have hg := spectralNorm_innerLayerGrad_le Y hβ (W s) X₀ lambdaBar T m hm hlb (hW_ih s hs_le)
    have hres_s : ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β (W s) X₀ T) - Y‖ ≤
        u ^ s * res₀ := by
      have hFs := hF_ih s hs_le
      rw [mathL2OTrainingLoss_def, leastSquaresObj_def, mathL2OTrainingLoss_def,
        leastSquaresObj_def, hres₀] at hFs
      have h2 : ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β (W s) X₀ T) - Y‖ ^ 2 ≤
          (u ^ s * res₀) ^ 2 := by
        calc ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β (W s) X₀ T) - Y‖ ^ 2
            ≤ (1 - c_desc * η) ^ s * res₀ ^ 2 := by linarith
          _ = (u ^ 2) ^ s * res₀ ^ 2 := by rw [hu_sq]
          _ = (u ^ s * res₀) ^ 2 := by ring
      have hres₀_nn : 0 ≤ res₀ := by rw [← hres₀]; exact norm_nonneg _
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (pow_nonneg hu_nn s) hres₀_nn)]
      exact Real.sqrt_le_sqrt h2
    have hcoeff_nn : 0 ≤ Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T /
        (2 * lambdaBar (m + 1)) := by
      have := thetaProd_pos hlb
      have := repSumLambda_nonneg M Y hβ.beta_pos X₀ T
      positivity
    calc η * spectralNorm (innerLayerGrad M Y β T X₀ (W s) m)
        ≤ η * ((Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T /
            (2 * lambdaBar (m + 1))) * (u ^ s * res₀)) :=
          mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left hres_s hcoeff_nn)) hη
      _ = _ := by ring
  have hcoeff_nn : 0 ≤ η * (Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T /
      (2 * lambdaBar (m + 1))) * res₀ := by
    have := thetaProd_pos hlb
    have := repSumLambda_nonneg M Y hβ.beta_pos X₀ T
    have hres₀_nn : 0 ≤ res₀ := by rw [← hres₀]; exact norm_nonneg _
    positivity
  have hsum : ∑ s ∈ Finset.range (k + 1),
      spectralNorm ((W (s + 1)).hidden m - (W s).hidden m) ≤
      (η * (Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T /
        (2 * lambdaBar (m + 1))) * res₀) * (2 / (c_desc * η)) := by
    calc ∑ s ∈ Finset.range (k + 1), spectralNorm ((W (s + 1)).hidden m - (W s).hidden m)
        ≤ ∑ s ∈ Finset.range (k + 1),
            (η * (Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T /
              (2 * lambdaBar (m + 1))) * res₀) * u ^ s := Finset.sum_le_sum hstep
      _ = (η * (Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T /
            (2 * lambdaBar (m + 1))) * res₀) * ∑ s ∈ Finset.range (k + 1), u ^ s := by
          rw [← Finset.mul_sum]
      _ ≤ (η * (Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T /
            (2 * lambdaBar (m + 1))) * res₀) * (2 / (c_desc * η)) :=
          mul_le_mul_of_nonneg_left (geom_sqrt_sum_le hcη_pos hcη_lt (k + 1)) hcoeff_nn
  have hη_ne : η ≠ 0 := by intro h0; rw [h0, mul_zero] at hcη_pos; exact lt_irrefl 0 hcη_pos
  have hc_ne : c_desc ≠ 0 := by intro h0; rw [h0, zero_mul] at hcη_pos; exact lt_irrefl 0 hcη_pos
  have hm_ne : lambdaBar (m + 1) ≠ 0 := hm_pos.ne'
  refine hsum.trans_eq ?_
  rw [weightStepSumFactor_def]; field_simp

private theorem spectralNorm_output_sub_init_le {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 1 ≤ L) {M : Matrix (Fin b) (Fin d) ℝ} {Y : EuclideanSpace ℝ (Fin b)} {β : ℝ}
    (hβ : IsBetaSmooth M β) {X₀ : EuclideanSpace ℝ (Fin d)} {W₀ : MathL2OWeights hiddenWidth L}
    {lambdaBar : ℕ → ℝ} (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ)
    {η c_desc res₀ : ℝ} (hη : 0 ≤ η) (hcη_pos : 0 < c_desc * η) (hcη_lt : c_desc * η < 1)
    (hres₀ : ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W₀ X₀ T) - Y‖ = res₀)
    {k : ℕ}
    (hW_ih : ∀ s ≤ k, (∀ m < L - 1,
        spectralNorm ((mathL2OTrainSeq M Y β T X₀ η W₀ s).hidden m) ≤ lambdaBar (m + 1)) ∧
      spectralNorm (mathL2OTrainSeq M Y β T X₀ η W₀ s).output ≤ lambdaBar L)
    (hF_ih : ∀ s ≤ k, mathL2OTrainingLoss M Y β T X₀ (mathL2OTrainSeq M Y β T X₀ η W₀ s) ≤
      (1 - c_desc * η) ^ s * mathL2OTrainingLoss M Y β T X₀ W₀) :
    ∑ s ∈ Finset.range (k + 1),
        spectralNorm ((mathL2OTrainSeq M Y β T X₀ η W₀ (s + 1)).output -
          (mathL2OTrainSeq M Y β T X₀ η W₀ s).output) ≤
      weightStepSumFactor M Y β X₀ lambdaBar L T res₀ c_desc / lambdaBar L := by
  set W := mathL2OTrainSeq M Y β T X₀ η W₀
  set u := Real.sqrt (1 - c_desc * η)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = 1 - c_desc * η := Real.sq_sqrt (by linarith)
  have hL_pos : 0 < lambdaBar L := hlb L (Finset.mem_Icc.mpr ⟨hL, le_rfl⟩)
  have hstep : ∀ s ∈ Finset.range (k + 1),
      spectralNorm ((W (s + 1)).output - (W s).output) ≤
        (η * (Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T /
          (2 * lambdaBar L)) * res₀) * u ^ s := by
    intro s hs
    have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [show (W (s + 1)).output = (mathL2OTrainStep M Y β T X₀ η (W s)).output from rfl,
      mathL2OTrainStep_output, sub_sub_cancel_left, spectralNorm_neg, spectralNorm_smul,
      abs_of_nonneg hη]
    have hg := spectralNorm_lastLayerGrad_le hL Y hβ (W s) X₀ lambdaBar T hlb (hW_ih s hs_le).1
    have hres_s : ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β (W s) X₀ T) - Y‖ ≤
        u ^ s * res₀ := by
      have hFs := hF_ih s hs_le
      rw [mathL2OTrainingLoss_def, leastSquaresObj_def, mathL2OTrainingLoss_def,
        leastSquaresObj_def, hres₀] at hFs
      have h2 : ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β (W s) X₀ T) - Y‖ ^ 2 ≤
          (u ^ s * res₀) ^ 2 := by
        calc ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β (W s) X₀ T) - Y‖ ^ 2
            ≤ (1 - c_desc * η) ^ s * res₀ ^ 2 := by linarith
          _ = (u ^ 2) ^ s * res₀ ^ 2 := by rw [hu_sq]
          _ = (u ^ s * res₀) ^ 2 := by ring
      have hres₀_nn : 0 ≤ res₀ := by rw [← hres₀]; exact norm_nonneg _
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (pow_nonneg hu_nn s) hres₀_nn)]
      exact Real.sqrt_le_sqrt h2
    have hcoeff_nn : 0 ≤ Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T /
        (2 * lambdaBar L) := by
      have := thetaProd_pos hlb
      have := repSumLambda_nonneg M Y hβ.beta_pos X₀ T
      positivity
    calc η * spectralNorm (lastLayerGrad M Y β T X₀ (W s))
        ≤ η * ((Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T /
            (2 * lambdaBar L)) * (u ^ s * res₀)) :=
          mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left hres_s hcoeff_nn)) hη
      _ = _ := by ring
  have hcoeff_nn : 0 ≤ η * (Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T /
      (2 * lambdaBar L)) * res₀ := by
    have := thetaProd_pos hlb
    have := repSumLambda_nonneg M Y hβ.beta_pos X₀ T
    have hres₀_nn : 0 ≤ res₀ := by rw [← hres₀]; exact norm_nonneg _
    positivity
  have hsum : ∑ s ∈ Finset.range (k + 1), spectralNorm ((W (s + 1)).output - (W s).output) ≤
      (η * (Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T /
        (2 * lambdaBar L)) * res₀) * (2 / (c_desc * η)) := by
    calc ∑ s ∈ Finset.range (k + 1), spectralNorm ((W (s + 1)).output - (W s).output)
        ≤ ∑ s ∈ Finset.range (k + 1),
            (η * (Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T /
              (2 * lambdaBar L)) * res₀) * u ^ s := Finset.sum_le_sum hstep
      _ = (η * (Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T /
            (2 * lambdaBar L)) * res₀) * ∑ s ∈ Finset.range (k + 1), u ^ s := by
          rw [← Finset.mul_sum]
      _ ≤ (η * (Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ T /
            (2 * lambdaBar L)) * res₀) * (2 / (c_desc * η)) :=
          mul_le_mul_of_nonneg_left (geom_sqrt_sum_le hcη_pos hcη_lt (k + 1)) hcoeff_nn
  have hη_ne : η ≠ 0 := by intro h0; rw [h0, mul_zero] at hcη_pos; exact lt_irrefl 0 hcη_pos
  have hc_ne : c_desc ≠ 0 := by intro h0; rw [h0, zero_mul] at hcη_pos; exact lt_irrefl 0 hcη_pos
  have hL_ne : lambdaBar L ≠ 0 := hL_pos.ne'
  refine hsum.trans_eq ?_
  rw [weightStepSumFactor_def]; field_simp

private theorem spectralNorm_sub_telescope {m n : ℕ} (f : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    ∀ k : ℕ, spectralNorm (f k - f 0) ≤ ∑ s ∈ Finset.range k, spectralNorm (f (s + 1) - f s)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ]
    have hsplit : f (k + 1) - f 0 = (f k - f 0) + (f (k + 1) - f k) := by abel
    rw [hsplit]
    exact (spectralNorm_add_le _ _).trans (add_le_add (spectralNorm_sub_telescope f k) le_rfl)

private theorem norm_sub_telescope {E : Type*} [NormedAddCommGroup E] (f : ℕ → E) :
    ∀ k : ℕ, ‖f k - f 0‖ ≤ ∑ s ∈ Finset.range k, ‖f (s + 1) - f s‖
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ]
    have hsplit : f (k + 1) - f 0 = (f k - f 0) + (f (k + 1) - f k) := by abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_telescope f k) le_rfl)

private theorem sum_range_eq_Icc_invSq {L : ℕ} (lambdaBar : ℕ → ℝ) :
    ∑ m ∈ Finset.range (L - 1), (lambdaBar (m + 1))⁻¹ ^ 2 = sumInvLambdaSqPred lambdaBar L := by
  rw [sumInvLambdaSqPred_def]
  refine Finset.sum_bij (fun m _ ↦ m + 1) (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun ℓ hℓ ↦ ⟨ℓ - 1, Finset.mem_range.mpr (by
      have := Finset.mem_Icc.mp hℓ; omega), Nat.sub_add_cancel (Finset.mem_Icc.mp hℓ).1⟩)
    (fun _ _ ↦ rfl)
  simp only [Finset.mem_range] at hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Inductive invariance theorem (`lemma:rate_induction`, `sec/appendix.tex`, lines 1323–1496)
maintaining parameter norm bounds, penultimate-layer singular value $\ge \alpha_0 / 2$, minimum
gradient coordinate $\ge \gamma_0 / 2$, and linear training loss contraction over all iterations. -/
theorem linear_convergence_invariant {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 1 ≤ L) (hT : 1 ≤ T) {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b))
    {β β₀ : ℝ} (hβ : IsBetaSmooth M β) (hRank : HasFullRowRank M β₀)
    (X₀ : EuclideanSpace ℝ (Fin d)) (W₀ : MathL2OWeights hiddenWidth L)
    (lambdaBar C : ℕ → ℝ)
    (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ)
    (hC_nn : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ C ℓ)
    (hW₀ : (∀ m < L - 1, spectralNorm (W₀.hidden m) + C (m + 1) ≤ lambdaBar (m + 1)) ∧
      spectralNorm W₀.output + C L ≤ lambdaBar L)
    {η : ℝ} (hη : 0 < η) :
    (0 < (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) T).minSingularValue) →
    (0 < minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W₀ X₀ (T - 1)))) →
    (∀ m < L - 1,
      weightStepSumFactor M Y β X₀ lambdaBar L T
        ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W₀ X₀ T) - Y‖
        ((1 / 2 : ℝ) * symmDescCoeff M Y β β₀ X₀ lambdaBar L T
          (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) T).minSingularValue
          (minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W₀ X₀ (T - 1))))) /
        lambdaBar (m + 1) ≤ C (m + 1)) →
    (weightStepSumFactor M Y β X₀ lambdaBar L T
        ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W₀ X₀ T) - Y‖
        ((1 / 2 : ℝ) * symmDescCoeff M Y β β₀ X₀ lambdaBar L T
          (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) T).minSingularValue
          (minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W₀ X₀ (T - 1))))) /
        lambdaBar L ≤ C L) →
    ((1 + β) * thetaProd lambdaBar (L - 1) *
        ((1 / 2 : ℝ) * repDelta1 M Y β X₀ lambdaBar L (T - 1) * thetaProd lambdaBar L *
          (weightStepSumFactor M Y β X₀ lambdaBar L T
            ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W₀ X₀ T) - Y‖
            ((1 / 2 : ℝ) * symmDescCoeff M Y β β₀ X₀ lambdaBar L T
              (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) T).minSingularValue
              (minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W₀ X₀ (T - 1))))) *
            sumInvLambdaSq lambdaBar L)) +
      repGradBound M Y β X₀ T * thetaProd lambdaBar (L - 1) *
        (weightStepSumFactor M Y β X₀ lambdaBar L T
          ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W₀ X₀ T) - Y‖
          ((1 / 2 : ℝ) * symmDescCoeff M Y β β₀ X₀ lambdaBar L T
            (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) T).minSingularValue
            (minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W₀ X₀ (T - 1))))) *
          sumInvLambdaSqPred lambdaBar L) ≤
      (1 / 2 : ℝ) * (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) T).minSingularValue) →
    (β * ((1 / 2 : ℝ) * repDelta1 M Y β X₀ lambdaBar L (T - 1) * thetaProd lambdaBar L *
        (weightStepSumFactor M Y β X₀ lambdaBar L T
          ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W₀ X₀ T) - Y‖
          ((1 / 2 : ℝ) * symmDescCoeff M Y β β₀ X₀ lambdaBar L T
            (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) T).minSingularValue
            (minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W₀ X₀ (T - 1))))) *
          sumInvLambdaSq lambdaBar L)) ≤
      (1 / 2 : ℝ) *
        minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W₀ X₀ (T - 1)))) →
    (linStepErrCoeff M Y β X₀ lambdaBar L T ≤
      (1 / 4 : ℝ) * symmDescCoeff M Y β β₀ X₀ lambdaBar L T
        (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) T).minSingularValue
        (minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W₀ X₀ (T - 1))))) →
    ((quadStepErrCoeff M Y β X₀ lambdaBar L T +
      asymErrorCoeff M Y β X₀ lambdaBar L T *
        ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W₀ X₀ T) - Y‖) * η ≤
      (1 / 4 : ℝ) * symmDescCoeff M Y β β₀ X₀ lambdaBar L T
        (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) T).minSingularValue
        (minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W₀ X₀ (T - 1))))) →
    ((1 / 2 : ℝ) * symmDescCoeff M Y β β₀ X₀ lambdaBar L T
        (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) T).minSingularValue
        (minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W₀ X₀ (T - 1)))) * η < 1) →
    ∀ k : ℕ, ∀ r ≤ k,
      ((∀ m < L - 1,
          spectralNorm ((mathL2OTrainSeq M Y β T X₀ η W₀ r).hidden m) ≤ lambdaBar (m + 1)) ∧
        spectralNorm (mathL2OTrainSeq M Y β T X₀ η W₀ r).output ≤ lambdaBar L) ∧
      (1 / 2 : ℝ) * (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) T).minSingularValue ≤
        (mathL2OInnerOutput M Y β (mathL2OTrainSeq M Y β T X₀ η W₀ r)
          X₀ (L - 1) T).minSingularValue ∧
      (1 / 2 : ℝ) * minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W₀ X₀ (T - 1))) ≤
        minCoordAbs (leastSquaresGrad M Y
          (mathL2OIterate M Y β (mathL2OTrainSeq M Y β T X₀ η W₀ r) X₀ (T - 1))) ∧
      mathL2OTrainingLoss M Y β T X₀ (mathL2OTrainSeq M Y β T X₀ η W₀ r) ≤
        (1 - (1 / 2 : ℝ) * symmDescCoeff M Y β β₀ X₀ lambdaBar L T
          (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) T).minSingularValue
          (minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W₀ X₀ (T - 1)))) * η) ^ r *
          mathL2OTrainingLoss M Y β T X₀ W₀ := by
  set α₀ := (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) T).minSingularValue
  set γ₀ := minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W₀ X₀ (T - 1)))
  set res₀ := ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W₀ X₀ T) - Y‖
  set symmC := symmDescCoeff M Y β β₀ X₀ lambdaBar L T α₀ γ₀
  set c_desc := (1 / 2 : ℝ) * symmC
  set B_W := weightStepSumFactor M Y β X₀ lambdaBar L T res₀ c_desc
  set X_drift := (1 / 2 : ℝ) * repDelta1 M Y β X₀ lambdaBar L (T - 1) *
    thetaProd lambdaBar L * (B_W * sumInvLambdaSq lambdaBar L)
  intro hα₀ hγ₀ hC_hid hC_out hG_bd hγ_bd hlin_bd hquad_bd hcη_lt k
  have hsymm_pos := symmDescCoeff_pos M Y hβ.beta_pos hRank.beta0_pos X₀ lambdaBar L T hα₀ hγ₀
  have hc_pos : 0 < c_desc := by dsimp only [c_desc]; positivity
  have hcη_pos : 0 < c_desc * η := mul_pos hc_pos hη
  have hlb_nn : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ lambdaBar ℓ := fun ℓ hℓ ↦ (hlb ℓ hℓ).le
  have hth_pred_nn : 0 ≤ thetaProd lambdaBar (L - 1) := by
    rw [thetaProd_def]
    exact Finset.prod_nonneg (fun ℓ hℓ ↦ hlb_nn ℓ (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hℓ).1, (Finset.mem_Icc.mp hℓ).2.trans (Nat.sub_le L 1)⟩))
  have hBW_nn : 0 ≤ B_W := by
    dsimp only [B_W, weightStepSumFactor]
    have := (thetaProd_pos hlb).le
    have := repSumLambda_nonneg M Y hβ.beta_pos X₀ T
    have := norm_nonneg (Matrix.toEuclideanLin M (mathL2OIterate M Y β W₀ X₀ T) - Y)
    positivity
  set W := mathL2OTrainSeq M Y β T X₀ η W₀
  induction k with
  | zero =>
    intro r hr
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    dsimp only [W]
    rw [mathL2OTrainSeq_zero]
    refine ⟨⟨fun m hm ↦ ?_, ?_⟩, ?_, ?_, ?_⟩
    · have hCm := hC_nn (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      linarith [hW₀.1 m hm]
    · have hCL := hC_nn L (Finset.mem_Icc.mpr ⟨hL, le_rfl⟩)
      linarith [hW₀.2]
    · linarith [hα₀.le]
    · linarith [hγ₀.le]
    · simp
  | succ k ih =>
    intro r hr
    rcases eq_or_lt_of_le hr with rfl | hr_lt
    · have hW_ih : ∀ s ≤ k, (∀ m < L - 1, spectralNorm ((W s).hidden m) ≤ lambdaBar (m + 1)) ∧
          spectralNorm (W s).output ≤ lambdaBar L := fun s hs ↦ (ih s hs).1
      have hF_ih : ∀ s ≤ k, mathL2OTrainingLoss M Y β T X₀ (W s) ≤
          (1 - c_desc * η) ^ s * mathL2OTrainingLoss M Y β T X₀ W₀ := fun s hs ↦ (ih s hs).2.2.2
      have hhid_sum : ∀ m < L - 1, ∑ s ∈ Finset.range (k + 1),
          spectralNorm ((W (s + 1)).hidden m - (W s).hidden m) ≤ B_W / lambdaBar (m + 1) :=
        fun m hm ↦ spectralNorm_hidden_sub_init_le hβ hlb hη.le hcη_pos hcη_lt rfl hW_ih hF_ih hm
      have hout_sum : ∑ s ∈ Finset.range (k + 1),
          spectralNorm ((W (s + 1)).output - (W s).output) ≤ B_W / lambdaBar L :=
        spectralNorm_output_sub_init_le hL hβ hlb hη.le hcη_pos hcη_lt rfl hW_ih hF_ih
      have hW_succ : (∀ m < L - 1, spectralNorm ((W (k + 1)).hidden m) ≤ lambdaBar (m + 1)) ∧
          spectralNorm (W (k + 1)).output ≤ lambdaBar L := by
        refine ⟨fun m hm ↦ ?_, ?_⟩
        · have hsub : spectralNorm ((W (k + 1)).hidden m - W₀.hidden m) ≤ C (m + 1) :=
            (spectralNorm_sub_telescope (fun s ↦ (W s).hidden m) (k + 1)).trans
              ((hhid_sum m hm).trans (hC_hid m hm))
          exact (spectralNorm_le_add_spectralNorm_sub _ (W₀.hidden m)).trans
            (by linarith [hW₀.1 m hm])
        · have hsub : spectralNorm ((W (k + 1)).output - W₀.output) ≤ C L :=
            (spectralNorm_sub_telescope (fun s ↦ (W s).output) (k + 1)).trans
              (hout_sum.trans hC_out)
          exact (spectralNorm_le_add_spectralNorm_sub _ W₀.output).trans (by linarith [hW₀.2])
      have hwd_hid : hiddenWeightDiffWeightedSum L lambdaBar (W (k + 1)) W₀ ≤
          B_W * sumInvLambdaSqPred lambdaBar L := by
        rw [hiddenWeightDiffWeightedSum_def, ← sum_range_eq_Icc_invSq lambdaBar, Finset.mul_sum]
        refine Finset.sum_le_sum (fun m hm ↦ ?_)
        have hm_lt : m < L - 1 := Finset.mem_range.mp hm
        have hm_pos : 0 < lambdaBar (m + 1) :=
          hlb (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hsub : spectralNorm ((W (k + 1)).hidden m - W₀.hidden m) ≤ B_W / lambdaBar (m + 1) :=
          (spectralNorm_sub_telescope (fun s ↦ (W s).hidden m) (k + 1)).trans (hhid_sum m hm_lt)
        calc (lambdaBar (m + 1))⁻¹ * spectralNorm ((W (k + 1)).hidden m - W₀.hidden m)
            ≤ (lambdaBar (m + 1))⁻¹ * (B_W / lambdaBar (m + 1)) :=
              mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hm_pos.le)
          _ = B_W * (lambdaBar (m + 1))⁻¹ ^ 2 := by ring
      have hwd_sum :
          ∑ s ∈ Finset.range (k + 1), weightDiffWeightedSum L lambdaBar (W (s + 1)) (W s) ≤
            B_W * sumInvLambdaSq lambdaBar L := by
        have hsplit_sum : ∑ s ∈ Finset.range (k + 1),
            weightDiffWeightedSum L lambdaBar (W (s + 1)) (W s) =
            (∑ m ∈ Finset.range (L - 1), (lambdaBar (m + 1))⁻¹ *
              ∑ s ∈ Finset.range (k + 1), spectralNorm ((W (s + 1)).hidden m - (W s).hidden m)) +
            (lambdaBar L)⁻¹ * ∑ s ∈ Finset.range (k + 1),
              spectralNorm ((W (s + 1)).output - (W s).output) := by
          simp_rw [weightDiffWeightedSum_def, ite_eq_left_iff.mpr (fun h ↦ absurd hL h),
            Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun m _ ↦ by rw [Finset.mul_sum])
        rw [hsplit_sum, sumInvLambdaSq_eq_add hL, mul_add]
        refine add_le_add ?_ ?_
        · rw [← sum_range_eq_Icc_invSq lambdaBar, Finset.mul_sum]
          refine Finset.sum_le_sum (fun m hm ↦ ?_)
          have hm_lt : m < L - 1 := Finset.mem_range.mp hm
          have hm_pos : 0 < lambdaBar (m + 1) :=
            hlb (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          exact (mul_le_mul_of_nonneg_left (hhid_sum m hm_lt)
            (inv_nonneg.mpr hm_pos.le)).trans_eq (by ring)
        · have hL_pos : 0 < lambdaBar L := hlb L (Finset.mem_Icc.mpr ⟨hL, le_rfl⟩)
          exact (mul_le_mul_of_nonneg_left hout_sum (inv_nonneg.mpr hL_pos.le)).trans_eq (by ring)
      have hX_prev_sub : ‖mathL2OIterate M Y β (W (k + 1)) X₀ (T - 1) -
          mathL2OIterate M Y β W₀ X₀ (T - 1)‖ ≤ X_drift := by
        have hstep_X : ∀ s ∈ Finset.range (k + 1),
            ‖mathL2OIterate M Y β (W (s + 1)) X₀ (T - 1) -
              mathL2OIterate M Y β (W s) X₀ (T - 1)‖ ≤
              (1 / 2 : ℝ) * repDelta1 M Y β X₀ lambdaBar L (T - 1) * thetaProd lambdaBar L *
                weightDiffWeightedSum L lambdaBar (W (s + 1)) (W s) := by
          intro s hs
          have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          have hWs1 : (∀ m < L - 1, spectralNorm ((W (s + 1)).hidden m) ≤ lambdaBar (m + 1)) ∧
              spectralNorm (W (s + 1)).output ≤ lambdaBar L := by
            rcases eq_or_lt_of_le hs_le with rfl | hs_lt
            · exact hW_succ
            · exact hW_ih (s + 1) hs_lt
          exact norm_mathL2OIterate_sub_le hL Y hβ (W (s + 1)) (W s) X₀ lambdaBar (T - 1) hlb
            ⟨fun m hm ↦ max_le (hWs1.1 m hm) ((hW_ih s hs_le).1 m hm), hWs1.2⟩
        have hcoeff_nn : 0 ≤ (1 / 2 : ℝ) * repDelta1 M Y β X₀ lambdaBar L (T - 1) *
            thetaProd lambdaBar L := by
          have := repDelta1_nonneg M Y hβ.beta_pos X₀ hlb_nn (T - 1)
          have := (thetaProd_pos hlb).le
          positivity
        calc ‖mathL2OIterate M Y β (W (k + 1)) X₀ (T - 1) -
              mathL2OIterate M Y β W₀ X₀ (T - 1)‖
            ≤ ∑ s ∈ Finset.range (k + 1), ‖mathL2OIterate M Y β (W (s + 1)) X₀ (T - 1) -
                mathL2OIterate M Y β (W s) X₀ (T - 1)‖ :=
              norm_sub_telescope (fun s ↦ mathL2OIterate M Y β (W s) X₀ (T - 1)) (k + 1)
          _ ≤ ∑ s ∈ Finset.range (k + 1), ((1 / 2 : ℝ) * repDelta1 M Y β X₀ lambdaBar L (T - 1) *
                thetaProd lambdaBar L * weightDiffWeightedSum L lambdaBar (W (s + 1)) (W s)) :=
              Finset.sum_le_sum hstep_X
          _ = (1 / 2 : ℝ) * repDelta1 M Y β X₀ lambdaBar L (T - 1) * thetaProd lambdaBar L *
                (∑ s ∈ Finset.range (k + 1),
                  weightDiffWeightedSum L lambdaBar (W (s + 1)) (W s)) := by
              rw [Finset.mul_sum]
          _ ≤ X_drift := mul_le_mul_of_nonneg_left hwd_sum hcoeff_nn
      have hG_succ : (1 / 2 : ℝ) * α₀ ≤
          (mathL2OInnerOutput M Y β (W (k + 1)) X₀ (L - 1) T).minSingularValue := by
        have hGf : frobeniusNorm (mathL2OInnerOutput M Y β (W (k + 1)) X₀ (L - 1) T -
            mathL2OInnerOutput M Y β W₀ X₀ (L - 1) T) ≤ (1 / 2 : ℝ) * α₀ := by
          have hsub := frobeniusNorm_hiddenLayerOutput_sub_le Y hβ (W (k + 1)).hidden W₀.hidden
            (mathL2OIterate M Y β (W (k + 1)) X₀ (T - 1)) (mathL2OIterate M Y β W₀ X₀ (T - 1))
            lambdaBar (L - 1) (fun s hs ↦ ⟨hlb (s + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
              max_le (hW_succ.1 s hs) ((hW_ih 0 (Nat.zero_le k)).1 s hs)⟩)
          have hprod_eq : ∏ s ∈ Finset.range (L - 1), lambdaBar (s + 1) =
              thetaProd lambdaBar (L - 1) := by
            rw [thetaProd_def]
            refine Finset.prod_bij (fun s _ ↦ s + 1) (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ by omega)
              (fun ℓ hℓ ↦ ⟨ℓ - 1, Finset.mem_range.mpr (by
                have := Finset.mem_Icc.mp hℓ; omega),
                Nat.sub_add_cancel (Finset.mem_Icc.mp hℓ).1⟩) (fun _ _ ↦ rfl)
            simp only [Finset.mem_range] at hs; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hX₀_bd : ‖mathL2OIterate M Y β W₀ X₀ (T - 1)‖ +
              ‖leastSquaresGrad M Y (mathL2OIterate M Y β W₀ X₀ (T - 1))‖ ≤
              repGradBound M Y β X₀ T := by
            rw [repGradBound_def]
            have h1 := norm_mathL2OIterate_le Y hβ W₀ X₀ (T - 1)
            have h2 := hβ.norm_grad_le Y (mathL2OIterate M Y β W₀ X₀ (T - 1))
            have hbp : 0 ≤ 1 + β := by linarith [hβ.beta_pos]
            nlinarith
          have hsum_eq : ∑ s ∈ Finset.range (L - 1), (lambdaBar (s + 1))⁻¹ *
                spectralNorm ((W (k + 1)).hidden s - W₀.hidden s) =
              hiddenWeightDiffWeightedSum L lambdaBar (W (k + 1)) W₀ := rfl
          rw [← mathL2OInnerOutput_def, ← mathL2OInnerOutput_def, hprod_eq, hsum_eq] at hsub
          have hhd_nn := hiddenWeightDiffWeightedSum_nonneg hlb (W (k + 1)) W₀
          have h1 : (1 + β) * ‖mathL2OIterate M Y β (W (k + 1)) X₀ (T - 1) -
              mathL2OIterate M Y β W₀ X₀ (T - 1)‖ * thetaProd lambdaBar (L - 1) ≤
              (1 + β) * thetaProd lambdaBar (L - 1) * X_drift := by
            have hbp : 0 ≤ 1 + β := by linarith [hβ.beta_pos]
            calc _ = (1 + β) * thetaProd lambdaBar (L - 1) *
                    ‖mathL2OIterate M Y β (W (k + 1)) X₀ (T - 1) -
                      mathL2OIterate M Y β W₀ X₀ (T - 1)‖ := by ring
              _ ≤ (1 + β) * thetaProd lambdaBar (L - 1) * X_drift :=
                  mul_le_mul_of_nonneg_left hX_prev_sub (mul_nonneg hbp hth_pred_nn)
          have h2 : (‖mathL2OIterate M Y β W₀ X₀ (T - 1)‖ +
              ‖leastSquaresGrad M Y (mathL2OIterate M Y β W₀ X₀ (T - 1))‖) *
              thetaProd lambdaBar (L - 1) *
                hiddenWeightDiffWeightedSum L lambdaBar (W (k + 1)) W₀ ≤
              repGradBound M Y β X₀ T * thetaProd lambdaBar (L - 1) *
                (B_W * sumInvLambdaSqPred lambdaBar L) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hX₀_bd hth_pred_nn) hwd_hid hhd_nn
              (mul_nonneg (repGradBound_nonneg M Y hβ.beta_pos X₀ T) hth_pred_nn)
          exact hsub.trans ((add_le_add h1 h2).trans hG_bd)
        have hweyl := minSingularValue_sub_frobeniusNorm_le
          (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) T)
          (mathL2OInnerOutput M Y β (W (k + 1)) X₀ (L - 1) T)
        have hsymm_fn : frobeniusNorm (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) T -
            mathL2OInnerOutput M Y β (W (k + 1)) X₀ (L - 1) T) =
            frobeniusNorm (mathL2OInnerOutput M Y β (W (k + 1)) X₀ (L - 1) T -
              mathL2OInnerOutput M Y β W₀ X₀ (L - 1) T) := by
          rw [← frobeniusNorm_neg, neg_sub]
        rw [hsymm_fn] at hweyl
        linarith
      have hγ_succ : (1 / 2 : ℝ) * γ₀ ≤ minCoordAbs (leastSquaresGrad M Y
          (mathL2OIterate M Y β (W (k + 1)) X₀ (T - 1))) := by
        have hg_sub : ‖leastSquaresGrad M Y (mathL2OIterate M Y β W₀ X₀ (T - 1)) -
            leastSquaresGrad M Y (mathL2OIterate M Y β (W (k + 1)) X₀ (T - 1))‖ ≤
            (1 / 2 : ℝ) * γ₀ := by
          calc _ ≤ β * ‖mathL2OIterate M Y β W₀ X₀ (T - 1) -
                  mathL2OIterate M Y β (W (k + 1)) X₀ (T - 1)‖ := hβ.norm_grad_sub_le Y _ _
            _ = β * ‖mathL2OIterate M Y β (W (k + 1)) X₀ (T - 1) -
                  mathL2OIterate M Y β W₀ X₀ (T - 1)‖ := by rw [norm_sub_rev]
            _ ≤ β * X_drift := mul_le_mul_of_nonneg_left hX_prev_sub hβ.beta_pos.le
            _ ≤ (1 / 2 : ℝ) * γ₀ := hγ_bd
        have hmin := minCoordAbs_sub_norm_le
          (leastSquaresGrad M Y (mathL2OIterate M Y β W₀ X₀ (T - 1)))
          (leastSquaresGrad M Y (mathL2OIterate M Y β (W (k + 1)) X₀ (T - 1)))
        linarith
      have hF_succ : mathL2OTrainingLoss M Y β T X₀ (W (k + 1)) ≤
          (1 - c_desc * η) ^ (k + 1) * mathL2OTrainingLoss M Y β T X₀ W₀ := by
        have hk_inv := ih k le_rfl
        have hres_k : ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β (W k) X₀ T) - Y‖ ≤ res₀ := by
          have hFk := hk_inv.2.2.2
          have hpow1 : (1 - c_desc * η) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          have hFL : mathL2OTrainingLoss M Y β T X₀ (W k) ≤ mathL2OTrainingLoss M Y β T X₀ W₀ :=
            hFk.trans (mul_le_of_le_one_left (leastSquaresObj_nonneg _ _ _) hpow1)
          rw [mathL2OTrainingLoss_def, leastSquaresObj_def, mathL2OTrainingLoss_def,
            leastSquaresObj_def] at hFL
          dsimp only [res₀]
          have hsq : ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β (W k) X₀ T) - Y‖ ^ 2 ≤
              ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W₀ X₀ T) - Y‖ ^ 2 := by linarith
          rw [← Real.sqrt_sq (norm_nonneg (Matrix.toEuclideanLin M
            (mathL2OIterate M Y β (W k) X₀ T) - Y))]
          rw [← Real.sqrt_sq (norm_nonneg (Matrix.toEuclideanLin M
            (mathL2OIterate M Y β W₀ X₀ T) - Y))]
          exact Real.sqrt_le_sqrt hsq
        have hdec := one_step_loss_decay hL hT Y hβ hRank X₀ (W k) lambdaBar hlb hη.le
          hk_inv.1 hW_succ (by positivity) hk_inv.2.1 (by positivity) hk_inv.2.2.1 hres_k
        have hcoeff : 1 - 8 * (β₀ / β ^ 2) * (repDelta4 M Y β X₀ lambdaBar L T) ^ 2 *
              ((1 / 2 : ℝ) * α₀) ^ 2 * ((1 / 2 : ℝ) * γ₀) ^ 2 * η +
            linStepErrCoeff M Y β X₀ lambdaBar L T * η +
            (quadStepErrCoeff M Y β X₀ lambdaBar L T +
              asymErrorCoeff M Y β X₀ lambdaBar L T * res₀) * η ^ 2 ≤ 1 - c_desc * η := by
          have heq1 : 8 * (β₀ / β ^ 2) * (repDelta4 M Y β X₀ lambdaBar L T) ^ 2 *
              ((1 / 2 : ℝ) * α₀) ^ 2 * ((1 / 2 : ℝ) * γ₀) ^ 2 * η = symmC * η := by
            dsimp only [symmC, symmDescCoeff]; ring
          have h1 : linStepErrCoeff M Y β X₀ lambdaBar L T * η ≤ (1 / 4 : ℝ) * symmC * η :=
            mul_le_mul_of_nonneg_right hlin_bd hη.le
          have h2 : (quadStepErrCoeff M Y β X₀ lambdaBar L T +
              asymErrorCoeff M Y β X₀ lambdaBar L T * res₀) * η ^ 2 ≤
              (1 / 4 : ℝ) * symmC * η := by
            calc _ = ((quadStepErrCoeff M Y β X₀ lambdaBar L T +
                    asymErrorCoeff M Y β X₀ lambdaBar L T * res₀) * η) * η := by ring
              _ ≤ ((1 / 4 : ℝ) * symmC) * η := mul_le_mul_of_nonneg_right hquad_bd hη.le
              _ = (1 / 4 : ℝ) * symmC * η := by ring
          have hc_eq : c_desc * η = (1 / 2 : ℝ) * symmC * η := by dsimp only [c_desc]
          linarith
        have hFk_nn : 0 ≤ mathL2OTrainingLoss M Y β T X₀ (W k) := leastSquaresObj_nonneg _ _ _
        calc mathL2OTrainingLoss M Y β T X₀ (W (k + 1))
            ≤ (1 - c_desc * η) * mathL2OTrainingLoss M Y β T X₀ (W k) :=
              hdec.trans (mul_le_mul_of_nonneg_right hcoeff hFk_nn)
          _ ≤ (1 - c_desc * η) * ((1 - c_desc * η) ^ k * mathL2OTrainingLoss M Y β T X₀ W₀) :=
              mul_le_mul_of_nonneg_left hk_inv.2.2.2 (by linarith)
          _ = (1 - c_desc * η) ^ (k + 1) * mathL2OTrainingLoss M Y β T X₀ W₀ := by
              rw [pow_succ']; ring
      exact ⟨hW_succ, hG_succ, hγ_succ, hF_succ⟩
    · exact ih r (Nat.lt_succ_iff.mp hr_lt)

/-- Repaired linear training convergence rate (`theorem:linear_convergence`,
`sec/4_method_rate.tex`, lines 99–161; `sec/appendix.tex`, lines 2364–2460) under standard Lean
axioms. -/
theorem linear_convergence {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 1 ≤ L) (hT : 1 ≤ T) {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b))
    {β β₀ : ℝ} (hβ : IsBetaSmooth M β) (hRank : HasFullRowRank M β₀)
    (X₀ : EuclideanSpace ℝ (Fin d)) (W₀ : MathL2OWeights hiddenWidth L)
    (lambdaBar C : ℕ → ℝ)
    (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ)
    (hC_nn : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ C ℓ)
    (hW₀ : (∀ m < L - 1, spectralNorm (W₀.hidden m) + C (m + 1) ≤ lambdaBar (m + 1)) ∧
      spectralNorm W₀.output + C L ≤ lambdaBar L)
    {η : ℝ} (hη : 0 < η) :
    let α₀ := (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) T).minSingularValue
    let γ₀ := minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W₀ X₀ (T - 1)))
    let res₀ := ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W₀ X₀ T) - Y‖
    let symmC := symmDescCoeff M Y β β₀ X₀ lambdaBar L T α₀ γ₀
    let c_desc := (1 / 2 : ℝ) * symmC
    let B_W := weightStepSumFactor M Y β X₀ lambdaBar L T res₀ c_desc
    let X_drift := (1 / 2 : ℝ) * repDelta1 M Y β X₀ lambdaBar L (T - 1) *
      thetaProd lambdaBar L * (B_W * sumInvLambdaSq lambdaBar L)
    (0 < α₀) → (0 < γ₀) →
    (∀ m < L - 1, B_W / lambdaBar (m + 1) ≤ C (m + 1)) →
    (B_W / lambdaBar L ≤ C L) →
    ((1 + β) * thetaProd lambdaBar (L - 1) * X_drift +
      repGradBound M Y β X₀ T * thetaProd lambdaBar (L - 1) *
        (B_W * sumInvLambdaSqPred lambdaBar L) ≤ (1 / 2 : ℝ) * α₀) →
    (β * X_drift ≤ (1 / 2 : ℝ) * γ₀) →
    (linStepErrCoeff M Y β X₀ lambdaBar L T ≤ (1 / 4 : ℝ) * symmC) →
    ((quadStepErrCoeff M Y β X₀ lambdaBar L T +
      asymErrorCoeff M Y β X₀ lambdaBar L T * res₀) * η ≤ (1 / 4 : ℝ) * symmC) →
    (c_desc * η < 1) →
    (0 < 1 - c_desc * η ∧ 1 - c_desc * η < 1) ∧
    ∀ k : ℕ,
      mathL2OTrainingLoss M Y β T X₀ (mathL2OTrainSeq M Y β T X₀ η W₀ k) ≤
        (1 - c_desc * η) ^ k * mathL2OTrainingLoss M Y β T X₀ W₀ := by
  dsimp only
  intro hα₀ hγ₀ h1 h2 h3 h4 h5 h6 h7
  have hc_pos : 0 < (1 / 2 : ℝ) * symmDescCoeff M Y β β₀ X₀ lambdaBar L T
      (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) T).minSingularValue
      (minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W₀ X₀ (T - 1)))) :=
    mul_pos (by norm_num)
      (symmDescCoeff_pos M Y hβ.beta_pos hRank.beta0_pos X₀ lambdaBar L T hα₀ hγ₀)
  refine ⟨⟨by linarith, by linarith [mul_pos hc_pos hη]⟩, fun k ↦ ?_⟩
  exact (linear_convergence_invariant hL hT Y hβ hRank X₀ W₀ lambdaBar C hlb hC_nn hW₀ hη
    hα₀ hγ₀ h1 h2 h3 h4 h5 h6 h7 k k le_rfl).2.2.2

/-- Repaired residual bound constant $\zeta_{1,\mathrm{rep}} = \sqrt{\beta}\mathrm{repXBound}(T)
+ \|Y\|_2$. -/
@[expose] noncomputable def repZeta1 {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  Real.sqrt β * repXBound M Y β X₀ T + ‖Y‖

theorem repZeta1_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    (β : ℝ) (X₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    repZeta1 M Y β X₀ T = Real.sqrt β * repXBound M Y β X₀ T + ‖Y‖ := by rfl

theorem norm_residual_mathL2OIterate_le_repZeta1 {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : IsBetaSmooth M β)
    (W : MathL2OWeights hiddenWidth L) (X₀ : EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W X₀ T) - Y‖ ≤ repZeta1 M Y β X₀ T := by
  rw [repZeta1_def]
  have h1 := norm_sub_le (Matrix.toEuclideanLin M (mathL2OIterate M Y β W X₀ T)) Y
  have h2 := (norm_toEuclideanLin_le M _).trans (mul_le_mul hβ.spectralNorm_le_sqrt
    (norm_mathL2OIterate_le Y hβ W X₀ T) (norm_nonneg _) (Real.sqrt_nonneg β))
  linarith

/-- Combined Section 3.2 and Section 4.2 convergence rate (`eq:l2o_gd_rate`,
`sec/3_method_train_gain.tex`, lines 105–107): when $W_0.\mathrm{output} = 0$, Math-L2O improves
the $\frac{\beta}{T}\|X_0 - X^*\|_2^2$ standard GD baseline by the exponentially decaying training
factor $(1 - c_{\mathrm{desc}}\eta)^k$. -/
theorem linear_convergence_aligned_gd {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 1 ≤ L) (hT : 1 ≤ T) {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b))
    {β β₀ : ℝ} (hβ : IsBetaSmooth M β) (hRank : HasFullRowRank M β₀)
    (X₀ : EuclideanSpace ℝ (Fin d)) (W₀ : MathL2OWeights hiddenWidth L) (hW₀_out : W₀.output = 0)
    (lambdaBar C : ℕ → ℝ)
    (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ)
    (hC_nn : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ C ℓ)
    (hW₀ : (∀ m < L - 1, spectralNorm (W₀.hidden m) + C (m + 1) ≤ lambdaBar (m + 1)) ∧
      spectralNorm W₀.output + C L ≤ lambdaBar L)
    {η : ℝ} (hη : 0 < η) :
    let α₀ := (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) T).minSingularValue
    let γ₀ := minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W₀ X₀ (T - 1)))
    let res₀ := ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W₀ X₀ T) - Y‖
    let symmC := symmDescCoeff M Y β β₀ X₀ lambdaBar L T α₀ γ₀
    let c_desc := (1 / 2 : ℝ) * symmC
    let B_W := weightStepSumFactor M Y β X₀ lambdaBar L T res₀ c_desc
    let X_drift := (1 / 2 : ℝ) * repDelta1 M Y β X₀ lambdaBar L (T - 1) *
      thetaProd lambdaBar L * (B_W * sumInvLambdaSq lambdaBar L)
    (0 < α₀) → (0 < γ₀) →
    (∀ m < L - 1, B_W / lambdaBar (m + 1) ≤ C (m + 1)) →
    (B_W / lambdaBar L ≤ C L) →
    ((1 + β) * thetaProd lambdaBar (L - 1) * X_drift +
      repGradBound M Y β X₀ T * thetaProd lambdaBar (L - 1) *
        (B_W * sumInvLambdaSqPred lambdaBar L) ≤ (1 / 2 : ℝ) * α₀) →
    (β * X_drift ≤ (1 / 2 : ℝ) * γ₀) →
    (linStepErrCoeff M Y β X₀ lambdaBar L T ≤ (1 / 4 : ℝ) * symmC) →
    ((quadStepErrCoeff M Y β X₀ lambdaBar L T +
      asymErrorCoeff M Y β X₀ lambdaBar L T * res₀) * η ≤ (1 / 4 : ℝ) * symmC) →
    (c_desc * η < 1) →
    ∃ X_star : EuclideanSpace ℝ (Fin d),
      Matrix.toEuclideanLin M X_star = Y ∧
      ∀ k : ℕ,
        mathL2OTrainingLoss M Y β T X₀ (mathL2OTrainSeq M Y β T X₀ η W₀ k) ≤
          (1 - c_desc * η) ^ k * (β / (T : ℝ)) * ‖X₀ - X_star‖ ^ 2 := by
  dsimp only
  intro hα₀ hγ₀ h1 h2 h3 h4 h5 h6 h7
  obtain ⟨⟨hr_pos, _⟩, hrate⟩ := linear_convergence hL hT Y hβ hRank X₀ W₀ lambdaBar C hlb hC_nn
    hW₀ hη hα₀ hγ₀ h1 h2 h3 h4 h5 h6 h7
  obtain ⟨X_star, hsol⟩ := exists_exact_sol_of_hasFullRowRank hRank Y
  refine ⟨X_star, hsol, fun k ↦ ?_⟩
  exact (hrate k).trans ((mul_le_mul_of_nonneg_left
    (mathL2OTrainingLoss_gd_rate X₀ hβ hW₀_out hT hsol) (pow_nonneg hr_pos.le k)).trans_eq
    (by ring))

/-! ### Section 3: Section 4.3 Learning-Rate Magnitude Bounds -/

section LayerBounds
variable {L : ℕ} (lambdaBar : ℕ → ℝ) {lambdaMin lambdaMax : ℝ}
/-- Upper bound $\Theta_L \le \bar{\lambda}_{\max}^L$. -/
theorem thetaProd_le_pow_of_le (hlb_nn : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ lambdaBar ℓ)
    (hmax : ∀ ℓ ∈ Finset.Icc 1 L, lambdaBar ℓ ≤ lambdaMax) : thetaProd lambdaBar L ≤
      lambdaMax ^ L :=
  thetaProd_def _ _ ▸ (Finset.prod_le_prod₀ hlb_nn hmax).trans_eq
    (by rw [Finset.prod_const, Nat.card_Icc]; simp)
/-- Upper bound $S_{\bar{\lambda}, L} \le L / \bar{\lambda}_{\min}^2$. -/
theorem sumInvLambdaSq_le_div_of_le (hlb_min : 0 < lambdaMin)
    (hmin : ∀ ℓ ∈ Finset.Icc 1 L, lambdaMin ≤ lambdaBar ℓ) :
    sumInvLambdaSq lambdaBar L ≤ (L : ℝ) / lambdaMin ^ 2 :=
  sumInvLambdaSq_def _ _ ▸ (Finset.sum_le_sum fun ℓ hℓ ↦ pow_le_pow_left₀
    (inv_nonneg.mpr (hlb_min.le.trans (hmin ℓ hℓ))) (inv_anti₀ hlb_min (hmin ℓ hℓ)) 2).trans_eq
    (by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [div_eq_mul_inv])
/-- Lower bound $\bar{\lambda}_{\min}^L \le \Theta_L$. -/
theorem pow_le_thetaProd_of_le (hmin_nn : 0 ≤ lambdaMin)
    (hmin : ∀ ℓ ∈ Finset.Icc 1 L, lambdaMin ≤ lambdaBar ℓ) : lambdaMin ^ L ≤
      thetaProd lambdaBar L :=
  thetaProd_def _ _ ▸ (le_of_eq (by rw [Finset.prod_const, Nat.card_Icc]; simp)).trans
    (Finset.prod_le_prod₀ (fun _ _ ↦ hmin_nn) hmin)
/-- Lower bound $L / \bar{\lambda}_{\max}^2 \le S_{\bar{\lambda}, L}$. -/
theorem div_le_sumInvLambdaSq_of_le (hlb_pos : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ)
    (hmax : ∀ ℓ ∈ Finset.Icc 1 L, lambdaBar ℓ ≤ lambdaMax) :
    (L : ℝ) / lambdaMax ^ 2 ≤ sumInvLambdaSq lambdaBar L :=
  sumInvLambdaSq_def _ _ ▸ (le_of_eq (by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    [div_eq_mul_inv])).trans (Finset.sum_le_sum fun ℓ hℓ ↦ pow_le_pow_left₀
    (inv_nonneg.mpr ((hlb_pos ℓ hℓ).le.trans (hmax ℓ hℓ)))
    (inv_anti₀ (hlb_pos ℓ hℓ) (hmax ℓ hℓ)) 2)
private theorem lam_pos (h0 : 0 < lambdaMin) (hm : ∀ ℓ ∈ Finset.Icc 1 L, lambdaMin ≤ lambdaBar ℓ)
    (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Icc 1 L) : 0 < lambdaBar ℓ := h0.trans_le (hm ℓ hℓ)
private theorem lam_nn (h0 : 0 < lambdaMin) (hm : ∀ ℓ ∈ Finset.Icc 1 L, lambdaMin ≤ lambdaBar ℓ)
    (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Icc 1 L) : 0 ≤ lambdaBar ℓ := (h0.trans_le (hm ℓ hℓ)).le
private theorem pow2_le_thetaProd_sq (h0 : 0 ≤ lambdaMin)
    (hm : ∀ ℓ ∈ Finset.Icc 1 L, lambdaMin ≤ lambdaBar ℓ) :
    lambdaMin ^ (2 * L) ≤ thetaProd lambdaBar L ^ 2 :=
  (le_of_eq (by rw [mul_comm, pow_mul])).trans
    (pow_le_pow_left₀ (pow_nonneg h0 L) (pow_le_thetaProd_of_le lambdaBar h0 hm) 2)
end LayerBounds
/-- Exponential lower bound $\sigma(x)(1 - \sigma(x)) \ge \frac{1}{4} e^{-x}$ for $x \ge 0$. -/
theorem sigmoid_mul_one_sub_ge_quarter_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    (1 / 4 : ℝ) * Real.exp (-x) ≤ Real.sigmoid x * (1 - Real.sigmoid x) := by
  rw [Real.sigmoid_def]; have he := Real.exp_pos (-x)
  have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [show (1 + Real.exp (-x))⁻¹ * (1 - (1 + Real.exp (-x))⁻¹) =
    Real.exp (-x) / (1 + Real.exp (-x)) ^ 2 by have : 0 < 1 + Real.exp (-x) := by linarith
                                               field_simp; ring]
  have : (1 + Real.exp (-x)) ^ 2 ≤ 4 := by nlinarith
  linarith [div_le_div_of_nonneg_left he.le (by positivity) this]
private theorem sigmoid_inv_sq_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (Real.sigmoid x * (1 - Real.sigmoid x))⁻¹ ^ 2 ≤ 16 * Real.exp (2 * y) := by
  exact (pow_le_pow_left₀ (inv_nonneg.mpr (sigmoid_mul_one_sub_pos x).le) (((inv_anti₀
    (by positivity) (sigmoid_mul_one_sub_ge_quarter_exp_neg hx)).trans_eq (by rw [mul_inv, one_div,
      inv_inv, Real.exp_neg, inv_inv])).trans (by gcongr) : _ ≤ 4 * Real.exp y) 2).trans_eq
    (by rw [mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num, ← Real.exp_nat_mul]; push_cast; ring)
private theorem mem_Icc_pred {L ℓ : ℕ} (h : ℓ ∈ Finset.Icc 1 (L - 1)) : ℓ ∈ Finset.Icc 1 L :=
  Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h).1, (Finset.mem_Icc.mp h).2.trans (Nat.sub_le L 1)⟩
private theorem cube_root_case4 {a c y p : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 < p)
    (h : a ^ 3 ≤ c * Real.exp (2 * y) * p⁻¹ ^ 2) :
    a ≤ c ^ (1 / 3 : ℝ) * Real.exp ((2 / 3 : ℝ) * y) * p ^ (-(2 / 3 : ℝ)) := by
  have hr := Real.rpow_le_rpow (pow_nonneg ha 3) h (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast a 3, ← Real.rpow_mul ha] at hr; simp only [Nat.cast_ofNat] at hr
  rw [show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hr; refine hr.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (sq_nonneg _), Real.mul_rpow hc (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.rpow_natCast p⁻¹ 2, ← Real.rpow_mul (inv_nonneg.mpr hp.le),
    ← Real.rpow_neg_one p, ← Real.rpow_mul hp.le]; ring_nf
private theorem sum_prod_bound {f g : ℕ → ℝ} {T N : ℕ} {B G : ℝ} (hB1 : 1 ≤ B) (hNT : N ≤ T)
    (hf : ∀ j ∈ Finset.Icc 1 T, 0 ≤ f j ∧ f j ≤ B) (hg : ∀ s ∈ Finset.Icc 1 N, 0 ≤ g s ∧ g s ≤ G) :
    ∑ s ∈ Finset.Icc 1 N, (∏ j ∈ Finset.Icc (s + 1) T, f j) * g s ≤ (N : ℝ) * B ^ (T - 1) * G := by
  refine (Finset.sum_le_sum fun s hs ↦ (?_ : _ ≤ B ^ (T - 1) * G)).trans_eq
    (by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [mul_assoc])
  have hs1 := (Finset.mem_Icc.mp hs).1; have hsT := (Finset.mem_Icc.mp hs).2.trans hNT
  have hm : ∀ j ∈ Finset.Icc (s + 1) T, j ∈ Finset.Icc 1 T := fun j hj ↦
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega, (Finset.mem_Icc.mp hj).2⟩
  refine mul_le_mul (((Finset.prod_le_prod₀ (fun j hj ↦ (hf j (hm j hj)).1)
    (fun j hj ↦ (hf j (hm j hj)).2)).trans_eq (by rw [Finset.prod_const, Nat.card_Icc])).trans
    (pow_le_pow_right₀ hB1 (by omega))) (hg s hs).2 (hg s hs).1 (pow_nonneg (by linarith) _)
/-- At $T = 1$, $\delta_{1,\mathrm{rep}}^1 = \Lambda_1$ with no $\sqrt{2}$ exponential factor. -/
@[simp] theorem repDelta1_one {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : β ≠ 0) (X₀ : EuclideanSpace ℝ (Fin d))
    (lambdaBar : ℕ → ℝ) (L : ℕ) : repDelta1 M Y β X₀ lambdaBar L 1 = lambdaStep M Y β X₀ 1 := by
  rw [repDelta1_succ M Y β X₀ lambdaBar L le_rfl, repDelta2_one, zero_add,
    repLambdaStep_one M Y hβ X₀]
section Section43
variable {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
variable {β : ℝ} (hβ : 0 < β) (X₀ : EuclideanSpace ℝ (Fin d)) (lambdaBar : ℕ → ℝ)
variable {L T : ℕ} {β₀ lambdaMin lambdaMax : ℝ}
include hβ
private theorem phiStep_nn {j : ℕ} (hj : 1 ≤ j) : 0 ≤ phiStep M Y β X₀ j := by
  rw [phiStep_def]; have : (1 : ℝ) ≤ j := (by exact_mod_cast hj)
  exact add_nonneg (norm_nonneg _) (mul_nonneg (div_nonneg (by linarith) hβ.le) (norm_nonneg _))
private theorem delta3_nn {j : ℕ} (hj : 1 ≤ j) : 0 ≤ delta3 M Y β X₀ j := by
  rw [delta3_def]; have : (1 : ℝ) ≤ j := (by exact_mod_cast hj)
  exact add_nonneg (by positivity)
    (mul_nonneg (add_nonneg (by linarith) (div_nonneg (by linarith) hβ.le)) (norm_nonneg _))
private theorem lamStep_nn {j : ℕ} (hj : 1 ≤ j) : 0 ≤ lambdaStep M Y β X₀ j := by
  rw [lambdaStep_eq_phiStep_mul M Y hβ.ne' X₀ j, ← delta3_def]
  exact mul_nonneg (phiStep_nn M Y hβ X₀ hj) (delta3_nn M Y hβ X₀ hj)
private theorem lr_ub2_case1_aux {c d4 y z α₀ : ℝ} (hc : 0 ≤ c) (hz : 0 < z)
    (hd4 : d4⁻¹ ^ 2 ≤ 16 * Real.exp y) (hα : 8 * (1 + β) * z ≤ α₀) :
    c * d4⁻¹ ^ 2 * α₀⁻¹ ^ 2 ≤ (c / (4 * (1 + β) ^ 2)) * Real.exp y * z⁻¹ ^ 2 := by
  have hαi : α₀⁻¹ ^ 2 ≤ (8 * (1 + β) * z)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr
    ((by positivity : 0 < 8 * (1 + β) * z).le.trans hα)) (inv_anti₀ (by positivity) hα) 2
  rw [mul_assoc c]; refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hd4 hαi (sq_nonneg _) (by positivity)) hc).trans_eq ?_
  have : 1 + β ≠ 0 := (by linarith); have := hz.ne'; field_simp; ring
/-- Explicit growth bound on `repXBound` in terms of $t$ and $(\sqrt{2})^t$. -/
theorem repXBound_le_of_pos (t : ℕ) : repXBound M Y β X₀ t ≤
    (Real.sqrt 2) ^ t * (‖X₀‖ + (2 / β) * (t : ℝ) * ‖Matrix.toEuclideanLin M.transpose Y‖) := by
  rw [repXBound_def]; have hg : geomSqrt2Sum t ≤ (t : ℝ) * (Real.sqrt 2) ^ t :=
    geomSqrt2Sum_def t ▸ (Finset.sum_le_sum fun j hj ↦ pow_le_pow_right₀
      (Real.one_le_sqrt.mpr (by norm_num)) (Nat.le_of_lt (Finset.mem_range.mp hj))).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg
    (by positivity : 0 ≤ 2 / β)) (norm_nonneg (Matrix.toEuclideanLin M.transpose Y))]
/-- Growth bound $\Phi_{j,\mathrm{rep}} \le (\sqrt{2})^{j-1} \Phi_j$ for $j \ge 1$. -/
theorem repPhiStep_le_of_pos {j : ℕ} (hj : 1 ≤ j) :
    repPhiStep M Y β X₀ j ≤ (Real.sqrt 2) ^ (j - 1) * phiStep M Y β X₀ j := by
  rw [repPhiStep_def, phiStep_def]; have := hβ.ne'
  refine (add_le_add (repXBound_le_of_pos M Y hβ X₀ (j - 1)) (le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (Real.one_le_sqrt.mpr (by norm_num)) : (1 : ℝ) ≤ (Real.sqrt 2) ^ (j - 1))))
    |>.trans_eq (by rw [Nat.cast_sub hj, Nat.cast_one]; field_simp; ring)
/-- Growth bound $\mathrm{repGradBound}(t) \le (\sqrt{2})^{t-1}\delta_3(t)$ for $t \ge 1$. -/
theorem repGradBound_le_of_pos {t : ℕ} (ht : 1 ≤ t) :
    repGradBound M Y β X₀ t ≤ (Real.sqrt 2) ^ (t - 1) * delta3 M Y β X₀ t := by
  rw [repGradBound_def, delta3_def]; have := hβ.ne'
  refine (add_le_add (mul_le_mul_of_nonneg_left (repXBound_le_of_pos M Y hβ X₀ (t - 1))
    (by linarith)) (le_mul_of_one_le_left (norm_nonneg _)
    (one_le_pow₀ (Real.one_le_sqrt.mpr (by norm_num)) : (1 : ℝ) ≤ (Real.sqrt 2) ^ (t - 1))))
    |>.trans_eq (by rw [Nat.cast_sub ht, Nat.cast_one]; field_simp; ring)
/-- Growth bound $\Lambda_{j,\mathrm{rep}} \le (\sqrt{2})^{2(j-1)}\Lambda_j$ for $j \ge 1$. -/
theorem repLambdaStep_le_of_pos {j : ℕ} (hj : 1 ≤ j) :
    repLambdaStep M Y β X₀ j ≤ (Real.sqrt 2) ^ (2 * (j - 1)) * lambdaStep M Y β X₀ j := by
  rw [repLambdaStep_def, lambdaStep_eq_phiStep_mul M Y hβ.ne' X₀ j, ← delta3_def]
  exact (mul_le_mul (repPhiStep_le_of_pos M Y hβ X₀ hj) (repGradBound_le_of_pos M Y hβ X₀ hj)
    (repGradBound_nonneg M Y hβ X₀ j) (mul_nonneg (pow_nonneg (Real.sqrt_nonneg 2) _)
      (phiStep_nn M Y hβ X₀ hj))).trans_eq (by rw [two_mul, pow_add]; ring)
/-- Cumulative growth bound $S_{\Lambda,T,\mathrm{rep}} \le (\sqrt{2})^{2(T-1)} S_{\Lambda,T}$. -/
theorem repSumLambda_le_of_pos (hT : 1 ≤ T) :
    repSumLambda M Y β X₀ T ≤ (Real.sqrt 2) ^ (2 * (T - 1)) * sumLambda M Y β X₀ T := by
  rw [repSumLambda_def, sumLambda_def, Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
  have ht1 := (Finset.mem_Icc.mp ht).1; have htT := (Finset.mem_Icc.mp ht).2
  exact ((mul_le_mul_of_nonneg_left (repLambdaStep_le_of_pos M Y hβ X₀ ht1)
    (pow_nonneg (Real.sqrt_nonneg 2) _)).trans_eq (by rw [← mul_assoc, ← pow_add])).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Real.one_le_sqrt.mpr (by norm_num))
      (by omega)) (lamStep_nn M Y hβ X₀ ht1))
/-- Case 2 learning-rate upper bound under the third singular-value lower bound. -/
theorem lr_ub2_case2_le (hβ₀ : 0 < β₀) {α₀ : ℝ} :
    let D := -(1 / 2 : ℝ) * (thetaProd lambdaBar (L - 1)) ^ 2 * lambdaStep M Y β X₀ T *
        sumLambda M Y β X₀ (T - 1) + (thetaProd lambdaBar L) ^ 2 *
        (lambdaStep M Y β X₀ T + delta2 M Y β X₀ lambdaBar L T) * sumInvLambdaSq lambdaBar L *
        sumLambda M Y β X₀ T
    (0 < D) → ((β ^ 3 / (4 * β₀ ^ 2)) * (delta4 M Y β X₀ lambdaBar L T)⁻¹ ^ 2 * D ≤ α₀ ^ 2) →
    (1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2) * (delta4 M Y β X₀ lambdaBar L T)⁻¹ ^ 2 * α₀⁻¹ ^ 2 ≤
      (β * D)⁻¹ := by
  intro D hD hα; have := (delta4_pos M Y β X₀ lambdaBar L T).ne'
  refine (mul_le_mul_of_nonneg_left (inv_pow α₀ 2 ▸ inv_anti₀ (by positivity) hα)
    (by positivity)).trans_eq (by have := hβ.ne'; have := hβ₀.ne'; have := hD.ne'; field_simp)
section UpperLambda
variable (hlb_nn : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ lambdaBar ℓ)
variable (hmax : ∀ ℓ ∈ Finset.Icc 1 L, lambdaBar ℓ ≤ lambdaMax)
include hlb_nn hmax
/-- Exponential upper bound on $\delta_{4,\mathrm{rep}}^{-2}$. -/
theorem repDelta4_inv_sq_le_of_lambdaMax : (repDelta4 M Y β X₀ lambdaBar L T)⁻¹ ^ 2 ≤
    16 * Real.exp (2 * repGradBound M Y β X₀ T * lambdaMax ^ L) := by
  rw [repDelta4_def, mul_assoc]; have hg := repGradBound_nonneg M Y hβ X₀ T
  exact sigmoid_inv_sq_le (mul_nonneg hg (thetaProd_nonneg hlb_nn))
    (mul_le_mul_of_nonneg_left (thetaProd_le_pow_of_le lambdaBar hlb_nn hmax) hg)
/-- Exponential upper bound on $\delta_4^{-2}$. -/
theorem delta4_inv_sq_le_of_lambdaMax (hT : 1 ≤ T) : (delta4 M Y β X₀ lambdaBar L T)⁻¹ ^ 2 ≤
    16 * Real.exp (2 * delta3 M Y β X₀ T * lambdaMax ^ L) := by
  rw [delta4_def, mul_assoc]; have hd3 := delta3_nn M Y hβ X₀ hT
  exact sigmoid_inv_sq_le (mul_nonneg hd3 (thetaProd_nonneg hlb_nn))
    (mul_le_mul_of_nonneg_left (thetaProd_le_pow_of_le lambdaBar hlb_nn hmax) hd3)
/-- Upper bound on $\delta_{1,\mathrm{rep}}^T$ in terms of $\bar{\lambda}_{\max}$. -/
theorem repDelta1_le_of_lambdaMax : repDelta1 M Y β X₀ lambdaBar L T ≤
    (T : ℝ) * (Real.sqrt 2 + (1 + β) / 2 * lambdaMax ^ L * repPhiStep M Y β X₀ T) ^ (T - 1) *
      repLambdaStep M Y β X₀ T := by
  have hth := thetaProd_le_pow_of_le lambdaBar hlb_nn hmax; have htn := thetaProd_nonneg hlb_nn
  have hpm : ∀ {a c : ℕ}, a ≤ c → repPhiStep M Y β X₀ a ≤ repPhiStep M Y β X₀ c := fun h ↦ by
    rw [repPhiStep_def,
      repPhiStep_def]; linarith [repXBound_mono M Y hβ X₀ (Nat.sub_le_sub_right h 1)]
  rw [repDelta1_def]
  refine sum_prod_bound ?_ le_rfl (fun j hj ↦ ⟨by have := repPhiStep_nonneg M Y hβ X₀ j; positivity,
    by have := repPhiStep_nonneg M Y hβ X₀ j; have := htn.trans hth
       have := hpm (Finset.mem_Icc.mp hj).2; gcongr⟩) (fun s hs ↦ ⟨repLambdaStep_nonneg M Y hβ X₀ s,
    by rw [repLambdaStep_def, repLambdaStep_def, repGradBound_def, repGradBound_def]
       have hT := (Finset.mem_Icc.mp hs).2; have := repGradBound_nonneg M Y hβ X₀ s
       have := repPhiStep_nonneg M Y hβ X₀ T; have := hpm hT
       have := repXBound_mono M Y hβ X₀ (Nat.sub_le_sub_right hT 1); gcongr⟩)
  linarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2), mul_nonneg (mul_nonneg
    (by linarith : 0 ≤ (1 + β) / 2) (htn.trans hth)) (repPhiStep_nonneg M Y hβ X₀ T)]
/-- Upper bound on the unrolled error accumulation term $\delta_2$. -/
theorem delta2_le_of_lambdaMax (hT : 1 ≤ T) : delta2 M Y β X₀ lambdaBar L T ≤
    ((T - 1 : ℕ) : ℝ) * (1 + (1 + β) / 2 * lambdaMax ^ L * phiStep M Y β X₀ T) ^ (T - 1) *
      lambdaStep M Y β X₀ T := by
  have hth := thetaProd_le_pow_of_le lambdaBar hlb_nn hmax; have htn := thetaProd_nonneg hlb_nn
  have hpm : ∀ {a c : ℕ}, a ≤ c → phiStep M Y β X₀ a ≤ phiStep M Y β X₀ c := fun {a c} h ↦ by
    rw [phiStep_def, phiStep_def]; have : (a : ℝ) ≤ c := (by exact_mod_cast h); gcongr
  rw [delta2_def]; refine sum_prod_bound ?_ (Nat.sub_le T 1) (fun j hj ↦
    ⟨by have := phiStep_nn M Y hβ X₀ (Finset.mem_Icc.mp hj).1; positivity,
     by have := phiStep_nn M Y hβ X₀ (Finset.mem_Icc.mp hj).1; have := htn.trans hth
        have := hpm (Finset.mem_Icc.mp hj).2; gcongr⟩) (fun s hs ↦ ?_)
  · have := htn.trans hth; have := phiStep_nn M Y hβ X₀ hT; nlinarith [mul_nonneg (by linarith :
      0 ≤ (1 + β) / 2) (mul_nonneg ‹0 ≤ lambdaMax ^ L› ‹0 ≤ phiStep M Y β X₀ T›)]
  · have hs1 := (Finset.mem_Icc.mp hs).1; have hsT :=
    (Finset.mem_Icc.mp hs).2.trans (Nat.sub_le T 1)
    rw [lambdaStep_eq_phiStep_mul M Y hβ.ne' X₀ s, lambdaStep_eq_phiStep_mul M Y hβ.ne' X₀ T,
      ← delta3_def, ← delta3_def]; have := phiStep_nn M Y hβ X₀ hs1; have := delta3_nn M Y hβ X₀ hs1
    have := phiStep_nn M Y hβ X₀ hT; have := hpm hsT; have : (s : ℝ) ≤ T := (by exact_mod_cast hsT)
    exact ⟨by positivity, by gcongr; rw [delta3_def, delta3_def]; gcongr⟩
/-- Upper bound on `asymErrorCoeff` in terms of $\bar{\lambda}_{\max}$. -/
theorem asymErrorCoeff_le_of_lambdaMax : asymErrorCoeff M Y β X₀ lambdaBar L T ≤
    (1 / 4 : ℝ) * β * Real.sqrt β * lambdaMax ^ (4 * (L - 1)) *
      (repLambdaStep M Y β X₀ T) ^ 2 * repGradBound M Y β X₀ T * repSumLambda M Y β X₀ T := by
  rw [asymErrorCoeff_def]
  have h4 : (thetaProd lambdaBar (L - 1)) ^ 4 ≤ lambdaMax ^ (4 * (L - 1)) :=
    (pow_le_pow_left₀ (thetaProd_nonneg fun ℓ hℓ ↦ hlb_nn ℓ (mem_Icc_pred hℓ))
      (thetaProd_le_pow_of_le lambdaBar (fun ℓ hℓ ↦ hlb_nn ℓ (mem_Icc_pred hℓ))
        (fun ℓ hℓ ↦ hmax ℓ (mem_Icc_pred hℓ))) 4).trans_eq (by rw [← pow_mul, mul_comm])
  have := repGradBound_nonneg M Y hβ X₀ T; have := repSumLambda_nonneg M Y hβ X₀ T; gcongr
/-- Case 1 learning-rate upper bound under the fourth singular-value lower bound. -/
theorem lr_ub2_case1_le (hβ₀ : 0 < β₀) (hT : 1 ≤ T) {α₀ : ℝ} (hz2 : 0 < zeta2 M Y β X₀ T)
    (hα : 8 * (1 + β) * zeta2 M Y β X₀ T ≤ α₀) :
    (1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2) * (delta4 M Y β X₀ lambdaBar L T)⁻¹ ^ 2 * α₀⁻¹ ^ 2 ≤
      (β ^ 2 / (16 * β₀ ^ 2 * (1 + β) ^ 2)) *
        Real.exp (2 * delta3 M Y β X₀ T * lambdaMax ^ L) * (zeta2 M Y β X₀ T)⁻¹ ^ 2 :=
  (lr_ub2_case1_aux hβ (by positivity : 0 ≤ (1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2)) hz2
    (delta4_inv_sq_le_of_lambdaMax M Y hβ X₀ lambdaBar hlb_nn hmax hT) hα).trans_eq
    (by have : 1 + β ≠ 0 := (by linarith); have := hβ₀.ne'; field_simp; ring)
/-- Repaired Case 1 bound for `c_desc⁻¹` in `linear_convergence`. -/
theorem rep_lr_ub2_case1_le (hβ₀ : 0 < β₀) {α₀ γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hx : 0 < repXBound M Y β X₀ (T - 1)) (hα : 8 * (1 + β) * repXBound M Y β X₀ (T - 1) ≤ α₀) :
    ((1 / 2 : ℝ) * symmDescCoeff M Y β β₀ X₀ lambdaBar L T α₀ γ₀)⁻¹ ≤
      (β ^ 2 / (β₀ * γ₀ ^ 2 * (1 + β) ^ 2)) * Real.exp (2 * repGradBound M Y β X₀ T *
        lambdaMax ^ L) * (repXBound M Y β X₀ (T - 1))⁻¹ ^ 2 := by
  have hαp : 0 < α₀ := (by positivity : 0 < 8 * (1 + β) * repXBound M Y β X₀ (T - 1)).trans_le hα
  rw [show ((1 / 2 : ℝ) * symmDescCoeff M Y β β₀ X₀ lambdaBar L T α₀ γ₀)⁻¹ =
    (4 * β ^ 2 / (β₀ * γ₀ ^ 2)) * (repDelta4 M Y β X₀ lambdaBar L T)⁻¹ ^ 2 * α₀⁻¹ ^ 2 by
      rw [symmDescCoeff_def]; have := (repDelta4_pos M Y β X₀ lambdaBar L T).ne'
      have := hβ.ne'; have := hβ₀.ne'; have := hαp.ne'; have := hγ₀.ne'; field_simp; ring]
  exact (lr_ub2_case1_aux hβ (by positivity : 0 ≤ 4 * β ^ 2 / (β₀ * γ₀ ^ 2)) hx
    (repDelta4_inv_sq_le_of_lambdaMax M Y hβ X₀ lambdaBar hlb_nn hmax) hα).trans_eq
    (by have : 1 + β ≠ 0 := (by linarith); have := hβ₀.ne'; have := hγ₀.ne'; field_simp)
/-- Repaired Case 4 bound for `c_desc⁻¹` in `linear_convergence`. -/
theorem rep_lr_ub2_case4_le (hβ₀ : 0 < β₀) {α₀ γ₀ res₀ : ℝ} (hα₀ : 0 < α₀) (hγ₀ : 0 < γ₀) :
    let c_desc := (1 / 2 : ℝ) * symmDescCoeff M Y β β₀ X₀ lambdaBar L T α₀ γ₀
    let B_W := weightStepSumFactor M Y β X₀ lambdaBar L T res₀ c_desc
    let th := thetaProd lambdaBar L; let thp := thetaProd lambdaBar (L - 1)
    let A := ((1 / 2 : ℝ) * (1 + β) * repDelta1 M Y β X₀ lambdaBar L (T - 1) * th *
        sumInvLambdaSq lambdaBar L + repGradBound M Y β X₀ T * sumInvLambdaSqPred lambdaBar L) *
      thp * Real.sqrt β * th * repSumLambda M Y β X₀ T * res₀
    (0 < A) → ((1 + β) * thp * ((1 / 2 : ℝ) * repDelta1 M Y β X₀ lambdaBar L (T - 1) * th *
        (B_W * sumInvLambdaSq lambdaBar L)) +
      repGradBound M Y β X₀ T * thp * (B_W * sumInvLambdaSqPred lambdaBar L) ≤ (1 / 2 : ℝ) * α₀) →
    c_desc⁻¹ ≤ (16 * β ^ 2 / (β₀ * γ₀ ^ 2)) ^ (1 / 3 : ℝ) *
      Real.exp ((2 / 3 : ℝ) * (repGradBound M Y β X₀ T * lambdaMax ^ L)) * A ^ (-(2 / 3 : ℝ)) := by
  intro c_desc B_W th thp A hA h3; set D := repDelta4 M Y β X₀ lambdaBar L T
  have hd4 := repDelta4_pos M Y β X₀ lambdaBar L T
  have hc : 0 < c_desc :=
    mul_pos (by norm_num) (symmDescCoeff_pos M Y hβ hβ₀ X₀ lambdaBar L T hα₀ hγ₀)
  have h2A : 2 * A ≤ c_desc * α₀ := by
    have hdiv : A / c_desc ≤ (1 / 2 : ℝ) * α₀ :=
      (le_of_eq (by dsimp only [A, B_W, th, thp]; rw [weightStepSumFactor_def]; ring)).trans h3
    linarith [(div_le_iff₀ hc).mp hdiv]
  have hcube : (β₀ / β ^ 2) * D ^ 2 * γ₀ ^ 2 * A ^ 2 ≤ c_desc ^ 3 :=
    le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left (show 4 * A ^ 2 ≤ c_desc ^ 2 * α₀ ^ 2
      by linarith [pow_le_pow_left₀ (by positivity) h2A 2]) (by positivity : 0 ≤ (1 / 4 : ℝ) *
      (β₀ / β ^ 2) * D ^ 2 * γ₀ ^ 2)).trans_eq (by dsimp only [c_desc, D]; rw [symmDescCoeff_def]
                                                   ring))
  refine cube_root_case4 (inv_nonneg.mpr hc.le) (by positivity) hA ?_
  have h1 : c_desc⁻¹ ^ 3 ≤ (β ^ 2 / (β₀ * γ₀ ^ 2)) * D⁻¹ ^ 2 * A⁻¹ ^ 2 := by
    refine (inv_pow c_desc 3 ▸ inv_anti₀ (by positivity) hcube).trans_eq ?_
    have := hβ.ne'; have := hβ₀.ne'; have := hγ₀.ne'; have := hd4.ne'; have := hA.ne'; field_simp
  refine h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (repDelta4_inv_sq_le_of_lambdaMax M Y hβ X₀ lambdaBar hlb_nn hmax) (by positivity))
    (sq_nonneg _)).trans_eq (by rw [mul_assoc (2 : ℝ)]; ring))
end UpperLambda

section BothLambda
variable (hlb_min : 0 < lambdaMin) (hmin : ∀ ℓ ∈ Finset.Icc 1 L, lambdaMin ≤ lambdaBar ℓ)
variable (hmax : ∀ ℓ ∈ Finset.Icc 1 L, lambdaBar ℓ ≤ lambdaMax)
include hlb_min hmin hmax
/-- Upper bound on `quadStepErrCoeff` scaling as $\bar{\lambda}_{\max}^{4L}L^2$. -/
theorem quadStepErrCoeff_le_of_lambdaMax : quadStepErrCoeff M Y β X₀ lambdaBar L T ≤
    (β ^ 2 / 16) * (repDelta1 M Y β X₀ lambdaBar L T) ^ 2 * (repSumLambda M Y β X₀ T) ^ 2 *
      (lambdaMax ^ (2 * L) * ((L : ℝ) / lambdaMin ^ 2)) ^ 2 := by
  rw [quadStepErrCoeff_def]; have hnn := lam_nn lambdaBar hlb_min hmin
  have hsq : thetaProd lambdaBar L ^ 2 ≤ lambdaMax ^ (2 * L) :=
    (pow_le_pow_left₀ (thetaProd_nonneg hnn) (thetaProd_le_pow_of_le lambdaBar hnn hmax)
      2).trans_eq (by rw [← pow_mul, mul_comm])
  have := sumInvLambdaSq_le_div_of_le lambdaBar hlb_min hmin
  have := sumInvLambdaSq_nonneg lambdaBar L; have := Even.pow_nonneg (even_two_mul L) lambdaMax
  gcongr
/-- Sufficient condition for the repaired first learning-rate upper bound. -/
theorem repaired_lr_ub1_of_lambdaBounds (hβ₀ : 0 < β₀) {α₀ γ₀ res₀ η : ℝ} (hres₀ : 0 ≤ res₀)
    (hη : 0 ≤ η) (hη_ub : ((β ^ 2 / 16) * (repDelta1 M Y β X₀ lambdaBar L T) ^ 2 *
        (repSumLambda M Y β X₀ T) ^ 2 * (lambdaMax ^ (2 * L) * ((L : ℝ) / lambdaMin ^ 2)) ^ 2 +
        (1 / 4 : ℝ) * β * Real.sqrt β * lambdaMax ^ (4 * (L - 1)) * (repLambdaStep M Y β X₀ T) ^ 2 *
          repGradBound M Y β X₀ T * repSumLambda M Y β X₀ T * res₀) * η ≤ (1 / 128 : ℝ) *
        (β₀ / β ^ 2) * Real.exp (-2 * repGradBound M Y β X₀ T * lambdaMax ^ L) * α₀ ^ 2 * γ₀ ^ 2) :
    (quadStepErrCoeff M Y β X₀ lambdaBar L T + asymErrorCoeff M Y β X₀ lambdaBar L T * res₀) * η ≤
      (1 / 4 : ℝ) * symmDescCoeff M Y β β₀ X₀ lambdaBar L T α₀ γ₀ := by
  have hnn := lam_nn lambdaBar hlb_min hmin
  have := quadStepErrCoeff_le_of_lambdaMax (T := T) M Y hβ X₀ lambdaBar hlb_min hmin hmax
  have := asymErrorCoeff_le_of_lambdaMax (T := T) M Y hβ X₀ lambdaBar hnn hmax
  have hd4_sq : (1 / 16 : ℝ) * Real.exp (-2 * repGradBound M Y β X₀ T * lambdaMax ^ L) ≤
      (repDelta4 M Y β X₀ lambdaBar L T) ^ 2 := by
    have := repDelta4_pos M Y β X₀ lambdaBar L T
    refine ((inv_anti₀ (by positivity) (repDelta4_inv_sq_le_of_lambdaMax (T := T) M Y hβ X₀
      lambdaBar hnn hmax)).trans_eq (by rw [inv_pow, inv_inv])).trans_eq' ?_
    rw [mul_inv, show (16 : ℝ)⁻¹ = 1 / 16 by norm_num, ← Real.exp_neg]; congr 2; ring
  refine (by gcongr : (quadStepErrCoeff M Y β X₀ lambdaBar L T +
    asymErrorCoeff M Y β X₀ lambdaBar L T * res₀) * η ≤ _).trans (hη_ub.trans ?_)
  rw [symmDescCoeff_def]; linarith [mul_le_mul_of_nonneg_left hd4_sq
    (by positivity : 0 ≤ (1 / 8 : ℝ) * (β₀ / β ^ 2) * α₀ ^ 2 * γ₀ ^ 2)]
/-- At $T = 1$, the repaired first learning-rate condition has zero $\sqrt{2}$ factor. -/
theorem repaired_lr_ub1_T1_of_lambdaBounds (hβ₀ : 0 < β₀) {α₀ γ₀ res₀ η : ℝ} (hres₀ : 0 ≤ res₀)
    (hη : 0 ≤ η) (hη_ub : ((β ^ 2 / 16) * (lambdaStep M Y β X₀ 1) ^ 4 *
        (lambdaMax ^ (2 * L) * ((L : ℝ) / lambdaMin ^ 2)) ^ 2 +
        (1 / 4 : ℝ) * β * Real.sqrt β * lambdaMax ^ (4 * (L - 1)) * (lambdaStep M Y β X₀ 1) ^ 3 *
          delta3 M Y β X₀ 1 * res₀) * η ≤ (1 / 128 : ℝ) * (β₀ / β ^ 2) *
        Real.exp (-2 * delta3 M Y β X₀ 1 * lambdaMax ^ L) * α₀ ^ 2 * γ₀ ^ 2) :
    (quadStepErrCoeff M Y β X₀ lambdaBar L 1 + asymErrorCoeff M Y β X₀ lambdaBar L 1 * res₀) * η ≤
      (1 / 4 : ℝ) * symmDescCoeff M Y β β₀ X₀ lambdaBar L 1 α₀ γ₀ := by
  refine repaired_lr_ub1_of_lambdaBounds M Y hβ X₀ lambdaBar hlb_min hmin hmax hβ₀ hres₀ hη ?_
  rw [repDelta1_one M Y hβ.ne' X₀, repSumLambda_one M Y hβ.ne' X₀,
    repLambdaStep_one M Y hβ.ne' X₀, repGradBound_one, sumLambda_def]
  simp only [Finset.Icc_self, Finset.sum_singleton]; convert hη_ub using 2; ring
/-- Scaling bound for the first learning-rate upper bound. -/
theorem paper_lr_ub1_le_of_lambdaBounds (hL : 1 ≤ L) (hT : 1 ≤ T) {d2Lo : ℝ}
    (hsl : 0 < sumLambda M Y β X₀ T) (hd2_lo : 0 ≤ d2Lo)
    (hd2_le : d2Lo ≤ delta2 M Y β X₀ lambdaBar L T) :
    let d2Hi := ((T - 1 : ℕ) : ℝ) *
      (1 + (1 + β) / 2 * lambdaMax ^ L * phiStep M Y β X₀ T) ^ (T - 1) * lambdaStep M Y β X₀ T
    (8 / β) * (delta2 M Y β X₀ lambdaBar L T + lambdaStep M Y β X₀ T) *
        (delta2 M Y β X₀ lambdaBar L T + thetaProd lambdaBar L * sumLambda M Y β X₀ T *
          sumInvLambdaSq lambdaBar L)⁻¹ * (sumLambda M Y β X₀ T)⁻¹ ^ 2 ≤
      (8 / β) * (d2Hi + lambdaStep M Y β X₀ T) * (d2Lo + lambdaMin ^ L * sumLambda M Y β X₀ T *
        ((L : ℝ) / lambdaMax ^ 2))⁻¹ * (sumLambda M Y β X₀ T)⁻¹ ^ 2 := by
  dsimp only; have hp := lam_pos lambdaBar hlb_min hmin; have hnn := lam_nn lambdaBar hlb_min hmin
  have : 0 < lambdaMax := (hp 1 (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩)).trans_le
    (hmax 1 (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩))
  have : (0 : ℝ) < L := (by exact_mod_cast (by omega : 0 < L))
  have := delta2_le_of_lambdaMax M Y hβ X₀ lambdaBar hnn hmax hT
  have := pow_le_thetaProd_of_le lambdaBar hlb_min.le hmin
  have := div_le_sumInvLambdaSq_of_le lambdaBar hp hmax
  have := lamStep_nn M Y hβ X₀ hT; have := hd2_lo.trans hd2_le; have := thetaProd_nonneg hnn
  have := sumInvLambdaSq_nonneg lambdaBar L; have := phiStep_nn M Y hβ X₀ hT; gcongr
/-- Repaired Case 2 bound for `c_desc⁻¹` in `linear_convergence`. -/
theorem rep_lr_ub2_case2_le {α₀ γ₀ : ℝ}
    (hlin : linStepErrCoeff M Y β X₀ lambdaBar L T ≤
      (1 / 4 : ℝ) * symmDescCoeff M Y β β₀ X₀ lambdaBar L T α₀ γ₀) :
    let lo := β * (repDelta2 M Y β X₀ lambdaBar L T * (lambdaMin ^ (2 * L) *
          ((L : ℝ) / lambdaMax ^ 2)) + repLambdaStep M Y β X₀ T * (lambdaMin ^ (2 * L) *
          (((L - 1 : ℕ) : ℝ) / lambdaMax ^ 2))) * repSumLambda M Y β X₀ T +
      β * lambdaMin ^ (2 * (L - 1)) * repLambdaStep M Y β X₀ T * repSumLambdaPred M Y β X₀ T
    (0 < lo) → ((1 / 2 : ℝ) * symmDescCoeff M Y β β₀ X₀ lambdaBar L T α₀ γ₀)⁻¹ ≤ lo⁻¹ := by
  dsimp only; intro hlo; have hp := lam_pos lambdaBar hlb_min hmin
  have := pow2_le_thetaProd_sq lambdaBar hlb_min.le hmin
  have := pow2_le_thetaProd_sq lambdaBar hlb_min.le fun ℓ hℓ ↦ hmin ℓ (mem_Icc_pred hℓ)
  have := div_le_sumInvLambdaSq_of_le lambdaBar hp hmax
  have hs2 : ((L - 1 : ℕ) : ℝ) / lambdaMax ^ 2 ≤ sumInvLambdaSqPred lambdaBar L := by
    simpa [sumInvLambdaSqPred_def, sumInvLambdaSq_def] using div_le_sumInvLambdaSq_of_le lambdaBar
      (fun ℓ hℓ ↦ hp ℓ (mem_Icc_pred hℓ)) (fun ℓ hℓ ↦ hmax ℓ (mem_Icc_pred hℓ))
  refine inv_anti₀ hlo (le_trans ?_ (by linarith : 2 * linStepErrCoeff M Y β X₀ lambdaBar L T ≤ _))
  have := repDelta2_nonneg M Y hβ X₀ (lam_nn lambdaBar hlb_min hmin) T
  have := repLambdaStep_nonneg M Y hβ X₀ T; have := repSumLambda_nonneg M Y hβ X₀ T
  have := repSumLambdaPred_nonneg M Y hβ X₀ T; have := sumInvLambdaSq_nonneg lambdaBar L
  have := sumInvLambdaSqPred_nonneg lambdaBar L
  refine (by gcongr : _ ≤ β * (repDelta2 M Y β X₀ lambdaBar L T * (thetaProd lambdaBar L ^ 2 *
    sumInvLambdaSq lambdaBar L) + repLambdaStep M Y β X₀ T * (thetaProd lambdaBar L ^ 2 *
    sumInvLambdaSqPred lambdaBar L)) * repSumLambda M Y β X₀ T + β * thetaProd lambdaBar (L - 1) ^ 2
    * repLambdaStep M Y β X₀ T * repSumLambdaPred M Y β X₀ T).trans_eq ?_
  rw [linStepErrCoeff_def]; ring
/-- Case 3 learning-rate upper bound under the first singular-value lower bound. -/
theorem lr_ub2_case3_le (hβ₀ : 0 < β₀) (C : ℕ → ℝ) {ℓ : ℕ} {α₀ : ℝ} (hℓ : ℓ ∈ Finset.Icc 1 L)
    (hCℓ : 0 < C ℓ) (hz1 : 0 < zeta1 Y β X₀ T) (hsl : 0 < sumLambda M Y β X₀ T)
    (hα : (thetaProd lambdaBar L / (C ℓ * lambdaBar ℓ)) * (β ^ 2 * Real.sqrt β / (8 * β₀ ^ 2)) *
        (delta4 M Y β X₀ lambdaBar L T)⁻¹ ^ 2 * zeta1 Y β X₀ T * sumLambda M Y β X₀ T ≤ α₀ ^ 2) :
    (1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2) * (delta4 M Y β X₀ lambdaBar L T)⁻¹ ^ 2 * α₀⁻¹ ^ 2 ≤
      (2 * C ℓ * lambdaMax) /
        (Real.sqrt β * lambdaMin ^ L * zeta1 Y β X₀ T * sumLambda M Y β X₀ T) := by
  have hp := lam_pos lambdaBar hlb_min hmin; have hth := thetaProd_pos hp
  have hd4 := delta4_pos M Y β X₀ lambdaBar L T; have hl := hp ℓ hℓ
  have h1 : (1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2) * (delta4 M Y β X₀ lambdaBar L T)⁻¹ ^ 2 * α₀⁻¹ ^ 2 ≤
      (2 * C ℓ * lambdaBar ℓ) / (Real.sqrt β * thetaProd lambdaBar L * zeta1 Y β X₀ T *
        sumLambda M Y β X₀ T) := (mul_le_mul_of_nonneg_left (inv_pow α₀ 2 ▸
    inv_anti₀ (by positivity) hα) (by positivity)).trans_eq (by
    have := hβ.ne'; have := (Real.sqrt_pos.mpr hβ).ne'; have := hβ₀.ne'; have := hd4.ne'
    have := hth.ne'; have := hCℓ.ne'; have := hl.ne'; have := hz1.ne'; have := hsl.ne'
    field_simp; ring)
  have := pow_le_thetaProd_of_le lambdaBar hlb_min.le hmin; have := hmax ℓ hℓ
  have := hl.trans_le (hmax ℓ hℓ); exact h1.trans (by gcongr)
/-- Repaired Case 3 bound for `c_desc⁻¹` in `linear_convergence`. -/
theorem rep_lr_ub2_case3_le (C : ℕ → ℝ) {ℓ : ℕ} {res₀ c_desc : ℝ} (hℓ : ℓ ∈ Finset.Icc 1 L)
    (hCℓ : 0 < C ℓ) (hres₀ : 0 < res₀) (hsl : 0 < repSumLambda M Y β X₀ T) (hc : 0 < c_desc)
    (hbw : weightStepSumFactor M Y β X₀ lambdaBar L T res₀ c_desc / lambdaBar ℓ ≤ C ℓ) :
    c_desc⁻¹ ≤ (C ℓ * lambdaMax) /
      (Real.sqrt β * lambdaMin ^ L * repSumLambda M Y β X₀ T * res₀) := by
  have hl := hlb_min.trans_le (hmin ℓ hℓ); rw [weightStepSumFactor_def, div_div] at hbw
  have hb' := ((div_le_iff₀ (mul_pos hc hl)).mp hbw).trans_eq (by ring :
    C ℓ * (c_desc * lambdaBar ℓ) = c_desc * (C ℓ * lambdaBar ℓ))
  have := pow_le_thetaProd_of_le lambdaBar hlb_min.le hmin; have := hmax ℓ hℓ
  have hs : Real.sqrt β * lambdaMin ^ L * repSumLambda M Y β X₀ T * res₀ ≤
      c_desc * (C ℓ * lambdaMax) := (by gcongr : _ ≤ Real.sqrt β * thetaProd lambdaBar L *
    repSumLambda M Y β X₀ T * res₀).trans (hb'.trans (by gcongr))
  rw [inv_eq_one_div, div_le_div_iff₀ hc (by positivity)]; linarith
/-- Case 4 learning-rate upper bound under the second singular-value lower bound. -/
theorem lr_ub2_case4_le (hβ₀ : 0 < β₀) (hL : 1 ≤ L) (hT : 1 ≤ T) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hz1 : 0 < zeta1 Y β X₀ T) (hz2 : 0 < zeta2 M Y β X₀ T) (hsl : 0 < sumLambda M Y β X₀ T)
    (hα : ((1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2)) * (delta4 M Y β X₀ lambdaBar L T)⁻¹ ^ 2 *
        thetaProd lambdaBar L * thetaProd lambdaBar (L - 1) * zeta1 Y β X₀ T * zeta2 M Y β X₀ T *
        sumInvLambdaSq lambdaBar L * sumLambda M Y β X₀ T ≤ α₀ ^ 3) :
    (1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2) * (delta4 M Y β X₀ lambdaBar L T)⁻¹ ^ 2 * α₀⁻¹ ^ 2 ≤
      ((1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2) ^ 3 * ((1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2))⁻¹ ^ 2) ^
          (1 / 3 : ℝ) * Real.exp ((2 / 3 : ℝ) * (delta3 M Y β X₀ T * lambdaMax ^ L)) *
        (lambdaMin ^ (2 * L - 1) * ((L : ℝ) / lambdaMax ^ 2) * zeta1 Y β X₀ T *
          zeta2 M Y β X₀ T * sumLambda M Y β X₀ T) ^ (-(2 / 3 : ℝ)) := by
  set K := (1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2); set D := delta4 M Y β X₀ lambdaBar L T
  set Plo := lambdaMin ^ (2 * L - 1) * ((L : ℝ) / lambdaMax ^ 2) * zeta1 Y β X₀ T *
    zeta2 M Y β X₀ T * sumLambda M Y β X₀ T
  have hp := lam_pos lambdaBar hlb_min hmin; have hnn := lam_nn lambdaBar hlb_min hmin
  have : (0 : ℝ) < L := (by exact_mod_cast (by omega : 0 < L))
  have : 0 < lambdaMax := (hp 1 (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩)).trans_le
    (hmax 1 (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩))
  have hK : 0 < K := (by positivity); have hD := delta4_pos M Y β X₀ lambdaBar L T
  have hPlo : 0 < Plo := (by positivity)
  have hα_lo : K * D⁻¹ ^ 2 * Plo ≤ α₀ ^ 3 := by
    have hth : lambdaMin ^ (2 * L - 1) ≤ thetaProd lambdaBar L * thetaProd lambdaBar (L - 1) := by
      rw [show 2 * L - 1 = L + (L - 1) by omega, pow_add]
      exact mul_le_mul (pow_le_thetaProd_of_le lambdaBar hlb_min.le hmin)
        (pow_le_thetaProd_of_le lambdaBar hlb_min.le fun ℓ hℓ ↦ hmin ℓ (mem_Icc_pred hℓ))
        (pow_nonneg hlb_min.le _) (thetaProd_nonneg hnn)
    have := div_le_sumInvLambdaSq_of_le lambdaBar hp hmax
    have := thetaProd_nonneg hnn; have := thetaProd_nonneg fun ℓ hℓ ↦ hnn ℓ (mem_Icc_pred hℓ)
    have hP : Plo ≤ thetaProd lambdaBar L * thetaProd lambdaBar (L - 1) * zeta1 Y β X₀ T *
        zeta2 M Y β X₀ T * sumInvLambdaSq lambdaBar L * sumLambda M Y β X₀ T :=
      (le_of_eq (by dsimp only [Plo]; ring)).trans ((by gcongr : lambdaMin ^ (2 * L - 1) *
        ((L : ℝ) / lambdaMax ^ 2) * (zeta1 Y β X₀ T * zeta2 M Y β X₀ T * sumLambda M Y β X₀ T) ≤
        (thetaProd lambdaBar L * thetaProd lambdaBar (L - 1)) * sumInvLambdaSq lambdaBar L *
        (zeta1 Y β X₀ T * zeta2 M Y β X₀ T * sumLambda M Y β X₀ T)).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left hP (by positivity)).trans (by convert hα using 1; ring)
  refine cube_root_case4 (by positivity) (by positivity) hPlo ?_
  have hcube : (D⁻¹ ^ 2 * α₀⁻¹ ^ 2) ^ 3 ≤ K⁻¹ ^ 2 * D⁻¹ ^ 2 * Plo⁻¹ ^ 2 := by
    refine ((mul_pow _ _ 3).le.trans (mul_le_mul_of_nonneg_left
      ((show (α₀⁻¹ ^ 2) ^ 3 = ((α₀ ^ 3) ^ 2)⁻¹ by rw [inv_pow, inv_pow]; ring) ▸
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hα_lo 2))
      (by positivity))).trans_eq ?_; have := hK.ne'; have := hD.ne'; have := hPlo.ne'; field_simp
  refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left (hcube.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (delta4_inv_sq_le_of_lambdaMax M Y hβ X₀
      lambdaBar hnn hmax hT) (sq_nonneg _)) (sq_nonneg _)))
    (by positivity : 0 ≤ ((1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2)) ^ 3)).trans_eq
    (by rw [mul_assoc (2 : ℝ)]; ring))
end BothLambda
end Section43
/-- Positivity of the repaired combined learning-rate upper bound. -/
theorem learningRateBound_pos {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β β₀ : ℝ} (hβ : 0 < β) (hβ₀ : 0 < β₀)
    (X₀ : EuclideanSpace ℝ (Fin d)) (lambdaBar : ℕ → ℝ) {L T : ℕ}
    (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ) {α₀ γ₀ res₀ : ℝ} (hα₀ : 0 < α₀)
    (hγ₀ : 0 < γ₀) (hres₀ : 0 ≤ res₀) : let symmC := symmDescCoeff M Y β β₀ X₀ lambdaBar L T α₀ γ₀
    0 < min (((1 / 4 : ℝ) * symmC) / (quadStepErrCoeff M Y β X₀ lambdaBar L T +
      asymErrorCoeff M Y β X₀ lambdaBar L T * res₀ + 1)) (1 / (2 * ((1 / 2 : ℝ) * symmC))) := by
  have := symmDescCoeff_pos M Y hβ hβ₀ X₀ lambdaBar L T hα₀ hγ₀
  have := quadStepErrCoeff_nonneg M Y β X₀ lambdaBar L T
  have := asymErrorCoeff_nonneg M Y hβ X₀ (fun ℓ hℓ ↦ (hlb ℓ hℓ).le) T; positivity
end Papers.arxiv_2501_18092

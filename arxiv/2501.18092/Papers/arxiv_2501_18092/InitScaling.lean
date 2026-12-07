module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qingyu Song, Wei Lin, and Hong Xu, "Learning Provably Improves the Convergence of Gradient
Descent", arXiv:2501.18092 (v6), https://arxiv.org/abs/2501.18092v6. Original paper copyright (c)
2025 Qingyu Song, Wei Lin, and Hong Xu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2501_18092.Initialization
public import Papers.arxiv_2501_18092.LinearConvergence

/-!
# Appendix B–C Initialization Scaling and Learning-Rate Branches

Formalizes the auxiliary initialization quantities, polynomial expansions, finite-$e$ sufficiency
bounds, repaired bounded-$\Theta_L$ singular-value scaling, and five learning-rate branches of
Section 5, Appendix B, and Appendix C (`coro:lr_ub_e`) of Qingyu Song, Wei Lin, and Hong Xu,
*"Learning Provably Improves the Convergence of Gradient Descent"* (`arXiv:2501.18092v6`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Under Section 5's unit-perturbation schedule $C_\ell = 1$ (`unitLambdaBar`), the asymptotic claims
`lemma:init_lb1`, `lemma:init_lb2` ($T \ge 2$), `lemma:init_lb3`, and `coro:lr_ub_e` fail for large
$e$ due to super-exponential blowup of $\delta_4^{-2} = \delta_5$ (disproved in
`Papers.arxiv_2501_18092.ErrataInit`). Here we prove exact finite-$e$ sufficiency keeping the
true $\delta_5(e)$ explicit, unconditional large-$e$ scaling under $C_L = c_L e^{-(L-1)}$
(`boundedThetaLambdaBar`), and all five branches of `coro:lr_ub_e` (including the exact
$\delta_5 \delta_5^{-1} = 1$ cancellations in Branches 2 and 4 and unconditional bounded-$\Theta_L$
specializations in Branches 1, 3, and 5).

## Main declarations

* `delta5`, `sourceInitState`, `sourceDelta6`, `repDelta6`, `sourceDelta7`, `delta7`: Appendix B.1
  quantities (verbatim and repaired).
* `unitLambdaBar`, `thetaProd_unitLambdaBar_le`, `sumInvLambdaSq_unitLambdaBar_le`,
  `sumLambda_zero_init_le_cube`, `sumLambda_zero_init_ge_cube`, `init_lb1_poly_eq`,
  `init_lb1_poly_le`, `init_lb2_poly_eq`, `init_lb2_poly_le`: schedule bounds and $X_0 = 0$
  polynomial expansions.
* `init_lb1_suff_of_ge`, `init_lb2_suff_of_ge`, `init_lb3_paper_exponent_rpow`: finite-$e$
  sufficiency with true $\delta_5(e)$ and guarded `lemma:init_lb3` exponent algebra.
* `delta5_boundedThetaLambdaBar_le`, `boundedTheta_init_lb1_hidden_of_large_e`,
  `boundedTheta_init_lb2_of_large_e`: uniform $\delta_5$ cap and unconditional large-$e$ bounds
  under `boundedThetaLambdaBar`.
* `lr_ub_e_branch1_unitLambdaBar`, `lr_ub_e_branch1_boundedTheta`, `lr_ub_e_branch2_of_lb1`,
  `lr_ub_e_branch3_of_lb2`, `lr_ub_e_branch3_boundedTheta`, `lr_ub_e_branch4_of_lb3`,
  `lr_ub_e_branch5_of_lb4`, `lr_ub_e_branch5_boundedTheta`: five learning-rate scaling branches of
  `coro:lr_ub_e` and bounded-$\Theta_L$ specializations.

## Source correspondence

* Appendix B.1 (`sec/appendix.tex`, lines 2468–2478): `delta5`, `sourceInitState`, `sourceDelta6`,
  `repDelta6`, `sourceDelta7`, `delta7`.
* Section 5 (`sec/5_method_init.tex`, lines 7, 25–44) & Appendix B (`sec/appendix.tex`, lines
  2766–3071): `unitLambdaBar`, `init_lb1_poly_eq`, `init_lb2_poly_eq`, `init_lb1_suff_of_ge`,
  `init_lb2_suff_of_ge`, `init_lb3_paper_exponent_rpow`.
* Appendix C (`sec/appendix.tex`, lines 3264–3386, `coro:lr_ub_e`):
  `lr_ub_e_branch1_unitLambdaBar` through `lr_ub_e_branch5_boundedTheta`.
-/

public section

open scoped BigOperators Matrix
namespace Papers.arxiv_2501_18092

/-! ### Section 1: Appendix B.1 Quantities (`delta5`, `delta6`, `delta7`) -/

/-- Inverse squared sigmoid derivative factor
$\delta_5 = \sigma(\dots)^{-2}(1 - \sigma(\dots))^{-2}$ (`sec/appendix.tex`, line 2471). -/
@[expose] noncomputable def delta5 {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (lambdaBar : ℕ → ℝ) (L T : ℕ) : ℝ :=
  (Real.sigmoid ((2 * (T : ℝ) - 1 + (2 * (T : ℝ) - 2) / β) *
      ‖Matrix.toEuclideanLin M.transpose Y‖ * thetaProd lambdaBar L))⁻¹ ^ 2 *
    (1 - Real.sigmoid ((2 * (T : ℝ) - 1 + (2 * (T : ℝ) - 2) / β) *
      ‖Matrix.toEuclideanLin M.transpose Y‖ * thetaProd lambdaBar L))⁻¹ ^ 2

theorem delta5_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (lambdaBar : ℕ → ℝ) (L T : ℕ) :
    delta5 M Y β lambdaBar L T =
      (Real.sigmoid ((2 * (T : ℝ) - 1 + (2 * (T : ℝ) - 2) / β) *
          ‖Matrix.toEuclideanLin M.transpose Y‖ * thetaProd lambdaBar L))⁻¹ ^ 2 *
        (1 - Real.sigmoid ((2 * (T : ℝ) - 1 + (2 * (T : ℝ) - 2) / β) *
          ‖Matrix.toEuclideanLin M.transpose Y‖ * thetaProd lambdaBar L))⁻¹ ^ 2 := by rfl

theorem delta5_eq_inv_delta4_sq {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (lambdaBar : ℕ → ℝ) (L T : ℕ) :
    delta5 M Y β lambdaBar L T = (delta4 M Y β 0 lambdaBar L T)⁻¹ ^ 2 := by
  rw [delta5_def, delta4_def, delta3_def]
  simp only [norm_zero, mul_zero, zero_add]
  rw [mul_inv, mul_pow]

theorem delta5_pos {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (lambdaBar : ℕ → ℝ) (L T : ℕ) :
    0 < delta5 M Y β lambdaBar L T := by
  rw [delta5_eq_inv_delta4_sq]
  have hd := delta4_pos M Y β 0 lambdaBar L T
  positivity

/-- Source sum $\sum_{t=1}^{T-1}(\mathbf{I}-\frac{1}{\beta}\mathbf{M}^\top\mathbf{M})^{T-t}
\mathbf{M}^\top Y$ (`sec/appendix.tex`, lines 2472–2474). -/
@[expose] noncomputable def sourceInitState {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (T : ℕ) : EuclideanSpace ℝ (Fin d) :=
  ∑ t ∈ Finset.Icc 1 (T - 1),
    Matrix.toEuclideanLin ((1 - (1 / β : ℝ) • (M.transpose * M)) ^ (T - t) * M.transpose) Y

theorem sourceInitState_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (T : ℕ) :
    sourceInitState M Y β T =
      ∑ t ∈ Finset.Icc 1 (T - 1), Matrix.toEuclideanLin
        ((1 - (1 / β : ℝ) • (M.transpose * M)) ^ (T - t) * M.transpose) Y := by rfl

/-- Verbatim Appendix B.1 $\delta_6$ using `sourceInitState` (`sec/appendix.tex`, lines 2472–2474).
-/
@[expose] noncomputable def sourceDelta6 {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (T : ℕ) : ℝ :=
  (featureMatrix (sourceInitState M Y β T)
    (leastSquaresGrad M Y (sourceInitState M Y β T))).transpose.minSingularValue

theorem sourceDelta6_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (T : ℕ) :
    sourceDelta6 M Y β T =
      (featureMatrix (sourceInitState M Y β T)
        (leastSquaresGrad M Y (sourceInitState M Y β T))).transpose.minSingularValue := by rfl

/-- Repaired $\delta_6$ evaluated on the true GD state $X_{T-1}^0 = \mathrm{standardGDSeq}(0, T-1)$.
-/
@[expose] noncomputable def repDelta6 {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (T : ℕ) : ℝ :=
  (featureMatrix (standardGDSeq M Y β 0 (T - 1))
    (leastSquaresGrad M Y (standardGDSeq M Y β 0 (T - 1)))).transpose.minSingularValue

theorem repDelta6_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (T : ℕ) :
    repDelta6 M Y β T =
      (featureMatrix (standardGDSeq M Y β 0 (T - 1))
        (leastSquaresGrad M Y (standardGDSeq M Y β 0 (T - 1)))).transpose.minSingularValue := by
  rfl

/-- Verbatim Appendix B.1 $\delta_7$ with exponent $T - t$ (`sec/appendix.tex`, line 2475). -/
@[expose] noncomputable def sourceDelta7 {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (β : ℝ) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.Icc 1 (T - 1),
    (1 - (1 / β : ℝ) • (M.transpose * M)) ^ (T - t)).minSingularValue

theorem sourceDelta7_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ) (β : ℝ) (T : ℕ) :
    sourceDelta7 M β T =
      (∑ t ∈ Finset.Icc 1 (T - 1),
        (1 - (1 / β : ℝ) • (M.transpose * M)) ^ (T - t)).minSingularValue := by rfl

/-- Repaired $\delta_7 = \sigma_{\min}(\mathrm{initResidualCoeffSum}(T))$ matching the true
$T - 1 - t$ sum in `standardGDSeq_zero_init_eq_initResidualCoeffSum`. -/
@[expose] noncomputable def delta7 {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (β : ℝ) (T : ℕ) : ℝ :=
  (initResidualCoeffSum M β T).minSingularValue

theorem delta7_def {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ) (β : ℝ) (T : ℕ) :
    delta7 M β T = (initResidualCoeffSum M β T).minSingularValue := by rfl

/-! ### Section 2: Unit-Perturbation Schedule and Polynomial Bounds -/

/-- Unit-perturbation schedule ($C_\ell = 1$) for the scaled initial weights $e W_0$
(`sec/5_method_init.tex`, lines 7, 25). -/
@[expose] noncomputable def unitLambdaBar {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W₀ : MathL2OWeights hiddenWidth L) (e : ℝ) (ℓ : ℕ) : ℝ :=
  if ℓ < L then e * spectralNorm (W₀.hidden (ℓ - 1)) + 1 else 1

theorem unitLambdaBar_def {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W₀ : MathL2OWeights hiddenWidth L) (e : ℝ) (ℓ : ℕ) :
    unitLambdaBar W₀ e ℓ =
      if ℓ < L then e * spectralNorm (W₀.hidden (ℓ - 1)) + 1 else 1 := by rfl

theorem unitLambdaBar_of_lt {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W₀ : MathL2OWeights hiddenWidth L) (e : ℝ) {ℓ : ℕ} (hℓ : ℓ < L) :
    unitLambdaBar W₀ e ℓ = e * spectralNorm (W₀.hidden (ℓ - 1)) + 1 := by
  rw [unitLambdaBar_def, ite_eq_left_iff.mpr (fun h ↦ absurd hℓ h)]

theorem unitLambdaBar_self {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W₀ : MathL2OWeights hiddenWidth L) (e : ℝ) :
    unitLambdaBar W₀ e L = 1 := by
  rw [unitLambdaBar_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl L))]

theorem unitLambdaBar_ge_one {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W₀ : MathL2OWeights hiddenWidth L) {e : ℝ} (he : 0 ≤ e) (ℓ : ℕ) :
    1 ≤ unitLambdaBar W₀ e ℓ := by
  rw [unitLambdaBar_def]
  split_ifs
  · have := spectralNorm_nonneg (W₀.hidden (ℓ - 1))
    linarith [mul_nonneg he this]
  · exact le_rfl

theorem unitLambdaBar_pos {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W₀ : MathL2OWeights hiddenWidth L) {e : ℝ} (he : 0 ≤ e) (ℓ : ℕ) :
    0 < unitLambdaBar W₀ e ℓ := by
  linarith [unitLambdaBar_ge_one W₀ he ℓ]

theorem thetaProd_unitLambdaBar_pred_eq {hiddenWidth : ℕ → ℕ} {L : ℕ} (hL : 1 ≤ L)
    (W₀ : MathL2OWeights hiddenWidth L) (e : ℝ) :
    thetaProd (unitLambdaBar W₀ e) (L - 1) = thetaProd (unitLambdaBar W₀ e) L := by
  rw [thetaProd_eq_mul_last hL, unitLambdaBar_self, mul_one]

theorem thetaProd_unitLambdaBar_le {hiddenWidth : ℕ → ℕ} {L : ℕ} (hL : 1 ≤ L)
    (W₀ : MathL2OWeights hiddenWidth L) {e : ℝ} (he : 1 ≤ e) :
    thetaProd (unitLambdaBar W₀ e) L ≤
      e ^ (L - 1) * ∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + 1) := by
  rw [← thetaProd_unitLambdaBar_pred_eq hL, thetaProd_def]
  have hfactor : ∀ ℓ ∈ Finset.Icc 1 (L - 1),
      unitLambdaBar W₀ e ℓ ≤ e * (spectralNorm (W₀.hidden (ℓ - 1)) + 1) := by
    intro ℓ hℓ
    have hlt : ℓ < L := by have := (Finset.mem_Icc.mp hℓ).2; omega
    rw [unitLambdaBar_of_lt _ _ hlt]
    linarith
  have hnn : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 ≤ unitLambdaBar W₀ e ℓ := fun ℓ _ ↦
    (unitLambdaBar_pos W₀ (zero_le_one.trans he) ℓ).le
  calc ∏ ℓ ∈ Finset.Icc 1 (L - 1), unitLambdaBar W₀ e ℓ
      ≤ ∏ ℓ ∈ Finset.Icc 1 (L - 1), (e * (spectralNorm (W₀.hidden (ℓ - 1)) + 1)) :=
        Finset.prod_le_prod₀ hnn hfactor
    _ = (∏ _ℓ ∈ Finset.Icc 1 (L - 1), e) *
          ∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + 1) :=
        Finset.prod_mul_distrib
    _ = e ^ (L - 1) * ∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + 1) := by
        rw [Finset.prod_const, Nat.card_Icc]; simp

theorem sumInvLambdaSq_unitLambdaBar_le {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W₀ : MathL2OWeights hiddenWidth L) {e : ℝ} (he : 0 ≤ e) :
    sumInvLambdaSq (unitLambdaBar W₀ e) L ≤ (L : ℝ) := by
  rw [sumInvLambdaSq_def]
  calc ∑ ℓ ∈ Finset.Icc 1 L, (unitLambdaBar W₀ e ℓ)⁻¹ ^ 2
      ≤ ∑ _ℓ ∈ Finset.Icc 1 L, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun ℓ _ ↦ ?_)
        have h1 : (unitLambdaBar W₀ e ℓ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (unitLambdaBar_ge_one _ he ℓ)
        have h0 : 0 ≤ (unitLambdaBar W₀ e ℓ)⁻¹ := inv_nonneg.mpr (unitLambdaBar_pos _ he ℓ).le
        exact pow_le_one₀ h0 h1
    _ = (L : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; simp

theorem lambdaStep_nonneg {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) (X₀ : EuclideanSpace ℝ (Fin d))
    {j : ℕ} (hj : 1 ≤ j) : 0 ≤ lambdaStep M Y β X₀ j := by
  rw [lambdaStep_eq_phiStep_mul M Y hβ.ne' X₀ j, phiStep_def]
  have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have h1 : 0 ≤ (2 * (j : ℝ) - 1) / β := div_nonneg (by linarith) hβ.le
  have h2 : 0 ≤ 1 + β := by linarith
  have h3 : 0 ≤ 2 * (j : ℝ) - 1 + (2 * (j : ℝ) - 2) / β := by
    have ha : 0 ≤ 2 * (j : ℝ) - 1 := by linarith
    have hb : 0 ≤ (2 * (j : ℝ) - 2) / β := div_nonneg (by linarith) hβ.le
    linarith
  positivity

theorem sumLambda_nonneg {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) (X₀ : EuclideanSpace ℝ (Fin d))
    (T : ℕ) : 0 ≤ sumLambda M Y β X₀ T := by
  rw [sumLambda_def]
  exact Finset.sum_nonneg (fun j hj ↦ lambdaStep_nonneg M Y hβ X₀ (Finset.mem_Icc.mp hj).1)

theorem lambdaStep_le_sumLambda {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) (X₀ : EuclideanSpace ℝ (Fin d))
    {T : ℕ} (hT : 1 ≤ T) : lambdaStep M Y β X₀ T ≤ sumLambda M Y β X₀ T := by
  rw [sumLambda_def]
  exact Finset.single_le_sum (fun j hj ↦ lambdaStep_nonneg M Y hβ X₀ (Finset.mem_Icc.mp hj).1)
    (Finset.mem_Icc.mpr ⟨hT, le_rfl⟩)

theorem sumLambda_zero_init_le_cube {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) (T : ℕ) :
    sumLambda M Y β 0 T ≤
      (4 * (β + 1) / (3 * β ^ 2) * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) * (T : ℝ) ^ 3 := by
  rw [sumLambda_zero_init M Y hβ.ne' T]
  have h1 : 0 ≤ (1 / β ^ 2 * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) * (T : ℝ) ^ 2 := by
    positivity
  have h2 : 0 ≤ ((β + 1) / (3 * β ^ 2) * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) * (T : ℝ) := by
    have : 0 ≤ β + 1 := by linarith
    positivity
  linarith

theorem sumLambda_zero_init_ge_cube {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) :
    (2 / (3 * β) * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) * (T : ℝ) ^ 3 ≤
      sumLambda M Y β 0 T := by
  rw [sumLambda_zero_init M Y hβ.ne' T]
  have hβ_ne : β ≠ 0 := hβ.ne'
  by_cases hT1 : T = 1
  · subst hT1
    have heq : (4 * (β + 1) / (3 * β ^ 2) * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) *
          ((1 : ℕ) : ℝ) ^ 3 -
        (1 / β ^ 2 * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) * ((1 : ℕ) : ℝ) ^ 2 -
        ((β + 1) / (3 * β ^ 2) * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) * ((1 : ℕ) : ℝ) =
        (1 / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2 := by
      push_cast; field_simp; ring
    rw [heq]
    have hcoeff : 2 / (3 * β) ≤ 1 / β := by
      rw [div_le_div_iff₀ (by positivity) hβ]; linarith
    calc (2 / (3 * β) * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) * ((1 : ℕ) : ℝ) ^ 3
        = (2 / (3 * β)) * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2 := by norm_num
      _ ≤ (1 / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  · have hT2 : 2 ≤ T := by omega
    have hTr : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
    have hsq : (T : ℝ) ^ 2 ≤ (T : ℝ) ^ 3 / 2 := by
      have : 2 * (T : ℝ) ^ 2 ≤ (T : ℝ) * (T : ℝ) ^ 2 := by nlinarith
      linarith [show (T : ℝ) * (T : ℝ) ^ 2 = (T : ℝ) ^ 3 by ring]
    have hlin : (T : ℝ) ≤ (T : ℝ) ^ 3 / 4 := by
      have : 4 * (T : ℝ) ≤ (T : ℝ) ^ 2 * (T : ℝ) := by nlinarith
      linarith [show (T : ℝ) ^ 2 * (T : ℝ) = (T : ℝ) ^ 3 by ring]
    have hpoly : (2 * β / 3) * (T : ℝ) ^ 3 ≤
        4 * (β + 1) / 3 * (T : ℝ) ^ 3 - (T : ℝ) ^ 2 - (β + 1) / 3 * (T : ℝ) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hpoly
      (div_nonneg (sq_nonneg ‖Matrix.toEuclideanLin M.transpose Y‖) (sq_nonneg β))
    refine le_trans (le_of_eq ?_) (hmul.trans_eq ?_) <;> field_simp

/-! ### Section 3: Exact Polynomial Expansions for Appendix B -/

/-- Exact degree-4 polynomial expansion of $(2T + 1) S_{\Lambda, T}$ at $X_0 = 0$ matching
`eq:init_lb1_eq1` (`sec/appendix.tex`, lines 2983–2995). -/
theorem init_lb1_poly_eq {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : β ≠ 0) (T : ℕ) :
    zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * sumLambda M Y β 0 T =
      ‖Y‖ * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2 / β ^ 2 *
        ((8 * (β + 1) / 3) * (T : ℝ) ^ 4 + (4 * (β + 1) / 3 - 2) * (T : ℝ) ^ 3 -
          (1 + 2 * (β + 1) / 3) * (T : ℝ) ^ 2 - (β + 1) / 3 * (T : ℝ)) := by
  rw [zeta1_def, sumLambda_zero_init M Y hβ T]
  simp only [norm_zero, mul_zero, zero_add]
  field_simp; ring

/-- Quartic bound $(2T + 1)\|Y\|_2 S_{\Lambda,T}(0) \le O(T^4)$ for all $T \ge 1$. -/
theorem init_lb1_poly_le {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) :
    zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * sumLambda M Y β 0 T ≤
      (4 * (β + 1) / β ^ 2 * ‖Y‖ * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) * (T : ℝ) ^ 4 := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hz : zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T ≤ 3 * (T : ℝ) * ‖Y‖ := by
    rw [zeta1_def, norm_zero, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg Y)
  have hsl := sumLambda_zero_init_le_cube M Y hβ T
  have hsl_nn := sumLambda_nonneg M Y hβ 0 T
  calc zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * sumLambda M Y β 0 T
      ≤ (3 * (T : ℝ) * ‖Y‖) *
          ((4 * (β + 1) / (3 * β ^ 2) * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) *
            (T : ℝ) ^ 3) :=
        mul_le_mul hz hsl hsl_nn (by positivity)
    _ = _ := by ring

/-- Exact degree-5 polynomial expansion matching `eq:init_lb2_eq1` (`sec/appendix.tex`,
lines 2790–2815). -/
theorem init_lb2_poly_eq {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : β ≠ 0) (T : ℕ) :
    zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * zeta2 M Y β 0 T * sumLambda M Y β 0 T =
      ‖Y‖ * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 3 / (3 * β ^ 3) *
        (16 * (β + 1) * (T : ℝ) ^ 5 - (8 * β + 20) * (T : ℝ) ^ 4 -
          6 * (2 * β + 1) * (T : ℝ) ^ 3 + 2 * (β + 4) * (T : ℝ) ^ 2 +
          2 * (β + 1) * (T : ℝ)) := by
  rw [zeta1_def, zeta2_def, sumLambda_zero_init M Y hβ T]
  simp only [norm_zero, mul_zero, zero_add]
  field_simp; ring

/-- Quintic bound $(2T + 1)\|Y\|_2 \zeta_2(0) S_{\Lambda,T}(0) \le O(T^5)$ for $T \ge 1$. -/
theorem init_lb2_poly_le {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) :
    zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * zeta2 M Y β 0 T * sumLambda M Y β 0 T ≤
      (8 * (β + 1) / β ^ 3 * ‖Y‖ * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 3) * (T : ℝ) ^ 5 := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hz1 : zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T ≤ 3 * (T : ℝ) * ‖Y‖ := by
    rw [zeta1_def, norm_zero, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg Y)
  have hz2 : zeta2 M Y β 0 T ≤ (2 * (T : ℝ) / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ := by
    rw [zeta2_def, norm_zero, zero_add]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hβ.le)
      (norm_nonneg _)
  have hz2_nn : 0 ≤ zeta2 M Y β 0 T := by
    rw [zeta2_def, norm_zero, zero_add]
    exact mul_nonneg (div_nonneg (by linarith) hβ.le) (norm_nonneg _)
  have hsl := sumLambda_zero_init_le_cube M Y hβ T
  have hsl_nn := sumLambda_nonneg M Y hβ 0 T
  calc zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * zeta2 M Y β 0 T * sumLambda M Y β 0 T
      ≤ ((3 * (T : ℝ) * ‖Y‖) * ((2 * (T : ℝ) / β) * ‖Matrix.toEuclideanLin M.transpose Y‖)) *
          ((4 * (β + 1) / (3 * β ^ 2) * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) *
            (T : ℝ) ^ 3) :=
        mul_le_mul (mul_le_mul hz1 hz2 hz2_nn (by positivity)) hsl hsl_nn (by positivity)
    _ = _ := by
        have hβ_ne : β ≠ 0 := hβ.ne'
        field_simp; ring

/-! ### Section 4: Exact Finite-`e` Sufficiency and Guarded Exponent Lemmas -/

private theorem le_pow_pred_of_rpow_inv_le {a e : ℝ} {L : ℕ} (hL : 2 ≤ L) (ha : 0 ≤ a)
    (h : a ^ ((1 : ℝ) / ((L : ℝ) - 1)) ≤ e) : a ≤ e ^ (L - 1) := by
  have hLpos : (0 : ℝ) < (L : ℝ) - 1 := by have : (2 : ℝ) ≤ L := (by exact_mod_cast hL); linarith
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h hLpos.le
  rw [← Real.rpow_mul ha, one_div_mul_cancel hLpos.ne', Real.rpow_one] at hpow
  rwa [show (L : ℝ) - 1 = ((L - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one],
    Real.rpow_natCast] at hpow
private theorem le_sq_pow_pred {e : ℝ} {L : ℕ} (hL : 2 ≤ L) (he : 1 ≤ e) :
    e ≤ (e ^ (L - 1)) ^ 2 := by
  have h1 : e ≤ e ^ (L - 1) := by simpa using pow_le_pow_right₀ he (by omega : 1 ≤ L - 1)
  nlinarith
private theorem prod_spectralNorm_add_one_pos {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W₀ : MathL2OWeights hiddenWidth L) :
    0 < ∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + 1) :=
  Finset.prod_pos (fun ℓ _ ↦ by linarith [spectralNorm_nonneg (W₀.hidden (ℓ - 1))])
private theorem zeta1_zero_init_nonneg {b d : ℕ} (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (T : ℕ) :
    0 ≤ zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T := by
  rw [zeta1_def, norm_zero, mul_zero, zero_add]; positivity
private theorem zeta2_zero_init_nonneg {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) :
    0 ≤ zeta2 M Y β 0 T := by
  rw [zeta2_def, norm_zero, zero_add]; have : (1 : ℝ) ≤ T := by exact_mod_cast hT
  exact mul_nonneg (div_nonneg (by linarith) hβ.le) (norm_nonneg _)
private theorem zeta1_zero_init_ge {b d : ℕ} (Y : EuclideanSpace ℝ (Fin b)) (β : ℝ) (T : ℕ) :
    2 * (T : ℝ) * ‖Y‖ ≤ zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T := by
  rw [zeta1_def, norm_zero, mul_zero, zero_add]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg Y)
private theorem zeta2_zero_init_ge {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 2 ≤ T) :
    ((T : ℝ) / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ ≤ zeta2 M Y β 0 T := by
  rw [zeta2_def, norm_zero, zero_add]; have : (2 : ℝ) ≤ T := by exact_mod_cast hT
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hβ.le) (norm_nonneg _)
private theorem delta2_zero_init_nonneg {b d : ℕ} (M : Matrix (Fin b) (Fin d) ℝ)
    (Y : EuclideanSpace ℝ (Fin b)) {β : ℝ} (hβ : 0 < β) {lambdaBar : ℕ → ℝ} {L : ℕ}
    (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ lambdaBar ℓ) (T : ℕ) :
    0 ≤ delta2 M Y β 0 lambdaBar L T := by
  rw [delta2_def]
  refine Finset.sum_nonneg (fun s hs ↦ mul_nonneg (Finset.prod_nonneg (fun j hj ↦ ?_))
    (lambdaStep_nonneg M Y hβ 0 (Finset.mem_Icc.mp hs).1))
  have hj1 : (1 : ℝ) ≤ j := by have := (Finset.mem_Icc.mp hj).1; exact_mod_cast (by omega : 1 ≤ j)
  have hphi : 0 ≤ phiStep M Y β 0 j := by
    rw [phiStep_def, norm_zero, zero_add]
    exact mul_nonneg (div_nonneg (by linarith) hβ.le) (norm_nonneg _)
  have := thetaProd_nonneg hlb; have : 0 ≤ 1 + β := by linarith
  positivity
private theorem inv_pow_pred_eq_rpow {e : ℝ} (he : 0 < e) {L : ℕ} (hL : 1 ≤ L) :
    (e ^ (L - 1))⁻¹ = e ^ ((1 : ℝ) - (L : ℝ)) := by
  rw [← Real.rpow_natCast e (L - 1), ← Real.rpow_neg he.le, Nat.cast_sub hL, Nat.cast_one]
  congr 1; ring
private theorem inv_pow_eq_rpow_neg {x : ℝ} (hx : 0 < x) {n : ℕ} {r : ℝ} (hr : r = -(n : ℝ)) :
    (x ^ n)⁻¹ = x ^ r := by rw [hr, ← Real.rpow_natCast x n, ← Real.rpow_neg hx.le]

/-- Exact finite-$e$ sufficiency for the first singular-value lower bound under `unitLambdaBar`,
retaining the true $e$-dependent factor $\delta_5(e) = \delta_4(e)^{-2}$. -/
theorem init_lb1_suff_of_ge {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ} (hL : 2 ≤ L)
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) {β β₀ : ℝ}
    (hβ : 0 < β) (hβ₀ : 0 < β₀) (W₀ : MathL2OWeights hiddenWidth L) (hW₀ : W₀.output = 0)
    (hα₀ : 0 < (mathL2OInnerOutput M Y β W₀ 0 (L - 1) T).minSingularValue)
    {e : ℝ} (he : 1 ≤ e)
    (he_rpow : ((β ^ 2 * Real.sqrt β / (8 * β₀ ^ 2)) *
        delta5 M Y β (unitLambdaBar W₀ e) L T *
        (zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * sumLambda M Y β 0 T) *
        (∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + 1)) /
        (mathL2OInnerOutput M Y β W₀ 0 (L - 1) T).minSingularValue ^ 2) ^
        ((1 : ℝ) / ((L : ℝ) - 1)) ≤ e) :
    ∀ ℓ ∈ Finset.Icc 1 L,
      (thetaProd (unitLambdaBar W₀ e) L / (1 * unitLambdaBar W₀ e ℓ)) *
        (β ^ 2 * Real.sqrt β / (8 * β₀ ^ 2)) *
        (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2 *
        zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * sumLambda M Y β 0 T ≤
      (mathL2OInnerOutput M Y β (scaleHiddenWeights e W₀) 0 (L - 1) T).minSingularValue ^ 2 := by
  set α₀ := (mathL2OInnerOutput M Y β W₀ 0 (L - 1) T).minSingularValue
  set P₁ := ∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + 1)
  set δ₅ := delta5 M Y β (unitLambdaBar W₀ e) L T
  have he_pos : 0 < e := by linarith
  have hP₁ := (prod_spectralNorm_add_one_pos W₀).le
  have hz1 := zeta1_zero_init_nonneg (d := d) Y β T; have hsl := sumLambda_nonneg M Y hβ 0 T
  have hδ₅ := (delta5_pos M Y β (unitLambdaBar W₀ e) L T).le
  have hmul : (β ^ 2 * Real.sqrt β / (8 * β₀ ^ 2)) * δ₅ *
      (zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * sumLambda M Y β 0 T) * P₁ ≤
      e ^ (L - 1) * α₀ ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hα₀)).mp (le_pow_pred_of_rpow_inv_le hL (by positivity) he_rpow)
  have hth_le := thetaProd_unitLambdaBar_le (by omega) W₀ he
  have hth_nn := thetaProd_nonneg (L := L) (fun ℓ _ ↦ (unitLambdaBar_pos W₀ he_pos.le ℓ).le)
  intro ℓ _
  rw [minSingularValue_mathL2OInnerOutput_scaleHiddenWeights M Y β W₀ 0 T hW₀ he_pos.le,
    ← delta5_eq_inv_delta4_sq]
  have hdiv : thetaProd (unitLambdaBar W₀ e) L / (1 * unitLambdaBar W₀ e ℓ) ≤ e ^ (L - 1) * P₁ := by
    rw [one_mul]; exact (div_le_self hth_nn (unitLambdaBar_ge_one W₀ he_pos.le ℓ)).trans hth_le
  calc (thetaProd (unitLambdaBar W₀ e) L / (1 * unitLambdaBar W₀ e ℓ)) *
          (β ^ 2 * Real.sqrt β / (8 * β₀ ^ 2)) * δ₅ *
          zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * sumLambda M Y β 0 T
      ≤ (e ^ (L - 1) * P₁) * (β ^ 2 * Real.sqrt β / (8 * β₀ ^ 2)) * δ₅ *
          zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * sumLambda M Y β 0 T := by gcongr
    _ = e ^ (L - 1) * ((β ^ 2 * Real.sqrt β / (8 * β₀ ^ 2)) * δ₅ *
          (zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * sumLambda M Y β 0 T) * P₁) := by ring
    _ ≤ e ^ (L - 1) * (e ^ (L - 1) * α₀ ^ 2) :=
      mul_le_mul_of_nonneg_left hmul (pow_nonneg he_pos.le _)
    _ = (e ^ (L - 1) * α₀) ^ 2 := by ring

/-- Exact finite-$e$ sufficiency for the second singular-value lower bound under `unitLambdaBar`,
retaining the true $e$-dependent factor $\delta_5(e) = \delta_4(e)^{-2}$ and yielding the
$T^{5/(L-1)} L^{1/(L-1)}$ scaling dependence when combined with `init_lb2_poly_le`. -/
theorem init_lb2_suff_of_ge {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ} (hL : 2 ≤ L) (hT : 1 ≤ T)
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) {β β₀ : ℝ}
    (hβ : 0 < β) (hβ₀ : 0 < β₀) (W₀ : MathL2OWeights hiddenWidth L) (hW₀ : W₀.output = 0)
    (hα₀ : 0 < (mathL2OInnerOutput M Y β W₀ 0 (L - 1) T).minSingularValue)
    {e : ℝ} (he : 1 ≤ e)
    (he_rpow : (((1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2)) *
        delta5 M Y β (unitLambdaBar W₀ e) L T *
        (zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * zeta2 M Y β 0 T * sumLambda M Y β 0 T) *
        (L : ℝ) * (∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + 1)) ^ 2 /
        (mathL2OInnerOutput M Y β W₀ 0 (L - 1) T).minSingularValue ^ 3) ^
        ((1 : ℝ) / ((L : ℝ) - 1)) ≤ e) :
    ((1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2)) *
      (delta4 M Y β 0 (unitLambdaBar W₀ e) L T)⁻¹ ^ 2 *
      thetaProd (unitLambdaBar W₀ e) L * thetaProd (unitLambdaBar W₀ e) (L - 1) *
      zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * zeta2 M Y β 0 T *
      sumInvLambdaSq (unitLambdaBar W₀ e) L * sumLambda M Y β 0 T ≤
    (mathL2OInnerOutput M Y β (scaleHiddenWeights e W₀) 0 (L - 1) T).minSingularValue ^ 3 := by
  set α₀ := (mathL2OInnerOutput M Y β W₀ 0 (L - 1) T).minSingularValue
  set P₁ := ∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + 1)
  set δ₅ := delta5 M Y β (unitLambdaBar W₀ e) L T
  have he_pos : 0 < e := by linarith
  have hP₁ := (prod_spectralNorm_add_one_pos W₀).le; have hz1 := zeta1_zero_init_nonneg (d :=
    d) Y β T
  have hz2 := zeta2_zero_init_nonneg M Y hβ hT; have hsl := sumLambda_nonneg M Y hβ 0 T
  have hδ₅ := (delta5_pos M Y β (unitLambdaBar W₀ e) L T).le; have hbp : 0 ≤ 1 + β := by linarith
  have hmul : ((1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2)) * δ₅ *
      (zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * zeta2 M Y β 0 T * sumLambda M Y β 0 T) *
      (L : ℝ) * P₁ ^ 2 ≤ e ^ (L - 1) * α₀ ^ 3 :=
    (div_le_iff₀ (pow_pos hα₀ 3)).mp (le_pow_pred_of_rpow_inv_le hL (by positivity) he_rpow)
  have hth_le := thetaProd_unitLambdaBar_le (by omega) W₀ he
  have hth_nn := thetaProd_nonneg (L := L) (fun ℓ _ ↦ (unitLambdaBar_pos W₀ he_pos.le ℓ).le)
  have hsinv_le := sumInvLambdaSq_unitLambdaBar_le W₀ he_pos.le
  have hsinv_nn := sumInvLambdaSq_nonneg (unitLambdaBar W₀ e) L
  rw [minSingularValue_mathL2OInnerOutput_scaleHiddenWeights M Y β W₀ 0 T hW₀ he_pos.le,
    ← delta5_eq_inv_delta4_sq, thetaProd_unitLambdaBar_pred_eq (by omega) W₀ e]
  calc ((1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2)) * δ₅ *
          thetaProd (unitLambdaBar W₀ e) L * thetaProd (unitLambdaBar W₀ e) L *
          zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * zeta2 M Y β 0 T *
          sumInvLambdaSq (unitLambdaBar W₀ e) L * sumLambda M Y β 0 T
      ≤ ((1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2)) * δ₅ *
          (e ^ (L - 1) * P₁) * (e ^ (L - 1) * P₁) *
          zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * zeta2 M Y β 0 T *
          (L : ℝ) * sumLambda M Y β 0 T := by gcongr
    _ = (e ^ (L - 1)) ^ 2 * (((1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2)) * δ₅ *
          (zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * zeta2 M Y β 0 T * sumLambda M Y β 0 T) *
          (L : ℝ) * P₁ ^ 2) := by ring
    _ ≤ (e ^ (L - 1)) ^ 2 * (e ^ (L - 1) * α₀ ^ 3) := mul_le_mul_of_nonneg_left hmul (sq_nonneg _)
    _ = (e ^ (L - 1) * α₀) ^ 3 := by ring

/-- Guarded algebraic exponent lemma for the third initialization threshold: whenever the exponent
denominator $TL - T - 4L + 6$ is positive, $C^{1/(TL - T - 4L + 6)} \le e$ implies
$C \le e^{TL - T - 4L + 6}$ and $C e^{TL - T + 2L - 4} \le (e^{(T - 1)(L - 1)})^2$. -/
theorem init_lb3_paper_exponent_rpow {L T : ℕ} {C e : ℝ}
    (hden : 0 < (T : ℝ) * (L : ℝ) - (T : ℝ) - 4 * (L : ℝ) + 6)
    (hC : 0 < C) (he : 0 < e)
    (h : C ^ ((1 : ℝ) / ((T : ℝ) * (L : ℝ) - (T : ℝ) - 4 * (L : ℝ) + 6)) ≤ e) :
    C ≤ e ^ ((T : ℝ) * (L : ℝ) - (T : ℝ) - 4 * (L : ℝ) + 6) ∧
      C * e ^ ((T : ℝ) * (L : ℝ) - (T : ℝ) + 2 * (L : ℝ) - 4) ≤
        (e ^ (((T : ℝ) - 1) * ((L : ℝ) - 1))) ^ 2 := by
  have hpow : C ≤ e ^ ((T : ℝ) * (L : ℝ) - (T : ℝ) - 4 * (L : ℝ) + 6) := by
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hC.le _) h hden.le
    rwa [← Real.rpow_mul hC.le, one_div_mul_cancel hden.ne', Real.rpow_one] at hp
  refine ⟨hpow, (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg he.le _)).trans_eq ?_⟩
  rw [← Real.rpow_add he, sq, ← Real.rpow_add he]; congr 1; ring

/-! ### Section 5: Unconditional Uniform `δ₅` and Singular-Value Scaling under
`boundedThetaLambdaBar` -/

/-- Unconditional uniform upper bound on $\delta_5$ for all $e \ge 1$ under the repaired
$C_L = c_L e^{-(L-1)}$ schedule `boundedThetaLambdaBar`. -/
theorem delta5_boundedThetaLambdaBar_le {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 1 ≤ L) (hT : 1 ≤ T) (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    {β : ℝ} (hβ : 0 < β) (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ) {c_L e : ℝ}
    (he : 1 ≤ e) (hcL : 0 ≤ c_L) (hc : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 ≤ c_hidden ℓ) :
    delta5 M Y β (boundedThetaLambdaBar W₀ c_hidden c_L e) L T ≤
      (boundedThetaDeltaMin M Y β 0 W₀ c_hidden c_L T)⁻¹ ^ 2 := by
  rw [delta5_eq_inv_delta4_sq]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (delta4_pos M Y β 0 _ L T).le)
    (inv_anti₀ (boundedThetaDeltaMin_pos M Y β 0 W₀ c_hidden c_L T)
      (boundedThetaDeltaMin_le_delta4 hL hT M Y hβ 0 W₀ c_hidden he hcL hc)) 2

private theorem thetaProd_boundedThetaLambdaBar_pred_le {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ) {c_L e : ℝ}
    (he : 1 ≤ e) (hcL : 0 ≤ c_L) (hc : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 ≤ c_hidden ℓ) :
    thetaProd (boundedThetaLambdaBar W₀ c_hidden c_L e) (L - 1) ≤
      e ^ (L - 1) *
        ∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ) := by
  rw [thetaProd_def, ← show (∏ _ℓ ∈ Finset.Icc 1 (L - 1), e) = e ^ (L - 1) by
      rw [Finset.prod_const, Nat.card_Icc]; simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun ℓ hℓ ↦ boundedThetaLambdaBar_nonneg W₀ c_hidden (by linarith)
    hcL hc (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hℓ).1,
      (Finset.mem_Icc.mp hℓ).2.trans (Nat.sub_le L 1)⟩)) (fun ℓ hℓ ↦ ?_)
  have hmem := Finset.mem_Icc.mp hℓ; rw [boundedThetaLambdaBar_of_lt _ _ _ _ (by omega : ℓ < L)]
  have := hc ℓ hℓ; nlinarith

private theorem sumInvLambdaSqPred_boundedThetaLambdaBar_le {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ) {c_L e : ℝ}
    (he : 0 ≤ e) (hc : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 < c_hidden ℓ) :
    sumInvLambdaSqPred (boundedThetaLambdaBar W₀ c_hidden c_L e) L ≤
      ∑ ℓ ∈ Finset.Icc 1 (L - 1), (c_hidden ℓ)⁻¹ ^ 2 := by
  rw [sumInvLambdaSqPred_def]
  refine Finset.sum_le_sum (fun ℓ hℓ ↦ ?_)
  have hmem := Finset.mem_Icc.mp hℓ; rw [boundedThetaLambdaBar_of_lt _ _ _ _ (by omega : ℓ < L)]
  have hcℓ := hc ℓ hℓ
  have hge : c_hidden ℓ ≤ e * spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ := by
    linarith [mul_nonneg he (spectralNorm_nonneg (W₀.hidden (ℓ - 1)))]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) (inv_anti₀ hcℓ hge) 2

/-- Unconditional large-$e$ satisfaction of the first singular-value lower bound on all hidden
layers $\ell \in \{1, \dots, L - 1\}$ under the repaired schedule `boundedThetaLambdaBar`. -/
theorem boundedTheta_init_lb1_hidden_of_large_e {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 2 ≤ L) (hT : 1 ≤ T) (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    {β β₀ c_L : ℝ} (hβ : 0 < β) (hβ₀ : 0 < β₀) (hcL : 0 ≤ c_L)
    (W₀ : MathL2OWeights hiddenWidth L) (hW₀ : W₀.output = 0)
    (c_hidden : ℕ → ℝ) (hc : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 < c_hidden ℓ)
    (hα₀ : 0 < (mathL2OInnerOutput M Y β W₀ 0 (L - 1) T).minSingularValue) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ e : ℝ, E ≤ e →
      let lb := boundedThetaLambdaBar W₀ c_hidden c_L e
      ∀ ℓ ∈ Finset.Icc 1 (L - 1),
        (thetaProd lb L / (c_hidden ℓ * lb ℓ)) * (β ^ 2 * Real.sqrt β / (8 * β₀ ^ 2)) *
          (delta4 M Y β 0 lb L T)⁻¹ ^ 2 *
          zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * sumLambda M Y β 0 T ≤
        (mathL2OInnerOutput M Y β (scaleHiddenWeights e W₀) 0 (L - 1) T).minSingularValue ^ 2 := by
  set α₀ := (mathL2OInnerOutput M Y β W₀ 0 (L - 1) T).minSingularValue
  set cap := boundedThetaCap W₀ c_hidden c_L
  set δ_min := boundedThetaDeltaMin M Y β 0 W₀ c_hidden c_L T
  set M_inv := (Finset.Icc 1 (L - 1)).sup' (Finset.nonempty_Icc.mpr (by omega))
    (fun ℓ ↦ (c_hidden ℓ)⁻¹ ^ 2)
  have hc_nn : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 ≤ c_hidden ℓ := fun ℓ hℓ ↦ (hc ℓ hℓ).le
  have hcap_nn := boundedThetaCap_nonneg W₀ c_hidden hcL hc_nn
  have hM_nn : 0 ≤ M_inv := le_trans (sq_nonneg _)
    (Finset.le_sup' (f := fun ℓ ↦ (c_hidden ℓ)⁻¹ ^ 2) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have hz1_nn := zeta1_zero_init_nonneg (d := d) Y β T; have hsl_nn := sumLambda_nonneg M Y hβ 0 T
  set K := cap * M_inv * (β ^ 2 * Real.sqrt β / (8 * β₀ ^ 2)) * δ_min⁻¹ ^ 2 *
    zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * sumLambda M Y β 0 T
  refine ⟨max 1 (K / α₀ ^ 2), le_max_left _ _, fun e he ↦ ?_⟩
  dsimp only; have he1 : 1 ≤ e := (le_max_left 1 _).trans he; have he_pos : 0 < e := by linarith
  have hK_le : K ≤ e * α₀ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hα₀)).mp ((le_max_right 1 _).trans he)
  have hth_le := thetaProd_boundedThetaLambdaBar_le (by omega) W₀ c_hidden he1 hcL hc_nn
  have hδ₅_le : (delta4 M Y β 0 (boundedThetaLambdaBar W₀ c_hidden c_L e) L T)⁻¹ ^ 2 ≤
      δ_min⁻¹ ^ 2 := delta5_eq_inv_delta4_sq M Y β _ L T ▸
    delta5_boundedThetaLambdaBar_le (by omega) hT M Y hβ W₀ c_hidden he1 hcL hc_nn
  intro ℓ hℓ; rw [minSingularValue_mathL2OInnerOutput_scaleHiddenWeights M Y β W₀ 0 T hW₀ he_pos.le]
  have hcℓ := hc ℓ hℓ
  have hlb_ge : c_hidden ℓ ≤ boundedThetaLambdaBar W₀ c_hidden c_L e ℓ := by
    rw [boundedThetaLambdaBar_of_lt _ _ _ _ (by have := (Finset.mem_Icc.mp hℓ).2; omega)]
    linarith [mul_nonneg he_pos.le (spectralNorm_nonneg (W₀.hidden (ℓ - 1)))]
  have hdiv_le : thetaProd (boundedThetaLambdaBar W₀ c_hidden c_L e) L /
      (c_hidden ℓ * boundedThetaLambdaBar W₀ c_hidden c_L e ℓ) ≤ cap * M_inv := by
    rw [div_eq_mul_inv]
    have hinv : (c_hidden ℓ * boundedThetaLambdaBar W₀ c_hidden c_L e ℓ)⁻¹ ≤ (c_hidden ℓ)⁻¹ ^ 2 :=
      inv_pow (c_hidden ℓ) 2 ▸ inv_anti₀ (sq_pos_of_pos hcℓ)
        (sq (c_hidden ℓ) ▸ mul_le_mul_of_nonneg_left hlb_ge hcℓ.le)
    exact (mul_le_mul hth_le hinv (inv_nonneg.mpr (mul_nonneg hcℓ.le (hcℓ.le.trans hlb_ge)))
      hcap_nn).trans (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := fun j ↦ (c_hidden j)⁻¹ ^ 2) hℓ) hcap_nn)
  calc _ ≤ K := by dsimp only [K]; gcongr
    _ ≤ e * α₀ ^ 2 := hK_le
    _ ≤ (e ^ (L - 1)) ^ 2 * α₀ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_sq_pow_pred hL he1) (sq_nonneg _)
    _ = (e ^ (L - 1) * α₀) ^ 2 := by ring

/-- Unconditional large-$e$ satisfaction of the inner-layer second singular-value lower bound
(using `sumInvLambdaSqPred`) under the repaired schedule `boundedThetaLambdaBar`. -/
theorem boundedTheta_init_lb2_of_large_e {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 2 ≤ L) (hT : 1 ≤ T) (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    {β β₀ c_L : ℝ} (hβ : 0 < β) (hβ₀ : 0 < β₀) (hcL : 0 ≤ c_L)
    (W₀ : MathL2OWeights hiddenWidth L) (hW₀ : W₀.output = 0)
    (c_hidden : ℕ → ℝ) (hc : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 < c_hidden ℓ)
    (hα₀ : 0 < (mathL2OInnerOutput M Y β W₀ 0 (L - 1) T).minSingularValue) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ e : ℝ, E ≤ e →
      let lb := boundedThetaLambdaBar W₀ c_hidden c_L e
      ((1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2)) * (delta4 M Y β 0 lb L T)⁻¹ ^ 2 *
          thetaProd lb L * thetaProd lb (L - 1) * zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T *
          zeta2 M Y β 0 T * sumInvLambdaSqPred lb L * sumLambda M Y β 0 T ≤
        (mathL2OInnerOutput M Y β (scaleHiddenWeights e W₀) 0 (L - 1) T).minSingularValue ^ 3 := by
  set α₀ := (mathL2OInnerOutput M Y β W₀ 0 (L - 1) T).minSingularValue
  set P₁ := ∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ)
  set cap := boundedThetaCap W₀ c_hidden c_L
  set S_pred := ∑ ℓ ∈ Finset.Icc 1 (L - 1), (c_hidden ℓ)⁻¹ ^ 2
  set δ_min := boundedThetaDeltaMin M Y β 0 W₀ c_hidden c_L T
  have hc_nn : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 ≤ c_hidden ℓ := fun ℓ hℓ ↦ (hc ℓ hℓ).le
  have hP₁_nn : 0 ≤ P₁ :=
    Finset.prod_nonneg (fun ℓ hℓ ↦ add_nonneg (spectralNorm_nonneg _) (hc_nn ℓ hℓ))
  have hcap_nn := boundedThetaCap_nonneg W₀ c_hidden hcL hc_nn
  have hS_nn : 0 ≤ S_pred := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hz1_nn := zeta1_zero_init_nonneg (d := d) Y β T
  have hz2_nn := zeta2_zero_init_nonneg M Y hβ hT
  have hsl_nn := sumLambda_nonneg M Y hβ 0 T; have hbp : 0 ≤ 1 + β := by linarith
  set K := ((1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2)) * δ_min⁻¹ ^ 2 * cap * P₁ *
    zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * zeta2 M Y β 0 T * S_pred * sumLambda M Y β 0 T
  refine ⟨max 1 (K / α₀ ^ 3), le_max_left _ _, fun e he ↦ ?_⟩
  dsimp only; have he1 : 1 ≤ e := (le_max_left 1 _).trans he; have he_pos : 0 < e := by linarith
  have hK_le : K ≤ e * α₀ ^ 3 := (div_le_iff₀ (pow_pos hα₀ 3)).mp ((le_max_right 1 _).trans he)
  have hth_le : thetaProd (boundedThetaLambdaBar W₀ c_hidden c_L e) L ≤ cap :=
    thetaProd_boundedThetaLambdaBar_le (by omega) W₀ c_hidden he1 hcL hc_nn
  have hth_nn := thetaProd_nonneg (L := L)
    (fun ℓ hℓ ↦ boundedThetaLambdaBar_nonneg W₀ c_hidden he_pos.le hcL hc_nn hℓ)
  have hthp_le := thetaProd_boundedThetaLambdaBar_pred_le W₀ c_hidden he1 hcL hc_nn
  have hthp_nn := thetaProd_nonneg (L := L - 1) (fun ℓ hℓ ↦ boundedThetaLambdaBar_nonneg W₀ c_hidden
    he_pos.le hcL hc_nn (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hℓ).1,
      (Finset.mem_Icc.mp hℓ).2.trans (Nat.sub_le L 1)⟩))
  have hsinv_le := sumInvLambdaSqPred_boundedThetaLambdaBar_le (c_L := c_L) W₀ c_hidden he_pos.le hc
  have hsinv_nn := sumInvLambdaSqPred_nonneg (boundedThetaLambdaBar W₀ c_hidden c_L e) L
  have hδ₅_le : (delta4 M Y β 0 (boundedThetaLambdaBar W₀ c_hidden c_L e) L T)⁻¹ ^ 2 ≤
      δ_min⁻¹ ^ 2 := delta5_eq_inv_delta4_sq M Y β _ L T ▸
    delta5_boundedThetaLambdaBar_le (by omega) hT M Y hβ W₀ c_hidden he1 hcL hc_nn
  rw [minSingularValue_mathL2OInnerOutput_scaleHiddenWeights M Y β W₀ 0 T hW₀ he_pos.le]
  calc _ ≤ ((1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2)) * δ_min⁻¹ ^ 2 * cap *
          (e ^ (L - 1) * P₁) * zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * zeta2 M Y β 0 T *
          S_pred * sumLambda M Y β 0 T := by gcongr
    _ = K * e ^ (L - 1) := by dsimp only [K]; ring
    _ ≤ (e * α₀ ^ 3) * e ^ (L - 1) := mul_le_mul_of_nonneg_right hK_le (pow_nonneg he_pos.le _)
    _ ≤ ((e ^ (L - 1)) ^ 2 * α₀ ^ 3) * e ^ (L - 1) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_sq_pow_pred hL he1) (by positivity))
          (pow_nonneg he_pos.le _)
    _ = (e ^ (L - 1) * α₀) ^ 3 := by ring

/-! ### Section 6: Five Learning-Rate Scaling Branches (`coro:lr_ub_e`) -/

private theorem prod_e_mul_spectralNorm_le {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (W₀ : MathL2OWeights hiddenWidth L) {e : ℝ} (he : 0 ≤ e) {f : ℕ → ℝ}
    (hf : ∀ ℓ ∈ Finset.Icc 1 (L - 1), e * spectralNorm (W₀.hidden (ℓ - 1)) ≤ f ℓ) :
    e ^ (L - 1) * ∏ ℓ ∈ Finset.Icc 1 (L - 1), spectralNorm (W₀.hidden (ℓ - 1)) ≤
      ∏ ℓ ∈ Finset.Icc 1 (L - 1), f ℓ := by
  rw [← show (∏ _ℓ ∈ Finset.Icc 1 (L - 1), e) = e ^ (L - 1) by
      rw [Finset.prod_const, Nat.card_Icc]; simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun ℓ _ ↦ mul_nonneg he (spectralNorm_nonneg _)) hf

private theorem branch1_prefactor_le {b d : ℕ} {L T : ℕ} (hT : 1 ≤ T)
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    (hMY : Matrix.toEuclideanLin M.transpose Y ≠ 0) {β : ℝ} (hβ : 0 < β)
    {lambdaBar : ℕ → ℝ} (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ lambdaBar ℓ) :
    (8 / β) * (delta2 M Y β 0 lambdaBar L T + lambdaStep M Y β 0 T) *
        (delta2 M Y β 0 lambdaBar L T + sumLambda M Y β 0 T)⁻¹ * (sumLambda M Y β 0 T)⁻¹ ^ 2 ≤
      (18 * β / ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 4) * (T : ℝ) ^ (-6 : ℝ) := by
  have hMY_pos : 0 < ‖Matrix.toEuclideanLin M.transpose Y‖ := norm_pos_iff.mpr hMY
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hd2_nn := delta2_zero_init_nonneg M Y hβ hlb T
  have hΛ_le := lambdaStep_le_sumLambda M Y hβ 0 hT
  have hS_ge := sumLambda_zero_init_ge_cube M Y hβ hT
  have hS_pos : 0 < sumLambda M Y β 0 T := lt_of_lt_of_le (by positivity) hS_ge
  have hratio : (delta2 M Y β 0 lambdaBar L T + lambdaStep M Y β 0 T) *
      (delta2 M Y β 0 lambdaBar L T + sumLambda M Y β 0 T)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith
  have hS_inv_sq : (sumLambda M Y β 0 T)⁻¹ ^ 2 ≤
      (9 * β ^ 2 / (4 * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 4)) * (T : ℝ) ^ (-6 : ℝ) := by
    have hinv := inv_anti₀ (by positivity : 0 < (2 / (3 * β) *
        ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) * (T : ℝ) ^ 3) hS_ge
    refine (pow_le_pow_left₀ (inv_nonneg.mpr hS_pos.le) hinv 2).trans_eq ?_
    have hT6 : (((T : ℝ) ^ 3)⁻¹) ^ 2 = (T : ℝ) ^ (-6 : ℝ) := by
      rw [inv_pow, ← pow_mul,
        inv_pow_eq_rpow_neg hT_pos (by norm_num : (-6 : ℝ) = -((3 * 2 : ℕ) : ℝ))]
    rw [mul_inv, mul_pow, hT6]; have hβ_ne := hβ.ne'; have hMY_ne := hMY_pos.ne'; field_simp; ring
  have h1 : (8 / β) * ((delta2 M Y β 0 lambdaBar L T + lambdaStep M Y β 0 T) *
      (delta2 M Y β 0 lambdaBar L T + sumLambda M Y β 0 T)⁻¹) ≤ 8 / β :=
    (mul_le_mul_of_nonneg_left hratio (by positivity)).trans_eq (mul_one _)
  have hmul := mul_le_mul h1 hS_inv_sq (sq_nonneg _) (by positivity)
  refine ((le_of_eq (by ring)).trans hmul).trans_eq ?_
  have hβ_ne := hβ.ne'; have hMY_ne := hMY_pos.ne'; field_simp; ring

private theorem branch1_combine {b d : ℕ} {L T : ℕ} (hT : 1 ≤ T)
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    (hMY : Matrix.toEuclideanLin M.transpose Y ≠ 0) {β R η : ℝ} (hβ : 0 < β)
    {lambdaBar : ℕ → ℝ} (hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ lambdaBar ℓ)
    (hprod : (thetaProd lambdaBar L)⁻¹ * (sumInvLambdaSq lambdaBar L)⁻¹ ≤ R)
    (hη : η ≤ (8 / β) * (delta2 M Y β 0 lambdaBar L T + lambdaStep M Y β 0 T) *
        (delta2 M Y β 0 lambdaBar L T + sumLambda M Y β 0 T)⁻¹ * (sumLambda M Y β 0 T)⁻¹ ^ 2 *
        (thetaProd lambdaBar L)⁻¹ * (sumInvLambdaSq lambdaBar L)⁻¹) :
    η ≤ ((18 * β / ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 4) * (T : ℝ) ^ (-6 : ℝ)) * R := by
  have hpre := branch1_prefactor_le hT M Y hMY hβ hlb
  have hnn := mul_nonneg (inv_nonneg.mpr (thetaProd_nonneg hlb))
    (inv_nonneg.mpr (sumInvLambdaSq_nonneg lambdaBar L))
  have hMY_pos : 0 < ‖Matrix.toEuclideanLin M.transpose Y‖ := norm_pos_iff.mpr hMY
  have hpre_nn : 0 ≤ (18 * β / ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 4) * (T : ℝ) ^ (-6 : ℝ) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg T) _)
  exact (hη.trans_eq (by ring)).trans (mul_le_mul hpre hprod hnn hpre_nn)

/-- First learning-rate scaling branch under `unitLambdaBar`: establishes both the sharper
$\mathcal{O}(e^{1-L} T^{-6})$ bound and the $\mathcal{O}(e^{3-L} T^{-6})$ bound with an explicit
$(e, T)$-independent constant. -/
theorem lr_ub_e_branch1_unitLambdaBar {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 2 ≤ L) (hT : 1 ≤ T) (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    (hMY : Matrix.toEuclideanLin M.transpose Y ≠ 0) {β : ℝ} (hβ : 0 < β)
    (W₀ : MathL2OWeights hiddenWidth L) (hW_pos : ∀ m < L - 1, 0 < spectralNorm (W₀.hidden m))
    {e η : ℝ} (he : 1 ≤ e)
    (hη : η ≤ (8 / β) * (delta2 M Y β 0 (unitLambdaBar W₀ e) L T + lambdaStep M Y β 0 T) *
        (delta2 M Y β 0 (unitLambdaBar W₀ e) L T + sumLambda M Y β 0 T)⁻¹ *
        (sumLambda M Y β 0 T)⁻¹ ^ 2 * (thetaProd (unitLambdaBar W₀ e) L)⁻¹ *
        (sumInvLambdaSq (unitLambdaBar W₀ e) L)⁻¹) :
    let C₁ := 18 * β / (‖Matrix.toEuclideanLin M.transpose Y‖ ^ 4 *
      ∏ ℓ ∈ Finset.Icc 1 (L - 1), spectralNorm (W₀.hidden (ℓ - 1)))
    η ≤ C₁ * e ^ ((1 : ℝ) - (L : ℝ)) * (T : ℝ) ^ (-6 : ℝ) ∧
      η ≤ C₁ * e ^ ((3 : ℝ) - (L : ℝ)) * (T : ℝ) ^ (-6 : ℝ) := by
  dsimp only
  set P₀ := ∏ ℓ ∈ Finset.Icc 1 (L - 1), spectralNorm (W₀.hidden (ℓ - 1))
  set C₁ := 18 * β / (‖Matrix.toEuclideanLin M.transpose Y‖ ^ 4 * P₀)
  have he_pos : 0 < e := by linarith
  have hP₀_pos : 0 < P₀ :=
    Finset.prod_pos (fun ℓ hℓ ↦ hW_pos (ℓ - 1) (by have := Finset.mem_Icc.mp hℓ; omega))
  have hlb_nn : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ unitLambdaBar W₀ e ℓ :=
    fun ℓ _ ↦ (unitLambdaBar_pos W₀ he_pos.le ℓ).le
  have hth_ge : e ^ (L - 1) * P₀ ≤ thetaProd (unitLambdaBar W₀ e) L := by
    rw [← thetaProd_unitLambdaBar_pred_eq (by omega) W₀ e, thetaProd_def]
    refine prod_e_mul_spectralNorm_le W₀ he_pos.le (fun ℓ hℓ ↦ ?_)
    rw [unitLambdaBar_of_lt W₀ e (by have := (Finset.mem_Icc.mp hℓ).2; omega)]; linarith
  have hth_inv : (thetaProd (unitLambdaBar W₀ e) L)⁻¹ ≤ P₀⁻¹ * e ^ ((1 : ℝ) - (L : ℝ)) :=
    (inv_anti₀ (mul_pos (pow_pos he_pos _) hP₀_pos) hth_ge).trans_eq
      (by rw [mul_inv, inv_pow_pred_eq_rpow he_pos (by omega), mul_comm])
  have hsinv_inv : (sumInvLambdaSq (unitLambdaBar W₀ e) L)⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    rw [sumInvLambdaSq_eq_add (by omega : 1 ≤ L), unitLambdaBar_self, inv_one, one_pow]
    linarith [sumInvLambdaSqPred_nonneg (unitLambdaBar W₀ e) L]
  have hprod_inv : (thetaProd (unitLambdaBar W₀ e) L)⁻¹ *
      (sumInvLambdaSq (unitLambdaBar W₀ e) L)⁻¹ ≤ P₀⁻¹ * e ^ ((1 : ℝ) - (L : ℝ)) :=
    (mul_le_mul hth_inv hsinv_inv (inv_nonneg.mpr (sumInvLambdaSq_nonneg _ L))
      (by positivity)).trans_eq (mul_one _)
  have hsharp : η ≤ C₁ * e ^ ((1 : ℝ) - (L : ℝ)) * (T : ℝ) ^ (-6 : ℝ) :=
    (branch1_combine hT M Y hMY hβ hlb_nn hprod_inv hη).trans_eq
      (by dsimp only [C₁]; rw [div_mul_eq_div_div, div_eq_mul_inv (18 * β / _)]; ring)
  exact ⟨hsharp, hsharp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le he (by linarith)) (by positivity))
    (Real.rpow_nonneg (Nat.cast_nonneg T) _))⟩

/-- First learning-rate scaling branch under the repaired schedule `boundedThetaLambdaBar`,
yielding $\mathcal{O}(e^{2 - 2L} T^{-6})$ from $S_{\bar{\lambda}, L}^{-1} \le c_L^2 e^{2 - 2L}$
and $\Theta_L \ge c_L \prod_{\ell=1}^{L-1} \|W_\ell^0\|_2$. -/
theorem lr_ub_e_branch1_boundedTheta {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 2 ≤ L) (hT : 1 ≤ T) (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    (hMY : Matrix.toEuclideanLin M.transpose Y ≠ 0) {β c_L : ℝ} (hβ : 0 < β) (hcL : 0 < c_L)
    (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ)
    (hc : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 ≤ c_hidden ℓ)
    (hW_pos : ∀ m < L - 1, 0 < spectralNorm (W₀.hidden m)) {e η : ℝ} (he : 1 ≤ e)
    (hη : η ≤ (8 / β) *
        (delta2 M Y β 0 (boundedThetaLambdaBar W₀ c_hidden c_L e) L T + lambdaStep M Y β 0 T) *
        (delta2 M Y β 0 (boundedThetaLambdaBar W₀ c_hidden c_L e) L T + sumLambda M Y β 0 T)⁻¹ *
        (sumLambda M Y β 0 T)⁻¹ ^ 2 * (thetaProd (boundedThetaLambdaBar W₀ c_hidden c_L e) L)⁻¹ *
        (sumInvLambdaSq (boundedThetaLambdaBar W₀ c_hidden c_L e) L)⁻¹) :
    η ≤ (18 * β * c_L / (‖Matrix.toEuclideanLin M.transpose Y‖ ^ 4 *
          ∏ ℓ ∈ Finset.Icc 1 (L - 1), spectralNorm (W₀.hidden (ℓ - 1)))) *
        e ^ ((2 : ℝ) - 2 * (L : ℝ)) * (T : ℝ) ^ (-6 : ℝ) := by
  set lb := boundedThetaLambdaBar W₀ c_hidden c_L e
  set P₀ := ∏ ℓ ∈ Finset.Icc 1 (L - 1), spectralNorm (W₀.hidden (ℓ - 1))
  have he_pos : 0 < e := by linarith
  have hP₀_pos : 0 < P₀ :=
    Finset.prod_pos (fun ℓ hℓ ↦ hW_pos (ℓ - 1) (by have := Finset.mem_Icc.mp hℓ; omega))
  have hlb_nn : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ lb ℓ :=
    fun ℓ hℓ ↦ boundedThetaLambdaBar_nonneg W₀ c_hidden he_pos.le hcL.le hc hℓ
  have hlast : lb L = c_L * e⁻¹ ^ (L - 1) := boundedThetaLambdaBar_self W₀ c_hidden c_L e
  have hth_ge : c_L * P₀ ≤ thetaProd lb L := by
    rw [thetaProd_eq_mul_last (by omega : 1 ≤ L), thetaProd_def, hlast]
    have hpred : e ^ (L - 1) * P₀ ≤ ∏ ℓ ∈ Finset.Icc 1 (L - 1), lb ℓ :=
      prod_e_mul_spectralNorm_le W₀ he_pos.le (fun ℓ hℓ ↦ by
        dsimp only [lb]
        rw [boundedThetaLambdaBar_of_lt _ _ _ _ (by have := (Finset.mem_Icc.mp hℓ).2; omega)]
        linarith [hc ℓ hℓ])
    have he_ne : e ^ (L - 1) ≠ 0 := (pow_pos he_pos _).ne'
    exact (le_of_eq (by rw [inv_pow]; field_simp)).trans
      (mul_le_mul_of_nonneg_right hpred (by positivity))
  have hsinv_inv : (sumInvLambdaSq lb L)⁻¹ ≤ c_L ^ 2 * e ^ ((2 : ℝ) - 2 * (L : ℝ)) := by
    have hge : (c_L * e⁻¹ ^ (L - 1))⁻¹ ^ 2 ≤ sumInvLambdaSq lb L := by
      rw [sumInvLambdaSq_eq_add (by omega : 1 ≤
        L), hlast]; linarith [sumInvLambdaSqPred_nonneg lb L]
    refine (inv_anti₀ (by positivity) hge).trans_eq ?_
    have hexp : ((2 : ℝ) - 2 * (L : ℝ)) = -((2 * (L - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]; ring
    rw [inv_pow, inv_inv, mul_pow, inv_pow, inv_pow, ← pow_mul, mul_comm (L - 1) 2,
      inv_pow_eq_rpow_neg he_pos hexp]
  have hprod_inv : (thetaProd lb L)⁻¹ * (sumInvLambdaSq lb L)⁻¹ ≤
      (c_L / P₀) * e ^ ((2 : ℝ) - 2 * (L : ℝ)) := by
    refine (mul_le_mul (inv_anti₀ (mul_pos hcL hP₀_pos) hth_ge) hsinv_inv
      (inv_nonneg.mpr (sumInvLambdaSq_nonneg lb L)) (by positivity)).trans_eq ?_
    have hcL_ne := hcL.ne'; have hP₀_ne := hP₀_pos.ne'; field_simp
  exact (branch1_combine hT M Y hMY hβ hlb_nn hprod_inv hη).trans_eq (by ring)

/-- Second learning-rate scaling branch: exact cancellation $\delta_5 \delta_5^{-1} = 1$ yielding
$\mathcal{O}(e^{1-L} T^{-4})$ for any schedule `lambdaBar` and $e \ge 1$. -/
theorem lr_ub_e_branch2_of_lb1 {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 1 ≤ L) (hT : 1 ≤ T) (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    (hMY : Matrix.toEuclideanLin M.transpose Y ≠ 0) {β β₀ : ℝ} (hβ : 0 < β) (hβ₀ : 0 < β₀)
    (W₀ : MathL2OWeights hiddenWidth L) (lambdaBar : ℕ → ℝ) {e α_e η : ℝ} (he : 1 ≤ e)
    (hlb1 : e ^ (L - 1) * (β ^ 2 * Real.sqrt β / (8 * β₀ ^ 2)) * delta5 M Y β lambdaBar L T *
        (zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * sumLambda M Y β 0 T) *
        (∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + 1)) ≤ α_e ^ 2)
    (hη : η ≤ (1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2) *
        (delta4 M Y β 0 lambdaBar L T)⁻¹ ^ 2 * α_e⁻¹ ^ 2) :
    η ≤ ((3 * Real.sqrt β) / (2 * ‖Y‖ * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2 *
          ∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + 1))) *
        e ^ ((1 : ℝ) - (L : ℝ)) * (T : ℝ) ^ (-4 : ℝ) := by
  set P₁ := ∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + 1)
  set δ₅ := delta5 M Y β lambdaBar L T
  have he_pos : 0 < e := by linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hMY_pos : 0 < ‖Matrix.toEuclideanLin M.transpose Y‖ := norm_pos_iff.mpr hMY
  have hY_pos : 0 < ‖Y‖ := norm_pos_iff.mpr (fun hY ↦ hMY (by simp [hY]))
  have hP₁_pos : 0 < P₁ := prod_spectralNorm_add_one_pos W₀
  have hδ₅_pos : 0 < δ₅ := delta5_pos M Y β lambdaBar L T
  have hpoly_ge : (4 / (3 * β) * ‖Y‖ * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) * (T : ℝ) ^ 4 ≤
      zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * sumLambda M Y β 0 T :=
    (le_of_eq (by ring)).trans (mul_le_mul (zeta1_zero_init_ge (d := d) Y β T)
      (sumLambda_zero_init_ge_cube M Y hβ hT) (by positivity) (zeta1_zero_init_nonneg Y β T))
  have hα_inv : α_e⁻¹ ^ 2 ≤ (e ^ (L - 1) * (β ^ 2 * Real.sqrt β / (8 * β₀ ^ 2)) * δ₅ *
      ((4 / (3 * β) * ‖Y‖ * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2) * (T : ℝ) ^ 4) * P₁)⁻¹ :=
    inv_pow α_e 2 ▸ inv_anti₀ (by positivity)
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly_ge (by positivity))
        hP₁_pos.le).trans hlb1)
  rw [← delta5_eq_inv_delta4_sq] at hη
  refine (hη.trans (mul_le_mul_of_nonneg_left hα_inv (by positivity))).trans_eq ?_
  rw [← inv_pow_pred_eq_rpow he_pos hL,
    ← inv_pow_eq_rpow_neg hT_pos (by norm_num : (-4 : ℝ) = -((4 : ℕ) : ℝ))]
  have := hβ.ne'; have := (Real.sqrt_pos.mpr hβ).ne'; have := hβ₀.ne'; have := hδ₅_pos.ne'
  have := hY_pos.ne'; have := hMY_pos.ne'; have := hP₁_pos.ne'
  have := (pow_pos he_pos (L - 1)).ne'; have := (pow_pos hT_pos 4).ne'
  field_simp; nlinarith [Real.sq_sqrt hβ.le]

/-- Third learning-rate scaling branch keeping the true $\delta_5^{1/3}$ factor explicit. -/
theorem lr_ub_e_branch3_of_lb2 {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 1 ≤ L) (hT : 2 ≤ T) (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    (hMY : Matrix.toEuclideanLin M.transpose Y ≠ 0) {β β₀ : ℝ} (hβ : 0 < β) (hβ₀ : 0 < β₀)
    (W₀ : MathL2OWeights hiddenWidth L) (lambdaBar : ℕ → ℝ) {e α_e η : ℝ} (he : 1 ≤ e)
    (hα_pos : 0 < α_e)
    (hlb2 : e ^ (2 * (L - 1)) * ((1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2)) *
        delta5 M Y β lambdaBar L T *
        (zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * zeta2 M Y β 0 T * sumLambda M Y β 0 T) *
        (L : ℝ) * (∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + 1)) ^ 2 ≤
        α_e ^ 3)
    (hη : η ≤ (1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2) *
        (delta4 M Y β 0 lambdaBar L T)⁻¹ ^ 2 * α_e⁻¹ ^ 2) :
    let K₃ := (2 * (1 + β) * Real.sqrt β / (3 * β₀ ^ 2)) *
      ‖Y‖ * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 3 * (L : ℝ) *
      (∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + 1)) ^ 2
    η ≤ ((1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2) * K₃ ^ (-(2 / 3 : ℝ))) *
        (delta5 M Y β lambdaBar L T) ^ (1 / 3 : ℝ) *
        e ^ ((4 / 3 : ℝ) * ((1 : ℝ) - (L : ℝ))) * (T : ℝ) ^ (-(10 / 3 : ℝ)) := by
  dsimp only
  set P₁ := ∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + 1)
  set δ₅ := delta5 M Y β lambdaBar L T
  set K₃ := (2 * (1 + β) * Real.sqrt β / (3 * β₀ ^ 2)) *
    ‖Y‖ * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 3 * (L : ℝ) * P₁ ^ 2
  have he_pos : 0 < e := by linarith
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hMY_pos : 0 < ‖Matrix.toEuclideanLin M.transpose Y‖ := norm_pos_iff.mpr hMY
  have hY_pos : 0 < ‖Y‖ := norm_pos_iff.mpr (fun hY ↦ hMY (by simp [hY]))
  have hP₁_pos : 0 < P₁ := prod_spectralNorm_add_one_pos W₀
  have hδ₅_pos : 0 < δ₅ := delta5_pos M Y β lambdaBar L T
  have hbp : 0 < 1 + β := by linarith
  have hK₃_pos : 0 < K₃ := by positivity
  have hpoly_ge :
      (4 / (3 * β ^ 2) * ‖Y‖ * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 3) * (T : ℝ) ^ 5 ≤
      zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * zeta2 M Y β 0 T * sumLambda M Y β 0 T :=
    (le_of_eq (by ring)).trans (mul_le_mul (mul_le_mul (zeta1_zero_init_ge (d := d) Y β T)
      (zeta2_zero_init_ge M Y hβ hT) (by positivity) (zeta1_zero_init_nonneg Y β T))
      (sumLambda_zero_init_ge_cube M Y hβ (by omega : 1 ≤ T)) (by positivity)
      (mul_nonneg (zeta1_zero_init_nonneg Y β T) (zeta2_zero_init_nonneg M Y hβ (by omega))))
  set B := e ^ (2 * (L - 1)) * K₃ * δ₅ * (T : ℝ) ^ 5
  have hB_le : B ≤ α_e ^ 3 := by
    have hB_eq : B = e ^ (2 * (L - 1)) * ((1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2)) * δ₅ *
        ((4 / (3 * β ^ 2) * ‖Y‖ * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 3) * (T : ℝ) ^ 5) *
        (L : ℝ) * P₁ ^ 2 := by
      dsimp only [B, K₃]; have := hβ.ne'; have := hβ₀.ne'; field_simp; ring
    rw [hB_eq]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpoly_ge (by positivity)) hL_pos.le) (sq_nonneg _)).trans hlb2
  have hα_inv_sq : α_e⁻¹ ^ 2 ≤ B ^ (-(2 / 3 : ℝ)) := by
    have hr := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < B) hB_le
      (by norm_num : -(2 / 3 : ℝ) ≤ 0)
    rwa [← Real.rpow_natCast α_e 3, ← Real.rpow_mul hα_pos.le,
      show (3 : ℕ) * (-(2 / 3 : ℝ)) = -(2 : ℝ) by norm_num, Real.rpow_neg hα_pos.le,
      Real.rpow_two, ← inv_pow] at hr
  have hB_rpow : B ^ (-(2 / 3 : ℝ)) = e ^ ((4 / 3 : ℝ) * ((1 : ℝ) - (L : ℝ))) *
      K₃ ^ (-(2 / 3 : ℝ)) * δ₅ ^ (-(2 / 3 : ℝ)) * (T : ℝ) ^ (-(10 / 3 : ℝ)) := by
    dsimp only [B]
    have he_exp : (e ^ (2 * (L - 1))) ^ (-(2 / 3 : ℝ)) =
        e ^ ((4 / 3 : ℝ) * ((1 : ℝ) - (L : ℝ))) := by
      rw [← Real.rpow_natCast e (2 * (L - 1)), ← Real.rpow_mul he_pos.le, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_sub hL, Nat.cast_one]; congr 1; ring
    have hT_exp : ((T : ℝ) ^ 5) ^ (-(2 / 3 : ℝ)) = (T : ℝ) ^ (-(10 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast (T : ℝ) 5, ← Real.rpow_mul hT_pos.le]; congr 1; norm_num
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hδ₅_pos.le,
      Real.mul_rpow (by positivity) hK₃_pos.le, he_exp, hT_exp]
  rw [← delta5_eq_inv_delta4_sq] at hη
  refine (hη.trans (mul_le_mul_of_nonneg_left hα_inv_sq (by positivity))).trans_eq ?_
  have hδ_pow : δ₅ * δ₅ ^ (-(2 / 3 : ℝ)) = δ₅ ^ (1 / 3 : ℝ) := by
    calc δ₅ * δ₅ ^ (-(2 / 3 : ℝ)) = δ₅ ^ (1 : ℝ) * δ₅ ^ (-(2 / 3 : ℝ)) := by rw [Real.rpow_one]
      _ = δ₅ ^ (1 / 3 : ℝ) := by rw [← Real.rpow_add hδ₅_pos]; congr 1; norm_num
  rw [hB_rpow, ← hδ_pow]; ring

/-- Third learning-rate scaling branch specialized to `boundedThetaLambdaBar`: unconditional
$\mathcal{O}(e^{\frac{4}{3}(1-L)} T^{-\frac{10}{3}})$ scaling in $e$ for all $e \ge 1$. -/
theorem lr_ub_e_branch3_boundedTheta {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 1 ≤ L) (hT : 2 ≤ T) (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    (hMY : Matrix.toEuclideanLin M.transpose Y ≠ 0) {β β₀ c_L : ℝ}
    (hβ : 0 < β) (hβ₀ : 0 < β₀) (hcL : 0 ≤ c_L)
    (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ)
    (hc : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 ≤ c_hidden ℓ) {e α_e η : ℝ} (he : 1 ≤ e) (hα_pos : 0 < α_e)
    (hlb2 : e ^ (2 * (L - 1)) * ((1 + β) * β ^ 2 * Real.sqrt β / (2 * β₀ ^ 2)) *
        delta5 M Y β (boundedThetaLambdaBar W₀ c_hidden c_L e) L T *
        (zeta1 Y β (0 : EuclideanSpace ℝ (Fin d)) T * zeta2 M Y β 0 T * sumLambda M Y β 0 T) *
        (L : ℝ) * (∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + 1)) ^ 2 ≤
        α_e ^ 3)
    (hη : η ≤ (1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2) *
        (delta4 M Y β 0 (boundedThetaLambdaBar W₀ c_hidden c_L e) L T)⁻¹ ^ 2 * α_e⁻¹ ^ 2) :
    let K₃ := (2 * (1 + β) * Real.sqrt β / (3 * β₀ ^ 2)) *
      ‖Y‖ * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 3 * (L : ℝ) *
      (∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + 1)) ^ 2
    η ≤ ((1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2) * K₃ ^ (-(2 / 3 : ℝ))) *
        (boundedThetaDeltaMin M Y β 0 W₀ c_hidden c_L T) ^ (-(2 / 3 : ℝ)) *
        e ^ ((4 / 3 : ℝ) * ((1 : ℝ) - (L : ℝ))) * (T : ℝ) ^ (-(10 / 3 : ℝ)) := by
  dsimp only
  have hbr := lr_ub_e_branch3_of_lb2 hL hT M Y hMY hβ hβ₀ W₀
    (boundedThetaLambdaBar W₀ c_hidden c_L e) he hα_pos hlb2 hη
  have hδ₅_le := delta5_boundedThetaLambdaBar_le hL (by omega : 1 ≤ T) M Y hβ W₀ c_hidden he hcL hc
  have hδ_pos := boundedThetaDeltaMin_pos M Y β 0 W₀ c_hidden c_L T
  have hrpow : (delta5 M Y β (boundedThetaLambdaBar W₀ c_hidden c_L e) L T) ^ (1 / 3 : ℝ) ≤
      (boundedThetaDeltaMin M Y β 0 W₀ c_hidden c_L T) ^ (-(2 / 3 : ℝ)) := by
    refine (Real.rpow_le_rpow (delta5_pos M Y β _ L T).le hδ₅_le (by norm_num)).trans_eq ?_
    rw [inv_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_neg hδ_pos.le, ← Real.rpow_mul hδ_pos.le]
    congr 1; norm_num
  have hP₁ := (prod_spectralNorm_add_one_pos W₀).le; have hbp : 0 ≤ 1 + β := by linarith
  have hK₃_nn : 0 ≤ (1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2) * ((2 * (1 + β) * Real.sqrt β / (3 * β₀ ^ 2)) *
      ‖Y‖ * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 3 * (L : ℝ) *
      (∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + 1)) ^ 2) ^ (-(2 / 3 : ℝ)) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  exact hbr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrpow hK₃_nn) (Real.rpow_nonneg (by linarith) _))
    (Real.rpow_nonneg (Nat.cast_nonneg T) _))

/-- Fourth learning-rate scaling branch: exact cancellation $\delta_5 \delta_5^{-1} = 1$ yielding
$\mathcal{O}(e^{-TL - 2L + T + 4} T^{-3T - 6})$. -/
theorem lr_ub_e_branch4_of_lb3 {b d : ℕ} {L T : ℕ} (hT : 1 ≤ T)
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    {β β₀ c : ℝ} (hβ : 0 < β) (hβ₀ : 0 < β₀) (hc : 0 < c)
    (lambdaBar : ℕ → ℝ) {e α_e η : ℝ} (he : 0 < e)
    (hlb3 : c * delta5 M Y β lambdaBar L T * e ^ ((T : ℝ) * (L : ℝ) - (T : ℝ) + 2 * (L : ℝ) - 4) *
        (T : ℝ) ^ (3 * (T : ℝ) + 6) ≤ α_e ^ 2)
    (hη : η ≤ (1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2) *
        (delta4 M Y β 0 lambdaBar L T)⁻¹ ^ 2 * α_e⁻¹ ^ 2) :
    η ≤ ((1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2) * c⁻¹) *
        e ^ (-((T : ℝ) * (L : ℝ)) - 2 * (L : ℝ) + (T : ℝ) + 4) * (T : ℝ) ^ (-3 * (T : ℝ) - 6) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hδ₅_pos := delta5_pos M Y β lambdaBar L T
  have hα_inv : α_e⁻¹ ^ 2 ≤ (c * delta5 M Y β lambdaBar L T *
      e ^ ((T : ℝ) * (L : ℝ) - (T : ℝ) + 2 * (L : ℝ) - 4) * (T : ℝ) ^ (3 * (T : ℝ) + 6))⁻¹ :=
    inv_pow α_e 2 ▸ inv_anti₀ (mul_pos (mul_pos (mul_pos hc hδ₅_pos)
      (Real.rpow_pos_of_pos he _)) (Real.rpow_pos_of_pos hT_pos _)) hlb3
  rw [← delta5_eq_inv_delta4_sq] at hη
  refine (hη.trans (mul_le_mul_of_nonneg_left hα_inv (by positivity))).trans_eq ?_
  have he_neg : (e ^ ((T : ℝ) * (L : ℝ) - (T : ℝ) + 2 * (L : ℝ) - 4))⁻¹ =
      e ^ (-((T : ℝ) * (L : ℝ)) - 2 * (L : ℝ) + (T : ℝ) + 4) := by
    rw [← Real.rpow_neg he.le]; congr 1; ring
  have hT_neg : ((T : ℝ) ^ (3 * (T : ℝ) + 6))⁻¹ = (T : ℝ) ^ (-3 * (T : ℝ) - 6) := by
    rw [← Real.rpow_neg hT_pos.le]; congr 1; ring
  rw [mul_inv, mul_inv, mul_inv, he_neg, hT_neg]; have := hδ₅_pos.ne'; field_simp

/-- Fifth learning-rate scaling branch keeping the true $\delta_5$ factor explicit. -/
theorem lr_ub_e_branch5_of_lb4 {b d : ℕ} {L T : ℕ} (hT : 2 ≤ T)
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    (hMY : Matrix.toEuclideanLin M.transpose Y ≠ 0) {β β₀ : ℝ} (hβ : 0 < β) (hβ₀ : 0 < β₀)
    (lambdaBar : ℕ → ℝ) {α_e η : ℝ} (hlb4 : 8 * (1 + β) * zeta2 M Y β 0 T ≤ α_e)
    (hη : η ≤ (1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2) *
        (delta4 M Y β 0 lambdaBar L T)⁻¹ ^ 2 * α_e⁻¹ ^ 2) :
    η ≤ (β ^ 4 / (256 * β₀ ^ 2 * (1 + β) ^ 2 * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2)) *
        delta5 M Y β lambdaBar L T * (T : ℝ) ^ (-2 : ℝ) := by
  have hMY_pos : 0 < ‖Matrix.toEuclideanLin M.transpose Y‖ := norm_pos_iff.mpr hMY
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega); have hbp : 0 < 1 + β := by linarith
  have hlo : 8 * (1 + β) * ((T : ℝ) / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ ≤ α_e :=
    (le_of_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left (zeta2_zero_init_ge M Y hβ hT) (by positivity)).trans hlb4)
  have hlo_pos : 0 < 8 * (1 + β) * ((T : ℝ) / β) * ‖Matrix.toEuclideanLin M.transpose Y‖ := by
    positivity
  have hα_inv_sq : α_e⁻¹ ^ 2 ≤
      (β ^ 2 / (64 * (1 + β) ^ 2 * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2)) *
        (T : ℝ) ^ (-2 : ℝ) := by
    refine (pow_le_pow_left₀ (inv_nonneg.mpr (hlo_pos.le.trans hlo))
      (inv_anti₀ hlo_pos hlo) 2).trans_eq ?_
    rw [← inv_pow_eq_rpow_neg hT_pos (by norm_num : (-2 : ℝ) = -((2 : ℕ) : ℝ))]
    have := hβ.ne'; have := hbp.ne'; have := hMY_pos.ne'; have := hT_pos.ne'; field_simp; ring
  rw [← delta5_eq_inv_delta4_sq] at hη
  refine (hη.trans (mul_le_mul_of_nonneg_left hα_inv_sq
    (mul_nonneg (by positivity) (delta5_pos M Y β lambdaBar L T).le))).trans_eq ?_
  have := hβ₀.ne'; have := hbp.ne'; have := hMY_pos.ne'; field_simp; ring

/-- Fifth learning-rate scaling branch specialized to `boundedThetaLambdaBar`: uniform
$\delta_5 \le \delta_{\min}^{-2}$ yields an $e$-independent $\mathcal{O}(T^{-2})$ bound for
$e \ge 1$. -/
theorem lr_ub_e_branch5_boundedTheta {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L T : ℕ}
    (hL : 1 ≤ L) (hT : 2 ≤ T) (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b))
    (hMY : Matrix.toEuclideanLin M.transpose Y ≠ 0) {β β₀ c_L : ℝ}
    (hβ : 0 < β) (hβ₀ : 0 < β₀) (hcL : 0 ≤ c_L)
    (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ)
    (hc : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 ≤ c_hidden ℓ) {e α_e η : ℝ} (he : 1 ≤ e)
    (hlb4 : 8 * (1 + β) * zeta2 M Y β 0 T ≤ α_e)
    (hη : η ≤ (1 / 4 : ℝ) * (β ^ 2 / β₀ ^ 2) *
        (delta4 M Y β 0 (boundedThetaLambdaBar W₀ c_hidden c_L e) L T)⁻¹ ^ 2 * α_e⁻¹ ^ 2) :
    η ≤ (β ^ 4 / (256 * β₀ ^ 2 * (1 + β) ^ 2 * ‖Matrix.toEuclideanLin M.transpose Y‖ ^ 2)) *
        (boundedThetaDeltaMin M Y β 0 W₀ c_hidden c_L T)⁻¹ ^ 2 * (T : ℝ) ^ (-2 : ℝ) := by
  have hbr := lr_ub_e_branch5_of_lb4 hT M Y hMY hβ hβ₀
    (boundedThetaLambdaBar W₀ c_hidden c_L e) hlb4 hη
  have hδ₅_le := delta5_boundedThetaLambdaBar_le hL (by omega : 1 ≤ T) M Y hβ W₀ c_hidden he hcL hc
  exact hbr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ₅_le (by positivity))
    (Real.rpow_nonneg (Nat.cast_nonneg T) _))

end Papers.arxiv_2501_18092

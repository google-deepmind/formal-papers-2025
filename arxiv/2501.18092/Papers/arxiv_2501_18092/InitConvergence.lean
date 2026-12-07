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
# Repaired End-to-End `T = 1` Initialization-to-Convergence Theorem

Formalizes the repaired end-to-end $T = 1$ convergence guarantee under the hidden-vs-output
perturbation budget $C_L = c_L e^{-(L-1)}$ for Qingyu Song, Wei Lin, and Hong Xu, *"Learning
Provably Improves the Convergence of Gradient Descent"* (`arXiv:2501.18092v6`), all under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2501_18092.boundedThetaC`: repaired perturbation budget $C_\ell$ with
  $C_L = c_L e^{-(L-1)}$.
* `Papers.arxiv_2501_18092.boundedThetaBaseRate`: $e$-independent base descent rate factor at
  $T = 1$.
* `Papers.arxiv_2501_18092.boundedTheta_T1_linear_convergence`: end-to-end $T = 1$
  initialization-to-convergence theorem satisfying `linear_convergence` and
  `linear_convergence_aligned_gd` for all sufficiently large $e \ge 1$ and $0 < \eta \le \eta_0$.

## Source correspondence

* Section 5 (`sec/5_method_init.tex`) combined with `theorem:linear_convergence`
  (`sec/4_method_rate.tex`, lines 99–161) and `eq:l2o_gd_rate` (`sec/3_method_train_gain.tex`,
  lines 105–107): `boundedTheta_T1_linear_convergence`.
-/

public section

open scoped BigOperators Matrix
namespace Papers.arxiv_2501_18092

/-! ### Repaired End-to-End `T = 1` Initialization-to-Convergence Theorem -/

/-- Repaired perturbation budget $C_\ell$: $c_{\mathrm{hidden}}(\ell)$ for hidden layers
$\ell < L$ and $c_L e^{-(L-1)}$ for the output layer $\ell = L$. -/
@[expose] noncomputable def boundedThetaC (L : ℕ) (c_hidden : ℕ → ℝ) (c_L e : ℝ) (ℓ : ℕ) : ℝ :=
  if ℓ < L then c_hidden ℓ else c_L * e⁻¹ ^ (L - 1)

theorem boundedThetaC_def (L : ℕ) (c_hidden : ℕ → ℝ) (c_L e : ℝ) (ℓ : ℕ) :
    boundedThetaC L c_hidden c_L e ℓ =
      if ℓ < L then c_hidden ℓ else c_L * e⁻¹ ^ (L - 1) := by rfl

theorem boundedThetaC_of_lt {L : ℕ} (c_hidden : ℕ → ℝ) (c_L e : ℝ) {ℓ : ℕ} (hℓ : ℓ < L) :
    boundedThetaC L c_hidden c_L e ℓ = c_hidden ℓ := by
  rw [boundedThetaC_def, ite_eq_left_iff.mpr (fun h ↦ absurd hℓ h)]

theorem boundedThetaC_self (L : ℕ) (c_hidden : ℕ → ℝ) (c_L e : ℝ) :
    boundedThetaC L c_hidden c_L e L = c_L * e⁻¹ ^ (L - 1) := by
  rw [boundedThetaC_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl L))]

/-- $e$-independent base descent rate factor at $T = 1$ under $C_L = c_L e^{-(L-1)}$:
$\frac{1}{4}\frac{\beta_0}{\beta^2}\delta_{\min}^2 \alpha_0^2 \gamma_0^2$. -/
@[expose] noncomputable def boundedThetaBaseRate {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β β₀ : ℝ)
    (X₀ : EuclideanSpace ℝ (Fin d)) (W₀ : MathL2OWeights hiddenWidth L)
    (c_hidden : ℕ → ℝ) (c_L : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (β₀ / β ^ 2) * (boundedThetaDeltaMin M Y β X₀ W₀ c_hidden c_L 1) ^ 2 *
    ((mathL2OInnerOutput M Y β W₀ X₀ (L - 1) 1).minSingularValue) ^ 2 *
    (minCoordAbs (leastSquaresGrad M Y X₀)) ^ 2

theorem boundedThetaBaseRate_def {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) (β β₀ : ℝ)
    (X₀ : EuclideanSpace ℝ (Fin d)) (W₀ : MathL2OWeights hiddenWidth L)
    (c_hidden : ℕ → ℝ) (c_L : ℝ) :
    boundedThetaBaseRate M Y β β₀ X₀ W₀ c_hidden c_L =
      (1 / 4 : ℝ) * (β₀ / β ^ 2) * (boundedThetaDeltaMin M Y β X₀ W₀ c_hidden c_L 1) ^ 2 *
        ((mathL2OInnerOutput M Y β W₀ X₀ (L - 1) 1).minSingularValue) ^ 2 *
        (minCoordAbs (leastSquaresGrad M Y X₀)) ^ 2 := by rfl

theorem boundedThetaBaseRate_pos {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (M : Matrix (Fin b) (Fin d) ℝ) (Y : EuclideanSpace ℝ (Fin b)) {β β₀ : ℝ}
    (hβ : 0 < β) (hβ₀ : 0 < β₀) (X₀ : EuclideanSpace ℝ (Fin d))
    (W₀ : MathL2OWeights hiddenWidth L) (c_hidden : ℕ → ℝ) (c_L : ℝ)
    (hα₀ : 0 < (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) 1).minSingularValue)
    (hγ₀ : 0 < minCoordAbs (leastSquaresGrad M Y X₀)) :
    0 < boundedThetaBaseRate M Y β β₀ X₀ W₀ c_hidden c_L := by
  rw [boundedThetaBaseRate_def]
  have hδ := boundedThetaDeltaMin_pos M Y β X₀ W₀ c_hidden c_L 1
  positivity

/-- End-to-end repaired $T = 1$ initialization-to-convergence theorem under
$C_L = c_L e^{-(L-1)}$: for all sufficiently large $e \ge 1$ and all $0 < \eta \le \eta_0$,
the scaled network `scaleHiddenWeights e W₀` satisfies every hypothesis of `linear_convergence`
and `linear_convergence_aligned_gd`. -/
theorem boundedTheta_T1_linear_convergence {b d : ℕ} {hiddenWidth : ℕ → ℕ} {L : ℕ}
    (hL : 2 ≤ L) {M : Matrix (Fin b) (Fin d) ℝ} (Y : EuclideanSpace ℝ (Fin b))
    {β β₀ : ℝ} (hβ : IsBetaSmooth M β) (hRank : HasFullRowRank M β₀)
    (X₀ : EuclideanSpace ℝ (Fin d)) (W₀ : MathL2OWeights hiddenWidth L) (hW₀_out : W₀.output = 0)
    (c_hidden : ℕ → ℝ) (c_L : ℝ)
    (hc : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 < c_hidden ℓ) (hcL : 0 < c_L)
    (hα₀ : 0 < (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) 1).minSingularValue)
    (hγ₀ : 0 < minCoordAbs (leastSquaresGrad M Y X₀))
    (hres_cond : Real.sqrt β *
        (∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ)) *
        repSumLambda M Y β X₀ 1 *
        ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W₀ X₀ 1) - Y‖ ≤
      boundedThetaBaseRate M Y β β₀ X₀ W₀ c_hidden c_L * c_L) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ e : ℝ, E ≤ e →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
        let W_e := scaleHiddenWeights e W₀
        let lambdaBar := boundedThetaLambdaBar W₀ c_hidden c_L e
        let α_e := (mathL2OInnerOutput M Y β W_e X₀ (L - 1) 1).minSingularValue
        let γ_e := minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W_e X₀ (1 - 1)))
        let c_desc := (1 / 2 : ℝ) * symmDescCoeff M Y β β₀ X₀ lambdaBar L 1 α_e γ_e
        (0 < 1 - c_desc * η ∧ 1 - c_desc * η < 1) ∧
        (∀ k : ℕ, mathL2OTrainingLoss M Y β 1 X₀ (mathL2OTrainSeq M Y β 1 X₀ η W_e k) ≤
          (1 - c_desc * η) ^ k * mathL2OTrainingLoss M Y β 1 X₀ W_e) ∧
        ∃ X_star : EuclideanSpace ℝ (Fin d),
          Matrix.toEuclideanLin M X_star = Y ∧
          ∀ k : ℕ, mathL2OTrainingLoss M Y β 1 X₀ (mathL2OTrainSeq M Y β 1 X₀ η W_e k) ≤
            (1 - c_desc * η) ^ k * (β / (1 : ℝ)) * ‖X₀ - X_star‖ ^ 2 := by
  have hL1 : 1 ≤ L := by omega
  have hLpred : 1 ≤ L - 1 := by omega
  set α₀ := (mathL2OInnerOutput M Y β W₀ X₀ (L - 1) 1).minSingularValue
  set γ₀ := minCoordAbs (leastSquaresGrad M Y X₀)
  set res₀ := ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W₀ X₀ 1) - Y‖
  set P₁ := ∏ ℓ ∈ Finset.Icc 1 (L - 1), (spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ)
  set S_pred := ∑ ℓ ∈ Finset.Icc 1 (L - 1), (c_hidden ℓ)⁻¹ ^ 2
  set baseRate := boundedThetaBaseRate M Y β β₀ X₀ W₀ c_hidden c_L
  have hP₁_nn : 0 ≤ P₁ := Finset.prod_nonneg (fun ℓ hℓ ↦
    add_nonneg (spectralNorm_nonneg _) (hc ℓ hℓ).le)
  have hS_nn : 0 ≤ S_pred := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hbase_pos : 0 < baseRate :=
    boundedThetaBaseRate_pos M Y hβ.beta_pos hRank.beta0_pos X₀ W₀ c_hidden c_L hα₀ hγ₀
  let E_hid : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun i : Fin (L - 1) ↦ c_L ^ 2 / c_hidden (i.val + 1) ^ 2)
  let E_G : ℝ := 2 * repGradBound M Y β X₀ 1 * P₁ * c_L ^ 2 * S_pred / α₀
  let E_lin : ℝ := 4 * (β / 2) * (lambdaStep M Y β X₀ 1) ^ 2 *
    ((c_L * P₁) ^ 2 * S_pred) / baseRate
  let E := max 1 (max E_hid (max E_G E_lin))
  refine ⟨E, le_max_left _ _, fun e he ↦ ?_⟩
  have he1 : 1 ≤ e := (le_max_left 1 _).trans he
  have he_pos : 0 < e := by linarith
  have he_hid : E_hid ≤ e := (le_max_left _ _).trans ((le_max_right _ _).trans he)
  have he_G : E_G ≤ e := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans he))
  have he_lin : E_lin ≤ e := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans he))
  set W_e := scaleHiddenWeights e W₀
  set lambdaBar := boundedThetaLambdaBar W₀ c_hidden c_L e
  set C := boundedThetaC L c_hidden c_L e
  have hc_nn : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 ≤ c_hidden ℓ := fun ℓ hℓ ↦ (hc ℓ hℓ).le
  have hlb : ∀ ℓ ∈ Finset.Icc 1 L, 0 < lambdaBar ℓ := fun ℓ hℓ ↦
    boundedThetaLambdaBar_pos W₀ c_hidden he_pos hcL hc hℓ
  have hlb_nn : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ lambdaBar ℓ := fun ℓ hℓ ↦ (hlb ℓ hℓ).le
  have hC_nn : ∀ ℓ ∈ Finset.Icc 1 L, 0 ≤ C ℓ := by
    intro ℓ hℓ
    have hmem := Finset.mem_Icc.mp hℓ
    dsimp only [C]; rw [boundedThetaC_def]
    split_ifs with hlt
    · exact (hc ℓ (Finset.mem_Icc.mpr ⟨hmem.1, by omega⟩)).le
    · have := inv_nonneg.mpr he_pos.le; positivity
  have hW_e_out : W_e.output = 0 := by rw [scaleHiddenWeights_output, hW₀_out]
  have hW₀ : (∀ m < L - 1, spectralNorm (W_e.hidden m) + C (m + 1) ≤ lambdaBar (m + 1)) ∧
      spectralNorm W_e.output + C L ≤ lambdaBar L := by
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · dsimp only [C, lambdaBar]
      rw [scaleHiddenWeights_hidden, spectralNorm_smul, abs_of_nonneg he_pos.le,
        boundedThetaC_of_lt _ _ _ (by omega : m + 1 < L),
        boundedThetaLambdaBar_of_lt _ _ _ _ (by omega : m + 1 < L), Nat.add_sub_cancel]
    · dsimp only [C, lambdaBar]
      rw [hW_e_out, spectralNorm_zero, zero_add, boundedThetaC_self, boundedThetaLambdaBar_self]
  have hα_e : (mathL2OInnerOutput M Y β W_e X₀ (L - 1) 1).minSingularValue =
      e ^ (L - 1) * α₀ :=
    minSingularValue_mathL2OInnerOutput_scaleHiddenWeights M Y β W₀ X₀ 1 hW₀_out he_pos.le
  have hα_e_pos : 0 < (mathL2OInnerOutput M Y β W_e X₀ (L - 1) 1).minSingularValue := by
    rw [hα_e]; positivity
  have hγ_e : minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W_e X₀ (1 - 1))) = γ₀ := by
    rw [Nat.sub_self, mathL2OIterate_zero]
  have hγ_e_pos : 0 < minCoordAbs (leastSquaresGrad M Y
      (mathL2OIterate M Y β W_e X₀ (1 - 1))) := by
    rw [hγ_e]; exact hγ₀
  have hres_e : ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W_e X₀ 1) - Y‖ = res₀ := by
    rw [mathL2OIterate_hidden_irrel_of_output_zero M Y β hW_e_out hW₀_out X₀ 1]
  have hth_le : thetaProd lambdaBar L ≤ c_L * P₁ :=
    thetaProd_boundedThetaLambdaBar_le hL1 W₀ c_hidden he1 hcL.le hc_nn
  have hth_pred_le : thetaProd lambdaBar (L - 1) ≤ e ^ (L - 1) * P₁ := by
    rw [thetaProd_def]
    have hfac : ∀ ℓ ∈ Finset.Icc 1 (L - 1),
        lambdaBar ℓ ≤ e * (spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ) := by
      intro ℓ hℓ
      have hlt : ℓ < L := by have := (Finset.mem_Icc.mp hℓ).2; omega
      dsimp only [lambdaBar]; rw [boundedThetaLambdaBar_of_lt _ _ _ _ hlt]
      have hℓc := (hc ℓ hℓ).le
      nlinarith
    have hnn : ∀ ℓ ∈ Finset.Icc 1 (L - 1), 0 ≤ lambdaBar ℓ := fun ℓ hℓ ↦
      hlb_nn ℓ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hℓ).1,
        (Finset.mem_Icc.mp hℓ).2.trans (Nat.sub_le L 1)⟩)
    calc ∏ ℓ ∈ Finset.Icc 1 (L - 1), lambdaBar ℓ
        ≤ ∏ ℓ ∈ Finset.Icc 1 (L - 1),
            (e * (spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ)) :=
          Finset.prod_le_prod₀ hnn hfac
      _ = (∏ _ℓ ∈ Finset.Icc 1 (L - 1), e) * P₁ := Finset.prod_mul_distrib
      _ = e ^ (L - 1) * P₁ := by rw [Finset.prod_const, Nat.card_Icc]; simp
  have hsinv_pred_le : sumInvLambdaSqPred lambdaBar L ≤ S_pred := by
    rw [sumInvLambdaSqPred_def]
    refine Finset.sum_le_sum (fun ℓ hℓ ↦ ?_)
    have hlt : ℓ < L := by have := (Finset.mem_Icc.mp hℓ).2; omega
    dsimp only [lambdaBar]; rw [boundedThetaLambdaBar_of_lt _ _ _ _ hlt]
    have hcℓ := hc ℓ hℓ
    have hge : c_hidden ℓ ≤ e * spectralNorm (W₀.hidden (ℓ - 1)) + c_hidden ℓ := by
      linarith [mul_nonneg he_pos.le (spectralNorm_nonneg (W₀.hidden (ℓ - 1)))]
    have hi := inv_anti₀ hcℓ hge
    exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hi 2
  have hd4_ge : boundedThetaDeltaMin M Y β X₀ W₀ c_hidden c_L 1 ≤
      repDelta4 M Y β X₀ lambdaBar L 1 := by
    rw [repDelta4_def]
    exact boundedThetaDeltaMin_le_repairedSigmoidDeriv hL1 M Y hβ.beta_pos X₀ W₀ c_hidden he1
      hcL.le hc_nn 1
  set symmC := symmDescCoeff M Y β β₀ X₀ lambdaBar L 1
    (mathL2OInnerOutput M Y β W_e X₀ (L - 1) 1).minSingularValue
    (minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W_e X₀ (1 - 1))))
  set c_desc := (1 / 2 : ℝ) * symmC
  have hsymm_ge : 2 * baseRate * (e ^ (L - 1)) ^ 2 ≤ symmC := by
    dsimp only [symmC]
    rw [symmDescCoeff_def, hα_e, hγ_e]
    have hδ_pos := boundedThetaDeltaMin_pos M Y β X₀ W₀ c_hidden c_L 1
    have hd4_sq : (boundedThetaDeltaMin M Y β X₀ W₀ c_hidden c_L 1) ^ 2 ≤
        (repDelta4 M Y β X₀ lambdaBar L 1) ^ 2 := pow_le_pow_left₀ hδ_pos.le hd4_ge 2
    have hβp := hβ.beta_pos
    have hβ₀p := hRank.beta0_pos
    calc 2 * baseRate * (e ^ (L - 1)) ^ 2
        = (1 / 2 : ℝ) * (β₀ / β ^ 2) *
            (boundedThetaDeltaMin M Y β X₀ W₀ c_hidden c_L 1) ^ 2 *
            (e ^ (L - 1) * α₀) ^ 2 * γ₀ ^ 2 := by
          dsimp only [baseRate, boundedThetaBaseRate]; ring
      _ ≤ (1 / 2 : ℝ) * (β₀ / β ^ 2) * (repDelta4 M Y β X₀ lambdaBar L 1) ^ 2 *
            (e ^ (L - 1) * α₀) ^ 2 * γ₀ ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hd4_sq (by positivity)) (sq_nonneg _)) (sq_nonneg _)
  have hc_ge : baseRate * (e ^ (L - 1)) ^ 2 ≤ c_desc := by
    dsimp only [c_desc]; linarith
  have hc_pos : 0 < c_desc := lt_of_lt_of_le (by positivity) hc_ge
  set B_W := weightStepSumFactor M Y β X₀ lambdaBar L 1
    ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W_e X₀ 1) - Y‖ c_desc
  have hBW_nn : 0 ≤ B_W := by
    dsimp only [B_W]; rw [weightStepSumFactor_def]
    have := (thetaProd_pos hlb).le
    have := repSumLambda_nonneg M Y hβ.beta_pos X₀ 1
    positivity
  have hBW_le : B_W ≤ c_L ^ 2 * (e⁻¹ ^ (L - 1)) ^ 2 := by
    dsimp only [B_W]; rw [weightStepSumFactor_def, hres_e]
    have hsl := repSumLambda_nonneg M Y hβ.beta_pos X₀ 1
    have hnum : Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ 1 * res₀ ≤
        (baseRate * c_L) * c_L := by
      calc Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ 1 * res₀
          ≤ Real.sqrt β * (c_L * P₁) * repSumLambda M Y β X₀ 1 * res₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hth_le (Real.sqrt_nonneg β)) hsl) (norm_nonneg _)
        _ = (Real.sqrt β * P₁ * repSumLambda M Y β X₀ 1 * res₀) * c_L := by ring
        _ ≤ (baseRate * c_L) * c_L := mul_le_mul_of_nonneg_right hres_cond hcL.le
    calc Real.sqrt β * thetaProd lambdaBar L * repSumLambda M Y β X₀ 1 * res₀ / c_desc
        ≤ (baseRate * c_L * c_L) / (baseRate * (e ^ (L - 1)) ^ 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hc_ge
      _ = c_L ^ 2 * (e⁻¹ ^ (L - 1)) ^ 2 := by
          have hbe : baseRate ≠ 0 := hbase_pos.ne'
          rw [inv_pow]; field_simp
  have hBW_le_inv : B_W ≤ c_L ^ 2 * e⁻¹ := by
    have he_inv1 : e⁻¹ ≤ 1 := inv_le_one_of_one_le₀ he1
    have hpow_le : (e⁻¹ ^ (L - 1)) ^ 2 ≤ e⁻¹ := by
      rw [← pow_mul]
      calc e⁻¹ ^ ((L - 1) * 2) ≤ e⁻¹ ^ 1 :=
            pow_le_pow_of_le_one (inv_nonneg.mpr he_pos.le) he_inv1 (by omega)
        _ = e⁻¹ := pow_one e⁻¹
    exact hBW_le.trans (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _))
  have h1 : ∀ m < L - 1, B_W / lambdaBar (m + 1) ≤ C (m + 1) := by
    intro m hm
    dsimp only [C, lambdaBar]
    rw [boundedThetaC_of_lt _ _ _ (by omega : m + 1 < L),
      boundedThetaLambdaBar_of_lt _ _ _ _ (by omega : m + 1 < L), Nat.add_sub_cancel]
    have hcm : 0 < c_hidden (m + 1) := hc (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hlam_ge : c_hidden (m + 1) ≤ e * spectralNorm (W₀.hidden m) + c_hidden (m + 1) := by
      linarith [mul_nonneg he_pos.le (spectralNorm_nonneg (W₀.hidden m))]
    have hsup : c_L ^ 2 / c_hidden (m + 1) ^ 2 ≤ e := by
      have hi : c_L ^ 2 / c_hidden ((⟨m, hm⟩ : Fin (L - 1)).val + 1) ^ 2 ≤ E_hid :=
        Finset.le_sup' (fun i : Fin (L - 1) ↦ c_L ^ 2 / c_hidden (i.val + 1) ^ 2)
          (Finset.mem_univ ⟨m, hm⟩)
      exact hi.trans he_hid
    rw [div_le_iff₀ (sq_pos_of_pos hcm)] at hsup
    have hBW_cm : B_W ≤ c_hidden (m + 1) ^ 2 := by
      calc B_W ≤ c_L ^ 2 * e⁻¹ := hBW_le_inv
        _ ≤ (e * c_hidden (m + 1) ^ 2) * e⁻¹ := mul_le_mul_of_nonneg_right hsup (by positivity)
        _ = c_hidden (m + 1) ^ 2 := by field_simp
    calc B_W / (e * spectralNorm (W₀.hidden m) + c_hidden (m + 1))
        ≤ B_W / c_hidden (m + 1) := div_le_div_of_nonneg_left hBW_nn hcm hlam_ge
      _ ≤ c_hidden (m + 1) ^ 2 / c_hidden (m + 1) :=
          div_le_div_of_nonneg_right hBW_cm hcm.le
      _ = c_hidden (m + 1) := by field_simp
  have h2 : B_W / lambdaBar L ≤ C L := by
    dsimp only [C, lambdaBar]
    rw [boundedThetaC_self, boundedThetaLambdaBar_self]
    have hL_pos : 0 < c_L * e⁻¹ ^ (L - 1) := by
      have := inv_pos.mpr he_pos; positivity
    calc B_W / (c_L * e⁻¹ ^ (L - 1))
        ≤ (c_L ^ 2 * (e⁻¹ ^ (L - 1)) ^ 2) / (c_L * e⁻¹ ^ (L - 1)) :=
          div_le_div_of_nonneg_right hBW_le hL_pos.le
      _ = c_L * e⁻¹ ^ (L - 1) := by field_simp
  have he_le_pow : e ≤ e ^ (L - 1) := by
    calc e = e ^ 1 := (pow_one e).symm
      _ ≤ e ^ (L - 1) := pow_le_pow_right₀ he1 hLpred
  have he_le_sq : e ≤ (e ^ (L - 1)) ^ 2 := by
    have h1_le : 1 ≤ e ^ (L - 1) := one_le_pow₀ he1
    exact he_le_pow.trans (by nlinarith)
  have hXd0 : (1 / 2 : ℝ) * repDelta1 M Y β X₀ lambdaBar L (1 - 1) * thetaProd lambdaBar L *
      (B_W * sumInvLambdaSq lambdaBar L) = 0 := by simp
  have h3 : (1 + β) * thetaProd lambdaBar (L - 1) *
        ((1 / 2 : ℝ) * repDelta1 M Y β X₀ lambdaBar L (1 - 1) * thetaProd lambdaBar L *
          (B_W * sumInvLambdaSq lambdaBar L)) +
      repGradBound M Y β X₀ 1 * thetaProd lambdaBar (L - 1) *
        (B_W * sumInvLambdaSqPred lambdaBar L) ≤
      (1 / 2 : ℝ) * (mathL2OInnerOutput M Y β W_e X₀ (L - 1) 1).minSingularValue := by
    rw [hXd0, mul_zero, zero_add, hα_e]
    have hgb := repGradBound_nonneg M Y hβ.beta_pos X₀ 1
    have hthp_nn := thetaProd_nonneg (fun ℓ hℓ ↦ hlb_nn ℓ (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hℓ).1, (Finset.mem_Icc.mp hℓ).2.trans (Nat.sub_le L 1)⟩))
    have hsp_nn := sumInvLambdaSqPred_nonneg lambdaBar L
    have he_inv_sq : e ^ (L - 1) * (e⁻¹ ^ (L - 1)) ^ 2 ≤ 1 := by
      have h1 : e ^ (L - 1) * e⁻¹ ^ (L - 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ he_pos.ne', one_pow]
      have h2 : e⁻¹ ^ (L - 1) ≤ 1 :=
        pow_le_one₀ (inv_nonneg.mpr he_pos.le) (inv_le_one_of_one_le₀ he1)
      calc e ^ (L - 1) * (e⁻¹ ^ (L - 1)) ^ 2
          = (e ^ (L - 1) * e⁻¹ ^ (L - 1)) * e⁻¹ ^ (L - 1) := by ring
        _ = e⁻¹ ^ (L - 1) := by rw [h1, one_mul]
        _ ≤ 1 := h2
    have hLHS : repGradBound M Y β X₀ 1 * thetaProd lambdaBar (L - 1) *
          (B_W * sumInvLambdaSqPred lambdaBar L) ≤
        repGradBound M Y β X₀ 1 * P₁ * c_L ^ 2 * S_pred := by
      calc repGradBound M Y β X₀ 1 * thetaProd lambdaBar (L - 1) *
            (B_W * sumInvLambdaSqPred lambdaBar L)
          ≤ repGradBound M Y β X₀ 1 * (e ^ (L - 1) * P₁) *
              ((c_L ^ 2 * (e⁻¹ ^ (L - 1)) ^ 2) * S_pred) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hth_pred_le hgb)
              (mul_le_mul hBW_le hsinv_pred_le hsp_nn (by positivity))
              (mul_nonneg hBW_nn hsp_nn)
              (mul_nonneg hgb (mul_nonneg (pow_nonneg he_pos.le _) hP₁_nn))
        _ = (repGradBound M Y β X₀ 1 * P₁ * c_L ^ 2 * S_pred) *
              (e ^ (L - 1) * (e⁻¹ ^ (L - 1)) ^ 2) := by ring
        _ ≤ (repGradBound M Y β X₀ 1 * P₁ * c_L ^ 2 * S_pred) * 1 :=
            mul_le_mul_of_nonneg_left he_inv_sq (by positivity)
        _ = repGradBound M Y β X₀ 1 * P₁ * c_L ^ 2 * S_pred := mul_one _
    have hG_le : repGradBound M Y β X₀ 1 * P₁ * c_L ^ 2 * S_pred ≤ (1 / 2 : ℝ) * e * α₀ := by
      have hG := he_G
      dsimp only [E_G] at hG
      rw [div_le_iff₀ hα₀] at hG
      linarith
    calc repGradBound M Y β X₀ 1 * thetaProd lambdaBar (L - 1) *
          (B_W * sumInvLambdaSqPred lambdaBar L)
        ≤ (1 / 2 : ℝ) * e * α₀ := hLHS.trans hG_le
      _ ≤ (1 / 2 : ℝ) * (e ^ (L - 1) * α₀) := by
          have hmul : (1 / 2 : ℝ) * e ≤ (1 / 2 : ℝ) * e ^ (L - 1) :=
            mul_le_mul_of_nonneg_left he_le_pow (by norm_num)
          calc (1 / 2 : ℝ) * e * α₀
              ≤ ((1 / 2 : ℝ) * e ^ (L - 1)) * α₀ := mul_le_mul_of_nonneg_right hmul hα₀.le
            _ = (1 / 2 : ℝ) * (e ^ (L - 1) * α₀) := by ring
  have h4 : β * ((1 / 2 : ℝ) * repDelta1 M Y β X₀ lambdaBar L (1 - 1) * thetaProd lambdaBar L *
      (B_W * sumInvLambdaSq lambdaBar L)) ≤
      (1 / 2 : ℝ) * minCoordAbs (leastSquaresGrad M Y (mathL2OIterate M Y β W_e X₀ (1 - 1))) := by
    rw [hXd0, mul_zero, hγ_e]
    exact mul_nonneg (by norm_num) (minCoordAbs_nonneg _)
  have h5 : linStepErrCoeff M Y β X₀ lambdaBar L 1 ≤ (1 / 4 : ℝ) * symmC := by
    rw [linStepErrCoeff_one M Y hβ.beta_pos.ne' X₀ lambdaBar L]
    have hth_sq : thetaProd lambdaBar L ^ 2 ≤ (c_L * P₁) ^ 2 :=
      pow_le_pow_left₀ (thetaProd_nonneg hlb_nn) hth_le 2
    have hβp := hβ.beta_pos
    have hLHS : (β / 2) * (lambdaStep M Y β X₀ 1) ^ 2 *
          (thetaProd lambdaBar L ^ 2 * sumInvLambdaSqPred lambdaBar L) ≤
        (β / 2) * (lambdaStep M Y β X₀ 1) ^ 2 * ((c_L * P₁) ^ 2 * S_pred) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hth_sq hsinv_pred_le (sumInvLambdaSqPred_nonneg _ _) (by positivity))
        (by positivity)
    have hlin_bd : (β / 2) * (lambdaStep M Y β X₀ 1) ^ 2 * ((c_L * P₁) ^ 2 * S_pred) ≤
        (1 / 4 : ℝ) * (2 * baseRate * e) := by
      have hl := he_lin
      dsimp only [E_lin] at hl
      rw [div_le_iff₀ hbase_pos] at hl
      have hbe_nn : 0 ≤ e * baseRate := mul_nonneg he_pos.le hbase_pos.le
      linarith
    calc (β / 2) * (lambdaStep M Y β X₀ 1) ^ 2 *
          (thetaProd lambdaBar L ^ 2 * sumInvLambdaSqPred lambdaBar L)
        ≤ (1 / 4 : ℝ) * (2 * baseRate * e) := hLHS.trans hlin_bd
      _ ≤ (1 / 4 : ℝ) * (2 * baseRate * (e ^ (L - 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he_le_sq (by positivity))
            (by norm_num)
      _ ≤ (1 / 4 : ℝ) * symmC := mul_le_mul_of_nonneg_left hsymm_ge (by norm_num)
  let η₀ := min (((1 / 4 : ℝ) * symmC) /
      (quadStepErrCoeff M Y β X₀ lambdaBar L 1 +
        asymErrorCoeff M Y β X₀ lambdaBar L 1 * res₀ + 1))
    (1 / (2 * ((1 / 2 : ℝ) * symmC)))
  have hη₀_pos : 0 < η₀ := learningRateBound_pos M Y hβ.beta_pos hRank.beta0_pos X₀ lambdaBar
    hlb hα_e_pos hγ_e_pos (norm_nonneg _)
  refine ⟨η₀, hη₀_pos, fun η hη hη_le ↦ ?_⟩
  have hη_q : η ≤ ((1 / 4 : ℝ) * symmC) /
      (quadStepErrCoeff M Y β X₀ lambdaBar L 1 +
        asymErrorCoeff M Y β X₀ lambdaBar L 1 * res₀ + 1) :=
    hη_le.trans (min_le_left _ _)
  have hη_c : η ≤ 1 / (2 * c_desc) := hη_le.trans (min_le_right _ _)
  have hsymm_pos : 0 < symmC :=
    symmDescCoeff_pos M Y hβ.beta_pos hRank.beta0_pos X₀ lambdaBar L 1 hα_e_pos hγ_e_pos
  have hq_nn := quadStepErrCoeff_nonneg M Y β X₀ lambdaBar L 1
  have ha_nn := asymErrorCoeff_nonneg M Y hβ.beta_pos X₀ hlb_nn 1
  have hres₀_nn : 0 ≤ res₀ := norm_nonneg _
  have hden_pos : 0 < quadStepErrCoeff M Y β X₀ lambdaBar L 1 +
      asymErrorCoeff M Y β X₀ lambdaBar L 1 * res₀ + 1 := by
    positivity
  have h6 : (quadStepErrCoeff M Y β X₀ lambdaBar L 1 +
      asymErrorCoeff M Y β X₀ lambdaBar L 1 *
        ‖Matrix.toEuclideanLin M (mathL2OIterate M Y β W_e X₀ 1) - Y‖) * η ≤
      (1 / 4 : ℝ) * symmC := by
    rw [hres_e]
    have hmul : (quadStepErrCoeff M Y β X₀ lambdaBar L 1 +
        asymErrorCoeff M Y β X₀ lambdaBar L 1 * res₀) * η ≤
        (quadStepErrCoeff M Y β X₀ lambdaBar L 1 +
          asymErrorCoeff M Y β X₀ lambdaBar L 1 * res₀) *
          (((1 / 4 : ℝ) * symmC) /
            (quadStepErrCoeff M Y β X₀ lambdaBar L 1 +
              asymErrorCoeff M Y β X₀ lambdaBar L 1 * res₀ + 1)) :=
      mul_le_mul_of_nonneg_left hη_q (add_nonneg hq_nn (mul_nonneg ha_nn hres₀_nn))
    have hfrac : (quadStepErrCoeff M Y β X₀ lambdaBar L 1 +
        asymErrorCoeff M Y β X₀ lambdaBar L 1 * res₀) /
        (quadStepErrCoeff M Y β X₀ lambdaBar L 1 +
          asymErrorCoeff M Y β X₀ lambdaBar L 1 * res₀ + 1) ≤ 1 := by
      exact div_le_one_of_le₀ (by linarith) hden_pos.le
    calc (quadStepErrCoeff M Y β X₀ lambdaBar L 1 +
          asymErrorCoeff M Y β X₀ lambdaBar L 1 * res₀) * η
        ≤ (quadStepErrCoeff M Y β X₀ lambdaBar L 1 +
            asymErrorCoeff M Y β X₀ lambdaBar L 1 * res₀) *
            (((1 / 4 : ℝ) * symmC) /
              (quadStepErrCoeff M Y β X₀ lambdaBar L 1 +
                asymErrorCoeff M Y β X₀ lambdaBar L 1 * res₀ + 1)) := hmul
      _ = ((quadStepErrCoeff M Y β X₀ lambdaBar L 1 +
            asymErrorCoeff M Y β X₀ lambdaBar L 1 * res₀) /
            (quadStepErrCoeff M Y β X₀ lambdaBar L 1 +
              asymErrorCoeff M Y β X₀ lambdaBar L 1 * res₀ + 1)) * ((1 / 4 : ℝ) * symmC) := by
          ring
      _ ≤ 1 * ((1 / 4 : ℝ) * symmC) := mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = (1 / 4 : ℝ) * symmC := one_mul _
  have h7 : c_desc * η < 1 := by
    have hmul : c_desc * η ≤ c_desc * (1 / (2 * c_desc)) :=
      mul_le_mul_of_nonneg_left hη_c hc_pos.le
    have hhalf : c_desc * (1 / (2 * c_desc)) = 1 / 2 := by field_simp
    linarith
  have hconv := linear_convergence hL1 (le_refl 1) Y hβ hRank X₀ W_e lambdaBar C hlb hC_nn hW₀
    hη hα_e_pos hγ_e_pos h1 h2 h3 h4 h5 h6 h7
  have halign := linear_convergence_aligned_gd hL1 (le_refl 1) Y hβ hRank X₀ W_e hW_e_out
    lambdaBar C hlb hC_nn hW₀ hη hα_e_pos hγ_e_pos h1 h2 h3 h4 h5 h6 h7
  exact ⟨hconv.1, hconv.2, by simpa using halign⟩

end Papers.arxiv_2501_18092

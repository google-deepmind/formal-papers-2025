module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank E. Curtis, Shima Dezfulian, Andreas
   Waechter, "An interior-point algorithm for continuous nonlinearly constrained optimization
   with noisy function and derivative evaluations", arXiv:2502.11302 (v1),
   https://arxiv.org/abs/2502.11302, DOI: https://doi.org/10.1007/s10107-026-02433-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11302.NullspaceFinsler

/-!
# Jacobian Noise-Level Assumption and Stewart Oblique-Projection Bound (`arxiv-2502.11302`)

Formalizes `Assumption 4.4` (`AssumptionNoiseLevel`), sufficiency for small
`ε_J`, the Stewart oblique-projection difference bound (`(41)`), the shared
`l2_opNorm_inv_mul_transpose_sub_le` estimate, and positive/negative `Fin 2` witnesses.

## Main declarations

- `AssumptionNoiseLevel`, `assumptionNoiseLevel_def`, `assumptionNoiseLevel_iff`.
- `l2_opNorm_inv_mul_transpose_sub_le`, `assumptionNoiseLevel_of_epsJ_eq_zero`,
  `assumptionNoiseLevel_of_epsJ_small`.
- `l2_opNorm_obliqueComplProj_sub_le_of_assumptionNoiseLevel`.
- `exists_assumptionNoiseLevel_witness_fin2`, `exists_not_assumptionNoiseLevel_witness_fin2`.

## Source correspondence

* `body.tex`, `body.tex:569-610` (`Assumption 4.4`, `Eq. (41)`).

## Formalization notes

* Schur-complement transpose (`body.tex:573, 605`): repairs missing transpose `^T` and missing
  index `k` in `(J̄_k Γ̄_k⁻¹ J̄_kᵀ)⁻¹`.
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

section NoiseLevelHelpers

private lemma norm_le_add_of_sub_le {E : Type*} [NormedAddCommGroup E] {a b : E} {M δ : ℝ}
    (hb : ‖b‖ ≤ M) (h : ‖b - a‖ ≤ δ) : ‖a‖ ≤ M + δ := by
  have h1 := norm_le_norm_sub_add a b; rw [norm_sub_rev] at h1; linarith only [h1, hb, h]
private lemma l2_opNorm_transpose_eq {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p]
    [DecidableEq p] (A : Matrix m p ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

end NoiseLevelHelpers

/-! ### 4. Jacobian Noise-Level Assumption (`Assumption 4.4`) and Stewart Bound -/
section NoiseLevelAndStewart
variable {n q : ℕ}
section NoiseLevelDef
variable (P : NlpProblem n q) (O : NoisyOracle n q) (ε : NoiseBounds)
  (zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q))
  (WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ) (kJ : ℕ) (lam : ℝ)

/-- Repaired Jacobian perturbation assumption (`Assumption 4.4`, Formalization Note 4)
with transpose `(J̄_k Γ̄_k⁻¹ J̄_kᵀ)⁻¹` and tail index `k ≥ k_J`. -/
@[expose] def AssumptionNoiseLevel : Prop := ∀ k, kJ ≤ k →
  ‖(P.trueBarrierJac (zSeq k) * (gammaMat (WSeq k) lam (P.trueBarrierJac (zSeq k)))⁻¹ *
      (P.trueBarrierJac (zSeq k))ᵀ)⁻¹‖ * (‖P.trueBarrierJac (zSeq k)‖ *
      ‖(gammaMat (WSeq k) lam (O.barrierJac (zSeq k)))⁻¹ * (O.barrierJac (zSeq k))ᵀ -
        (gammaMat (WSeq k) lam (P.trueBarrierJac (zSeq k)))⁻¹ * (P.trueBarrierJac (zSeq k))ᵀ‖ +
    ‖(gammaMat (WSeq k) lam (P.trueBarrierJac (zSeq k)))⁻¹ *
      (P.trueBarrierJac (zSeq k))ᵀ‖ * ε.epsJ +
    ‖(gammaMat (WSeq k) lam (O.barrierJac (zSeq k)))⁻¹ * (O.barrierJac (zSeq k))ᵀ -
      (gammaMat (WSeq k) lam (P.trueBarrierJac (zSeq k)))⁻¹ *
        (P.trueBarrierJac (zSeq k))ᵀ‖ * ε.epsJ) < 1
/-- Definitional unfolding of `AssumptionNoiseLevel`. -/
theorem assumptionNoiseLevel_def :
    AssumptionNoiseLevel P O ε zSeq WSeq kJ lam ↔ ∀ k, kJ ≤ k →
      let J := O.barrierJac (zSeq k); let JBar := P.trueBarrierJac (zSeq k)
      let Γ := gammaMat (WSeq k) lam J; let ΓBar := gammaMat (WSeq k) lam JBar
      ‖(JBar * ΓBar⁻¹ * JBarᵀ)⁻¹‖ * (‖JBar‖ * ‖Γ⁻¹ * Jᵀ - ΓBar⁻¹ * JBarᵀ‖ +
        ‖ΓBar⁻¹ * JBarᵀ‖ * ε.epsJ + ‖Γ⁻¹ * Jᵀ - ΓBar⁻¹ * JBarᵀ‖ * ε.epsJ) < 1 := by rfl
/-- Characterization of `AssumptionNoiseLevel`. -/
theorem assumptionNoiseLevel_iff : AssumptionNoiseLevel P O ε zSeq WSeq kJ lam ↔ ∀ k, kJ ≤ k →
  ‖(P.trueBarrierJac (zSeq k) * (gammaMat (WSeq k) lam (P.trueBarrierJac (zSeq k)))⁻¹ *
      (P.trueBarrierJac (zSeq k))ᵀ)⁻¹‖ * (‖P.trueBarrierJac (zSeq k)‖ *
      ‖(gammaMat (WSeq k) lam (O.barrierJac (zSeq k)))⁻¹ * (O.barrierJac (zSeq k))ᵀ -
        (gammaMat (WSeq k) lam (P.trueBarrierJac (zSeq k)))⁻¹ * (P.trueBarrierJac (zSeq k))ᵀ‖ +
    ‖(gammaMat (WSeq k) lam (P.trueBarrierJac (zSeq k)))⁻¹ *
      (P.trueBarrierJac (zSeq k))ᵀ‖ * ε.epsJ +
    ‖(gammaMat (WSeq k) lam (O.barrierJac (zSeq k)))⁻¹ * (O.barrierJac (zSeq k))ᵀ -
      (gammaMat (WSeq k) lam (P.trueBarrierJac (zSeq k)))⁻¹ *
        (P.trueBarrierJac (zSeq k))ᵀ‖ * ε.epsJ) < 1 := by rfl
end NoiseLevelDef

/-- Perturbation bound on `Γ⁻¹ Jᵀ - Γ̄⁻¹ J̄ᵀ` for `l2_opNorm_obliqueComplProj_sub_le`. -/
theorem l2_opNorm_inv_mul_transpose_sub_le
    {W : Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} {J JBar : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {lam σΓ JSup δJ : ℝ} (hlam : 0 ≤ lam) (hσΓ : 0 < σΓ) (hΓ : (gammaMat W lam J).PosDef)
    (hΓBar : (gammaMat W lam JBar).PosDef) (hΓ_inv : ‖(gammaMat W lam J)⁻¹‖ ≤ σΓ⁻¹)
    (hΓBar_inv : ‖(gammaMat W lam JBar)⁻¹‖ ≤ σΓ⁻¹) (hJBar : ‖JBar‖ ≤ JSup)
    (hJ_err : ‖JBar - J‖ ≤ δJ) :
    ‖(gammaMat W lam J)⁻¹ * Jᵀ - (gammaMat W lam JBar)⁻¹ * JBarᵀ‖ ≤
      σΓ⁻¹ * δJ + lam * σΓ ^ (-2 : ℤ) * (δJ * (δJ + 2 * JSup)) * JSup := by
  let Γ := gammaMat W lam J; let ΓBar := gammaMat W lam JBar
  have hδJ : 0 ≤ δJ := (norm_nonneg _).trans hJ_err
  have hΓ_diff : ‖Γ⁻¹ - ΓBar⁻¹‖ ≤ lam * σΓ ^ (-2 : ℤ) * δJ * (δJ + 2 * JSup) :=
    (l2_opNorm_inv_gammaMat_sub_le hlam hσΓ hΓ hΓBar hΓ_inv hΓBar_inv hJ_err).trans <|
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hJBar zero_le_two))
        (mul_nonneg (mul_nonneg hlam (zpow_nonneg hσΓ.le (-2))) hδJ)
  calc ‖Γ⁻¹ * Jᵀ - ΓBar⁻¹ * JBarᵀ‖ ≤ ‖Γ⁻¹‖ * ‖(J - JBar)ᵀ‖ + ‖Γ⁻¹ - ΓBar⁻¹‖ * ‖JBarᵀ‖ := by
        rw [show Γ⁻¹ * Jᵀ - ΓBar⁻¹ * JBarᵀ = Γ⁻¹ * (J - JBar)ᵀ + (Γ⁻¹ - ΓBar⁻¹) * JBarᵀ by
          rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]; abel]
        exact (norm_add_le _ _).trans
          (add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))
    _ ≤ σΓ⁻¹ * δJ + (lam * σΓ ^ (-2 : ℤ) * δJ * (δJ + 2 * JSup)) * JSup := by
        rw [l2_opNorm_transpose_eq, l2_opNorm_transpose_eq JBar]
        exact add_le_add (mul_le_mul hΓ_inv (by rw [norm_sub_rev]; exact hJ_err) (norm_nonneg _)
            (inv_nonneg.mpr hσΓ.le))
          (mul_le_mul hΓ_diff hJBar (norm_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg hlam (zpow_nonneg hσΓ.le (-2))) hδJ)
              (add_nonneg hδJ (mul_nonneg zero_le_two ((norm_nonneg _).trans hJBar)))))
    _ = _ := by ring

/-- At zero Jacobian noise (`ε_J = 0` and `J_k = J̄_k`), `AssumptionNoiseLevel` holds. -/
theorem assumptionNoiseLevel_of_epsJ_eq_zero {P : NlpProblem n q} {O : NoisyOracle n q}
    {ε : NoiseBounds} {zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} {kJ : ℕ} {lam : ℝ}
    (hepsJ : ε.epsJ = 0) (hJ : ∀ k, kJ ≤ k → O.barrierJac (zSeq k) = P.trueBarrierJac (zSeq k)) :
    AssumptionNoiseLevel P O ε zSeq WSeq kJ lam := fun k hk ↦ by simp [hepsJ, hJ k hk]

/-- For uniformly bounded `J̄_k`, `W_k`, `(J̄_k J̄_kᵀ)⁻¹`, and coercivity `σ_Γ > 0`,
`AssumptionNoiseLevel` holds for sufficiently small `0 ≤ ε_J < δ` (`body.tex:578`). -/
theorem assumptionNoiseLevel_of_epsJ_small {P : NlpProblem n q}
    {zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} {kJ : ℕ} {lam : ℝ}
    {κW JSup σBarJ σΓ : ℝ} (hlam : 0 ≤ lam) (hκW : 0 ≤ κW) (hJSup : 0 ≤ JSup)
    (hσBarJ : 0 ≤ σBarJ) (hσΓ : 0 < σΓ)
    (hW : ∀ k, ‖WSeq k‖ ≤ κW) (hJBar : ∀ k, ‖P.trueBarrierJac (zSeq k)‖ ≤ JSup)
    (hΓBar_pd : ∀ k, kJ ≤ k → (gammaMat (WSeq k) lam (P.trueBarrierJac (zSeq k))).PosDef)
    (hJJBar_pd : ∀ k, kJ ≤ k → (P.trueBarrierJac (zSeq k) * (P.trueBarrierJac (zSeq k))ᵀ).PosDef)
    (hΓBar_inv : ∀ k, kJ ≤ k → ‖(gammaMat (WSeq k) lam (P.trueBarrierJac (zSeq k)))⁻¹‖ ≤ σΓ⁻¹)
    (hJJBar_inv : ∀ k, kJ ≤ k →
      ‖(P.trueBarrierJac (zSeq k) * (P.trueBarrierJac (zSeq k))ᵀ)⁻¹‖ ≤ σBarJ) :
    ∃ δ > 0, ∀ (O : NoisyOracle n q) (ε : NoiseBounds), 0 ≤ ε.epsJ → ε.epsJ < δ →
      (∀ k, kJ ≤ k → ‖P.trueBarrierJac (zSeq k) - O.barrierJac (zSeq k)‖ ≤ ε.epsJ) →
      (∀ k, kJ ≤ k → (gammaMat (WSeq k) lam (O.barrierJac (zSeq k))).PosDef) →
      (∀ k, kJ ≤ k → ‖(gammaMat (WSeq k) lam (O.barrierJac (zSeq k)))⁻¹‖ ≤ σΓ⁻¹) →
      AssumptionNoiseLevel P O ε zSeq WSeq kJ lam := by
  let K := σΓ⁻¹ + lam * σΓ ^ (-2 : ℤ) * (1 + 2 * JSup) * JSup
  let S := (κW + lam * JSup ^ 2) * σBarJ; let C := JSup * K + σΓ⁻¹ * JSup + K
  have hK_nn : 0 ≤ K := by have : 0 ≤ σΓ ^ (-2 : ℤ) := zpow_nonneg hσΓ.le (-2); positivity
  have hS_nn : 0 ≤ S := mul_nonneg (add_nonneg hκW (mul_nonneg hlam (sq_nonneg _))) hσBarJ
  refine ⟨min 1 (1 / (S * C + 1)), lt_min zero_lt_one (div_pos zero_lt_one (by positivity)),
    fun O ε heps_nn heps_lt hJ_err hΓ_pd hΓ_inv k hk ↦ ?_⟩
  have heps1 : ε.epsJ ≤ 1 := (heps_lt.trans_le (min_le_left (1 : ℝ) _)).le
  let J := O.barrierJac (zSeq k); let JBar := P.trueBarrierJac (zSeq k)
  let Γ := gammaMat (WSeq k) lam J; let ΓBar := gammaMat (WSeq k) lam JBar
  have hSchur : ‖(JBar * ΓBar⁻¹ * JBarᵀ)⁻¹‖ ≤ S :=
    ((hΓBar_pd k hk).l2_opNorm_inv_mul_inv_transpose_le (hJJBar_pd k hk)).trans <|
      mul_le_mul ((l2_opNorm_gammaMat_le (WSeq k) lam JBar).trans <| by
        rw [abs_of_nonneg hlam]; exact add_le_add (hW k) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hJBar k) 2) hlam))
        (hJJBar_inv k hk) (norm_nonneg _) (add_nonneg hκW (mul_nonneg hlam (sq_nonneg _)))
  have hB_diff : ‖Γ⁻¹ * Jᵀ - ΓBar⁻¹ * JBarᵀ‖ ≤ ε.epsJ * K := by
    refine (l2_opNorm_inv_mul_transpose_sub_le hlam hσΓ (hΓ_pd k hk) (hΓBar_pd k hk)
      (hΓ_inv k hk) (hΓBar_inv k hk) (hJBar k) (hJ_err k hk)).trans ?_
    calc σΓ⁻¹ * ε.epsJ + lam * σΓ ^ (-2 : ℤ) * (ε.epsJ * (ε.epsJ + 2 * JSup)) * JSup
        ≤ σΓ⁻¹ * ε.epsJ + lam * σΓ ^ (-2 : ℤ) * (ε.epsJ * (1 + 2 * JSup)) * JSup := by
          have : 0 ≤ σΓ ^ (-2 : ℤ) := zpow_nonneg hσΓ.le (-2); gcongr
      _ = ε.epsJ * K := by dsimp only [K]; ring
  have hBBar : ‖ΓBar⁻¹ * JBarᵀ‖ ≤ σΓ⁻¹ * JSup := (Matrix.l2_opNorm_mul _ _).trans <| by
    rw [l2_opNorm_transpose_eq]
    exact mul_le_mul (hΓBar_inv k hk) (hJBar k) (norm_nonneg _) (inv_nonneg.mpr hσΓ.le)
  have hinner : ‖JBar‖ * ‖Γ⁻¹ * Jᵀ - ΓBar⁻¹ * JBarᵀ‖ + ‖ΓBar⁻¹ * JBarᵀ‖ * ε.epsJ +
      ‖Γ⁻¹ * Jᵀ - ΓBar⁻¹ * JBarᵀ‖ * ε.epsJ ≤ ε.epsJ * C :=
    (add_le_add (add_le_add (mul_le_mul (hJBar k) hB_diff (norm_nonneg _) hJSup)
      (mul_le_mul_of_nonneg_right hBBar heps_nn))
      (mul_le_mul hB_diff heps1 heps_nn (mul_nonneg heps_nn hK_nn))).trans_eq
      (by dsimp only [C]; ring)
  calc ‖(JBar * ΓBar⁻¹ * JBarᵀ)⁻¹‖ * _ ≤ S * (ε.epsJ * C) :=
        mul_le_mul hSchur hinner (by positivity) hS_nn
    _ ≤ ε.epsJ * (S * C + 1) := by nlinarith [heps_nn]
    _ < (1 / (S * C + 1)) * (S * C + 1) :=
        mul_lt_mul_of_pos_right (heps_lt.trans_le (min_le_right _ _)) (by positivity)
    _ = 1 := div_mul_cancel₀ _ (by positivity)

/-- **Stewart's oblique projector perturbation bound (`(41)`, `body.tex:605-611`)**
under `AssumptionNoiseLevel`. -/
theorem l2_opNorm_obliqueComplProj_sub_le_of_assumptionNoiseLevel
    {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds}
    {X : Set (EuclideanSpace ℝ (Fin n))} {zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ} {kJ : ℕ} {lam : ℝ}
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hNL : AssumptionNoiseLevel P O ε zSeq WSeq kJ lam) {k : ℕ} (hk : kJ ≤ k)
    (hΓBar_pd : (gammaMat (WSeq k) lam (P.trueBarrierJac (zSeq k))).PosDef)
    (hJJBar_pd : (P.trueBarrierJac (zSeq k) * (P.trueBarrierJac (zSeq k))ᵀ).PosDef) :
    let J := O.barrierJac (zSeq k); let JBar := P.trueBarrierJac (zSeq k)
    let Γ := gammaMat (WSeq k) lam J; let ΓBar := gammaMat (WSeq k) lam JBar
    let B := Γ⁻¹ * Jᵀ; let BBar := ΓBar⁻¹ * JBarᵀ
    let η := ‖(JBar * BBar)⁻¹‖ * (‖JBar‖ * ‖B - BBar‖ + ‖BBar‖ * ‖J - JBar‖ +
      ‖B - BBar‖ * ‖J - JBar‖)
    IsUnit (J * B) ∧ ‖(J * B)⁻¹‖ ≤ ‖(JBar * BBar)⁻¹‖ / (1 - η) ∧
    ‖Matrix.obliqueComplProj J B - Matrix.obliqueComplProj JBar BBar‖ ≤
      ‖Matrix.obliqueComplProj JBar BBar‖ *
          (‖(JBar * BBar)⁻¹‖ * (1 - η)⁻¹ * (‖JBar‖ + ‖J - JBar‖)) * ‖B - BBar‖ +
        ‖BBar * (JBar * BBar)⁻¹‖ *
          (1 + (‖BBar‖ + ‖B - BBar‖) * (‖(JBar * BBar)⁻¹‖ * (1 - η)⁻¹) *
            (‖JBar‖ + ‖J - JBar‖)) * ‖J - JBar‖ := by
  dsimp only; let J := O.barrierJac (zSeq k); let JBar := P.trueBarrierJac (zSeq k)
  let Γ := gammaMat (WSeq k) lam J; let ΓBar := gammaMat (WSeq k) lam JBar
  let B := Γ⁻¹ * Jᵀ; let BBar := ΓBar⁻¹ * JBarᵀ
  have hABBar : IsUnit (JBar * BBar) := by
    simpa only [BBar, Matrix.mul_assoc] using
      (hΓBar_pd.posDef_mul_inv_mul_transpose hJJBar_pd).isUnit
  have hJ_err : ‖J - JBar‖ ≤ ε.epsJ := by
    rw [norm_sub_rev]; exact hErr.barrierJac_error_le (hErr.iter_mem k)
  have hη_lt : ‖(JBar * BBar)⁻¹‖ *
      (‖JBar‖ * ‖B - BBar‖ + ‖BBar‖ * ‖J - JBar‖ + ‖B - BBar‖ * ‖J - JBar‖) < 1 := by
    have hle : ‖(JBar * BBar)⁻¹‖ * (‖JBar‖ * ‖B - BBar‖ + ‖BBar‖ * ‖J - JBar‖ +
          ‖B - BBar‖ * ‖J - JBar‖) ≤ ‖(JBar * ΓBar⁻¹ * JBarᵀ)⁻¹‖ *
          (‖JBar‖ * ‖B - BBar‖ + ‖BBar‖ * ε.epsJ + ‖B - BBar‖ * ε.epsJ) := by
      rw [Matrix.mul_assoc]; exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hJ_err (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left hJ_err (norm_nonneg _))) (norm_nonneg _)
    exact hle.trans_lt (hNL k hk)
  exact ⟨(Matrix.isUnit_mul_of_oblique_perturbation_lt_one hABBar hη_lt).1,
    (Matrix.isUnit_mul_of_oblique_perturbation_lt_one hABBar hη_lt).2,
    Matrix.l2_opNorm_obliqueComplProj_sub_le_of_lt_one hABBar hη_lt⟩

private def fin2ZeroProb : NlpProblem 2 2 := { fBar0 := fun _ ↦ 0, cBarI := fun _ ↦ 0 }
private def fin2ZeroOracle : NoisyOracle 2 2 :=
  { f0 := fun _ ↦ 0, g0 := fun _ ↦ 0, cI := fun _ ↦ 0, JI := fun _ ↦ 0 }

private lemma fin2ZeroProb_trueGrad0 (x : EuclideanSpace ℝ (Fin 2)) :
    fin2ZeroProb.trueGrad0 x = 0 := by
  rw [NlpProblem.trueGrad0_def]; exact (hasGradientAt_const x (0 : ℝ)).gradient

private lemma fin2ZeroProb_trueJacI (x : EuclideanSpace ℝ (Fin 2)) :
    fin2ZeroProb.trueJacI x = 0 := by
  ext i j; rw [NlpProblem.trueJacI_def, Matrix.of_apply]
  change (fderiv ℝ fin2ZeroProb.cBarI x (EuclideanSpace.single j (1 : ℝ))).ofLp i = 0
  rw [show fin2ZeroProb.cBarI = fun _ ↦ 0 from rfl, (hasFDerivAt_const _ x).fderiv]; rfl

private lemma fin2ZeroProb_err0 {ε : NoiseBounds} {zSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)}
    (hε : ε.IsPos) :
    AssumptionErr0 fin2ZeroProb fin2ZeroOracle ε Set.univ (fun k ↦ primalX (zSeq k)) :=
  { iter_mem := fun _ ↦ trivial, isOpen_X := isOpen_univ, convex_X := convex_univ,
    contDiff_fBar0 := contDiffOn_const, contDiff_cBarI := contDiffOn_const,
    bddBelow_fBar0 := ⟨0, fun _ _ ↦ le_rfl⟩, bdd_cBarI := ⟨1, one_pos, fun _ _ ↦ by
      simp [fin2ZeroProb]⟩,
    bdd_trueGrad0 := ⟨1, one_pos, fun x _ ↦ by rw [fin2ZeroProb_trueGrad0 x]; simp⟩,
    bdd_trueJacI := ⟨1, one_pos, fun x _ ↦ by rw [fin2ZeroProb_trueJacI x]; simp⟩,
    lipschitz_trueGrad0 := ⟨1, one_pos, fun x _ y _ ↦ by
      rw [fin2ZeroProb_trueGrad0 x, fin2ZeroProb_trueGrad0 y, sub_self, norm_zero]; positivity⟩,
    lipschitz_trueJacI := ⟨1, one_pos, fun x _ y _ ↦ by
      rw [fin2ZeroProb_trueJacI x, fin2ZeroProb_trueJacI y, sub_self, norm_zero]; positivity⟩,
    pos_noise := hε, err_f0 := fun _ _ ↦ by simp [fin2ZeroProb, fin2ZeroOracle, hε.1.le],
    err_g0 := fun x _ ↦ by rw [fin2ZeroProb_trueGrad0 x]; simp [fin2ZeroOracle, hε.2.1.le],
    err_cI := fun _ _ ↦ by simp [fin2ZeroProb, fin2ZeroOracle, hε.2.2.1.le],
    err_JI := fun x _ ↦ by rw [fin2ZeroProb_trueJacI x]; simp [fin2ZeroOracle, hε.2.2.2.le] }
private lemma l2_opNorm_one_fin2 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) (by simp)
private lemma norm_inv_schur_fin2 :
    ‖(combinedJac (0 : Matrix (Fin 2) (Fin 2) ℝ) (onesVec 2) *
        (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)⁻¹ *
        (combinedJac (0 : Matrix (Fin 2) (Fin 2) ℝ) (onesVec 2))ᵀ)⁻¹‖ = 1 ∧
      ‖(1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)⁻¹ *
        (combinedJac (0 : Matrix (Fin 2) (Fin 2) ℝ) (onesVec 2))ᵀ‖ = 1 := by
  have hm : combinedJac (0 : Matrix (Fin 2) (Fin 2) ℝ) (onesVec 2) *
      (combinedJac (0 : Matrix (Fin 2) (Fin 2) ℝ) (onesVec 2))ᵀ = 1 := by
    rw [combinedJac_mul_transpose]; ext i j; fin_cases i <;> fin_cases j <;> simp [onesVec_apply]
  have hsq : ‖combinedJac (0 : Matrix (Fin 2) (Fin 2) ℝ) (onesVec 2)‖ ^ 2 = 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self
      (combinedJac (0 : Matrix (Fin 2) (Fin 2) ℝ) (onesVec 2))ᵀ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      l2_opNorm_transpose_eq] at h; rw [sq, ← h, hm, l2_opNorm_one_fin2]
  have hJ := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hsq.trans (one_pow 2).symm)
  rw [inv_one, Matrix.mul_one, hm, inv_one, l2_opNorm_one_fin2, Matrix.one_mul,
    l2_opNorm_transpose_eq, hJ]; exact ⟨rfl, rfl⟩
private lemma fin2Zero_jac_eval :
    fin2ZeroOracle.barrierJac (mkPrimal 0 (onesVec 2)) =
      combinedJac (0 : Matrix (Fin 2) (Fin 2) ℝ) (onesVec 2) ∧
    fin2ZeroProb.trueBarrierJac (mkPrimal 0 (onesVec 2)) =
      combinedJac (0 : Matrix (Fin 2) (Fin 2) ℝ) (onesVec 2) ∧
    gammaMat (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) 0
        (combinedJac (0 : Matrix (Fin 2) (Fin 2) ℝ) (onesVec 2)) = 1 :=
  ⟨by rw [NoisyOracle.barrierJac_def, primalS_mkPrimal]; rfl,
   by rw [NlpProblem.trueBarrierJac_def, primalX_mkPrimal, primalS_mkPrimal, fin2ZeroProb_trueJacI],
   by rw [gammaMat_def, zero_smul, add_zero]⟩

/-- Non-vacuity `Fin 2` witness satisfying `AssumptionNoiseLevel`, `ε.IsPos`, `AssumptionErr0`,
and `AssumptionSigmaJ`. -/
theorem exists_assumptionNoiseLevel_witness_fin2 :
    ∃ (P : NlpProblem 2 2) (O : NoisyOracle 2 2) (ε : NoiseBounds)
      (zSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
      (WSeq : ℕ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (kJ : ℕ) (lam : ℝ),
      ε.IsPos ∧ AssumptionErr0 P O ε Set.univ (fun k ↦ primalX (zSeq k)) ∧
      AssumptionSigmaJ O ε zSeq ∧ AssumptionNoiseLevel P O ε zSeq WSeq kJ lam := by
  let ε : NoiseBounds := ⟨1 / 4, 1 / 4, 1 / 4, 1 / 4⟩
  let zSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := fun _ ↦ mkPrimal 0 (onesVec 2)
  let WSeq : ℕ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fun _ ↦ 1
  have hε : ε.IsPos := ⟨by norm_num [ε], by norm_num [ε], by norm_num [ε], by norm_num [ε]⟩
  have hSig : AssumptionSigmaJ fin2ZeroOracle ε zSeq := ⟨0, 1 / 2, by norm_num [ε], fun k _ ↦ by
    rw [NoisyOracle.barrierJac_def]; refine le_minRowSingularValue_of_forall (by simp) _ fun y ↦ ?_
    have hn : ‖(combinedJac (fin2ZeroOracle.JI (primalX (zSeq k)))
        (primalS (zSeq k)))ᵀ.toEuclideanLin y‖ = ‖y‖ := by
      rw [transpose_combinedJac_toEuclideanLin, show (fin2ZeroOracle.JI _ : _)ᵀ.toEuclideanLin y =
        0 by simp [fin2ZeroOracle], show (diagMat (primalS (zSeq k))).toEuclideanLin y = y by
        ext i; simp [zSeq, diagMat_toEuclideanLin_apply, onesVec_apply], norm_mkPrimal_zero_left]
    rw [hn]; exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)⟩
  refine ⟨fin2ZeroProb, fin2ZeroOracle, ε, zSeq, WSeq, 0, 0, hε, fin2ZeroProb_err0 hε, hSig,
    fun k _ ↦ ?_⟩
  dsimp only [zSeq, WSeq]; rw [fin2Zero_jac_eval.1, fin2Zero_jac_eval.2.1, fin2Zero_jac_eval.2.2,
    sub_self, norm_zero, mul_zero, zero_add, zero_mul, add_zero, norm_inv_schur_fin2.1,
    norm_inv_schur_fin2.2]; norm_num [ε]

/-- Non-tautology `Fin 2` witness failing `AssumptionNoiseLevel` while satisfying `ε.IsPos` and
`AssumptionErr0`. -/
theorem exists_not_assumptionNoiseLevel_witness_fin2 :
    ∃ (P : NlpProblem 2 2) (O : NoisyOracle 2 2) (ε : NoiseBounds)
      (zSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
      (WSeq : ℕ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (kJ : ℕ) (lam : ℝ),
      ε.IsPos ∧ AssumptionErr0 P O ε Set.univ (fun k ↦ primalX (zSeq k)) ∧
      ¬ AssumptionNoiseLevel P O ε zSeq WSeq kJ lam := by
  let ε : NoiseBounds := ⟨1, 1, 1, 2⟩
  let zSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := fun _ ↦ mkPrimal 0 (onesVec 2)
  let WSeq : ℕ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fun _ ↦ 1
  have hε : ε.IsPos := ⟨by norm_num [ε], by norm_num [ε], by norm_num [ε], by norm_num [ε]⟩
  refine ⟨fin2ZeroProb, fin2ZeroOracle, ε, zSeq, WSeq, 0, 0, hε, fin2ZeroProb_err0 hε, fun hNL ↦ ?_⟩
  have h0 := hNL 0 le_rfl; dsimp only [zSeq, WSeq] at h0
  rw [fin2Zero_jac_eval.2.1, fin2Zero_jac_eval.2.2, norm_inv_schur_fin2.1,
    norm_inv_schur_fin2.2, one_mul] at h0
  exact absurd h0 (not_lt.mpr (le_trans (by norm_num [ε])
    (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) le_rfl) (by positivity))))

end NoiseLevelAndStewart

end

end Papers.arxiv_2502_11302

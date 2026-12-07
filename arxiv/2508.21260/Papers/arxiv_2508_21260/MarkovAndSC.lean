module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tara Mina, Lindsey Marinello, John
   Christian, "Remarks on stochastic cloning and delayed-state filtering", arXiv:2508.21260
   (v2), https://arxiv.org/abs/2508.21260v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21260.Defs
public import Mathlib.Probability.Independence.Conditional

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.Conditional

/-!
# Traditional Kalman Filter, Markov/HMM Analysis, and Stochastic Cloning

Derivations and proofs for Sections 3–5 of `arXiv:2508.21260v2`:

1. **Traditional Kalman filter (Section 3)**: moment-propagation proofs of predicted error
   covariance, innovation covariance, Joseph-stabilized update covariance, and equivalence with
   `PaperLib.Probability.Filtering.KalmanRecursion` sequential recursions.
2. **Markov property, HMM property, and delayed-state failure (Section 4)**: proofs that linear-
   Gaussian state trajectories satisfy the Markov property and traditional linear observations
   satisfy the hidden Markov model (HMM) property, an explicit `Fin 2` Gaussian odometry witness
   showing that delayed-state measurements break the HMM property, and restoration of both Markov
   and HMM properties via stochastic-cloning state augmentation.
3. **Stochastic cloning identities, positivity, and submatrix extraction (Section 5)**: algebraic
   and second-order moment derivations of augmented prediction, symmetry/positive semidefiniteness
   of `scAugPredCov`, positive definiteness of `scInnovCov`, and reduced-dimension submatrix
   equivalences for `scStateUpdate` and `scSubCovUpdate`.

## Main declarations

- Section 3: `predCov_eq_kalmanTimeUpdateCov`, `vecCov_predError`, `vecCov_tradInnov`,
  `vecCov_tradUpdError`, `vecCov_tradUpdError_kalmanGain`, `tradKf_seq_equivalence`,
  `vecCov_seqFilteredError`.
- Section 4: `condIndepFun_of_indepFun_comp`, `condIndepFun_comp_of_indepFun_comp`,
  `condExp_indicator_eq_of_condIndepFun_le`, `measurable_stateTrajectory`,
  `stateTrajectory_markov`, `stateTrajectory_markov_condExp`, `tradMeas_hmm`,
  `tradMeas_hmm_condExp`, `delayed_meas_not_hmm_fin_two`, `scAugState_dynamics`,
  `scAugState_markov`, `scAugMeas_hmm`, `scAugMeas_hmm_condExp`.
- Section 5: `scAugPredState_eq`, `scAugPredCov_eq`, `scAugPredCov_eq_fromRows_add`,
  `vecCov_scAugPredError`, `isSymm_scAugPredCov`, `posSemidef_scAugPredCov`,
  `posDef_scInnovCov`, `isUnit_scInnovCov`, `scExtractProj_mulVec`, `scStateUpdate_eq_comp_inr`,
  `scSubCovUpdate_eq_joseph_toBlocks₂₂`, `scSubCovUpdate_eq_toBlocks₂₂_of_posSemidef`,
  `scSubCovUpdate_eq_toBlocks₂₂`, `posSemidef_scSubCovUpdate_of_aug`, `posSemidef_scSubCovUpdate`.

## Source correspondence (`arXiv:2508.21260v2`)

- `sections/3_traditionalKF.tex`: Eqs. (1)–(10) (`\label{eq:lindyn}`, and the
  Joseph covariance update).
- `sections/4_delayedState.tex`: Markov Eq. (4), HMM Eq. (7), and
  LiDAR odometry counterexample Eq. (8).
- `sections/5_stochasticCloning.tex`: Eqs. (11)–(25).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_21260

open Matrix ProbabilityTheory MeasureTheory
open scoped MeasureTheory ProbabilityTheory

/-! ### 1. Traditional Kalman Filter (Section 3) -/

section TraditionalKalmanFilter

/-- `predCov` with `procNoiseCov G Q` matches `kalmanTimeUpdateCov`. -/
theorem predCov_eq_kalmanTimeUpdateCov {nx nw : Type*} [Fintype nx] [Fintype nw]
    (Φ : Matrix nx nx ℝ) (G : Matrix nx nw ℝ) (Q : Matrix nw nw ℝ) (Pprev : Matrix nx nx ℝ) :
    predCov Φ (procNoiseCov G Q) Pprev = kalmanTimeUpdateCov Φ G Q Pprev := by
  rw [predCov_def, procNoiseCov_def, kalmanTimeUpdateCov_def]

section SecondOrderSingleStep

variable {nx nu nw nz Ω : Type*} [Fintype nx] [Fintype nu] [Fintype nw]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Predicted state error covariance $\mathrm{Cov}(x^- - \hat{x}^-) = \Phi P^+ \Phi^\top +
G Q G^\top$ (Eq. (4)). -/
theorem vecCov_predError (Φ : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (u : nu → ℝ)
    (G : Matrix nx nw ℝ) {xPrev xhatPrev : Ω → nx → ℝ} {w : Ω → nw → ℝ}
    {Pprev : Matrix nx nx ℝ} {Q : Matrix nw nw ℝ}
    (hδ : ∀ i, MemLp (fun ω ↦ xPrev ω i - xhatPrev ω i) 2 P)
    (hw : ∀ i, MemLp (fun ω ↦ w ω i) 2 P)
    (hcovδ : vecCov P (fun ω ↦ xPrev ω - xhatPrev ω) = Pprev) (hcovW : vecCov P w = Q)
    (huncorr : IsVecUncorrelated P (fun ω ↦ xPrev ω - xhatPrev ω) w) :
    vecCov P (fun ω ↦ (Φ *ᵥ xPrev ω + B *ᵥ u + G *ᵥ w ω) - predState Φ B u (xhatPrev ω)) =
      predCov Φ (procNoiseCov G Q) Pprev := by
  have herr : (fun ω ↦ (Φ *ᵥ xPrev ω + B *ᵥ u + G *ᵥ w ω) - predState Φ B u (xhatPrev ω)) =
      fun ω ↦ Φ *ᵥ (xPrev ω - xhatPrev ω) + G *ᵥ w ω := by
    funext ω; rw [predState_def, Matrix.mulVec_sub]; abel
  have hΦm : ∀ i, MemLp (fun ω ↦ (Φ *ᵥ (xPrev ω - xhatPrev ω)) i) 2 P := memLp_mulVec Φ hδ
  have hGm : ∀ i, MemLp (fun ω ↦ (G *ᵥ w ω) i) 2 P := memLp_mulVec G hw
  have hUnc : IsVecUncorrelated P (fun ω ↦ Φ *ᵥ (xPrev ω - xhatPrev ω)) (fun ω ↦ G *ᵥ w ω) :=
    isVecUncorrelated_mulVec_right hΦm hw (isVecUncorrelated_mulVec_left hδ hw huncorr Φ) G
  rw [herr, vecCov_add_of_isVecUncorrelated hΦm hGm hUnc,
    vecCov_mulVec Φ (X := fun ω ↦ xPrev ω - xhatPrev ω) hδ, vecCov_mulVec G hw,
    hcovδ, hcovW, predCov_def, procNoiseCov_def]

/-- Innovation covariance $\mathrm{Cov}((H x^- + v) - H \hat{x}^-) = H P^- H^\top + R$. -/
theorem vecCov_tradInnov (H : Matrix nz nx ℝ) {x xhatPred : Ω → nx → ℝ} {v : Ω → nz → ℝ}
    {Ppred : Matrix nx nx ℝ} {R : Matrix nz nz ℝ}
    (hδ : ∀ i, MemLp (fun ω ↦ x ω i - xhatPred ω i) 2 P)
    (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 P)
    (hcovδ : vecCov P (fun ω ↦ x ω - xhatPred ω) = Ppred) (hcovV : vecCov P v = R)
    (huncorr : IsVecUncorrelated P (fun ω ↦ x ω - xhatPred ω) v) :
    vecCov P (fun ω ↦ (H *ᵥ x ω + v ω) - H *ᵥ xhatPred ω) = kalmanInnovCov H R Ppred := by
  have herr : (fun ω ↦ (H *ᵥ x ω + v ω) - H *ᵥ xhatPred ω) =
      fun ω ↦ H *ᵥ (x ω - xhatPred ω) + v ω := by
    funext ω; rw [Matrix.mulVec_sub]; abel
  have hHm : ∀ i, MemLp (fun ω ↦ (H *ᵥ (x ω - xhatPred ω)) i) 2 P := memLp_mulVec H hδ
  have hUnc : IsVecUncorrelated P (fun ω ↦ H *ᵥ (x ω - xhatPred ω)) v :=
    isVecUncorrelated_mulVec_left hδ hv huncorr H
  rw [herr, vecCov_add_of_isVecUncorrelated hHm hv hUnc,
    vecCov_mulVec H (X := fun ω ↦ x ω - xhatPred ω) hδ, hcovδ, hcovV, kalmanInnovCov_def]

/-- Posterior estimation error covariance in Joseph form for any gain $K$ (Eq. (10)). -/
theorem vecCov_tradUpdError [DecidableEq nx] [Fintype nz] (H : Matrix nz nx ℝ)
    (K : Matrix nx nz ℝ) {x xhatPred : Ω → nx → ℝ} {v : Ω → nz → ℝ}
    {Ppred : Matrix nx nx ℝ} {R : Matrix nz nz ℝ}
    (hδ : ∀ i, MemLp (fun ω ↦ x ω i - xhatPred ω i) 2 P)
    (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 P)
    (hcovδ : vecCov P (fun ω ↦ x ω - xhatPred ω) = Ppred) (hcovV : vecCov P v = R)
    (huncorr : IsVecUncorrelated P (fun ω ↦ x ω - xhatPred ω) v) :
    vecCov P (fun ω ↦ x ω - (xhatPred ω + K *ᵥ ((H *ᵥ x ω + v ω) - H *ᵥ xhatPred ω))) =
      ((1 : Matrix nx nx ℝ) - K * H) * Ppred * ((1 : Matrix nx nx ℝ) - K * H)ᵀ + K * R * Kᵀ := by
  have herr :
      (fun ω ↦ x ω - (xhatPred ω + K *ᵥ ((H *ᵥ x ω + v ω) - H *ᵥ xhatPred ω))) =
        fun ω ↦ ((1 : Matrix nx nx ℝ) - K * H) *ᵥ (x ω - xhatPred ω) + (-K) *ᵥ v ω := by
    funext ω
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    abel
  have hLm : ∀ i, MemLp (fun ω ↦ (((1 : Matrix nx nx ℝ) - K * H) *ᵥ (x ω - xhatPred ω)) i) 2 P :=
    memLp_mulVec _ hδ
  have hKm : ∀ i, MemLp (fun ω ↦ ((-K) *ᵥ v ω) i) 2 P := memLp_mulVec _ hv
  have hUnc : IsVecUncorrelated P
      (fun ω ↦ ((1 : Matrix nx nx ℝ) - K * H) *ᵥ (x ω - xhatPred ω)) (fun ω ↦ (-K) *ᵥ v ω) :=
    isVecUncorrelated_mulVec_right hLm hv (isVecUncorrelated_mulVec_left hδ hv huncorr _) (-K)
  rw [herr, vecCov_add_of_isVecUncorrelated hLm hKm hUnc,
    vecCov_mulVec ((1 : Matrix nx nx ℝ) - K * H) (X := fun ω ↦ x ω - xhatPred ω) hδ,
    vecCov_mulVec (-K) hv, hcovδ, hcovV]
  simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- Evaluating `vecCov_tradUpdError` at `kalmanFilterGain H R Ppred` equals
`kalmanMeasUpdateCov H R Ppred` when $P^- \succeq 0$ and $R \succ 0$. -/
theorem vecCov_tradUpdError_kalmanGain [DecidableEq nx] [Fintype nz] [DecidableEq nz]
    (H : Matrix nz nx ℝ) {x xhatPred : Ω → nx → ℝ} {v : Ω → nz → ℝ}
    {Ppred : Matrix nx nx ℝ} {R : Matrix nz nz ℝ} (hPpred : Ppred.PosSemidef) (hR : R.PosDef)
    (hδ : ∀ i, MemLp (fun ω ↦ x ω i - xhatPred ω i) 2 P)
    (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 P)
    (hcovδ : vecCov P (fun ω ↦ x ω - xhatPred ω) = Ppred) (hcovV : vecCov P v = R)
    (huncorr : IsVecUncorrelated P (fun ω ↦ x ω - xhatPred ω) v) :
    vecCov P (fun ω ↦ x ω - (xhatPred ω +
        kalmanFilterGain H R Ppred *ᵥ ((H *ᵥ x ω + v ω) - H *ᵥ xhatPred ω))) =
      kalmanMeasUpdateCov H R Ppred := by
  rw [vecCov_tradUpdError H (kalmanFilterGain H R Ppred) hδ hv hcovδ hcovV huncorr,
    ← kalmanMeasUpdateCov_eq_joseph H hPpred hR]

end SecondOrderSingleStep

section SequentialEquivalence

variable {nx nu nw nz Ω : Type*} [Fintype nx] [Fintype nu] [Fintype nw] [Fintype nz]
  [DecidableEq nx] [DecidableEq nz]

/-- Equivalence between `KalmanRecursion` sequential operators and `Defs` prediction/Joseph
operators. -/
theorem tradKf_seq_equivalence (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ)
    (H : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ} (m₀ : nx → ℝ) (z : ℕ → nz → ℝ)
    (hCov : IsWellPosedStateSpaceCov P₀ Θ R) (k : ℕ) :
    predictedCov P₀ F G Θ H R k =
        predCov (F k) (procNoiseCov (G k) (Θ k)) (filteredCov P₀ F G Θ H R k) ∧
      predictedState m₀ P₀ F B u G Θ H R z k =
        predState (F k) (B k) (u k) (filteredState m₀ P₀ F B u G Θ H R z k) ∧
      filteredCov P₀ F G Θ H R (k + 1) =
        ((1 : Matrix nx nx ℝ) - seqKalmanGain P₀ F G Θ H R k * H k) *
            predictedCov P₀ F G Θ H R k *
            ((1 : Matrix nx nx ℝ) - seqKalmanGain P₀ F G Θ H R k * H k)ᵀ +
          seqKalmanGain P₀ F G Θ H R k * R k * (seqKalmanGain P₀ F G Θ H R k)ᵀ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [predictedCov_apply, predCov_eq_kalmanTimeUpdateCov]
  · rw [predictedState_apply, predState_def]
  · rw [filteredCov_succ, seqKalmanGain_def]
    exact kalmanMeasUpdateCov_eq_joseph (H k) (posSemidef_predictedCov F G H hCov k)
      (hCov.2.2 k)

private lemma seq_error_moments [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ)
    (H : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ}
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hCov : IsWellPosedStateSpaceCov P₀ Θ R) (hReal : IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v)
    (k : ℕ) :
    let x := stateTrajectory F B u G x₀ w
    let z := fun j ω ↦ measurementSeq F B u G H x₀ w v j ω
    let xhat := fun j ω ↦ filteredState m₀ P₀ F B u G Θ H R (fun i ↦ z i ω) j
    (∀ i, MemLp (fun ω ↦ x k ω i - xhat k ω i) 2 P) ∧
      (∀ m, k ≤ m → IsVecUncorrelated P (fun ω ↦ x k ω - xhat k ω) (w m)) ∧
      (∀ m, k ≤ m → IsVecUncorrelated P (fun ω ↦ x k ω - xhat k ω) (v m)) ∧
      vecCov P (fun ω ↦ x k ω - xhat k ω) = filteredCov P₀ F G Θ H R k := by
  rcases hReal with ⟨hx₀, hw, hv, _, _, _, hcovX₀, hcovW, hcovV, hx₀w, hx₀v, hwv, hww, hvv⟩
  induction k with
  | zero =>
    refine ⟨fun i ↦ (hx₀ i).sub (memLp_const _), ?_, ?_, ?_⟩
    · intro m _
      exact isVecUncorrelated_sub_left hx₀ (fun _ ↦ memLp_const _) (hw m) (hx₀w m)
        (isVecUncorrelated_const_left _ _)
    · intro m _
      exact isVecUncorrelated_sub_left hx₀ (fun _ ↦ memLp_const _) (hv m) (hx₀v m)
        (isVecUncorrelated_const_left _ _)
    · simp only [stateTrajectory_zero, filteredState_zero]
      rw [vecCov_sub_const (fun i ↦ (hx₀ i).integrable one_le_two), hcovX₀, filteredCov_zero]
  | succ k ih =>
    rcases ih with ⟨hδk, hδw, hδv, hcovk⟩
    let x := stateTrajectory F B u G x₀ w
    let z : ℕ → Ω → nz → ℝ := fun j ω ↦ measurementSeq F B u G H x₀ w v j ω
    let xhat : ℕ → Ω → nx → ℝ := fun j ω ↦ filteredState m₀ P₀ F B u G Θ H R (fun i ↦ z i ω) j
    let δ : Ω → nx → ℝ := fun ω ↦ x k ω - xhat k ω
    change ∀ i, MemLp (fun ω ↦ δ ω i) 2 P at hδk
    change ∀ m, k ≤ m → IsVecUncorrelated P δ (w m) at hδw
    change ∀ m, k ≤ m → IsVecUncorrelated P δ (v m) at hδv
    change vecCov P δ = filteredCov P₀ F G Θ H R k at hcovk
    let Kk := seqKalmanGain P₀ F G Θ H R k
    let Ak : Matrix nx nx ℝ := (1 : Matrix nx nx ℝ) - Kk * H k
    have hpred : (fun ω ↦ x (k + 1) ω -
        predictedState m₀ P₀ F B u G Θ H R (fun i ↦ z i ω) k) =
        fun ω ↦ F k *ᵥ δ ω + G k *ᵥ w k ω := by
      funext ω
      simp only [x, xhat, δ, stateTrajectory_succ, predictedState_apply, Matrix.mulVec_sub]
      abel
    have hsucc : (fun ω ↦ x (k + 1) ω - xhat (k + 1) ω) =
        fun ω ↦ Ak *ᵥ (F k *ᵥ δ ω + G k *ᵥ w k ω) + (-Kk) *ᵥ v k ω := by
      funext ω
      have h1 : x (k + 1) ω - xhat (k + 1) ω =
          (x (k + 1) ω - predictedState m₀ P₀ F B u G Θ H R (fun i ↦ z i ω) k) -
            Kk *ᵥ (H k *ᵥ (x (k + 1) ω -
              predictedState m₀ P₀ F B u G Θ H R (fun i ↦ z i ω) k) + v k ω) := by
        have hzk : z k ω = H k *ᵥ x (k + 1) ω + v k ω :=
          measurementSeq_apply F B u G H x₀ w v k ω
        dsimp only [xhat]
        rw [filteredState_succ, seqInnovation_apply, hzk]
        simp only [Kk, Matrix.mulVec_add, Matrix.mulVec_sub]
        abel
      have hpred_pt := congr_fun hpred ω
      rw [h1, hpred_pt, Matrix.mulVec_add, Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_mulVec]
      abel
    have hFk : ∀ i, MemLp (fun ω ↦ (F k *ᵥ δ ω) i) 2 P := memLp_mulVec _ hδk
    have hGk : ∀ i, MemLp (fun ω ↦ (G k *ᵥ w k ω) i) 2 P := memLp_mulVec _ (hw k)
    have hδpred_m : ∀ i, MemLp (fun ω ↦ (F k *ᵥ δ ω + G k *ᵥ w k ω) i) 2 P :=
      fun i ↦ (hFk i).add (hGk i)
    have hAm : ∀ i, MemLp (fun ω ↦ (Ak *ᵥ (F k *ᵥ δ ω + G k *ᵥ w k ω)) i) 2 P :=
      memLp_mulVec _ hδpred_m
    have hKm : ∀ i, MemLp (fun ω ↦ ((-Kk) *ᵥ v k ω) i) 2 P := memLp_mulVec _ (hv k)
    have hδpred_cov : vecCov P (fun ω ↦ F k *ᵥ δ ω + G k *ᵥ w k ω) =
        predictedCov P₀ F G Θ H R k := by
      have hUnc : IsVecUncorrelated P (fun ω ↦ F k *ᵥ δ ω) (fun ω ↦ G k *ᵥ w k ω) :=
        isVecUncorrelated_mulVec_right hFk (hw k)
          (isVecUncorrelated_mulVec_left hδk (hw k) (hδw k le_rfl) (F k)) (G k)
      rw [vecCov_add_of_isVecUncorrelated hFk hGk hUnc, vecCov_mulVec (F k) hδk,
        vecCov_mulVec (G k) (hw k), hcovk, hcovW k, predictedCov_apply, kalmanTimeUpdateCov_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      have hsucc_i : (fun ω ↦ x (k + 1) ω i - xhat (k + 1) ω i) =
          fun ω ↦ (Ak *ᵥ (F k *ᵥ δ ω + G k *ᵥ w k ω)) i + ((-Kk) *ᵥ v k ω) i :=
        funext fun ω ↦ congr_fun (congr_fun hsucc ω) i
      change MemLp (fun ω ↦ x (k + 1) ω i - xhat (k + 1) ω i) 2 P
      rw [hsucc_i]; exact (hAm i).add (hKm i)
    · intro m hm
      change IsVecUncorrelated P (fun ω ↦ x (k + 1) ω - xhat (k + 1) ω) (w m)
      rw [hsucc]
      have hklt : k < m := Nat.lt_of_succ_le hm
      have hpred_w : IsVecUncorrelated P (fun ω ↦ F k *ᵥ δ ω + G k *ᵥ w k ω) (w m) :=
        isVecUncorrelated_add_left hFk hGk (hw m)
          (isVecUncorrelated_mulVec_left hδk (hw m) (hδw m (Nat.le_of_lt hklt)) (F k))
          (isVecUncorrelated_mulVec_left (hw k) (hw m) (hww k m (Nat.ne_of_lt hklt)) (G k))
      exact isVecUncorrelated_add_left hAm hKm (hw m)
        (isVecUncorrelated_mulVec_left hδpred_m (hw m) hpred_w Ak)
        (isVecUncorrelated_mulVec_left (hv k) (hw m) (hwv m k).symm (-Kk))
    · intro m hm
      change IsVecUncorrelated P (fun ω ↦ x (k + 1) ω - xhat (k + 1) ω) (v m)
      rw [hsucc]
      have hklt : k < m := Nat.lt_of_succ_le hm
      have hpred_v : IsVecUncorrelated P (fun ω ↦ F k *ᵥ δ ω + G k *ᵥ w k ω) (v m) :=
        isVecUncorrelated_add_left hFk hGk (hv m)
          (isVecUncorrelated_mulVec_left hδk (hv m) (hδv m (Nat.le_of_lt hklt)) (F k))
          (isVecUncorrelated_mulVec_left (hw k) (hv m) (hwv k m) (G k))
      exact isVecUncorrelated_add_left hAm hKm (hv m)
        (isVecUncorrelated_mulVec_left hδpred_m (hv m) hpred_v Ak)
        (isVecUncorrelated_mulVec_left (hv k) (hv m) (hvv k m (Nat.ne_of_lt hklt)) (-Kk))
    · change vecCov P (fun ω ↦ x (k + 1) ω - xhat (k + 1) ω) = filteredCov P₀ F G Θ H R (k + 1)
      rw [hsucc]
      have hpred_vk : IsVecUncorrelated P (fun ω ↦ F k *ᵥ δ ω + G k *ᵥ w k ω) (v k) :=
        isVecUncorrelated_add_left hFk hGk (hv k)
          (isVecUncorrelated_mulVec_left hδk (hv k) (hδv k le_rfl) (F k))
          (isVecUncorrelated_mulVec_left (hw k) (hv k) (hwv k k) (G k))
      have hUnc : IsVecUncorrelated P (fun ω ↦ Ak *ᵥ (F k *ᵥ δ ω + G k *ᵥ w k ω))
          (fun ω ↦ (-Kk) *ᵥ v k ω) :=
        isVecUncorrelated_mulVec_right hAm (hv k)
          (isVecUncorrelated_mulVec_left hδpred_m (hv k) hpred_vk Ak) (-Kk)
      rw [vecCov_add_of_isVecUncorrelated hAm hKm hUnc, vecCov_mulVec Ak hδpred_m,
        vecCov_mulVec (-Kk) (hv k), hδpred_cov, hcovV k, filteredCov_succ]
      simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      exact (kalmanMeasUpdateCov_eq_joseph (H k) (posSemidef_predictedCov F G H hCov k)
        (hCov.2.2 k)).symm

/-- Sequential Kalman filter error covariance equals `filteredCov`, and sequential innovation
covariance equals `seqInnovCov`, under any `IsSecondOrderRealization` of well-posed covariances. -/
theorem vecCov_seqFilteredError [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (m₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ)
    (H : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ}
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hCov : IsWellPosedStateSpaceCov P₀ Θ R) (hReal : IsSecondOrderRealization m₀ P₀ Θ R P x₀ w v)
    (k : ℕ) :
    vecCov P (fun ω ↦ stateTrajectory F B u G x₀ w k ω -
        filteredState m₀ P₀ F B u G Θ H R
          (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k) =
      filteredCov P₀ F G Θ H R k ∧
    vecCov P (fun ω ↦ seqInnovation m₀ P₀ F B u G Θ H R
        (fun j ↦ measurementSeq F B u G H x₀ w v j ω) k) =
      seqInnovCov P₀ F G Θ H R k := by
  have hm := seq_error_moments m₀ P₀ F B u G Θ H hCov hReal k
  refine ⟨hm.2.2.2, ?_⟩
  rcases hReal with ⟨_, hw, hv, _, _, _, _, hcovW, hcovV, _, _, hwv, _, _⟩
  let x := stateTrajectory F B u G x₀ w
  let z : ℕ → Ω → nz → ℝ := fun j ω ↦ measurementSeq F B u G H x₀ w v j ω
  let xhat : ℕ → Ω → nx → ℝ := fun j ω ↦ filteredState m₀ P₀ F B u G Θ H R (fun i ↦ z i ω) j
  have hpred_cov : vecCov P (fun ω ↦ x (k + 1) ω -
      predictedState m₀ P₀ F B u G Θ H R (fun i ↦ z i ω) k) = predictedCov P₀ F G Θ H R k := by
    have h1 : (fun ω ↦ x (k + 1) ω -
        predictedState m₀ P₀ F B u G Θ H R (fun i ↦ z i ω) k) =
        fun ω ↦ (F k *ᵥ x k ω + B k *ᵥ u k + G k *ᵥ w k ω) -
          predState (F k) (B k) (u k) (xhat k ω) := by
      funext ω; dsimp only [x, xhat]; rw [stateTrajectory_succ, predictedState_apply, predState_def]
    rw [h1, vecCov_predError (F k) (B k) (u k) (G k) hm.1 (hw k) hm.2.2.2 (hcovW k)
        (hm.2.1 k le_rfl),
      predCov_eq_kalmanTimeUpdateCov, predictedCov_apply]
  have hδpred_m : ∀ i, MemLp (fun ω ↦ x (k + 1) ω i -
      predictedState m₀ P₀ F B u G Θ H R (fun i ↦ z i ω) k i) 2 P := by
    intro i
    have h1 : (fun ω ↦ x (k + 1) ω i -
        predictedState m₀ P₀ F B u G Θ H R (fun i ↦ z i ω) k i) =
        fun ω ↦ (F k *ᵥ (x k ω - xhat k ω)) i + (G k *ᵥ w k ω) i := by
      funext ω
      simp only [x, xhat, stateTrajectory_succ, predictedState_apply, Pi.sub_apply, Pi.add_apply,
        Matrix.mulVec_sub]
      ring
    rw [h1]; exact (memLp_mulVec (F k) hm.1 i).add (memLp_mulVec (G k) (hw k) i)
  have hpred_vk : IsVecUncorrelated P
      (fun ω ↦ x (k + 1) ω - predictedState m₀ P₀ F B u G Θ H R (fun i ↦ z i ω) k) (v k) := by
    have h1 : (fun ω ↦ x (k + 1) ω - predictedState m₀ P₀ F B u G Θ H R (fun i ↦ z i ω) k) =
        fun ω ↦ F k *ᵥ (x k ω - xhat k ω) + G k *ᵥ w k ω := by
      funext ω; simp only [x, xhat, stateTrajectory_succ, predictedState_apply, Matrix.mulVec_sub]
      abel
    rw [h1]
    exact isVecUncorrelated_add_left (memLp_mulVec (F k) hm.1) (memLp_mulVec (G k) (hw k)) (hv k)
      (isVecUncorrelated_mulVec_left hm.1 (hv k) (hm.2.2.1 k le_rfl) (F k))
      (isVecUncorrelated_mulVec_left (hw k) (hv k) (hwv k k) (G k))
  have hinnov : (fun ω ↦ seqInnovation m₀ P₀ F B u G Θ H R (fun j ↦ z j ω) k) =
      fun ω ↦ (H k *ᵥ x (k + 1) ω + v k ω) -
        H k *ᵥ predictedState m₀ P₀ F B u G Θ H R (fun j ↦ z j ω) k := by
    funext ω; simp only [seqInnovation_apply, z, measurementSeq_apply, x]
  rw [hinnov, vecCov_tradInnov (H k) hδpred_m (hv k) hpred_cov (hcovV k) hpred_vk, seqInnovCov_def]

end SequentialEquivalence

end TraditionalKalmanFilter

/-! ### 2. Markov Property, HMM Property, and Delayed-State Failure (Section 4) -/

section MarkovAndHMM

section ConditionalIndependenceHelpers

variable {Ω α β γ δ : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ}
  {mδ : MeasurableSpace δ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- If `W` is independent of `Y` and `Z = g ∘ Y` is a measurable summary of `Y`, then `W` is
conditionally independent of `Y` given `Z`. -/
theorem condIndepFun_of_indepFun_comp {W : Ω → α} {Y : Ω → β} {g : β → γ}
    (hW : Measurable W) (hY : Measurable Y) (hg : Measurable g) (hWY : W ⟂ᵢ[P] Y) :
    W ⟂ᵢ[g ∘ Y, hg.comp hY; P] Y := by
  have hZ : Measurable (g ∘ Y) := hg.comp hY
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hW hY]
  intro s t hs ht
  let mZ := MeasurableSpace.comap (g ∘ Y) mγ
  have hmZ : mZ ≤ mΩ := hZ.comap_le
  have hIndSet : ∀ u, MeasurableSet[mZ] u →
      ∀ v, MeasurableSet[MeasurableSpace.comap Y mβ] v →
      P (W ⁻¹' s ∩ (v ∩ u)) = P (W ⁻¹' s) * P (v ∩ u) := by
    intro u hu v hv
    rcases hu with ⟨u', hu', rfl⟩
    rcases hv with ⟨v', hv', rfl⟩
    have hvu : MeasurableSet (v' ∩ g ⁻¹' u') := hv'.inter (hg hu')
    have heq : Y ⁻¹' v' ∩ (g ∘ Y) ⁻¹' u' = Y ⁻¹' (v' ∩ g ⁻¹' u') := by ext ω; simp
    rw [heq]
    exact hWY.measure_inter_preimage_eq_mul s (v' ∩ g ⁻¹' u') hs hvu
  have hW_const : P⟦W ⁻¹' s | mZ⟧ =ᵐ[P] fun _ ↦ P.real (W ⁻¹' s) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmZ
      ((integrable_const (1 : ℝ)).indicator (hW hs))
      (fun u _ _ ↦ (integrable_const _).integrableOn) ?_
      stronglyMeasurable_const.aestronglyMeasurable).symm
    intro u hu _
    have hu_Y : MeasurableSet[MeasurableSpace.comap Y mβ] u := by
      rcases hu with ⟨u', hu', rfl⟩; exact ⟨g ⁻¹' u', hg hu', rfl⟩
    have hP : P (W ⁻¹' s ∩ u) = P (W ⁻¹' s) * P u := by
      rcases hu_Y with ⟨v', hv', rfl⟩
      exact hWY.measure_inter_preimage_eq_mul s v' hs hv'
    rw [setIntegral_const, smul_eq_mul, mul_comm, setIntegral_indicator (hW hs),
      setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm, Measure.real_def,
      Measure.real_def, Measure.real_def, hP, ENNReal.toReal_mul]
  have hWY_eq : P⟦W ⁻¹' s ∩ Y ⁻¹' t | mZ⟧ =ᵐ[P]
      fun ω ↦ P.real (W ⁻¹' s) * (P⟦Y ⁻¹' t | mZ⟧) ω := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmZ
      ((integrable_const (1 : ℝ)).indicator ((hW hs).inter (hY ht)))
      (fun _ _ _ ↦ (integrable_condExp.const_mul _).integrableOn) ?_
      (stronglyMeasurable_condExp.const_mul _).aestronglyMeasurable).symm
    intro u hu _
    rw [integral_const_mul, setIntegral_condExp hmZ
        ((integrable_const (1 : ℝ)).indicator (hY ht)) hu,
      setIntegral_indicator (hY ht), setIntegral_const, smul_eq_mul, mul_one,
      setIntegral_indicator ((hW hs).inter (hY ht)), setIntegral_const, smul_eq_mul, mul_one]
    have hmeas : P (u ∩ (W ⁻¹' s ∩ Y ⁻¹' t)) = P (W ⁻¹' s) * P (u ∩ Y ⁻¹' t) := by
      rw [Set.inter_comm u (W ⁻¹' s ∩ Y ⁻¹' t), Set.inter_assoc, Set.inter_comm u (Y ⁻¹' t)]
      exact hIndSet u hu (Y ⁻¹' t) ⟨t, ht, rfl⟩
    simp only [Measure.real_def, hmeas, ENNReal.toReal_mul]
  filter_upwards [hW_const, hWY_eq] with ω hWω hWYω
  rw [hWYω, hWω]

/-- If `W` is independent of `Y`, `Z = g ∘ Y` is measurable, and `f` is measurable, then
`fun ω ↦ f (Z ω) (W ω)` is conditionally independent of `Y` given `Z`. -/
theorem condIndepFun_comp_of_indepFun_comp {W : Ω → α} {Y : Ω → β} {g : β → γ}
    {f : γ → α → δ} (hW : Measurable W) (hY : Measurable Y) (hg : Measurable g)
    (hf : Measurable (Function.uncurry f)) (hWY : W ⟂ᵢ[P] Y) :
    (fun ω ↦ f (g (Y ω)) (W ω)) ⟂ᵢ[g ∘ Y, hg.comp hY; P] Y := by
  have hZ : Measurable (g ∘ Y) := hg.comp hY
  have hWZ : W ⟂ᵢ[g ∘ Y, hZ; P] Y := condIndepFun_of_indepFun_comp hW hY hg hWY
  let mZ := MeasurableSpace.comap (g ∘ Y) mγ
  have hmZ : mZ ≤ mΩ := hZ.comap_le
  let p1 : Set (Set Ω) :=
    { A | ∃ u s, MeasurableSet u ∧ MeasurableSet s ∧ A = (g ∘ Y) ⁻¹' u ∩ W ⁻¹' s }
  let p2 : Set (Set Ω) := { B | ∃ t, MeasurableSet t ∧ B = Y ⁻¹' t }
  have hp1m : ∀ A ∈ p1, MeasurableSet[mΩ] A := by
    rintro _ ⟨u, s, hu, hs, rfl⟩; exact (hZ hu).inter (hW hs)
  have hp2m : ∀ B ∈ p2, MeasurableSet[mΩ] B := by
    rintro _ ⟨t, ht, rfl⟩; exact hY ht
  have hp1 : IsPiSystem p1 := by
    rintro _ ⟨u₁, s₁, hu₁, hs₁, rfl⟩ _ ⟨u₂, s₂, hu₂, hs₂, rfl⟩ _
    refine ⟨u₁ ∩ u₂, s₁ ∩ s₂, hu₁.inter hu₂, hs₁.inter hs₂, ?_⟩
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage]; tauto
  have hp2 : IsPiSystem p2 := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ _
    exact ⟨t₁ ∩ t₂, ht₁.inter ht₂, by ext ω; simp⟩
  have hIndSets : CondIndepSets mZ hmZ p1 p2 P := by
    rw [condIndepSets_iff mZ hmZ p1 p2 hp1m hp2m P]
    rintro _ _ ⟨u, s, hu, hs, rfl⟩ ⟨t, ht, rfl⟩
    have huZ : MeasurableSet[mZ] ((g ∘ Y) ⁻¹' u) := ⟨u, hu, rfl⟩
    have hsplit := (condIndepFun_iff_condExp_inter_preimage_eq_mul hW hY).mp hWZ s t hs ht
    have hLHS : P⟦((g ∘ Y) ⁻¹' u ∩ W ⁻¹' s) ∩ Y ⁻¹' t | mZ⟧ =ᵐ[P]
        ((g ∘ Y) ⁻¹' u).indicator (P⟦W ⁻¹' s ∩ Y ⁻¹' t | mZ⟧) := by
      rw [Set.inter_assoc, ← Set.indicator_indicator]
      exact condExp_indicator ((integrable_const (1 : ℝ)).indicator ((hW hs).inter (hY ht))) huZ
    have hRHS1 : P⟦(g ∘ Y) ⁻¹' u ∩ W ⁻¹' s | mZ⟧ =ᵐ[P]
        ((g ∘ Y) ⁻¹' u).indicator (P⟦W ⁻¹' s | mZ⟧) := by
      rw [← Set.indicator_indicator]
      exact condExp_indicator ((integrable_const (1 : ℝ)).indicator (hW hs)) huZ
    filter_upwards [hLHS, hRHS1, hsplit] with ω hL hR hS
    rw [hL, Pi.mul_apply, hR]
    by_cases hω : ω ∈ (g ∘ Y) ⁻¹' u
    · dsimp only [mZ]; simp [hω, hS]
    · simp [hω]
  have hCondPair : CondIndep mZ (MeasurableSpace.comap (fun ω ↦ (g (Y ω), W ω)) (mγ.prod mα))
      (MeasurableSpace.comap Y mβ) hmZ P := by
    refine condIndep_of_condIndep_of_le_left
      (condIndep_of_condIndep_of_le_right (hIndSets.condIndep' hp1m hp2m hp1 hp2) ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨t, ht, rfl⟩
    · rw [MeasurableSpace.comap_prodMk]
      refine sup_le ?_ ?_
      · rintro _ ⟨u, hu, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨u, Set.univ, hu, MeasurableSet.univ, by ext ω; simp⟩
      · rintro _ ⟨s, hs, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, s, MeasurableSet.univ, hs, by ext ω; simp⟩
  have hPair : (fun ω ↦ (g (Y ω), W ω)) ⟂ᵢ[g ∘ Y, hZ; P] Y :=
    (condIndepFun_iff_condIndep mZ hmZ (fun ω ↦ (g (Y ω), W ω)) Y P).mpr hCondPair
  simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
    hPair.comp hf measurable_id

/-- Conditional independence `X ⟂ᵢ[m', hm'; P] Y` with `m' ≤ σ(Y)` collapses the conditional
probability given `σ(Y)` to the conditional probability given `m'`. -/
theorem condExp_indicator_eq_of_condIndepFun_le {m' : MeasurableSpace Ω} (hm' : m' ≤ mΩ)
    {X : Ω → α} {Y : Ω → β} (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y)
    (hm'Y : m' ≤ MeasurableSpace.comap Y mβ) (hCI : CondIndepFun m' hm' X Y P)
    {s : Set α} (hs : MeasurableSet s) :
    P⟦X ⁻¹' s | MeasurableSpace.comap Y mβ⟧ =ᵐ[P] P⟦X ⁻¹' s | m'⟧ := by
  have hCond := (condIndepFun_iff_condIndep m' hm' X Y P).mp hCI
  have hDrop := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep (mΩ := mΩ)
    (mF := MeasurableSpace.comap Y mβ) (mG := m') (mH := MeasurableSpace.comap X mα)
    (Measurable.comap_le hY) hm' (Measurable.comap_le hX) hCond.symm ⟨s, hs, rfl⟩
  rwa [sup_eq_left.mpr hm'Y] at hDrop

end ConditionalIndependenceHelpers

section MarkovAndHMMTheorems

private lemma measurable_mulVec {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) :
    Measurable (fun x : κ → ℝ ↦ A *ᵥ x) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)

/-- Every state `stateTrajectory F B u G x₀ w k` is measurable whenever `x₀` and `w j` are. -/
theorem measurable_stateTrajectory {nx nu nw Ω : Type*} [Fintype nx] [Fintype nu] [Fintype nw]
    [MeasurableSpace Ω] (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (G : ℕ → Matrix nx nw ℝ) {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ}
    (hx₀ : Measurable x₀) (hw : ∀ k, Measurable (w k)) (k : ℕ) :
    Measurable (stateTrajectory F B u G x₀ w k) := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    have heq : stateTrajectory F B u G x₀ w (k + 1) =
        fun ω ↦ F k *ᵥ stateTrajectory F B u G x₀ w k ω + B k *ᵥ u k + G k *ᵥ w k ω :=
      funext fun ω ↦ stateTrajectory_succ F B u G x₀ w k ω
    rw [heq]
    exact (((measurable_mulVec (F k)).comp ih).add measurable_const).add
      ((measurable_mulVec (G k)).comp (hw k))

private def shockPrefixSet (K : ℕ) : Finset (Unit ⊕ ℕ ⊕ ℕ) :=
  insert (Sum.inl ()) ((Finset.range K).image fun m ↦ Sum.inr (Sum.inl m))

private lemma mem_shockPrefixSet_inl (K : ℕ) : Sum.inl () ∈ shockPrefixSet K :=
  Finset.mem_insert_self _ _

private lemma mem_shockPrefixSet_inr_inl {K m : ℕ} (hm : m < K) :
    Sum.inr (Sum.inl m) ∈ shockPrefixSet K :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩)

private lemma not_mem_shockPrefixSet_inr_inl (K : ℕ) :
    Sum.inr (Sum.inl K) ∉ shockPrefixSet K := by
  simp [shockPrefixSet]

private lemma not_mem_shockPrefixSet_inr_inr (K m : ℕ) :
    Sum.inr (Sum.inr m) ∉ shockPrefixSet K := by
  simp [shockPrefixSet]

private def prefixStateMap.{u} {nx nw nz : Type u} {nu : Type*} [Fintype nx] [Fintype nu]
    [Fintype nw] (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (G : ℕ → Matrix nx nw ℝ) (K : ℕ) : ∀ (m : ℕ), m ≤ K →
      ((i : shockPrefixSet K) → ShockSpace nx nw nz i.1) → nx → ℝ
  | 0, _, ξ => ξ ⟨Sum.inl (), mem_shockPrefixSet_inl K⟩
  | m + 1, hm, ξ =>
      F m *ᵥ prefixStateMap F B u G K m (Nat.le_of_lt hm) ξ + B m *ᵥ u m +
        G m *ᵥ ξ ⟨Sum.inr (Sum.inl m), mem_shockPrefixSet_inr_inl hm⟩

private lemma measurable_prefixStateMap.{u} {nx nw nz : Type u} {nu : Type*} [Fintype nx]
    [Fintype nu] [Fintype nw] (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) (K : ℕ) (m : ℕ) (hm : m ≤ K) :
    Measurable (prefixStateMap (nz := nz) F B u G K m hm) := by
  induction m with
  | zero =>
    exact measurable_pi_apply (⟨Sum.inl (), mem_shockPrefixSet_inl K⟩ : shockPrefixSet K)
  | succ m ih =>
    have hstep : prefixStateMap (nz := nz) F B u G K (m + 1) hm = fun ξ ↦
        F m *ᵥ prefixStateMap (nz := nz) F B u G K m (Nat.le_of_lt hm) ξ + B m *ᵥ u m +
          G m *ᵥ ξ ⟨Sum.inr (Sum.inl m), mem_shockPrefixSet_inr_inl hm⟩ := rfl
    rw [hstep]
    exact (((measurable_mulVec (F m)).comp (ih (Nat.le_of_lt hm))).add measurable_const).add
      ((measurable_mulVec (G m)).comp (measurable_pi_apply
        (⟨Sum.inr (Sum.inl m), mem_shockPrefixSet_inr_inl hm⟩ : shockPrefixSet K)))

private lemma prefixStateMap_eval.{u} {nx nw nz : Type u} {nu Ω : Type*} [Fintype nx]
    [Fintype nu] [Fintype nw] (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ}
    {v : ℕ → Ω → nz → ℝ} (K m : ℕ) (hm : m ≤ K) (ω : Ω) :
    prefixStateMap (nz := nz) F B u G K m hm
        (fun i : shockPrefixSet K ↦ shockFamily x₀ w v i.1 ω) =
      stateTrajectory F B u G x₀ w m ω := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [prefixStateMap, stateTrajectory_succ, ih (Nat.le_of_lt hm), shockFamily_inr_inl]

private lemma measurable_shockFamily.{u} {nx nw nz : Type u} {Ω : Type*} [MeasurableSpace Ω]
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hx₀ : Measurable x₀) (hw : ∀ k, Measurable (w k)) (hv : ∀ k, Measurable (v k)) :
    ∀ idx, Measurable (shockFamily x₀ w v idx) := by
  rintro (⟨⟨⟩⟩ | k | k) <;> [exact hx₀; exact hw k; exact hv k]

private lemma indepFun_shock_stateHistory.{u} {nx nw nz : Type u} {nu : Type*} [Fintype nx]
    [Fintype nu] [Fintype nw] [Fintype nz] [DecidableEq nx] [DecidableEq nw] [DecidableEq nz]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
    {m₀ : nx → ℝ} {P₀ : Matrix nx nx ℝ} {Θ : ℕ → Matrix nw nw ℝ} {R : ℕ → Matrix nz nz ℝ}
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hG : IsGaussianRealization m₀ P₀ Θ R P x₀ w v)
    (hx₀ : Measurable x₀) (hw : ∀ k, Measurable (w k)) (hv : ∀ k, Measurable (v k))
    (K : ℕ) (idx : Unit ⊕ ℕ ⊕ ℕ) (hidx : idx ∉ shockPrefixSet K) :
    shockFamily x₀ w v idx ⟂ᵢ[P]
      (fun ω (j : Fin (K + 1)) ↦ stateTrajectory F B u G x₀ w j.1 ω) := by
  have hdisj : Disjoint ({idx} : Finset _) (shockPrefixSet K) :=
    Finset.disjoint_singleton_left.mpr hidx
  have hind := hG.2.2.2.indepFun_finset {idx} (shockPrefixSet K) hdisj
    (measurable_shockFamily hx₀ hw hv)
  let evalIdx : ((i : ({idx} : Finset _)) → ShockSpace nx nw nz i.1) →
      ShockSpace nx nw nz idx := fun f ↦ f ⟨idx, Finset.mem_singleton_self idx⟩
  let toHist : ((i : shockPrefixSet K) → ShockSpace nx nw nz i.1) → Fin (K + 1) → nx → ℝ :=
    fun ξ j ↦ prefixStateMap (nz := nz) F B u G K j.1 (Nat.le_of_lt_succ j.2) ξ
  have heval_m : Measurable evalIdx :=
    measurable_pi_apply (⟨idx, Finset.mem_singleton_self idx⟩ : ({idx} : Finset _))
  have htoHist_m : Measurable toHist :=
    measurable_pi_iff.mpr fun j ↦ measurable_prefixStateMap F B u G K j.1 (Nat.le_of_lt_succ j.2)
  have hres := hind.comp heval_m htoHist_m
  have h1 : evalIdx ∘ (fun ω (i : ({idx} : Finset _)) ↦ shockFamily x₀ w v i.1 ω) =
      shockFamily x₀ w v idx := by ext ω; rfl
  have h2 : toHist ∘ (fun ω (i : shockPrefixSet K) ↦ shockFamily x₀ w v i.1 ω) =
      fun ω (j : Fin (K + 1)) ↦ stateTrajectory F B u G x₀ w j.1 ω := by
    ext ω j i
    exact congr_fun (prefixStateMap_eval F B u G K j.1 (Nat.le_of_lt_succ j.2) ω) i
  rwa [h1, h2] at hres

/-- Markov property of linear-Gaussian state trajectories (Eq. (4)): $x_{k+1}$ is conditionally
independent of the full history $(x_0, \dots, x_k)$ given $x_k$. -/
theorem stateTrajectory_markov.{u} {nx nw nz : Type u} {nu : Type*} [Fintype nx] [Fintype nu]
    [Fintype nw] [Fintype nz] [DecidableEq nx] [DecidableEq nw] [DecidableEq nz]
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
    {m₀ : nx → ℝ} {P₀ : Matrix nx nx ℝ} {Θ : ℕ → Matrix nw nw ℝ} {R : ℕ → Matrix nz nz ℝ}
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hG : IsGaussianRealization m₀ P₀ Θ R P x₀ w v)
    (hx₀ : Measurable x₀) (hw : ∀ k, Measurable (w k)) (hv : ∀ k, Measurable (v k))
    (k : ℕ) :
    (stateTrajectory F B u G x₀ w (k + 1)) ⟂ᵢ[
      stateTrajectory F B u G x₀ w k, measurable_stateTrajectory F B u G hx₀ hw k; P]
      (fun ω (j : Fin (k + 1)) ↦ stateTrajectory F B u G x₀ w j.1 ω) := by
  have hind := indepFun_shock_stateHistory F B u G hG hx₀ hw hv k (Sum.inr (Sum.inl k))
    (not_mem_shockPrefixSet_inr_inl k)
  rw [shockFamily_inr_inl] at hind
  let g : (Fin (k + 1) → nx → ℝ) → (nx → ℝ) := fun h ↦ h ⟨k, Nat.lt_succ_self k⟩
  let f : (nx → ℝ) → (nw → ℝ) → (nx → ℝ) := fun xk wk ↦ F k *ᵥ xk + B k *ᵥ u k + G k *ᵥ wk
  have hY_m : Measurable (fun ω (j : Fin (k + 1)) ↦ stateTrajectory F B u G x₀ w j.1 ω) :=
    measurable_pi_iff.mpr fun j ↦ measurable_stateTrajectory F B u G hx₀ hw j.1
  have hg_m : Measurable g := measurable_pi_apply (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))
  have hf_m : Measurable (Function.uncurry f) := by
    have h1 : Measurable (fun p : (nx → ℝ) × (nw → ℝ) ↦ F k *ᵥ p.1) :=
      (measurable_mulVec (F k)).comp measurable_fst
    have h2 : Measurable (fun p : (nx → ℝ) × (nw → ℝ) ↦ G k *ᵥ p.2) :=
      (measurable_mulVec (G k)).comp measurable_snd
    exact (h1.add measurable_const).add h2
  have hCI := condIndepFun_comp_of_indepFun_comp (hw k) hY_m hg_m hf_m hind
  have hf_eq : (fun ω ↦ f (g (fun j : Fin (k + 1) ↦ stateTrajectory F B u G x₀ w j.1 ω)) (w k ω)) =
      stateTrajectory F B u G x₀ w (k + 1) := by
    ext ω i; exact congr_fun (stateTrajectory_succ F B u G x₀ w k ω).symm i
  rw [hf_eq] at hCI; exact hCI

private lemma comap_state_le_history {nx nu nw Ω : Type*} [Fintype nx] [Fintype nu] [Fintype nw]
    (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
    (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nw → ℝ) (k : ℕ) :
    MeasurableSpace.comap (stateTrajectory F B u G x₀ w k) inferInstance ≤
      MeasurableSpace.comap (fun ω (j : Fin (k + 1)) ↦ stateTrajectory F B u G x₀ w j.1 ω)
        inferInstance := by
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨{h | h ⟨k, Nat.lt_succ_self k⟩ ∈ t},
    (measurable_pi_apply (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))) ht, rfl⟩

/-- Conditional-probability form of the Markov property (Eq. (4)): conditioning an event of
$x_{k+1}$ on $(x_0, \dots, x_k)$ equals conditioning on $x_k$. -/
theorem stateTrajectory_markov_condExp.{u} {nx nw nz : Type u} {nu : Type*} [Fintype nx]
    [Fintype nu] [Fintype nw] [Fintype nz] [DecidableEq nx] [DecidableEq nw] [DecidableEq nz]
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
    {m₀ : nx → ℝ} {P₀ : Matrix nx nx ℝ} {Θ : ℕ → Matrix nw nw ℝ} {R : ℕ → Matrix nz nz ℝ}
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hG : IsGaussianRealization m₀ P₀ Θ R P x₀ w v)
    (hx₀ : Measurable x₀) (hw : ∀ k, Measurable (w k)) (hv : ∀ k, Measurable (v k))
    (k : ℕ) {s : Set (nx → ℝ)} (hs : MeasurableSet s) :
    P⟦stateTrajectory F B u G x₀ w (k + 1) ⁻¹' s |
        MeasurableSpace.comap
          (fun ω (j : Fin (k + 1)) ↦ stateTrajectory F B u G x₀ w j.1 ω) inferInstance⟧ =ᵐ[P]
      P⟦stateTrajectory F B u G x₀ w (k + 1) ⁻¹' s |
        MeasurableSpace.comap (stateTrajectory F B u G x₀ w k) inferInstance⟧ := by
  have hY_m : Measurable (fun ω (j : Fin (k + 1)) ↦ stateTrajectory F B u G x₀ w j.1 ω) :=
    measurable_pi_iff.mpr fun j ↦ measurable_stateTrajectory F B u G hx₀ hw j.1
  exact condExp_indicator_eq_of_condIndepFun_le
    (measurable_stateTrajectory F B u G hx₀ hw k).comap_le
    (measurable_stateTrajectory F B u G hx₀ hw (k + 1)) hY_m
    (comap_state_le_history F B u G x₀ w k) (stateTrajectory_markov F B u G hG hx₀ hw hv k) hs

/-- Hidden Markov model (HMM) property of traditional linear observations (Eq. (7)):
$y_k = H_k x_k + v_k$ is conditionally independent of $(x_0, \dots, x_k)$ given $x_k$. -/
theorem tradMeas_hmm.{u} {nx nw nz : Type u} {nu : Type*} [Fintype nx] [Fintype nu] [Fintype nw]
    [Fintype nz] [DecidableEq nx] [DecidableEq nw] [DecidableEq nz]
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
    (H : ℕ → Matrix nz nx ℝ)
    {m₀ : nx → ℝ} {P₀ : Matrix nx nx ℝ} {Θ : ℕ → Matrix nw nw ℝ} {R : ℕ → Matrix nz nz ℝ}
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hG : IsGaussianRealization m₀ P₀ Θ R P x₀ w v)
    (hx₀ : Measurable x₀) (hw : ∀ k, Measurable (w k)) (hv : ∀ k, Measurable (v k))
    (k m : ℕ) :
    (fun ω ↦ H k *ᵥ stateTrajectory F B u G x₀ w k ω + v m ω) ⟂ᵢ[
      stateTrajectory F B u G x₀ w k, measurable_stateTrajectory F B u G hx₀ hw k; P]
      (fun ω (j : Fin (k + 1)) ↦ stateTrajectory F B u G x₀ w j.1 ω) := by
  have hind := indepFun_shock_stateHistory F B u G hG hx₀ hw hv k (Sum.inr (Sum.inr m))
    (not_mem_shockPrefixSet_inr_inr k m)
  rw [shockFamily_inr_inr] at hind
  let g : (Fin (k + 1) → nx → ℝ) → (nx → ℝ) := fun h ↦ h ⟨k, Nat.lt_succ_self k⟩
  let f : (nx → ℝ) → (nz → ℝ) → (nz → ℝ) := fun xk vm ↦ H k *ᵥ xk + vm
  have hY_m : Measurable (fun ω (j : Fin (k + 1)) ↦ stateTrajectory F B u G x₀ w j.1 ω) :=
    measurable_pi_iff.mpr fun j ↦ measurable_stateTrajectory F B u G hx₀ hw j.1
  have hg_m : Measurable g := measurable_pi_apply (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))
  have hf_m : Measurable (Function.uncurry f) :=
    ((measurable_mulVec (H k)).comp measurable_fst).add measurable_snd
  exact condIndepFun_comp_of_indepFun_comp (hv m) hY_m hg_m hf_m hind

/-- Conditional-probability form of the HMM property (Eq. (7)): $\mathbb{P}(y_k \in s \mid
x_0, \dots, x_k) = \mathbb{P}(y_k \in s \mid x_k)$ almost surely. -/
theorem tradMeas_hmm_condExp.{u} {nx nw nz : Type u} {nu : Type*} [Fintype nx] [Fintype nu]
    [Fintype nw] [Fintype nz] [DecidableEq nx] [DecidableEq nw] [DecidableEq nz]
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
    (H : ℕ → Matrix nz nx ℝ)
    {m₀ : nx → ℝ} {P₀ : Matrix nx nx ℝ} {Θ : ℕ → Matrix nw nw ℝ} {R : ℕ → Matrix nz nz ℝ}
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hG : IsGaussianRealization m₀ P₀ Θ R P x₀ w v)
    (hx₀ : Measurable x₀) (hw : ∀ k, Measurable (w k)) (hv : ∀ k, Measurable (v k))
    (k m : ℕ) {s : Set (nz → ℝ)} (hs : MeasurableSet s) :
    P⟦(fun ω ↦ H k *ᵥ stateTrajectory F B u G x₀ w k ω + v m ω) ⁻¹' s |
        MeasurableSpace.comap
          (fun ω (j : Fin (k + 1)) ↦ stateTrajectory F B u G x₀ w j.1 ω) inferInstance⟧ =ᵐ[P]
      P⟦(fun ω ↦ H k *ᵥ stateTrajectory F B u G x₀ w k ω + v m ω) ⁻¹' s |
        MeasurableSpace.comap (stateTrajectory F B u G x₀ w k) inferInstance⟧ := by
  have hx_m := measurable_stateTrajectory F B u G hx₀ hw k
  have hy_m : Measurable (fun ω ↦ H k *ᵥ stateTrajectory F B u G x₀ w k ω + v m ω) :=
    ((measurable_mulVec (H k)).comp hx_m).add (hv m)
  have hY_m : Measurable (fun ω (j : Fin (k + 1)) ↦ stateTrajectory F B u G x₀ w j.1 ω) :=
    measurable_pi_iff.mpr fun j ↦ measurable_stateTrajectory F B u G hx₀ hw j.1
  exact condExp_indicator_eq_of_condIndepFun_le hx_m.comap_le hy_m hY_m
    (comap_state_le_history F B u G x₀ w k) (tradMeas_hmm F B u G H hG hx₀ hw hv k m) hs

private lemma gaussianReal_Ioo_pos (a b : ℝ) (hab : a < b) :
    0 < (gaussianReal 0 1 (Set.Ioo a b)).toReal := by
  have hvol : volume (Set.Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)
  have hne : gaussianReal 0 1 (Set.Ioo a b) ≠ 0 :=
    mt (fun h ↦ gaussianReal_absolutelyContinuous' 0 one_ne_zero h) hvol
  exact ENNReal.toReal_pos hne (measure_ne_top (gaussianReal 0 1) _)

/-- Delayed-state LiDAR odometry measurements $y_1 = [-I \ \ I][x_0^\top, x_1^\top]^\top + v_1$
break the HMM property (Section 4, Eq. (8)): there exists an explicit `Fin 2` linear-Gaussian
realization where $y_1$ is not conditionally independent of $(x_0, x_1)$ given $x_1$. -/
theorem delayed_meas_not_hmm_fin_two :
    ∃ (m₀ : Fin 2 → ℝ) (P₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (F B G : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (u : ℕ → Fin 2 → ℝ)
      (Θ R : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x₀ : Ω → Fin 2 → ℝ) (w v : ℕ → Ω → Fin 2 → ℝ)
      (hx₁ : Measurable (stateTrajectory F B u G x₀ w 1)),
      Measurable (fun ω ↦ odomMeasMat (Fin 2) *ᵥ
        scAugState (stateTrajectory F B u G x₀ w 0 ω)
          (stateTrajectory F B u G x₀ w 1 ω) + v 1 ω) ∧
      IsWellPosedStateSpaceCov P₀ Θ R ∧
      IsGaussianRealization m₀ P₀ Θ R P x₀ w v ∧
      ¬ ((fun ω ↦ odomMeasMat (Fin 2) *ᵥ
          scAugState (stateTrajectory F B u G x₀ w 0 ω)
            (stateTrajectory F B u G x₀ w 1 ω) + v 1 ω) ⟂ᵢ[
          stateTrajectory F B u G x₀ w 1, hx₁; P]
        (fun ω (t : Fin 2) ↦ stateTrajectory F B u G x₀ w t.1 ω)) := by
  let Ω := (Unit ⊕ ℕ ⊕ ℕ) → EuclideanSpace ℝ (Fin 2)
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let P : Measure Ω := Measure.infinitePi fun _ ↦ μ₀
  let x₀ : Ω → Fin 2 → ℝ := fun ω ↦ (ω (Sum.inl ())).ofLp
  let w : ℕ → Ω → Fin 2 → ℝ := fun k ω ↦ (ω (Sum.inr (Sum.inl k))).ofLp
  let v : ℕ → Ω → Fin 2 → ℝ := fun k ω ↦ (ω (Sum.inr (Sum.inr k))).ofLp
  let F : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  let u : ℕ → Fin 2 → ℝ := fun _ ↦ 0
  let G : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let x := stateTrajectory F B u G x₀ w
  let y₁ : Ω → Fin 2 → ℝ := fun ω ↦
    odomMeasMat (Fin 2) *ᵥ scAugState (x 0 ω) (x 1 ω) + v 1 ω
  have hofLp_m : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
  have hx₀_m : Measurable x₀ := hofLp_m.comp (measurable_pi_apply (Sum.inl ()))
  have hw_m : ∀ k, Measurable (w k) :=
    fun k ↦ hofLp_m.comp (measurable_pi_apply (Sum.inr (Sum.inl k)))
  have hv_m : ∀ k, Measurable (v k) :=
    fun k ↦ hofLp_m.comp (measurable_pi_apply (Sum.inr (Sum.inr k)))
  have hx₀_eq : x 0 = x₀ := rfl
  have hx₁_eq : ∀ ω, x 1 ω = x₀ ω + w 0 ω := by
    intro ω
    simp [x, F, B, u, G, stateTrajectory_succ, stateTrajectory_zero]
  have hy₁_eq : ∀ ω, y₁ ω = w 0 ω + v 1 ω := by
    intro ω
    have hdom : odomMeasMat (Fin 2) *ᵥ scAugState (x 0 ω) (x 1 ω) = x 1 ω - x 0 ω := by
      simp only [odomMeasMat_def, scAugState_def, Matrix.fromCols_mulVec_sumElim, Matrix.neg_mulVec,
        Matrix.one_mulVec, neg_add_eq_sub]
    dsimp only [y₁]
    rw [hdom, hx₁_eq, hx₀_eq]
    abel
  have hx₁_m : Measurable (x 1) := measurable_stateTrajectory F B u G hx₀_m hw_m 1
  have hy₁_m : Measurable y₁ := by
    have heq : y₁ = fun ω ↦ w 0 ω + v 1 ω := funext hy₁_eq
    rw [heq]; exact (hw_m 0).add (hv_m 1)
  have hWell : IsWellPosedStateSpaceCov (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (fun _ : ℕ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ : ℕ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    ⟨Matrix.PosDef.one.posSemidef, fun _ ↦ Matrix.PosDef.one.posSemidef, fun _ ↦ Matrix.PosDef.one⟩
  have hGauss : IsGaussianRealization (0 : Fin 2 → ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (fun _ ↦ 1) (fun _ ↦ 1) P x₀ w v := by
    have hto0 : (WithLp.toLp 2 (0 : Fin 2 → ℝ)) = 0 := rfl
    refine ⟨?_, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
    · rw [hto0]
      exact (measurePreserving_eval_infinitePi (fun _ : Unit ⊕ ℕ ⊕ ℕ ↦ μ₀) (Sum.inl ())).hasLaw
    · exact (measurePreserving_eval_infinitePi (fun _ : Unit ⊕ ℕ ⊕ ℕ ↦ μ₀)
        (Sum.inr (Sum.inl k))).hasLaw
    · exact (measurePreserving_eval_infinitePi (fun _ : Unit ⊕ ℕ ⊕ ℕ ↦ μ₀)
        (Sum.inr (Sum.inr k))).hasLaw
    · have hind0 : iIndepFun (fun idx (ω : Ω) ↦ ω idx) P :=
        iIndepFun_infinitePi (P := fun _ : Unit ⊕ ℕ ⊕ ℕ ↦ μ₀) fun _ ↦ measurable_id
      let g : (idx : Unit ⊕ ℕ ⊕ ℕ) →
          EuclideanSpace ℝ (Fin 2) → ShockSpace (Fin 2) (Fin 2) (Fin 2) idx
        | Sum.inl () => fun z ↦ z.ofLp
        | Sum.inr (Sum.inl _) => fun z ↦ z.ofLp
        | Sum.inr (Sum.inr _) => fun z ↦ z.ofLp
      have hg_m : ∀ idx, Measurable (g idx) := by
        rintro (⟨⟨⟩⟩ | k | k) <;> exact hofLp_m
      convert hind0.comp g hg_m using 1
      ext idx ω; rcases idx with ⟨⟨⟩⟩ | k | k <;> rfl
  refine ⟨0, 1, F, B, G, u, fun _ ↦ 1, fun _ ↦ 1, Ω, inferInstance, inferInstance, P,
    inferInstance, x₀, w, v, hx₁_m, hy₁_m, hWell, hGauss, ?_⟩
  intro hCI
  let σ : (Unit ⊕ ℕ ⊕ ℕ) ≃ (Unit ⊕ ℕ ⊕ ℕ) :=
    Equiv.swap (Sum.inl ()) (Sum.inr (Sum.inl 0))
  let swapΩ : Ω → Ω := fun ω idx ↦ ω (σ idx)
  have hswap_m : Measurable swapΩ :=
    measurable_pi_iff.mpr fun idx ↦ measurable_pi_apply (σ idx)
  have hswap_pres : P.map swapΩ = P := by
    simpa [P, swapΩ] using Measure.map_infinitePi_infinitePi_of_inj (P := fun _ ↦ μ₀) σ.injective
  have hx₀_swap : ∀ ω, x₀ (swapΩ ω) = w 0 ω := fun ω ↦ by
    simp [swapΩ, x₀, w, σ, Equiv.swap_apply_left]
  have hw₀_swap : ∀ ω, w 0 (swapΩ ω) = x₀ ω := fun ω ↦ by
    simp [swapΩ, x₀, w, σ, Equiv.swap_apply_right]
  have hx₁_swap : ∀ ω, x 1 (swapΩ ω) = x 1 ω := fun ω ↦ by
    rw [hx₁_eq, hx₀_swap, hw₀_swap, add_comm, ← hx₁_eq]
  let A : Set Ω := {ω | 0 ≤ y₁ ω 0}
  let B₁ : Set Ω := {ω | x₀ ω 0 ≤ -2 ∧ 0 ≤ x 1 ω 0}
  let B₂ : Set Ω := {ω | w 0 ω 0 ≤ -2 ∧ 0 ≤ x 1 ω 0}
  let sA : Set (Fin 2 → ℝ) := {z | 0 ≤ z 0}
  let sB₁ : Set (Fin 2 → Fin 2 → ℝ) := {h | h 0 0 ≤ -2 ∧ 0 ≤ h 1 0}
  let sB₂ : Set (Fin 2 → Fin 2 → ℝ) := {h | h 1 0 - h 0 0 ≤ -2 ∧ 0 ≤ h 1 0}
  have hsA_m : MeasurableSet sA := measurableSet_le measurable_const (measurable_pi_apply 0)
  have hp00 : Measurable (fun h : Fin 2 → Fin 2 → ℝ ↦ h 0 0) :=
    (measurable_pi_apply 0).comp (measurable_pi_apply 0)
  have hp10 : Measurable (fun h : Fin 2 → Fin 2 → ℝ ↦ h 1 0) :=
    (measurable_pi_apply 0).comp (measurable_pi_apply 1)
  have hsB₁_m : MeasurableSet sB₁ :=
    (measurableSet_le hp00 measurable_const).inter (measurableSet_le measurable_const hp10)
  have hsB₂_m : MeasurableSet sB₂ :=
    (measurableSet_le (hp10.sub hp00) measurable_const).inter
      (measurableSet_le measurable_const hp10)
  let hist : Ω → Fin 2 → Fin 2 → ℝ := fun ω t ↦ x t.1 ω
  have hhist_m : Measurable hist :=
    measurable_pi_iff.mpr fun t ↦ by fin_cases t <;> [exact hx₀_m; exact hx₁_m]
  have hA_eq : A = y₁ ⁻¹' sA := rfl
  have hB₁_eq : B₁ = hist ⁻¹' sB₁ := by ext ω; simp [B₁, hist, sB₁, x, stateTrajectory_zero]
  have hB₂_eq : B₂ = hist ⁻¹' sB₂ := by
    ext ω
    change (w 0 ω 0 ≤ -2 ∧ 0 ≤ x 1 ω 0) ↔ (x 1 ω 0 - x 0 ω 0 ≤ -2 ∧ 0 ≤ x 1 ω 0)
    rw [hx₁_eq, hx₀_eq]; simp
  have hB₁_m : MeasurableSet B₁ := by rw [hB₁_eq]; exact hhist_m hsB₁_m
  have hB₂_m : MeasurableSet B₂ := by rw [hB₂_eq]; exact hhist_m hsB₂_m
  have hA_m : MeasurableSet A := by rw [hA_eq]; exact hy₁_m hsA_m
  have hB_swap : swapΩ ⁻¹' B₁ = B₂ := by
    ext ω; simp [B₁, B₂, hx₀_swap, hx₁_swap]
  have hmx₁ : MeasurableSpace.comap (x 1) inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hx₁_m.comap_le
  have hceB : P⟦B₁ | MeasurableSpace.comap (x 1) inferInstance⟧ =ᵐ[P]
      P⟦B₂ | MeasurableSpace.comap (x 1) inferInstance⟧ := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmx₁
      ((integrable_const (1 : ℝ)).indicator hB₁_m)
      (fun _ _ _ ↦ integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable).symm
    intro u hu _
    rcases hu with ⟨U, hU, rfl⟩
    have hu_m : MeasurableSet ((x 1) ⁻¹' U) := hx₁_m hU
    have hu_swap : swapΩ ⁻¹' ((x 1) ⁻¹' U) = (x 1) ⁻¹' U := by
      ext ω; simp [hx₁_swap]
    have hP_eq : P ((x 1) ⁻¹' U ∩ B₁) = P ((x 1) ⁻¹' U ∩ B₂) := by
      calc P ((x 1) ⁻¹' U ∩ B₁)
          = (P.map swapΩ) ((x 1) ⁻¹' U ∩ B₁) := by rw [hswap_pres]
        _ = P (swapΩ ⁻¹' ((x 1) ⁻¹' U ∩ B₁)) :=
            Measure.map_apply hswap_m (hu_m.inter hB₁_m)
        _ = P ((x 1) ⁻¹' U ∩ B₂) := by rw [Set.preimage_inter, hu_swap, hB_swap]
    rw [setIntegral_condExp hmx₁ ((integrable_const (1 : ℝ)).indicator hB₂_m) ⟨U, hU, rfl⟩,
      setIntegral_indicator hB₂_m, setIntegral_indicator hB₁_m, setIntegral_const,
      setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      Measure.real_def, Measure.real_def, hP_eq]
  have hsplit1 : P⟦A ∩ B₁ | MeasurableSpace.comap (x 1) inferInstance⟧ =ᵐ[P]
      fun ω ↦ (P⟦A | MeasurableSpace.comap (x 1) inferInstance⟧) ω *
        (P⟦B₁ | MeasurableSpace.comap (x 1) inferInstance⟧) ω := by
    rw [hA_eq, hB₁_eq]
    exact (condIndepFun_iff_condExp_inter_preimage_eq_mul hy₁_m hhist_m).mp hCI sA sB₁ hsA_m hsB₁_m
  have hsplit2 : P⟦A ∩ B₂ | MeasurableSpace.comap (x 1) inferInstance⟧ =ᵐ[P]
      fun ω ↦ (P⟦A | MeasurableSpace.comap (x 1) inferInstance⟧) ω *
        (P⟦B₂ | MeasurableSpace.comap (x 1) inferInstance⟧) ω := by
    rw [hA_eq, hB₂_eq]
    exact (condIndepFun_iff_condExp_inter_preimage_eq_mul hy₁_m hhist_m).mp hCI sA sB₂ hsA_m hsB₂_m
  have hceAB : P⟦A ∩ B₁ | MeasurableSpace.comap (x 1) inferInstance⟧ =ᵐ[P]
      P⟦A ∩ B₂ | MeasurableSpace.comap (x 1) inferInstance⟧ := by
    filter_upwards [hsplit1, hsplit2, hceB] with ω h1 h2 hB
    rw [h1, h2, hB]
  have hPAB_eq : P.real (A ∩ B₁) = P.real (A ∩ B₂) := by
    have hi1 : ∫ ω, (P⟦A ∩ B₁ | MeasurableSpace.comap (x 1) inferInstance⟧) ω ∂P =
        P.real (A ∩ B₁) := by
      rw [integral_condExp hmx₁, integral_indicator (hA_m.inter hB₁_m), setIntegral_const,
        smul_eq_mul, mul_one]
    have hi2 : ∫ ω, (P⟦A ∩ B₂ | MeasurableSpace.comap (x 1) inferInstance⟧) ω ∂P =
        P.real (A ∩ B₂) := by
      rw [integral_condExp hmx₁, integral_indicator (hA_m.inter hB₂_m), setIntegral_const,
        smul_eq_mul, mul_one]
    rw [← hi1, ← hi2]; exact integral_congr_ae hceAB
  have hPB_eq : P.real B₁ = P.real B₂ := by
    have hP : P B₁ = P B₂ := by
      calc P B₁ = (P.map swapΩ) B₁ := by rw [hswap_pres]
        _ = P (swapΩ ⁻¹' B₁) := Measure.map_apply hswap_m hB₁_m
        _ = P B₂ := by rw [hB_swap]
    simp only [Measure.real_def, hP]
  have hx₀0_law : HasLaw (fun ω ↦ x₀ ω 0) (gaussianReal 0 1) P := by
    have hmp := (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
      Matrix.PosDef.one.posSemidef (i := (0 : Fin 2))).comp
      (measurePreserving_eval_infinitePi (fun _ : Unit ⊕ ℕ ⊕ ℕ ↦ μ₀) (Sum.inl ()))
    simpa [x₀, P, μ₀, Ω, Function.comp_def] using hmp.hasLaw
  have hw00_law : HasLaw (fun ω ↦ w 0 ω 0) (gaussianReal 0 1) P := by
    have hmp := (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
      Matrix.PosDef.one.posSemidef (i := (0 : Fin 2))).comp
      (measurePreserving_eval_infinitePi (fun _ : Unit ⊕ ℕ ⊕ ℕ ↦ μ₀) (Sum.inr (Sum.inl 0)))
    simpa [w, P, μ₀, Ω, Function.comp_def] using hmp.hasLaw
  have hv10_law : HasLaw (fun ω ↦ v 1 ω 0) (gaussianReal 0 1) P := by
    have hmp := (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
      Matrix.PosDef.one.posSemidef (i := (0 : Fin 2))).comp
      (measurePreserving_eval_infinitePi (fun _ : Unit ⊕ ℕ ⊕ ℕ ↦ μ₀) (Sum.inr (Sum.inr 1)))
    simpa [v, P, μ₀, Ω, Function.comp_def] using hmp.hasLaw
  have hind0 : iIndepFun (fun idx (ω : Ω) ↦ ω idx) P :=
    iIndepFun_infinitePi (P := fun _ : Unit ⊕ ℕ ⊕ ℕ ↦ μ₀) fun _ ↦ measurable_id
  have hx₀w0_ind : (fun ω ↦ x₀ ω 0) ⟂ᵢ[P] (fun ω ↦ w 0 ω 0) :=
    (hind0.indepFun (i := Sum.inl ()) (j := Sum.inr (Sum.inl 0)) (by simp)).comp
      ((measurable_pi_apply 0).comp hofLp_m) ((measurable_pi_apply 0).comp hofLp_m)
  have hv1_ind_pair : (fun ω ↦ v 1 ω 0) ⟂ᵢ[P] (fun ω ↦ (x₀ ω 0, w 0 ω 0)) := by
    let S₁ : Finset (Unit ⊕ ℕ ⊕ ℕ) := {Sum.inr (Sum.inr 1)}
    let S₂ : Finset (Unit ⊕ ℕ ⊕ ℕ) := {Sum.inl (), Sum.inr (Sum.inl 0)}
    have hS : Disjoint S₁ S₂ := by simp [S₁, S₂]
    have hf := hind0.indepFun_finset S₁ S₂ hS fun idx ↦ measurable_pi_apply idx
    let g₁ : (S₁ → EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun f ↦ (f ⟨Sum.inr (Sum.inr 1), by simp [S₁]⟩).ofLp 0
    let g₂ : (S₂ → EuclideanSpace ℝ (Fin 2)) → ℝ × ℝ :=
      fun f ↦ ((f ⟨Sum.inl (), by simp [S₂]⟩).ofLp 0,
        (f ⟨Sum.inr (Sum.inl 0), by simp [S₂]⟩).ofLp 0)
    have hg₁_m : Measurable g₁ :=
      (measurable_pi_apply 0).comp (hofLp_m.comp (measurable_pi_apply _))
    have hg₂_m : Measurable g₂ :=
      ((measurable_pi_apply 0).comp (hofLp_m.comp (measurable_pi_apply
          (⟨Sum.inl (), by simp [S₂]⟩ : S₂)))).prodMk
        ((measurable_pi_apply 0).comp (hofLp_m.comp (measurable_pi_apply
          (⟨Sum.inr (Sum.inl 0), by simp [S₂]⟩ : S₂))))
    simpa [g₁, g₂, x₀, w, v, Function.comp_def] using hf.comp hg₁_m hg₂_m
  have hB₁_pos : 0 < P.real B₁ := by
    let E₁ : Set Ω := (fun ω ↦ x₀ ω 0) ⁻¹' Set.Ioo (-4) (-2)
    let E₂ : Set Ω := (fun ω ↦ w 0 ω 0) ⁻¹' Set.Ioo 4 6
    have hsub : E₁ ∩ E₂ ⊆ B₁ := by
      rintro ω ⟨h1, h2⟩
      refine ⟨le_of_lt h1.2, ?_⟩
      rw [hx₁_eq]; dsimp only [Pi.add_apply]; linarith [h1.1, h2.1]
    have hPE : P (E₁ ∩ E₂) = P E₁ * P E₂ :=
      hx₀w0_ind.measure_inter_preimage_eq_mul _ _ measurableSet_Ioo measurableSet_Ioo
    have hE₁_pos : 0 < P.real E₁ := by
      have hm : P E₁ = gaussianReal 0 1 (Set.Ioo (-4) (-2)) := by
        rw [← hx₀0_law.map_eq]
        exact (Measure.map_apply ((measurable_pi_apply 0).comp hx₀_m) measurableSet_Ioo).symm
      rw [Measure.real_def, hm]
      exact gaussianReal_Ioo_pos (-4) (-2) (by norm_num)
    have hE₂_pos : 0 < P.real E₂ := by
      have hm : P E₂ = gaussianReal 0 1 (Set.Ioo 4 6) := by
        rw [← hw00_law.map_eq]
        exact (Measure.map_apply ((measurable_pi_apply 0).comp (hw_m 0)) measurableSet_Ioo).symm
      rw [Measure.real_def, hm]
      exact gaussianReal_Ioo_pos 4 6 (by norm_num)
    have hprod_pos : 0 < P.real (E₁ ∩ E₂) := by
      rw [Measure.real_def, hPE, ENNReal.toReal_mul]
      exact mul_pos hE₁_pos hE₂_pos
    exact hprod_pos.trans_le (measureReal_mono hsub)
  let Vneg : Set Ω := (fun ω ↦ v 1 ω 0) ⁻¹' Set.Ici (-2)
  let Vpos : Set Ω := (fun ω ↦ v 1 ω 0) ⁻¹' Set.Ici 2
  have hlower : P.real Vneg * P.real B₁ ≤ P.real (A ∩ B₁) := by
    have hsub : Vneg ∩ B₁ ⊆ A ∩ B₁ := by
      rintro ω ⟨hV, hB⟩
      refine ⟨?_, hB⟩
      change -2 ≤ v 1 ω 0 at hV
      change x₀ ω 0 ≤ -2 ∧ 0 ≤ x 1 ω 0 at hB
      have hw_ge : 2 ≤ w 0 ω 0 := by
        have hx1 : 0 ≤ x₀ ω 0 + w 0 ω 0 := by simpa [hx₁_eq] using hB.2
        linarith [hB.1]
      change 0 ≤ y₁ ω 0
      rw [hy₁_eq]; dsimp only [Pi.add_apply]; linarith
    have hB₁_pair :
        B₁ = (fun ω ↦ (x₀ ω 0, w 0 ω 0)) ⁻¹' {p : ℝ × ℝ | p.1 ≤ -2 ∧ 0 ≤ p.1 + p.2} := by
      ext ω; simp [B₁, hx₁_eq]
    have hB₁_pair_m : MeasurableSet {p : ℝ × ℝ | p.1 ≤ -2 ∧ 0 ≤ p.1 + p.2} :=
      (measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le measurable_const (measurable_fst.add measurable_snd))
    have hP_ind : P (Vneg ∩ B₁) = P Vneg * P B₁ := by
      rw [hB₁_pair]
      exact hv1_ind_pair.measure_inter_preimage_eq_mul _ _ measurableSet_Ici hB₁_pair_m
    calc P.real Vneg * P.real B₁ = P.real (Vneg ∩ B₁) := by
          rw [Measure.real_def, Measure.real_def, Measure.real_def, hP_ind, ENNReal.toReal_mul]
      _ ≤ P.real (A ∩ B₁) := measureReal_mono hsub
  have hupper : P.real (A ∩ B₂) ≤ P.real Vpos * P.real B₁ := by
    have hsub : A ∩ B₂ ⊆ Vpos ∩ B₂ := by
      rintro ω ⟨hA, hB⟩
      refine ⟨?_, hB⟩
      change 0 ≤ y₁ ω 0 at hA
      change w 0 ω 0 ≤ -2 ∧ 0 ≤ x 1 ω 0 at hB
      rw [hy₁_eq] at hA; dsimp only [Pi.add_apply] at hA
      change 2 ≤ v 1 ω 0
      linarith [hB.1]
    have hB₂_pair :
        B₂ = (fun ω ↦ (x₀ ω 0, w 0 ω 0)) ⁻¹' {p : ℝ × ℝ | p.2 ≤ -2 ∧ 0 ≤ p.1 + p.2} := by
      ext ω; simp [B₂, hx₁_eq]
    have hB₂_pair_m : MeasurableSet {p : ℝ × ℝ | p.2 ≤ -2 ∧ 0 ≤ p.1 + p.2} :=
      (measurableSet_le measurable_snd measurable_const).inter
        (measurableSet_le measurable_const (measurable_fst.add measurable_snd))
    have hP_ind : P (Vpos ∩ B₂) = P Vpos * P B₂ := by
      rw [hB₂_pair]
      exact hv1_ind_pair.measure_inter_preimage_eq_mul _ _ measurableSet_Ici hB₂_pair_m
    calc P.real (A ∩ B₂) ≤ P.real (Vpos ∩ B₂) := measureReal_mono hsub
      _ = P.real Vpos * P.real B₂ := by
          rw [Measure.real_def, Measure.real_def, Measure.real_def, hP_ind, ENNReal.toReal_mul]
      _ = P.real Vpos * P.real B₁ := by rw [hPB_eq]
  have hV_strict : P.real Vpos < P.real Vneg := by
    let Vmid : Set Ω := (fun ω ↦ v 1 ω 0) ⁻¹' Set.Ioo (-1) 1
    have hdisj : Disjoint Vpos Vmid := by
      rw [Set.disjoint_left]
      rintro ω h1 h2
      change 2 ≤ v 1 ω 0 at h1; change -1 < v 1 ω 0 ∧ v 1 ω 0 < 1 at h2; linarith
    have hunion : Vpos ∪ Vmid ⊆ Vneg := by
      rintro ω (h1 | h2)
      · change 2 ≤ v 1 ω 0 at h1; change -2 ≤ v 1 ω 0; linarith
      · change -1 < v 1 ω 0 ∧ v 1 ω 0 < 1 at h2; change -2 ≤ v 1 ω 0; linarith
    have hVmid_m : MeasurableSet Vmid := ((measurable_pi_apply 0).comp (hv_m 1)) measurableSet_Ioo
    have hVmid_pos : 0 < P.real Vmid := by
      have hm : P Vmid = gaussianReal 0 1 (Set.Ioo (-1) 1) := by
        rw [← hv10_law.map_eq]
        exact (Measure.map_apply ((measurable_pi_apply 0).comp (hv_m 1)) measurableSet_Ioo).symm
      rw [Measure.real_def, hm]
      exact gaussianReal_Ioo_pos (-1) 1 (by norm_num)
    have hadd : P (Vpos ∪ Vmid) = P Vpos + P Vmid := measure_union hdisj hVmid_m
    have hadd_real : P.real Vpos + P.real Vmid = P.real (Vpos ∪ Vmid) := by
      rw [Measure.real_def, Measure.real_def, Measure.real_def, hadd,
        ENNReal.toReal_add (measure_ne_top P Vpos) (measure_ne_top P Vmid)]
    have hle : P.real (Vpos ∪ Vmid) ≤ P.real Vneg := measureReal_mono hunion
    linarith
  have hstrict_mul : P.real Vpos * P.real B₁ < P.real Vneg * P.real B₁ :=
    mul_lt_mul_of_pos_right hV_strict hB₁_pos
  linarith

/-- Stochastic-cloning augmented state trajectory satisfies the augmented transition dynamics
(Section 5, Eqs. (11), (14)–(15)). -/
theorem scAugState_dynamics {nx nu nw Ω : Type*} [Fintype nx] [Fintype nu] [Fintype nw]
    [DecidableEq nx] (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (G : ℕ → Matrix nx nw ℝ) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nw → ℝ) (k : ℕ) (ω : Ω) :
    scAugState (stateTrajectory F B u G x₀ w (k + 1) ω)
        (stateTrajectory F B u G x₀ w (k + 2) ω) =
      scAugTransition (F (k + 1)) *ᵥ
          scAugState (stateTrajectory F B u G x₀ w k ω)
            (stateTrajectory F B u G x₀ w (k + 1) ω) +
        scAugInputMat (B (k + 1)) *ᵥ u (k + 1) +
        Matrix.fromRows (0 : Matrix nx nw ℝ) (G (k + 1)) *ᵥ w (k + 1) ω := by
  simp only [scAugState_def, scAugTransition_def, scAugInputMat_def, Matrix.fromBlocks_mulVec,
    Matrix.fromRows_mulVec]
  ext i
  rcases i with i | i
  · simp
  · simp [stateTrajectory_succ]

private lemma measurable_scAugState_pair (nx : Type*) (k : ℕ) :
    Measurable (fun h : Fin (k + 2) → nx → ℝ ↦
      scAugState (h ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩)
        (h ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)) := by
  refine measurable_pi_iff.mpr ?_
  rintro (i | i)
  · simp only [scAugState_inl]
    exact (measurable_pi_apply i).comp
      (measurable_pi_apply (⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ : Fin (k + 2)))
  · simp only [scAugState_inr]
    exact (measurable_pi_apply i).comp
      (measurable_pi_apply (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)))

/-- Stochastic-cloning augmented state `scAugState (x k) (x (k + 1))` satisfies the Markov property
with respect to the augmented state history. -/
theorem scAugState_markov.{u} {nx nw nz : Type u} {nu : Type*} [Fintype nx] [Fintype nu]
    [Fintype nw] [Fintype nz] [DecidableEq nx] [DecidableEq nw] [DecidableEq nz]
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
    {m₀ : nx → ℝ} {P₀ : Matrix nx nx ℝ} {Θ : ℕ → Matrix nw nw ℝ} {R : ℕ → Matrix nz nz ℝ}
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hG : IsGaussianRealization m₀ P₀ Θ R P x₀ w v)
    (hx₀ : Measurable x₀) (hw : ∀ k, Measurable (w k)) (hv : ∀ k, Measurable (v k))
    (k : ℕ)
    (hZ_m : Measurable (fun ω ↦ scAugState (stateTrajectory F B u G x₀ w k ω)
      (stateTrajectory F B u G x₀ w (k + 1) ω))) :
    (fun ω ↦ scAugState (stateTrajectory F B u G x₀ w (k + 1) ω)
        (stateTrajectory F B u G x₀ w (k + 2) ω)) ⟂ᵢ[
      fun ω ↦ scAugState (stateTrajectory F B u G x₀ w k ω)
        (stateTrajectory F B u G x₀ w (k + 1) ω), hZ_m; P]
      (fun ω (j : Fin (k + 2)) ↦ stateTrajectory F B u G x₀ w j.1 ω) := by
  have hind := indepFun_shock_stateHistory F B u G hG hx₀ hw hv (k + 1) (Sum.inr (Sum.inl (k + 1)))
    (not_mem_shockPrefixSet_inr_inl (k + 1))
  rw [shockFamily_inr_inl] at hind
  let g : (Fin (k + 2) → nx → ℝ) → (nx ⊕ nx → ℝ) := fun h ↦
    scAugState (h ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩)
      (h ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)
  let f : (nx ⊕ nx → ℝ) → (nw → ℝ) → (nx ⊕ nx → ℝ) := fun z wk ↦
    scAugTransition (F (k + 1)) *ᵥ z + scAugInputMat (B (k + 1)) *ᵥ u (k + 1) +
      Matrix.fromRows (0 : Matrix nx nw ℝ) (G (k + 1)) *ᵥ wk
  have hY_m : Measurable (fun ω (j : Fin (k + 2)) ↦ stateTrajectory F B u G x₀ w j.1 ω) :=
    measurable_pi_iff.mpr fun j ↦ measurable_stateTrajectory F B u G hx₀ hw j.1
  have hg_m : Measurable g := measurable_scAugState_pair nx k
  have hf_m : Measurable (Function.uncurry f) :=
    (((measurable_mulVec (scAugTransition (F (k + 1)))).comp measurable_fst).add
      measurable_const).add
      ((measurable_mulVec (Matrix.fromRows (0 : Matrix nx nw ℝ) (G (k + 1)))).comp measurable_snd)
  have hCI := condIndepFun_comp_of_indepFun_comp (hw (k + 1)) hY_m hg_m hf_m hind
  have hf_eq : (fun ω ↦ f (g (fun j : Fin (k + 2) ↦ stateTrajectory F B u G x₀ w j.1 ω))
      (w (k + 1) ω)) = fun ω ↦ scAugState (stateTrajectory F B u G x₀ w (k + 1) ω)
        (stateTrajectory F B u G x₀ w (k + 2) ω) := by
    ext ω i; exact congr_fun (scAugState_dynamics F B u G x₀ w k ω).symm i
  rw [hf_eq] at hCI; exact hCI

/-- Augmented stochastic-cloning measurement model restores the HMM property (Section 5,
Eq. (12)). -/
theorem scAugMeas_hmm.{u} {nx nw nz : Type u} {nu : Type*} [Fintype nx] [Fintype nu] [Fintype nw]
    [Fintype nz] [DecidableEq nx] [DecidableEq nw] [DecidableEq nz]
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
    (Hprev Hcur : Matrix nz nx ℝ)
    {m₀ : nx → ℝ} {P₀ : Matrix nx nx ℝ} {Θ : ℕ → Matrix nw nw ℝ} {R : ℕ → Matrix nz nz ℝ}
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hG : IsGaussianRealization m₀ P₀ Θ R P x₀ w v)
    (hx₀ : Measurable x₀) (hw : ∀ k, Measurable (w k)) (hv : ∀ k, Measurable (v k))
    (k m : ℕ)
    (hZ_m : Measurable (fun ω ↦ scAugState (stateTrajectory F B u G x₀ w k ω)
      (stateTrajectory F B u G x₀ w (k + 1) ω))) :
    (fun ω ↦ scAugMeasMat Hprev Hcur *ᵥ
        scAugState (stateTrajectory F B u G x₀ w k ω)
          (stateTrajectory F B u G x₀ w (k + 1) ω) + v m ω) ⟂ᵢ[
      fun ω ↦ scAugState (stateTrajectory F B u G x₀ w k ω)
        (stateTrajectory F B u G x₀ w (k + 1) ω), hZ_m; P]
      (fun ω (j : Fin (k + 2)) ↦ stateTrajectory F B u G x₀ w j.1 ω) := by
  have hind := indepFun_shock_stateHistory F B u G hG hx₀ hw hv (k + 1) (Sum.inr (Sum.inr m))
    (not_mem_shockPrefixSet_inr_inr (k + 1) m)
  rw [shockFamily_inr_inr] at hind
  let g : (Fin (k + 2) → nx → ℝ) → (nx ⊕ nx → ℝ) := fun h ↦
    scAugState (h ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩)
      (h ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)
  let f : (nx ⊕ nx → ℝ) → (nz → ℝ) → (nz → ℝ) := fun z vm ↦ scAugMeasMat Hprev Hcur *ᵥ z + vm
  have hY_m : Measurable (fun ω (j : Fin (k + 2)) ↦ stateTrajectory F B u G x₀ w j.1 ω) :=
    measurable_pi_iff.mpr fun j ↦ measurable_stateTrajectory F B u G hx₀ hw j.1
  have hg_m : Measurable g := measurable_scAugState_pair nx k
  have hf_m : Measurable (Function.uncurry f) :=
    ((measurable_mulVec (scAugMeasMat Hprev Hcur)).comp measurable_fst).add measurable_snd
  exact condIndepFun_comp_of_indepFun_comp (hv m) hY_m hg_m hf_m hind

/-- Conditional-probability form of HMM restoration for stochastic cloning. -/
theorem scAugMeas_hmm_condExp.{u} {nx nw nz : Type u} {nu : Type*} [Fintype nx] [Fintype nu]
    [Fintype nw] [Fintype nz] [DecidableEq nx] [DecidableEq nw] [DecidableEq nz]
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
    (Hprev Hcur : Matrix nz nx ℝ)
    {m₀ : nx → ℝ} {P₀ : Matrix nx nx ℝ} {Θ : ℕ → Matrix nw nw ℝ} {R : ℕ → Matrix nz nz ℝ}
    {x₀ : Ω → nx → ℝ} {w : ℕ → Ω → nw → ℝ} {v : ℕ → Ω → nz → ℝ}
    (hG : IsGaussianRealization m₀ P₀ Θ R P x₀ w v)
    (hx₀ : Measurable x₀) (hw : ∀ k, Measurable (w k)) (hv : ∀ k, Measurable (v k))
    (k m : ℕ)
    (hZ_m : Measurable (fun ω ↦ scAugState (stateTrajectory F B u G x₀ w k ω)
      (stateTrajectory F B u G x₀ w (k + 1) ω)))
    {s : Set (nz → ℝ)} (hs : MeasurableSet s) :
    P⟦(fun ω ↦ scAugMeasMat Hprev Hcur *ᵥ
        scAugState (stateTrajectory F B u G x₀ w k ω)
          (stateTrajectory F B u G x₀ w (k + 1) ω) + v m ω) ⁻¹' s |
        MeasurableSpace.comap
          (fun ω (j : Fin (k + 2)) ↦ stateTrajectory F B u G x₀ w j.1 ω) inferInstance⟧ =ᵐ[P]
      P⟦(fun ω ↦ scAugMeasMat Hprev Hcur *ᵥ
        scAugState (stateTrajectory F B u G x₀ w k ω)
          (stateTrajectory F B u G x₀ w (k + 1) ω) + v m ω) ⁻¹' s |
        MeasurableSpace.comap (fun ω ↦ scAugState (stateTrajectory F B u G x₀ w k ω)
          (stateTrajectory F B u G x₀ w (k + 1) ω)) inferInstance⟧ := by
  have hy_m : Measurable (fun ω ↦ scAugMeasMat Hprev Hcur *ᵥ
      scAugState (stateTrajectory F B u G x₀ w k ω)
        (stateTrajectory F B u G x₀ w (k + 1) ω) + v m ω) :=
    ((measurable_mulVec (scAugMeasMat Hprev Hcur)).comp hZ_m).add (hv m)
  have hY_m : Measurable (fun ω (j : Fin (k + 2)) ↦ stateTrajectory F B u G x₀ w j.1 ω) :=
    measurable_pi_iff.mpr fun j ↦ measurable_stateTrajectory F B u G hx₀ hw j.1
  have hle : MeasurableSpace.comap (fun ω ↦ scAugState (stateTrajectory F B u G x₀ w k ω)
        (stateTrajectory F B u G x₀ w (k + 1) ω)) inferInstance ≤
      MeasurableSpace.comap (fun ω (j : Fin (k + 2)) ↦ stateTrajectory F B u G x₀ w j.1 ω)
        inferInstance := by
    rintro _ ⟨t, ht, rfl⟩
    let g : (Fin (k + 2) → nx → ℝ) → (nx ⊕ nx → ℝ) := fun h ↦
      scAugState (h ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩)
        (h ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)
    exact ⟨g ⁻¹' t, measurable_scAugState_pair nx k ht, rfl⟩
  exact condExp_indicator_eq_of_condIndepFun_le hZ_m.comap_le hy_m hY_m hle
    (scAugMeas_hmm F B u G Hprev Hcur hG hx₀ hw hv k m hZ_m) hs

end MarkovAndHMMTheorems

end MarkovAndHMM

/-! ### 3. Stochastic Cloning Identities, Positivity, and Submatrix Extraction (Section 5) -/

section StochasticCloningDerivations

section PredictionAndPositivity

variable {nx nu nw nz : Type*} [Fintype nx] [Fintype nu] [Fintype nw]

/-- Augmented state prediction identity (Eqs. (14)–(15)). -/
theorem scAugPredState_eq [DecidableEq nx] (Φ : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (u : nu → ℝ) (xPrevDummy xhatPrev : nx → ℝ) :
    scAugTransition Φ *ᵥ scAugState xPrevDummy xhatPrev + scAugInputMat B *ᵥ u =
      scAugPredState xhatPrev (predState Φ B u xhatPrev) := by
  rw [scAugTransition_def, scAugState_def, scAugInputMat_def, scAugPredState_def,
    Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec]
  ext i
  rcases i with i | i
  · simp
  · simp [predState_def]

/-- Augmented covariance prediction block matrix identity (Eqs. (16)–(17)). -/
theorem scAugPredCov_eq [DecidableEq nx] (Φ : Matrix nx nx ℝ)
    (P11 P12 P21 Pprev S : Matrix nx nx ℝ) :
    scAugTransition Φ * Matrix.fromBlocks P11 P12 P21 Pprev * (scAugTransition Φ)ᵀ +
        scAugProcNoiseCov S =
      scAugPredCov Φ Pprev (predCov Φ S Pprev) := by
  rw [scAugTransition_def, scAugProcNoiseCov_def, scAugPredCov_def, predCov_def]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add]
  simp [Matrix.transpose_zero, Matrix.transpose_one]

/-- Rank-lifting factorization `scAugPredCov Φ Pprev (predCov Φ S Pprev) =
[I; Φ] Pprev [I; Φ]ᵀ + scAugProcNoiseCov S`. -/
theorem scAugPredCov_eq_fromRows_add [DecidableEq nx] (Φ Pprev S : Matrix nx nx ℝ) :
    scAugPredCov Φ Pprev (predCov Φ S Pprev) =
      Matrix.fromRows (1 : Matrix nx nx ℝ) Φ * Pprev * (Matrix.fromRows (1 : Matrix nx nx ℝ) Φ)ᵀ +
        scAugProcNoiseCov S := by
  rw [Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.fromRows_mul,
    Matrix.fromRows_mul_fromCols, scAugProcNoiseCov_def, Matrix.fromBlocks_add,
    scAugPredCov_def, predCov_def]
  simp [add_zero]

/-- Probabilistic covariance derivation for the stochastic-cloning augmented predicted error
vector (Eq. (16)). -/
theorem vecCov_scAugPredError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Φ : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (u : nu → ℝ)
    (G : Matrix nx nw ℝ) {xPrev xhatPrev : Ω → nx → ℝ} {w : Ω → nw → ℝ}
    {Pprev : Matrix nx nx ℝ} {Q : Matrix nw nw ℝ}
    (hδ : ∀ i, MemLp (fun ω ↦ xPrev ω i - xhatPrev ω i) 2 P)
    (hw : ∀ i, MemLp (fun ω ↦ w ω i) 2 P)
    (hcovδ : vecCov P (fun ω ↦ xPrev ω - xhatPrev ω) = Pprev) (hcovW : vecCov P w = Q)
    (huncorr : IsVecUncorrelated P (fun ω ↦ xPrev ω - xhatPrev ω) w) :
    vecCov P (fun ω ↦ scAugState (xPrev ω - xhatPrev ω)
        ((Φ *ᵥ xPrev ω + B *ᵥ u + G *ᵥ w ω) - predState Φ B u (xhatPrev ω))) =
      scAugPredCov Φ Pprev (predCov Φ (procNoiseCov G Q) Pprev) := by
  classical
  let L : Matrix (nx ⊕ nx) nx ℝ := Matrix.fromRows (1 : Matrix nx nx ℝ) Φ
  let Rmat : Matrix (nx ⊕ nx) nw ℝ := Matrix.fromRows (0 : Matrix nx nw ℝ) G
  have herr : (fun ω ↦ scAugState (xPrev ω - xhatPrev ω)
        ((Φ *ᵥ xPrev ω + B *ᵥ u + G *ᵥ w ω) - predState Φ B u (xhatPrev ω))) =
      fun ω ↦ L *ᵥ (xPrev ω - xhatPrev ω) + Rmat *ᵥ w ω := by
    funext ω; ext i; rcases i with i | i
    · simp [L, Rmat, Matrix.fromRows_mulVec]
    · simp [L, Rmat, predState_def, Matrix.fromRows_mulVec, Matrix.mulVec_sub]
      ring
  have hLm : ∀ i, MemLp (fun ω ↦ (L *ᵥ (xPrev ω - xhatPrev ω)) i) 2 P := memLp_mulVec L hδ
  have hRm : ∀ i, MemLp (fun ω ↦ (Rmat *ᵥ w ω) i) 2 P := memLp_mulVec Rmat hw
  have hUnc : IsVecUncorrelated P (fun ω ↦ L *ᵥ (xPrev ω - xhatPrev ω)) (fun ω ↦ Rmat *ᵥ w ω) :=
    isVecUncorrelated_mulVec_right hLm hw (isVecUncorrelated_mulVec_left hδ hw huncorr L) Rmat
  have hRcov : Rmat * Q * Rmatᵀ = scAugProcNoiseCov (procNoiseCov G Q) := by
    rw [Matrix.transpose_fromRows, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols,
      scAugProcNoiseCov_def, procNoiseCov_def]
    simp [Matrix.transpose_zero]
  rw [herr, vecCov_add_of_isVecUncorrelated hLm hRm hUnc,
    vecCov_mulVec L (X := fun ω ↦ xPrev ω - xhatPrev ω) hδ, vecCov_mulVec Rmat hw,
    hcovδ, hcovW, hRcov, ← scAugPredCov_eq_fromRows_add]

/-- Symmetry of `scAugPredCov Φ Pprev Ppred` whenever `Pprev` and `Ppred` are symmetric. -/
theorem isSymm_scAugPredCov (Φ : Matrix nx nx ℝ) {Pprev Ppred : Matrix nx nx ℝ}
    (hPprev : Pprev.IsSymm) (hPpred : Ppred.IsSymm) : (scAugPredCov Φ Pprev Ppred).IsSymm := by
  rw [scAugPredCov_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, hPprev.eq, hPpred.eq,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPprev.eq]

/-- Positive semidefiniteness of `scAugPredCov Φ Pprev (predCov Φ S Pprev)` when $P^+ \succeq 0$
and $S \succeq 0$. -/
theorem posSemidef_scAugPredCov (Φ : Matrix nx nx ℝ)
    {Pprev S : Matrix nx nx ℝ} (hPprev : Pprev.PosSemidef) (hS : S.PosSemidef) :
    (scAugPredCov Φ Pprev (predCov Φ S Pprev)).PosSemidef := by
  classical
  rw [scAugPredCov_eq_fromRows_add]
  have hNoise : scAugProcNoiseCov S =
      Matrix.fromRows (0 : Matrix nx nx ℝ) 1 * S * (Matrix.fromRows (0 : Matrix nx nx ℝ) 1)ᵀ := by
    rw [Matrix.transpose_fromRows, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols,
      scAugProcNoiseCov_def]
    simp [Matrix.transpose_zero, Matrix.transpose_one]
  rw [hNoise]
  exact (hPprev.mul_mul_conjTranspose_same (Matrix.fromRows 1 Φ)).add
    (hS.mul_mul_conjTranspose_same (Matrix.fromRows 0 1))

/-- Positive definiteness of the stochastic-cloning innovation covariance `scInnovCov` when
$P^+ \succeq 0$, $S \succeq 0$, and $R \succ 0$. -/
theorem posDef_scInnovCov [Finite nz] (Hprev Hcur : Matrix nz nx ℝ)
    {R : Matrix nz nz ℝ} (Φ : Matrix nx nx ℝ) {Pprev S : Matrix nx nx ℝ}
    (hPprev : Pprev.PosSemidef) (hS : S.PosSemidef) (hR : R.PosDef) :
    (scInnovCov Hprev Hcur R Φ Pprev (predCov Φ S Pprev)).PosDef := by
  rw [scInnovCov_def]
  exact posDef_kalmanInnovCov (scAugMeasMat Hprev Hcur)
    (posSemidef_scAugPredCov Φ hPprev hS) hR

/-- Invertibility (`IsUnit`) of `scInnovCov` when $P^+ \succeq 0$, $S \succeq 0$, and
$R \succ 0$. -/
theorem isUnit_scInnovCov [Fintype nz] [DecidableEq nz]
    (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} (Φ : Matrix nx nx ℝ)
    {Pprev S : Matrix nx nx ℝ} (hPprev : Pprev.PosSemidef) (hS : S.PosSemidef) (hR : R.PosDef) :
    IsUnit (scInnovCov Hprev Hcur R Φ Pprev (predCov Φ S Pprev)) :=
  (posDef_scInnovCov Hprev Hcur Φ hPprev hS hR).isUnit

end PredictionAndPositivity

section SubmatrixExtraction

variable {nx nz : Type*} [Fintype nx] [DecidableEq nx]

/-- Extracting the lower state block via `scExtractProj nx *ᵥ z` coincides with `z ∘ Sum.inr`. -/
theorem scExtractProj_mulVec (z : nx ⊕ nx → ℝ) : scExtractProj nx *ᵥ z = z ∘ Sum.inr := by
  rw [scExtractProj_def, Matrix.fromCols_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]

private lemma scExtractProj_mul_eq_toRows₂ {n : Type*} (A : Matrix (nx ⊕ nx) n ℝ) :
    scExtractProj nx * A = A.toRows₂ := by
  rw [scExtractProj_def]
  conv_lhs => rw [← Matrix.fromRows_toRows A]
  rw [Matrix.fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]

private lemma scExtractProj_conj_eq_toBlocks₂₂ (A : Matrix (nx ⊕ nx) (nx ⊕ nx) ℝ) :
    scExtractProj nx * A * (scExtractProj nx)ᵀ = A.toBlocks₂₂ := by
  rw [scExtractProj_mul_eq_toRows₂, scExtractProj_def, Matrix.transpose_fromCols,
    Matrix.transpose_zero, Matrix.transpose_one]
  conv_lhs =>
    rw [← Matrix.fromCols_toCols A.toRows₂, Matrix.fromCols_mul_fromRows, Matrix.mul_zero,
      Matrix.mul_one, zero_add]
  rfl

variable [Fintype nz] [DecidableEq nz]

/-- Reduced stochastic-cloning state update equals the current-state (`Sum.inr`) block of the
full augmented update (Eqs. (21), (24)). -/
theorem scStateUpdate_eq_comp_inr (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (Φ Pprev Ppred : Matrix nx nx ℝ) (y : nz → ℝ) (xhatPrev xhatPred : nx → ℝ) :
    (scAugPredState xhatPrev xhatPred +
        scAugGain Hprev Hcur R Φ Pprev Ppred *ᵥ scInnov Hprev Hcur y xhatPrev xhatPred) ∘
        Sum.inr =
      scStateUpdate Hprev Hcur R Φ Pprev Ppred y xhatPrev xhatPred := by
  have hComp : scAugPredState xhatPrev xhatPred ∘ Sum.inr = xhatPred :=
    funext fun i ↦ scAugPredState_inr xhatPrev xhatPred i
  rw [← scExtractProj_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, scStateUpdate_def,
    ← scSubGain_def, scExtractProj_mulVec, hComp]

/-- Unconditional submatrix identity equating `scSubCovUpdate` to the lower-right `toBlocks₂₂`
subblock of the full augmented Joseph update (Eqs. (22), (25)). -/
theorem scSubCovUpdate_eq_joseph_toBlocks₂₂ (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (Φ Pprev Ppred : Matrix nx nx ℝ) :
    scSubCovUpdate Hprev Hcur R Φ Pprev Ppred =
      (((1 : Matrix (nx ⊕ nx) (nx ⊕ nx) ℝ) -
            scAugGain Hprev Hcur R Φ Pprev Ppred * scAugMeasMat Hprev Hcur) *
          scAugPredCov Φ Pprev Ppred *
          ((1 : Matrix (nx ⊕ nx) (nx ⊕ nx) ℝ) -
            scAugGain Hprev Hcur R Φ Pprev Ppred * scAugMeasMat Hprev Hcur)ᵀ +
        scAugGain Hprev Hcur R Φ Pprev Ppred * R *
          (scAugGain Hprev Hcur R Φ Pprev Ppred)ᵀ).toBlocks₂₂ := by
  rw [← scExtractProj_conj_eq_toBlocks₂₂, scSubCovUpdate_def]
  set U := scExtractProj nx
  set Haug := scAugMeasMat Hprev Hcur
  set Kaug := scAugGain Hprev Hcur R Φ Pprev Ppred
  have hUK : U * Kaug = scSubGain Hprev Hcur R Φ Pprev Ppred := (scSubGain_def ..).symm
  have hKUT : Kaugᵀ * Uᵀ = (scSubGain Hprev Hcur R Φ Pprev Ppred)ᵀ := by
    rw [← Matrix.transpose_mul, hUK]
  have hU1 : U * (1 - Kaug * Haug) = U - scSubGain Hprev Hcur R Φ Pprev Ppred * Haug := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hUK]
  have h1UT : (1 - Kaug * Haug)ᵀ * Uᵀ = (U - scSubGain Hprev Hcur R Φ Pprev Ppred * Haug)ᵀ := by
    rw [← Matrix.transpose_mul, hU1]
  rw [Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_assoc]
  rw [h1UT, hKUT]
  simp only [← Matrix.mul_assoc, hU1, hUK]

/-- Under `(scAugPredCov Φ Pprev Ppred).PosSemidef` and `R.PosDef`, `scSubCovUpdate` equals
`(kalmanMeasUpdateCov (scAugMeasMat Hprev Hcur) R (scAugPredCov Φ Pprev Ppred)).toBlocks₂₂`. -/
theorem scSubCovUpdate_eq_toBlocks₂₂_of_posSemidef (Hprev Hcur : Matrix nz nx ℝ)
    {R : Matrix nz nz ℝ} (Φ Pprev Ppred : Matrix nx nx ℝ)
    (hPaug : (scAugPredCov Φ Pprev Ppred).PosSemidef) (hR : R.PosDef) :
    scSubCovUpdate Hprev Hcur R Φ Pprev Ppred =
      (kalmanMeasUpdateCov (scAugMeasMat Hprev Hcur) R
        (scAugPredCov Φ Pprev Ppred)).toBlocks₂₂ := by
  rw [scSubCovUpdate_eq_joseph_toBlocks₂₂]
  have hJ := kalmanMeasUpdateCov_eq_joseph (scAugMeasMat Hprev Hcur) hPaug hR
  simp only [← scAugGain_def] at hJ
  rw [← hJ]

/-- When $P^+ \succeq 0$, $S \succeq 0$, and $R \succ 0$, `scSubCovUpdate` equals the lower-right
subblock of `kalmanMeasUpdateCov` applied to `scAugPredCov Φ Pprev (predCov Φ S Pprev)`
(Eqs. (22), (25)). -/
theorem scSubCovUpdate_eq_toBlocks₂₂ (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (Φ : Matrix nx nx ℝ) {Pprev S : Matrix nx nx ℝ}
    (hPprev : Pprev.PosSemidef) (hS : S.PosSemidef) (hR : R.PosDef) :
    scSubCovUpdate Hprev Hcur R Φ Pprev (predCov Φ S Pprev) =
      (kalmanMeasUpdateCov (scAugMeasMat Hprev Hcur) R
        (scAugPredCov Φ Pprev (predCov Φ S Pprev))).toBlocks₂₂ :=
  scSubCovUpdate_eq_toBlocks₂₂_of_posSemidef Hprev Hcur Φ Pprev (predCov Φ S Pprev)
    (posSemidef_scAugPredCov Φ hPprev hS) hR

/-- Positive semidefiniteness of `scSubCovUpdate` from positive semidefiniteness of `scAugPredCov`
and `R`. -/
theorem posSemidef_scSubCovUpdate_of_aug (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (Φ Pprev Ppred : Matrix nx nx ℝ)
    (hPaug : (scAugPredCov Φ Pprev Ppred).PosSemidef) (hR : R.PosSemidef) :
    (scSubCovUpdate Hprev Hcur R Φ Pprev Ppred).PosSemidef := by
  rw [scSubCovUpdate_def]
  exact (hPaug.mul_mul_conjTranspose_same
      (scExtractProj nx - scSubGain Hprev Hcur R Φ Pprev Ppred * scAugMeasMat Hprev Hcur)).add
    (hR.mul_mul_conjTranspose_same (scSubGain Hprev Hcur R Φ Pprev Ppred))

/-- Positive semidefiniteness of `scSubCovUpdate` when $P^+ \succeq 0$, $S \succeq 0$, and
$R \succeq 0$. -/
theorem posSemidef_scSubCovUpdate (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (Φ : Matrix nx nx ℝ) {Pprev S : Matrix nx nx ℝ}
    (hPprev : Pprev.PosSemidef) (hS : S.PosSemidef) (hR : R.PosSemidef) :
    (scSubCovUpdate Hprev Hcur R Φ Pprev (predCov Φ S Pprev)).PosSemidef :=
  posSemidef_scSubCovUpdate_of_aug Hprev Hcur Φ Pprev (predCov Φ S Pprev)
    (posSemidef_scAugPredCov Φ hPprev hS) hR

end SubmatrixExtraction

end StochasticCloningDerivations

end Papers.arxiv_2508_21260

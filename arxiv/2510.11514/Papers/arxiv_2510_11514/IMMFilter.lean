module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinchao Yang, Yahao Ding, Zhaohui Yang,
   Chongwen Huang, Zhaoyang Zhang, Dusit Niyato, Mohammad Shikh-Bahaei, "Toward Efficient and
   Privacy-Aware eHealth Systems: An Integrated Sensing, Computing, and Semantic Communication
   Approach", arXiv:2510.11514 (v2), https://arxiv.org/abs/2510.11514. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Patient Motion Kinematics and IMM Filtering (`arXiv:2510.11514v2`, Section III)

This module formalizes Section III of Yang et al., *"Toward Efficient and Privacy-Aware eHealth
Systems: An Integrated Sensing, Computing, and Semantic Communication Approach"*
(`arXiv:2510.11514v2`):

- State evolution models (`main.tex:372-417`): left/right, up/down, and stationary patient
  kinematic state transitions for `[θ, d, v, β]`, the trigonometric `π / 2` rotation equivalence
  between horizontal and vertical transition updates, and positive semidefiniteness / definiteness
  of the state and measurement noise covariance matrices `Q₁`, `Q₂`.
- Interacting Multiple Model (IMM) filter (`main.tex:429-503`): model interaction mixing weights
  `p_{t-1}^{(i|j)}`, mixed state and covariance, elementary EKF prediction/update steps delegated to
  `PaperLib.Probability.Filtering.KalmanRecursion`, Gaussian innovation likelihood `Λ_t^{(i)}`,
  model probability update `p_t^{(i)}`, and combined state/MSE covariance `M̂_t`.

## Main declarations

- `Papers.arxiv_2510_11514.MotionMode`,
  `Papers.arxiv_2510_11514.stateTransitionLeftRight`,
  `Papers.arxiv_2510_11514.stateTransitionUpDown`,
  `Papers.arxiv_2510_11514.stateTransitionStationary`,
  `Papers.arxiv_2510_11514.stateTransitionUpDown_eq_cos_neg_sin`.
- `Papers.arxiv_2510_11514.stateProcessCov`, `Papers.arxiv_2510_11514.measNoiseCov`.
- `Papers.arxiv_2510_11514.immMixingWeight`, `Papers.arxiv_2510_11514.immMixedState`,
  `Papers.arxiv_2510_11514.immMixedCov`, `Papers.arxiv_2510_11514.immLikelihood`,
  `Papers.arxiv_2510_11514.immModelProbUpdate`,
  `Papers.arxiv_2510_11514.immCombinedState`, `Papers.arxiv_2510_11514.immCombinedCov`.
- `Papers.arxiv_2510_11514.sum_immMixingWeight_eq_one`,
  `Papers.arxiv_2510_11514.posSemidef_immMixedCov`,
  `Papers.arxiv_2510_11514.posSemidef_ekfPredCov`,
  `Papers.arxiv_2510_11514.posDef_ekfInnovCov`,
  `Papers.arxiv_2510_11514.posSemidef_ekfUpdateCov`,
  `Papers.arxiv_2510_11514.immLikelihood_pos`,
  `Papers.arxiv_2510_11514.sum_immModelProbUpdate_eq_one`,
  `Papers.arxiv_2510_11514.posSemidef_immCombinedCov`.

## Source correspondence

- `main.tex`, Section III (`L364-L504`).
-/

public section

open Matrix ProbabilityTheory

namespace Papers.arxiv_2510_11514

section StateEvolution

/-- The five patient motion modes considered in Section III.A (`main.tex:369`): left, right, up,
down, and stationary. -/
inductive MotionMode
  | left
  | right
  | up
  | down
  | stationary
  deriving DecidableEq, Repr

/-- Deterministic state transition for horizontal (`left`/`right`) patient motion on state vector
`q = ![θ, d, v, β]` (`main.tex:375-379`), parameterized by `dirSign` (`+1` left, `-1` right) and
slot duration `ΔT`. -/
noncomputable def stateTransitionLeftRight (dirSign ΔT : ℝ) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![q 0 + dirSign * (q 1)⁻¹ * q 2 * ΔT * Real.sin (q 0),
    q 1 - dirSign * q 2 * ΔT * Real.cos (q 0),
    q 2,
    q 3 * (1 + (q 1)⁻¹ * q 2 * ΔT * Real.cos (q 0))]

/-- Definitional unfolding of `stateTransitionLeftRight`. -/
lemma stateTransitionLeftRight_def (dirSign ΔT : ℝ) (q : Fin 4 → ℝ) :
    stateTransitionLeftRight dirSign ΔT q =
      ![q 0 + dirSign * (q 1)⁻¹ * q 2 * ΔT * Real.sin (q 0),
        q 1 - dirSign * q 2 * ΔT * Real.cos (q 0),
        q 2,
        q 3 * (1 + (q 1)⁻¹ * q 2 * ΔT * Real.cos (q 0))] := by rfl

/-- Deterministic state transition for vertical (`up`/`down`) patient motion on state vector
`q = ![θ, d, v, β]` (`main.tex:386-390`), parameterized by `dirSign` (`+1` up, `-1` down) and
slot duration `ΔT`. -/
noncomputable def stateTransitionUpDown (dirSign ΔT : ℝ) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![q 0 + dirSign * (q 1)⁻¹ * q 2 * ΔT * Real.sin (Real.pi / 2 + q 0),
    q 1 - dirSign * q 2 * ΔT * Real.cos (Real.pi / 2 + q 0),
    q 2,
    q 3 * (1 + (q 1)⁻¹ * q 2 * ΔT * Real.cos (Real.pi / 2 + q 0))]

/-- Definitional unfolding of `stateTransitionUpDown`. -/
lemma stateTransitionUpDown_def (dirSign ΔT : ℝ) (q : Fin 4 → ℝ) :
    stateTransitionUpDown dirSign ΔT q =
      ![q 0 + dirSign * (q 1)⁻¹ * q 2 * ΔT * Real.sin (Real.pi / 2 + q 0),
        q 1 - dirSign * q 2 * ΔT * Real.cos (Real.pi / 2 + q 0),
        q 2,
        q 3 * (1 + (q 1)⁻¹ * q 2 * ΔT * Real.cos (Real.pi / 2 + q 0))] := by rfl

/-- Stationary deterministic state transition (`main.tex:396-397`). -/
def stateTransitionStationary (q : Fin 4 → ℝ) : Fin 4 → ℝ := q

/-- Definitional unfolding of `stateTransitionStationary`. -/
lemma stateTransitionStationary_def (q : Fin 4 → ℝ) : stateTransitionStationary q = q := by rfl

/-- Exact trigonometric relation expressing vertical (`up`/`down`) increments in terms of `cos θ`
and `-sin θ` (`main.tex:386-390` vs `main.tex:375-379`). -/
theorem stateTransitionUpDown_eq_cos_neg_sin (dirSign ΔT : ℝ) (q : Fin 4 → ℝ) :
    stateTransitionUpDown dirSign ΔT q =
      ![q 0 + dirSign * (q 1)⁻¹ * q 2 * ΔT * Real.cos (q 0),
        q 1 + dirSign * q 2 * ΔT * Real.sin (q 0),
        q 2,
        q 3 * (1 - (q 1)⁻¹ * q 2 * ΔT * Real.sin (q 0))] := by
  rw [stateTransitionUpDown_def]
  have hs : Real.sin (Real.pi / 2 + q 0) = Real.cos (q 0) := by
    rw [add_comm, Real.sin_add_pi_div_two]
  have hc : Real.cos (Real.pi / 2 + q 0) = -Real.sin (q 0) := by
    rw [add_comm, Real.cos_add_pi_div_two]
  rw [hs, hc]
  ext i
  fin_cases i <;> dsimp <;> ring

/-- State process noise covariance matrix `Q₁ = diag(σ_θ², σ_d², σ_v², σ_β²)`
(`\eqref{eq56}`, `main.tex:415`). -/
def stateProcessCov (σθSq σdSq σvSq σβSq : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![σθSq, σdSq, σvSq, σβSq]

/-- Definitional unfolding of `stateProcessCov`. -/
lemma stateProcessCov_def (σθSq σdSq σvSq σβSq : ℝ) :
    stateProcessCov σθSq σdSq σvSq σβSq = Matrix.diagonal ![σθSq, σdSq, σvSq, σβSq] := by rfl

/-- Entry `(i, j)` of `stateProcessCov`. -/
@[simp]
lemma stateProcessCov_apply (σθSq σdSq σvSq σβSq : ℝ) (i j : Fin 4) :
    stateProcessCov σθSq σdSq σvSq σβSq i j =
      Matrix.diagonal ![σθSq, σdSq, σvSq, σβSq] i j := by rfl

/-- Positive semidefiniteness of `Q₁` when all variance parameters are nonnegative. -/
theorem posSemidef_stateProcessCov {σθSq σdSq σvSq σβSq : ℝ}
    (hθ : 0 ≤ σθSq) (hd : 0 ≤ σdSq) (hv : 0 ≤ σvSq) (hβ : 0 ≤ σβSq) :
    (stateProcessCov σθSq σdSq σvSq σβSq).PosSemidef := by
  rw [stateProcessCov_def, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> simp [hθ, hd, hv, hβ]

/-- Measurement noise covariance matrix `Q₂ = diag(σ₁² 1, σ₂², σ₃²)`
(`\eqref{eq56}`, `main.tex:415`). -/
def measNoiseCov (nAngle : ℕ) (σ₁Sq σ₂Sq σ₃Sq : ℝ) :
    Matrix (Fin (nAngle + 2)) (Fin (nAngle + 2)) ℝ :=
  Matrix.diagonal fun i : Fin (nAngle + 2) ↦
    if i.1 < nAngle then σ₁Sq else if i.1 = nAngle then σ₂Sq else σ₃Sq

/-- Definitional unfolding of `measNoiseCov`. -/
lemma measNoiseCov_def (nAngle : ℕ) (σ₁Sq σ₂Sq σ₃Sq : ℝ) :
    measNoiseCov nAngle σ₁Sq σ₂Sq σ₃Sq = Matrix.diagonal fun i : Fin (nAngle + 2) ↦
      if i.1 < nAngle then σ₁Sq else if i.1 = nAngle then σ₂Sq else σ₃Sq := by rfl

/-- Positive definiteness of `Q₂` when all measurement noise variances are strictly positive. -/
theorem posDef_measNoiseCov (nAngle : ℕ) {σ₁Sq σ₂Sq σ₃Sq : ℝ}
    (h₁ : 0 < σ₁Sq) (h₂ : 0 < σ₂Sq) (h₃ : 0 < σ₃Sq) :
    (measNoiseCov nAngle σ₁Sq σ₂Sq σ₃Sq).PosDef := by
  rw [measNoiseCov_def, Matrix.posDef_diagonal_iff]
  intro i
  split_ifs <;> assumption

end StateEvolution

section IMMFiltering

variable {M nx nz : ℕ}

/-- Normalization factor `c_i = ∑ j, π_{j,i} p_{t-1}^{(j)}` for mode `i` (`main.tex:432`). -/
def immNormConst (πMat : Matrix (Fin M) (Fin M) ℝ) (pPrev : Fin M → ℝ) (i : Fin M) : ℝ :=
  ∑ j : Fin M, πMat j i * pPrev j

/-- Definitional unfolding of `immNormConst`. -/
lemma immNormConst_def (πMat : Matrix (Fin M) (Fin M) ℝ) (pPrev : Fin M → ℝ) (i : Fin M) :
    immNormConst πMat pPrev i = ∑ j : Fin M, πMat j i * pPrev j := by rfl

/-- IMM model interaction mixing weight `p_{t-1}^{(i|j)} = (π_{j,i} p_{t-1}^{(j)}) / c_i`
(`main.tex:432`). -/
noncomputable def immMixingWeight (πMat : Matrix (Fin M) (Fin M) ℝ) (pPrev : Fin M → ℝ)
    (i j : Fin M) : ℝ :=
  (πMat j i * pPrev j) / immNormConst πMat pPrev i

/-- Definitional unfolding of `immMixingWeight`. -/
lemma immMixingWeight_def (πMat : Matrix (Fin M) (Fin M) ℝ) (pPrev : Fin M → ℝ)
    (i j : Fin M) :
    immMixingWeight πMat pPrev i j =
      (πMat j i * pPrev j) / immNormConst πMat pPrev i := by rfl

/-- Nonnegativity of IMM mixing weights when transition probabilities and prior mode probabilities
are nonnegative. -/
theorem immMixingWeight_nonneg {πMat : Matrix (Fin M) (Fin M) ℝ} {pPrev : Fin M → ℝ}
    (hπ : ∀ j i, 0 ≤ πMat j i) (hp : ∀ j, 0 ≤ pPrev j) (i j : Fin M) :
    0 ≤ immMixingWeight πMat pPrev i j := by
  rw [immMixingWeight_def]
  exact div_nonneg (mul_nonneg (hπ j i) (hp j))
    (Finset.sum_nonneg fun j' _ ↦ mul_nonneg (hπ j' i) (hp j'))

/-- Mixing weights for a fixed target mode `i` sum to `1` whenever the normalization constant is
nonzero (`main.tex:432`). -/
theorem sum_immMixingWeight_eq_one {πMat : Matrix (Fin M) (Fin M) ℝ} {pPrev : Fin M → ℝ}
    {i : Fin M} (hc : immNormConst πMat pPrev i ≠ 0) :
    ∑ j : Fin M, immMixingWeight πMat pPrev i j = 1 := by
  simp only [immMixingWeight_def, ← Finset.sum_div, ← immNormConst_def]
  exact div_self hc

/-- Mixed initial state estimate `q̄_{t-1}^{(i)} = ∑ j, p_{t-1}^{(i|j)} q̂_{t-1}^{(j)}`
(`main.tex:444`). -/
def immMixedState (w : Fin M → Fin M → ℝ) (qHat : Fin M → (Fin nx → ℝ)) (i : Fin M) :
    Fin nx → ℝ :=
  ∑ j : Fin M, w i j • qHat j

/-- Definitional unfolding of `immMixedState`. -/
lemma immMixedState_def (w : Fin M → Fin M → ℝ) (qHat : Fin M → (Fin nx → ℝ)) (i : Fin M) :
    immMixedState w qHat i = ∑ j : Fin M, w i j • qHat j := by rfl

/-- Mixed initial covariance matrix `M̄_{t-1}^{(i)}` (`main.tex:439`). -/
def immMixedCov (w : Fin M → Fin M → ℝ) (qHat : Fin M → (Fin nx → ℝ))
    (MHat : Fin M → Matrix (Fin nx) (Fin nx) ℝ) (i : Fin M) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  let qBar := immMixedState w qHat i
  ∑ j : Fin M, w i j • (MHat j + Matrix.vecMulVec (qBar - qHat j) (qBar - qHat j))

/-- Definitional unfolding of `immMixedCov`. -/
lemma immMixedCov_def (w : Fin M → Fin M → ℝ) (qHat : Fin M → (Fin nx → ℝ))
    (MHat : Fin M → Matrix (Fin nx) (Fin nx) ℝ) (i : Fin M) :
    immMixedCov w qHat MHat i =
      ∑ j : Fin M, w i j • (MHat j +
        Matrix.vecMulVec (immMixedState w qHat i - qHat j)
          (immMixedState w qHat i - qHat j)) := by rfl

/-- IMM covariance mixing preserves positive semidefiniteness (`main.tex:439`). -/
theorem posSemidef_immMixedCov {w : Fin M → Fin M → ℝ} {qHat : Fin M → (Fin nx → ℝ)}
    {MHat : Fin M → Matrix (Fin nx) (Fin nx) ℝ} {i : Fin M}
    (hw : ∀ j, 0 ≤ w i j) (hM : ∀ j, (MHat j).PosSemidef) :
    (immMixedCov w qHat MHat i).PosSemidef := by
  rw [immMixedCov_def]
  refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
  have houter : (Matrix.vecMulVec (immMixedState w qHat i - qHat j)
      (immMixedState w qHat i - qHat j)).PosSemidef := by
    simpa only [star_trivial] using
      Matrix.posSemidef_vecMulVec_self_star (immMixedState w qHat i - qHat j)
  exact ((hM j).add houter).smul (hw j)

/-- Elementary EKF covariance prediction `M_{t|t-1}^{(i)} = G₁ M̄_{t-1}^{(i)} G₁ᵀ + Q₁`
(`\eqref{EKF3}`, `main.tex:465`), delegating to `ProbabilityTheory.kalmanTimeUpdateCov`. -/
def ekfPredCov (G₁ : Matrix (Fin nx) (Fin nx) ℝ)
    (MBar Q₁ : Matrix (Fin nx) (Fin nx) ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  kalmanTimeUpdateCov G₁ 1 Q₁ MBar

/-- Definitional unfolding of `ekfPredCov`. -/
lemma ekfPredCov_def (G₁ MBar Q₁ : Matrix (Fin nx) (Fin nx) ℝ) :
    ekfPredCov G₁ MBar Q₁ = kalmanTimeUpdateCov G₁ 1 Q₁ MBar := by rfl

/-- Elementary EKF innovation covariance `S_t^{(i)} = G₂ M_{t|t-1}^{(i)} G₂ᵀ + Q₂`
(`\eqref{EKF4}`, `main.tex:470`), delegating to `ProbabilityTheory.kalmanInnovCov`. -/
def ekfInnovCov (G₂ : Matrix (Fin nz) (Fin nx) ℝ)
    (Q₂ : Matrix (Fin nz) (Fin nz) ℝ) (MPred : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin nz) (Fin nz) ℝ :=
  kalmanInnovCov G₂ Q₂ MPred

/-- Definitional unfolding of `ekfInnovCov`. -/
lemma ekfInnovCov_def (G₂ : Matrix (Fin nz) (Fin nx) ℝ)
    (Q₂ : Matrix (Fin nz) (Fin nz) ℝ) (MPred : Matrix (Fin nx) (Fin nx) ℝ) :
    ekfInnovCov G₂ Q₂ MPred = kalmanInnovCov G₂ Q₂ MPred := by rfl

/-- Elementary EKF Kalman gain `K_t^{(i)} = M_{t|t-1}^{(i)} G₂ᵀ (S_t^{(i)})⁻¹`
(`main.tex:473`), delegating to `ProbabilityTheory.kalmanFilterGain`. -/
noncomputable def ekfKalmanGain (G₂ : Matrix (Fin nz) (Fin nx) ℝ)
    (Q₂ : Matrix (Fin nz) (Fin nz) ℝ) (MPred : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin nx) (Fin nz) ℝ :=
  kalmanFilterGain G₂ Q₂ MPred

/-- Definitional unfolding of `ekfKalmanGain`. -/
lemma ekfKalmanGain_def (G₂ : Matrix (Fin nz) (Fin nx) ℝ)
    (Q₂ : Matrix (Fin nz) (Fin nz) ℝ) (MPred : Matrix (Fin nx) (Fin nx) ℝ) :
    ekfKalmanGain G₂ Q₂ MPred = kalmanFilterGain G₂ Q₂ MPred := by rfl

/-- Elementary EKF state update `q̂_t^{(i)} = q̂_{t|t-1}^{(i)} + K_t^{(i)} r̄_t^{(i)}`
(`\eqref{EKF5}`, `main.tex:478`). -/
def ekfUpdateState (qPred : Fin nx → ℝ) (K : Matrix (Fin nx) (Fin nz) ℝ)
    (rBar : Fin nz → ℝ) : Fin nx → ℝ :=
  qPred + K *ᵥ rBar

/-- Definitional unfolding of `ekfUpdateState`. -/
lemma ekfUpdateState_def (qPred : Fin nx → ℝ) (K : Matrix (Fin nx) (Fin nz) ℝ)
    (rBar : Fin nz → ℝ) :
    ekfUpdateState qPred K rBar = qPred + K *ᵥ rBar := by rfl

/-- Elementary EKF covariance update `M̂_t^{(i)} = (I - K_t^{(i)} G₂) M_{t|t-1}^{(i)}`
(`\eqref{EKF6}`, `main.tex:483`), delegating to `ProbabilityTheory.kalmanMeasUpdateCov`. -/
noncomputable def ekfUpdateCov (G₂ : Matrix (Fin nz) (Fin nx) ℝ)
    (Q₂ : Matrix (Fin nz) (Fin nz) ℝ) (MPred : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  kalmanMeasUpdateCov G₂ Q₂ MPred

/-- Definitional unfolding of `ekfUpdateCov`. -/
lemma ekfUpdateCov_def (G₂ : Matrix (Fin nz) (Fin nx) ℝ)
    (Q₂ : Matrix (Fin nz) (Fin nz) ℝ) (MPred : Matrix (Fin nx) (Fin nx) ℝ) :
    ekfUpdateCov G₂ Q₂ MPred = kalmanMeasUpdateCov G₂ Q₂ MPred := by rfl

/-- EKF covariance prediction preserves positive semidefiniteness. -/
theorem posSemidef_ekfPredCov (G₁ : Matrix (Fin nx) (Fin nx) ℝ)
    {MBar Q₁ : Matrix (Fin nx) (Fin nx) ℝ} (hM : MBar.PosSemidef) (hQ : Q₁.PosSemidef) :
    (ekfPredCov G₁ MBar Q₁).PosSemidef := by
  rw [ekfPredCov_def]
  exact posSemidef_kalmanTimeUpdateCov G₁ 1 hM hQ

/-- EKF innovation covariance is positive definite when `M_{t|t-1} succeq 0` and `Q₂ ≻ 0`. -/
theorem posDef_ekfInnovCov (G₂ : Matrix (Fin nz) (Fin nx) ℝ)
    {Q₂ : Matrix (Fin nz) (Fin nz) ℝ} {MPred : Matrix (Fin nx) (Fin nx) ℝ}
    (hM : MPred.PosSemidef) (hQ : Q₂.PosDef) :
    (ekfInnovCov G₂ Q₂ MPred).PosDef := by
  rw [ekfInnovCov_def]
  exact posDef_kalmanInnovCov G₂ hM hQ

/-- EKF measurement covariance update preserves positive semidefiniteness via the Joseph
stabilized identity from `PaperLib.Probability.Filtering.KalmanRecursion`. -/
theorem posSemidef_ekfUpdateCov (G₂ : Matrix (Fin nz) (Fin nx) ℝ)
    {Q₂ : Matrix (Fin nz) (Fin nz) ℝ} {MPred : Matrix (Fin nx) (Fin nx) ℝ}
    (hM : MPred.PosSemidef) (hQ : Q₂.PosDef) :
    (ekfUpdateCov G₂ Q₂ MPred).PosSemidef := by
  rw [ekfUpdateCov_def]
  exact posSemidef_kalmanMeasUpdateCov G₂ hM hQ

/-- Gaussian innovation likelihood `Λ_t^{(i)}` (`main.tex:490`). -/
noncomputable def immLikelihood (rBar : Fin nz → ℝ) (S : Matrix (Fin nz) (Fin nz) ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * (rBar ⬝ᵥ S⁻¹ *ᵥ rBar)) / Real.sqrt (((2 * Real.pi) • S).det)

/-- Definitional unfolding of `immLikelihood`. -/
lemma immLikelihood_def (rBar : Fin nz → ℝ) (S : Matrix (Fin nz) (Fin nz) ℝ) :
    immLikelihood rBar S =
      Real.exp (-(1 / 2 : ℝ) * (rBar ⬝ᵥ S⁻¹ *ᵥ rBar)) /
        Real.sqrt (((2 * Real.pi) • S).det) := by rfl

/-- Positivity of `immLikelihood` whenever the innovation covariance `S` is positive definite. -/
theorem immLikelihood_pos (rBar : Fin nz → ℝ) {S : Matrix (Fin nz) (Fin nz) ℝ} (hS : S.PosDef) :
    0 < immLikelihood rBar S := by
  rw [immLikelihood_def]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdet : 0 < ((2 * Real.pi) • S).det := (hS.smul h2pi).det_pos
  exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hdet)

/-- IMM model probability update `p_t^{(i)}` (`main.tex:493`). -/
noncomputable def immModelProbUpdate (Λ : Fin M → ℝ) (πMat : Matrix (Fin M) (Fin M) ℝ)
    (pPrev : Fin M → ℝ) (i : Fin M) : ℝ :=
  (Λ i * immNormConst πMat pPrev i) / (∑ m : Fin M, Λ m * immNormConst πMat pPrev m)

/-- Definitional unfolding of `immModelProbUpdate`. -/
lemma immModelProbUpdate_def (Λ : Fin M → ℝ) (πMat : Matrix (Fin M) (Fin M) ℝ)
    (pPrev : Fin M → ℝ) (i : Fin M) :
    immModelProbUpdate Λ πMat pPrev i =
      (Λ i * immNormConst πMat pPrev i) /
        (∑ m : Fin M, Λ m * immNormConst πMat pPrev m) := by rfl

/-- Nonnegativity of updated IMM model probabilities. -/
theorem immModelProbUpdate_nonneg {Λ : Fin M → ℝ} {πMat : Matrix (Fin M) (Fin M) ℝ}
    {pPrev : Fin M → ℝ} (hΛ : ∀ m, 0 ≤ Λ m) (hπ : ∀ j m, 0 ≤ πMat j m) (hp : ∀ j, 0 ≤ pPrev j)
    (i : Fin M) :
    0 ≤ immModelProbUpdate Λ πMat pPrev i := by
  rw [immModelProbUpdate_def]
  have hterm : ∀ m, 0 ≤ Λ m * immNormConst πMat pPrev m := fun m ↦
    mul_nonneg (hΛ m) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hπ j m) (hp j))
  exact div_nonneg (hterm i) (Finset.sum_nonneg fun m _ ↦ hterm m)

/-- Updated IMM model probabilities sum to `1` whenever the total likelihood normalizer is
nonzero (`main.tex:493`). -/
theorem sum_immModelProbUpdate_eq_one {Λ : Fin M → ℝ} {πMat : Matrix (Fin M) (Fin M) ℝ}
    {pPrev : Fin M → ℝ} (hden : (∑ m : Fin M, Λ m * immNormConst πMat pPrev m) ≠ 0) :
    ∑ i : Fin M, immModelProbUpdate Λ πMat pPrev i = 1 := by
  simp only [immModelProbUpdate_def, ← Finset.sum_div]
  exact div_self hden

/-- IMM combined state estimate `q̂_t = ∑ i, p_t^{(i)} q̂_t^{(i)}` (`main.tex:498`). -/
def immCombinedState (p : Fin M → ℝ) (qHat : Fin M → (Fin nx → ℝ)) : Fin nx → ℝ :=
  ∑ i : Fin M, p i • qHat i

/-- Definitional unfolding of `immCombinedState`. -/
lemma immCombinedState_def (p : Fin M → ℝ) (qHat : Fin M → (Fin nx → ℝ)) :
    immCombinedState p qHat = ∑ i : Fin M, p i • qHat i := by rfl

/-- IMM combined MSE covariance matrix `M̂_t` (`main.tex:502`). -/
def immCombinedCov (p : Fin M → ℝ) (qHat : Fin M → (Fin nx → ℝ))
    (MHat : Fin M → Matrix (Fin nx) (Fin nx) ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  let qComb := immCombinedState p qHat
  ∑ i : Fin M, p i • (MHat i + Matrix.vecMulVec (qHat i - qComb) (qHat i - qComb))

/-- Definitional unfolding of `immCombinedCov`. -/
lemma immCombinedCov_def (p : Fin M → ℝ) (qHat : Fin M → (Fin nx → ℝ))
    (MHat : Fin M → Matrix (Fin nx) (Fin nx) ℝ) :
    immCombinedCov p qHat MHat =
      ∑ i : Fin M, p i • (MHat i +
        Matrix.vecMulVec (qHat i - immCombinedState p qHat)
          (qHat i - immCombinedState p qHat)) := by rfl

/-- Positive semidefiniteness of the IMM combined MSE covariance matrix `M̂_t`
(`main.tex:502`). -/
theorem posSemidef_immCombinedCov {p : Fin M → ℝ} {qHat : Fin M → (Fin nx → ℝ)}
    {MHat : Fin M → Matrix (Fin nx) (Fin nx) ℝ}
    (hp : ∀ i, 0 ≤ p i) (hM : ∀ i, (MHat i).PosSemidef) :
    (immCombinedCov p qHat MHat).PosSemidef := by
  rw [immCombinedCov_def]
  refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
  have houter : (Matrix.vecMulVec (qHat i - immCombinedState p qHat)
      (qHat i - immCombinedState p qHat)).PosSemidef := by
    simpa only [star_trivial] using
      Matrix.posSemidef_vecMulVec_self_star (qHat i - immCombinedState p qHat)
  exact ((hM i).add houter).smul (hp i)

end IMMFiltering

end Papers.arxiv_2510_11514

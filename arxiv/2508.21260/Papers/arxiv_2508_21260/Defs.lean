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

public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Core Operators and Sequential Recursions for Stochastic Cloning and DSKF

Shared single-step operators and multi-step sequential recursions for the traditional Kalman
filter, stochastic cloning (SC), forward-time delayed-state Kalman filter (DSKF), and
backward-time DSKF on canonical `Matrix` block carriers (`Matrix.fromBlocks`, `Matrix.fromCols`,
`Matrix.fromRows`) and `PaperLib.Probability.Filtering.KalmanRecursion` primitives,
formalizing `arXiv:2508.21260v2`.

## Main declarations

`procNoiseCov`, `predState`, `predCov`, `odomMeasMat`, `scAugState`, `scAugMeasMat`,
`scAugMeasMat_neg_one_one`, `scAugTransition`, `scAugInputMat`, `scAugProcNoiseCov`,
`scAugPredState`, `scAugPredCov`, `scExtractProj`, `scInnov`, `scInnovCov`, `scAugGain`,
`scSubGain`, `scSubGain_eq_toRows₂`, `scStateUpdate`, `scSubCovUpdate`, `fwdInnov`, `fwdLRaw`,
`fwdMRaw`, `fwdL`, `fwdM`, `fwdCovLoss`, `fwdGain`, `fwdStateUpdate`, `fwdCovUpdate`,
`fwdCovUpdateQuad`, `fwdCovUpdateQuad_eq_fwdCovUpdate`, `fwdCovUpdateGain`, `bwdJ`, `bwdH`, `bwdN`,
`bwdR`, `bwdInnov`, `bwdInnovCov`, `bwdCovLoss`, `bwdGain`, `bwdStateUpdate`, `bwdCovUpdate`,
`scSeqCov`, `scSeqState`, `fwdDskfSeqCov`, `fwdDskfSeqState`, `bwdDskfSeqCov`, `bwdDskfSeqState`.

## Source correspondence (`arXiv:2508.21260v2`)

- `sections/3_traditionalKF.tex`: `\label{sec:kf}`, `\label{eq:predStateEstimate}` (`predState`),
  `\label{eq:predCov_kf}` (`predCov`), `\label{eq:procnoisecov}` (`procNoiseCov`).
- `sections/4_delayedState.tex`: `\label{eq:vomeas}` (`odomMeasMat`).
- `sections/5_stochasticCloning.tex`: `\label{sec:sc}`, `\label{eq:augState}` (`scAugState`),
  `\label{eq:augMeasMdl}` (`scAugMeasMat`), `\label{eq:augStateDef}` (`scAugPredState`),
  `\label{eq:augPredictFullMat}` (`scAugTransition`, `scAugInputMat`), `\label{eq:augCovDef}`
  (`scAugPredCov`, `scAugProcNoiseCov`), `\label{eq:augMatInnovation}` (`scInnov`),
  `\label{eq:scInnovCov}` (`scInnovCov`), `\label{eq:sckalmangain}` (`scAugGain`),
  `\label{eq:scAugKalmanGain}` (`scSubGain`), `\label{eq:scStateUpdate}` (`scStateUpdate`),
  `\label{eq:scCovFinal}` (`scSubCovUpdate`, `scExtractProj`).
- `sections/6_dskf.tex`: `\label{eq:augTrueMeas}` (`scAugMeasMat`),
  `\label{eq:delayedStateInnovForward}` (`fwdInnov`), `\label{eq:delayedStateInnov}`
  (`bwdInnov`), `\label{eq:fwdDSKFStateUpdate}` (`fwdStateUpdate`),
  `\label{eq:fwdDSKFStateUpdateCov1}` (`fwdCovLoss`, `fwdLRaw`, `fwdMRaw`), `\label{eq:finalL}`
  (`fwdL`), `\label{eq:finalM}` (`fwdM`), `\label{eq:fwdDSKFkalmanGain}` (`fwdGain`),
  `\label{eq:DSKF_LMupdate1}` (`fwdCovUpdateQuad`), `\label{eq:DSKF_BHupdate}`
  (`fwdCovUpdateGain`), `\label{eq:fwdDSKFStateUpdateCov_final}` (`fwdCovUpdate`),
  `\label{eq:explStateUpdate}` (`bwdStateUpdate`), `\label{eq:corrHJDef}` (`bwdJ`, `bwdH`),
  `\label{eq:corrNRDef}` (`bwdN`, `bwdR`), `\label{eq:corrStateCovUpdate}` (`bwdCovLoss`,
  `bwdCovUpdate`), `\label{eq:corrKalmanGain}` (`bwdInnovCov`, `bwdGain`).
- `sections/7_equivalence.tex`: `\label{sec:equivalence}` (`scSeqCov`, `scSeqState`,
  `fwdDskfSeqCov`, `fwdDskfSeqState`, `bwdDskfSeqCov`, `bwdDskfSeqState`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_21260

open Matrix ProbabilityTheory

/-! ### 1. System and Prediction Operators -/

section SystemAndPrediction
variable {nx nu nw : Type*}

/-- Effective process noise covariance $S = G Q G^\top$. -/
def procNoiseCov [Fintype nw] (G : Matrix nx nw ℝ) (Q : Matrix nw nw ℝ) : Matrix nx nx ℝ :=
  G * Q * Gᵀ
lemma procNoiseCov_def [Fintype nw] (G : Matrix nx nw ℝ) (Q : Matrix nw nw ℝ) :
    procNoiseCov G Q = G * Q * Gᵀ := by rfl
@[simp, grind =] lemma procNoiseCov_apply [Fintype nw] (G : Matrix nx nw ℝ)
    (Q : Matrix nw nw ℝ) (i j : nx) : procNoiseCov G Q i j = (G * Q * Gᵀ) i j := by rfl

/-- Predicted state estimate $\hat{x}^- = \Phi \hat{x}^+ + B u$. -/
def predState [Fintype nx] [Fintype nu] (Φ : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (u : nu → ℝ)
    (xhatPrev : nx → ℝ) : nx → ℝ :=
  Φ *ᵥ xhatPrev + B *ᵥ u
lemma predState_def [Fintype nx] [Fintype nu] (Φ : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (u : nu → ℝ) (xhatPrev : nx → ℝ) :
    predState Φ B u xhatPrev = Φ *ᵥ xhatPrev + B *ᵥ u := by rfl
@[simp, grind =] lemma predState_apply [Fintype nx] [Fintype nu] (Φ : Matrix nx nx ℝ)
    (B : Matrix nx nu ℝ) (u : nu → ℝ) (xhatPrev : nx → ℝ) (i : nx) :
    predState Φ B u xhatPrev i = (Φ *ᵥ xhatPrev + B *ᵥ u) i := by rfl

/-- Predicted state error covariance $P^- = \Phi P^+ \Phi^\top + S$. -/
def predCov [Fintype nx] (Φ S Pprev : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  Φ * Pprev * Φᵀ + S
lemma predCov_def [Fintype nx] (Φ S Pprev : Matrix nx nx ℝ) :
    predCov Φ S Pprev = Φ * Pprev * Φᵀ + S := by rfl
@[simp, grind =] lemma predCov_apply [Fintype nx] (Φ S Pprev : Matrix nx nx ℝ) (i j : nx) :
    predCov Φ S Pprev i j = (Φ * Pprev * Φᵀ + S) i j := by rfl

/-- LiDAR odometry augmented measurement matrix $\begin{bmatrix} -I & I \end{bmatrix}$. -/
def odomMeasMat (nx : Type*) [DecidableEq nx] : Matrix nx (nx ⊕ nx) ℝ := Matrix.fromCols (-1) 1
lemma odomMeasMat_def (nx : Type*) [DecidableEq nx] :
    odomMeasMat nx = Matrix.fromCols (-1) 1 := by rfl
@[simp, grind =] lemma odomMeasMat_apply (nx : Type*) [DecidableEq nx] (i : nx) (j : nx ⊕ nx) :
    odomMeasMat nx i j = Matrix.fromCols (-1 : Matrix nx nx ℝ) 1 i j := by rfl

end SystemAndPrediction

/-! ### 2. Stochastic Cloning Operators -/

section StochasticCloning
variable {nx nu nz : Type*}

/-- Augmented state vector concatenating prior and current states. -/
def scAugState (xPrev xCur : nx → ℝ) : nx ⊕ nx → ℝ := Sum.elim xPrev xCur
lemma scAugState_def (xPrev xCur : nx → ℝ) : scAugState xPrev xCur = Sum.elim xPrev xCur := by rfl
@[simp, grind =] lemma scAugState_apply (xPrev xCur : nx → ℝ) (i : nx ⊕ nx) :
    scAugState xPrev xCur i = Sum.elim xPrev xCur i := by rfl
lemma scAugState_inl (xPrev xCur : nx → ℝ) (i : nx) :
    scAugState xPrev xCur (Sum.inl i) = xPrev i := by rfl
lemma scAugState_inr (xPrev xCur : nx → ℝ) (i : nx) :
    scAugState xPrev xCur (Sum.inr i) = xCur i := by rfl

/-- Augmented measurement matrix $\breve{H} = [H_{\mathrm{prev}} \ \ H_{\mathrm{cur}}]$. -/
def scAugMeasMat (Hprev Hcur : Matrix nz nx ℝ) : Matrix nz (nx ⊕ nx) ℝ :=
  Matrix.fromCols Hprev Hcur
lemma scAugMeasMat_def (Hprev Hcur : Matrix nz nx ℝ) :
    scAugMeasMat Hprev Hcur = Matrix.fromCols Hprev Hcur := by rfl
@[simp, grind =] lemma scAugMeasMat_apply (Hprev Hcur : Matrix nz nx ℝ) (i : nz)
    (j : nx ⊕ nx) : scAugMeasMat Hprev Hcur i j = Matrix.fromCols Hprev Hcur i j := by rfl

/-- Specializing `scAugMeasMat` to `(-1, 1)` yields `odomMeasMat`. -/
lemma scAugMeasMat_neg_one_one [DecidableEq nx] :
    scAugMeasMat (-1 : Matrix nx nx ℝ) 1 = odomMeasMat nx := by
  rw [scAugMeasMat_def, odomMeasMat_def]

/-- Augmented state transition matrix $\begin{bmatrix} 0 & I \\ 0 & \Phi \end{bmatrix}$. -/
def scAugTransition [DecidableEq nx] (Φ : Matrix nx nx ℝ) : Matrix (nx ⊕ nx) (nx ⊕ nx) ℝ :=
  Matrix.fromBlocks 0 1 0 Φ
lemma scAugTransition_def [DecidableEq nx] (Φ : Matrix nx nx ℝ) :
    scAugTransition Φ = Matrix.fromBlocks 0 1 0 Φ := by rfl
@[simp, grind =] lemma scAugTransition_apply [DecidableEq nx] (Φ : Matrix nx nx ℝ)
    (i j : nx ⊕ nx) : scAugTransition Φ i j = Matrix.fromBlocks 0 1 0 Φ i j := by rfl

/-- Augmented control-input matrix $\begin{bmatrix} 0 \\ B \end{bmatrix}$. -/
def scAugInputMat (B : Matrix nx nu ℝ) : Matrix (nx ⊕ nx) nu ℝ := Matrix.fromRows 0 B
lemma scAugInputMat_def (B : Matrix nx nu ℝ) : scAugInputMat B = Matrix.fromRows 0 B := by rfl
@[simp, grind =] lemma scAugInputMat_apply (B : Matrix nx nu ℝ) (i : nx ⊕ nx) (j : nu) :
    scAugInputMat B i j = Matrix.fromRows (0 : Matrix nx nu ℝ) B i j := by rfl

/-- Augmented process noise covariance $\begin{bmatrix} 0 & 0 \\ 0 & S \end{bmatrix}$. -/
def scAugProcNoiseCov (S : Matrix nx nx ℝ) : Matrix (nx ⊕ nx) (nx ⊕ nx) ℝ :=
  Matrix.fromBlocks 0 0 0 S
lemma scAugProcNoiseCov_def (S : Matrix nx nx ℝ) :
    scAugProcNoiseCov S = Matrix.fromBlocks 0 0 0 S := by rfl
@[simp, grind =] lemma scAugProcNoiseCov_apply (S : Matrix nx nx ℝ) (i j : nx ⊕ nx) :
    scAugProcNoiseCov S i j = Matrix.fromBlocks 0 0 0 S i j := by rfl

/-- Augmented predicted state estimate concatenating prior update and current prediction. -/
def scAugPredState (xhatPrev xhatPred : nx → ℝ) : nx ⊕ nx → ℝ := Sum.elim xhatPrev xhatPred
lemma scAugPredState_def (xhatPrev xhatPred : nx → ℝ) :
    scAugPredState xhatPrev xhatPred = Sum.elim xhatPrev xhatPred := by rfl
@[simp, grind =] lemma scAugPredState_apply (xhatPrev xhatPred : nx → ℝ) (i : nx ⊕ nx) :
    scAugPredState xhatPrev xhatPred i = Sum.elim xhatPrev xhatPred i := by rfl
lemma scAugPredState_inl (xhatPrev xhatPred : nx → ℝ) (i : nx) :
    scAugPredState xhatPrev xhatPred (Sum.inl i) = xhatPrev i := by rfl
lemma scAugPredState_inr (xhatPrev xhatPred : nx → ℝ) (i : nx) :
    scAugPredState xhatPrev xhatPred (Sum.inr i) = xhatPred i := by rfl

/-- Augmented predicted covariance block matrix. -/
def scAugPredCov [Fintype nx] (Φ Pprev Ppred : Matrix nx nx ℝ) :
    Matrix (nx ⊕ nx) (nx ⊕ nx) ℝ :=
  Matrix.fromBlocks Pprev (Pprev * Φᵀ) (Φ * Pprev) Ppred
lemma scAugPredCov_def [Fintype nx] (Φ Pprev Ppred : Matrix nx nx ℝ) :
    scAugPredCov Φ Pprev Ppred = Matrix.fromBlocks Pprev (Pprev * Φᵀ) (Φ * Pprev) Ppred := by rfl
@[simp, grind =] lemma scAugPredCov_apply [Fintype nx] (Φ Pprev Ppred : Matrix nx nx ℝ)
    (i j : nx ⊕ nx) : scAugPredCov Φ Pprev Ppred i j =
      Matrix.fromBlocks Pprev (Pprev * Φᵀ) (Φ * Pprev) Ppred i j := by rfl

/-- Extraction projection $U = [0 \ \ I]$ selecting the current state block. -/
def scExtractProj (nx : Type*) [DecidableEq nx] : Matrix nx (nx ⊕ nx) ℝ := Matrix.fromCols 0 1
lemma scExtractProj_def (nx : Type*) [DecidableEq nx] :
    scExtractProj nx = Matrix.fromCols 0 1 := by rfl
@[simp, grind =] lemma scExtractProj_apply (nx : Type*) [DecidableEq nx] (i : nx)
    (j : nx ⊕ nx) : scExtractProj nx i j = Matrix.fromCols (0 : Matrix nx nx ℝ) 1 i j := by rfl

/-- Stochastic cloning innovation $y - \breve{H} \hat{\breve{x}}^-$. -/
def scInnov [Fintype nx] (Hprev Hcur : Matrix nz nx ℝ) (y : nz → ℝ)
    (xhatPrev xhatPred : nx → ℝ) : nz → ℝ :=
  y - scAugMeasMat Hprev Hcur *ᵥ scAugPredState xhatPrev xhatPred
lemma scInnov_def [Fintype nx] (Hprev Hcur : Matrix nz nx ℝ) (y : nz → ℝ)
    (xhatPrev xhatPred : nx → ℝ) : scInnov Hprev Hcur y xhatPrev xhatPred =
      y - scAugMeasMat Hprev Hcur *ᵥ scAugPredState xhatPrev xhatPred := by rfl
@[simp, grind =] lemma scInnov_apply [Fintype nx] (Hprev Hcur : Matrix nz nx ℝ) (y : nz → ℝ)
    (xhatPrev xhatPred : nx → ℝ) (i : nz) : scInnov Hprev Hcur y xhatPrev xhatPred i =
      (y - scAugMeasMat Hprev Hcur *ᵥ scAugPredState xhatPrev xhatPred) i := by rfl

section SCGainUpdate
variable [Fintype nx]

section SCInnovCov
variable (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (Φ Pprev Ppred : Matrix nx nx ℝ)
/-- Stochastic cloning innovation covariance $\breve{H} \breve{P}^- \breve{H}^\top + R$. -/
def scInnovCov : Matrix nz nz ℝ :=
  kalmanInnovCov (scAugMeasMat Hprev Hcur) R (scAugPredCov Φ Pprev Ppred)
lemma scInnovCov_def : scInnovCov Hprev Hcur R Φ Pprev Ppred =
    kalmanInnovCov (scAugMeasMat Hprev Hcur) R (scAugPredCov Φ Pprev Ppred) := by rfl
@[simp, grind =] lemma scInnovCov_apply (i j : nz) :
    scInnovCov Hprev Hcur R Φ Pprev Ppred i j =
      kalmanInnovCov (scAugMeasMat Hprev Hcur) R (scAugPredCov Φ Pprev Ppred) i j := by rfl
end SCInnovCov

section SCWithInv
variable [Fintype nz] [DecidableEq nz]

section SCAugGain
variable (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (Φ Pprev Ppred : Matrix nx nx ℝ)
/-- Full augmented stochastic cloning Kalman gain. -/
noncomputable def scAugGain : Matrix (nx ⊕ nx) nz ℝ :=
  kalmanFilterGain (scAugMeasMat Hprev Hcur) R (scAugPredCov Φ Pprev Ppred)
lemma scAugGain_def : scAugGain Hprev Hcur R Φ Pprev Ppred =
    kalmanFilterGain (scAugMeasMat Hprev Hcur) R (scAugPredCov Φ Pprev Ppred) := by rfl
@[simp, grind =] lemma scAugGain_apply (i : nx ⊕ nx) (j : nz) :
    scAugGain Hprev Hcur R Φ Pprev Ppred i j =
      kalmanFilterGain (scAugMeasMat Hprev Hcur) R (scAugPredCov Φ Pprev Ppred) i j := by rfl
end SCAugGain

section SCSub
variable [DecidableEq nx] (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
  (Φ Pprev Ppred : Matrix nx nx ℝ)
/-- Current-state submatrix of the stochastic cloning Kalman gain via `scExtractProj`. -/
noncomputable def scSubGain : Matrix nx nz ℝ :=
  scExtractProj nx * scAugGain Hprev Hcur R Φ Pprev Ppred
lemma scSubGain_def : scSubGain Hprev Hcur R Φ Pprev Ppred =
    scExtractProj nx * scAugGain Hprev Hcur R Φ Pprev Ppred := by rfl
@[simp, grind =] lemma scSubGain_apply (i : nx) (j : nz) :
    scSubGain Hprev Hcur R Φ Pprev Ppred i j =
      (scExtractProj nx * scAugGain Hprev Hcur R Φ Pprev Ppred) i j := by rfl

/-- `scSubGain` coincides with extracting the lower row block `.toRows₂` of `scAugGain`. -/
lemma scSubGain_eq_toRows₂ :
    scSubGain Hprev Hcur R Φ Pprev Ppred = (scAugGain Hprev Hcur R Φ Pprev Ppred).toRows₂ := by
  rw [scSubGain_def, scExtractProj_def]
  conv_lhs => rw [← Matrix.fromRows_toRows (scAugGain Hprev Hcur R Φ Pprev Ppred)]
  rw [Matrix.fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]

/-- Reduced stochastic cloning state update $\hat{x}^- + \breve{K}_{k,k} \delta\tilde{y}$. -/
noncomputable def scStateUpdate (y : nz → ℝ) (xhatPrev xhatPred : nx → ℝ) : nx → ℝ :=
  xhatPred + scSubGain Hprev Hcur R Φ Pprev Ppred *ᵥ scInnov Hprev Hcur y xhatPrev xhatPred
lemma scStateUpdate_def (y : nz → ℝ) (xhatPrev xhatPred : nx → ℝ) :
    scStateUpdate Hprev Hcur R Φ Pprev Ppred y xhatPrev xhatPred = xhatPred +
      scSubGain Hprev Hcur R Φ Pprev Ppred *ᵥ scInnov Hprev Hcur y xhatPrev xhatPred := by rfl
@[simp, grind =] lemma scStateUpdate_apply (y : nz → ℝ) (xhatPrev xhatPred : nx → ℝ) (i : nx) :
    scStateUpdate Hprev Hcur R Φ Pprev Ppred y xhatPrev xhatPred i = (xhatPred +
      scSubGain Hprev Hcur R Φ Pprev Ppred *ᵥ scInnov Hprev Hcur y xhatPrev xhatPred) i := by rfl

/-- Reduced SC Joseph covariance update $(U - K H)\breve{P}^-(U - K H)^\top + K R K^\top$. -/
noncomputable def scSubCovUpdate : Matrix nx nx ℝ :=
  let U := scExtractProj nx
  let Haug := scAugMeasMat Hprev Hcur
  let K := scSubGain Hprev Hcur R Φ Pprev Ppred
  (U - K * Haug) * scAugPredCov Φ Pprev Ppred * (U - K * Haug)ᵀ + K * R * Kᵀ
lemma scSubCovUpdate_def : scSubCovUpdate Hprev Hcur R Φ Pprev Ppred =
    (scExtractProj nx - scSubGain Hprev Hcur R Φ Pprev Ppred * scAugMeasMat Hprev Hcur) *
      scAugPredCov Φ Pprev Ppred *
      (scExtractProj nx - scSubGain Hprev Hcur R Φ Pprev Ppred * scAugMeasMat Hprev Hcur)ᵀ +
      scSubGain Hprev Hcur R Φ Pprev Ppred * R *
        (scSubGain Hprev Hcur R Φ Pprev Ppred)ᵀ := by rfl
@[simp, grind =] lemma scSubCovUpdate_apply (i j : nx) :
    scSubCovUpdate Hprev Hcur R Φ Pprev Ppred i j =
      ((scExtractProj nx - scSubGain Hprev Hcur R Φ Pprev Ppred * scAugMeasMat Hprev Hcur) *
        scAugPredCov Φ Pprev Ppred *
        (scExtractProj nx - scSubGain Hprev Hcur R Φ Pprev Ppred * scAugMeasMat Hprev Hcur)ᵀ +
        scSubGain Hprev Hcur R Φ Pprev Ppred * R *
          (scSubGain Hprev Hcur R Φ Pprev Ppred)ᵀ) i j := by rfl
end SCSub
end SCWithInv
end SCGainUpdate
end StochasticCloning

/-! ### 3. Forward-Time DSKF Operators -/

section ForwardDSKF
variable {nx nu nz : Type*} [Fintype nx]

/-- Forward-time DSKF innovation $y - (H_{\mathrm{prev}} + H_{\mathrm{cur}} \Phi) \hat{x}^+ -
H_{\mathrm{cur}} (B u)$. -/
def fwdInnov [Fintype nu] (Hprev Hcur : Matrix nz nx ℝ) (Φ : Matrix nx nx ℝ)
    (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ) (xhatPrev : nx → ℝ) : nz → ℝ :=
  y - (Hprev + Hcur * Φ) *ᵥ xhatPrev - Hcur *ᵥ (B *ᵥ u)
lemma fwdInnov_def [Fintype nu] (Hprev Hcur : Matrix nz nx ℝ) (Φ : Matrix nx nx ℝ)
    (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ) (xhatPrev : nx → ℝ) :
    fwdInnov Hprev Hcur Φ B u y xhatPrev =
      y - (Hprev + Hcur * Φ) *ᵥ xhatPrev - Hcur *ᵥ (B *ᵥ u) := by rfl
@[simp, grind =] lemma fwdInnov_apply [Fintype nu] (Hprev Hcur : Matrix nz nx ℝ)
    (Φ : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ) (xhatPrev : nx → ℝ)
    (i : nz) : fwdInnov Hprev Hcur Φ B u y xhatPrev i =
      (y - (Hprev + Hcur * Φ) *ᵥ xhatPrev - Hcur *ᵥ (B *ᵥ u)) i := by rfl

/-- Unsimplified forward-time DSKF innovation matrix $\mathcal{L}$ in terms of $S$. -/
def fwdLRaw (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (Φ S Pprev : Matrix nx nx ℝ) : Matrix nz nz ℝ :=
  Hcur * S * Hcurᵀ + (Hprev + Hcur * Φ) * Pprev * (Hprev + Hcur * Φ)ᵀ + R
lemma fwdLRaw_def (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (Φ S Pprev : Matrix nx nx ℝ) : fwdLRaw Hprev Hcur R Φ S Pprev =
      Hcur * S * Hcurᵀ + (Hprev + Hcur * Φ) * Pprev * (Hprev + Hcur * Φ)ᵀ + R := by rfl
@[simp, grind =] lemma fwdLRaw_apply (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (Φ S Pprev : Matrix nx nx ℝ) (i j : nz) : fwdLRaw Hprev Hcur R Φ S Pprev i j =
      (Hcur * S * Hcurᵀ + (Hprev + Hcur * Φ) * Pprev * (Hprev + Hcur * Φ)ᵀ + R) i j := by rfl

/-- Unsimplified forward-time DSKF cross-covariance $\mathcal{M}$ in terms of $S$. -/
def fwdMRaw (Hprev Hcur : Matrix nz nx ℝ) (Φ S Pprev : Matrix nx nx ℝ) : Matrix nz nx ℝ :=
  Hcur * S + (Hprev + Hcur * Φ) * Pprev * Φᵀ
lemma fwdMRaw_def (Hprev Hcur : Matrix nz nx ℝ) (Φ S Pprev : Matrix nx nx ℝ) :
    fwdMRaw Hprev Hcur Φ S Pprev = Hcur * S + (Hprev + Hcur * Φ) * Pprev * Φᵀ := by rfl
@[simp, grind =] lemma fwdMRaw_apply (Hprev Hcur : Matrix nz nx ℝ) (Φ S Pprev : Matrix nx nx ℝ)
    (i : nz) (j : nx) : fwdMRaw Hprev Hcur Φ S Pprev i j =
      (Hcur * S + (Hprev + Hcur * Φ) * Pprev * Φᵀ) i j := by rfl

/-- Simplified forward-time DSKF cross-covariance matrix $\mathcal{M}$ using $P^-$. -/
def fwdM (Hprev Hcur : Matrix nz nx ℝ) (Φ Pprev Ppred : Matrix nx nx ℝ) : Matrix nz nx ℝ :=
  Hcur * Ppred + Hprev * Pprev * Φᵀ
lemma fwdM_def (Hprev Hcur : Matrix nz nx ℝ) (Φ Pprev Ppred : Matrix nx nx ℝ) :
    fwdM Hprev Hcur Φ Pprev Ppred = Hcur * Ppred + Hprev * Pprev * Φᵀ := by rfl
@[simp, grind =] lemma fwdM_apply (Hprev Hcur : Matrix nz nx ℝ) (Φ Pprev Ppred : Matrix nx nx ℝ)
    (i : nz) (j : nx) :
    fwdM Hprev Hcur Φ Pprev Ppred i j = (Hcur * Ppred + Hprev * Pprev * Φᵀ) i j := by rfl

/-- Forward-time DSKF candidate-gain covariance $P^- - \mathcal{M}_{\mathrm{raw}}^\top K^\top -
K \mathcal{M}_{\mathrm{raw}} + K \mathcal{L}_{\mathrm{raw}} K^\top$. -/
def fwdCovLoss [Fintype nz] (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (Φ S Pprev : Matrix nx nx ℝ) (K : Matrix nx nz ℝ) : Matrix nx nx ℝ :=
  predCov Φ S Pprev - (fwdMRaw Hprev Hcur Φ S Pprev)ᵀ * Kᵀ -
    K * fwdMRaw Hprev Hcur Φ S Pprev + K * fwdLRaw Hprev Hcur R Φ S Pprev * Kᵀ
lemma fwdCovLoss_def [Fintype nz] (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (Φ S Pprev : Matrix nx nx ℝ) (K : Matrix nx nz ℝ) : fwdCovLoss Hprev Hcur R Φ S Pprev K =
      predCov Φ S Pprev - (fwdMRaw Hprev Hcur Φ S Pprev)ᵀ * Kᵀ -
        K * fwdMRaw Hprev Hcur Φ S Pprev + K * fwdLRaw Hprev Hcur R Φ S Pprev * Kᵀ := by rfl
@[simp, grind =] lemma fwdCovLoss_apply [Fintype nz] (Hprev Hcur : Matrix nz nx ℝ)
    (R : Matrix nz nz ℝ) (Φ S Pprev : Matrix nx nx ℝ) (K : Matrix nx nz ℝ) (i j : nx) :
    fwdCovLoss Hprev Hcur R Φ S Pprev K i j =
      (predCov Φ S Pprev - (fwdMRaw Hprev Hcur Φ S Pprev)ᵀ * Kᵀ -
        K * fwdMRaw Hprev Hcur Φ S Pprev +
        K * fwdLRaw Hprev Hcur R Φ S Pprev * Kᵀ) i j := by rfl

section FwdL
variable (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (Φ Pprev Ppred : Matrix nx nx ℝ)
/-- Simplified forward-time DSKF innovation matrix $\mathcal{L}$ using $P^-$. -/
def fwdL : Matrix nz nz ℝ :=
  Hcur * Ppred * Hcurᵀ + Hprev * Pprev * Hprevᵀ +
    Hprev * Pprev * Φᵀ * Hcurᵀ + Hcur * Φ * Pprev * Hprevᵀ + R
lemma fwdL_def : fwdL Hprev Hcur R Φ Pprev Ppred =
    Hcur * Ppred * Hcurᵀ + Hprev * Pprev * Hprevᵀ +
      Hprev * Pprev * Φᵀ * Hcurᵀ + Hcur * Φ * Pprev * Hprevᵀ + R := by rfl
@[simp, grind =] lemma fwdL_apply (i j : nz) : fwdL Hprev Hcur R Φ Pprev Ppred i j =
    (Hcur * Ppred * Hcurᵀ + Hprev * Pprev * Hprevᵀ +
      Hprev * Pprev * Φᵀ * Hcurᵀ + Hcur * Φ * Pprev * Hprevᵀ + R) i j := by rfl
end FwdL

section ForwardWithInv
variable [Fintype nz] [DecidableEq nz]

section FwdGainAndCov
variable (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (Φ Pprev Ppred : Matrix nx nx ℝ)
/-- Forward-time DSKF Kalman gain $\mathcal{K}^\rightarrow = \mathcal{M}^\top \mathcal{L}^{-1}$. -/
noncomputable def fwdGain : Matrix nx nz ℝ :=
  (fwdM Hprev Hcur Φ Pprev Ppred)ᵀ * (fwdL Hprev Hcur R Φ Pprev Ppred)⁻¹
lemma fwdGain_def : fwdGain Hprev Hcur R Φ Pprev Ppred =
    (fwdM Hprev Hcur Φ Pprev Ppred)ᵀ * (fwdL Hprev Hcur R Φ Pprev Ppred)⁻¹ := by rfl
@[simp, grind =] lemma fwdGain_apply (i : nx) (j : nz) :
    fwdGain Hprev Hcur R Φ Pprev Ppred i j =
      ((fwdM Hprev Hcur Φ Pprev Ppred)ᵀ * (fwdL Hprev Hcur R Φ Pprev Ppred)⁻¹) i j := by rfl

/-- Forward-time DSKF covariance update $P^- - \mathcal{K}^\rightarrow \mathcal{M}$. -/
noncomputable def fwdCovUpdate : Matrix nx nx ℝ :=
  Ppred - fwdGain Hprev Hcur R Φ Pprev Ppred * fwdM Hprev Hcur Φ Pprev Ppred
lemma fwdCovUpdate_def : fwdCovUpdate Hprev Hcur R Φ Pprev Ppred =
    Ppred - fwdGain Hprev Hcur R Φ Pprev Ppred * fwdM Hprev Hcur Φ Pprev Ppred := by rfl
@[simp, grind =] lemma fwdCovUpdate_apply (i j : nx) :
    fwdCovUpdate Hprev Hcur R Φ Pprev Ppred i j =
      (Ppred - fwdGain Hprev Hcur R Φ Pprev Ppred * fwdM Hprev Hcur Φ Pprev Ppred) i j := by rfl

/-- Forward-time DSKF quadratic covariance update $P^- - \mathcal{M}^\top \mathcal{L}^{-1}
\mathcal{M}$. -/
noncomputable def fwdCovUpdateQuad : Matrix nx nx ℝ :=
  Ppred - (fwdM Hprev Hcur Φ Pprev Ppred)ᵀ * (fwdL Hprev Hcur R Φ Pprev Ppred)⁻¹ *
    fwdM Hprev Hcur Φ Pprev Ppred
lemma fwdCovUpdateQuad_def : fwdCovUpdateQuad Hprev Hcur R Φ Pprev Ppred = Ppred -
    (fwdM Hprev Hcur Φ Pprev Ppred)ᵀ * (fwdL Hprev Hcur R Φ Pprev Ppred)⁻¹ *
      fwdM Hprev Hcur Φ Pprev Ppred := by rfl
@[simp, grind =] lemma fwdCovUpdateQuad_apply (i j : nx) :
    fwdCovUpdateQuad Hprev Hcur R Φ Pprev Ppred i j = (Ppred -
      (fwdM Hprev Hcur Φ Pprev Ppred)ᵀ * (fwdL Hprev Hcur R Φ Pprev Ppred)⁻¹ *
        fwdM Hprev Hcur Φ Pprev Ppred) i j := by rfl

/-- Unconditional identity `fwdCovUpdateQuad = fwdCovUpdate`. -/
lemma fwdCovUpdateQuad_eq_fwdCovUpdate :
    fwdCovUpdateQuad Hprev Hcur R Φ Pprev Ppred = fwdCovUpdate Hprev Hcur R Φ Pprev Ppred := by
  rw [fwdCovUpdateQuad_def, fwdCovUpdate_def, fwdGain_def]

/-- Forward-time DSKF Brown–Hwang gain-quadratic covariance update $P^- -
\mathcal{K}^\rightarrow \mathcal{L} (\mathcal{K}^\rightarrow)^\top$. -/
noncomputable def fwdCovUpdateGain : Matrix nx nx ℝ :=
  Ppred - fwdGain Hprev Hcur R Φ Pprev Ppred * fwdL Hprev Hcur R Φ Pprev Ppred *
    (fwdGain Hprev Hcur R Φ Pprev Ppred)ᵀ
lemma fwdCovUpdateGain_def : fwdCovUpdateGain Hprev Hcur R Φ Pprev Ppred = Ppred -
    fwdGain Hprev Hcur R Φ Pprev Ppred * fwdL Hprev Hcur R Φ Pprev Ppred *
      (fwdGain Hprev Hcur R Φ Pprev Ppred)ᵀ := by rfl
@[simp, grind =] lemma fwdCovUpdateGain_apply (i j : nx) :
    fwdCovUpdateGain Hprev Hcur R Φ Pprev Ppred i j = (Ppred -
      fwdGain Hprev Hcur R Φ Pprev Ppred * fwdL Hprev Hcur R Φ Pprev Ppred *
        (fwdGain Hprev Hcur R Φ Pprev Ppred)ᵀ) i j := by rfl
end FwdGainAndCov

section FwdStateUpdate
variable [Fintype nu] (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
  (Φ Pprev Ppred : Matrix nx nx ℝ)
/-- Forward-time DSKF state update $\hat{x}^- + \mathcal{K}^\rightarrow \delta\tilde{y}$. -/
noncomputable def fwdStateUpdate (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ)
    (xhatPrev : nx → ℝ) : nx → ℝ :=
  predState Φ B u xhatPrev +
    fwdGain Hprev Hcur R Φ Pprev Ppred *ᵥ fwdInnov Hprev Hcur Φ B u y xhatPrev
lemma fwdStateUpdate_def (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ)
    (xhatPrev : nx → ℝ) : fwdStateUpdate Hprev Hcur R Φ Pprev Ppred B u y xhatPrev =
      predState Φ B u xhatPrev +
        fwdGain Hprev Hcur R Φ Pprev Ppred *ᵥ fwdInnov Hprev Hcur Φ B u y xhatPrev := by rfl
@[simp, grind =] lemma fwdStateUpdate_apply (B : Matrix nx nu ℝ) (u : nu → ℝ)
    (y : nz → ℝ) (xhatPrev : nx → ℝ) (i : nx) :
    fwdStateUpdate Hprev Hcur R Φ Pprev Ppred B u y xhatPrev i = (predState Φ B u xhatPrev +
      fwdGain Hprev Hcur R Φ Pprev Ppred *ᵥ fwdInnov Hprev Hcur Φ B u y xhatPrev) i := by rfl
end FwdStateUpdate
end ForwardWithInv
end ForwardDSKF

/-! ### 4. Backward-Time DSKF Operators -/

section BackwardDSKF
variable {nx nu nz : Type*} [Fintype nx]

/-- Backward DSKF pulled-back measurement matrix $\mathcal{J} = H_{\mathrm{prev}} \Phi^{-1}$. -/
def bwdJ (Hprev : Matrix nz nx ℝ) (Φinv : Matrix nx nx ℝ) : Matrix nz nx ℝ := Hprev * Φinv
lemma bwdJ_def (Hprev : Matrix nz nx ℝ) (Φinv : Matrix nx nx ℝ) :
    bwdJ Hprev Φinv = Hprev * Φinv := by rfl
@[simp, grind =] lemma bwdJ_apply (Hprev : Matrix nz nx ℝ) (Φinv : Matrix nx nx ℝ)
    (i : nz) (j : nx) : bwdJ Hprev Φinv i j = (Hprev * Φinv) i j := by rfl

/-- Backward DSKF effective measurement matrix $\mathcal{H} = \mathcal{J} + H_{\mathrm{cur}}$. -/
def bwdH (Hprev Hcur : Matrix nz nx ℝ) (Φinv : Matrix nx nx ℝ) : Matrix nz nx ℝ :=
  bwdJ Hprev Φinv + Hcur
lemma bwdH_def (Hprev Hcur : Matrix nz nx ℝ) (Φinv : Matrix nx nx ℝ) :
    bwdH Hprev Hcur Φinv = bwdJ Hprev Φinv + Hcur := by rfl
@[simp, grind =] lemma bwdH_apply (Hprev Hcur : Matrix nz nx ℝ) (Φinv : Matrix nx nx ℝ)
    (i : nz) (j : nx) : bwdH Hprev Hcur Φinv i j = (bwdJ Hprev Φinv + Hcur) i j := by rfl

/-- Backward-time DSKF cross-covariance factor $\mathcal{N} = \mathcal{J} S$. -/
def bwdN (Hprev : Matrix nz nx ℝ) (Φinv S : Matrix nx nx ℝ) : Matrix nz nx ℝ :=
  bwdJ Hprev Φinv * S
lemma bwdN_def (Hprev : Matrix nz nx ℝ) (Φinv S : Matrix nx nx ℝ) :
    bwdN Hprev Φinv S = bwdJ Hprev Φinv * S := by rfl
@[simp, grind =] lemma bwdN_apply (Hprev : Matrix nz nx ℝ) (Φinv S : Matrix nx nx ℝ)
    (i : nz) (j : nx) : bwdN Hprev Φinv S i j = (bwdJ Hprev Φinv * S) i j := by rfl

/-- Backward DSKF effective noise covariance $\mathcal{R} = \mathcal{J} S \mathcal{J}^\top + R$. -/
def bwdR (Hprev : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (Φinv S : Matrix nx nx ℝ) :
    Matrix nz nz ℝ :=
  bwdJ Hprev Φinv * S * (bwdJ Hprev Φinv)ᵀ + R
lemma bwdR_def (Hprev : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (Φinv S : Matrix nx nx ℝ) :
    bwdR Hprev R Φinv S = bwdJ Hprev Φinv * S * (bwdJ Hprev Φinv)ᵀ + R := by rfl
@[simp, grind =] lemma bwdR_apply (Hprev : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (Φinv S : Matrix nx nx ℝ) (i j : nz) :
    bwdR Hprev R Φinv S i j = (bwdJ Hprev Φinv * S * (bwdJ Hprev Φinv)ᵀ + R) i j := by rfl

/-- Backward-time DSKF innovation $y - \mathcal{H} \hat{x}^- + \mathcal{J} (B u)$. -/
def bwdInnov [Fintype nu] (Hprev Hcur : Matrix nz nx ℝ) (Φinv : Matrix nx nx ℝ)
    (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ) (xhatPred : nx → ℝ) : nz → ℝ :=
  y - bwdH Hprev Hcur Φinv *ᵥ xhatPred + bwdJ Hprev Φinv *ᵥ (B *ᵥ u)
lemma bwdInnov_def [Fintype nu] (Hprev Hcur : Matrix nz nx ℝ) (Φinv : Matrix nx nx ℝ)
    (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ) (xhatPred : nx → ℝ) :
    bwdInnov Hprev Hcur Φinv B u y xhatPred =
      y - bwdH Hprev Hcur Φinv *ᵥ xhatPred + bwdJ Hprev Φinv *ᵥ (B *ᵥ u) := by rfl
@[simp, grind =] lemma bwdInnov_apply [Fintype nu] (Hprev Hcur : Matrix nz nx ℝ)
    (Φinv : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ)
    (xhatPred : nx → ℝ) (i : nz) : bwdInnov Hprev Hcur Φinv B u y xhatPred i =
      (y - bwdH Hprev Hcur Φinv *ᵥ xhatPred + bwdJ Hprev Φinv *ᵥ (B *ᵥ u)) i := by rfl

section BwdInnovCov
variable (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (Φinv S Ppred : Matrix nx nx ℝ)
/-- Backward-time DSKF innovation covariance $\mathcal{H} P^- \mathcal{H}^\top -
\mathcal{N} \mathcal{H}^\top - \mathcal{H} \mathcal{N}^\top + \mathcal{R}$. -/
def bwdInnovCov : Matrix nz nz ℝ :=
  let H := bwdH Hprev Hcur Φinv
  let N := bwdN Hprev Φinv S
  H * Ppred * Hᵀ - N * Hᵀ - H * Nᵀ + bwdR Hprev R Φinv S
lemma bwdInnovCov_def : bwdInnovCov Hprev Hcur R Φinv S Ppred =
    bwdH Hprev Hcur Φinv * Ppred * (bwdH Hprev Hcur Φinv)ᵀ -
      bwdN Hprev Φinv S * (bwdH Hprev Hcur Φinv)ᵀ -
      bwdH Hprev Hcur Φinv * (bwdN Hprev Φinv S)ᵀ + bwdR Hprev R Φinv S := by rfl
@[simp, grind =] lemma bwdInnovCov_apply (i j : nz) :
    bwdInnovCov Hprev Hcur R Φinv S Ppred i j =
      (bwdH Hprev Hcur Φinv * Ppred * (bwdH Hprev Hcur Φinv)ᵀ -
        bwdN Hprev Φinv S * (bwdH Hprev Hcur Φinv)ᵀ -
        bwdH Hprev Hcur Φinv * (bwdN Hprev Φinv S)ᵀ + bwdR Hprev R Φinv S) i j := by rfl
end BwdInnovCov

section BwdCovLoss
variable [Fintype nz] [DecidableEq nx] (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
  (Φinv S Ppred : Matrix nx nx ℝ)
/-- Backward-time DSKF candidate-gain Joseph posterior covariance form. -/
def bwdCovLoss (K : Matrix nx nz ℝ) : Matrix nx nx ℝ :=
  let H := bwdH Hprev Hcur Φinv
  let N := bwdN Hprev Φinv S
  (1 - K * H) * Ppred * (1 - K * H)ᵀ + (1 - K * H) * Nᵀ * Kᵀ +
    K * N * (1 - K * H)ᵀ + K * bwdR Hprev R Φinv S * Kᵀ
lemma bwdCovLoss_def (K : Matrix nx nz ℝ) : bwdCovLoss Hprev Hcur R Φinv S Ppred K =
    (1 - K * bwdH Hprev Hcur Φinv) * Ppred * (1 - K * bwdH Hprev Hcur Φinv)ᵀ +
      (1 - K * bwdH Hprev Hcur Φinv) * (bwdN Hprev Φinv S)ᵀ * Kᵀ +
      K * bwdN Hprev Φinv S * (1 - K * bwdH Hprev Hcur Φinv)ᵀ +
      K * bwdR Hprev R Φinv S * Kᵀ := by rfl
@[simp, grind =] lemma bwdCovLoss_apply (K : Matrix nx nz ℝ) (i j : nx) :
    bwdCovLoss Hprev Hcur R Φinv S Ppred K i j =
      (((1 : Matrix nx nx ℝ) - K * bwdH Hprev Hcur Φinv) * Ppred *
          ((1 : Matrix nx nx ℝ) - K * bwdH Hprev Hcur Φinv)ᵀ +
        ((1 : Matrix nx nx ℝ) - K * bwdH Hprev Hcur Φinv) * (bwdN Hprev Φinv S)ᵀ * Kᵀ +
        K * bwdN Hprev Φinv S * ((1 : Matrix nx nx ℝ) - K * bwdH Hprev Hcur Φinv)ᵀ +
        K * bwdR Hprev R Φinv S * Kᵀ) i j := by rfl
end BwdCovLoss

section BackwardWithInv
variable [Fintype nz] [DecidableEq nz]
section BwdGain
variable (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (Φinv S Ppred : Matrix nx nx ℝ)
/-- Backward-time DSKF Kalman gain $(P^- \mathcal{H}^\top - \mathcal{N}^\top)
\Upsilon_{\mathrm{bwd}}^{-1}$. -/
noncomputable def bwdGain : Matrix nx nz ℝ :=
  (Ppred * (bwdH Hprev Hcur Φinv)ᵀ - (bwdN Hprev Φinv S)ᵀ) *
    (bwdInnovCov Hprev Hcur R Φinv S Ppred)⁻¹
lemma bwdGain_def : bwdGain Hprev Hcur R Φinv S Ppred =
    (Ppred * (bwdH Hprev Hcur Φinv)ᵀ - (bwdN Hprev Φinv S)ᵀ) *
      (bwdInnovCov Hprev Hcur R Φinv S Ppred)⁻¹ := by rfl
@[simp, grind =] lemma bwdGain_apply (i : nx) (j : nz) :
    bwdGain Hprev Hcur R Φinv S Ppred i j =
      ((Ppred * (bwdH Hprev Hcur Φinv)ᵀ - (bwdN Hprev Φinv S)ᵀ) *
        (bwdInnovCov Hprev Hcur R Φinv S Ppred)⁻¹) i j := by rfl
end BwdGain

section BwdState
variable [Fintype nu] (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
  (Φinv S Ppred : Matrix nx nx ℝ)
/-- Backward-time DSKF state update $\hat{x}^- + \mathcal{K}^\leftarrow \delta\tilde{y}$. -/
noncomputable def bwdStateUpdate (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ)
    (xhatPred : nx → ℝ) : nx → ℝ :=
  xhatPred + bwdGain Hprev Hcur R Φinv S Ppred *ᵥ bwdInnov Hprev Hcur Φinv B u y xhatPred
lemma bwdStateUpdate_def (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ)
    (xhatPred : nx → ℝ) : bwdStateUpdate Hprev Hcur R Φinv S Ppred B u y xhatPred = xhatPred +
      bwdGain Hprev Hcur R Φinv S Ppred *ᵥ bwdInnov Hprev Hcur Φinv B u y xhatPred := by rfl
@[simp, grind =] lemma bwdStateUpdate_apply (B : Matrix nx nu ℝ) (u : nu → ℝ)
    (y : nz → ℝ) (xhatPred : nx → ℝ) (i : nx) :
    bwdStateUpdate Hprev Hcur R Φinv S Ppred B u y xhatPred i = (xhatPred +
      bwdGain Hprev Hcur R Φinv S Ppred *ᵥ bwdInnov Hprev Hcur Φinv B u y xhatPred) i := by rfl
end BwdState

section BwdCov
variable [DecidableEq nx] (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
  (Φinv S Ppred : Matrix nx nx ℝ)
/-- Backward-time DSKF Joseph posterior covariance evaluated at `bwdGain`. -/
noncomputable def bwdCovUpdate : Matrix nx nx ℝ :=
  bwdCovLoss Hprev Hcur R Φinv S Ppred (bwdGain Hprev Hcur R Φinv S Ppred)
lemma bwdCovUpdate_def : bwdCovUpdate Hprev Hcur R Φinv S Ppred =
    bwdCovLoss Hprev Hcur R Φinv S Ppred (bwdGain Hprev Hcur R Φinv S Ppred) := by rfl
@[simp, grind =] lemma bwdCovUpdate_apply (i j : nx) :
    bwdCovUpdate Hprev Hcur R Φinv S Ppred i j =
      bwdCovLoss Hprev Hcur R Φinv S Ppred (bwdGain Hprev Hcur R Φinv S Ppred) i j := by rfl
end BwdCov
end BackwardWithInv
end BackwardDSKF

/-! ### 5. Multi-Step Sequential Filter Recursions -/

section SequentialFilters
variable {nx nu nw nz : Type*} [Fintype nx] [Fintype nw] [Fintype nz] [DecidableEq nz]
section FwdSeqCov
variable (P₀ : Matrix nx nx ℝ) (Φ : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
  (Q : ℕ → Matrix nw nw ℝ) (Hprev Hcur : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ)
/-- Sequential forward-time DSKF covariance recursion $P_k^+$. -/
noncomputable def fwdDskfSeqCov : ℕ → Matrix nx nx ℝ
  | 0 => P₀
  | k + 1 =>
      let Pprev := fwdDskfSeqCov k
      fwdCovUpdate (Hprev k) (Hcur k) (R k) (Φ k) Pprev
        (predCov (Φ k) (procNoiseCov (G k) (Q k)) Pprev)
lemma fwdDskfSeqCov_def : fwdDskfSeqCov P₀ Φ G Q Hprev Hcur R = Nat.rec P₀ fun k Pk ↦
    fwdCovUpdate (Hprev k) (Hcur k) (R k) (Φ k) Pk
      (predCov (Φ k) (procNoiseCov (G k) (Q k)) Pk) := by
  funext k; induction k with | zero => rfl | succ k ih => rw [fwdDskfSeqCov, ih]
@[simp, grind =] lemma fwdDskfSeqCov_zero : fwdDskfSeqCov P₀ Φ G Q Hprev Hcur R 0 = P₀ := by rfl
@[simp, grind =] lemma fwdDskfSeqCov_succ (k : ℕ) :
    fwdDskfSeqCov P₀ Φ G Q Hprev Hcur R (k + 1) =
      fwdCovUpdate (Hprev k) (Hcur k) (R k) (Φ k) (fwdDskfSeqCov P₀ Φ G Q Hprev Hcur R k)
        (predCov (Φ k) (procNoiseCov (G k) (Q k))
          (fwdDskfSeqCov P₀ Φ G Q Hprev Hcur R k)) := by rfl
end FwdSeqCov

section FwdSeqState
variable [Fintype nu] (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (Φ : ℕ → Matrix nx nx ℝ)
  (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
  (Q : ℕ → Matrix nw nw ℝ) (Hprev Hcur : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ)
  (y : ℕ → nz → ℝ)
/-- Sequential forward-time DSKF state estimate recursion $\hat{x}_k^+$. -/
noncomputable def fwdDskfSeqState : ℕ → nx → ℝ
  | 0 => x₀
  | k + 1 =>
      let Pprev := fwdDskfSeqCov P₀ Φ G Q Hprev Hcur R k
      fwdStateUpdate (Hprev k) (Hcur k) (R k) (Φ k) Pprev
        (predCov (Φ k) (procNoiseCov (G k) (Q k)) Pprev) (B k) (u k) (y k) (fwdDskfSeqState k)
lemma fwdDskfSeqState_def : fwdDskfSeqState x₀ P₀ Φ B u G Q Hprev Hcur R y = Nat.rec x₀ fun k xk ↦
    let Pk := fwdDskfSeqCov P₀ Φ G Q Hprev Hcur R k
    fwdStateUpdate (Hprev k) (Hcur k) (R k) (Φ k) Pk
      (predCov (Φ k) (procNoiseCov (G k) (Q k)) Pk) (B k) (u k) (y k) xk := by
  funext k; induction k with | zero => rfl | succ k ih => rw [fwdDskfSeqState, ih]
@[simp, grind =] lemma fwdDskfSeqState_zero :
    fwdDskfSeqState x₀ P₀ Φ B u G Q Hprev Hcur R y 0 = x₀ := by rfl
@[simp, grind =] lemma fwdDskfSeqState_succ (k : ℕ) :
    fwdDskfSeqState x₀ P₀ Φ B u G Q Hprev Hcur R y (k + 1) =
      fwdStateUpdate (Hprev k) (Hcur k) (R k) (Φ k)
        (fwdDskfSeqCov P₀ Φ G Q Hprev Hcur R k)
        (predCov (Φ k) (procNoiseCov (G k) (Q k)) (fwdDskfSeqCov P₀ Φ G Q Hprev Hcur R k))
        (B k) (u k) (y k) (fwdDskfSeqState x₀ P₀ Φ B u G Q Hprev Hcur R y k) := by rfl
end FwdSeqState

section DecEqSeq
variable [DecidableEq nx]
section SCSeqCov
variable (P₀ : Matrix nx nx ℝ) (Φ : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
  (Q : ℕ → Matrix nw nw ℝ) (Hprev Hcur : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ)
/-- Sequential reduced stochastic cloning covariance recursion $P_k^+$. -/
noncomputable def scSeqCov : ℕ → Matrix nx nx ℝ
  | 0 => P₀
  | k + 1 =>
      let Pprev := scSeqCov k
      scSubCovUpdate (Hprev k) (Hcur k) (R k) (Φ k) Pprev
        (predCov (Φ k) (procNoiseCov (G k) (Q k)) Pprev)
lemma scSeqCov_def : scSeqCov P₀ Φ G Q Hprev Hcur R = Nat.rec P₀ fun k Pk ↦
    scSubCovUpdate (Hprev k) (Hcur k) (R k) (Φ k) Pk
      (predCov (Φ k) (procNoiseCov (G k) (Q k)) Pk) := by
  funext k; induction k with | zero => rfl | succ k ih => rw [scSeqCov, ih]
@[simp, grind =] lemma scSeqCov_zero : scSeqCov P₀ Φ G Q Hprev Hcur R 0 = P₀ := by rfl
@[simp, grind =] lemma scSeqCov_succ (k : ℕ) : scSeqCov P₀ Φ G Q Hprev Hcur R (k + 1) =
    scSubCovUpdate (Hprev k) (Hcur k) (R k) (Φ k) (scSeqCov P₀ Φ G Q Hprev Hcur R k)
      (predCov (Φ k) (procNoiseCov (G k) (Q k)) (scSeqCov P₀ Φ G Q Hprev Hcur R k)) := by rfl
end SCSeqCov

section SCSeqState
variable [Fintype nu] (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (Φ : ℕ → Matrix nx nx ℝ)
  (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
  (Q : ℕ → Matrix nw nw ℝ) (Hprev Hcur : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ)
  (y : ℕ → nz → ℝ)
/-- Sequential reduced stochastic cloning state estimate recursion $\hat{x}_k^+$. -/
noncomputable def scSeqState : ℕ → nx → ℝ
  | 0 => x₀
  | k + 1 =>
      let xprev := scSeqState k
      let Pprev := scSeqCov P₀ Φ G Q Hprev Hcur R k
      scStateUpdate (Hprev k) (Hcur k) (R k) (Φ k) Pprev
        (predCov (Φ k) (procNoiseCov (G k) (Q k)) Pprev) (y k) xprev
        (predState (Φ k) (B k) (u k) xprev)
lemma scSeqState_def : scSeqState x₀ P₀ Φ B u G Q Hprev Hcur R y = Nat.rec x₀ fun k xk ↦
    let Pk := scSeqCov P₀ Φ G Q Hprev Hcur R k
    scStateUpdate (Hprev k) (Hcur k) (R k) (Φ k) Pk
      (predCov (Φ k) (procNoiseCov (G k) (Q k)) Pk) (y k) xk
      (predState (Φ k) (B k) (u k) xk) := by
  funext k; induction k with | zero => rfl | succ k ih => rw [scSeqState, ih]
@[simp, grind =] lemma scSeqState_zero : scSeqState x₀ P₀ Φ B u G Q Hprev Hcur R y 0 = x₀ := by
  rfl
@[simp, grind =] lemma scSeqState_succ (k : ℕ) :
    scSeqState x₀ P₀ Φ B u G Q Hprev Hcur R y (k + 1) =
      scStateUpdate (Hprev k) (Hcur k) (R k) (Φ k) (scSeqCov P₀ Φ G Q Hprev Hcur R k)
        (predCov (Φ k) (procNoiseCov (G k) (Q k)) (scSeqCov P₀ Φ G Q Hprev Hcur R k))
        (y k) (scSeqState x₀ P₀ Φ B u G Q Hprev Hcur R y k)
        (predState (Φ k) (B k) (u k) (scSeqState x₀ P₀ Φ B u G Q Hprev Hcur R y k)) := by rfl
end SCSeqState

section BwdSeqCov
variable (P₀ : Matrix nx nx ℝ) (Φ Φinv : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
  (Q : ℕ → Matrix nw nw ℝ) (Hprev Hcur : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ)
/-- Sequential backward-time DSKF covariance recursion $P_k^+$. -/
noncomputable def bwdDskfSeqCov : ℕ → Matrix nx nx ℝ
  | 0 => P₀
  | k + 1 =>
      let S := procNoiseCov (G k) (Q k)
      bwdCovUpdate (Hprev k) (Hcur k) (R k) (Φinv k) S (predCov (Φ k) S (bwdDskfSeqCov k))
lemma bwdDskfSeqCov_def : bwdDskfSeqCov P₀ Φ Φinv G Q Hprev Hcur R = Nat.rec P₀ fun k Pk ↦
    let S := procNoiseCov (G k) (Q k)
    bwdCovUpdate (Hprev k) (Hcur k) (R k) (Φinv k) S (predCov (Φ k) S Pk) := by
  funext k; induction k with | zero => rfl | succ k ih => rw [bwdDskfSeqCov, ih]
@[simp, grind =] lemma bwdDskfSeqCov_zero :
    bwdDskfSeqCov P₀ Φ Φinv G Q Hprev Hcur R 0 = P₀ := by rfl
@[simp, grind =] lemma bwdDskfSeqCov_succ (k : ℕ) :
    bwdDskfSeqCov P₀ Φ Φinv G Q Hprev Hcur R (k + 1) =
      bwdCovUpdate (Hprev k) (Hcur k) (R k) (Φinv k) (procNoiseCov (G k) (Q k))
        (predCov (Φ k) (procNoiseCov (G k) (Q k))
          (bwdDskfSeqCov P₀ Φ Φinv G Q Hprev Hcur R k)) := by rfl
end BwdSeqCov

section BwdSeqState
variable [Fintype nu] (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (Φ Φinv : ℕ → Matrix nx nx ℝ)
  (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ)
  (Q : ℕ → Matrix nw nw ℝ) (Hprev Hcur : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ)
  (y : ℕ → nz → ℝ)
/-- Sequential backward-time DSKF state estimate recursion $\hat{x}_k^+$. -/
noncomputable def bwdDskfSeqState : ℕ → nx → ℝ
  | 0 => x₀
  | k + 1 =>
      let S := procNoiseCov (G k) (Q k)
      let Ppred := predCov (Φ k) S (bwdDskfSeqCov P₀ Φ Φinv G Q Hprev Hcur R k)
      bwdStateUpdate (Hprev k) (Hcur k) (R k) (Φinv k) S Ppred (B k) (u k) (y k)
        (predState (Φ k) (B k) (u k) (bwdDskfSeqState k))
lemma bwdDskfSeqState_def : bwdDskfSeqState x₀ P₀ Φ Φinv B u G Q Hprev Hcur R y =
    Nat.rec x₀ fun k xk ↦
      let S := procNoiseCov (G k) (Q k)
      let Ppred := predCov (Φ k) S (bwdDskfSeqCov P₀ Φ Φinv G Q Hprev Hcur R k)
      bwdStateUpdate (Hprev k) (Hcur k) (R k) (Φinv k) S Ppred (B k) (u k) (y k)
        (predState (Φ k) (B k) (u k) xk) := by
  funext k; induction k with | zero => rfl | succ k ih => rw [bwdDskfSeqState, ih]
@[simp, grind =] lemma bwdDskfSeqState_zero :
    bwdDskfSeqState x₀ P₀ Φ Φinv B u G Q Hprev Hcur R y 0 = x₀ := by rfl
@[simp, grind =] lemma bwdDskfSeqState_succ (k : ℕ) :
    bwdDskfSeqState x₀ P₀ Φ Φinv B u G Q Hprev Hcur R y (k + 1) =
      bwdStateUpdate (Hprev k) (Hcur k) (R k) (Φinv k) (procNoiseCov (G k) (Q k))
        (predCov (Φ k) (procNoiseCov (G k) (Q k))
          (bwdDskfSeqCov P₀ Φ Φinv G Q Hprev Hcur R k))
        (B k) (u k) (y k)
        (predState (Φ k) (B k) (u k)
          (bwdDskfSeqState x₀ P₀ Φ Φinv B u G Q Hprev Hcur R y k)) := by rfl
end BwdSeqState
end DecEqSeq
end SequentialFilters

end Papers.arxiv_2508_21260

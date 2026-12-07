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

public import Papers.arxiv_2508_21260.MarkovAndSC
public import Papers.arxiv_2508_21260.DSKF

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.InfinitePi

/-!
# Equivalence of Stochastic Cloning and Forward/Backward Delayed-State Kalman Filters

Formalization of Section 7 and the Section 11 Appendix of
`arXiv:2508.21260v2`, proving algebraic and inductive multi-step equivalence across stochastic
cloning (SC), forward-time delayed-state Kalman filtering (DSKF), and backward-time DSKF,
together with a coupled `Fin 2` linear-Gaussian realization witness.

## Main declarations

1. **SC vs. Forward-Time DSKF (Section 7)**: `scInnovCov_eq_fwdL`, `scSubGain_eq_fwdGain`,
   `scStateUpdate_eq_fwdStateUpdate`, `scSubCovUpdate_eq_quadGainLoss_fwd`,
   `scSubCovUpdate_eq_fwdCovUpdate`, `scSubCovUpdate_predCov_eq_fwdCovUpdate`,
   `posSemidef_scSeqCov`, `scSeqCov_eq_fwdDskfSeqCov`, `posSemidef_fwdDskfSeqCov`,
   `scSeqState_eq_fwdDskfSeqState`.
2. **Backward-Time DSKF vs. Forward-Time DSKF and SC (Section 11 Appendix)**:
   `bwdH_mul_predCov_sub_bwdN_eq_fwdM`, `predCov_mul_bwdH_transpose_sub_bwdN_transpose`,
   `bwdInnovCov_eq_fwdL`, `bwdInnovCov_eq_scInnovCov`, `bwdGain_eq_fwdGain`, `bwdGain_eq_scSubGain`,
   `bwdStateUpdate_eq_fwdStateUpdate`, `bwdStateUpdate_eq_scStateUpdate`, `bwdCovUpdate_eq_sub`,
   `bwdCovUpdate_eq_fwdCovUpdate`, `bwdCovUpdate_eq_scSubCovUpdate`,
   `bwdCovUpdate_predCov_eq_fwdCovUpdate`, `bwdCovUpdate_predCov_eq_scSubCovUpdate`,
   `posSemidef_bwdDskfSeqCov`, `bwdDskfSeqCov_eq_fwdDskfSeqCov`, `bwdDskfSeqCov_eq_scSeqCov`,
   `bwdDskfSeqState_eq_fwdDskfSeqState`, `bwdDskfSeqState_eq_scSeqState`.
3. **Coupled `Fin 2` Realization Witness**: `exists_coupled_fin_two_filter_realization`.

All theorems hold under standard Lean axioms.

## Source correspondence (`arXiv:2508.21260v2`)

- `sections/7_equivalence.tex`: `\label{sec:equivalence}`, `\label{eq:equivalentKalmanGain}`
  (`scInnovCov_eq_fwdL`,
  `scSubGain_eq_fwdGain`, `scStateUpdate_eq_fwdStateUpdate`); `\label{ssec:equivCovUpdate}`
  (`scSubCovUpdate_eq_quadGainLoss_fwd`, `scSubCovUpdate_eq_fwdCovUpdate`) and inductive multi-step
  equivalence (`scSeqCov_eq_fwdDskfSeqCov`, `scSeqState_eq_fwdDskfSeqState`).
- `sections/11_appendix.tex`: `\label{eq:kalmanGainEquiv_Mcoeff_1}`,
  `\label{eq:fwdBwdKalmanGainsEqual}`
  (`predCov_mul_bwdH_transpose_sub_bwdN_transpose`, `bwdInnovCov_eq_fwdL`, `bwdGain_eq_fwdGain`)
  and backward/forward covariance update equivalence (`bwdCovUpdate_eq_sub`,
  `bwdCovUpdate_eq_fwdCovUpdate`).

## Formalization Notes

- `sections/11_appendix.tex:102,108,123,132,148,153`: the Appendix writes
  `\mathcal{H}_k P_k^- - \mathcal{N}_k = \mathcal{M}_k^T` and `P_k^+ = P_k^- - K \mathcal{M}_k^T`.
  Because `\mathcal{H}_k`, `\mathcal{N}_k`, and `\mathcal{M}_k` are `nz × nx` matrices while
  `K` is `nx × nz`, the true identity is `bwdH Hprev Hcur Φinv * predCov Φ S Pprev -
  bwdN Hprev Φinv S = fwdM Hprev Hcur Φ Pprev (predCov Φ S Pprev)` (without the transpose on
  `\mathcal{M}_k`), and the true covariance update is `P_k^- - K \mathcal{M}_k`. This module
  formalizes the repaired identity `bwdH_mul_predCov_sub_bwdN_eq_fwdM` and the resulting exact
  filter equivalences.
-/

public section

namespace Papers.arxiv_2508_21260

open Matrix MeasureTheory ProbabilityTheory

private lemma isSymm_procNoiseCov {nx nw : Type*} [Fintype nw] (G : Matrix nx nw ℝ)
    {Q : Matrix nw nw ℝ} (hQ : Q.IsSymm) : (procNoiseCov G Q).IsSymm := by
  rw [procNoiseCov_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hQ.eq, Matrix.mul_assoc]

private lemma posSemidef_procNoiseCov {nx nw : Type*} [Finite nx] [Fintype nw] (G : Matrix nx nw ℝ)
    {Q : Matrix nw nw ℝ} (hQ : Q.PosSemidef) : (procNoiseCov G Q).PosSemidef := by
  rw [procNoiseCov_def]
  exact hQ.mul_mul_conjTranspose_same G

private lemma isSymm_predCov {nx : Type*} [Fintype nx] (Φ : Matrix nx nx ℝ)
    {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.IsSymm) (hS : S.IsSymm) :
    (predCov Φ S Pprev).IsSymm := by
  rw [predCov_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hPprev.eq, hS.eq, Matrix.mul_assoc]

/-! ### 1. Stochastic Cloning vs. Forward-Time DSKF (Section 7) -/

section SCAndForwardDSKF

variable {nx nu nw nz : Type*}

/-- Equality of the stochastic cloning and forward-time DSKF innovation covariances. -/
theorem scInnovCov_eq_fwdL [Fintype nx] (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (Φ Pprev Ppred : Matrix nx nx ℝ) :
    scInnovCov Hprev Hcur R Φ Pprev Ppred = fwdL Hprev Hcur R Φ Pprev Ppred :=
  (fwdL_eq_scInnovCov Hprev Hcur R Φ Pprev Ppred).symm

/-- Equality of the reduced stochastic cloning Kalman gain and the forward-time DSKF Kalman gain
(Section 7.1, Eq. (34)). -/
theorem scSubGain_eq_fwdGain [Fintype nx] [Fintype nz] [DecidableEq nx] [DecidableEq nz]
    (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (Φ : Matrix nx nx ℝ)
    {Pprev Ppred : Matrix nx nx ℝ} (hPprev : Pprev.IsSymm) (hPpred : Ppred.IsSymm) :
    scSubGain Hprev Hcur R Φ Pprev Ppred = fwdGain Hprev Hcur R Φ Pprev Ppred := by
  rw [scSubGain_def, scAugGain_def, kalmanFilterGain_eq_mul_inv_kalmanInnovCov,
    ← scInnovCov_def, scInnovCov_eq_fwdL, fwdGain_def, ← Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc, scExtractProj_def, scAugPredCov_def, scAugMeasMat_def,
    Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
    fwdM_def, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hPprev.eq, hPpred.eq]
  simp only [Matrix.zero_mul, Matrix.one_mul, zero_add, Matrix.mul_assoc]
  abel

/-- Equality of the reduced stochastic cloning state update and the forward-time DSKF state
update (Section 7.1). -/
theorem scStateUpdate_eq_fwdStateUpdate [Fintype nx] [Fintype nu] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (Φ : Matrix nx nx ℝ)
    {Pprev Ppred : Matrix nx nx ℝ} (hPprev : Pprev.IsSymm) (hPpred : Ppred.IsSymm)
    (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ) (xhatPrev : nx → ℝ) :
    scStateUpdate Hprev Hcur R Φ Pprev Ppred y xhatPrev (predState Φ B u xhatPrev) =
      fwdStateUpdate Hprev Hcur R Φ Pprev Ppred B u y xhatPrev := by
  rw [scStateUpdate_def, fwdStateUpdate_def,
    scSubGain_eq_fwdGain Hprev Hcur R Φ hPprev hPpred, ← fwdInnov_eq_scInnov]

/-- Quadratic-loss factorization of the reduced stochastic cloning covariance update in terms of
`fwdM` and `fwdL` for any candidate gain `K` (Section 7.2, Eq. (39)). -/
theorem scSubCovUpdate_eq_quadGainLoss_fwd [Fintype nx] [Fintype nz] [DecidableEq nx]
    (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (Φ : Matrix nx nx ℝ)
    {Pprev Ppred : Matrix nx nx ℝ} (hPprev : Pprev.IsSymm) (hPpred : Ppred.IsSymm)
    (K : Matrix nx nz ℝ) :
    (scExtractProj nx - K * scAugMeasMat Hprev Hcur) * scAugPredCov Φ Pprev Ppred *
        (scExtractProj nx - K * scAugMeasMat Hprev Hcur)ᵀ + K * R * Kᵀ =
      quadGainLoss Ppred (fwdM Hprev Hcur Φ Pprev Ppred)
        (fwdL Hprev Hcur R Φ Pprev Ppred) K := by
  let U := scExtractProj nx
  let Haug := scAugMeasMat Hprev Hcur
  let Paug := scAugPredCov Φ Pprev Ppred
  have hUU : U * Paug * Uᵀ = Ppred := by
    dsimp [U, Paug]
    rw [scExtractProj_def, scAugPredCov_def, Matrix.fromCols_mul_fromBlocks,
      Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
    simp
  have hUH : U * Paug * Haugᵀ = (fwdM Hprev Hcur Φ Pprev Ppred)ᵀ := by
    dsimp [U, Paug, Haug]
    rw [scExtractProj_def, scAugPredCov_def, scAugMeasMat_def,
      Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
      fwdM_def, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hPprev.eq, hPpred.eq]
    simp only [Matrix.zero_mul, Matrix.one_mul, zero_add, Matrix.mul_assoc]
    abel
  have hHU : Haug * Paug * Uᵀ = fwdM Hprev Hcur Φ Pprev Ppred := by
    dsimp [U, Paug, Haug]
    rw [scAugMeasMat_def, scAugPredCov_def, scExtractProj_def,
      Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
      fwdM_def]
    simp only [Matrix.transpose_zero, Matrix.transpose_one, Matrix.mul_zero, Matrix.mul_one,
      zero_add, Matrix.mul_assoc]
    abel
  have hHH : Haug * Paug * Haugᵀ + R = fwdL Hprev Hcur R Φ Pprev Ppred := by
    dsimp [Haug, Paug]
    rw [← kalmanInnovCov_def, ← scInnovCov_def, scInnovCov_eq_fwdL]
  have ha1 : K * Haug * Paug * (Haugᵀ * Kᵀ) = K * (Haug * Paug * Haugᵀ) * Kᵀ := by
    simp only [Matrix.mul_assoc]
  have ha2 : K * Haug * Paug * Uᵀ = K * (Haug * Paug * Uᵀ) := by
    simp only [Matrix.mul_assoc]
  have ha3 : U * Paug * (Haugᵀ * Kᵀ) = (U * Paug * Haugᵀ) * Kᵀ := by
    simp only [Matrix.mul_assoc]
  change (U - K * Haug) * Paug * (U - K * Haug)ᵀ + K * R * Kᵀ =
    quadGainLoss Ppred (fwdM Hprev Hcur Φ Pprev Ppred) (fwdL Hprev Hcur R Φ Pprev Ppred) K
  rw [Matrix.transpose_sub, Matrix.transpose_mul]
  simp only [Matrix.sub_mul, Matrix.mul_sub]
  rw [ha1, ha2, ha3, hUU, hUH, hHU, ← hHH, quadGainLoss_def, Matrix.mul_add, Matrix.add_mul]
  abel

/-- Equality of the reduced stochastic cloning covariance update and the forward-time DSKF
covariance update under symmetry and invertibility of `fwdL` (Section 7.2, Eq. (42)). -/
theorem scSubCovUpdate_eq_fwdCovUpdate [Fintype nx] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} (Φ : Matrix nx nx ℝ)
    {Pprev Ppred : Matrix nx nx ℝ} (hPprev : Pprev.IsSymm) (hPpred : Ppred.IsSymm)
    (hR : R.IsSymm) (hLu : IsUnit (fwdL Hprev Hcur R Φ Pprev Ppred)) :
    scSubCovUpdate Hprev Hcur R Φ Pprev Ppred =
      fwdCovUpdate Hprev Hcur R Φ Pprev Ppred := by
  rw [scSubCovUpdate_def, scSubCovUpdate_eq_quadGainLoss_fwd Hprev Hcur R Φ hPprev hPpred,
    scSubGain_eq_fwdGain Hprev Hcur R Φ hPprev hPpred, fwdGain_def,
    quadGainLoss_opt Ppred _ (isSymm_fwdL Hprev Hcur Φ hPprev hPpred hR) hLu,
    ← fwdCovUpdateQuad_def, fwdCovUpdateQuad_eq_fwdCovUpdate]

/-- Positive-semidefinite/positive-definite specialization of `scSubCovUpdate_eq_fwdCovUpdate`
at `predCov Φ S Pprev`. -/
theorem scSubCovUpdate_predCov_eq_fwdCovUpdate [Fintype nx] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} (Φ : Matrix nx nx ℝ)
    {Pprev S : Matrix nx nx ℝ} (hPprev : Pprev.PosSemidef) (hS : S.PosSemidef) (hR : R.PosDef) :
    scSubCovUpdate Hprev Hcur R Φ Pprev (predCov Φ S Pprev) =
      fwdCovUpdate Hprev Hcur R Φ Pprev (predCov Φ S Pprev) :=
  scSubCovUpdate_eq_fwdCovUpdate Hprev Hcur Φ hPprev.isHermitian.isSymm
    (isSymm_predCov Φ hPprev.isHermitian.isSymm hS.isHermitian.isSymm) hR.isHermitian.isSymm
    (isUnit_fwdL Hprev Hcur Φ hPprev hS hR)

/-- Positive semidefiniteness of every step of `scSeqCov` under `IsWellPosedStateSpaceCov`. -/
theorem posSemidef_scSeqCov [Fintype nx] [Fintype nw] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] (P₀ : Matrix nx nx ℝ) (Φ : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Q : ℕ → Matrix nw nw ℝ) (Hprev Hcur : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (hCov : IsWellPosedStateSpaceCov P₀ Q R) (k : ℕ) :
    (scSeqCov P₀ Φ G Q Hprev Hcur R k).PosSemidef := by
  induction k with
  | zero => rw [scSeqCov_zero]; exact hCov.1
  | succ k ih =>
    rw [scSeqCov_succ]
    exact posSemidef_scSubCovUpdate (Hprev k) (Hcur k) (Φ k) ih
      (posSemidef_procNoiseCov (G k) (hCov.2.1 k)) (hCov.2.2 k).posSemidef

/-- Inductive multi-step covariance equivalence between stochastic cloning and the forward-time
DSKF (Section 7). -/
theorem scSeqCov_eq_fwdDskfSeqCov [Fintype nx] [Fintype nw] [Fintype nz] [DecidableEq nx]
    [DecidableEq nz] (P₀ : Matrix nx nx ℝ) (Φ : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Q : ℕ → Matrix nw nw ℝ) (Hprev Hcur : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (hCov : IsWellPosedStateSpaceCov P₀ Q R) (k : ℕ) :
    scSeqCov P₀ Φ G Q Hprev Hcur R k = fwdDskfSeqCov P₀ Φ G Q Hprev Hcur R k := by
  induction k with
  | zero => rw [scSeqCov_zero, fwdDskfSeqCov_zero]
  | succ k ih =>
    have hP := posSemidef_scSeqCov P₀ Φ G Q Hprev Hcur R hCov k
    rw [scSeqCov_succ, fwdDskfSeqCov_succ,
      scSubCovUpdate_predCov_eq_fwdCovUpdate (Hprev k) (Hcur k) (Φ k) hP
        (posSemidef_procNoiseCov (G k) (hCov.2.1 k)) (hCov.2.2 k),
      ih]

/-- Positive semidefiniteness of every step of `fwdDskfSeqCov` under `IsWellPosedStateSpaceCov`. -/
theorem posSemidef_fwdDskfSeqCov [Fintype nx] [Fintype nw] [Fintype nz]
    [DecidableEq nz] (P₀ : Matrix nx nx ℝ) (Φ : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Q : ℕ → Matrix nw nw ℝ) (Hprev Hcur : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (hCov : IsWellPosedStateSpaceCov P₀ Q R) (k : ℕ) :
    (fwdDskfSeqCov P₀ Φ G Q Hprev Hcur R k).PosSemidef := by
  classical
  rw [← scSeqCov_eq_fwdDskfSeqCov P₀ Φ G Q Hprev Hcur R hCov k]
  exact posSemidef_scSeqCov P₀ Φ G Q Hprev Hcur R hCov k

/-- Inductive multi-step state estimate equivalence between stochastic cloning and the forward-time
DSKF (Section 7). -/
theorem scSeqState_eq_fwdDskfSeqState [Fintype nx] [Fintype nu] [Fintype nw] [Fintype nz]
    [DecidableEq nx] [DecidableEq nz] (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (Φ : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Q : ℕ → Matrix nw nw ℝ) (Hprev Hcur : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (y : ℕ → nz → ℝ) (hCov : IsWellPosedStateSpaceCov P₀ Q R)
    (k : ℕ) :
    scSeqState x₀ P₀ Φ B u G Q Hprev Hcur R y k =
      fwdDskfSeqState x₀ P₀ Φ B u G Q Hprev Hcur R y k := by
  induction k with
  | zero => rw [scSeqState_zero, fwdDskfSeqState_zero]
  | succ k ih =>
    have hP := (posSemidef_scSeqCov P₀ Φ G Q Hprev Hcur R hCov k).isHermitian.isSymm
    have hS := isSymm_procNoiseCov (G k) (hCov.2.1 k).isHermitian.isSymm
    have hPred := isSymm_predCov (Φ k) hP hS
    rw [scSeqState_succ, fwdDskfSeqState_succ,
      scStateUpdate_eq_fwdStateUpdate (Hprev k) (Hcur k) (R k) (Φ k) hP hPred,
      scSeqCov_eq_fwdDskfSeqCov P₀ Φ G Q Hprev Hcur R hCov k, ih]

end SCAndForwardDSKF

/-! ### 2. Backward-Time DSKF vs. Forward-Time DSKF and SC (Section 11 Appendix) -/

section BackwardAndForwardDSKF

variable {nx nu nw nz : Type*} [Fintype nx] [DecidableEq nx]

/-- Repaired Appendix cross-covariance identity `bwdH * predCov - bwdN = fwdM` under
`Φinv * Φ = 1` (correcting the transpose typo `\mathcal{M}_k^T` in Section 11 Appendix). -/
theorem bwdH_mul_predCov_sub_bwdN_eq_fwdM (Hprev Hcur : Matrix nz nx ℝ)
    (Φ Φinv : Matrix nx nx ℝ) (hInv : Φinv * Φ = 1) (S Pprev : Matrix nx nx ℝ) :
    bwdH Hprev Hcur Φinv * predCov Φ S Pprev - bwdN Hprev Φinv S =
      fwdM Hprev Hcur Φ Pprev (predCov Φ S Pprev) := by
  have h1 : bwdJ Hprev Φinv * (Φ * Pprev * Φᵀ) = Hprev * Pprev * Φᵀ := by
    rw [bwdJ_def, Matrix.mul_assoc, ← Matrix.mul_assoc Φinv (Φ * Pprev) Φᵀ,
      ← Matrix.mul_assoc Φinv Φ Pprev, hInv, Matrix.one_mul, ← Matrix.mul_assoc]
  rw [bwdH_def, bwdN_def, fwdM_def, predCov_def, Matrix.add_mul, Matrix.mul_add, h1]
  abel

/-- Transposed Appendix numerator identity `predCov * bwdHᵀ - bwdNᵀ = fwdMᵀ` under symmetry of
`Pprev` and `S` and `Φinv * Φ = 1`. -/
theorem predCov_mul_bwdH_transpose_sub_bwdN_transpose (Hprev Hcur : Matrix nz nx ℝ)
    (Φ Φinv : Matrix nx nx ℝ) (hInv : Φinv * Φ = 1) {S Pprev : Matrix nx nx ℝ}
    (hPprev : Pprev.IsSymm) (hS : S.IsSymm) :
    predCov Φ S Pprev * (bwdH Hprev Hcur Φinv)ᵀ - (bwdN Hprev Φinv S)ᵀ =
      (fwdM Hprev Hcur Φ Pprev (predCov Φ S Pprev))ᵀ := by
  have hEq := congr_arg Matrix.transpose
    (bwdH_mul_predCov_sub_bwdN_eq_fwdM Hprev Hcur Φ Φinv hInv S Pprev)
  rw [Matrix.transpose_sub, Matrix.transpose_mul,
    (isSymm_predCov Φ hPprev hS).eq] at hEq
  exact hEq

/-- Equality of backward-time and forward-time DSKF innovation covariances at `predCov Φ S Pprev`
under symmetry of `S` and `Φinv * Φ = 1`. -/
theorem bwdInnovCov_eq_fwdL (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (Φ Φinv : Matrix nx nx ℝ) (hInv : Φinv * Φ = 1) {S : Matrix nx nx ℝ} (hS : S.IsSymm)
    (Pprev : Matrix nx nx ℝ) :
    bwdInnovCov Hprev Hcur R Φinv S (predCov Φ S Pprev) =
      fwdL Hprev Hcur R Φ Pprev (predCov Φ S Pprev) := by
  have hHF : bwdH Hprev Hcur Φinv * Φ = Hprev + Hcur * Φ := by
    rw [bwdH_def, bwdJ_def, Matrix.add_mul, Matrix.mul_assoc, hInv, Matrix.mul_one]
  rw [bwdInnovCov_eq_sum Hprev Hcur R Φ Φinv hS Pprev, hHF,
    add_comm ((Hprev + Hcur * Φ) * Pprev * (Hprev + Hcur * Φ)ᵀ) (Hcur * S * Hcurᵀ),
    ← fwdLRaw_def, fwdLRaw_eq_fwdL]

/-- Equality of `bwdInnovCov` and `scInnovCov` at `predCov Φ S Pprev`. -/
theorem bwdInnovCov_eq_scInnovCov (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (Φ Φinv : Matrix nx nx ℝ) (hInv : Φinv * Φ = 1) {S : Matrix nx nx ℝ} (hS : S.IsSymm)
    (Pprev : Matrix nx nx ℝ) :
    bwdInnovCov Hprev Hcur R Φinv S (predCov Φ S Pprev) =
      scInnovCov Hprev Hcur R Φ Pprev (predCov Φ S Pprev) :=
  (bwdInnovCov_eq_fwdL Hprev Hcur R Φ Φinv hInv hS Pprev).trans
    (fwdL_eq_scInnovCov Hprev Hcur R Φ Pprev (predCov Φ S Pprev))

/-- Equality of backward-time and forward-time DSKF Kalman gains (Section 11 Appendix). -/
theorem bwdGain_eq_fwdGain [Fintype nz] [DecidableEq nz] (Hprev Hcur : Matrix nz nx ℝ)
    (R : Matrix nz nz ℝ) (Φ Φinv : Matrix nx nx ℝ) (hInv : Φinv * Φ = 1)
    {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.IsSymm) (hS : S.IsSymm) :
    bwdGain Hprev Hcur R Φinv S (predCov Φ S Pprev) =
      fwdGain Hprev Hcur R Φ Pprev (predCov Φ S Pprev) := by
  rw [bwdGain_def, fwdGain_def,
    predCov_mul_bwdH_transpose_sub_bwdN_transpose Hprev Hcur Φ Φinv hInv hPprev hS,
    bwdInnovCov_eq_fwdL Hprev Hcur R Φ Φinv hInv hS Pprev]

/-- Equality of backward-time DSKF and reduced stochastic cloning Kalman gains. -/
theorem bwdGain_eq_scSubGain [Fintype nz] [DecidableEq nz]
    (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (Φ Φinv : Matrix nx nx ℝ)
    (hInv : Φinv * Φ = 1) {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.IsSymm) (hS : S.IsSymm) :
    bwdGain Hprev Hcur R Φinv S (predCov Φ S Pprev) =
      scSubGain Hprev Hcur R Φ Pprev (predCov Φ S Pprev) :=
  (bwdGain_eq_fwdGain Hprev Hcur R Φ Φinv hInv hPprev hS).trans
    (scSubGain_eq_fwdGain Hprev Hcur R Φ hPprev (isSymm_predCov Φ hPprev hS)).symm

/-- Equality of backward-time and forward-time DSKF state updates (Section 11 Appendix). -/
theorem bwdStateUpdate_eq_fwdStateUpdate [Fintype nu] [Fintype nz]
    [DecidableEq nz] (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (Φ Φinv : Matrix nx nx ℝ) (hInv : Φinv * Φ = 1) {S Pprev : Matrix nx nx ℝ}
    (hPprev : Pprev.IsSymm) (hS : S.IsSymm) (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ)
    (xhatPrev : nx → ℝ) :
    bwdStateUpdate Hprev Hcur R Φinv S (predCov Φ S Pprev) B u y (predState Φ B u xhatPrev) =
      fwdStateUpdate Hprev Hcur R Φ Pprev (predCov Φ S Pprev) B u y xhatPrev := by
  rw [bwdStateUpdate_def, fwdStateUpdate_def,
    bwdGain_eq_fwdGain Hprev Hcur R Φ Φinv hInv hPprev hS,
    bwdInnov_eq_fwdInnov Hprev Hcur Φ Φinv hInv]

/-- Equality of backward-time DSKF and reduced stochastic cloning state updates. -/
theorem bwdStateUpdate_eq_scStateUpdate [Fintype nu] [Fintype nz]
    [DecidableEq nz] (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (Φ Φinv : Matrix nx nx ℝ) (hInv : Φinv * Φ = 1) {S Pprev : Matrix nx nx ℝ}
    (hPprev : Pprev.IsSymm) (hS : S.IsSymm) (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ)
    (xhatPrev : nx → ℝ) :
    bwdStateUpdate Hprev Hcur R Φinv S (predCov Φ S Pprev) B u y (predState Φ B u xhatPrev) =
      scStateUpdate Hprev Hcur R Φ Pprev (predCov Φ S Pprev) y xhatPrev
        (predState Φ B u xhatPrev) :=
  (bwdStateUpdate_eq_fwdStateUpdate Hprev Hcur R Φ Φinv hInv hPprev hS B u y xhatPrev).trans
    (scStateUpdate_eq_fwdStateUpdate Hprev Hcur R Φ hPprev
      (isSymm_predCov Φ hPprev hS) B u y xhatPrev).symm

/-- Simplified subtraction form of `bwdCovUpdate` under symmetry and innovation invertibility
(Section 11 Appendix). -/
theorem bwdCovUpdate_eq_sub [Fintype nz] [DecidableEq nz]
    (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} (Φinv : Matrix nx nx ℝ)
    {S Ppred : Matrix nx nx ℝ} (hPpred : Ppred.IsSymm) (hS : S.IsSymm) (hR : R.IsSymm)
    (hU : IsUnit (bwdInnovCov Hprev Hcur R Φinv S Ppred)) :
    bwdCovUpdate Hprev Hcur R Φinv S Ppred =
      Ppred - bwdGain Hprev Hcur R Φinv S Ppred *
        (bwdH Hprev Hcur Φinv * Ppred - bwdN Hprev Φinv S) := by
  rw [bwdCovUpdate_eq_kalmanCorrMeasUpdateCov Hprev Hcur Φinv hPpred hS hR hU,
    kalmanCorrMeasUpdateCov_eq_sub, ← bwdGain_eq_kalmanCorrFilterGain,
    Matrix.transpose_neg, Matrix.transpose_transpose]
  simp only [← sub_eq_add_neg]

/-- Equality of backward-time and forward-time DSKF covariance updates under symmetry,
invertibility, and `Φinv * Φ = 1` (Section 11 Appendix). -/
theorem bwdCovUpdate_eq_fwdCovUpdate [Fintype nz] [DecidableEq nz]
    (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} (Φ Φinv : Matrix nx nx ℝ)
    (hInv : Φinv * Φ = 1) {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.IsSymm) (hS : S.IsSymm)
    (hR : R.IsSymm) (hU : IsUnit (bwdInnovCov Hprev Hcur R Φinv S (predCov Φ S Pprev))) :
    bwdCovUpdate Hprev Hcur R Φinv S (predCov Φ S Pprev) =
      fwdCovUpdate Hprev Hcur R Φ Pprev (predCov Φ S Pprev) := by
  rw [bwdCovUpdate_eq_sub Hprev Hcur Φinv (isSymm_predCov Φ hPprev hS) hS hR hU,
    bwdGain_eq_fwdGain Hprev Hcur R Φ Φinv hInv hPprev hS,
    bwdH_mul_predCov_sub_bwdN_eq_fwdM Hprev Hcur Φ Φinv hInv S Pprev,
    ← fwdCovUpdate_def]

/-- Equality of backward-time DSKF and reduced stochastic cloning covariance updates under
symmetry, invertibility, and `Φinv * Φ = 1`. -/
theorem bwdCovUpdate_eq_scSubCovUpdate [Fintype nz] [DecidableEq nz]
    (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} (Φ Φinv : Matrix nx nx ℝ)
    (hInv : Φinv * Φ = 1) {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.IsSymm) (hS : S.IsSymm)
    (hR : R.IsSymm) (hU : IsUnit (bwdInnovCov Hprev Hcur R Φinv S (predCov Φ S Pprev))) :
    bwdCovUpdate Hprev Hcur R Φinv S (predCov Φ S Pprev) =
      scSubCovUpdate Hprev Hcur R Φ Pprev (predCov Φ S Pprev) := by
  have hLfwd : IsUnit (fwdL Hprev Hcur R Φ Pprev (predCov Φ S Pprev)) := by
    rwa [← bwdInnovCov_eq_fwdL Hprev Hcur R Φ Φinv hInv hS Pprev]
  exact (bwdCovUpdate_eq_fwdCovUpdate Hprev Hcur Φ Φinv hInv hPprev hS hR hU).trans
    (scSubCovUpdate_eq_fwdCovUpdate Hprev Hcur Φ hPprev
      (isSymm_predCov Φ hPprev hS) hR hLfwd).symm

/-- Positive-semidefinite/positive-definite specialization of `bwdCovUpdate_eq_fwdCovUpdate`. -/
theorem bwdCovUpdate_predCov_eq_fwdCovUpdate [Fintype nz] [DecidableEq nz]
    (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} (Φ Φinv : Matrix nx nx ℝ)
    (hInv : Φinv * Φ = 1) {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.PosSemidef)
    (hS : S.PosSemidef) (hR : R.PosDef) :
    bwdCovUpdate Hprev Hcur R Φinv S (predCov Φ S Pprev) =
      fwdCovUpdate Hprev Hcur R Φ Pprev (predCov Φ S Pprev) :=
  bwdCovUpdate_eq_fwdCovUpdate Hprev Hcur Φ Φinv hInv hPprev.isHermitian.isSymm
    hS.isHermitian.isSymm hR.isHermitian.isSymm
    (isUnit_bwdInnovCov Hprev Hcur Φ Φinv hPprev hS hR)

/-- Positive-semidefinite/positive-definite specialization of `bwdCovUpdate_eq_scSubCovUpdate`. -/
theorem bwdCovUpdate_predCov_eq_scSubCovUpdate [Fintype nz] [DecidableEq nz]
    (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} (Φ Φinv : Matrix nx nx ℝ)
    (hInv : Φinv * Φ = 1) {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.PosSemidef)
    (hS : S.PosSemidef) (hR : R.PosDef) :
    bwdCovUpdate Hprev Hcur R Φinv S (predCov Φ S Pprev) =
      scSubCovUpdate Hprev Hcur R Φ Pprev (predCov Φ S Pprev) :=
  bwdCovUpdate_eq_scSubCovUpdate Hprev Hcur Φ Φinv hInv hPprev.isHermitian.isSymm
    hS.isHermitian.isSymm hR.isHermitian.isSymm
    (isUnit_bwdInnovCov Hprev Hcur Φ Φinv hPprev hS hR)

/-- Positive semidefiniteness of every step of `bwdDskfSeqCov` under `IsWellPosedStateSpaceCov`. -/
theorem posSemidef_bwdDskfSeqCov [Fintype nw] [Fintype nz] [DecidableEq nz]
    (P₀ : Matrix nx nx ℝ) (Φ Φinv : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
    (Q : ℕ → Matrix nw nw ℝ) (Hprev Hcur : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ)
    (hCov : IsWellPosedStateSpaceCov P₀ Q R) (k : ℕ) :
    (bwdDskfSeqCov P₀ Φ Φinv G Q Hprev Hcur R k).PosSemidef := by
  induction k with
  | zero => rw [bwdDskfSeqCov_zero]; exact hCov.1
  | succ k ih =>
    rw [bwdDskfSeqCov_succ]
    exact posSemidef_bwdCovUpdate (Hprev k) (Hcur k) (Φ k) (Φinv k) ih
      (posSemidef_procNoiseCov (G k) (hCov.2.1 k)) (hCov.2.2 k)

/-- Inductive multi-step covariance equivalence between backward-time and forward-time DSKF. -/
theorem bwdDskfSeqCov_eq_fwdDskfSeqCov [Fintype nw] [Fintype nz]
    [DecidableEq nz] (P₀ : Matrix nx nx ℝ) (Φ Φinv : ℕ → Matrix nx nx ℝ)
    (hInv : ∀ k, Φinv k * Φ k = 1) (G : ℕ → Matrix nx nw ℝ) (Q : ℕ → Matrix nw nw ℝ)
    (Hprev Hcur : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ)
    (hCov : IsWellPosedStateSpaceCov P₀ Q R) (k : ℕ) :
    bwdDskfSeqCov P₀ Φ Φinv G Q Hprev Hcur R k = fwdDskfSeqCov P₀ Φ G Q Hprev Hcur R k := by
  induction k with
  | zero => rw [bwdDskfSeqCov_zero, fwdDskfSeqCov_zero]
  | succ k ih =>
    have hP := posSemidef_bwdDskfSeqCov P₀ Φ Φinv G Q Hprev Hcur R hCov k
    rw [bwdDskfSeqCov_succ, fwdDskfSeqCov_succ,
      bwdCovUpdate_predCov_eq_fwdCovUpdate (Hprev k) (Hcur k) (Φ k) (Φinv k) (hInv k) hP
        (posSemidef_procNoiseCov (G k) (hCov.2.1 k)) (hCov.2.2 k),
      ih]

/-- Inductive multi-step covariance equivalence between backward-time DSKF and stochastic
cloning. -/
theorem bwdDskfSeqCov_eq_scSeqCov [Fintype nw] [Fintype nz] [DecidableEq nz]
    (P₀ : Matrix nx nx ℝ) (Φ Φinv : ℕ → Matrix nx nx ℝ) (hInv : ∀ k, Φinv k * Φ k = 1)
    (G : ℕ → Matrix nx nw ℝ) (Q : ℕ → Matrix nw nw ℝ) (Hprev Hcur : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (hCov : IsWellPosedStateSpaceCov P₀ Q R) (k : ℕ) :
    bwdDskfSeqCov P₀ Φ Φinv G Q Hprev Hcur R k = scSeqCov P₀ Φ G Q Hprev Hcur R k :=
  (bwdDskfSeqCov_eq_fwdDskfSeqCov P₀ Φ Φinv hInv G Q Hprev Hcur R hCov k).trans
    (scSeqCov_eq_fwdDskfSeqCov P₀ Φ G Q Hprev Hcur R hCov k).symm

/-- Inductive multi-step state estimate equivalence between backward-time and forward-time DSKF. -/
theorem bwdDskfSeqState_eq_fwdDskfSeqState [Fintype nu] [Fintype nw] [Fintype nz]
    [DecidableEq nz] (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ)
    (Φ Φinv : ℕ → Matrix nx nx ℝ) (hInv : ∀ k, Φinv k * Φ k = 1) (B : ℕ → Matrix nx nu ℝ)
    (u : ℕ → nu → ℝ) (G : ℕ → Matrix nx nw ℝ) (Q : ℕ → Matrix nw nw ℝ)
    (Hprev Hcur : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ) (y : ℕ → nz → ℝ)
    (hCov : IsWellPosedStateSpaceCov P₀ Q R) (k : ℕ) :
    bwdDskfSeqState x₀ P₀ Φ Φinv B u G Q Hprev Hcur R y k =
      fwdDskfSeqState x₀ P₀ Φ B u G Q Hprev Hcur R y k := by
  induction k with
  | zero => rw [bwdDskfSeqState_zero, fwdDskfSeqState_zero]
  | succ k ih =>
    have hP := (posSemidef_bwdDskfSeqCov P₀ Φ Φinv G Q Hprev Hcur R hCov k).isHermitian.isSymm
    have hS := isSymm_procNoiseCov (G k) (hCov.2.1 k).isHermitian.isSymm
    rw [bwdDskfSeqState_succ, fwdDskfSeqState_succ,
      bwdStateUpdate_eq_fwdStateUpdate (Hprev k) (Hcur k) (R k) (Φ k) (Φinv k) (hInv k) hP hS,
      bwdDskfSeqCov_eq_fwdDskfSeqCov P₀ Φ Φinv hInv G Q Hprev Hcur R hCov k, ih]

/-- Inductive multi-step state estimate equivalence between backward-time DSKF and stochastic
cloning. -/
theorem bwdDskfSeqState_eq_scSeqState [Fintype nu] [Fintype nw] [Fintype nz]
    [DecidableEq nz] (x₀ : nx → ℝ) (P₀ : Matrix nx nx ℝ) (Φ Φinv : ℕ → Matrix nx nx ℝ)
    (hInv : ∀ k, Φinv k * Φ k = 1) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Q : ℕ → Matrix nw nw ℝ) (Hprev Hcur : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (y : ℕ → nz → ℝ) (hCov : IsWellPosedStateSpaceCov P₀ Q R)
    (k : ℕ) :
    bwdDskfSeqState x₀ P₀ Φ Φinv B u G Q Hprev Hcur R y k =
      scSeqState x₀ P₀ Φ B u G Q Hprev Hcur R y k :=
  (bwdDskfSeqState_eq_fwdDskfSeqState x₀ P₀ Φ Φinv hInv B u G Q Hprev Hcur R y hCov k).trans
    (scSeqState_eq_fwdDskfSeqState x₀ P₀ Φ B u G Q Hprev Hcur R y hCov k).symm

end BackwardAndForwardDSKF

/-! ### 3. Coupled `Fin 2` Joint Realization & Three-Filter Equivalence Witness -/

section FinTwoWitness

private def coupledCov₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1

private lemma isSymm_coupledCov₂ : coupledCov₂.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coupledCov₂]

private lemma posDef_coupledCov₂ : coupledCov₂.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isSymm_coupledCov₂, fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hquad : star x ⬝ᵥ coupledCov₂ *ᵥ x = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, coupledCov₂,
      Matrix.of_apply, Fin.isValue]
    norm_num; ring
  rw [hquad]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]

private def coupledUpperOne : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1

private def coupledUpperOneInv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => -1 | 1, 0 => 0 | 1, 1 => 1

private def coupledUpperTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1

private def coupledUpperThree : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 0 | 1, 1 => 1

private lemma ne_zero_of_offDiag_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M 0 1 ≠ 0) :
    M ≠ 0 := fun h0 ↦ h (by simpa using congr_fun (congr_fun h0 0) 1)

private lemma ne_one_of_offDiag_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M 0 1 ≠ 0) :
    M ≠ 1 := fun h1 ↦ h (by simpa using congr_fun (congr_fun h1 0) 1)

private lemma coupled_bwdGain_ne_kalman :
    bwdGain coupledUpperOne coupledUpperThree coupledCov₂ coupledUpperOneInv
        (procNoiseCov coupledUpperOne coupledCov₂)
        (predCov coupledUpperOne (procNoiseCov coupledUpperOne coupledCov₂) coupledCov₂) ≠
      kalmanFilterGain coupledUpperThree coupledCov₂
        (predCov coupledUpperOne (procNoiseCov coupledUpperOne coupledCov₂) coupledCov₂) := by
  intro hEq
  have hInv : coupledUpperOneInv * coupledUpperOne = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [coupledUpperOneInv, coupledUpperOne, Matrix.mul_apply, Fin.sum_univ_two]
  let S := procNoiseCov coupledUpperOne coupledCov₂
  let Ppred := predCov coupledUpperOne S coupledCov₂
  let K := bwdGain coupledUpperOne coupledUpperThree coupledCov₂ coupledUpperOneInv S Ppred
  have hL_unit : IsUnit (fwdL coupledUpperOne coupledUpperThree coupledCov₂
      coupledUpperOne coupledCov₂ Ppred) :=
    isUnit_fwdL coupledUpperOne coupledUpperThree coupledUpperOne
      posDef_coupledCov₂.posSemidef (posSemidef_procNoiseCov _ posDef_coupledCov₂.posSemidef)
      posDef_coupledCov₂
  have hK1 : K * fwdL coupledUpperOne coupledUpperThree coupledCov₂
      coupledUpperOne coupledCov₂ Ppred =
      (fwdM coupledUpperOne coupledUpperThree coupledUpperOne coupledCov₂ Ppred)ᵀ := by
    dsimp [K]
    rw [bwdGain_eq_fwdGain coupledUpperOne coupledUpperThree coupledCov₂ coupledUpperOne
        coupledUpperOneInv hInv isSymm_coupledCov₂
        (isSymm_procNoiseCov _ isSymm_coupledCov₂),
      fwdGain_def, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hL_unit), Matrix.mul_one]
  have hPpred_psd : Ppred.PosSemidef := by
    dsimp [Ppred, S]
    rw [predCov_eq_kalmanTimeUpdateCov]
    exact posSemidef_kalmanTimeUpdateCov coupledUpperOne coupledUpperOne
      posDef_coupledCov₂.posSemidef posDef_coupledCov₂.posSemidef
  have hK2 : K * kalmanInnovCov coupledUpperThree coupledCov₂ Ppred =
      Ppred * coupledUpperThreeᵀ := by
    rw [show K = kalmanFilterGain coupledUpperThree coupledCov₂ Ppred from hEq]
    exact kalmanFilterGain_mul_kalmanInnovCov coupledUpperThree
      (isUnit_kalmanInnovCov coupledUpperThree hPpred_psd posDef_coupledCov₂)
  have h10 := congr_fun (congr_fun hK1 0) 0
  have h11 := congr_fun (congr_fun hK1 0) 1
  have h20 := congr_fun (congr_fun hK2 0) 0
  simp only [S, Ppred, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two, fwdL_apply,
    fwdM_apply, kalmanInnovCov_apply, procNoiseCov_apply, predCov_apply, Matrix.transpose_apply,
    coupledUpperOne, coupledUpperThree, coupledCov₂, Matrix.of_apply, Fin.isValue] at h10 h11 h20
  norm_num at h10 h11 h20
  linarith

private lemma coupled_scSeqCov_one_ne_P₀ :
    scSeqCov coupledCov₂ (fun _ ↦ coupledUpperOne) (fun _ ↦ coupledUpperOne)
        (fun _ ↦ coupledCov₂) (fun _ ↦ coupledUpperOne) (fun _ ↦ coupledUpperThree)
        (fun _ ↦ coupledCov₂) 1 ≠ coupledCov₂ := by
  intro hEq
  have hWell : IsWellPosedStateSpaceCov coupledCov₂ (fun _ : ℕ ↦ coupledCov₂)
      (fun _ : ℕ ↦ coupledCov₂) :=
    ⟨posDef_coupledCov₂.posSemidef, fun _ ↦ posDef_coupledCov₂.posSemidef,
      fun _ ↦ posDef_coupledCov₂⟩
  let S := procNoiseCov coupledUpperOne coupledCov₂
  let Ppred := predCov coupledUpperOne S coupledCov₂
  let K := fwdGain coupledUpperOne coupledUpperThree coupledCov₂ coupledUpperOne
    coupledCov₂ Ppred
  have hP0 : K * fwdM coupledUpperOne coupledUpperThree coupledUpperOne coupledCov₂ Ppred =
      Ppred - coupledCov₂ := by
    have hstep : scSeqCov coupledCov₂ (fun _ ↦ coupledUpperOne) (fun _ ↦ coupledUpperOne)
        (fun _ ↦ coupledCov₂) (fun _ ↦ coupledUpperOne) (fun _ ↦ coupledUpperThree)
        (fun _ ↦ coupledCov₂) 1 = fwdCovUpdate coupledUpperOne coupledUpperThree coupledCov₂
          coupledUpperOne coupledCov₂ Ppred := by
      rw [scSeqCov_eq_fwdDskfSeqCov _ _ _ _ _ _ _ hWell 1, fwdDskfSeqCov_succ,
        fwdDskfSeqCov_zero]
    rw [hstep, fwdCovUpdate_def] at hEq
    calc K * fwdM coupledUpperOne coupledUpperThree coupledUpperOne coupledCov₂ Ppred
        = Ppred - (Ppred - K * fwdM coupledUpperOne coupledUpperThree coupledUpperOne
            coupledCov₂ Ppred) := (sub_sub_cancel Ppred _).symm
      _ = Ppred - coupledCov₂ := by rw [hEq]
  have hL_unit : IsUnit (fwdL coupledUpperOne coupledUpperThree coupledCov₂
      coupledUpperOne coupledCov₂ Ppred) :=
    isUnit_fwdL coupledUpperOne coupledUpperThree coupledUpperOne
      posDef_coupledCov₂.posSemidef (posSemidef_procNoiseCov _ posDef_coupledCov₂.posSemidef)
      posDef_coupledCov₂
  have hKL : K * fwdL coupledUpperOne coupledUpperThree coupledCov₂
      coupledUpperOne coupledCov₂ Ppred =
      (fwdM coupledUpperOne coupledUpperThree coupledUpperOne coupledCov₂ Ppred)ᵀ := by
    dsimp [K]
    rw [fwdGain_def, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hL_unit), Matrix.mul_one]
  have hm0 := congr_fun (congr_fun hP0 0) 0
  have hl0 := congr_fun (congr_fun hKL 0) 0
  have hl1 := congr_fun (congr_fun hKL 0) 1
  simp only [S, Ppred, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Fin.sum_univ_two,
    fwdL_apply, fwdM_apply, procNoiseCov_apply, predCov_apply, Matrix.transpose_apply,
    coupledUpperOne, coupledUpperThree, coupledCov₂, Matrix.of_apply, Fin.isValue] at hm0 hl0 hl1
  norm_num at hm0 hl0 hl1
  linarith

/-- Non-vacuous joint `Fin 2` linear-Gaussian realization witness: constructs coupled non-diagonal
positive-definite covariances `(P₀, Q, R)` (`0 1 ≠ 0`), invertible non-identity `(Φ, Φinv)` with
`Φinv * Φ = 1`, nonzero coupled `(B, G, Hprev, Hcur)`, `IsGaussianRealization`,
`IsSecondOrderRealization`, Markov and augmented HMM conditional-independence properties,
all-step covariance and state equivalence across SC, forward DSKF, and backward DSKF, and strict
nontriviality separating the delayed-state gain from the `Hprev = 0` Kalman gain and `P₁⁺ ≠ P₀`. -/
theorem exists_coupled_fin_two_filter_realization :
    ∃ (m₀ : Fin 2 → ℝ) (P₀ : Matrix (Fin 2) (Fin 2) ℝ)
      (Φ Φinv B G Q Hprev Hcur R : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (u : ℕ → Fin 2 → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (x₀ : Ω → Fin 2 → ℝ) (w v : ℕ → Ω → Fin 2 → ℝ)
      (hx_m : ∀ k, Measurable (stateTrajectory Φ B u G x₀ w k))
      (hz_m : ∀ k, Measurable (fun ω ↦
        scAugState (stateTrajectory Φ B u G x₀ w k ω)
          (stateTrajectory Φ B u G x₀ w (k + 1) ω))),
      IsWellPosedStateSpaceCov P₀ Q R ∧
      P₀.PosDef ∧ P₀.IsSymm ∧ P₀ 0 1 ≠ 0 ∧
      (∀ k, (Q k).PosDef ∧ (Q k).IsSymm ∧ Q k 0 1 ≠ 0) ∧
      (∀ k, (R k).PosDef ∧ (R k).IsSymm ∧ R k 0 1 ≠ 0) ∧
      (∀ k, Φinv k * Φ k = 1 ∧ Φ k * Φinv k = 1 ∧ Φ k ≠ 1 ∧ Φ k 0 1 ≠ 0) ∧
      (∀ k, B k ≠ 0 ∧ B k ≠ 1 ∧ B k 0 1 ≠ 0) ∧
      (∀ k, G k ≠ 0 ∧ G k ≠ 1 ∧ G k 0 1 ≠ 0) ∧
      (∀ k, Hprev k ≠ 0 ∧ Hprev k ≠ 1 ∧ Hprev k 0 1 ≠ 0) ∧
      (∀ k, Hcur k ≠ 0 ∧ Hcur k ≠ 1 ∧ Hcur k 0 1 ≠ 0) ∧
      IsGaussianRealization m₀ P₀ Q R P x₀ w v ∧
      IsSecondOrderRealization m₀ P₀ Q R P x₀ w v ∧
      (∀ k, (stateTrajectory Φ B u G x₀ w (k + 1)) ⟂ᵢ[
          stateTrajectory Φ B u G x₀ w k, hx_m k; P]
        (fun ω (j : Fin (k + 1)) ↦ stateTrajectory Φ B u G x₀ w j.1 ω)) ∧
      (∀ k, (fun ω ↦ scAugState (stateTrajectory Φ B u G x₀ w (k + 1) ω)
            (stateTrajectory Φ B u G x₀ w (k + 2) ω)) ⟂ᵢ[
          fun ω ↦ scAugState (stateTrajectory Φ B u G x₀ w k ω)
            (stateTrajectory Φ B u G x₀ w (k + 1) ω), hz_m k; P]
        (fun ω (j : Fin (k + 2)) ↦ stateTrajectory Φ B u G x₀ w j.1 ω)) ∧
      (∀ k, (fun ω ↦ scAugMeasMat (Hprev k) (Hcur k) *ᵥ
            scAugState (stateTrajectory Φ B u G x₀ w k ω)
              (stateTrajectory Φ B u G x₀ w (k + 1) ω) + v k ω) ⟂ᵢ[
          fun ω ↦ scAugState (stateTrajectory Φ B u G x₀ w k ω)
            (stateTrajectory Φ B u G x₀ w (k + 1) ω), hz_m k; P]
        (fun ω (j : Fin (k + 2)) ↦ stateTrajectory Φ B u G x₀ w j.1 ω)) ∧
      (∀ k,
        scSeqCov P₀ Φ G Q Hprev Hcur R k = fwdDskfSeqCov P₀ Φ G Q Hprev Hcur R k ∧
        bwdDskfSeqCov P₀ Φ Φinv G Q Hprev Hcur R k = fwdDskfSeqCov P₀ Φ G Q Hprev Hcur R k ∧
        (scSeqCov P₀ Φ G Q Hprev Hcur R k).PosSemidef) ∧
      (∀ ω k,
        let y := fun j ↦
          scAugMeasMat (Hprev j) (Hcur j) *ᵥ
            scAugState (stateTrajectory Φ B u G x₀ w j ω)
              (stateTrajectory Φ B u G x₀ w (j + 1) ω) + v j ω
        scSeqState m₀ P₀ Φ B u G Q Hprev Hcur R y k =
          fwdDskfSeqState m₀ P₀ Φ B u G Q Hprev Hcur R y k ∧
        bwdDskfSeqState m₀ P₀ Φ Φinv B u G Q Hprev Hcur R y k =
          fwdDskfSeqState m₀ P₀ Φ B u G Q Hprev Hcur R y k) ∧
      bwdGain (Hprev 0) (Hcur 0) (R 0) (Φinv 0) (procNoiseCov (G 0) (Q 0))
          (predCov (Φ 0) (procNoiseCov (G 0) (Q 0)) P₀) ≠
        kalmanFilterGain (Hcur 0) (R 0) (predCov (Φ 0) (procNoiseCov (G 0) (Q 0)) P₀) ∧
      scSeqCov P₀ Φ G Q Hprev Hcur R 1 ≠ P₀ := by
  let m₀ : Fin 2 → ℝ := ![1, -1]
  let Φ : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ coupledUpperOne
  let Φinv : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ coupledUpperOneInv
  let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ coupledUpperTwo
  let G : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ coupledUpperOne
  let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ coupledCov₂
  let Hprev : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ coupledUpperOne
  let Hcur : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ coupledUpperThree
  let R : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ coupledCov₂
  let u : ℕ → Fin 2 → ℝ := fun _ ↦ ![1, 2]
  let Ω := (Unit ⊕ ℕ ⊕ ℕ) → EuclideanSpace ℝ (Fin 2)
  let μFam : (Unit ⊕ ℕ ⊕ ℕ) → Measure (EuclideanSpace ℝ (Fin 2))
    | Sum.inl () => multivariateGaussian (WithLp.toLp 2 m₀) coupledCov₂
    | Sum.inr (Sum.inl _) => multivariateGaussian 0 coupledCov₂
    | Sum.inr (Sum.inr _) => multivariateGaussian 0 coupledCov₂
  have hμProb : ∀ idx, IsProbabilityMeasure (μFam idx) := by
    rintro (⟨⟨⟩⟩ | _ | _) <;> dsimp only [μFam] <;> infer_instance
  let P : Measure Ω := Measure.infinitePi μFam
  let x₀ : Ω → Fin 2 → ℝ := fun ω ↦ (ω (Sum.inl ())).ofLp
  let w : ℕ → Ω → Fin 2 → ℝ := fun k ω ↦ (ω (Sum.inr (Sum.inl k))).ofLp
  let v : ℕ → Ω → Fin 2 → ℝ := fun k ω ↦ (ω (Sum.inr (Sum.inr k))).ofLp
  have hofLp_m : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
  have hx₀_m : Measurable x₀ := hofLp_m.comp (measurable_pi_apply (Sum.inl ()))
  have hw_m : ∀ k, Measurable (w k) :=
    fun k ↦ hofLp_m.comp (measurable_pi_apply (Sum.inr (Sum.inl k)))
  have hv_m : ∀ k, Measurable (v k) :=
    fun k ↦ hofLp_m.comp (measurable_pi_apply (Sum.inr (Sum.inr k)))
  have hx_m : ∀ k, Measurable (stateTrajectory Φ B u G x₀ w k) :=
    fun k ↦ measurable_stateTrajectory Φ B u G hx₀_m hw_m k
  have hz_m : ∀ k, Measurable (fun ω ↦ scAugState (stateTrajectory Φ B u G x₀ w k ω)
      (stateTrajectory Φ B u G x₀ w (k + 1) ω)) := by
    intro k
    refine measurable_pi_iff.mpr ?_
    rintro (i | i)
    · simp only [scAugState_inl]
      exact (measurable_pi_apply i).comp (hx_m k)
    · simp only [scAugState_inr]
      exact (measurable_pi_apply i).comp (hx_m (k + 1))
  have hWell : IsWellPosedStateSpaceCov coupledCov₂ Q R :=
    ⟨posDef_coupledCov₂.posSemidef, fun _ ↦ posDef_coupledCov₂.posSemidef,
      fun _ ↦ posDef_coupledCov₂⟩
  have hGauss : IsGaussianRealization m₀ coupledCov₂ Q R P x₀ w v := by
    refine ⟨?_, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
    · simpa [x₀, μFam] using (measurePreserving_eval_infinitePi μFam (Sum.inl ())).hasLaw
    · simpa [w, μFam] using (measurePreserving_eval_infinitePi μFam (Sum.inr (Sum.inl k))).hasLaw
    · simpa [v, μFam] using (measurePreserving_eval_infinitePi μFam (Sum.inr (Sum.inr k))).hasLaw
    · have hind0 : iIndepFun (fun idx (ω : Ω) ↦ ω idx) P :=
        iIndepFun_infinitePi (P := μFam) fun _ ↦ measurable_id
      let g : (idx : Unit ⊕ ℕ ⊕ ℕ) →
          EuclideanSpace ℝ (Fin 2) → ShockSpace (Fin 2) (Fin 2) (Fin 2) idx
        | Sum.inl () => fun z ↦ z.ofLp
        | Sum.inr (Sum.inl _) => fun z ↦ z.ofLp
        | Sum.inr (Sum.inr _) => fun z ↦ z.ofLp
      have hg_m : ∀ idx, Measurable (g idx) := by
        rintro (⟨⟨⟩⟩ | k | k) <;> exact hofLp_m
      convert hind0.comp g hg_m using 1
      ext idx ω; rcases idx with ⟨⟨⟩⟩ | k | k <;> rfl
  have hSO := hGauss.isSecondOrderRealization hWell
  have hInv : ∀ k, Φinv k * Φ k = 1 := fun _ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φinv, Φ, coupledUpperOneInv, coupledUpperOne, Matrix.mul_apply, Fin.sum_univ_two]
  have hInvR : ∀ k, Φ k * Φinv k = 1 := fun _ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Φinv, Φ, coupledUpperOneInv, coupledUpperOne, Matrix.mul_apply, Fin.sum_univ_two]
  have hCov01 : coupledCov₂ 0 1 ≠ 0 := by simp [coupledCov₂]
  have hU101 : coupledUpperOne 0 1 ≠ 0 := by simp [coupledUpperOne]
  have hU201 : coupledUpperTwo 0 1 ≠ 0 := by simp [coupledUpperTwo]
  have hU301 : coupledUpperThree 0 1 ≠ 0 := by simp [coupledUpperThree]
  refine ⟨m₀, coupledCov₂, Φ, Φinv, B, G, Q, Hprev, Hcur, R, u, Ω, inferInstance,
    inferInstance, inferInstance, P, inferInstance, x₀, w, v, hx_m, hz_m, hWell,
    posDef_coupledCov₂, isSymm_coupledCov₂, hCov01,
    fun _ ↦ ⟨posDef_coupledCov₂, isSymm_coupledCov₂, hCov01⟩,
    fun _ ↦ ⟨posDef_coupledCov₂, isSymm_coupledCov₂, hCov01⟩,
    fun k ↦ ⟨hInv k, hInvR k, ne_one_of_offDiag_ne_zero hU101, hU101⟩,
    fun _ ↦ ⟨ne_zero_of_offDiag_ne_zero hU201, ne_one_of_offDiag_ne_zero hU201, hU201⟩,
    fun _ ↦ ⟨ne_zero_of_offDiag_ne_zero hU101, ne_one_of_offDiag_ne_zero hU101, hU101⟩,
    fun _ ↦ ⟨ne_zero_of_offDiag_ne_zero hU101, ne_one_of_offDiag_ne_zero hU101, hU101⟩,
    fun _ ↦ ⟨ne_zero_of_offDiag_ne_zero hU301, ne_one_of_offDiag_ne_zero hU301, hU301⟩,
    hGauss, hSO,
    fun k ↦ stateTrajectory_markov Φ B u G hGauss hx₀_m hw_m hv_m k,
    fun k ↦ scAugState_markov Φ B u G hGauss hx₀_m hw_m hv_m k (hz_m k),
    fun k ↦ scAugMeas_hmm Φ B u G (Hprev k) (Hcur k) hGauss hx₀_m hw_m hv_m k k (hz_m k),
    fun k ↦ ⟨scSeqCov_eq_fwdDskfSeqCov coupledCov₂ Φ G Q Hprev Hcur R hWell k,
      bwdDskfSeqCov_eq_fwdDskfSeqCov coupledCov₂ Φ Φinv hInv G Q Hprev Hcur R hWell k,
      posSemidef_scSeqCov coupledCov₂ Φ G Q Hprev Hcur R hWell k⟩,
    fun ω k ↦ ⟨scSeqState_eq_fwdDskfSeqState m₀ coupledCov₂ Φ B u G Q Hprev Hcur R _ hWell k,
      bwdDskfSeqState_eq_fwdDskfSeqState m₀ coupledCov₂ Φ Φinv hInv B u G Q Hprev Hcur R
        _ hWell k⟩,
    coupled_bwdGain_ne_kalman, coupled_scSeqCov_one_ne_P₀⟩

end FinTwoWitness

end Papers.arxiv_2508_21260

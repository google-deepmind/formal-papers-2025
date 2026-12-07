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
public import PaperLib.Probability.Filtering.CorrelatedNoiseKalman

/-!
# Forward-Time and Backward-Time Delayed-State Kalman Filter

Formalization of Section 6 (`\label{sec:brownAndHwangFilter}`, Eqs. (26)–(61)) of
`arXiv:2508.21260v2`, establishing:

1. Bidirectional innovation equivalence (`Eqs. (26)–(30)`): `fwdInnov_eq_scInnov`,
   `bwdInnov_eq_scInnov`, `bwdInnov_eq_fwdInnov`.
2. Forward-time DSKF derivation, simplification, and optimality (`\label{ssec:forwardDSKF}`,
   `Eqs. (31)–(44)`): `fwdInnov_error_eq`, `fwdUpdError_eq`, `fwdCovLoss_eq_sum`,
   `posSemidef_fwdCovLoss`, `vecMean_fwdUpdError`, `vecCov_fwdUpdError_eq_sum`,
   `vecCov_fwdUpdError`, `fwdMRaw_eq_fwdM`, `fwdLRaw_eq_fwdL`, `fwdCovLoss_eq_quadGainLoss`,
   `fwdL_eq_scInnovCov`, `isSymm_fwdL`, `posDef_fwdL`, `isUnit_fwdL`,
   `hasFDerivAt_trace_fwdCovLoss`, `fderiv_trace_fwdCovLoss_eq_zero_iff`,
   `fwdCovUpdateGain_eq_fwdCovUpdate`, `fwdCovUpdate_eq_fwdCovLoss_gain`,
   `isSymm_fwdCovUpdate`, `posSemidef_fwdCovUpdate`, `fwdCovLoss_loewner_le`,
   `trace_fwdCovUpdate_le`, `trace_fwdCovLoss_eq_fwdCovUpdate_iff`.
3. Backward-time DSKF derivation, reduction to `CorrelatedNoiseKalman`, optimality, and
   traditional KF recovery (`\label{ssec:backwardDSKF}`, `Eqs. (45)–(61)`): `predError_eq`,
   `bwdInnov_error_eq`, `bwdUpdError_eq`, `crossCov_predError_processNoise`,
   `integral_predError_mul_processNoise`, `vecCov_predError_of_eq`, `vecCov_bwdUpdError`,
   `bwdInnovCov_eq_kalmanCorrInnovCov`, `bwdGain_eq_kalmanCorrFilterGain`,
   `bwdCovLoss_eq_kalmanCorrJosephCov`, `bwdInnovCov_eq_sum`, `fromBlocks_bwd_posSemidef`,
   `isSymm_bwdInnovCov`, `posDef_bwdInnovCov`, `isUnit_bwdInnovCov`,
   `bwdCovUpdate_eq_kalmanCorrMeasUpdateCov`, `posSemidef_bwdCovUpdate`,
   `isSymm_bwdCovUpdate`, `bwdCovLoss_loewner_le`, `trace_bwdCovUpdate_le`,
   `trace_bwdCovLoss_eq_bwdCovUpdate_iff`, `hasFDerivAt_trace_bwdCovLoss`,
   `fderiv_trace_bwdCovLoss_eq_zero_iff`, and `Hprev = 0` recovery (`bwdJ_zero`, `bwdH_zero`,
   `bwdN_zero`, `bwdR_zero`, `bwdInnov_zero`, `bwdInnovCov_zero`, `bwdGain_zero`,
   `bwdCovLoss_zero`, `bwdCovUpdate_zero`).

All theorems hold under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_21260

open Matrix MeasureTheory ProbabilityTheory

private lemma isSymm_procNoiseCov {nx nw : Type*} [Fintype nw] (G : Matrix nx nw ℝ)
    {Q : Matrix nw nw ℝ} (hQ : Q.IsSymm) : (procNoiseCov G Q).IsSymm := by
  rw [procNoiseCov_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hQ.eq, Matrix.mul_assoc]

private lemma isSymm_predCov {nx : Type*} [Fintype nx] (Φ : Matrix nx nx ℝ)
    {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.IsSymm) (hS : S.IsSymm) :
    (predCov Φ S Pprev).IsSymm := by
  rw [predCov_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hPprev.eq, hS.eq, Matrix.mul_assoc]

private lemma isSymm_bwdR {nx nz : Type*} [Fintype nx] (Hprev : Matrix nz nx ℝ)
    {R : Matrix nz nz ℝ} (Φinv : Matrix nx nx ℝ) {S : Matrix nx nx ℝ} (hS : S.IsSymm)
    (hR : R.IsSymm) : (bwdR Hprev R Φinv S).IsSymm := by
  rw [bwdR_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hS.eq, hR.eq, Matrix.mul_assoc]

private lemma vecCov_mulVec_add_mulVec_sub_mulVec {nx nw nz Ω : Type*}
    [Fintype nx] [Fintype nw] [Fintype nz] [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (A : Matrix nx nx ℝ) (B : Matrix nx nw ℝ) (C : Matrix nx nz ℝ)
    {X : Ω → nx → ℝ} {W : Ω → nw → ℝ} {V : Ω → nz → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hW : ∀ i, MemLp (fun ω ↦ W ω i) 2 P)
    (hV : ∀ i, MemLp (fun ω ↦ V ω i) 2 P)
    (hXW : IsVecUncorrelated P X W) (hXV : IsVecUncorrelated P X V)
    (hWV : IsVecUncorrelated P W V) :
    vecCov P (fun ω ↦ A *ᵥ X ω + B *ᵥ W ω - C *ᵥ V ω) =
      A * vecCov P X * Aᵀ + B * vecCov P W * Bᵀ + C * vecCov P V * Cᵀ := by
  have hAX : ∀ i, MemLp (fun ω ↦ (A *ᵥ X ω) i) 2 P := fun i ↦ memLp_mulVec A hX i
  have hBW : ∀ i, MemLp (fun ω ↦ (B *ᵥ W ω) i) 2 P := fun i ↦ memLp_mulVec B hW i
  have hCV : ∀ i, MemLp (fun ω ↦ ((-C) *ᵥ V ω) i) 2 P := fun i ↦ memLp_mulVec (-C) hV i
  have hAB : IsVecUncorrelated P (fun ω ↦ A *ᵥ X ω) (fun ω ↦ B *ᵥ W ω) :=
    isVecUncorrelated_mulVec_right hAX hW (isVecUncorrelated_mulVec_left hX hW hXW A) B
  have hAC : IsVecUncorrelated P (fun ω ↦ A *ᵥ X ω) (fun ω ↦ (-C) *ᵥ V ω) :=
    isVecUncorrelated_mulVec_right hAX hV (isVecUncorrelated_mulVec_left hX hV hXV A) (-C)
  have hBC : IsVecUncorrelated P (fun ω ↦ B *ᵥ W ω) (fun ω ↦ (-C) *ᵥ V ω) :=
    isVecUncorrelated_mulVec_right hBW hV (isVecUncorrelated_mulVec_left hW hV hWV B) (-C)
  have hABC : IsVecUncorrelated P (fun ω ↦ A *ᵥ X ω + B *ᵥ W ω) (fun ω ↦ (-C) *ᵥ V ω) :=
    isVecUncorrelated_add_left hAX hBW hCV hAC hBC
  have hrew : (fun ω ↦ A *ᵥ X ω + B *ᵥ W ω - C *ᵥ V ω) =
      fun ω ↦ (A *ᵥ X ω + B *ᵥ W ω) + (-C) *ᵥ V ω := by
    ext ω i; simp [sub_eq_add_neg, Matrix.neg_mulVec]
  rw [hrew, vecCov_add_of_isVecUncorrelated (X := fun ω ↦ A *ᵥ X ω + B *ᵥ W ω)
      (Y := fun ω ↦ (-C) *ᵥ V ω) (fun i ↦ (hAX i).add (hBW i)) hCV hABC,
    vecCov_add_of_isVecUncorrelated (X := fun ω ↦ A *ᵥ X ω) (Y := fun ω ↦ B *ᵥ W ω)
      hAX hBW hAB,
    vecCov_mulVec A hX, vecCov_mulVec B hW, vecCov_mulVec (-C) hV]
  simp only [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg]

/-! ### 1. Bidirectional Innovation Equivalence -/

section InnovationEquivalence
variable {nx nu nz : Type*} [Fintype nx] [Fintype nu]

/-- Equivalence of the forward-time DSKF innovation and the stochastic cloning innovation. -/
theorem fwdInnov_eq_scInnov (Hprev Hcur : Matrix nz nx ℝ) (Φ : Matrix nx nx ℝ)
    (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ) (xhatPrev : nx → ℝ) :
    fwdInnov Hprev Hcur Φ B u y xhatPrev =
      scInnov Hprev Hcur y xhatPrev (predState Φ B u xhatPrev) := by
  rw [fwdInnov_def, scInnov_def, scAugMeasMat_def, scAugPredState_def, predState_def,
    Matrix.fromCols_mulVec_sumElim]
  simp only [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  abel

/-- Equivalence of the backward-time DSKF innovation and the stochastic cloning innovation under
left invertibility `Φinv * Φ = 1`. -/
theorem bwdInnov_eq_scInnov [DecidableEq nx] (Hprev Hcur : Matrix nz nx ℝ)
    (Φ Φinv : Matrix nx nx ℝ) (hΦ : Φinv * Φ = 1) (B : Matrix nx nu ℝ) (u : nu → ℝ)
    (y : nz → ℝ) (xhatPrev : nx → ℝ) :
    bwdInnov Hprev Hcur Φinv B u y (predState Φ B u xhatPrev) =
      scInnov Hprev Hcur y xhatPrev (predState Φ B u xhatPrev) := by
  rw [bwdInnov_def, bwdH_def, bwdJ_def, scInnov_def, scAugMeasMat_def, scAugPredState_def,
    predState_def, Matrix.fromCols_mulVec_sumElim, Matrix.add_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc Hprev Φinv Φ, hΦ,
    Matrix.mul_one]
  abel

/-- Equivalence of the backward-time and forward-time DSKF innovations under `Φinv * Φ = 1`. -/
theorem bwdInnov_eq_fwdInnov [DecidableEq nx] (Hprev Hcur : Matrix nz nx ℝ)
    (Φ Φinv : Matrix nx nx ℝ) (hΦ : Φinv * Φ = 1) (B : Matrix nx nu ℝ) (u : nu → ℝ)
    (y : nz → ℝ) (xhatPrev : nx → ℝ) :
    bwdInnov Hprev Hcur Φinv B u y (predState Φ B u xhatPrev) =
      fwdInnov Hprev Hcur Φ B u y xhatPrev :=
  (bwdInnov_eq_scInnov Hprev Hcur Φ Φinv hΦ B u y xhatPrev).trans
    (fwdInnov_eq_scInnov Hprev Hcur Φ B u y xhatPrev).symm

end InnovationEquivalence

/-! ### 2. Forward-Time DSKF Derivation, Simplification, and Optimality -/

section ForwardDSKFDerivation
variable {nx nu nw nz : Type*} [Fintype nx]

/-- Forward-time DSKF innovation expressed in terms of prior state error, process noise, and
measurement noise. -/
theorem fwdInnov_error_eq [Fintype nu] [Fintype nw] (Hprev Hcur : Matrix nz nx ℝ)
    (Φ : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (G : Matrix nx nw ℝ) (u : nu → ℝ)
    (xPrev xhatPrev xCur : nx → ℝ) (w : nw → ℝ) (v y : nz → ℝ)
    (hx : xCur = Φ *ᵥ xPrev + B *ᵥ u + G *ᵥ w)
    (hy : y = scAugMeasMat Hprev Hcur *ᵥ scAugState xPrev xCur + v) :
    fwdInnov Hprev Hcur Φ B u y xhatPrev =
      (Hprev + Hcur * Φ) *ᵥ (xPrev - xhatPrev) + Hcur *ᵥ (G *ᵥ w) + v := by
  rw [fwdInnov_def, hy, scAugMeasMat_def, scAugState_def, Matrix.fromCols_mulVec_sumElim, hx]
  simp only [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  abel

/-- Forward-time DSKF updated state error for an arbitrary candidate gain matrix `K`. -/
theorem fwdUpdError_eq [Fintype nu] [Fintype nw] [Fintype nz] [DecidableEq nx]
    (Hprev Hcur : Matrix nz nx ℝ) (Φ : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (G : Matrix nx nw ℝ)
    (K : Matrix nx nz ℝ) (u : nu → ℝ) (xPrev xhatPrev xCur : nx → ℝ) (w : nw → ℝ)
    (v y : nz → ℝ) (hx : xCur = Φ *ᵥ xPrev + B *ᵥ u + G *ᵥ w)
    (hy : y = scAugMeasMat Hprev Hcur *ᵥ scAugState xPrev xCur + v) :
    xCur - (predState Φ B u xhatPrev + K *ᵥ fwdInnov Hprev Hcur Φ B u y xhatPrev) =
      (Φ - K * (Hprev + Hcur * Φ)) *ᵥ (xPrev - xhatPrev) +
        (1 - K * Hcur) *ᵥ (G *ᵥ w) - K *ᵥ v := by
  rw [fwdInnov_error_eq Hprev Hcur Φ B G u xPrev xhatPrev xCur w v y hx hy, hx, predState_def]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  abel

/-- Expanded sum-of-congruences identity for `fwdCovLoss` when `S` and `Pprev` are symmetric. -/
theorem fwdCovLoss_eq_sum [Fintype nz] [DecidableEq nx] (Hprev Hcur : Matrix nz nx ℝ)
    (R : Matrix nz nz ℝ) (Φ : Matrix nx nx ℝ) {S Pprev : Matrix nx nx ℝ}
    (hS : S.IsSymm) (hPprev : Pprev.IsSymm) (K : Matrix nx nz ℝ) :
    fwdCovLoss Hprev Hcur R Φ S Pprev K =
      (Φ - K * (Hprev + Hcur * Φ)) * Pprev * (Φ - K * (Hprev + Hcur * Φ))ᵀ +
        (1 - K * Hcur) * S * (1 - K * Hcur)ᵀ + K * R * Kᵀ := by
  rw [fwdCovLoss_def, predCov_def, fwdMRaw_def, fwdLRaw_def, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_sub,
    Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_one,
    Matrix.transpose_transpose, hS.eq, hPprev.eq]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- Positive semidefiniteness of `fwdCovLoss` for any gain `K` when `Pprev`, `S`, and `R` are
positive semidefinite. -/
theorem posSemidef_fwdCovLoss [Fintype nz] (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (Φ : Matrix nx nx ℝ) {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.PosSemidef)
    (hS : S.PosSemidef) (hR : R.PosSemidef) (K : Matrix nx nz ℝ) :
    (fwdCovLoss Hprev Hcur R Φ S Pprev K).PosSemidef := by
  classical
  rw [fwdCovLoss_eq_sum Hprev Hcur R Φ hS.isHermitian.isSymm hPprev.isHermitian.isSymm K]
  exact ((hPprev.mul_mul_conjTranspose_same _).add
    (hS.mul_mul_conjTranspose_same _)).add (hR.mul_mul_conjTranspose_same _)

/-- Unbiasedness of the forward-time DSKF update under zero-mean prior error and noise. -/
theorem vecMean_fwdUpdError [Fintype nu] [Fintype nw] [Fintype nz]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Hprev Hcur : Matrix nz nx ℝ) (Φ : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (G : Matrix nx nw ℝ)
    (K : Matrix nx nz ℝ) (u : nu → ℝ) (xPrev xhatPrev xCur : Ω → nx → ℝ)
    (w : Ω → nw → ℝ) (v y : Ω → nz → ℝ)
    (hx : ∀ ω, xCur ω = Φ *ᵥ xPrev ω + B *ᵥ u + G *ᵥ w ω)
    (hy : ∀ ω, y ω = scAugMeasMat Hprev Hcur *ᵥ scAugState (xPrev ω) (xCur ω) + v ω)
    (hδi : ∀ i, Integrable (fun ω ↦ (xPrev ω - xhatPrev ω) i) P)
    (hwi : ∀ i, Integrable (fun ω ↦ w ω i) P)
    (hvi : ∀ i, Integrable (fun ω ↦ v ω i) P)
    (hδm : vecMean P (fun ω ↦ xPrev ω - xhatPrev ω) = 0)
    (hwm : vecMean P w = 0) (hvm : vecMean P v = 0) :
    vecMean P (fun ω ↦
      xCur ω - (predState Φ B u (xhatPrev ω) + K *ᵥ fwdInnov Hprev Hcur Φ B u (y ω) (xhatPrev ω))) =
      0 := by
  classical
  let A : Matrix nx nx ℝ := Φ - K * (Hprev + Hcur * Φ)
  let Bw : Matrix nx nw ℝ := (1 - K * Hcur) * G
  let X : Ω → nx → ℝ := fun ω ↦ A *ᵥ (xPrev ω - xhatPrev ω)
  let Y : Ω → nx → ℝ := fun ω ↦ Bw *ᵥ w ω
  let Z : Ω → nx → ℝ := fun ω ↦ K *ᵥ v ω
  have herr : (fun ω ↦ xCur ω - (predState Φ B u (xhatPrev ω) +
      K *ᵥ fwdInnov Hprev Hcur Φ B u (y ω) (xhatPrev ω))) = fun ω ↦ (X ω + Y ω) - Z ω := by
    ext ω i
    rw [fwdUpdError_eq Hprev Hcur Φ B G K u (xPrev ω) (xhatPrev ω) (xCur ω) (w ω) (v ω) (y ω)
      (hx ω) (hy ω)]
    simp [A, Bw, X, Y, Z, Matrix.mulVec_mulVec]
  have hint1 : ∀ i, Integrable (fun ω ↦ X ω i) P := fun i ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hδi j).const_mul _
  have hint2 : ∀ i, Integrable (fun ω ↦ Y ω i) P := fun i ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hwi j).const_mul _
  have hint3 : ∀ i, Integrable (fun ω ↦ Z ω i) P := fun i ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hvi j).const_mul _
  rw [herr, vecMean_sub (X := fun ω ↦ X ω + Y ω) (Y := Z) (fun i ↦ (hint1 i).add (hint2 i)) hint3,
    vecMean_add (X := X) (Y := Y) hint1 hint2]
  simp only [X, Y, Z, vecMean_mulVec _ hδi, vecMean_mulVec _ hwi, vecMean_mulVec _ hvi, hδm, hwm,
    hvm, Matrix.mulVec_zero, add_zero, sub_zero]

/-- Second-order error covariance of the forward-time DSKF update in expanded sum form. -/
theorem vecCov_fwdUpdError_eq_sum [Fintype nu] [Fintype nw] [Fintype nz] [DecidableEq nx]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (Φ : Matrix nx nx ℝ)
    (B : Matrix nx nu ℝ) (G : Matrix nx nw ℝ) (Q : Matrix nw nw ℝ) (Pprev : Matrix nx nx ℝ)
    (K : Matrix nx nz ℝ) (u : nu → ℝ) (xPrev xhatPrev xCur : Ω → nx → ℝ)
    (w : Ω → nw → ℝ) (v y : Ω → nz → ℝ)
    (hx : ∀ ω, xCur ω = Φ *ᵥ xPrev ω + B *ᵥ u + G *ᵥ w ω)
    (hy : ∀ ω, y ω = scAugMeasMat Hprev Hcur *ᵥ scAugState (xPrev ω) (xCur ω) + v ω)
    (hδ : ∀ i, MemLp (fun ω ↦ (xPrev ω - xhatPrev ω) i) 2 P)
    (hw : ∀ i, MemLp (fun ω ↦ w ω i) 2 P) (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 P)
    (hδw : IsVecUncorrelated P (fun ω ↦ xPrev ω - xhatPrev ω) w)
    (hδv : IsVecUncorrelated P (fun ω ↦ xPrev ω - xhatPrev ω) v)
    (hwv : IsVecUncorrelated P w v)
    (hPprev : vecCov P (fun ω ↦ xPrev ω - xhatPrev ω) = Pprev)
    (hQ : vecCov P w = Q) (hR : vecCov P v = R) :
    vecCov P (fun ω ↦
      xCur ω - (predState Φ B u (xhatPrev ω) + K *ᵥ fwdInnov Hprev Hcur Φ B u (y ω) (xhatPrev ω))) =
      (Φ - K * (Hprev + Hcur * Φ)) * Pprev * (Φ - K * (Hprev + Hcur * Φ))ᵀ +
        (1 - K * Hcur) * procNoiseCov G Q * (1 - K * Hcur)ᵀ + K * R * Kᵀ := by
  have herr : (fun ω ↦ xCur ω -
      (predState Φ B u (xhatPrev ω) + K *ᵥ fwdInnov Hprev Hcur Φ B u (y ω) (xhatPrev ω))) =
      fun ω ↦ (Φ - K * (Hprev + Hcur * Φ)) *ᵥ (xPrev ω - xhatPrev ω) +
        ((1 - K * Hcur) * G) *ᵥ w ω - K *ᵥ v ω := by
    ext ω i
    rw [fwdUpdError_eq Hprev Hcur Φ B G K u (xPrev ω) (xhatPrev ω) (xCur ω) (w ω) (v ω) (y ω)
      (hx ω) (hy ω), Matrix.mulVec_mulVec]
  rw [herr, vecCov_mulVec_add_mulVec_sub_mulVec _ _ _ hδ hw hv hδw hδv hwv, hPprev, hQ, hR,
    procNoiseCov_def, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Second-order error covariance of the forward-time DSKF update equals `fwdCovLoss`. -/
theorem vecCov_fwdUpdError [Fintype nu] [Fintype nw] [Fintype nz]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (Φ : Matrix nx nx ℝ)
    (B : Matrix nx nu ℝ) (G : Matrix nx nw ℝ) (Q : Matrix nw nw ℝ) (Pprev : Matrix nx nx ℝ)
    (K : Matrix nx nz ℝ) (u : nu → ℝ) (xPrev xhatPrev xCur : Ω → nx → ℝ)
    (w : Ω → nw → ℝ) (v y : Ω → nz → ℝ)
    (hx : ∀ ω, xCur ω = Φ *ᵥ xPrev ω + B *ᵥ u + G *ᵥ w ω)
    (hy : ∀ ω, y ω = scAugMeasMat Hprev Hcur *ᵥ scAugState (xPrev ω) (xCur ω) + v ω)
    (hδ : ∀ i, MemLp (fun ω ↦ (xPrev ω - xhatPrev ω) i) 2 P)
    (hw : ∀ i, MemLp (fun ω ↦ w ω i) 2 P) (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 P)
    (hδw : IsVecUncorrelated P (fun ω ↦ xPrev ω - xhatPrev ω) w)
    (hδv : IsVecUncorrelated P (fun ω ↦ xPrev ω - xhatPrev ω) v)
    (hwv : IsVecUncorrelated P w v)
    (hPprev : vecCov P (fun ω ↦ xPrev ω - xhatPrev ω) = Pprev)
    (hQ : vecCov P w = Q) (hR : vecCov P v = R) :
    vecCov P (fun ω ↦
      xCur ω - (predState Φ B u (xhatPrev ω) + K *ᵥ fwdInnov Hprev Hcur Φ B u (y ω) (xhatPrev ω))) =
      fwdCovLoss Hprev Hcur R Φ (procNoiseCov G Q) Pprev K := by
  classical
  have hPprevSymm : Pprev.IsSymm := hPprev ▸ isSymm_vecCov P _
  have hSSymm : (procNoiseCov G Q).IsSymm := isSymm_procNoiseCov G (hQ ▸ isSymm_vecCov P w)
  rw [vecCov_fwdUpdError_eq_sum Hprev Hcur R Φ B G Q Pprev K u xPrev xhatPrev xCur w v y
    hx hy hδ hw hv hδw hδv hwv hPprev hQ hR,
    fwdCovLoss_eq_sum Hprev Hcur R Φ hSSymm hPprevSymm K]

/-- Simplification of the unsimplified cross-covariance factor `fwdMRaw` via `predCov`. -/
theorem fwdMRaw_eq_fwdM (Hprev Hcur : Matrix nz nx ℝ) (Φ S Pprev : Matrix nx nx ℝ) :
    fwdMRaw Hprev Hcur Φ S Pprev = fwdM Hprev Hcur Φ Pprev (predCov Φ S Pprev) := by
  rw [fwdMRaw_def, fwdM_def, predCov_def]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- Simplification of the unsimplified innovation matrix `fwdLRaw` via `predCov`. -/
theorem fwdLRaw_eq_fwdL (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (Φ S Pprev : Matrix nx nx ℝ) :
    fwdLRaw Hprev Hcur R Φ S Pprev = fwdL Hprev Hcur R Φ Pprev (predCov Φ S Pprev) := by
  rw [fwdLRaw_def, fwdL_def, predCov_def, Matrix.transpose_add, Matrix.transpose_mul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- Exact identification of `fwdCovLoss` with `ProbabilityTheory.quadGainLoss`. -/
theorem fwdCovLoss_eq_quadGainLoss [Fintype nz] (Hprev Hcur : Matrix nz nx ℝ)
    (R : Matrix nz nz ℝ) (Φ S Pprev : Matrix nx nx ℝ) (K : Matrix nx nz ℝ) :
    fwdCovLoss Hprev Hcur R Φ S Pprev K =
      quadGainLoss (predCov Φ S Pprev) (fwdM Hprev Hcur Φ Pprev (predCov Φ S Pprev))
        (fwdL Hprev Hcur R Φ Pprev (predCov Φ S Pprev)) K := by
  rw [fwdCovLoss_def, quadGainLoss_def, fwdMRaw_eq_fwdM, fwdLRaw_eq_fwdL]

/-- Equality of the simplified forward DSKF innovation matrix `fwdL` and `scInnovCov`. -/
theorem fwdL_eq_scInnovCov (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (Φ Pprev Ppred : Matrix nx nx ℝ) :
    fwdL Hprev Hcur R Φ Pprev Ppred = scInnovCov Hprev Hcur R Φ Pprev Ppred := by
  rw [fwdL_def, scInnovCov_def, kalmanInnovCov_def, scAugMeasMat_def, scAugPredCov_def,
    Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- Symmetry of `fwdL` whenever `Pprev`, `Ppred`, and `R` are symmetric. -/
theorem isSymm_fwdL (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} (Φ : Matrix nx nx ℝ)
    {Pprev Ppred : Matrix nx nx ℝ} (hPprev : Pprev.IsSymm) (hPpred : Ppred.IsSymm)
    (hR : R.IsSymm) : (fwdL Hprev Hcur R Φ Pprev Ppred).IsSymm := by
  rw [fwdL_def, Matrix.IsSymm]
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
    hPprev.eq, hPpred.eq, hR.eq, Matrix.mul_assoc]
  abel

/-- Positive definiteness of `fwdL` at `predCov Φ S Pprev` when `Pprev, S ⪰ 0` and
`R ≻ 0`. -/
theorem posDef_fwdL [Finite nz] (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (Φ : Matrix nx nx ℝ) {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.PosSemidef)
    (hS : S.PosSemidef) (hR : R.PosDef) :
    (fwdL Hprev Hcur R Φ Pprev (predCov Φ S Pprev)).PosDef := by
  rw [← fwdLRaw_eq_fwdL, fwdLRaw_def]
  exact hR.posSemidef_add
    ((hS.mul_mul_conjTranspose_same Hcur).add (hPprev.mul_mul_conjTranspose_same _))

/-- Invertibility of `fwdL` at `predCov Φ S Pprev` when `Pprev, S ⪰ 0` and `R ≻ 0`. -/
theorem isUnit_fwdL [Fintype nz] [DecidableEq nz] (Hprev Hcur : Matrix nz nx ℝ)
    {R : Matrix nz nz ℝ} (Φ : Matrix nx nx ℝ) {S Pprev : Matrix nx nx ℝ}
    (hPprev : Pprev.PosSemidef) (hS : S.PosSemidef) (hR : R.PosDef) :
    IsUnit (fwdL Hprev Hcur R Φ Pprev (predCov Φ S Pprev)) :=
  (posDef_fwdL Hprev Hcur Φ hPprev hS hR).isUnit

/-- Exact Fréchet derivative of $K \mapsto \mathrm{tr}(\mathrm{fwdCovLoss}(K))$ under symmetry. -/
theorem hasFDerivAt_trace_fwdCovLoss [Fintype nz] (Hprev Hcur : Matrix nz nx ℝ)
    {R : Matrix nz nz ℝ} (Φ : Matrix nx nx ℝ) {S Pprev : Matrix nx nx ℝ}
    (hPprev : Pprev.IsSymm) (hS : S.IsSymm) (hR : R.IsSymm) (K : Matrix nx nz ℝ) :
    HasFDerivAt (fun K' ↦ (fwdCovLoss Hprev Hcur R Φ S Pprev K').trace)
      ((2 : ℝ) • Matrix.traceMulTransposeCLM
        (K * fwdL Hprev Hcur R Φ Pprev (predCov Φ S Pprev) -
          (fwdM Hprev Hcur Φ Pprev (predCov Φ S Pprev))ᵀ)) K := by
  have hfun : (fun K' ↦ (fwdCovLoss Hprev Hcur R Φ S Pprev K').trace) =
      fun K' ↦ (quadGainLoss (predCov Φ S Pprev) (fwdM Hprev Hcur Φ Pprev (predCov Φ S Pprev))
        (fwdL Hprev Hcur R Φ Pprev (predCov Φ S Pprev)) K').trace := by
    ext K'; rw [fwdCovLoss_eq_quadGainLoss]
  rw [hfun]
  exact hasFDerivAt_trace_quadGainLoss _ _
    (isSymm_fwdL Hprev Hcur Φ hPprev (isSymm_predCov Φ hPprev hS) hR) K

section ForwardOptimality
variable [Fintype nz] [DecidableEq nz]

/-- First-order characterization of the trace-optimal forward-time DSKF gain. -/
theorem fderiv_trace_fwdCovLoss_eq_zero_iff (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (Φ : Matrix nx nx ℝ) {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.PosSemidef)
    (hS : S.PosSemidef) (hR : R.PosDef) (K : Matrix nx nz ℝ) :
    fderiv ℝ (fun K' ↦ (fwdCovLoss Hprev Hcur R Φ S Pprev K').trace) K = 0 ↔
      K = fwdGain Hprev Hcur R Φ Pprev (predCov Φ S Pprev) := by
  have hfun : (fun K' ↦ (fwdCovLoss Hprev Hcur R Φ S Pprev K').trace) =
      fun K' ↦ (quadGainLoss (predCov Φ S Pprev) (fwdM Hprev Hcur Φ Pprev (predCov Φ S Pprev))
        (fwdL Hprev Hcur R Φ Pprev (predCov Φ S Pprev)) K').trace := by
    ext K'; rw [fwdCovLoss_eq_quadGainLoss]
  rw [hfun, fderiv_trace_quadGainLoss_eq_zero_iff _ _ (posDef_fwdL Hprev Hcur Φ hPprev hS hR) K,
    fwdGain_def]

/-- Equivalence of the Brown–Hwang gain-quadratic form `fwdCovUpdateGain` and `fwdCovUpdate`. -/
theorem fwdCovUpdateGain_eq_fwdCovUpdate (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (Φ Pprev Ppred : Matrix nx nx ℝ) (hLs : (fwdL Hprev Hcur R Φ Pprev Ppred).IsSymm)
    (hLu : IsUnit (fwdL Hprev Hcur R Φ Pprev Ppred)) :
    fwdCovUpdateGain Hprev Hcur R Φ Pprev Ppred = fwdCovUpdate Hprev Hcur R Φ Pprev Ppred := by
  have hdet : IsUnit (fwdL Hprev Hcur R Φ Pprev Ppred).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hLu
  rw [fwdCovUpdateGain_def, fwdCovUpdate_def, fwdGain_def, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, hLs.eq, Matrix.transpose_transpose]
  rw [Matrix.mul_assoc ((fwdM Hprev Hcur Φ Pprev Ppred)ᵀ) _ (fwdL Hprev Hcur R Φ Pprev Ppred),
    Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, Matrix.mul_assoc]

/-- Evaluation of `fwdCovLoss` at `fwdGain` recovers `fwdCovUpdate`. -/
theorem fwdCovUpdate_eq_fwdCovLoss_gain (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (Φ : Matrix nx nx ℝ) {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.IsSymm) (hS : S.IsSymm)
    (hR : R.IsSymm) (hLu : IsUnit (fwdL Hprev Hcur R Φ Pprev (predCov Φ S Pprev))) :
    fwdCovUpdate Hprev Hcur R Φ Pprev (predCov Φ S Pprev) =
      fwdCovLoss Hprev Hcur R Φ S Pprev (fwdGain Hprev Hcur R Φ Pprev (predCov Φ S Pprev)) := by
  have hLs := isSymm_fwdL Hprev Hcur Φ hPprev (isSymm_predCov Φ hPprev hS) hR
  rw [fwdCovLoss_eq_quadGainLoss, fwdGain_def,
    quadGainLoss_opt (predCov Φ S Pprev) _ hLs hLu, ← fwdCovUpdateQuad_def,
    fwdCovUpdateQuad_eq_fwdCovUpdate]

/-- Symmetry of `fwdCovUpdate` under symmetry of `Ppred` and `fwdL`. -/
theorem isSymm_fwdCovUpdate (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (Φ : Matrix nx nx ℝ) {Pprev Ppred : Matrix nx nx ℝ} (hPpred : Ppred.IsSymm)
    (hLs : (fwdL Hprev Hcur R Φ Pprev Ppred).IsSymm) :
    (fwdCovUpdate Hprev Hcur R Φ Pprev Ppred).IsSymm := by
  rw [← fwdCovUpdateQuad_eq_fwdCovUpdate, fwdCovUpdateQuad_def, Matrix.IsSymm,
    Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    Matrix.transpose_transpose, hPpred.eq, hLs.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `fwdCovUpdate` at `predCov Φ S Pprev` when `Pprev, S ⪰ 0`
and `R ≻ 0`. -/
theorem posSemidef_fwdCovUpdate (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (Φ : Matrix nx nx ℝ) {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.PosSemidef)
    (hS : S.PosSemidef) (hR : R.PosDef) :
    (fwdCovUpdate Hprev Hcur R Φ Pprev (predCov Φ S Pprev)).PosSemidef := by
  rw [fwdCovUpdate_eq_fwdCovLoss_gain Hprev Hcur Φ hPprev.isHermitian.isSymm
    hS.isHermitian.isSymm hR.isHermitian.isSymm (isUnit_fwdL Hprev Hcur Φ hPprev hS hR)]
  exact posSemidef_fwdCovLoss Hprev Hcur Φ hPprev hS hR.posSemidef _

/-- Loewner optimality of `fwdGain` among all candidate gains `K`. -/
theorem fwdCovLoss_loewner_le (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (Φ : Matrix nx nx ℝ) {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.PosSemidef)
    (hS : S.PosSemidef) (hR : R.PosDef) (K : Matrix nx nz ℝ) :
    open scoped MatrixOrder in
      fwdCovUpdate Hprev Hcur R Φ Pprev (predCov Φ S Pprev) ≤
        fwdCovLoss Hprev Hcur R Φ S Pprev K := by
  rw [fwdCovUpdate_eq_fwdCovLoss_gain Hprev Hcur Φ hPprev.isHermitian.isSymm
    hS.isHermitian.isSymm hR.isHermitian.isSymm (isUnit_fwdL Hprev Hcur Φ hPprev hS hR),
    fwdCovLoss_eq_quadGainLoss, fwdCovLoss_eq_quadGainLoss, fwdGain_def]
  exact quadGainLoss_le (predCov Φ S Pprev) _ (posDef_fwdL Hprev Hcur Φ hPprev hS hR) K

/-- Minimum-variance trace optimality of `fwdGain` among all candidate gains `K`. -/
theorem trace_fwdCovUpdate_le (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (Φ : Matrix nx nx ℝ) {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.PosSemidef)
    (hS : S.PosSemidef) (hR : R.PosDef) (K : Matrix nx nz ℝ) :
    (fwdCovUpdate Hprev Hcur R Φ Pprev (predCov Φ S Pprev)).trace ≤
      (fwdCovLoss Hprev Hcur R Φ S Pprev K).trace := by
  rw [fwdCovUpdate_eq_fwdCovLoss_gain Hprev Hcur Φ hPprev.isHermitian.isSymm
    hS.isHermitian.isSymm hR.isHermitian.isSymm (isUnit_fwdL Hprev Hcur Φ hPprev hS hR),
    fwdCovLoss_eq_quadGainLoss, fwdCovLoss_eq_quadGainLoss, fwdGain_def]
  exact trace_quadGainLoss_opt_le (predCov Φ S Pprev) _ (posDef_fwdL Hprev Hcur Φ hPprev hS hR) K

/-- Uniqueness of the trace-optimal forward-time DSKF gain `fwdGain`. -/
theorem trace_fwdCovLoss_eq_fwdCovUpdate_iff (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (Φ : Matrix nx nx ℝ) {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.PosSemidef)
    (hS : S.PosSemidef) (hR : R.PosDef) (K : Matrix nx nz ℝ) :
    (fwdCovLoss Hprev Hcur R Φ S Pprev K).trace =
        (fwdCovUpdate Hprev Hcur R Φ Pprev (predCov Φ S Pprev)).trace ↔
      K = fwdGain Hprev Hcur R Φ Pprev (predCov Φ S Pprev) := by
  rw [fwdCovUpdate_eq_fwdCovLoss_gain Hprev Hcur Φ hPprev.isHermitian.isSymm
    hS.isHermitian.isSymm hR.isHermitian.isSymm (isUnit_fwdL Hprev Hcur Φ hPprev hS hR),
    fwdCovLoss_eq_quadGainLoss, fwdCovLoss_eq_quadGainLoss, fwdGain_def]
  exact trace_quadGainLoss_eq_opt_iff (predCov Φ S Pprev) _
    (posDef_fwdL Hprev Hcur Φ hPprev hS hR) K

end ForwardOptimality
end ForwardDSKFDerivation

/-! ### 3. Backward-Time DSKF Derivation, Correlated-Noise Reduction, and Recovery -/

section BackwardDSKFDerivation
variable {nx nu nw nz : Type*} [Fintype nx]

/-- Relationship between the predicted state error, prior state error, and process noise. -/
theorem predError_eq [Fintype nu] [Fintype nw] (Φ : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (G : Matrix nx nw ℝ) (u : nu → ℝ) (xPrev xhatPrev xCur : nx → ℝ) (w : nw → ℝ)
    (hx : xCur = Φ *ᵥ xPrev + B *ᵥ u + G *ᵥ w) :
    xCur - predState Φ B u xhatPrev = Φ *ᵥ (xPrev - xhatPrev) + G *ᵥ w := by
  rw [hx, predState_def, Matrix.mulVec_sub]
  abel

/-- Backward-time DSKF innovation expressed in terms of the predicted state error and noise. -/
theorem bwdInnov_error_eq [Fintype nu] [Fintype nw] [DecidableEq nx]
    (Hprev Hcur : Matrix nz nx ℝ) (Φ Φinv : Matrix nx nx ℝ) (hΦ : Φinv * Φ = 1)
    (B : Matrix nx nu ℝ) (G : Matrix nx nw ℝ) (u : nu → ℝ)
    (xPrev xCur xhatPred : nx → ℝ) (w : nw → ℝ) (v y : nz → ℝ)
    (hx : xCur = Φ *ᵥ xPrev + B *ᵥ u + G *ᵥ w)
    (hy : y = scAugMeasMat Hprev Hcur *ᵥ scAugState xPrev xCur + v) :
    bwdInnov Hprev Hcur Φinv B u y xhatPred =
      bwdH Hprev Hcur Φinv *ᵥ (xCur - xhatPred) - bwdJ Hprev Φinv *ᵥ (G *ᵥ w) + v := by
  have hxPrev : xPrev = Φinv *ᵥ (xCur - B *ᵥ u - G *ᵥ w) := by
    have hlin : xCur - B *ᵥ u - G *ᵥ w = Φ *ᵥ xPrev := by rw [hx]; abel
    rw [hlin, Matrix.mulVec_mulVec, hΦ, Matrix.one_mulVec]
  rw [bwdInnov_def, hy, scAugMeasMat_def, scAugState_def, Matrix.fromCols_mulVec_sumElim]
  conv_lhs => rw [hxPrev]
  rw [bwdH_def, bwdJ_def]
  simp only [Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  abel

/-- Backward-time DSKF updated state error for an arbitrary candidate gain matrix `K`. -/
theorem bwdUpdError_eq [Fintype nu] [Fintype nw] [Fintype nz] [DecidableEq nx]
    (Hprev Hcur : Matrix nz nx ℝ) (Φ Φinv : Matrix nx nx ℝ) (hΦ : Φinv * Φ = 1)
    (B : Matrix nx nu ℝ) (G : Matrix nx nw ℝ) (K : Matrix nx nz ℝ) (u : nu → ℝ)
    (xPrev xCur xhatPred : nx → ℝ) (w : nw → ℝ) (v y : nz → ℝ)
    (hx : xCur = Φ *ᵥ xPrev + B *ᵥ u + G *ᵥ w)
    (hy : y = scAugMeasMat Hprev Hcur *ᵥ scAugState xPrev xCur + v) :
    xCur - (xhatPred + K *ᵥ bwdInnov Hprev Hcur Φinv B u y xhatPred) =
      (1 - K * bwdH Hprev Hcur Φinv) *ᵥ (xCur - xhatPred) +
        K *ᵥ (bwdJ Hprev Φinv *ᵥ (G *ᵥ w)) - K *ᵥ v := by
  rw [bwdInnov_error_eq Hprev Hcur Φ Φinv hΦ B G u xPrev xCur xhatPred w v y hx hy]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec]
  abel

/-- Cross-covariance matrix between the predicted state error and the current process noise. -/
theorem crossCov_predError_processNoise [Fintype nw] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (Φ : Matrix nx nx ℝ) (G : Matrix nx nw ℝ)
    (Q : Matrix nw nw ℝ) (δxPrev δxPred : Ω → nx → ℝ) (w : Ω → nw → ℝ)
    (hpred : ∀ ω, δxPred ω = Φ *ᵥ δxPrev ω + G *ᵥ w ω)
    (hδ : ∀ i, MemLp (fun ω ↦ δxPrev ω i) 2 P) (hw : ∀ i, MemLp (fun ω ↦ w ω i) 2 P)
    (hδw : IsVecUncorrelated P δxPrev w) (hQ : vecCov P w = Q) :
    Matrix.of (fun i j ↦ cov[fun ω ↦ δxPred ω i, fun ω ↦ w ω j; P]) = G * Q := by
  ext i j
  have hrew : (fun ω ↦ δxPred ω i) = fun ω ↦ (Φ *ᵥ δxPrev ω) i + (G *ᵥ w ω) i := by
    ext ω; simp [hpred ω]
  have hunc : cov[fun ω ↦ (Φ *ᵥ δxPrev ω) i, fun ω ↦ w ω j; P] = 0 :=
    isVecUncorrelated_mulVec_left hδ hw hδw Φ i j
  rw [Matrix.of_apply, hrew]
  change cov[(fun ω ↦ (Φ *ᵥ δxPrev ω) i) + (fun ω ↦ (G *ᵥ w ω) i), fun ω ↦ w ω j; P] =
    (G * Q) i j
  rw [covariance_add_left (memLp_mulVec Φ hδ i) (memLp_mulVec G hw i) (hw j), hunc, zero_add]
  change cov[fun ω ↦ ∑ k, G i k * w ω k, fun ω ↦ w ω j; P] = (G * Q) i j
  rw [covariance_fun_sum_left (fun k ↦ (hw k).const_mul (G i k)) (hw j), Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [covariance_const_mul_left, ← vecCov_apply P w k j, hQ]

/-- Expectation of the outer product of predicted state error and zero-mean process noise. -/
theorem integral_predError_mul_processNoise [Fintype nw] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Φ : Matrix nx nx ℝ) (G : Matrix nx nw ℝ)
    (Q : Matrix nw nw ℝ) (δxPrev δxPred : Ω → nx → ℝ) (w : Ω → nw → ℝ)
    (hpred : ∀ ω, δxPred ω = Φ *ᵥ δxPrev ω + G *ᵥ w ω)
    (hδ : ∀ i, MemLp (fun ω ↦ δxPrev ω i) 2 P) (hw : ∀ i, MemLp (fun ω ↦ w ω i) 2 P)
    (hδw : IsVecUncorrelated P δxPrev w) (hQ : vecCov P w = Q)
    (hwm : vecMean P w = 0) :
    Matrix.of (fun i j ↦ ∫ ω, δxPred ω i * w ω j ∂P) = G * Q := by
  have hcov := crossCov_predError_processNoise Φ G Q δxPrev δxPred w hpred hδ hw hδw hQ
  ext i j
  have hlp : MemLp (fun ω ↦ δxPred ω i) 2 P := by
    have hpt : (fun ω ↦ δxPred ω i) = fun ω ↦ (Φ *ᵥ δxPrev ω) i + (G *ᵥ w ω) i := by
      ext ω; simp [hpred ω]
    rw [hpt]; exact (memLp_mulVec Φ hδ i).add (memLp_mulVec G hw i)
  have hmean : ∫ ω, w ω j ∂P = 0 := by simpa [vecMean_apply] using congr_fun hwm j
  have hij := congr_fun (congr_fun hcov i) j
  rw [Matrix.of_apply, covariance_eq_sub hlp (hw j), hmean, mul_zero, sub_zero] at hij
  simpa [Matrix.of_apply] using hij

/-- Second-order predicted state error covariance `vecCov P δxPred = predCov Φ (G Q Gᵀ) Pprev`. -/
theorem vecCov_predError_of_eq [Fintype nw] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (Φ : Matrix nx nx ℝ) (G : Matrix nx nw ℝ)
    (Q : Matrix nw nw ℝ) (Pprev : Matrix nx nx ℝ) (δxPrev δxPred : Ω → nx → ℝ)
    (w : Ω → nw → ℝ) (hpred : ∀ ω, δxPred ω = Φ *ᵥ δxPrev ω + G *ᵥ w ω)
    (hδ : ∀ i, MemLp (fun ω ↦ δxPrev ω i) 2 P) (hw : ∀ i, MemLp (fun ω ↦ w ω i) 2 P)
    (hδw : IsVecUncorrelated P δxPrev w)
    (hPprev : vecCov P δxPrev = Pprev) (hQ : vecCov P w = Q) :
    vecCov P δxPred = predCov Φ (procNoiseCov G Q) Pprev := by
  have hrew : δxPred = fun ω ↦ Φ *ᵥ δxPrev ω + G *ᵥ w ω := funext hpred
  have hunc : IsVecUncorrelated P (fun ω ↦ Φ *ᵥ δxPrev ω) (fun ω ↦ G *ᵥ w ω) :=
    isVecUncorrelated_mulVec_right (fun i ↦ memLp_mulVec Φ hδ i) hw
      (isVecUncorrelated_mulVec_left hδ hw hδw Φ) G
  rw [hrew, vecCov_add_of_isVecUncorrelated (fun i ↦ memLp_mulVec Φ hδ i)
    (fun i ↦ memLp_mulVec G hw i) hunc, vecCov_mulVec Φ hδ, vecCov_mulVec G hw,
    hPprev, hQ, predCov_def, procNoiseCov_def]

/-- Second-order error covariance of the backward-time DSKF update equals `bwdCovLoss`. -/
theorem vecCov_bwdUpdError [Fintype nu] [Fintype nw] [Fintype nz] [DecidableEq nx]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (Φ Φinv : Matrix nx nx ℝ)
    (hΦ : Φinv * Φ = 1) (B : Matrix nx nu ℝ) (G : Matrix nx nw ℝ) (Q : Matrix nw nw ℝ)
    (Pprev : Matrix nx nx ℝ) (K : Matrix nx nz ℝ) (u : nu → ℝ)
    (xPrev xhatPrev xCur : Ω → nx → ℝ) (w : Ω → nw → ℝ) (v y : Ω → nz → ℝ)
    (hx : ∀ ω, xCur ω = Φ *ᵥ xPrev ω + B *ᵥ u + G *ᵥ w ω)
    (hy : ∀ ω, y ω = scAugMeasMat Hprev Hcur *ᵥ scAugState (xPrev ω) (xCur ω) + v ω)
    (hδ : ∀ i, MemLp (fun ω ↦ (xPrev ω - xhatPrev ω) i) 2 P)
    (hw : ∀ i, MemLp (fun ω ↦ w ω i) 2 P) (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 P)
    (hδw : IsVecUncorrelated P (fun ω ↦ xPrev ω - xhatPrev ω) w)
    (hδv : IsVecUncorrelated P (fun ω ↦ xPrev ω - xhatPrev ω) v)
    (hwv : IsVecUncorrelated P w v)
    (hPprev : vecCov P (fun ω ↦ xPrev ω - xhatPrev ω) = Pprev)
    (hQ : vecCov P w = Q) (hR : vecCov P v = R) :
    vecCov P (fun ω ↦
      xCur ω - (predState Φ B u (xhatPrev ω) +
        K *ᵥ bwdInnov Hprev Hcur Φinv B u (y ω) (predState Φ B u (xhatPrev ω)))) =
      bwdCovLoss Hprev Hcur R Φinv (procNoiseCov G Q) (predCov Φ (procNoiseCov G Q) Pprev) K := by
  let A : Matrix nx nx ℝ := 1 - K * bwdH Hprev Hcur Φinv
  let J : Matrix nz nx ℝ := bwdJ Hprev Φinv
  have herr : (fun ω ↦ xCur ω - (predState Φ B u (xhatPrev ω) +
      K *ᵥ bwdInnov Hprev Hcur Φinv B u (y ω) (predState Φ B u (xhatPrev ω)))) =
      fun ω ↦ (A * Φ) *ᵥ (xPrev ω - xhatPrev ω) + ((A + K * J) * G) *ᵥ w ω - K *ᵥ v ω := by
    ext ω i
    rw [bwdUpdError_eq Hprev Hcur Φ Φinv hΦ B G K u (xPrev ω) (xCur ω)
      (predState Φ B u (xhatPrev ω)) (w ω) (v ω) (y ω) (hx ω) (hy ω),
      predError_eq Φ B G u (xPrev ω) (xhatPrev ω) (xCur ω) (w ω) (hx ω)]
    simp only [A, J, Matrix.mulVec_add, Matrix.add_mul, Matrix.add_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
    simp only [add_assoc]
  have hSSymm : (procNoiseCov G Q).IsSymm := isSymm_procNoiseCov G (hQ ▸ isSymm_vecCov P w)
  rw [herr, vecCov_mulVec_add_mulVec_sub_mulVec _ _ _ hδ hw hv hδw hδv hwv, hPprev, hQ, hR,
    bwdCovLoss_def, predCov_def, bwdN_def, bwdR_def]
  change (A * Φ) * Pprev * (A * Φ)ᵀ + ((A + K * J) * G) * Q * ((A + K * J) * G)ᵀ + K * R * Kᵀ =
    A * (Φ * Pprev * Φᵀ + procNoiseCov G Q) * Aᵀ + A * (J * procNoiseCov G Q)ᵀ * Kᵀ +
      K * (J * procNoiseCov G Q) * Aᵀ + K * (J * procNoiseCov G Q * Jᵀ + R) * Kᵀ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_add,
    Matrix.transpose_mul, hSSymm.eq]
  simp only [procNoiseCov_def, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-! #### Exact Reduction to `CorrelatedNoiseKalman` -/

/-- Identification of `bwdInnovCov` with `kalmanCorrInnovCov` for `C := -(bwdN Hprev Φinv S)ᵀ`. -/
theorem bwdInnovCov_eq_kalmanCorrInnovCov (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (Φinv S Ppred : Matrix nx nx ℝ) :
    bwdInnovCov Hprev Hcur R Φinv S Ppred =
      kalmanCorrInnovCov (bwdH Hprev Hcur Φinv) (bwdR Hprev R Φinv S)
        (-(bwdN Hprev Φinv S)ᵀ) Ppred := by
  rw [bwdInnovCov_def, kalmanCorrInnovCov_def, Matrix.transpose_neg, Matrix.transpose_transpose,
    Matrix.mul_neg, Matrix.neg_mul]
  abel

/-- Identification of `bwdGain` with `kalmanCorrFilterGain` for `C := -(bwdN Hprev Φinv S)ᵀ`. -/
theorem bwdGain_eq_kalmanCorrFilterGain [Fintype nz] [DecidableEq nz]
    (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (Φinv S Ppred : Matrix nx nx ℝ) :
    bwdGain Hprev Hcur R Φinv S Ppred =
      kalmanCorrFilterGain (bwdH Hprev Hcur Φinv) (bwdR Hprev R Φinv S)
        (-(bwdN Hprev Φinv S)ᵀ) Ppred := by
  rw [bwdGain_def, kalmanCorrFilterGain_def, ← bwdInnovCov_eq_kalmanCorrInnovCov, sub_eq_add_neg]

/-- Identification of `bwdCovLoss` with `kalmanCorrJosephCov` for
`C := -(bwdN Hprev Φinv S)ᵀ`. -/
theorem bwdCovLoss_eq_kalmanCorrJosephCov [Fintype nz] [DecidableEq nx]
    (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) (Φinv S Ppred : Matrix nx nx ℝ)
    (K : Matrix nx nz ℝ) :
    bwdCovLoss Hprev Hcur R Φinv S Ppred K =
      kalmanCorrJosephCov (bwdH Hprev Hcur Φinv) (bwdR Hprev R Φinv S)
        (-(bwdN Hprev Φinv S)ᵀ) Ppred K := by
  simp only [bwdCovLoss_def, kalmanCorrJosephCov_def, Matrix.transpose_neg,
    Matrix.transpose_transpose, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]

/-! #### Sum Factorization, Joint Block Positivity, and Backward Optimality -/

/-- Sum-of-congruences factorization of `bwdInnovCov` at `predCov Φ S Pprev` when `S` is
symmetric. -/
theorem bwdInnovCov_eq_sum (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (Φ Φinv : Matrix nx nx ℝ) {S : Matrix nx nx ℝ} (hS : S.IsSymm) (Pprev : Matrix nx nx ℝ) :
    bwdInnovCov Hprev Hcur R Φinv S (predCov Φ S Pprev) =
      (bwdH Hprev Hcur Φinv * Φ) * Pprev * (bwdH Hprev Hcur Φinv * Φ)ᵀ +
        Hcur * S * Hcurᵀ + R := by
  simp only [bwdInnovCov_def, predCov_def, bwdH_def, bwdN_def, bwdR_def, Matrix.transpose_add,
    Matrix.transpose_mul, hS.eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- Joint covariance block matrix of `(δx⁻, ν_eff)` in the backward-time DSKF is PSD. -/
theorem fromBlocks_bwd_posSemidef [Finite nz] (Hprev : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (Φ Φinv : Matrix nx nx ℝ) {S Pprev : Matrix nx nx ℝ}
    (hPprev : Pprev.PosSemidef) (hS : S.PosSemidef) (hR : R.PosDef) :
    (Matrix.fromBlocks (predCov Φ S Pprev) (-(bwdN Hprev Φinv S)ᵀ)
      (-(bwdN Hprev Φinv S)) (bwdR Hprev R Φinv S)).PosSemidef := by
  classical
  let _ := Fintype.ofFinite nz
  let A₁ : Matrix (nx ⊕ nz) nx ℝ := Matrix.fromRows Φ 0
  let A₂ : Matrix (nx ⊕ nz) nx ℝ := Matrix.fromRows (1 : Matrix nx nx ℝ) (-bwdJ Hprev Φinv)
  let A₃ : Matrix (nx ⊕ nz) nz ℝ := Matrix.fromRows 0 (1 : Matrix nz nz ℝ)
  have h1 : A₁ * Pprev * A₁ᵀ = Matrix.fromBlocks (Φ * Pprev * Φᵀ) 0 0 0 := by
    dsimp [A₁]
    rw [Matrix.transpose_fromRows, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
    simp
  have h2 : A₂ * S * A₂ᵀ = Matrix.fromBlocks S (-(bwdN Hprev Φinv S)ᵀ)
      (-(bwdN Hprev Φinv S)) (bwdJ Hprev Φinv * S * (bwdJ Hprev Φinv)ᵀ) := by
    dsimp [A₂]
    rw [Matrix.transpose_fromRows, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
    simp [bwdN_def, hS.isHermitian.isSymm.eq]
  have h3 : A₃ * R * A₃ᵀ = Matrix.fromBlocks 0 0 0 R := by
    dsimp [A₃]
    rw [Matrix.transpose_fromRows, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
    simp
  have hsplit : Matrix.fromBlocks (predCov Φ S Pprev) (-(bwdN Hprev Φinv S)ᵀ)
      (-(bwdN Hprev Φinv S)) (bwdR Hprev R Φinv S) =
      A₁ * Pprev * A₁ᵀ + A₂ * S * A₂ᵀ + A₃ * R * A₃ᵀ := by
    rw [h1, h2, h3, Matrix.fromBlocks_add, Matrix.fromBlocks_add, predCov_def, bwdR_def]
    simp [Matrix.mul_assoc]
  rw [hsplit]
  exact ((hPprev.mul_mul_conjTranspose_same A₁).add (hS.mul_mul_conjTranspose_same A₂)).add
    (hR.posSemidef.mul_mul_conjTranspose_same A₃)

/-- Symmetry of `bwdInnovCov` whenever `Ppred`, `S`, and `R` are symmetric. -/
theorem isSymm_bwdInnovCov (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (Φinv : Matrix nx nx ℝ) {S Ppred : Matrix nx nx ℝ} (hPpred : Ppred.IsSymm) (hS : S.IsSymm)
    (hR : R.IsSymm) : (bwdInnovCov Hprev Hcur R Φinv S Ppred).IsSymm := by
  rw [bwdInnovCov_eq_kalmanCorrInnovCov]
  exact isSymm_kalmanCorrInnovCov _ _ hPpred (isSymm_bwdR Hprev Φinv hS hR)

/-- Positive definiteness of `bwdInnovCov` at `predCov Φ S Pprev` when `Pprev, S ⪰ 0` and
`R ≻ 0`. -/
theorem posDef_bwdInnovCov [Finite nz] (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (Φ Φinv : Matrix nx nx ℝ) {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.PosSemidef)
    (hS : S.PosSemidef) (hR : R.PosDef) :
    (bwdInnovCov Hprev Hcur R Φinv S (predCov Φ S Pprev)).PosDef := by
  rw [bwdInnovCov_eq_sum Hprev Hcur R Φ Φinv hS.isHermitian.isSymm Pprev]
  exact hR.posSemidef_add
    ((hPprev.mul_mul_conjTranspose_same _).add (hS.mul_mul_conjTranspose_same _))

/-- Invertibility of `bwdInnovCov` at `predCov Φ S Pprev` when `Pprev, S ⪰ 0` and
`R ≻ 0`. -/
theorem isUnit_bwdInnovCov [Fintype nz] [DecidableEq nz] (Hprev Hcur : Matrix nz nx ℝ)
    {R : Matrix nz nz ℝ} (Φ Φinv : Matrix nx nx ℝ) {S Pprev : Matrix nx nx ℝ}
    (hPprev : Pprev.PosSemidef) (hS : S.PosSemidef) (hR : R.PosDef) :
    IsUnit (bwdInnovCov Hprev Hcur R Φinv S (predCov Φ S Pprev)) :=
  (posDef_bwdInnovCov Hprev Hcur Φ Φinv hPprev hS hR).isUnit

/-- Exact Fréchet derivative of $K \mapsto \mathrm{tr}(\mathrm{bwdCovLoss}(K))$. -/
theorem hasFDerivAt_trace_bwdCovLoss [Fintype nz] [DecidableEq nx]
    (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} (Φinv : Matrix nx nx ℝ)
    {S Ppred : Matrix nx nx ℝ} (hPpred : Ppred.IsSymm) (hS : S.IsSymm) (hR : R.IsSymm)
    (K : Matrix nx nz ℝ) :
    HasFDerivAt (fun K' ↦ (bwdCovLoss Hprev Hcur R Φinv S Ppred K').trace)
      ((2 : ℝ) • Matrix.traceMulTransposeCLM
        (K * bwdInnovCov Hprev Hcur R Φinv S Ppred -
          (Ppred * (bwdH Hprev Hcur Φinv)ᵀ - (bwdN Hprev Φinv S)ᵀ))) K := by
  have hfun : (fun K' ↦ (bwdCovLoss Hprev Hcur R Φinv S Ppred K').trace) =
      fun K' ↦ (kalmanCorrJosephCov (bwdH Hprev Hcur Φinv) (bwdR Hprev R Φinv S)
        (-(bwdN Hprev Φinv S)ᵀ) Ppred K').trace := by
    ext K'; rw [bwdCovLoss_eq_kalmanCorrJosephCov]
  rw [hfun, bwdInnovCov_eq_kalmanCorrInnovCov, sub_eq_add_neg (Ppred * (bwdH Hprev Hcur Φinv)ᵀ)]
  exact hasFDerivAt_trace_kalmanCorrJosephCov _ _ hPpred (isSymm_bwdR Hprev Φinv hS hR) K

section BackwardOptimality
variable [Fintype nz] [DecidableEq nx] [DecidableEq nz]

/-- Equivalence of `bwdCovUpdate` and `kalmanCorrMeasUpdateCov`. -/
theorem bwdCovUpdate_eq_kalmanCorrMeasUpdateCov (Hprev Hcur : Matrix nz nx ℝ)
    {R : Matrix nz nz ℝ} (Φinv : Matrix nx nx ℝ) {S Ppred : Matrix nx nx ℝ}
    (hPpred : Ppred.IsSymm) (hS : S.IsSymm) (hR : R.IsSymm)
    (hU : IsUnit (bwdInnovCov Hprev Hcur R Φinv S Ppred)) :
    bwdCovUpdate Hprev Hcur R Φinv S Ppred =
      kalmanCorrMeasUpdateCov (bwdH Hprev Hcur Φinv) (bwdR Hprev R Φinv S)
        (-(bwdN Hprev Φinv S)ᵀ) Ppred := by
  rw [bwdCovUpdate_def, bwdCovLoss_eq_kalmanCorrJosephCov, bwdGain_eq_kalmanCorrFilterGain]
  rw [bwdInnovCov_eq_kalmanCorrInnovCov] at hU
  exact (kalmanCorrMeasUpdateCov_eq_joseph (bwdH Hprev Hcur Φinv) (-(bwdN Hprev Φinv S)ᵀ)
    hPpred (isSymm_bwdR Hprev Φinv hS hR) hU).symm

/-- Positive semidefiniteness of `bwdCovUpdate` at `predCov Φ S Pprev` when `Pprev, S ⪰ 0`
and `R ≻ 0`. -/
theorem posSemidef_bwdCovUpdate (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (Φ Φinv : Matrix nx nx ℝ) {S Pprev : Matrix nx nx ℝ} (hPprev : Pprev.PosSemidef)
    (hS : S.PosSemidef) (hR : R.PosDef) :
    (bwdCovUpdate Hprev Hcur R Φinv S (predCov Φ S Pprev)).PosSemidef := by
  rw [bwdCovUpdate_def, bwdCovLoss_eq_kalmanCorrJosephCov]
  exact posSemidef_kalmanCorrJosephCov _
    (fromBlocks_bwd_posSemidef Hprev Φ Φinv hPprev hS hR) _

/-- Symmetry of `bwdCovUpdate` whenever `Ppred`, `S`, and `R` are symmetric. -/
theorem isSymm_bwdCovUpdate (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (Φinv : Matrix nx nx ℝ) {S Ppred : Matrix nx nx ℝ} (hPpred : Ppred.IsSymm) (hS : S.IsSymm)
    (hR : R.IsSymm) : (bwdCovUpdate Hprev Hcur R Φinv S Ppred).IsSymm := by
  rw [bwdCovUpdate_def, bwdCovLoss_eq_kalmanCorrJosephCov]
  exact isSymm_kalmanCorrJosephCov _ _ hPpred (isSymm_bwdR Hprev Φinv hS hR) _

/-- Loewner optimality of `bwdGain` among all candidate linear gains `K`. -/
theorem bwdCovLoss_loewner_le (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (Φinv : Matrix nx nx ℝ) {S Ppred : Matrix nx nx ℝ} (hPpred : Ppred.IsSymm) (hS : S.IsSymm)
    (hR : R.IsSymm) (hL : (bwdInnovCov Hprev Hcur R Φinv S Ppred).PosDef) (K : Matrix nx nz ℝ) :
    open scoped MatrixOrder in
      bwdCovUpdate Hprev Hcur R Φinv S Ppred ≤ bwdCovLoss Hprev Hcur R Φinv S Ppred K := by
  rw [bwdCovUpdate_eq_kalmanCorrMeasUpdateCov Hprev Hcur Φinv hPpred hS hR hL.isUnit,
    bwdCovLoss_eq_kalmanCorrJosephCov]
  rw [bwdInnovCov_eq_kalmanCorrInnovCov] at hL
  exact kalmanCorr_loewner_le _ _ _ hPpred hL K

/-- Minimum-variance trace optimality of `bwdGain` among all candidate gains `K`. -/
theorem trace_bwdCovUpdate_le (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (Φinv : Matrix nx nx ℝ) {S Ppred : Matrix nx nx ℝ} (hPpred : Ppred.IsSymm) (hS : S.IsSymm)
    (hR : R.IsSymm) (hL : (bwdInnovCov Hprev Hcur R Φinv S Ppred).PosDef) (K : Matrix nx nz ℝ) :
    (bwdCovUpdate Hprev Hcur R Φinv S Ppred).trace ≤
      (bwdCovLoss Hprev Hcur R Φinv S Ppred K).trace := by
  rw [bwdCovUpdate_eq_kalmanCorrMeasUpdateCov Hprev Hcur Φinv hPpred hS hR hL.isUnit,
    bwdCovLoss_eq_kalmanCorrJosephCov]
  rw [bwdInnovCov_eq_kalmanCorrInnovCov] at hL
  exact trace_kalmanCorrMeasUpdateCov_le _ _ _ hPpred hL K

/-- Uniqueness of the trace-optimal backward-time DSKF gain `bwdGain`. -/
theorem trace_bwdCovLoss_eq_bwdCovUpdate_iff (Hprev Hcur : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (Φinv : Matrix nx nx ℝ) {S Ppred : Matrix nx nx ℝ} (hPpred : Ppred.IsSymm) (hS : S.IsSymm)
    (hR : R.IsSymm) (hL : (bwdInnovCov Hprev Hcur R Φinv S Ppred).PosDef) (K : Matrix nx nz ℝ) :
    (bwdCovLoss Hprev Hcur R Φinv S Ppred K).trace =
        (bwdCovUpdate Hprev Hcur R Φinv S Ppred).trace ↔
      K = bwdGain Hprev Hcur R Φinv S Ppred := by
  rw [bwdCovUpdate_eq_kalmanCorrMeasUpdateCov Hprev Hcur Φinv hPpred hS hR hL.isUnit,
    bwdCovLoss_eq_kalmanCorrJosephCov, bwdGain_eq_kalmanCorrFilterGain]
  rw [bwdInnovCov_eq_kalmanCorrInnovCov] at hL
  exact trace_kalmanCorrJosephCov_eq_measUpdateCov_iff _ _ _ hPpred hL K

/-- First-order characterization of the trace-optimal backward-time DSKF gain. -/
theorem fderiv_trace_bwdCovLoss_eq_zero_iff (Hprev Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (Φinv S Ppred : Matrix nx nx ℝ) (hPpred : Ppred.IsSymm)
    (hL : (bwdInnovCov Hprev Hcur R Φinv S Ppred).PosDef) (K : Matrix nx nz ℝ) :
    fderiv ℝ (fun K' ↦ (bwdCovLoss Hprev Hcur R Φinv S Ppred K').trace) K = 0 ↔
      K = bwdGain Hprev Hcur R Φinv S Ppred := by
  have hfun : (fun K' ↦ (bwdCovLoss Hprev Hcur R Φinv S Ppred K').trace) =
      fun K' ↦ (kalmanCorrJosephCov (bwdH Hprev Hcur Φinv) (bwdR Hprev R Φinv S)
        (-(bwdN Hprev Φinv S)ᵀ) Ppred K').trace := by
    ext K'; rw [bwdCovLoss_eq_kalmanCorrJosephCov]
  rw [hfun, bwdGain_eq_kalmanCorrFilterGain]
  rw [bwdInnovCov_eq_kalmanCorrInnovCov] at hL
  exact fderiv_trace_kalmanCorrJosephCov_eq_zero_iff _ _ _ hPpred hL K

end BackwardOptimality

/-! #### Recovery of Traditional Kalman Filter at `Hprev = 0` -/

section TraditionalKFRecovery

/-- When `Hprev = 0`, the pulled-back measurement matrix `bwdJ` vanishes. -/
@[simp] theorem bwdJ_zero (Φinv : Matrix nx nx ℝ) : bwdJ (0 : Matrix nz nx ℝ) Φinv = 0 := by
  rw [bwdJ_def, Matrix.zero_mul]

/-- When `Hprev = 0`, the effective measurement matrix `bwdH` reduces to `Hcur`. -/
@[simp] theorem bwdH_zero (Hcur : Matrix nz nx ℝ) (Φinv : Matrix nx nx ℝ) :
    bwdH (0 : Matrix nz nx ℝ) Hcur Φinv = Hcur := by
  rw [bwdH_def, bwdJ_zero, zero_add]

/-- When `Hprev = 0`, the cross-covariance factor `bwdN` vanishes. -/
@[simp] theorem bwdN_zero (Φinv S : Matrix nx nx ℝ) :
    bwdN (0 : Matrix nz nx ℝ) Φinv S = 0 := by
  rw [bwdN_def, bwdJ_zero, Matrix.zero_mul]

/-- When `Hprev = 0`, the effective measurement noise covariance `bwdR` reduces to `R`. -/
@[simp] theorem bwdR_zero (R : Matrix nz nz ℝ) (Φinv S : Matrix nx nx ℝ) :
    bwdR (0 : Matrix nz nx ℝ) R Φinv S = R := by
  rw [bwdR_def, bwdJ_zero, Matrix.zero_mul, Matrix.zero_mul, zero_add]

/-- When `Hprev = 0`, `bwdInnov` reduces to the traditional innovation `y - Hcur *ᵥ xhatPred`. -/
@[simp] theorem bwdInnov_zero [Fintype nu] (Hcur : Matrix nz nx ℝ) (Φinv : Matrix nx nx ℝ)
    (B : Matrix nx nu ℝ) (u : nu → ℝ) (y : nz → ℝ) (xhatPred : nx → ℝ) :
    bwdInnov (0 : Matrix nz nx ℝ) Hcur Φinv B u y xhatPred = y - Hcur *ᵥ xhatPred := by
  rw [bwdInnov_def, bwdH_zero, bwdJ_zero, Matrix.zero_mulVec, add_zero]

/-- When `Hprev = 0`, `bwdInnovCov` reduces to `kalmanInnovCov Hcur R Ppred`. -/
@[simp] theorem bwdInnovCov_zero (Hcur : Matrix nz nx ℝ) (R : Matrix nz nz ℝ)
    (Φinv S Ppred : Matrix nx nx ℝ) :
    bwdInnovCov (0 : Matrix nz nx ℝ) Hcur R Φinv S Ppred = kalmanInnovCov Hcur R Ppred := by
  rw [bwdInnovCov_eq_kalmanCorrInnovCov, bwdH_zero, bwdR_zero, bwdN_zero, Matrix.transpose_zero,
    neg_zero, kalmanCorrInnovCov_zero]

/-- When `Hprev = 0`, `bwdGain` reduces to `kalmanFilterGain Hcur R Ppred`. -/
@[simp] theorem bwdGain_zero [Fintype nz] [DecidableEq nz] (Hcur : Matrix nz nx ℝ)
    (R : Matrix nz nz ℝ) (Φinv S Ppred : Matrix nx nx ℝ) :
    bwdGain (0 : Matrix nz nx ℝ) Hcur R Φinv S Ppred = kalmanFilterGain Hcur R Ppred := by
  rw [bwdGain_eq_kalmanCorrFilterGain, bwdH_zero, bwdR_zero, bwdN_zero, Matrix.transpose_zero,
    neg_zero, kalmanCorrFilterGain_zero]

/-- When `Hprev = 0`, `bwdCovLoss` reduces to the standard Joseph covariance form. -/
@[simp] theorem bwdCovLoss_zero [Fintype nz] [DecidableEq nx] (Hcur : Matrix nz nx ℝ)
    (R : Matrix nz nz ℝ) (Φinv S Ppred : Matrix nx nx ℝ) (K : Matrix nx nz ℝ) :
    bwdCovLoss (0 : Matrix nz nx ℝ) Hcur R Φinv S Ppred K =
      (1 - K * Hcur) * Ppred * (1 - K * Hcur)ᵀ + K * R * Kᵀ := by
  rw [bwdCovLoss_eq_kalmanCorrJosephCov, bwdH_zero, bwdR_zero, bwdN_zero, Matrix.transpose_zero,
    neg_zero, kalmanCorrJosephCov_zero]

/-- When `Hprev = 0`, `bwdCovUpdate` reduces to `kalmanMeasUpdateCov Hcur R Ppred` under
`Ppred ⪰ 0` and `R ≻ 0`. -/
theorem bwdCovUpdate_zero [Fintype nz] [DecidableEq nx] [DecidableEq nz] (Hcur : Matrix nz nx ℝ)
    {R : Matrix nz nz ℝ} (Φinv S : Matrix nx nx ℝ) {Ppred : Matrix nx nx ℝ}
    (hPpred : Ppred.PosSemidef) (hR : R.PosDef) :
    bwdCovUpdate (0 : Matrix nz nx ℝ) Hcur R Φinv S Ppred =
      kalmanMeasUpdateCov Hcur R Ppred := by
  rw [bwdCovUpdate_def, bwdCovLoss_zero, bwdGain_zero]
  exact (kalmanMeasUpdateCov_eq_joseph Hcur hPpred hR).symm

end TraditionalKFRecovery

end BackwardDSKFDerivation

end Papers.arxiv_2508_21260

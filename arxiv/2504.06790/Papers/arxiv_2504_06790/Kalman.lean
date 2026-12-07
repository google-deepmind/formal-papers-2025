module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Analog
   Computing for Signal Processing and Communications -- Part I: Computing with Microwave
   Networks", arXiv:2504.06790 (v3), https://arxiv.org/abs/2504.06790v3. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06790.LMMSE

/-!
# Analog Computing for the Kalman Filter

Formalizes Section V (`sec:kalman`) of Matteo Nerini and Bruno Clerckx, *Analog Computing for
Signal Processing and Communications -- Part I: Computing with Microwave Networks*
(`arXiv:2504.06790v3`):

* Discrete-time complex Kalman filter prediction and correction equations
  (`eq:Kalman1`–`eq:Kalman5`) and standard digital recursion (Algorithm 4, `alg:Kalman-digital`).
* Table II (`tab:MiLAC-Kalman`) algebraic identifications between the three matrix-inversion
  expressions in the Kalman filter and the MiLAC block-output operators.
* Hybrid analog-digital Kalman filter recursion (Algorithm 5, `alg:Kalman-analog`) operating on
  precision matrices $\mathbf{R}_{t-1\mid t-1}^{-1} \mapsto \mathbf{R}_{t\mid t}^{-1}$ via
  Algorithms 1–3, and proof that its state estimate $\hat{\mathbf{x}}_{t\mid t}$ and precision
  matrix $\mathbf{R}_{t\mid t}^{-1}$ match Algorithm 4 identically.
* Real-operation complexity expressions $26 X^2 + 12 X Y$ (Algorithm 5) versus
  $24 X^3 + 16 X^2 Y + 8 X Y^2 + 8 Y^3 / 3$ (Algorithm 4) from Section V.B.

## Main declarations

* `Papers.arxiv_2504_06790.kalmanPredictState`,
  `Papers.arxiv_2504_06790.kalmanPredictCov`,
  `Papers.arxiv_2504_06790.kalmanGain`,
  `Papers.arxiv_2504_06790.kalmanCorrectState`,
  `Papers.arxiv_2504_06790.kalmanCorrectCov`,
  `Papers.arxiv_2504_06790.kalmanDigitalStep`: digital Kalman filter equations
  (`eq:Kalman1`–`eq:Kalman5`) and Algorithm 4 (`alg:Kalman-digital`).
* `Papers.arxiv_2504_06790.kalmanTable2_invPredictedCov`,
  `Papers.arxiv_2504_06790.kalmanTable2_stateCorrection`,
  `Papers.arxiv_2504_06790.kalmanTable2_posteriorCov`: Table II (`tab:MiLAC-Kalman`) MiLAC
  block identifications.
* `Papers.arxiv_2504_06790.kalmanAnalogStep`,
  `Papers.arxiv_2504_06790.kalmanAnalogStep_eq_kalmanDigitalStep`: Algorithm 5
  (`alg:Kalman-analog`) and exact equivalence with Algorithm 4.

## Source correspondence

* `main.tex`, Section `\label{sec:kalman}`:
  * `\label{eq:Kalman1}`–`\label{eq:Kalman5}`, Algorithm 4:
    `kalmanPredictState`, `kalmanPredictCov`, `kalmanGain`, `kalmanCorrectState`,
    `kalmanCorrectCov`, `kalmanDigitalStep`.
  * Table II: `kalmanTable2_invPredictedCov`,
    `kalmanTable2_stateCorrection`, `kalmanTable2_posteriorCov`.
  * Algorithm 5: `kalmanAnalogStep`,
    `kalmanAnalogStep_eq_kalmanDigitalStep`.
  * Remark 5 (Section V.B complexity): `kalmanMilacOps`, `kalmanDigitalOps`.

## Formalization Notes

* In Algorithm 4 (`alg:Kalman-digital`) and Algorithm 5 (`alg:Kalman-analog`), `main.tex` omits
  the current observation vector $\mathbf{y}_t \in \mathbb{C}^{Y \times 1}$ from the `\REQUIRE`
  line even though $\mathbf{y}_t$ is consumed in the correction phase (Step 4 of Algorithm 4;
  Step 3 of Algorithm 5).
* In Algorithm 5 (`alg:Kalman-analog`), Step 4 invokes Algorithm 1 (`alg:LMMSE`, whose required
  inputs are $(\mathbf{y}, \mathbf{H}, \mathbf{C}_{\mathbf{x}}^{-1}, \mathbf{C}_{\mathbf{n}})$
  matching $\hat{\mathbf{x}}_{\mathrm{LMMSE}} = (\mathbf{H}^H \mathbf{C}_{\mathbf{n}}^{-1}
  \mathbf{H} + \mathbf{C}_{\mathbf{x}}^{-1})^{-1} \mathbf{H}^H
  \mathbf{C}_{\mathbf{n}}^{-1} \mathbf{y}$) with permuted arguments
  $(\bar{\mathbf{y}}_t, \mathbf{H}_t^H, \mathbf{N}, \mathbf{R}_{t\mid t-1}^{-1})$ instead of
  $(\bar{\mathbf{y}}_t, \mathbf{H}_t, \mathbf{R}_{t\mid t-1}^{-1}, \mathbf{N})$, and Step 6
  invokes Algorithm 2 (`alg:covariance`, whose required inputs are
  $(\mathbf{H}, \mathbf{C}_{\mathbf{x}}^{-1}, \mathbf{C}_{\mathbf{n}})$ matching
  $\mathbf{C}_{\mathbf{e}} = (\mathbf{H}^H \mathbf{C}_{\mathbf{n}}^{-1} \mathbf{H} +
  \mathbf{C}_{\mathbf{x}}^{-1})^{-1}$) with $(\mathbf{A}_t^H, \mathbf{R}_{t-1\mid t-1}^{-1},
  \mathbf{N})$ instead of $(\mathbf{H}_t, \mathbf{R}_{t\mid t-1}^{-1}, \mathbf{N})$. Both
  corrected calls are formalized in `kalmanAnalogStep` and proved exact in
  `kalmanAnalogStep_eq_kalmanDigitalStep`.
-/

@[expose] public section

namespace Papers.arxiv_2504_06790

open Matrix
open scoped ComplexOrder

section KalmanFilter

variable {ιX ιY : Type*} [Fintype ιX] [Fintype ιY] [DecidableEq ιX] [DecidableEq ιY]

/-- Kalman filter a priori state prediction (`eq:Kalman1`, Algorithm 4 Step 1):
$\hat{\mathbf{x}}_{t\mid t-1} = \mathbf{A}_t \hat{\mathbf{x}}_{t-1\mid t-1}$. -/
def kalmanPredictState (A : Matrix ιX ιX ℂ) (xHatPrev : ιX → ℂ) : ιX → ℂ :=
  A *ᵥ xHatPrev

/-- Kalman filter a priori error covariance prediction (`eq:Kalman2`, Algorithm 4 Step 2):
$\mathbf{R}_{t\mid t-1} = \mathbf{A}_t \mathbf{R}_{t-1\mid t-1} \mathbf{A}_t^H + \mathbf{M}$. -/
def kalmanPredictCov (A : Matrix ιX ιX ℂ) (RPrev : Matrix ιX ιX ℂ) (M : Matrix ιX ιX ℂ) :
    Matrix ιX ιX ℂ :=
  A * RPrev * Aᴴ + M

/-- Kalman gain (`eq:Kalman3`, Algorithm 4 Step 3):
$\mathbf{K}_t = \mathbf{R}_{t\mid t-1} \mathbf{H}_t^H
(\mathbf{H}_t \mathbf{R}_{t\mid t-1} \mathbf{H}_t^H + \mathbf{N})^{-1}$. -/
noncomputable def kalmanGain (H : Matrix ιY ιX ℂ) (RPred : Matrix ιX ιX ℂ)
    (N : Matrix ιY ιY ℂ) : Matrix ιX ιY ℂ :=
  RPred * Hᴴ * (H * RPred * Hᴴ + N)⁻¹

/-- Kalman filter a posteriori state correction (`eq:Kalman4`, Algorithm 4 Step 4):
$\hat{\mathbf{x}}_{t\mid t} = \hat{\mathbf{x}}_{t\mid t-1} +
\mathbf{K}_t (\mathbf{y}_t - \mathbf{H}_t \hat{\mathbf{x}}_{t\mid t-1})$. -/
def kalmanCorrectState (H : Matrix ιY ιX ℂ) (K : Matrix ιX ιY ℂ) (xPred : ιX → ℂ)
    (y : ιY → ℂ) : ιX → ℂ :=
  xPred + K *ᵥ (y - H *ᵥ xPred)

/-- Kalman filter a posteriori error covariance correction (`eq:Kalman5`, Algorithm 4 Step 5):
$\mathbf{R}_{t\mid t} = (\mathbf{I} - \mathbf{K}_t \mathbf{H}_t)\mathbf{R}_{t\mid t-1}$. -/
def kalmanCorrectCov (H : Matrix ιY ιX ℂ) (K : Matrix ιX ιY ℂ) (RPred : Matrix ιX ιX ℂ) :
    Matrix ιX ιX ℂ :=
  (1 - K * H) * RPred

/-- **Algorithm 4 (`alg:Kalman-digital`)**: single digital Kalman filter time-and-measurement
update $(\hat{\mathbf{x}}_{t-1\mid t-1}, \mathbf{R}_{t-1\mid t-1}) \mapsto
(\hat{\mathbf{x}}_{t\mid t}, \mathbf{R}_{t\mid t})$. -/
noncomputable def kalmanDigitalStep (A : Matrix ιX ιX ℂ) (H : Matrix ιY ιX ℂ)
    (M : Matrix ιX ιX ℂ) (N : Matrix ιY ιY ℂ) (y : ιY → ℂ)
    (xHatPrev : ιX → ℂ) (RPrev : Matrix ιX ιX ℂ) : (ιX → ℂ) × Matrix ιX ιX ℂ :=
  let xPred := kalmanPredictState A xHatPrev
  let RPred := kalmanPredictCov A RPrev M
  let K := kalmanGain H RPred N
  (kalmanCorrectState H K xPred y, kalmanCorrectCov H K RPred)

/-- **Table II, Row 1 (`tab:MiLAC-Kalman`)**: for
$\mathbf{P} = \begin{bmatrix} \mathbf{M} & \mathbf{A}_t \\
\mathbf{A}_t^H & -\mathbf{R}_{t-1\mid t-1}^{-1} \end{bmatrix}$, the top-left inverse block
recovers $\mathbf{R}_{t\mid t-1}^{-1} =
(\mathbf{A}_t \mathbf{R}_{t-1\mid t-1} \mathbf{A}_t^H + \mathbf{M})^{-1}$, computed via
Algorithm 2 (`algCovariance Y₀ Aᴴ M RPrev⁻¹`). -/
theorem kalmanTable2_invPredictedCov {Y₀ : ℂ} (hY₀ : Y₀ ≠ 0) (A : Matrix ιX ιX ℂ)
    {RPrev M : Matrix ιX ιX ℂ} (hRPrev : RPrev.PosDef) (hM : M.PosDef) :
    algCovariance Y₀ Aᴴ M RPrev⁻¹ = (kalmanPredictCov A RPrev M)⁻¹ := by
  have hMDet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hRDet : IsUnit RPrev.det := (Matrix.isUnit_iff_isUnit_det RPrev).mp hRPrev.isUnit
  have hcov := (algCovariance_eq_lmmseErrCov hY₀ Aᴴ hM.inv hRPrev.inv).2
  simp only [lmmseErrCov2_def, Matrix.conjTranspose_conjTranspose,
    Matrix.nonsing_inv_nonsing_inv M hMDet, Matrix.nonsing_inv_nonsing_inv RPrev hRDet] at hcov
  simpa [kalmanPredictCov, add_comm] using hcov

/-- **Table II, Row 2 (`tab:MiLAC-Kalman`)**: the state innovation correction
$\hat{\mathbf{x}}_{t\mid t} - \hat{\mathbf{x}}_{t\mid t-1} =
\mathbf{R}_{t\mid t-1} \mathbf{H}_t^H
(\mathbf{H}_t \mathbf{R}_{t\mid t-1} \mathbf{H}_t^H + \mathbf{N})^{-1}
(\mathbf{y}_t - \mathbf{H}_t \hat{\mathbf{x}}_{t\mid t-1})$ is computed via Algorithm 1
(`algLMMSE false Y₀ (y - H *ᵥ xPred) H RPred⁻¹ N`). -/
theorem kalmanTable2_stateCorrection {Y₀ : ℂ} (hY₀ : Y₀ ≠ 0) (H : Matrix ιY ιX ℂ)
    {RPred : Matrix ιX ιX ℂ} {N : Matrix ιY ιY ℂ} (hRPred : RPred.PosDef) (hN : N.PosDef)
    (xPred : ιX → ℂ) (y : ιY → ℂ) :
    algLMMSE false Y₀ (y - H *ᵥ xPred) H RPred⁻¹ N =
      kalmanCorrectState H (kalmanGain H RPred N) xPred y - xPred := by
  have hest := (algLMMSE_eq_lmmseEst false hY₀ (y - H *ᵥ xPred) H hRPred hN).2
  simpa [lmmseEst2_def, kalmanCorrectState, kalmanGain] using hest

/-- **Table II, Row 3 (`tab:MiLAC-Kalman`)**: the a posteriori error covariance
$\mathbf{R}_{t\mid t} = (\mathbf{I} - \mathbf{K}_t \mathbf{H}_t)\mathbf{R}_{t\mid t-1}$ equals
$\mathbf{R}_{t\mid t-1} - \mathbf{R}_{t\mid t-1}\mathbf{H}_t^H
(\mathbf{H}_t\mathbf{R}_{t\mid t-1}\mathbf{H}_t^H + \mathbf{N})^{-1}
\mathbf{H}_t\mathbf{R}_{t\mid t-1}$,
computed via Algorithm 2 (`algCovariance Y₀ H RPred⁻¹ N`). -/
theorem kalmanTable2_posteriorCov {Y₀ : ℂ} (hY₀ : Y₀ ≠ 0) (H : Matrix ιY ιX ℂ)
    {RPred : Matrix ιX ιX ℂ} {N : Matrix ιY ιY ℂ} (hRPred : RPred.PosDef) (hN : N.PosDef) :
    algCovariance Y₀ H RPred⁻¹ N = kalmanCorrectCov H (kalmanGain H RPred N) RPred := by
  have hcov := (algCovariance_eq_lmmseErrCov hY₀ H hRPred hN).1
  rw [hcov, lmmseErrCov1_def, kalmanCorrectCov, kalmanGain, Matrix.sub_mul, Matrix.one_mul]

/-- **Algorithm 5 (`alg:Kalman-analog`)**: hybrid analog-digital Kalman filter step mapping
$(\hat{\mathbf{x}}_{t-1\mid t-1}, \mathbf{R}_{t-1\mid t-1}^{-1}) \mapsto
(\hat{\mathbf{x}}_{t\mid t}, \mathbf{R}_{t\mid t}^{-1})$ using:
1. Digital prediction $\hat{\mathbf{x}}_{t\mid t-1} = \mathbf{A}_t \hat{\mathbf{x}}_{t-1\mid t-1}$;
2. Algorithm 2 (`algCovariance Y₀ Aᴴ M RPrevInv`) for $\mathbf{R}_{t\mid t-1}^{-1}$;
3. Digital residual $\bar{\mathbf{y}}_t = \mathbf{y}_t - \mathbf{H}_t \hat{\mathbf{x}}_{t\mid t-1}$;
4. Algorithm 1 (`algLMMSE false Y₀ yBar H RPredInv N`) for $\bar{\mathbf{x}}_{t\mid t}$;
5. Digital state update
   $\hat{\mathbf{x}}_{t\mid t} = \bar{\mathbf{x}}_{t\mid t} + \hat{\mathbf{x}}_{t\mid t-1}$;
6. Algorithm 2 (`algCovariance Y₀ H RPredInv N`) for $\mathbf{R}_{t\mid t}$;
7. Algorithm 3 (`algInversion Y₀ RPost`) for $\mathbf{R}_{t\mid t}^{-1}$. -/
noncomputable def kalmanAnalogStep (Y₀ : ℂ) (A : Matrix ιX ιX ℂ) (H : Matrix ιY ιX ℂ)
    (M : Matrix ιX ιX ℂ) (N : Matrix ιY ιY ℂ) (y : ιY → ℂ)
    (xHatPrev : ιX → ℂ) (RPrevInv : Matrix ιX ιX ℂ) : (ιX → ℂ) × Matrix ιX ιX ℂ :=
  let xPred := kalmanPredictState A xHatPrev
  let RPredInv := algCovariance Y₀ Aᴴ M RPrevInv
  let yBar := y - H *ᵥ xPred
  let xBar := algLMMSE false Y₀ yBar H RPredInv N
  let xPost := xBar + xPred
  let RPost := algCovariance Y₀ H RPredInv N
  let RPostInv := algInversion Y₀ RPost
  (xPost, RPostInv)

/-- **Exact equivalence of Algorithm 5 (`alg:Kalman-analog`) and Algorithm 4
(`alg:Kalman-digital`)**: whenever $Y_0 \neq 0$ and $\mathbf{R}_{t-1\mid t-1}, \mathbf{M},
\mathbf{N}$ are Hermitian positive definite, `kalmanAnalogStep` produces the exact same
a posteriori state estimate $\hat{\mathbf{x}}_{t\mid t}$ and inverse error covariance
$\mathbf{R}_{t\mid t}^{-1}$ as `kalmanDigitalStep`. -/
theorem kalmanAnalogStep_eq_kalmanDigitalStep {Y₀ : ℂ} (hY₀ : Y₀ ≠ 0)
    (A : Matrix ιX ιX ℂ) (H : Matrix ιY ιX ℂ)
    {M RPrev : Matrix ιX ιX ℂ} {N : Matrix ιY ιY ℂ}
    (hRPrev : RPrev.PosDef) (hM : M.PosDef) (hN : N.PosDef)
    (y : ιY → ℂ) (xHatPrev : ιX → ℂ) :
    kalmanAnalogStep Y₀ A H M N y xHatPrev RPrev⁻¹ =
      let dig := kalmanDigitalStep A H M N y xHatPrev RPrev
      (dig.1, dig.2⁻¹) := by
  have hRPred : (kalmanPredictCov A RPrev M).PosDef := by
    rw [kalmanPredictCov, add_comm]
    exact hM.add_mul_posSemidef_mul_conjTranspose hRPrev.posSemidef A
  have hStep2 : algCovariance Y₀ Aᴴ M RPrev⁻¹ = (kalmanPredictCov A RPrev M)⁻¹ :=
    kalmanTable2_invPredictedCov hY₀ A hRPrev hM
  have hStep4 :
      algLMMSE false Y₀ (y - H *ᵥ kalmanPredictState A xHatPrev) H
        (kalmanPredictCov A RPrev M)⁻¹ N =
      kalmanCorrectState H (kalmanGain H (kalmanPredictCov A RPrev M) N)
        (kalmanPredictState A xHatPrev) y - kalmanPredictState A xHatPrev :=
    kalmanTable2_stateCorrection hY₀ H hRPred hN (kalmanPredictState A xHatPrev) y
  have hStep6 :
      algCovariance Y₀ H (kalmanPredictCov A RPrev M)⁻¹ N =
        kalmanCorrectCov H (kalmanGain H (kalmanPredictCov A RPrev M) N)
          (kalmanPredictCov A RPrev M) :=
    kalmanTable2_posteriorCov hY₀ H hRPred hN
  have hStep7 :
      algInversion Y₀
        (kalmanCorrectCov H (kalmanGain H (kalmanPredictCov A RPrev M) N)
          (kalmanPredictCov A RPrev M)) =
      (kalmanCorrectCov H (kalmanGain H (kalmanPredictCov A RPrev M) N)
        (kalmanPredictCov A RPrev M))⁻¹ :=
    algInversion_eq_inv hY₀ _
  simp only [kalmanAnalogStep, kalmanDigitalStep]
  rw [hStep2, hStep4, hStep6, hStep7]
  ext1
  · ext i; simp
  · rfl

/-- Section V.B real-operation complexity for computing one step of the Kalman filter with a MiLAC
(Algorithm 5): $8X^2 + 6X^2 + 8X^2 + 6XY + 2X + 6XY + 4X^2 = 26X^2 + 12XY + 2X$
(approximated in the paper as $26X^2 + 12XY$). -/
def kalmanMilacOpsApprox (X Y : ℕ) : ℕ :=
  26 * X ^ 2 + 12 * X * Y

/-- Section V.B real-operation complexity for computing one step of the Kalman filter digitally
(Algorithm 4): $24 X^3 + 16 X^2 Y + 8 X Y^2 + 8 Y^3 / 3$. -/
def kalmanDigitalOpsApprox (X Y : ℕ) : ℕ :=
  24 * X ^ 3 + 16 * X ^ 2 * Y + 8 * X * Y ^ 2 + 8 * Y ^ 3 / 3

end KalmanFilter

end Papers.arxiv_2504_06790

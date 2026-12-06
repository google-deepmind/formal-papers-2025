module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Palmowski, Paweł Stępniak,
   "Pricing American Options Time-Capped by a Drawdown Event", arXiv:2509.00999 (v1),
   https://arxiv.org/abs/2509.00999v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import PaperLib.Probability.OptimalStopping.BrownianExitTimes
public import TauCeti.Probability.BrownianMotion.Geometric.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linter.Style
import TauCeti.Probability.Process.HittingTime

/-!
# Black–Scholes Drawdown-Capped American Put Option: Model, Stopping Times, and Scale Functions

Core mathematical definitions and basic pathwise, measurability, stopping-time, and value-function
properties for Zbigniew Palmowski and Paweł Stępniak, *"Pricing American Options Time-Capped by a
Drawdown Event"* (`arXiv:2509.00999v1`).

## Main declarations

* **Black–Scholes processes and stopping times**:
  `continuationDomain`, `driftWiener`, `logPrice`, `assetPrice`, `runningMaxLogPrice`,
  `runningMaxAssetPrice`, `drawdownTime`, `optimalStoppingTime`, `thresholdStoppingTime`,
  `optimalBoundaryFn`, `discountedPutPayoff`, `stoppedPutPayoff`, `valueFunction`,
  `stoppingRegion`.
* **Scale functions and candidate value formulas**:
  `scaleGamma`, `scaleConst`, `scaleW`, `scaleWDeriv`, `scaleWSecondDeriv`, `scaleZ`,
  `scaleLambda`, `scaleDelta`, `optimalBarrier`, `valueComp1`, `valueComp2`, `valueComp3`,
  `valueComp4`, `valueComp5`, `valueCase1`, `valueComp6`, `valueComp7`, `valueComp8`,
  `valueCase2`, `candidateValue`, `bsGenerator`.
* **Stopping-time, measurability, and value-function API**:
  `isStoppingTime_drawdownTime`, `isStoppingTime_optimalStoppingTime`,
  `isStoppingTime_optimalBoundaryFn`, `ae_exitIntervalTime_driftWiener_lt_top`,
  `ae_min_drawdownTime_upperHitTime_lt_top`, `valueFunction_ge_expectation`,
  `valueFunction_le_of_forall`, `valueFunction_ge_payoff`.

## Source correspondence

* `mainrevisionarxiv.tex` (`arXiv:2509.00999v1`):
  * Equations (1)–(4): `assetPrice`, `logPrice`, `runningMaxAssetPrice`, `drawdownTime`.
  * Equation (5): `valueFunction`, `continuationDomain`.
  * Equations (6)–(10): `scaleW`, `scaleGamma`, `scaleConst`, `optimalStoppingTime`,
    `optimalBarrier`.
  * Equations (11)–(12): `thresholdStoppingTime`, `stoppingRegion`.
  * Equations (19), (27), (35), (37): `bsGenerator`, `scaleZ`, `scaleLambda`, `scaleDelta`.
  * Equations (30)–(34), (38): `valueCase1`, `valueComp1`–`valueComp5`.
  * Equations (50)–(53): `valueCase2`, `valueComp6`–`valueComp8`.

## Source discrepancy notes

* Section 1 (Theorem 1), Section 2.1 (Proposition 1), Section 2.2
  (Lemma 1), and Section 3 (`Sensis_v.png`): see `Papers/arxiv_2509_00999/README.md`
  (`## Formalization Notes`) and `Papers/arxiv_2509_00999/Errata.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00999

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Black–Scholes Processes, Running Maxima, and Stopping Times -/

section ProcessesAndStopping

variable {Ω : Type*}

/-- Continuation domain
$\mathcal{D} := \{(x, \overline{x}) \in \mathbb{R}^2 : x \le \overline{x}\}$. -/
@[nolint defsWithUnderscore]
def continuationDomain : Set (ℝ × ℝ) :=
  {p | p.1 ≤ p.2}

/-- Definitional characterization of `continuationDomain`. -/
@[simp, grind =]
lemma mem_continuationDomain {p : ℝ × ℝ} : p ∈ continuationDomain ↔ p.1 ≤ p.2 := by
  exact Iff.rfl

/-- Centered drifted Brownian motion $(r - \sigma^2 / 2) t + \sigma B_t$ starting at $0$. -/
@[nolint defsWithUnderscore]
def driftWiener (r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (r - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω

/-- Pointwise evaluation of `driftWiener`. -/
lemma driftWiener_apply (r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    driftWiener r σ B t ω = (r - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω := by
  rfl

/-- `driftWiener` specializes PaperLib's `driftedBrownian` to Black–Scholes log-drift
$r - \sigma^2 / 2$. -/
lemma driftWiener_eq_driftedBrownian (r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    driftWiener r σ B t ω = driftedBrownian (r - σ ^ 2 / 2) σ B t ω := by
  rfl

/-- Log-price process $X_t = x + (r - \sigma^2 / 2) t + \sigma B_t$. -/
@[nolint defsWithUnderscore]
def logPrice (x r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x + (r - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω

/-- Pointwise evaluation of `logPrice`. -/
lemma logPrice_apply (x r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    logPrice x r σ B t ω = x + (r - σ ^ 2 / 2) * (t : ℝ) + σ * B t ω := by
  rfl

/-- Decomposition of `logPrice` as initial state `x` plus `driftWiener`. -/
lemma logPrice_eq_add_driftWiener (x r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    logPrice x r σ B t ω = x + driftWiener r σ B t ω := by
  simp only [logPrice_apply, driftWiener_apply]
  ring

/-- Black–Scholes asset price process $S_t = e^{X_t}$. -/
@[nolint defsWithUnderscore]
def assetPrice (x r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (logPrice x r σ B t ω)

/-- Pointwise evaluation of `assetPrice`. -/
lemma assetPrice_apply (x r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    assetPrice x r σ B t ω = Real.exp (logPrice x r σ B t ω) := by
  rfl

/-- `assetPrice` agrees pointwise with TauCeti's canonical `geometricBrownianMotion` starting at
$e^x$. -/
lemma assetPrice_eq_geometricBrownianMotion (x r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    assetPrice x r σ B t ω = geometricBrownianMotion (Real.exp x) r σ B t ω := by
  rw [assetPrice_apply, logPrice_apply, geometricBrownianMotion_def, ← Real.exp_add]
  congr 1
  ring

/-- Running maximum of the log-price process
$\overline{X}_t = \overline{x} \vee \sup_{0 \le u \le t} X_u$. -/
@[nolint defsWithUnderscore]
def runningMaxLogPrice (x xbar r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  max xbar (processRunningMax (logPrice x r σ B) t ω)

/-- Pointwise evaluation of `runningMaxLogPrice`. -/
lemma runningMaxLogPrice_apply (x xbar r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    runningMaxLogPrice x xbar r σ B t ω = max xbar (processRunningMax (logPrice x r σ B) t ω) := by
  rfl

/-- Running maximum of the asset price
$\overline{S}_t = e^{\overline{x}} \vee \sup_{0 \le u \le t} S_u$. -/
@[nolint defsWithUnderscore]
def runningMaxAssetPrice (x xbar r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  max (Real.exp xbar) (processRunningMax (assetPrice x r σ B) t ω)

/-- Pointwise evaluation of `runningMaxAssetPrice`. -/
lemma runningMaxAssetPrice_apply (x xbar r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    runningMaxAssetPrice x xbar r σ B t ω =
      max (Real.exp xbar) (processRunningMax (assetPrice x r σ B) t ω) := by
  rfl

/-- First drawdown epoch $\tau_D = \inf\{t \ge 0 : \overline{S}_t / S_t \ge e^c\}$. -/
@[nolint defsWithUnderscore]
def drawdownTime (x xbar r σ c : ℝ) (B : ℝ≥0 → Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter
    (fun t ω ↦ runningMaxAssetPrice x xbar r σ B t ω / assetPrice x r σ B t ω)
    (Set.Ici (Real.exp c)) 0

/-- Definitional unfolding of `drawdownTime`. -/
lemma drawdownTime_def (x xbar r σ c : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    drawdownTime x xbar r σ c B ω =
      hittingAfter
        (fun t ω' ↦ runningMaxAssetPrice x xbar r σ B t ω' / assetPrice x r σ B t ω')
        (Set.Ici (Real.exp c)) 0 ω := by
  rfl

/-- Candidate downward barrier stopping time $\tau^* = \inf\{t \ge 0 : X_t \le a^*\}$. -/
@[nolint defsWithUnderscore]
def optimalStoppingTime (x r σ aStar : ℝ) (B : ℝ≥0 → Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter (logPrice x r σ B) (Set.Iic aStar) 0

/-- Definitional unfolding of `optimalStoppingTime`. -/
lemma optimalStoppingTime_def (x r σ aStar : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    optimalStoppingTime x r σ aStar B ω =
      hittingAfter (logPrice x r σ B) (Set.Iic aStar) 0 ω := by
  rfl

/-- One-sided threshold stopping time $\inf\{t \ge 0 : X_t \le a_0(\overline{X}_t)\}$. -/
@[nolint defsWithUnderscore]
def thresholdStoppingTime (x xbar r σ : ℝ) (a₀ : ℝ → ℝ) (B : ℝ≥0 → Ω → ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter
    (fun t ω ↦ logPrice x r σ B t ω - a₀ (runningMaxLogPrice x xbar r σ B t ω))
    (Set.Iic 0) 0

/-- Definitional unfolding of `thresholdStoppingTime`. -/
lemma thresholdStoppingTime_def (x xbar r σ : ℝ) (a₀ : ℝ → ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    thresholdStoppingTime x xbar r σ a₀ B ω =
      hittingAfter
        (fun t ω' ↦ logPrice x r σ B t ω' - a₀ (runningMaxLogPrice x xbar r σ B t ω'))
        (Set.Iic 0) 0 ω := by
  rfl

/-- Discounted American put payoff $e^{-rt} (K - S_t)^+$ at deterministic time $t$. -/
@[nolint defsWithUnderscore]
def discountedPutPayoff (x r σ K : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-r * (t : ℝ)) * max (K - assetPrice x r σ B t ω) 0

/-- Pointwise evaluation of `discountedPutPayoff`. -/
lemma discountedPutPayoff_apply (x r σ K : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    discountedPutPayoff x r σ K B t ω =
      Real.exp (-r * (t : ℝ)) * max (K - assetPrice x r σ B t ω) 0 := by
  rfl

/-- Stopped discounted put payoff $e^{-r(\tau \wedge \tau_D)} (K - S_{\tau \wedge \tau_D})^+$
(equal to $0$ on $\{\tau \wedge \tau_D = \infty\}$). -/
@[nolint defsWithUnderscore]
def stoppedPutPayoff (x xbar r σ K c : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ :=
  stoppedValueReal (discountedPutPayoff x r σ K B)
    (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) ω

/-- Definitional unfolding of `stoppedPutPayoff`. -/
lemma stoppedPutPayoff_def (x xbar r σ K c : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    stoppedPutPayoff x xbar r σ K c B τ ω =
      stoppedValueReal (discountedPutPayoff x r σ K B)
        (fun ω' ↦ min (τ ω') (drawdownTime x xbar r σ c B ω')) ω := by
  rfl

/-- Value function $V(x, \overline{x}) = \sup_{\tau \in \mathcal{T}}
\mathbb{E}_{x,\overline{x}}[e^{-r(\tau \wedge \tau_D)}(K - S_{\tau \wedge \tau_D})^+]$. -/
@[nolint defsWithUnderscore]
def valueFunction {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (r σ K c x xbar : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ τ ∧
    v = ∫ ω, stoppedPutPayoff x xbar r σ K c B τ ω ∂P}

/-- Definitional unfolding of `valueFunction`. -/
lemma valueFunction_def {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (r σ K c x xbar : ℝ) :
    valueFunction ℱ B P r σ K c x xbar =
      sSup {v : ℝ | ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ τ ∧
        v = ∫ ω, stoppedPutPayoff x xbar r σ K c B τ ω ∂P} := by
  rfl

/-- Immediate stopping region
$D = \{(x, \overline{x}) \in \mathbb{R}^2 : V(x, \overline{x}) = (K - e^x)^+\}$. -/
@[nolint defsWithUnderscore]
def stoppingRegion {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (r σ K c : ℝ) : Set (ℝ × ℝ) :=
  {p | valueFunction ℱ B P r σ K c p.1 p.2 = max (K - Real.exp p.1) 0}

/-- Definitional characterization of `stoppingRegion`. -/
@[simp, grind =]
lemma mem_stoppingRegion {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (r σ K c : ℝ) {p : ℝ × ℝ} :
    p ∈ stoppingRegion ℱ B P r σ K c ↔
      valueFunction ℱ B P r σ K c p.1 p.2 = max (K - Real.exp p.1) 0 := by
  exact Iff.rfl

end ProcessesAndStopping

/-! ### 2. Scale Functions and Candidate Value Formulas -/

section ScaleAndCandidate

/-- Parameter $\gamma := -2r / \sigma^2$. -/
@[nolint defsWithUnderscore]
def scaleGamma (r σ : ℝ) : ℝ :=
  -(2 * r / σ ^ 2)

/-- Definitional unfolding of `scaleGamma`. -/
lemma scaleGamma_def (r σ : ℝ) : scaleGamma r σ = -(2 * r / σ ^ 2) := by
  rfl

/-- Scale constant $C := 1 / (r + \sigma^2 / 2)$. -/
@[nolint defsWithUnderscore]
def scaleConst (r σ : ℝ) : ℝ :=
  1 / (r + σ ^ 2 / 2)

/-- Definitional unfolding of `scaleConst`. -/
lemma scaleConst_def (r σ : ℝ) : scaleConst r σ = 1 / (r + σ ^ 2 / 2) := by
  rfl

/-- First $r$-scale function $W^{(r)}(y) = C(e^y - e^{\gamma y})$. -/
@[nolint defsWithUnderscore]
def scaleW (r σ y : ℝ) : ℝ :=
  scaleConst r σ * (Real.exp y - Real.exp (scaleGamma r σ * y))

/-- Definitional unfolding of `scaleW`. -/
lemma scaleW_def (r σ y : ℝ) :
    scaleW r σ y = scaleConst r σ * (Real.exp y - Real.exp (scaleGamma r σ * y)) := by
  rfl

/-- First derivative $W^{(r)'}(y) = C(e^y - \gamma e^{\gamma y})$. -/
@[nolint defsWithUnderscore]
def scaleWDeriv (r σ y : ℝ) : ℝ :=
  scaleConst r σ * (Real.exp y - scaleGamma r σ * Real.exp (scaleGamma r σ * y))

/-- Definitional unfolding of `scaleWDeriv`. -/
lemma scaleWDeriv_def (r σ y : ℝ) :
    scaleWDeriv r σ y =
      scaleConst r σ * (Real.exp y - scaleGamma r σ * Real.exp (scaleGamma r σ * y)) := by
  rfl

/-- Second derivative $W^{(r)''}(y) = C(e^y - \gamma^2 e^{\gamma y})$. -/
@[nolint defsWithUnderscore]
def scaleWSecondDeriv (r σ y : ℝ) : ℝ :=
  scaleConst r σ * (Real.exp y - scaleGamma r σ ^ 2 * Real.exp (scaleGamma r σ * y))

/-- Definitional unfolding of `scaleWSecondDeriv`. -/
lemma scaleWSecondDeriv_def (r σ y : ℝ) :
    scaleWSecondDeriv r σ y =
      scaleConst r σ * (Real.exp y - scaleGamma r σ ^ 2 * Real.exp (scaleGamma r σ * y)) := by
  rfl

/-- Second $r$-scale function $Z^{(r)}(y) = (e^{\gamma y} - \gamma e^y) / (1 - \gamma)$. -/
@[nolint defsWithUnderscore]
def scaleZ (r σ y : ℝ) : ℝ :=
  (Real.exp (scaleGamma r σ * y) - scaleGamma r σ * Real.exp y) / (1 - scaleGamma r σ)

/-- Definitional unfolding of `scaleZ`. -/
lemma scaleZ_def (r σ y : ℝ) :
    scaleZ r σ y =
      (Real.exp (scaleGamma r σ * y) - scaleGamma r σ * Real.exp y) / (1 - scaleGamma r σ) := by
  rfl

/-- Ratio $\lambda(d, r) = W^{(r)'}(d) / W^{(r)}(d)$. -/
@[nolint defsWithUnderscore]
def scaleLambda (r σ d : ℝ) : ℝ :=
  scaleWDeriv r σ d / scaleW r σ d

/-- Definitional unfolding of `scaleLambda`. -/
lemma scaleLambda_def (r σ d : ℝ) :
    scaleLambda r σ d = scaleWDeriv r σ d / scaleW r σ d := by
  rfl

/-- Drawdown auxiliary coefficient
$\Delta(d, r) = \frac{\sigma^2}{2}(W^{(r)'}(d) - \lambda(d, r)^{-1} W^{(r)''}(d))$. -/
@[nolint defsWithUnderscore]
def scaleDelta (r σ d : ℝ) : ℝ :=
  (σ ^ 2 / 2) * (scaleWDeriv r σ d - (scaleLambda r σ d)⁻¹ * scaleWSecondDeriv r σ d)

/-- Definitional unfolding of `scaleDelta`. -/
lemma scaleDelta_def (r σ d : ℝ) :
    scaleDelta r σ d =
      (σ ^ 2 / 2) * (scaleWDeriv r σ d - (scaleLambda r σ d)⁻¹ * scaleWSecondDeriv r σ d) := by
  rfl

/-- Optimal downward log-price barrier $a^*$ from Eq. (10). -/
@[nolint defsWithUnderscore]
def optimalBarrier (r σ K c : ℝ) : ℝ :=
  Real.log (K *
    ((scaleGamma r σ * (Real.exp (scaleGamma r σ * c) - Real.exp c)) /
      ((1 - scaleGamma r σ) * Real.exp c)) ^
      (scaleW r σ c / scaleWDeriv r σ c))

/-- Definitional unfolding of `optimalBarrier`. -/
lemma optimalBarrier_def (r σ K c : ℝ) :
    optimalBarrier r σ K c =
      Real.log (K *
        ((scaleGamma r σ * (Real.exp (scaleGamma r σ * c) - Real.exp c)) /
          ((1 - scaleGamma r σ) * Real.exp c)) ^
          (scaleW r σ c / scaleWDeriv r σ c)) := by
  rfl

/-- Component $V_1(x, \overline{x})$ from Eq. (31). -/
@[nolint defsWithUnderscore]
def valueComp1 (r σ K c x xbar : ℝ) : ℝ :=
  let a := optimalBarrier r σ K c
  (K - Real.exp a) * (scaleZ r σ (x - a) - scaleZ r σ (xbar - a) *
    (scaleW r σ (x - a) / scaleW r σ (xbar - a)))

/-- Definitional unfolding of `valueComp1`. -/
lemma valueComp1_def (r σ K c x xbar : ℝ) :
    valueComp1 r σ K c x xbar =
      let a := optimalBarrier r σ K c
      (K - Real.exp a) * (scaleZ r σ (x - a) - scaleZ r σ (xbar - a) *
        (scaleW r σ (x - a) / scaleW r σ (xbar - a))) := by
  rfl

/-- Component $V_2(x, \overline{x})$ from Eq. (33). -/
@[nolint defsWithUnderscore]
def valueComp2 (r σ K c x xbar : ℝ) : ℝ :=
  let a := optimalBarrier r σ K c
  scaleW r σ (x - a) / scaleW r σ (xbar - a)

/-- Definitional unfolding of `valueComp2`. -/
lemma valueComp2_def (r σ K c x xbar : ℝ) :
    valueComp2 r σ K c x xbar =
      let a := optimalBarrier r σ K c
      scaleW r σ (x - a) / scaleW r σ (xbar - a) := by
  rfl

/-- Component $V_3(\overline{x})$ from Eq. (32). -/
@[nolint defsWithUnderscore]
def valueComp3 (r σ K c xbar : ℝ) : ℝ :=
  let a := optimalBarrier r σ K c
  (K - Real.exp a) * (scaleZ r σ (xbar - a) - scaleZ r σ c *
    (scaleW r σ (xbar - a) / scaleW r σ c))

/-- Definitional unfolding of `valueComp3`. -/
lemma valueComp3_def (r σ K c xbar : ℝ) :
    valueComp3 r σ K c xbar =
      let a := optimalBarrier r σ K c
      (K - Real.exp a) * (scaleZ r σ (xbar - a) - scaleZ r σ c *
        (scaleW r σ (xbar - a) / scaleW r σ c)) := by
  rfl

/-- Component $V_4(\overline{x})$ from Eq. (34). -/
@[nolint defsWithUnderscore]
def valueComp4 (r σ K c xbar : ℝ) : ℝ :=
  let a := optimalBarrier r σ K c
  scaleW r σ (xbar - a) / scaleW r σ c

/-- Definitional unfolding of `valueComp4`. -/
lemma valueComp4_def (r σ K c xbar : ℝ) :
    valueComp4 r σ K c xbar =
      let a := optimalBarrier r σ K c
      scaleW r σ (xbar - a) / scaleW r σ c := by
  rfl

/-- Constant $V_5$ from Eq. (38). -/
@[nolint defsWithUnderscore]
def valueComp5 (r σ K c : ℝ) : ℝ :=
  let a := optimalBarrier r σ K c
  let lam := scaleLambda r σ c
  scaleDelta r σ c * (K * (1 - Real.exp (-lam * (Real.log K - a)) / (1 - lam)) +
    (lam * Real.exp a) / (1 - lam))

/-- Definitional unfolding of `valueComp5`. -/
lemma valueComp5_def (r σ K c : ℝ) :
    valueComp5 r σ K c =
      let a := optimalBarrier r σ K c
      let lam := scaleLambda r σ c
      scaleDelta r σ c * (K * (1 - Real.exp (-lam * (Real.log K - a)) / (1 - lam)) +
        (lam * Real.exp a) / (1 - lam)) := by
  rfl

/-- Case-1 continuation formula
$V_1(x, \overline{x}) + V_2(x, \overline{x})(V_3(\overline{x}) + V_4(\overline{x}) V_5)$
from Eq. (30). -/
@[nolint defsWithUnderscore]
def valueCase1 (r σ K c x xbar : ℝ) : ℝ :=
  valueComp1 r σ K c x xbar +
    valueComp2 r σ K c x xbar *
      (valueComp3 r σ K c xbar + valueComp4 r σ K c xbar * valueComp5 r σ K c)

/-- Definitional unfolding of `valueCase1`. -/
lemma valueCase1_def (r σ K c x xbar : ℝ) :
    valueCase1 r σ K c x xbar =
      valueComp1 r σ K c x xbar +
        valueComp2 r σ K c x xbar *
          (valueComp3 r σ K c xbar + valueComp4 r σ K c xbar * valueComp5 r σ K c) := by
  rfl

/-- Component $V_6(x, \overline{x})$ from Eq. (51). -/
@[nolint defsWithUnderscore]
def valueComp6 (r σ K c x xbar : ℝ) : ℝ :=
  (K - Real.exp (xbar - c)) *
    (scaleZ r σ (x + c - xbar) - (scaleZ r σ c / scaleW r σ c) * scaleW r σ (x + c - xbar))

/-- Definitional unfolding of `valueComp6`. -/
lemma valueComp6_def (r σ K c x xbar : ℝ) :
    valueComp6 r σ K c x xbar =
      (K - Real.exp (xbar - c)) *
        (scaleZ r σ (x + c - xbar) -
          (scaleZ r σ c / scaleW r σ c) * scaleW r σ (x + c - xbar)) := by
  rfl

/-- Component $V_7(x, \overline{x})$ from Eq. (52). -/
@[nolint defsWithUnderscore]
def valueComp7 (r σ c x xbar : ℝ) : ℝ :=
  scaleW r σ (x + c - xbar) / scaleW r σ c

/-- Definitional unfolding of `valueComp7`. -/
lemma valueComp7_def (r σ c x xbar : ℝ) :
    valueComp7 r σ c x xbar = scaleW r σ (x + c - xbar) / scaleW r σ c := by
  rfl

/-- Component $V_8(\overline{x})$ from Eq. (53). -/
@[nolint defsWithUnderscore]
def valueComp8 (r σ K c xbar : ℝ) : ℝ :=
  let lam := scaleLambda r σ c
  let del := scaleDelta r σ c
  del * K - Real.exp xbar + K * Real.exp (lam * (xbar - Real.log K - c)) * (Real.exp c - del)

/-- Definitional unfolding of `valueComp8`. -/
lemma valueComp8_def (r σ K c xbar : ℝ) :
    valueComp8 r σ K c xbar =
      let lam := scaleLambda r σ c
      let del := scaleDelta r σ c
      del * K - Real.exp xbar +
        K * Real.exp (lam * (xbar - Real.log K - c)) * (Real.exp c - del) := by
  rfl

/-- Case-2 continuation formula
$V_6(x, \overline{x}) + V_7(x, \overline{x}) V_8(\overline{x})$ from Eq. (50). -/
@[nolint defsWithUnderscore]
def valueCase2 (r σ K c x xbar : ℝ) : ℝ :=
  valueComp6 r σ K c x xbar + valueComp7 r σ c x xbar * valueComp8 r σ K c xbar

/-- Definitional unfolding of `valueCase2`. -/
lemma valueCase2_def (r σ K c x xbar : ℝ) :
    valueCase2 r σ K c x xbar =
      valueComp6 r σ K c x xbar + valueComp7 r σ c x xbar * valueComp8 r σ K c xbar := by
  rfl

/-- Complete piecewise candidate value function $\hat{V}(x, \overline{x})$ across all four
regions of $\mathcal{D}$ (continuation and immediate-stopping regions). -/
@[nolint defsWithUnderscore]
def candidateValue (r σ K c x xbar : ℝ) : ℝ :=
  if xbar < optimalBarrier r σ K c + c then
    if x ≤ optimalBarrier r σ K c then max (K - Real.exp x) 0
    else valueCase1 r σ K c x xbar
  else if xbar < Real.log K + c then
    if x ≤ xbar - c then max (K - Real.exp x) 0
    else valueCase2 r σ K c x xbar
  else max (K - Real.exp x) 0

/-- Definitional unfolding of `candidateValue`. -/
lemma candidateValue_def (r σ K c x xbar : ℝ) :
    candidateValue r σ K c x xbar =
      if xbar < optimalBarrier r σ K c + c then
        if x ≤ optimalBarrier r σ K c then max (K - Real.exp x) 0
        else valueCase1 r σ K c x xbar
      else if xbar < Real.log K + c then
        if x ≤ xbar - c then max (K - Real.exp x) 0
        else valueCase2 r σ K c x xbar
      else max (K - Real.exp x) 0 := by
  rfl

/-- Infinitesimal generator
$\mathcal{L} f(y) = (r - \sigma^2 / 2) f'(y) + \frac{\sigma^2}{2} f''(y)$
of the log-price process $X_t$. -/
@[nolint defsWithUnderscore]
def bsGenerator (r σ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (r - σ ^ 2 / 2) * deriv f y + (σ ^ 2 / 2) * deriv (deriv f) y

/-- Definitional unfolding of `bsGenerator`. -/
lemma bsGenerator_def (r σ : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    bsGenerator r σ f y =
      (r - σ ^ 2 / 2) * deriv f y + (σ ^ 2 / 2) * deriv (deriv f) y := by
  rfl

/-- State-dependent downward stopping boundary $a_0(\overline{x})$ characterizing the stopping
region $D \cap \mathcal{D} = \{(x, \overline{x}) \in \mathcal{D} : x \le a_0(\overline{x})\}$. -/
@[nolint defsWithUnderscore]
def optimalBoundaryFn (r σ K c xbar : ℝ) : ℝ :=
  if xbar < Real.log K + c then max (optimalBarrier r σ K c) (xbar - c) else xbar

/-- Definitional unfolding of `optimalBoundaryFn`. -/
lemma optimalBoundaryFn_def (r σ K c xbar : ℝ) :
    optimalBoundaryFn r σ K c xbar =
      if xbar < Real.log K + c then max (optimalBarrier r σ K c) (xbar - c) else xbar := by
  rfl

end ScaleAndCandidate

/-! ### 3. Pathwise Continuity, Filtration Adaptedness, and Stopping-Time Properties -/

section PathwiseAndStoppingAPI

variable {Ω : Type*}

/-- Sample-path continuity of `driftWiener` from path continuity of `B`. -/
lemma continuous_driftWiener (r σ : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) :
    Continuous (driftWiener r σ B · ω) :=
  (continuous_const.mul NNReal.continuous_coe).add (continuous_const.mul hcont)

/-- Sample-path continuity of `logPrice` from path continuity of `B`. -/
lemma continuous_logPrice (x r σ : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) :
    Continuous (logPrice x r σ B · ω) :=
  (continuous_const.add (continuous_const.mul NNReal.continuous_coe)).add
    (continuous_const.mul hcont)

/-- Sample-path continuity of `assetPrice` from path continuity of `B`. -/
lemma continuous_assetPrice (x r σ : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) :
    Continuous (assetPrice x r σ B · ω) :=
  Real.continuous_exp.comp (continuous_logPrice x r σ hcont)

/-- Sample-path continuity of `processRunningMax` for any pathwise continuous process. -/
lemma continuous_processRunningMax {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) :
    Continuous (fun t ↦ processRunningMax X t ω) := by
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  have huc : UniformContinuousOn (X · ω) (Icc (0 : ℝ≥0) (t₀ + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨min (min δ (1 / 2)) 1, lt_min (lt_min hδ_pos (by norm_num)) one_pos, fun t ht ↦ ?_⟩
  have ht_lt_δ : dist t t₀ < δ := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht_lt_half : dist t t₀ < 1 / 2 := ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hreal_dist : |(t : ℝ) - t₀| < 1 / 2 := by
    simpa [NNReal.dist_eq, Real.dist_eq] using ht_lt_half
  have ht1 : t ≤ t₀ + 1 := NNReal.coe_le_coe.mp (by push_cast; linarith [(abs_lt.mp hreal_dist).2])
  have haux : ∀ a b : ℝ≥0, a ≤ t₀ + 1 → b ≤ t₀ + 1 → dist a b < δ →
      processRunningMax X a ω ≤ processRunningMax X b ω + ε / 2 := by
    intro a b ha_le hb_le hdist
    obtain ⟨u, hu, hu_eq⟩ := exists_mem_Icc_eq_processRunningMax hcont a
    rw [← hu_eq]
    let v : ℝ≥0 := min u b
    have hv_mem : v ∈ Icc (0 : ℝ≥0) b := ⟨zero_le, min_le_right u b⟩
    have hu_mem : u ∈ Icc (0 : ℝ≥0) (t₀ + 1) := ⟨hu.1, hu.2.trans ha_le⟩
    have hv_mem' : v ∈ Icc (0 : ℝ≥0) (t₀ + 1) := ⟨hv_mem.1, hv_mem.2.trans hb_le⟩
    have huv_dist : dist u v < δ := by
      rcases le_total u b with hub | hbu
      · dsimp only [v]; rw [min_eq_left hub, dist_self]; exact hδ_pos
      · dsimp only [v]; rw [min_eq_right hbu]
        have h1 : (u : ℝ) - b ≤ (a : ℝ) - b := sub_le_sub_right (NNReal.coe_le_coe.mpr hu.2) b
        have h2 : dist u b ≤ dist a b := by
          rw [NNReal.dist_eq, NNReal.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hbu))]
          exact h1.trans (le_abs_self _)
        exact h2.trans_lt hdist
    have hf_diff : |X u ω - X v ω| < ε / 2 := by
      simpa only [Real.dist_eq] using hδ u hu_mem v hv_mem' huv_dist
    have hfv_le : X v ω ≤ processRunningMax X b ω := le_processRunningMax_of_mem_Icc hcont hv_mem
    linarith [(abs_sub_lt_iff.mp hf_diff).1]
  have h1 := haux t t₀ ht1 le_self_add ht_lt_δ
  have h2 := haux t₀ t le_self_add ht1 (dist_comm t t₀ ▸ ht_lt_δ)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Sample-path continuity of `runningMaxLogPrice`. -/
lemma continuous_runningMaxLogPrice (x xbar r σ : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) :
    Continuous (runningMaxLogPrice x xbar r σ B · ω) :=
  continuous_const.max (continuous_processRunningMax (continuous_logPrice x r σ hcont))

/-- Sample-path continuity of `runningMaxAssetPrice`. -/
lemma continuous_runningMaxAssetPrice (x xbar r σ : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) :
    Continuous (runningMaxAssetPrice x xbar r σ B · ω) :=
  continuous_const.max (continuous_processRunningMax (continuous_assetPrice x r σ hcont))

/-- Exponential relation $\overline{S}_t = e^{\overline{X}_t}$ for continuous sample paths. -/
lemma runningMaxAssetPrice_eq_exp_runningMaxLogPrice (x xbar r σ : ℝ)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hcont : Continuous (B · ω)) (t : ℝ≥0) :
    runningMaxAssetPrice x xbar r σ B t ω =
      Real.exp (runningMaxLogPrice x xbar r σ B t ω) := by
  have hlog_c := continuous_logPrice x r σ hcont
  have hexp_c := continuous_assetPrice x r σ hcont
  obtain ⟨u₁, hu₁, hu₁_eq⟩ := exists_mem_Icc_eq_processRunningMax hlog_c t
  obtain ⟨u₂, hu₂, hu₂_eq⟩ := exists_mem_Icc_eq_processRunningMax hexp_c t
  have hsup_eq : processRunningMax (assetPrice x r σ B) t ω =
      Real.exp (processRunningMax (logPrice x r σ B) t ω) := by
    apply le_antisymm
    · rw [← hu₂_eq, assetPrice_apply, Real.exp_le_exp]
      exact le_processRunningMax_of_mem_Icc hlog_c hu₂
    · rw [← hu₁_eq, ← assetPrice_apply]
      exact le_processRunningMax_of_mem_Icc hexp_c hu₁
  rw [runningMaxAssetPrice_apply, runningMaxLogPrice_apply, hsup_eq]
  rcases le_total xbar (processRunningMax (logPrice x r σ B) t ω) with hle | hle
  · rw [max_eq_right hle, max_eq_right (Real.exp_le_exp.mpr hle)]
  · rw [max_eq_left hle, max_eq_left (Real.exp_le_exp.mpr hle)]

private lemma hittingAfter_congr {β₁ β₂ : Type*} {u₁ : ℝ≥0 → Ω → β₁} {u₂ : ℝ≥0 → Ω → β₂}
    {s₁ : Set β₁} {s₂ : Set β₂} {n : ℝ≥0} {ω : Ω}
    (hiff : ∀ j : ℝ≥0, u₁ j ω ∈ s₁ ↔ u₂ j ω ∈ s₂) :
    hittingAfter u₁ s₁ n ω = hittingAfter u₂ s₂ n ω := by
  simp only [hittingAfter_def]
  split_ifs with h1 h2 h2'
  · congr 1
    exact congrArg sInf (Set.ext fun j ↦ and_congr_right fun _ ↦ hiff j)
  · exfalso
    obtain ⟨j, hnj, hj⟩ := h1
    exact h2 ⟨j, hnj, (hiff j).mp hj⟩
  · exfalso
    obtain ⟨j, hnj, hj⟩ := h2'
    exact h1 ⟨j, hnj, (hiff j).mpr hj⟩
  · rfl

/-- Equivalence $\overline{S}_t / S_t \ge e^c \iff \overline{X}_t - X_t \ge c$
on continuous paths. -/
lemma drawdownTime_eq_hittingAfter_sub (x xbar r σ c : ℝ) {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (B · ω)) :
    drawdownTime x xbar r σ c B =
      hittingAfter
        (fun t ω ↦ runningMaxLogPrice x xbar r σ B t ω - logPrice x r σ B t ω)
        (Set.Ici c) 0 := by
  ext ω
  exact hittingAfter_congr fun t ↦ by
    simp only [mem_Ici]
    rw [runningMaxAssetPrice_eq_exp_runningMaxLogPrice x xbar r σ (hcont ω) t,
      assetPrice_apply, ← Real.exp_sub, Real.exp_le_exp]

/-- Adaptedness of `driftWiener` to `ℱ`. -/
lemma adapted_driftWiener {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (r σ : ℝ) {B : ℝ≥0 → Ω → ℝ} (hB : Adapted ℱ B) :
    Adapted ℱ (driftWiener r σ B) := fun t ↦
  ((hB t).const_mul σ).const_add ((r - σ ^ 2 / 2) * (t : ℝ))

/-- Adaptedness of `logPrice` to `ℱ`. -/
lemma adapted_logPrice {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (x r σ : ℝ) {B : ℝ≥0 → Ω → ℝ} (hB : Adapted ℱ B) :
    Adapted ℱ (logPrice x r σ B) := fun t ↦
  ((hB t).const_mul σ).const_add (x + (r - σ ^ 2 / 2) * (t : ℝ))

/-- Adaptedness of `processRunningMax` to an arbitrary raw filtration `ℱ`. -/
lemma adapted_processRunningMax {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted ℱ X) (hcont : ∀ ω, Continuous (X · ω)) :
    Adapted ℱ (processRunningMax X) := by
  intro t
  refine measurable_of_Iio (α := ℝ) (δ := Ω) (mδ := ℱ t) fun a ↦ ?_
  have heq : processRunningMax X t ⁻¹' Set.Iio a =
      {ω | levelPassageTime X a ω ≤ (t : WithTop ℝ≥0)}ᶜ := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_compl_iff, mem_ofPred_eq, not_le,
      levelPassageTime_le_iff_le_processRunningMax (hcont ω) t a]
  rw [heq]
  exact (isStoppingTime_levelPassageTime hX hcont a t).compl

/-- Adaptedness of `runningMaxLogPrice` to `ℱ`. -/
lemma adapted_runningMaxLogPrice {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (x xbar r σ : ℝ) {B : ℝ≥0 → Ω → ℝ} (hB : Adapted ℱ B) (hcont : ∀ ω, Continuous (B · ω)) :
    Adapted ℱ (runningMaxLogPrice x xbar r σ B) := fun t ↦
  measurable_const.max
    (adapted_processRunningMax (adapted_logPrice x r σ hB)
      (fun ω ↦ continuous_logPrice x r σ (hcont ω)) t)

/-- `drawdownTime` is an `ℱ`-stopping time on an arbitrary raw filtration `ℱ`. -/
theorem isStoppingTime_drawdownTime {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (x xbar r σ c : ℝ) {B : ℝ≥0 → Ω → ℝ} (hB : Adapted ℱ B) (hcont : ∀ ω, Continuous (B · ω)) :
    IsStoppingTime ℱ (drawdownTime x xbar r σ c B) := by
  rw [drawdownTime_eq_hittingAfter_sub x xbar r σ c hcont]
  have had : Adapted ℱ
      (fun t ω ↦ runningMaxLogPrice x xbar r σ B t ω - logPrice x r σ B t ω) :=
    (adapted_runningMaxLogPrice x xbar r σ hB hcont).sub (adapted_logPrice x r σ hB)
  exact had.isStoppingTime_hittingAfter_of_isClosed
    (fun ω ↦ (continuous_runningMaxLogPrice x xbar r σ (hcont ω)).sub
      (continuous_logPrice x r σ (hcont ω))) isClosed_Ici 0

/-- Ambient Borel measurability of `drawdownTime`. -/
lemma measurable_drawdownTime {mΩ : MeasurableSpace Ω} (x xbar r σ c : ℝ) {B : ℝ≥0 → Ω → ℝ}
    (hB : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω)) :
    Measurable (drawdownTime x xbar r σ c B) := by
  let ℱc : Filtration ℝ≥0 mΩ := ⟨fun _ ↦ mΩ, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  exact (isStoppingTime_drawdownTime (ℱ := ℱc) x xbar r σ c hB hcont).measurable'

/-- `optimalStoppingTime` coincides with `lowerHitTime (driftWiener r σ B) x aStar`. -/
lemma optimalStoppingTime_eq_lowerHitTime (x r σ aStar : ℝ) (B : ℝ≥0 → Ω → ℝ) :
    optimalStoppingTime x r σ aStar B = lowerHitTime (driftWiener r σ B) x aStar := by
  ext ω
  exact hittingAfter_congr fun t ↦ by
    simp only [mem_Iic, mem_Ici]
    rw [logPrice_eq_add_driftWiener]
    constructor <;> intro h <;> linarith

/-- `optimalStoppingTime` is an `ℱ`-stopping time on an arbitrary raw filtration `ℱ`. -/
theorem isStoppingTime_optimalStoppingTime {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (x r σ aStar : ℝ) {B : ℝ≥0 → Ω → ℝ} (hB : Adapted ℱ B) (hcont : ∀ ω, Continuous (B · ω)) :
    IsStoppingTime ℱ (optimalStoppingTime x r σ aStar B) := by
  rw [optimalStoppingTime_eq_lowerHitTime]
  exact isStoppingTime_lowerHitTime (adapted_driftWiener r σ hB)
    (fun ω ↦ continuous_driftWiener r σ (hcont ω)) x aStar

/-- Ambient Borel measurability of `optimalStoppingTime`. -/
lemma measurable_optimalStoppingTime {mΩ : MeasurableSpace Ω} (x r σ aStar : ℝ) {B : ℝ≥0 → Ω → ℝ}
    (hB : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω)) :
    Measurable (optimalStoppingTime x r σ aStar B) := by
  let ℱc : Filtration ℝ≥0 mΩ := ⟨fun _ ↦ mΩ, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  exact (isStoppingTime_optimalStoppingTime (ℱ := ℱc) x r σ aStar hB hcont).measurable'

/-- `thresholdStoppingTime` is an `ℱ`-stopping time for any continuous boundary `a₀`. -/
theorem isStoppingTime_thresholdStoppingTime {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (x xbar r σ : ℝ) {a₀ : ℝ → ℝ} (ha₀ : Continuous a₀) {B : ℝ≥0 → Ω → ℝ}
    (hB : Adapted ℱ B) (hcont : ∀ ω, Continuous (B · ω)) :
    IsStoppingTime ℱ (thresholdStoppingTime x xbar r σ a₀ B) := by
  have had : Adapted ℱ
      (fun t ω ↦ logPrice x r σ B t ω - a₀ (runningMaxLogPrice x xbar r σ B t ω)) :=
    fun t ↦ (adapted_logPrice x r σ hB t).sub
      (ha₀.measurable.comp (adapted_runningMaxLogPrice x xbar r σ hB hcont t))
  exact had.isStoppingTime_hittingAfter_of_isClosed
    (fun ω ↦ (continuous_logPrice x r σ (hcont ω)).sub
      (ha₀.comp (continuous_runningMaxLogPrice x xbar r σ (hcont ω)))) isClosed_Iic 0

/-- `thresholdStoppingTime` for `optimalBoundaryFn` is an `ℱ`-stopping time whenever
`0 < c` and `a^* < log K`. -/
theorem isStoppingTime_optimalBoundaryFn {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    (x xbar r σ K c : ℝ) (hc : 0 < c) (ha_lt : optimalBarrier r σ K c < Real.log K)
    {B : ℝ≥0 → Ω → ℝ} (hB : Adapted ℱ B) (hcont : ∀ ω, Continuous (B · ω)) :
    IsStoppingTime ℱ (thresholdStoppingTime x xbar r σ (optimalBoundaryFn r σ K c) B) := by
  let a := optimalBarrier r σ K c
  let S : Set (ℝ × ℝ) :=
    {p | p.2 ≤ Real.log K + c ∧ p.1 ≤ max a (p.2 - c)} ∪
      {p | Real.log K + c ≤ p.2 ∧ p.1 ≤ p.2}
  have hS_closed : IsClosed S := by
    refine IsClosed.union ?_ ?_
    · exact (isClosed_le continuous_snd continuous_const).inter
        (isClosed_le continuous_fst
          (continuous_const.max (continuous_snd.sub continuous_const)))
    · exact (isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_fst continuous_snd)
  have hmem_iff : ∀ p : ℝ × ℝ, p.1 - optimalBoundaryFn r σ K c p.2 ≤ 0 ↔ p ∈ S := fun ⟨y, m⟩ ↦ by
    rw [optimalBoundaryFn_def]
    simp only [S, mem_union, mem_ofPred_eq, sub_nonpos]
    split_ifs with hm
    · exact ⟨fun h ↦ Or.inl ⟨hm.le, h⟩,
        fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ absurd h2.1 (not_le.mpr hm))⟩
    · push Not at hm
      refine ⟨fun h ↦ Or.inr ⟨hm, h⟩, fun h ↦ h.elim (fun h1 ↦ ?_) (fun h2 ↦ h2.2)⟩
      have hm_eq : m = Real.log K + c := le_antisymm h1.1 hm
      have hmax : max a (m - c) = Real.log K := by
        rw [hm_eq, add_sub_cancel_right]
        exact max_eq_right ha_lt.le
      have hy : y ≤ Real.log K := hmax ▸ h1.2
      linarith
  have heq : thresholdStoppingTime x xbar r σ (optimalBoundaryFn r σ K c) B =
      hittingAfter (fun t ω ↦ (logPrice x r σ B t ω, runningMaxLogPrice x xbar r σ B t ω)) S 0 := by
    ext ω
    exact hittingAfter_congr fun j ↦ hmem_iff (_, _)
  rw [heq]
  have had : Adapted ℱ (fun t ω ↦ (logPrice x r σ B t ω, runningMaxLogPrice x xbar r σ B t ω)) :=
    fun t ↦ (adapted_logPrice x r σ hB t).prodMk (adapted_runningMaxLogPrice x xbar r σ hB hcont t)
  exact had.isStoppingTime_hittingAfter_of_isClosed
    (fun ω ↦ (continuous_logPrice x r σ (hcont ω)).prodMk
      (continuous_runningMaxLogPrice x xbar r σ (hcont ω))) hS_closed 0

/-! ### 4. Pathwise Drawdown Bounds and Almost-Sure Finiteness -/

/-- Immediate drawdown trigger when $x \le \overline{x} - c$ and $B_0(\omega) = 0$. -/
lemma drawdownTime_of_le (x xbar r σ c : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB0 : B 0 ω = 0) (hxx : x ≤ xbar) (hle : x ≤ xbar - c) :
    drawdownTime x xbar r σ c B ω = 0 := by
  rw [drawdownTime_def]
  refine le_antisymm (hittingAfter_le_of_mem le_rfl ?_) bot_le
  simp only [mem_Ici, runningMaxAssetPrice_apply, assetPrice_apply, logPrice_apply, hB0,
    NNReal.coe_zero, mul_zero, add_zero, processRunningMax_zero]
  rw [max_eq_left (Real.exp_le_exp.mpr hxx), ← Real.exp_sub, Real.exp_le_exp]
  linarith

/-- Pathwise specification of `drawdownTime` when finite and $x \le \overline{x}$. -/
lemma drawdownTime_spec_of_lt_top (x xbar r σ c : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) (hB0 : B 0 ω = 0) (hxx : x ≤ xbar) (hgt : xbar - c < x)
    (hfin : drawdownTime x xbar r σ c B ω < ⊤) :
    runningMaxLogPrice x xbar r σ B ((drawdownTime x xbar r σ c B ω).untopD 0) ω -
        logPrice x r σ B ((drawdownTime x xbar r σ c B ω).untopD 0) ω = c ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ drawdownTime x xbar r σ c B ω →
        runningMaxLogPrice x xbar r σ B t ω - logPrice x r σ B t ω ≤ c := by
  let Y : ℝ≥0 → Ω → ℝ := fun t ω' ↦
    runningMaxLogPrice x xbar r σ B t ω' - logPrice x r σ B t ω'
  have hY_cont : Continuous (Y · ω) :=
    (continuous_runningMaxLogPrice x xbar r σ hcont).sub (continuous_logPrice x r σ hcont)
  have hY0 : Y 0 ω < c := by
    simp only [Y, runningMaxLogPrice_apply, logPrice_apply, hB0, NNReal.coe_zero, mul_zero,
      add_zero, processRunningMax_zero, max_eq_left hxx]
    linarith
  have heq : drawdownTime x xbar r σ c B ω = hittingAfter Y (Set.Ici c) 0 ω :=
    hittingAfter_congr fun t ↦ by
      simp only [mem_Ici, Y]
      rw [runningMaxAssetPrice_eq_exp_runningMaxLogPrice x xbar r σ hcont t,
        assetPrice_apply, ← Real.exp_sub, Real.exp_le_exp]
  rw [heq] at hfin ⊢
  obtain ⟨u, hu_eq, _, hu_mem⟩ := isClosed_Ici.exists_hittingAfter_eq hY_cont hfin.ne
  have huntop : (hittingAfter Y (Set.Ici c) 0 ω).untopD 0 = u := by rw [hu_eq]; rfl
  have hlt_before : ∀ t : ℝ≥0, t < u → Y t ω < c := fun t htu ↦ by
    by_contra hge
    have hhit : hittingAfter Y (Set.Ici c) 0 ω ≤ t :=
      hittingAfter_le_of_mem zero_le (not_lt.mp hge)
    exact (WithTop.coe_lt_coe.mpr htu).not_ge (hu_eq ▸ hhit)
  have heq_c : Y u ω = c := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ u) with rfl | hu_pos
    · exact absurd (hu_mem : c ≤ Y 0 ω) hY0.not_ge
    · refine le_antisymm ?_ hu_mem
      have hlim : Tendsto (fun t ↦ Y t ω) (𝓝[<] u) (𝓝 (Y u ω)) :=
        hY_cont.continuousAt.continuousWithinAt.tendsto
      have hne : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu_pos⟩
      exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ (hlt_before t ht).le)
  refine ⟨huntop ▸ heq_c, fun t ht ↦ ?_⟩
  rw [hu_eq, WithTop.coe_le_coe] at ht
  rcases eq_or_lt_of_le ht with rfl | htu
  · exact heq_c.le
  · exact (hlt_before t htu).le

/-- Pathwise drawdown bound $\overline{X}_t - c \le X_t$ for all $t \le \tau_D$
(no finiteness needed). -/
lemma le_logPrice_of_le_drawdownTime (x xbar r σ c : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) (hB0 : B 0 ω = 0) (hxx : x ≤ xbar) (hle : xbar - c ≤ x)
    {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ drawdownTime x xbar r σ c B ω) :
    runningMaxLogPrice x xbar r σ B t ω - c ≤ logPrice x r σ B t ω := by
  rcases eq_or_lt_of_le hle with heq | hgt
  · have h0 : drawdownTime x xbar r σ c B ω = 0 :=
      drawdownTime_of_le x xbar r σ c hB0 hxx heq.ge
    rw [h0] at ht
    have ht0 : t = 0 := le_antisymm (WithTop.coe_le_coe.mp ht) zero_le
    subst ht0
    simp only [runningMaxLogPrice_apply, logPrice_apply, hB0, NNReal.coe_zero, mul_zero,
      add_zero, processRunningMax_zero, max_eq_left hxx]
    linarith
  · cases hval : drawdownTime x xbar r σ c B ω with
    | top =>
      by_contra hlt
      push Not at hlt
      have hhit : drawdownTime x xbar r σ c B ω ≤ t := by
        rw [drawdownTime_def]
        refine hittingAfter_le_of_mem zero_le ?_
        simp only [mem_Ici, runningMaxAssetPrice_eq_exp_runningMaxLogPrice x xbar r σ hcont t,
          assetPrice_apply, ← Real.exp_sub, Real.exp_le_exp]
        linarith
      exact WithTop.not_top_le_coe t (hval ▸ hhit)
    | coe u =>
      have hfin : drawdownTime x xbar r σ c B ω < ⊤ := hval ▸ WithTop.coe_lt_top u
      have hbd := (drawdownTime_spec_of_lt_top x xbar r σ c hcont hB0 hxx hgt hfin).2 t ht
      linarith

/-- `drawdownTime` occurs no later than `lowerHitTime (driftWiener r σ B) x (xbar - c)`. -/
lemma drawdownTime_le_lowerHitTime (x xbar r σ c : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) (hB0 : B 0 ω = 0) (hxx : x ≤ xbar) :
    drawdownTime x xbar r σ c B ω ≤ lowerHitTime (driftWiener r σ B) x (xbar - c) ω := by
  rcases le_or_gt x (xbar - c) with hle | hgt
  · rw [drawdownTime_of_le x xbar r σ c hB0 hxx hle]
    exact bot_le
  · cases hlo : lowerHitTime (driftWiener r σ B) x (xbar - c) ω with
    | top => exact le_top
    | coe u =>
      have hlo_fin : lowerHitTime (driftWiener r σ B) x (xbar - c) ω < ⊤ :=
        hlo ▸ WithTop.coe_lt_top u
      have hW0 : driftWiener r σ B 0 ω = 0 := by simp [driftWiener_apply, hB0]
      have hspec := (lowerHitTime_spec_of_lt_top (continuous_driftWiener r σ hcont)
        hW0 hgt.le hlo_fin).1
      have huntop : (lowerHitTime (driftWiener r σ B) x (xbar - c) ω).untopD 0 = u := by
        rw [hlo]; rfl
      rw [huntop] at hspec
      have hmax_ge : xbar ≤ runningMaxLogPrice x xbar r σ B u ω := le_max_left _ _
      have hXu : logPrice x r σ B u ω = xbar - c := by
        rw [logPrice_eq_add_driftWiener, hspec]
      rw [drawdownTime_def]
      refine hittingAfter_le_of_mem zero_le ?_
      simp only [mem_Ici, runningMaxAssetPrice_eq_exp_runningMaxLogPrice x xbar r σ hcont u,
        assetPrice_apply, ← Real.exp_sub, Real.exp_le_exp]
      linarith

/-- Almost-sure finiteness of two-sided exit times `exitIntervalTime (driftWiener r σ B) x a b`
for `a ≤ x ≤ b` and `σ > 0`. -/
theorem ae_exitIntervalTime_driftWiener_lt_top {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ a x b : ℝ} (hσ : 0 < σ) (hax : a ≤ x) (hxb : x ≤ b) :
    ∀ᵐ ω ∂P, exitIntervalTime (driftWiener r σ B) x a b ω < ⊤ := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω - B 0 ω
  have hW0 : ∀ ω, W 0 ω = 0 := fun ω ↦ sub_self (B 0 ω)
  have hW_cont : ∀ ω, Continuous (W · ω) := fun ω ↦ (hcont ω).sub continuous_const
  have hW_ad : Adapted ℱ W := fun t ↦
    (hB.adapted t).sub ((hB.adapted 0).mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t)) le_rfl)
  have hW : IsFilteredPreBrownianReal ℱ W P :=
    hB.congr hW_ad fun t ↦ hB.eval_zero_ae_eq_zero.mono fun ω hω ↦ by simp [W, hω]
  let μ : ℝ := r - σ ^ 2 / 2
  have hae_sub : ∀ᵐ ω ∂P, exitIntervalTime (driftWiener r σ W) x a b ω < ⊤ := by
    rcases eq_or_lt_of_le hax with rfl | hax_lt
    · filter_upwards [] with ω
      have h0 : driftWiener r σ W 0 ω = 0 := by simp [driftWiener_apply, hW0 ω]
      rw [exitIntervalTime_def, lowerHitTime_of_le h0 le_rfl]
      exact min_lt_iff.mpr (Or.inl (WithTop.coe_lt_top 0))
    · rcases eq_or_lt_of_le hxb with rfl | hxb_lt
      · filter_upwards [] with ω
        have h0 : driftWiener r σ W 0 ω = 0 := by simp [driftWiener_apply, hW0 ω]
        rw [exitIntervalTime_def, upperHitTime_of_le h0 le_rfl]
        exact min_lt_iff.mpr (Or.inr (WithTop.coe_lt_top 0))
      · rcases le_or_gt 0 μ with hμ | hμ
        · have hp1 := hW.prob_levelPassageTime_driftedBrownian_lt_top hW_cont hW0
            (μ := μ / σ) (div_nonneg hμ hσ.le) (div_pos (sub_pos.mpr hxb_lt) hσ)
          have hmeas : Measurable (levelPassageTime (driftedBrownian (μ / σ) 1 W) ((b - x) / σ)) :=
            measurable_levelPassageTime
              (measurable_driftedBrownian (μ / σ) 1 fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl)
              (fun ω ↦ continuous_driftedBrownian (μ / σ) 1 (hW_cont ω)) ((b - x) / σ)
          have hae_up :
              ∀ᵐ ω ∂P, levelPassageTime (driftedBrownian (μ / σ) 1 W) ((b - x) / σ) ω < ⊤ :=
            (mem_ae_iff_prob_eq_one (measurableSet_lt hmeas measurable_const)).mpr hp1
          refine hae_up.mono fun ω hω ↦ (min_le_right _ _).trans_lt ?_
          have heq : upperHitTime (driftWiener r σ W) x b ω =
              levelPassageTime (driftedBrownian (μ / σ) 1 W) ((b - x) / σ) ω :=
            hittingAfter_congr fun t ↦ by
              simp only [mem_Ici, driftWiener_apply, driftedBrownian_apply, one_mul, μ]
              rw [div_le_iff₀ hσ]
              have : ((r - σ ^ 2 / 2) / σ * (t : ℝ) + W t ω) * σ =
                  (r - σ ^ 2 / 2) * (t : ℝ) + σ * W t ω := by
                field_simp [hσ.ne']
              rw [this]
          rwa [heq]
        · let W' : ℝ≥0 → Ω → ℝ := fun t ω ↦ -W t ω
          have hW' : IsFilteredPreBrownianReal ℱ W' P := isFilteredPreBrownianReal_neg hW
          have hW'0 : ∀ ω, W' 0 ω = 0 := fun ω ↦ by simp [W', hW0 ω]
          have hW'_cont : ∀ ω, Continuous (W' · ω) := fun ω ↦ (hW_cont ω).neg
          have hp1 := hW'.prob_levelPassageTime_driftedBrownian_lt_top hW'_cont hW'0
            (μ := (-μ) / σ) (div_nonneg (neg_nonneg.mpr hμ.le) hσ.le)
            (div_pos (sub_pos.mpr hax_lt) hσ)
          have hmeas : Measurable
              (levelPassageTime (driftedBrownian ((-μ) / σ) 1 W') ((x - a) / σ)) :=
            measurable_levelPassageTime
              (measurable_driftedBrownian ((-μ) / σ) 1 fun t ↦ (hW'.adapted t).mono (ℱ.le t) le_rfl)
              (fun ω ↦ continuous_driftedBrownian ((-μ) / σ) 1 (hW'_cont ω)) ((x - a) / σ)
          have hae_lo :
              ∀ᵐ ω ∂P, levelPassageTime (driftedBrownian ((-μ) / σ) 1 W') ((x - a) / σ) ω < ⊤ :=
            (mem_ae_iff_prob_eq_one (measurableSet_lt hmeas measurable_const)).mpr hp1
          refine hae_lo.mono fun ω hω ↦ (min_le_left _ _).trans_lt ?_
          have heq : lowerHitTime (driftWiener r σ W) x a ω =
              levelPassageTime (driftedBrownian ((-μ) / σ) 1 W') ((x - a) / σ) ω :=
            hittingAfter_congr fun t ↦ by
              simp only [mem_Ici, driftWiener_apply, driftedBrownian_apply, one_mul, μ, W']
              rw [div_le_iff₀ hσ]
              have : (-(r - σ ^ 2 / 2) / σ * (t : ℝ) + -W t ω) * σ =
                  -((r - σ ^ 2 / 2) * (t : ℝ) + σ * W t ω) := by
                field_simp [hσ.ne']; ring
              rw [this]
          rwa [heq]
  filter_upwards [hB.eval_zero_ae_eq_zero, hae_sub] with ω hB0 hω
  have h1 : ∀ t : ℝ≥0, driftWiener r σ W t ω = driftWiener r σ B t ω :=
    fun t ↦ by simp [driftWiener_apply, W, hB0]
  have hexit_eq : exitIntervalTime (driftWiener r σ W) x a b ω =
      exitIntervalTime (driftWiener r σ B) x a b ω := by
    rw [exitIntervalTime_def, exitIntervalTime_def]
    congr 1
    · exact hittingAfter_congr fun t ↦ by simp only [mem_Ici, h1 t]
    · exact hittingAfter_congr fun t ↦ by simp only [mem_Ici, h1 t]
  rwa [← hexit_eq]

/-- Almost-sure finiteness of `min (drawdownTime ...) (upperHitTime ... b)`
for `x ≤ xbar ≤ b`. -/
theorem ae_min_drawdownTime_upperHitTime_lt_top {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ c x xbar b : ℝ} (hσ : 0 < σ) (hxx : x ≤ xbar) (hxb : xbar ≤ b) :
    ∀ᵐ ω ∂P, min (drawdownTime x xbar r σ c B ω)
      (upperHitTime (driftWiener r σ B) x b ω) < ⊤ := by
  let a : ℝ := min x (xbar - c)
  have hax : a ≤ x := min_le_left _ _
  have hxb' : x ≤ b := hxx.trans hxb
  filter_upwards [hB.eval_zero_ae_eq_zero,
    ae_exitIntervalTime_driftWiener_lt_top hB hcont hσ hax hxb'] with ω hB0 hexit
  have hlo_le : lowerHitTime (driftWiener r σ B) x (xbar - c) ω ≤
      lowerHitTime (driftWiener r σ B) x a ω := by
    rw [lowerHitTime_def, lowerHitTime_def]
    simp only [hittingAfter_def]
    split_ifs
    · next _ h2 =>
      rw [WithTop.coe_le_coe]
      refine le_csInf h2 fun j hj ↦ csInf_le ⟨0, fun _ h ↦ h.1⟩ ?_
      simp only [mem_Ici, mem_ofPred_eq] at hj ⊢
      exact ⟨hj.1, by linarith [min_le_right x (xbar - c)]⟩
    · exact le_top
    · next h1 h2 =>
      exfalso
      obtain ⟨j, hj0, hj⟩ := h2
      simp only [mem_Ici] at hj
      exact h1 ⟨j, hj0, by simp only [mem_Ici]; linarith [min_le_right x (xbar - c)]⟩
    · exact le_rfl
  have hdd_le : drawdownTime x xbar r σ c B ω ≤ lowerHitTime (driftWiener r σ B) x a ω :=
    (drawdownTime_le_lowerHitTime x xbar r σ c (hcont ω) hB0 hxx).trans hlo_le
  exact (min_le_min_right _ hdd_le).trans_lt hexit

/-! ### 5. Value Function Properties -/

/-- Nonnegativity of `stoppedPutPayoff`. -/
lemma stoppedPutPayoff_nonneg (x xbar r σ K c : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    0 ≤ stoppedPutPayoff x xbar r σ K c B τ ω := by
  rw [stoppedPutPayoff_def, stoppedValueReal_def]
  cases min (τ ω) (drawdownTime x xbar r σ c B ω) with
  | top => exact le_rfl
  | coe t =>
    exact mul_nonneg (Real.exp_pos _).le (le_max_right _ _)

/-- Upper bound `stoppedPutPayoff ≤ K` for `0 < r` and `0 < K`. -/
lemma stoppedPutPayoff_le_K (x xbar : ℝ) {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (σ c : ℝ) (B : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    stoppedPutPayoff x xbar r σ K c B τ ω ≤ K := by
  rw [stoppedPutPayoff_def, stoppedValueReal_def]
  cases h : min (τ ω) (drawdownTime x xbar r σ c B ω) with
  | top => exact hK.le
  | coe t =>
    have hexp : Real.exp (-r * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
    have hpay : max (K - assetPrice x r σ B t ω) 0 ≤ K :=
      max_le (by rw [assetPrice_apply]; linarith [Real.exp_pos (logPrice x r σ B t ω)]) hK.le
    calc Real.exp (-r * (t : ℝ)) * max (K - assetPrice x r σ B t ω) 0
        ≤ 1 * K := mul_le_mul hexp hpay (le_max_right _ _) zero_le_one
      _ = K := one_mul K

/-- Integrability of `stoppedPutPayoff` for any measurable random time `τ`. -/
lemma integrable_stoppedPutPayoff {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    (x xbar : ℝ) {r K : ℝ} (hr : 0 < r) (hK : 0 < K) (σ c : ℝ)
    {B : ℝ≥0 → Ω → ℝ} (hB_meas : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous (B · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : Measurable τ) :
    Integrable (stoppedPutPayoff x xbar r σ K c B τ) P := by
  let ρ : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ ω) (drawdownTime x xbar r σ c B ω)
  have hρ_meas : Measurable ρ := hτ.min (measurable_drawdownTime x xbar r σ c hB_meas hcont)
  have hX_meas : ∀ t : ℝ≥0, Measurable (discountedPutPayoff x r σ K B t) := fun t ↦
    measurable_const.mul ((measurable_const.sub
      (Real.continuous_exp.measurable.comp
        (((hB_meas t).const_mul σ).const_add (x + (r - σ ^ 2 / 2) * (t : ℝ))))).max
      measurable_const)
  have hX_cont : ∀ ω, Continuous (discountedPutPayoff x r σ K B · ω) := fun ω ↦
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      ((continuous_const.sub (continuous_assetPrice x r σ (hcont ω))).max continuous_const)
  let ℱc : Filtration ℝ≥0 mΩ := ⟨fun _ ↦ mΩ, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hX_prog : IsStronglyProgressive ℱc (discountedPutPayoff x r σ K B) :=
    StronglyAdapted.isStronglyProgressive_of_continuous
      (fun t ↦ (hX_meas t).stronglyMeasurable) hX_cont
  have hρ_st : IsStoppingTime ℱc ρ := fun t ↦ measurableSet_le hρ_meas measurable_const
  have hmeas_stop : Measurable (stoppedValue (discountedPutPayoff x r σ K B) ρ) :=
    (measurable_stoppedValue hX_prog hρ_st).mono hρ_st.measurableSpace_le le_rfl
  have hset : MeasurableSet {ω | ρ ω < ⊤} := measurableSet_lt hρ_meas measurable_const
  have hmeas_real : Measurable (stoppedPutPayoff x xbar r σ K c B τ) := by
    have heq : stoppedPutPayoff x xbar r σ K c B τ =
        {ω | ρ ω < ⊤}.indicator (stoppedValue (discountedPutPayoff x r σ K B) ρ) := by
      ext ω
      by_cases hω : ω ∈ {ω' | ρ ω' < ⊤}
      · rw [indicator_of_mem hω, stoppedPutPayoff_def,
          stoppedValueReal_eq_stoppedValue_of_ne_top _ _ hω.ne]
      · have htop : ρ ω = ⊤ := not_lt.mp hω |> le_antisymm le_top
        rw [indicator_of_notMem hω, stoppedPutPayoff_def, stoppedValueReal_top _ _ htop]
    rw [heq]
    exact hmeas_stop.indicator hset
  refine (integrable_const K).mono' hmeas_real.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (stoppedPutPayoff_nonneg x xbar r σ K c B τ ω)]
  exact stoppedPutPayoff_le_K x xbar hr hK σ c B τ ω

/-- The set of stopping-time expected payoffs in `valueFunction` is bounded above by `K`
and nonempty. -/
lemma bddAbove_and_nonempty_valueSet {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    {r K : ℝ} (hr : 0 < r) (hK : 0 < K) (σ c x xbar : ℝ) :
    BddAbove {v : ℝ | ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ τ ∧
      v = ∫ ω, stoppedPutPayoff x xbar r σ K c B τ ω ∂P} ∧
    {v : ℝ | ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ τ ∧
      v = ∫ ω, stoppedPutPayoff x xbar r σ K c B τ ω ∂P}.Nonempty := by
  refine ⟨⟨K, ?_⟩, ⟨∫ ω, stoppedPutPayoff x xbar r σ K c B (fun _ ↦ 0) ω ∂P,
    fun _ ↦ 0, isStoppingTime_const ℱ 0, rfl⟩⟩
  rintro v ⟨τ, _, rfl⟩
  let f : Ω → ℝ≥0 := fun ω ↦
    ⟨stoppedPutPayoff x xbar r σ K c B τ ω, stoppedPutPayoff_nonneg x xbar r σ K c B τ ω⟩
  let b : ℝ≥0 := ⟨K, hK.le⟩
  have hlint : ∫⁻ ω, (f ω : ℝ≥0∞) ∂P ≤ (b : ℝ≥0∞) := by
    calc ∫⁻ ω, (f ω : ℝ≥0∞) ∂P
        ≤ ∫⁻ _ : Ω, (b : ℝ≥0∞) ∂P :=
          lintegral_mono fun ω ↦
            ENNReal.coe_le_coe.mpr (stoppedPutPayoff_le_K x xbar hr hK σ c B τ ω)
      _ = (b : ℝ≥0∞) := by rw [lintegral_const, measure_univ, mul_one]
  exact integral_coe_le_of_lintegral_coe_le hlint

/-- Any `ℱ`-stopping time gives a lower bound on `valueFunction`. -/
lemma valueFunction_ge_expectation {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    {r K : ℝ} (hr : 0 < r) (hK : 0 < K) (σ c x xbar : ℝ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    ∫ ω, stoppedPutPayoff x xbar r σ K c B τ ω ∂P ≤ valueFunction ℱ B P r σ K c x xbar := by
  rw [valueFunction_def]
  exact le_csSup (bddAbove_and_nonempty_valueSet ℱ B P hr hK σ c x xbar).1 ⟨τ, hτ, rfl⟩

/-- An upper bound over all `ℱ`-stopping times yields an upper bound on `valueFunction`. -/
lemma valueFunction_le_of_forall {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    {r K : ℝ} (hr : 0 < r) (hK : 0 < K) (σ c x xbar M : ℝ)
    (hbound : ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ τ →
      ∫ ω, stoppedPutPayoff x xbar r σ K c B τ ω ∂P ≤ M) :
    valueFunction ℱ B P r σ K c x xbar ≤ M := by
  rw [valueFunction_def]
  refine csSup_le (bddAbove_and_nonempty_valueSet ℱ B P hr hK σ c x xbar).2 ?_
  rintro v ⟨τ, hτ, rfl⟩
  exact hbound τ hτ

/-- The value function always dominates the immediate put payoff $(K - e^x)^+$. -/
lemma valueFunction_ge_payoff {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (σ c x xbar : ℝ) :
    max (K - Real.exp x) 0 ≤ valueFunction ℱ B P r σ K c x xbar := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hle := valueFunction_ge_expectation ℱ B P hr hK σ c x xbar (isStoppingTime_const ℱ 0)
  have hae : stoppedPutPayoff x xbar r σ K c B (fun _ ↦ (0 : ℝ≥0)) =ᵐ[P]
      fun _ ↦ max (K - Real.exp x) 0 := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
    have hmin : min ((0 : ℝ≥0) : WithTop ℝ≥0) (drawdownTime x xbar r σ c B ω) =
        ((0 : ℝ≥0) : WithTop ℝ≥0) := min_eq_left bot_le
    rw [stoppedPutPayoff_def,
      stoppedValueReal_coe (discountedPutPayoff x r σ K B)
        (fun ω' ↦ min ((0 : ℝ≥0) : WithTop ℝ≥0) (drawdownTime x xbar r σ c B ω')) hmin]
    simp [discountedPutPayoff_apply, assetPrice_apply, logPrice_apply, hB0]
  rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  exact hle

end PathwiseAndStoppingAPI

end Papers.arxiv_2509_00999

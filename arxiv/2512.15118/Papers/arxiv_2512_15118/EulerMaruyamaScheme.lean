module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parul Tiwari, Malavika Smitha, Hammed
   Olawale Fatoyinbo, "Stochastic Modelling and Analysis of Within-Farm Highly Pathogenic Avian
   Influenza Dynamics in Dairy Cattle", arXiv:2512.15118, https://arxiv.org/abs/2512.15118v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15118.Model
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticDifferentialEquation.EulerMaruyama
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.StochasticDifferentialEquation.LipschitzPicard
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Five-Channel Euler–Maruyama Discretization for Within-Farm Cattle HPAI

Formalizes the uniform-grid five-Brownian Euler–Maruyama time discretization of the
six-compartment $SEI_sI_aR$–$B$ dairy cattle HPAI stochastic differential equation on an arbitrary
filtered probability space `(\Omega, m\Omega, \mathcal{F}, P)` driven by a five-dimensional
filtered independent pre-Brownian family `B : Fin 5 → ℝ≥0 → Ω → ℝ`
(`IsFilteredIndepPreBrownian ℱ B P`), together with concrete numerical witnesses on
`MultiWienerSpace (Fin 5)`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_15118.emGridTime`, `wienerIncrement`, `stdNormalIncrement`:
  uniform time grid $t_k = k \Delta t$, five-channel Brownian increments
  $\Delta W_k^{(j)} \sim \mathcal{N}(0, \Delta t)$, filtration independence, and standard normal
  scaling $\Delta W_k^{(j)} = \sqrt{\Delta t}\, Z_k^{(j)}$ with
  $Z_k^{(j)} \sim \mathcal{N}(0, 1)$.
* `Papers.arxiv_2512_15118.hpaiEMStep`, `hpaiEMTrajectory`:
  one-step multiplicative Euler–Maruyama update, coordinatewise equivalence with
  `ProbabilityTheory.eulerMaruyamaStep`, and recursive discrete trajectory on
  `Ω → EuclideanSpace ℝ (Fin 6)`.
* `Papers.arxiv_2512_15118.stronglyMeasurable_hpaiEMTrajectory`,
  `condExp_hpaiEMTrajectory_sub`, `integral_hpaiEMTrajectory_succ`,
  `integral_totalPop_hpaiEMTrajectory_succ`:
  $(\mathcal{F}_{t_k})$-adaptedness, conditional drift, mean step, and discrete host population
  expectation balance for arbitrary $\mathcal{F}_0$-measurable initial states `X₀`.
* `Papers.arxiv_2512_15118.integral_norm_noise_step_sq`,
  `hpaiEMTrajectory_eq_forwardEuler_of_zero_noise`,
  `emGridTime_baseline_horizon`, `integral_hpaiEMTrajectory_baselineRates_one`,
  `integral_norm_sub_baselineDFE_one_sq`:
  exact one-step $L^2$ Itô isometry across the five diffusion channels, deterministic forward
  Euler reduction at zero noise, and concrete numerical specialization on `baselineRates` at
  $\Delta t = 1/10$, $N = 5000$, $T = 500$.

## Source correspondence

* `main.tex` (`arXiv:2512.15118v1`, Section 4, `main.tex:632–657`):
  * Uniform grid $t_k = k\Delta t$ and horizon relation $N = T/\Delta t$ with $T = 500$
    (`main.tex:634–638`): `emGridTime`, `emGridTime_div_nat`, `emGridTime_baseline_horizon`.
  * Wiener increments $\Delta W_k = W(t_{k+1}) - W(t_k) \sim \mathcal{N}(0, \Delta t)$ and
    computational scaling $\Delta W_k = \sqrt{\Delta t}\,Z_k$, $Z_k \sim \mathcal{N}(0, 1)$
    (`main.tex:639–647`): `wienerIncrement`, `hasLaw_wienerIncrement`,
    `iIndepFun_wienerIncrement`, `indepFun_past_wienerIncrement`, `stdNormalIncrement`,
    `wienerIncrement_eq_sqrt_mul`, `hasLaw_stdNormalIncrement`, `iIndepFun_stdNormalIncrement`.
  * Euler–Maruyama update rule applied to Eq. (4) and Eq. (3)
    (`main.tex:648–656`): `hpaiEMStep`,
    `hpaiEMStep_S_eq_eulerMaruyamaStep`..`hpaiEMStep_B_eq_eulerMaruyamaStep`, `hpaiEMTrajectory`,
    `stronglyMeasurable_hpaiEMTrajectory`, `condExp_hpaiEMTrajectory_sub`,
    `integral_hpaiEMTrajectory_succ`, `integral_totalPop_hpaiEMTrajectory_succ`,
    `integral_norm_noise_step_sq`, `hpaiEMTrajectory_eq_forwardEuler_of_zero_noise`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section
namespace Papers.arxiv_2512_15118

open MeasureTheory ProbabilityTheory Finset TauCeti.Probability
open scoped NNReal ENNReal

/-! ## Uniform Discrete Time Grid and Five-Channel Wiener Increments -/

/-- Uniform discrete time grid $t_k = k \Delta t$ in `ℝ≥0`. -/
def emGridTime (dt : ℝ≥0) (k : ℕ) : ℝ≥0 := k • dt

/-- Definitional characterization of `emGridTime`. -/
theorem emGridTime_def (dt : ℝ≥0) (k : ℕ) : emGridTime dt k = k • dt := by rfl

/-- Initial uniform grid point $t_0 = 0$. -/
@[simp, grind =] theorem emGridTime_zero (dt : ℝ≥0) : emGridTime dt 0 = 0 := zero_nsmul dt

/-- One-step recurrence $t_{k+1} = t_k + \Delta t$ for `emGridTime`. -/
@[simp, grind =] theorem emGridTime_succ (dt : ℝ≥0) (k : ℕ) :
    emGridTime dt (k + 1) = emGridTime dt k + dt := succ_nsmul dt k

/-- Step increment identity $t_{k+1} - t_k = \Delta t$ in `ℝ≥0`. -/
theorem emGridTime_sub_pred (dt : ℝ≥0) (k : ℕ) :
    emGridTime dt (k + 1) - emGridTime dt k = dt := by
  rw [emGridTime_succ]; exact add_tsub_cancel_left (emGridTime dt k) dt

/-- Real coercion formula $(t_k : \mathbb{R}) = k \cdot \Delta t$. -/
theorem coe_emGridTime (dt : ℝ≥0) (k : ℕ) : (emGridTime dt k : ℝ) = k * (dt : ℝ) := by
  simp [emGridTime_def]

/-- Monotonicity of the uniform time grid `k ↦ emGridTime dt k`. -/
theorem monotone_emGridTime (dt : ℝ≥0) : Monotone (emGridTime dt) :=
  fun _ _ hij ↦ nsmul_le_nsmul_left (zero_le : 0 ≤ dt) hij

/-- Adjacent grid comparison $t_k \le t_{k+1}$. -/
theorem emGridTime_le_succ (dt : ℝ≥0) (k : ℕ) : emGridTime dt k ≤ emGridTime dt (k + 1) :=
  monotone_emGridTime dt (Nat.le_succ k)

/-- Terminal grid identity $t_N = T$ when $\Delta t = T / N$ with $N \ne 0$. -/
theorem emGridTime_div_nat (T : ℝ≥0) {N : ℕ} (hN : N ≠ 0) :
    emGridTime (T / (N : ℝ≥0)) N = T := by
  rw [emGridTime_def, nsmul_eq_mul]; exact mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN)

/-- Five-channel Brownian increment $\Delta B_k^{(j)}(\omega) = B^{(j)}(t_{k+1}, \omega) -
B^{(j)}(t_k, \omega)$. -/
def wienerIncrement {Ω : Type*} (B : Fin 5 → ℝ≥0 → Ω → ℝ) (dt : ℝ≥0) (k : ℕ) (j : Fin 5)
    (ω : Ω) : ℝ :=
  B j (emGridTime dt (k + 1)) ω - B j (emGridTime dt k) ω

/-- Function-level definition of `wienerIncrement`. -/
theorem wienerIncrement_def {Ω : Type*} (B : Fin 5 → ℝ≥0 → Ω → ℝ) (dt : ℝ≥0) (k : ℕ)
    (j : Fin 5) : wienerIncrement B dt k j =
      B j (emGridTime dt (k + 1)) - B j (emGridTime dt k) := by rfl

/-- Pointwise evaluation of `wienerIncrement`. -/
@[simp, grind =] theorem wienerIncrement_apply {Ω : Type*} (B : Fin 5 → ℝ≥0 → Ω → ℝ)
    (dt : ℝ≥0) (k : ℕ) (j : Fin 5) (ω : Ω) : wienerIncrement B dt k j ω =
      B j (emGridTime dt (k + 1)) ω - B j (emGridTime dt k) ω := by rfl

/-- Each Brownian increment $\Delta B_k^{(j)}$ has Gaussian law $\mathcal{N}(0, \Delta t)$ under
`P`. -/
theorem hasLaw_wienerIncrement {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (dt : ℝ≥0) (k : ℕ) (j : Fin 5) :
    HasLaw (wienerIncrement B dt k j) (gaussianReal 0 dt) P := by
  have h := (hB.coord_isFilteredPreBrownianReal j).toIsPreBrownianReal.hasLaw_sub_of_le
    (emGridTime_le_succ dt k)
  rwa [emGridTime_sub_pred, ← wienerIncrement_def] at h

/-- The five Brownian increments $(\Delta B_k^{(j)})_{j \in \mathrm{Fin}\,5}$ at step $k$ are
mutually independent under `P`. -/
theorem iIndepFun_wienerIncrement {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (dt : ℝ≥0) (k : ℕ) :
    iIndepFun (fun j : Fin 5 ↦ wienerIncrement B dt k j) P :=
  (hB.2.2.2 (emGridTime_le_succ dt k)).1

/-- Distinct noise channels $i \ne j$ have independent increments at step $k$. -/
theorem indepFun_wienerIncrement_of_ne {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (dt : ℝ≥0) (k : ℕ) {i j : Fin 5} (hij : i ≠ j) :
    IndepFun (wienerIncrement B dt k i) (wienerIncrement B dt k j) P :=
  (iIndepFun_wienerIncrement hB dt k).indepFun hij

/-- Any $\mathcal{F}_{t_k}$-measurable random variable $Z$ is independent of the forward Brownian
increment $\Delta B_k^{(j)}$. -/
theorem indepFun_past_wienerIncrement {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) [MeasurableSpace E] (dt : ℝ≥0) (k : ℕ)
    (j : Fin 5) {Z : Ω → E} (hZ : Measurable[ℱ (emGridTime dt k)] Z) :
    IndepFun Z (wienerIncrement B dt k j) P := by
  rw [wienerIncrement_def]
  exact (hB.coord_isFilteredPreBrownianReal j).indepFun_sub (emGridTime_le_succ dt k) hZ

/-- Integrability of any $L^p$ power of a coordinate Brownian increment $\Delta B_k^{(j)}$. -/
theorem memLp_wienerIncrement {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (dt : ℝ≥0) (k : ℕ) (j : Fin 5) (q : ℝ≥0) :
    MemLp (wienerIncrement B dt k j) q P :=
  (hasLaw_wienerIncrement hB dt k j).memLp (memLp_id_gaussianReal q)

/-- Zero mean $\mathbb{E}[\Delta B_k^{(j)}] = 0$ of each coordinate Brownian increment. -/
theorem integral_wienerIncrement {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (dt : ℝ≥0) (k : ℕ) (j : Fin 5) :
    ∫ ω, wienerIncrement B dt k j ω ∂P = 0 := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hcond := (hB.coord_isFilteredPreBrownianReal j).condExp_sub (emGridTime_le_succ dt k)
  rw [wienerIncrement_def, ← integral_condExp (ℱ.le (emGridTime dt k)),
    integral_congr_ae hcond]
  simp

/-- Second moment $\mathbb{E}[(\Delta B_k^{(j)})^2] = \Delta t$ of each coordinate Brownian
increment. -/
theorem integral_wienerIncrement_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (dt : ℝ≥0) (k : ℕ) (j : Fin 5) :
    ∫ ω, (wienerIncrement B dt k j ω) ^ 2 ∂P = (dt : ℝ) := by
  have h := (hB.coord_isFilteredPreBrownianReal j).toIsPreBrownianReal.integral_sq_sub_of_le
    (emGridTime_le_succ dt k)
  have hsub : (emGridTime dt (k + 1) : ℝ) - (emGridTime dt k : ℝ) = (dt : ℝ) := by
    rw [emGridTime_succ, NNReal.coe_add, add_sub_cancel_left]
  simpa only [wienerIncrement_apply, hsub] using h

/-- Standardized Gaussian increment $Z_k^{(j)}(\omega) = (\sqrt{\Delta t})^{-1} \Delta
B_k^{(j)}(\omega)$. -/
def stdNormalIncrement {Ω : Type*} (B : Fin 5 → ℝ≥0 → Ω → ℝ) (dt : ℝ≥0) (k : ℕ) (j : Fin 5)
    (ω : Ω) : ℝ :=
  (Real.sqrt (dt : ℝ))⁻¹ * wienerIncrement B dt k j ω

/-- Function-level definition of `stdNormalIncrement`. -/
theorem stdNormalIncrement_def {Ω : Type*} (B : Fin 5 → ℝ≥0 → Ω → ℝ) (dt : ℝ≥0) (k : ℕ)
    (j : Fin 5) : stdNormalIncrement B dt k j =
      fun ω ↦ (Real.sqrt (dt : ℝ))⁻¹ * wienerIncrement B dt k j ω := by rfl

/-- Pointwise evaluation of `stdNormalIncrement`. -/
@[simp, grind =] theorem stdNormalIncrement_apply {Ω : Type*} (B : Fin 5 → ℝ≥0 → Ω → ℝ)
    (dt : ℝ≥0) (k : ℕ) (j : Fin 5) (ω : Ω) :
    stdNormalIncrement B dt k j ω = (Real.sqrt (dt : ℝ))⁻¹ * wienerIncrement B dt k j ω := by rfl

/-- Exact scaling representation $\Delta B_k^{(j)}(\omega) = \sqrt{\Delta t}\, Z_k^{(j)}(\omega)$
when $\Delta t > 0$. -/
theorem wienerIncrement_eq_sqrt_mul {Ω : Type*} (B : Fin 5 → ℝ≥0 → Ω → ℝ) {dt : ℝ≥0}
    (hdt : 0 < dt) (k : ℕ) (j : Fin 5) (ω : Ω) :
    wienerIncrement B dt k j ω = Real.sqrt (dt : ℝ) * stdNormalIncrement B dt k j ω := by
  rw [stdNormalIncrement_apply,
    mul_inv_cancel_left₀ (Real.sqrt_ne_zero'.mpr (NNReal.coe_pos.mpr hdt))]

/-- Standard normal law $Z_k^{(j)} \sim \mathcal{N}(0, 1)$ when $\Delta t > 0$. -/
theorem hasLaw_stdNormalIncrement {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) {dt : ℝ≥0} (hdt : 0 < dt) (k : ℕ) (j : Fin 5) :
    HasLaw (stdNormalIncrement B dt k j) (gaussianReal 0 1) P := by
  let c : ℝ := (Real.sqrt (dt : ℝ))⁻¹
  have hdt_real : (0 : ℝ) < (dt : ℝ) := NNReal.coe_pos.mpr hdt
  have hlaw := hasLaw_wienerIncrement hB dt k j
  have hmeas : Measurable (fun x : ℝ ↦ c * x) := measurable_const_mul c
  refine ⟨hmeas.comp_aemeasurable hlaw.aemeasurable, ?_⟩
  have hcomp : stdNormalIncrement B dt k j = (fun x : ℝ ↦ c * x) ∘ wienerIncrement B dt k j := by
    ext ω; exact stdNormalIncrement_apply B dt k j ω
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hlaw.aemeasurable,
    hlaw.map_eq, gaussianReal_map_const_mul, mul_zero]
  congr 1; ext; change c ^ 2 * (dt : ℝ) = 1
  dsimp only [c]; rw [inv_pow, Real.sq_sqrt hdt_real.le, inv_mul_cancel₀ hdt_real.ne']

/-- Mutual independence of the five standardized Gaussian increments $(Z_k^{(j)})_{j \in
\mathrm{Fin}\,5}$. -/
theorem iIndepFun_stdNormalIncrement {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (dt : ℝ≥0) (k : ℕ) :
    iIndepFun (fun j : Fin 5 ↦ stdNormalIncrement B dt k j) P := by
  convert (iIndepFun_wienerIncrement hB dt k).comp
    (fun _ : Fin 5 ↦ fun x : ℝ ↦ (Real.sqrt (dt : ℝ))⁻¹ * x)
    (fun _ ↦ measurable_const_mul _) using 1
  ext j ω; exact stdNormalIncrement_apply B dt k j ω

/-! ## Euler–Maruyama Step and Discrete Trajectory -/

/-- One-step five-channel Euler–Maruyama update $x + \Delta t \cdot f(x) + \sum_{j=0}^4 \Delta W_j
\cdot g_j(x)$ on `EuclideanSpace ℝ (Fin 6)`. -/
def hpaiEMStep (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6)) (dt : ℝ)
    (dW : Fin 5 → ℝ) : EuclideanSpace ℝ (Fin 6) :=
  x + dt • odeDrift p x + ∑ j : Fin 5, dW j • sdeDiff p j x

/-- Definitional formula for `hpaiEMStep`. -/
theorem hpaiEMStep_def (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6)) (dt : ℝ)
    (dW : Fin 5 → ℝ) :
    hpaiEMStep p x dt dW = x + dt • odeDrift p x + ∑ j : Fin 5, dW j • sdeDiff p j x := by rfl

/-- Susceptible compartment $S$ update of `hpaiEMStep`. -/
@[simp, grind =] theorem hpaiEMStep_apply_S (p : EpidemiologicalRates)
    (x : EuclideanSpace ℝ (Fin 6)) (dt : ℝ) (dW : Fin 5 → ℝ) :
    hpaiEMStep p x dt dW 0 = x 0 + odeDrift p x 0 * dt + p.sigmaS * x 0 * dW 0 := by
  rw [hpaiEMStep_def]; simp [Fin.sum_univ_five, sdeDiff_apply]; ring

/-- Exposed compartment $E$ update of `hpaiEMStep`. -/
@[simp, grind =] theorem hpaiEMStep_apply_E (p : EpidemiologicalRates)
    (x : EuclideanSpace ℝ (Fin 6)) (dt : ℝ) (dW : Fin 5 → ℝ) :
    hpaiEMStep p x dt dW 1 = x 1 + odeDrift p x 1 * dt + p.sigmaE * x 1 * dW 1 := by
  rw [hpaiEMStep_def]; simp [Fin.sum_univ_five, sdeDiff_apply]; ring

/-- Symptomatic infectious compartment $I_s$ update of `hpaiEMStep`. -/
@[simp, grind =] theorem hpaiEMStep_apply_Is (p : EpidemiologicalRates)
    (x : EuclideanSpace ℝ (Fin 6)) (dt : ℝ) (dW : Fin 5 → ℝ) :
    hpaiEMStep p x dt dW 2 = x 2 + odeDrift p x 2 * dt + p.sigmaIs * x 2 * dW 2 := by
  rw [hpaiEMStep_def]; simp [Fin.sum_univ_five, sdeDiff_apply]; ring

/-- Asymptomatic infectious compartment $I_a$ update of `hpaiEMStep`. -/
@[simp, grind =] theorem hpaiEMStep_apply_Ia (p : EpidemiologicalRates)
    (x : EuclideanSpace ℝ (Fin 6)) (dt : ℝ) (dW : Fin 5 → ℝ) :
    hpaiEMStep p x dt dW 3 = x 3 + odeDrift p x 3 * dt + p.sigmaIa * x 3 * dW 3 := by
  rw [hpaiEMStep_def]; simp [Fin.sum_univ_five, sdeDiff_apply]; ring

/-- Removed / recovered compartment $R$ update of `hpaiEMStep` (zero diffusive volatility). -/
@[simp, grind =] theorem hpaiEMStep_apply_R (p : EpidemiologicalRates)
    (x : EuclideanSpace ℝ (Fin 6)) (dt : ℝ) (dW : Fin 5 → ℝ) :
    hpaiEMStep p x dt dW 4 = x 4 + odeDrift p x 4 * dt := by
  rw [hpaiEMStep_def]; simp [Fin.sum_univ_five, sdeDiff_apply]; ring

/-- Environmental pathogen load $B$ update of `hpaiEMStep`. -/
@[simp, grind =] theorem hpaiEMStep_apply_B (p : EpidemiologicalRates)
    (x : EuclideanSpace ℝ (Fin 6)) (dt : ℝ) (dW : Fin 5 → ℝ) :
    hpaiEMStep p x dt dW 5 = x 5 + odeDrift p x 5 * dt + p.sigmaB * x 5 * dW 4 := by
  rw [hpaiEMStep_def]; simp [Fin.sum_univ_five, sdeDiff_apply]; ring

private lemma toLp_update_self (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    WithLp.toLp 2 (Function.update x.ofLp i (x i)) = x := by
  ext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Susceptible coordinate update of `hpaiEMStep` as `ProbabilityTheory.eulerMaruyamaStep`. -/
theorem hpaiEMStep_S_eq_eulerMaruyamaStep (p : EpidemiologicalRates)
    (x : EuclideanSpace ℝ (Fin 6)) (dt : ℝ) (dW : Fin 5 → ℝ) : hpaiEMStep p x dt dW 0 =
      eulerMaruyamaStep (fun u ↦ odeDrift p (WithLp.toLp 2 (Function.update x.ofLp 0 u)) 0)
        (fun u ↦ p.sigmaS * u) (x 0) dt (dW 0) := by
  rw [hpaiEMStep_apply_S, eulerMaruyamaStep_apply, toLp_update_self]

/-- Exposed coordinate update of `hpaiEMStep` as `ProbabilityTheory.eulerMaruyamaStep`. -/
theorem hpaiEMStep_E_eq_eulerMaruyamaStep (p : EpidemiologicalRates)
    (x : EuclideanSpace ℝ (Fin 6)) (dt : ℝ) (dW : Fin 5 → ℝ) : hpaiEMStep p x dt dW 1 =
      eulerMaruyamaStep (fun u ↦ odeDrift p (WithLp.toLp 2 (Function.update x.ofLp 1 u)) 1)
        (fun u ↦ p.sigmaE * u) (x 1) dt (dW 1) := by
  rw [hpaiEMStep_apply_E, eulerMaruyamaStep_apply, toLp_update_self]

/-- Symptomatic infectious coordinate update of `hpaiEMStep` as
`ProbabilityTheory.eulerMaruyamaStep`. -/
theorem hpaiEMStep_Is_eq_eulerMaruyamaStep (p : EpidemiologicalRates)
    (x : EuclideanSpace ℝ (Fin 6)) (dt : ℝ) (dW : Fin 5 → ℝ) : hpaiEMStep p x dt dW 2 =
      eulerMaruyamaStep (fun u ↦ odeDrift p (WithLp.toLp 2 (Function.update x.ofLp 2 u)) 2)
        (fun u ↦ p.sigmaIs * u) (x 2) dt (dW 2) := by
  rw [hpaiEMStep_apply_Is, eulerMaruyamaStep_apply, toLp_update_self]

/-- Asymptomatic infectious coordinate update of `hpaiEMStep` as
`ProbabilityTheory.eulerMaruyamaStep`. -/
theorem hpaiEMStep_Ia_eq_eulerMaruyamaStep (p : EpidemiologicalRates)
    (x : EuclideanSpace ℝ (Fin 6)) (dt : ℝ) (dW : Fin 5 → ℝ) : hpaiEMStep p x dt dW 3 =
      eulerMaruyamaStep (fun u ↦ odeDrift p (WithLp.toLp 2 (Function.update x.ofLp 3 u)) 3)
        (fun u ↦ p.sigmaIa * u) (x 3) dt (dW 3) := by
  rw [hpaiEMStep_apply_Ia, eulerMaruyamaStep_apply, toLp_update_self]

/-- Removed coordinate update of `hpaiEMStep` as `ProbabilityTheory.eulerMaruyamaStep` with zero
volatility. -/
theorem hpaiEMStep_R_eq_eulerMaruyamaStep (p : EpidemiologicalRates)
    (x : EuclideanSpace ℝ (Fin 6)) (dt : ℝ) (dW : Fin 5 → ℝ) : hpaiEMStep p x dt dW 4 =
      eulerMaruyamaStep (fun u ↦ odeDrift p (WithLp.toLp 2 (Function.update x.ofLp 4 u)) 4)
        0 (x 4) dt 0 := by
  rw [hpaiEMStep_apply_R, eulerMaruyamaStep_zero_volatility, toLp_update_self]

/-- Environmental pathogen coordinate update of `hpaiEMStep` as
`ProbabilityTheory.eulerMaruyamaStep`. -/
theorem hpaiEMStep_B_eq_eulerMaruyamaStep (p : EpidemiologicalRates)
    (x : EuclideanSpace ℝ (Fin 6)) (dt : ℝ) (dW : Fin 5 → ℝ) : hpaiEMStep p x dt dW 5 =
      eulerMaruyamaStep (fun u ↦ odeDrift p (WithLp.toLp 2 (Function.update x.ofLp 5 u)) 5)
        (fun u ↦ p.sigmaB * u) (x 5) dt (dW 4) := by
  rw [hpaiEMStep_apply_B, eulerMaruyamaStep_apply, toLp_update_self]

/-- Recursive five-channel Euler–Maruyama sample trajectory driven by `B : Fin 5 → ℝ≥0 → Ω → ℝ`
from initial state `X₀ : Ω → EuclideanSpace ℝ (Fin 6)`. -/
def hpaiEMTrajectory {Ω : Type*} (p : EpidemiologicalRates) (dt : ℝ≥0)
    (B : Fin 5 → ℝ≥0 → Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin 6)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin 6) :=
  Nat.rec X₀ fun k X ω ↦ hpaiEMStep p (X ω) (dt : ℝ) (fun j ↦ wienerIncrement B dt k j ω)

/-- Function-level recursive definition of `hpaiEMTrajectory`. -/
theorem hpaiEMTrajectory_def {Ω : Type*} (p : EpidemiologicalRates) (dt : ℝ≥0)
    (B : Fin 5 → ℝ≥0 → Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin 6)) :
    hpaiEMTrajectory p dt B X₀ = Nat.rec X₀ fun k X ω ↦
      hpaiEMStep p (X ω) (dt : ℝ) (fun j ↦ wienerIncrement B dt k j ω) := by rfl

/-- Initial state $X_0$ of `hpaiEMTrajectory`. -/
@[simp, grind =] theorem hpaiEMTrajectory_zero {Ω : Type*} (p : EpidemiologicalRates) (dt : ℝ≥0)
    (B : Fin 5 → ℝ≥0 → Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin 6)) :
    hpaiEMTrajectory p dt B X₀ 0 = X₀ := by rfl

/-- One-step Euler–Maruyama recurrence for `hpaiEMTrajectory` at step $k + 1$. -/
@[simp, grind =] theorem hpaiEMTrajectory_succ {Ω : Type*} (p : EpidemiologicalRates) (dt : ℝ≥0)
    (B : Fin 5 → ℝ≥0 → Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin 6)) (k : ℕ) (ω : Ω) :
    hpaiEMTrajectory p dt B X₀ (k + 1) ω =
      hpaiEMStep p (hpaiEMTrajectory p dt B X₀ k ω) (dt : ℝ)
        (fun j ↦ wienerIncrement B dt k j ω) := by rfl

/-- Pathwise telescoping sum decomposition of `hpaiEMTrajectory` into initial condition, Riemann
drift sum, and discrete Itô noise sum. -/
theorem hpaiEMTrajectory_eq_add_sum {Ω : Type*} (p : EpidemiologicalRates) (dt : ℝ≥0)
    (B : Fin 5 → ℝ≥0 → Ω → ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin 6)) (n : ℕ) (ω : Ω) :
    hpaiEMTrajectory p dt B X₀ n ω =
      X₀ ω + ∑ k ∈ Finset.range n, (dt : ℝ) • odeDrift p (hpaiEMTrajectory p dt B X₀ k ω) +
        ∑ k ∈ Finset.range n, ∑ j : Fin 5,
          wienerIncrement B dt k j ω • sdeDiff p j (hpaiEMTrajectory p dt B X₀ k ω) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [hpaiEMTrajectory_succ, hpaiEMStep_def, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    abel

/-! ## Filtration Adaptedness, Conditional Drift, Moments, and Zero-Noise Limit -/

/-- Strong $\mathcal{F}_{t_k}$-measurability of `hpaiEMTrajectory` at every grid index $k \in
\mathbb{N}$ whenever `B` is `ℱ`-adapted and the initial state `X₀` is strongly
$\mathcal{F}_0$-measurable. -/
theorem stronglyMeasurable_hpaiEMTrajectory {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (p : EpidemiologicalRates) (dt : ℝ≥0)
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} (hX₀ : StronglyMeasurable[ℱ 0] X₀) :
    ∀ k : ℕ, StronglyMeasurable[ℱ (emGridTime dt k)] (hpaiEMTrajectory p dt B X₀ k)
  | 0 => by rw [emGridTime_zero, hpaiEMTrajectory_zero]; exact hX₀
  | k + 1 => by
    have hstep : emGridTime dt k ≤ emGridTime dt (k + 1) := emGridTime_le_succ dt k
    have hXk : StronglyMeasurable[ℱ (emGridTime dt (k + 1))] (hpaiEMTrajectory p dt B X₀ k) :=
      (stronglyMeasurable_hpaiEMTrajectory hB p dt hX₀ k).mono (ℱ.mono hstep)
    have hDrift : StronglyMeasurable[ℱ (emGridTime dt (k + 1))]
        (fun ω ↦ (dt : ℝ) • odeDrift p (hpaiEMTrajectory p dt B X₀ k ω)) :=
      ((measurable_odeDrift p).stronglyMeasurable.comp_measurable hXk.measurable).const_smul
        (dt : ℝ)
    have hCh (j : Fin 5) : StronglyMeasurable[ℱ (emGridTime dt (k + 1))]
        (fun ω ↦ wienerIncrement B dt k j ω • sdeDiff p j (hpaiEMTrajectory p dt B X₀ k ω)) := by
      have hdW : StronglyMeasurable[ℱ (emGridTime dt (k + 1))] (wienerIncrement B dt k j) := by
        rw [wienerIncrement_def]
        exact ((hB.2.2.1 j).stronglyAdapted (emGridTime dt (k + 1))).sub
          (((hB.2.2.1 j).stronglyAdapted (emGridTime dt k)).mono (ℱ.mono hstep))
      exact hdW.smul ((measurable_sdeDiff p j).stronglyMeasurable.comp_measurable hXk.measurable)
    have hNoise : StronglyMeasurable[ℱ (emGridTime dt (k + 1))]
        (fun ω ↦ ∑ j : Fin 5,
          wienerIncrement B dt k j ω • sdeDiff p j (hpaiEMTrajectory p dt B X₀ k ω)) := by
      simp only [Fin.sum_univ_five]
      exact ((((hCh 0).add (hCh 1)).add (hCh 2)).add (hCh 3)).add (hCh 4)
    have heq : hpaiEMTrajectory p dt B X₀ (k + 1) = fun ω ↦ hpaiEMTrajectory p dt B X₀ k ω +
        (dt : ℝ) • odeDrift p (hpaiEMTrajectory p dt B X₀ k ω) +
        ∑ j : Fin 5, wienerIncrement B dt k j ω • sdeDiff p j (hpaiEMTrajectory p dt B X₀ k ω) := by
      ext ω; rw [hpaiEMTrajectory_succ, hpaiEMStep_def]
    rw [heq]; exact (hXk.add hDrift).add hNoise

private lemma exists_norm_sdeDiff_le (p : EpidemiologicalRates) (j : Fin 5) :
    ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin 6), ‖sdeDiff p j x‖ ≤ C * ‖x‖ := by
  have hnorm (c : ℝ) (x : EuclideanSpace ℝ (Fin 6)) (i : Fin 6)
      (hsq : ‖sdeDiff p j x‖ ^ 2 = (c * x i) ^ 2) : ‖sdeDiff p j x‖ ≤ |c| * ‖x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i)
      (abs_nonneg c)
  fin_cases j
  · exact ⟨|p.sigmaS|, fun x ↦ hnorm p.sigmaS x 0 (by
      simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_six, sdeDiff_apply])⟩
  · exact ⟨|p.sigmaE|, fun x ↦ hnorm p.sigmaE x 1 (by
      simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_six, sdeDiff_apply])⟩
  · exact ⟨|p.sigmaIs|, fun x ↦ hnorm p.sigmaIs x 2 (by
      simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_six, sdeDiff_apply])⟩
  · exact ⟨|p.sigmaIa|, fun x ↦ hnorm p.sigmaIa x 3 (by
      simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_six, sdeDiff_apply])⟩
  · exact ⟨|p.sigmaB|, fun x ↦ hnorm p.sigmaB x 5 (by
      simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_six, sdeDiff_apply])⟩

private lemma integrable_sdeDiff_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p : EpidemiologicalRates) (j : Fin 5) {Y : Ω → EuclideanSpace ℝ (Fin 6)}
    (hY : Integrable Y P) : Integrable (fun ω ↦ sdeDiff p j (Y ω)) P := by
  obtain ⟨C, hC⟩ := exists_norm_sdeDiff_le p j
  exact (hY.norm.const_mul C).mono'
    ((measurable_sdeDiff p j).aestronglyMeasurable.comp_aemeasurable hY.aemeasurable)
    (Filter.Eventually.of_forall fun ω ↦ hC (Y ω))

private lemma memLp_sdeDiff_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p : EpidemiologicalRates) (j : Fin 5) {Y : Ω → EuclideanSpace ℝ (Fin 6)}
    {q : ℝ≥0∞} (hY : MemLp Y q P) : MemLp (fun ω ↦ sdeDiff p j (Y ω)) q P := by
  obtain ⟨C, hC⟩ := exists_norm_sdeDiff_le p j
  exact MemLp.of_le_mul hY
    ((measurable_sdeDiff p j).aestronglyMeasurable.comp_aemeasurable hY.aemeasurable)
    (Filter.Eventually.of_forall fun ω ↦ hC (Y ω))

private lemma integrable_wienerIncrement_smul_sdeDiff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (p : EpidemiologicalRates) (dt : ℝ≥0)
    (k : ℕ) (j : Fin 5) {Y : Ω → EuclideanSpace ℝ (Fin 6)}
    (hYm : StronglyMeasurable[ℱ (emGridTime dt k)] Y) (hY : Integrable Y P) :
    Integrable (fun ω ↦ wienerIncrement B dt k j ω • sdeDiff p j (Y ω)) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let g : Ω → EuclideanSpace ℝ (Fin 6) := fun ω ↦ sdeDiff p j (Y ω)
  have hgm : StronglyMeasurable[ℱ (emGridTime dt k)] g :=
    (measurable_sdeDiff p j).stronglyMeasurable.comp_measurable hYm.measurable
  have hgi : Integrable g P := integrable_sdeDiff_comp p j hY
  have hdWi : Integrable (wienerIncrement B dt k j) P :=
    (memLp_wienerIncrement hB dt k j 1).integrable le_rfl
  have hind : IndepFun (fun ω ↦ ‖g ω‖) (fun ω ↦ ‖wienerIncrement B dt k j ω‖) P :=
    (indepFun_past_wienerIncrement hB dt k j hgm.measurable).comp
      continuous_norm.measurable continuous_norm.measurable
  exact (hind.symm.integrable_mul hdWi.norm hgi.norm).mono'
    (hdWi.aestronglyMeasurable.smul hgi.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ by rw [norm_smul]; exact le_rfl)

private lemma condExp_wienerIncrement_smul_sdeDiff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (p : EpidemiologicalRates) (dt : ℝ≥0)
    (k : ℕ) (j : Fin 5) {Y : Ω → EuclideanSpace ℝ (Fin 6)}
    (hYm : StronglyMeasurable[ℱ (emGridTime dt k)] Y) (hY : Integrable Y P) :
    P[fun ω ↦ wienerIncrement B dt k j ω • sdeDiff p j (Y ω) | ℱ (emGridTime dt k)] =ᵐ[P] 0 := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let g : Ω → EuclideanSpace ℝ (Fin 6) := fun ω ↦ sdeDiff p j (Y ω)
  have hgm : StronglyMeasurable[ℱ (emGridTime dt k)] g :=
    (measurable_sdeDiff p j).stronglyMeasurable.comp_measurable hYm.measurable
  have hdWi : Integrable (wienerIncrement B dt k j) P :=
    (memLp_wienerIncrement hB dt k j 1).integrable le_rfl
  have hsmul_i : Integrable (wienerIncrement B dt k j • g) P :=
    integrable_wienerIncrement_smul_sdeDiff hB p dt k j hYm hY
  have hpull := condExp_smul_of_aestronglyMeasurable_right (m := ℱ (emGridTime dt k)) (μ := P)
    hdWi hsmul_i hgm.aestronglyMeasurable
  have hcondW : P[wienerIncrement B dt k j | ℱ (emGridTime dt k)] =ᵐ[P] 0 := by
    rw [wienerIncrement_def]
    exact (hB.coord_isFilteredPreBrownianReal j).condExp_sub (emGridTime_le_succ dt k)
  filter_upwards [hpull, hcondW] with ω hp hw
  change P[wienerIncrement B dt k j • g | ℱ (emGridTime dt k)] ω = 0
  rw [hp]; change P[wienerIncrement B dt k j | ℱ (emGridTime dt k)] ω • g ω = 0
  rw [hw, Pi.zero_apply, zero_smul]

private lemma condExp_sum_eq_zero_fin5 {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : MeasurableSpace Ω) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {M : Fin 5 → Ω → E} (hi : ∀ j : Fin 5, Integrable (M j) P)
    (h0 : ∀ j : Fin 5, P[M j | m] =ᵐ[P] 0) : P[fun ω ↦ ∑ j : Fin 5, M j ω | m] =ᵐ[P] 0 := by
  have h2 {A B : Ω → E} (hAi : Integrable A P) (hBi : Integrable B P)
      (hA0 : P[A | m] =ᵐ[P] 0) (hB0 : P[B | m] =ᵐ[P] 0) : P[fun ω ↦ A ω + B ω | m] =ᵐ[P] 0 := by
    filter_upwards [condExp_add hAi hBi m, hA0, hB0] with ω hadd ha hb
    change P[A + B | m] ω = 0; rw [hadd, Pi.add_apply, ha, hb, Pi.zero_apply, add_zero]
  have heq : (fun ω ↦ ∑ j : Fin 5, M j ω) =
      fun ω ↦ (((M 0 ω + M 1 ω) + M 2 ω) + M 3 ω) + M 4 ω := by ext ω; simp [Fin.sum_univ_five]
  rw [heq]
  exact h2 ((((hi 0).add (hi 1)).add (hi 2)).add (hi 3)) (hi 4)
    (h2 (((hi 0).add (hi 1)).add (hi 2)) (hi 3)
      (h2 ((hi 0).add (hi 1)) (hi 2) (h2 (hi 0) (hi 1) (h0 0) (h0 1)) (h0 2)) (h0 3)) (h0 4)

/-- Conditional expectation of the one-step Euler–Maruyama increment given $\mathcal{F}_{t_k}$
equals the deterministic drift increment $\Delta t \cdot f(X_k)$ almost everywhere. -/
theorem condExp_hpaiEMTrajectory_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (p : EpidemiologicalRates) (dt : ℝ≥0)
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} (hX₀ : StronglyMeasurable[ℱ 0] X₀) {k : ℕ}
    (hXk : Integrable (hpaiEMTrajectory p dt B X₀ k) P)
    (hDrift : Integrable (fun ω ↦ odeDrift p (hpaiEMTrajectory p dt B X₀ k ω)) P) :
    P[fun ω ↦ hpaiEMTrajectory p dt B X₀ (k + 1) ω - hpaiEMTrajectory p dt B X₀ k ω |
      ℱ (emGridTime dt k)] =ᵐ[P]
      fun ω ↦ (dt : ℝ) • odeDrift p (hpaiEMTrajectory p dt B X₀ k ω) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let Xk := hpaiEMTrajectory p dt B X₀ k
  have hXkm : StronglyMeasurable[ℱ (emGridTime dt k)] Xk :=
    stronglyMeasurable_hpaiEMTrajectory hB p dt hX₀ k
  let D : Ω → EuclideanSpace ℝ (Fin 6) := fun ω ↦ (dt : ℝ) • odeDrift p (Xk ω)
  let M : Fin 5 → Ω → EuclideanSpace ℝ (Fin 6) :=
    fun j ω ↦ wienerIncrement B dt k j ω • sdeDiff p j (Xk ω)
  have hDm : StronglyMeasurable[ℱ (emGridTime dt k)] D :=
    ((measurable_odeDrift p).stronglyMeasurable.comp_measurable hXkm.measurable).const_smul
      (dt : ℝ)
  have hDi : Integrable D P := hDrift.smul (dt : ℝ)
  have hMi (j : Fin 5) : Integrable (M j) P :=
    integrable_wienerIncrement_smul_sdeDiff hB p dt k j hXkm hXk
  have hSum_i : Integrable (fun ω ↦ ∑ j : Fin 5, M j ω) P := by
    simp only [Fin.sum_univ_five]
    exact ((((hMi 0).add (hMi 1)).add (hMi 2)).add (hMi 3)).add (hMi 4)
  have hSum_cond : P[fun ω ↦ ∑ j : Fin 5, M j ω | ℱ (emGridTime dt k)] =ᵐ[P] 0 :=
    condExp_sum_eq_zero_fin5 (P := P) (ℱ (emGridTime dt k)) hMi
      fun j ↦ condExp_wienerIncrement_smul_sdeDiff hB p dt k j hXkm hXk
  have hsub : (fun ω ↦ hpaiEMTrajectory p dt B X₀ (k + 1) ω - Xk ω) =
      D + fun ω ↦ ∑ j : Fin 5, M j ω := by
    ext ω; dsimp only [D, M, Xk, Pi.add_apply]; rw [hpaiEMTrajectory_succ, hpaiEMStep_def]
    abel_nf
  rw [hsub]
  filter_upwards [condExp_add hDi hSum_i (ℱ (emGridTime dt k)), hSum_cond] with ω hadd hz
  rw [hadd, Pi.add_apply, condExp_of_stronglyMeasurable (ℱ.le (emGridTime dt k)) hDm hDi, hz,
    Pi.zero_apply, add_zero]

/-- Unconditional conditional-drift specialization at $k = 0$ from any deterministic initial state
$x_0 \in \mathbb{R}^6$. -/
theorem condExp_hpaiEMTrajectory_one_sub_const {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (p : EpidemiologicalRates) (dt : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin 6)) :
    P[fun ω ↦ hpaiEMTrajectory p dt B (fun _ ↦ x₀) 1 ω - x₀ | ℱ 0] =ᵐ[P]
      fun _ ↦ (dt : ℝ) • odeDrift p x₀ := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have h := condExp_hpaiEMTrajectory_sub hB p dt (X₀ := fun _ ↦ x₀) stronglyMeasurable_const
    (k := 0) (integrable_const x₀) (integrable_const (odeDrift p x₀))
  rwa [emGridTime_zero, hpaiEMTrajectory_zero] at h

/-- One-step integrability propagation for `hpaiEMTrajectory` when both $X_k$ and `odeDrift p ∘
X_k` are integrable. -/
theorem integrable_hpaiEMTrajectory_succ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (p : EpidemiologicalRates) (dt : ℝ≥0)
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} (hX₀ : StronglyMeasurable[ℱ 0] X₀) {k : ℕ}
    (hXk : Integrable (hpaiEMTrajectory p dt B X₀ k) P)
    (hDrift : Integrable (fun ω ↦ odeDrift p (hpaiEMTrajectory p dt B X₀ k ω)) P) :
    Integrable (hpaiEMTrajectory p dt B X₀ (k + 1)) P := by
  have hXkm := stronglyMeasurable_hpaiEMTrajectory hB p dt hX₀ k
  have hMi (j : Fin 5) : Integrable
      (fun ω ↦ wienerIncrement B dt k j ω • sdeDiff p j (hpaiEMTrajectory p dt B X₀ k ω)) P :=
    integrable_wienerIncrement_smul_sdeDiff hB p dt k j hXkm hXk
  have hSum : Integrable (fun ω ↦ ∑ j : Fin 5,
      wienerIncrement B dt k j ω • sdeDiff p j (hpaiEMTrajectory p dt B X₀ k ω)) P := by
    simp only [Fin.sum_univ_five]
    exact ((((hMi 0).add (hMi 1)).add (hMi 2)).add (hMi 3)).add (hMi 4)
  have heq : hpaiEMTrajectory p dt B X₀ (k + 1) = fun ω ↦ hpaiEMTrajectory p dt B X₀ k ω +
      (dt : ℝ) • odeDrift p (hpaiEMTrajectory p dt B X₀ k ω) +
      ∑ j : Fin 5, wienerIncrement B dt k j ω • sdeDiff p j (hpaiEMTrajectory p dt B X₀ k ω) := by
    ext ω; rw [hpaiEMTrajectory_succ, hpaiEMStep_def]
  rw [heq]; exact (hXk.add (hDrift.smul (dt : ℝ))).add hSum

/-- Mean Euler–Maruyama recurrence $\mathbb{E}[X_{k+1}] = \mathbb{E}[X_k] + \Delta t \cdot
\mathbb{E}[f(X_k)]$. -/
theorem integral_hpaiEMTrajectory_succ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (p : EpidemiologicalRates) (dt : ℝ≥0)
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} (hX₀ : StronglyMeasurable[ℱ 0] X₀) {k : ℕ}
    (hXk : Integrable (hpaiEMTrajectory p dt B X₀ k) P)
    (hDrift : Integrable (fun ω ↦ odeDrift p (hpaiEMTrajectory p dt B X₀ k ω)) P) :
    ∫ ω, hpaiEMTrajectory p dt B X₀ (k + 1) ω ∂P =
      (∫ ω, hpaiEMTrajectory p dt B X₀ k ω ∂P) +
        (dt : ℝ) • ∫ ω, odeDrift p (hpaiEMTrajectory p dt B X₀ k ω) ∂P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hm_le := ℱ.le (emGridTime dt k)
  have hXk1 : Integrable (hpaiEMTrajectory p dt B X₀ (k + 1)) P :=
    integrable_hpaiEMTrajectory_succ hB p dt hX₀ hXk hDrift
  have hint_sub : ∫ ω, (hpaiEMTrajectory p dt B X₀ (k + 1) ω - hpaiEMTrajectory p dt B X₀ k ω) ∂P =
      ∫ ω, (dt : ℝ) • odeDrift p (hpaiEMTrajectory p dt B X₀ k ω) ∂P := by
    rw [← integral_condExp hm_le,
      integral_congr_ae (condExp_hpaiEMTrajectory_sub hB p dt hX₀ hXk hDrift)]
  rw [integral_sub hXk1 hXk, integral_smul] at hint_sub
  exact sub_eq_iff_eq_add'.mp hint_sub

/-- Unconditional mean one-step identity at $k = 0$ from any deterministic initial state $x_0$. -/
theorem integral_hpaiEMTrajectory_one_const {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (p : EpidemiologicalRates) (dt : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin 6)) :
    ∫ ω, hpaiEMTrajectory p dt B (fun _ ↦ x₀) 1 ω ∂P = x₀ + (dt : ℝ) • odeDrift p x₀ := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have h := integral_hpaiEMTrajectory_succ hB p dt (X₀ := fun _ ↦ x₀) stronglyMeasurable_const
    (k := 0) (integrable_const x₀) (integrable_const (odeDrift p x₀))
  simpa only [hpaiEMTrajectory_zero, integral_const, probReal_univ, one_smul] using h

private lemma integral_totalPop_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → EuclideanSpace ℝ (Fin 6)} (hY : Integrable Y P) :
    ∫ ω, totalPop (Y ω) ∂P = totalPop (∫ ω, Y ω ∂P) := by
  let L : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj 0 + EuclideanSpace.proj 1 +
    EuclideanSpace.proj 2 + EuclideanSpace.proj 3 + EuclideanSpace.proj 4
  have hL (x : EuclideanSpace ℝ (Fin 6)) : L x = totalPop x := by rw [totalPop_apply]; rfl
  simp_rw [← hL]; exact L.integral_comp_comm hY

/-- Discrete host population expectation balance:
$\mathbb{E}[N(X_{k+1})] = \mathbb{E}[N(X_k)] + \Delta t (\Lambda - \mu \mathbb{E}[N(X_k)] - d
\mathbb{E}[I_s(X_k) + I_a(X_k)])$. -/
theorem integral_totalPop_hpaiEMTrajectory_succ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (p : EpidemiologicalRates) (dt : ℝ≥0)
    {X₀ : Ω → EuclideanSpace ℝ (Fin 6)} (hX₀ : StronglyMeasurable[ℱ 0] X₀) {k : ℕ}
    (hXk : Integrable (hpaiEMTrajectory p dt B X₀ k) P)
    (hDrift : Integrable (fun ω ↦ odeDrift p (hpaiEMTrajectory p dt B X₀ k ω)) P) :
    ∫ ω, totalPop (hpaiEMTrajectory p dt B X₀ (k + 1) ω) ∂P =
      (∫ ω, totalPop (hpaiEMTrajectory p dt B X₀ k ω) ∂P) +
        (dt : ℝ) * (p.Lambda -
          p.mu * (∫ ω, totalPop (hpaiEMTrajectory p dt B X₀ k ω) ∂P) -
          p.d * ∫ ω, (hpaiEMTrajectory p dt B X₀ k ω 2 + hpaiEMTrajectory p dt B X₀ k ω 3) ∂P) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let Xk := hpaiEMTrajectory p dt B X₀ k
  have hXk1 := integrable_hpaiEMTrajectory_succ hB p dt hX₀ hXk hDrift
  rw [integral_totalPop_eq hXk1, integral_hpaiEMTrajectory_succ hB p dt hX₀ hXk hDrift]
  have hlin (u v : EuclideanSpace ℝ (Fin 6)) :
      totalPop (u + (dt : ℝ) • v) = totalPop u + (dt : ℝ) * totalPop v := by
    simp only [totalPop_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hlin, ← integral_totalPop_eq hXk, ← integral_totalPop_eq hDrift]
  have hhost (ω : Ω) : totalPop (odeDrift p (Xk ω)) =
      p.Lambda - p.mu * totalPop (Xk ω) - p.d * (Xk ω 2 + Xk ω 3) := by
    rw [totalPop_apply, sum_host_odeDrift]
  rw [show (∫ ω, totalPop (odeDrift p (hpaiEMTrajectory p dt B X₀ k ω)) ∂P) =
      ∫ ω, (p.Lambda - p.mu * totalPop (Xk ω) - p.d * (Xk ω 2 + Xk ω 3)) ∂P from
    integral_congr_ae (Filter.Eventually.of_forall hhost)]
  have hiN : Integrable (fun ω ↦ totalPop (Xk ω)) P := by
    let L : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj 0 + EuclideanSpace.proj 1 +
      EuclideanSpace.proj 2 + EuclideanSpace.proj 3 + EuclideanSpace.proj 4
    have hL : (fun ω ↦ totalPop (Xk ω)) = fun ω ↦ L (Xk ω) := by ext ω; rw [totalPop_apply]; rfl
    rw [hL]; exact L.integrable_comp hXk
  have hiI : Integrable (fun ω ↦ Xk ω 2 + Xk ω 3) P :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)).integrable_comp hXk).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 6)).integrable_comp hXk)
  have hisub2 {A C : Ω → ℝ} (hA : Integrable A P) (hC : Integrable C P) :
      Integrable (fun ω ↦ A ω - C ω) P := hA.sub hC
  have hsub2 {A C : Ω → ℝ} (hA : Integrable A P) (hC : Integrable C P) :
      ∫ ω, (A ω - C ω) ∂P = (∫ ω, A ω ∂P) - ∫ ω, C ω ∂P := integral_sub hA hC
  rw [hsub2 (hisub2 (integrable_const p.Lambda) (hiN.const_mul p.mu)) (hiI.const_mul p.d),
    hsub2 (integrable_const p.Lambda) (hiN.const_mul p.mu),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_const_mul]

/-- Unconditional host expectation balance at $k = 0$ from any deterministic state $x_0$. -/
theorem integral_totalPop_hpaiEMTrajectory_one_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (p : EpidemiologicalRates) (dt : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin 6)) :
    ∫ ω, totalPop (hpaiEMTrajectory p dt B (fun _ ↦ x₀) 1 ω) ∂P =
      totalPop x₀ + (dt : ℝ) * (p.Lambda - p.mu * totalPop x₀ - p.d * (x₀ 2 + x₀ 3)) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have h := integral_totalPop_hpaiEMTrajectory_succ hB p dt (X₀ := fun _ ↦ x₀)
    stronglyMeasurable_const (k := 0) (integrable_const x₀) (integrable_const (odeDrift p x₀))
  simp only [zero_add, hpaiEMTrajectory_zero, integral_const, probReal_univ, smul_eq_mul,
    one_mul] at h
  exact h

/-- Pointwise Euclidean norm identity for the five-channel multiplicative diffusion combination,
reflecting disjoint coordinate supports of `sdeDiff p j`. -/
theorem norm_sum_smul_sdeDiff_sq (p : EpidemiologicalRates) (x : EuclideanSpace ℝ (Fin 6))
    (dW : Fin 5 → ℝ) :
    ‖∑ j : Fin 5, dW j • sdeDiff p j x‖ ^ 2 = ∑ j : Fin 5, (dW j) ^ 2 * ‖sdeDiff p j x‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_six, Fin.sum_univ_five, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, sdeDiff_apply, Real.norm_eq_abs, sq_abs]; ring

private lemma integral_sum_fin5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Fin 5 → Ω → ℝ} (hf : ∀ j : Fin 5, Integrable (f j) P) :
    ∫ ω, (∑ j : Fin 5, f j ω) ∂P = ∑ j : Fin 5, ∫ ω, f j ω ∂P := by
  have hi2 {A C : Ω → ℝ} (hA : Integrable A P) (hC : Integrable C P) :
      Integrable (fun ω ↦ A ω + C ω) P := hA.add hC
  have h2 {A C : Ω → ℝ} (hA : Integrable A P) (hC : Integrable C P) :
      ∫ ω, (A ω + C ω) ∂P = (∫ ω, A ω ∂P) + ∫ ω, C ω ∂P := integral_add hA hC
  simp only [Fin.sum_univ_five]
  rw [h2 (hi2 (hi2 (hi2 (hf 0) (hf 1)) (hf 2)) (hf 3)) (hf 4),
    h2 (hi2 (hi2 (hf 0) (hf 1)) (hf 2)) (hf 3),
    h2 (hi2 (hf 0) (hf 1)) (hf 2), h2 (hf 0) (hf 1)]

/-- Exact second-moment Itô isometry for the one-step five-channel multiplicative noise increment
applied to any $\mathcal{F}_{t_k}$-measurable $L^2$ state $Y$. -/
theorem integral_norm_noise_step_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 5 → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (p : EpidemiologicalRates) (dt : ℝ≥0) (k : ℕ)
    {Y : Ω → EuclideanSpace ℝ (Fin 6)}
    (hYm : StronglyMeasurable[ℱ (emGridTime dt k)] Y) (hY₂ : MemLp Y 2 P) :
    ∫ ω, ‖∑ j : Fin 5, wienerIncrement B dt k j ω • sdeDiff p j (Y ω)‖ ^ 2 ∂P =
      (dt : ℝ) * ∑ j : Fin 5, ∫ ω, ‖sdeDiff p j (Y ω)‖ ^ 2 ∂P := by
  have hstep : emGridTime dt k ≤ emGridTime dt (k + 1) := emGridTime_le_succ dt k
  have hsub : (emGridTime dt (k + 1) : ℝ) - (emGridTime dt k : ℝ) = (dt : ℝ) := by
    rw [emGridTime_succ, NNReal.coe_add, add_sub_cancel_left]
  simp_rw [norm_sum_smul_sdeDiff_sq]
  have hint (j : Fin 5) : Integrable
      (fun ω ↦ (wienerIncrement B dt k j ω) ^ 2 * ‖sdeDiff p j (Y ω)‖ ^ 2) P := by
    have hgm : StronglyMeasurable[ℱ (emGridTime dt k)] (fun ω ↦ ‖sdeDiff p j (Y ω)‖) :=
      continuous_norm.stronglyMeasurable.comp_measurable
        ((measurable_sdeDiff p j).comp hYm.measurable)
    have hprod₂ := (hB.coord_isFilteredPreBrownianReal j).memLp_mul_sub hstep hgm
      (memLp_sdeDiff_comp p j hY₂).norm
    simpa only [wienerIncrement_apply, mul_pow, mul_comm] using hprod₂.integrable_sq
  rw [integral_sum_fin5 hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hgm : StronglyMeasurable[ℱ (emGridTime dt k)] (fun ω ↦ ‖sdeDiff p j (Y ω)‖) :=
    continuous_norm.stronglyMeasurable.comp_measurable
      ((measurable_sdeDiff p j).comp hYm.measurable)
  have hiso := (hB.coord_isFilteredPreBrownianReal j).integral_sq_mul_sub hstep hgm
  rw [hsub] at hiso
  calc ∫ ω, (wienerIncrement B dt k j ω) ^ 2 * ‖sdeDiff p j (Y ω)‖ ^ 2 ∂P
      = ∫ ω, (‖sdeDiff p j (Y ω)‖ * (B j (emGridTime dt (k + 1)) ω -
          B j (emGridTime dt k) ω)) ^ 2 ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only; rw [wienerIncrement_apply]; ring)
    _ = (∫ ω, ‖sdeDiff p j (Y ω)‖ ^ 2 ∂P) * (dt : ℝ) := hiso
    _ = (dt : ℝ) * ∫ ω, ‖sdeDiff p j (Y ω)‖ ^ 2 ∂P := mul_comm _ _

/-- Deterministic forward Euler recursion $x_{k+1} = x_k + \Delta t \cdot f(x_k)$ on
`EuclideanSpace ℝ (Fin 6)`. -/
def hpaiForwardEuler (p : EpidemiologicalRates) (dt : ℝ) (x₀ : EuclideanSpace ℝ (Fin 6)) :
    ℕ → EuclideanSpace ℝ (Fin 6) :=
  Nat.rec x₀ fun _ x ↦ x + dt • odeDrift p x

/-- Function-level definition of `hpaiForwardEuler`. -/
theorem hpaiForwardEuler_def (p : EpidemiologicalRates) (dt : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 6)) :
    hpaiForwardEuler p dt x₀ = Nat.rec x₀ fun _ x ↦ x + dt • odeDrift p x := by rfl

/-- Initial condition of `hpaiForwardEuler`. -/
@[simp, grind =] theorem hpaiForwardEuler_zero (p : EpidemiologicalRates) (dt : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 6)) : hpaiForwardEuler p dt x₀ 0 = x₀ := by rfl

/-- One-step recurrence of `hpaiForwardEuler`. -/
@[simp, grind =] theorem hpaiForwardEuler_succ (p : EpidemiologicalRates) (dt : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 6)) (k : ℕ) : hpaiForwardEuler p dt x₀ (k + 1) =
      hpaiForwardEuler p dt x₀ k + dt • odeDrift p (hpaiForwardEuler p dt x₀ k) := by rfl

/-- When all five noise intensities vanish, every diffusion channel `sdeDiff p j` is identically
zero. -/
theorem sdeDiff_eq_zero_of_zero_noise {p : EpidemiologicalRates}
    (hσ : p.sigmaS = 0 ∧ p.sigmaE = 0 ∧ p.sigmaIs = 0 ∧ p.sigmaIa = 0 ∧ p.sigmaB = 0)
    (j : Fin 5) (x : EuclideanSpace ℝ (Fin 6)) : sdeDiff p j x = 0 := by
  rcases hσ with ⟨hS, hE, hIs, hIa, hB⟩
  ext i; fin_cases j <;> fin_cases i <;> simp [sdeDiff_apply, hS, hE, hIs, hIa, hB]

/-- At zero noise intensities from a deterministic initial state $x_0$, `hpaiEMTrajectory` is
independent of the sample path $\omega$ and coincides with `hpaiForwardEuler`, satisfying
$X_{k+1}(\omega) = X_k(\omega) + \Delta t \cdot f(X_k(\omega))$. -/
theorem hpaiEMTrajectory_eq_forwardEuler_of_zero_noise {Ω : Type*} {p : EpidemiologicalRates}
    (hσ : p.sigmaS = 0 ∧ p.sigmaE = 0 ∧ p.sigmaIs = 0 ∧ p.sigmaIa = 0 ∧ p.sigmaB = 0)
    (dt : ℝ≥0) (B : Fin 5 → ℝ≥0 → Ω → ℝ) (x₀ : EuclideanSpace ℝ (Fin 6)) (k : ℕ) (ω : Ω) :
    hpaiEMTrajectory p dt B (fun _ ↦ x₀) k ω = hpaiForwardEuler p (dt : ℝ) x₀ k ∧
      hpaiEMTrajectory p dt B (fun _ ↦ x₀) (k + 1) ω =
        hpaiEMTrajectory p dt B (fun _ ↦ x₀) k ω +
          (dt : ℝ) • odeDrift p (hpaiEMTrajectory p dt B (fun _ ↦ x₀) k ω) := by
  have heq (n : ℕ) (ω' : Ω) :
      hpaiEMTrajectory p dt B (fun _ ↦ x₀) n ω' = hpaiForwardEuler p (dt : ℝ) x₀ n := by
    induction n with
    | zero => rw [hpaiEMTrajectory_zero, hpaiForwardEuler_zero]
    | succ m ih =>
      rw [hpaiEMTrajectory_succ, hpaiEMStep_def, ih, hpaiForwardEuler_succ]
      simp [sdeDiff_eq_zero_of_zero_noise hσ]
  exact ⟨heq k ω, by rw [heq (k + 1) ω, heq k ω, hpaiForwardEuler_succ]⟩

/-! ## Numerical Horizon and Baseline Parameter Specialization -/

/-- Exact grid horizon relation $t_{5000} = 500$ days and $500 / 5000 = 1/10$ at step size
$\Delta t = 1/10$. -/
theorem emGridTime_baseline_horizon :
    emGridTime (1 / 10 : ℝ≥0) 5000 = 500 ∧ (500 : ℝ≥0) / (5000 : ℕ) = (1 / 10 : ℝ≥0) := by
  constructor
  · rw [emGridTime_def, nsmul_eq_mul]; ext; push_cast; norm_num
  · ext; push_cast; norm_num

/-- Standard normal scaling law on the simulation step size $\Delta t = 1/10$. -/
theorem hasLaw_stdNormalIncrement_tenth (k : ℕ) (j : Fin 5) :
    HasLaw (stdNormalIncrement (multiWienerCoord (κ := Fin 5)) (1 / 10 : ℝ≥0) k j)
      (gaussianReal 0 1) (multiWienerMeasure (Fin 5)) :=
  hasLaw_stdNormalIncrement (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 5))
    (by norm_num) k j

/-- Mean one-step Euler–Maruyama state under `baselineRates` at $\Delta t = 1/10$. -/
theorem integral_hpaiEMTrajectory_baselineRates_one (x₀ : EuclideanSpace ℝ (Fin 6)) :
    ∫ ω, hpaiEMTrajectory baselineRates (1 / 10 : ℝ≥0) (multiWienerCoord (κ := Fin 5))
        (fun _ ↦ x₀) 1 ω ∂(multiWienerMeasure (Fin 5)) =
      x₀ + (1 / 10 : ℝ) • odeDrift baselineRates x₀ :=
  integral_hpaiEMTrajectory_one_const (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 5))
    baselineRates (1 / 10 : ℝ≥0) x₀

/-- Concrete disease-free equilibrium state $(3000, 0, 0, 0, 0, 0)$ for `baselineRates`
($\Lambda / \mu = 30 / 0.01 = 3000$) and exact positive one-step mean-square susceptible noise
fluctuation $\mathbb{E}[\|X_1 - x_{\mathrm{DFE}}\|^2] = 2250$ at $\Delta t = 1/10$. -/
theorem integral_norm_sub_baselineDFE_one_sq :
    let xDFE : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![3000, 0, 0, 0, 0, 0]
    odeDrift baselineRates xDFE = 0 ∧
      ∫ ω, ‖hpaiEMTrajectory baselineRates (1 / 10 : ℝ≥0) (multiWienerCoord (κ := Fin 5))
          (fun _ ↦ xDFE) 1 ω - xDFE‖ ^ 2 ∂(multiWienerMeasure (Fin 5)) = 2250 := by
  intro xDFE
  have hdrift : odeDrift baselineRates xDFE = 0 := by
    ext i; fin_cases i <;>
      simp [xDFE, odeDrift_apply_S, odeDrift_apply_E, odeDrift_apply_Is, odeDrift_apply_Ia,
        odeDrift_apply_R, odeDrift_apply_B, forceOfInfection_apply, totalPop_apply]
    norm_num
  refine ⟨hdrift, ?_⟩
  have hsub (ω : MultiWienerSpace (Fin 5)) :
      hpaiEMTrajectory baselineRates (1 / 10 : ℝ≥0) (multiWienerCoord (κ := Fin 5))
          (fun _ ↦ xDFE) 1 ω - xDFE =
        ∑ j : Fin 5, wienerIncrement (multiWienerCoord (κ := Fin 5)) (1 / 10 : ℝ≥0) 0 j ω •
          sdeDiff baselineRates j xDFE := by
    rw [hpaiEMTrajectory_succ, hpaiEMTrajectory_zero, hpaiEMStep_def, hdrift, smul_zero, add_zero,
      add_sub_cancel_left]
  simp_rw [hsub]
  rw [integral_norm_noise_step_sq (isFilteredIndepPreBrownian_multiWienerCoord (κ := Fin 5))
    baselineRates (1 / 10 : ℝ≥0) 0 (Y := fun _ ↦ xDFE) stronglyMeasurable_const (memLp_const xDFE)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, Fin.sum_univ_five,
    PiLp.norm_sq_eq_of_L2, Fin.sum_univ_six, sdeDiff_apply, Real.norm_eq_abs, sq_abs, xDFE,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, baselineRates_sigmaS,
    baselineRates_sigmaE, baselineRates_sigmaIs, baselineRates_sigmaIa, baselineRates_sigmaB]
  norm_num

end Papers.arxiv_2512_15118
end
end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Partohaghighi, Roummel Marcia,
   YangQuan Chen, "More Optimal Fractional-Order Stochastic Gradient Descent for Non-Convex
   Optimization Problems", arXiv:2505.02985 (v1), https://arxiv.org/abs/2505.02985. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2505_02985.Descent
public import Papers.arxiv_2505_02985.TwoScaleEffectiveDim

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Main Non-Convex Convergence Theorem for 2SEDFOSGD (Theorem 3)

Formalization of Section IV-C, Theorem 3 (lines 811–912) from
`arXiv:2505.02985v1`, proved under standard Lean axioms.

This module wires together the entire convergence pipeline on `LayerEuclideanSpace d`:
1. **Online 2SED-Adapted Fractional Order (`twoSedAdaptiveFracOrder`) & Algorithm 1 Trajectory
   (`twoSedFosgdAdaptiveTrajectory`)**: feeds the EMA Fisher matrix (`emaFisherMatrix`) through
   `pointwiseTwoScaleEffectiveDim` and Lemma 1 (`twoScaleEffectiveDim_UpperBound`) into
   `adaptiveFracOrder` and `twoSedFosgdTrajectory`.
2. **Filtration Adaptedness, Uniform Proposition 5.1 Step Bounds, & Automatic Integrability**:
   proves `ℱ t`-strong measurability of `twoSedAdaptiveFracOrder` (via `Matrix.measurable_cfc_sqrt`)
   and `twoSedFosgdAdaptiveTrajectory`, derives a single deterministic iterate-step bound
   `R_Delta ≥ 0` uniform in `ω : Ω` directly from Proposition 5.1, and derives all Bochner
   integrability conditions automatically from $L$-smoothness and bounded gradients.
3. **Theorem 3**: establishes the telescoping sum
   (`weighted_sum_gradNormSq_le_of_telescoping`), the integral-ratio bound Eq. (39)
   (`main_conv_nonconvex_integral_ratio_le`), the non-asymptotic $1 / T^{1 - \rho}$ rate
   (`main_conv_nonconvex_rate_le`), the asymptotic $\mathcal{O}(1 / T^{1 - \rho})$ bound
   (`main_conv_nonconvex_isBigO`), and convergence to zero
   (`tendsto_minExpectedGradNormSq_zero`) directly on `twoSedFosgdAdaptiveTrajectory` from genuine
   conditional unbiasedness (`MeasureTheory.condExp`), as well as general adapted-exponent
   counterparts (`main_conv_nonconvex_isBigO_of_adapted`).

## Main declarations

- `Papers.arxiv_2505_02985.trajectoryEffectiveStepSize`,
  `Papers.arxiv_2505_02985.minExpectedGradNormSq`,
  `Papers.arxiv_2505_02985.minExpectedGradNormSq_le`,
  `Papers.arxiv_2505_02985.le_minExpectedGradNormSq`,
  `Papers.arxiv_2505_02985.minExpectedGradNormSq_nonneg`,
  `Papers.arxiv_2505_02985.exists_eq_minExpectedGradNormSq`,
  `Papers.arxiv_2505_02985.weighted_sum_gradNormSq_le_of_telescoping`.
- `Papers.arxiv_2505_02985.twoSedAdaptiveFracOrder`,
  `Papers.arxiv_2505_02985.twoSedFosgdAdaptiveTrajectory`,
  `Papers.arxiv_2505_02985.twoSedAdaptiveFracOrder_mem_Icc`,
  `Papers.arxiv_2505_02985.twoSedFosgdAdaptiveTrajectory_congr`,
  `Papers.arxiv_2505_02985.stronglyMeasurable_twoSedFosgdAdaptiveTrajectory`.
- `Papers.arxiv_2505_02985.main_conv_nonconvex_integral_ratio_le`,
  `Papers.arxiv_2505_02985.main_conv_nonconvex_rate_le`,
  `Papers.arxiv_2505_02985.main_conv_nonconvex_isBigO`,
  `Papers.arxiv_2505_02985.tendsto_minExpectedGradNormSq_zero`,
  `Papers.arxiv_2505_02985.main_conv_nonconvex_isBigO_of_adapted`,
  `Papers.arxiv_2505_02985.main_conv_nonconvex_isBigO_of_expected2sed`,
  `Papers.arxiv_2505_02985.not_minGradNormSq_le_weighted_layer_avg`,
  `Papers.arxiv_2505_02985.exists_unlagged_twoSed_violating_condExp_descent`.

## Source correspondence

- `nonconvex-cdc25.tex`, Section IV-C, Theorem 3
  (lines 811–912, Eqs. (33)–(40)).

## Formalization Notes

- Theorem 3 invokes the repaired constants $c_1 = 1$,
  $c_2 = \frac{L}{2}(G^2 + \sigma^2)$, $c_\Gamma = 1 / 2$, $C_\Gamma = 1$, `cDelta`, `CDelta`,
  the self-consistent Proposition 5.1 bound $R_\Delta$, and the standing pointwise gradient bound
  $\|g_t^j(\omega)\| \le \sqrt{\sigma^2 + G^2}$ (`nonconvex-cdc25.tex:504, 562`; see Notes #1 and #5
  in `README.md`).
- In the sample-path adaptive exponent `twoSedAdaptiveFracOrder`, the EMA Fisher matrix lags the
  stochastic gradient by 1 step (`g (t - 1 - s)` for `s < t`) and normalizes by the causal Lemma 1
  upper bound `twoScaleEffectiveDim_UpperBound` so that $\alpha_t^j$ is $\mathcal{F}_t$-measurable
  for Lemma 2; `exists_unlagged_twoSed_violating_condExp_descent` shows that using current-step
  $g_t$ and the observed sample-path maximum in Algorithm 1 violates Lemma 2's conditional descent
  inequality. Meanwhile, `main_conv_nonconvex_isBigO_of_expected2sed` uses the deterministic
  expectation-based 2SED (`twoScaleEffectiveDim`) directly with unlagged $g(t - s)$ and the exact
  supremum $d_{\max} = \sup_{k, u} d_\zeta^k(\varepsilon)|_u$.
- In Section IV-C, Eqs. (39)–(40) (`nonconvex-cdc25.tex:870-906`), the numerator omits the
  leading $1 +$ from the integral bound $1 + \int_1^T x^{-2\rho}\,dx = 1 + (T^{1 - 2\rho} - 1) /
  (1 - 2\rho)$ derived on line 870, and the denominator divides by the layer-sum weight
  $\sum_{t=1}^T \sum_{j=1}^L \eta_t^j$ (introducing an extra factor of $L$, i.e. $K$) even though
  $\|\nabla f(\theta^t)\|^2 = \sum_{j=1}^L \|\nabla^j f(\theta^t)\|^2$ sums rather than averages
  across layers (`not_minGradNormSq_le_weighted_layer_avg` refutes literal Eq. (40) at $K = 2$,
  $T = 1$, $\eta_t^j = 1$). The repaired bound (`main_conv_nonconvex_integral_ratio_le`) retains
  the $1 +$ term in the numerator and omits the extraneous factor $L$ from the denominator; the
  main asymptotic convergence rate $\mathcal{O}(1 / T^{1 - \rho})$ for $0.5 < \rho < 1$ is
  unchanged.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_02985

open Asymptotics Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal MatrixOrder RealInnerProductSpace Topology

/-! ### Minimum Expected Squared Gradient Norm and Telescoping Lemma -/

section MinGradAndTelescoping

variable {ι Ω : Type*} {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)]

/-- Adaptive effective learning rate $\eta_t^j(\omega)$ at iteration $t$ and layer $j$ along a
stochastic trajectory $(\theta, \alpha)$ under `powerStepSchedule μ₀ ρ`
(Section IV-B, Lemma 2, line 797). -/
@[nolint defsWithUnderscore]
def trajectoryEffectiveStepSize (μ₀ ρ δ : ℝ) (θ : ℕ → Ω → PiLp 2 H) (α : ℕ → Ω → ι → ℝ)
    (t : ℕ) (ω : Ω) (j : ι) : ℝ :=
  effectiveStepSize (powerStepSchedule μ₀ ρ t) (α t ω j) δ ‖θ t ω j - θ (t - 1) ω j‖

/-- Definitional expansion of `trajectoryEffectiveStepSize`. -/
theorem trajectoryEffectiveStepSize_def (μ₀ ρ δ : ℝ) (θ : ℕ → Ω → PiLp 2 H) (α : ℕ → Ω → ι → ℝ)
    (t : ℕ) (ω : Ω) (j : ι) :
    trajectoryEffectiveStepSize μ₀ ρ δ θ α t ω j =
      effectiveStepSize (powerStepSchedule μ₀ ρ t) (α t ω j) δ ‖θ t ω j - θ (t - 1) ω j‖ := by
  rfl

/-- Minimum expected squared gradient norm
$\min_{1 \le s \le T} \mathbb{E}[\|\nabla f(\theta^s)\|^2]$ over $s \in \{1, \dots, T\}$
(Theorem 3, line 817). -/
@[nolint defsWithUnderscore] def minExpectedGradNormSq (gradNormSq : ℕ → ℝ) (T : ℕ) : ℝ :=
  sInf (gradNormSq '' Set.Icc 1 T)

/-- Definitional expansion of `minExpectedGradNormSq`. -/
theorem minExpectedGradNormSq_def (gradNormSq : ℕ → ℝ) (T : ℕ) :
    minExpectedGradNormSq gradNormSq T = sInf (gradNormSq '' Set.Icc 1 T) := by rfl

/-- For every $s \in \{1, \dots, T\}$, `minExpectedGradNormSq gradNormSq T ≤ gradNormSq s`. -/
theorem minExpectedGradNormSq_le (gradNormSq : ℕ → ℝ) {s T : ℕ} (hs : s ∈ Set.Icc 1 T) :
    minExpectedGradNormSq gradNormSq T ≤ gradNormSq s :=
  csInf_le ((Set.finite_Icc 1 T).image gradNormSq).bddBelow (Set.mem_image_of_mem gradNormSq hs)

/-- For $T \ge 1$ and any lower bound $b$ with $\forall s \in [1, T], b \le \mathrm{gradNormSq}\ s$,
$b \le \mathrm{minExpectedGradNormSq}\ \mathrm{gradNormSq}\ T$. -/
theorem le_minExpectedGradNormSq {gradNormSq : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) {b : ℝ}
    (hb : ∀ s ∈ Set.Icc 1 T, b ≤ gradNormSq s) :
    b ≤ minExpectedGradNormSq gradNormSq T := by
  refine le_csInf ((Set.nonempty_Icc.mpr hT).image gradNormSq) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact hb s hs

/-- Nonnegativity of `minExpectedGradNormSq` for $T \ge 1$ when `gradNormSq` is nonnegative. -/
theorem minExpectedGradNormSq_nonneg {gradNormSq : ℕ → ℝ} (hnn : ∀ s, 0 ≤ gradNormSq s)
    {T : ℕ} (hT : 1 ≤ T) : 0 ≤ minExpectedGradNormSq gradNormSq T :=
  le_minExpectedGradNormSq hT fun s _ ↦ hnn s

/-- Exact attainment of `minExpectedGradNormSq`: for $T \ge 1$, there exists an iterate index
$s \in \{1, \dots, T\}$ attaining the minimum. -/
theorem exists_eq_minExpectedGradNormSq (gradNormSq : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∃ s ∈ Set.Icc 1 T, gradNormSq s = minExpectedGradNormSq gradNormSq T :=
  ((Set.nonempty_Icc.mpr hT).image gradNormSq).csInf_mem ((Set.finite_Icc 1 T).image gradNormSq)

/-- Weighted telescoping descent inequality over $t = 1, \dots, T$
(Section IV-C, Eqs. (33)–(37), lines 839–868). -/
theorem weighted_sum_gradNormSq_le_of_telescoping
    {valF gradNormSq μ : ℕ → ℝ} {f_min A B : ℝ}
    (hlow : ∀ t ≥ 1, f_min ≤ valF t)
    (hstep : ∀ t ≥ 1, valF (t + 1) ≤ valF t - A * μ t * gradNormSq t + B * (μ t) ^ 2)
    {T : ℕ} (hT : 1 ≤ T) :
    A * (∑ t ∈ Finset.Icc 1 T, μ t * gradNormSq t) ≤
      valF 1 - f_min + B * ∑ t ∈ Finset.Icc 1 T, (μ t) ^ 2 := by
  have htele : valF (T + 1) - valF 1 ≤
      -A * (∑ t ∈ Finset.Icc 1 T, μ t * gradNormSq t) + B * ∑ t ∈ Finset.Icc 1 T, (μ t) ^ 2 := by
    induction T, hT using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton]
      linarith [hstep 1 le_rfl]
    | succ k hk ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      linarith [hstep (k + 1) (by omega)]
  linarith [hlow (T + 1) (by omega)]

end MinGradAndTelescoping

/-! ### Online 2SED Adaptive Fractional Order and 2SEDFOSGD Trajectory -/

section AdaptiveTrajectory

/-- Layerwise 2SED-adapted fractional exponent wired directly to the EMA Fisher matrix
(`emaFisherMatrix`), `pointwiseTwoScaleEffectiveDim`, and the Lemma 1 uniform upper bound
`twoScaleEffectiveDim_UpperBound` (Algorithm 1, Eq. (11), and
Lemma 1, Section IV-B). -/
@[nolint defsWithUnderscore]
def twoSedAdaptiveFracOrder {K : ℕ} {d : Fin K → ℕ}
    (α₀ β γ ζ ε ξ G σ : ℝ) (g : ℕ → LayerEuclideanSpace d) (t : ℕ) (j : Fin K) : ℝ :=
  adaptiveFracOrder α₀ β
    (pointwiseTwoScaleEffectiveDim
      (emaFisherMatrix γ t (fun s i ↦ g (t - 1 - s) j i)) ζ ε ξ)
    (twoScaleEffectiveDim_UpperBound (∑ k : Fin K, d k) ζ ε ξ G σ)

/-- Definitional expansion of `twoSedAdaptiveFracOrder`. -/
theorem twoSedAdaptiveFracOrder_def {K : ℕ} {d : Fin K → ℕ}
    (α₀ β γ ζ ε ξ G σ : ℝ) (g : ℕ → LayerEuclideanSpace d) (t : ℕ) (j : Fin K) :
    twoSedAdaptiveFracOrder α₀ β γ ζ ε ξ G σ g t j =
      adaptiveFracOrder α₀ β
        (pointwiseTwoScaleEffectiveDim
          (emaFisherMatrix γ t (fun s i ↦ g (t - 1 - s) j i)) ζ ε ξ)
        (twoScaleEffectiveDim_UpperBound (∑ k : Fin K, d k) ζ ε ξ G σ) := by rfl

/-- End-to-end 2SEDFOSGD trajectory on `LayerEuclideanSpace d`
(Algorithm 1) with polynomial step schedule $\mu_t = \mu_0 / t^\rho$
and online 2SED adaptive exponents `twoSedAdaptiveFracOrder`. -/
@[nolint defsWithUnderscore]
def twoSedFosgdAdaptiveTrajectory {K : ℕ} {d : Fin K → ℕ}
    (μ₀ ρ δ α₀ β γ ζ ε ξ G σ : ℝ) (θ₀ : LayerEuclideanSpace d)
    (g : ℕ → LayerEuclideanSpace d) : ℕ → LayerEuclideanSpace d :=
  twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ)
    (twoSedAdaptiveFracOrder α₀ β γ ζ ε ξ G σ g) δ θ₀ g

/-- Definitional expansion of `twoSedFosgdAdaptiveTrajectory`. -/
theorem twoSedFosgdAdaptiveTrajectory_def {K : ℕ} {d : Fin K → ℕ}
    (μ₀ ρ δ α₀ β γ ζ ε ξ G σ : ℝ) (θ₀ : LayerEuclideanSpace d)
    (g : ℕ → LayerEuclideanSpace d) :
    twoSedFosgdAdaptiveTrajectory μ₀ ρ δ α₀ β γ ζ ε ξ G σ θ₀ g =
      twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ)
        (twoSedAdaptiveFracOrder α₀ β γ ζ ε ξ G σ g) δ θ₀ g := by rfl

/-- Containment of `twoSedAdaptiveFracOrder` in $[\alpha_0 - \beta, \alpha_0]$ derived directly
from Lemma 1 (`pointwiseTwoScaleEffectiveDim_emaFisherMatrix_le_upperBound`). -/
theorem twoSedAdaptiveFracOrder_mem_Icc {K : ℕ} {d : Fin K → ℕ} (hd_pos : 0 < ∑ k : Fin K, d k)
    {α₀ β γ ζ ε ξ G σ : ℝ} (hβ : 0 ≤ β) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hξ : 0 < ξ)
    (hGσ : 0 < G ^ 2 + σ ^ 2) (g : ℕ → LayerEuclideanSpace d)
    (hg_bound : ∀ t j, ‖g t j‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2)) (t : ℕ) (j : Fin K) :
    twoSedAdaptiveFracOrder α₀ β γ ζ ε ξ G σ g t j ∈ Set.Icc (α₀ - β) α₀ := by
  have hg_sq : ∀ s < t, (∑ i : Fin (d j), (g (t - 1 - s) j i) ^ 2) ≤ G ^ 2 + σ ^ 2 :=
    fun s _ ↦ by
      have hnorm : (∑ i : Fin (d j), (g (t - 1 - s) j i) ^ 2) = ‖g (t - 1 - s) j‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      rw [hnorm]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hg_bound (t - 1 - s) j) 2
      rw [Real.sq_sqrt (by positivity)] at hsq
      linarith
  have hd_nn : 0 ≤ pointwiseTwoScaleEffectiveDim
      (emaFisherMatrix γ t (fun s i ↦ g (t - 1 - s) j i)) ζ ε ξ :=
    pointwiseTwoScaleEffectiveDim_nonneg (posSemidef_emaFisherMatrix hγ0 hγ1 t _) hζ0 hζ1.le hε0 ξ
  have hd_le : pointwiseTwoScaleEffectiveDim
      (emaFisherMatrix γ t (fun s i ↦ g (t - 1 - s) j i)) ζ ε ξ ≤
      twoScaleEffectiveDim_UpperBound (∑ k : Fin K, d k) ζ ε ξ G σ :=
    (pointwiseTwoScaleEffectiveDim_emaFisherMatrix_le_upperBound hγ0 hγ1 hζ1 hε0 hε1 hξ t _
      hg_sq).trans (twoScaleEffectiveDim_UpperBound_mono
        (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (d k)) (Finset.mem_univ j))
        hζ0 hζ1 hε0 hε1 hξ G σ)
  have hdMax_pos : 0 < twoScaleEffectiveDim_UpperBound (∑ k : Fin K, d k) ζ ε ξ G σ :=
    twoScaleEffectiveDim_UpperBound_pos hd_pos hζ0 hζ1 hε0 hε1 hξ hGσ
  exact adaptiveFracOrder_mem_Icc hβ hd_nn hd_le hdMax_pos

/-- Causality of `twoSedAdaptiveFracOrder`: its value at step $t$ depends only on gradients
`g s` for $s < t$. -/
theorem twoSedAdaptiveFracOrder_congr {K : ℕ} {d : Fin K → ℕ}
    (α₀ β γ ζ ε ξ G σ : ℝ) {g₁ g₂ : ℕ → LayerEuclideanSpace d} {t : ℕ}
    (hg : ∀ s < t, g₁ s = g₂ s) (j : Fin K) :
    twoSedAdaptiveFracOrder α₀ β γ ζ ε ξ G σ g₁ t j =
      twoSedAdaptiveFracOrder α₀ β γ ζ ε ξ G σ g₂ t j := by
  rw [twoSedAdaptiveFracOrder_def, twoSedAdaptiveFracOrder_def]
  congr 2
  rw [emaFisherMatrix_def, emaFisherMatrix_def]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [hg (t - 1 - s) (by have := Finset.mem_range.mp hs; omega)]

/-- Causality of `twoSedFosgdAdaptiveTrajectory`: the iterate at step $t$ depends only on
gradients `g s` for $s < t$. -/
theorem twoSedFosgdAdaptiveTrajectory_congr {K : ℕ} {d : Fin K → ℕ}
    (μ₀ ρ δ α₀ β γ ζ ε ξ G σ : ℝ) (θ₀ : LayerEuclideanSpace d)
    {g₁ g₂ : ℕ → LayerEuclideanSpace d} :
    ∀ t : ℕ, (∀ s < t, g₁ s = g₂ s) →
      twoSedFosgdAdaptiveTrajectory μ₀ ρ δ α₀ β γ ζ ε ξ G σ θ₀ g₁ t =
        twoSedFosgdAdaptiveTrajectory μ₀ ρ δ α₀ β γ ζ ε ξ G σ θ₀ g₂ t
  | 0, _ => by simp only [twoSedFosgdAdaptiveTrajectory_def, twoSedFosgdTrajectory_zero]
  | 1, hg => by
    ext j
    simp only [twoSedFosgdAdaptiveTrajectory_def, twoSedFosgdTrajectory_one_apply]
    rw [hg 0 zero_lt_one]
  | k + 2, hg => by
    rw [twoSedFosgdAdaptiveTrajectory_def, twoSedFosgdAdaptiveTrajectory_def,
      twoSedFosgdTrajectory_add_two_eq, twoSedFosgdTrajectory_add_two_eq]
    have h1 := twoSedFosgdAdaptiveTrajectory_congr μ₀ ρ δ α₀ β γ ζ ε ξ G σ θ₀ (k + 1)
      (fun s hs ↦ hg s (by omega))
    have h0 := twoSedFosgdAdaptiveTrajectory_congr μ₀ ρ δ α₀ β γ ζ ε ξ G σ θ₀ k
      (fun s hs ↦ hg s (by omega))
    have hα : twoSedAdaptiveFracOrder α₀ β γ ζ ε ξ G σ g₁ (k + 1) =
        twoSedAdaptiveFracOrder α₀ β γ ζ ε ξ G σ g₂ (k + 1) :=
      funext fun j ↦ twoSedAdaptiveFracOrder_congr α₀ β γ ζ ε ξ G σ
        (fun s hs ↦ hg s (by omega)) j
    rw [twoSedFosgdAdaptiveTrajectory_def, twoSedFosgdAdaptiveTrajectory_def] at h1 h0
    rw [h1, h0, hα, hg (k + 1) (by omega)]

private lemma measurable_emaFisherMatrix {Ω : Type*} [MeasurableSpace Ω]
    {K : ℕ} {d : Fin K → ℕ} (γ : ℝ) {g : ℕ → Ω → LayerEuclideanSpace d}
    (t : ℕ) (hg : ∀ s < t, StronglyMeasurable (g s)) (j : Fin K) :
    Measurable (fun ω ↦ emaFisherMatrix γ t (fun s i ↦ g s ω j i)) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦ ?_
  have heq : (fun ω ↦ emaFisherMatrix γ t (fun s r ↦ g s ω j r) i k) =
      fun ω ↦ ∑ s ∈ Finset.range t, ((1 - γ) ^ s * γ) * (g s ω j i * g s ω j k) := by
    ext ω
    rw [emaFisherMatrix_def]
    simp [Matrix.sum_apply, vecOuterProd_apply]
  rw [heq]
  refine Finset.measurable_sum (Finset.range t) fun s hs ↦ ?_
  have hgs : Measurable (g s) := (hg s (Finset.mem_range.mp hs)).measurable
  have hcoord : ∀ r : Fin (d j), Measurable (fun ω ↦ g s ω j r) := fun r ↦
    ((EuclideanSpace.proj r).continuous.comp
      (PiLp.continuous_apply 2 (fun j : Fin K ↦ EuclideanSpace ℝ (Fin (d j))) j)).measurable.comp
      hgs
  exact measurable_const.mul ((hcoord i).mul (hcoord k))

private lemma measurable_twoSedAdaptiveFracOrder_of_mem {Ω : Type*} [MeasurableSpace Ω]
    {K : ℕ} {d : Fin K → ℕ} (α₀ β γ ζ ε ξ G σ : ℝ)
    {g : ℕ → Ω → LayerEuclideanSpace d} (t : ℕ)
    (hg : ∀ s < t, StronglyMeasurable (g s)) (j : Fin K) :
    StronglyMeasurable
      (fun ω ↦ twoSedAdaptiveFracOrder α₀ β γ ζ ε ξ G σ (fun s ↦ g s ω) t j) := by
  have hF_meas : Measurable (fun ω ↦ emaFisherMatrix γ t (fun s i ↦ g (t - 1 - s) ω j i)) :=
    measurable_emaFisherMatrix γ (g := fun s ω ↦ g (t - 1 - s) ω) t
      (fun s hs ↦ hg (t - 1 - s) (by omega)) j
  have hsqrt_meas : Measurable
      (fun ω ↦ CFC.sqrt (emaFisherMatrix γ t (fun s i ↦ g (t - 1 - s) ω j i))) :=
    Matrix.measurable_cfc_sqrt.comp hF_meas
  have hmat_meas : Measurable
      (fun ω ↦ (1 : Matrix (Fin (d j)) (Fin (d j)) ℝ) +
        (ε ^ (-ξ)) • CFC.sqrt (emaFisherMatrix γ t (fun s i ↦ g (t - 1 - s) ω j i))) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact measurable_const.add (measurable_const.mul
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hsqrt_meas)))
  have hdet_meas : Measurable
      (fun ω ↦ (1 + (ε ^ (-ξ)) •
        CFC.sqrt (emaFisherMatrix γ t (fun s i ↦ g (t - 1 - s) ω j i))).det) :=
    continuous_id.matrix_det.measurable.comp hmat_meas
  have hdcur_meas : Measurable
      (fun ω ↦ pointwiseTwoScaleEffectiveDim
        (emaFisherMatrix γ t (fun s i ↦ g (t - 1 - s) ω j i)) ζ ε ξ) := by
    have heq : (fun ω ↦ pointwiseTwoScaleEffectiveDim
        (emaFisherMatrix γ t (fun s i ↦ g (t - 1 - s) ω j i)) ζ ε ξ) =
        fun ω ↦ ζ * (d j : ℝ) + (1 - ζ) *
          (Real.log (1 + (ε ^ (-ξ)) •
            CFC.sqrt (emaFisherMatrix γ t (fun s i ↦ g (t - 1 - s) ω j i))).det /
              |Real.log (ε ^ ξ)|) :=
      funext fun ω ↦ by rw [pointwiseTwoScaleEffectiveDim_def, pointwiseCurvatureEffectiveDim_def]
    rw [heq]
    exact measurable_const.add
      (measurable_const.mul ((Real.measurable_log.comp hdet_meas).div_const _))
  have hα_meas : Measurable
      (fun ω ↦ twoSedAdaptiveFracOrder α₀ β γ ζ ε ξ G σ (fun s ↦ g s ω) t j) := by
    have heq : (fun ω ↦ twoSedAdaptiveFracOrder α₀ β γ ζ ε ξ G σ (fun s ↦ g s ω) t j) =
        fun ω ↦ α₀ - β * (pointwiseTwoScaleEffectiveDim
          (emaFisherMatrix γ t (fun s i ↦ g (t - 1 - s) ω j i)) ζ ε ξ /
          twoScaleEffectiveDim_UpperBound (∑ k : Fin K, d k) ζ ε ξ G σ) :=
      funext fun ω ↦ by rw [twoSedAdaptiveFracOrder_def, adaptiveFracOrder_def]
    rw [heq]
    exact measurable_const.sub (measurable_const.mul (hdcur_meas.div_const _))
  exact hα_meas.stronglyMeasurable

/-- `ℱ t`-strong measurability of `twoSedAdaptiveFracOrder` whenever the gradient sequence is
adapted (`∀ s, StronglyMeasurable[ℱ (s + 1)] (g s)`). -/
theorem stronglyMeasurable_twoSedAdaptiveFracOrder {Ω : Type*}
    {ℱ : ℕ → MeasurableSpace Ω} (hℱ_mono : Monotone ℱ)
    {K : ℕ} {d : Fin K → ℕ} (α₀ β γ ζ ε ξ G σ : ℝ)
    (g : ℕ → Ω → LayerEuclideanSpace d) (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (t : ℕ) (j : Fin K) :
    StronglyMeasurable[ℱ t]
      (fun ω ↦ twoSedAdaptiveFracOrder α₀ β γ ζ ε ξ G σ (fun s ↦ g s ω) t j) :=
  @measurable_twoSedAdaptiveFracOrder_of_mem Ω (ℱ t) K d α₀ β γ ζ ε ξ G σ g t
    (fun s hs ↦ (hg_meas s).mono (hℱ_mono (by omega))) j

private lemma stronglyMeasurable_twoSedFosgdMultiLayerStep_mem {Ω : Type*} [MeasurableSpace Ω]
    {K : ℕ} {d : Fin K → ℕ} (μ_t δ : ℝ)
    (θ_cur θ_prev g_cur : Ω → LayerEuclideanSpace d) (α : Ω → Fin K → ℝ)
    (hcur : StronglyMeasurable θ_cur) (hprv : StronglyMeasurable θ_prev)
    (hg : StronglyMeasurable g_cur) (hα : ∀ j : Fin K, StronglyMeasurable (fun ω ↦ α ω j)) :
    StronglyMeasurable
      (fun ω ↦ twoSedFosgdMultiLayerStep μ_t (α ω) δ (θ_cur ω) (θ_prev ω) (g_cur ω)) := by
  have hproj : ∀ j : Fin K, Continuous (fun x : LayerEuclideanSpace d ↦ x j) := fun j ↦
    PiLp.continuous_apply 2 (fun j : Fin K ↦ EuclideanSpace ℝ (Fin (d j))) j
  have hcomp : ∀ j : Fin K, Measurable (fun ω ↦
      twoSedFosgdLayerStep μ_t (α ω j) δ (θ_cur ω j) (θ_prev ω j) (g_cur ω j)) := fun j ↦ by
    have hcur_j : Measurable (fun ω ↦ θ_cur ω j) :=
      ((hproj j).comp_stronglyMeasurable hcur).measurable
    have hprv_j : Measurable (fun ω ↦ θ_prev ω j) :=
      ((hproj j).comp_stronglyMeasurable hprv).measurable
    have hgj : Measurable (fun ω ↦ g_cur ω j) :=
      ((hproj j).comp_stronglyMeasurable hg).measurable
    have hαj : Measurable (fun ω ↦ α ω j) := (hα j).measurable
    have hηj : Measurable (fun ω ↦ effectiveStepSize μ_t (α ω j) δ ‖θ_cur ω j - θ_prev ω j‖) := by
      have heq : (fun ω ↦ effectiveStepSize μ_t (α ω j) δ ‖θ_cur ω j - θ_prev ω j‖) =
          fun ω ↦ (μ_t / Real.Gamma (2 - α ω j)) *
            (‖θ_cur ω j - θ_prev ω j‖ + δ) ^ (1 - α ω j) :=
        funext fun ω ↦ effectiveStepSize_def _ _ _ _
      rw [heq]
      exact (measurable_const.div (Real.measurable_Gamma.comp (measurable_const.sub hαj))).mul
        (((hcur_j.sub hprv_j).norm.add_const δ).pow (measurable_const.sub hαj))
    have hstep : (fun ω ↦
          twoSedFosgdLayerStep μ_t (α ω j) δ (θ_cur ω j) (θ_prev ω j) (g_cur ω j)) =
        fun ω ↦ θ_cur ω j -
          effectiveStepSize μ_t (α ω j) δ ‖θ_cur ω j - θ_prev ω j‖ • g_cur ω j :=
      funext fun ω ↦ twoSedFosgdLayerStep_def _ _ _ _ _ _
    rw [hstep]
    exact hcur_j.sub (hηj.smul hgj)
  have heq : (fun ω ↦ twoSedFosgdMultiLayerStep μ_t (α ω) δ (θ_cur ω) (θ_prev ω) (g_cur ω)) =
      fun ω ↦ WithLp.toLp 2 fun j : Fin K ↦
        twoSedFosgdLayerStep μ_t (α ω j) δ (θ_cur ω j) (θ_prev ω j) (g_cur ω j) :=
    funext fun ω ↦ twoSedFosgdMultiLayerStep_def _ _ _ _ _ _
  rw [heq]
  exact ((PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr hcomp)).stronglyMeasurable

/-- `ℱ t`-strong measurability of any `twoSedFosgdTrajectory` driven by adapted gradients `g`
and adapted exponents `α`. -/
theorem stronglyMeasurable_twoSedFosgdTrajectory {Ω : Type*}
    {ℱ : ℕ → MeasurableSpace Ω} (hℱ_mono : Monotone ℱ)
    {K : ℕ} {d : Fin K → ℕ} (μ₀ : ℝ) (μ : ℕ → ℝ) (δ : ℝ)
    (θ₀ : LayerEuclideanSpace d) (g : ℕ → Ω → LayerEuclideanSpace d)
    (α : ℕ → Ω → Fin K → ℝ)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hα_meas : ∀ s j, StronglyMeasurable[ℱ s] (fun ω ↦ α s ω j)) :
    ∀ t : ℕ, StronglyMeasurable[ℱ t]
      (fun ω ↦ twoSedFosgdTrajectory μ₀ μ (fun s j ↦ α s ω j) δ θ₀ (fun s ↦ g s ω) t)
  | 0 => by
    simp only [twoSedFosgdTrajectory_zero]
    exact stronglyMeasurable_const
  | 1 => by
    have heq : (fun ω ↦ twoSedFosgdTrajectory μ₀ μ (fun s j ↦ α s ω j) δ θ₀ (fun s ↦ g s ω) 1) =
        fun ω ↦ WithLp.toLp 2 fun j : Fin K ↦ θ₀ j - μ₀ • g 0 ω j :=
      funext fun ω ↦ PiLp.ext fun j ↦ twoSedFosgdTrajectory_one_apply μ₀ μ _ δ θ₀ _ j
    rw [heq]
    have hcont : Continuous (fun v : LayerEuclideanSpace d ↦
        WithLp.toLp 2 fun j : Fin K ↦ θ₀ j - μ₀ • v j) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
        continuous_const.sub ((continuous_const (y := μ₀)).smul
          (PiLp.continuous_apply 2 (fun j : Fin K ↦ EuclideanSpace ℝ (Fin (d j))) j)))
    exact hcont.comp_stronglyMeasurable (hg_meas 0)
  | k + 2 => by
    have heq : (fun ω ↦ twoSedFosgdTrajectory μ₀ μ (fun s j ↦ α s ω j) δ θ₀
          (fun s ↦ g s ω) (k + 2)) =
        fun ω ↦ twoSedFosgdMultiLayerStep (μ (k + 1)) (α (k + 1) ω) δ
          (twoSedFosgdTrajectory μ₀ μ (fun s j ↦ α s ω j) δ θ₀ (fun s ↦ g s ω) (k + 1))
          (twoSedFosgdTrajectory μ₀ μ (fun s j ↦ α s ω j) δ θ₀ (fun s ↦ g s ω) k)
          (g (k + 1) ω) :=
      funext fun ω ↦ twoSedFosgdTrajectory_add_two_eq μ₀ μ _ δ θ₀ _ k
    rw [heq]
    exact @stronglyMeasurable_twoSedFosgdMultiLayerStep_mem Ω (ℱ (k + 2)) K d (μ (k + 1)) δ _ _ _ _
      ((stronglyMeasurable_twoSedFosgdTrajectory hℱ_mono μ₀ μ δ θ₀ g α hg_meas hα_meas
        (k + 1)).mono (hℱ_mono (by omega)))
      ((stronglyMeasurable_twoSedFosgdTrajectory hℱ_mono μ₀ μ δ θ₀ g α hg_meas hα_meas k).mono
        (hℱ_mono (by omega)))
      (hg_meas (k + 1))
      (fun j ↦ (hα_meas (k + 1) j).mono (hℱ_mono (by omega)))

/-- `ℱ t`-strong measurability of `twoSedFosgdAdaptiveTrajectory` for any adapted stochastic
gradient sequence `g`. -/
theorem stronglyMeasurable_twoSedFosgdAdaptiveTrajectory {Ω : Type*}
    {ℱ : ℕ → MeasurableSpace Ω} (hℱ_mono : Monotone ℱ)
    {K : ℕ} {d : Fin K → ℕ} (μ₀ ρ δ α₀ β γ ζ ε ξ G σ : ℝ)
    (θ₀ : LayerEuclideanSpace d) (g : ℕ → Ω → LayerEuclideanSpace d)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s)) (t : ℕ) :
    StronglyMeasurable[ℱ t]
      (fun ω ↦ twoSedFosgdAdaptiveTrajectory μ₀ ρ δ α₀ β γ ζ ε ξ G σ θ₀ (fun s ↦ g s ω) t) :=
  stronglyMeasurable_twoSedFosgdTrajectory hℱ_mono μ₀ (powerStepSchedule μ₀ ρ) δ θ₀ g
    (fun s ω j ↦ twoSedAdaptiveFracOrder α₀ β γ ζ ε ξ G σ (fun r ↦ g r ω) s j)
    hg_meas (stronglyMeasurable_twoSedAdaptiveFracOrder hℱ_mono α₀ β γ ζ ε ξ G σ g hg_meas) t

end AdaptiveTrajectory

/-! ### Section IV-C: End-to-End Main Convergence Theorem (Theorem 3) -/

section MainConvergenceTheorem

private lemma exists_uniform_RDelta_twoSedFosgdTrajectory {Ω : Type*} {K : ℕ} {d : Fin K → ℕ}
    {μ₀ ρ δ α_min α_max σ G : ℝ}
    (hμ₀ : 0 ≤ μ₀) (hρ : 0 ≤ ρ) (hδ : 0 < δ)
    (hα0 : 0 < α_min) (hα_le : α_min ≤ α_max) (hα1 : α_max ≤ 1)
    (θ₀ : LayerEuclideanSpace d) (g : ℕ → Ω → LayerEuclideanSpace d)
    (α : ℕ → Ω → Fin K → ℝ)
    (hα_mem : ∀ t ω j, α t ω j ∈ Set.Icc α_min α_max)
    (hg_bound : ∀ t ω j, ‖g t ω j‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2)) :
    ∃ R_Delta ≥ 0, ∀ ω, ∀ {t : ℕ}, 1 ≤ t → ∀ j : Fin K,
      ‖twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ) (fun s j ↦ α s ω j) δ θ₀
          (fun s ↦ g s ω) t j -
        twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ) (fun s j ↦ α s ω j) δ θ₀
          (fun s ↦ g s ω) (t - 1) j‖ ≤ R_Delta := by
  set K₀ : ℝ := (μ₀ / cGamma) * Real.sqrt (σ ^ 2 + G ^ 2)
  set M : ℝ := max 1 (δ + K₀)
  have hM1 : 1 ≤ M := le_max_left 1 (δ + K₀)
  have hM_ge : δ + K₀ ≤ M := le_max_right 1 (δ + K₀)
  set q : ℝ := (1 - α_min) / α_min
  have h1α_nn : 0 ≤ 1 - α_min := sub_nonneg.mpr (hα_le.trans hα1)
  set CDeltaStar : ℝ := M ^ q
  have hC1 : 1 ≤ CDeltaStar := Real.one_le_rpow hM1 (div_nonneg h1α_nn hα0.le)
  have hC_ge : cGamma ≤ CDeltaStar := by rw [cGamma_def]; linarith
  set R_Delta : ℝ := μ₀ * (CDeltaStar / cGamma) * Real.sqrt (σ ^ 2 + G ^ 2)
  have hR_nn : 0 ≤ R_Delta :=
    mul_nonneg (mul_nonneg hμ₀ (div_nonneg (cGamma_pos.le.trans hC_ge) cGamma_pos.le))
      (Real.sqrt_nonneg _)
  have hsum_le : δ + R_Delta ≤ M * CDeltaStar := by
    have hδC : δ ≤ δ * CDeltaStar := le_mul_of_one_le_right hδ.le hC1
    have hRK : R_Delta = K₀ * CDeltaStar := by dsimp [R_Delta, K₀]; ring
    calc δ + R_Delta ≤ (δ + K₀) * CDeltaStar := by linarith
      _ ≤ M * CDeltaStar := mul_le_mul_of_nonneg_right hM_ge (zero_le_one.trans hC1)
  have hMC1 : 1 ≤ M * CDeltaStar := one_le_mul_of_one_le_of_one_le hM1 hC1
  have hMC_pow : (M * CDeltaStar) ^ (1 - α_min) = CDeltaStar := by
    have hM_nn : 0 ≤ M := zero_le_one.trans hM1
    rw [Real.mul_rpow hM_nn (zero_le_one.trans hC1),
      show CDeltaStar ^ (1 - α_min) = M ^ (q * (1 - α_min)) from
        (Real.rpow_mul hM_nn q (1 - α_min)).symm,
      ← Real.rpow_add (zero_lt_one.trans_le hM1)]
    congr 1; dsimp [q]; have : α_min ≠ 0 := hα0.ne'; field_simp; ring
  have hpow_le : ∀ p : ℝ, 0 ≤ p → p ≤ 1 - α_min → (δ + R_Delta) ^ p ≤ CDeltaStar :=
    fun p hp0 hp1 ↦
      ((Real.rpow_le_rpow (by linarith) hsum_le hp0).trans
        (Real.rpow_le_rpow_of_exponent_le hMC1 hp1)).trans_eq hMC_pow
  have hC_closed : CDelta δ R_Delta α_min α_max ≤ CDeltaStar := by
    rw [CDelta_def]
    exact max_le (hpow_le (1 - α_min) h1α_nn le_rfl)
      (hpow_le (1 - α_max) (sub_nonneg.mpr hα1) (sub_le_sub_left hα_le 1))
  exact ⟨R_Delta, hR_nn, fun ω {t} ht j ↦
    norm_twoSedFosgdTrajectory_sub_le hμ₀ hρ hδ hα0.le hα1 hC_ge hC_closed
      (fun s j ↦ α s ω j) (fun s j ↦ hα_mem s ω j) θ₀ (fun s ↦ g s ω)
      (fun s j ↦ hg_bound s ω j) ht j⟩

private lemma norm_f_sub_le_of_bounded_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L G : ℝ} {f : E → ℝ} {gradF : E → E}
    (hSmooth : TauCeti.HasLipschitzGrad L f gradF) (hGrad : ∀ x, ‖gradF x‖ ≤ G)
    (x y : E) : ‖f x - f y‖ ≤ G * ‖x - y‖ := by
  have hG_nn : 0 ≤ G := (norm_nonneg (gradF x)).trans (hGrad x)
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hSmooth.hasFDerivAt z).hasFDerivWithinAt)
    (fun z _ ↦ ContinuousLinearMap.opNorm_le_bound _ hG_nn fun v ↦ by
      rw [innerSL_apply_apply]
      exact (abs_real_inner_le_norm (gradF z) v).trans
        (mul_le_mul_of_nonneg_right (hGrad z) (norm_nonneg v)))
    convex_univ (Set.mem_univ y) (Set.mem_univ x)

private lemma integrable_of_bounded_stronglyMeasurable {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E]
    {u : Ω → E} {C : ℝ} (hu : StronglyMeasurable u) (hb : ∀ ω, ‖u ω‖ ≤ C) :
    Integrable u P :=
  (integrable_const C).mono' hu.aestronglyMeasurable (Filter.Eventually.of_forall hb)

private lemma adapted_trajectory_weighted_sum_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) [IsProbabilityMeasure P]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_mono : Monotone ℱ) (hℱ_le : ∀ t, ℱ t ≤ m₀)
    {K : ℕ} {d : Fin K → ℕ} {L G σ f_min μ₀ ρ δ R_Delta α_min α_max : ℝ}
    {f : LayerEuclideanSpace d → ℝ} {gradF : LayerEuclideanSpace d → LayerEuclideanSpace d}
    (hSmooth : TauCeti.HasLipschitzGrad L f gradF) (hGrad : ∀ x, ‖gradF x‖ ≤ G)
    (hlow : ∀ x, f_min ≤ f x) (hμ₀ : 0 < μ₀) (hδ : 0 < δ)
    (hα0 : 0 ≤ α_min) (hα1 : α_max ≤ 1) (hR_nn : 0 ≤ R_Delta)
    (θ₀ : LayerEuclideanSpace d) (g : ℕ → Ω → LayerEuclideanSpace d)
    (α : ℕ → Ω → Fin K → ℝ)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hα_meas : ∀ s j, StronglyMeasurable[ℱ s] (fun ω ↦ α s ω j))
    (hα_mem : ∀ t ≥ 1, ∀ ω j, α t ω j ∈ Set.Icc α_min α_max)
    (hg_bound : ∀ t ω j, ‖g t ω j‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2))
    (hstep_bound : ∀ t ≥ 1, ∀ ω j,
      ‖twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ) (fun s j ↦ α s ω j) δ θ₀
          (fun s ↦ g s ω) t j -
        twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ) (fun s j ↦ α s ω j) δ θ₀
          (fun s ↦ g s ω) (t - 1) j‖ ≤ R_Delta)
    (hcond_g : ∀ t ≥ 1, ∀ j : Fin K,
      P[fun ω ↦ g t ω j | ℱ t] =ᵐ[P] fun ω ↦
        gradF (twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ) (fun s j ↦ α s ω j) δ θ₀
          (fun s ↦ g s ω) t) j)
    {T : ℕ} (hT : 1 ≤ T) :
    let θ : ℕ → Ω → LayerEuclideanSpace d := fun t ω ↦
      twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ) (fun s j ↦ α s ω j) δ θ₀
        (fun s ↦ g s ω) t
    (cDelta δ α_min α_max / CGamma) *
        ((∑ t ∈ Finset.Icc 1 T, powerStepSchedule μ₀ ρ t) *
          minExpectedGradNormSq (fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂P) T) ≤
      (∫ ω, f (θ 1 ω) ∂P) - f_min +
        ((L / 2) * (G ^ 2 + σ ^ 2) * (K : ℝ) *
          (CDelta δ R_Delta α_min α_max ^ 2 / cGamma ^ 2)) *
          ∑ t ∈ Finset.Icc 1 T, (powerStepSchedule μ₀ ρ t) ^ 2 := by
  intro θ
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun x ↦ (hSmooth.hasFDerivAt x).continuousAt
  have hgrad_cont : Continuous gradF := Metric.continuous_iff.mpr fun x ε hε ↦ by
    have hL1 : 0 < L + 1 := by linarith [hSmooth.nonneg]
    refine ⟨ε / (L + 1), div_pos hε hL1, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    calc ‖gradF y - gradF x‖ ≤ L * ‖y - x‖ := hSmooth.lipschitz y x
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hy.le hSmooth.nonneg
      _ < (L + 1) * (ε / (L + 1)) := by nlinarith [div_pos hε hL1]
      _ = ε := mul_div_cancel₀ ε hL1.ne'
  have hproj_cont : ∀ j : Fin K, Continuous (fun x : LayerEuclideanSpace d ↦ x j) := fun j ↦
    PiLp.continuous_apply 2 (fun j : Fin K ↦ EuclideanSpace ℝ (Fin (d j))) j
  have hθ_meas : ∀ t, StronglyMeasurable[ℱ t] (θ t) :=
    stronglyMeasurable_twoSedFosgdTrajectory hℱ_mono μ₀ (powerStepSchedule μ₀ ρ) δ θ₀ g α
      hg_meas hα_meas
  have hG_nn : 0 ≤ G := (norm_nonneg (gradF θ₀)).trans (hGrad θ₀)
  have hstep_full : ∀ t ≥ 1, ∀ ω, ‖θ t ω - θ (t - 1) ω‖ ≤ Real.sqrt K * R_Delta := by
    intro t ht ω
    have hsq : ‖θ t ω - θ (t - 1) ω‖ ^ 2 ≤ (Real.sqrt K * R_Delta) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
      calc ∑ j : Fin K, ‖θ t ω j - θ (t - 1) ω j‖ ^ 2
          ≤ ∑ _j : Fin K, R_Delta ^ 2 := Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hstep_bound t ht ω j) 2
        _ = (K : ℝ) * R_Delta ^ 2 := by simp
    nlinarith [norm_nonneg (θ t ω - θ (t - 1) ω), mul_nonneg (Real.sqrt_nonneg K) hR_nn]
  have hθ_dist : ∀ t ω, ‖θ t ω - θ₀‖ ≤ (t : ℝ) * (Real.sqrt K * R_Delta) := by
    intro t ω
    induction t with
    | zero => simp [θ]
    | succ k ih =>
      have htri : ‖θ (k + 1) ω - θ₀‖ ≤ ‖θ (k + 1) ω - θ k ω‖ + ‖θ k ω - θ₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (θ (k + 1) ω - θ k ω) (θ k ω - θ₀)
      have hstep := hstep_full (k + 1) (by omega) ω
      simp only [Nat.add_sub_cancel] at hstep
      push_cast; linarith
  have hint_f : ∀ t, Integrable (fun ω ↦ f (θ t ω)) P := fun t ↦
    integrable_of_bounded_stronglyMeasurable
      ((hf_cont.comp_stronglyMeasurable (hθ_meas t)).mono (hℱ_le t))
      (C := ‖f θ₀‖ + G * ((t : ℝ) * (Real.sqrt K * R_Delta))) fun ω ↦ by
        have hlip := norm_f_sub_le_of_bounded_grad hSmooth hGrad (θ t ω) θ₀
        have htri : ‖f (θ t ω)‖ ≤ ‖f θ₀‖ + ‖f (θ t ω) - f θ₀‖ := by
          have := norm_add_le (f θ₀) (f (θ t ω) - f θ₀)
          simpa [add_sub_cancel] using this
        linarith [mul_le_mul_of_nonneg_left (hθ_dist t ω) hG_nn]
  let valF : ℕ → ℝ := fun t ↦ ∫ ω, f (θ t ω) ∂P
  let gradNormSq : ℕ → ℝ := fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂P
  have hlow_valF : ∀ t ≥ 1, f_min ≤ valF t := fun t _ ↦ by
    have hconst : (∫ _ω, f_min ∂P) = f_min := by simp [Measure.real, measure_univ]
    rw [← hconst]
    exact integral_mono (integrable_const f_min) (hint_f t) fun ω ↦ hlow (θ t ω)
  have hstep : ∀ t ≥ 1, valF (t + 1) ≤ valF t -
      (cDelta δ α_min α_max / CGamma) * powerStepSchedule μ₀ ρ t * gradNormSq t +
      ((L / 2) * (G ^ 2 + σ ^ 2) * (K : ℝ) *
        (CDelta δ R_Delta α_min α_max ^ 2 / cGamma ^ 2)) *
        (powerStepSchedule μ₀ ρ t) ^ 2 := fun t ht ↦ by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨k, rfl⟩
    have hμ_nn : 0 ≤ powerStepSchedule μ₀ ρ (k + 1) := powerStepSchedule_nonneg hμ₀.le ρ (k + 1)
    have hθ_next : (fun ω ↦ f (θ (k + 2) ω)) = fun ω ↦
        f (twoSedFosgdMultiLayerStep (powerStepSchedule μ₀ ρ (k + 1)) (α (k + 1) ω) δ
          (θ (k + 1) ω) (θ k ω) (g (k + 1) ω)) :=
      funext fun ω ↦ by
        dsimp only [θ]; rw [twoSedFosgdTrajectory_add_two_eq]
    have hθ_prev_meas : StronglyMeasurable[ℱ (k + 1)] (θ k) :=
      (hθ_meas k).mono (hℱ_mono (by omega))
    have hg_int : ∀ j : Fin K, Integrable (fun ω ↦ g (k + 1) ω j) P := fun j ↦
      integrable_of_bounded_stronglyMeasurable
        (((hproj_cont j).comp_stronglyMeasurable (hg_meas (k + 1))).mono (hℱ_le (k + 2)))
        (fun ω ↦ hg_bound (k + 1) ω j)
    have hvg_int : ∀ j : Fin K, ∀ i : Fin (d j),
        Integrable (fun ω ↦ gradF (θ (k + 1) ω) j i * g (k + 1) ω j i) P := fun j i ↦ by
      have hcoord_cont : Continuous (fun x : LayerEuclideanSpace d ↦ x j i) :=
        (EuclideanSpace.proj i).continuous.comp (hproj_cont j)
      have hm1 : StronglyMeasurable (fun ω ↦ gradF (θ (k + 1) ω) j i) :=
        ((hcoord_cont.comp hgrad_cont).comp_stronglyMeasurable (hθ_meas (k + 1))).mono
          (hℱ_le (k + 1))
      have hm2 : StronglyMeasurable (fun ω ↦ g (k + 1) ω j i) :=
        (hcoord_cont.comp_stronglyMeasurable (hg_meas (k + 1))).mono (hℱ_le (k + 2))
      refine integrable_of_bounded_stronglyMeasurable (hm1.mul hm2)
        (C := G * Real.sqrt (σ ^ 2 + G ^ 2)) fun ω ↦ ?_
      rw [norm_mul]
      have h1 : ‖gradF (θ (k + 1) ω) j i‖ ≤ G :=
        ((PiLp.norm_apply_le (gradF (θ (k + 1) ω) j) i).trans
          (PiLp.norm_apply_le (gradF (θ (k + 1) ω)) j)).trans (hGrad _)
      have h2 : ‖g (k + 1) ω j i‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2) :=
        (PiLp.norm_apply_le (g (k + 1) ω j) i).trans (hg_bound (k + 1) ω j)
      exact mul_le_mul h1 h2 (norm_nonneg _) hG_nn
    have hint_inner : ∀ j : Fin K, Integrable (fun ω ↦
        effectiveStepSize (powerStepSchedule μ₀ ρ (k + 1)) (α (k + 1) ω j) δ
          ‖θ (k + 1) ω j - θ k ω j‖ * ⟪gradF (θ (k + 1) ω) j, g (k + 1) ω j⟫) P := fun j ↦ by
      have hη_meas : StronglyMeasurable (fun ω ↦
          effectiveStepSize (powerStepSchedule μ₀ ρ (k + 1)) (α (k + 1) ω j) δ
            ‖θ (k + 1) ω j - θ k ω j‖) := by
        have heq : (fun ω ↦ effectiveStepSize (powerStepSchedule μ₀ ρ (k + 1)) (α (k + 1) ω j) δ
            ‖θ (k + 1) ω j - θ k ω j‖) =
            fun ω ↦ (powerStepSchedule μ₀ ρ (k + 1) / Real.Gamma (2 - α (k + 1) ω j)) *
              (‖θ (k + 1) ω j - θ k ω j‖ + δ) ^ (1 - α (k + 1) ω j) :=
          funext fun ω ↦ effectiveStepSize_def _ _ _ _
        rw [heq]
        have hcur_m := (((hproj_cont j).comp_stronglyMeasurable (hθ_meas (k + 1))).mono
          (hℱ_le (k + 1))).measurable
        have hprv_m := (((hproj_cont j).comp_stronglyMeasurable hθ_prev_meas).mono
          (hℱ_le (k + 1))).measurable
        have hα_m := ((hα_meas (k + 1) j).mono (hℱ_le (k + 1))).measurable
        exact ((measurable_const.div (Real.measurable_Gamma.comp (measurable_const.sub hα_m))).mul
          (((hcur_m.sub hprv_m).norm.add_const δ).pow
            (measurable_const.sub hα_m))).stronglyMeasurable
      have hinner_meas : StronglyMeasurable (fun ω ↦ ⟪gradF (θ (k + 1) ω) j, g (k + 1) ω j⟫) :=
        (((hproj_cont j).comp hgrad_cont).comp_stronglyMeasurable (hθ_meas (k + 1))).mono
          (hℱ_le (k + 1)) |>.inner
          (((hproj_cont j).comp_stronglyMeasurable (hg_meas (k + 1))).mono (hℱ_le (k + 2)))
      set C_high : ℝ := powerStepSchedule μ₀ ρ (k + 1) * (CDelta δ R_Delta α_min α_max / cGamma)
      refine integrable_of_bounded_stronglyMeasurable (hη_meas.mul hinner_meas)
        (C := C_high * (G * Real.sqrt (σ ^ 2 + G ^ 2))) fun ω ↦ ?_
      have hstep_k : ‖θ (k + 1) ω j - θ k ω j‖ ≤ R_Delta := by
        simpa only [Nat.add_sub_cancel] using hstep_bound (k + 1) ht ω j
      have hmem := effectiveStepSize_mem_Icc hμ_nn hδ (norm_nonneg _) hstep_k hα0
        (hα_mem (k + 1) ht ω j).1 (hα_mem (k + 1) ht ω j).2 hα1
      have hη_nn : 0 ≤ effectiveStepSize (powerStepSchedule μ₀ ρ (k + 1)) (α (k + 1) ω j) δ
          ‖θ (k + 1) ω j - θ k ω j‖ :=
        (mul_nonneg hμ_nn (div_nonneg (cDelta_pos hδ α_min α_max).le CGamma_pos.le)).trans hmem.1
      rw [norm_mul, Real.norm_of_nonneg hη_nn]
      have hinner_le : ‖⟪gradF (θ (k + 1) ω) j, g (k + 1) ω j⟫‖ ≤
          G * Real.sqrt (σ ^ 2 + G ^ 2) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul
          ((PiLp.norm_apply_le (gradF (θ (k + 1) ω)) j).trans (hGrad _))
          (hg_bound (k + 1) ω j) (norm_nonneg _) hG_nn)
      exact mul_le_mul hmem.2 hinner_le (norm_nonneg _) (hη_nn.trans hmem.2)
    have hint_grad_layer : ∀ j : Fin K, Integrable (fun ω ↦ ‖gradF (θ (k + 1) ω) j‖ ^ 2) P :=
      fun j ↦ integrable_of_bounded_stronglyMeasurable
        (((((hproj_cont j).comp hgrad_cont).comp_stronglyMeasurable (hθ_meas (k + 1))).mono
          (hℱ_le (k + 1))).norm.pow 2)
        (C := G ^ 2) fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact norm_grad_layer_sq_le hGrad (θ (k + 1) ω) j
    have hint_sq : ∀ j : Fin K, Integrable (fun ω ↦ ‖g (k + 1) ω j‖ ^ 2) P := fun j ↦
      integrable_of_bounded_stronglyMeasurable
        (((((hproj_cont j).comp_stronglyMeasurable (hg_meas (k + 1))).mono
          (hℱ_le (k + 2)))).norm.pow 2)
        (C := G ^ 2 + σ ^ 2) fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hsq := pow_le_pow_left₀ (norm_nonneg _) (hg_bound (k + 1) ω j) 2
          rw [Real.sq_sqrt (by positivity)] at hsq; linarith
    have hsec : ∀ j : Fin K, (∫ ω, ‖g (k + 1) ω j‖ ^ 2 ∂P) ≤ G ^ 2 + σ ^ 2 := fun j ↦ by
      have hconst : (∫ _ω, (G ^ 2 + σ ^ 2) ∂P) = G ^ 2 + σ ^ 2 := by
        simp [Measure.real, measure_univ]
      rw [← hconst]
      refine integral_mono (hint_sq j) (integrable_const _) fun ω ↦ ?_
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hg_bound (k + 1) ω j) 2
      rw [Real.sq_sqrt (by positivity)] at hsq; linarith
    dsimp only [valF, gradNormSq]
    rw [hθ_next]
    exact descent_onestep_twoSedFosgdMultiLayerStep_of_condExp (hℱ_le (k + 1)) P hSmooth hμ_nn hδ
      hα0 hα1 (θ (k + 1)) (θ k) (g (k + 1)) (α (k + 1)) (hθ_meas (k + 1)) hθ_prev_meas
      (hα_meas (k + 1)) (hα_mem (k + 1) ht)
      (fun ω j ↦ by simpa only [Nat.add_sub_cancel] using hstep_bound (k + 1) ht ω j)
      (hint_f (k + 1)) (hθ_next ▸ hint_f (k + 2)) hg_int hvg_int hint_inner hint_grad_layer
      hint_sq (hcond_g (k + 1) ht) hsec
  have htele := weighted_sum_gradNormSq_le_of_telescoping hlow_valF hstep hT
  have hmin_sum : (∑ t ∈ Finset.Icc 1 T, powerStepSchedule μ₀ ρ t) *
      minExpectedGradNormSq gradNormSq T ≤
        ∑ t ∈ Finset.Icc 1 T, powerStepSchedule μ₀ ρ t * gradNormSq t := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun t ht ↦
      mul_le_mul_of_nonneg_left (minExpectedGradNormSq_le gradNormSq (Finset.mem_Icc.mp ht))
        (powerStepSchedule_nonneg hμ₀.le ρ t)
  have hA_nn : 0 ≤ cDelta δ α_min α_max / CGamma :=
    div_nonneg (cDelta_pos hδ α_min α_max).le CGamma_pos.le
  exact (mul_le_mul_of_nonneg_left hmin_sum hA_nn).trans htele

/-- **Theorem 3 (General Adapted-Exponent Integral-Ratio Bound, Eq. (39))**
(Section IV-C, lines 893–899): for any adapted exponent sequence
$\alpha_t^j(\omega) \in [\alpha_{\min}, \alpha_{\max}] \subseteq (0, 1]$, derives the uniform
Proposition 5.1 step bound $R_\Delta \ge 0$ and the explicit integral-ratio bound for all
$T \ge 2$. -/
theorem main_conv_nonconvex_integral_ratio_le_of_adapted {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) [IsProbabilityMeasure P]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_mono : Monotone ℱ) (hℱ_le : ∀ t, ℱ t ≤ m₀)
    {K : ℕ} {d : Fin K → ℕ} {L G σ f_min μ₀ ρ δ α_min α_max : ℝ}
    {f : LayerEuclideanSpace d → ℝ} {gradF : LayerEuclideanSpace d → LayerEuclideanSpace d}
    (hSmooth : TauCeti.HasLipschitzGrad L f gradF) (hGrad : ∀ x, ‖gradF x‖ ≤ G)
    (hlow : ∀ x, f_min ≤ f x) (hμ₀ : 0 < μ₀) (hρ_half : 1 / 2 < ρ) (hρ1 : ρ < 1)
    (hδ : 0 < δ) (hα0 : 0 < α_min) (hα_le : α_min ≤ α_max) (hα1 : α_max ≤ 1)
    (θ₀ : LayerEuclideanSpace d) (g : ℕ → Ω → LayerEuclideanSpace d)
    (α : ℕ → Ω → Fin K → ℝ)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hα_meas : ∀ s j, StronglyMeasurable[ℱ s] (fun ω ↦ α s ω j))
    (hα_mem : ∀ t ω j, α t ω j ∈ Set.Icc α_min α_max)
    (hg_bound : ∀ t ω j, ‖g t ω j‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2))
    (hcond_g : ∀ t ≥ 1, ∀ j : Fin K,
      P[fun ω ↦ g t ω j | ℱ t] =ᵐ[P] fun ω ↦
        gradF (twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ) (fun s j ↦ α s ω j) δ θ₀
          (fun s ↦ g s ω) t) j) :
    let θ : ℕ → Ω → LayerEuclideanSpace d := fun t ω ↦
      twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ) (fun s j ↦ α s ω j) δ θ₀
        (fun s ↦ g s ω) t
    ∃ R_Delta ≥ 0, (∀ t ≥ 1, ∀ ω j, ‖θ t ω j - θ (t - 1) ω j‖ ≤ R_Delta) ∧
      ∀ {T : ℕ}, 2 ≤ T →
        minExpectedGradNormSq (fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂P) T ≤
          ((∫ ω, f (θ 1 ω) ∂P) - f_min +
            ((L / 2) * (G ^ 2 + σ ^ 2)) * (K : ℝ) * μ₀ ^ 2 *
              (CDelta δ R_Delta α_min α_max ^ 2 / cGamma ^ 2) *
              (1 + ((T : ℝ) ^ (1 - 2 * ρ) - 1) / (1 - 2 * ρ))) /
            (μ₀ * (cDelta δ α_min α_max / CGamma) * (((T : ℝ) ^ (1 - ρ) - 1) / (1 - ρ))) := by
  intro θ
  obtain ⟨R_Delta, hR_nn, hstep⟩ := exists_uniform_RDelta_twoSedFosgdTrajectory hμ₀.le
    (by linarith : 0 ≤ ρ) hδ hα0 hα_le hα1 θ₀ g α hα_mem hg_bound
  refine ⟨R_Delta, hR_nn, fun t ht ω j ↦ hstep ω ht j, fun {T} hT ↦ ?_⟩
  have hT1 : 1 ≤ T := by omega
  set A : ℝ := cDelta δ α_min α_max / CGamma
  set B : ℝ := (L / 2) * (G ^ 2 + σ ^ 2) * (K : ℝ) *
    (CDelta δ R_Delta α_min α_max ^ 2 / cGamma ^ 2)
  have hA_pos : 0 < A := div_pos (cDelta_pos hδ α_min α_max) CGamma_pos
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hSmooth.nonneg zero_le_two)
    (by positivity)) (Nat.cast_nonneg K)) (div_nonneg (sq_nonneg _) (sq_nonneg cGamma))
  have htele := adapted_trajectory_weighted_sum_le P ℱ hℱ_mono hℱ_le hSmooth hGrad hlow hμ₀
    hδ hα0.le hα1 hR_nn θ₀ g α hg_meas hα_meas (fun t _ ω j ↦ hα_mem t ω j)
    hg_bound (fun t ht ω j ↦ hstep ω ht j) hcond_g hT1
  have hμ_low : μ₀ * (((T : ℝ) ^ (1 - ρ) - 1) / (1 - ρ)) ≤
      ∑ t ∈ Finset.Icc 1 T, powerStepSchedule μ₀ ρ t :=
    let hpair := sum_powerStepSchedule_ge_integral_bound hμ₀.le (by linarith : 0 ≤ ρ) hρ1 hT1
    hpair.1.trans hpair.2
  have hμ_sq_high := sum_sq_powerStepSchedule_le_integral_bound μ₀ hρ_half hT1
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hdiv_pos : 0 < ((T : ℝ) ^ (1 - ρ) - 1) / (1 - ρ) :=
    div_pos (sub_pos.mpr (Real.one_lt_rpow (by exact_mod_cast hT) h1ρ_pos)) h1ρ_pos
  have hden_pos : 0 < μ₀ * A * (((T : ℝ) ^ (1 - ρ) - 1) / (1 - ρ)) := by positivity
  rw [le_div_iff₀ hden_pos]
  have hmin_nn : 0 ≤ minExpectedGradNormSq (fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂P) T :=
    minExpectedGradNormSq_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hT1
  calc minExpectedGradNormSq (fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂P) T *
        (μ₀ * A * (((T : ℝ) ^ (1 - ρ) - 1) / (1 - ρ)))
      = A * ((μ₀ * (((T : ℝ) ^ (1 - ρ) - 1) / (1 - ρ))) *
          minExpectedGradNormSq (fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂P) T) := by ring
    _ ≤ A * ((∑ t ∈ Finset.Icc 1 T, powerStepSchedule μ₀ ρ t) *
          minExpectedGradNormSq (fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂P) T) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμ_low hmin_nn) hA_pos.le
    _ ≤ (∫ ω, f (θ 1 ω) ∂P) - f_min + B * ∑ t ∈ Finset.Icc 1 T, (powerStepSchedule μ₀ ρ t) ^ 2 :=
        htele
    _ ≤ (∫ ω, f (θ 1 ω) ∂P) - f_min +
          B * (μ₀ ^ 2 * (1 + ((T : ℝ) ^ (1 - 2 * ρ) - 1) / (1 - 2 * ρ))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hμ_sq_high hB_nn)
    _ = (∫ ω, f (θ 1 ω) ∂P) - f_min +
          ((L / 2) * (G ^ 2 + σ ^ 2)) * (K : ℝ) * μ₀ ^ 2 *
            (CDelta δ R_Delta α_min α_max ^ 2 / cGamma ^ 2) *
            (1 + ((T : ℝ) ^ (1 - 2 * ρ) - 1) / (1 - 2 * ρ)) := by dsimp [B]; ring

/-- **Theorem 3 (General Adapted-Exponent Non-Asymptotic Rate)**
(Section IV-C, lines 813–912): for any adapted exponent sequence
$\alpha_t^j(\omega) \in [\alpha_{\min}, \alpha_{\max}] \subseteq (0, 1]$ and all $T \ge 1$,
establishes the explicit $O(1 / T^{1 - \rho})$ bound. -/
theorem main_conv_nonconvex_rate_le_of_adapted {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) [IsProbabilityMeasure P]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_mono : Monotone ℱ) (hℱ_le : ∀ t, ℱ t ≤ m₀)
    {K : ℕ} {d : Fin K → ℕ} {L G σ f_min μ₀ ρ δ α_min α_max : ℝ}
    {f : LayerEuclideanSpace d → ℝ} {gradF : LayerEuclideanSpace d → LayerEuclideanSpace d}
    (hSmooth : TauCeti.HasLipschitzGrad L f gradF) (hGrad : ∀ x, ‖gradF x‖ ≤ G)
    (hlow : ∀ x, f_min ≤ f x) (hμ₀ : 0 < μ₀) (hρ_half : 1 / 2 < ρ)
    (hδ : 0 < δ) (hα0 : 0 < α_min) (hα_le : α_min ≤ α_max) (hα1 : α_max ≤ 1)
    (θ₀ : LayerEuclideanSpace d) (g : ℕ → Ω → LayerEuclideanSpace d)
    (α : ℕ → Ω → Fin K → ℝ)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hα_meas : ∀ s j, StronglyMeasurable[ℱ s] (fun ω ↦ α s ω j))
    (hα_mem : ∀ t ω j, α t ω j ∈ Set.Icc α_min α_max)
    (hg_bound : ∀ t ω j, ‖g t ω j‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2))
    (hcond_g : ∀ t ≥ 1, ∀ j : Fin K,
      P[fun ω ↦ g t ω j | ℱ t] =ᵐ[P] fun ω ↦
        gradF (twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ) (fun s j ↦ α s ω j) δ θ₀
          (fun s ↦ g s ω) t) j) :
    let θ : ℕ → Ω → LayerEuclideanSpace d := fun t ω ↦
      twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ) (fun s j ↦ α s ω j) δ θ₀
        (fun s ↦ g s ω) t
    ∃ R_Delta ≥ 0, ∀ {T : ℕ}, 1 ≤ T →
      minExpectedGradNormSq (fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂P) T ≤
        (((∫ ω, f (θ 1 ω) ∂P) - f_min +
          ((L / 2) * (G ^ 2 + σ ^ 2)) * (K : ℝ) * μ₀ ^ 2 *
            (CDelta δ R_Delta α_min α_max ^ 2 / cGamma ^ 2) * (1 + 1 / (2 * ρ - 1))) /
          (μ₀ * (cDelta δ α_min α_max / CGamma))) * (1 / (T : ℝ) ^ (1 - ρ)) := by
  intro θ
  obtain ⟨R_Delta, hR_nn, hstep⟩ := exists_uniform_RDelta_twoSedFosgdTrajectory hμ₀.le
    (by linarith : 0 ≤ ρ) hδ hα0 hα_le hα1 θ₀ g α hα_mem hg_bound
  refine ⟨R_Delta, hR_nn, fun {T} hT ↦ ?_⟩
  set A : ℝ := cDelta δ α_min α_max / CGamma
  set B : ℝ := (L / 2) * (G ^ 2 + σ ^ 2) * (K : ℝ) *
    (CDelta δ R_Delta α_min α_max ^ 2 / cGamma ^ 2)
  have hA_pos : 0 < A := div_pos (cDelta_pos hδ α_min α_max) CGamma_pos
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hSmooth.nonneg zero_le_two)
    (by positivity)) (Nat.cast_nonneg K)) (div_nonneg (sq_nonneg _) (sq_nonneg cGamma))
  have htele := adapted_trajectory_weighted_sum_le P ℱ hℱ_mono hℱ_le hSmooth hGrad hlow hμ₀
    hδ hα0.le hα1 hR_nn θ₀ g α hg_meas hα_meas (fun t _ ω j ↦ hα_mem t ω j)
    hg_bound (fun t ht ω j ↦ hstep ω ht j) hcond_g hT
  have hμ_low := sum_powerStepSchedule_ge_rpow hμ₀.le (by linarith : 0 ≤ ρ) hT
  have hμ_sq_high := sum_sq_powerStepSchedule_le μ₀ hρ_half hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hrpow_pos : 0 < (T : ℝ) ^ (1 - ρ) := Real.rpow_pos_of_pos hT_pos (1 - ρ)
  have hden_pos : 0 < (μ₀ * A) * (T : ℝ) ^ (1 - ρ) := by positivity
  rw [mul_one_div, div_div, le_div_iff₀ hden_pos]
  have hmin_nn : 0 ≤ minExpectedGradNormSq (fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂P) T :=
    minExpectedGradNormSq_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hT
  calc minExpectedGradNormSq (fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂P) T *
        ((μ₀ * A) * (T : ℝ) ^ (1 - ρ))
      = A * ((μ₀ * (T : ℝ) ^ (1 - ρ)) *
          minExpectedGradNormSq (fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂P) T) := by ring
    _ ≤ A * ((∑ t ∈ Finset.Icc 1 T, powerStepSchedule μ₀ ρ t) *
          minExpectedGradNormSq (fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂P) T) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμ_low hmin_nn) hA_pos.le
    _ ≤ (∫ ω, f (θ 1 ω) ∂P) - f_min + B * ∑ t ∈ Finset.Icc 1 T, (powerStepSchedule μ₀ ρ t) ^ 2 :=
        htele
    _ ≤ (∫ ω, f (θ 1 ω) ∂P) - f_min + B * (μ₀ ^ 2 * (1 + 1 / (2 * ρ - 1))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hμ_sq_high hB_nn)
    _ = (∫ ω, f (θ 1 ω) ∂P) - f_min +
          ((L / 2) * (G ^ 2 + σ ^ 2)) * (K : ℝ) * μ₀ ^ 2 *
            (CDelta δ R_Delta α_min α_max ^ 2 / cGamma ^ 2) * (1 + 1 / (2 * ρ - 1)) := by
        dsimp [B]; ring

/-- **Theorem 3 (General Adapted-Exponent Big-O Convergence Rate)**
(Section IV-C, line 817): for any adapted exponent sequence
$\alpha_t^j(\omega) \in [\alpha_{\min}, \alpha_{\max}] \subseteq (0, 1]$,
$$\min_{1 \le s \le T} \mathbb{E}\bigl[\|\nabla f(\theta^s)\|^2\bigr] =
\mathcal{O}\bigl(1 / T^{1 - \rho}\bigr).$$ -/
theorem main_conv_nonconvex_isBigO_of_adapted {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) [IsProbabilityMeasure P]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_mono : Monotone ℱ) (hℱ_le : ∀ t, ℱ t ≤ m₀)
    {K : ℕ} {d : Fin K → ℕ} {L G σ f_min μ₀ ρ δ α_min α_max : ℝ}
    {f : LayerEuclideanSpace d → ℝ} {gradF : LayerEuclideanSpace d → LayerEuclideanSpace d}
    (hSmooth : TauCeti.HasLipschitzGrad L f gradF) (hGrad : ∀ x, ‖gradF x‖ ≤ G)
    (hlow : ∀ x, f_min ≤ f x) (hμ₀ : 0 < μ₀) (hρ_half : 1 / 2 < ρ)
    (hδ : 0 < δ) (hα0 : 0 < α_min) (hα_le : α_min ≤ α_max) (hα1 : α_max ≤ 1)
    (θ₀ : LayerEuclideanSpace d) (g : ℕ → Ω → LayerEuclideanSpace d)
    (α : ℕ → Ω → Fin K → ℝ)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hα_meas : ∀ s j, StronglyMeasurable[ℱ s] (fun ω ↦ α s ω j))
    (hα_mem : ∀ t ω j, α t ω j ∈ Set.Icc α_min α_max)
    (hg_bound : ∀ t ω j, ‖g t ω j‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2))
    (hcond_g : ∀ t ≥ 1, ∀ j : Fin K,
      P[fun ω ↦ g t ω j | ℱ t] =ᵐ[P] fun ω ↦
        gradF (twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ) (fun s j ↦ α s ω j) δ θ₀
          (fun s ↦ g s ω) t) j) :
    let θ : ℕ → Ω → LayerEuclideanSpace d := fun t ω ↦
      twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ) (fun s j ↦ α s ω j) δ θ₀
        (fun s ↦ g s ω) t
    (fun T : ℕ ↦ minExpectedGradNormSq (fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂P) T) =O[atTop]
      (fun T : ℕ ↦ (1 : ℝ) / (T : ℝ) ^ (1 - ρ)) := by
  intro θ
  obtain ⟨R_Delta, _, hrate⟩ := main_conv_nonconvex_rate_le_of_adapted P ℱ hℱ_mono hℱ_le hSmooth
    hGrad hlow hμ₀ hρ_half hδ hα0 hα_le hα1 θ₀ g α hg_meas hα_meas hα_mem hg_bound hcond_g
  set C : ℝ :=
    ((∫ ω, f (θ 1 ω) ∂P) - f_min +
      ((L / 2) * (G ^ 2 + σ ^ 2)) * (K : ℝ) * μ₀ ^ 2 *
        (CDelta δ R_Delta α_min α_max ^ 2 / cGamma ^ 2) * (1 + 1 / (2 * ρ - 1))) /
      (μ₀ * (cDelta δ α_min α_max / CGamma))
  refine IsBigO.of_bound |C| ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hmin_nn : 0 ≤ minExpectedGradNormSq (fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂P) T :=
    minExpectedGradNormSq_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hrpow_pos : 0 < (1 : ℝ) / (T : ℝ) ^ (1 - ρ) :=
    div_pos zero_lt_one (Real.rpow_pos_of_pos hT_pos (1 - ρ))
  rw [Real.norm_of_nonneg hmin_nn, Real.norm_of_nonneg hrpow_pos.le]
  exact (hrate hT).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hrpow_pos.le)

private lemma twoSedAdaptiveFracOrder_mem_Icc_omega {Ω : Type*} {K : ℕ} {d : Fin K → ℕ}
    (hd_pos : 0 < ∑ k : Fin K, d k) {α₀ β γ ζ ε ξ G σ : ℝ} (hβ : 0 ≤ β)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hξ : 0 < ξ) (hGσ : 0 < G ^ 2 + σ ^ 2) (g : ℕ → Ω → LayerEuclideanSpace d)
    (hg_bound : ∀ t ω j, ‖g t ω j‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2)) :
    ∀ t ω j, twoSedAdaptiveFracOrder α₀ β γ ζ ε ξ G σ (fun r ↦ g r ω) t j ∈
      Set.Icc (α₀ - β) α₀ :=
  fun t ω j ↦ twoSedAdaptiveFracOrder_mem_Icc hd_pos hβ hγ0 hγ1 hζ0 hζ1 hε0 hε1 hξ hGσ
    (fun r ↦ g r ω) (fun s k ↦ hg_bound s ω k) t j

/-- **Theorem 3 (End-to-End Integral-Ratio Bound on `twoSedFosgdAdaptiveTrajectory`, Eq. (39))**
(Section IV-C, lines 893–899): wires Lemma 1 (`twoSedAdaptiveFracOrder`),
Proposition 5.1, and Lemma 2 directly into Algorithm 1 (`twoSedFosgdAdaptiveTrajectory`) under
genuine conditional unbiasedness (`MeasureTheory.condExp`), deriving $R_\Delta \ge 0$ internally
with zero free $(c_1, c_2, R_\Delta)$ or step-bound hypotheses. -/
theorem main_conv_nonconvex_integral_ratio_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) [IsProbabilityMeasure P]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_mono : Monotone ℱ) (hℱ_le : ∀ t, ℱ t ≤ m₀)
    {K : ℕ} {d : Fin K → ℕ} (hd_pos : 0 < ∑ k : Fin K, d k)
    {L G σ f_min μ₀ ρ δ α₀ β γ ζ ε ξ : ℝ}
    {f : LayerEuclideanSpace d → ℝ} {gradF : LayerEuclideanSpace d → LayerEuclideanSpace d}
    (hSmooth : TauCeti.HasLipschitzGrad L f gradF) (hGrad : ∀ x, ‖gradF x‖ ≤ G)
    (hlow : ∀ x, f_min ≤ f x) (hGσ : 0 < G ^ 2 + σ ^ 2)
    (hμ₀ : 0 < μ₀) (hρ_half : 1 / 2 < ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (hβ : 0 ≤ β) (hαβ : 0 < α₀ - β) (hα1 : α₀ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hξ : 0 < ξ)
    (θ₀ : LayerEuclideanSpace d) (g : ℕ → Ω → LayerEuclideanSpace d)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bound : ∀ t ω j, ‖g t ω j‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2))
    (hcond_g : ∀ t ≥ 1, ∀ j : Fin K,
      P[fun ω ↦ g t ω j | ℱ t] =ᵐ[P] fun ω ↦
        gradF (twoSedFosgdAdaptiveTrajectory μ₀ ρ δ α₀ β γ ζ ε ξ G σ θ₀ (fun s ↦ g s ω) t) j) :
    let θ : ℕ → Ω → LayerEuclideanSpace d := fun t ω ↦
      twoSedFosgdAdaptiveTrajectory μ₀ ρ δ α₀ β γ ζ ε ξ G σ θ₀ (fun s ↦ g s ω) t
    ∃ R_Delta ≥ 0, (∀ t ≥ 1, ∀ ω j, ‖θ t ω j - θ (t - 1) ω j‖ ≤ R_Delta) ∧
      ∀ {T : ℕ}, 2 ≤ T →
        minExpectedGradNormSq (fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂P) T ≤
          ((∫ ω, f (θ 1 ω) ∂P) - f_min +
            ((L / 2) * (G ^ 2 + σ ^ 2)) * (K : ℝ) * μ₀ ^ 2 *
              (CDelta δ R_Delta (α₀ - β) α₀ ^ 2 / cGamma ^ 2) *
              (1 + ((T : ℝ) ^ (1 - 2 * ρ) - 1) / (1 - 2 * ρ))) /
            (μ₀ * (cDelta δ (α₀ - β) α₀ / CGamma) * (((T : ℝ) ^ (1 - ρ) - 1) / (1 - ρ))) :=
  main_conv_nonconvex_integral_ratio_le_of_adapted P ℱ hℱ_mono hℱ_le hSmooth hGrad hlow hμ₀
    hρ_half hρ1 hδ hαβ (by linarith) hα1 θ₀ g
    (fun s ω j ↦ twoSedAdaptiveFracOrder α₀ β γ ζ ε ξ G σ (fun r ↦ g r ω) s j)
    hg_meas (stronglyMeasurable_twoSedAdaptiveFracOrder hℱ_mono α₀ β γ ζ ε ξ G σ g hg_meas)
    (twoSedAdaptiveFracOrder_mem_Icc_omega hd_pos hβ hγ0 hγ1 hζ0 hζ1 hε0 hε1 hξ hGσ g hg_bound)
    hg_bound hcond_g

/-- **Theorem 3 (End-to-End Non-Asymptotic $1 / T^{1 - \rho}$ Rate on
`twoSedFosgdAdaptiveTrajectory`)** (Section IV-C, lines 813–912). -/
theorem main_conv_nonconvex_rate_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) [IsProbabilityMeasure P]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_mono : Monotone ℱ) (hℱ_le : ∀ t, ℱ t ≤ m₀)
    {K : ℕ} {d : Fin K → ℕ} (hd_pos : 0 < ∑ k : Fin K, d k)
    {L G σ f_min μ₀ ρ δ α₀ β γ ζ ε ξ : ℝ}
    {f : LayerEuclideanSpace d → ℝ} {gradF : LayerEuclideanSpace d → LayerEuclideanSpace d}
    (hSmooth : TauCeti.HasLipschitzGrad L f gradF) (hGrad : ∀ x, ‖gradF x‖ ≤ G)
    (hlow : ∀ x, f_min ≤ f x) (hGσ : 0 < G ^ 2 + σ ^ 2)
    (hμ₀ : 0 < μ₀) (hρ_half : 1 / 2 < ρ) (hδ : 0 < δ)
    (hβ : 0 ≤ β) (hαβ : 0 < α₀ - β) (hα1 : α₀ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hξ : 0 < ξ)
    (θ₀ : LayerEuclideanSpace d) (g : ℕ → Ω → LayerEuclideanSpace d)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bound : ∀ t ω j, ‖g t ω j‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2))
    (hcond_g : ∀ t ≥ 1, ∀ j : Fin K,
      P[fun ω ↦ g t ω j | ℱ t] =ᵐ[P] fun ω ↦
        gradF (twoSedFosgdAdaptiveTrajectory μ₀ ρ δ α₀ β γ ζ ε ξ G σ θ₀ (fun s ↦ g s ω) t) j) :
    let θ : ℕ → Ω → LayerEuclideanSpace d := fun t ω ↦
      twoSedFosgdAdaptiveTrajectory μ₀ ρ δ α₀ β γ ζ ε ξ G σ θ₀ (fun s ↦ g s ω) t
    ∃ R_Delta ≥ 0, ∀ {T : ℕ}, 1 ≤ T →
      minExpectedGradNormSq (fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂P) T ≤
        (((∫ ω, f (θ 1 ω) ∂P) - f_min +
          ((L / 2) * (G ^ 2 + σ ^ 2)) * (K : ℝ) * μ₀ ^ 2 *
            (CDelta δ R_Delta (α₀ - β) α₀ ^ 2 / cGamma ^ 2) * (1 + 1 / (2 * ρ - 1))) /
          (μ₀ * (cDelta δ (α₀ - β) α₀ / CGamma))) * (1 / (T : ℝ) ^ (1 - ρ)) :=
  main_conv_nonconvex_rate_le_of_adapted P ℱ hℱ_mono hℱ_le hSmooth hGrad hlow hμ₀ hρ_half hδ
    hαβ (by linarith) hα1 θ₀ g
    (fun s ω j ↦ twoSedAdaptiveFracOrder α₀ β γ ζ ε ξ G σ (fun r ↦ g r ω) s j)
    hg_meas (stronglyMeasurable_twoSedAdaptiveFracOrder hℱ_mono α₀ β γ ζ ε ξ G σ g hg_meas)
    (twoSedAdaptiveFracOrder_mem_Icc_omega hd_pos hβ hγ0 hγ1 hζ0 hζ1 hε0 hε1 hξ hGσ g hg_bound)
    hg_bound hcond_g

/-- **Theorem 3 (Convergence in Non-Convex Setting, Big-O Rate)**
(Section IV-C, line 817): under the non-convex 2SEDFOSGD assumptions with
$0.5 < \rho < 1$, the online 2SED-adapted trajectory `twoSedFosgdAdaptiveTrajectory` satisfies
$$\min_{1 \le s \le T} \mathbb{E}\bigl[\|\nabla f(\theta^s)\|^2\bigr] =
\mathcal{O}\bigl(1 / T^{1 - \rho}\bigr).$$ -/
theorem main_conv_nonconvex_isBigO {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) [IsProbabilityMeasure P]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_mono : Monotone ℱ) (hℱ_le : ∀ t, ℱ t ≤ m₀)
    {K : ℕ} {d : Fin K → ℕ} (hd_pos : 0 < ∑ k : Fin K, d k)
    {L G σ f_min μ₀ ρ δ α₀ β γ ζ ε ξ : ℝ}
    {f : LayerEuclideanSpace d → ℝ} {gradF : LayerEuclideanSpace d → LayerEuclideanSpace d}
    (hSmooth : TauCeti.HasLipschitzGrad L f gradF) (hGrad : ∀ x, ‖gradF x‖ ≤ G)
    (hlow : ∀ x, f_min ≤ f x) (hGσ : 0 < G ^ 2 + σ ^ 2)
    (hμ₀ : 0 < μ₀) (hρ_half : 1 / 2 < ρ) (hδ : 0 < δ)
    (hβ : 0 ≤ β) (hαβ : 0 < α₀ - β) (hα1 : α₀ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hξ : 0 < ξ)
    (θ₀ : LayerEuclideanSpace d) (g : ℕ → Ω → LayerEuclideanSpace d)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bound : ∀ t ω j, ‖g t ω j‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2))
    (hcond_g : ∀ t ≥ 1, ∀ j : Fin K,
      P[fun ω ↦ g t ω j | ℱ t] =ᵐ[P] fun ω ↦
        gradF (twoSedFosgdAdaptiveTrajectory μ₀ ρ δ α₀ β γ ζ ε ξ G σ θ₀ (fun s ↦ g s ω) t) j) :
    let θ : ℕ → Ω → LayerEuclideanSpace d := fun t ω ↦
      twoSedFosgdAdaptiveTrajectory μ₀ ρ δ α₀ β γ ζ ε ξ G σ θ₀ (fun s ↦ g s ω) t
    (fun T : ℕ ↦ minExpectedGradNormSq (fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂P) T) =O[atTop]
      (fun T : ℕ ↦ (1 : ℝ) / (T : ℝ) ^ (1 - ρ)) :=
  main_conv_nonconvex_isBigO_of_adapted P ℱ hℱ_mono hℱ_le hSmooth hGrad hlow hμ₀ hρ_half hδ
    hαβ (by linarith) hα1 θ₀ g
    (fun s ω j ↦ twoSedAdaptiveFracOrder α₀ β γ ζ ε ξ G σ (fun r ↦ g r ω) s j)
    hg_meas (stronglyMeasurable_twoSedAdaptiveFracOrder hℱ_mono α₀ β γ ζ ε ξ G σ g hg_meas)
    (twoSedAdaptiveFracOrder_mem_Icc_omega hd_pos hβ hγ0 hγ1 hζ0 hζ1 hε0 hε1 hξ hGσ g hg_bound)
    hg_bound hcond_g

/-- Vanishing of the minimum expected squared gradient norm as $T \to \infty$ for $0.5 < \rho < 1$
along `twoSedFosgdAdaptiveTrajectory` (Corollary of Theorem 3). -/
theorem tendsto_minExpectedGradNormSq_zero {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) [IsProbabilityMeasure P]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_mono : Monotone ℱ) (hℱ_le : ∀ t, ℱ t ≤ m₀)
    {K : ℕ} {d : Fin K → ℕ} (hd_pos : 0 < ∑ k : Fin K, d k)
    {L G σ f_min μ₀ ρ δ α₀ β γ ζ ε ξ : ℝ}
    {f : LayerEuclideanSpace d → ℝ} {gradF : LayerEuclideanSpace d → LayerEuclideanSpace d}
    (hSmooth : TauCeti.HasLipschitzGrad L f gradF) (hGrad : ∀ x, ‖gradF x‖ ≤ G)
    (hlow : ∀ x, f_min ≤ f x) (hGσ : 0 < G ^ 2 + σ ^ 2)
    (hμ₀ : 0 < μ₀) (hρ_half : 1 / 2 < ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (hβ : 0 ≤ β) (hαβ : 0 < α₀ - β) (hα1 : α₀ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hξ : 0 < ξ)
    (θ₀ : LayerEuclideanSpace d) (g : ℕ → Ω → LayerEuclideanSpace d)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bound : ∀ t ω j, ‖g t ω j‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2))
    (hcond_g : ∀ t ≥ 1, ∀ j : Fin K,
      P[fun ω ↦ g t ω j | ℱ t] =ᵐ[P] fun ω ↦
        gradF (twoSedFosgdAdaptiveTrajectory μ₀ ρ δ α₀ β γ ζ ε ξ G σ θ₀ (fun s ↦ g s ω) t) j) :
    let θ : ℕ → Ω → LayerEuclideanSpace d := fun t ω ↦
      twoSedFosgdAdaptiveTrajectory μ₀ ρ δ α₀ β γ ζ ε ξ G σ θ₀ (fun s ↦ g s ω) t
    Tendsto (fun T : ℕ ↦ minExpectedGradNormSq (fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂P) T)
      atTop (𝓝 0) := by
  intro θ
  have hlim : Tendsto (fun T : ℕ ↦ (1 : ℝ) / (T : ℝ) ^ (1 - ρ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (sub_pos.mpr hρ1)).comp tendsto_natCast_atTop_atTop)
  exact (main_conv_nonconvex_isBigO P ℱ hℱ_mono hℱ_le hd_pos hSmooth hGrad hlow hGσ hμ₀ hρ_half
    hδ hβ hαβ hα1 hγ0 hγ1 hζ0 hζ1 hε0 hε1 hξ θ₀ g hg_meas hg_bound hcond_g).trans_tendsto hlim

private lemma integrable_det_one_add_rpow_cfcSqrt_emaFisherMatrix {Ω : Type*}
    {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω) [IsProbabilityMeasure P]
    {K : ℕ} {d : Fin K → ℕ} {γ ε ξ G σ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε0 : 0 < ε)
    {g : ℕ → Ω → LayerEuclideanSpace d}
    (hg_meas : ∀ s, StronglyMeasurable[m₀] (g s))
    (hg_bound : ∀ t ω j, ‖g t ω j‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2))
    (t : ℕ) (j : Fin K) :
    Integrable
      (fun ω ↦ (1 + (ε ^ (-ξ)) •
        CFC.sqrt (emaFisherMatrix γ t (fun s i ↦ g (t - s) ω j i))).det) P := by
  have hF_meas : Measurable[m₀] (fun ω ↦ emaFisherMatrix γ t (fun s i ↦ g (t - s) ω j i)) :=
    @measurable_emaFisherMatrix Ω m₀ K d γ (fun s ω ↦ g (t - s) ω) t
      (fun s _ ↦ hg_meas (t - s)) j
  have hsqrt_meas : Measurable[m₀]
      (fun ω ↦ CFC.sqrt (emaFisherMatrix γ t (fun s i ↦ g (t - s) ω j i))) :=
    Matrix.measurable_cfc_sqrt.comp hF_meas
  have hmat_meas : Measurable[m₀]
      (fun ω ↦ (1 : Matrix (Fin (d j)) (Fin (d j)) ℝ) +
        (ε ^ (-ξ)) • CFC.sqrt (emaFisherMatrix γ t (fun s i ↦ g (t - s) ω j i))) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact measurable_const.add (measurable_const.mul
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hsqrt_meas)))
  have hdet_meas : StronglyMeasurable[m₀]
      (fun ω ↦ (1 + (ε ^ (-ξ)) •
        CFC.sqrt (emaFisherMatrix γ t (fun s i ↦ g (t - s) ω j i))).det) :=
    (continuous_id.matrix_det.measurable.comp hmat_meas).stronglyMeasurable
  refine @integrable_of_bounded_stronglyMeasurable Ω ℝ m₀ P _ _ _
    ((1 + ε ^ (-ξ) * Real.sqrt (G ^ 2 + σ ^ 2)) ^ d j) hdet_meas fun ω ↦ ?_
  have hPSD := posSemidef_emaFisherMatrix hγ0 hγ1 t (fun s i ↦ g (t - s) ω j i)
  have hdet_nn : 0 ≤ (1 + (ε ^ (-ξ)) •
      CFC.sqrt (emaFisherMatrix γ t (fun s i ↦ g (t - s) ω j i))).det :=
    zero_le_one.trans (det_one_add_smul_cfcSqrt_ge_one hPSD (Real.rpow_nonneg hε0.le (-ξ)))
  have hg_sq : ∀ s < t, (∑ i : Fin (d j), (g (t - s) ω j i) ^ 2) ≤ G ^ 2 + σ ^ 2 := fun s _ ↦ by
    have hnorm : (∑ i : Fin (d j), (g (t - s) ω j i) ^ 2) = ‖g (t - s) ω j‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun i _ ↦ by simp
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hg_bound (t - s) ω j) 2
    rw [Real.sq_sqrt (by positivity)] at hsq; linarith
  rw [Real.norm_of_nonneg hdet_nn]
  exact det_one_add_rpow_cfcSqrt_le hPSD hε0
    (eigenvalues_emaFisherMatrix_le hγ0 hγ1 t (fun s i ↦ g (t - s) ω j i) hg_sq)

/-- **Theorem 3 (Big-O Convergence Rate under Expectation-Based Lemma 1 2SED)**
(Section IV-C, line 817): instantiates
`main_conv_nonconvex_isBigO_of_adapted` with the deterministic expectation-based 2SED adaptive
exponents
$$\alpha_t^j = \alpha_0 - \beta \frac{d_\zeta^j(\varepsilon)|_t}{d_{\max}}, \qquad
d_{\max} = \sup_{k, u} d_\zeta^k(\varepsilon)|_u,$$
using the unlagged EMA Fisher matrix $\sum_{s=0}^{t-1} (1 - \gamma)^s \gamma g_{t - s}^j
(g_{t - s}^j)^\top$, proving finiteness of $d_{\max}$ from Lemma 1, and deriving Bochner
integrability internally from adaptedness and the uniform gradient bound. -/
theorem main_conv_nonconvex_isBigO_of_expected2sed {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P : Measure[m₀] Ω) [IsProbabilityMeasure P]
    (ℱ : ℕ → MeasurableSpace Ω) (hℱ_mono : Monotone ℱ) (hℱ_le : ∀ t, ℱ t ≤ m₀)
    {K : ℕ} {d : Fin K → ℕ} (hd_pos : 0 < ∑ k : Fin K, d k)
    {L G σ f_min μ₀ ρ δ α₀ β γ ζ ε ξ : ℝ}
    {f : LayerEuclideanSpace d → ℝ} {gradF : LayerEuclideanSpace d → LayerEuclideanSpace d}
    (hSmooth : TauCeti.HasLipschitzGrad L f gradF) (hGrad : ∀ x, ‖gradF x‖ ≤ G)
    (hlow : ∀ x, f_min ≤ f x) (_hGσ : 0 < G ^ 2 + σ ^ 2)
    (hμ₀ : 0 < μ₀) (hρ_half : 1 / 2 < ρ) (hδ : 0 < δ)
    (hβ : 0 ≤ β) (hαβ : 0 < α₀ - β) (hα1 : α₀ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hξ : 0 < ξ)
    (θ₀ : LayerEuclideanSpace d) (g : ℕ → Ω → LayerEuclideanSpace d)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bound : ∀ t ω j, ‖g t ω j‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2))
    (hcond_g : ∀ t ≥ 1, ∀ j : Fin K,
      P[fun ω ↦ g t ω j | ℱ t] =ᵐ[P] fun ω ↦
        gradF (twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ)
          (fun s j ↦ adaptiveFracOrder α₀ β
            (twoScaleEffectiveDim P
              (fun ω' ↦ emaFisherMatrix γ s (fun r i ↦ g (s - r) ω' j i)) ζ ε ξ)
            (⨆ (k : Fin K) (u : ℕ), twoScaleEffectiveDim P
              (fun ω' ↦ emaFisherMatrix γ u (fun r i ↦ g (u - r) ω' k i)) ζ ε ξ))
          δ θ₀ (fun s ↦ g s ω) t) j) :
    let dMax : ℝ := ⨆ (k : Fin K) (u : ℕ), twoScaleEffectiveDim P
      (fun ω' ↦ emaFisherMatrix γ u (fun r i ↦ g (u - r) ω' k i)) ζ ε ξ
    let α : ℕ → Ω → Fin K → ℝ := fun t _ j ↦
      adaptiveFracOrder α₀ β
        (twoScaleEffectiveDim P
          (fun ω ↦ emaFisherMatrix γ t (fun s i ↦ g (t - s) ω j i)) ζ ε ξ)
        dMax
    let θ : ℕ → Ω → LayerEuclideanSpace d := fun t ω ↦
      twoSedFosgdTrajectory μ₀ (powerStepSchedule μ₀ ρ) (fun s j ↦ α s ω j) δ θ₀
        (fun s ↦ g s ω) t
    (fun T : ℕ ↦ minExpectedGradNormSq (fun t ↦ ∫ ω, ‖gradF (θ t ω)‖ ^ 2 ∂P) T) =O[atTop]
      (fun T : ℕ ↦ (1 : ℝ) / (T : ℝ) ^ (1 - ρ)) := by
  intro dMax α θ
  have hK_pos : 0 < K := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hd_pos
  have : Nonempty (Fin K) := ⟨⟨0, hK_pos⟩⟩
  have hint : ∀ t j, Integrable
      (fun ω ↦ (1 + (ε ^ (-ξ)) •
        CFC.sqrt (emaFisherMatrix γ t (fun s i ↦ g (t - s) ω j i))).det) P :=
    fun t j ↦ integrable_det_one_add_rpow_cfcSqrt_emaFisherMatrix P hγ0 hγ1 hε0
      (fun s ↦ (hg_meas s).mono (hℱ_le (s + 1))) hg_bound t j
  have hd_le_ub : ∀ u (k : Fin K), twoScaleEffectiveDim P
        (fun ω ↦ emaFisherMatrix γ u (fun r i ↦ g (u - r) ω k i)) ζ ε ξ ≤
      twoScaleEffectiveDim_UpperBound (∑ j : Fin K, d j) ζ ε ξ G σ := fun u k ↦ by
    have hg_sq : ∀ ω, ∀ s < u, (∑ i : Fin (d k), (g (u - s) ω k i) ^ 2) ≤ G ^ 2 + σ ^ 2 :=
      fun ω s _ ↦ by
        have hnorm : (∑ i : Fin (d k), (g (u - s) ω k i) ^ 2) = ‖g (u - s) ω k‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun i _ ↦ by simp
        have hsq := pow_le_pow_left₀ (norm_nonneg _) (hg_bound (u - s) ω k) 2
        rw [Real.sq_sqrt (by positivity)] at hsq; linarith
    exact (twoScaleEffectiveDim_emaFisherMatrix_le_upperBound P hγ0 hγ1 hζ1 hε0 hε1 hξ u
      (fun ω s i ↦ g (u - s) ω k i) hg_sq (hint u k)).trans
      (twoScaleEffectiveDim_UpperBound_mono
        (Finset.single_le_sum (fun m _ ↦ Nat.zero_le (d m)) (Finset.mem_univ k))
        hζ0 hζ1 hε0 hε1 hξ G σ)
  have hbdd_u : ∀ k : Fin K, BddAbove (Set.range fun u : ℕ ↦
      twoScaleEffectiveDim P (fun ω ↦ emaFisherMatrix γ u (fun r i ↦ g (u - r) ω k i)) ζ ε ξ) :=
    fun k ↦ ⟨_, Set.forall_mem_range.mpr fun u ↦ hd_le_ub u k⟩
  have hbdd_k : BddAbove (Set.range fun k : Fin K ↦ ⨆ u : ℕ,
      twoScaleEffectiveDim P (fun ω ↦ emaFisherMatrix γ u (fun r i ↦ g (u - r) ω k i)) ζ ε ξ) :=
    ⟨_, Set.forall_mem_range.mpr fun k ↦ ciSup_le fun u ↦ hd_le_ub u k⟩
  have hα_mem : ∀ t ω j, α t ω j ∈ Set.Icc (α₀ - β) α₀ := fun t _ j ↦ by
    have hd_nn : 0 ≤ twoScaleEffectiveDim P
        (fun ω ↦ emaFisherMatrix γ t (fun s i ↦ g (t - s) ω j i)) ζ ε ξ :=
      twoScaleEffectiveDim_nonneg P _ (fun ω ↦ posSemidef_emaFisherMatrix hγ0 hγ1 t _)
        hζ0 hζ1.le hε0 ξ (hint t j)
    have hd_le : twoScaleEffectiveDim P
          (fun ω ↦ emaFisherMatrix γ t (fun s i ↦ g (t - s) ω j i)) ζ ε ξ ≤ dMax :=
      (le_ciSup (hbdd_u j) t).trans (le_ciSup hbdd_k j)
    by_cases hdMax_pos : 0 < dMax
    · exact adaptiveFracOrder_mem_Icc hβ hd_nn hd_le hdMax_pos
    · have hd0 : twoScaleEffectiveDim P
          (fun ω ↦ emaFisherMatrix γ t (fun s i ↦ g (t - s) ω j i)) ζ ε ξ = 0 := by linarith
      dsimp only [α]; rw [hd0, adaptiveFracOrder_def, zero_div, mul_zero, sub_zero]
      exact ⟨by linarith, le_rfl⟩
  exact main_conv_nonconvex_isBigO_of_adapted P ℱ hℱ_mono hℱ_le hSmooth hGrad hlow hμ₀ hρ_half hδ
    hαβ (by linarith) hα1 θ₀ g α hg_meas (fun _ _ ↦ stronglyMeasurable_const) hα_mem hg_bound
    hcond_g

private lemma integral_bool_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (u : Bool → E) :
    (∫ ω, u ω ∂((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false)) =
      (1 / 2 : ℝ) • u true + (1 / 2 : ℝ) • u false := by
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  rw [integral_add_measure .of_finite .of_finite, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]; simp

private lemma hasLipschitzGrad_sum_one_sub_cos (K : ℕ) :
    let d : Fin K → ℕ := fun _ ↦ 1
    let f : LayerEuclideanSpace d → ℝ := fun x ↦ ∑ j : Fin K, (1 - Real.cos (x j 0))
    let gradF : LayerEuclideanSpace d → LayerEuclideanSpace d := fun x ↦
      WithLp.toLp 2 fun j : Fin K ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ Real.sin (x j 0)
    TauCeti.HasLipschitzGrad 1 f gradF := by
  intro d f gradF
  let proj : Fin K → LayerEuclideanSpace d →L[ℝ] ℝ := fun j ↦
    (EuclideanSpace.proj (0 : Fin 1)).comp (PiLp.proj 2 _ j)
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hterm : ∀ j : Fin K, HasFDerivAt
        (fun z : LayerEuclideanSpace d ↦ 1 - Real.cos (proj j z))
        (Real.sin (proj j x) • proj j) x := fun j ↦
      ((Real.hasDerivAt_cos (proj j x)).comp_hasFDerivAt x (proj j).hasFDerivAt |>.const_sub
        1).congr_fderiv (by ext v; simp)
    refine (HasFDerivAt.fun_sum fun j _ ↦ hterm j).congr_fderiv ?_
    ext v; simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply, PiLp.inner_apply, d, Fin.sum_univ_one, RCLike.inner_apply,
      conj_trivial, proj, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · have hsin : ∀ j : Fin K, |Real.sin (x j 0) - Real.sin (y j 0)| ≤ |x j 0 - y j 0| :=
      fun j ↦ by
        have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt)
          (fun u _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one u)
          convex_univ (Set.mem_univ (y j 0)) (Set.mem_univ (x j 0))
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at h; linarith
    have hsq : ‖gradF x - gradF y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Fin.sum_univ_one]
      exact pow_le_pow_left₀ (abs_nonneg _) (hsin j) 2
    rw [one_mul]; nlinarith [norm_nonneg (gradF x - gradF y), norm_nonneg (x - y)]

/-- Counterexample on `LayerEuclideanSpace (fun _ : Fin 2 ↦ 1)` ($K = 2$, $T = 1$,
$\eta_t^j = 1$) refuting the literal layer-sum denominator
$\sum_{t=1}^T \sum_{j=1}^L \eta_t^j$ in Eq. (40) (Section IV-C, lines 902–909): for a $1$-smooth,
nonnegative, bounded-gradient non-convex objective with unit layer gradients
$\|\nabla^j f(\theta^1)\| = 1$ ($j \in \{0, 1\}$),
$$\min_{1 \le s \le 1} \|\nabla f(\theta^s)\|^2 = \|\nabla f(\theta^1)\|^2 = 2 > 1 =
\frac{\sum_{t=1}^1 \sum_{j=1}^2 \eta_t^j \|\nabla^j f(\theta^t)\|^2}
{\sum_{t=1}^1 \sum_{j=1}^2 \eta_t^j}.$$ -/
theorem not_minGradNormSq_le_weighted_layer_avg :
    let d : Fin 2 → ℕ := fun _ ↦ 1
    let η : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1
    ∃ (f : LayerEuclideanSpace d → ℝ) (gradF : LayerEuclideanSpace d → LayerEuclideanSpace d)
      (θ : ℕ → LayerEuclideanSpace d),
      TauCeti.HasLipschitzGrad 1 f gradF ∧
      (∀ x, ‖gradF x‖ ≤ Real.sqrt 2) ∧
      (∀ x, 0 ≤ f x) ∧
      (∀ t j, ‖gradF (θ t) j‖ = 1) ∧
      ‖gradF (θ 1)‖ ^ 2 = 2 ∧
      minExpectedGradNormSq (fun t ↦ ‖gradF (θ t)‖ ^ 2) 1 = 2 ∧
      (∑ t ∈ Finset.Icc 1 1, ∑ j : Fin 2, η t j * ‖gradF (θ t) j‖ ^ 2) /
        (∑ t ∈ Finset.Icc 1 1, ∑ j : Fin 2, η t j) = 1 ∧
      ¬ (minExpectedGradNormSq (fun t ↦ ‖gradF (θ t)‖ ^ 2) 1 ≤
        (∑ t ∈ Finset.Icc 1 1, ∑ j : Fin 2, η t j * ‖gradF (θ t) j‖ ^ 2) /
          (∑ t ∈ Finset.Icc 1 1, ∑ j : Fin 2, η t j)) := by
  intro d η
  let f : LayerEuclideanSpace d → ℝ := fun x ↦ ∑ j : Fin 2, (1 - Real.cos (x j 0))
  let gradF : LayerEuclideanSpace d → LayerEuclideanSpace d := fun x ↦
    WithLp.toLp 2 fun j : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ Real.sin (x j 0)
  let θ : ℕ → LayerEuclideanSpace d := fun _ ↦
    WithLp.toLp 2 fun _ : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ Real.pi / 2
  have hGrad : ∀ x, ‖gradF x‖ ≤ Real.sqrt 2 := fun x ↦ Real.le_sqrt_of_sq_le <| by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have hterm : ∀ j : Fin 2, ‖gradF x j‖ ^ 2 ≤ 1 := fun j ↦ by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; change |Real.sin (x j 0)| ^ 2 ≤ 1
      nlinarith [Real.abs_sin_le_one (x j 0), abs_nonneg (Real.sin (x j 0))]
    linarith [hterm 0, hterm 1]
  have hlayer_norm : ∀ t j, ‖gradF (θ t) j‖ = 1 := fun t j ↦ by
    have hsq : ‖gradF (θ t) j‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; change |Real.sin (Real.pi / 2)| ^ 2 = 1
      rw [Real.sin_pi_div_two]; norm_num
    nlinarith [norm_nonneg (gradF (θ t) j)]
  have hfull_sq : ∀ t, ‖gradF (θ t)‖ ^ 2 = 2 := fun t ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hlayer_norm t 0]; norm_num
  have hmin : minExpectedGradNormSq (fun t ↦ ‖gradF (θ t)‖ ^ 2) 1 = 2 := by
    rw [minExpectedGradNormSq_def]; simp [Set.Icc_self, hfull_sq]
  have havg : (∑ t ∈ Finset.Icc 1 1, ∑ j : Fin 2, η t j * ‖gradF (θ t) j‖ ^ 2) /
      (∑ t ∈ Finset.Icc 1 1, ∑ j : Fin 2, η t j) = 1 := by
    simp only [Finset.Icc_self, Finset.sum_singleton, Fin.sum_univ_two, η, hlayer_norm]; norm_num
  refine ⟨f, gradF, θ, hasLipschitzGrad_sum_one_sub_cos 2, hGrad,
    fun x ↦ Finset.sum_nonneg fun j _ ↦ by linarith [Real.cos_le_one (x j 0)],
    hlayer_norm, hfull_sq 1, hmin, havg, by rw [hmin, havg]; norm_num⟩

/-- Counterexample on `LayerEuclideanSpace (fun _ : Fin 1 ↦ 1)` ($K = 1$, $t = 1$) showing that
using the unlagged current-step gradient $g_t(\omega)$ and sample-path maximum $d_{\max}$ in
Algorithm 1 (Section III-C) violates Lemma 2 (Section IV-B):
even for a $1$-smooth, $1$-bounded-gradient, nonnegative non-convex objective
$f(\theta) = 1 - \cos(\theta_{0,0})$ with unbiased stochastic gradient ($\mathbb{E}[g_1] =
\nabla f(\theta^1)$), bounded variance, uniform norm bound $\|g_1(\omega)\| \le
\sqrt{\sigma^2 + G^2}$, and $\eta_1(\omega) \in (0, 1 / L]$, correlation between
$\eta_1(\omega)$ and $g_1(\omega)$ causes both $\mathbb{E}[\eta_1 \langle \nabla f(\theta^1),
g_1 \rangle] < \mathbb{E}[\eta_1] \|\nabla f(\theta^1)\|^2$ and failure of Lemma 2 descent for
both $c_1 = 1 / 2$ (paper value $c_\Gamma / (2 C_\Delta)$) and $c_1 = 1$. -/
theorem exists_unlagged_twoSed_violating_condExp_descent :
    let d : Fin 1 → ℕ := fun _ ↦ 1
    let f : LayerEuclideanSpace d → ℝ := fun θ ↦ 1 - Real.cos (θ 0 0)
    let gradF : LayerEuclideanSpace d → LayerEuclideanSpace d := fun θ ↦
      WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ Real.sin (θ 0 0)
    let L : ℝ := 1; let G : ℝ := 1; let σ : ℝ := 2
    let γ : ℝ := 1 / 2; let ζ : ℝ := 0; let ε : ℝ := 1 / 2; let ξ : ℝ := 1
    let α₀ : ℝ := 1; let β : ℝ := 1 / 2; let δ : ℝ := 1 / 10000; let μ₁ : ℝ := 1 / 1000
    let θ_cur : LayerEuclideanSpace d :=
      WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ Real.pi / 2
    let θ_prev : LayerEuclideanSpace d := θ_cur
    let P : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let g : Bool → LayerEuclideanSpace d := fun b ↦
      WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ if b then (2 : ℝ) else 0
    let d2sed : Bool → ℝ := fun ω ↦
      pointwiseTwoScaleEffectiveDim (emaFisherMatrix γ 1 (fun _ i ↦ g ω 0 i)) ζ ε ξ
    let dMax : ℝ := max (d2sed true) (d2sed false)
    let α_unlagged : Bool → ℝ := fun ω ↦ adaptiveFracOrder α₀ β (d2sed ω) dMax
    let η_unlagged : Bool → ℝ := fun ω ↦
      effectiveStepSize μ₁ (α_unlagged ω) δ ‖θ_cur 0 - θ_prev 0‖
    IsProbabilityMeasure P ∧
      TauCeti.HasLipschitzGrad L f gradF ∧ (∀ x, ‖gradF x‖ ≤ G) ∧ (∀ x, 0 ≤ f x) ∧
      (∫ ω, g ω ∂P) = gradF θ_cur ∧
      (∫ ω, ‖g ω - gradF θ_cur‖ ^ 2 ∂P) ≤ σ ^ 2 ∧
      (∀ ω, ‖g ω 0‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2)) ∧
      (∀ ω, α_unlagged ω ∈ Set.Icc (α₀ - β) α₀) ∧
      (∀ ω, 0 < η_unlagged ω ∧ η_unlagged ω ≤ 1 / L) ∧
      (∫ ω, η_unlagged ω * ⟪gradF θ_cur 0, g ω 0⟫ ∂P) <
        (∫ ω, η_unlagged ω ∂P) * ‖gradF θ_cur 0‖ ^ 2 ∧
      ¬ ((∫ ω, f (twoSedFosgdMultiLayerStep μ₁ (fun _ ↦ α_unlagged ω) δ θ_cur θ_prev (g ω))
          ∂P) ≤
        f θ_cur - (1 / 2 : ℝ) * (∫ ω, η_unlagged ω ∂P) * ‖gradF θ_cur‖ ^ 2 +
          ((L / 2) * (G ^ 2 + σ ^ 2)) * (∫ ω, (η_unlagged ω) ^ 2 ∂P)) := by
  intro d f gradF L G σ γ ζ ε ξ α₀ β δ μ₁ θ_cur θ_prev P g d2sed dMax α_unlagged η_unlagged
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hSmooth : TauCeti.HasLipschitzGrad L f gradF := by
    have hf : f = fun x ↦ ∑ j : Fin 1, (1 - Real.cos (x j 0)) := by ext x; simp [f]
    have hg : gradF = fun x ↦
        WithLp.toLp 2 fun j : Fin 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ Real.sin (x j 0) := by
      ext x j i; fin_cases j; rfl
    rw [hf, hg]; exact hasLipschitzGrad_sum_one_sub_cos 1
  have hGrad : ∀ x, ‖gradF x‖ ≤ G := fun x ↦ by
    have hsq : ‖gradF x‖ ^ 2 ≤ 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      change |Real.sin (x 0 0)| ^ 2 ≤ 1
      nlinarith [Real.abs_sin_le_one (x 0 0), abs_nonneg (Real.sin (x 0 0))]
    nlinarith [norm_nonneg (gradF x)]
  have hmean : (∫ ω, g ω ∂P) = gradF θ_cur := by
    rw [integral_bool_half]; ext j i; fin_cases j; fin_cases i
    simp [g, gradF, θ_cur, Real.sin_pi_div_two]
  have hvar : (∫ ω, ‖g ω - gradF θ_cur‖ ^ 2 ∂P) ≤ σ ^ 2 := by
    rw [integral_bool_half]
    have htf : ∀ b : Bool, ‖g b - gradF θ_cur‖ ^ 2 = 1 := fun b ↦ by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      cases b <;> [change |0 - Real.sin (Real.pi / 2)| ^ 2 = 1;
        change |2 - Real.sin (Real.pi / 2)| ^ 2 = 1] <;> (rw [Real.sin_pi_div_two]; norm_num)
    rw [htf true, htf false]; norm_num [σ]
  have hg_bound : ∀ ω, ‖g ω 0‖ ≤ Real.sqrt (σ ^ 2 + G ^ 2) := fun ω ↦ Real.le_sqrt_of_sq_le <| by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; cases ω <;> norm_num [g, σ, G]
  have hd_false : d2sed false = 0 := by
    have hF0 : emaFisherMatrix γ 1 (fun _ i ↦ g false 0 i) = 0 := by
      ext i k; simp [emaFisherMatrix_def, vecOuterProd_apply, g]
    simp [d2sed, pointwiseTwoScaleEffectiveDim_def, pointwiseCurvatureEffectiveDim_def, hF0, ζ]
  have hd_true_pos : 0 < d2sed true := by
    have hF2 : emaFisherMatrix γ 1 (fun _ i ↦ g true 0 i) = Matrix.diagonal (fun _ ↦ (2 : ℝ)) := by
      ext i k; fin_cases i; fin_cases k; simp [emaFisherMatrix_def, vecOuterProd_apply, g, γ]
    have hpsd : (Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℝ))).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ by norm_num
    have hsqrt2 : CFC.sqrt (Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℝ))) =
        Matrix.diagonal (fun _ ↦ Real.sqrt 2) := by
      rw [CFC.sqrt_eq_iff _ _ (Matrix.nonneg_iff_posSemidef.mpr hpsd)
        (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_diagonal_iff.mpr
          fun _ ↦ Real.sqrt_nonneg _)), Matrix.diagonal_mul_diagonal]
      congr 1; ext i; exact Real.mul_self_sqrt (by norm_num)
    have hdet : (1 + (ε ^ (-ξ)) • CFC.sqrt (emaFisherMatrix γ 1 (fun _ i ↦ g true 0 i))).det =
        1 + 2 * Real.sqrt 2 := by
      rw [hF2, hsqrt2, show ε ^ (-ξ) = 2 by norm_num [ε, ξ], show (1 : Matrix (Fin 1) (Fin 1) ℝ) +
          (2 : ℝ) • Matrix.diagonal (fun _ ↦ Real.sqrt 2) = Matrix.diagonal
          (fun _ ↦ 1 + 2 * Real.sqrt 2) by ext i k; fin_cases i; fin_cases k; simp,
        Matrix.det_diagonal, Fin.prod_univ_one]
    have hden_pos : 0 < |Real.log (ε ^ ξ)| := by
      rw [show ε ^ ξ = 1 / 2 by simp [ε, ξ], one_div, Real.log_inv, abs_neg]
      exact abs_pos.mpr (Real.log_pos (by norm_num)).ne'
    dsimp [d2sed]; rw [pointwiseTwoScaleEffectiveDim_def, pointwiseCurvatureEffectiveDim_def, hdet]
    simp only [ζ, zero_mul, sub_zero, one_mul, zero_add]
    exact div_pos (Real.log_pos (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]))
      hden_pos
  have hα_false : α_unlagged false = 1 := by simp [α_unlagged, adaptiveFracOrder_def, hd_false, α₀]
  have hα_true : α_unlagged true = 1 / 2 := by
    dsimp [α_unlagged, dMax]
    rw [adaptiveFracOrder_def, max_eq_left (hd_false ▸ hd_true_pos.le), div_self hd_true_pos.ne']
    norm_num [α₀, β]
  have hη_false : η_unlagged false = 1 / 1000 := by
    simp only [η_unlagged, effectiveStepSize_def, hα_false, μ₁, sub_self]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_one, div_one]; norm_num
  have hη_true_pos : 0 < η_unlagged true := by
    dsimp [η_unlagged]; rw [effectiveStepSize_def, hα_true, sub_self, norm_zero, zero_add]
    have hG_pos : 0 < Real.Gamma (2 - 1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  have hη_true_le : η_unlagged true ≤ 1 / 50000 := by
    dsimp [η_unlagged]; rw [effectiveStepSize_def, hα_true, sub_self, norm_zero, zero_add]
    have hcG : (1 / 2 : ℝ) ≤ Real.Gamma (2 - 1 / 2 : ℝ) := by
      simpa [cGamma_def] using cGamma_le_gamma_two_sub (by norm_num) (by norm_num)
    have hsq : δ ^ (1 - (1 / 2 : ℝ)) = 1 / 100 := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        show δ = (1 / 100 : ℝ) ^ 2 by norm_num [δ], Real.sqrt_sq (by norm_num)]
    rw [hsq]
    have hdiv := div_le_div_of_nonneg_left (by norm_num [μ₁] : (0 : ℝ) ≤ μ₁) (by norm_num) hcG
    nlinarith [show μ₁ = 1 / 1000 from rfl]
  have hgrad_norm : ‖gradF θ_cur 0‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; change |Real.sin (Real.pi / 2)| ^ 2 = 1
    rw [Real.sin_pi_div_two]; norm_num
  have hgrad_full_norm : ‖gradF θ_cur‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; exact hgrad_norm
  have hEη : (∫ ω, η_unlagged ω ∂P) = (1 / 2 : ℝ) * η_unlagged true + 1 / 2000 := by
    rw [integral_bool_half, smul_eq_mul, smul_eq_mul, hη_false]; ring
  have hE_inner : (∫ ω, η_unlagged ω * ⟪gradF θ_cur 0, g ω 0⟫ ∂P) = η_unlagged true := by
    rw [integral_bool_half, smul_eq_mul, smul_eq_mul,
      show ⟪gradF θ_cur 0, g true 0⟫ = 2 by simp [PiLp.inner_apply, gradF, θ_cur, g],
      show ⟪gradF θ_cur 0, g false 0⟫ = 0 by simp [PiLp.inner_apply, g]]; ring
  refine ⟨hP, hSmooth, hGrad, fun x ↦ by dsimp [f]; linarith [Real.cos_le_one (x 0 0)],
    hmean, hvar, hg_bound,
    fun ω ↦ by cases ω <;> [rw [hα_false]; rw [hα_true]] <;> norm_num [α₀, β],
    fun ω ↦ by cases ω; · rw [hη_false]; norm_num [L]
               · exact ⟨hη_true_pos, hη_true_le.trans (by norm_num [L])⟩,
    by rw [hE_inner, hEη, hgrad_norm, mul_one]; linarith, ?_⟩
  have hf_cur : f θ_cur = 1 := by simp [f, θ_cur]
  have hf_next_false :
      f (twoSedFosgdMultiLayerStep μ₁ (fun _ ↦ α_unlagged false) δ θ_cur θ_prev (g false)) = 1 := by
    simp [f, twoSedFosgdMultiLayerStep_def, twoSedFosgdLayerStep_def, g, θ_cur]
  have hf_next_true : 1 - 2 * η_unlagged true ≤
      f (twoSedFosgdMultiLayerStep μ₁ (fun _ ↦ α_unlagged true) δ θ_cur θ_prev (g true)) := by
    have hcoord : twoSedFosgdMultiLayerStep μ₁ (fun _ ↦ α_unlagged true) δ θ_cur θ_prev
        (g true) 0 0 = Real.pi / 2 - 2 * η_unlagged true := by
      simp only [twoSedFosgdMultiLayerStep_apply, twoSedFosgdLayerStep_def]
      change θ_cur 0 0 - η_unlagged true * g true 0 0 = Real.pi / 2 - 2 * η_unlagged true
      simp [θ_cur, g]; ring
    dsimp [f]; rw [hcoord, Real.cos_pi_div_two_sub]
    linarith [Real.sin_le (by linarith : 0 ≤ 2 * η_unlagged true)]
  have hLHS : 1 - 1 / 50000 ≤
      ∫ ω, f (twoSedFosgdMultiLayerStep μ₁ (fun _ ↦ α_unlagged ω) δ θ_cur θ_prev (g ω)) ∂P := by
    rw [integral_bool_half, smul_eq_mul, smul_eq_mul, hf_next_false]; linarith
  have hEη2 : (∫ ω, (η_unlagged ω) ^ 2 ∂P) ≤ (1 / 1000) ^ 2 := by
    rw [integral_bool_half, smul_eq_mul, smul_eq_mul, hη_false]; nlinarith [hη_true_pos, hη_true_le]
  rw [hf_cur, hEη, hgrad_full_norm]; intro hle; nlinarith

end MainConvergenceTheorem

end Papers.arxiv_2505_02985

end

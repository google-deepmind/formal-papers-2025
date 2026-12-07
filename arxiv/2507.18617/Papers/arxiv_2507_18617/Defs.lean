module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nachiket Karve, Nathan Rose, David
   Campbell, "Diffusion as a Signature of Chaos", arXiv:2507.18617 (v2),
   https://arxiv.org/abs/2507.18617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.Bounded
import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic

/-!
# Core Definitions for Observable Drift and Chaos Diagnostics

This module formalizes the core definitions of observable time averages, observable drift,
trajectory and ensemble drift variances, diffusion exponents, evolved and time-averaged ensemble
measures, autocorrelation functions, Devaney and global sensitive dependence on initial conditions
(SDIC), linear-regression slope estimation, and the 0-1 test auxiliary system.

## Main declarations

- `Papers.arxiv_2507_18617.observableTimeAvg`: long-time average $\bar{O}(x)$ of an observable.
- `Papers.arxiv_2507_18617.observableDrift`: cumulative observable drift $\Delta_N(x)$.
- `Papers.arxiv_2507_18617.finiteSeqMean` and `Papers.arxiv_2507_18617.finiteSeqVar`:
  empirical mean and variance over $\{0, \dots, N\}$.
- `Papers.arxiv_2507_18617.observableDriftVar`: trajectory drift variance $\sigma_N^2(x)$.
- `Papers.arxiv_2507_18617.meanDriftVar` and `Papers.arxiv_2507_18617.diffusionExponent`:
  ensemble-averaged drift variance $\langle \sigma_N^2 \rangle$ and diffusion exponent $\gamma(N)$.
- `Papers.arxiv_2507_18617.evolvedMeasure` and `Papers.arxiv_2507_18617.transientMeasureAvg`:
  pushforward measure $\rho_n$ and Cesàro average $\bar{\rho}_N$.
- `Papers.arxiv_2507_18617.observableAutocorrelation` and
  `Papers.arxiv_2507_18617.averagedAutocorrelation`: two-point correlation $C_r(O_1, O_2)$ and
  averaged autocorrelation $\bar{C}_r(O, O)$.
- `Papers.arxiv_2507_18617.HasDevaneySDIC` and `Papers.arxiv_2507_18617.HasGlobalSDIC`:
  measure-weighted Devaney SDIC and global SDIC on the support of a measure.
- `Papers.arxiv_2507_18617.linearRegressionSlope`: linear-regression slope estimator
  $\bar{O}(x; N)$.
- `Papers.arxiv_2507_18617.zeroOneStepP`, `Papers.arxiv_2507_18617.zeroOneStepQ`, and
  `Papers.arxiv_2507_18617.zeroOneMSD`: 0-1 test driven coordinates and mean-squared displacement.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec_weakMixing}`),
  Section 3 (`\label{sec_drift}`), Appendix A (`\label{app_ergodicTheory}`,
  Definitions 1–2), Appendix C (`\label{app_weakMixing}`), Appendix D (`\label{app_01Test}`), and
  Appendix E (`\label{app_numerics}`).
-/

open Filter MeasureTheory Metric Topology
open scoped ENNReal

namespace Papers.arxiv_2507_18617

public section

/-- The long-time average $\bar{O}(x) = \lim_{N \to \infty} \frac{1}{N+1} \sum_{n=0}^N O(f^n(x))$
of a real-valued observable $O$ along the forward orbit of $x$ under $f$. -/
noncomputable def observableTimeAvg {M : Type*} (f : M → M) (O : M → ℝ) (x : M) : ℝ :=
  limUnder atTop (fun N : ℕ ↦ birkhoffAverage ℝ f O (N + 1) x)

theorem observableTimeAvg_def {M : Type*} (f : M → M) (O : M → ℝ) (x : M) :
    observableTimeAvg f O x = limUnder atTop (fun N : ℕ ↦ birkhoffAverage ℝ f O (N + 1) x) := by
  rfl

/-- If the Birkhoff averages of $O$ along the orbit of $x$ converge to $L$, then
`observableTimeAvg f O x = L`. -/
theorem observableTimeAvg_eq_of_tendsto {M : Type*} {f : M → M} {O : M → ℝ} {x : M} {L : ℝ}
    (h : Tendsto (fun N : ℕ ↦ birkhoffAverage ℝ f O (N + 1) x) atTop (𝓝 L)) :
    observableTimeAvg f O x = L :=
  h.limUnder_eq

/-- Under an ergodic probability measure $\mu$, the long-time average of an integrable observable
agrees $\mu$-almost everywhere with its phase-space integral $\int O \, d\mu$. -/
theorem observableTimeAvg_ae_eq_integral {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {f : M → M} (hf : Ergodic f μ) {O : M → ℝ} (hO : Integrable O μ) :
    ∀ᵐ x ∂μ, observableTimeAvg f O x = ∫ y, O y ∂μ := by
  filter_upwards [hf.ae_tendsto_birkhoffAverage_integral hO] with x hx
  exact observableTimeAvg_eq_of_tendsto (hx.comp (tendsto_add_atTop_nat 1))

/-- The cumulative observable drift $\Delta_N(x) = \sum_{n=0}^N (O(f^n(x)) - \bar{O}(x))$
along the forward orbit of $x$ under $f$. -/
noncomputable def observableDrift {M : Type*} (f : M → M) (O : M → ℝ) (N : ℕ) (x : M) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), (O (f^[n] x) - observableTimeAvg f O x)

theorem observableDrift_def {M : Type*} (f : M → M) (O : M → ℝ) (N : ℕ) (x : M) :
    observableDrift f O N x =
      ∑ n ∈ Finset.range (N + 1), (O (f^[n] x) - observableTimeAvg f O x) := by
  rfl

@[simp]
theorem observableDrift_zero {M : Type*} (f : M → M) (O : M → ℝ) (x : M) :
    observableDrift f O 0 x = O x - observableTimeAvg f O x := by
  simp [observableDrift]

theorem observableDrift_succ {M : Type*} (f : M → M) (O : M → ℝ) (N : ℕ) (x : M) :
    observableDrift f O (N + 1) x =
      observableDrift f O N x + (O (f^[N + 1] x) - observableTimeAvg f O x) := by
  rw [observableDrift, observableDrift, Finset.sum_range_succ]

/-- Partial sum $S_n(x) = \sum_{m=0}^n O(f^m(x))$ decomposes as $(n+1)\bar{O}(x) + \Delta_n(x)$. -/
theorem partialSum_eq_drift {M : Type*} (f : M → M) (O : M → ℝ) (n : ℕ) (x : M) :
    ∑ m ∈ Finset.range (n + 1), O (f^[m] x) =
      ((n + 1 : ℕ) : ℝ) * observableTimeAvg f O x + observableDrift f O n x := by
  simp only [observableDrift, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring

/-- Empirical mean $\frac{1}{N+1} \sum_{n=0}^N a_n$ of a real sequence over $\{0, \dots, N\}$. -/
noncomputable def finiteSeqMean (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), a n

theorem finiteSeqMean_def (a : ℕ → ℝ) (N : ℕ) :
    finiteSeqMean a N = ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), a n := by
  rfl

/-- Empirical variance
$\frac{1}{N+1}\sum_{n=0}^N a_n^2 - \left(\frac{1}{N+1}\sum_{n=0}^N a_n\right)^2$
of a real sequence over $\{0, \dots, N\}$. -/
noncomputable def finiteSeqVar (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  finiteSeqMean (fun n ↦ (a n) ^ 2) N - (finiteSeqMean a N) ^ 2

theorem finiteSeqVar_def (a : ℕ → ℝ) (N : ℕ) :
    finiteSeqVar a N = finiteSeqMean (fun n ↦ (a n) ^ 2) N - (finiteSeqMean a N) ^ 2 := by
  rfl

/-- Centered identity for `finiteSeqVar`:
$\sigma_N^2(a) = \frac{1}{N+1}\sum_{n=0}^N (a_n - \bar{a}_N)^2$. -/
theorem finiteSeqVar_eq_mean_sq_sub (a : ℕ → ℝ) (N : ℕ) :
    finiteSeqVar a N = finiteSeqMean (fun n ↦ (a n - finiteSeqMean a N) ^ 2) N := by
  have hpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [finiteSeqVar, finiteSeqMean]
  have hsum :
      ∑ n ∈ Finset.range (N + 1),
          (a n - ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), a k) ^ 2 =
        ∑ n ∈ Finset.range (N + 1), (a n) ^ 2 -
          ((N + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (N + 1), a k) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    field_simp
    ring
  rw [hsum]
  ring

/-- Shift invariance of `finiteSeqVar`: subtracting a constant $c$ leaves the variance unchanged. -/
theorem finiteSeqVar_sub_const (a : ℕ → ℝ) (c : ℝ) (N : ℕ) :
    finiteSeqVar (fun n ↦ a n - c) N = finiteSeqVar a N := by
  have hmean : finiteSeqMean (fun n ↦ a n - c) N = finiteSeqMean a N - c := by
    have hpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [finiteSeqMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    field_simp
  rw [finiteSeqVar_eq_mean_sq_sub, finiteSeqVar_eq_mean_sq_sub]
  simp only [hmean, sub_sub_sub_cancel_right]

/-- Empirical variance is always nonnegative. -/
theorem finiteSeqVar_nonneg (a : ℕ → ℝ) (N : ℕ) : 0 ≤ finiteSeqVar a N := by
  rw [finiteSeqVar_eq_mean_sq_sub, finiteSeqMean]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Empirical variance is bounded above by the second moment
$\frac{1}{N+1}\sum_{n=0}^N a_n^2$. -/
theorem finiteSeqVar_le_mean_sq (a : ℕ → ℝ) (N : ℕ) :
    finiteSeqVar a N ≤ finiteSeqMean (fun n ↦ (a n) ^ 2) N := by
  rw [finiteSeqVar]
  linarith [sq_nonneg (finiteSeqMean a N)]

/-- The trajectory observable drift variance
$\sigma_N^2(x) = \frac{1}{N+1}\sum_{n=0}^N \Delta_n(x)^2 -
\left(\frac{1}{N+1}\sum_{n=0}^N \Delta_n(x)\right)^2$. -/
noncomputable def observableDriftVar {M : Type*} (f : M → M) (O : M → ℝ) (N : ℕ) (x : M) : ℝ :=
  finiteSeqVar (fun n ↦ observableDrift f O n x) N

theorem observableDriftVar_def {M : Type*} (f : M → M) (O : M → ℝ) (N : ℕ) (x : M) :
    observableDriftVar f O N x = finiteSeqVar (fun n ↦ observableDrift f O n x) N := by
  rfl

theorem observableDriftVar_nonneg {M : Type*} (f : M → M) (O : M → ℝ) (N : ℕ) (x : M) :
    0 ≤ observableDriftVar f O N x :=
  finiteSeqVar_nonneg _ N

/-- The ensemble-averaged drift variance
$\langle \sigma_N^2 \rangle = \int \sigma_N^2(x) \, d\rho_0(x)$
with respect to an initial probability measure $\rho_0$. -/
noncomputable def meanDriftVar {M : Type*} [MeasurableSpace M] (ρ₀ : Measure M) (f : M → M)
    (O : M → ℝ) (N : ℕ) : ℝ :=
  ∫ x, observableDriftVar f O N x ∂ρ₀

theorem meanDriftVar_def {M : Type*} [MeasurableSpace M] (ρ₀ : Measure M) (f : M → M)
    (O : M → ℝ) (N : ℕ) :
    meanDriftVar ρ₀ f O N = ∫ x, observableDriftVar f O N x ∂ρ₀ := by
  rfl

/-- The finite-time diffusion exponent $\gamma(N) = \frac{\ln \langle \sigma_N^2 \rangle}{\ln N}$
(defined for $N \ge 2$ and $\langle \sigma_N^2 \rangle > 0$). -/
noncomputable def diffusionExponent {M : Type*} [MeasurableSpace M] (ρ₀ : Measure M) (f : M → M)
    (O : M → ℝ) (N : ℕ) : ℝ :=
  Real.log (meanDriftVar ρ₀ f O N) / Real.log (N : ℝ)

theorem diffusionExponent_def {M : Type*} [MeasurableSpace M] (ρ₀ : Measure M) (f : M → M)
    (O : M → ℝ) (N : ℕ) :
    diffusionExponent ρ₀ f O N = Real.log (meanDriftVar ρ₀ f O N) / Real.log (N : ℝ) := by
  rfl

/-- The evolved ensemble measure $\rho_n = f_*^n \rho_0 = \rho_0 \circ f^{-n}$ after $n$ steps. -/
noncomputable def evolvedMeasure {M : Type*} [MeasurableSpace M] (ρ₀ : Measure M) (f : M → M)
    (n : ℕ) : Measure M :=
  Measure.map (f^[n]) ρ₀

theorem evolvedMeasure_def {M : Type*} [MeasurableSpace M] (ρ₀ : Measure M) (f : M → M) (n : ℕ) :
    evolvedMeasure ρ₀ f n = Measure.map (f^[n]) ρ₀ := by
  rfl

/-- The transient time-averaged measure $\bar{\rho}_N = \frac{1}{N+1}\sum_{n=0}^N \rho_n$. -/
noncomputable def transientMeasureAvg {M : Type*} [MeasurableSpace M] (ρ₀ : Measure M) (f : M → M)
    (N : ℕ) : Measure M :=
  (((N + 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ n ∈ Finset.range (N + 1), evolvedMeasure ρ₀ f n

theorem transientMeasureAvg_def {M : Type*} [MeasurableSpace M] (ρ₀ : Measure M) (f : M → M)
    (N : ℕ) :
    transientMeasureAvg ρ₀ f N =
      (((N + 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ n ∈ Finset.range (N + 1), evolvedMeasure ρ₀ f n := by
  rfl

/-- The two-point correlation function
$C_r(O_1, O_2) = \int O_1(f^{|r|}(x)) O_2(x) \, d\mu(x) -
\left(\int O_1 \, d\mu\right)\left(\int O_2 \, d\mu\right)$
for integer lag $r \in \mathbb{Z}$. -/
noncomputable def observableAutocorrelation {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (f : M → M) (O₁ O₂ : M → ℝ) (r : ℤ) : ℝ :=
  (∫ x, O₁ (f^[r.natAbs] x) * O₂ x ∂μ) - (∫ x, O₁ x ∂μ) * (∫ x, O₂ x ∂μ)

theorem observableAutocorrelation_def {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (f : M → M) (O₁ O₂ : M → ℝ) (r : ℤ) :
    observableAutocorrelation μ f O₁ O₂ r =
      (∫ x, O₁ (f^[r.natAbs] x) * O₂ x ∂μ) - (∫ x, O₁ x ∂μ) * (∫ x, O₂ x ∂μ) := by
  rfl

@[simp]
theorem observableAutocorrelation_neg {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (f : M → M) (O₁ O₂ : M → ℝ) (r : ℤ) :
    observableAutocorrelation μ f O₁ O₂ (-r) = observableAutocorrelation μ f O₁ O₂ r := by
  simp [observableAutocorrelation]

/-- The averaged autocorrelation $\bar{C}_r(O, O) = \frac{1}{r} \sum_{s=1}^r C_s(O, O)$ for
$r \ge 1$. -/
noncomputable def averagedAutocorrelation {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (f : M → M) (O : M → ℝ) (r : ℕ) : ℝ :=
  (r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r, observableAutocorrelation μ f O O (s : ℤ)

theorem averagedAutocorrelation_def {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (f : M → M) (O : M → ℝ) (r : ℕ) :
    averagedAutocorrelation μ f O r =
      (r : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 r, observableAutocorrelation μ f O O (s : ℤ) := by
  rfl

/-- Measure-weighted Devaney sensitive dependence on initial conditions (Definition 1): there exists
$\epsilon > 0$ such that every open set $B$ with $\mu(B) > 0$ expands to diameter $\ge \epsilon$
under some iterate $f^n$. -/
def HasDevaneySDIC {M : Type*} [MetricSpace M] [MeasurableSpace M] (μ : Measure M)
    (f : M → M) : Prop :=
  ∃ ε > 0, ∀ B : Set M, IsOpen B → 0 < μ B → ∃ n : ℕ, ε ≤ Metric.diam (f^[n] '' B)

theorem hasDevaneySDIC_iff {M : Type*} [MetricSpace M] [MeasurableSpace M] (μ : Measure M)
    (f : M → M) :
    HasDevaneySDIC μ f ↔
      ∃ ε > 0, ∀ B : Set M, IsOpen B → 0 < μ B → ∃ n : ℕ, ε ≤ Metric.diam (f^[n] '' B) :=
  Iff.rfl

/-- Global sensitive dependence on initial conditions (Definition 2): every nonempty relatively
open subset $B \subseteq \mathrm{supp}(\mu)$ eventually spans the full diameter of
$\mathrm{supp}(\mu)$, i.e.
$\sup_{n \ge 0} \mathrm{diam}(f^n(B)) = \mathrm{diam}(\mathrm{supp}(\mu))$.
-/
def HasGlobalSDIC {M : Type*} [MetricSpace M] [MeasurableSpace M] (μ : Measure M)
    (f : M → M) : Prop :=
  ∀ B : Set M, B ⊆ μ.support → B.Nonempty →
    IsOpen (Subtype.val ⁻¹' B : Set μ.support) →
    ⨆ n : ℕ, Metric.diam (f^[n] '' B) = Metric.diam μ.support

theorem hasGlobalSDIC_iff {M : Type*} [MetricSpace M] [MeasurableSpace M] (μ : Measure M)
    (f : M → M) :
    HasGlobalSDIC μ f ↔
      ∀ B : Set M, B ⊆ μ.support → B.Nonempty → IsOpen (Subtype.val ⁻¹' B : Set μ.support) →
        ⨆ n : ℕ, Metric.diam (f^[n] '' B) = Metric.diam μ.support :=
  Iff.rfl

/-- Linear regression slope estimator $\bar{O}(x; N) = \frac{12}{(N+1)(N+2)} \sum_{n=0}^N
\left(\frac{n}{N} - \frac{1}{2}\right) S_n(x)$ for $N \ge 1$ (Appendix E, `main.tex:935`). -/
noncomputable def linearRegressionSlope {M : Type*} (f : M → M) (O : M → ℝ) (N : ℕ) (x : M) : ℝ :=
  (12 : ℝ) / (((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ)) *
    ∑ n ∈ Finset.range (N + 1),
      ((n : ℝ) / (N : ℝ) - (1 / 2 : ℝ)) * ∑ m ∈ Finset.range (n + 1), O (f^[m] x)

theorem linearRegressionSlope_def {M : Type*} (f : M → M) (O : M → ℝ) (N : ℕ) (x : M) :
    linearRegressionSlope f O N x =
      (12 : ℝ) / (((N + 1 : ℕ) : ℝ) * ((N + 2 : ℕ) : ℝ)) *
        ∑ n ∈ Finset.range (N + 1),
          ((n : ℝ) / (N : ℝ) - (1 / 2 : ℝ)) * ∑ m ∈ Finset.range (n + 1), O (f^[m] x) := by
  rfl

/-- Driving $p$-coordinate $p(n) = \sum_{k=0}^{n-1} \phi(k) \cos(c k)$ in the 0-1 test for chaos. -/
noncomputable def zeroOneStepP (φ : ℕ → ℝ) (c : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, φ k * Real.cos (c * (k : ℝ))

/-- Driving $q$-coordinate $q(n) = \sum_{k=0}^{n-1} \phi(k) \sin(c k)$ in the 0-1 test for chaos. -/
noncomputable def zeroOneStepQ (φ : ℕ → ℝ) (c : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, φ k * Real.sin (c * (k : ℝ))

@[simp]
theorem zeroOneStepP_zero (φ : ℕ → ℝ) (c : ℝ) : zeroOneStepP φ c 0 = 0 := by
  simp [zeroOneStepP]

@[simp]
theorem zeroOneStepQ_zero (φ : ℕ → ℝ) (c : ℝ) : zeroOneStepQ φ c 0 = 0 := by
  simp [zeroOneStepQ]

theorem zeroOneStepP_succ (φ : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    zeroOneStepP φ c (n + 1) = zeroOneStepP φ c n + φ n * Real.cos (c * (n : ℝ)) := by
  rw [zeroOneStepP, zeroOneStepP, Finset.sum_range_succ]

theorem zeroOneStepQ_succ (φ : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    zeroOneStepQ φ c (n + 1) = zeroOneStepQ φ c n + φ n * Real.sin (c * (n : ℝ)) := by
  rw [zeroOneStepQ, zeroOneStepQ, Finset.sum_range_succ]

/-- Mean-squared displacement $M(n) = \lim_{N \to \infty} \frac{1}{N} \sum_{j=1}^N
\left([p(j+n) - p(j)]^2 + [q(j+n) - q(j)]^2\right)$ in the 0-1 test for chaos. -/
noncomputable def zeroOneMSD (φ : ℕ → ℝ) (c : ℝ) (n : ℕ) : ℝ :=
  limUnder atTop (fun N : ℕ ↦
    (N : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 N,
      ((zeroOneStepP φ c (j + n) - zeroOneStepP φ c j) ^ 2 +
        (zeroOneStepQ φ c (j + n) - zeroOneStepQ φ c j) ^ 2))

theorem zeroOneMSD_def (φ : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    zeroOneMSD φ c n =
      limUnder atTop (fun N : ℕ ↦
        (N : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 N,
          ((zeroOneStepP φ c (j + n) - zeroOneStepP φ c j) ^ 2 +
            (zeroOneStepQ φ c (j + n) - zeroOneStepQ φ c j) ^ 2)) := by
  rfl

end

end Papers.arxiv_2507_18617

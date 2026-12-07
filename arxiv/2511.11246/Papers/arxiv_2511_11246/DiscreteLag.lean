module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tin Nwe Aye and Linus Carlsson,
   "Analyzing Smoothness and Dynamics in an SEIR^{T}R^{P}D Endemic Model with Distributed Delays",
   arXiv:2511.11246, https://arxiv.org/abs/2511.11246v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.MomentExtremality
public import Papers.arxiv_2511_11246.Positivity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete-Lag Approximations, Simulation Kernels, and Window Stepping

Formalization of Section 4 of Tin Nwe Aye and Linus Carlsson
(`arXiv:2511.11246v2`):

* Subsection 4.1: the discrete $(N_\tau, N_\rho)$ lag endemic system (`\eqref{system:Discrete}`),
  its population conservation laws, method-of-steps global existence and a concrete $(3, 3)$
  few-lag witness (`exists_discreteLagSEIRTRPDEqs`, `discreteLagSEIRTRPDEqs_fewLag_witness`), its
  representation via weighted Dirac measures (`weightedDiracMeasure`), and both unnormalized and
  normalized midpoint quadrature convergence (`tendsto_midpoint_delay_sum`,
  `tendsto_normalized_midpoint_delay_sum`).
* Subsection 4.2: the continuous triangular delay kernels
  `simPhi` (`\eqref{eq:conKernelRho}`) and `simPsi` (`\eqref{eq:conKernelTau}`) and the
  normalized weight/node configurations for the discrete $(1, 1)$, $(3, 3)$, and $(60, 60)$ models.
* Subsection 4.3: the window-stepping integral decomposition (`simG`,
  `simH`, `\eqref{eqn:Integral_g}`, `\eqref{eqn:Integral_h}`) showing that on each time window of
  width $5$, the delay integrals depend only on history up to the left endpoint of the window,
  together with a counterexample (`simG_ne_printed_split`) to the printed limits of the second
  integral in `\eqref{eqn:Integral_g}`.
* Subsection 4.4: the case-fatality-rate mortality parameterization
  $\mu = \gamma I_{\mathrm{FR}} / (1 - I_{\mathrm{FR}})$ (`mortalityRateOfIFR`).

## Main declarations

* `Papers.arxiv_2511_11246.IsDiscreteLagWeights`,
  `Papers.arxiv_2511_11246.IsDiscreteLagSEIRTRPDEqs`,
  `Papers.arxiv_2511_11246.exists_discreteLagSEIRTRPDEqs`,
  `Papers.arxiv_2511_11246.discreteLagSEIRTRPDEqs_fewLag_witness`: normalized discrete lag
  weights, the discrete $(N_\tau, N_\rho)$ differential-difference system
  (`\eqref{system:Discrete}`), global existence by the method of steps, and a concrete $(3, 3)$
  non-degenerate witness.
* `Papers.arxiv_2511_11246.weightedDiracMeasure`,
  `Papers.arxiv_2511_11246.integral_weightedDiracMeasure`,
  `Papers.arxiv_2511_11246.setIntegral_Ioi_weightedDiracMeasure`: finite Dirac-measure identity
  for discrete delay sums (`paper.tex` lines 1014--1018), reusing
  `ProbabilityTheory.finiteDiracMeasure`.
* `Papers.arxiv_2511_11246.simPhi`, `Papers.arxiv_2511_11246.simPsi`,
  `Papers.arxiv_2511_11246.isDelayDensityOn_simPhi`,
  `Papers.arxiv_2511_11246.isDelayDensityOn_simPsi`: simulation triangular kernels
  (`\eqref{eq:conKernelRho}`, `\eqref{eq:conKernelTau}`).
* `Papers.arxiv_2511_11246.singleLagWeights`, `Papers.arxiv_2511_11246.fewLagWeights`,
  `Papers.arxiv_2511_11246.multiLagWeights`: normalized weight vectors for the discrete $(1, 1)$,
  $(3, 3)$, and $(60, 60)$ models.
* `Papers.arxiv_2511_11246.simG`, `Papers.arxiv_2511_11246.simH`,
  `Papers.arxiv_2511_11246.simG_eq_split`, `Papers.arxiv_2511_11246.simG_ne_printed_split`,
  `Papers.arxiv_2511_11246.simH_eq_split`, `Papers.arxiv_2511_11246.simG_congr_window`,
  `Papers.arxiv_2511_11246.simH_congr_window`: piecewise simulation integral formulas, Erratum 3
  counterexample, and step-window decoupling.
* `Papers.arxiv_2511_11246.mortalityRateOfIFR`,
  `Papers.arxiv_2511_11246.tendsto_midpoint_delay_sum`,
  `Papers.arxiv_2511_11246.normalizedMidpointWeight`,
  `Papers.arxiv_2511_11246.eventually_isDiscreteLagWeights_normalizedMidpointWeight`,
  `Papers.arxiv_2511_11246.tendsto_normalized_midpoint_delay_sum`: mortality-rate
  parameterization and unnormalized/normalized midpoint quadrature convergence.

## Source correspondence

* `\eqref{system:Discrete}`: `Papers.arxiv_2511_11246.IsDiscreteLagWeights`,
  `Papers.arxiv_2511_11246.IsDiscreteLagSEIRTRPDEqs`,
  `Papers.arxiv_2511_11246.exists_discreteLagSEIRTRPDEqs`.
* `paper.tex` lines 1014--1018: `Papers.arxiv_2511_11246.weightedDiracMeasure`,
  `Papers.arxiv_2511_11246.setIntegral_Ioi_weightedDiracMeasure`.
* `\eqref{eq:conKernelRho}`, `\eqref{eq:conKernelTau}`: `Papers.arxiv_2511_11246.simPhi`,
  `Papers.arxiv_2511_11246.simPsi`.
* `\eqref{eqn:Integral_g}`, `\eqref{eqn:Integral_h}`: `Papers.arxiv_2511_11246.simG_eq_split`,
  `Papers.arxiv_2511_11246.simG_ne_printed_split`, `Papers.arxiv_2511_11246.simH_eq_split`.

## Formalization Notes

* **Integration limits in `\eqref{eqn:Integral_g}` (`arXiv:2511.11246v2`, line 1095)**: The second
  integral in `\eqref{eqn:Integral_g}` prints limits $\int_{200}^{225} I(t-\rho)(250-\rho)\,
  \mathrm{d}\rho$ instead of $\int_{225}^{250} I(t-\rho)(250-\rho)\,\mathrm{d}\rho$.
  `Papers.arxiv_2511_11246.simG_ne_printed_split` refutes the printed split on $I \equiv 1$,
  and `Papers.arxiv_2511_11246.simG_eq_split` establishes the corrected split over $[200, 225]$
  and $[225, 250]$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology intervalIntegral

namespace Papers.arxiv_2511_11246

/-! ### Discrete $(N_\tau, N_\rho)$ Lag System and Conservation Laws -/

/-- Normalized nonnegative weight vector for a discrete-lag approximation
(`\eqref{system:Discrete}`): $\omega_i \ge 0$ for all $i$ and $\sum_i \omega_i = 1$. -/
def IsDiscreteLagWeights {n : ℕ} (ω : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ ω i) ∧ ∑ i, ω i = 1

theorem isDiscreteLagWeights_def {n : ℕ} (ω : Fin n → ℝ) :
    IsDiscreteLagWeights ω = ((∀ i, 0 ≤ ω i) ∧ ∑ i, ω i = 1) := rfl

@[simp, grind =]
theorem isDiscreteLagWeights_iff {n : ℕ} (ω : Fin n → ℝ) :
    IsDiscreteLagWeights ω ↔ (∀ i, 0 ≤ ω i) ∧ ∑ i, ω i = 1 := Iff.rfl

theorem IsDiscreteLagWeights.nonneg {n : ℕ} {ω : Fin n → ℝ}
    (hω : IsDiscreteLagWeights ω) (i : Fin n) : 0 ≤ ω i := hω.1 i

theorem IsDiscreteLagWeights.sum_eq_one {n : ℕ} {ω : Fin n → ℝ}
    (hω : IsDiscreteLagWeights ω) : ∑ i, ω i = 1 := hω.2

/-- Solution predicate for the discrete $(N_\tau, N_\rho)$ endemic model
(`\eqref{system:Discrete}`): `S` and `I` are continuous on $\mathbb{R}$, `E, RT, RP, D` are
continuous on $[0, \infty)$, and the six discrete-delay differential equations hold on
$(0, \infty)$. -/
def IsDiscreteLagSEIRTRPDEqs {Nτ Nρ : ℕ} (β : ℝ → ℝ)
    (τ ωτ : Fin Nτ → ℝ) (ρ ωρ : Fin Nρ → ℝ) (p γ μ : ℝ)
    (S E I RT RP D : ℝ → ℝ) : Prop :=
  Continuous S ∧ ContinuousOn E (Ici 0) ∧ Continuous I ∧ ContinuousOn RT (Ici 0) ∧
    ContinuousOn RP (Ici 0) ∧ ContinuousOn D (Ici 0) ∧
    ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt S (-β t * I t * S t + p * γ * ∑ i, ωρ i * I (t - ρ i)) t ∧
      HasDerivAt E
        (β t * I t * S t - ∑ j, ωτ j * (β (t - τ j) * I (t - τ j) * S (t - τ j))) t ∧
      HasDerivAt I
        ((∑ j, ωτ j * (β (t - τ j) * I (t - τ j) * S (t - τ j))) - γ * I t - μ * I t) t ∧
      HasDerivAt RT (p * γ * I t - p * γ * ∑ i, ωρ i * I (t - ρ i)) t ∧
      HasDerivAt RP ((1 - p) * γ * I t) t ∧
      HasDerivAt D (μ * I t) t

theorem isDiscreteLagSEIRTRPDEqs_def {Nτ Nρ : ℕ} (β : ℝ → ℝ)
    (τ ωτ : Fin Nτ → ℝ) (ρ ωρ : Fin Nρ → ℝ) (p γ μ : ℝ)
    (S E I RT RP D : ℝ → ℝ) :
    IsDiscreteLagSEIRTRPDEqs β τ ωτ ρ ωρ p γ μ S E I RT RP D =
      (Continuous S ∧ ContinuousOn E (Ici 0) ∧ Continuous I ∧ ContinuousOn RT (Ici 0) ∧
        ContinuousOn RP (Ici 0) ∧ ContinuousOn D (Ici 0) ∧
        ∀ t ∈ Ioi (0 : ℝ),
          HasDerivAt S (-β t * I t * S t + p * γ * ∑ i, ωρ i * I (t - ρ i)) t ∧
          HasDerivAt E
            (β t * I t * S t - ∑ j, ωτ j * (β (t - τ j) * I (t - τ j) * S (t - τ j))) t ∧
          HasDerivAt I
            ((∑ j, ωτ j * (β (t - τ j) * I (t - τ j) * S (t - τ j))) - γ * I t - μ * I t) t ∧
          HasDerivAt RT (p * γ * I t - p * γ * ∑ i, ωρ i * I (t - ρ i)) t ∧
          HasDerivAt RP ((1 - p) * γ * I t) t ∧
          HasDerivAt D (μ * I t) t) := rfl

@[simp, grind =]
theorem isDiscreteLagSEIRTRPDEqs_iff {Nτ Nρ : ℕ} (β : ℝ → ℝ)
    (τ ωτ : Fin Nτ → ℝ) (ρ ωρ : Fin Nρ → ℝ) (p γ μ : ℝ)
    (S E I RT RP D : ℝ → ℝ) :
    IsDiscreteLagSEIRTRPDEqs β τ ωτ ρ ωρ p γ μ S E I RT RP D ↔
      Continuous S ∧ ContinuousOn E (Ici 0) ∧ Continuous I ∧ ContinuousOn RT (Ici 0) ∧
        ContinuousOn RP (Ici 0) ∧ ContinuousOn D (Ici 0) ∧
        ∀ t ∈ Ioi (0 : ℝ),
          HasDerivAt S (-β t * I t * S t + p * γ * ∑ i, ωρ i * I (t - ρ i)) t ∧
          HasDerivAt E
            (β t * I t * S t - ∑ j, ωτ j * (β (t - τ j) * I (t - τ j) * S (t - τ j))) t ∧
          HasDerivAt I
            ((∑ j, ωτ j * (β (t - τ j) * I (t - τ j) * S (t - τ j))) - γ * I t - μ * I t) t ∧
          HasDerivAt RT (p * γ * I t - p * γ * ∑ i, ωρ i * I (t - ρ i)) t ∧
          HasDerivAt RP ((1 - p) * γ * I t) t ∧
          HasDerivAt D (μ * I t) t := Iff.rfl

section DiscretePopulationConservation

variable {Nτ Nρ : ℕ} {β : ℝ → ℝ} {τ ωτ : Fin Nτ → ℝ} {ρ ωρ : Fin Nρ → ℝ}
  {p γ μ : ℝ} {S E I RT RP D : ℝ → ℝ}

/-- Rate of change of the active population $N(t) = S(t) + E(t) + I(t) + R^{\mathrm{T}}(t) +
R^{\mathrm{P}}(t)$ along a solution of the discrete $(N_\tau, N_\rho)$ model:
$\frac{\mathrm{d}N}{\mathrm{d}t}(t) = -\mu I(t)$. -/
theorem IsDiscreteLagSEIRTRPDEqs.hasDerivAt_totalActivePop
    (h : IsDiscreteLagSEIRTRPDEqs β τ ωτ ρ ωρ p γ μ S E I RT RP D)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (totalActivePop S E I RT RP) (-μ * I t) t := by
  obtain ⟨hS, hE, hI, hRT, hRP, _⟩ := h.2.2.2.2.2.2 t ht
  refine ((((hS.add hE).add hI).add hRT).add hRP).congr_deriv ?_
  ring

/-- Conservation of cumulative total population $N(t) + D(t)$ along a solution of the discrete
$(N_\tau, N_\rho)$ model: $\frac{\mathrm{d}}{\mathrm{d}t}(N(t) + D(t)) = 0$ for $t > 0$. -/
theorem IsDiscreteLagSEIRTRPDEqs.hasDerivAt_totalPopWithDeaths
    (h : IsDiscreteLagSEIRTRPDEqs β τ ωτ ρ ωρ p γ μ S E I RT RP D)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (totalPopWithDeaths S E I RT RP D) 0 t := by
  obtain ⟨_, _, _, _, _, hD⟩ := h.2.2.2.2.2.2 t ht
  refine ((IsDiscreteLagSEIRTRPDEqs.hasDerivAt_totalActivePop h ht).add hD).congr_deriv ?_
  ring

/-- Cumulative total population $N(t) + D(t)$ is constant on $[0, \infty)$ for the discrete
$(N_\tau, N_\rho)$ model. -/
theorem IsDiscreteLagSEIRTRPDEqs.totalPopWithDeaths_eq
    (h : IsDiscreteLagSEIRTRPDEqs β τ ωτ ρ ωρ p γ μ S E I RT RP D)
    {t : ℝ} (ht : 0 ≤ t) :
    totalPopWithDeaths S E I RT RP D t = totalPopWithDeaths S E I RT RP D 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  · rcases h with ⟨hSc, hEc, hIc, hRTc, hRPc, hDc, hd⟩
    have hcont : ContinuousOn (totalPopWithDeaths S E I RT RP D) (Ici 0) :=
      ((((hSc.continuousOn.add hEc).add hIc.continuousOn).add hRTc).add hRPc).add hDc
    have hfull : IsDiscreteLagSEIRTRPDEqs β τ ωτ ρ ωρ p γ μ S E I RT RP D :=
      ⟨hSc, hEc, hIc, hRTc, hRPc, hDc, hd⟩
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (totalPopWithDeaths S E I RT RP D)
      (fun _ ↦ 0) ht_pos (hcont.mono Icc_subset_Ici_self)
      (fun s hs ↦ IsDiscreteLagSEIRTRPDEqs.hasDerivAt_totalPopWithDeaths hfull hs.1)
    have hslope : (totalPopWithDeaths S E I RT RP D t -
        totalPopWithDeaths S E I RT RP D 0) / (t - 0) = 0 := hc.symm
    rw [div_eq_zero_iff] at hslope
    rcases hslope with h0 | ht0
    · exact sub_eq_zero.mp h0
    · linarith

end DiscretePopulationConservation

/-! ### Dirac-Measure Representation of Discrete Delay Sums -/

/-- Finite weighted sum of Dirac measures $\nu = \sum_{i} \omega_i \delta_{x_i}$ on $\mathbb{R}$
(`paper.tex` line 1017), reusing the canonical `ProbabilityTheory.finiteDiracMeasure` carrier. -/
noncomputable abbrev weightedDiracMeasure {n : ℕ} (ω x : Fin n → ℝ) : Measure ℝ :=
  ProbabilityTheory.finiteDiracMeasure ω x

/-- Integrating any function against `weightedDiracMeasure ω x` evaluates the finite weighted sum
$\sum_i \omega_i f(x_i)$ when $\omega_i \ge 0$. -/
theorem integral_weightedDiracMeasure {n : ℕ} {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (x : Fin n → ℝ) (f : ℝ → ℝ) :
    ∫ u, f u ∂weightedDiracMeasure ω x = ∑ i, ω i * f (x i) := by
  simpa only [smul_eq_mul] using ProbabilityTheory.integral_finiteDiracMeasure hω x f

/-- Half-line Dirac-measure representation (`paper.tex` lines 1014--1018): when $\omega_i \ge 0$
and $x_i > 0$ for all $i$,
$$\int_{\mathbb{R}_+} f(t - \rho)\,\mathrm{d}\nu(\rho) = \sum_{i} \omega_i f(t - x_i).$$ -/
theorem setIntegral_Ioi_weightedDiracMeasure {n : ℕ} {ω : Fin n → ℝ} (hω : ∀ i, 0 ≤ ω i)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (f : ℝ → ℝ) (t : ℝ) :
    ∫ u in Ioi (0 : ℝ), f (t - u) ∂weightedDiracMeasure ω x =
      ∑ i, ω i * f (t - x i) := by
  rw [← integral_indicator measurableSet_Ioi,
    integral_weightedDiracMeasure hω x ((Ioi (0 : ℝ)).indicator fun u ↦ f (t - u))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Set.indicator_of_mem (hx i)]

/-! ### Simulation Kernels and Discrete Nodes -/

/-- Simulation temporary-immunity kernel $\Phi$ supported on $[200, 250]$ with peak at $225$
(`\eqref{eq:conKernelRho}`). -/
noncomputable def simPhi : ℝ → ℝ := triKernel 200 225 250

/-- Simulation latency kernel $\Psi$ supported on $[5, 15]$ with peak at $10$
(`\eqref{eq:conKernelTau}`). -/
noncomputable def simPsi : ℝ → ℝ := triKernel 5 10 15

theorem simPhi_eq_of_mem_left {ρ : ℝ} (h1 : 200 ≤ ρ) (h2 : ρ ≤ 225) :
    simPhi ρ = (1 / 25 ^ 2) * (ρ - 200) := by
  dsimp only [simPhi]
  rw [triKernel_def]
  have hle : (ρ - 200) / (225 - 200) ≤ (250 - ρ) / (250 - 225) := by linarith
  have hnn : 0 ≤ (ρ - 200) / (225 - 200) := by linarith
  rw [min_eq_left hle, max_eq_right hnn]
  ring

theorem simPhi_eq_of_mem_right {ρ : ℝ} (h1 : 225 ≤ ρ) (h2 : ρ ≤ 250) :
    simPhi ρ = (1 / 25 ^ 2) * (250 - ρ) := by
  dsimp only [simPhi]
  rw [triKernel_def]
  have hle : (250 - ρ) / (250 - 225) ≤ (ρ - 200) / (225 - 200) := by linarith
  have hnn : 0 ≤ (250 - ρ) / (250 - 225) := by linarith
  rw [min_eq_right hle, max_eq_right hnn]
  ring

theorem simPhi_eq_zero_of_notMem {ρ : ℝ} (hρ : ρ ∉ Icc (200 : ℝ) 250) : simPhi ρ = 0 :=
  triKernel_of_notMem (by norm_num) (by norm_num) hρ

theorem isDelayDensityOn_simPhi : IsDelayDensityOn 200 250 simPhi :=
  isDelayDensityOn_triKernel (by norm_num) (by norm_num) (by norm_num)

theorem simPsi_eq_of_mem_left {τ : ℝ} (h1 : 5 ≤ τ) (h2 : τ ≤ 10) :
    simPsi τ = (1 / 25) * (τ - 5) := by
  dsimp only [simPsi]
  rw [triKernel_def]
  have hle : (τ - 5) / (10 - 5) ≤ (15 - τ) / (15 - 10) := by linarith
  have hnn : 0 ≤ (τ - 5) / (10 - 5) := by linarith
  rw [min_eq_left hle, max_eq_right hnn]
  ring

theorem simPsi_eq_of_mem_right {τ : ℝ} (h1 : 10 ≤ τ) (h2 : τ ≤ 15) :
    simPsi τ = (1 / 25) * (15 - τ) := by
  dsimp only [simPsi]
  rw [triKernel_def]
  have hle : (15 - τ) / (15 - 10) ≤ (τ - 5) / (10 - 5) := by linarith
  have hnn : 0 ≤ (15 - τ) / (15 - 10) := by linarith
  rw [min_eq_right hle, max_eq_right hnn]
  ring

theorem simPsi_eq_zero_of_notMem {τ : ℝ} (hτ : τ ∉ Icc (5 : ℝ) 15) : simPsi τ = 0 :=
  triKernel_of_notMem (by norm_num) (by norm_num) hτ

theorem isDelayDensityOn_simPsi : IsDelayDensityOn 5 15 simPsi :=
  isDelayDensityOn_triKernel (by norm_num) (by norm_num) (by norm_num)

/-- Single-lag $(1, 1)$ delay node for $\tau$ (`paper.tex` line 1058). -/
def singleLagTau : Fin 1 → ℝ := fun _ ↦ 10

/-- Single-lag $(1, 1)$ delay node for $\rho$ (`paper.tex` line 1058). -/
def singleLagRho : Fin 1 → ℝ := fun _ ↦ 225

/-- Single-lag $(1, 1)$ weight vector $\omega = (1)$. -/
def singleLagWeights : Fin 1 → ℝ := fun _ ↦ 1

theorem isDiscreteLagWeights_singleLagWeights : IsDiscreteLagWeights singleLagWeights := by
  refine ⟨fun _ ↦ zero_le_one, ?_⟩
  simp [singleLagWeights]

/-- Few-lag $(3, 3)$ latency nodes $\tau_j = 5(j + 1)$ for $j = 0, 1, 2$ (`paper.tex` line 1062). -/
def fewLagTau : Fin 3 → ℝ := fun j ↦ 5 * ((j : ℝ) + 1)

/-- Few-lag $(3, 3)$ immunity nodes $\rho_j = 200 + 10 j$ for $j = 0, 1, 2$
(`paper.tex` line 1062). -/
def fewLagRho : Fin 3 → ℝ := fun j ↦ 200 + 10 * (j : ℝ)

/-- Few-lag $(3, 3)$ weight vector $\frac{1}{4}(1, 2, 1)$ (`paper.tex` line 1063). -/
noncomputable def fewLagWeights : Fin 3 → ℝ := ![1 / 4, 2 / 4, 1 / 4]

theorem isDiscreteLagWeights_fewLagWeights : IsDiscreteLagWeights fewLagWeights := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;> simp [fewLagWeights]; norm_num
  · simp [fewLagWeights, Fin.sum_univ_three]
    norm_num

/-- Multiple-lag $(60, 60)$ latency nodes $\tau_j = 5 + j \cdot 10 / 59$ for $j = 0, \dots, 59$
(`paper.tex` line 1067). -/
noncomputable def multiLagTau : Fin 60 → ℝ := fun j ↦ 5 + (j : ℝ) * 10 / 59

/-- Multiple-lag $(60, 60)$ immunity nodes $\rho_j = 200 + j \cdot 50 / 59$ for $j = 0, \dots, 59$
(`paper.tex` line 1068). -/
noncomputable def multiLagRho : Fin 60 → ℝ := fun j ↦ 200 + (j : ℝ) * 50 / 59

/-- Multiple-lag $(60, 60)$ triangular weight vector
$\frac{1}{930}(1, 2, \dots, 29, 30, 30, 29, \dots, 2, 1)$ (`paper.tex` line 1069). -/
noncomputable def multiLagWeights : Fin 60 → ℝ :=
  fun j ↦ (((min (j : ℕ) (59 - (j : ℕ)) + 1 : ℕ) : ℝ) / 930)

theorem isDiscreteLagWeights_multiLagWeights : IsDiscreteLagWeights multiLagWeights := by
  refine ⟨fun j ↦ by dsimp only [multiLagWeights]; positivity, ?_⟩
  dsimp only [multiLagWeights]
  rw [← Finset.sum_div, div_eq_one_iff_eq (by norm_num)]
  norm_cast

/-! ### Window-Stepping Decomposition and IFR Parameterization -/

/-- Delayed temporary-immunity integral $g(t) = \int_0^\infty I(t - \rho)\Phi(\rho)\,\mathrm{d}\rho$
with the simulation kernel `simPhi` (`\eqref{eqn:Integral_g}`). -/
noncomputable def simG (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ ρ in Ioi (0 : ℝ), I (t - ρ) * simPhi ρ

/-- Delayed infection-force integral
$h(t) = \int_0^\infty \beta(t - \tau) I(t - \tau) S(t - \tau) \Psi(\tau)\,\mathrm{d}\tau$ with the
simulation kernel `simPsi` (`\eqref{eqn:Integral_h}`). -/
noncomputable def simH (β I S : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioi (0 : ℝ), β (t - τ) * I (t - τ) * S (t - τ) * simPsi τ

/-- Corrected piecewise splitting of `simG I t` over $[200, 225]$ and $[225, 250]$
(`\eqref{eqn:Integral_g}`). -/
theorem simG_eq_split {I : ℝ → ℝ} (hI : Continuous I) (t : ℝ) :
    simG I t =
      ((1 / 25 ^ 2) * ∫ ρ in (200 : ℝ)..225, I (t - ρ) * (ρ - 200)) +
      (1 / 25 ^ 2) * ∫ ρ in (225 : ℝ)..250, I (t - ρ) * (250 - ρ) := by
  dsimp only [simG]
  rw [isDelayDensityOn_simPhi.integral_Ioi_mul_eq_intervalIntegral (by norm_num) I t]
  have hi1 : IntervalIntegrable (fun ρ ↦ I (t - ρ) * simPhi ρ) volume 200 225 :=
    isDelayDensityOn_simPhi.intervalIntegrable_mul_comp_sub hI.continuousOn
  have hi2 : IntervalIntegrable (fun ρ ↦ I (t - ρ) * simPhi ρ) volume 225 250 :=
    isDelayDensityOn_simPhi.intervalIntegrable_mul_comp_sub hI.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hcL : EqOn (fun ρ ↦ I (t - ρ) * simPhi ρ)
      (fun ρ ↦ (1 / 25 ^ 2) * (I (t - ρ) * (ρ - 200))) (uIcc 200 225) := by
    intro ρ hρ
    rw [uIcc_of_le (by norm_num)] at hρ
    dsimp only
    rw [simPhi_eq_of_mem_left hρ.1 hρ.2]
    ring
  have hcR : EqOn (fun ρ ↦ I (t - ρ) * simPhi ρ)
      (fun ρ ↦ (1 / 25 ^ 2) * (I (t - ρ) * (250 - ρ))) (uIcc 225 250) := by
    intro ρ hρ
    rw [uIcc_of_le (by norm_num)] at hρ
    dsimp only
    rw [simPhi_eq_of_mem_right hρ.1 hρ.2]
    ring
  rw [intervalIntegral.integral_congr hcL, intervalIntegral.integral_congr hcR,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Counterexample to the printed integration limits in `\eqref{eqn:Integral_g}`
(`arXiv:2511.11246v2`, line 1095): for the constant positive function $I \equiv 1$ and every
$t \in \mathbb{R}$, `simG (fun _ ↦ 1) t = 1`, whereas the printed split with both integrals over
$[200, 225]$ evaluates to $2$. -/
theorem simG_ne_printed_split (t : ℝ) :
    simG (fun _ ↦ 1) t = 1 ∧
      (1 / 25 ^ 2) * (∫ ρ in (200 : ℝ)..225, (1 : ℝ) * (ρ - 200)) +
        (1 / 25 ^ 2) * (∫ ρ in (200 : ℝ)..225, (1 : ℝ) * (250 - ρ)) = 2 ∧
      simG (fun _ ↦ 1) t ≠
        (1 / 25 ^ 2) * (∫ ρ in (200 : ℝ)..225, (1 : ℝ) * (ρ - 200)) +
        (1 / 25 ^ 2) * (∫ ρ in (200 : ℝ)..225, (1 : ℝ) * (250 - ρ)) := by
  have hG : simG (fun _ ↦ 1) t = 1 := by
    dsimp only [simG]
    simpa only [one_mul] using isDelayDensityOn_simPhi.integral_Ioi_eq_one
  have hP : (1 / 25 ^ 2) * (∫ ρ in (200 : ℝ)..225, (1 : ℝ) * (ρ - 200)) +
      (1 / 25 ^ 2) * (∫ ρ in (200 : ℝ)..225, (1 : ℝ) * (250 - ρ)) = 2 := by
    have h1 : ∫ ρ in (200 : ℝ)..225, (1 : ℝ) * (ρ - 200) = 625 / 2 := by
      simp only [one_mul]
      rw [intervalIntegral.integral_sub (f := fun ρ : ℝ ↦ ρ) (g := fun _ ↦ (200 : ℝ))
        (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    have h2 : ∫ ρ in (200 : ℝ)..225, (1 : ℝ) * (250 - ρ) = 1875 / 2 := by
      simp only [one_mul]
      rw [intervalIntegral.integral_sub (f := fun _ ↦ (250 : ℝ)) (g := fun ρ : ℝ ↦ ρ)
        intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_id, smul_eq_mul]
      norm_num
    rw [h1, h2]
    norm_num
  exact ⟨hG, hP, by rw [hG, hP]; norm_num⟩

/-- Piecewise splitting of `simH β I S t` over $[5, 10]$ and $[10, 15]$
(`\eqref{eqn:Integral_h}`). -/
theorem simH_eq_split {β I S : ℝ → ℝ} (hβ : Continuous β) (hI : Continuous I)
    (hS : Continuous S) (t : ℝ) :
    simH β I S t =
      ((1 / 25) * ∫ τ in (5 : ℝ)..10, β (t - τ) * I (t - τ) * S (t - τ) * (τ - 5)) +
      (1 / 25) * ∫ τ in (10 : ℝ)..15, β (t - τ) * I (t - τ) * S (t - τ) * (15 - τ) := by
  dsimp only [simH]
  have hprod : Continuous fun u ↦ β u * I u * S u := (hβ.mul hI).mul hS
  rw [isDelayDensityOn_simPsi.integral_Ioi_mul_eq_intervalIntegral (by norm_num)
    (fun u ↦ β u * I u * S u) t]
  have hi1 : IntervalIntegrable (fun τ ↦ β (t - τ) * I (t - τ) * S (t - τ) * simPsi τ)
      volume 5 10 :=
    isDelayDensityOn_simPsi.intervalIntegrable_mul_comp_sub hprod.continuousOn
  have hi2 : IntervalIntegrable (fun τ ↦ β (t - τ) * I (t - τ) * S (t - τ) * simPsi τ)
      volume 10 15 :=
    isDelayDensityOn_simPsi.intervalIntegrable_mul_comp_sub hprod.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hcL : EqOn (fun τ ↦ β (t - τ) * I (t - τ) * S (t - τ) * simPsi τ)
      (fun τ ↦ (1 / 25) * (β (t - τ) * I (t - τ) * S (t - τ) * (τ - 5))) (uIcc 5 10) := by
    intro τ hτ
    rw [uIcc_of_le (by norm_num)] at hτ
    dsimp only
    rw [simPsi_eq_of_mem_left hτ.1 hτ.2]
    ring
  have hcR : EqOn (fun τ ↦ β (t - τ) * I (t - τ) * S (t - τ) * simPsi τ)
      (fun τ ↦ (1 / 25) * (β (t - τ) * I (t - τ) * S (t - τ) * (15 - τ))) (uIcc 10 15) := by
    intro τ hτ
    rw [uIcc_of_le (by norm_num)] at hτ
    dsimp only
    rw [simPsi_eq_of_mem_right hτ.1 hτ.2]
    ring
  rw [intervalIntegral.integral_congr hcL, intervalIntegral.integral_congr hcR,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Window decoupling for `simG`: on any window $t \le T + 5$, `simG I t`
depends only on the values of `I` on $(-\infty, T]$. -/
theorem simG_congr_window {I₁ I₂ : ℝ → ℝ} {T t : ℝ}
    (hI : EqOn I₁ I₂ (Iic T)) (ht : t ≤ T + 5) :
    simG I₁ t = simG I₂ t := by
  dsimp only [simG]
  congr 1
  ext ρ
  by_cases hρ : ρ ∈ Icc (200 : ℝ) 250
  · have hsub : t - ρ ≤ T := by linarith [hρ.1]
    rw [hI hsub]
  · rw [simPhi_eq_zero_of_notMem hρ, mul_zero, mul_zero]

/-- Window decoupling for `simH`: on any window $t \le T + 5$,
`simH β I S t` depends only on the values of `I` and `S` on $(-\infty, T]$. -/
theorem simH_congr_window (β : ℝ → ℝ) {I₁ I₂ S₁ S₂ : ℝ → ℝ} {T t : ℝ}
    (hI : EqOn I₁ I₂ (Iic T)) (hS : EqOn S₁ S₂ (Iic T)) (ht : t ≤ T + 5) :
    simH β I₁ S₁ t = simH β I₂ S₂ t := by
  dsimp only [simH]
  congr 1
  ext τ
  by_cases hτ : τ ∈ Icc (5 : ℝ) 15
  · have hsub : t - τ ≤ T := by linarith [hτ.1]
    rw [hI hsub, hS hsub]
  · rw [simPsi_eq_zero_of_notMem hτ, mul_zero, mul_zero]

/-- Disease mortality rate $\mu = \frac{\gamma I_{\mathrm{FR}}}{1 - I_{\mathrm{FR}}}$ expressed in
terms of the recovery rate $\gamma$ and the infection fatality risk $I_{\mathrm{FR}}$
(`paper.tex` line 1141). -/
noncomputable def mortalityRateOfIFR (γ ifr : ℝ) : ℝ :=
  γ * ifr / (1 - ifr)

theorem mortalityRateOfIFR_def (γ ifr : ℝ) :
    mortalityRateOfIFR γ ifr = γ * ifr / (1 - ifr) := rfl

theorem mortalityRateOfIFR_nonneg {γ ifr : ℝ} (hγ : 0 ≤ γ) (hifr0 : 0 ≤ ifr) (hifr1 : ifr < 1) :
    0 ≤ mortalityRateOfIFR γ ifr := by
  dsimp only [mortalityRateOfIFR]
  exact div_nonneg (mul_nonneg hγ hifr0) (sub_pos.mpr hifr1).le

theorem mortalityRateOfIFR_ebola :
    mortalityRateOfIFR (1 / 10) (475 / 1000) = 19 / 210 := by
  dsimp only [mortalityRateOfIFR]
  norm_num

/-! ### Midpoint Quadrature Convergence of Discrete Delay Sums (`paper.tex` lines 998--1010) -/

/-- Midpoint node $x_{N, i} = a + \frac{(i + 1/2)(b - a)}{N}$ on $[a, b]$. -/
noncomputable def midpointNode (a b : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  a + ((i : ℝ) + 1 / 2) * (b - a) / N

/-- Midpoint quadrature weight $\omega_{N, i} = \frac{b - a}{N} K(x_{N, i})$ on $[a, b]$. -/
noncomputable def midpointWeight (a b : ℝ) (K : ℝ → ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  ((b - a) / N) * K (midpointNode a b N i)

/-- Midpoint quadrature convergence (`paper.tex` lines 998--1010): for continuous $g$ and $K$ on
$[a, b]$ ($a < b$), the discrete weighted sums $\sum_{i=0}^{N-1} \omega_{N,i} g(x_{N,i})$ converge
to $\int_a^b g(\tau) K(\tau)\,\mathrm{d}\tau$ as $N \to \infty$. -/
theorem tendsto_midpoint_delay_sum {a b : ℝ} (hab : a < b) {g K : ℝ → ℝ}
    (hg : Continuous g) (hK : Continuous K) :
    Tendsto
      (fun N : ℕ ↦ ∑ i : Fin N, midpointWeight a b K N i * g (midpointNode a b N i))
      atTop (𝓝 (∫ τ in a..b, g τ * K τ)) := by
  let F : ℝ → ℝ := fun τ ↦ g τ * K τ
  have hF : Continuous F := hg.mul hK
  have huc : UniformContinuousOn F (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hF.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (b - a)))
    (div_pos hε (mul_pos zero_lt_two (sub_pos.mpr hab)))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one ((le_max_right N₀ 1).trans hN)
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_ne : (N : ℝ) ≠ 0 := hN_real_pos.ne'
  have hN_gt : (b - a) / δ < (N : ℝ) :=
    hN₀.trans_le (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hN))
  have hstep_lt : (b - a) / (N : ℝ) < δ := (div_lt_comm₀ hδ_pos hN_real_pos).mp hN_gt
  let pt : ℕ → ℝ := fun k ↦ a + (k : ℝ) * (b - a) / N
  have hpt_zero : pt 0 = a := by simp [pt]
  have hpt_N : pt N = b := by
    dsimp only [pt]
    field_simp
    ring
  have hpt_mono : ∀ k ≤ N, a ≤ pt k ∧ pt k ≤ b := by
    intro k hk
    have hk_real : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
    have hstep_nn : 0 ≤ (b - a) / (N : ℝ) := div_nonneg (sub_pos.mpr hab).le hN_real_pos.le
    refine ⟨?_, ?_⟩
    · dsimp only [pt]
      have : 0 ≤ (k : ℝ) * (b - a) / N := by positivity
      linarith
    · dsimp only [pt]
      calc a + (k : ℝ) * (b - a) / N
          = a + (k : ℝ) * ((b - a) / N) := by ring
        _ ≤ a + (N : ℝ) * ((b - a) / N) := by gcongr
        _ = b := by field_simp; ring
  have hsum_int : ∫ τ in a..b, F τ =
      ∑ i : Fin N, ∫ τ in (pt i)..(pt ((i : ℕ) + 1)), F τ := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ τ in (pt k)..(pt (k + 1)), F τ),
      intervalIntegral.sum_integral_adjacent_intervals
        (fun k _ ↦ hF.intervalIntegrable _ _), hpt_zero, hpt_N]
  have hsum_disc : (∑ i : Fin N, midpointWeight a b K N i * g (midpointNode a b N i)) =
      ∑ i : Fin N, ∫ τ in (pt i)..(pt ((i : ℕ) + 1)), F (midpointNode a b N i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : pt ((i : ℕ) + 1) - pt i = (b - a) / N := by
      dsimp only [pt]
      push_cast
      ring
    rw [hlen]
    dsimp only [midpointWeight, F]
    ring
  rw [Real.dist_eq, hsum_disc, hsum_int, ← Finset.sum_sub_distrib]
  have hterm_bnd : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      ‖(∫ τ in (pt i)..(pt ((i : ℕ) + 1)), F (midpointNode a b N i)) -
        ∫ τ in (pt i)..(pt ((i : ℕ) + 1)), F τ‖ ≤
        (ε / (2 * (b - a))) * ((b - a) / N) := by
    intro i _
    have hstep_nn : 0 ≤ (b - a) / N := div_nonneg (sub_pos.mpr hab).le hN_real_pos.le
    have hlen : pt ((i : ℕ) + 1) - pt i = (b - a) / N := by
      dsimp only [pt]
      push_cast
      ring
    have hi_le : pt i ≤ pt ((i : ℕ) + 1) := by linarith
    have hmid_sub : midpointNode a b N i - pt i = ((b - a) / N) / 2 := by
      dsimp only [midpointNode, pt]
      ring
    have hmid_mem : midpointNode a b N i ∈ Icc (pt i) (pt ((i : ℕ) + 1)) :=
      ⟨by linarith, by linarith⟩
    have hmid_Icc : midpointNode a b N i ∈ Icc a b :=
      ⟨(hpt_mono i i.2.le).1.trans hmid_mem.1, hmid_mem.2.trans (hpt_mono (i + 1) i.2).2⟩
    rw [← intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume))
      (hF.intervalIntegrable _ _)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun τ ↦ F (midpointNode a b N i) - F τ)
      (g := fun _ ↦ ε / (2 * (b - a))) hi_le
      (ae_of_all _ fun τ hτ ↦ ?_) (intervalIntegrable_const (μ := volume))
    · rw [intervalIntegral.integral_const, smul_eq_mul, hlen, mul_comm] at hnorm
      exact hnorm
    · have hτ_Icc : τ ∈ Icc (pt i) (pt ((i : ℕ) + 1)) := Ioc_subset_Icc_self hτ
      have hτ_ab : τ ∈ Icc a b :=
        ⟨(hpt_mono i i.2.le).1.trans hτ_Icc.1, hτ_Icc.2.trans (hpt_mono (i + 1) i.2).2⟩
      have hdist_τ : dist (midpointNode a b N i) τ < δ := by
        rw [Real.dist_eq, abs_lt]
        refine ⟨by linarith [hmid_mem.1, hτ_Icc.2], by linarith [hmid_mem.2, hτ_Icc.1]⟩
      simpa only [Real.norm_eq_abs, Real.dist_eq] using
        (hδ (midpointNode a b N i) hmid_Icc τ hτ_ab hdist_τ).le
  rw [← Real.norm_eq_abs]
  calc ‖∑ i ∈ (Finset.univ : Finset (Fin N)),
          ((∫ τ in (pt i)..(pt ((i : ℕ) + 1)), F (midpointNode a b N i)) -
            ∫ τ in (pt i)..(pt ((i : ℕ) + 1)), F τ)‖
      ≤ ∑ i ∈ (Finset.univ : Finset (Fin N)),
          ‖(∫ τ in (pt i)..(pt ((i : ℕ) + 1)), F (midpointNode a b N i)) -
            ∫ τ in (pt i)..(pt ((i : ℕ) + 1)), F τ‖ := norm_sum_le Finset.univ _
    _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin N)), (ε / (2 * (b - a))) * ((b - a) / N) :=
        Finset.sum_le_sum hterm_bnd
    _ = (N : ℝ) * ((ε / (2 * (b - a))) * ((b - a) / N)) := by simp
    _ = ε / 2 := by
      have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      field_simp
    _ < ε := half_lt_self hε

/-- Normalized midpoint quadrature weight on $[a, b]$:
$\tilde{\omega}_{N, i} = \omega_{N, i} / \sum_{j=0}^{N-1} \omega_{N, j}$. -/
noncomputable def normalizedMidpointWeight (a b : ℝ) (K : ℝ → ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  midpointWeight a b K N i / ∑ j : Fin N, midpointWeight a b K N j

theorem normalizedMidpointWeight_def (a b : ℝ) (K : ℝ → ℝ) (N : ℕ) (i : Fin N) :
    normalizedMidpointWeight a b K N i =
      midpointWeight a b K N i / ∑ j : Fin N, midpointWeight a b K N j := rfl

private lemma tendsto_sum_midpointWeight {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {K : ℝ → ℝ}
    (hK_cont : Continuous K) (hK : IsDelayDensityOn a b K) :
    Tendsto (fun N : ℕ ↦ ∑ j : Fin N, midpointWeight a b K N j) atTop (𝓝 1) := by
  have h1 := tendsto_midpoint_delay_sum hab (g := fun _ ↦ (1 : ℝ)) continuous_const hK_cont
  have hK_ab : ∫ τ in a..b, (1 : ℝ) * K τ = 1 := by
    rw [← hK.integral_Ioi_mul_eq_intervalIntegral ha (fun _ ↦ 1) 0]
    simpa only [one_mul] using hK.integral_Ioi_eq_one
  simpa only [mul_one, hK_ab] using h1

/-- For any continuous delay density $K$ supported on $[a, b]$ with $0 \le a < b$, the normalized
midpoint weights satisfy `IsDiscreteLagWeights` for all sufficiently large $N$. -/
theorem eventually_isDiscreteLagWeights_normalizedMidpointWeight {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) {K : ℝ → ℝ} (hK_cont : Continuous K) (hK : IsDelayDensityOn a b K) :
    ∀ᶠ N in atTop, IsDiscreteLagWeights (normalizedMidpointWeight a b K N) := by
  have hpos := (tendsto_sum_midpointWeight ha hab hK_cont hK).eventually (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hpos] with N hN
  refine ⟨fun i ↦ ?_, ?_⟩
  · dsimp only [normalizedMidpointWeight, midpointWeight]
    exact div_nonneg (mul_nonneg (div_nonneg (sub_pos.mpr hab).le (Nat.cast_nonneg N))
      (hK.nonneg _)) hN.le
  · dsimp only [normalizedMidpointWeight]
    rw [← Finset.sum_div, div_self hN.ne']

/-- Normalized midpoint quadrature convergence (`paper.tex` lines 998--1010): for a continuous
delay density $K$ on $[a, b]$ ($0 \le a < b$), continuous $g$, and any $t \in \mathbb{R}$, the
normalized discrete delay sums converge to $\int_0^\infty g(t - \tau) K(\tau)\,\mathrm{d}\tau$. -/
theorem tendsto_normalized_midpoint_delay_sum {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {g K : ℝ → ℝ} (hg : Continuous g) (hK_cont : Continuous K) (hK : IsDelayDensityOn a b K)
    (t : ℝ) :
    Tendsto
      (fun N : ℕ ↦ ∑ i : Fin N, normalizedMidpointWeight a b K N i * g (t - midpointNode a b N i))
      atTop (𝓝 (∫ τ in Ioi (0 : ℝ), g (t - τ) * K τ)) := by
  have hnum : Tendsto
      (fun N : ℕ ↦ ∑ i : Fin N, midpointWeight a b K N i * g (t - midpointNode a b N i))
      atTop (𝓝 (∫ τ in Ioi (0 : ℝ), g (t - τ) * K τ)) := by
    rw [hK.integral_Ioi_mul_eq_intervalIntegral ha g t]
    exact tendsto_midpoint_delay_sum hab (hg.comp (continuous_const.sub continuous_id)) hK_cont
  have hdiv : Tendsto
      (fun N : ℕ ↦ (∑ i : Fin N, midpointWeight a b K N i * g (t - midpointNode a b N i)) /
        ∑ j : Fin N, midpointWeight a b K N j)
      atTop (𝓝 (∫ τ in Ioi (0 : ℝ), g (t - τ) * K τ)) := by
    have hraw := hnum.div (tendsto_sum_midpointWeight ha hab hK_cont hK) one_ne_zero
    rw [div_one] at hraw
    exact hraw
  refine hdiv.congr fun N ↦ ?_
  dsimp only [normalizedMidpointWeight]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### Global Existence and Concrete Few-Lag Witness for `IsDiscreteLagSEIRTRPDEqs` -/

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | @insert a s ha ih =>
    have hadd : Continuous fun t ↦ f a t + ∑ i ∈ s, f i t :=
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hadd.congr fun t ↦ (Finset.sum_insert (f := fun i ↦ f i t) ha).symm

private lemma continuous_antideriv {f : ℝ → ℝ} (c : ℝ) (hf : Continuous f) :
    Continuous fun t ↦ c + ∫ s in (0 : ℝ)..t, f s :=
  continuous_const.add <| Differentiable.continuous fun t ↦
    (hf.integral_hasStrictDerivAt 0 t).hasDerivAt.differentiableAt

private noncomputable def solveLinearConstRate (k t₀ y₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-k * (t - t₀)) * (y₀ + ∫ s in t₀..t, Real.exp (k * (s - t₀)) * g s)

private lemma continuous_solveLinearConstRate (k t₀ y₀ : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (solveLinearConstRate k t₀ y₀ g) := by
  have hint : Continuous fun s ↦ Real.exp (k * (s - t₀)) * g s :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul hg
  exact (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
    (continuous_const.add <| Differentiable.continuous fun t ↦
      (hint.integral_hasStrictDerivAt t₀ t).hasDerivAt.differentiableAt)

private lemma hasDerivAt_solveLinearConstRate (k t₀ y₀ : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    (t : ℝ) :
    HasDerivAt (solveLinearConstRate k t₀ y₀ g)
      (g t - k * solveLinearConstRate k t₀ y₀ g t) t := by
  have hint : Continuous fun s ↦ Real.exp (k * (s - t₀)) * g s :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul hg
  have hprim := ((hint.integral_hasStrictDerivAt t₀ t).hasDerivAt).const_add y₀
  have hexp : HasDerivAt (fun r ↦ Real.exp (-k * (r - t₀)))
      (-k * Real.exp (-k * (t - t₀))) t :=
    ((((hasDerivAt_id' t).sub_const t₀).const_mul (-k)).exp).congr_deriv (by ring)
  refine (hexp.mul hprim).congr_deriv ?_
  dsimp only [solveLinearConstRate]
  have hcancel : Real.exp (-k * (t - t₀)) * Real.exp (k * (t - t₀)) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
  linear_combination g t * hcancel

private noncomputable def solveLinearVarRate (a f : ℝ → ℝ) (t₀ y₀ : ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(∫ s in t₀..t, a s)) *
    (y₀ + ∫ s in t₀..t, Real.exp (∫ u in t₀..s, a u) * f s)

private lemma continuous_solveLinearVarRate {a f : ℝ → ℝ} (ha : Continuous a)
    (hf : Continuous f) (t₀ y₀ : ℝ) :
    Continuous (solveLinearVarRate a f t₀ y₀) := by
  have hP : Continuous fun t ↦ ∫ s in t₀..t, a s :=
    Differentiable.continuous fun t ↦
      (ha.integral_hasStrictDerivAt t₀ t).hasDerivAt.differentiableAt
  have hint : Continuous fun s ↦ Real.exp (∫ u in t₀..s, a u) * f s :=
    (Real.continuous_exp.comp hP).mul hf
  exact (Real.continuous_exp.comp hP.neg).mul
    (continuous_const.add <| Differentiable.continuous fun t ↦
      (hint.integral_hasStrictDerivAt t₀ t).hasDerivAt.differentiableAt)

private lemma hasDerivAt_solveLinearVarRate {a f : ℝ → ℝ} (ha : Continuous a)
    (hf : Continuous f) (t₀ y₀ : ℝ) (t : ℝ) :
    HasDerivAt (solveLinearVarRate a f t₀ y₀)
      (-a t * solveLinearVarRate a f t₀ y₀ t + f t) t := by
  have hP : Continuous fun s ↦ ∫ u in t₀..s, a u :=
    Differentiable.continuous fun s ↦
      (ha.integral_hasStrictDerivAt t₀ s).hasDerivAt.differentiableAt
  have hexp : HasDerivAt (fun r ↦ Real.exp (-(∫ s in t₀..r, a s)))
      (-a t * Real.exp (-(∫ s in t₀..t, a s))) t :=
    (((ha.integral_hasStrictDerivAt t₀ t).hasDerivAt.neg).exp).congr_deriv
      (by simp only [Pi.neg_apply]; ring)
  have hint : Continuous fun s ↦ Real.exp (∫ u in t₀..s, a u) * f s :=
    (Real.continuous_exp.comp hP).mul hf
  have hprim := ((hint.integral_hasStrictDerivAt t₀ t).hasDerivAt).const_add y₀
  refine (hexp.mul hprim).congr_deriv ?_
  dsimp only [solveLinearVarRate]
  have hcancel : Real.exp (-(∫ s in t₀..t, a s)) * Real.exp (∫ u in t₀..t, a u) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination f t * hcancel

private lemma hasDerivAt_glue {prev next : ℝ → ℝ} {t₀ t d : ℝ}
    (heq : prev t₀ = next t₀)
    (hprev : t ≤ t₀ → HasDerivAt prev d t) (hnext : t₀ ≤ t → HasDerivAt next d t) :
    HasDerivAt (fun s ↦ if s ≤ t₀ then prev s else next s) d t := by
  rcases lt_trichotomy t t₀ with hlt | hEq | hgt
  · exact (hprev hlt.le).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s (hs : s < t₀) ↦ ite_eq_left hs.le)
  · subst hEq
    have hL : HasDerivWithinAt (fun s ↦ if s ≤ t then prev s else next s) d (Iic t) t :=
      (hprev le_rfl).hasDerivWithinAt.congr (fun s (hs : s ≤ t) ↦ ite_eq_left hs)
        (ite_eq_left le_rfl)
    have hR : HasDerivWithinAt (fun s ↦ if s ≤ t then prev s else next s) d (Ici t) t := by
      refine (hnext le_rfl).hasDerivWithinAt.congr (fun s (hs : t ≤ s) ↦ ?_)
        (by rw [ite_eq_left le_rfl, heq])
      rcases eq_or_lt_of_le hs with rfl | hlt
      · rw [ite_eq_left le_rfl, heq]
      · exact ite_eq_right (not_le.mpr hlt)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
  · exact (hnext hgt.le).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s (hs : t₀ < s) ↦
        ite_eq_right (not_le.mpr hs))

private lemma exists_pos_le_fin {n : ℕ} {f : Fin n → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ f i := by
  cases n with
  | zero => exact ⟨1, zero_lt_one, fun i ↦ Fin.elim0 i⟩
  | succ m =>
    exact ⟨Finset.univ.inf' Finset.univ_nonempty f,
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hf i,
      fun i ↦ Finset.inf'_le f (Finset.mem_univ i)⟩

private def discreteForceI {Nτ : ℕ} (β : ℝ → ℝ) (τ ωτ : Fin Nτ → ℝ)
    (S I : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j, ωτ j * (β (t - τ j) * I (t - τ j) * S (t - τ j))

private def discreteForceS {Nρ : ℕ} (ρ ωρ : Fin Nρ → ℝ) (p γ : ℝ)
    (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  p * γ * ∑ i, ωρ i * I (t - ρ i)

private lemma continuous_discreteForceI {Nτ : ℕ} {β S I : ℝ → ℝ} (τ ωτ : Fin Nτ → ℝ)
    (hβ : Continuous β) (hS : Continuous S) (hI : Continuous I) :
    Continuous (discreteForceI β τ ωτ S I) :=
  continuous_finset_sum_real _ fun _ _ ↦
    continuous_const.mul (((hβ.comp (continuous_id.sub continuous_const)).mul
      (hI.comp (continuous_id.sub continuous_const))).mul
      (hS.comp (continuous_id.sub continuous_const)))

private lemma continuous_discreteForceS {Nρ : ℕ} {I : ℝ → ℝ} (ρ ωρ : Fin Nρ → ℝ)
    (p γ : ℝ) (hI : Continuous I) :
    Continuous (discreteForceS ρ ωρ p γ I) :=
  continuous_const.mul <| continuous_finset_sum_real _ fun _ _ ↦
    continuous_const.mul (hI.comp (continuous_id.sub continuous_const))

private noncomputable def discreteStepSeq {Nτ Nρ : ℕ} (β hS hI : ℝ → ℝ)
    (τ ωτ : Fin Nτ → ℝ) (ρ ωρ : Fin Nρ → ℝ) (p γ μ δ : ℝ) : ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun t ↦ hS (min t 0), fun t ↦ hI (min t 0))
  | k + 1 =>
    let prev := discreteStepSeq β hS hI τ ωτ ρ ωρ p γ μ δ k
    let t₀ := (k : ℝ) * δ
    let u_I := solveLinearConstRate (γ + μ) t₀ (prev.2 t₀)
      (discreteForceI β τ ωτ prev.1 prev.2)
    let I_next := fun t ↦ if t ≤ t₀ then prev.2 t else u_I t
    let u_S := solveLinearVarRate (fun t ↦ β t * I_next t)
      (discreteForceS ρ ωρ p γ prev.2) t₀ (prev.1 t₀)
    (fun t ↦ if t ≤ t₀ then prev.1 t else u_S t, I_next)

private lemma discreteStepSeq_mono {Nτ Nρ : ℕ} {β hS hI : ℝ → ℝ}
    {τ ωτ : Fin Nτ → ℝ} {ρ ωρ : Fin Nρ → ℝ} {p γ μ δ : ℝ}
    {m n : ℕ} (hmn : m ≤ n) {t : ℝ} (ht : t ≤ (m : ℝ) * δ) (hδ : 0 ≤ δ) :
    (discreteStepSeq β hS hI τ ωτ ρ ωρ p γ μ δ n).1 t =
      (discreteStepSeq β hS hI τ ωτ ρ ωρ p γ μ δ m).1 t ∧
    (discreteStepSeq β hS hI τ ωτ ρ ωρ p γ μ δ n).2 t =
      (discreteStepSeq β hS hI τ ωτ ρ ωρ p γ μ δ m).2 t := by
  induction n with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmn; exact ⟨rfl, rfl⟩
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact ⟨rfl, rfl⟩
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      have ht' : t ≤ (n : ℝ) * δ :=
        ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn') hδ)
      have hst : (discreteStepSeq β hS hI τ ωτ ρ ωρ p γ μ δ (n + 1)).1 t =
          (discreteStepSeq β hS hI τ ωτ ρ ωρ p γ μ δ n).1 t ∧
          (discreteStepSeq β hS hI τ ωτ ρ ωρ p γ μ δ (n + 1)).2 t =
          (discreteStepSeq β hS hI τ ωτ ρ ωρ p γ μ δ n).2 t := by
        simp [discreteStepSeq, ht']
      exact ⟨hst.1.trans (ih hmn').1, hst.2.trans (ih hmn').2⟩

private lemma discreteStepSeq_props {Nτ Nρ : ℕ} {β hS hI : ℝ → ℝ}
    {τ ωτ : Fin Nτ → ℝ} {ρ ωρ : Fin Nρ → ℝ} (p γ μ : ℝ) {δ : ℝ}
    (hβ : Continuous β) (hδ : 0 < δ) (hδτ : ∀ j, δ ≤ τ j) (hδρ : ∀ i, δ ≤ ρ i)
    (hhS : ContinuousOn hS (Iic 0)) (hhI : ContinuousOn hI (Iic 0)) (k : ℕ) :
    let st := discreteStepSeq β hS hI τ ωτ ρ ωρ p γ μ δ k
    Continuous st.1 ∧ Continuous st.2 ∧
      (∀ t ≤ 0, st.1 t = hS t ∧ st.2 t = hI t) ∧
      (∀ m, k = m + 1 → ∀ t ∈ Ioc 0 (((m + 1 : ℕ) : ℝ) * δ),
        HasDerivAt st.2 (discreteForceI β τ ωτ st.1 st.2 t - γ * st.2 t - μ * st.2 t) t ∧
        HasDerivAt st.1 (-β t * st.2 t * st.1 t + discreteForceS ρ ωρ p γ st.2 t) t) := by
  induction k with
  | zero =>
    refine ⟨hhS.comp_continuous (continuous_id.min continuous_const) fun t ↦ min_le_right t 0,
      hhI.comp_continuous (continuous_id.min continuous_const) fun t ↦ min_le_right t 0,
      fun t ht ↦ by simp [discreteStepSeq, min_eq_left ht], fun m hm ↦ by omega⟩
  | succ k ih =>
    rcases ih with ⟨hS_c, hI_c, hhist, hderiv⟩
    set prev := discreteStepSeq β hS hI τ ωτ ρ ωρ p γ μ δ k
    set t₀ : ℝ := (k : ℝ) * δ
    set F_I := discreteForceI β τ ωτ prev.1 prev.2
    set u_I := solveLinearConstRate (γ + μ) t₀ (prev.2 t₀) F_I
    set I_next : ℝ → ℝ := fun t ↦ if t ≤ t₀ then prev.2 t else u_I t
    set F_S := discreteForceS ρ ωρ p γ prev.2
    set u_S := solveLinearVarRate (fun t ↦ β t * I_next t) F_S t₀ (prev.1 t₀)
    set S_next : ℝ → ℝ := fun t ↦ if t ≤ t₀ then prev.1 t else u_S t
    have hF_I_c : Continuous F_I := continuous_discreteForceI τ ωτ hβ hS_c hI_c
    have hF_S_c : Continuous F_S := continuous_discreteForceS ρ ωρ p γ hI_c
    have hu_I_at : u_I t₀ = prev.2 t₀ := by simp [u_I, solveLinearConstRate]
    have hI_next_c : Continuous I_next := Continuous.if_le hI_c
      (continuous_solveLinearConstRate _ _ _ hF_I_c) continuous_id continuous_const
      fun t ht ↦ by simp [ht, hu_I_at]
    have ha_c : Continuous fun t ↦ β t * I_next t := hβ.mul hI_next_c
    have hu_S_at : u_S t₀ = prev.1 t₀ := by simp [u_S, solveLinearVarRate]
    have hS_next_c : Continuous S_next := Continuous.if_le hS_c
      (continuous_solveLinearVarRate ha_c hF_S_c _ _) continuous_id continuous_const
      fun t ht ↦ by simp [ht, hu_S_at]
    have hS_prev : ∀ t ≤ t₀, S_next t = prev.1 t := fun t ht ↦ ite_eq_left ht
    have hI_prev : ∀ t ≤ t₀, I_next t = prev.2 t := fun t ht ↦ ite_eq_left ht
    have hI_u : ∀ t, t₀ ≤ t → I_next t = u_I t := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | hgt
      · simp [I_next, hu_I_at]
      · exact ite_eq_right (not_le.mpr hgt)
    have hS_u : ∀ t, t₀ ≤ t → S_next t = u_S t := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | hgt
      · simp [S_next, hu_S_at]
      · exact ite_eq_right (not_le.mpr hgt)
    refine ⟨hS_next_c, hI_next_c, fun t ht ↦ ?_, fun m hm t ht ↦ ?_⟩
    · have ht_le : t ≤ t₀ := ht.trans (mul_nonneg (Nat.cast_nonneg k) hδ.le)
      change S_next t = hS t ∧ I_next t = hI t
      rw [hS_prev t ht_le, hI_prev t ht_le]; exact hhist t ht
    · obtain rfl : k = m := Nat.succ.inj hm
      have hfI : discreteForceI β τ ωτ S_next I_next t = F_I t :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hsub : t - τ j ≤ t₀ := by
            have h2 := ht.2; dsimp only [t₀]; push_cast at h2; linarith [hδτ j]
          rw [hI_prev _ hsub, hS_prev _ hsub]
      have hfS : discreteForceS ρ ωρ p γ I_next t = F_S t :=
        congrArg (p * γ * ·) <| Finset.sum_congr rfl fun i _ ↦ by
          have hsub : t - ρ i ≤ t₀ := by
            have h2 := ht.2; dsimp only [t₀]; push_cast at h2; linarith [hδρ i]
          rw [hI_prev _ hsub]
      refine ⟨?_, ?_⟩
      · change HasDerivAt I_next
          (discreteForceI β τ ωτ S_next I_next t - γ * I_next t - μ * I_next t) t
        rw [hfI]
        refine hasDerivAt_glue hu_I_at.symm (fun hle ↦ ?_) (fun hge ↦ ?_)
        · cases k with
          | zero => simp only [t₀, Nat.cast_zero, zero_mul] at hle; linarith [ht.1]
          | succ m' => rw [hI_prev t hle]; exact (hderiv m' rfl t ⟨ht.1, hle⟩).1
        · rw [hI_u t hge]
          exact (hasDerivAt_solveLinearConstRate (γ + μ) t₀ (prev.2 t₀) hF_I_c t).congr_deriv
            (by ring)
      · change HasDerivAt S_next
          (-β t * I_next t * S_next t + discreteForceS ρ ωρ p γ I_next t) t
        rw [hfS]
        refine hasDerivAt_glue hu_S_at.symm (fun hle ↦ ?_) (fun hge ↦ ?_)
        · cases k with
          | zero => simp only [t₀, Nat.cast_zero, zero_mul] at hle; linarith [ht.1]
          | succ m' => rw [hS_prev t hle, hI_prev t hle]; exact (hderiv m' rfl t ⟨ht.1, hle⟩).2
        · rw [hS_u t hge]
          exact (hasDerivAt_solveLinearVarRate ha_c hF_S_c t₀ (prev.1 t₀) t).congr_deriv (by ring)

/-- Global existence of a solution to the discrete $(N_\tau, N_\rho)$ lag endemic system
(`\eqref{system:Discrete}`) by the method of steps, for any continuous $\beta$, positive discrete
delays $\tau_j, \rho_i > 0$, continuous past history `hS, hI` on $(-\infty, 0]$, and prescribed
initial compartment values `E₀, RT₀, RP₀, D₀` at $t = 0$. -/
theorem exists_discreteLagSEIRTRPDEqs
    {Nτ Nρ : ℕ} {β hS hI : ℝ → ℝ} {τ : Fin Nτ → ℝ} (ωτ : Fin Nτ → ℝ)
    {ρ : Fin Nρ → ℝ} (ωρ : Fin Nρ → ℝ) (p γ μ E₀ RT₀ RP₀ D₀ : ℝ)
    (hβ : Continuous β) (hτ : ∀ j, 0 < τ j) (hρ : ∀ i, 0 < ρ i)
    (hhS : ContinuousOn hS (Iic 0)) (hhI : ContinuousOn hI (Iic 0)) :
    ∃ S E I RT RP D : ℝ → ℝ,
      IsDiscreteLagSEIRTRPDEqs β τ ωτ ρ ωρ p γ μ S E I RT RP D ∧
        EqOn S hS (Iic 0) ∧ EqOn I hI (Iic 0) ∧
        E 0 = E₀ ∧ RT 0 = RT₀ ∧ RP 0 = RP₀ ∧ D 0 = D₀ := by
  obtain ⟨δτ, hδτ_pos, hδτ⟩ := exists_pos_le_fin hτ
  obtain ⟨δρ, hδρ_pos, hδρ⟩ := exists_pos_le_fin hρ
  set δ : ℝ := min δτ δρ
  have hδ : 0 < δ := lt_min hδτ_pos hδρ_pos
  have hδ_τ : ∀ j, δ ≤ τ j := fun j ↦ (min_le_left _ _).trans (hδτ j)
  have hδ_ρ : ∀ i, δ ≤ ρ i := fun i ↦ (min_le_right _ _).trans (hδρ i)
  let seq := discreteStepSeq β hS hI τ ωτ ρ ωρ p γ μ δ
  let idx : ℝ → ℕ := fun t ↦ Nat.floor (max t 0 / δ) + 1
  have hidx_gt : ∀ t : ℝ, t < (idx t : ℝ) * δ := fun t ↦ by
    have hlt : max t 0 / δ < (idx t : ℝ) := by
      simpa only [idx, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (max t 0 / δ)
    exact (le_max_left t 0).trans_lt ((div_lt_iff₀ hδ).mp hlt)
  let S : ℝ → ℝ := fun t ↦ (seq (idx t)).1 t
  let I : ℝ → ℝ := fun t ↦ (seq (idx t)).2 t
  have hagree : ∀ (k : ℕ) {t : ℝ}, t ≤ (k : ℝ) * δ → S t = (seq k).1 t ∧ I t = (seq k).2 t := by
    intro k t htk
    rcases le_total (idx t) k with hle | hle
    · obtain ⟨h1, h2⟩ := discreteStepSeq_mono (β := β) (hS := hS) (hI := hI) (τ := τ) (ωτ := ωτ)
        (ρ := ρ) (ωρ := ωρ) (p := p) (γ := γ) (μ := μ) hle (hidx_gt t).le hδ.le
      exact ⟨h1.symm, h2.symm⟩
    · exact discreteStepSeq_mono hle htk hδ.le
  have hstep := discreteStepSeq_props (β := β) (hS := hS) (hI := hI)
    (τ := τ) (ωτ := ωτ) (ρ := ρ) (ωρ := ωρ) p γ μ hβ hδ hδ_τ hδ_ρ hhS hhI
  have hS_cont : Continuous S := continuous_iff_continuousAt.mpr fun t ↦
    (hstep (idx t)).1.continuousAt.congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Iio_mem_nhds (hidx_gt t)) fun s (hs : s < (idx t : ℝ) * δ) ↦
        (hagree (idx t) hs.le).1
  have hI_cont : Continuous I := continuous_iff_continuousAt.mpr fun t ↦
    (hstep (idx t)).2.1.continuousAt.congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Iio_mem_nhds (hidx_gt t)) fun s (hs : s < (idx t : ℝ) * δ) ↦
        (hagree (idx t) hs.le).2
  have hS_hist : EqOn S hS (Iic 0) := fun t ht ↦
    (hagree 0 (by simpa using ht)).1.trans ((hstep 0).2.2.1 t ht).1
  have hI_hist : EqOn I hI (Iic 0) := fun t ht ↦
    (hagree 0 (by simpa using ht)).2.trans ((hstep 0).2.2.1 t ht).2
  let fE : ℝ → ℝ := fun t ↦ β t * I t * S t - discreteForceI β τ ωτ S I t
  let fRT : ℝ → ℝ := fun t ↦ p * γ * I t - discreteForceS ρ ωρ p γ I t
  let fRP : ℝ → ℝ := fun t ↦ (1 - p) * γ * I t
  let fD : ℝ → ℝ := fun t ↦ μ * I t
  have hfE_c : Continuous fE :=
    ((hβ.mul hI_cont).mul hS_cont).sub (continuous_discreteForceI τ ωτ hβ hS_cont hI_cont)
  have hfRT_c : Continuous fRT :=
    (continuous_const.mul hI_cont).sub (continuous_discreteForceS ρ ωρ p γ hI_cont)
  let E : ℝ → ℝ := fun t ↦ E₀ + ∫ s in (0 : ℝ)..t, fE s
  let RT : ℝ → ℝ := fun t ↦ RT₀ + ∫ s in (0 : ℝ)..t, fRT s
  let RP : ℝ → ℝ := fun t ↦ RP₀ + ∫ s in (0 : ℝ)..t, fRP s
  let D : ℝ → ℝ := fun t ↦ D₀ + ∫ s in (0 : ℝ)..t, fD s
  refine ⟨S, E, I, RT, RP, D,
    ⟨hS_cont, (continuous_antideriv E₀ hfE_c).continuousOn, hI_cont,
      (continuous_antideriv RT₀ hfRT_c).continuousOn,
      (continuous_antideriv RP₀ (continuous_const.mul hI_cont)).continuousOn,
      (continuous_antideriv D₀ (continuous_const.mul hI_cont)).continuousOn, fun t ht ↦ ?_⟩,
    hS_hist, hI_hist, by simp [E], by simp [RT], by simp [RP], by simp [D]⟩
  set m := Nat.floor (max t 0 / δ)
  have htm : t < (((m + 1 : ℕ) : ℝ) * δ) := hidx_gt t
  have hpr := (hstep (m + 1)).2.2.2 m rfl t ⟨ht, htm.le⟩
  have hS_ev : S =ᶠ[𝓝 t] (seq (m + 1)).1 :=
    Filter.eventually_of_mem (Iio_mem_nhds htm) fun s (hs : s < (((m + 1 : ℕ) : ℝ) * δ)) ↦
      (hagree (m + 1) hs.le).1
  have hI_ev : I =ᶠ[𝓝 t] (seq (m + 1)).2 :=
    Filter.eventually_of_mem (Iio_mem_nhds htm) fun s (hs : s < (((m + 1 : ℕ) : ℝ) * δ)) ↦
      (hagree (m + 1) hs.le).2
  have hS_t : S t = (seq (m + 1)).1 t := (hagree (m + 1) htm.le).1
  have hI_t : I t = (seq (m + 1)).2 t := (hagree (m + 1) htm.le).2
  have hfI_eq : discreteForceI β τ ωτ (seq (m + 1)).1 (seq (m + 1)).2 t =
      discreteForceI β τ ωτ S I t :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hsub : t - τ j ≤ (((m + 1 : ℕ) : ℝ) * δ) := by linarith [htm, hτ j]
      rw [(hagree (m + 1) hsub).1, (hagree (m + 1) hsub).2]
  have hfS_eq : discreteForceS ρ ωρ p γ (seq (m + 1)).2 t = discreteForceS ρ ωρ p γ I t :=
    congrArg (p * γ * ·) <| Finset.sum_congr rfl fun i _ ↦ by
      have hsub : t - ρ i ≤ (((m + 1 : ℕ) : ℝ) * δ) := by linarith [htm, hρ i]
      rw [(hagree (m + 1) hsub).2]
  exact ⟨(hpr.2.congr_deriv (by dsimp only [discreteForceS] at hfS_eq ⊢; rw [hI_t, hS_t,
    hfS_eq])).congr_of_eventuallyEq hS_ev,
    (hfE_c.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add E₀,
    (hpr.1.congr_deriv (by dsimp only [discreteForceI] at hfI_eq ⊢; rw [hI_t,
      hfI_eq])).congr_of_eventuallyEq hI_ev,
    (hfRT_c.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add RT₀,
    ((continuous_const.mul hI_cont).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add RP₀,
    ((continuous_const.mul hI_cont).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add D₀⟩

/-- Concrete non-degenerate $(3, 3)$ few-lag witness for `IsDiscreteLagSEIRTRPDEqs` using
`fewLagTau`, `fewLagRho`, `fewLagWeights`, constant contact rate $\beta \equiv 1$, Ebola-scale
mortality rate `mortalityRateOfIFR (1 / 10) (475 / 1000)`, positive constant history $(100, 1)$,
and positive initial compartments. -/
theorem discreteLagSEIRTRPDEqs_fewLag_witness :
    IsDiscreteLagWeights fewLagWeights ∧
      ∃ S E I RT RP D : ℝ → ℝ,
        IsDiscreteLagSEIRTRPDEqs (fun _ ↦ 1) fewLagTau fewLagWeights fewLagRho fewLagWeights
          (9 / 10) (1 / 10) (mortalityRateOfIFR (1 / 10) (475 / 1000)) S E I RT RP D ∧
        HasSEIRTRPDHistory 100 1 S I ∧
        E 0 = 150 ∧ RT 0 = 10 ∧ RP 0 = 1 ∧ D 0 = 0 := by
  have hτ : ∀ j : Fin 3, 0 < fewLagTau j := fun j ↦ by dsimp only [fewLagTau]; positivity
  have hρ : ∀ i : Fin 3, 0 < fewLagRho i := fun i ↦ by dsimp only [fewLagRho]; positivity
  obtain ⟨S, E, I, RT, RP, D, hEqs, hS, hI, hE0, hRT0, hRP0, hD0⟩ :=
    exists_discreteLagSEIRTRPDEqs fewLagWeights fewLagWeights
      (9 / 10) (1 / 10) (mortalityRateOfIFR (1 / 10) (475 / 1000)) 150 10 1 0
      continuous_const hτ hρ continuousOn_const continuousOn_const
  exact ⟨isDiscreteLagWeights_fewLagWeights,
    S, E, I, RT, RP, D, hEqs, ⟨hS, hI⟩, hE0, hRT0, hRP0, hD0⟩

end Papers.arxiv_2511_11246

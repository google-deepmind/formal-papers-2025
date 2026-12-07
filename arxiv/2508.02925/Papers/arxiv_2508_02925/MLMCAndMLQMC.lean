module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joakim Beck, Yang Liu, Erik von Schwerin,
   Raúl Tempone, "Goal-Oriented Adaptive Finite Element Multilevel Quasi-Monte Carlo",
   arXiv:2508.02925, https://arxiv.org/abs/2508.02925. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.Multilevel
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.NiederreiterSobol
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.RandomShift
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.ScrambledNet.WalshParseval
public import PaperLib.Probability.MonteCarlo.Multilevel.Complexity

/-!
# Multilevel Monte Carlo and Multilevel Quasi-Monte Carlo Estimators for Lognormal RPDEs

This module formalizes Section 3 of Beck, Liu, von Schwerin, and Tempone, *Goal-Oriented Adaptive
Finite Element Multilevel Quasi-Monte Carlo* (`arXiv:2508.02925`), applying the asymptotic MLMC
complexity theory (`PaperLib.Probability.MonteCarlo.Multilevel.Complexity`) and MLQMC
Hölder-optimal allocation and KSSSU complexity theory
(`PaperLib.NumericalAnalysis.QuasiMonteCarlo.Multilevel`) to the $y_1$-marginalized lognormal
elliptic PDE hierarchy:

1. **Reduced level quantities of interest** (`reducedLevelQoI`, `reducedLevelDiff`):
   for a hierarchy of discrete finite element approximations $u_k(\mathbf{y})$ with $y_1$-factored
   quantities of interest $\tilde{Q}_k(\mathbf{y}_{-1}) = Q_k(u_k(0, \mathbf{y}_{-1}))$, defines
   $\Delta \tilde{Q}_0 = \tilde{Q}_0$ and $\Delta \tilde{Q}_k = \tilde{Q}_k - \tilde{Q}_{k-1}$
   ($k \ge 1$).
2. **Adaptive MLMC estimator and three-regime complexity** (`rpdeMLMCEstimator`,
   `rpdeMLMCEstimator_complexity_and_mse`): establishes $\mathrm{MSE} \le \mathrm{TOL}^2$ and the
   three-regime Giles work bounds ($\mathcal{O}(\mathrm{TOL}^{-2})$,
   $\mathcal{O}(\mathrm{TOL}^{-2}(\log \mathrm{TOL}^{-1})^2)$, and
   $\mathcal{O}(\mathrm{TOL}^{-2(1 + (\chi - \beta)/(2\alpha))})$) under Assumption 1.
3. **Level-wise RQMC and scrambled Sobol' estimators** (`sobolPrefixNet`,
   `isTMSNet_sobolPrefixNet`, `rpdeGeneralRQMCLevelEstimator`, `rpdeRQMCLevelEstimator`,
   `rpdeScrambledSobolLevelEstimator`, `rpdeGeneralMLQMCEstimator`, `rpdeMLQMCEstimator`,
   `rpdeScrambledSobolMLQMCEstimator`): covers both general randomized point sets (such as
   randomly shifted point sets) and Owen-scrambled Niederreiter--Sobol' $(t, m, s)$-nets,
   establishing unbiasedness, $1 / R$ variance scaling, $(t, m, s)$-net variance bounds, and
   MLQMC MSE control.
4. **Bundled three-regime MLQMC MSE and complexity theorems and sharpness**
   (`rpdeGeneralMLQMCEstimator_complexity_and_mse`, `rpdeMLQMCEstimator_complexity_and_mse`,
   `rpdeScrambledSobolMLQMCEstimator_complexity_and_mse`, `rpdeMLQMCEstimator_complexity`,
   `rpdeMLQMC_weak_alpha_counterexample`): proves $\mathrm{MSE} < \mathrm{TOL}^2$ jointly with the
   three KSSSU asymptotic complexity regimes ($\mathcal{O}(\mathrm{TOL}^{-2/\lambda})$,
   $\mathcal{O}(\mathrm{TOL}^{-2/\lambda}(\log \mathrm{TOL}^{-1})^{1/\lambda + 1})$, and
   $\mathcal{O}(\mathrm{TOL}^{-2/\lambda - (\lambda\chi - \beta)/(\alpha\lambda)})$) under
   Assumption 2 for general, randomly shifted, and dyadic scrambled Sobol' MLQMC estimators, and
   shows that the weaker Monte Carlo condition $\alpha \ge \frac{1}{2}\min(\beta, \chi)$ is
   insufficient for $\mathcal{O}(\mathrm{TOL}^{-2/\lambda})$.

## Main declarations

- `Papers.arxiv_2508_02925.reducedLevelQoI`,
  `Papers.arxiv_2508_02925.reducedLevelDiff`,
  `Papers.arxiv_2508_02925.rpdeMLMCEstimator`,
  `Papers.arxiv_2508_02925.rpdeMLMCEstimator_complexity_and_mse`
- `Papers.arxiv_2508_02925.sobolPrefixNet`,
  `Papers.arxiv_2508_02925.isTMSNet_sobolPrefixNet`,
  `Papers.arxiv_2508_02925.rpdeGeneralRQMCLevelEstimator`,
  `Papers.arxiv_2508_02925.rpdeRQMCLevelEstimator`,
  `Papers.arxiv_2508_02925.rpdeScrambledSobolLevelEstimator`,
  `Papers.arxiv_2508_02925.integral_rpdeScrambledSobolLevelEstimator_eq`,
  `Papers.arxiv_2508_02925.rpdeGeneralMLQMCEstimator`,
  `Papers.arxiv_2508_02925.rpdeMLQMCEstimator`,
  `Papers.arxiv_2508_02925.rpdeScrambledSobolMLQMCEstimator`,
  `Papers.arxiv_2508_02925.rpdeGeneralMLQMCEstimator_complexity_and_mse`,
  `Papers.arxiv_2508_02925.rpdeMLQMCEstimator_complexity_and_mse`,
  `Papers.arxiv_2508_02925.rpdeScrambledSobolMLQMCEstimator_complexity_and_mse`,
  `Papers.arxiv_2508_02925.rpdeMLQMCEstimator_complexity`,
  `Papers.arxiv_2508_02925.rpdeMLQMC_weak_alpha_counterexample`

## Source correspondence

- `problem_MLQMC.tex`: Section 3 (Assumption 1, Assumption 2, and Eqs. (9), (14)--(16), (20), (26),
  and (32)).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2508_02925

/-! ### Multilevel Monte Carlo Estimator for the $y_1$-Marginalized RPDE -/

section RPDE_MLMC

/-- The $y_1$-marginalized level-$k$ finite element quantity of interest
$\tilde{Q}_k(\mathbf{y}_{-1}) = Q_k(u_k(0, \mathbf{y}_{-1}))$. -/
@[expose]
def reducedLevelQoI {s : ℕ} {V : ℕ → Type*} (Q : ∀ k : ℕ, V k → ℝ)
    (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k) (k : ℕ) (yRest : Fin s → ℝ) : ℝ :=
  Q k (u k (Fin.cons 0 yRest))

/-- Defining formula for `reducedLevelQoI`. -/
lemma reducedLevelQoI_def {s : ℕ} {V : ℕ → Type*} (Q : ∀ k : ℕ, V k → ℝ)
    (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k) (k : ℕ) (yRest : Fin s → ℝ) :
    reducedLevelQoI Q u k yRest = Q k (u k (Fin.cons 0 yRest)) := rfl

/-- Multilevel difference $\Delta \tilde{Q}_k(\mathbf{y}_{-1})$ equal to $\tilde{Q}_0$ at $k = 0$
and $\tilde{Q}_k - \tilde{Q}_{k-1}$ for $k \ge 1$. -/
@[expose]
def reducedLevelDiff {s : ℕ} {V : ℕ → Type*} (Q : ∀ k : ℕ, V k → ℝ)
    (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k) (k : ℕ) (yRest : Fin s → ℝ) : ℝ :=
  mlmcLevelDiff (reducedLevelQoI Q u) k yRest

/-- At $k = 0$, `reducedLevelDiff` reduces to $\tilde{Q}_0$. -/
@[simp]
lemma reducedLevelDiff_zero {s : ℕ} {V : ℕ → Type*} (Q : ∀ k : ℕ, V k → ℝ)
    (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k) (yRest : Fin s → ℝ) :
    reducedLevelDiff Q u 0 yRest = reducedLevelQoI Q u 0 yRest := rfl

/-- At $k + 1$, `reducedLevelDiff` equals $\tilde{Q}_{k+1} - \tilde{Q}_k$. -/
@[simp]
lemma reducedLevelDiff_succ {s : ℕ} {V : ℕ → Type*} (Q : ∀ k : ℕ, V k → ℝ)
    (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k) (k : ℕ) (yRest : Fin s → ℝ) :
    reducedLevelDiff Q u (k + 1) yRest =
      reducedLevelQoI Q u (k + 1) yRest - reducedLevelQoI Q u k yRest := rfl

/-- The $(K + 1)$-level MLMC estimator $\widehat{Q}_{\mathrm{MLMC}}$ for $\mathbb{E}[\tilde{Q}]$
evaluated on i.i.d.\ sample trajectories $Y_{k, i}(\omega) =
\Delta \tilde{Q}_k(\mathbf{y}_{-1}(\omega_{i, k}))$. -/
def rpdeMLMCEstimator {Ω : Type*} {s : ℕ} {V : ℕ → Type*}
    (Q : ∀ k : ℕ, V k → ℝ) (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k)
    (K : ℕ) (N : ℕ → ℕ) (sample : ℕ → ℕ → Ω → Fin s → ℝ) (ω : Ω) : ℝ :=
  randomMLMCEstimator (K + 1) N
    (fun k i ω' ↦ reducedLevelDiff Q u k (sample k i ω')) ω

/-- **Giles Three-Regime MLMC Complexity and MSE Theorem for the Adaptive RPDE Hierarchy**
(Assumption 1 and Eq. (16)): under exponential bias decay $|B_k| \le c_1 2^{-\alpha k}$,
variance decay $V_k \le c_2 2^{-\beta k}$, and cost growth $0 \le C_k \le c_3 2^{\chi k}$ with
$\alpha, \chi > 0$ and $\alpha \ge \frac{1}{2}\min(\beta, \chi)$, choosing
$L = \mathrm{gilesLevelCount}(\alpha, c_1, \mathrm{tol})$ and
$m_k = \mathrm{gilesEnvelopeSampleCount}(\alpha, \beta, \chi, c_1, c_2, c_3, \mathrm{tol}, k)$
achieves $\mathrm{MSE}(\widehat{Q}_{\mathrm{MLMC}}, \mathbb{E}[\tilde{Q}]) < \mathrm{tol}^2$
within the three-regime asymptotic work bounds $\mathcal{O}(\mathrm{TOL}^{-2})$,
$\mathcal{O}(\mathrm{TOL}^{-2}(\log \mathrm{TOL}^{-1})^2)$, and
$\mathcal{O}(\mathrm{TOL}^{-(2 + (\chi - \beta)/\alpha)})$. -/
theorem rpdeMLMCEstimator_complexity_and_mse
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : ℕ} {V : ℕ → Type*} (Q : ∀ k : ℕ, V k → ℝ)
    (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k) (qTarget : (Fin s → ℝ) → ℝ)
    {α β χ c₁ c₂ c₃ : ℝ} {Var Cost : ℕ → ℝ}
    (hα : 0 < α) (hχ : 0 < χ) (hα_min : min β χ / 2 ≤ α)
    (hB : ∀ ℓ : ℕ,
      |∫ yRest, (reducedLevelQoI Q u ℓ yRest - qTarget yRest) ∂QMC.stdGaussianPi s| ≤
        c₁ * (2 : ℝ) ^ (-α * (ℓ : ℝ)))
    (hV : ∀ ℓ : ℕ, Var ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)))
    (hC : ∀ ℓ : ℕ, 0 ≤ Cost ℓ ∧ Cost ℓ ≤ c₃ * (2 : ℝ) ^ (χ * (ℓ : ℝ))) :
    (∀ tol : ℝ, 0 < tol → ∀ sample : ℕ → ℕ → Ω → Fin s → ℝ,
      (∀ ℓ ≤ gilesLevelCount α c₁ tol,
        Integrable (reducedLevelQoI Q u ℓ) (QMC.stdGaussianPi s)) →
      Integrable qTarget (QMC.stdGaussianPi s) →
      (∀ ℓ ≤ gilesLevelCount α c₁ tol,
        ∀ i < gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ,
          MemLp (fun ω ↦ reducedLevelDiff Q u ℓ (sample ℓ i ω)) 2 μ) →
      (↑((range (gilesLevelCount α c₁ tol + 1)).sigma
        (fun ℓ ↦ range (gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ))) :
          Set (Σ _ : ℕ, ℕ)).Pairwise
        (fun p q ↦ IndepFun (fun ω ↦ reducedLevelDiff Q u p.1 (sample p.1 p.2 ω))
          (fun ω ↦ reducedLevelDiff Q u q.1 (sample q.1 q.2 ω)) μ) →
      (∀ ℓ ≤ gilesLevelCount α c₁ tol,
        ∀ i < gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ,
          ∫ ω, reducedLevelDiff Q u ℓ (sample ℓ i ω) ∂μ =
            ∫ yRest, reducedLevelDiff Q u ℓ yRest ∂QMC.stdGaussianPi s) →
      (∀ ℓ ≤ gilesLevelCount α c₁ tol,
        ∀ i < gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ,
          variance (fun ω ↦ reducedLevelDiff Q u ℓ (sample ℓ i ω)) μ = Var ℓ) →
      meanSquaredError
        (rpdeMLMCEstimator Q u (gilesLevelCount α c₁ tol)
          (gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol) sample)
        (∫ yRest, qTarget yRest ∂QMC.stdGaussianPi s) μ < tol ^ 2) ∧
    (χ < β → ∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (Real.exp (-1)),
      mlmcTotalCost (gilesLevelCount α c₁ tol + 1)
        (fun ℓ ↦ (gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ : ℝ))
        Cost ≤ C₀ * tol ^ (-2 : ℝ)) ∧
    (β = χ → ∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (Real.exp (-1)),
      mlmcTotalCost (gilesLevelCount α c₁ tol + 1)
        (fun ℓ ↦ (gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ : ℝ))
        Cost ≤ C₀ * tol ^ (-2 : ℝ) * (Real.log (tol⁻¹)) ^ 2) ∧
    (β < χ → ∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (Real.exp (-1)),
      mlmcTotalCost (gilesLevelCount α c₁ tol + 1)
        (fun ℓ ↦ (gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ : ℝ))
        Cost ≤ C₀ * tol ^ (-(2 + (χ - β) / α))) := by
  obtain ⟨c₄, hc₄_pos, hcost⟩ :=
    exists_mlmcTotalCost_gilesEnvelopeSampleCount_le hα hχ hα_min c₁ c₂ c₃
  refine ⟨fun tol htol sample hintQ hintT hmem hindep hmean hvar ↦ ?_,
    fun hlt ↦ ⟨c₄, hc₄_pos, fun tol htol ↦ ?_⟩,
    fun heq ↦ ⟨c₄, hc₄_pos, fun tol htol ↦ ?_⟩,
    fun hgt ↦ ⟨c₄, hc₄_pos, fun tol htol ↦ ?_⟩⟩
  · let qHatC : ℕ → Ω → ℝ :=
      fun ℓ _ ↦ ∫ yRest, reducedLevelQoI Q u ℓ yRest ∂QMC.stdGaussianPi s
    let qTargetC : Ω → ℝ := fun _ ↦ ∫ yRest, qTarget yRest ∂QMC.stdGaussianPi s
    have hmeanC :
        ∀ ℓ ≤ gilesLevelCount α c₁ tol,
          ∀ i < gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ,
            ∫ ω, reducedLevelDiff Q u ℓ (sample ℓ i ω) ∂μ =
              ∫ ω, mlmcLevelDiff qHatC ℓ ω ∂μ := fun ℓ hℓ i hi ↦ by
      rw [hmean ℓ hℓ i hi]
      cases ℓ with
      | zero => simp [qHatC]
      | succ m =>
        simp only [qHatC, mlmcLevelDiff_succ, reducedLevelDiff_succ, integral_const, Measure.real,
          measure_univ, ENNReal.toReal_one, one_smul]
        exact integral_sub (hintQ (m + 1) hℓ) (hintQ m (Nat.le_of_succ_le hℓ))
    have hbiasC :
        |∫ ω, (qHatC (gilesLevelCount α c₁ tol) ω - qTargetC ω) ∂μ| ≤
          c₁ * (2 : ℝ) ^ (-α * (gilesLevelCount α c₁ tol : ℝ)) := by
      simp only [qHatC, qTargetC, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
        one_smul]
      rw [← integral_sub (hintQ (gilesLevelCount α c₁ tol) le_rfl) hintT]
      exact hB (gilesLevelCount α c₁ tol)
    have hmse := meanSquaredError_randomMLMCEstimator_gilesEnvelopeSampleCount_lt
      hα htol (integrable_const _) (fun _ _ ↦ integrable_const _)
      hmem hindep hmeanC hvar (fun ℓ _ ↦ hV ℓ) hbiasC
    simpa [rpdeMLMCEstimator, qTargetC] using hmse
  · calc mlmcTotalCost (gilesLevelCount α c₁ tol + 1)
          (fun ℓ ↦ (gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ : ℝ)) Cost
        ≤ c₄ * gilesCostFactor α β χ tol := hcost tol htol Cost (fun ℓ _ ↦ hC ℓ)
      _ = c₄ * tol ^ (-2 : ℝ) := by rw [gilesCostFactor_of_lt α hlt tol]
  · calc mlmcTotalCost (gilesLevelCount α c₁ tol + 1)
          (fun ℓ ↦ (gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ : ℝ)) Cost
        ≤ c₄ * gilesCostFactor α β χ tol := hcost tol htol Cost (fun ℓ _ ↦ hC ℓ)
      _ = c₄ * tol ^ (-2 : ℝ) * (Real.log (tol⁻¹)) ^ 2 := by
          rw [gilesCostFactor_of_eq α heq tol, Real.log_inv, neg_sq]
          ring
  · calc mlmcTotalCost (gilesLevelCount α c₁ tol + 1)
          (fun ℓ ↦ (gilesEnvelopeSampleCount α β χ c₁ c₂ c₃ tol ℓ : ℝ)) Cost
        ≤ c₄ * gilesCostFactor α β χ tol := hcost tol htol Cost (fun ℓ _ ↦ hC ℓ)
      _ = c₄ * tol ^ (-(2 + (χ - β) / α)) := by rw [gilesCostFactor_of_gt α hgt tol]

end RPDE_MLMC

/-! ### Level-Wise RQMC and MLQMC Estimators and KSSSU Complexity -/

section RPDE_MLQMC

/-- Level-$k$ $R$-replicate randomly shifted QMC estimator
$\frac{1}{R}\sum_{r=0}^{R-1} I_{N_k}(\Delta \tilde{Q}_k; \bm{\Delta}_r^k)$ mapped to
$\mathbb{R}^s$ via the standard Gaussian inverse CDF $\Phi^{-1}$. -/
@[expose]
def rpdeRQMCLevelEstimator {s : ℕ} (f : (Fin s → ℝ) → ℝ) (R N : ℕ)
    (pts : ℕ → ℕ → Fin s → ℝ) (shifts : ℕ → Fin s → ℝ) : ℝ :=
  QMC.rqmcEstimate R N pts shifts (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t))

/-- Defining formula for `rpdeRQMCLevelEstimator`. -/
lemma rpdeRQMCLevelEstimator_def {s : ℕ} (f : (Fin s → ℝ) → ℝ) (R N : ℕ)
    (pts : ℕ → ℕ → Fin s → ℝ) (shifts : ℕ → Fin s → ℝ) :
    rpdeRQMCLevelEstimator f R N pts shifts =
      QMC.rqmcEstimate R N pts shifts (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) := rfl

/-- Unbiasedness of `rpdeRQMCLevelEstimator` with respect to the $s$-dimensional standard
Gaussian measure `QMC.stdGaussianPi s`. -/
theorem integral_rpdeRQMCLevelEstimator_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s R N : ℕ} (hR : 0 < R) (hN : 0 < N) (pts : ℕ → ℕ → Fin s → ℝ)
    (shifts : ℕ → Ω → Fin s → ℝ)
    (hshifts : ∀ r ∈ Finset.range R, HasLaw (shifts r) (volume.restrict (QMC.unitCube s)) P)
    {f : (Fin s → ℝ) → ℝ} (hf : Integrable f (QMC.stdGaussianPi s)) :
    ∫ ω, rpdeRQMCLevelEstimator f R N pts (fun r ↦ shifts r ω) ∂P =
      ∫ yRest, f yRest ∂QMC.stdGaussianPi s := by
  have hmp := QMC.measurePreserving_gaussianQuantileVec (fun _ : Fin s ↦ 1)
  rw [QMC.gaussianProposalPi_ones] at hmp
  have hf_cube : IntegrableOn (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
      (QMC.unitCube s) volume :=
    hmp.integrable_comp_of_integrable hf
  simp only [rpdeRQMCLevelEstimator_def]
  rw [QMC.integral_rqmcEstimate_eq hR hN pts shifts hshifts hf_cube,
    ← QMC.gaussianProposalPi_ones s,
    QMC.integral_gaussianProposalPi_eq_unitCube (fun _ : Fin s ↦ 1)
      (by rw [QMC.gaussianProposalPi_ones]; exact hf.aestronglyMeasurable)]

/-- Independent-replication $1 / R$ variance scaling for `rpdeRQMCLevelEstimator`. -/
theorem variance_rpdeRQMCLevelEstimator_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s R N : ℕ} (hR : 0 < R) (pts : ℕ → ℕ → Fin s → ℝ)
    (shifts : ℕ → Ω → Fin s → ℝ)
    {f : (Fin s → ℝ) → ℝ}
    (hindep : iIndepFun
      (fun r ω ↦ QMC.qmcEstimate N (fun i ↦ QMC.unitCubeShift (pts r i) (shifts r ω))
        (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) P)
    (hmem : ∀ r ∈ Finset.range R,
      MemLp (fun ω ↦ QMC.qmcEstimate N (fun i ↦ QMC.unitCubeShift (pts r i) (shifts r ω))
        (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) 2 P)
    {v : ℝ}
    (hvar : ∀ r ∈ Finset.range R,
      variance (fun ω ↦ QMC.qmcEstimate N (fun i ↦ QMC.unitCubeShift (pts r i) (shifts r ω))
        (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) P = v) :
    variance (fun ω ↦ rpdeRQMCLevelEstimator f R N pts (fun r ↦ shifts r ω)) P = v / R :=
  QMC.variance_rqmcEstimate_eq hR pts shifts hindep hmem hvar

/-- The $(K + 1)$-level MLQMC estimator $\widehat{Q}_{\mathrm{MLQMC}}$ on the $y_1$-marginalized
RPDE hierarchy. -/
@[expose]
def rpdeMLQMCEstimator {Ω : Type*} {s : ℕ} {V : ℕ → Type*}
    (Q : ∀ k : ℕ, V k → ℝ) (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k)
    (K R : ℕ) (N : ℕ → ℕ) (pts : ℕ → ℕ → ℕ → Fin s → ℝ)
    (shifts : ℕ → ℕ → Ω → Fin s → ℝ) (ω : Ω) : ℝ :=
  QMC.mlqmcEstimate (K + 1) R fun k r ↦
    QMC.qmcEstimate (N k) (fun i ↦ QMC.unitCubeShift (pts k r i) (shifts k r ω))
      (fun t ↦ reducedLevelDiff Q u k (QMC.gaussianQuantileVec (fun _ ↦ 1) t))

/-- Mean squared error bound for `rpdeMLQMCEstimator`: when each level's $R$ replicates are
independent and unbiased for $\mathbb{E}[\Delta \tilde{Q}_k]$ with single-replicate RQMC variance
bounded by $V_k^Q / N_k^\lambda$, the estimator MSE is bounded by
$R^{-1} \sum_{k=0}^K V_k^Q / N_k^\lambda + (\mathbb{E}[\tilde{Q}_K - \tilde{Q}])^2$. -/
theorem meanSquaredError_rpdeMLQMCEstimator_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s K R : ℕ} (hR : 1 ≤ R) {V : ℕ → Type*}
    (Q : ∀ k : ℕ, V k → ℝ) (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k)
    (qTarget : (Fin s → ℝ) → ℝ)
    {N : ℕ → ℕ} {pts : ℕ → ℕ → ℕ → Fin s → ℝ} {shifts : ℕ → ℕ → Ω → Fin s → ℝ}
    (hintQ : ∀ k < K + 1, Integrable (reducedLevelQoI Q u k) (QMC.stdGaussianPi s))
    (hintTarget : Integrable qTarget (QMC.stdGaussianPi s))
    (hmem : ∀ k < K + 1, ∀ r < R,
      MemLp (fun ω ↦ QMC.qmcEstimate (N k) (fun i ↦ QMC.unitCubeShift (pts k r i) (shifts k r ω))
        (fun t ↦ reducedLevelDiff Q u k (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) 2 P)
    (hindep : (↑(range (K + 1) ×ˢ range R) : Set (ℕ × ℕ)).Pairwise
      (fun p q ↦ IndepFun
        (fun ω ↦ QMC.qmcEstimate (N p.1) (fun i ↦ QMC.unitCubeShift (pts p.1 p.2 i)
          (shifts p.1 p.2 ω))
          (fun t ↦ reducedLevelDiff Q u p.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t)))
        (fun ω ↦ QMC.qmcEstimate (N q.1) (fun i ↦ QMC.unitCubeShift (pts q.1 q.2 i)
          (shifts q.1 q.2 ω))
          (fun t ↦ reducedLevelDiff Q u q.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) P))
    (hmean : ∀ k < K + 1, ∀ r < R,
      ∫ ω, QMC.qmcEstimate (N k) (fun i ↦ QMC.unitCubeShift (pts k r i) (shifts k r ω))
        (fun t ↦ reducedLevelDiff Q u k (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ∂P =
        ∫ yRest, reducedLevelDiff Q u k yRest ∂QMC.stdGaussianPi s)
    {lam : ℝ} {VQ : ℕ → ℝ}
    (hvar : ∀ k < K + 1, ∀ r < R,
      variance (fun ω ↦ QMC.qmcEstimate (N k) (fun i ↦ QMC.unitCubeShift (pts k r i)
        (shifts k r ω))
        (fun t ↦ reducedLevelDiff Q u k (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) P ≤
        VQ k / (N k : ℝ) ^ lam) :
    meanSquaredError (rpdeMLQMCEstimator Q u K R N pts shifts)
      (∫ yRest, qTarget yRest ∂QMC.stdGaussianPi s) P ≤
      QMC.mlqmcLambdaVariance (K + 1) R lam (fun k ↦ (N k : ℝ)) VQ +
        (∫ yRest, (reducedLevelQoI Q u K yRest - qTarget yRest) ∂QMC.stdGaussianPi s) ^ 2 := by
  let qHatC : ℕ → Ω → ℝ :=
    fun k _ ↦ ∫ yRest, reducedLevelQoI Q u k yRest ∂QMC.stdGaussianPi s
  let qTargetC : Ω → ℝ := fun _ ↦ ∫ yRest, qTarget yRest ∂QMC.stdGaussianPi s
  have hmeanC : ∀ k < K + 1, ∀ r < R,
      ∫ ω, QMC.qmcEstimate (N k) (fun i ↦ QMC.unitCubeShift (pts k r i) (shifts k r ω))
        (fun t ↦ reducedLevelDiff Q u k (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ∂P =
        ∫ ω, mlmcLevelDiff qHatC k ω ∂P := fun k hk r hr ↦ by
    rw [hmean k hk r hr]
    cases k with
    | zero => simp [qHatC]
    | succ m =>
      simp only [qHatC, mlmcLevelDiff_succ, reducedLevelDiff_succ, integral_const, Measure.real,
        measure_univ, ENNReal.toReal_one, one_smul]
      exact integral_sub (hintQ (m + 1) hk) (hintQ m (Nat.lt_of_succ_lt hk))
  have hmse := QMC.meanSquaredError_mlqmcEstimate_le (Q := qTargetC) (Nat.succ_pos K) hR
    (fun _ _ ↦ integrable_const _) (integrable_const _) hmem hindep hmeanC hvar
  simp only [qTargetC, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul] at hmse
  simpa [rpdeMLQMCEstimator, ← integral_sub (hintQ K (Nat.lt_succ_self K)) hintTarget] using hmse

/-- **KSSSU Three-Regime MLQMC Complexity Theorem** (Assumption 2 and Eq. (32)):
under bias decay $|B_k| \le c_1 2^{-\alpha k}$, RQMC variance decay
$0 < V_k^Q \le c_2 2^{-\beta k}$, and cost growth $0 < C_k \le c_3 2^{\chi k}$ with
$\lambda > 1$ and $\alpha \ge \frac{1}{2}\min(\beta, \lambda\chi)$, choosing
$K = \lceil \log_2(2 c_1 / \mathrm{tol}) / \alpha \rceil_+$ and Hölder-optimal sample counts
$N_k = \mathrm{mlqmcOptimalSampleCount}(K + 1, R, \mathrm{tol}^2, \lambda, V^Q, C)$ yields:
- $\lambda\chi < \beta$: $W_{\mathrm{MLQMC}} \le C_0\,\mathrm{tol}^{-2/\lambda}$,
- $\beta = \lambda\chi$: $W_{\mathrm{MLQMC}} \le C_0\,\mathrm{tol}^{-2/\lambda}
  (\log(\mathrm{tol}^{-1}))^{1/\lambda + 1}$,
- $\beta < \lambda\chi$: $W_{\mathrm{MLQMC}} \le
  C_0\,\mathrm{tol}^{-2/\lambda - (\lambda\chi - \beta)/(\alpha\lambda)}$. -/
theorem rpdeMLQMCEstimator_complexity
    {α β χ lam c₁ c₂ c₃ : ℝ} {B VQ Cost : ℕ → ℝ}
    (h : QMC.IsMLQMCAssumptions α β χ lam c₁ c₂ c₃ B VQ Cost) {R : ℕ} (hR : 1 ≤ R) :
    (lam * χ < β → ∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      QMC.mlqmcTotalCost (K + 1) R
        (QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost)
        Cost ≤ C₀ * tol ^ (-2 / lam)) ∧
    (β = lam * χ → ∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      QMC.mlqmcTotalCost (K + 1) R
        (QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost)
        Cost ≤ C₀ * tol ^ (-2 / lam) * (Real.log (tol⁻¹)) ^ (1 / lam + 1)) ∧
    (β < lam * χ → ∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      QMC.mlqmcTotalCost (K + 1) R
        (QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost)
        Cost ≤ C₀ * tol ^ (-2 / lam - (lam * χ - β) / (α * lam))) :=
  ⟨fun hlt ↦ QMC.mlqmcTotalCost_optimal_bound_of_mul_lt h hlt hR (by norm_num) (by norm_num),
   fun heq ↦ QMC.mlqmcTotalCost_optimal_bound_of_eq_mul h heq hR (by norm_num) (by norm_num),
   fun hgt ↦ QMC.mlqmcTotalCost_optimal_bound_of_lt_mul h hgt hR (by norm_num) (by norm_num)⟩

/-- Sharpness witness for Assumption 2: with $\alpha = 1/2$, $\beta = 3$, $\chi = 1$, and
$\lambda = 2$, the Monte Carlo condition $\frac{1}{2}\min(\beta, \chi) \le \alpha$ holds and
$\lambda\chi < \beta$, yet for every $C_0 > 0$ there exists $\mathrm{tol} \in (0, 1)$ where any
bias-accurate MLQMC estimator requires discrete work strictly exceeding
$C_0\,\mathrm{tol}^{-2/\lambda}$. -/
theorem rpdeMLQMC_weak_alpha_counterexample {C₀ : ℝ} (hC₀ : 0 < C₀) :
    let α : ℝ := 1 / 2
    let lam : ℝ := 2
    let B : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-α * (k : ℝ))
    let Cost : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ ((1 : ℝ) * (k : ℝ))
    ∃ tol ∈ Ioo (0 : ℝ) 1, ∀ (K R : ℕ) (N : ℕ → ℕ),
      1 ≤ R → 1 ≤ N K → |B K| ≤ tol / Real.sqrt 2 →
        C₀ * tol ^ (-2 / lam) < QMC.mlqmcTotalCost (K + 1) R N Cost :=
  QMC.exists_tol_mlqmc_discrete_cost_gt_under_weak_alpha hC₀

/-! ### General RQMC Estimators, Scrambled Sobol' $(t, m, s)$-Nets, and Bundled Complexity -/

/-- Explicit base-`2` finite Sobol' point set consisting of the first `2 ^ m` points of the
Niederreiter--Sobol' sequence `QMC.niederreiterSobolSeq s`. -/
@[expose]
def sobolPrefixNet (s m : ℕ) : Fin (2 ^ m) → Fin s → ℝ :=
  fun k ↦ QMC.niederreiterSobolSeq s k.1

/-- Defining formula for `sobolPrefixNet`. -/
lemma sobolPrefixNet_def (s m : ℕ) (k : Fin (2 ^ m)) :
    sobolPrefixNet s m k = QMC.niederreiterSobolSeq s k.1 := rfl

/-- For `1 ≤ s` and `t₀ = ∑ j : Fin s, j.1 ≤ m`, the `2 ^ m`-point prefix `sobolPrefixNet s m` of
`QMC.niederreiterSobolSeq s` is a base-`2` `(t₀, m, s)`-net. -/
theorem isTMSNet_sobolPrefixNet {s m : ℕ} (hs : 1 ≤ s) (hm : ∑ j : Fin s, j.1 ≤ m) :
    QMC.IsTMSNet 2 (∑ j : Fin s, j.1) m s (sobolPrefixNet s m) := by
  have hseq := QMC.isTSequence_niederreiterSobolSeq s
  refine ⟨hs, hm, fun k j _ ↦ hseq.1 k.1 j, fun a d ha hd ↦ ?_⟩
  classical
  have hcard := hseq.2 m hm 0 d hd a ha
  rw [NumberTheory.Discrepancy.pointCount_eq_card_filter]
  rw [← hcard]
  refine Finset.card_bij (fun k _ ↦ k.1)
    (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ Fin.ext h) (fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, QMC.mem_elemInterval,
      sobolPrefixNet_def] at hk
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨k.2, fun j ↦ ?_⟩
    simpa [Nat.zero_mul, Nat.zero_add, Nat.cast_add_one] using hk j
  · simp only [Finset.mem_filter, Finset.mem_range] at hi
    refine ⟨⟨i, hi.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, QMC.mem_elemInterval,
      sobolPrefixNet_def]
    intro j
    simpa [Nat.zero_mul, Nat.zero_add, Nat.cast_add_one] using hi.2 j

/-- General `R`-replicate RQMC level estimator over an arbitrary unit-cube randomized quadrature
rule `qmcEst r g ω` (covering randomly shifted lattice/Sobol' rules and Owen-scrambled
digital nets). -/
@[expose]
def rpdeGeneralRQMCLevelEstimator {Ω : Type*} {s : ℕ}
    (qmcEst : ℕ → ((Fin s → ℝ) → ℝ) → Ω → ℝ) (f : (Fin s → ℝ) → ℝ)
    (R : ℕ) (rng : ℕ → Ω) : ℝ :=
  (R : ℝ)⁻¹ * ∑ r ∈ range R,
    qmcEst r (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) (rng r)

/-- Defining formula for `rpdeGeneralRQMCLevelEstimator`. -/
lemma rpdeGeneralRQMCLevelEstimator_def {Ω : Type*} {s : ℕ}
    (qmcEst : ℕ → ((Fin s → ℝ) → ℝ) → Ω → ℝ) (f : (Fin s → ℝ) → ℝ)
    (R : ℕ) (rng : ℕ → Ω) :
    rpdeGeneralRQMCLevelEstimator qmcEst f R rng =
      (R : ℝ)⁻¹ * ∑ r ∈ range R,
        qmcEst r (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) (rng r) := rfl

/-- The randomly shifted QMC estimator `rpdeRQMCLevelEstimator` is an instance of
`rpdeGeneralRQMCLevelEstimator`. -/
lemma rpdeRQMCLevelEstimator_eq_general {s : ℕ} (f : (Fin s → ℝ) → ℝ) (R N : ℕ)
    (pts : ℕ → ℕ → Fin s → ℝ) (shifts : ℕ → Fin s → ℝ) :
    rpdeRQMCLevelEstimator f R N pts shifts =
      rpdeGeneralRQMCLevelEstimator
        (fun r g Δ ↦ QMC.qmcEstimate N (fun i ↦ QMC.unitCubeShift (pts r i) Δ) g)
        f R shifts := rfl

/-- Unbiasedness of `rpdeGeneralRQMCLevelEstimator` whenever each single-replicate estimator is
unbiased for the `[0, 1]^s` integral. -/
theorem integral_rpdeGeneralRQMCLevelEstimator_eq {Ω P : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {s R : ℕ} (hR : 0 < R)
    (qmcEst : ℕ → ((Fin s → ℝ) → ℝ) → P → ℝ) (rng : ℕ → Ω → P)
    {f : (Fin s → ℝ) → ℝ} (hf : Integrable f (QMC.stdGaussianPi s))
    (hint : ∀ r ∈ range R, Integrable
      (fun ω ↦ qmcEst r (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) (rng r ω)) μ)
    (heq : ∀ r ∈ range R,
      ∫ ω, qmcEst r (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) (rng r ω) ∂μ =
        ∫ t in QMC.unitCube s, f (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) :
    ∫ ω, rpdeGeneralRQMCLevelEstimator qmcEst f R (fun r ↦ rng r ω) ∂μ =
      ∫ yRest, f yRest ∂QMC.stdGaussianPi s := by
  simp only [rpdeGeneralRQMCLevelEstimator_def, integral_const_mul, integral_finsetSum _ hint]
  rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hR.ne'), one_mul, ← QMC.gaussianProposalPi_ones s,
    QMC.integral_gaussianProposalPi_eq_unitCube (fun _ : Fin s ↦ 1)
      (by rw [QMC.gaussianProposalPi_ones]; exact hf.aestronglyMeasurable)]

/-- Independent-replication `1 / R` variance scaling for `rpdeGeneralRQMCLevelEstimator`. -/
theorem variance_rpdeGeneralRQMCLevelEstimator_eq {Ω P : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {s R : ℕ} (hR : 0 < R)
    (qmcEst : ℕ → ((Fin s → ℝ) → ℝ) → P → ℝ) (rng : ℕ → Ω → P) {f : (Fin s → ℝ) → ℝ}
    (hindep : iIndepFun
      (fun r ω ↦ qmcEst r (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) (rng r ω)) μ)
    (hmem : ∀ r ∈ range R,
      MemLp (fun ω ↦ qmcEst r (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) (rng r ω))
        2 μ)
    {v : ℝ}
    (hvar : ∀ r ∈ range R,
      variance (fun ω ↦ qmcEst r (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) (rng r ω))
        μ = v) :
    variance (fun ω ↦ rpdeGeneralRQMCLevelEstimator qmcEst f R (fun r ↦ rng r ω)) μ = v / R := by
  let X : ℕ → Ω → ℝ :=
    fun r ω ↦ qmcEst r (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) (rng r ω)
  have hrq : (fun ω ↦ rpdeGeneralRQMCLevelEstimator qmcEst f R (fun r ↦ rng r ω)) =
      fun ω ↦ (R : ℝ)⁻¹ * ∑ r ∈ range R, X r ω := funext fun ω ↦ rfl
  have hsum : (fun ω ↦ ∑ r ∈ range R, X r ω) = ∑ r ∈ range R, X r :=
    funext fun ω ↦ by simp [Finset.sum_apply]
  rw [hrq, variance_const_mul, hsum,
    IndepFun.variance_sum hmem fun r₁ _ r₂ _ hne ↦ hindep.indepFun hne,
    Finset.sum_congr rfl hvar, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  field_simp [hR0]

/-- Level-$k$ $R$-replicate Owen-scrambled Sobol' estimator evaluated via
`sobolPrefixNet s m` and `QMC.scrambledQMC 2 m s`. -/
@[expose]
def rpdeScrambledSobolLevelEstimator {s : ℕ} (f : (Fin s → ℝ) → ℝ) (R m : ℕ)
    (ωs : ℕ → QMC.OwenSpace 2 s) : ℝ :=
  rpdeGeneralRQMCLevelEstimator
    (fun _ g ω ↦ QMC.scrambledQMC 2 m s (sobolPrefixNet s m) g ω) f R ωs

/-- Defining identity connecting `rpdeScrambledSobolLevelEstimator` to
`rpdeGeneralRQMCLevelEstimator`. -/
lemma rpdeScrambledSobolLevelEstimator_eq_general {s : ℕ} (f : (Fin s → ℝ) → ℝ) (R m : ℕ)
    (ωs : ℕ → QMC.OwenSpace 2 s) :
    rpdeScrambledSobolLevelEstimator f R m ωs =
      rpdeGeneralRQMCLevelEstimator
        (fun _ g ω ↦ QMC.scrambledQMC 2 m s (sobolPrefixNet s m) g ω) f R ωs := rfl

/-- Unbiasedness of `rpdeScrambledSobolLevelEstimator` for `QMC.stdGaussianPi s` when each
replicate Owen scrambling key is distributed according to `QMC.owenMeasure 2 s`. -/
theorem integral_rpdeScrambledSobolLevelEstimator_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s R : ℕ} (hR : 0 < R) (m : ℕ) (ωs : ℕ → Ω → QMC.OwenSpace 2 s)
    (hωs : ∀ r ∈ range R, HasLaw (ωs r) (QMC.owenMeasure 2 s) P)
    {f : (Fin s → ℝ) → ℝ} (hf : Integrable f (QMC.stdGaussianPi s)) :
    ∫ ω, rpdeScrambledSobolLevelEstimator f R m (fun r ↦ ωs r ω) ∂P =
      ∫ yRest, f yRest ∂QMC.stdGaussianPi s := by
  have hmp := QMC.measurePreserving_gaussianQuantileVec (fun _ : Fin s ↦ 1)
  rw [QMC.gaussianProposalPi_ones] at hmp
  let g : (Fin s → ℝ) → ℝ := fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t)
  have hg_cube : IntegrableOn g (QMC.unitCube s) volume := hmp.integrable_comp_of_integrable hf
  have hg_owen : Integrable (QMC.scrambledQMC 2 m s (sobolPrefixNet s m) g) (QMC.owenMeasure 2 s) :=
    ((integrable_finsetSum Finset.univ fun i _ ↦
      (QMC.measurePreserving_owenScramble (by norm_num)
        (sobolPrefixNet s m i)).integrable_comp_of_integrable hg_cube).const_mul _)
  refine integral_rpdeGeneralRQMCLevelEstimator_eq hR _ ωs hf
    (fun r hr ↦ (hωs r hr).integrable_fun_comp hg_owen) fun r hr ↦ ?_
  have hcomp := (hωs r hr).integral_comp hg_owen.aestronglyMeasurable
  simpa [Function.comp_def, g] using hcomp.trans (QMC.integral_scrambledQMC (by norm_num) _ hg_cube)

/-- Independent-replication `1 / R` variance scaling for `rpdeScrambledSobolLevelEstimator`. -/
theorem variance_rpdeScrambledSobolLevelEstimator_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s R : ℕ} (hR : 0 < R) (m : ℕ) (ωs : ℕ → Ω → QMC.OwenSpace 2 s)
    {f : (Fin s → ℝ) → ℝ}
    (hindep : iIndepFun
      (fun r ω ↦ QMC.scrambledQMC 2 m s (sobolPrefixNet s m)
        (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) (ωs r ω)) P)
    (hmem : ∀ r ∈ range R,
      MemLp (fun ω ↦ QMC.scrambledQMC 2 m s (sobolPrefixNet s m)
        (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) (ωs r ω)) 2 P)
    {v : ℝ}
    (hvar : ∀ r ∈ range R,
      variance (fun ω ↦ QMC.scrambledQMC 2 m s (sobolPrefixNet s m)
        (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) (ωs r ω)) P = v) :
    variance (fun ω ↦ rpdeScrambledSobolLevelEstimator f R m (fun r ↦ ωs r ω)) P = v / R :=
  variance_rpdeGeneralRQMCLevelEstimator_eq hR _ ωs hindep hmem hvar

/-- Single-replicate Owen-scrambled Sobol' variance bound in dimension `1 ≤ s` for
`t₀ = ∑ j : Fin s, j.1 ≤ m` and `f ∈ L²(QMC.stdGaussianPi s)`:
`Var(I_{2^m}^Sobol(f)) ≤ 3^s * 2^{t₀} / 2^m * Var_{φ}(f)`. -/
theorem variance_scrambledSobolSingleReplicate_le {s m : ℕ} (hs : 1 ≤ s)
    (hm : ∑ j : Fin s, j.1 ≤ m) {f : (Fin s → ℝ) → ℝ} (hf : MemLp f 2 (QMC.stdGaussianPi s)) :
    variance (QMC.scrambledQMC 2 m s (sobolPrefixNet s m)
        (fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) (QMC.owenMeasure 2 s) ≤
      (3 : ℝ) ^ s * (2 : ℝ) ^ (∑ j : Fin s, j.1) / ((2 ^ m : ℕ) : ℝ) *
        variance f (QMC.stdGaussianPi s) := by
  have hmp := QMC.measurePreserving_gaussianQuantileVec (fun _ : Fin s ↦ 1)
  rw [QMC.gaussianProposalPi_ones] at hmp
  let g : (Fin s → ℝ) → ℝ := fun t ↦ f (QMC.gaussianQuantileVec (fun _ ↦ 1) t)
  have hg : MemLp g 2 (volume.restrict (QMC.unitCube s)) := hf.comp_measurePreserving hmp
  have hbd := QMC.variance_scrambledQMC_le_three_pow_of_isTMSNet (by norm_num)
    (isTMSNet_sobolPrefixNet hs hm) hg
  have hvar_eq :
      variance g (volume.restrict (QMC.unitCube s)) = variance f (QMC.stdGaussianPi s) := by
    have : IsProbabilityMeasure ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) :=
      ⟨by
        rw [← measure_univ (μ := QMC.stdGaussianPi s), ← hmp.map_eq,
          Measure.map_apply hmp.measurable MeasurableSet.univ, Set.preimage_univ]⟩
    rw [variance_eq_sub hg, variance_eq_sub hf]
    have hint1 : ∫ x in QMC.unitCube s, g x = ∫ y, f y ∂QMC.stdGaussianPi s := by
      dsimp only [g]
      rw [← QMC.gaussianProposalPi_ones s]
      exact (QMC.integral_gaussianProposalPi_eq_unitCube (fun _ : Fin s ↦ 1)
        (by rw [QMC.gaussianProposalPi_ones]; exact hf.aestronglyMeasurable)).symm
    have hint2 : ∫ x in QMC.unitCube s, (g ^ 2) x = ∫ y, (f ^ 2) y ∂QMC.stdGaussianPi s := by
      have hsq : AEStronglyMeasurable (f ^ 2) (QMC.stdGaussianPi s) :=
        hf.aestronglyMeasurable.pow 2
      change ∫ x in QMC.unitCube s, (f ^ 2) (QMC.gaussianQuantileVec (fun _ ↦ 1) x) = _
      rw [← QMC.gaussianProposalPi_ones s]
      exact (QMC.integral_gaussianProposalPi_eq_unitCube (fun _ : Fin s ↦ 1)
        (by rw [QMC.gaussianProposalPi_ones]; exact hsq)).symm
    rw [hint1, hint2]
  simpa [g, hvar_eq] using hbd

/-- General `(K + 1)`-level MLQMC estimator over an arbitrary family of level-wise randomized QMC
rules `qmcEst k r g ω` (covering both shifted lattices and Owen-scrambled Sobol' nets). -/
@[expose]
def rpdeGeneralMLQMCEstimator {Ω : Type*} {s : ℕ} {V : ℕ → Type*}
    (Q : ∀ k : ℕ, V k → ℝ) (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k)
    (K R : ℕ) (qmcEst : ℕ → ℕ → ((Fin s → ℝ) → ℝ) → Ω → ℝ) (ω : Ω) : ℝ :=
  QMC.mlqmcEstimate (K + 1) R fun k r ↦
    qmcEst k r (fun t ↦ reducedLevelDiff Q u k (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω

/-- `rpdeMLQMCEstimator` is the randomly shifted specialization of `rpdeGeneralMLQMCEstimator`. -/
lemma rpdeMLQMCEstimator_eq_general {Ω : Type*} {s : ℕ} {V : ℕ → Type*}
    (Q : ∀ k : ℕ, V k → ℝ) (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k)
    (K R : ℕ) (N : ℕ → ℕ) (pts : ℕ → ℕ → ℕ → Fin s → ℝ) (shifts : ℕ → ℕ → Ω → Fin s → ℝ)
    (ω : Ω) :
    rpdeMLQMCEstimator Q u K R N pts shifts ω =
      rpdeGeneralMLQMCEstimator Q u K R
        (fun k r g ω' ↦
          QMC.qmcEstimate (N k) (fun i ↦ QMC.unitCubeShift (pts k r i) (shifts k r ω')) g)
        ω := rfl

/-- `(K + 1)`-level Owen-scrambled Sobol' MLQMC estimator using the first `2 ^ (m k)` points of
`QMC.niederreiterSobolSeq s` at level `k`. -/
@[expose]
def rpdeScrambledSobolMLQMCEstimator {Ω : Type*} {s : ℕ} {V : ℕ → Type*}
    (Q : ∀ k : ℕ, V k → ℝ) (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k)
    (K R : ℕ) (m : ℕ → ℕ) (ωs : ℕ → ℕ → Ω → QMC.OwenSpace 2 s) (ω : Ω) : ℝ :=
  rpdeGeneralMLQMCEstimator Q u K R
    (fun k r g ω' ↦ QMC.scrambledQMC 2 (m k) s (sobolPrefixNet s (m k)) g (ωs k r ω')) ω

/-- Mean squared error bound for `rpdeGeneralMLQMCEstimator`. -/
theorem meanSquaredError_rpdeGeneralMLQMCEstimator_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s K R : ℕ} (hR : 1 ≤ R) {V : ℕ → Type*}
    (Q : ∀ k : ℕ, V k → ℝ) (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k)
    (qTarget : (Fin s → ℝ) → ℝ)
    {N : ℕ → ℕ} {qmcEst : ℕ → ℕ → ((Fin s → ℝ) → ℝ) → Ω → ℝ}
    (hintQ : ∀ k < K + 1, Integrable (reducedLevelQoI Q u k) (QMC.stdGaussianPi s))
    (hintTarget : Integrable qTarget (QMC.stdGaussianPi s))
    (hmem : ∀ k < K + 1, ∀ r < R,
      MemLp (fun ω ↦ qmcEst k r
        (fun t ↦ reducedLevelDiff Q u k (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω) 2 P)
    (hindep : (↑(range (K + 1) ×ˢ range R) : Set (ℕ × ℕ)).Pairwise
      (fun p q ↦ IndepFun
        (fun ω ↦ qmcEst p.1 p.2
          (fun t ↦ reducedLevelDiff Q u p.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω)
        (fun ω ↦ qmcEst q.1 q.2
          (fun t ↦ reducedLevelDiff Q u q.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω) P))
    (hmean : ∀ k < K + 1, ∀ r < R,
      ∫ ω, qmcEst k r
        (fun t ↦ reducedLevelDiff Q u k (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω ∂P =
        ∫ yRest, reducedLevelDiff Q u k yRest ∂QMC.stdGaussianPi s)
    {lam : ℝ} {VQ : ℕ → ℝ}
    (hvar : ∀ k < K + 1, ∀ r < R,
      variance (fun ω ↦ qmcEst k r
        (fun t ↦ reducedLevelDiff Q u k (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω) P ≤
        VQ k / (N k : ℝ) ^ lam) :
    meanSquaredError (rpdeGeneralMLQMCEstimator Q u K R qmcEst)
      (∫ yRest, qTarget yRest ∂QMC.stdGaussianPi s) P ≤
      QMC.mlqmcLambdaVariance (K + 1) R lam (fun k ↦ (N k : ℝ)) VQ +
        (∫ yRest, (reducedLevelQoI Q u K yRest - qTarget yRest) ∂QMC.stdGaussianPi s) ^ 2 := by
  let qHatC : ℕ → Ω → ℝ :=
    fun k _ ↦ ∫ yRest, reducedLevelQoI Q u k yRest ∂QMC.stdGaussianPi s
  let qTargetC : Ω → ℝ := fun _ ↦ ∫ yRest, qTarget yRest ∂QMC.stdGaussianPi s
  have hmeanC : ∀ k < K + 1, ∀ r < R,
      ∫ ω, qmcEst k r
        (fun t ↦ reducedLevelDiff Q u k (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω ∂P =
        ∫ ω, mlmcLevelDiff qHatC k ω ∂P := fun k hk r hr ↦ by
    rw [hmean k hk r hr]
    cases k with
    | zero => simp [qHatC]
    | succ m =>
      simp only [qHatC, mlmcLevelDiff_succ, reducedLevelDiff_succ, integral_const, Measure.real,
        measure_univ, ENNReal.toReal_one, one_smul]
      exact integral_sub (hintQ (m + 1) hk) (hintQ m (Nat.lt_of_succ_lt hk))
  have hmse := QMC.meanSquaredError_mlqmcEstimate_le (Q := qTargetC) (Nat.succ_pos K) hR
    (fun _ _ ↦ integrable_const _) (integrable_const _) hmem hindep hmeanC hvar
  simp only [qTargetC, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul] at hmse
  simpa [rpdeGeneralMLQMCEstimator,
    ← integral_sub (hintQ K (Nat.lt_succ_self K)) hintTarget] using hmse

/-- Mean squared error bound for `rpdeScrambledSobolMLQMCEstimator` at level sample counts
`2 ^ (m k)`. -/
theorem meanSquaredError_rpdeScrambledSobolMLQMCEstimator_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s K R : ℕ} (hR : 1 ≤ R) {V : ℕ → Type*}
    (Q : ∀ k : ℕ, V k → ℝ) (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k)
    (qTarget : (Fin s → ℝ) → ℝ)
    {m : ℕ → ℕ} {ωs : ℕ → ℕ → Ω → QMC.OwenSpace 2 s}
    (hintQ : ∀ k < K + 1, Integrable (reducedLevelQoI Q u k) (QMC.stdGaussianPi s))
    (hintTarget : Integrable qTarget (QMC.stdGaussianPi s))
    (hmem : ∀ k < K + 1, ∀ r < R,
      MemLp (fun ω ↦ QMC.scrambledQMC 2 (m k) s (sobolPrefixNet s (m k))
        (fun t ↦ reducedLevelDiff Q u k (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
        (ωs k r ω)) 2 P)
    (hindep : (↑(range (K + 1) ×ˢ range R) : Set (ℕ × ℕ)).Pairwise
      (fun p q ↦ IndepFun
        (fun ω ↦ QMC.scrambledQMC 2 (m p.1) s (sobolPrefixNet s (m p.1))
          (fun t ↦ reducedLevelDiff Q u p.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
          (ωs p.1 p.2 ω))
        (fun ω ↦ QMC.scrambledQMC 2 (m q.1) s (sobolPrefixNet s (m q.1))
          (fun t ↦ reducedLevelDiff Q u q.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
          (ωs q.1 q.2 ω)) P))
    (hmean : ∀ k < K + 1, ∀ r < R,
      ∫ ω, QMC.scrambledQMC 2 (m k) s (sobolPrefixNet s (m k))
        (fun t ↦ reducedLevelDiff Q u k (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
        (ωs k r ω) ∂P =
        ∫ yRest, reducedLevelDiff Q u k yRest ∂QMC.stdGaussianPi s)
    {lam : ℝ} {VQ : ℕ → ℝ}
    (hvar : ∀ k < K + 1, ∀ r < R,
      variance (fun ω ↦ QMC.scrambledQMC 2 (m k) s (sobolPrefixNet s (m k))
        (fun t ↦ reducedLevelDiff Q u k (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
        (ωs k r ω)) P ≤
        VQ k / ((2 ^ (m k) : ℕ) : ℝ) ^ lam) :
    meanSquaredError (rpdeScrambledSobolMLQMCEstimator Q u K R m ωs)
      (∫ yRest, qTarget yRest ∂QMC.stdGaussianPi s) P ≤
      QMC.mlqmcLambdaVariance (K + 1) R lam (fun k ↦ ((2 ^ (m k) : ℕ) : ℝ)) VQ +
        (∫ yRest, (reducedLevelQoI Q u K yRest - qTarget yRest) ∂QMC.stdGaussianPi s) ^ 2 :=
  meanSquaredError_rpdeGeneralMLQMCEstimator_le hR Q u qTarget hintQ hintTarget hmem hindep
    hmean hvar

/-- **KSSSU Bundled MLQMC MSE and Complexity Theorem for General RQMC Rules**
(Assumption 2 and Eq. (32)): under `QMC.IsMLQMCAssumptions`, choosing
`K = ⌈logb 2 (2 * c₁ / tol) / α⌉₊` and `N = QMC.mlqmcOptimalSampleCount (K+1) R (tol^2) lam VQ C`
simultaneously guarantees `MSE < tol^2` and the three-regime KSSSU work bounds. -/
theorem rpdeGeneralMLQMCEstimator_complexity_and_mse
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : ℕ} {V : ℕ → Type*} (Q : ∀ k : ℕ, V k → ℝ)
    (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k) (qTarget : (Fin s → ℝ) → ℝ)
    {α β χ lam c₁ c₂ c₃ : ℝ} {VQ Cost : ℕ → ℝ}
    (hA : QMC.IsMLQMCAssumptions α β χ lam c₁ c₂ c₃
      (fun ℓ ↦ ∫ yRest, (reducedLevelQoI Q u ℓ yRest - qTarget yRest) ∂QMC.stdGaussianPi s)
      VQ Cost)
    {R : ℕ} (hR : 1 ≤ R) :
    (∀ tol : ℝ, 0 < tol → ∀ qmcEst : ℕ → ℕ → ((Fin s → ℝ) → ℝ) → Ω → ℝ,
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      let N := QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost
      (∀ ℓ < K + 1, Integrable (reducedLevelQoI Q u ℓ) (QMC.stdGaussianPi s)) →
      Integrable qTarget (QMC.stdGaussianPi s) →
      (∀ ℓ < K + 1, ∀ r < R,
        MemLp (fun ω ↦ qmcEst ℓ r
          (fun t ↦ reducedLevelDiff Q u ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω) 2 P) →
      (↑(range (K + 1) ×ˢ range R) : Set (ℕ × ℕ)).Pairwise
        (fun p q ↦ IndepFun
          (fun ω ↦ qmcEst p.1 p.2
            (fun t ↦ reducedLevelDiff Q u p.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω)
          (fun ω ↦ qmcEst q.1 q.2
            (fun t ↦ reducedLevelDiff Q u q.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω) P) →
      (∀ ℓ < K + 1, ∀ r < R,
        ∫ ω, qmcEst ℓ r
          (fun t ↦ reducedLevelDiff Q u ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω ∂P =
          ∫ yRest, reducedLevelDiff Q u ℓ yRest ∂QMC.stdGaussianPi s) →
      (∀ ℓ < K + 1, ∀ r < R,
        variance (fun ω ↦ qmcEst ℓ r
          (fun t ↦ reducedLevelDiff Q u ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω) P ≤
          VQ ℓ / (N ℓ : ℝ) ^ lam) →
      meanSquaredError (rpdeGeneralMLQMCEstimator Q u K R qmcEst)
        (∫ yRest, qTarget yRest ∂QMC.stdGaussianPi s) P < tol ^ 2) ∧
    (lam * χ < β → ∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      QMC.mlqmcTotalCost (K + 1) R
        (QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost) Cost ≤
        C₀ * tol ^ (-2 / lam)) ∧
    (β = lam * χ → ∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      QMC.mlqmcTotalCost (K + 1) R
        (QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost) Cost ≤
        C₀ * tol ^ (-2 / lam) * (Real.log (tol⁻¹)) ^ (1 / lam + 1)) ∧
    (β < lam * χ → ∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      QMC.mlqmcTotalCost (K + 1) R
        (QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost) Cost ≤
        C₀ * tol ^ (-2 / lam - (lam * χ - β) / (α * lam))) := by
  refine ⟨fun tol htol qmcEst hintQ hintT hmem hindep hmean hvar ↦ ?_,
    fun hlt ↦ QMC.mlqmcTotalCost_optimal_bound_of_mul_lt hA hlt hR (by norm_num) (by norm_num),
    fun heq ↦ QMC.mlqmcTotalCost_optimal_bound_of_eq_mul hA heq hR (by norm_num) (by norm_num),
    fun hgt ↦ QMC.mlqmcTotalCost_optimal_bound_of_lt_mul hA hgt hR (by norm_num) (by norm_num)⟩
  have hmse := meanSquaredError_rpdeGeneralMLQMCEstimator_le hR Q u qTarget hintQ hintT hmem hindep
    hmean hvar
  have hacc := QMC.isAcceptableMLQMCMSE_ksssu hA hR htol
  rw [QMC.isAcceptableMLQMCMSE_def] at hacc
  exact hmse.trans_lt hacc

/-- **KSSSU Bundled MLQMC MSE and Complexity Theorem** (Assumption 2 and Eq. (32)):
simultaneously establishes `MSE < tol^2` for `rpdeMLQMCEstimator` and the three-regime KSSSU
work bounds under `QMC.IsMLQMCAssumptions`. -/
theorem rpdeMLQMCEstimator_complexity_and_mse
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : ℕ} {V : ℕ → Type*} (Q : ∀ k : ℕ, V k → ℝ)
    (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k) (qTarget : (Fin s → ℝ) → ℝ)
    {α β χ lam c₁ c₂ c₃ : ℝ} {VQ Cost : ℕ → ℝ}
    (hA : QMC.IsMLQMCAssumptions α β χ lam c₁ c₂ c₃
      (fun ℓ ↦ ∫ yRest, (reducedLevelQoI Q u ℓ yRest - qTarget yRest) ∂QMC.stdGaussianPi s)
      VQ Cost)
    {R : ℕ} (hR : 1 ≤ R) :
    (∀ tol : ℝ, 0 < tol → ∀ pts : ℕ → ℕ → ℕ → Fin s → ℝ, ∀ shifts : ℕ → ℕ → Ω → Fin s → ℝ,
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      let N := QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost
      (∀ ℓ < K + 1, Integrable (reducedLevelQoI Q u ℓ) (QMC.stdGaussianPi s)) →
      Integrable qTarget (QMC.stdGaussianPi s) →
      (∀ ℓ < K + 1, ∀ r < R, MemLp (fun ω ↦ QMC.qmcEstimate (N ℓ)
        (fun i ↦ QMC.unitCubeShift (pts ℓ r i) (shifts ℓ r ω))
        (fun t ↦ reducedLevelDiff Q u ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) 2 P) →
      (↑(range (K + 1) ×ˢ range R) : Set (ℕ × ℕ)).Pairwise
        (fun p q ↦ IndepFun
          (fun ω ↦ QMC.qmcEstimate (N p.1)
            (fun i ↦ QMC.unitCubeShift (pts p.1 p.2 i) (shifts p.1 p.2 ω))
            (fun t ↦ reducedLevelDiff Q u p.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t)))
          (fun ω ↦ QMC.qmcEstimate (N q.1)
            (fun i ↦ QMC.unitCubeShift (pts q.1 q.2 i) (shifts q.1 q.2 ω))
            (fun t ↦ reducedLevelDiff Q u q.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) P) →
      (∀ ℓ < K + 1, ∀ r < R,
        ∫ ω, QMC.qmcEstimate (N ℓ) (fun i ↦ QMC.unitCubeShift (pts ℓ r i) (shifts ℓ r ω))
          (fun t ↦ reducedLevelDiff Q u ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ∂P =
          ∫ yRest, reducedLevelDiff Q u ℓ yRest ∂QMC.stdGaussianPi s) →
      (∀ ℓ < K + 1, ∀ r < R,
        variance (fun ω ↦ QMC.qmcEstimate (N ℓ)
          (fun i ↦ QMC.unitCubeShift (pts ℓ r i) (shifts ℓ r ω))
          (fun t ↦ reducedLevelDiff Q u ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) P ≤
          VQ ℓ / (N ℓ : ℝ) ^ lam) →
      meanSquaredError (rpdeMLQMCEstimator Q u K R N pts shifts)
        (∫ yRest, qTarget yRest ∂QMC.stdGaussianPi s) P < tol ^ 2) ∧
    (lam * χ < β → ∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      QMC.mlqmcTotalCost (K + 1) R
        (QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost) Cost ≤
        C₀ * tol ^ (-2 / lam)) ∧
    (β = lam * χ → ∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      QMC.mlqmcTotalCost (K + 1) R
        (QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost) Cost ≤
        C₀ * tol ^ (-2 / lam) * (Real.log (tol⁻¹)) ^ (1 / lam + 1)) ∧
    (β < lam * χ → ∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      QMC.mlqmcTotalCost (K + 1) R
        (QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost) Cost ≤
        C₀ * tol ^ (-2 / lam - (lam * χ - β) / (α * lam))) := by
  have hgen := rpdeGeneralMLQMCEstimator_complexity_and_mse (P := P) Q u qTarget hA hR
  exact ⟨fun tol htol pts shifts hintQ hintT hmem hindep hmean hvar ↦
    hgen.1 tol htol
      (fun ℓ r g ω ↦ QMC.qmcEstimate
        (QMC.mlqmcOptimalSampleCount (⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊ + 1) R (tol ^ 2) lam
          VQ Cost ℓ)
        (fun i ↦ QMC.unitCubeShift (pts ℓ r i) (shifts ℓ r ω)) g)
      hintQ hintT hmem hindep hmean hvar,
    hgen.2.1, hgen.2.2.1, hgen.2.2.2⟩

private lemma two_pow_clog_le_two_mul {n : ℕ} (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  rcases hk : Nat.clog 2 n with _ | k'
  · omega
  · have hlt : 2 ^ k' < n := by
      by_contra hle
      push Not at hle
      have hclog : Nat.clog 2 n ≤ k' := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hle
      omega
    rw [pow_succ']
    omega

/-- **KSSSU Scrambled Sobol' MLQMC MSE and Complexity Theorem**: rounding each Hölder-optimal
sample count up to the dyadic size `2 ^ max t₀ (Nat.clog 2 N_opt)` yields genuine base-`2`
`(t₀, m ℓ, s)`-nets `sobolPrefixNet s (m ℓ)` at every level while preserving `MSE < tol^2` and all
three asymptotic KSSSU complexity bounds. -/
theorem rpdeScrambledSobolMLQMCEstimator_complexity_and_mse
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : ℕ} (hs : 1 ≤ s) {V : ℕ → Type*} (Q : ∀ k : ℕ, V k → ℝ)
    (u : ∀ k : ℕ, (Fin (s + 1) → ℝ) → V k) (qTarget : (Fin s → ℝ) → ℝ)
    {α β χ lam c₁ c₂ c₃ : ℝ} {VQ Cost : ℕ → ℝ}
    (hA : QMC.IsMLQMCAssumptions α β χ lam c₁ c₂ c₃
      (fun ℓ ↦ ∫ yRest, (reducedLevelQoI Q u ℓ yRest - qTarget yRest) ∂QMC.stdGaussianPi s)
      VQ Cost)
    {R : ℕ} (hR : 1 ≤ R) :
    let t₀ := ∑ j : Fin s, j.1
    (∀ tol : ℝ, 0 < tol →
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      let m := fun ℓ ↦
        max t₀ (Nat.clog 2 (QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost ℓ))
      (∀ ℓ ≤ K, QMC.IsTMSNet 2 t₀ (m ℓ) s (sobolPrefixNet s (m ℓ))) ∧
      (∀ ωs : ℕ → ℕ → Ω → QMC.OwenSpace 2 s,
        (∀ ℓ < K + 1, Integrable (reducedLevelQoI Q u ℓ) (QMC.stdGaussianPi s)) →
        Integrable qTarget (QMC.stdGaussianPi s) →
        (∀ ℓ < K + 1, ∀ r < R,
          MemLp (fun ω ↦ QMC.scrambledQMC 2 (m ℓ) s (sobolPrefixNet s (m ℓ))
            (fun t ↦ reducedLevelDiff Q u ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
            (ωs ℓ r ω)) 2 P) →
        (↑(range (K + 1) ×ˢ range R) : Set (ℕ × ℕ)).Pairwise
          (fun p q ↦ IndepFun
            (fun ω ↦ QMC.scrambledQMC 2 (m p.1) s (sobolPrefixNet s (m p.1))
              (fun t ↦ reducedLevelDiff Q u p.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
              (ωs p.1 p.2 ω))
            (fun ω ↦ QMC.scrambledQMC 2 (m q.1) s (sobolPrefixNet s (m q.1))
              (fun t ↦ reducedLevelDiff Q u q.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
              (ωs q.1 q.2 ω)) P) →
        (∀ ℓ < K + 1, ∀ r < R,
          ∫ ω, QMC.scrambledQMC 2 (m ℓ) s (sobolPrefixNet s (m ℓ))
            (fun t ↦ reducedLevelDiff Q u ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
            (ωs ℓ r ω) ∂P =
            ∫ yRest, reducedLevelDiff Q u ℓ yRest ∂QMC.stdGaussianPi s) →
        (∀ ℓ < K + 1, ∀ r < R,
          variance (fun ω ↦ QMC.scrambledQMC 2 (m ℓ) s (sobolPrefixNet s (m ℓ))
            (fun t ↦ reducedLevelDiff Q u ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
            (ωs ℓ r ω)) P ≤
            VQ ℓ / ((2 ^ (m ℓ) : ℕ) : ℝ) ^ lam) →
        meanSquaredError (rpdeScrambledSobolMLQMCEstimator Q u K R m ωs)
          (∫ yRest, qTarget yRest ∂QMC.stdGaussianPi s) P < tol ^ 2)) ∧
    (lam * χ < β → ∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      let m := fun ℓ ↦
        max t₀ (Nat.clog 2 (QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost ℓ))
      QMC.mlqmcTotalCost (K + 1) R (fun ℓ ↦ 2 ^ (m ℓ)) Cost ≤ C₀ * tol ^ (-2 / lam)) ∧
    (β = lam * χ → ∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      let m := fun ℓ ↦
        max t₀ (Nat.clog 2 (QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost ℓ))
      QMC.mlqmcTotalCost (K + 1) R (fun ℓ ↦ 2 ^ (m ℓ)) Cost ≤
        C₀ * tol ^ (-2 / lam) * (Real.log (tol⁻¹)) ^ (1 / lam + 1)) ∧
    (β < lam * χ → ∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      let m := fun ℓ ↦
        max t₀ (Nat.clog 2 (QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost ℓ))
      QMC.mlqmcTotalCost (K + 1) R (fun ℓ ↦ 2 ^ (m ℓ)) Cost ≤
        C₀ * tol ^ (-2 / lam - (lam * χ - β) / (α * lam))) := by
  intro t₀
  have hlam_pos : 0 < lam := by linarith [hA.2.2.2.1]
  have hV_pos : ∀ k, 0 < VQ k := fun k ↦ (hA.2.2.2.2.2.2.2.2.2.1 k).1
  have hC_pos : ∀ k, 0 < Cost k := fun k ↦ (hA.2.2.2.2.2.2.2.2.2.2 k).1
  have hcost_le : ∀ {tol : ℝ}, 0 < tol →
      let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
      let m := fun ℓ ↦
        max t₀ (Nat.clog 2 (QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost ℓ))
      QMC.mlqmcTotalCost (K + 1) R (fun ℓ ↦ 2 ^ (m ℓ)) Cost ≤
        ((2 ^ t₀ + 2 : ℕ) : ℝ) * QMC.mlqmcTotalCost (K + 1) R
          (QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost) Cost := by
    intro tol htol K m
    simp only [QMC.mlqmcTotalCost_apply]
    have hmul :
        ((2 ^ t₀ + 2 : ℕ) : ℝ) *
            ((R : ℝ) * ∑ k ∈ range (K + 1),
              (QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost k : ℝ) * Cost k) =
          (R : ℝ) * ∑ k ∈ range (K + 1),
            (((2 ^ t₀ + 2 : ℕ) : ℝ) *
              (QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost k : ℝ)) * Cost k := by
      rw [mul_left_comm, Finset.mul_sum]
      refine congr_arg ((R : ℝ) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      ring
    rw [hmul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (Nat.cast_nonneg _)
    have hk_lt : k < K + 1 := Finset.mem_range.mp hk
    have hopt_pos : 1 ≤ QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost k :=
      QMC.mlqmcOptimalSampleCount_pos (Nat.succ_pos K) hR (sq_pos_of_pos htol) lam
        (fun j _ ↦ hV_pos j) (fun j _ ↦ hC_pos j) hk_lt
    have hnat : 2 ^ (m k) ≤
        (2 ^ t₀ + 2) * QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost k := by
      dsimp only [m]
      rcases le_total t₀
          (Nat.clog 2 (QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost k)) with
        hle | hge
      · rw [max_eq_right hle]
        exact (two_pow_clog_le_two_mul hopt_pos).trans (by nlinarith [Nat.zero_le (2 ^ t₀)])
      · rw [max_eq_left hge]
        exact (Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ hopt_pos)
    refine mul_le_mul_of_nonneg_right ?_ (hC_pos k).le
    exact_mod_cast hnat
  refine ⟨fun tol htol ↦ ⟨fun ℓ _ ↦ isTMSNet_sobolPrefixNet hs (le_max_left _ _),
      fun ωs hintQ hintT hmem hindep hmean hvar ↦ ?_⟩,
    fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · let K := ⌈Real.logb 2 (2 * c₁ / tol) / α⌉₊
    let N_opt := QMC.mlqmcOptimalSampleCount (K + 1) R (tol ^ 2) lam VQ Cost
    let m := fun ℓ ↦ max t₀ (Nat.clog 2 (N_opt ℓ))
    have hmse := meanSquaredError_rpdeScrambledSobolMLQMCEstimator_le hR Q u qTarget hintQ hintT
      hmem hindep hmean hvar
    have hacc := QMC.isAcceptableMLQMCMSE_ksssu hA hR htol
    rw [QMC.isAcceptableMLQMCMSE_def] at hacc
    have hvar_le : QMC.mlqmcLambdaVariance (K + 1) R lam (fun k ↦ ((2 ^ (m k) : ℕ) : ℝ)) VQ ≤
        QMC.mlqmcLambdaVariance (K + 1) R lam (fun k ↦ (N_opt k : ℝ)) VQ := by
      simp only [QMC.mlqmcLambdaVariance_apply]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
      have hk_lt : k < K + 1 := Finset.mem_range.mp hk
      have hopt_pos : 1 ≤ N_opt k :=
        QMC.mlqmcOptimalSampleCount_pos (Nat.succ_pos K) hR (sq_pos_of_pos htol) lam
          (fun j _ ↦ hV_pos j) (fun j _ ↦ hC_pos j) hk_lt
      have hnat : N_opt k ≤ 2 ^ (m k) :=
        (Nat.le_pow_clog (by norm_num) _).trans
          (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
      have hrpow : (N_opt k : ℝ) ^ lam ≤ ((2 ^ (m k) : ℕ) : ℝ) ^ lam :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnat) hlam_pos.le
      exact div_le_div_of_nonneg_left (hV_pos k).le
        (Real.rpow_pos_of_pos (by positivity) _) hrpow
    exact (hmse.trans (add_le_add hvar_le le_rfl)).trans_lt hacc
  · obtain ⟨C₀, hC₀_pos, hbd⟩ :=
      QMC.mlqmcTotalCost_optimal_bound_of_mul_lt hA hlt hR (tol₀ := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)
    refine ⟨((2 ^ t₀ + 2 : ℕ) : ℝ) * C₀, mul_pos (by positivity) hC₀_pos, fun tol htol ↦ ?_⟩
    calc QMC.mlqmcTotalCost _ R _ Cost
        ≤ ((2 ^ t₀ + 2 : ℕ) : ℝ) * QMC.mlqmcTotalCost _ R _ Cost := hcost_le htol.1
      _ ≤ ((2 ^ t₀ + 2 : ℕ) : ℝ) * (C₀ * tol ^ (-2 / lam)) :=
          mul_le_mul_of_nonneg_left (hbd tol htol) (by positivity)
      _ = (((2 ^ t₀ + 2 : ℕ) : ℝ) * C₀) * tol ^ (-2 / lam) := by ring
  · obtain ⟨C₀, hC₀_pos, hbd⟩ :=
      QMC.mlqmcTotalCost_optimal_bound_of_eq_mul hA heq hR (tol₀ := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)
    refine ⟨((2 ^ t₀ + 2 : ℕ) : ℝ) * C₀, mul_pos (by positivity) hC₀_pos, fun tol htol ↦ ?_⟩
    calc QMC.mlqmcTotalCost _ R _ Cost
        ≤ ((2 ^ t₀ + 2 : ℕ) : ℝ) * QMC.mlqmcTotalCost _ R _ Cost := hcost_le htol.1
      _ ≤ ((2 ^ t₀ + 2 : ℕ) : ℝ) * (C₀ * tol ^ (-2 / lam) * (Real.log (tol⁻¹)) ^ (1 / lam + 1)) :=
          mul_le_mul_of_nonneg_left (hbd tol htol) (by positivity)
      _ = (((2 ^ t₀ + 2 : ℕ) : ℝ) * C₀) * tol ^ (-2 / lam) *
            (Real.log (tol⁻¹)) ^ (1 / lam + 1) := by ring
  · obtain ⟨C₀, hC₀_pos, hbd⟩ :=
      QMC.mlqmcTotalCost_optimal_bound_of_lt_mul hA hgt hR (tol₀ := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)
    refine ⟨((2 ^ t₀ + 2 : ℕ) : ℝ) * C₀, mul_pos (by positivity) hC₀_pos, fun tol htol ↦ ?_⟩
    calc QMC.mlqmcTotalCost _ R _ Cost
        ≤ ((2 ^ t₀ + 2 : ℕ) : ℝ) * QMC.mlqmcTotalCost _ R _ Cost := hcost_le htol.1
      _ ≤ ((2 ^ t₀ + 2 : ℕ) : ℝ) * (C₀ * tol ^ (-2 / lam - (lam * χ - β) / (α * lam))) :=
          mul_le_mul_of_nonneg_left (hbd tol htol) (by positivity)
      _ = (((2 ^ t₀ + 2 : ℕ) : ℝ) * C₀) * tol ^ (-2 / lam - (lam * χ - β) / (α * lam)) := by ring

end RPDE_MLQMC

end Papers.arxiv_2508_02925

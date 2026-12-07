module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Zhang, James C. Spall,
   "Autocovariance and Optimal Design for Random Walk Metropolis-Hastings Algorithm",
   arXiv:2511.10967 (v2), https://arxiv.org/abs/2511.10967v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import PaperLib.Probability.MonteCarlo.GaussianAcceptance
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Preliminaries and Setup for Random-Walk Metropolis–Hastings Autocovariance

This module formalizes Section 2 (`\section{Preliminaries}`) of `arXiv:2511.10967v2`:

1. **Continuous-state probability densities, moments, and cumulative distribution functions**:
   probability density predicates `IsProbDensity` and `IsTargetDensity`, mean `targetMean`,
   variance `targetVar`, cumulative distribution function `targetCDF` ($\Pi$), centered CDF
   `centeredTargetCDF` ($\Pi_\mu(x) = \Pi(x + \mu)$), and translated density `shiftedTarget`
   ($\pi_c(x) = \pi(x - c)$).
2. **Symmetry and unimodality**: `IsSymmetricAbout`, `IsSymmetric0`, `IsUnimodalAbout`,
   `IsUnimodal0`, `IsSymmetricUnimodalAbout`, and `IsSymmetricUnimodal0`.
3. **Metropolis–Hastings acceptance probabilities, transition kernel, and unit-lag covariance**:
   real-valued acceptance probability `mhAccept` ($\alpha(x, y)$) with bridge to
   `ProbabilityTheory.mhAcceptProb`, overall state acceptance rate `overallAcceptProb` ($r(x)$),
   random-walk proposal density `rwProposal` ($q(y \mid x) = \phi(y - x)$), detailed-balance flux
   identity `mul_mhAccept_eq_min` and `flux_balance_mhAccept`, one-step conditional expectation
   `mhCondMean`, stationary joint second moment `mhJointSecondMoment`, and stationary unit-lag
   autocovariance `mhUnitLagCov` ($\mathrm{Cov}(X_t, X_{t+1})$).

## Main declarations

* `Papers.arxiv_2511_10967.IsProbDensity`, `Papers.arxiv_2511_10967.IsTargetDensity`
* `Papers.arxiv_2511_10967.targetMean`, `Papers.arxiv_2511_10967.targetVar`
* `Papers.arxiv_2511_10967.targetCDF`, `Papers.arxiv_2511_10967.centeredTargetCDF`,
  `Papers.arxiv_2511_10967.shiftedTarget`
* `Papers.arxiv_2511_10967.IsSymmetricAbout`, `Papers.arxiv_2511_10967.IsSymmetric0`,
  `Papers.arxiv_2511_10967.IsUnimodalAbout`, `Papers.arxiv_2511_10967.IsUnimodal0`,
  `Papers.arxiv_2511_10967.IsSymmetricUnimodalAbout`,
  `Papers.arxiv_2511_10967.IsSymmetricUnimodal0`
* `Papers.arxiv_2511_10967.IsProposalDensity`, `Papers.arxiv_2511_10967.rwProposal`,
  `Papers.arxiv_2511_10967.mhAccept`, `Papers.arxiv_2511_10967.overallAcceptProb`,
  `Papers.arxiv_2511_10967.mhCondMean`, `Papers.arxiv_2511_10967.mhJointSecondMoment`,
  `Papers.arxiv_2511_10967.mhUnitLagCov`
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2511_10967

/-! ### Probability densities, moments, and cumulative distribution functions -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is a probability density function with respect to
Lebesgue measure if it is measurable, everywhere nonnegative, integrable, and integrates to $1$. -/
structure IsProbDensity (f : ℝ → ℝ) : Prop where
  /-- Measurability of the density. -/
  measurable : Measurable f
  /-- Nonnegativity of the density at every point. -/
  nonneg : ∀ x : ℝ, 0 ≤ f x
  /-- Integrability of the density over $\mathbb{R}$. -/
  integrable : Integrable f volume
  /-- Normalization $\int_{\mathbb{R}} f(x)\,\mathrm{d}x = 1$. -/
  integral_eq_one : ∫ x : ℝ, f x = 1

/-- Structural characterization of `IsProbDensity`. -/
@[simp, grind =]
theorem isProbDensity_iff {f : ℝ → ℝ} :
    IsProbDensity f ↔
      Measurable f ∧ (∀ x : ℝ, 0 ≤ f x) ∧ Integrable f volume ∧ ∫ x : ℝ, f x = 1 :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Standing target density assumptions from Section 2.2: $\pi$ is a probability density on
$\mathbb{R}$ with finite first and second moments. -/
structure IsTargetDensity (π : ℝ → ℝ) : Prop extends IsProbDensity π where
  /-- Integrability of $x \mapsto x\,\pi(x)$. -/
  integrable_mul_id : Integrable (fun x : ℝ ↦ x * π x) volume
  /-- Integrability of $x \mapsto x^2\,\pi(x)$. -/
  integrable_mul_sq : Integrable (fun x : ℝ ↦ x ^ 2 * π x) volume

/-- Structural characterization of `IsTargetDensity`. -/
@[simp, grind =]
theorem isTargetDensity_iff {π : ℝ → ℝ} :
    IsTargetDensity π ↔
      IsProbDensity π ∧
        Integrable (fun x : ℝ ↦ x * π x) volume ∧
        Integrable (fun x : ℝ ↦ x ^ 2 * π x) volume :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Mean $\mu = \int_{\mathbb{R}} x\,\pi(x)\,\mathrm{d}x$ of a target density $\pi$. -/
def targetMean (π : ℝ → ℝ) : ℝ := ∫ x : ℝ, x * π x

/-- Definitional formula for `targetMean`. -/
theorem targetMean_def (π : ℝ → ℝ) : targetMean π = ∫ x : ℝ, x * π x := by rfl

/-- Variance $\sigma_\pi^2 = \int_{\mathbb{R}} (x - \mu)^2\,\pi(x)\,\mathrm{d}x$ of a target
density $\pi$ with mean $\mu = \mathrm{targetMean}(\pi)$. -/
def targetVar (π : ℝ → ℝ) : ℝ := ∫ x : ℝ, (x - targetMean π) ^ 2 * π x

/-- Definitional formula for `targetVar`. -/
theorem targetVar_def (π : ℝ → ℝ) :
    targetVar π = ∫ x : ℝ, (x - targetMean π) ^ 2 * π x := by rfl

/-- For a target density $\pi$, the variance $\sigma_\pi^2$ is nonnegative. -/
theorem targetVar_nonneg {π : ℝ → ℝ} (hπ : IsProbDensity π) : 0 ≤ targetVar π := by
  rw [targetVar_def]
  exact integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hπ.nonneg x)

/-- Second moment decomposition $\sigma_\pi^2 = \int x^2\,\pi(x)\,\mathrm{d}x - \mu^2$ for a
target density $\pi$. -/
theorem targetVar_eq_second_moment_sub_sq {π : ℝ → ℝ} (hπ : IsTargetDensity π) :
    targetVar π = (∫ x : ℝ, x ^ 2 * π x) - (targetMean π) ^ 2 := by
  rw [targetVar_def]
  have hexp : (fun x : ℝ ↦ (x - targetMean π) ^ 2 * π x) =
      fun x : ℝ ↦ (x ^ 2 * π x - 2 * targetMean π * (x * π x)) + (targetMean π) ^ 2 * π x := by
    ext x; ring
  have hint1 : Integrable (fun x : ℝ ↦ x ^ 2 * π x - 2 * targetMean π * (x * π x)) volume :=
    hπ.integrable_mul_sq.sub (hπ.integrable_mul_id.const_mul (2 * targetMean π))
  have hint2 : Integrable (fun x : ℝ ↦ (targetMean π) ^ 2 * π x) volume :=
    hπ.integrable.const_mul ((targetMean π) ^ 2)
  rw [hexp, integral_add hint1 hint2,
    integral_sub hπ.integrable_mul_sq (hπ.integrable_mul_id.const_mul (2 * targetMean π)),
    integral_const_mul, integral_const_mul, ← targetMean_def, hπ.integral_eq_one]
  ring

/-- Integrability of $(x - c)^2 \pi(x)$ for any constant $c \in \mathbb{R}$. -/
theorem IsTargetDensity.integrable_sub_sq_mul {π : ℝ → ℝ} (hπ : IsTargetDensity π) (c : ℝ) :
    Integrable (fun x : ℝ ↦ (x - c) ^ 2 * π x) volume := by
  have hexp : (fun x : ℝ ↦ (x - c) ^ 2 * π x) =
      fun x : ℝ ↦ (x ^ 2 * π x - 2 * c * (x * π x)) + c ^ 2 * π x := by
    ext x; ring
  rw [hexp]
  exact (hπ.integrable_mul_sq.sub (hπ.integrable_mul_id.const_mul (2 * c))).add
    (hπ.integrable.const_mul (c ^ 2))

/-- Cumulative distribution function $\Pi(x) = \int_{(-\infty, x]} \pi(t)\,\mathrm{d}t$ associated
with a density $\pi$ (Section 2.2). -/
def targetCDF (π : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Iic x, π t

/-- Definitional formula for `targetCDF`. -/
theorem targetCDF_def (π : ℝ → ℝ) : targetCDF π = fun x : ℝ ↦ ∫ t in Iic x, π t := by rfl

/-- Pointwise evaluation of `targetCDF`. -/
@[simp, grind =]
theorem targetCDF_apply (π : ℝ → ℝ) (x : ℝ) : targetCDF π x = ∫ t in Iic x, π t := by rfl

/-- Centered cumulative distribution function $\Pi_\mu(x) := \Pi(x + \mu)$ from Theorem 3.4. -/
def centeredTargetCDF (π : ℝ → ℝ) (μ x : ℝ) : ℝ := targetCDF π (x + μ)

/-- Definitional formula for `centeredTargetCDF`. -/
theorem centeredTargetCDF_def (π : ℝ → ℝ) (μ : ℝ) :
    centeredTargetCDF π μ = fun x : ℝ ↦ targetCDF π (x + μ) := by rfl

/-- Pointwise evaluation of `centeredTargetCDF`. -/
@[simp, grind =]
theorem centeredTargetCDF_apply (π : ℝ → ℝ) (μ x : ℝ) :
    centeredTargetCDF π μ x = targetCDF π (x + μ) := by rfl

/-- At $\mu = 0$, the centered CDF coincides with `targetCDF`. -/
theorem centeredTargetCDF_zero (π : ℝ → ℝ) (x : ℝ) :
    centeredTargetCDF π 0 x = targetCDF π x := by
  simp [centeredTargetCDF]

/-- Translated target density $\pi_c(x) := \pi(x - c)$ from Corollary 3.2. -/
def shiftedTarget (π : ℝ → ℝ) (c x : ℝ) : ℝ := π (x - c)

/-- Definitional formula for `shiftedTarget`. -/
theorem shiftedTarget_def (π : ℝ → ℝ) (c : ℝ) :
    shiftedTarget π c = fun x : ℝ ↦ π (x - c) := by rfl

/-- Pointwise evaluation of `shiftedTarget`. -/
@[simp, grind =]
theorem shiftedTarget_apply (π : ℝ → ℝ) (c x : ℝ) :
    shiftedTarget π c x = π (x - c) := by rfl

/-- For a probability density $\pi$, the cumulative distribution function satisfies
$0 \le \Pi(x) \le 1$ and $1 - \Pi(x) = \int_{(x, \infty)} \pi(t)\,\mathrm{d}t$. -/
theorem targetCDF_nonneg {π : ℝ → ℝ} (hπ : IsProbDensity π) (x : ℝ) :
    0 ≤ targetCDF π x := by
  rw [targetCDF_apply]
  exact setIntegral_nonneg measurableSet_Iic fun t _ ↦ hπ.nonneg t

/-- Complementary cumulative distribution formula
$1 - \Pi(x) = \int_{(x, \infty)} \pi(t)\,\mathrm{d}t$. -/
theorem one_sub_targetCDF_eq_integral_Ioi {π : ℝ → ℝ} (hπ : IsProbDensity π) (x : ℝ) :
    1 - targetCDF π x = ∫ t in Ioi x, π t := by
  have hsplit := integral_add_compl (s := Iic x) measurableSet_Iic hπ.integrable
  rw [compl_Iic, hπ.integral_eq_one, ← targetCDF_apply] at hsplit
  linarith

/-- For a probability density $\pi$, $\Pi(x) \le 1$ for all $x \in \mathbb{R}$. -/
theorem targetCDF_le_one {π : ℝ → ℝ} (hπ : IsProbDensity π) (x : ℝ) :
    targetCDF π x ≤ 1 := by
  have h : 0 ≤ 1 - targetCDF π x := by
    rw [one_sub_targetCDF_eq_integral_Ioi hπ x]
    exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦ hπ.nonneg t
  linarith

/-- Monotonicity of `targetCDF` for a probability density $\pi$. -/
theorem monotone_targetCDF {π : ℝ → ℝ} (hπ : IsProbDensity π) :
    Monotone (targetCDF π) := by
  intro x y hxy
  rw [targetCDF_apply, targetCDF_apply]
  exact setIntegral_mono_set hπ.integrable.integrableOn (ae_of_all _ hπ.nonneg)
    (Eventually.of_forall (Iic_subset_Iic.mpr hxy))

/-! ### Symmetry and unimodality of densities -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is symmetric about $\mu \in \mathbb{R}$ if
$f(\mu - x) = f(\mu + x)$ for all $x \in \mathbb{R}$. -/
def IsSymmetricAbout (f : ℝ → ℝ) (μ : ℝ) : Prop :=
  ∀ x : ℝ, f (μ - x) = f (μ + x)

/-- Definitional unfolding of `IsSymmetricAbout`. -/
theorem isSymmetricAbout_def (f : ℝ → ℝ) (μ : ℝ) :
    IsSymmetricAbout f μ = (∀ x : ℝ, f (μ - x) = f (μ + x)) := by rfl

/-- Characterization of `IsSymmetricAbout`. -/
@[simp, grind =]
theorem isSymmetricAbout_iff {f : ℝ → ℝ} {μ : ℝ} :
    IsSymmetricAbout f μ ↔ ∀ x : ℝ, f (μ - x) = f (μ + x) := by rfl

/-- A function $\phi : \mathbb{R} \to \mathbb{R}$ is symmetric about $0$ (even) if
$\phi(-x) = \phi(x)$ for all $x \in \mathbb{R}$. -/
def IsSymmetric0 (ϕ : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, ϕ (-x) = ϕ x

/-- Definitional unfolding of `IsSymmetric0`. -/
theorem isSymmetric0_def (ϕ : ℝ → ℝ) :
    IsSymmetric0 ϕ = (∀ x : ℝ, ϕ (-x) = ϕ x) := by rfl

/-- Characterization of `IsSymmetric0`. -/
@[simp, grind =]
theorem isSymmetric0_iff {ϕ : ℝ → ℝ} :
    IsSymmetric0 ϕ ↔ ∀ x : ℝ, ϕ (-x) = ϕ x := by rfl

/-- Symmetry about $0$ is equivalent to `IsSymmetricAbout ϕ 0`. -/
theorem isSymmetricAbout_zero_iff {ϕ : ℝ → ℝ} :
    IsSymmetricAbout ϕ 0 ↔ IsSymmetric0 ϕ := by
  simp [IsSymmetricAbout, IsSymmetric0]

/-- If $\phi$ is symmetric about $0$, then $\phi(y - x) = \phi(x - y)$ and
$\phi(|x|) = \phi(x)$. -/
theorem IsSymmetric0.sub_comm {ϕ : ℝ → ℝ} (hϕ : IsSymmetric0 ϕ) (x y : ℝ) :
    ϕ (y - x) = ϕ (x - y) := by
  have h := hϕ (x - y)
  rwa [neg_sub] at h

/-- If $\phi$ is symmetric about $0$, then $\phi(|x|) = \phi(x)$ for all $x \in \mathbb{R}$. -/
theorem IsSymmetric0.abs_eq {ϕ : ℝ → ℝ} (hϕ : IsSymmetric0 ϕ) (x : ℝ) :
    ϕ |x| = ϕ x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, hϕ x]

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is unimodal about $\mu \in \mathbb{R}$ if it is
nondecreasing on $(-\infty, \mu]$ and nonincreasing on $[\mu, \infty)$. -/
def IsUnimodalAbout (f : ℝ → ℝ) (μ : ℝ) : Prop :=
  (∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → f (μ + y) ≤ f (μ + x)) ∧
    (∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → f (μ - y) ≤ f (μ - x))

/-- Definitional unfolding of `IsUnimodalAbout`. -/
theorem isUnimodalAbout_def (f : ℝ → ℝ) (μ : ℝ) :
    IsUnimodalAbout f μ =
      ((∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → f (μ + y) ≤ f (μ + x)) ∧
        (∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → f (μ - y) ≤ f (μ - x))) := by rfl

/-- Characterization of `IsUnimodalAbout`. -/
@[simp, grind =]
theorem isUnimodalAbout_iff {f : ℝ → ℝ} {μ : ℝ} :
    IsUnimodalAbout f μ ↔
      (∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → f (μ + y) ≤ f (μ + x)) ∧
        (∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → f (μ - y) ≤ f (μ - x)) := by rfl

/-- A function $\phi : \mathbb{R} \to \mathbb{R}$ is unimodal about $0$ if $\phi$ is nonincreasing
on $[0, \infty)$ and nondecreasing on $(-\infty, 0]$. -/
def IsUnimodal0 (ϕ : ℝ → ℝ) : Prop :=
  AntitoneOn ϕ (Ici 0) ∧ MonotoneOn ϕ (Iic 0)

/-- Definitional unfolding of `IsUnimodal0`. -/
theorem isUnimodal0_def (ϕ : ℝ → ℝ) :
    IsUnimodal0 ϕ = (AntitoneOn ϕ (Ici 0) ∧ MonotoneOn ϕ (Iic 0)) := by rfl

/-- Characterization of `IsUnimodal0`. -/
@[simp, grind =]
theorem isUnimodal0_iff {ϕ : ℝ → ℝ} :
    IsUnimodal0 ϕ ↔ AntitoneOn ϕ (Ici 0) ∧ MonotoneOn ϕ (Iic 0) := by rfl

/-- A function $f : \mathbb{R} \to \mathbb{R}$ is symmetric and unimodal about $\mu$ if it is
symmetric about $\mu$ and nonincreasing as distance from $\mu$ increases. -/
structure IsSymmetricUnimodalAbout (f : ℝ → ℝ) (μ : ℝ) : Prop where
  /-- Symmetry about $\mu$: $f(\mu - x) = f(\mu + x)$. -/
  symm : IsSymmetricAbout f μ
  /-- Radial monotonicity: for $0 \le x \le y$, $f(\mu + y) \le f(\mu + x)$. -/
  antitone_add : ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → f (μ + y) ≤ f (μ + x)

/-- Structural characterization of `IsSymmetricUnimodalAbout`. -/
@[simp, grind =]
theorem isSymmetricUnimodalAbout_iff {f : ℝ → ℝ} {μ : ℝ} :
    IsSymmetricUnimodalAbout f μ ↔
      IsSymmetricAbout f μ ∧ ∀ ⦃x y : ℝ⦄, 0 ≤ x → x ≤ y → f (μ + y) ≤ f (μ + x) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- A function $\phi : \mathbb{R} \to \mathbb{R}$ is symmetric and unimodal about $0$ if it is
even and nonincreasing on $[0, \infty)$. -/
structure IsSymmetricUnimodal0 (ϕ : ℝ → ℝ) : Prop where
  /-- Symmetry about $0$: $\phi(-x) = \phi(x)$. -/
  symm : IsSymmetric0 ϕ
  /-- Monotone decrease on $[0, \infty)$. -/
  antitoneOn : AntitoneOn ϕ (Ici 0)

/-- Structural characterization of `IsSymmetricUnimodal0`. -/
@[simp, grind =]
theorem isSymmetricUnimodal0_iff {ϕ : ℝ → ℝ} :
    IsSymmetricUnimodal0 ϕ ↔ IsSymmetric0 ϕ ∧ AntitoneOn ϕ (Ici 0) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- If $\phi$ is symmetric and unimodal about $0$, then $|x| \le |y|$ implies
$\phi(y) \le \phi(x)$. -/
theorem IsSymmetricUnimodal0.le_of_abs_le {ϕ : ℝ → ℝ} (hϕ : IsSymmetricUnimodal0 ϕ)
    {x y : ℝ} (hxy : |x| ≤ |y|) : ϕ y ≤ ϕ x := by
  rw [← hϕ.symm.abs_eq y, ← hϕ.symm.abs_eq x]
  exact hϕ.antitoneOn (abs_nonneg x) (abs_nonneg y) hxy

/-- Symmetry and unimodality about $0$ is equivalent to `IsSymmetricUnimodalAbout ϕ 0`. -/
theorem isSymmetricUnimodalAbout_zero_iff {ϕ : ℝ → ℝ} :
    IsSymmetricUnimodalAbout ϕ 0 ↔ IsSymmetricUnimodal0 ϕ := by
  rw [isSymmetricUnimodalAbout_iff, isSymmetricUnimodal0_iff, isSymmetricAbout_zero_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hx y hy hxy ↦ ?_, fun h x y hx hxy ↦ ?_⟩
  · simpa using h hx hxy
  · simpa using h hx (hx.trans hxy) hxy

/-! ### Metropolis–Hastings acceptance probability, kernel expectation, and unit-lag covariance -/

/-- A function $q : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is a Markov proposal transition
density if $q(x, y)$ (representing $q(y \mid x)$ in the paper's notation) is jointly measurable,
nonnegative, and satisfies $\int_{\mathbb{R}} q(x, y)\,\mathrm{d}y = 1$ for every current state
$x \in \mathbb{R}$. -/
structure IsProposalDensity (q : ℝ → ℝ → ℝ) : Prop where
  /-- Joint measurability of $(x, y) \mapsto q(x, y)$. -/
  measurable : Measurable (Function.uncurry q)
  /-- Nonnegativity $q(x, y) \ge 0$. -/
  nonneg : ∀ x y : ℝ, 0 ≤ q x y
  /-- Slice integrability of $y \mapsto q(x, y)$ for every current state $x$. -/
  integrable : ∀ x : ℝ, Integrable (q x) volume
  /-- Conditional density normalization $\int_{\mathbb{R}} q(x, y)\,\mathrm{d}y = 1$. -/
  integral_eq_one : ∀ x : ℝ, ∫ y : ℝ, q x y = 1

/-- Structural characterization of `IsProposalDensity`. -/
@[simp, grind =]
theorem isProposalDensity_iff {q : ℝ → ℝ → ℝ} :
    IsProposalDensity q ↔
      Measurable (Function.uncurry q) ∧
        (∀ x y : ℝ, 0 ≤ q x y) ∧
        (∀ x : ℝ, Integrable (q x) volume) ∧
        (∀ x : ℝ, ∫ y : ℝ, q x y = 1) :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Random-walk proposal density $q(y \mid x) = \phi(y - x)$ generated by an increment density
$\phi$ on $\mathbb{R}$ (Section 2.2 and Equation (3)). -/
def rwProposal (ϕ : ℝ → ℝ) (x y : ℝ) : ℝ := ϕ (y - x)

/-- Definitional formula for `rwProposal`. -/
theorem rwProposal_def (ϕ : ℝ → ℝ) : rwProposal ϕ = fun x y : ℝ ↦ ϕ (y - x) := by rfl

/-- Pointwise evaluation of `rwProposal`. -/
@[simp, grind =]
theorem rwProposal_apply (ϕ : ℝ → ℝ) (x y : ℝ) : rwProposal ϕ x y = ϕ (y - x) := by rfl

/-- If $\phi$ is a probability density on $\mathbb{R}$, then `rwProposal ϕ` is a Markov proposal
transition density. -/
theorem IsProbDensity.isProposalDensity_rwProposal {ϕ : ℝ → ℝ} (hϕ : IsProbDensity ϕ) :
    IsProposalDensity (rwProposal ϕ) := by
  refine ⟨hϕ.measurable.comp (measurable_snd.sub measurable_fst),
    fun x y ↦ hϕ.nonneg (y - x),
    fun x ↦ hϕ.integrable.comp_sub_right x,
    fun x ↦ ?_⟩
  simp only [rwProposal_apply]
  rw [integral_sub_right_eq_self ϕ x, hϕ.integral_eq_one]

/-- When $\phi$ is symmetric about $0$, `rwProposal ϕ` is a symmetric proposal density:
$q(y \mid x) = q(x \mid y)$. -/
theorem IsSymmetric0.rwProposal_symm {ϕ : ℝ → ℝ} (hϕ : IsSymmetric0 ϕ) (x y : ℝ) :
    rwProposal ϕ x y = rwProposal ϕ y x := by
  simp only [rwProposal_apply]
  exact hϕ.sub_comm x y

/-- Real-valued Metropolis–Hastings acceptance probability
$\alpha(x, y) = \min\bigl(1, \frac{\pi(y)\,q(x \mid y)}{\pi(x)\,q(y \mid x)}\bigr)$ from
Section 2.1, defaulting to $1$ on the zero-flux set $\pi(x)\,q(y \mid x) = 0$ in agreement with
`ProbabilityTheory.mhAcceptProb`. -/
def mhAccept (π : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  if π x * q x y = 0 then 1 else min 1 ((π y * q y x) / (π x * q x y))

/-- Definitional formula for `mhAccept`. -/
theorem mhAccept_def (π : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (x y : ℝ) :
    mhAccept π q x y =
      if π x * q x y = 0 then 1 else min 1 ((π y * q y x) / (π x * q x y)) := by rfl

/-- When $\pi(x)\,q(y \mid x) = 0$, `mhAccept π q x y = 1`. -/
@[simp, grind =]
theorem mhAccept_of_mul_eq_zero {π : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {x y : ℝ}
    (h0 : π x * q x y = 0) : mhAccept π q x y = 1 := by
  simp [mhAccept, h0]

/-- When $\pi(x)\,q(y \mid x) \neq 0$, `mhAccept π q x y` equals the truncated Hastings ratio. -/
theorem mhAccept_of_mul_ne_zero {π : ℝ → ℝ} {q : ℝ → ℝ → ℝ} {x y : ℝ}
    (h0 : π x * q x y ≠ 0) :
    mhAccept π q x y = min 1 ((π y * q y x) / (π x * q x y)) := by
  simp [mhAccept, h0]

/-- Bridge between `mhAccept` and `ProbabilityTheory.mhAcceptProb` on nonnegative real densities. -/
theorem mhAccept_eq_toReal_mhAcceptProb {π : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hq : ∀ x y, 0 ≤ q x y) (x y : ℝ) :
    mhAccept π q x y =
      (ProbabilityTheory.mhAcceptProb (fun z ↦ ENNReal.ofReal (π z))
        (fun u v ↦ ENNReal.ofReal (q u v)) x y).toReal := by
  symm
  exact ProbabilityTheory.mhAcceptProb_ofReal_toReal (hπ x) (hπ y) (hq x y) (hq y x)

/-- For nonnegative densities $\pi$ and $q$, `0 ≤ mhAccept π q x y`. -/
theorem mhAccept_nonneg {π : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hq : ∀ x y, 0 ≤ q x y) (x y : ℝ) :
    0 ≤ mhAccept π q x y := by
  rw [mhAccept_eq_toReal_mhAcceptProb hπ hq]
  exact ENNReal.toReal_nonneg

/-- For all $x, y \in \mathbb{R}$, `mhAccept π q x y ≤ 1`. -/
theorem mhAccept_le_one (π : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (x y : ℝ) :
    mhAccept π q x y ≤ 1 := by
  rw [mhAccept_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left 1 _

/-- Detailed-balance directed flux identity: for nonnegative $\pi$ and $q$,
$\pi(x)\,q(y \mid x)\,\alpha(x, y) = \min\bigl(\pi(x)\,q(y \mid x), \pi(y)\,q(x \mid y)\bigr)$. -/
theorem mul_mhAccept_eq_min {π : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hq : ∀ x y, 0 ≤ q x y) (x y : ℝ) :
    π x * q x y * mhAccept π q x y = min (π x * q x y) (π y * q y x) := by
  have h1 : 0 ≤ π x * q x y := mul_nonneg (hπ x) (hq x y)
  have h2 : 0 ≤ π y * q y x := mul_nonneg (hπ y) (hq y x)
  by_cases h0 : π x * q x y = 0
  · simp [h0, min_eq_left h2]
  · rw [mhAccept_of_mul_ne_zero h0, mul_min_of_nonneg _ _ h1, mul_one,
      mul_div_cancel₀ _ h0]

/-- Pointwise reversibility (detailed balance) of the Metropolis–Hastings acceptance flux:
$\pi(x)\,q(y \mid x)\,\alpha(x, y) = \pi(y)\,q(x \mid y)\,\alpha(y, x)$ (Section 3, Proof of
Lemma 3.1). -/
theorem flux_balance_mhAccept {π : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hq : ∀ x y, 0 ≤ q x y) (x y : ℝ) :
    π x * q x y * mhAccept π q x y = π y * q y x * mhAccept π q y x := by
  rw [mul_mhAccept_eq_min hπ hq x y, mul_mhAccept_eq_min hπ hq y x, min_comm]

/-- For a symmetric proposal $q(y \mid x) = q(x \mid y)$, the directed flux simplifies to
$\pi(x)\,q(y \mid x)\,\alpha(x, y) = q(y \mid x)\,\min(\pi(x), \pi(y))$ (Equation (4)). -/
theorem mul_mhAccept_eq_mul_min_of_symm {π : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hq : ∀ x y, 0 ≤ q x y) (hsym : ∀ x y, q x y = q y x) (x y : ℝ) :
    π x * q x y * mhAccept π q x y = q x y * min (π x) (π y) := by
  rw [mul_mhAccept_eq_min hπ hq x y, ← hsym x y, mul_comm (π x) (q x y),
    mul_comm (π y) (q x y), ← mul_min_of_nonneg _ _ (hq x y)]

/-- Overall acceptance probability at state $x$:
$r(x) = \int_{\mathbb{R}} \alpha(x, y)\,q(y \mid x)\,\mathrm{d}y$ (Section 2.1). -/
def overallAcceptProb (π : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, mhAccept π q x y * q x y

/-- Definitional formula for `overallAcceptProb`. -/
theorem overallAcceptProb_def (π : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (x : ℝ) :
    overallAcceptProb π q x = ∫ y : ℝ, mhAccept π q x y * q x y := by rfl

/-- Pointwise evaluation of `overallAcceptProb`. -/
@[simp, grind =]
theorem overallAcceptProb_apply (π : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (x : ℝ) :
    overallAcceptProb π q x = ∫ y : ℝ, mhAccept π q x y * q x y := by rfl

/-- One-step conditional expectation $\mathbb{E}[X_{t+1} \mid X_t = x]$ under the
Metropolis–Hastings transition kernel
$\mathcal{K}(x, y) = \alpha(x, y)\,q(y \mid x) + \delta(y - x)\,(1 - r(x))$ (Section 3, Proof of
Lemma 3.1):
$\mathbb{E}[X_{t+1} \mid X_t = x] = \int_{\mathbb{R}} y\,\alpha(x, y)\,q(y \mid x)\,\mathrm{d}y +
x\,(1 - r(x))$. -/
def mhCondMean (π : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y : ℝ, y * mhAccept π q x y * q x y) + x * (1 - overallAcceptProb π q x)

/-- Definitional formula for `mhCondMean`. -/
theorem mhCondMean_def (π : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (x : ℝ) :
    mhCondMean π q x =
      (∫ y : ℝ, y * mhAccept π q x y * q x y) + x * (1 - overallAcceptProb π q x) := by rfl

/-- Pointwise evaluation of `mhCondMean`. -/
@[simp, grind =]
theorem mhCondMean_apply (π : ℝ → ℝ) (q : ℝ → ℝ → ℝ) (x : ℝ) :
    mhCondMean π q x =
      (∫ y : ℝ, y * mhAccept π q x y * q x y) + x * (1 - overallAcceptProb π q x) := by rfl

/-- Stationary joint second moment $\mathbb{E}[X_t X_{t+1}] =
\int_{\mathbb{R}} \mathbb{E}[X_{t+1} \mid X_t = x]\,x\,\pi(x)\,\mathrm{d}x$ under $X_t \sim \pi$
(Section 3, Proof of Lemma 3.1). -/
def mhJointSecondMoment (π : ℝ → ℝ) (q : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, mhCondMean π q x * x * π x

/-- Definitional formula for `mhJointSecondMoment`. -/
theorem mhJointSecondMoment_def (π : ℝ → ℝ) (q : ℝ → ℝ → ℝ) :
    mhJointSecondMoment π q = ∫ x : ℝ, mhCondMean π q x * x * π x := by rfl

/-- Stationary unit-lag autocovariance
$\mathrm{Cov}(X_t, X_{t+1}) = \mathbb{E}[X_t X_{t+1}] - \mathbb{E}[X_t]\,\mathbb{E}[X_{t+1}]$
of a stationary Metropolis–Hastings chain with target density $\pi$ and proposal density $q$
(Section 2.3 and Section 3, Proof of Lemma 3.1). -/
def mhUnitLagCov (π : ℝ → ℝ) (q : ℝ → ℝ → ℝ) : ℝ :=
  mhJointSecondMoment π q - targetMean π * targetMean π

/-- Definitional formula for `mhUnitLagCov`. -/
theorem mhUnitLagCov_def (π : ℝ → ℝ) (q : ℝ → ℝ → ℝ) :
    mhUnitLagCov π q = mhJointSecondMoment π q - targetMean π * targetMean π := by rfl

end Papers.arxiv_2511_10967

end

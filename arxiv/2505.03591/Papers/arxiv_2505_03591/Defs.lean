module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Borgers, Natasa Dragovic, Arkadz
   Kirshtein, "Candidate Voter Dynamics", arXiv:2505.03591 (v2),
   https://arxiv.org/abs/2505.03591v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Candidate Voter Dynamics: Definitions

Core definitions for the coupled Hegselmann–Krause electorate and opportunistic candidate
dynamics model of Borgers, Dragovic, and Kirshtein (`arXiv:2505.03591v2`).

## Main declarations

* `interactionKernel`: bounded-confidence voter interaction function
  `\eta_\nu(z) = \max(1 - z / \nu, 0)`.
* `diracOpinionMeasure`: weighted empirical Dirac opinion measure `\sum_i w_i \delta_{X_i}`.
* `riemannGridWeights`, `riemannGridPositions`, `riemannGridMeasure`: uniform Riemann-sum
  Dirac discretization of a Borel probability measure on `\mathbb{R}`.
* `gaussianKernel`, `smoothOpinionDensity`: Gaussian-mollified empirical opinion density.
* `hermiteCubicPoly`, `initialOpinionDensity`: unique Hermite cubic polynomial
  `2x^3 - 3x^2 + 1` and its even compactly supported `C^1` density extension on `[-1, 1]`.
* `hkParticleRhs`, `IsHkParticleSolution`, `continuousVelocity`, `IsContinuousHkSolution`:
  discrete particle Hegselmann–Krause ODE system and continuous continuity PDE.
* `loyaltyFactor`, `xiWidth`, `twoCandidateShareL`, `twoCandidateShareR`,
  `twoCandidateShareLEval`, `twoCandidateShareREval`, `twoCandidateDerivLEval`,
  `twoCandidateDerivREval`, `IsTwoCandidateSeparatedSol`, `IsTwoCandidateCoalescedSol`:
  two-candidate vote shares, closed-form Gaussian–error-function evaluations, partial
  derivatives, and separated/coalesced steepest-ascent dynamics.
* `threeCandidateShareL`, `threeCandidateShareM`, `threeCandidateShareR`,
  `threeCandidateShareLEval`, `threeCandidateShareMEval`, `threeCandidateShareREval`,
  `threeCandidateDerivLEval`, `threeCandidateDerivMEval`, `threeCandidateDerivMEvalPaper`,
  `threeCandidateDerivREval`, `IsThreeCandidateSol`: three-candidate vote shares, closed-form
  evaluations, partial derivatives, and steepest-ascent dynamics.

## Source correspondence

* `Candidate_voter_arxiv_version.tex` (`arXiv:2505.03591v2`):
  Sections 2, 3, 3.1, and 5.

## Formalization notes

* Equation (28) (`Candidate_voter_arxiv_version.tex:556-570`) for `\partial S_M / \partial m`
  reverses the signs of the `\frac{\sigma}{\gamma}\frac{m-\ell}{2}` and
  `\frac{\sigma}{\gamma}\frac{r-m}{2}` terms as well as the leading signs of both Gaussian
  boundary terms; `threeCandidateDerivMEval` gives the exact derivative while
  `threeCandidateDerivMEvalPaper` records the verbatim printed formula. See
  `Papers/arxiv_2505_03591/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2505_03591

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

/-! ### Section 2: Voter dynamics -/

/-- Bounded-confidence voter interaction function `\eta_\nu(z) = \max(1 - z / \nu, 0)`.
Source correspondence: `eq:def_eta` (`Candidate_voter_arxiv_version.tex:234-237`). -/
noncomputable def interactionKernel (ν z : ℝ) : ℝ :=
  max (1 - z / ν) 0

/-- Unfolding lemma for `interactionKernel`. -/
theorem interactionKernel_def (ν z : ℝ) :
    interactionKernel ν z = max (1 - z / ν) 0 := rfl

/-- At zero opinion distance and positive confidence radius, the bounded-confidence interaction
weight equals `1`. -/
@[simp]
theorem interactionKernel_zero {ν : ℝ} (_hν : 0 < ν) :
    interactionKernel ν 0 = 1 := by
  simp [interactionKernel_def]

/-- For positive confidence radius and nonnegative distance, the bounded-confidence interaction
weight is nonnegative. -/
theorem interactionKernel_nonneg {ν z : ℝ} (_hν : 0 < ν) (_hz : 0 ≤ z) :
    0 ≤ interactionKernel ν z :=
  le_max_right _ _

/-- For nonnegative distances and positive confidence radius, `interactionKernel ν z ≤ 1`. -/
theorem interactionKernel_le_one {ν z : ℝ} (hν : 0 < ν) (hz : 0 ≤ z) :
    interactionKernel ν z ≤ 1 := by
  rw [interactionKernel_def]
  exact max_le (sub_le_self 1 (div_nonneg hz hν.le)) zero_le_one

/-- Beyond the confidence radius `ν`, the interaction weight vanishes. -/
theorem interactionKernel_eq_zero_of_le {ν z : ℝ} (hν : 0 < ν) (hz : ν ≤ z) :
    interactionKernel ν z = 0 := by
  rw [interactionKernel_def, max_eq_right_iff, sub_nonpos, le_div_iff₀ hν]
  linarith

/-- Weighted empirical Dirac opinion measure `\sum_{i=0}^{n-1} w_i \delta_{X_i}` on `\mathbb{R}`.
Source correspondence: `eq:weighted_sum_of_diracs` (`Candidate_voter_arxiv_version.tex:193-196`). -/
noncomputable def diracOpinionMeasure {n : ℕ} (w X : Fin n → ℝ) : Measure ℝ :=
  ∑ i : Fin n, ENNReal.ofReal (w i) • Measure.dirac (X i)

/-- Unfolding lemma for `diracOpinionMeasure`. -/
theorem diracOpinionMeasure_def {n : ℕ} (w X : Fin n → ℝ) :
    diracOpinionMeasure w X = ∑ i : Fin n, ENNReal.ofReal (w i) • Measure.dirac (X i) := rfl

/-- Integer grid index `i \in \{-n+1, \dots, n-1\}` corresponding to `k : Fin (2 * n - 1)`. -/
def gridIndex (n : ℕ) (k : Fin (2 * n - 1)) : ℤ :=
  (k : ℤ) - ((n : ℤ) - 1)

/-- Half-open grid cell `[(i - 1/2) \Delta x, (i + 1/2) \Delta x)`. -/
noncomputable def gridCell (i : ℤ) (dx : ℝ) : Set ℝ :=
  Ico (((i : ℝ) - 1 / 2) * dx) (((i : ℝ) + 1 / 2) * dx)

/-- Unnormalized total probability mass captured by the symmetric grid cells for `n`
and `\Delta x`. -/
noncomputable def riemannGridMass (μ : ProbabilityMeasure ℝ) (n : ℕ) (dx : ℝ) : ℝ :=
  ∑ k : Fin (2 * n - 1), (μ : Measure ℝ).real (gridCell (gridIndex n k) dx)

/-- Normalized Riemann-sum discretization weights `w_i` for a Borel probability measure `\mu`.
Source correspondence: `weights` (`Candidate_voter_arxiv_version.tex:208-211`). -/
noncomputable def riemannGridWeights (μ : ProbabilityMeasure ℝ) (n : ℕ) (dx : ℝ)
    (k : Fin (2 * n - 1)) : ℝ :=
  (μ : Measure ℝ).real (gridCell (gridIndex n k) dx) / riemannGridMass μ n dx

/-- Grid node positions `i \Delta x` for `i \in \{-n+1, \dots, n-1\}`. -/
noncomputable def riemannGridPositions (n : ℕ) (dx : ℝ) (k : Fin (2 * n - 1)) : ℝ :=
  (gridIndex n k : ℝ) * dx

/-- Discrete Riemann-sum Dirac approximation `\sum_{i=-n+1}^{n-1} w_i \delta_{i \Delta x}`.
Source correspondence: `dirac_sum` (`Candidate_voter_arxiv_version.tex:213-216`). -/
noncomputable def riemannGridMeasure (μ : ProbabilityMeasure ℝ) (n : ℕ) (dx : ℝ) : Measure ℝ :=
  diracOpinionMeasure (riemannGridWeights μ n dx) (riemannGridPositions n dx)

/-- One-dimensional Gaussian mollifier
`\varphi_\sigma(x) = e^{-x^2/(2\sigma^2)} / \sqrt{2\pi\sigma^2}`.
Source correspondence: `smooth` (`Candidate_voter_arxiv_version.tex:248-251`). -/
noncomputable def gaussianKernel (σ x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * σ ^ 2)) / Real.sqrt (2 * Real.pi * σ ^ 2)

/-- Unfolding lemma for `gaussianKernel`. -/
theorem gaussianKernel_def (σ x : ℝ) :
    gaussianKernel σ x =
      Real.exp (-x ^ 2 / (2 * σ ^ 2)) / Real.sqrt (2 * Real.pi * σ ^ 2) := rfl

/-- Gaussian-smoothed empirical opinion density `\sum_{i=0}^{n-1} w_i \varphi_\sigma(x - X_i)`.
Source correspondence: `smooth` (`Candidate_voter_arxiv_version.tex:248-251`). -/
noncomputable def smoothOpinionDensity {n : ℕ} (w X : Fin n → ℝ) (σ x : ℝ) : ℝ :=
  ∑ i : Fin n, w i * gaussianKernel σ (x - X i)

/-- Unfolding lemma for `smoothOpinionDensity`. -/
theorem smoothOpinionDensity_def {n : ℕ} (w X : Fin n → ℝ) (σ x : ℝ) :
    smoothOpinionDensity w X σ x = ∑ i : Fin n, w i * gaussianKernel σ (x - X i) := rfl

/-- Cubic Hermite polynomial `p(x) = 2x^3 - 3x^2 + 1` on `[0, 1]`.
Source correspondence: `eq:initial_density` (`Candidate_voter_arxiv_version.tex:256-259`). -/
noncomputable def hermiteCubicPoly : Polynomial ℝ :=
  Polynomial.C 2 * Polynomial.X ^ 3 - Polynomial.C 3 * Polynomial.X ^ 2 + 1

/-- Unfolding lemma for `hermiteCubicPoly`. -/
theorem hermiteCubicPoly_def :
    hermiteCubicPoly =
      Polynomial.C 2 * Polynomial.X ^ 3 - Polynomial.C 3 * Polynomial.X ^ 2 + 1 :=
  rfl

/-- Evaluation of `hermiteCubicPoly` at a real number `x`. -/
@[simp]
theorem hermiteCubicPoly_eval (x : ℝ) :
    hermiteCubicPoly.eval x = 2 * x ^ 3 - 3 * x ^ 2 + 1 := by
  simp [hermiteCubicPoly_def]

/-- Even compactly supported initial opinion density `f(x) = 2 x^2 |x| - 3 x^2 + 1` on `[-1, 1]`
and `0` outside `[-1, 1]`.
Source correspondence: `eq:initial_density` (`Candidate_voter_arxiv_version.tex:261-267`). -/
noncomputable def initialOpinionDensity (x : ℝ) : ℝ :=
  if |x| ≤ 1 then 2 * x ^ 2 * |x| - 3 * x ^ 2 + 1 else 0

/-- Unfolding lemma for `initialOpinionDensity`. -/
theorem initialOpinionDensity_def (x : ℝ) :
    initialOpinionDensity x = if |x| ≤ 1 then 2 * x ^ 2 * |x| - 3 * x ^ 2 + 1 else 0 := rfl

/-- Right-hand side of the particle Hegselmann–Krause ODE for cluster `i`.
Source correspondence: `time_evolution` (`Candidate_voter_arxiv_version.tex:223-226`). -/
noncomputable def hkParticleRhs {n : ℕ} (ν : ℝ) (w x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, interactionKernel ν |x j - x i| * w j * (x j - x i)

/-- Unfolding lemma for `hkParticleRhs`. -/
theorem hkParticleRhs_def {n : ℕ} (ν : ℝ) (w x : Fin n → ℝ) (i : Fin n) :
    hkParticleRhs ν w x i =
      ∑ j : Fin n, interactionKernel ν |x j - x i| * w j * (x j - x i) := rfl

/-- Predicate that `X : \mathbb{R} \to \mathrm{Fin}\,n \to \mathbb{R}` solves the particle
Hegselmann–Krause ODE system for all `t \in \mathbb{R}`.
Source correspondence: `time_evolution` (`Candidate_voter_arxiv_version.tex:223-226`). -/
def IsHkParticleSolution {n : ℕ} (ν : ℝ) (w : Fin n → ℝ) (X : ℝ → Fin n → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i : Fin n, HasDerivAt (fun s ↦ X s i) (hkParticleRhs ν w (X t) i) t

/-- Continuous opinion velocity field
`c(x) = \int_{-\infty}^\infty \eta_\nu(|y - x|) f(y) (y - x)\,dy`.
Source correspondence: `eq:velocity` (`Candidate_voter_arxiv_version.tex:312-315`). -/
noncomputable def continuousVelocity (ν : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, interactionKernel ν |y - x| * f y * (y - x)

/-- Unfolding lemma for `continuousVelocity`. -/
theorem continuousVelocity_def (ν : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    continuousVelocity ν f x = ∫ y : ℝ, interactionKernel ν |y - x| * f y * (y - x) := rfl

/-- Predicate that a time-dependent opinion density `f(x, t)` satisfies the continuous
Hegselmann–Krause conservation equation `f_t(x, t) + (c(x, t) f(x, t))_x = 0`, with genuine
Lebesgue integrability of the velocity integrand and classical spatial/temporal derivatives.
Source correspondence: `eq:differential_integral_equation`
(`Candidate_voter_arxiv_version.tex:307-310`). -/
def IsContinuousHkSolution (ν : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    Integrable (fun y : ℝ ↦ interactionKernel ν |y - x| * f y t * (y - x)) volume ∧
    ∃ d : ℝ,
      HasDerivAt (fun y ↦ continuousVelocity ν (fun z ↦ f z t) y * f y t) d x ∧
      HasDerivAt (fun s ↦ f x s) (-d) t

/-! ### Section 3: Two-candidate dynamics -/

/-- Voter turnout (non-abstention) factor `e^{-(x - c)^2 / (2 \gamma^2)}` for candidate position `c`
and voter loyalty `\gamma`.
Source correspondence: `eq:def_gamma` (`Candidate_voter_arxiv_version.tex:335-338`). -/
noncomputable def loyaltyFactor (γ c x : ℝ) : ℝ :=
  Real.exp (-(x - c) ^ 2 / (2 * γ ^ 2))

/-- Unfolding lemma for `loyaltyFactor`. -/
theorem loyaltyFactor_def (γ c x : ℝ) :
    loyaltyFactor γ c x = Real.exp (-(x - c) ^ 2 / (2 * γ ^ 2)) := rfl

/-- Effective combined Gaussian width `\xi = \sqrt{\gamma^2 + \sigma^2}`.
Source correspondence: `eq:def_xi` (`Candidate_voter_arxiv_version.tex:366-370`). -/
noncomputable def xiWidth (γ σ : ℝ) : ℝ :=
  Real.sqrt (γ ^ 2 + σ ^ 2)

/-- Unfolding lemma for `xiWidth`. -/
theorem xiWidth_def (γ σ : ℝ) :
    xiWidth γ σ = Real.sqrt (γ ^ 2 + σ ^ 2) := rfl

/-- Vote share `S_L(\ell, r)` of left candidate `\ell` against right candidate `r` for density `f`.
Source correspondence: `eq:S_L` (`Candidate_voter_arxiv_version.tex:341-344`). -/
noncomputable def twoCandidateShareL (f : ℝ → ℝ) (γ ℓ r : ℝ) : ℝ :=
  ∫ x in Iio ((ℓ + r) / 2), f x * loyaltyFactor γ ℓ x

/-- Unfolding lemma for `twoCandidateShareL`. -/
theorem twoCandidateShareL_def (f : ℝ → ℝ) (γ ℓ r : ℝ) :
    twoCandidateShareL f γ ℓ r = ∫ x in Iio ((ℓ + r) / 2), f x * loyaltyFactor γ ℓ x := rfl

/-- Vote share `S_R(\ell, r)` of right candidate `r` against left candidate `\ell` for density `f`.
Source correspondence: `eq:S_R` (`Candidate_voter_arxiv_version.tex:346-349`). -/
noncomputable def twoCandidateShareR (f : ℝ → ℝ) (γ ℓ r : ℝ) : ℝ :=
  ∫ x in Ioi ((ℓ + r) / 2), f x * loyaltyFactor γ r x

/-- Unfolding lemma for `twoCandidateShareR`. -/
theorem twoCandidateShareR_def (f : ℝ → ℝ) (γ ℓ r : ℝ) :
    twoCandidateShareR f γ ℓ r = ∫ x in Ioi ((ℓ + r) / 2), f x * loyaltyFactor γ r x := rfl

/-- Closed-form Gaussian–error-function evaluation of `S_L(\ell, r)` for a Gaussian mixture.
Source correspondence: `eq:S_L_evaluated` (`Candidate_voter_arxiv_version.tex:374-377`). -/
noncomputable def twoCandidateShareLEval {n : ℕ} (w X : Fin n → ℝ) (γ σ ℓ r : ℝ) : ℝ :=
  let ξ := xiWidth γ σ
  γ * ∑ i : Fin n,
    w i * (Real.exp (-(X i - ℓ) ^ 2 / (2 * ξ ^ 2)) / (2 * ξ)) *
      (1 - TauCeti.Real.erf (-((γ / σ) * ((ℓ + r) / 2 - X i) + (σ / γ) * ((r - ℓ) / 2)) /
        (Real.sqrt 2 * ξ)))

/-- Closed-form Gaussian–error-function evaluation of `S_R(\ell, r)` for a Gaussian mixture.
Source correspondence: `eq:S_R_evaluated` (`Candidate_voter_arxiv_version.tex:378-382`). -/
noncomputable def twoCandidateShareREval {n : ℕ} (w X : Fin n → ℝ) (γ σ ℓ r : ℝ) : ℝ :=
  let ξ := xiWidth γ σ
  γ * ∑ i : Fin n,
    w i * (Real.exp (-(X i - r) ^ 2 / (2 * ξ ^ 2)) / (2 * ξ)) *
      (1 + TauCeti.Real.erf (-((γ / σ) * ((ℓ + r) / 2 - X i) - (σ / γ) * ((r - ℓ) / 2)) /
        (Real.sqrt 2 * ξ)))

/-- Closed-form partial derivative `\partial S_L / \partial \ell` for a Gaussian mixture.
Source correspondence: `eq:dS_L_evaluated` (`Candidate_voter_arxiv_version.tex:384-391`). -/
noncomputable def twoCandidateDerivLEval {n : ℕ} (w X : Fin n → ℝ) (γ σ ℓ r : ℝ) : ℝ :=
  let ξ := xiWidth γ σ
  γ * ∑ i : Fin n,
    w i * (Real.exp (-(X i - ℓ) ^ 2 / (2 * ξ ^ 2)) * (X i - ℓ) / (2 * ξ ^ 3)) *
      (1 - TauCeti.Real.erf (-((γ / σ) * ((ℓ + r) / 2 - X i) + (σ / γ) * ((r - ℓ) / 2)) /
        (Real.sqrt 2 * ξ))) +
  γ * ∑ i : Fin n,
    w i * (Real.exp (-(X i - ℓ) ^ 2 / (2 * ξ ^ 2)) / (Real.sqrt (8 * Real.pi) * ξ ^ 2)) *
      (γ / σ - σ / γ) *
      Real.exp (-((γ / σ) * ((ℓ + r) / 2 - X i) + (σ / γ) * ((r - ℓ) / 2)) ^ 2 / (2 * ξ ^ 2))

/-- Closed-form partial derivative `\partial S_R / \partial r` for a Gaussian mixture.
Source correspondence: `eq:dS_R_evaluated` (`Candidate_voter_arxiv_version.tex:393-400`). -/
noncomputable def twoCandidateDerivREval {n : ℕ} (w X : Fin n → ℝ) (γ σ ℓ r : ℝ) : ℝ :=
  let ξ := xiWidth γ σ
  γ * ∑ i : Fin n,
    w i * (Real.exp (-(X i - r) ^ 2 / (2 * ξ ^ 2)) * (X i - r) / (2 * ξ ^ 3)) *
      (1 + TauCeti.Real.erf (-((γ / σ) * ((ℓ + r) / 2 - X i) - (σ / γ) * ((r - ℓ) / 2)) /
        (Real.sqrt 2 * ξ))) -
  γ * ∑ i : Fin n,
    w i * (Real.exp (-(X i - r) ^ 2 / (2 * ξ ^ 2)) / (Real.sqrt (8 * Real.pi) * ξ ^ 2)) *
      (γ / σ - σ / γ) *
      Real.exp (-((γ / σ) * ((ℓ + r) / 2 - X i) - (σ / γ) * ((r - ℓ) / 2)) ^ 2 / (2 * ξ ^ 2))

/-- Common velocity `0.5 (\alpha \partial_\ell S_L + \beta \partial_r S_R)` of two coalesced
candidates during collision.
Source correspondence: Section 3.1 (`Candidate_voter_arxiv_version.tex:407-410`). -/
noncomputable def twoCandidateCoalescedVel (α β dSL dSR : ℝ) : ℝ :=
  (1 / 2) * (α * dSL + β * dSR)

/-- Separated two-candidate steepest-ascent trajectory on a time set `s`.
Source correspondence: `eq:delldt` (`Candidate_voter_arxiv_version.tex:351-354`). -/
def IsTwoCandidateSeparatedSol (f : ℝ → ℝ → ℝ) (γ α β : ℝ) (ℓ r : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt ℓ (α * deriv (fun ℓ' ↦ twoCandidateShareL (fun x ↦ f x t) γ ℓ' (r t)) (ℓ t)) t ∧
    HasDerivAt r (β * deriv (fun r' ↦ twoCandidateShareR (fun x ↦ f x t) γ (ℓ t) r') (r t)) t

/-- Coalesced two-candidate trajectory during collision on a time set `s`.
Source correspondence: Section 3.1 (`Candidate_voter_arxiv_version.tex:407-412`). -/
def IsTwoCandidateCoalescedSol (f : ℝ → ℝ → ℝ) (γ α β : ℝ) (ℓ r : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    let dSL := deriv (fun ℓ' ↦ twoCandidateShareL (fun x ↦ f x t) γ ℓ' (r t)) (ℓ t)
    let dSR := deriv (fun r' ↦ twoCandidateShareR (fun x ↦ f x t) γ (ℓ t) r') (r t)
    ℓ t = r t ∧ α * dSL > β * dSR ∧
    HasDerivAt ℓ (twoCandidateCoalescedVel α β dSL dSR) t ∧
    HasDerivAt r (twoCandidateCoalescedVel α β dSL dSR) t

/-! ### Section 5: Three-candidate dynamics -/

/-- Vote share `S_L(\ell, m, r)` of left candidate `\ell` in the three-candidate model.
Source correspondence: Section 5.1 (`Candidate_voter_arxiv_version.tex:513-514`). -/
noncomputable def threeCandidateShareL (f : ℝ → ℝ) (γ ℓ m _r : ℝ) : ℝ :=
  ∫ x in Iio ((ℓ + m) / 2), f x * loyaltyFactor γ ℓ x

/-- Unfolding lemma for `threeCandidateShareL`. -/
theorem threeCandidateShareL_def (f : ℝ → ℝ) (γ ℓ m r : ℝ) :
    threeCandidateShareL f γ ℓ m r = ∫ x in Iio ((ℓ + m) / 2), f x * loyaltyFactor γ ℓ x := rfl

/-- Vote share `S_M(\ell, m, r)` of middle candidate `m` in the three-candidate model.
Source correspondence: Section 5.1 (`Candidate_voter_arxiv_version.tex:515`). -/
noncomputable def threeCandidateShareM (f : ℝ → ℝ) (γ ℓ m r : ℝ) : ℝ :=
  ∫ x in Ioo ((ℓ + m) / 2) ((m + r) / 2), f x * loyaltyFactor γ m x

/-- Unfolding lemma for `threeCandidateShareM`. -/
theorem threeCandidateShareM_def (f : ℝ → ℝ) (γ ℓ m r : ℝ) :
    threeCandidateShareM f γ ℓ m r =
      ∫ x in Ioo ((ℓ + m) / 2) ((m + r) / 2), f x * loyaltyFactor γ m x := rfl

/-- Vote share `S_R(\ell, m, r)` of right candidate `r` in the three-candidate model.
Source correspondence: Section 5.1 (`Candidate_voter_arxiv_version.tex:516`). -/
noncomputable def threeCandidateShareR (f : ℝ → ℝ) (γ _ℓ m r : ℝ) : ℝ :=
  ∫ x in Ioi ((m + r) / 2), f x * loyaltyFactor γ r x

/-- Unfolding lemma for `threeCandidateShareR`. -/
theorem threeCandidateShareR_def (f : ℝ → ℝ) (γ ℓ m r : ℝ) :
    threeCandidateShareR f γ ℓ m r = ∫ x in Ioi ((m + r) / 2), f x * loyaltyFactor γ r x := rfl

/-- Closed-form evaluation of `S_L(\ell, m, r)` for a Gaussian mixture.
Source correspondence: `eq:3C-S_L_evaluated` (`Candidate_voter_arxiv_version.tex:531-534`). -/
noncomputable def threeCandidateShareLEval {n : ℕ} (w X : Fin n → ℝ) (γ σ ℓ m _r : ℝ) : ℝ :=
  twoCandidateShareLEval w X γ σ ℓ m

/-- Closed-form evaluation of `S_M(\ell, m, r)` for a Gaussian mixture.
Source correspondence: Section 5.1 (`Candidate_voter_arxiv_version.tex:535-539`). -/
noncomputable def threeCandidateShareMEval {n : ℕ} (w X : Fin n → ℝ) (γ σ ℓ m r : ℝ) : ℝ :=
  let ξ := xiWidth γ σ
  γ * ∑ i : Fin n,
    w i * (Real.exp (-(X i - m) ^ 2 / (2 * ξ ^ 2)) / (2 * ξ)) *
      (TauCeti.Real.erf (-((γ / σ) * ((ℓ + m) / 2 - X i) - (σ / γ) * ((m - ℓ) / 2)) /
        (Real.sqrt 2 * ξ)) -
       TauCeti.Real.erf (-((γ / σ) * ((r + m) / 2 - X i) + (σ / γ) * ((r - m) / 2)) /
        (Real.sqrt 2 * ξ)))

/-- Closed-form evaluation of `S_R(\ell, m, r)` for a Gaussian mixture.
Source correspondence: Section 5.1 (`Candidate_voter_arxiv_version.tex:540-543`). -/
noncomputable def threeCandidateShareREval {n : ℕ} (w X : Fin n → ℝ) (γ σ _ℓ m r : ℝ) : ℝ :=
  twoCandidateShareREval w X γ σ m r

/-- Closed-form partial derivative `\partial S_L / \partial \ell` in the three-candidate model.
Source correspondence: Section 5.1 (`Candidate_voter_arxiv_version.tex:547-554`). -/
noncomputable def threeCandidateDerivLEval {n : ℕ} (w X : Fin n → ℝ) (γ σ ℓ m _r : ℝ) : ℝ :=
  twoCandidateDerivLEval w X γ σ ℓ m

/-- Corrected closed-form partial derivative `\partial S_M / \partial m` in the three-candidate
model (fixing the sign discrepancies in the boundary terms of printed Equation (28)).
Source correspondence: Section 5.1 (`Candidate_voter_arxiv_version.tex:556-570`). -/
noncomputable def threeCandidateDerivMEval {n : ℕ} (w X : Fin n → ℝ) (γ σ ℓ m r : ℝ) : ℝ :=
  let ξ := xiWidth γ σ
  γ * ∑ i : Fin n,
    w i * (Real.exp (-(X i - m) ^ 2 / (2 * ξ ^ 2)) * (X i - m) / (2 * ξ ^ 3)) *
      (TauCeti.Real.erf (-((γ / σ) * ((ℓ + m) / 2 - X i) - (σ / γ) * ((m - ℓ) / 2)) /
        (Real.sqrt 2 * ξ)) -
       TauCeti.Real.erf (-((γ / σ) * ((m + r) / 2 - X i) + (σ / γ) * ((r - m) / 2)) /
        (Real.sqrt 2 * ξ))) -
  γ * ∑ i : Fin n,
    w i * (Real.exp (-(X i - m) ^ 2 / (2 * ξ ^ 2)) / (Real.sqrt (8 * Real.pi) * ξ ^ 2)) *
      (γ / σ - σ / γ) *
      Real.exp (-((γ / σ) * ((ℓ + m) / 2 - X i) - (σ / γ) * ((m - ℓ) / 2)) ^ 2 / (2 * ξ ^ 2)) +
  γ * ∑ i : Fin n,
    w i * (Real.exp (-(X i - m) ^ 2 / (2 * ξ ^ 2)) / (Real.sqrt (8 * Real.pi) * ξ ^ 2)) *
      (γ / σ - σ / γ) *
      Real.exp (-((γ / σ) * ((m + r) / 2 - X i) + (σ / γ) * ((r - m) / 2)) ^ 2 / (2 * ξ ^ 2))

/-- Verbatim printed expression for `\partial S_M / \partial m` in Equation (28) of the preprint
(which contains sign discrepancies in the boundary terms).
Source correspondence: Section 5.1 (`Candidate_voter_arxiv_version.tex:556-570`). -/
noncomputable def threeCandidateDerivMEvalPaper {n : ℕ} (w X : Fin n → ℝ) (γ σ ℓ m r : ℝ) : ℝ :=
  let ξ := xiWidth γ σ
  γ * ∑ i : Fin n,
    w i * (Real.exp (-(X i - m) ^ 2 / (2 * ξ ^ 2)) * (X i - m) / (2 * ξ ^ 3)) *
      TauCeti.Real.erf (-((γ / σ) * ((ℓ + m) / 2 - X i) + (σ / γ) * ((m - ℓ) / 2)) /
        (Real.sqrt 2 * ξ)) -
  γ * ∑ i : Fin n,
    w i * (Real.exp (-(X i - m) ^ 2 / (2 * ξ ^ 2)) * (X i - m) / (2 * ξ ^ 3)) *
      TauCeti.Real.erf (-((γ / σ) * ((m + r) / 2 - X i) - (σ / γ) * ((r - m) / 2)) /
        (Real.sqrt 2 * ξ)) +
  γ * ∑ i : Fin n,
    w i * (Real.exp (-(X i - m) ^ 2 / (2 * ξ ^ 2)) / (Real.sqrt (8 * Real.pi) * ξ ^ 2)) *
      (γ / σ - σ / γ) *
      Real.exp (-((γ / σ) * ((ℓ + m) / 2 - X i) + (σ / γ) * ((m - ℓ) / 2)) ^ 2 / (2 * ξ ^ 2)) -
  γ * ∑ i : Fin n,
    w i * (Real.exp (-(X i - m) ^ 2 / (2 * ξ ^ 2)) / (Real.sqrt (8 * Real.pi) * ξ ^ 2)) *
      (γ / σ - σ / γ) *
      Real.exp (-((γ / σ) * ((m + r) / 2 - X i) - (σ / γ) * ((r - m) / 2)) ^ 2 / (2 * ξ ^ 2))

/-- Closed-form partial derivative `\partial S_R / \partial r` in the three-candidate model.
Source correspondence: `eq:3C-dS_R_evaluated` (`Candidate_voter_arxiv_version.tex:572-579`). -/
noncomputable def threeCandidateDerivREval {n : ℕ} (w X : Fin n → ℝ) (γ σ _ℓ m r : ℝ) : ℝ :=
  twoCandidateDerivREval w X γ σ m r

/-- Three-candidate steepest-ascent ODE system on a time set `s`.
Source correspondence: Section 5.1 (`Candidate_voter_arxiv_version.tex:520-524`). -/
def IsThreeCandidateSol (f : ℝ → ℝ → ℝ) (γ α κ β : ℝ) (ℓ m r : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt ℓ
      (α * deriv (fun ℓ' ↦ threeCandidateShareL (fun x ↦ f x t) γ ℓ' (m t) (r t)) (ℓ t)) t ∧
    HasDerivAt m
      (κ * deriv (fun m' ↦ threeCandidateShareM (fun x ↦ f x t) γ (ℓ t) m' (r t)) (m t)) t ∧
    HasDerivAt r
      (β * deriv (fun r' ↦ threeCandidateShareR (fun x ↦ f x t) γ (ℓ t) (m t) r') (r t)) t

end Papers.arxiv_2505_03591

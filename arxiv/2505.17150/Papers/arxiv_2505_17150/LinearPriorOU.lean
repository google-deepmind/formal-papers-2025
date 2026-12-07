module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rembert Daems, Manfred Opper, Guillaume
   Crevecoeur, Tolga Birdal, "Efficient Training of Neural SDEs Using Stochastic Optimal
   Control", arXiv:2505.17150 (v1), https://arxiv.org/abs/2505.17150, DOI:
   https://doi.org/10.14428/esann/2025.es2025-182. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17150.OptimalControl
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
public import PaperLib.Probability.KacRiceOneDim.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# One-Dimensional Linear Prior SDE and Ornstein–Uhlenbeck Process

This module formalizes the one-dimensional linear (Ornstein–Uhlenbeck) prior SDE, its pathwise and
Wiener-integral solutions, its Markov flow and conditional expectations, its exact conditional mean
vector and covariance matrix, its exact joint multivariate Gaussian law at finite observation times,
and the resulting closed-form and future-filtered HJBE optimal control formulas from Section 3.1
(Equations 3, 5, and 7–11) of Rembert Daems, Manfred Opper,
Guillaume Crevecoeur, and Tolga Birdal, *Efficient Training of Neural SDEs Using Stochastic Optimal
Control* (`arXiv:2505.17150v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_17150.linearPriorDrift1D`, `linearPriorDrift1D_apply`,
  `ornsteinUhlenbeckPathwise_eq_linearPriorIntegral`, `linearPriorOUVec`,
  `linearPriorOUVec_ofLp`, `ornsteinUhlenbeckPathwise_flow`, `linearPriorOUVec_eq_pathwise_of_le`,
  `linearPriorOU_ae_eq_wienerIntegral`, `ornsteinUhlenbeckPathwise_ae_eq_wienerIntegral_Ioc`:
  1D linear prior drift, pathwise integral solution, shifted-increment Markov OU observation vector,
  semigroup flow identity, and Wiener-integral representations (Equations 7–8).
- `Papers.arxiv_2505_17150.linearPriorMean1D`, `linearPriorMean1D_apply`,
  `linearPriorDriftIntegral_eq_linearPriorMean1D`, `linearPriorMean1D_eq_ornsteinUhlenbeckMean`,
  `integral_linearPriorOU_eq_linearPriorMean1D`,
  `condExp_ornsteinUhlenbeckPathwise_eq_linearPriorMean1D`, `linearPriorMeanVec`,
  `linearPriorMeanVec_ofLp`, `linearPriorMeanDerivVec`, `linearPriorMeanDerivVec_ofLp`,
  `hasFDerivAt_linearPriorMeanVec`:
  exact conditional mean, conditional expectation $\mathbb{E}_P[X(T) \mid X(t)]$, and Fréchet
  derivative (Equation 9).
- `Papers.arxiv_2505_17150.linearPriorCovIntegral`, `linearPriorCovIntegral_apply`,
  `linearPriorCov`, `linearPriorCov_apply`, `linearPriorCovIntegral_eq_linearPriorCov`,
  `covariance_linearPriorOU_eq_linearPriorCov`, `covariance_linearPriorOUVec_eq_linearPriorCov`,
  `linearPriorCov_diag_eq_ornsteinUhlenbeckVar`, `isSymm_linearPriorCov`,
  `posSemidef_linearPriorCov`, `posDef_linearPriorCov_add`:
  integral and closed-form conditional covariance matrix, symmetry, positive semidefiniteness,
  and positive definiteness of $\mathbf{C} + \boldsymbol{\Sigma}_0$
  (Equations 10–11).
- `Papers.arxiv_2505_17150.hasLaw_linearPriorOUVec`,
  `integral_obsLikelihood_linearPriorOUVec_eq`,
  `condExp_obsLikelihood_ornsteinUhlenbeckPathwise_eq`, `linearOptimalControl1D`,
  `linearOptimalControl1D_apply`, `linearOptimalControl1DVec`, `linearOptimalControl1DVec_ofLp`,
  `linearOptimalControl1DFuture`, `linearOptimalControl1DFutureVec`,
  `linearOptimalControl1DFutureVec_ofLp`, `linearOptimalControl1DFuture_eq_linearOptimalControl1D`,
  `linearOptimalControl1DFutureVec_eq_linearOptimalControl1DVec`,
  `linearOptimalControl1DFuture_eq_zero_of_le`, `linearOptimalControl1DFutureVec_eq_zero_of_le`,
  `linearOptimalControl1D_eq_hjbe`, `linearOptimalControl1DFuture_eq_hjbe`,
  `linearOptimalControl1D_eq_hjbe_of_ouProcess`,
  `linearOptimalControl1DFuture_eq_hjbe_of_ouProcess`: exact joint multivariate Gaussian law of the
  OU observation vector, Gaussian marginal likelihood conditional expectation, and closed-form /
  future-filtered HJBE stochastic optimal control (Equation 3, Equations 7–11, and Proposition 2).

## Source correspondence

- `main.tex` (Section 3.1, lines 166 and 191–207):
  - Equations (7)–(8): `linearPriorDrift1D`, `ornsteinUhlenbeckPathwise_eq_linearPriorIntegral`,
    `linearPriorOUVec`, `ornsteinUhlenbeckPathwise_flow`, `linearPriorOUVec_eq_pathwise_of_le`,
    `linearPriorOU_ae_eq_wienerIntegral`, `ornsteinUhlenbeckPathwise_ae_eq_wienerIntegral_Ioc`.
  - Equation (9): `linearPriorMean1D`, `linearPriorDriftIntegral_eq_linearPriorMean1D`,
    `linearPriorMean1D_eq_ornsteinUhlenbeckMean`, `integral_linearPriorOU_eq_linearPriorMean1D`,
    `condExp_ornsteinUhlenbeckPathwise_eq_linearPriorMean1D`, `linearPriorMeanVec`,
    `linearPriorMeanDerivVec`, `hasFDerivAt_linearPriorMeanVec`.
  - Equations (10)–(11): `linearPriorCovIntegral`, `linearPriorCov`,
    `linearPriorCovIntegral_eq_linearPriorCov`, `covariance_linearPriorOU_eq_linearPriorCov`,
    `covariance_linearPriorOUVec_eq_linearPriorCov`, `linearPriorCov_diag_eq_ornsteinUhlenbeckVar`,
    `isSymm_linearPriorCov`, `posSemidef_linearPriorCov`, `posDef_linearPriorCov_add`.
  - Joint OU Gaussian law, Eq. (3) future filtering & Proposition 2 specialization:
    `hasLaw_linearPriorOUVec`, `integral_obsLikelihood_linearPriorOUVec_eq`,
    `condExp_obsLikelihood_ornsteinUhlenbeckPathwise_eq`, `linearOptimalControl1D`,
    `linearOptimalControl1DVec`, `linearOptimalControl1DFuture`, `linearOptimalControl1DFutureVec`,
    `linearOptimalControl1D_eq_hjbe`, `linearOptimalControl1DFuture_eq_hjbe`,
    `linearOptimalControl1D_eq_hjbe_of_ouProcess`,
    `linearOptimalControl1DFuture_eq_hjbe_of_ouProcess`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real Filter Set InnerProductSpace
open TauCeti.Probability (multivariateGaussianPDFReal timeMeasure timeMeasure_def)
open scoped NNReal ENNReal Topology Matrix RealInnerProductSpace

namespace Papers.arxiv_2505_17150

/-! ### 1. 1D Linear Prior SDE Drift and Pathwise Ornstein–Uhlenbeck Solution -/

section LinearPriorDriftAndOU

/-- One-dimensional affine prior drift $b(x) = -\lambda x + \eta$ for the linear SDE
$\mathrm{d}X(t) = (-\lambda X(t) + \eta)\,\mathrm{d}t + \varsigma\,\mathrm{d}B(t)$
(Equation 7). -/
def linearPriorDrift1D (lam η x : ℝ) : ℝ :=
  -lam * x + η

@[simp]
theorem linearPriorDrift1D_apply (lam η x : ℝ) :
    linearPriorDrift1D lam η x = -lam * x + η := by
  rw [linearPriorDrift1D]

/-- Pathwise integral solution of the 1D linear prior SDE (Equations 7–8):
for $\lambda \ne 0$ and any continuous driving trajectory $s \mapsto W_s(\omega)$, Doob's pathwise
Ornstein–Uhlenbeck process with long-run mean $\mu = \eta / \lambda$ satisfies
$$X(t) = x_0 + \int_0^t (-\lambda X(s) + \eta)\,\mathrm{d}s + \varsigma(W(t) - W(0)).$$ -/
theorem ornsteinUhlenbeckPathwise_eq_linearPriorIntegral {Ω : Type*} {lam : ℝ} (hlam : lam ≠ 0)
    (η ς x₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hWc : Continuous fun s : ℝ≥0 ↦ W s ω) (t : ℝ≥0) :
    ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ W t ω =
      x₀ + (∫ s in (0 : ℝ)..(t : ℝ),
        linearPriorDrift1D lam η
          (ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ W s.toNNReal ω)) +
        ς * (W t ω - W 0 ω) := by
  have h1 := ornsteinUhlenbeckPathwise_eq_integral lam (η / lam) ς x₀ hWc t
  have hint : -lam * (∫ s in (0 : ℝ)..(t : ℝ),
      (ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ W s.toNNReal ω - η / lam)) =
      ∫ s in (0 : ℝ)..(t : ℝ),
        linearPriorDrift1D lam η
          (ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ W s.toNNReal ω) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [linearPriorDrift1D_apply]
    calc
      -lam * (ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ W s.toNNReal ω - η / lam)
        = -lam * ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ W s.toNNReal ω +
            (η / lam) * lam := by ring
      _ = -lam * ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ W s.toNNReal ω + η := by
            rw [div_mul_cancel₀ η hlam]
  linarith [h1, hint]

/-- Finite-dimensional observation-time vector $\mathbf{X}(\mathbf{T}) \in \mathbb{R}^\iota$
conditioned on $X(t) = x$, formed by evolving the pathwise Ornstein–Uhlenbeck solution from
state $x$ at time $t$ to times $T_i$ along the shifted driving increments
$u \mapsto B(t + u) - B(t)$ (Equation 8). -/
def linearPriorOUVec {ι Ω : Type*} (lam η ς : ℝ) (t : ℝ≥0) (T : ι → ℝ≥0)
    (B : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i : ι ↦
    ornsteinUhlenbeckPathwise lam (η / lam) ς x
      (fun u ω' ↦ B (t + u) ω' - B t ω') (T i - t) ω)

@[simp]
theorem linearPriorOUVec_ofLp {ι Ω : Type*} (lam η ς : ℝ) (t : ℝ≥0) (T : ι → ℝ≥0)
    (B : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) (i : ι) :
    (linearPriorOUVec lam η ς t T B x ω).ofLp i =
      ornsteinUhlenbeckPathwise lam (η / lam) ς x
        (fun u ω' ↦ B (t + u) ω' - B t ω') (T i - t) ω := by
  rw [linearPriorOUVec]

/-- **Exact pathwise Markov/semigroup flow for Doob's Ornstein–Uhlenbeck process (Equation 8)**:
for any continuous driving trajectory $s \mapsto W(s, \omega)$ and $t \le T$, evaluating the
Ornstein–Uhlenbeck process at time $T$ equals restarting it from $X(t, \omega)$ at time $t$ along
the future driving increments $u \mapsto W(t + u, \omega) - W(t, \omega)$ over elapsed time
$T - t$. -/
theorem ornsteinUhlenbeckPathwise_flow {Ω : Type*} (lam μ ς x₀ : ℝ)
    {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (hWc : Continuous fun s : ℝ≥0 ↦ W s ω)
    {t T : ℝ≥0} (htT : t ≤ T) :
    ornsteinUhlenbeckPathwise lam μ ς x₀ W T ω =
      ornsteinUhlenbeckPathwise lam μ ς
        (ornsteinUhlenbeckPathwise lam μ ς x₀ W t ω)
        (fun u ω' ↦ W (t + u) ω' - W t ω') (T - t) ω := by
  rw [ornsteinUhlenbeckPathwise_apply, ornsteinUhlenbeckPathwise_apply,
    ornsteinUhlenbeckPathwise_apply]
  have htt : t + (T - t) = T := add_tsub_cancel_of_le htT
  have hsub_coe : ((T - t : ℝ≥0) : ℝ) = (T : ℝ) - (t : ℝ) := NNReal.coe_sub htT
  have hW_sub : (W (t + (T - t)) ω - W t ω) - (W (t + 0) ω - W t ω) = W T ω - W t ω := by
    rw [htt, add_zero, sub_self, sub_zero]
  rw [hW_sub]
  have hint_shift :
      (∫ u in (0 : ℝ)..((T - t : ℝ≥0) : ℝ),
          Real.exp (-lam * (((T - t : ℝ≥0) : ℝ) - u)) *
            ((W (t + u.toNNReal) ω - W t ω) - (W (t + 0) ω - W t ω))) =
        ∫ s in (t : ℝ)..(T : ℝ),
          Real.exp (-lam * ((T : ℝ) - s)) * (W s.toNNReal ω - W t ω) := by
    have hcongr :
        (∫ u in (0 : ℝ)..((T - t : ℝ≥0) : ℝ),
            Real.exp (-lam * (((T - t : ℝ≥0) : ℝ) - u)) *
              ((W (t + u.toNNReal) ω - W t ω) - (W (t + 0) ω - W t ω))) =
          ∫ u in (0 : ℝ)..((T - t : ℝ≥0) : ℝ),
            Real.exp (-lam * ((T : ℝ) - (u + (t : ℝ)))) *
              (W (u + (t : ℝ)).toNNReal ω - W t ω) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (NNReal.coe_nonneg _)] at hu
      have hu_nn : u.toNNReal + t = (u + (t : ℝ)).toNNReal := by
        apply NNReal.coe_injective
        rw [NNReal.coe_add, Real.coe_toNNReal _ hu.1,
          Real.coe_toNNReal _ (add_nonneg hu.1 (NNReal.coe_nonneg t))]
      rw [add_zero, sub_self, sub_zero, add_comm t u.toNNReal, hu_nn, hsub_coe]
      congr 2
      ring
    rw [hcongr, intervalIntegral.integral_comp_add_right
      (fun s ↦ Real.exp (-lam * ((T : ℝ) - s)) * (W s.toNNReal ω - W t ω)) (t : ℝ),
      zero_add, hsub_coe, sub_add_cancel]
  rw [hint_shift]
  have hcont0 : Continuous fun s : ℝ ↦
      Real.exp (-lam * ((T : ℝ) - s)) * (W s.toNNReal ω - W 0 ω) := by fun_prop
  have hcontC : Continuous fun s : ℝ ↦
      Real.exp (-lam * ((T : ℝ) - s)) * (W t ω - W 0 ω) := by fun_prop
  have hsplit_sub :
      (∫ s in (t : ℝ)..(T : ℝ),
          Real.exp (-lam * ((T : ℝ) - s)) * (W s.toNNReal ω - W t ω)) =
        (∫ s in (t : ℝ)..(T : ℝ),
            Real.exp (-lam * ((T : ℝ) - s)) * (W s.toNNReal ω - W 0 ω)) -
          ∫ s in (t : ℝ)..(T : ℝ),
            Real.exp (-lam * ((T : ℝ) - s)) * (W t ω - W 0 ω) := by
    rw [← intervalIntegral.integral_sub (hcont0.intervalIntegrable _ _)
      (hcontC.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  have hsplit_0T :
      (∫ s in (0 : ℝ)..(T : ℝ),
          Real.exp (-lam * ((T : ℝ) - s)) * (W s.toNNReal ω - W 0 ω)) =
        (∫ s in (0 : ℝ)..(t : ℝ),
            Real.exp (-lam * ((T : ℝ) - s)) * (W s.toNNReal ω - W 0 ω)) +
          ∫ s in (t : ℝ)..(T : ℝ),
            Real.exp (-lam * ((T : ℝ) - s)) * (W s.toNNReal ω - W 0 ω) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont0.intervalIntegrable _ _) (hcont0.intervalIntegrable _ _)).symm
  have h0t_pull :
      (∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (-lam * ((T : ℝ) - s)) * (W s.toNNReal ω - W 0 ω)) =
        Real.exp (-lam * ((T : ℝ) - (t : ℝ))) *
          ∫ s in (0 : ℝ)..(t : ℝ),
            Real.exp (-lam * ((t : ℝ) - s)) * (W s.toNNReal ω - W 0 ω) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hexp_split : Real.exp (-lam * (T : ℝ)) =
      Real.exp (-lam * ((T : ℝ) - (t : ℝ))) * Real.exp (-lam * (t : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit_sub, hsplit_0T, h0t_pull, hsub_coe]
  by_cases hlam : lam = 0
  · subst hlam
    simp
    ring
  · have hconst_int :
        lam * ∫ s in (t : ℝ)..(T : ℝ),
            Real.exp (-lam * ((T : ℝ) - s)) * (W t ω - W 0 ω) =
          (1 - Real.exp (-lam * ((T : ℝ) - (t : ℝ)))) * (W t ω - W 0 ω) := by
      have hderiv : ∀ s ∈ uIcc (t : ℝ) (T : ℝ),
          HasDerivAt (fun r : ℝ ↦ Real.exp (-lam * ((T : ℝ) - r)))
            (lam * Real.exp (-lam * ((T : ℝ) - s))) s := by
        intro s _
        have hlin : HasDerivAt (fun r : ℝ ↦ -lam * ((T : ℝ) - r)) lam s := by
          simpa using (((hasDerivAt_id s).const_sub (T : ℝ)).const_mul (-lam)).congr_deriv
            (by ring)
        simpa [mul_comm] using hlin.exp
      have hcontE : Continuous fun s : ℝ ↦ lam * Real.exp (-lam * ((T : ℝ) - s)) := by fun_prop
      have hI :
          lam * ∫ s in (t : ℝ)..(T : ℝ), Real.exp (-lam * ((T : ℝ) - s)) =
            1 - Real.exp (-lam * ((T : ℝ) - (t : ℝ))) := by
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcontE.intervalIntegrable _ _)]
        simp
      rw [intervalIntegral.integral_mul_const, ← mul_assoc, hI]
    have hconst_mul :
        lam * ς * ∫ s in (t : ℝ)..(T : ℝ),
            Real.exp (-lam * ((T : ℝ) - s)) * (W t ω - W 0 ω) =
          ς * ((1 - Real.exp (-lam * ((T : ℝ) - (t : ℝ)))) * (W t ω - W 0 ω)) := by
      calc
        lam * ς * ∫ s in (t : ℝ)..(T : ℝ),
            Real.exp (-lam * ((T : ℝ) - s)) * (W t ω - W 0 ω)
          = ς * (lam * ∫ s in (t : ℝ)..(T : ℝ),
              Real.exp (-lam * ((T : ℝ) - s)) * (W t ω - W 0 ω)) := by ring
        _ = ς * ((1 - Real.exp (-lam * ((T : ℝ) - (t : ℝ)))) * (W t ω - W 0 ω)) := by
            rw [hconst_int]
    linear_combination -hconst_mul + (x₀ - μ) * hexp_split

/-- When $t \le T_i$ and the driving path $B$ is continuous, evaluating `linearPriorOUVec` at the
actual state $x = X(t, \omega)$ recovers the true future state $X(T_i, \omega)$ pathwise. -/
theorem linearPriorOUVec_eq_pathwise_of_le {ι Ω : Type*} (lam η ς x₀ : ℝ)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hBc : Continuous fun s : ℝ≥0 ↦ B s ω)
    {t : ℝ≥0} {T : ι → ℝ≥0} {i : ι} (hTi : t ≤ T i) :
    (linearPriorOUVec lam η ς t T B
      (ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ B t ω) ω).ofLp i =
      ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ B (T i) ω := by
  rw [linearPriorOUVec_ofLp]
  exact (ornsteinUhlenbeckPathwise_flow lam (η / lam) ς x₀ hBc hTi).symm

end LinearPriorDriftAndOU

/-! ### 2. Conditional Mean Vector and Wiener-Integral Representation -/

section LinearPriorMean

/-- Exact conditional mean of the 1D linear prior SDE at time $T$ given $X(t) = x$
(Equation 9):
$$m_x(T) = x e^{-\lambda(T - t)} + \frac{\eta}{\lambda}\bigl(1 - e^{-\lambda(T - t)}\bigr).$$ -/
def linearPriorMean1D (lam η t T x : ℝ) : ℝ :=
  x * Real.exp (-lam * (T - t)) + (η / lam) * (1 - Real.exp (-lam * (T - t)))

@[simp]
theorem linearPriorMean1D_apply (lam η t T x : ℝ) :
    linearPriorMean1D lam η t T x =
      x * Real.exp (-lam * (T - t)) + (η / lam) * (1 - Real.exp (-lam * (T - t))) := by
  rw [linearPriorMean1D]

/-- Exact evaluation of the deterministic drift integral in Equation (8) yields the closed-form
mean of Equation (9):
$$x e^{-\lambda(T - t)} + \int_t^T e^{-\lambda(T - s)} \eta\,\mathrm{d}s
  = x e^{-\lambda(T - t)} + \frac{\eta}{\lambda}\bigl(1 - e^{-\lambda(T - t)}\bigr).$$ -/
theorem linearPriorDriftIntegral_eq_linearPriorMean1D {lam : ℝ} (hlam : lam ≠ 0)
    (η t T x : ℝ) :
    x * Real.exp (-lam * (T - t)) + ∫ s in t..T, Real.exp (-lam * (T - s)) * η =
      linearPriorMean1D lam η t T x := by
  have hderiv : ∀ u ∈ uIcc t T,
      HasDerivAt (fun s : ℝ ↦ (η / lam) * Real.exp (-lam * (T - s)))
        (Real.exp (-lam * (T - u)) * η) u := by
    intro u _
    have hlin : HasDerivAt (fun s : ℝ ↦ -lam * (T - s)) lam u := by
      simpa using (((hasDerivAt_id u).const_sub T).const_mul (-lam)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * (T - s)))
        (Real.exp (-lam * (T - u)) * lam) u := hlin.exp
    refine (hexp.const_mul (η / lam)).congr_deriv ?_
    calc
      (η / lam) * (Real.exp (-lam * (T - u)) * lam)
        = Real.exp (-lam * (T - u)) * ((η / lam) * lam) := by ring
      _ = Real.exp (-lam * (T - u)) * η := by rw [div_mul_cancel₀ η hlam]
  have hint : Continuous fun s : ℝ ↦ Real.exp (-lam * (T - s)) * η := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint.intervalIntegrable _ _),
    sub_self, mul_zero, Real.exp_zero, mul_one, linearPriorMean1D_apply]
  ring

/-- Identification of `linearPriorMean1D` with the canonical Ornstein–Uhlenbeck transition mean
`ornsteinUhlenbeckMean lam (η / lam) (T - t) x`. -/
theorem linearPriorMean1D_eq_ornsteinUhlenbeckMean (lam η t T x : ℝ) :
    linearPriorMean1D lam η t T x = ornsteinUhlenbeckMean lam (η / lam) (T - t) x := by
  rw [linearPriorMean1D_apply, ornsteinUhlenbeckMean_apply]
  ring

/-- Wiener-integral representation of the 1D linear prior SDE solution (Equation 8): for any
Brownian motion `B`, $\lambda \ne 0$, $t \le T$, and $L^2$-kernel
$k(s) = e^{-\lambda((T - t) - s)}$, the pathwise OU process agrees almost surely with
$$x e^{-\lambda(T - t)} + \int_t^T e^{-\lambda(T - s)} \eta\,\mathrm{d}s
  + \varsigma \int_0^{T - t} e^{-\lambda((T - t) - s)}\,\mathrm{d}B(s).$$ -/
theorem linearPriorOU_ae_eq_wienerIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {lam : ℝ} (hlam : lam ≠ 0)
    (η ς x : ℝ) {t T : ℝ≥0} (htT : t ≤ T)
    {kLp : Lp ℝ 2 (timeMeasure (T - t))}
    (hkLp : ⇑kLp =ᵐ[timeMeasure (T - t)]
      fun s : ℝ≥0 ↦ Real.exp (-lam * (((T - t : ℝ≥0) : ℝ) - s))) :
    ornsteinUhlenbeckPathwise lam (η / lam) ς x B (T - t) =ᵐ[P]
      fun ω ↦ x * Real.exp (-lam * ((T : ℝ) - (t : ℝ))) +
        (∫ s in (t : ℝ)..(T : ℝ), Real.exp (-lam * ((T : ℝ) - s)) * η) +
        ς * hB.toIsPreBrownianReal.wienerIntegralL2 (T - t) kLp ω := by
  have hae := hB.ornsteinUhlenbeckPathwise_ae_eq_wienerIntegralL2 lam (η / lam) ς x (T - t) hkLp
  filter_upwards [hae] with ω hω
  rw [hω, NNReal.coe_sub htT, ← linearPriorMean1D_eq_ornsteinUhlenbeckMean lam η (t : ℝ) (T : ℝ) x,
    ← linearPriorDriftIntegral_eq_linearPriorMean1D hlam η (t : ℝ) (T : ℝ) x]

/-- Exact expectation of the 1D linear prior OU process at elapsed time $T - t$ equals
`linearPriorMean1D` (Equation 9). -/
theorem integral_linearPriorOU_eq_linearPriorMean1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (lam η ς x : ℝ) {t T : ℝ≥0} (htT : t ≤ T) :
    ∫ ω, ornsteinUhlenbeckPathwise lam (η / lam) ς x B (T - t) ω ∂P =
      linearPriorMean1D lam η (t : ℝ) (T : ℝ) x := by
  rw [hB.integral_ornsteinUhlenbeckPathwise lam (η / lam) ς x (T - t), NNReal.coe_sub htT,
    ← linearPriorMean1D_eq_ornsteinUhlenbeckMean]

/-- **Equation (8) in actual $[t, T]$ Wiener-integral form**: for any Brownian motion `B`,
$\lambda \ne 0$, $t \le T$, and $L^2$-kernel $k(s) = \mathbf{1}_{(t, T]}(s)\,e^{-\lambda(T - s)}$,
the actual OU process $X(T)$ satisfies almost surely
$$X(T) = X(t) e^{-\lambda(T - t)} + \int_t^T e^{-\lambda(T - s)} \eta\,\mathrm{d}s
  + \varsigma \int_0^T \mathbf{1}_{(t, T]}(s)\,e^{-\lambda(T - s)}\,\mathrm{d}B(s).$$ -/
theorem ornsteinUhlenbeckPathwise_ae_eq_wienerIntegral_Ioc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {lam : ℝ} (hlam : lam ≠ 0)
    (η ς x₀ : ℝ) {t T : ℝ≥0} (htT : t ≤ T)
    {kLp : Lp ℝ 2 (timeMeasure T)}
    (hkLp : ⇑kLp =ᵐ[timeMeasure T]
      (Set.Ioc t T).indicator fun s : ℝ≥0 ↦ Real.exp (-lam * ((T : ℝ) - s))) :
    ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ B T =ᵐ[P]
      fun ω ↦
        ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ B t ω *
          Real.exp (-lam * ((T : ℝ) - (t : ℝ))) +
        (∫ s in (t : ℝ)..(T : ℝ), Real.exp (-lam * ((T : ℝ) - s)) * η) +
        ς * hB.toIsPreBrownianReal.wienerIntegralL2 T kLp ω := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hmem_exp (T₀ T₁ : ℝ≥0) :
      MemLp (fun s : ℝ≥0 ↦ Real.exp (-lam * ((T₀ : ℝ) - s))) 2 (timeMeasure T₁) := by
    have hc : Continuous fun s : ℝ≥0 ↦ Real.exp (-lam * ((T₀ : ℝ) - s)) := by fun_prop
    refine MemLp.of_bound hc.aestronglyMeasurable
      (Real.exp (|lam| * max (T₀ : ℝ) (T₁ : ℝ))) ?_
    rw [timeMeasure_def, ae_restrict_iff' measurableSet_Ioc]
    refine .of_forall fun s hs ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    calc -lam * ((T₀ : ℝ) - s)
        ≤ |-lam * ((T₀ : ℝ) - s)| := le_abs_self _
      _ = |lam| * |(T₀ : ℝ) - s| := by rw [abs_mul, abs_neg]
      _ ≤ |lam| * max (T₀ : ℝ) (T₁ : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_le]
          constructor <;> linarith [NNReal.coe_nonneg s, NNReal.coe_nonneg T₀,
            NNReal.coe_le_coe.mpr hs.2, le_max_left (T₀ : ℝ) T₁, le_max_right (T₀ : ℝ) T₁]
  let kT : Lp ℝ 2 (timeMeasure T) :=
    MemLp.toLp (fun s : ℝ≥0 ↦ Real.exp (-lam * ((T : ℝ) - s))) (hmem_exp T T)
  let kt : Lp ℝ 2 (timeMeasure t) :=
    MemLp.toLp (fun s : ℝ≥0 ↦ Real.exp (-lam * ((t : ℝ) - s))) (hmem_exp t t)
  let ktT : Lp ℝ 2 (timeMeasure T) :=
    MemLp.toLp ((Set.Ioc 0 t).indicator fun s : ℝ≥0 ↦ Real.exp (-lam * ((t : ℝ) - s)))
      ((hmem_exp t T).indicator measurableSet_Ioc.nullMeasurableSet)
  have hkT_coe : ⇑kT =ᵐ[timeMeasure T] fun s : ℝ≥0 ↦ Real.exp (-lam * ((T : ℝ) - s)) :=
    MemLp.coeFn_toLp _
  have hkt_coe : ⇑kt =ᵐ[timeMeasure t] fun s : ℝ≥0 ↦ Real.exp (-lam * ((t : ℝ) - s)) :=
    MemLp.coeFn_toLp _
  have hktT_raw : ⇑ktT =ᵐ[timeMeasure T]
      (Set.Ioc 0 t).indicator fun s : ℝ≥0 ↦ Real.exp (-lam * ((t : ℝ) - s)) :=
    MemLp.coeFn_toLp _
  have hktT_coe : ⇑ktT =ᵐ[timeMeasure T] (Set.Ioc 0 t).indicator ⇑kt := by
    have hres : ∀ᵐ s ∂timeMeasure T, s ∈ Set.Ioc 0 t →
        kt s = Real.exp (-lam * ((t : ℝ) - s)) := by
      have h_tm : timeMeasure t = (timeMeasure T).restrict (Set.Ioc 0 t) := by
        rw [timeMeasure_def, timeMeasure_def, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right htT)]
      rw [← ae_restrict_iff' measurableSet_Ioc, ← h_tm]
      exact hkt_coe
    refine hktT_raw.trans (hres.mono fun s hs ↦ ?_)
    by_cases hmem : s ∈ Set.Ioc 0 t
    · simp [Set.indicator_of_mem hmem, hs hmem]
    · simp [Set.indicator_of_notMem hmem]
  have hk_eq : kLp = kT - Real.exp (-lam * ((T : ℝ) - (t : ℝ))) • ktT := by
    apply Lp.ext
    have hae_sub : ⇑kLp =ᵐ[timeMeasure T]
        ⇑(kT - Real.exp (-lam * ((T : ℝ) - (t : ℝ))) • ktT) := by
      have h_all : ∀ᵐ s ∂timeMeasure T,
          s ∈ Set.Ioc 0 T ∧
          kLp s = (Set.Ioc t T).indicator (fun s : ℝ≥0 ↦ Real.exp (-lam * ((T : ℝ) - s))) s ∧
          (kT - Real.exp (-lam * ((T : ℝ) - (t : ℝ))) • ktT) s =
            kT s - Real.exp (-lam * ((T : ℝ) - (t : ℝ))) * ktT s ∧
          kT s = Real.exp (-lam * ((T : ℝ) - s)) ∧
          ktT s = (Set.Ioc 0 t).indicator (fun s : ℝ≥0 ↦ Real.exp (-lam * ((t : ℝ) - s))) s := by
        have hIoc : ∀ᵐ s ∂timeMeasure T, s ∈ Set.Ioc 0 T := by
          rw [timeMeasure_def, ae_restrict_iff' measurableSet_Ioc]
          exact .of_forall fun _ hs ↦ hs
        filter_upwards [hIoc, hkLp,
          Lp.coeFn_sub kT (Real.exp (-lam * ((T : ℝ) - (t : ℝ))) • ktT),
          Lp.coeFn_smul (Real.exp (-lam * ((T : ℝ) - (t : ℝ)))) ktT,
          hkT_coe, hktT_raw] with
          s hsIoc hslp hsub hsmul hsT hstT
        refine ⟨hsIoc, hslp, ?_, hsT, hstT⟩
        rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul]
      filter_upwards [h_all] with s ⟨hsIoc, hslp, hsub, hsT, hstT⟩
      rw [hslp, hsub, hsT, hstT]
      by_cases hs0t : s ∈ Set.Ioc 0 t
      · have hnot : s ∉ Set.Ioc t T := fun h ↦ absurd h.1 (not_lt.mpr hs0t.2)
        simp only [Set.indicator_of_notMem hnot, Set.indicator_of_mem hs0t]
        rw [← Real.exp_add]
        have harg : -lam * ((T : ℝ) - (t : ℝ)) + -lam * ((t : ℝ) - (s : ℝ)) =
            -lam * ((T : ℝ) - (s : ℝ)) := by ring
        rw [harg, sub_self]
      · have hstT' : s ∈ Set.Ioc t T := by
          refine ⟨?_, hsIoc.2⟩
          by_contra hle
          exact hs0t ⟨hsIoc.1, not_lt.mp hle⟩
        simp only [Set.indicator_of_mem hstT', Set.indicator_of_notMem hs0t, mul_zero, sub_zero]
    exact hae_sub
  have hwi_eq :
      hB.toIsPreBrownianReal.wienerIntegralL2 T kLp =
        hB.toIsPreBrownianReal.wienerIntegralL2 T kT -
          Real.exp (-lam * ((T : ℝ) - (t : ℝ))) •
            hB.toIsPreBrownianReal.wienerIntegralL2 t kt := by
    rw [hk_eq, map_sub, map_smul,
      hB.toIsPreBrownianReal.wienerIntegralL2_restriction_eq htT kt hktT_coe]
  have hXT := hB.ornsteinUhlenbeckPathwise_ae_eq_wienerIntegralL2 lam (η / lam) ς x₀ T hkT_coe
  have hXt := hB.ornsteinUhlenbeckPathwise_ae_eq_wienerIntegralL2 lam (η / lam) ς x₀ t hkt_coe
  filter_upwards [hXT, hXt,
    Lp.coeFn_sub (hB.toIsPreBrownianReal.wienerIntegralL2 T kT)
      (Real.exp (-lam * ((T : ℝ) - (t : ℝ))) •
        hB.toIsPreBrownianReal.wienerIntegralL2 t kt),
    Lp.coeFn_smul (Real.exp (-lam * ((T : ℝ) - (t : ℝ))))
      (hB.toIsPreBrownianReal.wienerIntegralL2 t kt)] with ω hωT hωt hsub hsmul
  have hwiω : hB.toIsPreBrownianReal.wienerIntegralL2 T kLp ω =
      hB.toIsPreBrownianReal.wienerIntegralL2 T kT ω -
        Real.exp (-lam * ((T : ℝ) - (t : ℝ))) *
          hB.toIsPreBrownianReal.wienerIntegralL2 t kt ω := by
    rw [hwi_eq, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  rw [hωT, hωt, hwiω]
  have hint_drift : ∫ s in (t : ℝ)..(T : ℝ), Real.exp (-lam * ((T : ℝ) - s)) * η =
      (η / lam) * (1 - Real.exp (-lam * ((T : ℝ) - (t : ℝ)))) := by
    have h := linearPriorDriftIntegral_eq_linearPriorMean1D hlam η (t : ℝ) (T : ℝ) 0
    simp only [zero_mul, zero_add, linearPriorMean1D_apply] at h
    exact h
  rw [hint_drift]
  simp only [ornsteinUhlenbeckMean_apply]
  have hexp : Real.exp (-lam * (T : ℝ)) =
      Real.exp (-lam * ((T : ℝ) - (t : ℝ))) * Real.exp (-lam * (t : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (x₀ - η / lam) * hexp

/-- **Exact conditional expectation of the 1D linear prior OU process (Equation 9)**:
for any Brownian motion `B`, $\lambda \ne 0$, $t \le T$, and measurable state
$X(t) = \mathrm{ornsteinUhlenbeckPathwise}\;\lambda\;(\eta / \lambda)\;\varsigma\;x_0\;B\;t$,
$$\mathbb{E}_P\bigl[X(T) \mid X(t)\bigr]
  = m_{X(t)}(T) = X(t) e^{-\lambda(T - t)} + \frac{\eta}{\lambda}\bigl(1 - e^{-\lambda(T - t)}\bigr)
  \qquad P\text{-a.e.}$$ -/
theorem condExp_ornsteinUhlenbeckPathwise_eq_linearPriorMean1D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (lam η ς x₀ : ℝ) {t T : ℝ≥0} (htT : t ≤ T)
    (hXt_meas : Measurable (ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ B t)) :
    P[ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ B T |
        MeasurableSpace.comap (ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ B t)
          inferInstance] =ᵐ[P]
      fun ω ↦ linearPriorMean1D lam η (t : ℝ) (T : ℝ)
        (ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ B t ω) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let X := ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ B
  let m : Ω → ℝ := fun ω ↦ linearPriorMean1D lam η (t : ℝ) (T : ℝ) (X t ω)
  let R : Ω → ℝ := fun ω ↦ X T ω - m ω
  have hXT_int : Integrable (X T) P :=
    (hB.memLp_ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ T).integrable one_le_two
  have hXt_int : Integrable (X t) P :=
    (hB.memLp_ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ t).integrable one_le_two
  have hm_eq : m = fun ω ↦ ornsteinUhlenbeckMean lam (η / lam) ((T : ℝ) - t) (X t ω) := by
    ext ω; exact linearPriorMean1D_eq_ornsteinUhlenbeckMean lam η (t : ℝ) (T : ℝ) (X t ω)
  have hm_sm : StronglyMeasurable[MeasurableSpace.comap (X t) inferInstance] m := by
    have hcont : Continuous fun y : ℝ ↦ linearPriorMean1D lam η (t : ℝ) (T : ℝ) y := by
      simp only [linearPriorMean1D]; fun_prop
    exact (hcont.measurable.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hm_int : Integrable m P := by
    have hfun : m = fun ω ↦ X t ω * Real.exp (-lam * ((T : ℝ) - (t : ℝ))) +
        (η / lam) * (1 - Real.exp (-lam * ((T : ℝ) - (t : ℝ)))) := by
      ext ω; exact linearPriorMean1D_apply _ _ _ _ _
    rw [hfun]
    exact (hXt_int.mul_const _).add (integrable_const _)
  have hR_int : Integrable R P := hXT_int.sub hm_int
  have hR_mean : ∫ ω, R ω ∂P = 0 := by
    change ∫ ω, (X T ω - m ω) ∂P = 0
    rw [integral_sub hXT_int hm_int, hB.integral_ornsteinUhlenbeckPathwise]
    have hm_int_val : ∫ ω, m ω ∂P =
        linearPriorMean1D lam η (t : ℝ) (T : ℝ) (∫ ω, X t ω ∂P) := by
      have hfun : m = fun ω ↦ X t ω * Real.exp (-lam * ((T : ℝ) - (t : ℝ))) +
          (η / lam) * (1 - Real.exp (-lam * ((T : ℝ) - (t : ℝ)))) := by
        ext ω; exact linearPriorMean1D_apply _ _ _ _ _
      rw [hfun, integral_add (hXt_int.mul_const _) (integrable_const _), integral_mul_const,
        integral_const, probReal_univ, one_smul, linearPriorMean1D_apply]
    rw [hm_int_val, hB.integral_ornsteinUhlenbeckPathwise,
      linearPriorMean1D_eq_ornsteinUhlenbeckMean]
    simp only [ornsteinUhlenbeckMean_apply]
    have hexp : Real.exp (-lam * ((T : ℝ) - (t : ℝ))) * Real.exp (-lam * (t : ℝ)) =
        Real.exp (-lam * (T : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hexp]; ring
  refine (ae_eq_condExp_of_forall_setIntegral_eq hXt_meas.comap_le hXT_int
    (fun _ _ _ ↦ hm_int.integrableOn) (fun s hs _ ↦ ?_) hm_sm.aestronglyMeasurable).symm
  rcases hs with ⟨S, hS, rfl⟩
  have hind : IndepFun R (fun ω ↦ (X t ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) ω) P := by
    have hR_ou : R = fun ω ↦ X T ω - ornsteinUhlenbeckMean lam (η / lam) ((T : ℝ) - t) (X t ω) := by
      ext ω; exact congrArg (X T ω - ·) (congrFun hm_eq ω)
    rw [hR_ou]
    exact (hB.indepFun_sub_mean_ornsteinUhlenbeckPathwise_eval lam (η / lam) ς x₀ htT).comp
      measurable_id (measurable_const.indicator hS)
  have hind_int : ∫ ω, R ω * (X t ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = 0 := by
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind hR_int.aestronglyMeasurable
      ((measurable_const.indicator hS).comp hXt_meas).aestronglyMeasurable,
      hR_mean, zero_mul]
  have hset_R : ∫ ω in X t ⁻¹' S, R ω ∂P = 0 := by
    rw [← integral_indicator (hXt_meas hS)]
    have heq : (X t ⁻¹' S).indicator R =
        fun ω ↦ R ω * (X t ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω; by_cases hω : ω ∈ X t ⁻¹' S <;> simp [hω]
    rw [heq]
    exact hind_int
  have hset_sub : ∫ ω in X t ⁻¹' S, R ω ∂P =
      (∫ ω in X t ⁻¹' S, X T ω ∂P) - ∫ ω in X t ⁻¹' S, m ω ∂P :=
    integral_sub hXT_int.integrableOn hm_int.integrableOn
  linarith

/-- Vector of conditional means $\mathbf{m}_x \in \mathbb{R}^\iota$ at observation times $T_i$
(Equation 9). -/
def linearPriorMeanVec {ι : Type*} (lam η t : ℝ) (T : ι → ℝ) (x : ℝ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i : ι ↦ linearPriorMean1D lam η t (T i) x)

@[simp]
theorem linearPriorMeanVec_ofLp {ι : Type*} (lam η t : ℝ) (T : ι → ℝ) (x : ℝ) (i : ι) :
    (linearPriorMeanVec lam η t T x).ofLp i = linearPriorMean1D lam η t (T i) x := by
  rw [linearPriorMeanVec]

/-- Coordinate sensitivity vector $\partial_x \mathbf{m}_x = \bigl(e^{-\lambda(T_i - t)}\bigr)_i
\in \mathbb{R}^\iota$ of the linear prior mean with respect to the state $x$. -/
def linearPriorMeanDerivVec {ι : Type*} (lam t : ℝ) (T : ι → ℝ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i : ι ↦ Real.exp (-lam * (T i - t)))

@[simp]
theorem linearPriorMeanDerivVec_ofLp {ι : Type*} (lam t : ℝ) (T : ι → ℝ) (i : ι) :
    (linearPriorMeanDerivVec lam t T).ofLp i = Real.exp (-lam * (T i - t)) := by
  rw [linearPriorMeanDerivVec]

/-- Scalar derivative of the conditional mean $m_x(T)$ with respect to $x$
(Equation 9):
$$\frac{\partial m_x(T)}{\partial x} = e^{-\lambda(T - t)}.$$ -/
theorem hasDerivAt_linearPriorMean1D (lam η t T x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ linearPriorMean1D lam η t T y) (Real.exp (-lam * (T - t))) x := by
  have hfun : (fun y : ℝ ↦ linearPriorMean1D lam η t T y) =
      fun y ↦ y * Real.exp (-lam * (T - t)) + (η / lam) * (1 - Real.exp (-lam * (T - t))) := by
    ext y; rw [linearPriorMean1D_apply]
  rw [hfun]
  simpa using ((hasDerivAt_id x).mul_const (Real.exp (-lam * (T - t)))).add_const
    ((η / lam) * (1 - Real.exp (-lam * (T - t))))

private lemma hasFDerivAt_linearPriorMeanVec {ι : Type*} [Finite ι]
    (lam η t : ℝ) (T : ι → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ linearPriorMeanVec lam η t T (y.ofLp 0))
      ((EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : ι ↦
          Real.exp (-lam * (T i - t)) •
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap)) x := by
  have := Fintype.ofFinite ι
  have hcoord : ∀ i : ι, HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ linearPriorMean1D lam η t (T i) (y.ofLp 0))
      (Real.exp (-lam * (T i - t)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap) x := by
    intro i
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap.hasFDerivAt
    simpa [Function.comp_def] using
      (hasDerivAt_linearPriorMean1D lam η t (T i) (x.ofLp 0)).comp_hasFDerivAt x h0
  change HasFDerivAt
    ((EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap ∘
      fun y i ↦ linearPriorMean1D lam η t (T i) (y.ofLp 0))
    ((EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : ι ↦
        Real.exp (-lam * (T i - t)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toContinuousLinearMap)) x
  exact HasFDerivAt.comp x
    (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.hasFDerivAt
    (hasFDerivAt_pi.mpr hcoord)

end LinearPriorMean

/-! ### 3. Conditional Covariance Matrix -/

section LinearPriorCovariance

/-- Integral form of the conditional covariance matrix $\mathbf{C}_{i,j}$
(Equation 10):
$$\mathbf{C}_{i,j} = \varsigma^2 \int_t^{\min(T_i, T_j)}
  e^{-\lambda(T_i - s)} e^{-\lambda(T_j - s)}\,\mathrm{d}s.$$ -/
def linearPriorCovIntegral {ι : Type*} (lam ς t : ℝ) (T : ι → ℝ) (i j : ι) : ℝ :=
  ς ^ 2 * ∫ s in t..min (T i) (T j),
    Real.exp (-lam * (T i - s)) * Real.exp (-lam * (T j - s))

@[simp]
theorem linearPriorCovIntegral_apply {ι : Type*} (lam ς t : ℝ) (T : ι → ℝ) (i j : ι) :
    linearPriorCovIntegral lam ς t T i j =
      ς ^ 2 * ∫ s in t..min (T i) (T j),
        Real.exp (-lam * (T i - s)) * Real.exp (-lam * (T j - s)) := by
  rw [linearPriorCovIntegral]

/-- Closed-form conditional covariance matrix $\mathbf{C} \in \mathbb{R}^{\iota \times \iota}$
(Equation 11):
$$\mathbf{C}_{i,j} = \varsigma^2
  \frac{e^{-\lambda |T_i - T_j|} - e^{-\lambda(T_i + T_j - 2t)}}{2\lambda}.$$ -/
def linearPriorCov {ι : Type*} (lam ς t : ℝ) (T : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j ↦
    ς ^ 2 * ((Real.exp (-lam * |T i - T j|) - Real.exp (-lam * (T i + T j - 2 * t))) / (2 * lam))

@[simp]
theorem linearPriorCov_apply {ι : Type*} (lam ς t : ℝ) (T : ι → ℝ) (i j : ι) :
    linearPriorCov lam ς t T i j =
      ς ^ 2 * ((Real.exp (-lam * |T i - T j|) - Real.exp (-lam * (T i + T j - 2 * t))) /
        (2 * lam)) := by
  rw [linearPriorCov]

/-- Exact evaluation of the covariance integral (Equation 10) yields
the closed-form covariance matrix (Equation 11). -/
theorem linearPriorCovIntegral_eq_linearPriorCov {ι : Type*} {lam : ℝ} (hlam : lam ≠ 0)
    (ς t : ℝ) (T : ι → ℝ) (i j : ι) :
    linearPriorCovIntegral lam ς t T i j = linearPriorCov lam ς t T i j := by
  rw [linearPriorCovIntegral_apply, linearPriorCov_apply]
  congr 1
  have h2lam : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam
  have hint_eq : (∫ s in t..min (T i) (T j),
      Real.exp (-lam * (T i - s)) * Real.exp (-lam * (T j - s))) =
      ∫ s in t..min (T i) (T j),
        Real.exp (-lam * (T i + T j)) * Real.exp (2 * lam * s) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hint_eq]
  have hderiv : ∀ u ∈ uIcc t (min (T i) (T j)),
      HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * (T i + T j)) * Real.exp (2 * lam * s) / (2 * lam))
        (Real.exp (-lam * (T i + T j)) * Real.exp (2 * lam * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * lam * s) (2 * lam) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * lam)
    have hmul := (hlin.exp.const_mul (Real.exp (-lam * (T i + T j)))).div_const (2 * lam)
    refine hmul.congr_deriv ?_
    calc
      Real.exp (-lam * (T i + T j)) * (Real.exp (2 * lam * u) * (2 * lam)) / (2 * lam)
        = Real.exp (-lam * (T i + T j)) * Real.exp (2 * lam * u) * ((2 * lam) / (2 * lam)) := by
            ring
      _ = Real.exp (-lam * (T i + T j)) * Real.exp (2 * lam * u) := by
            rw [div_self h2lam, mul_one]
  have hcont : Continuous fun s : ℝ ↦
      Real.exp (-lam * (T i + T j)) * Real.exp (2 * lam * s) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hmin : T i + T j - 2 * min (T i) (T j) = |T i - T j| := by
    rcases le_total (T i) (T j) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hupper : Real.exp (-lam * (T i + T j)) * Real.exp (2 * lam * min (T i) (T j)) =
      Real.exp (-lam * |T i - T j|) := by
    rw [← Real.exp_add, ← hmin]
    congr 1
    ring
  have hlower : Real.exp (-lam * (T i + T j)) * Real.exp (2 * lam * t) =
      Real.exp (-lam * (T i + T j - 2 * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hupper, hlower, sub_div]

/-- Exact covariance of the pathwise Ornstein–Uhlenbeck process at elapsed times $T_i - t$ and
$T_j - t$ equals `linearPriorCov` (Equation 11). -/
theorem covariance_linearPriorOU_eq_linearPriorCov {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {lam : ℝ} (hlam : lam ≠ 0) (η ς x : ℝ) {t : ℝ≥0} {T : ι → ℝ≥0} {i j : ι}
    (hTi : t ≤ T i) (hTj : t ≤ T j) :
    cov[ornsteinUhlenbeckPathwise lam (η / lam) ς x B (T i - t),
      ornsteinUhlenbeckPathwise lam (η / lam) ς x B (T j - t); P] =
      linearPriorCov lam ς (t : ℝ) (fun k ↦ (T k : ℝ)) i j := by
  rw [hB.covariance_ornsteinUhlenbeckPathwise hlam (η / lam) ς x (T i - t) (T j - t),
    NNReal.coe_sub hTi, NNReal.coe_sub hTj, linearPriorCov_apply]
  have habs : |((T j : ℝ) - (t : ℝ)) - ((T i : ℝ) - (t : ℝ))| = |(T i : ℝ) - (T j : ℝ)| := by
    rw [show ((T j : ℝ) - (t : ℝ)) - ((T i : ℝ) - (t : ℝ)) = (T j : ℝ) - (T i : ℝ) by ring,
      abs_sub_comm]
  have hsum : ((T j : ℝ) - (t : ℝ)) + ((T i : ℝ) - (t : ℝ)) =
      (T i : ℝ) + (T j : ℝ) - 2 * (t : ℝ) := by
    ring
  rw [habs, hsum]
  ring

/-- Exact covariance of coordinates of `linearPriorOUVec` equals `linearPriorCov`
(Equation 11). -/
theorem covariance_linearPriorOUVec_eq_linearPriorCov {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {lam : ℝ} (hlam : lam ≠ 0) (η ς x : ℝ) {t : ℝ≥0} {T : ι → ℝ≥0} {i j : ι}
    (hTi : t ≤ T i) (hTj : t ≤ T j) :
    cov[fun ω ↦ (linearPriorOUVec lam η ς t T B x ω).ofLp i,
      fun ω ↦ (linearPriorOUVec lam η ς t T B x ω).ofLp j; P] =
      linearPriorCov lam ς (t : ℝ) (fun k ↦ (T k : ℝ)) i j := by
  simpa only [linearPriorOUVec_ofLp] using
    covariance_linearPriorOU_eq_linearPriorCov (hB.shift t) hlam η ς x hTi hTj

/-- On the diagonal $i = j$, for $\lambda > 0$ and $t \le T_i$, `linearPriorCov` agrees with the
canonical Ornstein–Uhlenbeck variance `ornsteinUhlenbeckVar lam ς (T i - t)`. -/
theorem linearPriorCov_diag_eq_ornsteinUhlenbeckVar {ι : Type*} {lam : ℝ} (hlam : 0 < lam)
    (ς t : ℝ) (T : ι → ℝ) {i : ι} (hTi : t ≤ T i) :
    linearPriorCov lam ς t T i i = (ornsteinUhlenbeckVar lam ς (T i - t) : ℝ) := by
  rw [linearPriorCov_apply, coe_ornsteinUhlenbeckVar hlam (sub_nonneg.mpr hTi),
    sub_self, abs_zero, mul_zero, Real.exp_zero]
  have harg : -lam * (T i + T i - 2 * t) = -2 * lam * (T i - t) := by ring
  rw [harg]
  ring

/-- Symmetry of the conditional covariance matrix $\mathbf{C}$. -/
theorem isSymm_linearPriorCov {ι : Type*} (lam ς t : ℝ) (T : ι → ℝ) :
    (linearPriorCov lam ς t T).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, linearPriorCov_apply, abs_sub_comm, add_comm]

private lemma memLp_linearPriorOUVec {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (lam η ς : ℝ) (t : ℝ≥0) (T : ι → ℝ≥0) (x : ℝ) :
    MemLp (linearPriorOUVec lam η ς t T B x) 2 P := by
  have hpi : MemLp (fun ω (i : ι) ↦
      ornsteinUhlenbeckPathwise lam (η / lam) ς x
        (fun u ω' ↦ B (t + u) ω' - B t ω') (T i - t) ω) 2 P :=
    memLp_pi_iff.mpr fun i ↦
      (hB.shift t).memLp_ornsteinUhlenbeckPathwise lam (η / lam) ς x (T i - t)
  have hcomp : MemLp ((EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap ∘
      fun ω (i : ι) ↦
        ornsteinUhlenbeckPathwise lam (η / lam) ς x
          (fun u ω' ↦ B (t + u) ω' - B t ω') (T i - t) ω) 2 P :=
    (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.comp_memLp' hpi
  refine hcomp.ae_eq ?_
  filter_upwards with ω
  ext i
  rw [linearPriorOUVec_ofLp]
  rfl

private lemma covMatrix_map_linearPriorOUVec {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Finite ι] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {lam : ℝ} (hlam : lam ≠ 0) (η ς : ℝ) (t : ℝ≥0) (T : ι → ℝ≥0)
    (hT : ∀ i, t ≤ T i) (x : ℝ) :
    TauCeti.covMatrix (P.map (linearPriorOUVec lam η ς t T B x)) =
      linearPriorCov lam ς (t : ℝ) (fun k ↦ (T k : ℝ)) := by
  have := Fintype.ofFinite ι
  have hae : AEMeasurable (linearPriorOUVec lam η ς t T B x) P :=
    (memLp_linearPriorOUVec hB lam η ς t T x).aestronglyMeasurable.aemeasurable
  ext i j
  rw [TauCeti.covMatrix_apply,
    covariance_map (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).aestronglyMeasurable
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).aestronglyMeasurable hae]
  exact covariance_linearPriorOUVec_eq_linearPriorCov hB hlam η ς x (hT i) (hT j)

/-- Positive semidefiniteness of the conditional covariance matrix $\mathbf{C} \succeq 0$ for any
$\lambda \ne 0$ and observation times $T_i \ge t$. -/
theorem posSemidef_linearPriorCov {ι : Type*} [Finite ι] {lam : ℝ} (hlam : lam ≠ 0)
    (ς t : ℝ) (T : ι → ℝ) (hT : ∀ i, t ≤ T i) :
    (linearPriorCov lam ς t T).PosSemidef := by
  have := Fintype.ofFinite ι
  obtain ⟨Ω, mΩ, P, B, _, _, hP, hB, _, _, _⟩ :=
    exists_gluedWiener_ornsteinUhlenbeckCovariance_witness
  let Tnn : ι → ℝ≥0 := fun i ↦ (T i - t).toNNReal
  let X : Ω → EuclideanSpace ℝ ι := linearPriorOUVec lam 0 ς 0 Tnn B 0
  have hX_mem : MemLp X 2 P := memLp_linearPriorOUVec hB lam 0 ς 0 Tnn 0
  have hmap_mem : MemLp id 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX_mem.aestronglyMeasurable.aemeasurable).mpr
      hX_mem
  have hcov_eq : TauCeti.covMatrix (P.map X) = linearPriorCov lam ς t T := by
    rw [covMatrix_map_linearPriorOUVec hB hlam 0 ς 0 Tnn (fun _ ↦ zero_le) 0]
    ext i j
    simp only [linearPriorCov_apply, NNReal.coe_zero, mul_zero, sub_zero, Tnn,
      Real.coe_toNNReal _ (sub_nonneg.mpr (hT i)), Real.coe_toNNReal _ (sub_nonneg.mpr (hT j))]
    have habs : |(T i - t) - (T j - t)| = |T i - T j| := by
      congr 1; ring
    have hsum : (T i - t) + (T j - t) = T i + T j - 2 * t := by ring
    rw [habs, hsum]
  have hpsd := TauCeti.posSemidef_covMatrix (P.map X) hmap_mem
  rwa [hcov_eq] at hpsd

/-- Positive definiteness of the marginal observation covariance matrix
$\mathbf{C} + \boldsymbol{\Sigma}_0 \succ 0$ whenever $\lambda \ne 0$, $T_i \ge t$, and
$\boldsymbol{\Sigma}_0 \succ 0$. -/
theorem posDef_linearPriorCov_add {ι : Type*} [Finite ι]
    {lam : ℝ} (hlam : lam ≠ 0) (ς t : ℝ) (T : ι → ℝ) (hT : ∀ i, t ≤ T i)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    (linearPriorCov lam ς t T + S₀).PosDef := by
  rw [add_comm]
  exact hS₀.add_posSemidef (posSemidef_linearPriorCov hlam ς t T hT)

end LinearPriorCovariance

/-! ### 4. Joint Gaussian Law and End-to-End Stochastic Optimal Control -/

section JointLawAndOptimalControl

private lemma hasGaussianLaw_linearPriorOUVec {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Finite ι] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (lam η ς : ℝ) (t : ℝ≥0) (T : ι → ℝ≥0) (x : ℝ) :
    HasGaussianLaw (linearPriorOUVec lam η ς t T B x) P := by
  classical
  have := Fintype.ofFinite ι
  have hGP : IsGaussianProcess
      (ornsteinUhlenbeckPathwise lam (η / lam) ς x
        (fun u ω' ↦ B (t + u) ω' - B t ω')) P :=
    (hB.shift t).isGaussianProcess_ornsteinUhlenbeckPathwise lam (η / lam) ς x
  let I : Finset ℝ≥0 := Finset.univ.image fun i : ι ↦ T i - t
  have hI : HasGaussianLaw
      (fun ω (s : I) ↦ ornsteinUhlenbeckPathwise lam (η / lam) ς x
        (fun u ω' ↦ B (t + u) ω' - B t ω') s ω) P :=
    hGP.hasGaussianLaw I
  let L : (I → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
    LinearMap.toContinuousLinearMap
      { toFun v := WithLp.toLp 2 fun i : ι ↦
          v ⟨T i - t, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
  have hmap := hI.map_fun L
  refine hmap.congr (Eventually.of_forall fun ω ↦ ?_)
  ext i
  rw [linearPriorOUVec_ofLp]
  rfl

/-- Exact joint multivariate Gaussian law of the Ornstein–Uhlenbeck observation-time vector
$\mathbf{X}(\mathbf{T}) \in \mathbb{R}^\iota$ conditioned on $X(t) = x$:
$$\mathbf{X}(\mathbf{T}) \sim \mathcal{N}(\mathbf{m}_x, \mathbf{C}),$$
where $\mathbf{m}_x$ is `linearPriorMeanVec` (Equation 9) and $\mathbf{C}$ is `linearPriorCov`
(Equations 10–11). -/
theorem hasLaw_linearPriorOUVec {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {lam : ℝ} (hlam : lam ≠ 0) (η ς : ℝ) (t : ℝ≥0) (T : ι → ℝ≥0)
    (hT : ∀ i, t ≤ T i) (x : ℝ) :
    HasLaw (linearPriorOUVec lam η ς t T B x)
      (multivariateGaussian
        (linearPriorMeanVec lam η (t : ℝ) (fun i ↦ (T i : ℝ)) x)
        (linearPriorCov lam ς (t : ℝ) (fun i ↦ (T i : ℝ)))) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hG := hasGaussianLaw_linearPriorOUVec hB lam η ς t T x
  have hlaw := ProbabilityTheory.hasLaw_multivariateGaussian_of_hasGaussianLaw hG
  have hint : Integrable (linearPriorOUVec lam η ς t T B x) P :=
    (memLp_linearPriorOUVec hB lam η ς t T x).integrable one_le_two
  have hmean : (∫ ω, linearPriorOUVec lam η ς t T B x ω ∂P) =
      linearPriorMeanVec lam η (t : ℝ) (fun i ↦ (T i : ℝ)) x := by
    ext i
    have hcoord := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint
    change (∫ ω, (linearPriorOUVec lam η ς t T B x ω).ofLp i ∂P) =
      (∫ ω, linearPriorOUVec lam η ς t T B x ω ∂P).ofLp i at hcoord
    simp only [linearPriorOUVec_ofLp] at hcoord
    rw [← hcoord, linearPriorMeanVec_ofLp]
    simpa only [NNReal.coe_sub (hT i), linearPriorMean1D_eq_ornsteinUhlenbeckMean] using
      (hB.shift t).integral_ornsteinUhlenbeckPathwise lam (η / lam) ς x (T i - t)
  rw [hmean, covMatrix_map_linearPriorOUVec hB hlam η ς t T hT x] at hlaw
  exact hlaw

/-- Exact Gaussian marginalization identity for the 1D linear prior Ornstein–Uhlenbeck process:
$$\mathbb{E}_P\bigl[\mathcal{N}(\mathbf{O}; \mathbf{X}(\mathbf{T}), \boldsymbol{\Sigma}_0)\bigr]
  = \mathcal{N}(\mathbf{O}; \mathbf{m}_x, \mathbf{C} + \boldsymbol{\Sigma}_0).$$ -/
theorem integral_obsLikelihood_linearPriorOUVec_eq {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {lam : ℝ} (hlam : lam ≠ 0) (η ς : ℝ) (t : ℝ≥0) (T : ι → ℝ≥0) (hT : ∀ i, t ≤ T i)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (O : EuclideanSpace ℝ ι) (x : ℝ) :
    (∫ ω, multivariateGaussianPDFReal (linearPriorOUVec lam η ς t T B x ω) S₀ O ∂P) =
      multivariateGaussianPDFReal
        (linearPriorMeanVec lam η (t : ℝ) (fun i ↦ (T i : ℝ)) x)
        (linearPriorCov lam ς (t : ℝ) (fun i ↦ (T i : ℝ)) + S₀) O :=
  integral_obsLikelihood_eq_of_hasLaw_multivariateGaussian
    (hasLaw_linearPriorOUVec hB hlam η ς t T hT x)
    (posSemidef_linearPriorCov hlam ς (t : ℝ) (fun i ↦ (T i : ℝ))
      (fun i ↦ NNReal.coe_le_coe.mpr (hT i)))
    hS₀ O

private lemma measurable_ornsteinUhlenbeckPathwise_comap_Iic {Ω : Type*}
    (lam μ ς x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (hWc : ∀ ω, Continuous fun s : ℝ≥0 ↦ W s ω)
    (t : ℝ≥0) :
    Measurable[MeasurableSpace.comap (fun ω (s : Set.Iic t) ↦ W s.1 ω) inferInstance]
      (ornsteinUhlenbeckPathwise lam μ ς x₀ W t) := by
  let inst : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun ω (s : Set.Iic t) ↦ W s.1 ω) inferInstance
  have hcoord : Measurable (fun ω (s : Set.Iic t) ↦ W s.1 ω) :=
    Measurable.of_comap_le (le_rfl : inst ≤ _)
  have hpi : ∀ s : Set.Iic t, Measurable (fun ω ↦ W s.1 ω) := fun s ↦
    (measurable_pi_apply s).comp hcoord
  let g : ℝ → Ω → ℝ := fun u ω ↦
    Real.exp (-lam * ((t : ℝ) - u)) * (W (min u.toNNReal t) ω - W 0 ω)
  have hg_cont : ∀ ω, Continuous fun u : ℝ ↦ g u ω := fun ω ↦
    (Real.continuous_exp.comp (by fun_prop)).mul
      (((hWc ω).comp (continuous_real_toNNReal.min continuous_const)).sub continuous_const)
  have hg_sm : ∀ u : ℝ, StronglyMeasurable (g u) := fun u ↦
    (measurable_const.mul ((hpi ⟨min u.toNNReal t, min_le_right _ _⟩).sub
      (hpi ⟨0, by simp⟩))).stronglyMeasurable
  have hint_sm : StronglyMeasurable (fun ω ↦ ∫ u in Set.Ioc (0 : ℝ) (t : ℝ), g u ω ∂volume) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      hg_cont hg_sm).integral_prod_left
  have hint_eq : (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ),
        Real.exp (-lam * ((t : ℝ) - u)) * (W u.toNNReal ω - W 0 ω)) =
      fun ω ↦ ∫ u in Set.Ioc (0 : ℝ) (t : ℝ), g u ω ∂volume := by
    ext ω
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    simp only [g, min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hu.2)]
  have hint_meas : Measurable (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ),
      Real.exp (-lam * ((t : ℝ) - u)) * (W u.toNNReal ω - W 0 ω)) := by
    rw [hint_eq]; exact hint_sm.measurable
  have hfun : ornsteinUhlenbeckPathwise lam μ ς x₀ W t = fun ω ↦
      μ + Real.exp (-lam * (t : ℝ)) * (x₀ - μ) +
        ς * ((W t ω - W 0 ω) - lam * ∫ u in (0 : ℝ)..(t : ℝ),
          Real.exp (-lam * ((t : ℝ) - u)) * (W u.toNNReal ω - W 0 ω)) := by
    ext ω; rw [ornsteinUhlenbeckPathwise_apply]; ring
  rw [hfun]
  exact measurable_const.add (measurable_const.mul
    (((hpi ⟨t, le_rfl⟩).sub (hpi ⟨0, by simp⟩)).sub (measurable_const.mul hint_meas)))

private lemma ornsteinUhlenbeckPathwise_decompose {Ω : Type*}
    (lam η ς y : ℝ) (W : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    ornsteinUhlenbeckPathwise lam (η / lam) ς y W s ω =
      linearPriorMean1D lam η 0 (s : ℝ) y +
        ornsteinUhlenbeckPathwise lam 0 ς 0 W s ω := by
  simp only [ornsteinUhlenbeckPathwise_apply, linearPriorMean1D_apply, sub_zero,
    mul_zero, add_zero]
  ring

private lemma continuous_multivariateGaussianPDFReal_uncurry_ou {ι : Type*}
    [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      TauCeti.Probability.multivariateGaussianPDFReal p.1 S p.2 := by
  have hfun : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      TauCeti.Probability.multivariateGaussianPDFReal p.1 S p.2) =
      fun p ↦ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-1 / 2 : ℝ) *
        Real.exp (-⟪p.2 - p.1, S⁻¹.toEuclideanLin.toContinuousLinearMap (p.2 - p.1)⟫ / 2) := by
    ext p
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    rfl
  rw [hfun]
  have hdiff : Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.2 - p.1 :=
    continuous_snd.sub continuous_fst
  have hlin : Continuous fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      S⁻¹.toEuclideanLin.toContinuousLinearMap (p.2 - p.1) :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.comp hdiff
  exact continuous_const.mul (Real.continuous_exp.comp (((hdiff.inner hlin).neg).div_const 2))

private lemma multivariateGaussianPDFReal_le_const_ou {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal m S x ≤
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-1 / 2 : ℝ) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hquad : 0 ≤ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      dotProduct_comm]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS.inv.posSemidef).2 (x - m).ofLp
  have hexp : Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have hcoeff : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-1 / 2 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS.det_pos.le _)
  exact (mul_le_mul_of_nonneg_left hexp hcoeff).trans_eq (mul_one _)

/-- **Conditional expectation of the Gaussian observation likelihood given $X(t)$ (Equation 8 +
Proposition 2)**: for any Brownian motion $B$ with measurable coordinates and continuous paths,
$\lambda \ne 0$, future observation times $t \le T_i$, and positive-definite noise covariance
$\boldsymbol{\Sigma}_0 \succ 0$, the conditional expectation under the prior law of
$\mathcal{N}(\mathbf{O}; \mathbf{X}(\mathbf{T}), \boldsymbol{\Sigma}_0)$ given $X(t)$ equals
$\mathcal{N}(\mathbf{O}; \mathbf{m}_{X(t)}, \mathbf{C} + \boldsymbol{\Sigma}_0)$ $P$-a.e.,
where $X(s) = \mathrm{ornsteinUhlenbeckPathwise}\;\lambda\;(\eta/\lambda)\;\varsigma\;x_0\;B\;s$. -/
theorem condExp_obsLikelihood_ornsteinUhlenbeckPathwise_eq {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBm : ∀ s : ℝ≥0, Measurable (B s)) (hBc : ∀ ω, Continuous fun s : ℝ≥0 ↦ B s ω)
    {lam : ℝ} (hlam : lam ≠ 0) (η ς x₀ : ℝ) (t : ℝ≥0) (T : ι → ℝ≥0)
    (hT : ∀ i, t ≤ T i) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (O : EuclideanSpace ℝ ι) :
    P[fun ω ↦ multivariateGaussianPDFReal
          (WithLp.toLp 2 fun i : ι ↦
            ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ B (T i) ω) S₀ O |
        MeasurableSpace.comap
          (ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ B t) inferInstance] =ᵐ[P]
      fun ω ↦ multivariateGaussianPDFReal
        (linearPriorMeanVec lam η (t : ℝ) (fun i ↦ (T i : ℝ))
          (ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ B t ω))
        (linearPriorCov lam ς (t : ℝ) (fun i ↦ (T i : ℝ)) + S₀) O := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let X := ornsteinUhlenbeckPathwise lam (η / lam) ς x₀ B
  let B' : ℝ≥0 → Ω → ℝ := fun u ω ↦ B (t + u) ω - B t ω
  let Z : Ω → EuclideanSpace ℝ ι := fun ω ↦ linearPriorOUVec lam 0 ς t T B 0 ω
  have hB'c : ∀ ω, Continuous fun u : ℝ≥0 ↦ B' u ω := fun ω ↦
    ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hXt_comap : Measurable[MeasurableSpace.comap (fun ω (s : Set.Iic t) ↦ B s.1 ω) inferInstance]
      (X t) :=
    measurable_ornsteinUhlenbeckPathwise_comap_Iic lam (η / lam) ς x₀ B hBc t
  have hXt_meas : Measurable (X t) :=
    hXt_comap.mono (measurable_pi_iff.mpr fun (s : Set.Iic t) ↦ hBm s.1).comap_le le_rfl
  have hZ_comap : Measurable[MeasurableSpace.comap (fun ω u ↦ B' u ω) inferInstance] Z := by
    have hpi : Measurable[MeasurableSpace.comap (fun ω u ↦ B' u ω) inferInstance]
        (fun ω (i : ι) ↦ (Z ω).ofLp i) := by
      rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup, iSup_le_iff]
      intro i
      rw [MeasurableSpace.comap_comp]
      have hi := measurable_ornsteinUhlenbeckPathwise_comap_Iic lam 0 ς 0 B' hB'c (T i - t)
      have hsub : MeasurableSpace.comap (fun ω (s : Set.Iic (T i - t)) ↦ B' s.1 ω) inferInstance ≤
          MeasurableSpace.comap (fun ω u ↦ B' u ω) inferInstance := by
        have hcomp : (fun ω (s : Set.Iic (T i - t)) ↦ B' s.1 ω) =
            (fun f (s : Set.Iic (T i - t)) ↦ f s.1) ∘ (fun ω u ↦ B' u ω) := rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono
          (measurable_pi_iff.mpr fun (s : Set.Iic (T i - t)) ↦ measurable_pi_apply s.1).comap_le
      have heq : ((fun b : ι → ℝ ↦ b i) ∘ fun ω (j : ι) ↦ (Z ω).ofLp j) =
          ornsteinUhlenbeckPathwise lam 0 ς 0 B' (T i - t) := by
        ext ω
        dsimp only [Function.comp_def, Z]
        rw [linearPriorOUVec_ofLp, zero_div]
      rw [heq]
      exact (hi.mono hsub le_rfl).comap_le
    exact (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp hpi
  have hZ_meas : Measurable Z :=
    hZ_comap.mono (measurable_pi_iff.mpr fun (u : ℝ≥0) ↦ (hBm (t + u)).sub (hBm t)).comap_le le_rfl
  have hind : IndepFun (X t) Z P :=
    ProbabilityTheory.indep_of_indep_of_le (hB.toIsPreBrownianReal.indepFun_shift t).symm
      hXt_comap.comap_le hZ_comap.comap_le
  have hXT_eq : ∀ ω : Ω,
      (WithLp.toLp 2 fun i : ι ↦ X (T i) ω) =
        linearPriorMeanVec lam η (t : ℝ) (fun i ↦ (T i : ℝ)) (X t ω) + Z ω := by
    intro ω
    ext i
    rw [PiLp.add_apply, linearPriorMeanVec_ofLp, linearPriorOUVec_ofLp, zero_div]
    dsimp only [X, B']
    rw [ornsteinUhlenbeckPathwise_flow lam (η / lam) ς x₀ (hBc ω) (hT i),
      ornsteinUhlenbeckPathwise_decompose lam η ς (X t ω) B' (T i - t) ω]
    congr 1
    simp only [linearPriorMean1D_apply, sub_zero, NNReal.coe_sub (hT i), X]
  have hm_cont : Continuous fun y : ℝ ↦
      linearPriorMeanVec lam η (t : ℝ) (fun i ↦ (T i : ℝ)) y :=
    (EuclideanSpace.equiv ι ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by simp only [linearPriorMean1D]; fun_prop)
  let G : ℝ → EuclideanSpace ℝ ι → ℝ := fun y z ↦
    multivariateGaussianPDFReal (linearPriorMeanVec lam η (t : ℝ) (fun i ↦ (T i : ℝ)) y + z) S₀ O
  have hG_cont : Continuous (Function.uncurry G) :=
    (continuous_multivariateGaussianPDFReal_uncurry_ou S₀).comp
      (((hm_cont.comp continuous_fst).add continuous_snd).prodMk continuous_const)
  let Bnd : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S₀.det ^ (-1 / 2 : ℝ)
  have hG_bdd : ∀ y z, ‖G y z‖ ≤ Bnd := fun y z ↦ by
    rw [Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
    exact multivariateGaussianPDFReal_le_const_ou hS₀ _ _
  have hRHS_cont : Continuous fun y : ℝ ↦
      multivariateGaussianPDFReal (linearPriorMeanVec lam η (t : ℝ) (fun i ↦ (T i : ℝ)) y)
        (linearPriorCov lam ς (t : ℝ) (fun i ↦ (T i : ℝ)) + S₀) O :=
    (continuous_multivariateGaussianPDFReal_uncurry_ou _).comp
      (hm_cont.prodMk continuous_const)
  have hCS : (linearPriorCov lam ς (t : ℝ) (fun i ↦ (T i : ℝ)) + S₀).PosDef :=
    posDef_linearPriorCov_add hlam ς (t : ℝ) (fun i ↦ (T i : ℝ))
      (fun i ↦ NNReal.coe_le_coe.mpr (hT i)) hS₀
  let Bnd2 : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
    (linearPriorCov lam ς (t : ℝ) (fun i ↦ (T i : ℝ)) + S₀).det ^ (-1 / 2 : ℝ)
  have hLHS_int : Integrable (fun ω ↦ G (X t ω) (Z ω)) P :=
    Integrable.of_bound (hG_cont.measurable.comp (hXt_meas.prodMk hZ_meas)).aestronglyMeasurable
      Bnd (Eventually.of_forall fun ω ↦ hG_bdd _ _)
  have hRHS_sm : StronglyMeasurable[MeasurableSpace.comap (X t) inferInstance]
      (fun ω ↦ multivariateGaussianPDFReal
        (linearPriorMeanVec lam η (t : ℝ) (fun i ↦ (T i : ℝ)) (X t ω))
        (linearPriorCov lam ς (t : ℝ) (fun i ↦ (T i : ℝ)) + S₀) O) :=
    (hRHS_cont.measurable.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hRHS_int : Integrable
      (fun ω ↦ multivariateGaussianPDFReal
        (linearPriorMeanVec lam η (t : ℝ) (fun i ↦ (T i : ℝ)) (X t ω))
        (linearPriorCov lam ς (t : ℝ) (fun i ↦ (T i : ℝ)) + S₀) O) P :=
    Integrable.of_bound (hRHS_cont.measurable.comp hXt_meas).aestronglyMeasurable Bnd2
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
        exact multivariateGaussianPDFReal_le_const_ou hCS _ _)
  have hcongr_lhs : (fun ω ↦ multivariateGaussianPDFReal
        (WithLp.toLp 2 fun i : ι ↦ X (T i) ω) S₀ O) = fun ω ↦ G (X t ω) (Z ω) := by
    ext ω; dsimp only [G]; rw [hXT_eq ω]
  rw [hcongr_lhs]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hXt_meas.comap_le hLHS_int
    (fun _ _ _ ↦ hRHS_int.integrableOn) (fun s hs _ ↦ ?_) hRHS_sm.aestronglyMeasurable).symm
  rcases hs with ⟨S, hS, rfl⟩
  have hprod_map : P.map (fun ω ↦ (X t ω, Z ω)) = (P.map (X t)).prod (P.map Z) :=
    hind.map_prod_eq_prod_map_map hXt_meas.aemeasurable hZ_meas.aemeasurable
  have hmap_lhs : ∫ ω in X t ⁻¹' S, G (X t ω) (Z ω) ∂P =
      ∫ p in S ×ˢ Set.univ, Function.uncurry G p ∂((P.map (X t)).prod (P.map Z)) := by
    have hpre : (fun ω ↦ (X t ω, Z ω)) ⁻¹' (S ×ˢ Set.univ) = X t ⁻¹' S := by ext ω; simp
    rw [← hprod_map, setIntegral_map (hS.prod MeasurableSet.univ)
      hG_cont.aestronglyMeasurable (hXt_meas.prodMk hZ_meas).aemeasurable, hpre]
    rfl
  have hprod_int : IntegrableOn (Function.uncurry G) (S ×ˢ Set.univ)
      ((P.map (X t)).prod (P.map Z)) :=
    (Integrable.of_bound hG_cont.aestronglyMeasurable Bnd
      (Eventually.of_forall fun p ↦ hG_bdd p.1 p.2)).integrableOn
  have hinner (y : ℝ) : (∫ z in Set.univ, G y z ∂(P.map Z)) =
      multivariateGaussianPDFReal (linearPriorMeanVec lam η (t : ℝ) (fun i ↦ (T i : ℝ)) y)
        (linearPriorCov lam ς (t : ℝ) (fun i ↦ (T i : ℝ)) + S₀) O := by
    have hGy_cont : Continuous (G y) := hG_cont.comp (continuous_const.prodMk continuous_id)
    rw [setIntegral_univ, integral_map hZ_meas.aemeasurable hGy_cont.aestronglyMeasurable]
    have hOU_eq : (fun ω' ↦ G y (Z ω')) =
        fun ω' ↦ multivariateGaussianPDFReal (linearPriorOUVec lam η ς t T B y ω') S₀ O := by
      ext ω'
      refine congrArg (fun m ↦ multivariateGaussianPDFReal m S₀ O) ?_
      ext i
      rw [PiLp.add_apply, linearPriorMeanVec_ofLp, linearPriorOUVec_ofLp, linearPriorOUVec_ofLp]
      simpa only [zero_div, NNReal.coe_sub (hT i), linearPriorMean1D_apply, sub_zero] using
        (ornsteinUhlenbeckPathwise_decompose lam η ς y B' (T i - t) ω').symm
    rw [hOU_eq]
    exact integral_obsLikelihood_linearPriorOUVec_eq hB hlam η ς t T hT hS₀ O y
  have hmap_rhs :
      (∫ ω in X t ⁻¹' S, multivariateGaussianPDFReal
          (linearPriorMeanVec lam η (t : ℝ) (fun i ↦ (T i : ℝ)) (X t ω))
          (linearPriorCov lam ς (t : ℝ) (fun i ↦ (T i : ℝ)) + S₀) O ∂P) =
        ∫ y in S, multivariateGaussianPDFReal
          (linearPriorMeanVec lam η (t : ℝ) (fun i ↦ (T i : ℝ)) y)
          (linearPriorCov lam ς (t : ℝ) (fun i ↦ (T i : ℝ)) + S₀) O ∂(P.map (X t)) := by
    rw [← setIntegral_map hS hRHS_cont.aestronglyMeasurable hXt_meas.aemeasurable]
  rw [hmap_lhs, setIntegral_prod (Function.uncurry G) hprod_int]
  simp_rw [Function.uncurry_apply_pair, hinner]
  exact hmap_rhs

/-- Closed-form scalar optimal control term $u(x, t)$ for the 1D linear prior SDE
(Equations 5 and 9–11):
$$u(x, t) = \varsigma \bigl\langle \partial_x \mathbf{m}_x,
  (\mathbf{C} + \boldsymbol{\Sigma}_0)^{-1}(\mathbf{O} - \mathbf{m}_x) \bigr\rangle.$$ -/
def linearOptimalControl1D {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam η ς t : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ)
    (O : EuclideanSpace ℝ ι) (x : ℝ) : ℝ :=
  ς * ⟪linearPriorMeanDerivVec lam t T,
    (linearPriorCov lam ς t T + S₀)⁻¹.toEuclideanLin (O - linearPriorMeanVec lam η t T x)⟫

@[simp]
theorem linearOptimalControl1D_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam η ς t : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ)
    (O : EuclideanSpace ℝ ι) (x : ℝ) :
    linearOptimalControl1D lam η ς t T S₀ O x =
      ς * ⟪linearPriorMeanDerivVec lam t T,
        (linearPriorCov lam ς t T + S₀)⁻¹.toEuclideanLin
          (O - linearPriorMeanVec lam η t T x)⟫ := by
  rw [linearOptimalControl1D]

/-- Vectorized `EuclideanSpace ℝ (Fin 1)` wrapper for the 1D closed-form linear optimal control
`linearOptimalControl1D`. -/
def linearOptimalControl1DVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam η ς : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ linearOptimalControl1D lam η ς (t : ℝ) T S₀ O (x.ofLp 0))

@[simp]
theorem linearOptimalControl1DVec_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam η ς : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) (k : Fin 1) :
    (linearOptimalControl1DVec lam η ς T S₀ O x t).ofLp k =
      linearOptimalControl1D lam η ς (t : ℝ) T S₀ O (x.ofLp 0) := by
  rw [linearOptimalControl1DVec]

/-- **Future-filtered 1D closed-form linear optimal control** (Equation 3 + Proposition 2):
at time $t : \mathbb{R}_{\ge 0}$, restricts the observations
$(T, \boldsymbol{\Sigma}_0, \mathbf{O})$ to the future observation indices
$\{i \in \iota \mid T_i > t\}$ before applying `linearOptimalControl1D`. When all observation times
satisfy $T_i \le t$, evaluates to $0$. -/
def linearOptimalControl1DFuture {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam η ς : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (t : ℝ≥0) (x : ℝ) : ℝ :=
  let _ := Classical.decPred (fun i : ι ↦ (t : ℝ) < T i)
  linearOptimalControl1D lam η ς (t : ℝ)
    (fun i : {i : ι // (t : ℝ) < T i} ↦ T i.1)
    (S₀.submatrix Subtype.val Subtype.val)
    (WithLp.toLp 2 fun i : {i : ι // (t : ℝ) < T i} ↦ O.ofLp i.1)
    x

/-- Definitional unfolding of `Papers.arxiv_2505_17150.linearOptimalControl1DFuture`. -/
theorem linearOptimalControl1DFuture_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam η ς : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (t : ℝ≥0) (x : ℝ) :
    let _ := Classical.decPred (fun i : ι ↦ (t : ℝ) < T i)
    linearOptimalControl1DFuture lam η ς T S₀ O t x =
      linearOptimalControl1D lam η ς (t : ℝ)
        (fun i : {i : ι // (t : ℝ) < T i} ↦ T i.1)
        (S₀.submatrix Subtype.val Subtype.val)
        (WithLp.toLp 2 fun i : {i : ι // (t : ℝ) < T i} ↦ O.ofLp i.1)
        x := by
  rw [linearOptimalControl1DFuture]

/-- Vectorized `EuclideanSpace ℝ (Fin 1)` wrapper for the future-filtered 1D linear optimal control
`linearOptimalControl1DFuture`. -/
def linearOptimalControl1DFutureVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam η ς : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ linearOptimalControl1DFuture lam η ς T S₀ O t (x.ofLp 0))

@[simp]
theorem linearOptimalControl1DFutureVec_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam η ς : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) (k : Fin 1) :
    (linearOptimalControl1DFutureVec lam η ς T S₀ O x t).ofLp k =
      linearOptimalControl1DFuture lam η ς T S₀ O t (x.ofLp 0) := by
  rw [linearOptimalControl1DFutureVec]

private lemma linearOptimalControl1D_congr_equiv {ι ι' : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (e : ι' ≃ ι) (lam η ς t : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ)
    (O : EuclideanSpace ℝ ι) (x : ℝ) :
    linearOptimalControl1D lam η ς t (T ∘ e) (S₀.submatrix e e)
        (WithLp.toLp 2 fun i' : ι' ↦ O.ofLp (e i')) x =
      linearOptimalControl1D lam η ς t T S₀ O x := by
  rw [linearOptimalControl1D_apply, linearOptimalControl1D_apply]
  congr 1
  have hM : linearPriorCov lam ς t (T ∘ e) + S₀.submatrix e e =
      (linearPriorCov lam ς t T + S₀).submatrix e e := by
    ext i' j'; simp [linearPriorCov_apply]
  rw [hM, Matrix.inv_submatrix_equiv, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, star_trivial,
    linearPriorMeanDerivVec_ofLp, PiLp.sub_apply, linearPriorMeanVec_ofLp, Function.comp_apply]
  refine Fintype.sum_equiv e _ _ fun i' ↦ ?_
  congr 1
  refine Fintype.sum_equiv e _ _ fun j' ↦ ?_
  rfl

/-- Whenever all observations lie strictly in the future ($t < T_i$ for all $i$),
`linearOptimalControl1DFuture` coincides with `linearOptimalControl1D`. -/
theorem linearOptimalControl1DFuture_eq_linearOptimalControl1D {ι : Type*} [Fintype ι]
    [DecidableEq ι] (lam η ς : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    {t : ℝ≥0} (hT : ∀ i : ι, (t : ℝ) < T i) (x : ℝ) :
    linearOptimalControl1DFuture lam η ς T S₀ O t x =
      linearOptimalControl1D lam η ς (t : ℝ) T S₀ O x := by
  let _ := Classical.decPred (fun i : ι ↦ (t : ℝ) < T i)
  exact linearOptimalControl1D_congr_equiv (Equiv.subtypeUnivEquiv hT)
    lam η ς (t : ℝ) T S₀ O x

/-- Vectorized agreement of `linearOptimalControl1DFutureVec` with `linearOptimalControl1DVec`
whenever all observations lie strictly in the future ($t < T_i$ for all $i$). -/
theorem linearOptimalControl1DFutureVec_eq_linearOptimalControl1DVec {ι : Type*} [Fintype ι]
    [DecidableEq ι] (lam η ς : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin 1)) {t : ℝ≥0} (hT : ∀ i : ι, (t : ℝ) < T i) :
    linearOptimalControl1DFutureVec lam η ς T S₀ O x t =
      linearOptimalControl1DVec lam η ς T S₀ O x t := by
  ext k
  rw [linearOptimalControl1DFutureVec_ofLp, linearOptimalControl1DVec_ofLp,
    linearOptimalControl1DFuture_eq_linearOptimalControl1D lam η ς T S₀ O hT]

/-- Once all observation times have elapsed ($T_i \le t$ for all $i$), there are no remaining
future observations and `linearOptimalControl1DFuture` vanishes identically. -/
theorem linearOptimalControl1DFuture_eq_zero_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam η ς : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    {t : ℝ≥0} (hT : ∀ i : ι, T i ≤ (t : ℝ)) (x : ℝ) :
    linearOptimalControl1DFuture lam η ς T S₀ O t x = 0 := by
  let _ := Classical.decPred (fun i : ι ↦ (t : ℝ) < T i)
  have _ : IsEmpty {i : ι // (t : ℝ) < T i} := ⟨fun i ↦ absurd i.2 (not_lt.mpr (hT i.1))⟩
  rw [linearOptimalControl1DFuture, linearOptimalControl1D_apply]
  have hv : linearPriorMeanDerivVec lam (t : ℝ) (fun i : {i : ι // (t : ℝ) < T i} ↦ T i.1) = 0 :=
    Subsingleton.elim _ _
  rw [hv, inner_zero_left, mul_zero]

/-- Vectorized vanishing of `linearOptimalControl1DFutureVec` once all observation times have
elapsed ($T_i \le t$ for all $i$). -/
theorem linearOptimalControl1DFutureVec_eq_zero_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam η ς : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin 1)) {t : ℝ≥0} (hT : ∀ i : ι, T i ≤ (t : ℝ)) :
    linearOptimalControl1DFutureVec lam η ς T S₀ O x t = 0 := by
  ext k
  simp [linearOptimalControl1DFuture_eq_zero_of_le lam η ς T S₀ O hT]

private lemma linearOptimalControlMatrix_eq_linearOptimalControl1DVec
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam η ς : ℝ) (T : ι → ℝ) (S₀ : Matrix ι ι ℝ) (O : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) :
    linearOptimalControlMatrix
        (fun _ ↦ Matrix.of fun _ _ ↦ ς)
        (fun y ↦ linearPriorMeanVec lam η (t : ℝ) T (y.ofLp 0))
        (fun _ ↦ Matrix.of fun i (_ : Fin 1) ↦ Real.exp (-lam * (T i - (t : ℝ))))
        (linearPriorCov lam ς (t : ℝ) T) S₀ O x t =
      linearOptimalControl1DVec lam η ς T S₀ O x t := by
  rw [linearOptimalControlMatrix_apply]
  ext k
  fin_cases k
  rw [linearOptimalControl1DVec_ofLp, linearOptimalControl1D_apply,
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    Fin.sum_univ_one, star_trivial, linearPriorMeanDerivVec_ofLp]
  rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact HJBE optimal control for the marginal Gaussian likelihood of the 1D linear prior SDE
coincides with the closed-form formula `linearOptimalControl1DVec`
(Equations 5 and 9–11). -/
theorem linearOptimalControl1D_eq_hjbe {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : lam ≠ 0) (η ς : ℝ) (T : ι → ℝ) (t : ℝ≥0)
    (hT : ∀ i, (t : ℝ) ≤ T i) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (O : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin 1)) :
    hjbeExactControl (fun _ _ ↦ Matrix.of fun _ _ ↦ ς)
        (fun y s ↦ multivariateGaussianPDFReal
          (linearPriorMeanVec lam η (s : ℝ) T (y.ofLp 0))
          (linearPriorCov lam ς (s : ℝ) T + S₀) O) x t =
      linearOptimalControl1DVec lam η ς T S₀ O x t := by
  have hCS : (linearPriorCov lam ς (t : ℝ) T + S₀).PosDef :=
    posDef_linearPriorCov_add hlam ς (t : ℝ) T hT hS₀
  let A : Matrix ι (Fin 1) ℝ :=
    Matrix.of fun i (_ : Fin 1) ↦ Real.exp (-lam * (T i - (t : ℝ)))
  have hmain := hjbeExactControl_gaussian_eq_linearOptimalControl
    (fun _ ↦ Matrix.of fun (_ _ : Fin 1) ↦ ς)
    (J_x := fun _ ↦ A.toEuclideanLin.toContinuousLinearMap)
    (isSymm_linearPriorCov lam ς (t : ℝ) T) hS₀.isHermitian.isSymm hCS.det_pos O
    ((hasFDerivAt_linearPriorMeanVec lam η (t : ℝ) T x).congr_fderiv (by
      ext v i
      simp [A, Matrix.mulVec, dotProduct])) t
  rw [hjbeExactControl_apply]
  have hmain' : (Matrix.of fun (_ _ : Fin 1) ↦ ς)ᵀ.toEuclideanLin
        (gradient (fun y ↦ Real.log (multivariateGaussianPDFReal
          (linearPriorMeanVec lam η (t : ℝ) T (y.ofLp 0))
          (linearPriorCov lam ς (t : ℝ) T + S₀) O)) x) =
      linearOptimalControlMatrix
        (fun _ ↦ Matrix.of fun (_ _ : Fin 1) ↦ ς)
        (fun y ↦ linearPriorMeanVec lam η (t : ℝ) T (y.ofLp 0))
        (fun _ ↦ A)
        (linearPriorCov lam ς (t : ℝ) T) S₀ O x t := by
    rw [hjbeExactControl_stateIndependent, linearOptimalControlCLM_apply,
      adjoint_toEuclideanLin_apply] at hmain
    rw [hmain, linearOptimalControlMatrix_apply]
  rw [hmain', linearOptimalControlMatrix_eq_linearOptimalControl1DVec]

/-- **Future-filtered exact HJBE optimal control theorem (Equation 3 + Equations 5, 9–11)**:
for *arbitrary* $t : \mathbb{R}_{\ge 0}$ (without assuming $t \le T_i$ for every $i$), the HJBE
exact control of the marginal Gaussian likelihood restricted to future observations
$\{i \in \iota \mid T_i > t\}$ coincides with `linearOptimalControl1DFutureVec`. -/
theorem linearOptimalControl1DFuture_eq_hjbe {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ℝ} (hlam : lam ≠ 0) (η ς : ℝ) (T : ι → ℝ) (t : ℝ≥0)
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (O : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ (Fin 1)) :
    let _ := Classical.decPred (fun i : ι ↦ (t : ℝ) < T i)
    hjbeExactControl (fun _ _ ↦ Matrix.of fun _ _ ↦ ς)
        (fun y s ↦ multivariateGaussianPDFReal
          (linearPriorMeanVec lam η (s : ℝ)
            (fun i : {i : ι // (t : ℝ) < T i} ↦ T i.1) (y.ofLp 0))
          (linearPriorCov lam ς (s : ℝ)
            (fun i : {i : ι // (t : ℝ) < T i} ↦ T i.1) +
            S₀.submatrix Subtype.val Subtype.val)
          (WithLp.toLp 2 fun i : {i : ι // (t : ℝ) < T i} ↦ O.ofLp i.1)) x t =
      linearOptimalControl1DFutureVec lam η ς T S₀ O x t := by
  let _ := Classical.decPred (fun i : ι ↦ (t : ℝ) < T i)
  have hT_fut : ∀ i : {i : ι // (t : ℝ) < T i}, (t : ℝ) ≤ T i.1 := fun i ↦ i.2.le
  have hS₀_fut : (S₀.submatrix Subtype.val Subtype.val).PosDef :=
    hS₀.submatrix (e := (Subtype.val : {i : ι // (t : ℝ) < T i} → ι)) Subtype.val_injective
  have h := linearOptimalControl1D_eq_hjbe hlam η ς
    (fun i : {i : ι // (t : ℝ) < T i} ↦ T i.1) t hT_fut hS₀_fut
    (WithLp.toLp 2 fun i : {i : ι // (t : ℝ) < T i} ↦ O.ofLp i.1) x
  simpa only [linearOptimalControl1DFutureVec, linearOptimalControl1DFuture,
    linearOptimalControl1DVec] using h

/-- **End-to-end stochastic optimal control theorem for the 1D linear prior Ornstein–Uhlenbeck
SDE** (Equations 7–11 + Proposition 2): given any Brownian motion $B$ under $P$, $\lambda \ne 0$,
observation times $T_i \ge t$, and positive-definite observation noise covariance
$\boldsymbol{\Sigma}_0 \succ 0$, the exact HJBE posterior control of the prior expectation
$V(y, t) = \mathbb{E}_P\bigl[\mathcal{N}(\mathbf{O}; \mathbf{X}_y(\mathbf{T}),
\boldsymbol{\Sigma}_0)\bigr]$ driven by the pathwise OU solution `linearPriorOUVec` equals the
closed-form control `linearOptimalControl1DVec`. -/
theorem linearOptimalControl1D_eq_hjbe_of_ouProcess {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {lam : ℝ} (hlam : lam ≠ 0) (η ς : ℝ) (t : ℝ≥0)
    (T : ι → ℝ≥0) (hT : ∀ i, t ≤ T i) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (O : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin 1)) :
    hjbeExactControl (fun _ _ ↦ Matrix.of fun _ _ ↦ ς)
        (fun y _ ↦ ∫ ω, multivariateGaussianPDFReal
          (linearPriorOUVec lam η ς t T B (y.ofLp 0) ω) S₀ O ∂P) x t =
      linearOptimalControl1DVec lam η ς (fun i ↦ (T i : ℝ)) S₀ O x t := by
  let A : Matrix ι (Fin 1) ℝ :=
    Matrix.of fun i (_ : Fin 1) ↦ Real.exp (-lam * ((T i : ℝ) - (t : ℝ)))
  have hmain := hjbeExactControl_hasLaw_gaussian_matrix_eq
    (fun _ ↦ Matrix.of fun (_ _ : Fin 1) ↦ ς)
    (m_x := fun y ↦ linearPriorMeanVec lam η (t : ℝ) (fun i ↦ (T i : ℝ)) (y.ofLp 0))
    (grad_m_x := fun _ ↦ A)
    (fun y ↦ hasLaw_linearPriorOUVec hB hlam η ς t T hT (y.ofLp 0))
    (posSemidef_linearPriorCov hlam ς (t : ℝ) (fun i ↦ (T i : ℝ))
      (fun i ↦ NNReal.coe_le_coe.mpr (hT i)))
    hS₀ O
    ((hasFDerivAt_linearPriorMeanVec lam η (t : ℝ) (fun i ↦ (T i : ℝ)) x).congr_fderiv (by
      ext v i
      simp [A, Matrix.mulVec, dotProduct])) t
  rw [hmain.1, hmain.2, linearOptimalControlMatrix_eq_linearOptimalControl1DVec]

/-- **Future-filtered end-to-end OU stochastic optimal control theorem (Equation 3 + Equations 7–11
+ Proposition 2)**: for any Brownian motion $B$ under $P$, $\lambda \ne 0$, arbitrary $t$ and $T$,
and $\boldsymbol{\Sigma}_0 \succ 0$, the exact HJBE posterior control of the prior expectation
over future observations $\{i \in \iota \mid t < T_i\}$ driven by `linearPriorOUVec` coincides
with `linearOptimalControl1DFutureVec`. -/
theorem linearOptimalControl1DFuture_eq_hjbe_of_ouProcess {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {lam : ℝ} (hlam : lam ≠ 0) (η ς : ℝ) (t : ℝ≥0)
    (T : ι → ℝ≥0) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (O : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ (Fin 1)) :
    let _ := Classical.decPred (fun i : ι ↦ (t : ℝ) < (T i : ℝ))
    hjbeExactControl (fun _ _ ↦ Matrix.of fun _ _ ↦ ς)
        (fun y _ ↦ ∫ ω, multivariateGaussianPDFReal
          (linearPriorOUVec lam η ς t (fun i : {i : ι // (t : ℝ) < (T i : ℝ)} ↦ T i.1) B
            (y.ofLp 0) ω)
          (S₀.submatrix Subtype.val Subtype.val)
          (WithLp.toLp 2 fun i : {i : ι // (t : ℝ) < (T i : ℝ)} ↦ O.ofLp i.1) ∂P) x t =
      linearOptimalControl1DFutureVec lam η ς (fun i ↦ (T i : ℝ)) S₀ O x t := by
  let _ := Classical.decPred (fun i : ι ↦ (t : ℝ) < (T i : ℝ))
  have hT_fut : ∀ i : {i : ι // (t : ℝ) < (T i : ℝ)}, t ≤ T i.1 :=
    fun i ↦ NNReal.coe_le_coe.mp i.2.le
  have hS₀_fut : (S₀.submatrix Subtype.val Subtype.val).PosDef :=
    hS₀.submatrix (e := (Subtype.val : {i : ι // (t : ℝ) < (T i : ℝ)} → ι)) Subtype.val_injective
  have h := linearOptimalControl1D_eq_hjbe_of_ouProcess hB hlam η ς t
    (fun i : {i : ι // (t : ℝ) < (T i : ℝ)} ↦ T i.1) hT_fut hS₀_fut
    (WithLp.toLp 2 fun i : {i : ι // (t : ℝ) < (T i : ℝ)} ↦ O.ofLp i.1) x
  simpa only [linearOptimalControl1DFutureVec, linearOptimalControl1DFuture,
    linearOptimalControl1DVec] using h

end JointLawAndOptimalControl

end Papers.arxiv_2505_17150

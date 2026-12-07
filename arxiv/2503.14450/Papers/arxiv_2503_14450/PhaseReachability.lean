module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, Alessandro Scagliotti,
   "Approximation of diffeomorphisms for quantum state transfers", arXiv:2503.14450,
   https://arxiv.org/abs/2503.14450. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14450.CircleDiffeomorphisms
public import Papers.arxiv_2503_14450.Reachability
public import Papers.arxiv_2503_14450.SchrodingerSystem
public import Papers.arxiv_2503_14450.VectorFieldFlows
public import Papers.arxiv_2503_14450.WeakSolutions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Phase-Modulo Reachability and Smooth-Ansatz Duhamel Bounds on $\mathbb{T}$

This module develops under standard Lean axioms the phase-modulo reachability predicates on
$\mathbb{T}$, $L^2$-limit and smooth-density reduction principles, and the smooth-ansatz Duhamel
residual estimate for Eugenio Pozzoli and Alessandro Scagliotti, *Approximation of diffeomorphisms
for quantum state transfers* (`arXiv:2503.14450v3`).

## Main declarations

* `Papers.«arxiv-2503.14450».IsTorusPhaseApproxReachable`,
  `Papers.«arxiv-2503.14450».IsTorusPhaseSmallTimeApproxReachable`,
  `Papers.«arxiv-2503.14450».IsTorusPhaseSmallTimeApproxReachable.trans`: approximate and
  small-time approximate reachability up to a global phase $\theta \in [0, 2\pi)$ on $\mathbb{T}$,
  together with concatenation transitivity and $L^2$-limit closure.
* `Papers.«arxiv-2503.14450».IsSmoothPeriodicComplex`,
  `Papers.«arxiv-2503.14450».periodicToLp`,
  `Papers.«arxiv-2503.14450».isTorusSmallTimeApproxReachable_of_smoothPeriodic`: $L^2$-density of
  smooth $2\pi$-periodic complex profiles and joint initial-state density reduction for
  contractive linear target operators.
* `Papers.«arxiv-2503.14450».smoothAnsatzResidual`,
  `Papers.«arxiv-2503.14450».norm_torusSchrodingerPropagator_sub_le_integral_smooth_residual`,
  `Papers.«arxiv-2503.14450».norm_torusSchrodingerPropagator_const_sub_le_integral_smooth_residual`:
  smooth-ansatz specialization of the unitary Duhamel residual bound.

## Source correspondence

* `main.tex`, Section 1.1–1.2 (lines 113–133, 148–153) and Section 2 (lines 197–225).

## Formalization notes

None in the scope of this module.
-/

public section

noncomputable section

open Complex ContinuousMap Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Manifold NNReal Real

namespace Papers.arxiv_2503_14450

/-! ### 1. Phase-Modulo Reachability, Closure Laws, and Smooth-Density Reduction -/

/-- Approximate reachability of $\psi_1$ from $\psi_0$ up to a global phase $\theta \in [0, 2\pi)$
for the controlled bilinear Schrödinger equation on $\mathbb{T} = \mathrm{AddCircle}(2\pi)$. -/
@[expose] def IsTorusPhaseApproxReachable
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) {m : ℕ} (W : Fin m → C(Torus1, ℝ))
    (ψ₀ ψ₁ : Lp ℂ 2 (volume : Measure Torus1)) : Prop :=
  ∀ ε > 0, ∃ T ≥ 0, ∃ θ ∈ Ico (0 : ℝ) (2 * Real.pi),
    ∃ u : ℝ → Fin m → ℝ, ∃ hu : IntegrableOn u (Icc 0 T),
      ‖torusSchrodingerPropagator V W T u hu ψ₀ T -
        Complex.exp (Complex.I * (θ : ℂ)) • ψ₁‖ < ε

/-- Definitional unfolding of `IsTorusPhaseApproxReachable`. -/
theorem isTorusPhaseApproxReachable_def
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) {m : ℕ} (W : Fin m → C(Torus1, ℝ))
    (ψ₀ ψ₁ : Lp ℂ 2 (volume : Measure Torus1)) :
    IsTorusPhaseApproxReachable V W ψ₀ ψ₁ =
      (∀ ε > 0, ∃ T ≥ 0, ∃ θ ∈ Ico (0 : ℝ) (2 * Real.pi),
        ∃ u : ℝ → Fin m → ℝ, ∃ hu : IntegrableOn u (Icc 0 T),
          ‖torusSchrodingerPropagator V W T u hu ψ₀ T -
            Complex.exp (Complex.I * (θ : ℂ)) • ψ₁‖ < ε) := rfl

/-- Characterization of `IsTorusPhaseApproxReachable`. -/
@[simp, grind =]
theorem isTorusPhaseApproxReachable_iff
    {V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)} {m : ℕ} {W : Fin m → C(Torus1, ℝ)}
    {ψ₀ ψ₁ : Lp ℂ 2 (volume : Measure Torus1)} :
    IsTorusPhaseApproxReachable V W ψ₀ ψ₁ ↔
      ∀ ε > 0, ∃ T ≥ 0, ∃ θ ∈ Ico (0 : ℝ) (2 * Real.pi),
        ∃ u : ℝ → Fin m → ℝ, ∃ hu : IntegrableOn u (Icc 0 T),
          ‖torusSchrodingerPropagator V W T u hu ψ₀ T -
            Complex.exp (Complex.I * (θ : ℂ)) • ψ₁‖ < ε := Iff.rfl

/-- Small-time approximate reachability of $\psi_1$ from $\psi_0$ up to a global phase
$\theta \in [0, 2\pi)$ for the controlled bilinear Schrödinger equation on $\mathbb{T}$. -/
@[expose] def IsTorusPhaseSmallTimeApproxReachable
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) {m : ℕ} (W : Fin m → C(Torus1, ℝ))
    (ψ₀ ψ₁ : Lp ℂ 2 (volume : Measure Torus1)) : Prop :=
  ∀ ε > 0, ∃ τ ∈ Icc (0 : ℝ) ε, ∃ θ ∈ Ico (0 : ℝ) (2 * Real.pi),
    ∃ u : ℝ → Fin m → ℝ, ∃ hu : IntegrableOn u (Icc 0 τ),
      ‖torusSchrodingerPropagator V W τ u hu ψ₀ τ -
        Complex.exp (Complex.I * (θ : ℂ)) • ψ₁‖ < ε

/-- Definitional unfolding of `IsTorusPhaseSmallTimeApproxReachable`. -/
theorem isTorusPhaseSmallTimeApproxReachable_def
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) {m : ℕ} (W : Fin m → C(Torus1, ℝ))
    (ψ₀ ψ₁ : Lp ℂ 2 (volume : Measure Torus1)) :
    IsTorusPhaseSmallTimeApproxReachable V W ψ₀ ψ₁ =
      (∀ ε > 0, ∃ τ ∈ Icc (0 : ℝ) ε, ∃ θ ∈ Ico (0 : ℝ) (2 * Real.pi),
        ∃ u : ℝ → Fin m → ℝ, ∃ hu : IntegrableOn u (Icc 0 τ),
          ‖torusSchrodingerPropagator V W τ u hu ψ₀ τ -
            Complex.exp (Complex.I * (θ : ℂ)) • ψ₁‖ < ε) := rfl

/-- Characterization of `IsTorusPhaseSmallTimeApproxReachable`. -/
@[simp, grind =]
theorem isTorusPhaseSmallTimeApproxReachable_iff
    {V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)} {m : ℕ} {W : Fin m → C(Torus1, ℝ)}
    {ψ₀ ψ₁ : Lp ℂ 2 (volume : Measure Torus1)} :
    IsTorusPhaseSmallTimeApproxReachable V W ψ₀ ψ₁ ↔
      ∀ ε > 0, ∃ τ ∈ Icc (0 : ℝ) ε, ∃ θ ∈ Ico (0 : ℝ) (2 * Real.pi),
        ∃ u : ℝ → Fin m → ℝ, ∃ hu : IntegrableOn u (Icc 0 τ),
          ‖torusSchrodingerPropagator V W τ u hu ψ₀ τ -
            Complex.exp (Complex.I * (θ : ℂ)) • ψ₁‖ < ε := Iff.rfl

/-- Exact-phase approximate reachability implies phase-modulo approximate reachability. -/
theorem IsTorusApproxReachable.isTorusPhaseApproxReachable
    {V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)} {m : ℕ} {W : Fin m → C(Torus1, ℝ)}
    {ψ₀ ψ₁ : Lp ℂ 2 (volume : Measure Torus1)} (h : IsTorusApproxReachable V W ψ₀ ψ₁) :
    IsTorusPhaseApproxReachable V W ψ₀ ψ₁ := fun ε hε ↦ by
  obtain ⟨T, hT, u, hu, hdist⟩ := h ε hε
  exact ⟨T, hT, 0, ⟨le_rfl, Real.two_pi_pos⟩, u, hu, by simpa using hdist⟩

/-- Exact-phase small-time approximate reachability implies phase-modulo small-time approximate
reachability. -/
theorem IsTorusSmallTimeApproxReachable.isTorusPhaseSmallTimeApproxReachable
    {V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)} {m : ℕ} {W : Fin m → C(Torus1, ℝ)}
    {ψ₀ ψ₁ : Lp ℂ 2 (volume : Measure Torus1)} (h : IsTorusSmallTimeApproxReachable V W ψ₀ ψ₁) :
    IsTorusPhaseSmallTimeApproxReachable V W ψ₀ ψ₁ := fun ε hε ↦ by
  obtain ⟨τ, hτ0, hτle, u, hu, hdist⟩ := h ε hε ε hε
  exact ⟨τ, ⟨hτ0, hτle⟩, 0, ⟨le_rfl, Real.two_pi_pos⟩, u, hu, by simpa using hdist⟩

/-- Phase-modulo small-time approximate reachability implies phase-modulo arbitrary-time
approximate reachability. -/
theorem IsTorusPhaseSmallTimeApproxReachable.isTorusPhaseApproxReachable
    {V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)} {m : ℕ} {W : Fin m → C(Torus1, ℝ)}
    {ψ₀ ψ₁ : Lp ℂ 2 (volume : Measure Torus1)}
    (h : IsTorusPhaseSmallTimeApproxReachable V W ψ₀ ψ₁) :
    IsTorusPhaseApproxReachable V W ψ₀ ψ₁ := fun ε hε ↦ by
  obtain ⟨τ, hτ, θ, hθ, u, hu, hdist⟩ := h ε hε
  exact ⟨τ, hτ.1, θ, hθ, u, hu, hdist⟩

/-- Reflexivity of `IsTorusSmallTimeApproxReachable` via zero evolution time $T = 0$. -/
theorem IsTorusSmallTimeApproxReachable.refl
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) {m : ℕ} (W : Fin m → C(Torus1, ℝ))
    (ψ₀ : Lp ℂ 2 (volume : Measure Torus1)) :
    IsTorusSmallTimeApproxReachable V W ψ₀ ψ₀ := fun ε hε _ _ ↦
  ⟨0, le_rfl, by positivity, 0, integrableOn_zero, by simpa using hε⟩

/-- Reflexivity of `IsTorusPhaseSmallTimeApproxReachable`. -/
theorem IsTorusPhaseSmallTimeApproxReachable.refl
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) {m : ℕ} (W : Fin m → C(Torus1, ℝ))
    (ψ₀ : Lp ℂ 2 (volume : Measure Torus1)) :
    IsTorusPhaseSmallTimeApproxReachable V W ψ₀ ψ₀ :=
  (IsTorusSmallTimeApproxReachable.refl V W ψ₀).isTorusPhaseSmallTimeApproxReachable

/-- Isometric preservation of $L^2$-distances by `torusSchrodingerPropagator`. -/
theorem norm_torusSchrodingerPropagator_sub
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) {m : ℕ} (W : Fin m → C(Torus1, ℝ))
    {T : ℝ} (hT : 0 ≤ T) (u : ℝ → Fin m → ℝ) (hu : IntegrableOn u (Icc 0 T))
    (ψ₀ ψ₁ : Lp ℂ 2 (volume : Measure Torus1)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖torusSchrodingerPropagator V W T u hu ψ₀ t -
      torusSchrodingerPropagator V W T u hu ψ₁ t‖ = ‖ψ₀ - ψ₁‖ := by
  have hsmul := torusSchrodingerPropagator_smul V W hT u hu (-1 : ℂ) ψ₁ ht
  simp only [neg_one_smul] at hsmul
  have hadd := torusSchrodingerPropagator_add V W hT u hu ψ₀ (-ψ₁) ht
  rw [hsmul, ← sub_eq_add_neg, ← sub_eq_add_neg] at hadd
  rw [← hadd, norm_torusSchrodingerPropagator V W hT u hu (ψ₀ - ψ₁) ht]

private lemma norm_exp_I_mul_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r

private lemma norm_exp_neg_I_mul_ofReal (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = Complex.I * ((-r : ℝ) : ℂ) by push_cast; ring]
  exact norm_exp_I_mul_ofReal (-r)

/-- Concatenation transitivity of `IsTorusPhaseSmallTimeApproxReachable`, reducing the summed
global phase $\theta_1 + \theta_2$ modulo $2\pi$ into $[0, 2\pi)$. -/
theorem IsTorusPhaseSmallTimeApproxReachable.trans
    {V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)} {m : ℕ} {W : Fin m → C(Torus1, ℝ)}
    {ψ₀ ψ₁ ψ₂ : Lp ℂ 2 (volume : Measure Torus1)}
    (h₁ : IsTorusPhaseSmallTimeApproxReachable V W ψ₀ ψ₁)
    (h₂ : IsTorusPhaseSmallTimeApproxReachable V W ψ₁ ψ₂) :
    IsTorusPhaseSmallTimeApproxReachable V W ψ₀ ψ₂ := by
  intro ε hε
  obtain ⟨τ₁, ⟨hτ₁0, hτ₁le⟩, θ₁, _, u₁, hu₁, hdist₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨τ₂, ⟨hτ₂0, hτ₂le⟩, θ₂, _, u₂, hu₂, hdist₂⟩ := h₂ (ε / 2) (half_pos hε)
  let k : ℤ := ⌊(θ₁ + θ₂) / (2 * Real.pi)⌋
  let θ : ℝ := (θ₁ + θ₂) - (k : ℝ) * (2 * Real.pi)
  have hθ_mem : θ ∈ Ico (0 : ℝ) (2 * Real.pi) :=
    ⟨by have h := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((θ₁ + θ₂) / (2 * Real.pi)))
        dsimp [θ, k] at h ⊢; linarith,
     by have h := (div_lt_iff₀ Real.two_pi_pos).mp
          (Int.lt_floor_add_one ((θ₁ + θ₂) / (2 * Real.pi)))
        dsimp [θ, k] at h ⊢; linarith⟩
  have hexp_θ : Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp (Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (θ₂ : ℂ)) := by
    rw [show Complex.I * (θ : ℂ) = (Complex.I * (θ₁ : ℂ) + Complex.I * (θ₂ : ℂ)) +
      ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by dsimp [θ]; push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow,
      mul_one]
  refine ⟨τ₁ + τ₂, ⟨add_nonneg hτ₁0 hτ₂0, by linarith⟩, θ, hθ_mem,
    fun t ↦ if t ≤ τ₁ then u₁ t else u₂ (t - τ₁), integrableOn_concatControl hτ₁0 hτ₂0 hu₁ hu₂, ?_⟩
  rw [torusSchrodingerPropagator_concat V W hτ₁0 hτ₂0 hu₁ hu₂ ψ₀, hexp_θ, mul_smul]
  set ψ₁' := torusSchrodingerPropagator V W τ₁ u₁ hu₁ ψ₀ τ₁
  set c₁ := Complex.exp (Complex.I * (θ₁ : ℂ))
  set c₂ := Complex.exp (Complex.I * (θ₂ : ℂ))
  have hsmul := torusSchrodingerPropagator_smul V W hτ₂0 u₂ hu₂ c₁ ψ₁ ⟨hτ₂0, le_rfl⟩
  rw [show torusSchrodingerPropagator V W τ₂ u₂ hu₂ ψ₁' τ₂ - c₁ • (c₂ • ψ₂) =
    (torusSchrodingerPropagator V W τ₂ u₂ hu₂ ψ₁' τ₂ -
      torusSchrodingerPropagator V W τ₂ u₂ hu₂ (c₁ • ψ₁) τ₂) +
    c₁ • (torusSchrodingerPropagator V W τ₂ u₂ hu₂ ψ₁ τ₂ - c₂ • ψ₂) by rw [hsmul, smul_sub]; abel]
  have ht1 : ‖torusSchrodingerPropagator V W τ₂ u₂ hu₂ ψ₁' τ₂ -
      torusSchrodingerPropagator V W τ₂ u₂ hu₂ (c₁ • ψ₁) τ₂‖ < ε / 2 := by
    rwa [norm_torusSchrodingerPropagator_sub V W hτ₂0 u₂ hu₂ ψ₁' (c₁ • ψ₁) ⟨hτ₂0, le_rfl⟩]
  have ht2 : ‖c₁ • (torusSchrodingerPropagator V W τ₂ u₂ hu₂ ψ₁ τ₂ - c₂ • ψ₂)‖ < ε / 2 := by
    rwa [norm_smul, norm_exp_I_mul_ofReal, one_mul]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Target $L^2$-limit closure of `IsTorusSmallTimeApproxReachable`. -/
theorem IsTorusSmallTimeApproxReachable.of_tendsto_right
    {V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)} {m : ℕ} {W : Fin m → C(Torus1, ℝ)}
    {ψ₀ ψ₁ : Lp ℂ 2 (volume : Measure Torus1)} {ψ_seq : ℕ → Lp ℂ 2 (volume : Measure Torus1)}
    (h_reach : ∀ n : ℕ, IsTorusSmallTimeApproxReachable V W ψ₀ (ψ_seq n))
    (h_lim : Tendsto ψ_seq atTop (𝓝 ψ₁)) :
    IsTorusSmallTimeApproxReachable V W ψ₀ ψ₁ := by
  intro ε hε T₀ hT₀
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_lim (ε / 2) (half_pos hε)
  have hdist_N : ‖ψ_seq N - ψ₁‖ < ε / 2 := by simpa only [dist_eq_norm] using hN N le_rfl
  obtain ⟨T, hT0, hTle, u, hu, hreach_N⟩ := h_reach N (ε / 2) (half_pos hε) T₀ hT₀
  exact ⟨T, hT0, hTle, u, hu, (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add hreach_N hdist_N).trans_eq (add_halves ε))⟩

/-- Target $L^2$-limit closure of `IsTorusPhaseSmallTimeApproxReachable`. -/
theorem IsTorusPhaseSmallTimeApproxReachable.of_tendsto_right
    {V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)} {m : ℕ} {W : Fin m → C(Torus1, ℝ)}
    {ψ₀ ψ₁ : Lp ℂ 2 (volume : Measure Torus1)} {ψ_seq : ℕ → Lp ℂ 2 (volume : Measure Torus1)}
    (h_reach : ∀ n : ℕ, IsTorusPhaseSmallTimeApproxReachable V W ψ₀ (ψ_seq n))
    (h_lim : Tendsto ψ_seq atTop (𝓝 ψ₁)) :
    IsTorusPhaseSmallTimeApproxReachable V W ψ₀ ψ₁ := by
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_lim (ε / 2) (half_pos hε)
  have hdist_N : ‖ψ_seq N - ψ₁‖ < ε / 2 := by simpa only [dist_eq_norm] using hN N le_rfl
  obtain ⟨τ, hτ, θ, hθ, u, hu, hreach_N⟩ := h_reach N (ε / 2) (half_pos hε)
  refine ⟨τ, ⟨hτ.1, hτ.2.trans (half_le_self hε.le)⟩, θ, hθ, u, hu, ?_⟩
  have hc : ‖Complex.exp (Complex.I * (θ : ℂ)) • ψ_seq N -
      Complex.exp (Complex.I * (θ : ℂ)) • ψ₁‖ < ε / 2 := by
    rwa [← smul_sub, norm_smul, norm_exp_I_mul_ofReal, one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add hreach_N hc).trans_eq (add_halves ε))

/-- Smooth $2\pi$-periodic complex profile $\phi \colon \mathbb{R} \to \mathbb{C}$. -/
@[expose] def IsSmoothPeriodicComplex (ϕ : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ ϕ ∧ Function.Periodic ϕ (2 * Real.pi)

/-- Definitional unfolding of `IsSmoothPeriodicComplex`. -/
theorem isSmoothPeriodicComplex_def (ϕ : ℝ → ℂ) :
    IsSmoothPeriodicComplex ϕ = (ContDiff ℝ ∞ ϕ ∧ Function.Periodic ϕ (2 * Real.pi)) := rfl

/-- Characterization of `IsSmoothPeriodicComplex`. -/
@[simp, grind =]
theorem isSmoothPeriodicComplex_iff {ϕ : ℝ → ℂ} :
    IsSmoothPeriodicComplex ϕ ↔ ContDiff ℝ ∞ ϕ ∧ Function.Periodic ϕ (2 * Real.pi) := Iff.rfl

/-- Canonical $L^2(\mathbb{T}, \mathrm{volume})$ element associated to a continuous $2\pi$-periodic
profile $\phi \colon \mathbb{R} \to \mathbb{C}$. -/
@[expose] def periodicToLp (ϕ : ℝ → ℂ) (hcont : Continuous ϕ)
    (hper : Function.Periodic ϕ (2 * Real.pi)) : Lp ℂ 2 (volume : Measure Torus1) :=
  ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ
    ⟨hper.lift, (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hcont⟩

/-- Definitional unfolding of `periodicToLp`. -/
theorem periodicToLp_def (ϕ : ℝ → ℂ) (hcont : Continuous ϕ)
    (hper : Function.Periodic ϕ (2 * Real.pi)) :
    periodicToLp ϕ hcont hper =
      ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ
        ⟨hper.lift, (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hcont⟩ := rfl

/-- Almost-everywhere evaluation of `periodicToLp`. -/
theorem periodicToLp_coeFn (ϕ : ℝ → ℂ) (hcont : Continuous ϕ)
    (hper : Function.Periodic ϕ (2 * Real.pi)) :
    ∀ᵐ x ∂(volume : Measure Torus1), periodicToLp ϕ hcont hper x = hper.lift x :=
  ContinuousMap.coeFn_toLp (p := 2) (μ := (volume : Measure Torus1)) (𝕜 := ℂ)
    ⟨hper.lift, (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hcont⟩

/-- Pointwise congruence for `periodicToLp`, independent of the continuity/periodicity witnesses. -/
theorem periodicToLp_congr {ϕ₁ ϕ₂ : ℝ → ℂ} {hc₁ : Continuous ϕ₁} {hc₂ : Continuous ϕ₂}
    {hp₁ : Function.Periodic ϕ₁ (2 * Real.pi)} {hp₂ : Function.Periodic ϕ₂ (2 * Real.pi)}
    (h : ∀ x : ℝ, ϕ₁ x = ϕ₂ x) : periodicToLp ϕ₁ hc₁ hp₁ = periodicToLp ϕ₂ hc₂ hp₂ := by
  rw [periodicToLp_def, periodicToLp_def]; congr 1; ext z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  simp [Function.Periodic.lift_coe, h x]

/-- Pointwise bound to $L^2(\mathbb{T}, \mathrm{volume})$ norm bound for `periodicToLp`: if
$\|\phi(x)\| \le M$ on $[0, 2\pi]$ ($M \ge 0$), then $\|\phi_{L^2}\| \le \sqrt{2\pi}\,M$. -/
theorem norm_periodicToLp_le_of_bound {ϕ : ℝ → ℂ} (hcont : Continuous ϕ)
    (hper : Function.Periodic ϕ (2 * Real.pi)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), ‖ϕ x‖ ≤ M) :
    ‖periodicToLp ϕ hcont hper‖ ≤ Real.sqrt (2 * Real.pi) * M := by
  have hsq_eq : ‖periodicToLp ϕ hcont hper‖ ^ 2 = ∫ x in (0 : ℝ)..2 * Real.pi, ‖ϕ x‖ ^ 2 := by
    have h1 := congrArg RCLike.re
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x := periodicToLp ϕ hcont hper))
    rw [L2.inner_def, ← integral_re (L2.integrable_inner _ _), ← map_pow, RCLike.ofReal_re] at h1
    have hint : (∫ z : Torus1,
        RCLike.re ⟪periodicToLp ϕ hcont hper z, periodicToLp ϕ hcont hper z⟫_ℂ) =
        ∫ z : Torus1, ‖hper.lift z‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [periodicToLp_coeFn ϕ hcont hper] with z hz
      rw [hz, inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re]
    have hpre := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
      (fun z : Torus1 ↦ ‖hper.lift z‖ ^ 2)
    rw [zero_add] at hpre
    exact h1.symm.trans (hint.trans (hpre.symm.trans
      (intervalIntegral.integral_congr fun x _ ↦ by rw [Function.Periodic.lift_coe])))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hsq_eq, mul_pow, Real.sq_sqrt Real.two_pi_pos.le]
  have hm := intervalIntegral.integral_mono_on Real.two_pi_pos.le
    ((hcont.norm.pow 2).intervalIntegrable 0 (2 * Real.pi))
    (intervalIntegrable_const (μ := volume))
    fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) (hbound x hx) 2
  simpa [smul_eq_mul] using hm

private lemma isSmoothPeriodicComplex_of_fourier_span {p : C(Torus1, ℂ)}
    (hp : p ∈ Submodule.span ℂ (Set.range (fourier (T := 2 * Real.pi)))) :
    IsSmoothPeriodicComplex (fun x : ℝ ↦ p (x : Torus1)) := by
  refine ⟨?_, fun x ↦ congrArg p (AddCircle.coe_add_period (2 * Real.pi) x)⟩
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n, rfl⟩ := hf
    have hfun : (fun x : ℝ ↦ (fourier n (x : Torus1) : ℂ)) =
        fun x : ℝ ↦ Complex.exp ((Complex.I * (n : ℂ)) * (x : ℂ)) := by
      ext x; rw [fourier_coe_apply]; congr 1; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rw [hfun]
    exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  | zero => exact contDiff_const
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul _ _ _ h => exact contDiff_const.mul h

/-- Smooth $2\pi$-periodic profiles embedded via `periodicToLp` are dense in
$L^2(\mathbb{T}, \mathrm{volume})$. -/
theorem exists_isSmoothPeriodicComplex_approx
    (ψ₀ : Lp ℂ 2 (volume : Measure Torus1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ϕ : ℝ → ℂ) (hϕ : IsSmoothPeriodicComplex ϕ),
      ‖ψ₀ - periodicToLp ϕ hϕ.1.continuous hϕ.2‖ < δ := by
  have hd_trig := (ContinuousMap.toLp_denseRange ℂ (volume : Measure Torus1) ℂ (p := 2)
    (by simp)).topologicalClosure_map_submodule (span_fourier_closure_eq_top (T := 2 * Real.pi))
  let S := Submodule.map (ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ).toLinearMap
    (Submodule.span ℂ (Set.range (fourier (T := 2 * Real.pi))))
  have hmem : ψ₀ ∈ closure (S : Set (Lp ℂ 2 (volume : Measure Torus1))) := by
    change ψ₀ ∈ S.topologicalClosure; rw [hd_trig]; trivial
  obtain ⟨_, ⟨p, hp_span, rfl⟩, hp_dist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  have hϕ := isSmoothPeriodicComplex_of_fourier_span hp_span
  refine ⟨fun x ↦ p (x : Torus1), hϕ, ?_⟩
  have heq : periodicToLp (fun x ↦ p (x : Torus1)) hϕ.1.continuous hϕ.2 =
      ContinuousMap.toLp 2 (volume : Measure Torus1) ℂ p := by
    rw [periodicToLp_def]; congr 1; ext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact hϕ.2.lift_coe x
  rwa [heq, ← dist_eq_norm]

/-- **Joint initial-state $L^2$-density reduction**: if a bounded linear operator
$U \colon L^2(\mathbb{T}) \to L^2(\mathbb{T})$ satisfies $\|U\| \le 1$ and
$\phi_{L^2} \mapsto U \phi_{L^2}$ is small-time approximately reachable for every smooth
$2\pi$-periodic profile $\phi$, then $\psi_0 \mapsto U \psi_0$ is small-time approximately
reachable for every $\psi_0 \in L^2(\mathbb{T})$. -/
theorem isTorusSmallTimeApproxReachable_of_smoothPeriodic
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) {m : ℕ} (W : Fin m → C(Torus1, ℝ))
    (U : Lp ℂ 2 (volume : Measure Torus1) →L[ℂ] Lp ℂ 2 (volume : Measure Torus1)) (hU : ‖U‖ ≤ 1)
    (h_smooth : ∀ (ϕ : ℝ → ℂ) (hϕ : IsSmoothPeriodicComplex ϕ),
      IsTorusSmallTimeApproxReachable V W
        (periodicToLp ϕ hϕ.1.continuous hϕ.2) (U (periodicToLp ϕ hϕ.1.continuous hϕ.2)))
    (ψ₀ : Lp ℂ 2 (volume : Measure Torus1)) :
    IsTorusSmallTimeApproxReachable V W ψ₀ (U ψ₀) := by
  intro ε hε T₀ hT₀
  obtain ⟨ϕ, hϕ, hϕ_dist⟩ := exists_isSmoothPeriodicComplex_approx ψ₀ (by positivity : 0 < ε / 3)
  set ϕ_L2 := periodicToLp ϕ hϕ.1.continuous hϕ.2
  obtain ⟨T, hT0, hTle, u, hu, hreach⟩ := h_smooth ϕ hϕ (ε / 3) (by positivity) T₀ hT₀
  refine ⟨T, hT0, hTle, u, hu, ?_⟩
  rw [show torusSchrodingerPropagator V W T u hu ψ₀ T - U ψ₀ =
    (torusSchrodingerPropagator V W T u hu ψ₀ T - torusSchrodingerPropagator V W T u hu ϕ_L2 T) +
    (torusSchrodingerPropagator V W T u hu ϕ_L2 T - U ϕ_L2) + U (ϕ_L2 - ψ₀) by rw [map_sub]; abel]
  have h1 : ‖torusSchrodingerPropagator V W T u hu ψ₀ T -
      torusSchrodingerPropagator V W T u hu ϕ_L2 T‖ < ε / 3 := by
    rwa [norm_torusSchrodingerPropagator_sub V W hT0 u hu ψ₀ ϕ_L2 ⟨hT0, le_rfl⟩]
  have h3 : ‖U (ϕ_L2 - ψ₀)‖ < ε / 3 := by
    calc ‖U (ϕ_L2 - ψ₀)‖ ≤ ‖U‖ * ‖ϕ_L2 - ψ₀‖ := U.le_opNorm _
      _ ≤ 1 * ‖ψ₀ - ϕ_L2‖ := by
        rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hU (norm_nonneg _)
      _ < ε / 3 := by linarith
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt (by linarith)

/-! ### 2. Smooth-Ansatz Specialization of the Unitary Duhamel Residual Bound -/

/-- Periodicity of the spatial derivative of a $2\pi$-periodic complex function. -/
theorem periodic_deriv_space {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (deriv f) (2 * Real.pi) := by
  intro x
  have hfun : deriv (fun y ↦ f (y + 2 * Real.pi)) x = deriv f (x + 2 * Real.pi) := by
    simpa using deriv_comp_add_const (x := x) f (2 * Real.pi)
  rw [show (fun y ↦ f (y + 2 * Real.pi)) = f from funext hper] at hfun
  exact hfun.symm

/-- Spatial $2\pi$-periodicity of the time derivative of a spatially $2\pi$-periodic family. -/
theorem periodic_deriv_time {η : ℝ → ℝ → ℂ}
    (hper : ∀ t, Function.Periodic (η t) (2 * Real.pi)) (t : ℝ) :
    Function.Periodic (fun x ↦ deriv (fun s ↦ η s x) t) (2 * Real.pi) := fun x ↦
  congrArg (fun g ↦ deriv g t) (funext fun s ↦ hper s x)

/-- Joint $C^\infty$ smoothness of the time derivative of a jointly $C^\infty$ family. -/
theorem contDiff_uncurry_time_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : ℝ → ℝ → E} (hη : ContDiff ℝ ∞ (Function.uncurry η)) :
    ContDiff ℝ ∞ (Function.uncurry fun t x ↦ deriv (fun s ↦ η s x) t) := by
  have heq : (Function.uncurry fun t x ↦ deriv (fun s ↦ η s x) t) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry η) p (1, 0) := by
    ext ⟨t, x⟩
    have hp : HasDerivAt (fun r : ℝ ↦ (r, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact ((hη.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t hp).deriv
  rw [heq]; exact (hη.fderiv_right (by simp)).clm_apply contDiff_const

/-- Joint $C^\infty$ smoothness of the spatial derivative of a jointly $C^\infty$ family. -/
theorem contDiff_uncurry_space_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : ℝ → ℝ → E} (hη : ContDiff ℝ ∞ (Function.uncurry η)) :
    ContDiff ℝ ∞ (Function.uncurry fun t x ↦ deriv (η t) x) := by
  have heq : (Function.uncurry fun t x ↦ deriv (η t) x) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry η) p (0, 1) := by
    ext ⟨t, x⟩
    have hp : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    exact ((hη.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt x hp).deriv
  rw [heq]; exact (hη.fderiv_right (by simp)).clm_apply contDiff_const

/-- Joint $C^\infty$ smoothness of the second spatial derivative of a jointly $C^\infty$ family. -/
theorem contDiff_uncurry_space_deriv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : ℝ → ℝ → E} (hη : ContDiff ℝ ∞ (Function.uncurry η)) :
    ContDiff ℝ ∞ (Function.uncurry fun t x ↦ deriv (deriv (η t)) x) :=
  contDiff_uncurry_space_deriv (η := fun t y ↦ deriv (η t) y) (contDiff_uncurry_space_deriv hη)

/-- Continuity in $L^2(\mathbb{T}, \mathrm{volume})$ of a jointly continuous spatially
$2\pi$-periodic family. -/
theorem continuous_periodicToLp_of_uncurry {G : ℝ → ℝ → ℂ}
    (hG : Continuous (Function.uncurry G)) (hper : ∀ t, Function.Periodic (G t) (2 * Real.pi)) :
    Continuous (fun t : ℝ ↦ periodicToLp (G t)
      (hG.comp (continuous_const.prodMk continuous_id)) (hper t)) := by
  rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff]; intro ε hε
  have hcomp : IsCompact (Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have hε' : 0 < ε / (2 * Real.sqrt (2 * Real.pi)) := by positivity
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous hG.continuousOn) _ hε'
  refine ⟨min δ 1, lt_min hδ one_pos, fun {t} ht ↦ ?_⟩
  have ht_Icc : t ∈ Icc (t₀ - 1) (t₀ + 1) := by
    have hlt : |t - t₀| < 1 := by simpa only [Real.dist_eq] using ht.trans_le (min_le_right _ _)
    exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
  let hct : Continuous (G t) := hG.comp (continuous_const.prodMk continuous_id)
  let hct0 : Continuous (G t₀) := hG.comp (continuous_const.prodMk continuous_id)
  have hsub : periodicToLp (G t) hct (hper t) - periodicToLp (G t₀) hct0 (hper t₀) =
      periodicToLp (fun x ↦ G t x - G t₀ x) (hct.sub hct0) ((hper t).sub (hper t₀)) := by
    rw [periodicToLp_def, periodicToLp_def, ← map_sub, periodicToLp_def]; congr 1; ext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    simp [Function.Periodic.lift_coe]
  change dist (periodicToLp (G t) hct (hper t)) (periodicToLp (G t₀) hct0 (hper t₀)) < ε
  rw [dist_eq_norm, hsub]
  have hle : ‖periodicToLp (fun x ↦ G t x - G t₀ x) (hct.sub hct0) ((hper t).sub (hper t₀))‖ ≤
      Real.sqrt (2 * Real.pi) * (ε / (2 * Real.sqrt (2 * Real.pi))) :=
    norm_periodicToLp_le_of_bound (hct.sub hct0) ((hper t).sub (hper t₀)) hε'.le
      fun x hx ↦ (dist_eq_norm (G t x) (G t₀ x) ▸ huc (t, x) ⟨ht_Icc, hx⟩ (t₀, x)
        ⟨⟨by linarith, by linarith⟩, hx⟩ (by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact ht.trans_le (min_le_left _ _))).le
  have hcancel : Real.sqrt (2 * Real.pi) * (ε / (2 * Real.sqrt (2 * Real.pi))) = ε / 2 := by
    field_simp [(Real.sqrt_pos.mpr Real.two_pi_pos).ne']
  linarith

/-- The $L^2(\mathbb{T}, \mathrm{volume})$ Schrödinger PDE residual
$r(s) = \partial_t \eta(s) + i\,(-\partial_x^2 \eta(s) + (V + \sum_j u_j(s) W_j)\,\eta(s))$
of a jointly smooth $2\pi$-periodic ansatz
$\eta \colon \mathbb{R} \to \mathbb{R} \to \mathbb{C}$. -/
@[expose] def smoothAnsatzResidual
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) {m : ℕ} (W : Fin m → C(Torus1, ℝ))
    (u : ℝ → Fin m → ℝ) (η : ℝ → ℝ → ℂ) (hη : ContDiff ℝ ∞ (Function.uncurry η))
    (hper : ∀ t, Function.Periodic (η t) (2 * Real.pi)) (s : ℝ) :
    Lp ℂ 2 (volume : Measure Torus1) :=
  periodicToLp (fun x ↦ deriv (fun τ ↦ η τ x) s)
      ((contDiff_uncurry_time_deriv hη).continuous.comp (continuous_const.prodMk continuous_id))
      (periodic_deriv_time hper s) +
    Complex.I •
      (-periodicToLp (deriv (deriv (η s)))
          ((contDiff_uncurry_space_deriv2 hη).continuous.comp
            (continuous_const.prodMk continuous_id))
          (periodic_deriv_space (periodic_deriv_space (hper s))) +
        torusPotentialCLM V W (u s)
          (periodicToLp (η s)
            (hη.continuous.comp (continuous_const.prodMk continuous_id)) (hper s)))

private def fourierVolMode (k : ℤ) : Lp ℂ 2 (volume : Measure Torus1) :=
  haarToVolL2 (@fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 _ k)

private lemma eq_of_inner_fourierVolMode_eq {A B : Lp ℂ 2 (volume : Measure Torus1)}
    (h : ∀ k : ℤ, ⟪fourierVolMode k, A⟫_ℂ = ⟪fourierVolMode k, B⟫_ℂ) : A = B := by
  apply haarToVolL2.symm.injective; apply fourierBasis.repr.injective; ext k
  rw [fourierBasis.repr_apply_apply, fourierBasis.repr_apply_apply, coe_fourierBasis]
  have h1 := haarToVolL2.inner_map_map
    (@fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 _ k) (haarToVolL2.symm A)
  have h2 := haarToVolL2.inner_map_map
    (@fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 _ k) (haarToVolL2.symm B)
  simp only [LinearIsometryEquiv.apply_symm_apply] at h1 h2
  exact h1.symm.trans ((h k).trans h2)

private lemma inner_fourierVolMode_freeSchrodingerVolGroup_neg (k : ℤ) (s : ℝ)
    (ψ : Lp ℂ 2 (volume : Measure Torus1)) :
    ⟪fourierVolMode k, freeSchrodingerVolGroup (-s) ψ⟫_ℂ =
      Complex.exp (Complex.I * (s : ℂ) * (k : ℂ) ^ 2) * ⟪fourierVolMode k, ψ⟫_ℂ := by
  have hiso := inner_freeSchrodingerVolGroup_neg_left (fourierVolMode k) ψ (-s)
  rw [neg_neg] at hiso; rw [← hiso]
  unfold fourierVolMode; rw [freeSchrodingerVolGroup_apply]
  simp only [LinearIsometryEquiv.symm_apply_apply,
    freeSchrodingerGroup_fourierLp, LinearIsometryEquiv.map_smul, inner_smul_left]
  congr 1; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]

private lemma inner_fourierVolMode_periodicToLp (k : ℤ) {f : ℝ → ℂ}
    (hcont : Continuous f) (hper : Function.Periodic f (2 * Real.pi)) :
    ⟪fourierVolMode k, periodicToLp f hcont hper⟫_ℂ =
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
        ∫ x in (0 : ℝ)..2 * Real.pi, Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * f x := by
  rw [L2.inner_def]
  have hae : (fun z : Torus1 ↦ ⟪fourierVolMode k z, periodicToLp f hcont hper z⟫_ℂ) =ᵐ[volume]
      fun z : Torus1 ↦ (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
        (conj (fourier k z : ℂ) * hper.lift z) := by
    filter_upwards [coeFn_haarToVolL2 (@fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 _ k),
      ae_iff.mpr (by
        have h := @coeFn_fourierLp (2 * Real.pi) ⟨Real.two_pi_pos⟩ 2 _ k
        rw [AddCircle.volume_eq_smul_haarAddCircle]
        exact mem_ae_iff.mp (Measure.ae_smul_measure h _)),
      periodicToLp_coeFn f hcont hper] with z hz1 hz2 hz3
    rw [RCLike.inner_apply]; unfold fourierVolMode
    rw [hz1, hz2, hz3, map_mul, Complex.conj_ofReal]; ring
  rw [integral_congr_ae hae, integral_const_mul]; congr 1
  have hpre := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
    (fun z : Torus1 ↦ conj (fourier k z : ℂ) * hper.lift z)
  rw [zero_add] at hpre; rw [← hpre]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [Function.Periodic.lift_coe, ← fourier_neg, fourier_coe_apply]
  congr 1; congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private lemma inner_fourierVolMode_deriv2_periodicToLp (k : ℤ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hper : Function.Periodic f (2 * Real.pi)) :
    ⟪fourierVolMode k, periodicToLp (deriv (deriv f))
        ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).2.continuous)
        (periodic_deriv_space (periodic_deriv_space hper))⟫_ℂ =
      -((k : ℂ) ^ 2) * ⟪fourierVolMode k, periodicToLp f hf.continuous hper⟫_ℂ := by
  have hstep (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hg_per : Function.Periodic g (2 * Real.pi)) :
      (∫ x in (0 : ℝ)..2 * Real.pi, Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * deriv g x) =
        (Complex.I * (k : ℂ)) *
          ∫ x in (0 : ℝ)..2 * Real.pi, Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * g x := by
    have he_d (y : ℝ) : HasDerivAt (fun r : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (r : ℂ)))
        ((-Complex.I * (k : ℂ)) * Complex.exp (-Complex.I * (k : ℂ) * (y : ℂ))) y := by
      have hlin : HasDerivAt (fun r : ℝ ↦ (-Complex.I * (k : ℂ)) * (r : ℂ))
          (-Complex.I * (k : ℂ)) y := by
        simpa using (hasDerivAt_id y).ofReal_comp.const_mul (-Complex.I * (k : ℂ))
      exact (Complex.hasDerivAt_exp _).scomp y hlin
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ ↦ he_d y) (fun y _ ↦ (hg.differentiable (by simp) y).hasDerivAt)
      ((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 (2 * Real.pi))
      ((contDiff_infty_iff_deriv.mp hg).2.continuous.intervalIntegrable 0 (2 * Real.pi))
    have hper_e : Complex.exp (-Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ)) := by
      rw [show -Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        0 + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one,
        Complex.ofReal_zero, mul_zero]
    rw [hper_e, show g (2 * Real.pi) = g 0 by simpa using hg_per 0, sub_self, zero_sub] at hibp
    rw [hibp, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [inner_fourierVolMode_periodicToLp, inner_fourierVolMode_periodicToLp,
    hstep (deriv f) (contDiff_infty_iff_deriv.mp hf).2 (periodic_deriv_space hper), hstep f hf hper]
  let I0 := ∫ x in (0 : ℝ)..2 * Real.pi, Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * f x
  change (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
      ((Complex.I * (k : ℂ)) * ((Complex.I * (k : ℂ)) * I0)) =
    -((k : ℂ) ^ 2) * ((((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * I0)
  calc (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
        ((Complex.I * (k : ℂ)) * ((Complex.I * (k : ℂ)) * I0))
    _ = (Complex.I ^ 2 * (k : ℂ) ^ 2) * ((((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * I0) := by ring
    _ = -((k : ℂ) ^ 2) * ((((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * I0) := by
      rw [Complex.I_sq]; ring

private lemma freeSchrodingerVolGroup_smooth_ftc {η : ℝ → ℝ → ℂ}
    (hη : ContDiff ℝ ∞ (Function.uncurry η))
    (hper : ∀ t, Function.Periodic (η t) (2 * Real.pi)) (t : ℝ) :
    let ηL := fun s ↦ periodicToLp (η s)
      (hη.continuous.comp (continuous_const.prodMk continuous_id)) (hper s)
    let ηtL := fun s ↦ periodicToLp (fun x ↦ deriv (fun τ ↦ η τ x) s)
      ((contDiff_uncurry_time_deriv hη).continuous.comp (continuous_const.prodMk continuous_id))
      (periodic_deriv_time hper s)
    let ηxxL := fun s ↦ periodicToLp (deriv (deriv (η s)))
      ((contDiff_uncurry_space_deriv2 hη).continuous.comp (continuous_const.prodMk continuous_id))
      (periodic_deriv_space (periodic_deriv_space (hper s)))
    freeSchrodingerVolGroup (-t) (ηL t) = ηL 0 +
      ∫ s in (0 : ℝ)..t,
        (freeSchrodingerVolGroup (-s) (ηtL s) -
          Complex.I • freeSchrodingerVolGroup (-s) (ηxxL s)) := by
  intro ηL ηtL ηxxL
  set g_free : ℝ → Lp ℂ 2 (volume : Measure Torus1) := fun s ↦
    freeSchrodingerVolGroup (-s) (ηtL s) - Complex.I • freeSchrodingerVolGroup (-s) (ηxxL s)
  have hg_cont : Continuous g_free :=
    (continuous_freeSchrodingerVolGroup_uncurry.comp
      (continuous_neg.prodMk (continuous_periodicToLp_of_uncurry
        (contDiff_uncurry_time_deriv hη).continuous (periodic_deriv_time hper)))).sub
      ((continuous_freeSchrodingerVolGroup_uncurry.comp
        (continuous_neg.prodMk (continuous_periodicToLp_of_uncurry
          (contDiff_uncurry_space_deriv2 hη).continuous
          (fun s ↦ periodic_deriv_space (periodic_deriv_space (hper s)))))).const_smul Complex.I)
  apply eq_of_inner_fourierVolMode_eq; intro k
  have hi_comm : ⟪fourierVolMode k, ∫ s in (0 : ℝ)..t, g_free s⟫_ℂ =
      ∫ s in (0 : ℝ)..t, ⟪fourierVolMode k, g_free s⟫_ℂ :=
    ((innerSL ℂ (fourierVolMode k)).intervalIntegral_comp_comm
      (hg_cont.intervalIntegrable 0 t)).symm
  rw [inner_add_right, hi_comm]
  have hc_deriv (s : ℝ) : HasDerivAt (fun r ↦ ⟪fourierVolMode k, ηL r⟫_ℂ)
      ⟪fourierVolMode k, ηtL s⟫_ℂ s := by
    have hlhs : (fun r ↦ ⟪fourierVolMode k, ηL r⟫_ℂ) = fun r ↦
        (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
          ∫ x in (0 : ℝ)..2 * Real.pi, Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * η r x :=
      funext fun r ↦ inner_fourierVolMode_periodicToLp k _ (hper r)
    have hrhs : ⟪fourierVolMode k, ηtL s⟫_ℂ =
        (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
          ∫ x in (0 : ℝ)..2 * Real.pi,
            Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * deriv (fun τ ↦ η τ x) s :=
      inner_fourierVolMode_periodicToLp k _ (periodic_deriv_time hper s)
    rw [hlhs, hrhs]
    let F : ℝ → ℝ → ℂ := fun r x ↦ Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * η r x
    let F' : ℝ → ℝ → ℂ := fun r x ↦
      Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * deriv (fun τ ↦ η τ x) r
    have he_c : Continuous (fun x : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hF'_c : Continuous (Function.uncurry F') :=
      (he_c.comp continuous_snd).mul (contDiff_uncurry_time_deriv hη).continuous
    obtain ⟨M, hM⟩ := ((isCompact_closedBall s 1).prod isCompact_uIcc).exists_bound_of_continuousOn
      hF'_c.continuousOn
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds s one_pos)
      (Eventually.of_forall fun r ↦
        (he_c.mul
          (hη.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      ((he_c.mul (hη.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable
        0 (2 * Real.pi))
      ((he_c.mul ((contDiff_uncurry_time_deriv hη).continuous.comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall fun x hx r hr ↦
        hM (r, x) ⟨Metric.ball_subset_closedBall hr, uIoc_subset_uIcc hx⟩)
      (intervalIntegrable_const (μ := volume))
      (Eventually.of_forall fun x _ r _ ↦ by
        have hp : HasDerivAt (fun u : ℝ ↦ (u, x)) (1, 0) r :=
          (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
        exact (((hη.differentiable (by simp) (r, x)).hasFDerivAt.comp_hasDerivAt r
          hp).differentiableAt.hasDerivAt).const_mul _)).2.const_mul _
  have hprod (s : ℝ) : HasDerivAt
      (fun r ↦ ⟪fourierVolMode k, freeSchrodingerVolGroup (-r) (ηL r)⟫_ℂ)
      ⟪fourierVolMode k, g_free s⟫_ℂ s := by
    simp_rw [inner_fourierVolMode_freeSchrodingerVolGroup_neg]
    have he_d : HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * (k : ℂ) ^ 2))
        ((Complex.I * (k : ℂ) ^ 2) * Complex.exp (Complex.I * (s : ℂ) * (k : ℂ) ^ 2)) s := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_exp _).scomp s
        (by simpa using ((hasDerivAt_id s).ofReal_comp.const_mul Complex.I).mul_const ((k : ℂ) ^ 2))
    refine (he_d.mul (hc_deriv s)).congr_deriv ?_
    have hΔ := inner_fourierVolMode_deriv2_periodicToLp k
      (hη.comp (contDiff_const.prodMk contDiff_id)) (hper s)
    change (Complex.I * (k : ℂ) ^ 2) * Complex.exp (Complex.I * (s : ℂ) * (k : ℂ) ^ 2) *
          ⟪fourierVolMode k, ηL s⟫_ℂ +
        Complex.exp (Complex.I * (s : ℂ) * (k : ℂ) ^ 2) * ⟪fourierVolMode k, ηtL s⟫_ℂ =
      ⟪fourierVolMode k, freeSchrodingerVolGroup (-s) (ηtL s) -
        Complex.I • freeSchrodingerVolGroup (-s) (ηxxL s)⟫_ℂ
    rw [inner_sub_right, inner_smul_right, inner_fourierVolMode_freeSchrodingerVolGroup_neg,
      inner_fourierVolMode_freeSchrodingerVolGroup_neg]
    have hxx_eq : ⟪fourierVolMode k, ηxxL s⟫_ℂ = -((k : ℂ) ^ 2) * ⟪fourierVolMode k, ηL s⟫_ℂ := hΔ
    rw [hxx_eq]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprod s)
    (((innerSL ℂ (fourierVolMode k)).continuous.comp hg_cont).intervalIntegrable 0 t)
  simp only [neg_zero, freeSchrodingerVolGroup_zero] at hftc
  have hrefl0 : (LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure Torus1))) (ηL 0) = ηL 0 :=
    rfl
  rw [hrefl0] at hftc
  change ⟪fourierVolMode k, freeSchrodingerVolGroup (-t) (ηL t)⟫_ℂ =
    ⟪fourierVolMode k, ηL 0⟫_ℂ + ∫ x in 0..t, ⟪fourierVolMode k, g_free x⟫_ℂ
  linear_combination hftc.symm

/-- **Smooth-ansatz Duhamel bound**: for any jointly smooth $2\pi$-periodic ansatz
$\eta \colon \mathbb{R} \to \mathbb{R} \to \mathbb{C}$ and integrable control $u$ on $[0, T]$
($0 \le T$), the exact torus Schrödinger evolution starting from $\eta(0)_{L^2}$ deviates from
$\eta(t)_{L^2}$ by at most $\int_0^t \|r(s)\|_{L^2}\,\mathrm{d}s$. -/
theorem norm_torusSchrodingerPropagator_sub_le_integral_smooth_residual
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) {m : ℕ} (W : Fin m → C(Torus1, ℝ))
    {T : ℝ} (hT : 0 ≤ T) (u : ℝ → Fin m → ℝ) (hu : IntegrableOn u (Icc 0 T))
    {η : ℝ → ℝ → ℂ} (hη : ContDiff ℝ ∞ (Function.uncurry η))
    (hper : ∀ t, Function.Periodic (η t) (2 * Real.pi)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let ηL := fun s ↦ periodicToLp (η s)
      (hη.continuous.comp (continuous_const.prodMk continuous_id)) (hper s)
    ‖torusSchrodingerPropagator V W T u hu (ηL 0) t - ηL t‖ ≤
      ∫ s in (0 : ℝ)..t, ‖smoothAnsatzResidual V W u η hη hper s‖ := by
  intro ηL
  have hηL_cont : Continuous ηL := continuous_periodicToLp_of_uncurry hη.continuous hper
  have hr_int : IntegrableOn (smoothAnsatzResidual V W u η hη hper) (Icc 0 T) := by
    have ht_c := continuous_periodicToLp_of_uncurry (contDiff_uncurry_time_deriv hη).continuous
      (periodic_deriv_time hper)
    have hxx_c := continuous_periodicToLp_of_uncurry (contDiff_uncurry_space_deriv2 hη).continuous
      (fun s ↦ periodic_deriv_space (periodic_deriv_space (hper s)))
    have hV_c : Continuous (fun s ↦ mulLpTopCLM V (ηL s)) :=
      (mulLpTopCLM V).continuous.comp hηL_cont
    have hW_int : IntegrableOn
        (fun s ↦ Complex.I • ∑ j : Fin m, (u s j : ℂ) • mulContCLM (W j) (ηL s)) (Icc 0 T) := by
      classical
      exact (ContinuousLinearMap.lsmul ℂ ℂ Complex.I).integrable_comp
        (integrable_finsetSum Finset.univ fun j _ ↦
          IntegrableOn.smul_continuousOn
            (Complex.ofRealCLM.integrable_comp
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).integrable_comp
                hu))
            (((mulContCLM (W j)).continuous.comp hηL_cont).continuousOn) isCompact_Icc)
    have heq : smoothAnsatzResidual V W u η hη hper = fun s ↦
        periodicToLp (fun x ↦ deriv (fun τ ↦ η τ x) s)
          ((contDiff_uncurry_time_deriv hη).continuous.comp (continuous_const.prodMk continuous_id))
          (periodic_deriv_time hper s) +
        Complex.I • (-periodicToLp (deriv (deriv (η s)))
          ((contDiff_uncurry_space_deriv2 hη).continuous.comp
            (continuous_const.prodMk continuous_id))
          (periodic_deriv_space (periodic_deriv_space (hper s))) + mulLpTopCLM V (ηL s)) +
        Complex.I • ∑ j : Fin m, (u s j : ℂ) • mulContCLM (W j) (ηL s) := by
      ext s : 1; dsimp only [smoothAnsatzResidual, ηL]
      rw [torusPotentialCLM_apply]; simp only [smul_add]; abel
    rw [heq]
    exact ((ht_c.continuousOn.integrableOn_Icc).add
      (((hxx_c.neg.add hV_c).const_smul Complex.I).continuousOn.integrableOn_Icc)).add hW_int
  refine norm_torusSchrodingerPropagator_sub_le_integral_residual V W hT u hu (ηL 0)
    hηL_cont.continuousOn hr_int (fun τ _ ↦ ?_) ht
  rw [freeSchrodingerVolGroup_smooth_ftc hη hper τ]; congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hcancel_S : freeSchrodingerVolGroup s (freeSchrodingerVolGroup (-s) (ηL s)) = ηL s := by
    simpa [freeSchrodingerVolGroup_zero] using
      (congrArg (fun U ↦ U (ηL s)) (freeSchrodingerVolGroup_add (-s) s)).symm
  rw [interactionVectorField_apply, hcancel_S]; dsimp only [smoothAnsatzResidual, ηL]
  rw [map_add, LinearIsometryEquiv.map_smul, map_add, map_neg, smul_add, smul_neg, neg_smul]; abel

/-- Constant-control specialization of
`norm_torusSchrodingerPropagator_sub_le_integral_smooth_residual` at terminal time $T \ge 0$. -/
theorem norm_torusSchrodingerPropagator_const_sub_le_integral_smooth_residual
    (V : Lp ℝ (∞ : ℝ≥0∞) (volume : Measure Torus1)) {m : ℕ} (W : Fin m → C(Torus1, ℝ))
    {T : ℝ} (hT : 0 ≤ T) (c_u : Fin m → ℝ) (hu : IntegrableOn (fun _ : ℝ ↦ c_u) (Icc 0 T))
    {η : ℝ → ℝ → ℂ} (hη : ContDiff ℝ ∞ (Function.uncurry η))
    (hper : ∀ t, Function.Periodic (η t) (2 * Real.pi)) :
    let ηL := fun s ↦ periodicToLp (η s)
      (hη.continuous.comp (continuous_const.prodMk continuous_id)) (hper s)
    ‖torusSchrodingerPropagator V W T (fun _ ↦ c_u) hu (ηL 0) T - ηL T‖ ≤
      ∫ s in (0 : ℝ)..T, ‖smoothAnsatzResidual V W (fun _ ↦ c_u) η hη hper s‖ :=
  norm_torusSchrodingerPropagator_sub_le_integral_smooth_residual V W hT (fun _ ↦ c_u) hu hη hper
    ⟨hT, le_rfl⟩


end Papers.arxiv_2503_14450

end

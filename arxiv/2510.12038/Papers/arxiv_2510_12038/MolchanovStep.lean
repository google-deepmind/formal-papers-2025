module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Fouque, Tomoyuki Ichiba, Ka Lok
   Lam, "Feynman Formula for Discrete-time Quantum Walks", arXiv:2510.12038 (v2),
   https://arxiv.org/abs/2510.12038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Papers.arxiv_2510_12038.MolchanovOps

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.Monotone
import TauCeti.Probability.Distributions.Poisson.SmallRate
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Process.Poisson.Shift

/-!
# Continuous-Time Nearest-Neighbor Walk and Quantitative Molchanov Step Expansion

This file formalizes the continuous-time symmetric nearest-neighbor random walk
`X_t = x + ∑_{k < N_t} ξ_k` on `ℤ`, the continuous-time Molchanov expectation `molchanovSol`, its
Riemann-approximation measurability and integrability bounds, and the quantitative `O(h²)` one-step
expansion at `t + h` uniform across `x : ℤ`.

## Main declarations

* `Papers.«arxiv-2510.12038».ctWalk`: continuous-time symmetric nearest-neighbor walk
  `X_t = x + ∑_{k < N_t} ξ_k` driven by a counting process `N` and jump signs `ξ`.
* `Papers.«arxiv-2510.12038».molchanovSol`, `Papers.«arxiv-2510.12038».molchanovSol_zero`:
  continuous-time Molchanov expectation `exp(λ t) * E[i^(N_t) * exp(i ∫_0^t V(X_s) ds) * ψ₀(X_t)]`
  and its initial value `ψ₀ x` at `t = 0`.
* `Papers.«arxiv-2510.12038».aemeasurable_ctMolchanov_integrand`,
  `Papers.«arxiv-2510.12038».norm_ctMolchanov_integrand_le`: Riemann-sum measurability and uniform
  `‖ψ₀‖` integrand bound.
* `Papers.«arxiv-2510.12038».molchanovSol_step_expansion`: quantitative `O(h²)` one-step expansion
  for `molchanovSol` at `t + h`, conditioning on `N_h = 0`, `N_h = 1`, and `N_h ≥ 2`.

## Source correspondence

Formalizes the probabilistic carrier and one-step conditioning expansion in the proof of the
continuous-time Molchanov proposition in Section 5.4 (`\subsection{Yet another walk}`) of
`arXiv:2510.12038v2`:
* `Section5.tex`, Proposition (`\label{Molchanov}`, `\label{eq:Molchanov}`, lines 291–318):
  `ctWalk`, `molchanovSol`, `molchanovSol_zero`, `molchanovSol_step_expansion`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_12038

/-! ### Continuous-time walk and Molchanov expectation -/

/-- Continuous-time symmetric nearest-neighbor random walk `X_t = x + ∑_{k < N_t} ξ_k` on `ℤ`. -/
def ctWalk {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℤˣ) (x : ℤ) (t : ℝ≥0) (ω : Ω) : ℤ :=
  x + ∑ k ∈ Finset.range (N t ω), (ξ k ω : ℤ)

/-- Unfolded definition of `ctWalk`. -/
theorem ctWalk_def {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℤˣ) (x : ℤ) (t : ℝ≥0) (ω : Ω) :
    ctWalk N ξ x t ω = x + ∑ k ∈ Finset.range (N t ω), (ξ k ω : ℤ) := by rfl

/-- Continuous-time Molchanov probabilistic representation
`exp(λ t) * E[i^(N_t) * exp(i ∫_0^t V(X_s) ds) * ψ₀(X_t)]`. -/
noncomputable def molchanovSol {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℤˣ) (V : ℤ → ℝ) (lam : ℝ≥0)
    (ψ₀ : LatticeL2) (t : ℝ≥0) (x : ℤ) : ℂ :=
  Complex.exp ((lam : ℝ) * (t : ℝ)) * ∫ ω, Complex.I ^ (N t ω) *
    Complex.exp (Complex.I * ∫ s in (0 : ℝ)..(t : ℝ), (V (ctWalk N ξ x s.toNNReal ω) : ℂ)) *
    ψ₀ (ctWalk N ξ x t ω) ∂P

/-- Unfolded definition of `molchanovSol`. -/
theorem molchanovSol_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℤˣ) (V : ℤ → ℝ) (lam : ℝ≥0)
    (ψ₀ : LatticeL2) (t : ℝ≥0) (x : ℤ) :
    molchanovSol P N ξ V lam ψ₀ t x = Complex.exp ((lam : ℝ) * (t : ℝ)) *
      ∫ ω, Complex.I ^ (N t ω) *
        Complex.exp (Complex.I * ∫ s in (0 : ℝ)..(t : ℝ), (V (ctWalk N ξ x s.toNNReal ω) : ℂ)) *
        ψ₀ (ctWalk N ξ x t ω) ∂P := by rfl

/-- Initial value of `molchanovSol` at `t = 0` when `N 0 = 0` almost surely. -/
theorem molchanovSol_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℤˣ}
    (hN_zero : ∀ᵐ ω ∂P, N 0 ω = 0) (V : ℤ → ℝ) (lam : ℝ≥0) (ψ₀ : LatticeL2) (x : ℤ) :
    molchanovSol P N ξ V lam ψ₀ 0 x = ψ₀ x := by
  rw [molchanovSol_def]
  have hcongr : (fun ω ↦ Complex.I ^ (N 0 ω) *
      Complex.exp (Complex.I * ∫ s in (0 : ℝ)..((0 : ℝ≥0) : ℝ),
        (V (ctWalk N ξ x s.toNNReal ω) : ℂ)) * ψ₀ (ctWalk N ξ x 0 ω)) =ᵐ[P] fun _ ↦ ψ₀ x := by
    filter_upwards [hN_zero] with ω hω; simp [ctWalk, hω]
  rw [integral_congr_ae hcongr]; simp

/-! ### Pathwise Riemann approximation and measurability -/

private lemma intervalIntegrable_ctWalk_potential {V : ℤ → ℝ}
    (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C) (x : ℤ) {n : ℝ≥0 → ℕ} (hn : Monotone n)
    (z : ℕ → ℤˣ) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ (V (x + ∑ k ∈ Finset.range (n s.toNNReal), (z k : ℤ)) : ℂ))
      volume a b := by
  obtain ⟨C, hC⟩ := hV
  have hmeas : Measurable (fun s : ℝ ↦
      (V (x + ∑ k ∈ Finset.range (n s.toNNReal), (z k : ℤ)) : ℂ)) :=
    (Measurable.of_discrete (f := fun m : ℕ ↦
      (V (x + ∑ k ∈ Finset.range m, (z k : ℤ)) : ℂ))).comp
        (Monotone.measurable fun _ _ huv ↦ hn (Real.toNNReal_mono huv))
  have hbnd : ∀ s : ℝ,
      ‖(V (x + ∑ k ∈ Finset.range (n s.toNNReal), (z k : ℤ)) : ℂ)‖ ≤ max C 0 := fun _ ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (hC _).trans (le_max_left _ _)
  exact ⟨(integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := max C 0)).mono'
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hbnd),
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := max C 0)).mono'
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hbnd)⟩

private lemma norm_riemann_sub_integral_ctWalk_le {V : ℤ → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ y : ℤ, |V y| ≤ C) (x : ℤ) {n : ℝ≥0 → ℕ} (hn : Monotone n) (z : ℕ → ℤˣ)
    {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ‖∑ j ∈ Finset.range m,
        (δ : ℂ) * (V (x + ∑ k ∈ Finset.range (n (Real.toNNReal ((j : ℝ) * δ))), (z k : ℤ)) : ℂ) -
      ∫ s in (0 : ℝ)..((m : ℝ) * δ),
        (V (x + ∑ k ∈ Finset.range (n s.toNNReal), (z k : ℤ)) : ℂ)‖ ≤
      2 * C * δ * ((n (Real.toNNReal ((m : ℝ) * δ)) - n 0 : ℕ) : ℝ) := by
  have hV : ∃ C' : ℝ, ∀ y : ℤ, |V y| ≤ C' := ⟨C, hC⟩
  induction m with
  | zero => simp
  | succ m ih =>
    let g : ℕ → ℂ := fun r ↦ (V (x + ∑ k ∈ Finset.range r, (z k : ℤ)) : ℂ)
    have hint1 := intervalIntegrable_ctWalk_potential hV x hn z 0 ((m : ℝ) * δ)
    have hint2 :=
      intervalIntegrable_ctWalk_potential hV x hn z ((m : ℝ) * δ) (((m + 1 : ℕ) : ℝ) * δ)
    rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    let a : ℝ≥0 := Real.toNNReal ((m : ℝ) * δ)
    let b : ℝ≥0 := Real.toNNReal (((m + 1 : ℕ) : ℝ) * δ)
    have h0a : n 0 ≤ n a := hn (zero_le : (0 : ℝ≥0) ≤ a)
    have hab : n a ≤ n b := hn (Real.toNNReal_mono (by push_cast; linarith))
    have hlen : ((m + 1 : ℕ) : ℝ) * δ - (m : ℝ) * δ = δ := by push_cast; ring
    have hconst : (δ : ℂ) * g (n a) = ∫ _ in ((m : ℝ) * δ)..(((m + 1 : ℕ) : ℝ) * δ), g (n a) := by
      rw [intervalIntegral.integral_const, Complex.real_smul, hlen]
    have hstep : ‖(δ : ℂ) * g (n a) -
        ∫ s in ((m : ℝ) * δ)..(((m + 1 : ℕ) : ℝ) * δ), g (n s.toNNReal)‖ ≤
        2 * C * δ * ((n b - n a : ℕ) : ℝ) := by
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hint2]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := 2 * C * ((n b - n a : ℕ) : ℝ)) fun s hs ↦ ?_).trans ?_
      · rw [Set.uIoc_of_le (by push_cast; linarith)] at hs
        rcases Nat.eq_zero_or_pos (n b - n a) with hd0 | hd_pos
        · have heq_s : n s.toNNReal = n a := le_antisymm
            ((show n b = n a by omega) ▸ hn (Real.toNNReal_mono hs.2))
            (hn (Real.toNNReal_mono hs.1.le))
          simp [g, heq_s, hd0]
        · have hd1 : (1 : ℝ) ≤ ((n b - n a : ℕ) : ℝ) := by exact_mod_cast hd_pos
          have hgs (r : ℕ) : ‖g r‖ ≤ C := by
            dsimp only [g]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hC _
          calc ‖g (n a) - g (n s.toNNReal)‖ ≤ 2 * C :=
                (norm_sub_le _ _).trans (by linarith [hgs (n a), hgs (n s.toNNReal)])
            _ ≤ 2 * C * ((n b - n a : ℕ) : ℝ) := le_mul_of_one_le_right (by positivity) hd1
      · rw [hlen, abs_of_pos hδ]; ring_nf; rfl
    have hnat : ((n a - n 0 : ℕ) : ℝ) + ((n b - n a : ℕ) : ℝ) = ((n b - n 0 : ℕ) : ℝ) := by
      rw [add_comm]; exact_mod_cast Nat.sub_add_sub_cancel hab h0a
    exact (le_of_eq (congr_arg norm (by ring))).trans
      ((norm_add_le _ _).trans ((add_le_add ih hstep).trans_eq (by rw [← mul_add, hnat])))

private lemma tendsto_riemann_sum_ctWalk {V : ℤ → ℝ} (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C)
    (x : ℤ) (t : ℝ≥0) {n : ℝ≥0 → ℕ} (hn : Monotone n) (z : ℕ → ℤˣ) :
    Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range (m + 1), (((t : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) *
      (V (x + ∑ k ∈ Finset.range (n (Real.toNNReal ((j : ℝ) * ((t : ℝ) / ((m : ℝ) + 1))))),
        (z k : ℤ)) : ℂ)) atTop
      (𝓝 (∫ s in (0 : ℝ)..(t : ℝ),
        (V (x + ∑ k ∈ Finset.range (n s.toNNReal), (z k : ℤ)) : ℂ))) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · simp
  · obtain ⟨C₀, hC₀⟩ := hV
    let B : ℝ := max C₀ 0
    have hB : ∀ y, |V y| ≤ B := fun y ↦ (hC₀ y).trans (le_max_left _ _)
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ((2 * B * (t : ℝ) * (n t : ℝ)) / ε)
    refine ⟨M, fun m hm ↦ ?_⟩
    let δ : ℝ := (t : ℝ) / ((m : ℝ) + 1)
    have hδ : 0 < δ := div_pos (NNReal.coe_pos.mpr ht) (by positivity)
    have hmul : ((m + 1 : ℕ) : ℝ) * δ = (t : ℝ) := by
      dsimp only [δ]; push_cast; exact mul_div_cancel₀ _ (by positivity)
    have hbound := norm_riemann_sub_integral_ctWalk_le (le_max_right C₀ 0) hB x hn z hδ (m + 1)
    rw [hmul, Real.toNNReal_coe] at hbound
    have hle_nt : ((n t - n 0 : ℕ) : ℝ) ≤ (n t : ℝ) := by exact_mod_cast Nat.sub_le (n t) (n 0)
    rw [dist_eq_norm]
    calc ‖_ - _‖ ≤ 2 * B * δ * (n t : ℝ) := hbound.trans (by gcongr)
      _ = (2 * B * (t : ℝ) * (n t : ℝ)) / ((m : ℝ) + 1) := by dsimp only [δ]; ring
      _ < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hMm : (M : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hm
        have hnn : 0 ≤ 2 * B * (t : ℝ) * (n t : ℝ) := by have := le_max_right C₀ 0; positivity
        nlinarith [(div_lt_iff₀ hε).mp hM]

/-- Almost-everywhere measurability of the continuous-time Molchanov integrand via Riemann sums
along monotone sample paths of `N`. -/
theorem aemeasurable_ctMolchanov_integrand {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℤˣ} {V : ℤ → ℝ}
    (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C) (hN_meas : ∀ s, Measurable (N s))
    (hN_mono : ∀ᵐ ω ∂P, Monotone (fun s ↦ N s ω)) (hξ_meas : ∀ j, Measurable (ξ j))
    (ψ₀ : LatticeL2) (t : ℝ≥0) (x : ℤ) :
    AEMeasurable (fun ω ↦ Complex.I ^ (N t ω) *
      Complex.exp (Complex.I * ∫ s in (0 : ℝ)..(t : ℝ), (V (ctWalk N ξ x s.toNNReal ω) : ℂ)) *
      ψ₀ (ctWalk N ξ x t ω)) P := by
  let _ : DiscreteMeasurableSpace ℤˣ := discreteMeasurableSpace_intUnits
  have hwalk_meas (s : ℝ≥0) : Measurable (fun ω ↦ ctWalk N ξ x s ω) := by
    have heval : Measurable (fun q : ℕ × (ℕ → ℤˣ) ↦ x + ∑ k ∈ Finset.range q.1, (q.2 k : ℤ)) :=
      measurable_from_prod_countable_right fun r ↦ measurable_const.add
        (Finset.measurable_sum (Finset.range r) fun k _ ↦
          (Measurable.of_discrete (f := (Units.val : ℤˣ → ℤ))).comp (measurable_pi_apply k))
    exact heval.comp ((hN_meas s).prodMk (measurable_pi_iff.mpr hξ_meas))
  have hint_aemeas : AEMeasurable (fun ω ↦
      ∫ s in (0 : ℝ)..(t : ℝ), (V (ctWalk N ξ x s.toNNReal ω) : ℂ)) P := by
    refine aemeasurable_of_tendsto_metrizable_ae' (f := fun m ω ↦
      ∑ j ∈ Finset.range (m + 1), (((t : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) *
        (V (ctWalk N ξ x (Real.toNNReal ((j : ℝ) * ((t : ℝ) / ((m : ℝ) + 1)))) ω) : ℂ))
      (fun m ↦ (Finset.measurable_sum (Finset.range (m + 1)) fun j _ ↦
        ((Measurable.of_discrete (f := fun y : ℤ ↦ (V y : ℂ))).comp
          (hwalk_meas _)).const_mul (((t : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ)).aemeasurable) ?_
    filter_upwards [hN_mono] with ω hω
    exact tendsto_riemann_sum_ctWalk hV x t hω (fun k ↦ ξ k ω)
  exact (((Measurable.of_discrete (f := fun k : ℕ ↦ Complex.I ^ k)).comp (hN_meas t)).aemeasurable
    |>.mul (Complex.measurable_exp.comp_aemeasurable (hint_aemeas.const_mul Complex.I))).mul
    (((Measurable.of_discrete (f := fun y : ℤ ↦ ψ₀ y)).comp (hwalk_meas t)).aemeasurable)

/-- Norm identity `‖i^k * exp(i ∫_a^b g) * w‖ = ‖w‖` for real-valued `g`. -/
theorem norm_I_pow_mul_exp_I_int_mul_eq (k : ℕ) (g : ℝ → ℝ) (a b : ℝ) (w : ℂ) :
    ‖Complex.I ^ k * Complex.exp (Complex.I * ∫ s in a..b, (g s : ℂ)) * w‖ = ‖w‖ := by
  have h1 : ‖Complex.I ^ k * Complex.exp (Complex.I * ∫ s in a..b, (g s : ℂ))‖ = 1 := by
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, intervalIntegral.integral_ofReal,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, h1, one_mul]

/-- Uniform pointwise bound `≤ ‖ψ₀‖` on the continuous-time Molchanov integrand. -/
theorem norm_ctMolchanov_integrand_le {Ω : Type*}
    (N : ℝ≥0 → Ω → ℕ) (ξ : ℕ → Ω → ℤˣ) (V : ℤ → ℝ) (ψ₀ : LatticeL2)
    (t : ℝ≥0) (x : ℤ) (ω : Ω) :
    ‖Complex.I ^ (N t ω) *
      Complex.exp (Complex.I *
        ∫ s in (0 : ℝ)..(t : ℝ), (V (ctWalk N ξ x s.toNNReal ω) : ℂ)) *
      ψ₀ (ctWalk N ξ x t ω)‖ ≤ ‖ψ₀‖ := by
  rw [norm_I_pow_mul_exp_I_int_mul_eq]; exact norm_lp_apply_le ψ₀ _

/-! ### Elementary complex-exponential bounds and independence helper -/

private lemma norm_exp_I_mul_sub_one_le (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ)) - 1‖ ≤ |r| := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) r,
      HasDerivWithinAt (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (x : ℂ))) (Set.uIcc 0 r) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I x := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := x)).const_mul Complex.I
    have h2 := (Complex.hasDerivAt_exp _).comp x h1
    rw [mul_comm] at h2; exact h2.hasDerivWithinAt
  have hbound : ∀ x ∈ Set.uIcc (0 : ℝ) r,
      ‖Complex.I * Complex.exp (Complex.I * (x : ℂ))‖ ≤ 1 := fun x _ ↦ by
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_uIcc 0 r) Set.left_mem_uIcc Set.right_mem_uIcc

private lemma norm_exp_I_mul_sub_one_sub_I_le (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ)) - 1 - Complex.I * (r : ℂ)‖ ≤ r ^ 2 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) r,
      HasDerivWithinAt (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ))
        (Complex.I * (Complex.exp (Complex.I * (x : ℂ)) - 1)) (Set.uIcc 0 r) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I x := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := x)).const_mul Complex.I
    exact ((((Complex.hasDerivAt_exp _).comp x h1).sub_const 1).sub h1
      |>.congr_deriv (by ring)).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.uIcc (0 : ℝ) r,
      ‖Complex.I * (Complex.exp (Complex.I * (x : ℂ)) - 1)‖ ≤ |r| := fun x hx ↦ by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (norm_exp_I_mul_sub_one_le x).trans ?_
    rcases Set.mem_uIcc.mp hx with ⟨h0, hr⟩ | ⟨hr, h0⟩
    · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hr)]; exact hr
    · rw [abs_of_nonpos h0, abs_of_nonpos (hr.trans h0)]; linarith
  simpa [Real.norm_eq_abs, ← sq] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    hbound (convex_uIcc 0 r) Set.left_mem_uIcc Set.right_mem_uIcc

private lemma indepFun_prod_of_indep_pair {Ω A B C D : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → A} {X₂ : Ω → B} {Y₁ : Ω → C} {Y₂ : Ω → D}
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hX : IndepFun X₁ X₂ P) (hY : IndepFun Y₁ Y₂ P)
    (hXY : IndepFun (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y₁ ω, Y₂ ω)) P) :
    IndepFun (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX₁.prodMk hY₁).aemeasurable
    (hX₂.prodMk hY₂).aemeasurable]
  have hXY_m := hXY.map_prod_eq_prod_map_map (hX₁.prodMk hX₂).aemeasurable
    (hY₁.prodMk hY₂).aemeasurable
  have hX_m := hX.map_prod_eq_prod_map_map hX₁.aemeasurable hX₂.aemeasurable
  have hY_m := hY.map_prod_eq_prod_map_map hY₁.aemeasurable hY₂.aemeasurable
  have hX₁Y₁ : P.map (fun ω ↦ (X₁ ω, Y₁ ω)) = (P.map X₁).prod (P.map Y₁) :=
    (hXY.comp measurable_fst measurable_fst).map_prod_eq_prod_map_map
      hX₁.aemeasurable hY₁.aemeasurable
  have hX₂Y₂ : P.map (fun ω ↦ (X₂ ω, Y₂ ω)) = (P.map X₂).prod (P.map Y₂) :=
    (hXY.comp measurable_snd measurable_snd).map_prod_eq_prod_map_map
      hX₂.aemeasurable hY₂.aemeasurable
  let σ : (A × B) × (C × D) → (A × C) × (B × D) := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hσ_m : Measurable σ :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hσ_mp : MeasurePreserving σ
      (((P.map X₁).prod (P.map X₂)).prod ((P.map Y₁).prod (P.map Y₂)))
      (((P.map X₁).prod (P.map Y₁)).prod ((P.map X₂).prod (P.map Y₂))) := by
    refine ⟨hσ_m, ?_⟩
    symm
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply hσ_m (hs.prod ht), Measure.prod_apply (hσ_m (hs.prod ht))]
    have h_inner (ab : A × B) :
        ((P.map Y₁).prod (P.map Y₂)) (Prod.mk ab ⁻¹' (σ ⁻¹' (s ×ˢ t))) =
          (P.map Y₁) (Prod.mk ab.1 ⁻¹' s) * (P.map Y₂) (Prod.mk ab.2 ⁻¹' t) := by
      have hset : Prod.mk ab ⁻¹' (σ ⁻¹' (s ×ˢ t)) =
          (Prod.mk ab.1 ⁻¹' s) ×ˢ (Prod.mk ab.2 ⁻¹' t) := rfl
      rw [hset, Measure.prod_prod]
    simp_rw [h_inner]
    have hm1 : Measurable (fun a : A ↦ P.map Y₁ (Prod.mk a ⁻¹' s)) :=
      measurable_measure_prodMk_left hs
    have hm2 : Measurable (fun b : B ↦ P.map Y₂ (Prod.mk b ⁻¹' t)) :=
      measurable_measure_prodMk_left ht
    rw [lintegral_prod
      (fun x : A × B ↦ P.map Y₁ (Prod.mk x.1 ⁻¹' s) * P.map Y₂ (Prod.mk x.2 ⁻¹' t))
      ((hm1.comp measurable_fst).mul (hm2.comp measurable_snd)).aemeasurable]
    have hlin (a : A) :
        (∫⁻ b, P.map Y₁ (Prod.mk a ⁻¹' s) * P.map Y₂ (Prod.mk b ⁻¹' t) ∂P.map X₂) =
          P.map Y₁ (Prod.mk a ⁻¹' s) * ∫⁻ b, P.map Y₂ (Prod.mk b ⁻¹' t) ∂P.map X₂ :=
      lintegral_const_mul _ hm2
    simp_rw [hlin]
    rw [lintegral_mul_const _ hm1, ← Measure.prod_apply hs, ← Measure.prod_apply ht]
  have hcomp : P.map (fun ω ↦ ((X₁ ω, Y₁ ω), (X₂ ω, Y₂ ω))) =
      (P.map (fun ω ↦ ((X₁ ω, X₂ ω), (Y₁ ω, Y₂ ω)))).map σ := by
    rw [Measure.map_map hσ_m ((hX₁.prodMk hX₂).prodMk (hY₁.prodMk hY₂))]; rfl
  rw [hcomp, hXY_m, hX_m, hY_m, hσ_mp.map_eq, hX₁Y₁, hX₂Y₂]

/-! ### Quantitative one-step expansion -/

/-- Quantitative `O(h²)` one-step expansion of `molchanovSol` at `t + h`, with a uniform constant
proportional to `Real.exp (λ t) * ‖ψ₀‖`. -/
theorem molchanovSol_step_expansion {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℕ} {ξ : ℕ → Ω → ℤˣ} {V : ℤ → ℝ} {lam : ℝ≥0}
    (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C)
    (hN_meas : ∀ s, Measurable (N s))
    (hN_zero : ∀ᵐ ω ∂P, N 0 ω = 0)
    (hN_mono : ∀ᵐ ω ∂P, Monotone (fun s ↦ N s ω))
    (hN_indep : HasIndepIncrements N P)
    (hN_law : ∀ s t, s ≤ t →
      HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (lam * (t - s))) P)
    (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ j, HasLaw (ξ j) symmSignMeasure P)
    (hNξ : IndepFun (fun ω s ↦ N s ω) (fun ω j ↦ ξ j ω) P)
    (ψ₀ : LatticeL2) (t h : ℝ≥0) (x : ℤ)
    {B : ℝ} (hB : ∀ y, |V y| ≤ B) (hB0 : 0 ≤ B) :
    let F := molchanovSol P N ξ V lam ψ₀
    ‖F (t + h) x - F t x -
        Complex.I * (h : ℂ) * ((lam : ℂ) * ((1 / 2 : ℂ) * (F t (x - 1) + F t (x + 1))) +
          (V x : ℂ) * F t x)‖ ≤
      (Real.exp ((lam : ℝ) * (t : ℝ)) * ‖ψ₀‖) *
        (B ^ 2 + (lam : ℝ) * B + (lam : ℝ) ^ 2 * (1 / 2) * Real.exp ((lam : ℝ) * (h : ℝ))) *
        (h : ℝ) ^ 2 := by
  intro F
  let _ : DiscreteMeasurableSpace ℤˣ := discreteMeasurableSpace_intUnits
  let G : Ω → ℂ := fun ω ↦
    Complex.I ^ (N (t + h) ω) *
      Complex.exp (Complex.I *
        ∫ s in (0 : ℝ)..((t + h : ℝ≥0) : ℝ), (V (ctWalk N ξ x s.toNNReal ω) : ℂ)) *
      ψ₀ (ctWalk N ξ x (t + h) ω)
  have hG_int : Integrable G P :=
    Integrable.of_bound
      (aemeasurable_ctMolchanov_integrand hV hN_meas hN_mono hξ_meas ψ₀
        (t + h) x).aestronglyMeasurable
      ‖ψ₀‖ (Filter.Eventually.of_forall fun ω ↦
        norm_ctMolchanov_integrand_le N ξ V ψ₀ (t + h) x ω)
  let A₀ : Set Ω := {ω | N h ω = 0}
  let A₁ : Set Ω := {ω | N h ω = 1}
  let A₂ : Set Ω := {ω | 2 ≤ N h ω}
  have hA₀_m : MeasurableSet A₀ := hN_meas h (measurableSet_singleton 0)
  have hA₁_m : MeasurableSet A₁ := hN_meas h (measurableSet_singleton 1)
  have hA₂_m : MeasurableSet A₂ := hN_meas h (MeasurableSet.of_discrete (s := {m : ℕ | 2 ≤ m}))
  have hA01_disj : Disjoint A₀ A₁ := Set.disjoint_left.mpr fun ω h0 h1 ↦ by
    simp only [A₀, A₁, Set.mem_ofPred_eq] at h0 h1; omega
  have hA01_compl : (A₀ ∪ A₁)ᶜ = A₂ := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_union, A₀, A₁, A₂, Set.mem_ofPred_eq]; omega
  have hsplit_int : ∫ ω, G ω ∂P =
      (∫ ω in A₀, G ω ∂P) + (∫ ω in A₁, G ω ∂P) + (∫ ω in A₂, G ω ∂P) := by
    rw [← integral_add_compl (hA₀_m.union hA₁_m) hG_int, hA01_compl,
      setIntegral_union hA01_disj hA₁_m hG_int.integrableOn hG_int.integrableOn]
  have hNh_law : HasLaw (N h) (poissonMeasure (lam * h)) P := by
    have h0 := hN_law 0 h bot_le
    rw [tsub_zero] at h0
    exact h0.congr (by filter_upwards [hN_zero] with ω hω; simp [hω])
  have hN'_indep_past : IndepFun (fun ω u ↦ N (h + u) ω - N h ω)
      (fun ω (u : Set.Iic h) ↦ N u ω) P :=
    hN_indep.indepFun_shift_nat hN_meas hN_zero hN_mono h
  have hN'_ident : IdentDistrib (fun ω u ↦ N (h + u) ω - N h ω) (fun ω u ↦ N u ω) P P :=
    hN_indep.identDistrib_shift_of_hasLaw_poissonMeasure hN_meas hN_zero hN_mono lam h hN_law
  have hξ_map : P.map (fun ω j ↦ ξ j ω) = Measure.infinitePi (fun _ : ℕ ↦ symmSignMeasure) := by
    rw [hξ_indep.map_fun_eq_infinitePi_map hξ_meas]
    exact congrArg Measure.infinitePi (funext fun j ↦ (hξ_law j).map_eq)
  have hN_meas_fn : Measurable (fun ω u ↦ N u ω) := measurable_pi_iff.mpr hN_meas
  have hξ_meas_fn : Measurable (fun ω j ↦ ξ j ω) := measurable_pi_iff.mpr hξ_meas
  let N' : ℝ≥0 → Ω → ℕ := fun u ω ↦ N (h + u) ω - N h ω
  have hN'_meas_fn : Measurable (fun ω u ↦ N' u ω) :=
    measurable_pi_iff.mpr fun u ↦ (hN_meas (h + u)).sub (hN_meas h)
  let gridPt : ℕ → ℕ → ℝ≥0 := fun m j ↦ Real.toNNReal ((j : ℝ) * ((t : ℝ) / ((m : ℝ) + 1)))
  let Φ_riem : ℤ → ℕ → (ℝ≥0 → ℕ) × (ℕ → ℤˣ) → ℂ := fun y m p ↦
    Complex.I ^ (p.1 t) * Complex.exp (Complex.I * ∑ j ∈ Finset.range (m + 1),
      (((t : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) *
        (V (y + ∑ r ∈ Finset.range (p.1 (gridPt m j)), (p.2 r : ℤ)) : ℂ)) *
      ψ₀ (y + ∑ r ∈ Finset.range (p.1 t), (p.2 r : ℤ))
  have hΦ_meas (y : ℤ) (m : ℕ) : Measurable (Φ_riem y m) := by
    have hwalk (s : ℝ≥0) : Measurable (fun p : (ℝ≥0 → ℕ) × (ℕ → ℤˣ) ↦
        y + ∑ r ∈ Finset.range (p.1 s), (p.2 r : ℤ)) := by
      have heval : Measurable (fun q : ℕ × (ℕ → ℤˣ) ↦ y + ∑ r ∈ Finset.range q.1, (q.2 r : ℤ)) :=
        measurable_from_prod_countable_right fun d ↦
          measurable_const.add (Finset.measurable_sum (Finset.range d) fun r _ ↦
            (Measurable.of_discrete (f := (Units.val : ℤˣ → ℤ))).comp (measurable_pi_apply r))
      have hp : Measurable (fun p : (ℝ≥0 → ℕ) × (ℕ → ℤˣ) ↦ (p.1 s, p.2)) :=
        ((measurable_pi_apply s).comp measurable_fst).prodMk measurable_snd
      exact heval.comp hp
    have h1 : Measurable (fun p : (ℝ≥0 → ℕ) × (ℕ → ℤˣ) ↦ Complex.I ^ (p.1 t)) :=
      (Measurable.of_discrete (f := fun k : ℕ ↦ Complex.I ^ k)).comp
        ((measurable_pi_apply t).comp measurable_fst)
    have h2 : Measurable (fun p : (ℝ≥0 → ℕ) × (ℕ → ℤˣ) ↦
        Complex.exp (Complex.I * ∑ j ∈ Finset.range (m + 1),
          (((t : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) *
            (V (y + ∑ r ∈ Finset.range (p.1 (gridPt m j)), (p.2 r : ℤ)) : ℂ))) :=
      Complex.measurable_exp.comp ((Finset.measurable_sum (Finset.range (m + 1)) fun j _ ↦
        ((Measurable.of_discrete (f := fun z : ℤ ↦ (V z : ℂ))).comp
          (hwalk (gridPt m j))).const_mul (((t : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ)).const_mul Complex.I)
    exact (h1.mul h2).mul ((Measurable.of_discrete (f := fun z : ℤ ↦ ψ₀ z)).comp (hwalk t))
  have hΦ_norm (y : ℤ) (m : ℕ) (p : (ℝ≥0 → ℕ) × (ℕ → ℤˣ)) : ‖Φ_riem y m p‖ ≤ ‖ψ₀‖ := by
    simp only [Φ_riem, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    rw [show (∑ j ∈ Finset.range (m + 1), (((t : ℝ) / ((m : ℝ) + 1) : ℝ) : ℂ) *
        (V (y + ∑ r ∈ Finset.range (p.1 (gridPt m j)), (p.2 r : ℤ)) : ℂ)) =
      ((∑ j ∈ Finset.range (m + 1), ((t : ℝ) / ((m : ℝ) + 1)) *
        V (y + ∑ r ∈ Finset.range (p.1 (gridPt m j)), (p.2 r : ℤ)) : ℝ) : ℂ) by push_cast; rfl,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_lp_apply_le ψ₀ _
  let Y : ℕ → ℤ → Ω → ℂ := fun k y ω ↦
    Complex.I ^ (N' t ω) * Complex.exp (Complex.I * ∫ s in (0 : ℝ)..(t : ℝ),
      (V (y + ∑ j ∈ Finset.range (N' s.toNNReal ω), (ξ (k + j) ω : ℤ)) : ℂ)) *
      ψ₀ (y + ∑ j ∈ Finset.range (N' t ω), (ξ (k + j) ω : ℤ))
  have hY_lim (k : ℕ) (y : ℤ) : ∀ᵐ ω ∂P,
      Tendsto (fun m ↦ Φ_riem y m (fun u ↦ N' u ω, fun j ↦ ξ (k + j) ω)) atTop (𝓝 (Y k y ω)) := by
    filter_upwards [hN_mono] with ω hω
    exact (((Complex.continuous_exp.tendsto _).comp ((tendsto_riemann_sum_ctWalk hV y t
      (fun _ _ huv ↦ Nat.sub_le_sub_right (hω (add_le_add_right huv h)) _)
      (fun j ↦ ξ (k + j) ω)).const_mul Complex.I)).const_mul _).mul_const _
  have hfactor_indep (k : ℕ) (y : ℤ) (W : Ω → ℂ) (C_W : ℝ) (hW_meas : Measurable W)
      (hW_bdd : ∀ ω, ‖W ω‖ ≤ C_W)
      (hW_indep : IndepFun W (fun ω ↦ (fun u ↦ N' u ω, fun j ↦ ξ (k + j) ω)) P) :
      ∫ ω, W ω * Y k y ω ∂P = (∫ ω, W ω ∂P) * (Complex.exp (-((lam : ℝ) * (t : ℝ))) * F t y) := by
    let ξ' : ℕ → Ω → ℤˣ := fun j ω ↦ ξ (k + j) ω
    have hξ'_meas_fn : Measurable (fun ω j ↦ ξ' j ω) :=
      measurable_pi_iff.mpr fun j ↦ hξ_meas (k + j)
    have hξ'_ident : IdentDistrib (fun ω j ↦ ξ' j ω) (fun ω j ↦ ξ j ω) P P :=
      ⟨hξ'_meas_fn.aemeasurable, hξ_meas_fn.aemeasurable, by
        rw [show P.map (fun ω j ↦ ξ' j ω) =
            (P.map (fun ω j ↦ ξ j ω)).map (fun z : ℕ → ℤˣ ↦ fun j ↦ z (k + j)) by
          rw [Measure.map_map (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (k + j))
            hξ_meas_fn]; rfl,
          hξ_map, Measure.map_infinitePi_infinitePi_of_inj (add_right_injective k)]⟩
    have hN'ξ'_indep : IndepFun (fun ω u ↦ N' u ω) (fun ω j ↦ ξ' j ω) P :=
      hNξ.comp (measurable_pi_iff.mpr fun u ↦
        (measurable_pi_apply (h + u)).sub (measurable_pi_apply h))
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (k + j))
    have hpair_ident : IdentDistrib (fun ω ↦ (fun u ↦ N' u ω, fun j ↦ ξ' j ω))
        (fun ω ↦ (fun u ↦ N u ω, fun j ↦ ξ j ω)) P P :=
      ⟨(hN'_meas_fn.prodMk hξ'_meas_fn).aemeasurable, (hN_meas_fn.prodMk hξ_meas_fn).aemeasurable,
        by rw [(indepFun_iff_map_prod_eq_prod_map_map hN'_meas_fn.aemeasurable
              hξ'_meas_fn.aemeasurable).mp hN'ξ'_indep,
            (indepFun_iff_map_prod_eq_prod_map_map hN_meas_fn.aemeasurable
              hξ_meas_fn.aemeasurable).mp hNξ, hN'_ident.map_eq, hξ'_ident.map_eq]⟩
    have hstep_m (m : ℕ) : ∫ ω, W ω * Φ_riem y m (fun u ↦ N' u ω, fun j ↦ ξ' j ω) ∂P =
        (∫ ω, W ω ∂P) * ∫ ω, Φ_riem y m (fun u ↦ N u ω, fun j ↦ ξ j ω) ∂P := by
      have hmul := (hW_indep.comp measurable_id (hΦ_meas y m)).integral_fun_mul_eq_mul_integral
        hW_meas.aestronglyMeasurable
        ((hΦ_meas y m).comp (hN'_meas_fn.prodMk hξ'_meas_fn)).aestronglyMeasurable
      dsimp only [Function.comp_apply, id_eq] at hmul
      rw [hmul]; exact congrArg _ (hpair_ident.comp (hΦ_meas y m)).integral_eq
    have hlim_lhs : Tendsto (fun m ↦ ∫ ω, W ω * Φ_riem y m (fun u ↦ N' u ω, fun j ↦ ξ' j ω) ∂P)
        atTop (𝓝 (∫ ω, W ω * Y k y ω ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ max C_W 0 * ‖ψ₀‖)
        (fun m ↦ (hW_meas.mul ((hΦ_meas y m).comp
          (hN'_meas_fn.prodMk hξ'_meas_fn))).aestronglyMeasurable)
        (integrable_const _) (fun m ↦ Filter.Eventually.of_forall fun ω ↦ by
          rw [norm_mul]; exact mul_le_mul ((hW_bdd ω).trans (le_max_left _ _)) (hΦ_norm y m _)
            (norm_nonneg _) (le_max_right _ _))
        (by filter_upwards [hY_lim k y] with ω hω; exact hω.const_mul (W ω))
    have hlim_rhs : Tendsto
        (fun m ↦ (∫ ω, W ω ∂P) * ∫ ω, Φ_riem y m (fun u ↦ N u ω, fun j ↦ ξ j ω) ∂P)
        atTop (𝓝 ((∫ ω, W ω ∂P) * ∫ ω, Complex.I ^ (N t ω) * Complex.exp (Complex.I *
          ∫ s in (0 : ℝ)..(t : ℝ), (V (ctWalk N ξ y s.toNNReal ω) : ℂ)) *
          ψ₀ (ctWalk N ξ y t ω) ∂P)) :=
      (tendsto_integral_of_dominated_convergence (fun _ ↦ ‖ψ₀‖)
        (fun m ↦ ((hΦ_meas y m).comp (hN_meas_fn.prodMk hξ_meas_fn)).aestronglyMeasurable)
        (integrable_const _) (fun m ↦ Filter.Eventually.of_forall fun ω ↦ hΦ_norm y m _)
        (by filter_upwards [hN_mono] with ω hω
            exact (((Complex.continuous_exp.tendsto _).comp
              ((tendsto_riemann_sum_ctWalk hV y t hω (fun j ↦ ξ j ω)).const_mul
                Complex.I)).const_mul _).mul_const _)).const_mul _
    rw [tendsto_nhds_unique (hlim_lhs.congr hstep_m) hlim_rhs]
    change _ = (∫ ω, W ω ∂P) *
      (Complex.exp (-((lam : ℝ) * (t : ℝ))) * (Complex.exp ((lam : ℝ) * (t : ℝ)) * _))
    rw [← mul_assoc (Complex.exp _), ← Complex.exp_add]; simp
  have hInt_split_walk {ω : Ω} (hω : Monotone (fun s ↦ N s ω)) :
      ∫ s in (0 : ℝ)..((t + h : ℝ≥0) : ℝ), (V (ctWalk N ξ x s.toNNReal ω) : ℂ) =
        (∫ s in (0 : ℝ)..(h : ℝ), (V (ctWalk N ξ x s.toNNReal ω) : ℂ)) +
        (∫ s in (0 : ℝ)..(t : ℝ), (V (ctWalk N ξ x (h + s.toNNReal) ω) : ℂ)) := by
    rw [add_comm t h]
    have h1 : ∫ s in (0 : ℝ)..((h + t : ℝ≥0) : ℝ), (V (ctWalk N ξ x s.toNNReal ω) : ℂ) =
        (∫ s in (0 : ℝ)..(h : ℝ), (V (ctWalk N ξ x s.toNNReal ω) : ℂ)) +
        (∫ s in (h : ℝ)..((h + t : ℝ≥0) : ℝ), (V (ctWalk N ξ x s.toNNReal ω) : ℂ)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_ctWalk_potential hV x hω (fun j ↦ ξ j ω) 0 h)
        (intervalIntegrable_ctWalk_potential hV x hω (fun j ↦ ξ j ω) h (h + t : ℝ≥0))).symm
    rw [h1]; congr 1
    have hshift := intervalIntegral.integral_comp_add_left
      (f := fun s : ℝ ↦ (V (ctWalk N ξ x s.toNNReal ω) : ℂ)) (h : ℝ) (a := (0 : ℝ)) (b := (t : ℝ))
    rw [add_zero, show (h : ℝ) + (t : ℝ) = ((h + t : ℝ≥0) : ℝ) by simp] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le t.coe_nonneg] at hs
    have hnn : ((h : ℝ) + s).toNNReal = h + s.toNNReal := NNReal.coe_injective <| by
      rw [Real.coe_toNNReal _ (by linarith [h.coe_nonneg, hs.1]), NNReal.coe_add,
        Real.coe_toNNReal _ hs.1]
    rw [hnn]
  have hNh_indep_N' : IndepFun (N h) (fun ω u ↦ N' u ω) P :=
    (hN'_indep_past.comp measurable_id (measurable_pi_apply (⟨h, le_rfl⟩ : Set.Iic h))).symm
  have hA₀_eval : ∫ ω in A₀, G ω ∂P = ((poissonMeasure (lam * h)).real {0} : ℂ) *
      Complex.exp (Complex.I * (h : ℂ) * (V x : ℂ)) *
      (Complex.exp (-((lam : ℝ) * (t : ℝ))) * F t x) := by
    let W₀ : Ω → ℂ := A₀.indicator (fun _ ↦ Complex.exp (Complex.I * (h : ℂ) * (V x : ℂ)))
    have hW₀_meas : Measurable W₀ := measurable_const.indicator hA₀_m
    have hW₀_indep : IndepFun W₀ (fun ω ↦ (fun u ↦ N' u ω, fun j ↦ ξ (0 + j) ω)) P := by
      have hpair_indep : IndepFun (N h) (fun ω ↦ (fun u ↦ N' u ω, fun j ↦ ξ j ω)) P :=
        (indepFun_prod_of_indep_pair (hN_meas h) hN'_meas_fn measurable_const hξ_meas_fn
          hNh_indep_N' (indepFun_const_left () (fun ω j ↦ ξ j ω))
          (hNξ.comp ((measurable_pi_apply h).prodMk (measurable_pi_iff.mpr fun u ↦
              (measurable_pi_apply (h + u)).sub (measurable_pi_apply h)))
            (measurable_const.prodMk measurable_id))).comp measurable_fst measurable_id
      refine (hpair_indep.comp (Measurable.of_discrete (f := fun m : ℕ ↦
        if m = 0 then Complex.exp (Complex.I * (h : ℂ) * (V x : ℂ)) else 0)) measurable_id).congr
        (Filter.Eventually.of_forall fun ω ↦ by by_cases hm : N h ω = 0 <;> simp [W₀, A₀, hm])
        (Filter.Eventually.of_forall fun _ ↦ by simp only [Function.id_comp, zero_add])
    have hY₀_eq : A₀.indicator G =ᵐ[P] fun ω ↦ W₀ ω * Y 0 x ω := by
      filter_upwards [hN_mono] with ω hω
      by_cases hmem : ω ∈ A₀
      · have hNh0 : N h ω = 0 := hmem
        have hfirst : ∫ s in (0 : ℝ)..(h : ℝ), (V (ctWalk N ξ x s.toNNReal ω) : ℂ) =
            (h : ℂ) * (V x : ℂ) := by
          have hcongr : Set.EqOn (fun s : ℝ ↦ (V (ctWalk N ξ x s.toNNReal ω) : ℂ))
              (fun _ ↦ (V x : ℂ)) (Set.uIcc (0 : ℝ) (h : ℝ)) := fun s hs ↦ by
            rw [Set.uIcc_of_le h.coe_nonneg] at hs
            have hNs := Nat.eq_zero_of_le_zero
              ((hω (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans hNh0.le)
            simp [ctWalk, hNs]
          rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
            Complex.real_smul]
        simp only [Set.indicator_of_mem hmem, W₀, G, Y, N']
        rw [hInt_split_walk hω, hfirst]
        simp only [hNh0, Nat.sub_zero, zero_add, ctWalk_def, add_comm t h, mul_add,
          Complex.exp_add]
        ring
      · simp [Set.indicator_of_notMem hmem, W₀]
    rw [← integral_indicator hA₀_m, integral_congr_ae hY₀_eq,
      hfactor_indep 0 x W₀ 1 hW₀_meas (fun ω ↦ by
        by_cases hm : ω ∈ A₀
        · simp only [W₀, Set.indicator_of_mem hm]
          rw [show Complex.I * (h : ℂ) * (V x : ℂ) = (((h : ℝ) * V x : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        · simp [W₀, hm]) hW₀_indep,
      integral_indicator hA₀_m, setIntegral_const, Complex.real_smul,
      hNh_law.measureReal_eq (p := fun m ↦ m = 0) MeasurableSet.of_discrete]
    rfl
  have hξ0_indep_tail : IndepFun (ξ 0) (fun ω j ↦ ξ (1 + j) ω) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hξ_meas 0).aemeasurable
      (measurable_pi_iff.mpr fun j ↦ hξ_meas (1 + j)).aemeasurable]
    have hcomp : P.map (fun ω ↦ (ξ 0 ω, fun j ↦ ξ (1 + j) ω)) =
        (P.map (fun ω j ↦ ξ j ω)).map (fun z : ℕ → ℤˣ ↦ (z 0, fun j ↦ z (j + 1))) := by
      rw [Measure.map_map ((measurable_pi_apply 0).prodMk
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j + 1))) hξ_meas_fn]
      exact congrArg (fun f ↦ P.map f) (funext fun _ ↦ Prod.ext rfl (funext fun j ↦ by
        dsimp only [Function.comp_apply]; rw [add_comm 1 j]))
    have htail_map : P.map (fun ω j ↦ ξ (1 + j) ω) =
        Measure.infinitePi (fun _ : ℕ ↦ symmSignMeasure) := by
      rw [show P.map (fun ω j ↦ ξ (1 + j) ω) =
          (P.map (fun ω j ↦ ξ j ω)).map (fun z : ℕ → ℤˣ ↦ fun j ↦ z (1 + j)) by
        rw [Measure.map_map (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (1 + j))
          hξ_meas_fn]; rfl,
        hξ_map]
      exact Measure.map_infinitePi_infinitePi_of_inj (add_right_injective 1)
    rw [hcomp, hξ_map, infinitePi_map_head_tail symmSignMeasure, (hξ_law 0).map_eq, htail_map]
  have hNhξ0_indep : IndepFun (fun ω ↦ (N h ω, ξ 0 ω))
      (fun ω ↦ (fun u ↦ N' u ω, fun j ↦ ξ (1 + j) ω)) P :=
    indepFun_prod_of_indep_pair (hN_meas h) hN'_meas_fn (hξ_meas 0)
      (measurable_pi_iff.mpr fun j ↦ hξ_meas (1 + j)) hNh_indep_N' hξ0_indep_tail
      (hNξ.comp ((measurable_pi_apply h).prodMk (measurable_pi_iff.mpr fun u ↦
          (measurable_pi_apply (h + u)).sub (measurable_pi_apply h)))
        ((measurable_pi_apply 0).prodMk
          (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (1 + j))))
  let G₁ : Ω → ℂ := fun ω ↦
    if ξ 0 ω = 1 then Complex.I * Y 1 (x + 1) ω else Complex.I * Y 1 (x - 1) ω
  have hY_norm (k : ℕ) (y : ℤ) (ω : Ω) : ‖Y k y ω‖ ≤ ‖ψ₀‖ := by
    dsimp only [Y]; rw [norm_I_pow_mul_exp_I_int_mul_eq]; exact norm_lp_apply_le ψ₀ _
  have hY1_aem (y : ℤ) : AEStronglyMeasurable (Y 1 y) P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ ((hΦ_meas y m).comp (hN'_meas_fn.prodMk
        (measurable_pi_iff.mpr fun j ↦ hξ_meas (1 + j)))).aestronglyMeasurable) (hY_lim 1 y)
  have hA₁_approx : ‖(∫ ω in A₁, G ω ∂P) - (∫ ω in A₁, G₁ ω ∂P)‖ ≤
      (poissonMeasure (lam * h)).real {1} * (B * (h : ℝ) * ‖ψ₀‖) := by
    have hG₁_eq : G₁ = fun ω ↦
        ((ξ 0 ⁻¹' {(1 : ℤˣ)}).indicator (fun _ ↦ Complex.I) ω) * Y 1 (x + 1) ω +
        ((ξ 0 ⁻¹' {(1 : ℤˣ)})ᶜ.indicator (fun _ ↦ Complex.I) ω) * Y 1 (x - 1) ω := by
      ext ω; by_cases h1 : ξ 0 ω = 1 <;> simp [G₁, h1]
    have hG₁_aem : AEStronglyMeasurable G₁ P := by
      rw [hG₁_eq]
      exact ((measurable_const.indicator (hξ_meas 0 (measurableSet_singleton 1))
        ).aestronglyMeasurable.mul (hY1_aem (x + 1))).add
        ((measurable_const.indicator (hξ_meas 0 (measurableSet_singleton 1)).compl
          ).aestronglyMeasurable.mul (hY1_aem (x - 1)))
    have hG₁_int : Integrable G₁ P :=
      Integrable.of_bound hG₁_aem ‖ψ₀‖ (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [G₁]
        split_ifs <;> { rw [norm_mul, Complex.norm_I, one_mul]; exact hY_norm 1 _ ω })
    rw [← integral_sub hG_int.integrableOn hG₁_int.integrableOn]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hbound_ae : ∀ᵐ ω ∂(P.restrict A₁), ‖G ω - G₁ ω‖ ≤ B * (h : ℝ) * ‖ψ₀‖ := by
      filter_upwards [ae_restrict_of_ae hN_mono, ae_restrict_mem hA₁_m] with ω hω hmem
      have hNh1 : N h ω = 1 := hmem
      have hN_add (u : ℝ≥0) : N (h + u) ω = 1 + N' u ω := by
        dsimp only [N']; have hle : N h ω ≤ N (h + u) ω := hω le_self_add; omega
      have hwalk_shift (u : ℝ≥0) : ctWalk N ξ x (h + u) ω =
          (x + (ξ 0 ω : ℤ)) + ∑ j ∈ Finset.range (N' u ω), (ξ (1 + j) ω : ℤ) := by
        simp only [ctWalk, hN_add u, Finset.sum_range_add, Finset.sum_range_one]; omega
      have hInt_split : ∫ s in (0 : ℝ)..((t + h : ℝ≥0) : ℝ), (V (ctWalk N ξ x s.toNNReal ω) : ℂ) =
          (∫ s in (0 : ℝ)..(h : ℝ), (V (ctWalk N ξ x s.toNNReal ω) : ℂ)) +
          (∫ s in (0 : ℝ)..(t : ℝ), (V ((x + (ξ 0 ω : ℤ)) +
            ∑ j ∈ Finset.range (N' s.toNNReal ω), (ξ (1 + j) ω : ℤ)) : ℂ)) := by
        rw [hInt_split_walk hω]
        exact congrArg _ (intervalIntegral.integral_congr fun s _ ↦ by rw [hwalk_shift s.toNNReal])
      have hG₁_val : G₁ ω = Complex.I * Y 1 (x + (ξ 0 ω : ℤ)) ω := by
        dsimp only [G₁]
        rcases Int.units_eq_one_or (ξ 0 ω) with h1 | hm1
        · simp [h1]
        · simp [hm1, show (-1 : ℤˣ) ≠ 1 by decide, sub_eq_add_neg]
      have hdiff : G ω - G₁ ω = (Complex.exp (Complex.I *
          ∫ s in (0 : ℝ)..(h : ℝ), (V (ctWalk N ξ x s.toNNReal ω) : ℂ)) - 1) *
          (Complex.I * Y 1 (x + (ξ 0 ω : ℤ)) ω) := by
        rw [hG₁_val]; simp only [G, Y, hInt_split, mul_add, Complex.exp_add]
        rw [show t + h = h + t from add_comm t h, hN_add t, hwalk_shift t, pow_add, pow_one]; ring
      rw [hdiff, norm_mul]
      have hphase_le : ‖Complex.exp (Complex.I *
          ∫ s in (0 : ℝ)..(h : ℝ), (V (ctWalk N ξ x s.toNNReal ω) : ℂ)) - 1‖ ≤ B * (h : ℝ) := by
        rw [intervalIntegral.integral_ofReal]
        refine (norm_exp_I_mul_sub_one_le _).trans ?_
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B)
          (fun _ _ ↦ by rw [Real.norm_eq_abs]; exact hB _)).trans ?_
        rw [sub_zero, abs_of_nonneg h.coe_nonneg]
      have hY_le : ‖Complex.I * Y 1 (x + (ξ 0 ω : ℤ)) ω‖ ≤ ‖ψ₀‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]; exact hY_norm 1 _ ω
      exact mul_le_mul hphase_le hY_le (norm_nonneg _) (by positivity)
    refine (integral_mono_ae (hG_int.integrableOn.sub hG₁_int.integrableOn).norm
      (integrable_const _) hbound_ae).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul]
    exact congrArg (· * _) (hNh_law.measureReal_eq (p := fun m ↦ m = 1) MeasurableSet.of_discrete)
  have hA₁_main : ∫ ω in A₁, G₁ ω ∂P =
      ((poissonMeasure (lam * h)).real {1} : ℂ) * Complex.I *
        (Complex.exp (-((lam : ℝ) * (t : ℝ))) * ((1 / 2 : ℂ) * (F t (x - 1) + F t (x + 1)))) := by
    let Ws : ℤˣ → Ω → ℂ := fun s ω ↦ if N h ω = 1 ∧ ξ 0 ω = s then Complex.I else 0
    have hWs_m (s : ℤˣ) : Measurable (Ws s) :=
      (Measurable.of_discrete (f := fun p : ℕ × ℤˣ ↦
        if p.1 = 1 ∧ p.2 = s then Complex.I else 0)).comp ((hN_meas h).prodMk (hξ_meas 0))
    have hWs_b (s : ℤˣ) (ω : Ω) : ‖Ws s ω‖ ≤ 1 := by dsimp only [Ws]; split_ifs <;> simp
    have hWs_indep (s : ℤˣ) :
        IndepFun (Ws s) (fun ω ↦ (fun u ↦ N' u ω, fun j ↦ ξ (1 + j) ω)) P :=
      (hNhξ0_indep.comp (Measurable.of_discrete (f := fun p : ℕ × ℤˣ ↦
        if p.1 = 1 ∧ p.2 = s then Complex.I else 0)) measurable_id).congr
        (Filter.Eventually.of_forall fun _ ↦ rfl) (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hA₁_split :
        A₁.indicator G₁ = fun ω ↦ Ws 1 ω * Y 1 (x + 1) ω + Ws (-1) ω * Y 1 (x - 1) ω := by
      ext ω; by_cases h1 : N h ω = 1
      · rcases Int.units_eq_one_or (ξ 0 ω) with hξ1 | hξm1
        · simp [A₁, G₁, Ws, h1, hξ1, show (1 : ℤˣ) ≠ -1 by decide]
        · simp [A₁, G₁, Ws, h1, hξm1, show (-1 : ℤˣ) ≠ 1 by decide]
      · simp [A₁, G₁, Ws, h1]
    have hY1_int (y : ℤ) (s : ℤˣ) : Integrable (fun ω ↦ Ws s ω * Y 1 y ω) P :=
      Integrable.of_bound ((hWs_m s).aestronglyMeasurable.mul (hY1_aem y)) ‖ψ₀‖
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [norm_mul]
          simpa using mul_le_mul (hWs_b s ω) (hY_norm 1 y ω) (norm_nonneg _) zero_le_one)
    have hNh_indep_ξ0 : IndepFun (N h) (ξ 0) P :=
      hNξ.comp (measurable_pi_apply h) (measurable_pi_apply 0)
    have hWs_int (s : ℤˣ) :
        ∫ ω, Ws s ω ∂P = ((poissonMeasure (lam * h)).real {1} : ℂ) * (1 / 2 : ℂ) * Complex.I := by
      let fN : ℕ → ℂ := fun m ↦ if m = 1 then 1 else 0
      let fξ : ℤˣ → ℂ := fun z ↦ if z = s then Complex.I else 0
      have hprod : Ws s = fun ω ↦ fN (N h ω) * fξ (ξ 0 ω) := by
        ext ω; dsimp only [Ws, fN, fξ]; split_ifs <;> simp_all
      have hind_f := (hNh_indep_ξ0.comp (Measurable.of_discrete (f := fN))
        (Measurable.of_discrete (f := fξ))).integral_fun_mul_eq_mul_integral
        ((Measurable.of_discrete (f := fN)).comp (hN_meas h)).aestronglyMeasurable
        ((Measurable.of_discrete (f := fξ)).comp (hξ_meas 0)).aestronglyMeasurable
      have hfN_eq : (fun ω ↦ fN (N h ω)) = A₁.indicator (fun _ ↦ (1 : ℂ)) := by
        ext ω; by_cases h1 : N h ω = 1 <;> simp [fN, A₁, h1]
      have hfξ_eq : (fun ω ↦ fξ (ξ 0 ω)) = (ξ 0 ⁻¹' {s}).indicator (fun _ ↦ Complex.I) := by
        ext ω; by_cases h2 : ξ 0 ω = s <;> simp [fξ, h2]
      have hs_real : symmSignMeasure.real {s} = 1 / 2 := by
        rcases Int.units_eq_one_or s with rfl | rfl <;> simp
      have hξ0_eq : P.real (ξ 0 ⁻¹' {s}) = symmSignMeasure.real {s} :=
        (hξ_law 0).measureReal_eq (p := fun z ↦ z = s) MeasurableSet.of_discrete
      rw [hprod]; dsimp only [Function.comp_apply] at hind_f
      rw [hind_f, hfN_eq, hfξ_eq, integral_indicator hA₁_m, setIntegral_const, Complex.real_smul,
        mul_one, hNh_law.measureReal_eq (p := fun m ↦ m = 1) MeasurableSet.of_discrete,
        integral_indicator (hξ_meas 0 (measurableSet_singleton s)), setIntegral_const,
        Complex.real_smul, hξ0_eq, hs_real]
      change (((poissonMeasure (lam * h)).real {1} : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * Complex.I) = _
      push_cast; ring
    rw [← integral_indicator hA₁_m, hA₁_split, integral_add (hY1_int (x + 1) 1)
      (hY1_int (x - 1) (-1)),
      hfactor_indep 1 (x + 1) (Ws 1) 1 (hWs_m 1) (hWs_b 1) (hWs_indep 1),
      hfactor_indep 1 (x - 1) (Ws (-1)) 1 (hWs_m (-1)) (hWs_b (-1)) (hWs_indep (-1)),
      hWs_int 1, hWs_int (-1)]; ring
  have hA₂_bound : ‖∫ ω in A₂, G ω ∂P‖ ≤ ((lam : ℝ) * (h : ℝ)) ^ 2 / 2 * ‖ψ₀‖ := by
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hG_int.integrableOn.norm
      (integrable_const _) (Filter.Eventually.of_forall fun ω ↦
        norm_ctMolchanov_integrand_le N ξ V ψ₀ (t + h) x ω)).trans ?_)
    rw [setIntegral_const, smul_eq_mul,
      hNh_law.measureReal_eq (p := fun m ↦ 2 ≤ m) MeasurableSet.of_discrete]
    have h2 : (poissonMeasure (lam * h)).real {m : ℕ | 2 ≤ m} ≤ ((lam : ℝ) * (h : ℝ)) ^ 2 / 2 := by
      rw [← NNReal.coe_mul]
      exact TauCeti.Probability.poissonMeasure_real_Ici_two_le (lam * h)
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hnorm_exp_real (r : ℝ) : ‖Complex.exp (r : ℂ)‖ = Real.exp r := by
    rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hFt_norm (y : ℤ) : ‖F t y‖ ≤ Real.exp ((lam : ℝ) * (t : ℝ)) * ‖ψ₀‖ := by
    dsimp only [F]; rw [molchanovSol_def, norm_mul,
      show ((lam : ℝ) : ℂ) * ((t : ℝ) : ℂ) = (((lam : ℝ) * (t : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      hnorm_exp_real]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_)
      (Real.exp_pos _).le
    refine (integral_mono_ae (Integrable.of_bound
      (aemeasurable_ctMolchanov_integrand hV hN_meas hN_mono hξ_meas ψ₀ t y).aestronglyMeasurable
      ‖ψ₀‖ (Filter.Eventually.of_forall fun ω ↦ norm_ctMolchanov_integrand_le N ξ V ψ₀ t y ω)).norm
      (integrable_const _) (Filter.Eventually.of_forall fun ω ↦
        norm_ctMolchanov_integrand_le N ξ V ψ₀ t y ω)).trans_eq (by simp)
  have hFth_eq : F (t + h) x = Complex.exp ((lam : ℝ) * (h : ℝ)) *
      Complex.exp ((lam : ℝ) * (t : ℝ)) *
      ((∫ ω in A₀, G ω ∂P) + (∫ ω in A₁, G ω ∂P) + (∫ ω in A₂, G ω ∂P)) := by
    dsimp only [F]; rw [molchanovSol_def, hsplit_int, ← Complex.exp_add]; congr 2; push_cast; ring
  have hE0_cancel :
      Complex.exp ((lam : ℝ) * (h : ℝ)) * ((poissonMeasure (lam * h)).real {0} : ℂ) = 1 := by
    rw [poissonMeasure_real_singleton]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, NNReal.coe_mul]
    rw [Complex.ofReal_exp, ← Complex.exp_add]; simp
  have hE1_cancel : Complex.exp ((lam : ℝ) * (h : ℝ)) * ((poissonMeasure (lam * h)).real {1} : ℂ) =
      ((lam : ℝ) * (h : ℝ) : ℂ) := by
    rw [poissonMeasure_real_singleton]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, NNReal.coe_mul]
    push_cast; rw [← mul_assoc, ← Complex.exp_add]; simp
  have hEt_cancel :
      Complex.exp ((lam : ℝ) * (t : ℝ)) * Complex.exp (-((lam : ℝ) * (t : ℝ))) = 1 := by
    rw [← Complex.exp_add]; simp
  let E_phase : ℂ := (Complex.exp (Complex.I * (h : ℂ) * (V x : ℂ)) - 1 -
      Complex.I * (h : ℂ) * (V x : ℂ)) * F t x
  let E_A₁ : ℂ := Complex.exp ((lam : ℝ) * (h : ℝ)) * Complex.exp ((lam : ℝ) * (t : ℝ)) *
      ((∫ ω in A₁, G ω ∂P) - (∫ ω in A₁, G₁ ω ∂P))
  let E_A₂ : ℂ := Complex.exp ((lam : ℝ) * (h : ℝ)) * Complex.exp ((lam : ℝ) * (t : ℝ)) *
      (∫ ω in A₂, G ω ∂P)
  have halg : F (t + h) x - F t x -
      Complex.I * (h : ℂ) * ((lam : ℂ) * ((1 / 2 : ℂ) * (F t (x - 1) + F t (x + 1))) +
        (V x : ℂ) * F t x) = E_phase + E_A₁ + E_A₂ := by
    rw [hFth_eq, show (∫ ω in A₁, G ω ∂P) = (∫ ω in A₁, G₁ ω ∂P) +
      ((∫ ω in A₁, G ω ∂P) - (∫ ω in A₁, G₁ ω ∂P)) by ring]
    set D₁ : ℂ := (∫ ω in A₁, G ω ∂P) - (∫ ω in A₁, G₁ ω ∂P)
    set I₂ : ℂ := ∫ ω in A₂, G ω ∂P
    rw [hA₀_eval, hA₁_main]
    set Eh : ℂ := Complex.exp ((lam : ℝ) * (h : ℝ))
    set Et : ℂ := Complex.exp ((lam : ℝ) * (t : ℝ))
    set Etm : ℂ := Complex.exp (-((lam : ℝ) * (t : ℝ)))
    have hp0 : Eh * ((poissonMeasure (lam * h)).real {0} : ℂ) = 1 := hE0_cancel
    have hp1 : Eh * ((poissonMeasure (lam * h)).real {1} : ℂ) = ((lam : ℝ) : ℂ) * ((h : ℝ) : ℂ) :=
      by simpa [Eh] using hE1_cancel
    dsimp only [E_phase, E_A₁, E_A₂]
    linear_combination
      (Et * Etm * Complex.exp (Complex.I * (h : ℂ) * (V x : ℂ)) * F t x) * hp0 +
      (Complex.exp (Complex.I * (h : ℂ) * (V x : ℂ)) * F t x) * hEt_cancel +
      (Et * Etm * Complex.I * (1 / 2 * (F t (x - 1) + F t (x + 1)))) * hp1 +
      ((lam : ℂ) * (h : ℂ) * Complex.I * (1 / 2 * (F t (x - 1) + F t (x + 1)))) * hEt_cancel
  have hnorm_E_phase :
      ‖E_phase‖ ≤ Real.exp ((lam : ℝ) * (t : ℝ)) * ‖ψ₀‖ * (B ^ 2 * (h : ℝ) ^ 2) := by
    dsimp only [E_phase]; rw [norm_mul]
    have h1 : ‖Complex.exp (Complex.I * (h : ℂ) * (V x : ℂ)) - 1 -
        Complex.I * (h : ℂ) * (V x : ℂ)‖ ≤ B ^ 2 * (h : ℝ) ^ 2 := by
      rw [show Complex.I * (h : ℂ) * (V x : ℂ) =
        Complex.I * (((h : ℝ) * V x : ℝ) : ℂ) by push_cast; ring]
      refine (norm_exp_I_mul_sub_one_sub_I_le ((h : ℝ) * V x)).trans ?_
      rw [mul_pow, mul_comm ((h : ℝ) ^ 2)]
      exact mul_le_mul_of_nonneg_right
        (by rw [← sq_abs (V x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2) (sq_nonneg _)
    exact (mul_le_mul h1 (hFt_norm x) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hnorm_E_A₁ :
      ‖E_A₁‖ ≤ Real.exp ((lam : ℝ) * (t : ℝ)) * ‖ψ₀‖ * ((lam : ℝ) * B * (h : ℝ) ^ 2) := by
    dsimp only [E_A₁]; rw [norm_mul, norm_mul,
      show ((lam : ℝ) : ℂ) * ((h : ℝ) : ℂ) = (((lam : ℝ) * (h : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      show ((lam : ℝ) : ℂ) * ((t : ℝ) : ℂ) = (((lam : ℝ) * (t : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      hnorm_exp_real, hnorm_exp_real]
    have hp1_real : Real.exp ((lam : ℝ) * (h : ℝ)) * (poissonMeasure (lam * h)).real {1} =
        (lam : ℝ) * (h : ℝ) := by
      rw [poissonMeasure_real_singleton]
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, NNReal.coe_mul]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    exact (mul_le_mul_of_nonneg_left hA₁_approx (by positivity)).trans_eq <| by
      linear_combination (Real.exp ((lam : ℝ) * (t : ℝ)) * (B * (h : ℝ) * ‖ψ₀‖)) * hp1_real
  have hnorm_E_A₂ : ‖E_A₂‖ ≤ Real.exp ((lam : ℝ) * (t : ℝ)) * ‖ψ₀‖ *
      ((lam : ℝ) ^ 2 * (1 / 2) * Real.exp ((lam : ℝ) * (h : ℝ)) * (h : ℝ) ^ 2) := by
    dsimp only [E_A₂]; rw [norm_mul, norm_mul,
      show ((lam : ℝ) : ℂ) * ((h : ℝ) : ℂ) = (((lam : ℝ) * (h : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      show ((lam : ℝ) : ℂ) * ((t : ℝ) : ℂ) = (((lam : ℝ) * (t : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      hnorm_exp_real, hnorm_exp_real]
    exact (mul_le_mul_of_nonneg_left hA₂_bound (by positivity)).trans_eq (by ring)
  rw [halg]
  linarith [norm_add_le (E_phase + E_A₁) E_A₂, norm_add_le E_phase E_A₁,
    hnorm_E_phase, hnorm_E_A₁, hnorm_E_A₂]

end Papers.arxiv_2510_12038

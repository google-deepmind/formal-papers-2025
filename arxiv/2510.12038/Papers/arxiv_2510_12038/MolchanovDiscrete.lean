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

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2510_12038.MolchanovOps

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Discrete-Time Split-Step Nearest-Neighbor Feynman Formula

This file formalizes the discrete-time probabilistic representation for nearest-neighbor lattice
evolutions driven by i.i.d. `Poisson(λ)` jump counts and an independent symmetric `±1` random walk,
proving both the exact split-step operator formula and an explicit non-commutativity counterexample
for the combined exponential operator when the potential is non-constant.

## Main declarations

* `Papers.«arxiv-2510.12038».partialJumpCount`, `Papers.«arxiv-2510.12038».symmWalk`,
  `Papers.«arxiv-2510.12038».subordWalk`: Poisson partial sums `S_n`, symmetric nearest-neighbor
  walk `Y_k`, and subordinated walk `X_n = Y_{S_n}`.
* `Papers.«arxiv-2510.12038».discreteMolchanovSol`: discrete-time Feynman expectation
  `exp(λ n) * E[i^(S_n) * exp(i ∑_{j < n} V(X_{j+1})) * ψ₀(X_n)]`.
* `Papers.«arxiv-2510.12038».discreteMolchanovSol_eq_splitStep_pow`: exact equality with the
  `n`-th iterate of `splitStepOp V hV lam = exp(i λ M) * exp(i V)`.
* `Papers.«arxiv-2510.12038».discreteMolchanovSol_eq_combined_exp_of_const`: specialization to
  constant potentials `V`, recovering `(combinedExpOp V hV lam) ^ n`.
* `Papers.«arxiv-2510.12038».counterexamplePotential`,
  `Papers.«arxiv-2510.12038».splitStep_ne_combined_exp`,
  `Papers.«arxiv-2510.12038».discreteMolchanovSol_ne_combined_exp_counterexample`: explicit
  non-constant bounded potential separating `splitStepOp` and `discreteMolchanovSol` from
  `combinedExpOp`.
* `Papers.«arxiv-2510.12038».exists_discrete_molchanov_process`: canonical infinite-product
  probability space realizing independent `Poisson(λ)` counts and symmetric `±1` steps.

## Source correspondence

Formalizes the discrete-time portion of Section 5.4 (`\subsection{Yet another walk}`) of
`arXiv:2510.12038v2`:
* `Section5.tex`, Theorem (`\label{MolchanovDiscrete}`, lines 269–290):
  `partialJumpCount`, `symmWalk`, `subordWalk`, `discreteMolchanovSol`,
  `discreteMolchanovSol_eq_splitStep_pow`, `discreteMolchanovSol_eq_combined_exp_of_const`,
  `exists_discrete_molchanov_process`.

## Formalization notes

In `Section5.tex` lines 271 and 287–288 (`\label{MolchanovDiscrete}`), the step operator
`exp(i λ M) * exp(i V(x))` obtained by conditioning on `N_1` is equated with
`exp(i (λ M + V(x)))`. Because `nnTransitionOp` and `potentialOp V hV` do not commute when `V` is
non-constant, the probabilistic expectation equals `(splitStepOp V hV lam) ^ n`
(`discreteMolchanovSol_eq_splitStep_pow`), agrees with `(combinedExpOp V hV lam) ^ n` for constant
`V` (`discreteMolchanovSol_eq_combined_exp_of_const`), and strictly differs for
`V(x) = (1 / 10) 1_{x=1}` at `λ = 1 / 10`, `n = 1`, `ψ₀ = δ₀`, `x = 1`
(`splitStep_ne_combined_exp`, `discreteMolchanovSol_ne_combined_exp_counterexample`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_12038

/-! ### Subordinated discrete-time random walk and Feynman expectation -/

/-- Partial jump counts `S_n = ∑_{j < n} N_j` of a discrete-time driving sequence. -/
def partialJumpCount {Ω : Type*} (N : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℕ :=
  ∑ j ∈ Finset.range n, N j ω

/-- Unfolded definition of `partialJumpCount`. -/
theorem partialJumpCount_def {Ω : Type*} (N : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    partialJumpCount N n ω = ∑ j ∈ Finset.range n, N j ω := by rfl

@[simp]
theorem partialJumpCount_zero {Ω : Type*} (N : ℕ → Ω → ℕ) (ω : Ω) :
    partialJumpCount N 0 ω = 0 := by simp [partialJumpCount]

/-- Simple symmetric random walk `Y_k = x + ∑_{j < k} ξ_j` on `ℤ`. -/
def symmWalk {Ω : Type*} (ξ : ℕ → Ω → ℤˣ) (x : ℤ) (k : ℕ) (ω : Ω) : ℤ :=
  x + ∑ j ∈ Finset.range k, (ξ j ω : ℤ)

/-- Unfolded definition of `symmWalk`. -/
theorem symmWalk_def {Ω : Type*} (ξ : ℕ → Ω → ℤˣ) (x : ℤ) (k : ℕ) (ω : Ω) :
    symmWalk ξ x k ω = x + ∑ j ∈ Finset.range k, (ξ j ω : ℤ) := by rfl

@[simp]
theorem symmWalk_zero {Ω : Type*} (ξ : ℕ → Ω → ℤˣ) (x : ℤ) (ω : Ω) :
    symmWalk ξ x 0 ω = x := by simp [symmWalk]

/-- Subordinated discrete-time walk `X_n = Y_{S_n}` on `ℤ`. -/
def subordWalk {Ω : Type*} (N : ℕ → Ω → ℕ) (ξ : ℕ → Ω → ℤˣ) (x : ℤ) (n : ℕ) (ω : Ω) : ℤ :=
  symmWalk ξ x (partialJumpCount N n ω) ω

/-- Unfolded definition of `subordWalk`. -/
theorem subordWalk_def {Ω : Type*} (N : ℕ → Ω → ℕ) (ξ : ℕ → Ω → ℤˣ) (x : ℤ) (n : ℕ) (ω : Ω) :
    subordWalk N ξ x n ω = symmWalk ξ x (partialJumpCount N n ω) ω := by rfl

@[simp]
theorem subordWalk_zero {Ω : Type*} (N : ℕ → Ω → ℕ) (ξ : ℕ → Ω → ℤˣ) (x : ℤ) (ω : Ω) :
    subordWalk N ξ x 0 ω = x := by simp [subordWalk]

/-- Discrete-time Feynman expectation
`exp(λ n) * E[i^(S_n) * exp(i ∑_{j < n} V(X_{j+1})) * ψ₀(X_n)]` associated with Poisson jump
counts `N` and nearest-neighbor increments `ξ`. -/
noncomputable def discreteMolchanovSol {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℕ → Ω → ℕ) (ξ : ℕ → Ω → ℤˣ) (V : ℤ → ℝ) (lam : ℝ≥0)
    (ψ₀ : LatticeL2) (n : ℕ) (x : ℤ) : ℂ :=
  Complex.exp ((lam : ℂ) * (n : ℂ)) *
    ∫ ω, Complex.I ^ (partialJumpCount N n ω) *
      Complex.exp (Complex.I *
        ∑ j ∈ Finset.range n, (V (subordWalk N ξ x (j + 1) ω) : ℂ)) *
      ψ₀ (subordWalk N ξ x n ω) ∂P

/-- Unfolded definition of `discreteMolchanovSol`. -/
theorem discreteMolchanovSol_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℕ → Ω → ℕ) (ξ : ℕ → Ω → ℤˣ) (V : ℤ → ℝ) (lam : ℝ≥0)
    (ψ₀ : LatticeL2) (n : ℕ) (x : ℤ) :
    discreteMolchanovSol P N ξ V lam ψ₀ n x =
      Complex.exp ((lam : ℂ) * (n : ℂ)) *
        ∫ ω, Complex.I ^ (partialJumpCount N n ω) *
          Complex.exp (Complex.I *
            ∑ j ∈ Finset.range n, (V (subordWalk N ξ x (j + 1) ω) : ℂ)) *
          ψ₀ (subordWalk N ξ x n ω) ∂P := by rfl

/-! ### Canonical infinite-product conditioning and split-step theorem -/

private lemma measurable_discreteIntegrand (V : ℤ → ℝ) (ψ₀ : LatticeL2) (m : ℕ) (x : ℤ) :
    Measurable (fun p : (ℕ → ℕ) × (ℕ → ℤˣ) ↦
      Complex.I ^ (partialJumpCount (fun j q ↦ q.1 j) m p) *
        Complex.exp (Complex.I *
          ∑ j ∈ Finset.range m,
            (V (subordWalk (fun j q ↦ q.1 j) (fun j q ↦ q.2 j) x (j + 1) p) : ℂ)) *
        ψ₀ (subordWalk (fun j q ↦ q.1 j) (fun j q ↦ q.2 j) x m p)) := by
  let _ : DiscreteMeasurableSpace ℤˣ := discreteMeasurableSpace_intUnits
  have hS (k : ℕ) : Measurable (fun p : (ℕ → ℕ) × (ℕ → ℤˣ) ↦
      partialJumpCount (fun j q ↦ q.1 j) k p) :=
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_fst
  have hX (k : ℕ) : Measurable (fun p : (ℕ → ℕ) × (ℕ → ℤˣ) ↦
      subordWalk (fun j q ↦ q.1 j) (fun j q ↦ q.2 j) x k p) := by
    have heval : Measurable (fun q : ℕ × (ℕ → ℤˣ) ↦
        x + ∑ j ∈ Finset.range q.1, (q.2 j : ℤ)) :=
      measurable_from_prod_countable_right fun r ↦
        measurable_const.add (Finset.measurable_sum (Finset.range r) fun j _ ↦
          Measurable.of_discrete.comp (measurable_pi_apply j))
    exact heval.comp ((hS k).prodMk measurable_snd)
  refine Measurable.mul (Measurable.mul (Measurable.of_discrete.comp (hS m)) ?_)
    (Measurable.of_discrete.comp (hX m))
  refine Complex.measurable_exp.comp (measurable_const.mul ?_)
  exact Finset.measurable_sum _ fun j _ ↦
    (Measurable.of_discrete (f := fun y : ℤ ↦ (V y : ℂ))).comp (hX (j + 1))

private lemma discreteMolchanovSol_canonical (V : ℤ → ℝ) (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C)
    (lam : ℝ≥0) (ψ₀ : LatticeL2) (n : ℕ) :
    ∀ x : ℤ,
      discreteMolchanovSol
        ((Measure.infinitePi (fun _ : ℕ ↦ poissonMeasure lam)).prod
          (Measure.infinitePi (fun _ : ℕ ↦ symmSignMeasure)))
        (fun j p ↦ p.1 j) (fun j p ↦ p.2 j) V lam ψ₀ n x =
      (((splitStepOp V hV lam) ^ n) ψ₀) x := by
  let _ : DiscreteMeasurableSpace ℤˣ := discreteMeasurableSpace_intUnits
  let μN : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ poissonMeasure lam)
  let μξ : Measure (ℕ → ℤˣ) := Measure.infinitePi (fun _ : ℕ ↦ symmSignMeasure)
  let P₀ : Measure ((ℕ → ℕ) × (ℕ → ℤˣ)) := μN.prod μξ
  let F : ℕ → ℤ → (ℕ → ℕ) × (ℕ → ℤˣ) → ℂ := fun m y p ↦
    Complex.I ^ (partialJumpCount (fun j q ↦ q.1 j) m p) *
      Complex.exp (Complex.I *
        ∑ j ∈ Finset.range m,
          (V (subordWalk (fun j q ↦ q.1 j) (fun j q ↦ q.2 j) y (j + 1) p) : ℂ)) *
      ψ₀ (subordWalk (fun j q ↦ q.1 j) (fun j q ↦ q.2 j) y m p)
  have hF_norm (m : ℕ) (y : ℤ) (p : (ℕ → ℕ) × (ℕ → ℤˣ)) : ‖F m y p‖ ≤ ‖ψ₀‖ := by
    simp only [F, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    rw [mul_comm Complex.I, ← Complex.ofReal_sum, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_lp_apply_le ψ₀ _
  have hF_int (m : ℕ) (y : ℤ) : Integrable (F m y) P₀ :=
    Integrable.of_bound (measurable_discreteIntegrand V ψ₀ m y).aestronglyMeasurable ‖ψ₀‖
      (Filter.Eventually.of_forall (hF_norm m y))
  induction n with
  | zero =>
    intro x
    simp [discreteMolchanovSol, partialJumpCount, subordWalk, symmWalk]
  | succ n ih =>
    intro x
    have hih_int (y : ℤ) :
        ∫ r : (ℕ → ℕ) × (ℕ → ℤˣ), F n y r ∂P₀ =
          Complex.exp (-((lam : ℂ) * (n : ℂ))) * (((splitStepOp V hV lam) ^ n) ψ₀) y := by
      have h := ih y
      rw [discreteMolchanovSol] at h
      change _ = _
      rw [← h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    let g_step : ℕ → ℤ → (ℕ → ℕ) × (ℕ → ℤˣ) → ℂ := fun k y p ↦
      Complex.I ^ k * Complex.exp (Complex.I * (V y : ℂ)) * F n y p
    have hpeel (ν : ℕ → ℕ) :
        ∫ z : ℕ → ℤˣ, F (n + 1) x (ν, z) ∂μξ =
          Complex.I ^ (ν 0) *
            ∫ z₁ : ℕ → ℤˣ,
              Complex.exp (Complex.I * (V (x + ∑ i ∈ Finset.range (ν 0), (z₁ i : ℤ)) : ℂ)) *
                (∫ z₂ : ℕ → ℤˣ,
                  F n (x + ∑ i ∈ Finset.range (ν 0), (z₁ i : ℤ))
                    (fun j ↦ ν (j + 1), z₂) ∂μξ) ∂μξ := by
      let k := ν 0
      let ν' : ℕ → ℕ := fun j ↦ ν (j + 1)
      let H : (Fin k → ℤˣ) × (ℕ → ℤˣ) → ℂ := fun w ↦
        g_step k (x + ∑ i : Fin k, (w.1 i : ℤ)) (ν', w.2)
      have hH_meas : Measurable H := by
        refine measurable_from_prod_countable_right fun u ↦ ?_
        dsimp only [H, g_step]
        have h1 : Measurable (fun z₂ : ℕ → ℤˣ ↦ (ν', z₂)) :=
          measurable_const.prodMk measurable_id
        exact ((measurable_discreteIntegrand V ψ₀ n (x + ∑ i : Fin k, (u i : ℤ))).comp h1).const_mul
          (Complex.I ^ k * Complex.exp (Complex.I * (V (x + ∑ i : Fin k, (u i : ℤ)) : ℂ)))
      have hF_eq_H (z : ℕ → ℤˣ) :
          F (n + 1) x (ν, z) = H (fun i : Fin k ↦ z i, fun j ↦ z (k + j)) := by
        have hS (m : ℕ) :
            partialJumpCount (fun j (q : (ℕ → ℕ) × (ℕ → ℤˣ)) ↦ q.1 j) (m + 1) (ν, z) =
              k + partialJumpCount (fun j (q : (ℕ → ℕ) × (ℕ → ℤˣ)) ↦ q.1 j) m
                (ν', fun j ↦ z (k + j)) := by
          simp [partialJumpCount, Finset.sum_range_succ', k, ν', add_comm]
        have hX (m : ℕ) :
            subordWalk (fun j (q : (ℕ → ℕ) × (ℕ → ℤˣ)) ↦ q.1 j) (fun j q ↦ q.2 j)
                x (m + 1) (ν, z) =
              subordWalk (fun j (q : (ℕ → ℕ) × (ℕ → ℤˣ)) ↦ q.1 j) (fun j q ↦ q.2 j)
                (x + ∑ i : Fin k, (z i : ℤ)) m (ν', fun j ↦ z (k + j)) := by
          simp only [subordWalk, symmWalk, hS m, Finset.sum_range_add]
          rw [(Fin.sum_univ_eq_sum_range (fun i ↦ (z i : ℤ)) k).symm]
          omega
        simp only [F, H, g_step, hS n, hX n, pow_add, Finset.sum_range_succ']
        have hX1 : subordWalk (fun j (q : (ℕ → ℕ) × (ℕ → ℤˣ)) ↦ q.1 j) (fun j q ↦ q.2 j)
            x 1 (ν, z) = x + ∑ i : Fin k, (z i : ℤ) := by
          simpa [subordWalk, symmWalk, partialJumpCount] using hX 0
        rw [hX1]
        have hsum_eq :
            (∑ j ∈ Finset.range n,
              (V (subordWalk (fun j (q : (ℕ → ℕ) × (ℕ → ℤˣ)) ↦ q.1 j) (fun j q ↦ q.2 j)
                  x (j + 1 + 1) (ν, z)) : ℂ)) =
            ∑ j ∈ Finset.range n,
              (V (subordWalk (fun j (q : (ℕ → ℕ) × (ℕ → ℤˣ)) ↦ q.1 j) (fun j q ↦ q.2 j)
                  (x + ∑ i : Fin k, (z i : ℤ)) (j + 1) (ν', fun j ↦ z (k + j))) : ℂ) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hX (j + 1)]
        rw [hsum_eq, mul_add, Complex.exp_add]
        ring
      have hmap_m : Measurable (fun z : ℕ → ℤˣ ↦ (fun i : Fin k ↦ z i, fun j ↦ z (k + j))) :=
        (measurable_pi_iff.mpr fun (i : Fin k) ↦ measurable_pi_apply (i : ℕ)).prodMk
          (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (k + j))
      simp_rw [hF_eq_H]
      rw [← integral_map hmap_m.aemeasurable hH_meas.aestronglyMeasurable,
        infinitePi_map_prefix_suffix k]
      have hH_int : Integrable H ((μξ.map (fun z : ℕ → ℤˣ ↦ fun i : Fin k ↦ z i)).prod μξ) :=
        Integrable.of_bound hH_meas.aestronglyMeasurable ‖ψ₀‖
          (Filter.Eventually.of_forall fun w ↦ by
            simp only [H, g_step, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
            rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
            exact hF_norm n _ _)
      rw [integral_prod _ hH_int,
        integral_map
          (measurable_pi_iff.mpr fun (i : Fin k) ↦ measurable_pi_apply (i : ℕ)).aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z₁ ↦ ?_)
      simp only [H, g_step, Fin.sum_univ_eq_sum_range (fun i ↦ (z₁ i : ℤ)) k]
      rw [integral_const_mul, mul_assoc]
    let K : ℕ × (ℕ → ℕ) → ℂ := fun q ↦
      Complex.I ^ q.1 *
        ∫ z₁ : ℕ → ℤˣ,
          Complex.exp (Complex.I * (V (x + ∑ i ∈ Finset.range q.1, (z₁ i : ℤ)) : ℂ)) *
            (∫ z₂ : ℕ → ℤˣ,
              F n (x + ∑ i ∈ Finset.range q.1, (z₁ i : ℤ)) (q.2, z₂) ∂μξ) ∂μξ
    have hK_slice_sm (k : ℕ) :
        StronglyMeasurable (fun p : (ℕ → ℕ) × (ℕ → ℤˣ) ↦
          Complex.exp (Complex.I * (V (x + ∑ i ∈ Finset.range k, (p.2 i : ℤ)) : ℂ)) *
            (∫ z₂ : ℕ → ℤˣ,
              F n (x + ∑ i ∈ Finset.range k, (p.2 i : ℤ)) (p.1, z₂) ∂μξ)) := by
      have harg_m : Measurable (fun p : (ℕ → ℕ) × (ℕ → ℤˣ) ↦
          (fun i : Fin k ↦ p.2 i, p.1)) :=
        (measurable_pi_iff.mpr fun (i : Fin k) ↦
          (measurable_pi_apply (i : ℕ)).comp measurable_snd).prodMk measurable_fst
      have hslice : Measurable (fun q : (Fin k → ℤˣ) × (ℕ → ℕ) ↦
          Complex.exp (Complex.I * (V (x + ∑ i : Fin k, (q.1 i : ℤ)) : ℂ)) *
            (∫ z₂ : ℕ → ℤˣ,
              F n (x + ∑ i : Fin k, (q.1 i : ℤ)) (q.2, z₂) ∂μξ)) := by
        refine measurable_from_prod_countable_right fun u ↦ ?_
        dsimp only
        have hF_sm : StronglyMeasurable (fun r : (ℕ → ℕ) × (ℕ → ℤˣ) ↦
            F n (x + ∑ i : Fin k, (u i : ℤ)) r) :=
          (measurable_discreteIntegrand V ψ₀ n _).stronglyMeasurable
        exact (hF_sm.integral_prod_right' (ν := μξ)).measurable.const_mul
          (Complex.exp (Complex.I * (V (x + ∑ i : Fin k, (u i : ℤ)) : ℂ)))
      have heq_fn : (fun p : (ℕ → ℕ) × (ℕ → ℤˣ) ↦
          Complex.exp (Complex.I * (V (x + ∑ i ∈ Finset.range k, (p.2 i : ℤ)) : ℂ)) *
            (∫ z₂ : ℕ → ℤˣ,
              F n (x + ∑ i ∈ Finset.range k, (p.2 i : ℤ)) (p.1, z₂) ∂μξ)) =
          (fun q : (Fin k → ℤˣ) × (ℕ → ℕ) ↦
            Complex.exp (Complex.I * (V (x + ∑ i : Fin k, (q.1 i : ℤ)) : ℂ)) *
              (∫ z₂ : ℕ → ℤˣ,
                F n (x + ∑ i : Fin k, (q.1 i : ℤ)) (q.2, z₂) ∂μξ)) ∘
            (fun p : (ℕ → ℕ) × (ℕ → ℤˣ) ↦ (fun i : Fin k ↦ p.2 i, p.1)) := by
        ext p
        simp [Fin.sum_univ_eq_sum_range (fun i ↦ (p.2 i : ℤ)) k]
      rw [heq_fn]
      exact (hslice.comp harg_m).stronglyMeasurable
    have hK_meas : Measurable K := by
      refine measurable_from_prod_countable_right fun k ↦ ?_
      dsimp only [K]
      exact ((hK_slice_sm k).integral_prod_right' (ν := μξ)).measurable.const_mul (Complex.I ^ k)
    have hK_int : Integrable K ((poissonMeasure lam).prod μN) := by
      refine Integrable.of_bound hK_meas.aestronglyMeasurable ‖ψ₀‖
        (Filter.Eventually.of_forall fun q ↦ ?_)
      simp only [K, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc
        ∫ z₁ : ℕ → ℤˣ, ‖_‖ ∂μξ ≤ ∫ _ : ℕ → ℤˣ, ‖ψ₀‖ ∂μξ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun z₁ ↦ ?_)
          dsimp only
          rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
          refine (norm_integral_le_integral_norm _).trans ?_
          calc
            ∫ z₂ : ℕ → ℤˣ, ‖_‖ ∂μξ ≤ ∫ _ : ℕ → ℤˣ, ‖ψ₀‖ ∂μξ :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                (integrable_const _) (Filter.Eventually.of_forall fun z₂ ↦ hF_norm n _ _)
            _ = ‖ψ₀‖ := by simp [μξ]
        _ = ‖ψ₀‖ := by simp [μξ]
    rw [discreteMolchanovSol]
    change Complex.exp ((lam : ℂ) * ((n + 1 : ℕ) : ℂ)) * ∫ p, F (n + 1) x p ∂P₀ = _
    rw [integral_prod _ (hF_int (n + 1) x)]
    simp_rw [hpeel]
    have hshiftN_m : Measurable (fun ν : ℕ → ℕ ↦ (ν 0, fun j ↦ ν (j + 1))) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j + 1))
    change Complex.exp ((lam : ℂ) * ((n + 1 : ℕ) : ℂ)) *
        ∫ ν : ℕ → ℕ, K (ν 0, fun j ↦ ν (j + 1)) ∂μN = _
    rw [← integral_map hshiftN_m.aemeasurable hK_meas.aestronglyMeasurable,
      infinitePi_map_head_tail (poissonMeasure lam), integral_prod _ hK_int]
    let ψ_n : LatticeL2 := phaseOp V (((splitStepOp V hV lam) ^ n) ψ₀)
    have hstep_k (k : ℕ) :
        ∫ ν' : ℕ → ℕ, K (k, ν') ∂μN =
          Complex.I ^ k * Complex.exp (-((lam : ℂ) * (n : ℂ))) *
            ∫ z₁ : ℕ → ℤˣ, ψ_n (x + ∑ i ∈ Finset.range k, (z₁ i : ℤ)) ∂μξ := by
      simp only [K]
      rw [integral_const_mul]
      have hJ_int : Integrable (fun p : (ℕ → ℕ) × (ℕ → ℤˣ) ↦
          Complex.exp (Complex.I * (V (x + ∑ i ∈ Finset.range k, (p.2 i : ℤ)) : ℂ)) *
            (∫ z₂ : ℕ → ℤˣ, F n (x + ∑ i ∈ Finset.range k, (p.2 i : ℤ)) (p.1, z₂) ∂μξ))
          (μN.prod μξ) :=
        Integrable.of_bound (hK_slice_sm k).aestronglyMeasurable ‖ψ₀‖
          (Filter.Eventually.of_forall fun p ↦ by
            rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
            refine (norm_integral_le_integral_norm _).trans ?_
            calc
              ∫ z₂ : ℕ → ℤˣ, ‖_‖ ∂μξ ≤ ∫ _ : ℕ → ℤˣ, ‖ψ₀‖ ∂μξ :=
                integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                  (integrable_const _) (Filter.Eventually.of_forall fun z₂ ↦ hF_norm n _ _)
              _ = ‖ψ₀‖ := by simp [μξ])
      rw [integral_integral_swap hJ_int]
      have hinner_z₁ (z₁ : ℕ → ℤˣ) :
          ∫ ν' : ℕ → ℕ,
              Complex.exp (Complex.I * (V (x + ∑ i ∈ Finset.range k, (z₁ i : ℤ)) : ℂ)) *
                (∫ z₂ : ℕ → ℤˣ,
                  F n (x + ∑ i ∈ Finset.range k, (z₁ i : ℤ)) (ν', z₂) ∂μξ) ∂μN =
            Complex.exp (-((lam : ℂ) * (n : ℂ))) *
              ψ_n (x + ∑ i ∈ Finset.range k, (z₁ i : ℤ)) := by
        rw [integral_const_mul, ← integral_prod _ (hF_int n _), hih_int]
        simp only [ψ_n, phaseOp_apply]
        ring
      simp_rw [hinner_z₁]
      rw [integral_const_mul, mul_assoc]
    simp_rw [hstep_k]
    have hprod_meas : Measurable (fun p : ℕ × (ℕ → ℤˣ) ↦
        Complex.I ^ p.1 * ψ_n (x + ∑ i ∈ Finset.range p.1, (p.2 i : ℤ))) := by
      refine measurable_from_prod_countable_right fun k ↦ ?_
      dsimp only
      refine ((Measurable.of_discrete (f := ⇑ψ_n)).comp ?_).const_mul (Complex.I ^ k)
      exact measurable_const.add (Finset.measurable_sum (Finset.range k) fun i _ ↦
        Measurable.of_discrete.comp (measurable_pi_apply i))
    have hprod_int : Integrable (fun p : ℕ × (ℕ → ℤˣ) ↦
        Complex.I ^ p.1 * ψ_n (x + ∑ i ∈ Finset.range p.1, (p.2 i : ℤ)))
        ((poissonMeasure lam).prod μξ) :=
      Integrable.of_bound hprod_meas.aestronglyMeasurable ‖ψ_n‖
        (Filter.Eventually.of_forall fun p ↦ by
          simp only [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
          exact norm_lp_apply_le ψ_n _)
    have hrew_prod :
        ∫ k : ℕ, Complex.I ^ k * Complex.exp (-((lam : ℂ) * (n : ℂ))) *
            ∫ z₁ : ℕ → ℤˣ, ψ_n (x + ∑ i ∈ Finset.range k, (z₁ i : ℤ)) ∂μξ
          ∂poissonMeasure lam =
        Complex.exp (-((lam : ℂ) * (n : ℂ))) *
          ∫ p : ℕ × (ℕ → ℤˣ), Complex.I ^ p.1 * ψ_n (x + ∑ i ∈ Finset.range p.1, (p.2 i : ℤ))
            ∂((poissonMeasure lam).prod μξ) := by
      rw [integral_prod _ hprod_int, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
      dsimp only
      rw [integral_const_mul]
      ring
    rw [hrew_prod]
    have hfactor :
        Complex.exp ((lam : ℂ) * ((n + 1 : ℕ) : ℂ)) *
          (Complex.exp (-((lam : ℂ) * (n : ℂ))) *
            ∫ p : ℕ × (ℕ → ℤˣ), Complex.I ^ p.1 * ψ_n (x + ∑ i ∈ Finset.range p.1, (p.2 i : ℤ))
              ∂((poissonMeasure lam).prod μξ)) =
        Complex.exp (lam : ℂ) *
          ∫ p : ℕ × (ℕ → ℤˣ), Complex.I ^ p.1 * ψ_n (x + ∑ i ∈ Finset.range p.1, (p.2 i : ℤ))
            ∂((poissonMeasure lam).prod μξ) := by
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hfactor, integral_poisson_symmWalk_canonical lam ψ_n x, pow_succ']
    change (NormedSpace.exp ((Complex.I * (lam : ℂ)) • nnTransitionOp) ψ_n) x =
      (splitStepOp V hV lam (((splitStepOp V hV lam) ^ n) ψ₀)) x
    rw [← splitStepOp_apply_phaseOp V hV lam]

/-- Discrete-time split-step Feynman formula: for i.i.d. `Poisson(λ)` jump counts `N` and an
independent i.i.d. symmetric `±1` step sequence `ξ`, `discreteMolchanovSol` equals the `n`-th
iterate of `splitStepOp V hV lam = exp(i λ M) * exp(i V)` applied to `ψ₀`. -/
theorem discreteMolchanovSol_eq_splitStep_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ → Ω → ℕ} {ξ : ℕ → Ω → ℤˣ} {V : ℤ → ℝ} {lam : ℝ≥0}
    (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C)
    (hN_meas : ∀ j, Measurable (N j))
    (hξ_meas : ∀ j, Measurable (ξ j))
    (hN_indep : iIndepFun N P)
    (hN_law : ∀ j, HasLaw (N j) (poissonMeasure lam) P)
    (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ j, HasLaw (ξ j) symmSignMeasure P)
    (hNξ : IndepFun (fun ω j ↦ N j ω) (fun ω j ↦ ξ j ω) P)
    (ψ₀ : LatticeL2) (n : ℕ) (x : ℤ) :
    discreteMolchanovSol P N ξ V lam ψ₀ n x =
      (((splitStepOp V hV lam) ^ n) ψ₀) x := by
  let _ : DiscreteMeasurableSpace ℤˣ := discreteMeasurableSpace_intUnits
  let μN : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ poissonMeasure lam)
  let μξ : Measure (ℕ → ℤˣ) := Measure.infinitePi (fun _ : ℕ ↦ symmSignMeasure)
  let Φ : Ω → (ℕ → ℕ) × (ℕ → ℤˣ) := fun ω ↦ (fun j ↦ N j ω, fun j ↦ ξ j ω)
  have hΦ_meas : Measurable Φ :=
    (measurable_pi_iff.mpr hN_meas).prodMk (measurable_pi_iff.mpr hξ_meas)
  have hN_map : P.map (fun ω j ↦ N j ω) = μN := by
    rw [hN_indep.map_fun_eq_infinitePi_map hN_meas]
    exact congrArg Measure.infinitePi (funext fun j ↦ (hN_law j).map_eq)
  have hξ_map : P.map (fun ω j ↦ ξ j ω) = μξ := by
    rw [hξ_indep.map_fun_eq_infinitePi_map hξ_meas]
    exact congrArg Measure.infinitePi (funext fun j ↦ (hξ_law j).map_eq)
  have hΦ_map : P.map Φ = μN.prod μξ := by
    rw [hNξ.map_prod_eq_prod_map_map (measurable_pi_iff.mpr hN_meas).aemeasurable
      (measurable_pi_iff.mpr hξ_meas).aemeasurable, hN_map, hξ_map]
  have hcomp : discreteMolchanovSol P N ξ V lam ψ₀ n x =
      discreteMolchanovSol (μN.prod μξ) (fun j p ↦ p.1 j) (fun j p ↦ p.2 j) V lam ψ₀ n x := by
    rw [discreteMolchanovSol, discreteMolchanovSol]
    congr 1
    exact (integral_map hΦ_meas.aemeasurable
      (measurable_discreteIntegrand V ψ₀ n x).aestronglyMeasurable).symm.trans
      (by rw [hΦ_map])
  rw [hcomp, discreteMolchanovSol_canonical V hV lam ψ₀ n x]

/-- When `V` is constant, `nnTransitionOp` and `potentialOp V hV` commute, so
`discreteMolchanovSol` coincides with `(combinedExpOp V hV lam) ^ n` applied to `ψ₀`. -/
theorem discreteMolchanovSol_eq_combined_exp_of_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ → Ω → ℕ} {ξ : ℕ → Ω → ℤˣ} {V : ℤ → ℝ} {c : ℝ} {lam : ℝ≥0}
    (hc : ∀ x : ℤ, V x = c)
    (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C)
    (hN_meas : ∀ j, Measurable (N j))
    (hξ_meas : ∀ j, Measurable (ξ j))
    (hN_indep : iIndepFun N P)
    (hN_law : ∀ j, HasLaw (N j) (poissonMeasure lam) P)
    (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ j, HasLaw (ξ j) symmSignMeasure P)
    (hNξ : IndepFun (fun ω j ↦ N j ω) (fun ω j ↦ ξ j ω) P)
    (ψ₀ : LatticeL2) (n : ℕ) (x : ℤ) :
    discreteMolchanovSol P N ξ V lam ψ₀ n x =
      (((combinedExpOp V hV lam) ^ n) ψ₀) x := by
  rw [discreteMolchanovSol_eq_splitStep_pow hV hN_meas hξ_meas hN_indep hN_law hξ_indep hξ_law
    hNξ ψ₀ n x, splitStepOp_eq_combinedExpOp_of_const hc hV lam]

/-! ### Non-commutativity counterexample for non-constant potentials -/

/-- Bounded non-constant potential taking value `1 / 10` at `x = 1` and `0` elsewhere. -/
noncomputable def counterexamplePotential (x : ℤ) : ℝ :=
  if x = 1 then (1 / 10 : ℝ) else 0

/-- Unfolded definition of `counterexamplePotential`. -/
theorem counterexamplePotential_def (x : ℤ) :
    counterexamplePotential x = if x = 1 then (1 / 10 : ℝ) else 0 := by rfl

/-- Uniform bound `|counterexamplePotential x| ≤ 1 / 10`. -/
theorem counterexamplePotential_bdd : ∃ C : ℝ, ∀ x : ℤ, |counterexamplePotential x| ≤ C := by
  refine ⟨1 / 10, fun x ↦ ?_⟩
  rw [counterexamplePotential_def]
  split_ifs <;> norm_num

private lemma nnTransitionOp_pow_single_parity (k : ℕ) :
    ∀ x : ℤ, ((nnTransitionOp ^ k) (latticeBasisVec 0) x).im = 0 ∧
      (Even k → Odd x → (nnTransitionOp ^ k) (latticeBasisVec 0) x = 0) ∧
      (Odd k → Even x → (nnTransitionOp ^ k) (latticeBasisVec 0) x = 0) := by
  induction k with
  | zero =>
    intro x
    refine ⟨?_, ?_, ?_⟩
    · by_cases hx : x = 0
      · subst hx; simp
      · simp [latticeBasisVec_apply_of_ne hx]
    · intro _ hx
      have hne : x ≠ 0 := by rintro rfl; simp at hx
      simp [latticeBasisVec_apply_of_ne hne]
    · intro hk; simp at hk
  | succ k ih =>
    intro x
    have hstep :
        (nnTransitionOp ^ (k + 1)) (latticeBasisVec 0) x =
          (1 / 2 : ℂ) * ((nnTransitionOp ^ k) (latticeBasisVec 0) (x - 1) +
            (nnTransitionOp ^ k) (latticeBasisVec 0) (x + 1)) := by
      rw [pow_succ']
      exact nnTransitionOp_apply _ x
    rw [hstep]
    refine ⟨?_, ?_, ?_⟩
    · simp [Complex.mul_im, (ih (x - 1)).1, (ih (x + 1)).1]
    · intro hk hx
      have hk_odd : Odd k := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hk)
      rw [(ih (x - 1)).2.2 hk_odd (hx.sub_odd odd_one),
        (ih (x + 1)).2.2 hk_odd (hx.add_odd odd_one), add_zero, mul_zero]
    · intro hk hx
      have hk_even : Even k := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hk)
      rw [(ih (x - 1)).2.1 hk_even (hx.sub_odd odd_one),
        (ih (x + 1)).2.1 hk_even (hx.add_odd odd_one), add_zero, mul_zero]

private lemma splitStepOp_counterexample_re :
    (splitStepOp counterexamplePotential counterexamplePotential_bdd (1 / 10)
        (latticeBasisVec 0) 1).re = 0 := by
  have hphase : phaseOp counterexamplePotential (latticeBasisVec 0) = latticeBasisVec 0 := by
    ext x
    rw [phaseOp_apply]
    by_cases hx : x = 0
    · subst hx; simp [counterexamplePotential]
    · simp [latticeBasisVec_apply_of_ne hx]
  rw [splitStepOp_apply_phaseOp, hphase]
  have hsum := (hasSum_exp_apply ((Complex.I * ((1 / 10 : ℝ) : ℂ)) • nnTransitionOp)
    (latticeBasisVec 0) 1).map Complex.reCLM Complex.reCLM.continuous
  have hzero : ∀ k : ℕ,
      (((k.factorial : ℂ)⁻¹) *
        ((((Complex.I * ((1 / 10 : ℝ) : ℂ)) • nnTransitionOp) ^ k)
          (latticeBasisVec 0) 1)).re = 0 := by
    intro k
    rw [smul_pow]
    have hsm : ((((Complex.I * ((1 / 10 : ℝ) : ℂ)) ^ k) • (nnTransitionOp ^ k))
        (latticeBasisVec 0) 1) =
        (Complex.I ^ k * ((1 / 10 : ℝ) : ℂ) ^ k) *
          ((nnTransitionOp ^ k) (latticeBasisVec 0) 1) := by
      change ((Complex.I * ((1 / 10 : ℝ) : ℂ)) ^ k) *
        ((nnTransitionOp ^ k) (latticeBasisVec 0) 1) = _
      rw [mul_pow]
    rw [hsm]
    rcases Nat.even_or_odd k with hk | ⟨m, rfl⟩
    · simp [(nnTransitionOp_pow_single_parity k 1).2.1 hk odd_one]
    · have him := (nnTransitionOp_pow_single_parity (2 * m + 1) 1).1
      have hIp : Complex.I ^ (2 * m + 1) = ((-1 : ℝ) ^ m : ℂ) * Complex.I := by
        rw [pow_succ, pow_mul, Complex.I_sq]; norm_cast
      have hz : (nnTransitionOp ^ (2 * m + 1)) (latticeBasisVec 0) 1 =
          (((nnTransitionOp ^ (2 * m + 1)) (latticeBasisVec 0) 1).re : ℂ) :=
        Complex.ext rfl (by simpa using him)
      rw [hIp, hz]
      set a : ℝ := ((2 * m + 1).factorial : ℝ)⁻¹ * (-1 : ℝ) ^ m * (1 / 10 : ℝ) ^ (2 * m + 1) *
        ((nnTransitionOp ^ (2 * m + 1)) (latticeBasisVec 0) 1).re
      have heq :
          (((2 * m + 1).factorial : ℂ)⁻¹ *
            ((((-1 : ℝ) ^ m : ℂ) * Complex.I * ((1 / 10 : ℝ) : ℂ) ^ (2 * m + 1)) *
              ((((nnTransitionOp ^ (2 * m + 1)) (latticeBasisVec 0) 1).re : ℝ) : ℂ))) =
          (a : ℂ) * Complex.I := by
        simp only [a]; push_cast; ring
      rw [heq]; simp
  exact (hsum.congr_fun fun k ↦ by simpa [Complex.reCLM_apply] using hzero k).unique hasSum_zero

private lemma combinedExpOp_counterexample_re_lt_zero :
    (combinedExpOp counterexamplePotential counterexamplePotential_bdd (1 / 10)
        (latticeBasisVec 0) 1).re < 0 := by
  let V := counterexamplePotential
  let hV := counterexamplePotential_bdd
  let H : LatticeL2 →L[ℂ] LatticeL2 := schrodingerHamiltonian V hV (1 / 10)
  let A : LatticeL2 →L[ℂ] LatticeL2 := Complex.I • H
  let δ₀ : LatticeL2 := latticeBasisVec 0
  have hH_norm : ‖H‖ ≤ 1 / 5 := by
    dsimp only [H]
    rw [schrodingerHamiltonian_def]
    have h1 : ‖((1 / 10 : ℝ) : ℂ) • nnTransitionOp‖ ≤ 1 / 10 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      linarith [norm_nnTransitionOp_le]
    have h2 : ‖potentialOp V hV‖ ≤ 1 / 10 :=
      norm_potentialOp_le V hV (by norm_num) (fun x ↦ by
        dsimp only [V]; rw [counterexamplePotential_def]; split_ifs <;> norm_num)
    exact (norm_add_le _ _).trans (by linarith)
  have hA_norm : ‖A‖ ≤ 1 / 5 := by
    rw [show A = Complex.I • H from rfl, norm_smul, Complex.norm_I, one_mul]; exact hH_norm
  have hδ₀_norm : ‖δ₀‖ = 1 := norm_latticeBasisVec 0
  have hH1 (x : ℤ) :
      H δ₀ x = (1 / 20 : ℂ) * (δ₀ (x - 1) + δ₀ (x + 1)) + (V x : ℂ) * δ₀ x := by
    dsimp only [H]; rw [schrodingerHamiltonian_apply]; push_cast; ring
  have hHδ₀_1 : H δ₀ 1 = (1 / 20 : ℂ) := by
    rw [hH1 1]; dsimp only [δ₀]
    rw [show (1 : ℤ) - 1 = 0 by omega, latticeBasisVec_apply_self,
      latticeBasisVec_apply_of_ne (by omega : (1 : ℤ) + 1 ≠ 0),
      latticeBasisVec_apply_of_ne (by omega : (1 : ℤ) ≠ 0)]; ring
  have hHδ₀_0 : H δ₀ 0 = 0 := by
    rw [hH1 0]; dsimp only [δ₀]
    rw [latticeBasisVec_apply_of_ne (by omega : (0 : ℤ) - 1 ≠ 0),
      latticeBasisVec_apply_of_ne (by omega : (0 : ℤ) + 1 ≠ 0)]; simp [V, counterexamplePotential]
  have hHδ₀_2 : H δ₀ 2 = 0 := by
    rw [hH1 2]; dsimp only [δ₀]
    rw [latticeBasisVec_apply_of_ne (by omega : (2 : ℤ) - 1 ≠ 0),
      latticeBasisVec_apply_of_ne (by omega : (2 : ℤ) + 1 ≠ 0),
      latticeBasisVec_apply_of_ne (by omega : (2 : ℤ) ≠ 0)]; simp
  have hH2δ₀_1 : (H ^ 2) δ₀ 1 = (1 / 200 : ℂ) := by
    rw [sq]; change H (H δ₀) 1 = _; dsimp only [H]; rw [schrodingerHamiltonian_apply]
    change (((1 / 10 : ℝ) : ℂ) * ((1 / 2 : ℂ) * (H δ₀ (1 - 1) + H δ₀ (1 + 1))) +
        (V 1 : ℂ) * H δ₀ 1) = _
    rw [show (1 : ℤ) - 1 = 0 by omega, show (1 : ℤ) + 1 = 2 by omega, hHδ₀_0, hHδ₀_2, hHδ₀_1]
    simp [V, counterexamplePotential]; norm_num
  have hsum := hasSum_exp_apply A δ₀ 1
  have hsplit := hsum.summable.sum_add_tsum_nat_add 3
  rw [hsum.tsum_eq] at hsplit
  have hhead :
      ∑ k ∈ Finset.range 3, ((k.factorial : ℂ)⁻¹) * ((A ^ k) δ₀ 1) =
        Complex.I * (1 / 20 : ℂ) + (-1 / 400 : ℂ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (((0 : ℕ).factorial : ℂ)⁻¹) * ((A ^ 0) δ₀ 1) = 0 := by simp [δ₀]
    have h1 : (((1 : ℕ).factorial : ℂ)⁻¹) * ((A ^ 1) δ₀ 1) = Complex.I * (1 / 20 : ℂ) := by
      simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, pow_one, A]
      change Complex.I * H δ₀ 1 = _
      rw [hHδ₀_1]
    have h2 : (((2 : ℕ).factorial : ℂ)⁻¹) * ((A ^ 2) δ₀ 1) = (-1 / 400 : ℂ) := by
      have hA2 : (A ^ 2) δ₀ 1 = -(H ^ 2) δ₀ 1 := by
        dsimp only [A]
        rw [smul_pow, Complex.I_sq, neg_one_smul]
        rfl
      rw [hA2, hH2δ₀_1]; norm_num
    rw [h0, h1, h2, zero_add]
  have htail_bound :
      ‖∑' k : ℕ, (((k + 3).factorial : ℂ)⁻¹) * ((A ^ (k + 3)) δ₀ 1)‖ ≤ 1 / 600 := by
    have hdom_sum : Summable (fun k : ℕ ↦ (1 / 750 : ℝ) * (1 / 5 : ℝ) ^ k) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).summable.mul_left _
    have hterm_le (k : ℕ) :
        ‖(((k + 3).factorial : ℂ)⁻¹) * ((A ^ (k + 3)) δ₀ 1)‖ ≤
          (1 / 750 : ℝ) * (1 / 5 : ℝ) ^ k := by
      have hfac : (6 : ℝ) ≤ ((k + 3).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega : 3 ≤ k + 3)
      have hA_pow : ‖((A ^ (k + 3)) δ₀ 1)‖ ≤ (1 / 5 : ℝ) ^ (k + 3) := by
        calc
          ‖((A ^ (k + 3)) δ₀ 1)‖ ≤ ‖(A ^ (k + 3)) δ₀‖ := norm_lp_apply_le _ 1
          _ ≤ ‖A ^ (k + 3)‖ * ‖δ₀‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖A‖ ^ (k + 3) * 1 := by
            rw [hδ₀_norm]; gcongr; exact norm_pow_le' A (by omega : 0 < k + 3)
          _ ≤ (1 / 5 : ℝ) ^ (k + 3) := by
            rw [mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) hA_norm _
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc
        ((k + 3).factorial : ℝ)⁻¹ * ‖((A ^ (k + 3)) δ₀ 1)‖
            ≤ (6 : ℝ)⁻¹ * (1 / 5 : ℝ) ^ (k + 3) :=
          mul_le_mul (inv_anti₀ (by norm_num) hfac) hA_pow (norm_nonneg _) (by positivity)
        _ = (1 / 750 : ℝ) * (1 / 5 : ℝ) ^ k := by rw [pow_add]; ring
    have hnorm_sum :
        Summable (fun k : ℕ ↦ ‖(((k + 3).factorial : ℂ)⁻¹) * ((A ^ (k + 3)) δ₀ 1)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdom_sum
    calc
      ‖∑' k : ℕ, (((k + 3).factorial : ℂ)⁻¹) * ((A ^ (k + 3)) δ₀ 1)‖
          ≤ ∑' k : ℕ, ‖(((k + 3).factorial : ℂ)⁻¹) * ((A ^ (k + 3)) δ₀ 1)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, (1 / 750 : ℝ) * (1 / 5 : ℝ) ^ k :=
        hnorm_sum.tsum_le_tsum hterm_le hdom_sum
      _ = (1 / 750 : ℝ) * (1 - (1 / 5 : ℝ))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = 1 / 600 := by norm_num
  have hre_tail :
      (∑' k : ℕ, (((k + 3).factorial : ℂ)⁻¹) * ((A ^ (k + 3)) δ₀ 1)).re ≤ 1 / 600 :=
    (Complex.re_le_norm _).trans htail_bound
  have hcomb :
      (combinedExpOp counterexamplePotential counterexamplePotential_bdd (1 / 10) δ₀ 1).re =
        (-1 / 400 : ℝ) +
          (∑' k : ℕ, (((k + 3).factorial : ℂ)⁻¹) * ((A ^ (k + 3)) δ₀ 1)).re := by
    rw [combinedExpOp_def, ← schrodingerHamiltonian_def]
    change (NormedSpace.exp A δ₀ 1).re = _
    rw [← hsplit, hhead, Complex.add_re, Complex.add_re]
    norm_num
  linarith

/-- Non-commutativity counterexample for operators: for `V = counterexamplePotential` and
`λ = 1 / 10`, `splitStepOp` differs from `combinedExpOp`. -/
theorem splitStep_ne_combined_exp :
    splitStepOp counterexamplePotential counterexamplePotential_bdd (1 / 10) ≠
      combinedExpOp counterexamplePotential counterexamplePotential_bdd (1 / 10) := by
  intro h
  have hre := congrArg
    (fun T : LatticeL2 →L[ℂ] LatticeL2 ↦ (T (latticeBasisVec 0) 1).re) h
  rw [splitStepOp_counterexample_re] at hre
  exact (ne_of_lt combinedExpOp_counterexample_re_lt_zero) hre.symm

/-- Non-commutativity counterexample for the discrete Feynman expectation: for any driving
processes `(N, ξ)` at rate `λ = 1 / 10`, the step-1 expectation for `counterexamplePotential` and
`ψ₀ = latticeBasisVec 0` at `x = 1` differs from
`(combinedExpOp V hV (1 / 10) (latticeBasisVec 0)) 1`. -/
theorem discreteMolchanovSol_ne_combined_exp_counterexample {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ → Ω → ℕ} {ξ : ℕ → Ω → ℤˣ}
    (hN_meas : ∀ j, Measurable (N j))
    (hξ_meas : ∀ j, Measurable (ξ j))
    (hN_indep : iIndepFun N P)
    (hN_law : ∀ j, HasLaw (N j) (poissonMeasure (1 / 10 : ℝ≥0)) P)
    (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ j, HasLaw (ξ j) symmSignMeasure P)
    (hNξ : IndepFun (fun ω j ↦ N j ω) (fun ω j ↦ ξ j ω) P) :
    discreteMolchanovSol P N ξ counterexamplePotential (1 / 10 : ℝ≥0)
        (latticeBasisVec 0) 1 1 ≠
      combinedExpOp counterexamplePotential counterexamplePotential_bdd (1 / 10)
        (latticeBasisVec 0) 1 := by
  rw [discreteMolchanovSol_eq_splitStep_pow counterexamplePotential_bdd hN_meas hξ_meas hN_indep
    hN_law hξ_indep hξ_law hNξ, pow_one]
  intro h
  have hre := congrArg Complex.re h
  have hcast : ((1 / 10 : ℝ≥0) : ℝ) = (1 / 10 : ℝ) := by norm_num
  rw [hcast, splitStepOp_counterexample_re] at hre
  exact (ne_of_lt combinedExpOp_counterexample_re_lt_zero) hre.symm

/-! ### Canonical non-vacuity witness -/

/-- For every rate `lam : ℝ≥0`, the product of infinite-product measures
`(Measure.infinitePi poissonMeasure) × (Measure.infinitePi symmSignMeasure)` jointly realizes
independent `Poisson(lam)` jump counts `N` and independent symmetric `±1` increments `ξ`. -/
theorem exists_discrete_molchanov_process (lam : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : ℕ → Ω → ℕ) (ξ : ℕ → Ω → ℤˣ),
      (∀ j, Measurable (N j)) ∧
      (∀ j, Measurable (ξ j)) ∧
      iIndepFun N P ∧
      (∀ j, HasLaw (N j) (poissonMeasure lam) P) ∧
      iIndepFun ξ P ∧
      (∀ j, HasLaw (ξ j) symmSignMeasure P) ∧
      IndepFun (fun ω j ↦ N j ω) (fun ω j ↦ ξ j ω) P := by
  let μN : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ poissonMeasure lam)
  let μξ : Measure (ℕ → ℤˣ) := Measure.infinitePi (fun _ : ℕ ↦ symmSignMeasure)
  let P : Measure ((ℕ → ℕ) × (ℕ → ℤˣ)) := μN.prod μξ
  let N : ℕ → (ℕ → ℕ) × (ℕ → ℤˣ) → ℕ := fun j ω ↦ ω.1 j
  let ξ : ℕ → (ℕ → ℕ) × (ℕ → ℤˣ) → ℤˣ := fun j ω ↦ ω.2 j
  have hN_meas : ∀ j, Measurable (N j) := fun j ↦ (measurable_pi_apply j).comp measurable_fst
  have hξ_meas : ∀ j, Measurable (ξ j) := fun j ↦ (measurable_pi_apply j).comp measurable_snd
  have hfst : MeasurePreserving Prod.fst P μN := MeasureTheory.measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd P μξ := MeasureTheory.measurePreserving_snd
  have hN_law : ∀ j, HasLaw (N j) (poissonMeasure lam) P := fun j ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ poissonMeasure lam) j).comp hfst).hasLaw
  have hξ_law : ∀ j, HasLaw (ξ j) symmSignMeasure P := fun j ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ symmSignMeasure) j).comp hsnd).hasLaw
  have hN_indep : iIndepFun N P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hN_meas]
    have hf : (fun ω : (ℕ → ℕ) × (ℕ → ℤˣ) ↦ fun j ↦ N j ω) = Prod.fst := rfl
    rw [hf, hfst.map_eq]
    exact congrArg Measure.infinitePi (funext fun j ↦ (hN_law j).map_eq.symm)
  have hξ_indep : iIndepFun ξ P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hξ_meas]
    have hf : (fun ω : (ℕ → ℕ) × (ℕ → ℤˣ) ↦ fun j ↦ ξ j ω) = Prod.snd := rfl
    rw [hf, hsnd.map_eq]
    exact congrArg Measure.infinitePi (funext fun j ↦ (hξ_law j).map_eq.symm)
  refine ⟨(ℕ → ℕ) × (ℕ → ℤˣ), inferInstance, P, inferInstance, N, ξ,
    hN_meas, hξ_meas, hN_indep, hN_law, hξ_indep, hξ_law, ?_⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
  have hid : (fun ω : (ℕ → ℕ) × (ℕ → ℤˣ) ↦ (ω.1, ω.2)) = id := rfl
  rw [hid, Measure.map_id, hfst.map_eq, hsnd.map_eq]

end Papers.arxiv_2510_12038

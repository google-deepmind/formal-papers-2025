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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Probability.Independence.InfinitePi

/-!
# Lattice Hilbert-Space Operators for Nearest-Neighbor Split-Step and Schrödinger Walks

This file formalizes the scalar lattice Hilbert space `ℓ²(ℤ, ℂ)` and bounded linear operators
underlying the nearest-neighbor discrete-time split-step walk and continuous-time discrete-space
Schrödinger equation (Molchanov formula).

## Main declarations

* `Papers.«arxiv-2510.12038».LatticeL2`: the complex Hilbert space `ℓ²(ℤ, ℂ)`.
* `Papers.«arxiv-2510.12038».symmSignMeasure`: the symmetric Rademacher probability measure on
  `ℤˣ` assigning mass `1 / 2` to `1` and `-1`.
* `Papers.«arxiv-2510.12038».shiftLeftOp`, `Papers.«arxiv-2510.12038».shiftRightOp`,
  `Papers.«arxiv-2510.12038».translateOp`: bounded lattice translation operators on `LatticeL2`.
* `Papers.«arxiv-2510.12038».nnTransitionOp`: the symmetric nearest-neighbor transition operator
  `(M ψ) x = (1 / 2) * (ψ (x - 1) + ψ (x + 1))`.
* `Papers.«arxiv-2510.12038».mulOp`, `Papers.«arxiv-2510.12038».potentialOp`,
  `Papers.«arxiv-2510.12038».phaseOp`: bounded multiplication, real potential, and pointwise
  unitary phase operators on `LatticeL2`.
* `Papers.«arxiv-2510.12038».splitStepOp`, `Papers.«arxiv-2510.12038».combinedExpOp`:
  split-step operator `exp(i λ M) * exp(i V)` and combined exponential `exp(i (λ M + V))`.
* `Papers.«arxiv-2510.12038».schrodingerHamiltonian`,
  `Papers.«arxiv-2510.12038».schrodingerPropagator`,
  `Papers.«arxiv-2510.12038».hasDerivAt_schrodingerPropagator`: discrete-space Schrödinger
  generator `λ M + V`, unitary group `exp(i t (λ M + V))`, and its time derivative in `LatticeL2`.

## Source correspondence

Formalizes operator carriers and exponential identities for Section 5.4 (`\subsection{Yet another
walk}`) of `arXiv:2510.12038v2`:
* `Section5.tex`, lines 269–273: `LatticeL2`, `nnTransitionOp`, `potentialOp`, `phaseOp`,
  `splitStepOp`, `combinedExpOp`, `splitStepOp_eq_combinedExpOp_of_const`.
* `Section5.tex`, `\label{Molchanov}` (lines 292–298): `schrodingerHamiltonian`,
  `schrodingerPropagator`, `hasDerivAt_schrodingerPropagator`.

## Formalization notes

In `Section5.tex` lines 271 and 287–288 (`\label{MolchanovDiscrete}`), the product
`exp(i λ M) * exp(i V)` is identified with `exp(i (λ M + V))`. These operators coincide when `V`
is constant (`splitStepOp_eq_combinedExpOp_of_const`), whereas non-commuting non-constant
potentials separate them (proved in `MolchanovDiscrete.lean`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_12038

/-! ### Lattice Hilbert space `ℓ²(ℤ, ℂ)` and symmetric Rademacher law -/

/-- The complex square-summable lattice state space `ℓ²(ℤ, ℂ)`. -/
abbrev LatticeL2 : Type := lp (fun _ : ℤ ↦ ℂ) 2

/-- Every coordinate amplitude of `ψ : LatticeL2` has norm at most `‖ψ‖`. -/
theorem norm_lp_apply_le (ψ : LatticeL2) (x : ℤ) : ‖ψ x‖ ≤ ‖ψ‖ :=
  lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ψ x

/-- Squared coordinate norms of any state in `LatticeL2` are summable over `ℤ`. -/
theorem summable_norm_sq_latticeL2 (ψ : LatticeL2) : Summable fun x : ℤ ↦ ‖ψ x‖ ^ 2 := by
  simpa using (lp.memℓp ψ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

/-- Squared `ℓ²` norm of `ψ : LatticeL2` equals the sum of squared coordinate norms. -/
theorem norm_sq_eq_tsum_latticeL2 (ψ : LatticeL2) : ‖ψ‖ ^ 2 = ∑' x : ℤ, ‖ψ x‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ψ

/-- Every subset of `ℤˣ` is measurable under the canonical subtype measurable space from `ℤ`. -/
theorem discreteMeasurableSpace_intUnits : DiscreteMeasurableSpace ℤˣ := by
  refine ⟨fun s ↦ ?_⟩
  have heq : s = Units.val ⁻¹' (Units.val '' s) := by
    ext u
    simp [Units.val_injective.mem_set_image]
  rw [heq]
  exact ⟨Units.val '' s, MeasurableSet.of_discrete, rfl⟩

/-- The symmetric Rademacher probability measure on `ℤˣ`, assigning mass `1 / 2` to `1` and `-1`. -/
noncomputable def symmSignMeasure : Measure ℤˣ :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℤˣ)) + ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℤˣ))

/-- Unfolded definition of `symmSignMeasure`. -/
theorem symmSignMeasure_def :
    symmSignMeasure =
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℤˣ)) +
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℤˣ)) := by rfl

/-- `symmSignMeasure` is a probability measure on `ℤˣ`. -/
instance isProbabilityMeasure_symmSignMeasure : IsProbabilityMeasure symmSignMeasure where
  measure_univ := by
    rw [symmSignMeasure]
    simp [ENNReal.inv_two_add_inv_two]

/-- Real mass assigned to `{1}` by `symmSignMeasure`. -/
@[simp]
theorem symmSignMeasure_real_singleton_one : symmSignMeasure.real {(1 : ℤˣ)} = 1 / 2 := by
  let _ : DiscreteMeasurableSpace ℤˣ := discreteMeasurableSpace_intUnits
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  rw [measureReal_def, symmSignMeasure]
  simp [hne]

/-- Real mass assigned to `{-1}` by `symmSignMeasure`. -/
@[simp]
theorem symmSignMeasure_real_singleton_neg_one : symmSignMeasure.real {(-1 : ℤˣ)} = 1 / 2 := by
  let _ : DiscreteMeasurableSpace ℤˣ := discreteMeasurableSpace_intUnits
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  rw [measureReal_def, symmSignMeasure]
  simp [hne]

/-- Bochner integration against `symmSignMeasure` averages the values at `1` and `-1`. -/
theorem integral_symmSignMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℤˣ → E) :
    ∫ z, f z ∂symmSignMeasure = (1 / 2 : ℝ) • f 1 + (1 / 2 : ℝ) • f (-1) := by
  let _ : DiscreteMeasurableSpace ℤˣ := discreteMeasurableSpace_intUnits
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℤˣ)) :=
    (integrable_dirac (a := (1 : ℤˣ)) (by simp)).smul_measure (by simp)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℤˣ)) :=
    (integrable_dirac (a := (-1 : ℤˣ)) (by simp)).smul_measure (by simp)
  rw [symmSignMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

/-! ### Translation and nearest-neighbor transition operators -/

/-- Translating `ψ : LatticeL2` by `d : ℤ` preserves membership in `ℓ²(ℤ, ℂ)`. -/
theorem memℓp_translate (ψ : LatticeL2) (d : ℤ) : Memℓp (fun x : ℤ ↦ ψ (x + d)) 2 := by
  have hψ : Memℓp (⇑ψ) 2 := lp.memℓp ψ
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hψ ⊢
  exact hψ.comp_injective (add_left_injective d)

/-- Lattice translation `(ψ ↦ (x ↦ ψ (x + d)))` as a bounded linear operator on `LatticeL2`. -/
noncomputable def translateOp (d : ℤ) : LatticeL2 →L[ℂ] LatticeL2 :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun x : ℤ ↦ ψ (x + d), memℓp_translate ψ d⟩
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
    1 (fun ψ ↦ by
      rw [one_mul]
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
      have hsum : (∑' x : ℤ, ‖ψ (x + d)‖ ^ (2 : ℝ≥0∞).toReal) =
          ∑' x : ℤ, ‖ψ x‖ ^ (2 : ℝ≥0∞).toReal :=
        (Equiv.addRight d).tsum_eq (fun x : ℤ ↦ ‖ψ x‖ ^ (2 : ℝ≥0∞).toReal)
      exact le_of_eq (congrArg (fun r : ℝ ↦ r ^ (1 / (2 : ℝ≥0∞).toReal)) hsum))

/-- Pointwise evaluation of `translateOp d`. -/
@[simp]
theorem translateOp_apply (d : ℤ) (ψ : LatticeL2) (x : ℤ) :
    translateOp d ψ x = ψ (x + d) := by rfl

/-- Every translation operator `translateOp d` is norm-preserving. -/
@[simp]
theorem norm_translateOp_apply (d : ℤ) (ψ : LatticeL2) : ‖translateOp d ψ‖ = ‖ψ‖ := by
  have hsq : ‖translateOp d ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_tsum_latticeL2, norm_sq_eq_tsum_latticeL2]
    exact (Equiv.addRight d).tsum_eq (fun x : ℤ ↦ ‖ψ x‖ ^ 2)
  have h1 : 0 ≤ ‖translateOp d ψ‖ := norm_nonneg _
  have h2 : 0 ≤ ‖ψ‖ := norm_nonneg _
  nlinarith

/-- Operator norm bound `‖translateOp d‖ ≤ 1`. -/
theorem norm_translateOp_le (d : ℤ) : ‖translateOp d‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Left translation `(ψ ↦ (x ↦ ψ (x + 1)))` on `LatticeL2`. -/
noncomputable def shiftLeftOp : LatticeL2 →L[ℂ] LatticeL2 := translateOp 1

/-- Unfolded definition of `shiftLeftOp`. -/
theorem shiftLeftOp_def : shiftLeftOp = translateOp 1 := by rfl

/-- Pointwise evaluation of `shiftLeftOp`. -/
@[simp]
theorem shiftLeftOp_apply (ψ : LatticeL2) (x : ℤ) : shiftLeftOp ψ x = ψ (x + 1) := by rfl

/-- Operator norm bound `‖shiftLeftOp‖ ≤ 1`. -/
theorem norm_shiftLeftOp_le : ‖shiftLeftOp‖ ≤ 1 := norm_translateOp_le 1

private lemma memℓp_shiftRight (ψ : LatticeL2) : Memℓp (fun x : ℤ ↦ ψ (x - 1)) 2 := by
  have hψ : Memℓp (⇑ψ) 2 := lp.memℓp ψ
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hψ ⊢
  exact hψ.comp_injective (sub_left_injective (b := (1 : ℤ)))

/-- Right translation `(ψ ↦ (x ↦ ψ (x - 1)))` on `LatticeL2`. -/
noncomputable def shiftRightOp : LatticeL2 →L[ℂ] LatticeL2 :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun x : ℤ ↦ ψ (x - 1), memℓp_shiftRight ψ⟩
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
    1 (fun ψ ↦ by
      rw [one_mul]
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
      have hsum : (∑' x : ℤ, ‖ψ (x - 1)‖ ^ (2 : ℝ≥0∞).toReal) =
          ∑' x : ℤ, ‖ψ x‖ ^ (2 : ℝ≥0∞).toReal :=
        (Equiv.subRight (1 : ℤ)).tsum_eq (fun x : ℤ ↦ ‖ψ x‖ ^ (2 : ℝ≥0∞).toReal)
      exact le_of_eq (congrArg (fun r : ℝ ↦ r ^ (1 / (2 : ℝ≥0∞).toReal)) hsum))

/-- Pointwise evaluation of `shiftRightOp`. -/
@[simp]
theorem shiftRightOp_apply (ψ : LatticeL2) (x : ℤ) : shiftRightOp ψ x = ψ (x - 1) := by rfl

/-- Operator norm bound `‖shiftRightOp‖ ≤ 1`. -/
theorem norm_shiftRightOp_le : ‖shiftRightOp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Symmetric nearest-neighbor transition operator `(M ψ) x = (1 / 2) * (ψ (x - 1) + ψ (x + 1))`
on `LatticeL2`. -/
noncomputable def nnTransitionOp : LatticeL2 →L[ℂ] LatticeL2 :=
  (1 / 2 : ℂ) • (shiftRightOp + shiftLeftOp)

/-- Unfolded definition of `nnTransitionOp`. -/
theorem nnTransitionOp_def :
    nnTransitionOp = (1 / 2 : ℂ) • (shiftRightOp + shiftLeftOp) := by rfl

/-- Pointwise evaluation of `nnTransitionOp`. -/
@[simp]
theorem nnTransitionOp_apply (ψ : LatticeL2) (x : ℤ) :
    nnTransitionOp ψ x = (1 / 2 : ℂ) * (ψ (x - 1) + ψ (x + 1)) := by
  change ((1 / 2 : ℂ) • (shiftRightOp ψ + shiftLeftOp ψ)) x = _
  simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    shiftRightOp_apply, shiftLeftOp_apply]

/-- Contraction bound `‖nnTransitionOp‖ ≤ 1`. -/
theorem norm_nnTransitionOp_le : ‖nnTransitionOp‖ ≤ 1 := by
  rw [nnTransitionOp, norm_smul]
  have h12 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [h12]
  have hadd : ‖shiftRightOp + shiftLeftOp‖ ≤ 2 :=
    (norm_add_le _ _).trans (by linarith [norm_shiftRightOp_le, norm_shiftLeftOp_le])
  linarith

/-! ### Bounded multiplication, potential, and phase operators -/

private lemma memℓp_mul (f : ℤ → ℂ) (hf : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℤ, ‖f x‖ ≤ C)
    (ψ : LatticeL2) : Memℓp (fun x : ℤ ↦ f x * ψ x) 2 := by
  obtain ⟨C, _, hCf⟩ := hf
  have hψ : Memℓp (⇑ψ) 2 := lp.memℓp ψ
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hψ ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_) (hψ.mul_left (C ^ (2 : ℝ)))
  simp only [ENNReal.toReal_ofNat, norm_mul]
  rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hCf x) (by norm_num))
    (by positivity)

private lemma norm_mul_lp_le (f : ℤ → ℂ) {B : ℝ} (hB0 : 0 ≤ B) (hBf : ∀ x : ℤ, ‖f x‖ ≤ B)
    (ψ : LatticeL2) (hmem : Memℓp (fun x : ℤ ↦ f x * ψ x) 2) :
    ‖(⟨fun x : ℤ ↦ f x * ψ x, hmem⟩ : LatticeL2)‖ ≤ B * ‖ψ‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  have hψ : Summable (fun x : ℤ ↦ ‖ψ x‖ ^ (2 : ℝ≥0∞).toReal) :=
    (memℓp_gen_iff hp).mp (lp.memℓp ψ)
  have hle : (∑' x : ℤ, ‖f x * ψ x‖ ^ (2 : ℝ≥0∞).toReal) ≤
      B ^ (2 : ℝ≥0∞).toReal * ∑' x : ℤ, ‖ψ x‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun x ↦ ?_) ((memℓp_gen_iff hp).mp hmem) (hψ.mul_left _)
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hBf x) hp.le)
      (by positivity)
  calc
    (∑' x : ℤ, ‖f x * ψ x‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal)
        ≤ (B ^ (2 : ℝ≥0∞).toReal * ∑' x : ℤ, ‖ψ x‖ ^ (2 : ℝ≥0∞).toReal) ^
            (1 / (2 : ℝ≥0∞).toReal) :=
      Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) hle (by positivity)
    _ = (B ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) *
          (∑' x : ℤ, ‖ψ x‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) :=
      Real.mul_rpow (by positivity) (tsum_nonneg fun _ ↦ by positivity)
    _ = B * (∑' x : ℤ, ‖ψ x‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) := by
      rw [← Real.rpow_mul hB0, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Pointwise multiplication by a bounded complex function `f : ℤ → ℂ` on `LatticeL2`. -/
noncomputable def mulOp (f : ℤ → ℂ) (hf : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℤ, ‖f x‖ ≤ C) :
    LatticeL2 →L[ℂ] LatticeL2 :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun x : ℤ ↦ f x * ψ x, memℓp_mul f hf ψ⟩
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext x
        change f x * (ψ₁ x + ψ₂ x) = f x * ψ₁ x + f x * ψ₂ x
        ring
      map_smul' := fun c ψ ↦ by
        ext x
        change f x * (c * ψ x) = c * (f x * ψ x)
        ring }
    hf.choose (fun ψ ↦ norm_mul_lp_le f hf.choose_spec.1 hf.choose_spec.2 ψ (memℓp_mul f hf ψ))

/-- Pointwise evaluation of `mulOp`. -/
@[simp]
theorem mulOp_apply (f : ℤ → ℂ) (hf : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℤ, ‖f x‖ ≤ C)
    (ψ : LatticeL2) (x : ℤ) : mulOp f hf ψ x = f x * ψ x := by rfl

/-- Operator norm bound for `mulOp` from any uniform pointwise bound `B`. -/
theorem norm_mulOp_le (f : ℤ → ℂ) (hf : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℤ, ‖f x‖ ≤ C)
    {B : ℝ} (hB0 : 0 ≤ B) (hBf : ∀ x : ℤ, ‖f x‖ ≤ B) :
    ‖mulOp f hf‖ ≤ B :=
  ContinuousLinearMap.opNorm_le_bound _ hB0 fun ψ ↦
    norm_mul_lp_le f hB0 hBf ψ (memℓp_mul f hf ψ)

/-- Multiplication operator on `LatticeL2` associated with a bounded real potential `V : ℤ → ℝ`. -/
noncomputable def potentialOp (V : ℤ → ℝ) (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C) :
    LatticeL2 →L[ℂ] LatticeL2 :=
  mulOp (fun x ↦ (V x : ℂ)) <| by
    obtain ⟨C, hC⟩ := hV
    refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hC x).trans (le_max_left _ _)

/-- Pointwise evaluation of `potentialOp`. -/
@[simp]
theorem potentialOp_apply (V : ℤ → ℝ) (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C)
    (ψ : LatticeL2) (x : ℤ) : potentialOp V hV ψ x = (V x : ℂ) * ψ x := by rfl

/-- Operator norm bound `‖potentialOp V hV‖ ≤ B` when `∀ x, |V x| ≤ B`. -/
theorem norm_potentialOp_le (V : ℤ → ℝ) (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C)
    {B : ℝ} (hB0 : 0 ≤ B) (hBV : ∀ x : ℤ, |V x| ≤ B) :
    ‖potentialOp V hV‖ ≤ B :=
  norm_mulOp_le _ _ hB0 fun x ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hBV x

/-- Unitary phase multiplication operator `(ψ ↦ (x ↦ exp(i V(x)) * ψ(x)))` on `LatticeL2`. -/
noncomputable def phaseOp (V : ℤ → ℝ) : LatticeL2 →L[ℂ] LatticeL2 :=
  mulOp (fun x ↦ Complex.exp (Complex.I * (V x : ℂ)))
    ⟨1, zero_le_one, fun x ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]⟩

/-- Pointwise evaluation of `phaseOp`. -/
@[simp]
theorem phaseOp_apply (V : ℤ → ℝ) (ψ : LatticeL2) (x : ℤ) :
    phaseOp V ψ x = Complex.exp (Complex.I * (V x : ℂ)) * ψ x := by rfl

/-- Operator norm bound `‖phaseOp V‖ ≤ 1`. -/
theorem norm_phaseOp_le (V : ℤ → ℝ) : ‖phaseOp V‖ ≤ 1 :=
  norm_mulOp_le _ _ zero_le_one fun x ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-! ### Exponential series, split-step evolution, and Schrödinger propagator -/

private noncomputable def opCoordCLM (ψ : LatticeL2) (x : ℤ) :
    (LatticeL2 →L[ℂ] LatticeL2) →L[ℂ] ℂ :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  (lp.evalCLM ℂ (E := fun _ : ℤ ↦ ℂ) 2 x).comp (ContinuousLinearMap.apply ℂ LatticeL2 ψ)

private lemma opCoordCLM_apply (ψ : LatticeL2) (x : ℤ) (A : LatticeL2 →L[ℂ] LatticeL2) :
    opCoordCLM ψ x A = A ψ x := rfl

/-- Coordinatewise exponential power-series expansion of `(NormedSpace.exp A) ψ x`. -/
theorem hasSum_exp_apply (A : LatticeL2 →L[ℂ] LatticeL2) (ψ : LatticeL2) (x : ℤ) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) * ((A ^ n) ψ x)) ((NormedSpace.exp A) ψ x) := by
  have hsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) • A ^ n) (NormedSpace.exp A) := by
    simpa only [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) A
  refine (hsum.map (opCoordCLM ψ x) (opCoordCLM ψ x).continuous).congr_fun fun n ↦ ?_
  simp [opCoordCLM_apply, smul_eq_mul]

/-- The operator exponential `exp(i • potentialOp V hV)` coincides with `phaseOp V`. -/
theorem exp_I_smul_potentialOp (V : ℤ → ℝ) (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C) :
    NormedSpace.exp (Complex.I • potentialOp V hV) = phaseOp V := by
  ext ψ x
  have hpow : ∀ n : ℕ, ((Complex.I • potentialOp V hV) ^ n) ψ x =
      (Complex.I * (V x : ℂ)) ^ n * ψ x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change (Complex.I • potentialOp V hV) (((Complex.I • potentialOp V hV) ^ n) ψ) x = _
      simp only [FunLike.coe_smul, Pi.smul_apply, lp.coeFn_smul, smul_eq_mul,
        potentialOp_apply, ih, pow_succ']
      ring
  have hcoord : HasSum
      (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) * ((Complex.I * (V x : ℂ)) ^ n * ψ x))
      (NormedSpace.exp (Complex.I • potentialOp V hV) ψ x) :=
    (hasSum_exp_apply (Complex.I • potentialOp V hV) ψ x).congr_fun fun n ↦ by rw [hpow n]
  have hcexp : HasSum
      (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) * ((Complex.I * (V x : ℂ)) ^ n * ψ x))
      (Complex.exp (Complex.I * (V x : ℂ)) * ψ x) := by
    have h0 := (NormedSpace.expSeries_div_hasSum_exp (Complex.I * (V x : ℂ))).mul_right (ψ x)
    rw [Complex.exp_eq_exp_ℂ]
    refine h0.congr_fun fun n ↦ ?_
    rw [div_eq_inv_mul, mul_assoc]
  rw [hcoord.unique hcexp, phaseOp_apply]

/-- Split-step discrete evolution operator `exp(i λ M) * exp(i V)` on `LatticeL2`. -/
noncomputable def splitStepOp (V : ℤ → ℝ) (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C) (lam : ℝ) :
    LatticeL2 →L[ℂ] LatticeL2 :=
  NormedSpace.exp ((Complex.I * (lam : ℂ)) • nnTransitionOp) *
    NormedSpace.exp (Complex.I • potentialOp V hV)

/-- Unfolded definition of `splitStepOp`. -/
theorem splitStepOp_def (V : ℤ → ℝ) (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C) (lam : ℝ) :
    splitStepOp V hV lam =
      NormedSpace.exp ((Complex.I * (lam : ℂ)) • nnTransitionOp) *
        NormedSpace.exp (Complex.I • potentialOp V hV) := by rfl

/-- Action of `splitStepOp` factored through `phaseOp V`. -/
theorem splitStepOp_apply_phaseOp (V : ℤ → ℝ) (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C)
    (lam : ℝ) (ψ : LatticeL2) :
    splitStepOp V hV lam ψ =
      NormedSpace.exp ((Complex.I * (lam : ℂ)) • nnTransitionOp) (phaseOp V ψ) := by
  change (NormedSpace.exp ((Complex.I * (lam : ℂ)) • nnTransitionOp))
      (NormedSpace.exp (Complex.I • potentialOp V hV) ψ) = _
  rw [exp_I_smul_potentialOp]

/-- Discrete-space Schrödinger Hamiltonian `λ M + V` on `LatticeL2`. -/
noncomputable def schrodingerHamiltonian (V : ℤ → ℝ) (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C)
    (lam : ℝ) : LatticeL2 →L[ℂ] LatticeL2 :=
  (lam : ℂ) • nnTransitionOp + potentialOp V hV

/-- Unfolded definition of `schrodingerHamiltonian`. -/
theorem schrodingerHamiltonian_def (V : ℤ → ℝ) (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C) (lam : ℝ) :
    schrodingerHamiltonian V hV lam = (lam : ℂ) • nnTransitionOp + potentialOp V hV := by rfl

/-- Pointwise evaluation of `schrodingerHamiltonian`. -/
@[simp]
theorem schrodingerHamiltonian_apply (V : ℤ → ℝ) (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C)
    (lam : ℝ) (ψ : LatticeL2) (x : ℤ) :
    schrodingerHamiltonian V hV lam ψ x =
      (lam : ℂ) * ((1 / 2 : ℂ) * (ψ (x - 1) + ψ (x + 1))) + (V x : ℂ) * ψ x := by
  change (lam : ℂ) * nnTransitionOp ψ x + potentialOp V hV ψ x = _
  rw [nnTransitionOp_apply, potentialOp_apply]

/-- Combined exponential operator `exp(i (λ M + V))` on `LatticeL2`. -/
noncomputable def combinedExpOp (V : ℤ → ℝ) (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C) (lam : ℝ) :
    LatticeL2 →L[ℂ] LatticeL2 :=
  NormedSpace.exp (Complex.I • schrodingerHamiltonian V hV lam)

/-- Unfolded definition of `combinedExpOp`. -/
theorem combinedExpOp_def (V : ℤ → ℝ) (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C) (lam : ℝ) :
    combinedExpOp V hV lam =
      NormedSpace.exp (Complex.I • ((lam : ℂ) • nnTransitionOp + potentialOp V hV)) := by rfl

/-- Continuous-time Schrödinger propagator `exp(i t (λ M + V))` on `LatticeL2`. -/
noncomputable def schrodingerPropagator (V : ℤ → ℝ) (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C)
    (lam : ℝ) (t : ℝ) : LatticeL2 →L[ℂ] LatticeL2 :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • schrodingerHamiltonian V hV lam)

/-- Unfolded definition of `schrodingerPropagator`. -/
theorem schrodingerPropagator_def (V : ℤ → ℝ) (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C)
    (lam : ℝ) (t : ℝ) :
    schrodingerPropagator V hV lam t =
      NormedSpace.exp
        ((Complex.I * (t : ℂ)) • ((lam : ℂ) • nnTransitionOp + potentialOp V hV)) := by rfl

/-- At `t = 0`, `schrodingerPropagator` is the identity operator. -/
@[simp]
theorem schrodingerPropagator_zero (V : ℤ → ℝ) (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C) (lam : ℝ) :
    schrodingerPropagator V hV lam 0 = 1 := by
  simp [schrodingerPropagator]

/-- When `V` is constant, `potentialOp V hV` commutes with `nnTransitionOp`, so `splitStepOp`
equals `combinedExpOp`. -/
theorem splitStepOp_eq_combinedExpOp_of_const {V : ℤ → ℝ} {c : ℝ} (hc : ∀ x : ℤ, V x = c)
    (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C) (lam : ℝ) :
    splitStepOp V hV lam = combinedExpOp V hV lam := by
  have hVop : potentialOp V hV = (c : ℂ) • (1 : LatticeL2 →L[ℂ] LatticeL2) := by
    ext ψ x
    change potentialOp V hV ψ x = (c : ℂ) * ψ x
    rw [potentialOp_apply, hc x]
  have hcomm : Commute ((Complex.I * (lam : ℂ)) • nnTransitionOp)
      (Complex.I • potentialOp V hV) := by
    rw [hVop]
    exact ((Commute.one_right _).smul_right _).smul_left _ |>.smul_right _
  have hrad := NormedSpace.expSeries_radius_eq_top ℂ (LatticeL2 →L[ℂ] LatticeL2)
  rw [splitStepOp, ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm
      (hrad.symm ▸ edist_lt_top _ _) (hrad.symm ▸ edist_lt_top _ _),
    combinedExpOp, schrodingerHamiltonian]
  congr 1
  rw [smul_add, smul_smul]

/-- Time derivative of `t ↦ schrodingerPropagator V hV lam t ψ₀` in `LatticeL2`. -/
theorem hasDerivAt_schrodingerPropagator (V : ℤ → ℝ) (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C)
    (lam : ℝ) (ψ₀ : LatticeL2) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ schrodingerPropagator V hV lam s ψ₀)
      (Complex.I • schrodingerHamiltonian V hV lam (schrodingerPropagator V hV lam t ψ₀)) t := by
  let A : LatticeL2 →L[ℂ] LatticeL2 := Complex.I • schrodingerHamiltonian V hV lam
  let ev : (LatticeL2 →L[ℂ] LatticeL2) →L[ℝ] LatticeL2 :=
    (ContinuousLinearMap.apply ℂ LatticeL2 ψ₀).restrictScalars ℝ
  have hsm (s : ℝ) : (s : ℝ) • A = (Complex.I * (s : ℂ)) • schrodingerHamiltonian V hV lam := by
    ext ψ x
    change (s : ℂ) * (Complex.I * schrodingerHamiltonian V hV lam ψ x) =
      (Complex.I * (s : ℂ)) * schrodingerHamiltonian V hV lam ψ x
    ring
  have hrew : (fun s : ℝ ↦ schrodingerPropagator V hV lam s ψ₀) =
      fun s : ℝ ↦ ev (NormedSpace.exp ((s : ℝ) • A)) := by
    ext s x
    simp only [schrodingerPropagator, ev, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.apply_apply, hsm s]
  rw [hrew]
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℝ) • A))
      (A * NormedSpace.exp ((t : ℝ) • A)) t :=
    hasDerivAt_exp_smul_const' A t
  have happ := ev.hasFDerivAt.comp_hasDerivAt t hexp
  refine happ.congr_deriv ?_
  simp only [ev, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.apply_apply, hsm t]
  rfl

/-- Coordinatewise time derivative of `(schrodingerPropagator V hV lam t ψ₀) x`. -/
theorem hasDerivAt_schrodingerPropagator_apply (V : ℤ → ℝ) (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C)
    (lam : ℝ) (ψ₀ : LatticeL2) (t : ℝ) (x : ℤ) :
    HasDerivAt (fun s : ℝ ↦ schrodingerPropagator V hV lam s ψ₀ x)
      (Complex.I *
        ((lam : ℂ) * ((1 / 2 : ℂ) *
            (schrodingerPropagator V hV lam t ψ₀ (x - 1) +
              schrodingerPropagator V hV lam t ψ₀ (x + 1))) +
          (V x : ℂ) * schrodingerPropagator V hV lam t ψ₀ x)) t := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have heval := (lp.evalCLM ℝ (E := fun _ : ℤ ↦ ℂ) 2 x).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_schrodingerPropagator V hV lam ψ₀ t)
  change HasDerivAt (⇑(lp.evalCLM ℝ (E := fun _ : ℤ ↦ ℂ) 2 x) ∘
      fun s : ℝ ↦ schrodingerPropagator V hV lam s ψ₀) _ t
  refine heval.congr_deriv ?_
  change Complex.I * schrodingerHamiltonian V hV lam (schrodingerPropagator V hV lam t ψ₀) x = _
  rw [schrodingerHamiltonian_apply]

/-- Continuity of `t ↦ schrodingerPropagator V hV lam t ψ₀` on `ℝ`. -/
theorem continuous_schrodingerPropagator (V : ℤ → ℝ) (hV : ∃ C : ℝ, ∀ x : ℤ, |V x| ≤ C)
    (lam : ℝ) (ψ₀ : LatticeL2) :
    Continuous fun s : ℝ ↦ schrodingerPropagator V hV lam s ψ₀ :=
  continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_schrodingerPropagator V hV lam ψ₀ s).continuousAt

/-! ### Standard lattice basis vectors and canonical random-walk expectations -/

/-- Standard unit impulse `δ_x` in `LatticeL2` supported at `x : ℤ`. -/
noncomputable def latticeBasisVec (x : ℤ) : LatticeL2 :=
  lp.single 2 x (1 : ℂ)

/-- Unfolded definition of `latticeBasisVec`. -/
theorem latticeBasisVec_def (x : ℤ) : latticeBasisVec x = lp.single 2 x (1 : ℂ) := by rfl

/-- Evaluation of `latticeBasisVec x` at `x` equals `1`. -/
@[simp]
theorem latticeBasisVec_apply_self (x : ℤ) : latticeBasisVec x x = 1 := by
  simp [latticeBasisVec]

/-- Evaluation of `latticeBasisVec x` at `y ≠ x` equals `0`. -/
@[simp]
theorem latticeBasisVec_apply_of_ne {x y : ℤ} (h : y ≠ x) : latticeBasisVec x y = 0 := by
  simp [latticeBasisVec, Pi.single_eq_of_ne h]

/-- Every standard unit impulse `latticeBasisVec x` has unit norm in `LatticeL2`. -/
@[simp]
theorem norm_latticeBasisVec (x : ℤ) : ‖latticeBasisVec x‖ = 1 := by
  simp [latticeBasisVec, lp.norm_single]

/-- Splitting off the head coordinate of `Measure.infinitePi (fun _ : ℕ ↦ μ)` yields
`μ.prod (Measure.infinitePi (fun _ : ℕ ↦ μ))`. -/
theorem infinitePi_map_head_tail {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (fun f : ℕ → α ↦ (f 0, fun j ↦ f (j + 1))) =
      μ.prod (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  let ρ := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hpair := TauCeti.Probability.infinitePi_map_pair_comp
    (P := fun _ : ℕ ↦ μ) (e := fun _ : Unit ↦ (0 : ℕ))
    (g := fun j : ℕ ↦ j + 1) (fun _ _ h ↦ Nat.succ.inj h)
    (Set.disjoint_left.mpr fun _ hr1 hr2 ↦ by
      rcases hr1 with ⟨_, rfl⟩; rcases hr2 with ⟨j, hj⟩; dsimp at hj; omega)
  have hcomp :
      ρ.map (fun f : ℕ → α ↦ (f 0, fun j ↦ f (j + 1))) =
      (ρ.map (fun f : ℕ → α ↦ (fun _ : Unit ↦ f 0, fun j ↦ f (j + 1)))).map
        (Prod.map (fun f : Unit → α ↦ f ()) id) := by
    rw [Measure.map_map]
    · rfl
    · exact ((measurable_pi_apply ()).comp measurable_fst).prodMk measurable_snd
    · exact (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply 0).prodMk
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j + 1))
  rw [hcomp, hpair, ← Measure.map_prod_map _ _ (measurable_pi_apply ()) measurable_id,
    Measure.map_id]
  have hfst :
      ((Measure.infinitePi fun _ : ℕ ↦ μ).map (fun (x : ℕ → α) (_ : Unit) ↦ x 0)).map
        (fun f ↦ f ()) = μ :=
    (Measure.map_map (measurable_pi_apply ())
      (measurable_pi_iff.mpr fun _ : Unit ↦ measurable_pi_apply 0)).trans
      (Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0)
  rw [hfst]

/-- Splitting off a `Fin k` prefix of `Measure.infinitePi (fun _ : ℕ ↦ symmSignMeasure)`. -/
theorem infinitePi_map_prefix_suffix (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ symmSignMeasure)).map
        (fun z : ℕ → ℤˣ ↦ (fun i : Fin k ↦ z i, fun j : ℕ ↦ z (k + j))) =
      ((Measure.infinitePi (fun _ : ℕ ↦ symmSignMeasure)).map
          (fun z : ℕ → ℤˣ ↦ fun i : Fin k ↦ z i)).prod
        (Measure.infinitePi (fun _ : ℕ ↦ symmSignMeasure)) :=
  TauCeti.Probability.infinitePi_map_pair_comp
    (P := fun _ : ℕ ↦ symmSignMeasure) (e := fun i : Fin k ↦ (i : ℕ))
    (g := fun j : ℕ ↦ k + j) (add_right_injective k)
    (Set.disjoint_left.mpr fun _ hr1 hr2 ↦ by
      rcases hr1 with ⟨i, rfl⟩; rcases hr2 with ⟨j, hj⟩; dsimp at hj; omega)

/-- Expectation of `ψ (x + ∑_{j < k} z j)` under i.i.d. `symmSignMeasure` steps equals
`((nnTransitionOp ^ k) ψ) x`. -/
theorem integral_symmWalk_canonical (ψ : LatticeL2) (k : ℕ) :
    ∀ x : ℤ, ∫ z : ℕ → ℤˣ, ψ (x + ∑ j ∈ Finset.range k, (z j : ℤ))
      ∂Measure.infinitePi (fun _ : ℕ ↦ symmSignMeasure) =
      ((nnTransitionOp ^ k) ψ) x := by
  let _ : DiscreteMeasurableSpace ℤˣ := discreteMeasurableSpace_intUnits
  let μξ : Measure (ℕ → ℤˣ) := Measure.infinitePi (fun _ : ℕ ↦ symmSignMeasure)
  induction k with
  | zero =>
    intro x
    simp
  | succ k ih =>
    intro x
    let g : ℤˣ × (ℕ → ℤˣ) → ℂ := fun p ↦
      ψ ((x + (p.1 : ℤ)) + ∑ j ∈ Finset.range k, (p.2 j : ℤ))
    have hg_meas : Measurable g := by
      have harg : Measurable (fun p : ℤˣ × (ℕ → ℤˣ) ↦
          (x + (p.1 : ℤ)) + ∑ j ∈ Finset.range k, (p.2 j : ℤ)) := by
        refine Measurable.add (measurable_const.add (Measurable.of_discrete.comp measurable_fst)) ?_
        exact Finset.measurable_sum _ fun j _ ↦
          Measurable.of_discrete.comp ((measurable_pi_apply j).comp measurable_snd)
      exact Measurable.of_discrete.comp harg
    have hg_int : Integrable g (symmSignMeasure.prod μξ) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable ‖ψ‖
        (Filter.Eventually.of_forall fun _ ↦ norm_lp_apply_le ψ _)
    have hrew : (fun z : ℕ → ℤˣ ↦ ψ (x + ∑ j ∈ Finset.range (k + 1), (z j : ℤ))) =
        fun z ↦ g (z 0, fun j ↦ z (j + 1)) := by
      funext z
      simp only [g, Finset.sum_range_succ']
      exact congrArg (⇑ψ) (by ring)
    rw [hrew, ← integral_map
      (((measurable_pi_apply 0).prodMk
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j + 1))).aemeasurable)
      hg_meas.aestronglyMeasurable, infinitePi_map_head_tail symmSignMeasure,
      integral_prod _ hg_int]
    have hinner : ∀ w : ℤˣ, ∫ z : ℕ → ℤˣ, g (w, z) ∂μξ =
        ((nnTransitionOp ^ k) ψ) (x + (w : ℤ)) := fun w ↦ ih (x + (w : ℤ))
    simp_rw [hinner]
    rw [integral_symmSignMeasure, pow_succ']
    change (1 / 2 : ℝ) • ((nnTransitionOp ^ k) ψ) (x + (1 : ℤ)) +
        (1 / 2 : ℝ) • ((nnTransitionOp ^ k) ψ) (x + (-1 : ℤ)) =
      nnTransitionOp ((nnTransitionOp ^ k) ψ) x
    rw [nnTransitionOp_apply, Complex.real_smul, Complex.real_smul]
    push_cast
    rw [show x + (-1 : ℤ) = x - 1 by omega]
    ring

/-- Expectation of `exp(lam) * i ^ k * ψ (x + ∑_{j < k} z j)` under `Poisson(lam)` jump count and
independent i.i.d. `symmSignMeasure` steps equals `(exp(i lam M) ψ) x`. -/
theorem integral_poisson_symmWalk_canonical (lam : ℝ≥0) (ψ : LatticeL2) (x : ℤ) :
    Complex.exp (lam : ℂ) *
      ∫ p : ℕ × (ℕ → ℤˣ), Complex.I ^ p.1 * ψ (x + ∑ j ∈ Finset.range p.1, (p.2 j : ℤ))
        ∂((poissonMeasure lam).prod (Measure.infinitePi (fun _ : ℕ ↦ symmSignMeasure))) =
      (NormedSpace.exp ((Complex.I * (lam : ℂ)) • nnTransitionOp) ψ) x := by
  let _ : DiscreteMeasurableSpace ℤˣ := discreteMeasurableSpace_intUnits
  let μξ : Measure (ℕ → ℤˣ) := Measure.infinitePi (fun _ : ℕ ↦ symmSignMeasure)
  let F : ℕ × (ℕ → ℤˣ) → ℂ := fun p ↦
    Complex.I ^ p.1 * ψ (x + ∑ j ∈ Finset.range p.1, (p.2 j : ℤ))
  have hF_meas : Measurable F := by
    refine Measurable.mul (Measurable.of_discrete.comp measurable_fst) ?_
    refine Measurable.of_discrete.comp ?_
    exact measurable_from_prod_countable_right fun k ↦
      measurable_const.add (Finset.measurable_sum (Finset.range k) fun j _ ↦
        Measurable.of_discrete.comp (measurable_pi_apply j))
  have hF_int : Integrable F ((poissonMeasure lam).prod μξ) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable ‖ψ‖
      (Filter.Eventually.of_forall fun p ↦ by
        simp only [F, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
        exact norm_lp_apply_le ψ _)
  rw [integral_prod _ hF_int]
  have hinner (k : ℕ) :
      ∫ z : ℕ → ℤˣ, F (k, z) ∂μξ = Complex.I ^ k * ((nnTransitionOp ^ k) ψ) x := by
    simp only [F]
    rw [integral_const_mul, integral_symmWalk_canonical ψ k x]
  simp_rw [hinner]
  rw [integral_poissonMeasure lam]
  have hsum_inner : HasSum
      (fun k : ℕ ↦
        (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k.factorial : ℝ)) •
          (Complex.I ^ k * ((nnTransitionOp ^ k) ψ) x))
      (Complex.exp (-(lam : ℂ)) *
        (NormedSpace.exp ((Complex.I * (lam : ℂ)) • nnTransitionOp) ψ) x) := by
    have hexp := (hasSum_exp_apply ((Complex.I * (lam : ℂ)) • nnTransitionOp) ψ x).mul_left
      (Complex.exp (-(lam : ℂ)))
    refine hexp.congr_fun fun k ↦ ?_
    rw [Complex.real_smul, smul_pow]
    have hsm : ((((Complex.I * (lam : ℂ)) ^ k) • (nnTransitionOp ^ k)) ψ x) =
        (Complex.I ^ k * (lam : ℂ) ^ k) * ((nnTransitionOp ^ k) ψ x) := by
      change (((Complex.I * (lam : ℂ)) ^ k) * ((nnTransitionOp ^ k) ψ x)) = _
      rw [mul_pow]
    rw [hsm]
    push_cast
    ring
  rw [hsum_inner.tsum_eq, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
    one_mul]

end Papers.arxiv_2510_12038

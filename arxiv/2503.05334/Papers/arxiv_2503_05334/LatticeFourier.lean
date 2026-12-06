module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Ye, Josef Dick, Xiaoqun Wang, "A
   median QMC method for unbounded integrands over $$\mathbb {R}^{s}$$ in weighted unanchored
   Sobolev spaces", arXiv:2503.05334, https://arxiv.org/abs/2503.05334, DOI:
   https://doi.org/10.1007/s00211-026-01548-0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.NumberTheory.SumPrimeReciprocals

/-!
# Rank-1 Lattice Generators, Totient Estimates, and Circle Parseval Identities

This module develops the discrete number-theoretic, probabilistic, and one-dimensional Fourier
infrastructure underlying the randomized rank-1 lattice median QMC method for weighted unanchored
Sobolev spaces over $\mathbb{R}^s$.

## Main declarations

* `coprimeUnits`, `coprimeVectors`: the sets $G_N = \{a \in \{1, \dots, N\} : \gcd(a, N) = 1\}$
  and $G_N^s$ of admissible rank-1 lattice generating vectors, with cardinality $\varphi(N)$ and
  $\varphi(N)^s$.
* `coprimeUnitMeasure`, `coprimeVectorMeasure`: the uniform probability laws on $G_N$ and $G_N^s$,
  together with `coprimeVectorMeasure_eq_pi` and `integral_coprimeVectorMeasure_eq_avg`.
* `div_totient_le_divisorRpowBoundConst_mul_rpow`, `exists_pos_div_totient_le_mul_rpow`,
  `not_exists_div_totient_le_const`: explicit sub-polynomial upper bound
  $N / \varphi(N) \le C_\delta N^\delta$ and unboundedness of $N / \varphi(N)$ along primorials.
* `latticeDotZero`, `sum_exp_div_eq_ite_dvd`, `card_coprimeUnits_mul_add_dvd`,
  `totient_le_mul_totient_of_dvd`, `avg_coprimeUnits_tsum_dvd_le`: modular orthogonality on
  `Fin N`, unit-reduction fiber counting in $(\mathbb{Z}/N\mathbb{Z})^\times$, and the
  unit-averaged congruence bound needed for the rank-1 lattice moment estimate.
* `shiftWindow`, `integral_shiftIndicator_mul`, `centeredStepCircle`,
  `fourierCoeff_centeredStepCircle_zero`, `norm_sq_fourierCoeff_centeredStepCircle`,
  `shiftWindow_eq_tsum_fourier`, `hasSum_shiftWindow_cos`, `hasSum_sq_sin_div_pi_sq`: exact
  one-dimensional shift-overlap integral and Parseval Fourier series for the centered step kernel on
  `UnitAddCircle`.

## Source correspondence

Corresponds to the rank-1 lattice preliminaries, Euler-totient asymptotics, and unit-circle Fourier
decomposition used in Sections 2 and 3 of `median_main.tex`. The unboundedness result
`not_exists_div_totient_le_const` supplies the number-theoretic witness showing why replacing $N$
by $\varphi(N)$ at a fixed exponent $\lambda$ requires an $\varepsilon$-slack adjustment.
-/

public section

open scoped ENNReal BigOperators ComplexConjugate Real Interval
open MeasureTheory Set Finset

namespace Papers.arxiv_2503_05334

/-! ### Euler-Totient Lattice Generator Sets and Uniform Probability Measures -/

section LatticeGenerators

/-- Admissible rank-1 lattice generator coordinates modulo $N$:
$G_N = \{a \in \{1, \dots, N\} : \gcd(a, N) = 1\}$. -/
@[nolint defsWithUnderscore]
def coprimeUnits (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun a ↦ Nat.Coprime a N

/-- Definitional equation for `coprimeUnits`. -/
lemma coprimeUnits_def (N : ℕ) :
    coprimeUnits N = (Finset.Icc 1 N).filter fun a ↦ Nat.Coprime a N := by rfl

/-- Membership characterization for `coprimeUnits`. -/
@[simp, grind =]
theorem mem_coprimeUnits {N a : ℕ} :
    a ∈ coprimeUnits N ↔ 1 ≤ a ∧ a ≤ N ∧ Nat.Coprime a N := by
  simp [coprimeUnits, Finset.mem_Icc, and_assoc]

/-- For $N = 1$, the admissible generator set is $\{1\}$. -/
theorem coprimeUnits_one : coprimeUnits 1 = {1} := by
  ext a
  simp only [mem_coprimeUnits, Finset.mem_singleton]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ by omega, fun h ↦ by subst h; exact ⟨le_rfl, le_rfl, by decide⟩⟩

/-- For $N \ge 2$, `coprimeUnits N` consists of integers in $[1, N)$ coprime to $N$. -/
theorem mem_coprimeUnits_iff_Ico {N a : ℕ} (hN : 2 ≤ N) :
    a ∈ coprimeUnits N ↔ a ∈ Finset.Ico 1 N ∧ Nat.Coprime a N := by
  simp only [mem_coprimeUnits, Finset.mem_Ico]
  constructor
  · rintro ⟨ha1, haN, hcop⟩
    have hne : a ≠ N := by
      rintro rfl
      rw [Nat.coprime_self] at hcop
      omega
    exact ⟨⟨ha1, lt_of_le_of_ne haN hne⟩, hcop⟩
  · rintro ⟨⟨ha1, haN⟩, hcop⟩
    exact ⟨ha1, haN.le, hcop⟩

/-- $1$ always belongs to `coprimeUnits N` when $N \ne 0$. -/
theorem one_mem_coprimeUnits {N : ℕ} [NeZero N] : 1 ∈ coprimeUnits N :=
  mem_coprimeUnits.mpr ⟨le_rfl, NeZero.pos N, Nat.coprime_one_left N⟩

/-- For every nonzero $N$, `coprimeUnits N` is nonempty. -/
theorem coprimeUnits_nonempty {N : ℕ} [NeZero N] : (coprimeUnits N).Nonempty :=
  ⟨1, one_mem_coprimeUnits⟩

/-- Every element of `coprimeUnits N` is strictly positive. -/
theorem coprimeUnits_pos {N a : ℕ} (ha : a ∈ coprimeUnits N) : 0 < a :=
  (mem_coprimeUnits.mp ha).1

/-- Every element of `coprimeUnits N` is coprime to $N$. -/
theorem coprime_of_mem_coprimeUnits {N a : ℕ} (ha : a ∈ coprimeUnits N) : Nat.Coprime a N :=
  (mem_coprimeUnits.mp ha).2.2

/-- The cardinality of `coprimeUnits N` equals Euler's totient $\varphi(N)$. -/
@[simp]
theorem card_coprimeUnits (N : ℕ) : (coprimeUnits N).card = N.totient := by
  have hIco : Finset.Icc 1 N = Finset.Ico 1 (1 + N) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [coprimeUnits_def, hIco]
  have hcongr : (Finset.Ico 1 (1 + N)).filter (fun a ↦ Nat.Coprime a N) =
      (Finset.Ico 1 (1 + N)).filter (fun a ↦ N.Coprime a) := by
    ext a
    simp only [Finset.mem_filter, Nat.coprime_comm]
  rw [hcongr]
  exact Nat.filter_coprime_Ico_eq_totient N 1

/-- The $s$-dimensional admissible generating vector set $G_N^s \subset \mathbb{N}^s$. -/
@[nolint defsWithUnderscore]
def coprimeVectors (s N : ℕ) : Finset (Fin s → ℕ) :=
  Fintype.piFinset fun _ ↦ coprimeUnits N

/-- Definitional equation for `coprimeVectors`. -/
lemma coprimeVectors_def (s N : ℕ) :
    coprimeVectors s N = Fintype.piFinset fun _ ↦ coprimeUnits N := by rfl

/-- Membership characterization for `coprimeVectors`. -/
@[simp, grind =]
theorem mem_coprimeVectors {s N : ℕ} {z : Fin s → ℕ} :
    z ∈ coprimeVectors s N ↔ ∀ j : Fin s, z j ∈ coprimeUnits N := by
  simp [coprimeVectors]

/-- For nonzero $N$, `coprimeVectors s N` is nonempty. -/
theorem coprimeVectors_nonempty {s N : ℕ} [NeZero N] : (coprimeVectors s N).Nonempty :=
  ⟨fun _ ↦ 1, mem_coprimeVectors.mpr fun _ ↦ one_mem_coprimeUnits⟩

/-- The cardinality of `coprimeVectors s N` equals $\varphi(N)^s$. -/
@[simp]
theorem card_coprimeVectors (s N : ℕ) : (coprimeVectors s N).card = N.totient ^ s := by
  rw [coprimeVectors_def, Fintype.card_piFinset]
  simp [card_coprimeUnits]

/-- Uniform probability measure on `coprimeUnits N` (for $N \ne 0$). -/
@[nolint defsWithUnderscore]
noncomputable def coprimeUnitMeasure (N : ℕ) : Measure ℕ :=
  Measure.uniformOfFinset (coprimeUnits N)

/-- Definitional equation for `coprimeUnitMeasure`. -/
lemma coprimeUnitMeasure_def (N : ℕ) :
    coprimeUnitMeasure N = Measure.uniformOfFinset (coprimeUnits N) := by rfl

/-- Uniform probability measure on `coprimeVectors s N` (for $N \ne 0$). -/
@[nolint defsWithUnderscore]
noncomputable def coprimeVectorMeasure (s N : ℕ) : Measure (Fin s → ℕ) :=
  Measure.uniformOfFinset (coprimeVectors s N)

/-- Definitional equation for `coprimeVectorMeasure`. -/
lemma coprimeVectorMeasure_def (s N : ℕ) :
    coprimeVectorMeasure s N = Measure.uniformOfFinset (coprimeVectors s N) := by rfl

private lemma isProbabilityMeasure_uniformOfFinset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {S : Finset α} (hS : S.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset S) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  have hne : (S.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  convert ENNReal.div_self hne (ENNReal.natCast_ne_top S.card)
  ext x
  simp

/-- `coprimeUnitMeasure N` is a probability measure. -/
instance isProbabilityMeasure_coprimeUnitMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (coprimeUnitMeasure N) :=
  isProbabilityMeasure_uniformOfFinset coprimeUnits_nonempty

/-- `coprimeVectorMeasure s N` is a probability measure. -/
instance isProbabilityMeasure_coprimeVectorMeasure (s N : ℕ) [NeZero N] :
    IsProbabilityMeasure (coprimeVectorMeasure s N) :=
  isProbabilityMeasure_uniformOfFinset coprimeVectors_nonempty

/-- Singleton mass under `coprimeUnitMeasure N`. -/
@[simp]
theorem coprimeUnitMeasure_singleton (N : ℕ) (a : ℕ) :
    coprimeUnitMeasure N {a} =
      if a ∈ coprimeUnits N then (N.totient : ℝ≥0∞)⁻¹ else 0 := by
  rw [coprimeUnitMeasure_def, Measure.uniformOfFinset_apply_singleton, card_coprimeUnits]
  split_ifs <;> rfl

/-- Singleton mass under `coprimeVectorMeasure s N`. -/
@[simp]
theorem coprimeVectorMeasure_singleton (s N : ℕ) (z : Fin s → ℕ) :
    coprimeVectorMeasure s N {z} =
      if z ∈ coprimeVectors s N then ((N.totient : ℝ≥0∞) ^ s)⁻¹ else 0 := by
  rw [coprimeVectorMeasure_def, Measure.uniformOfFinset_apply_singleton, card_coprimeVectors]
  split_ifs <;> simp

/-- Real-valued probability of a decidable set under `coprimeVectorMeasure s N`. -/
theorem coprimeVectorMeasure_real_eq_card_div (s N : ℕ)
    (A : Set (Fin s → ℕ)) [DecidablePred (· ∈ A)] :
    (coprimeVectorMeasure s N).real A =
      (((coprimeVectors s N).filter (· ∈ A)).card : ℝ) / (N.totient : ℝ) ^ s := by
  rw [Measure.real, coprimeVectorMeasure_def, Measure.uniformOfFinset_apply, card_coprimeVectors,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_pow]
  congr 3
  ext z
  simp

/-- Real-valued probability of a finset event under `coprimeVectorMeasure s N`. -/
theorem coprimeVectorMeasure_real_finset (s N : ℕ) (S : Finset (Fin s → ℕ)) :
    (coprimeVectorMeasure s N).real (S : Set (Fin s → ℕ)) =
      ((coprimeVectors s N ∩ S).card : ℝ) / (N.totient : ℝ) ^ s := by
  have hflt : (coprimeVectors s N).filter (· ∈ (S : Set (Fin s → ℕ))) =
      coprimeVectors s N ∩ S := by
    ext z
    simp [Finset.mem_inter]
  rw [coprimeVectorMeasure_real_eq_card_div, hflt]

private lemma integrable_uniformOfFinset {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E]
    (S : Finset α) (f : α → E) :
    Integrable f (Measure.uniformOfFinset S) := by
  rw [Measure.uniformOfFinset]
  refine integrable_finsetSum_measure.mpr fun a ha ↦ ?_
  have hcard : (S.card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos ⟨a, ha⟩).ne'
  exact (integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr hcard)

private lemma integral_uniformOfFinset {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Finset α) (f : α → E) :
    ∫ x, f x ∂(Measure.uniformOfFinset S) = ((S.card : ℝ)⁻¹) • ∑ x ∈ S, f x := by
  rw [Measure.uniformOfFinset, integral_finsetSum_measure]
  · simp_rw [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [← Finset.smul_sum]
  · intro a ha
    have hcard : (S.card : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos ⟨a, ha⟩).ne'
    exact (integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr hcard)

/-- Every function on $\mathbb{N}$ is integrable against `coprimeUnitMeasure N`. -/
theorem integrable_coprimeUnitMeasure (N : ℕ) {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → E) : Integrable f (coprimeUnitMeasure N) :=
  integrable_uniformOfFinset (coprimeUnits N) f

/-- Every function on `Fin s → ℕ` is integrable against `coprimeVectorMeasure s N`. -/
theorem integrable_coprimeVectorMeasure (s N : ℕ) {E : Type*} [NormedAddCommGroup E]
    (f : (Fin s → ℕ) → E) : Integrable f (coprimeVectorMeasure s N) :=
  integrable_uniformOfFinset (coprimeVectors s N) f

/-- Integral against `coprimeUnitMeasure N` as the uniform average over `coprimeUnits N`. -/
theorem integral_coprimeUnitMeasure_eq_avg (N : ℕ) (f : ℕ → ℝ) :
    ∫ a, f a ∂(coprimeUnitMeasure N) = (N.totient : ℝ)⁻¹ * ∑ a ∈ coprimeUnits N, f a := by
  rw [coprimeUnitMeasure_def, integral_uniformOfFinset, card_coprimeUnits, smul_eq_mul]

/-- Integral against `coprimeVectorMeasure s N` as the uniform average over
`coprimeVectors s N`. -/
theorem integral_coprimeVectorMeasure_eq_avg (s N : ℕ) (f : (Fin s → ℕ) → ℝ) :
    ∫ z, f z ∂(coprimeVectorMeasure s N) =
      ((N.totient : ℝ) ^ s)⁻¹ * ∑ z ∈ coprimeVectors s N, f z := by
  rw [coprimeVectorMeasure_def, integral_uniformOfFinset, card_coprimeVectors, smul_eq_mul]
  push_cast
  rfl

/-- `coprimeVectorMeasure s N` is the $s$-fold product measure of `coprimeUnitMeasure N`. -/
theorem coprimeVectorMeasure_eq_pi (s N : ℕ) [NeZero N] :
    coprimeVectorMeasure s N = Measure.pi fun _ : Fin s ↦ coprimeUnitMeasure N := by
  classical
  refine (Measure.pi_eq fun t _ ↦ ?_).symm
  rw [coprimeVectorMeasure_def, Measure.uniformOfFinset_apply, card_coprimeVectors]
  have hpi : (coprimeVectors s N).filter (· ∈ Set.univ.pi t) =
      Fintype.piFinset fun i : Fin s ↦ (coprimeUnits N).filter (· ∈ t i) := by
    ext z
    simp [forall_and]
  rw [hpi, Fintype.card_piFinset]
  have hprod : (∏ i : Fin s, (((coprimeUnits N).filter (· ∈ t i)).card : ℝ≥0∞)) /
      ((N.totient ^ s : ℕ) : ℝ≥0∞) =
      ∏ i : Fin s, ((((coprimeUnits N).filter (· ∈ t i)).card : ℝ≥0∞) / (N.totient : ℝ≥0∞)) := by
    rw [div_eq_mul_inv, Nat.cast_pow, ENNReal.inv_pow,
      ← show (∏ _i : Fin s, (N.totient : ℝ≥0∞)⁻¹) = ((N.totient : ℝ≥0∞)⁻¹) ^ s by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [div_eq_mul_inv]
  rw [Nat.cast_prod, hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [coprimeUnitMeasure_def, Measure.uniformOfFinset_apply, card_coprimeUnits]

end LatticeGenerators

/-! ### Elementary Sub-Polynomial Totient Bound and Primorial Unboundedness -/

section TotientBounds

/-- For every nonzero natural number $N$, $N / \varphi(N) \le 2^{\omega(N)}$. -/
theorem div_totient_le_two_pow_card_primeFactors {N : ℕ} (hN : N ≠ 0) :
    (N : ℝ) / (N.totient : ℝ) ≤ (2 : ℝ) ^ N.primeFactors.card := by
  rw [Nat.div_totient_eq_prod_primeFactors hN]
  calc
    ∏ p ∈ N.primeFactors, (p : ℝ) / ((p : ℝ) - 1)
      ≤ ∏ _p ∈ N.primeFactors, (2 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) fun p hp ↦ ?_
        · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          exact div_nonneg (by positivity) (by linarith)
        · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          rw [div_le_iff₀ (by linarith)]
          linarith
    _ = (2 : ℝ) ^ N.primeFactors.card := by rw [Finset.prod_const]

/-- For every nonzero natural number $N$, $N / \varphi(N) \le \tau(N)$. -/
theorem div_totient_le_card_divisors {N : ℕ} (hN : N ≠ 0) :
    (N : ℝ) / (N.totient : ℝ) ≤ (N.divisors.card : ℝ) := by
  refine (div_totient_le_two_pow_card_primeFactors hN).trans ?_
  exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors hN

/-- Explicit sub-polynomial bound on the inverse totient ratio: for every $\delta > 0$ and
$N \ge 1$, $\frac{N}{\varphi(N)} \le C_\delta N^\delta$. -/
theorem div_totient_le_divisorRpowBoundConst_mul_rpow {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) / (N.totient : ℝ) ≤ Nat.divisorRpowBoundConst δ * (N : ℝ) ^ δ :=
  (div_totient_le_card_divisors (by omega)).trans
    (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hδ N)

/-- Existential sub-polynomial bound on the inverse totient ratio: for every $\delta > 0$, there
exists $K > 0$ such that $N / \varphi(N) \le K N^\delta$ for all $N \ge 1$. -/
theorem exists_pos_div_totient_le_mul_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ K > 0, ∀ N : ℕ, 1 ≤ N → (N : ℝ) / (N.totient : ℝ) ≤ K * (N : ℝ) ^ δ :=
  ⟨Nat.divisorRpowBoundConst δ, Nat.divisorRpowBoundConst_pos hδ,
    fun _ hN ↦ div_totient_le_divisorRpowBoundConst_mul_rpow hδ hN⟩

/-- The ratio $N / \varphi(N)$ is unbounded as $N$ ranges over positive integers (proved along
primorials $M_m = \prod_{p \le m} p$). -/
theorem not_exists_div_totient_le_const :
    ¬ ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → (N : ℝ) / (N.totient : ℝ) ≤ C := by
  rintro ⟨C, hC⟩
  have htend := Nat.tendsto_prod_primesLE_filter_notMem_one_sub_inv_inv_atTop ∅
  obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp htend (C + 1)).exists
  let M : ℕ := ∏ p ∈ Nat.primesLE m, p
  have hM_primes : ∀ p ∈ Nat.primesLE m, p.Prime := fun p hp ↦ Nat.prime_of_mem_primesLE hp
  have hM_pos : 1 ≤ M := Finset.one_le_prod fun p hp ↦ (hM_primes p hp).one_le
  have hM_ne : M ≠ 0 := by omega
  have hM_pf : M.primeFactors = Nat.primesLE m := Nat.primeFactors_prod hM_primes
  have hratio : (M : ℝ) / (M.totient : ℝ) =
      ∏ p ∈ Nat.primesLE m with p ∉ (∅ : Finset ℕ), (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [Nat.div_totient_eq_prod_primeFactors hM_ne, hM_pf]
    simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (hM_primes p hp).pos
    have hp_sub : (0 : ℝ) < (p : ℝ) - 1 := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hM_primes p hp).two_le
      linarith
    field_simp [hp_pos.ne', hp_sub.ne']
  have hle : C + 1 ≤ (M : ℝ) / (M.totient : ℝ) := by
    rw [hratio]
    exact hm
  linarith [hC M hM_pos]

end TotientBounds

/-! ### Modular Congruence Counting and Root-of-Unity Orthogonality -/

section ModularOrthogonality

/-- Congruence condition $\sum_{j \in u} h_j z_j \equiv 0 \pmod{N}$ for a coordinate subset
$u \subseteq \{0, \dots, s - 1\}$. -/
@[nolint defsWithUnderscore]
def latticeDotZero {s : ℕ} {u : Finset (Fin s)} (h : u → ℤ) (z : Fin s → ℕ) (N : ℕ) : Prop :=
  (N : ℤ) ∣ ∑ j : u, h j * (z j.1 : ℤ)

/-- Definitional equation for `latticeDotZero`. -/
lemma latticeDotZero_def {s : ℕ} {u : Finset (Fin s)} (h : u → ℤ) (z : Fin s → ℕ) (N : ℕ) :
    latticeDotZero h z N ↔ (N : ℤ) ∣ ∑ j : u, h j * (z j.1 : ℤ) := Iff.rfl

/-- Decidability instance for `latticeDotZero`. -/
@[nolint defsWithUnderscore]
instance decidableLatticeDotZero {s : ℕ} {u : Finset (Fin s)} (h : u → ℤ) (z : Fin s → ℕ)
    (N : ℕ) : Decidable (latticeDotZero h z N) :=
  inferInstanceAs (Decidable ((N : ℤ) ∣ ∑ j : u, h j * (z j.1 : ℤ)))

/-- Root-of-unity orthogonality over `Fin N`: for every $N \ne 0$ and $k \in \mathbb{Z}$,
$\frac{1}{N} \sum_{n=0}^{N-1} \exp(2 \pi i n k / N) = \mathbf{1}_{N \mid k}$. -/
theorem sum_exp_div_eq_ite_dvd (N : ℕ) [NeZero N] (k : ℤ) :
    (1 / (N : ℂ)) * ∑ n : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℕ) : ℂ) * (k : ℂ) / (N : ℂ))) =
      if (N : ℤ) ∣ k then 1 else 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum : ∑ n : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * (((n : ℕ) : ℂ) * (k : ℂ) / (N : ℂ))) =
      ∑ j : ZMod N, ZMod.stdAddChar ((k : ZMod N) * j) := by
    refine Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ fun n ↦ ?_
    change Complex.exp (2 * Real.pi * Complex.I * (((n : ℕ) : ℂ) * (k : ℂ) / (N : ℂ))) =
      ZMod.stdAddChar ((k : ZMod N) * ZMod.finEquiv N n)
    have hmul : ((n : ℕ) : ZMod N) * (k : ZMod N) = ((((n : ℕ) : ℤ) * k : ℤ) : ZMod N) := by
      push_cast
      rfl
    rw [ZMod.finEquiv_apply n, mul_comm (k : ZMod N), hmul, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [hsum]
  split_ifs with hdiv
  · have hk0 : (k : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd k N).mpr hdiv
    simp [hk0, hN]
  · have hk0 : (k : ZMod N) ≠ 0 := fun h ↦ hdiv ((ZMod.intCast_zmod_eq_zero_iff_dvd k N).mp h)
    have hzero : ∑ j : ZMod N, ZMod.stdAddChar ((k : ZMod N) * j) = 0 := by
      simpa [mul_comm] using
        AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hk0)
    simp [hzero]

/-- Equivalence between `coprimeUnits N` and `(ZMod N)ˣ` for $N \ne 0$. -/
@[nolint defsWithUnderscore]
noncomputable def coprimeUnitsEquivZModUnits (N : ℕ) [NeZero N] :
    coprimeUnits N ≃ (ZMod N)ˣ where
  toFun a := ZMod.unitOfCoprime a.1 (coprime_of_mem_coprimeUnits a.2)
  invFun u := ⟨if u.1.val = 0 then N else u.1.val, by
    rw [mem_coprimeUnits]
    split_ifs with h
    · have hN1 : N = 1 := by
        have hu0 : (u : ZMod N) = 0 := by
          rw [← ZMod.natCast_zmod_val (u : ZMod N), h, Nat.cast_zero]
        refine ZMod.subsingleton_iff.mp ⟨fun a b ↦ ?_⟩
        have h1 : (1 : ZMod N) = 0 := by
          rw [← Units.mul_inv u, hu0, zero_mul]
        calc a = a * 1 := (mul_one a).symm
          _ = a * 0 := by rw [h1]
          _ = 0 := mul_zero a
          _ = b * 0 := (mul_zero b).symm
          _ = b * 1 := by rw [← h1]
          _ = b := mul_one b
      subst hN1
      exact ⟨le_rfl, le_rfl, Nat.coprime_one_left 1⟩
    · exact ⟨Nat.pos_of_ne_zero h, (ZMod.val_lt u.1).le, ZMod.val_coe_unit_coprime u⟩⟩
  left_inv a := by
    ext
    rcases mem_coprimeUnits.mp a.2 with ⟨ha1, haN, hacop⟩
    change (if ((ZMod.unitOfCoprime a.1 hacop : (ZMod N)ˣ) : ZMod N).val = 0 then N
      else ((ZMod.unitOfCoprime a.1 hacop : (ZMod N)ˣ) : ZMod N).val) = a.1
    rw [ZMod.coe_unitOfCoprime]
    rcases lt_or_eq_of_le haN with hlt | heq
    · rw [ZMod.val_natCast_of_lt hlt]
      split_ifs <;> omega
    · have hN1 : N = 1 := by
        have hg : a.1.gcd N = 1 := hacop
        rw [heq, Nat.gcd_self] at hg
        exact hg
      subst hN1
      have hval0 : (a.1 : ZMod 1).val = 0 := by
        rw [Subsingleton.elim (a.1 : ZMod 1) 0, ZMod.val_zero]
      rw [hval0]
      split_ifs <;> omega
  right_inv u := by
    apply Units.ext
    change ((ZMod.unitOfCoprime (if u.1.val = 0 then N else u.1.val) _ : (ZMod N)ˣ) : ZMod N) =
      (u : ZMod N)
    rw [ZMod.coe_unitOfCoprime]
    split_ifs with h
    · rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val (u : ZMod N), h, Nat.cast_zero]
    · exact ZMod.natCast_zmod_val (u : ZMod N)

/-- Coercing `coprimeUnitsEquivZModUnits N a` to `ZMod N` agrees with casting `a`. -/
@[simp]
theorem coe_coprimeUnitsEquivZModUnits (N : ℕ) [NeZero N] (a : coprimeUnits N) :
    ((coprimeUnitsEquivZModUnits N a : (ZMod N)ˣ) : ZMod N) = (a.1 : ZMod N) :=
  ZMod.coe_unitOfCoprime a.1 (coprime_of_mem_coprimeUnits a.2)

/-- For any $h, c \in \mathbb{Z}$ and $N \ne 0$, the number of solutions $z \in G_N$ to
$N \mid h z + c$ is at most $\gcd(|h|, N)$. -/
theorem card_coprimeUnits_mul_add_dvd (N : ℕ) [NeZero N] (h c : ℤ) :
    ((coprimeUnits N).filter fun (z : ℕ) ↦ (N : ℤ) ∣ h * (z : ℤ) + c).card ≤
      Nat.gcd h.natAbs N := by
  by_cases hh : h = 0
  · subst hh
    rw [Int.natAbs_zero, Nat.gcd_zero_left]
    exact (Finset.card_filter_le _ _).trans (by rw [card_coprimeUnits]; exact Nat.totient_le N)
  · set S : Finset ℕ := (coprimeUnits N).filter fun (z : ℕ) ↦ (N : ℤ) ∣ h * (z : ℤ) + c
    rcases S.eq_empty_or_nonempty with hS | ⟨z₀, hz₀⟩
    · rw [hS, Finset.card_empty]
      exact Nat.zero_le _
    · set d := Nat.gcd h.natAbs N
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
      have hd_dvd_N : d ∣ N := Nat.gcd_dvd_right _ _
      have hd_dvd_h : (d : ℤ) ∣ h := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      set N' := N / d
      have hN_eq : N = d * N' := (Nat.mul_div_cancel' hd_dvd_N).symm
      have hN'_pos : 0 < N' := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hd_dvd_N) hd_pos
      have hz₀_dvd : (N : ℤ) ∣ h * (z₀ : ℤ) + c := (Finset.mem_filter.mp hz₀).2
      have hcop : Nat.Coprime (h / (d : ℤ)).natAbs N' := by
        have hnat : (h / (d : ℤ)).natAbs = h.natAbs / d := by
          obtain ⟨k, hk⟩ := hd_dvd_h
          rw [hk, Int.mul_ediv_cancel_left k (by exact_mod_cast hd_pos.ne'),
            Int.natAbs_mul, Int.natAbs_natCast, mul_comm d, Nat.mul_div_cancel _ hd_pos]
        rw [hnat]
        exact Nat.coprime_div_gcd_div_gcd hd_pos
      have hsub : S ⊆ (Finset.Icc 1 N).filter fun (z : ℕ) ↦ z ≡ z₀ [MOD N'] := by
        intro z hz
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hz_mem := mem_coprimeUnits.mp (Finset.mem_filter.mp hz).1
        refine ⟨⟨hz_mem.1, hz_mem.2.1⟩, ?_⟩
        have hz_dvd : (N : ℤ) ∣ h * (z : ℤ) + c := (Finset.mem_filter.mp hz).2
        have hdiff : (N : ℤ) ∣ h * ((z : ℤ) - (z₀ : ℤ)) := by
          have : h * ((z : ℤ) - (z₀ : ℤ)) = (h * (z : ℤ) + c) - (h * (z₀ : ℤ) + c) := by ring
          rw [this]
          exact dvd_sub hz_dvd hz₀_dvd
        obtain ⟨k, hk⟩ := hd_dvd_h
        have hdiff' : ((d : ℤ) * (N' : ℤ)) ∣ ((d : ℤ) * k) * ((z : ℤ) - (z₀ : ℤ)) := by
          rwa [← Nat.cast_mul, ← hN_eq, ← hk]
        have hdiff'' : (N' : ℤ) ∣ k * ((z : ℤ) - (z₀ : ℤ)) := by
          rw [mul_assoc] at hdiff'
          exact (Int.mul_dvd_mul_iff_left (by exact_mod_cast hd_pos.ne')).mp hdiff'
        have hk_eq : k = h / (d : ℤ) := by
          rw [hk, Int.mul_ediv_cancel_left k (by exact_mod_cast hd_pos.ne')]
        have hcop_int : IsCoprime k (N' : ℤ) := by
          rw [hk_eq]
          exact Int.isCoprime_iff_gcd_eq_one.mpr hcop
        have hdvd_sub : (N' : ℤ) ∣ (z : ℤ) - (z₀ : ℤ) :=
          hcop_int.symm.dvd_of_dvd_mul_left hdiff''
        exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr
          (by simpa [neg_sub] using hdvd_sub.neg_right))
      have hinj : ∀ z ∈ (Finset.Icc 1 N).filter (fun (z : ℕ) ↦ z ≡ z₀ [MOD N']),
          (z - 1) / N' ∈ Finset.range d := by
        intro z hz
        rw [Finset.mem_filter, Finset.mem_Icc] at hz
        rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hN'_pos, ← hN_eq]
        omega
      refine (Finset.card_le_card hsub).trans ?_
      refine (Finset.card_le_card_of_injOn (fun z ↦ (z - 1) / N') hinj ?_).trans ?_
      · intro z₁ hz₁ z₂ hz₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hz₁ hz₂
        have hmod : z₁ ≡ z₂ [MOD N'] := hz₁.2.trans hz₂.2.symm
        have hmod' : (z₁ - 1) % N' = (z₂ - 1) % N' := by
          have hdvd_diff : (N' : ℤ) ∣ (z₁ : ℤ) - (z₂ : ℤ) :=
            Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm)
          have hsub_eq : ((z₁ - 1 : ℕ) : ℤ) - ((z₂ - 1 : ℕ) : ℤ) = (z₁ : ℤ) - (z₂ : ℤ) := by
            have h1 : 1 ≤ z₁ := hz₁.1.1
            have h2 : 1 ≤ z₂ := hz₂.1.1
            omega
          rw [← hsub_eq] at hdvd_diff
          exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr
            (by simpa [neg_sub] using hdvd_diff.neg_right))
        have hrec1 : N' * ((z₁ - 1) / N') + (z₁ - 1) % N' = z₁ - 1 := Nat.div_add_mod _ _
        have hrec2 : N' * ((z₂ - 1) / N') + (z₂ - 1) % N' = z₂ - 1 := Nat.div_add_mod _ _
        have heq' : (z₁ - 1) / N' = (z₂ - 1) / N' := heq
        have hsub1 : z₁ - 1 = z₂ - 1 := by rw [← hrec1, ← hrec2, heq', hmod']
        have h1 : 1 ≤ z₁ := hz₁.1.1
        have h2 : 1 ≤ z₂ := hz₂.1.1
        omega
      · simp

/-- For every divisor $d \mid N$, $\varphi(N) \le d \, \varphi(N / d)$. -/
theorem totient_le_mul_totient_of_dvd {d N : ℕ} (hd : d ∣ N) :
    N.totient ≤ d * (N / d).totient := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hN)
  set m := N / d
  have hm_dvd : m ∣ N := Nat.div_dvd_of_dvd hd
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hd) hd_pos
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hsub : m.primeFactors ⊆ N.primeFactors := Nat.primeFactors_mono hm_dvd hN
  have hratio : (m : ℝ) / (m.totient : ℝ) ≤ (N : ℝ) / (N.totient : ℝ) := by
    rw [Nat.div_totient_eq_prod_primeFactors hm_ne, Nat.div_totient_eq_prod_primeFactors hN]
    refine Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun p hp ↦ ?_) (fun p hp _ ↦ ?_)
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact div_nonneg (by positivity) (by linarith)
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      rw [one_le_div (by linarith)]
      linarith
  have hm_tot : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm_pos)
  have hN_tot : (0 : ℝ) < N.totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hN))
  rw [div_le_div_iff₀ hm_tot hN_tot] at hratio
  have hN_eq : (N : ℝ) = (d : ℝ) * (m : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hd).symm
  rw [hN_eq] at hratio
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hle_real : (N.totient : ℝ) ≤ (d : ℝ) * (m.totient : ℝ) := by nlinarith
  exact_mod_cast hle_real

/-- Every fiber of the surjective unit reduction map `(ZMod N)ˣ →* (ZMod (N / d))ˣ` has
cardinality $\varphi(N) / \varphi(N / d)$. -/
theorem card_fiber_zmod_unitsMap {d N : ℕ} [NeZero N] (hd : d ∣ N)
    (u : (ZMod (N / d))ˣ) :
    (Finset.univ.filter fun z : (ZMod N)ˣ ↦
      ZMod.unitsMap (Nat.div_dvd_of_dvd hd) z = u).card =
      N.totient / (N / d).totient := by
  classical
  let m := N / d
  have hm_dvd : m ∣ N := Nat.div_dvd_of_dvd hd
  have hm_pos : 0 < m :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hd) (Nat.pos_of_dvd_of_pos hd (NeZero.pos N))
  have : NeZero m := ⟨hm_pos.ne'⟩
  let φ := ZMod.unitsMap hm_dvd
  have hfib : ∀ y : (ZMod m)ˣ,
      (Finset.univ.filter fun z : (ZMod N)ˣ ↦ φ z = y).card =
        (Finset.univ.filter fun z : (ZMod N)ˣ ↦ φ z = 1).card := by
    intro y
    obtain ⟨g, hg⟩ := ZMod.unitsMap_surjective hm_dvd y
    refine Finset.card_bij (fun z _ ↦ z * g⁻¹) (fun z hz ↦ ?_) (fun _ _ _ _ h ↦ by simpa using h)
      (fun z hz ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [map_mul, map_inv, hz, hg, mul_inv_cancel]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨z * g, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hz, one_mul]
      exact hg
  have htotal : N.totient =
      m.totient * (Finset.univ.filter fun z : (ZMod N)ˣ ↦ φ z = 1).card := by
    have hpart : (Finset.univ : Finset (ZMod N)ˣ).card =
        ∑ y : (ZMod m)ˣ, (Finset.univ.filter fun z : (ZMod N)ˣ ↦ φ z = y).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    rw [Finset.card_univ, ZMod.card_units_eq_totient] at hpart
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
      smul_eq_mul] at hpart
    exact hpart
  have hm_tot_pos : 0 < m.totient := Nat.totient_pos.mpr hm_pos
  change (Finset.univ.filter fun z : (ZMod N)ˣ ↦ φ z = u).card = N.totient / m.totient
  rw [hfib u, htotal, mul_comm, Nat.mul_div_cancel _ hm_tot_pos]

/-- Nichols--Kuo modular inverse averaging bound over $G_N$: for any $N \ne 0$, $c \in \mathbb{Z}$,
and nonnegative summable function $g : \mathbb{Z} \to \mathbb{R}$ satisfying $g(0) = 0$ and the
scaling bound $d \, g(d h) \le g(h)$ for all $d \ge 1$ and $h \in \mathbb{Z}$,
$\frac{1}{\varphi(N)} \sum_{z \in G_N} \sum_{h \neq 0,\, N \mid h z + c} g(h)
  \le \frac{1}{\varphi(N)} \sum_{h \in \mathbb{Z}} g(h)$. -/
theorem avg_coprimeUnits_tsum_dvd_le (N : ℕ) [NeZero N] (c : ℤ) (g : ℤ → ℝ)
    (hg_nn : ∀ h, 0 ≤ g h) (hg_zero : g 0 = 0) (hg_sum : Summable g)
    (hg_scale : ∀ {d : ℕ} {h : ℤ}, 1 ≤ d → (d : ℝ) * g ((d : ℤ) * h) ≤ g h) :
    (N.totient : ℝ)⁻¹ * ∑ z ∈ coprimeUnits N,
        ∑' h : ℤ, (if h ≠ 0 ∧ (N : ℤ) ∣ h * (z : ℤ) + c then g h else 0) ≤
      (N.totient : ℝ)⁻¹ * ∑' h : ℤ, g h := by
  classical
  set d := Nat.gcd c.natAbs N
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos N)
  have hd_dvd_N : d ∣ N := Nat.gcd_dvd_right _ _
  have hd_dvd_c : (d : ℤ) ∣ c := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  set N' := N / d
  have hN_eq : N = d * N' := (Nat.mul_div_cancel' hd_dvd_N).symm
  have hN'_dvd : N' ∣ N := Nat.div_dvd_of_dvd hd_dvd_N
  have hN'_pos : 0 < N' := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hd_dvd_N) hd_pos
  have : NeZero N' := ⟨hN'_pos.ne'⟩
  obtain ⟨c', hc'⟩ := hd_dvd_c
  have hc'_cop : Nat.Coprime c'.natAbs N' := by
    have hnat : c'.natAbs = c.natAbs / d := by
      rw [hc', Int.natAbs_mul, Int.natAbs_natCast, mul_comm d, Nat.mul_div_cancel _ hd_pos]
    rw [hnat]
    exact Nat.coprime_div_gcd_div_gcd hd_pos
  let c'u : (ZMod N')ˣ := ZMod.unitOfCoprime c'.natAbs hc'_cop
  let cUnit : (ZMod N')ˣ := if c' < 0 then -c'u else c'u
  have hcUnit_val : (cUnit : ZMod N') = (c' : ZMod N') := by
    dsimp [cUnit]
    split_ifs with hlt
    · rw [Units.val_neg, ZMod.coe_unitOfCoprime]
      have habs : (c'.natAbs : ℤ) = -c' := Int.ofNat_natAbs_of_nonpos hlt.le
      have hcast : ((c'.natAbs : ℕ) : ZMod N') = ((-c' : ℤ) : ZMod N') := by
        rw [← Int.cast_natCast, habs]
      rw [hcast, Int.cast_neg, neg_neg]
    · rw [ZMod.coe_unitOfCoprime]
      have habs : (c'.natAbs : ℤ) = c' := Int.natAbs_of_nonneg (not_lt.mp hlt)
      rw [← Int.cast_natCast, habs]
  let vMap : (ZMod N')ˣ → (ZMod N')ˣ := fun w ↦ -cUnit * w⁻¹
  have hvMap_bij : Function.Bijective vMap := by
    refine ⟨fun w₁ w₂ h ↦ ?_, fun u ↦ ⟨(-cUnit⁻¹ * u)⁻¹, ?_⟩⟩
    · dsimp [vMap] at h
      have h' := congr_arg (fun x ↦ (-cUnit)⁻¹ * x) h
      simp only [← mul_assoc, inv_mul_cancel, one_mul, inv_inj] at h'
      exact h'
    · dsimp [vMap]
      rw [inv_inv, ← mul_assoc, neg_mul_neg, mul_inv_cancel, one_mul]
  have hdvd_reduce : ∀ (h' : ℤ) (z : ℕ),
      (N : ℤ) ∣ ((d : ℤ) * h') * (z : ℤ) + c ↔ (N' : ℤ) ∣ h' * (z : ℤ) + c' := by
    intro h' z
    rw [hc', mul_assoc (d : ℤ) h' (z : ℤ), ← mul_add]
    have hN_cast : (N : ℤ) = (d : ℤ) * (N' : ℤ) := by exact_mod_cast hN_eq
    rw [hN_cast]
    exact Int.mul_dvd_mul_iff_left (by exact_mod_cast hd_pos.ne')
  have hterm_eq : ∀ (z : ℕ) (hz : z ∈ coprimeUnits N),
      (∑' h : ℤ, if h ≠ 0 ∧ (N : ℤ) ∣ h * (z : ℤ) + c then g h else 0) =
        ∑' h' : ℤ, if (h' : ZMod N') = ((vMap (ZMod.unitsMap hN'_dvd
          (coprimeUnitsEquivZModUnits N ⟨z, hz⟩)) : (ZMod N')ˣ) : ZMod N')
          then g ((d : ℤ) * h') else 0 := by
    intro z hz
    have hinner : ∀ h' : ℤ,
        (if (d : ℤ) * h' ≠ 0 ∧ (N : ℤ) ∣ ((d : ℤ) * h') * (z : ℤ) + c then g ((d : ℤ) * h')
          else 0) =
        (if (h' : ZMod N') = ((vMap (ZMod.unitsMap hN'_dvd
          (coprimeUnitsEquivZModUnits N ⟨z, hz⟩)) : (ZMod N')ˣ) : ZMod N')
          then g ((d : ℤ) * h') else 0) := by
      intro h'
      by_cases hh' : h' = 0
      · subst hh'
        simp [hg_zero]
      · have hne : (d : ℤ) * h' ≠ 0 := mul_ne_zero (by exact_mod_cast hd_pos.ne') hh'
        have hdvd_iff : (N : ℤ) ∣ ((d : ℤ) * h') * (z : ℤ) + c ↔
            (h' : ZMod N') = ((vMap (ZMod.unitsMap hN'_dvd
              (coprimeUnitsEquivZModUnits N ⟨z, hz⟩)) : (ZMod N')ˣ) : ZMod N') := by
          rw [hdvd_reduce, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          set zu := ZMod.unitsMap hN'_dvd (coprimeUnitsEquivZModUnits N ⟨z, hz⟩)
          have hzu : (zu : ZMod N') = (z : ZMod N') := by
            simp only [zu, ZMod.unitsMap_val, coe_coprimeUnitsEquivZModUnits,
              ZMod.cast_natCast hN'_dvd]
          have hv : ((vMap zu : (ZMod N')ˣ) : ZMod N') =
              -(c' : ZMod N') * ((zu⁻¹ : (ZMod N')ˣ) : ZMod N') := by
            dsimp [vMap]
            rw [hcUnit_val]
          rw [hv, ← hzu]
          constructor
          · intro h0
            have h1 : (h' : ZMod N') * (zu : ZMod N') = -(c' : ZMod N') :=
              eq_neg_of_add_eq_zero_left h0
            calc (h' : ZMod N') = (h' : ZMod N') * ((zu * zu⁻¹ : (ZMod N')ˣ) : ZMod N') := by
                  rw [mul_inv_cancel, Units.val_one, mul_one]
              _ = ((h' : ZMod N') * (zu : ZMod N')) * ((zu⁻¹ : (ZMod N')ˣ) : ZMod N') := by
                  rw [Units.val_mul, mul_assoc]
              _ = -(c' : ZMod N') * ((zu⁻¹ : (ZMod N')ˣ) : ZMod N') := by rw [h1]
          · intro h0
            rw [h0, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one,
              neg_add_cancel]
        simp [hne, hdvd_iff]
    have hsplit : (∑' h : ℤ, if h ≠ 0 ∧ (N : ℤ) ∣ h * (z : ℤ) + c then g h else 0) =
        ∑' h' : ℤ, if (d : ℤ) * h' ≠ 0 ∧ (N : ℤ) ∣ ((d : ℤ) * h') * (z : ℤ) + c then
          g ((d : ℤ) * h') else 0 := by
      have hsupp : Function.support (fun h : ℤ ↦
          if h ≠ 0 ∧ (N : ℤ) ∣ h * (z : ℤ) + c then g h else 0) ⊆
          Set.range (fun h' : ℤ ↦ (d : ℤ) * h') := by
        intro h hh
        rw [Function.mem_support] at hh
        by_contra hnot
        apply hh
        rw [ite_eq_right]
        rintro ⟨_, hdvd⟩
        have hd_dvd_c' : (d : ℤ) ∣ c := ⟨c', hc'⟩
        have hdz : (d : ℤ) ∣ h * (z : ℤ) := by
          have hd_N : (d : ℤ) ∣ (N : ℤ) := Int.natCast_dvd.mpr hd_dvd_N
          have : h * (z : ℤ) = (h * (z : ℤ) + c) - c := by ring
          rw [this]
          exact dvd_sub (hd_N.trans hdvd) hd_dvd_c'
        have hcop_zd : IsCoprime (z : ℤ) (d : ℤ) :=
          Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.natAbs_natCast] using
            (coprime_of_mem_coprimeUnits hz).coprime_dvd_right hd_dvd_N)
        obtain ⟨m, hm⟩ := hcop_zd.symm.dvd_of_dvd_mul_right hdz
        exact hnot ⟨m, hm.symm⟩
      have hinj : Function.Injective (fun h' : ℤ ↦ (d : ℤ) * h') :=
        mul_right_injective₀ (by exact_mod_cast hd_pos.ne')
      exact (hinj.tsum_eq hsupp).symm
    rw [hsplit]
    exact tsum_congr hinner
  have hsum_z : ∑ z ∈ coprimeUnits N,
      (∑' h : ℤ, if h ≠ 0 ∧ (N : ℤ) ∣ h * (z : ℤ) + c then g h else 0) =
      ∑ z : (ZMod N)ˣ, ∑' h' : ℤ,
        if (h' : ZMod N') = ((vMap (ZMod.unitsMap hN'_dvd z) : (ZMod N')ˣ) : ZMod N')
          then g ((d : ℤ) * h') else 0 := by
    rw [← Finset.sum_attach (coprimeUnits N)]
    refine (Finset.sum_congr rfl fun z _ ↦ hterm_eq z.1 z.2).trans ?_
    exact Fintype.sum_equiv (coprimeUnitsEquivZModUnits N) _ _ fun _ ↦ rfl
  have hsum_u : ∑ z : (ZMod N)ˣ, ∑' h' : ℤ,
        (if (h' : ZMod N') = ((vMap (ZMod.unitsMap hN'_dvd z) : (ZMod N')ˣ) : ZMod N')
          then g ((d : ℤ) * h') else 0) =
      (N.totient / N'.totient : ℕ) • ∑ u : (ZMod N')ˣ, ∑' h' : ℤ,
        if (h' : ZMod N') = (u : ZMod N') then g ((d : ℤ) * h') else 0 := by
    have hconst : ∀ u : (ZMod N')ˣ,
        ∑ z ∈ Finset.univ with vMap (ZMod.unitsMap hN'_dvd z) = u,
          ∑' h' : ℤ, (if (h' : ZMod N') = ((vMap (ZMod.unitsMap hN'_dvd z) : (ZMod N')ˣ) : ZMod N')
            then g ((d : ℤ) * h') else 0) =
        (N.totient / N'.totient : ℕ) •
          ∑' h' : ℤ, if (h' : ZMod N') = (u : ZMod N') then g ((d : ℤ) * h') else 0 := by
      intro u
      have hcongr : ∀ z ∈ Finset.univ.filter
            (fun z : (ZMod N)ˣ ↦ vMap (ZMod.unitsMap hN'_dvd z) = u),
          (∑' h' : ℤ, if (h' : ZMod N') =
            ((vMap (ZMod.unitsMap hN'_dvd z) : (ZMod N')ˣ) : ZMod N')
            then g ((d : ℤ) * h') else 0) =
          (∑' h' : ℤ, if (h' : ZMod N') = (u : ZMod N') then g ((d : ℤ) * h') else 0) := by
        intro z hz
        rw [(Finset.mem_filter.mp hz).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const]
      congr 1
      obtain ⟨w₀, hw₀⟩ := hvMap_bij.2 u
      have hflt : Finset.univ.filter (fun z : (ZMod N)ˣ ↦ vMap (ZMod.unitsMap hN'_dvd z) = u) =
          Finset.univ.filter (fun z : (ZMod N)ˣ ↦ ZMod.unitsMap hN'_dvd z = w₀) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ hvMap_bij.1 (h.trans hw₀.symm), fun h ↦ h ▸ hw₀⟩
      rw [hflt]
      exact card_fiber_zmod_unitsMap hd_dvd_N w₀
    calc ∑ z : (ZMod N)ˣ, ∑' h' : ℤ,
          if (h' : ZMod N') = ((vMap (ZMod.unitsMap hN'_dvd z) : (ZMod N')ˣ) : ZMod N')
            then g ((d : ℤ) * h') else 0
      _ = ∑ u : (ZMod N')ˣ, ∑ z ∈ Finset.univ with vMap (ZMod.unitsMap hN'_dvd z) = u,
          ∑' h' : ℤ, if (h' : ZMod N') = ((vMap (ZMod.unitsMap hN'_dvd z) : (ZMod N')ˣ) : ZMod N')
            then g ((d : ℤ) * h') else 0 :=
        (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
      _ = ∑ u : (ZMod N')ˣ, (N.totient / N'.totient : ℕ) •
          ∑' h' : ℤ, if (h' : ZMod N') = (u : ZMod N') then g ((d : ℤ) * h') else 0 :=
        Finset.sum_congr rfl fun u _ ↦ hconst u
      _ = (N.totient / N'.totient : ℕ) • ∑ u : (ZMod N')ˣ,
          ∑' h' : ℤ, if (h' : ZMod N') = (u : ZMod N') then g ((d : ℤ) * h') else 0 :=
        (Finset.smul_sum).symm
  have hg_d_sum : Summable (fun h' : ℤ ↦ g ((d : ℤ) * h')) :=
    hg_sum.comp_injective (mul_right_injective₀ (by exact_mod_cast hd_pos.ne'))
  have hsum_comm :
      (∑ u : (ZMod N')ˣ, ∑' h' : ℤ,
          if (h' : ZMod N') = (u : ZMod N') then g ((d : ℤ) * h') else 0) ≤
        ∑' h' : ℤ, g ((d : ℤ) * h') := by
    have hmem_sum : ∀ u : (ZMod N')ˣ,
        Summable fun h' : ℤ ↦ if (h' : ZMod N') = (u : ZMod N') then g ((d : ℤ) * h') else 0 :=
      fun u ↦ Summable.of_nonneg_of_le (fun h' ↦ by split_ifs <;> [exact hg_nn _; exact le_rfl])
        (fun h' ↦ by split_ifs <;> [exact le_rfl; exact hg_nn _]) hg_d_sum
    rw [← Summable.tsum_finsetSum (fun u _ ↦ hmem_sum u)]
    refine Summable.tsum_le_tsum (fun h' ↦ ?_) (summable_sum fun u _ ↦ hmem_sum u) hg_d_sum
    by_cases hu : IsUnit (h' : ZMod N')
    · rw [Finset.sum_eq_single hu.unit]
      · simp
      · intro u _ hne
        rw [ite_eq_right]
        intro heq
        exact absurd (Units.ext heq.symm) hne
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero]
      · exact hg_nn _
      · intro u _
        rw [ite_eq_right]
        intro heq
        exact hu (heq ▸ u.isUnit)
  have hscale_tsum : (d : ℝ) * ∑' h' : ℤ, g ((d : ℤ) * h') ≤ ∑' h' : ℤ, g h' := by
    rw [← tsum_mul_left]
    exact (hg_d_sum.mul_left (d : ℝ)).tsum_le_tsum (fun h' ↦ hg_scale hd_pos) hg_sum
  have hdvd_tot : N'.totient ∣ N.totient := Nat.totient_dvd_of_dvd hN'_dvd
  have htot_N_pos : (0 : ℝ) < N.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have htot_N'_pos : (0 : ℝ) < N'.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hN'_pos)
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hcoeff : (N.totient : ℝ)⁻¹ * ((N.totient / N'.totient : ℕ) : ℝ) = (N'.totient : ℝ)⁻¹ := by
    have hnat : ((N.totient / N'.totient : ℕ) : ℝ) = (N.totient : ℝ) / (N'.totient : ℝ) := by
      have hm' : (N'.totient : ℝ) * ((N.totient / N'.totient : ℕ) : ℝ) = (N.totient : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd_tot
      field_simp [htot_N'_pos.ne']
      linarith
    rw [hnat]
    field_simp [htot_N_pos.ne', htot_N'_pos.ne']
  have htot_le : (N.totient : ℝ) ≤ (d : ℝ) * (N'.totient : ℝ) := by
    exact_mod_cast totient_le_mul_totient_of_dvd hd_dvd_N
  calc (N.totient : ℝ)⁻¹ * ∑ z ∈ coprimeUnits N,
        ∑' h : ℤ, (if h ≠ 0 ∧ (N : ℤ) ∣ h * (z : ℤ) + c then g h else 0)
    _ = (N.totient : ℝ)⁻¹ * (((N.totient / N'.totient : ℕ) : ℝ) *
        ∑ u : (ZMod N')ˣ, ∑' h' : ℤ,
          if (h' : ZMod N') = (u : ZMod N') then g ((d : ℤ) * h') else 0) := by
      rw [hsum_z, hsum_u, nsmul_eq_mul]
    _ = (N'.totient : ℝ)⁻¹ * ∑ u : (ZMod N')ˣ, ∑' h' : ℤ,
          if (h' : ZMod N') = (u : ZMod N') then g ((d : ℤ) * h') else 0 := by
      rw [← mul_assoc, hcoeff]
    _ ≤ (N'.totient : ℝ)⁻¹ * ∑' h' : ℤ, g ((d : ℤ) * h') :=
      mul_le_mul_of_nonneg_left hsum_comm (inv_nonneg.mpr htot_N'_pos.le)
    _ = ((d : ℝ) * (N'.totient : ℝ))⁻¹ * ((d : ℝ) * ∑' h' : ℤ, g ((d : ℤ) * h')) := by
      field_simp [hd_real_pos.ne', htot_N'_pos.ne']
    _ ≤ ((d : ℝ) * (N'.totient : ℝ))⁻¹ * ∑' h' : ℤ, g h' := by
      gcongr
    _ ≤ (N.totient : ℝ)⁻¹ * ∑' h : ℤ, g h := by
      have htsum_nn : 0 ≤ ∑' h : ℤ, g h := tsum_nonneg hg_nn
      gcongr

end ModularOrthogonality

/-! ### 1D `UnitAddCircle` Shift-Overlap and Parseval Fourier Identity -/

section CircleParseval

/-- Symmetric one-dimensional shift-overlap kernel
`shiftWindow p u = max (p - u) 0 + max (p - (1 - u)) 0 - p ^ 2`. -/
@[nolint defsWithUnderscore]
def shiftWindow (p : ℝ) (u : ℝ) : ℝ :=
  max (p - u) 0 + max (p - (1 - u)) 0 - p ^ 2

/-- Definitional equation for `shiftWindow`. -/
lemma shiftWindow_def (p u : ℝ) :
    shiftWindow p u = max (p - u) 0 + max (p - (1 - u)) 0 - p ^ 2 := by rfl

/-- At shift $0$, `shiftWindow p 0 = p * (1 - p)` for $p \in [0, 1]$. -/
@[simp]
theorem shiftWindow_zero {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    shiftWindow p 0 = p * (1 - p) := by
  rw [shiftWindow_def, sub_zero, sub_zero, max_eq_left hp.1,
    max_eq_right (sub_nonpos.mpr hp.2), add_zero]
  ring

private lemma volume_real_Ico_inter_Iic {a b c : ℝ} (hab : a ≤ b) :
    volume.real (Ico a b ∩ Iic c) = max (min b c - a) 0 := by
  by_cases hca : c < a
  · have hemp : Ico a b ∩ Iic c = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Iic, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro ⟨hax, _⟩ hxc
      linarith
    rw [hemp, measureReal_empty, max_eq_right]
    exact sub_nonpos.mpr ((min_le_right b c).trans hca.le)
  · push Not at hca
    rcases le_or_gt b c with hbc | hcb
    · have hinter : Ico a b ∩ Iic c = Ico a b :=
        inter_eq_left.mpr fun x hx ↦ hx.2.le.trans hbc
      rw [hinter, Real.volume_real_Ico, min_eq_left hbc, max_eq_left (sub_nonneg.mpr hab)]
    · have hinter : Ico a b ∩ Iic c = Icc a c := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_lt hcb⟩, h2⟩⟩
      rw [hinter, Real.volume_real_Icc, min_eq_right hcb.le, max_eq_left (sub_nonneg.mpr hca)]

/-- Exact shift-overlap integral over $[0, 1)$:
$\int_{[0, 1)} (p - \mathbf{1}_{\le p}(\Delta))(p - \mathbf{1}_{\le p}(\mathrm{fract}(\Delta + u)))
  \,d\Delta = \mathrm{shiftWindow}(p, \mathrm{fract}(u))$. -/
theorem integral_shiftIndicator_mul {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    ∫ Δ in Ico (0 : ℝ) 1,
        (p - if Δ ≤ p then (1 : ℝ) else 0) *
          (p - if Int.fract (Δ + u) ≤ p then (1 : ℝ) else 0) =
      shiftWindow p (Int.fract u) := by
  set v := Int.fract u
  have hv0 : 0 ≤ v := Int.fract_nonneg u
  have hv1 : v < 1 := Int.fract_lt_one u
  have h1v0 : 0 < 1 - v := sub_pos.mpr hv1
  have h1v1 : 1 - v ≤ 1 := sub_le_self 1 hv0
  have hfract_shift : ∀ Δ : ℝ, Int.fract (Δ + u) = Int.fract (Δ + v) := by
    intro Δ
    have hsplit : Δ + u = (Δ + v) + (⌊u⌋ : ℤ) := by linarith [Int.floor_add_fract u]
    rw [hsplit, Int.fract_add_intCast]
  have hinter_eq : Ico (0 : ℝ) 1 = Ico 0 (1 - v) ∪ Ico (1 - v) 1 := by
    ext x
    simp only [Set.mem_Ico, Set.mem_union]
    exact ⟨fun ⟨hx0, hx1⟩ ↦ (lt_or_ge x (1 - v)).elim (fun h ↦ Or.inl ⟨hx0, h⟩)
      (fun h ↦ Or.inr ⟨h, hx1⟩),
      fun h ↦ h.elim (fun ⟨hx0, h⟩ ↦ ⟨hx0, h.trans_le h1v1⟩)
        (fun ⟨h, hx1⟩ ↦ ⟨h1v0.le.trans h, hx1⟩)⟩
  have hdisj : Disjoint (Ico (0 : ℝ) (1 - v)) (Ico (1 - v) 1) := Ico_disjoint_Ico_same
  let f₁ : ℝ → ℝ := fun Δ ↦ if Δ ≤ p then 1 else 0
  let f₂ : ℝ → ℝ := fun Δ ↦ if Int.fract (Δ + u) ≤ p then 1 else 0
  have hf₁_meas : Measurable f₁ :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hf₂_meas : Measurable f₂ :=
    Measurable.ite
      (measurableSet_Iic.preimage (measurable_fract.comp (measurable_id.add_const u)))
      measurable_const measurable_const
  have hf₁_int : IntegrableOn f₁ (Ico 0 1) :=
    IntegrableOn.of_bound measure_Ico_lt_top hf₁_meas.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by dsimp [f₁]; split_ifs <;> norm_num)
  have hf₂_int : IntegrableOn f₂ (Ico 0 1) :=
    IntegrableOn.of_bound measure_Ico_lt_top hf₂_meas.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by dsimp [f₂]; split_ifs <;> norm_num)
  have hf₁₂_int : IntegrableOn (fun Δ ↦ f₁ Δ * f₂ Δ) (Ico 0 1) :=
    IntegrableOn.of_bound measure_Ico_lt_top (hf₁_meas.mul hf₂_meas).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by dsimp [f₁, f₂]; split_ifs <;> norm_num)
  have hc_int : IntegrableOn (fun _ : ℝ ↦ p ^ 2) (Ico 0 1) :=
    integrableOn_const (hs := measure_Ico_lt_top.ne)
  have hexpand : ∀ Δ : ℝ,
      (p - f₁ Δ) * (p - f₂ Δ) = p ^ 2 - p * f₁ Δ - p * f₂ Δ + f₁ Δ * f₂ Δ := fun Δ ↦ by ring
  simp_rw [show (fun Δ ↦ (p - if Δ ≤ p then (1 : ℝ) else 0) *
      (p - if Int.fract (Δ + u) ≤ p then (1 : ℝ) else 0)) =
      fun Δ ↦ p ^ 2 - p * f₁ Δ - p * f₂ Δ + f₁ Δ * f₂ Δ from funext hexpand]
  have hsub1_int : IntegrableOn (fun Δ ↦ p ^ 2 - p * f₁ Δ) (Ico 0 1) :=
    hc_int.sub (hf₁_int.const_mul p)
  have hsub2_int : IntegrableOn (fun Δ ↦ p ^ 2 - p * f₁ Δ - p * f₂ Δ) (Ico 0 1) :=
    hsub1_int.sub (hf₂_int.const_mul p)
  rw [integral_add hsub2_int hf₁₂_int, integral_sub hsub1_int (hf₂_int.const_mul p),
    integral_sub hc_int (hf₁_int.const_mul p),
    integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ, ← measureReal_def,
    Real.volume_real_Ico, sub_zero, max_eq_left zero_le_one, one_mul]
  have hint1 : ∫ Δ in Ico (0 : ℝ) 1, f₁ Δ = p := by
    have heq : f₁ = (Iic p).indicator (fun _ ↦ (1 : ℝ)) := by
      ext Δ; simp [f₁, Set.indicator_apply]
    rw [heq, setIntegral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
      volume_real_Ico_inter_Iic zero_le_one, sub_zero, min_eq_right hp.2, max_eq_left hp.1]
  have hint2_left : ∫ Δ in Ico (0 : ℝ) (1 - v), f₂ Δ = max (p - v) 0 := by
    have hcongr : EqOn f₂ ((Iic (p - v)).indicator (fun _ ↦ (1 : ℝ))) (Ico 0 (1 - v)) := by
      intro Δ hΔ
      have hfr : Int.fract (Δ + u) = Δ + v := by
        rw [hfract_shift, Int.fract_eq_self.mpr ⟨add_nonneg hΔ.1 hv0, by linarith [hΔ.2]⟩]
      simp [f₂, hfr, Set.indicator_apply, le_sub_iff_add_le]
    rw [setIntegral_congr_fun measurableSet_Ico hcongr,
      setIntegral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
      volume_real_Ico_inter_Iic h1v0.le, sub_zero, min_eq_right (sub_le_sub_right hp.2 v)]
  have hint2_right : ∫ Δ in Ico (1 - v) 1, f₂ Δ = min p v := by
    have hcongr : EqOn f₂ ((Iic (p + 1 - v)).indicator (fun _ ↦ (1 : ℝ))) (Ico (1 - v) 1) := by
      intro Δ hΔ
      have hfr : Int.fract (Δ + u) = Δ + v - 1 := by
        rw [hfract_shift, Int.fract_eq_iff]
        exact ⟨by linarith [hΔ.1], by linarith [hΔ.2], 1, by ring⟩
      simp only [f₂, hfr, Set.indicator_apply, Set.mem_Iic]
      split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; linarith)
    rw [setIntegral_congr_fun measurableSet_Ico hcongr,
      setIntegral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
      volume_real_Ico_inter_Iic h1v1]
    rcases le_or_gt p v with hpv | hvp
    · rw [min_eq_right (by linarith), max_eq_left (by linarith [hp.1]), min_eq_left hpv]; ring
    · rw [min_eq_left (by linarith), sub_sub_cancel, max_eq_left hv0, min_eq_right hvp.le]
  have hint2 : ∫ Δ in Ico (0 : ℝ) 1, f₂ Δ = p := by
    rw [hinter_eq, setIntegral_union hdisj measurableSet_Ico
      (hf₂_int.mono_set (by rw [hinter_eq]; exact subset_union_left))
      (hf₂_int.mono_set (by rw [hinter_eq]; exact subset_union_right)), hint2_left, hint2_right]
    rcases le_or_gt p v with hpv | hvp
    · rw [max_eq_right (sub_nonpos.mpr hpv), min_eq_left hpv, zero_add]
    · rw [max_eq_left (sub_nonneg.mpr hvp.le), min_eq_right hvp.le, sub_add_cancel]
  have hint12_left : ∫ Δ in Ico (0 : ℝ) (1 - v), f₁ Δ * f₂ Δ = max (p - v) 0 := by
    have hcongr : EqOn (fun Δ ↦ f₁ Δ * f₂ Δ) ((Iic (p - v)).indicator (fun _ ↦ (1 : ℝ)))
        (Ico 0 (1 - v)) := by
      intro Δ hΔ
      have hfr : Int.fract (Δ + u) = Δ + v := by
        rw [hfract_shift, Int.fract_eq_self.mpr ⟨add_nonneg hΔ.1 hv0, by linarith [hΔ.2]⟩]
      simp only [f₁, f₂, hfr, Set.indicator_apply, Set.mem_Iic]
      split_ifs <;> first | (simp; done) | (exfalso; linarith [hv0])
    rw [setIntegral_congr_fun measurableSet_Ico hcongr,
      setIntegral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
      volume_real_Ico_inter_Iic h1v0.le, sub_zero, min_eq_right (sub_le_sub_right hp.2 v)]
  have hint12_right : ∫ Δ in Ico (1 - v) 1, f₁ Δ * f₂ Δ = max (p - (1 - v)) 0 := by
    have hcongr : EqOn (fun Δ ↦ f₁ Δ * f₂ Δ) ((Iic p).indicator (fun _ ↦ (1 : ℝ)))
        (Ico (1 - v) 1) := by
      intro Δ hΔ
      have hfr : Int.fract (Δ + u) = Δ + v - 1 := by
        rw [hfract_shift, Int.fract_eq_iff]
        exact ⟨by linarith [hΔ.1], by linarith [hΔ.2], 1, by ring⟩
      simp only [f₁, f₂, hfr, Set.indicator_apply, Set.mem_Iic]
      split_ifs <;> first | (simp; done) | (exfalso; linarith [hΔ.1, hΔ.2, hv1])
    rw [setIntegral_congr_fun measurableSet_Ico hcongr,
      setIntegral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
      volume_real_Ico_inter_Iic h1v1, min_eq_right hp.2]
  have hint12 : ∫ Δ in Ico (0 : ℝ) 1, f₁ Δ * f₂ Δ = max (p - v) 0 + max (p - (1 - v)) 0 := by
    rw [hinter_eq, setIntegral_union hdisj measurableSet_Ico
      (hf₁₂_int.mono_set (by rw [hinter_eq]; exact subset_union_left))
      (hf₁₂_int.mono_set (by rw [hinter_eq]; exact subset_union_right)), hint12_left, hint12_right]
  rw [integral_const_mul, integral_const_mul, hint1, hint2, hint12, shiftWindow_def]
  ring

/-- Centered step function on the unit circle `UnitAddCircle`, lifting
$\Delta \mapsto p - \mathbf{1}_{\le p}(\Delta)$ from $[0, 1)$ to $\mathbb{R}/\mathbb{Z}$. -/
@[nolint defsWithUnderscore]
noncomputable def centeredStepCircle (p : ℝ) : UnitAddCircle → ℂ :=
  AddCircle.liftIco 1 0 fun Δ : ℝ ↦ ((p - if Δ ≤ p then (1 : ℝ) else 0 : ℝ) : ℂ)

/-- Definitional equation for `centeredStepCircle`. -/
lemma centeredStepCircle_def (p : ℝ) :
    centeredStepCircle p =
      AddCircle.liftIco 1 0 fun Δ : ℝ ↦ ((p - if Δ ≤ p then (1 : ℝ) else 0 : ℝ) : ℂ) := by rfl

private lemma measurable_centeredStepCircle (p : ℝ) : Measurable (centeredStepCircle p) := by
  let φ : ℝ → ℂ := fun Δ ↦ ((p - if Δ ≤ p then (1 : ℝ) else 0 : ℝ) : ℂ)
  have hφ : Measurable φ :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_const.sub (Measurable.ite measurableSet_Iic measurable_const measurable_const))
  have hcomp : centeredStepCircle p =
      fun x : UnitAddCircle ↦ φ ((AddCircle.measurableEquivIco 1 0 x).1) := rfl
  rw [hcomp]
  exact hφ.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable)

private lemma centeredStepCircle_bound {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (x : UnitAddCircle) :
    ‖centeredStepCircle p x‖ ≤ 1 := by
  dsimp [centeredStepCircle, AddCircle.liftIco, Set.domRestrict]
  rw [Complex.norm_real, Real.norm_eq_abs]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hp.1, hp.2]

private lemma memLp_centeredStepCircle {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    MemLp (centeredStepCircle p) 2 AddCircle.haarAddCircle :=
  MemLp.of_bound (measurable_centeredStepCircle p).aestronglyMeasurable 1
    (ae_of_all _ (centeredStepCircle_bound hp))

private lemma centeredStepCircle_coe_eq_of_mem_Ico {p Δ : ℝ} (hΔ : Δ ∈ Ico (0 : ℝ) 1) :
    centeredStepCircle p (Δ : UnitAddCircle) = ((p - if Δ ≤ p then (1 : ℝ) else 0 : ℝ) : ℂ) := by
  rw [centeredStepCircle_def, AddCircle.liftIco_coe_apply (by simpa using hΔ)]

private lemma centeredStepCircle_coe_eq (p x : ℝ) :
    centeredStepCircle p (x : UnitAddCircle) =
      ((p - if Int.fract x ≤ p then (1 : ℝ) else 0 : ℝ) : ℂ) := by
  have hcoe : (x : UnitAddCircle) = ((Int.fract x : ℝ) : UnitAddCircle) := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨⌊x⌋, by simp only [zsmul_eq_mul, mul_one]; linarith [Int.floor_add_fract x]⟩
  rw [hcoe]
  exact centeredStepCircle_coe_eq_of_mem_Ico ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩

private lemma fourierCoeff_centeredStepCircle_eq {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (h : ℤ) :
    fourierCoeff (centeredStepCircle p) h =
      (∫ x in (0 : ℝ)..1, fourier (-h) (x : UnitAddCircle) * (p : ℂ)) -
        ∫ x in (0 : ℝ)..p, fourier (-h) (x : UnitAddCircle) := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [zero_add, div_one, one_smul]
  have hae : EqOn
      (fun x : ℝ ↦ fourier (-h) (x : UnitAddCircle) • centeredStepCircle p (x : UnitAddCircle))
      (fun x : ℝ ↦ fourier (-h) (x : UnitAddCircle) * (p : ℂ) -
        fourier (-h) (x : UnitAddCircle) * ((if x ≤ p then (1 : ℝ) else 0 : ℝ) : ℂ))
      (Ioo 0 1) := by
    intro x hx
    dsimp only
    rw [smul_eq_mul, centeredStepCircle_coe_eq_of_mem_Ico (Ioo_subset_Ico_self hx)]
    push_cast
    ring
  have hcont : Continuous (fun x : ℝ ↦ fourier (-h) (x : UnitAddCircle)) :=
    (fourier (-h)).continuous.comp (AddCircle.continuous_mk' 1)
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ fourier (-h) (x : UnitAddCircle) * (p : ℂ))
      volume 0 1 := (hcont.mul continuous_const).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ fourier (-h) (x : UnitAddCircle) *
        ((if x ≤ p then (1 : ℝ) else 0 : ℝ) : ℂ)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ 1 (ae_of_all _ fun x ↦ by
      rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs]
      split_ifs <;> norm_num)
    exact (hcont.measurable.mul (Complex.continuous_ofReal.measurable.comp
      (Measurable.ite measurableSet_Iic measurable_const measurable_const))).aestronglyMeasurable
  have hint_eq :
      (∫ x in (0 : ℝ)..1,
          fourier (-h) (x : UnitAddCircle) • centeredStepCircle p (x : UnitAddCircle)) =
        ∫ x in (0 : ℝ)..1,
          (fourier (-h) (x : UnitAddCircle) * (p : ℂ) -
            fourier (-h) (x : UnitAddCircle) * ((if x ≤ p then (1 : ℝ) else 0 : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo hae
  rw [hint_eq, intervalIntegral.integral_sub hint1 hint2]
  congr 1
  have hsplit : (∫ x in (0 : ℝ)..1, fourier (-h) (x : UnitAddCircle) *
      ((if x ≤ p then (1 : ℝ) else 0 : ℝ) : ℂ)) =
      (∫ x in (0 : ℝ)..p, fourier (-h) (x : UnitAddCircle) *
        ((if x ≤ p then (1 : ℝ) else 0 : ℝ) : ℂ)) +
      (∫ x in p..1, fourier (-h) (x : UnitAddCircle) *
        ((if x ≤ p then (1 : ℝ) else 0 : ℝ) : ℂ)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint2.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hp.1, hp.2⟩))))
      (hint2.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hp.1, hp.2⟩))))).symm
  rw [hsplit]
  have hleft : (∫ x in (0 : ℝ)..p, fourier (-h) (x : UnitAddCircle) *
      ((if x ≤ p then (1 : ℝ) else 0 : ℝ) : ℂ)) =
      ∫ x in (0 : ℝ)..p, fourier (-h) (x : UnitAddCircle) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hp.1] at hx
    simp [hx.2]
  have hright : (∫ x in p..1, fourier (-h) (x : UnitAddCircle) *
      ((if x ≤ p then (1 : ℝ) else 0 : ℝ) : ℂ)) = 0 := by
    rw [intervalIntegral.integral_of_le hp.2]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    simp [not_le.mpr hx.1]
  rw [hleft, hright, add_zero]

/-- The $0$-th Fourier coefficient of `centeredStepCircle p` vanishes for $p \in [0, 1]$. -/
@[simp]
theorem fourierCoeff_centeredStepCircle_zero {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    fourierCoeff (centeredStepCircle p) 0 = 0 := by
  rw [fourierCoeff_centeredStepCircle_eq hp 0]
  simp

/-- Exact closed form for the $h$-th Fourier coefficient of `centeredStepCircle p` ($h \ne 0$). -/
theorem fourierCoeff_centeredStepCircle_ne_zero {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    {h : ℤ} (hh : h ≠ 0) :
    fourierCoeff (centeredStepCircle p) h =
      (Complex.exp (-2 * Real.pi * Complex.I * (h : ℂ) * (p : ℂ)) - 1) /
        (2 * Real.pi * Complex.I * (h : ℂ)) := by
  rw [fourierCoeff_centeredStepCircle_eq hp h]
  have h1 : (∫ x in (0 : ℝ)..1, fourier (-h) (x : UnitAddCircle) * (p : ℂ)) = 0 := by
    have hcoeff := fourierCoeff_fourier (T := (1 : ℝ)) 0
    have h0 : fourierCoeff (fourier 0 : UnitAddCircle → ℂ) h = 0 := by
      rw [hcoeff]
      simp [hh.symm]
    rw [fourierCoeff_eq_intervalIntegral _ _ 0] at h0
    simp only [zero_add, one_div_one, one_smul, smul_eq_mul, fourier_zero, mul_one] at h0
    rw [intervalIntegral.integral_mul_const, h0, zero_mul]
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ has_antideriv_at_fourier_neg (T := (1 : ℝ)) inferInstance hh x)
    (((fourier (-h)).continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 p)
  rw [h1, zero_sub, h2, ← mul_sub, show ((0 : ℝ) : UnitAddCircle) = 0 from AddCircle.coe_zero _,
    fourier_eval_zero, fourier_coe_apply]
  push_cast
  have hden : (2 : ℂ) * Real.pi * Complex.I * (h : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr hh)
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hden]

/-- Squared modulus of the $h$-th Fourier coefficient of `centeredStepCircle p` for $h \ne 0$:
$\|\widehat{f_p}(h)\|^2 = \frac{\sin^2(\pi h p)}{(\pi h)^2}$. -/
theorem norm_sq_fourierCoeff_centeredStepCircle {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    {h : ℤ} (hh : h ≠ 0) :
    ‖fourierCoeff (centeredStepCircle p) h‖ ^ 2 =
      (Real.sin (Real.pi * (h : ℝ) * p)) ^ 2 / (Real.pi * (h : ℝ)) ^ 2 := by
  rw [fourierCoeff_centeredStepCircle_ne_zero hp hh]
  set θ : ℝ := Real.pi * (h : ℝ) * p
  have hexp_split :
      Complex.exp (-2 * Real.pi * Complex.I * (h : ℂ) * (p : ℂ)) - 1 =
        Complex.exp (-((θ : ℂ) * Complex.I)) * (-2 * Complex.I * (Real.sin θ : ℂ)) := by
    have hsin : (Real.sin θ : ℂ) =
        (Complex.exp (-((θ : ℂ) * Complex.I)) - Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.I / 2 := by
      rw [Complex.ofReal_sin, Complex.sin, neg_mul]
    rw [hsin]
    have htheta : (θ : ℂ) = Real.pi * (h : ℂ) * (p : ℂ) := by
      simp [θ]
    have he1 : Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have he2 : Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp (-((θ : ℂ) * Complex.I)) =
        Complex.exp (-2 * Real.pi * Complex.I * (h : ℂ) * (p : ℂ)) := by
      rw [← Complex.exp_add, htheta]
      congr 1
      ring
    calc Complex.exp (-2 * Real.pi * Complex.I * (h : ℂ) * (p : ℂ)) - 1
      _ = Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp (-((θ : ℂ) * Complex.I)) -
            Complex.exp (-((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [he1, he2]
      _ = Complex.exp (-((θ : ℂ) * Complex.I)) *
            (-2 * Complex.I *
              ((Complex.exp (-((θ : ℂ) * Complex.I)) - Complex.exp ((θ : ℂ) * Complex.I)) *
                Complex.I / 2)) := by
        ring_nf
        rw [Complex.I_sq]
        ring
  rw [hexp_split,
    show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show (2 : ℂ) * Real.pi * Complex.I * (h : ℂ) =
      (((2 * Real.pi * (h : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  simp only [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_neg,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    div_pow, mul_pow, sq_abs]
  ring_nf

/-- Complex Fourier series representation of `shiftWindow p (Int.fract u)` on `UnitAddCircle`:
for $p \in [0, 1]$ and $u \in \mathbb{R}$,
$\sum_{h \in \mathbb{Z} \setminus \{0\}} \frac{\sin^2(\pi h p)}{(\pi h)^2} e^{2\pi i h u}
  = \mathrm{shiftWindow}(p, \mathrm{fract}(u))$. -/
theorem shiftWindow_eq_tsum_fourier {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    HasSum
      (fun h : {h : ℤ // h ≠ 0} ↦
        (((Real.sin (Real.pi * (h.1 : ℝ) * p)) ^ 2 / (Real.pi * (h.1 : ℝ)) ^ 2 : ℝ) : ℂ) *
          fourier h.1 (u : UnitAddCircle))
      ((shiftWindow p (Int.fract u) : ℝ) : ℂ) := by
  let f : UnitAddCircle → ℂ := centeredStepCircle p
  let g : UnitAddCircle → ℂ := fun t ↦ centeredStepCircle p (t + (u : UnitAddCircle))
  have hf_mem : MemLp f 2 AddCircle.haarAddCircle := memLp_centeredStepCircle hp
  have hg_meas : Measurable g :=
    (measurable_centeredStepCircle p).comp (measurable_id.add_const (u : UnitAddCircle))
  have hg_mem : MemLp g 2 AddCircle.haarAddCircle :=
    MemLp.of_bound hg_meas.aestronglyMeasurable 1
      (ae_of_all _ fun t ↦ centeredStepCircle_bound hp (t + (u : UnitAddCircle)))
  let xLp : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) := hf_mem.toLp f
  let yLp : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) := hg_mem.toLp g
  have hhas := (fourierBasis (T := (1 : ℝ))).hasSum_inner_mul_inner xLp yLp
  have hinner_xy : inner ℂ xLp yLp = ((shiftWindow p (Int.fract u) : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def]
    have hcongr : (fun t : UnitAddCircle ↦ inner ℂ (xLp t) (yLp t)) =ᵐ[AddCircle.haarAddCircle]
        fun t : UnitAddCircle ↦ f t * g t := by
      filter_upwards [hf_mem.coeFn_toLp, hg_mem.coeFn_toLp] with t htx hty
      rw [htx, hty, RCLike.inner_apply']
      have hf_real : starRingEnd ℂ (f t) = f t := by
        dsimp [f, centeredStepCircle, AddCircle.liftIco, Set.domRestrict]
        exact Complex.conj_ofReal _
      rw [hf_real]
    rw [integral_congr_ae hcongr, AddCircle.integral_haarAddCircle, inv_one, one_smul,
      ← UnitAddCircle.integral_preimage 0, zero_add]
    have hIoc_Ico : (∫ Δ in Ioc (0 : ℝ) 1, f (Δ : UnitAddCircle) * g (Δ : UnitAddCircle)) =
        ∫ Δ in Ico (0 : ℝ) 1,
          (((p - if Δ ≤ p then (1 : ℝ) else 0) *
            (p - if Int.fract (Δ + u) ≤ p then (1 : ℝ) else 0) : ℝ) : ℂ) := by
      have hae : EqOn (fun Δ : ℝ ↦ f (Δ : UnitAddCircle) * g (Δ : UnitAddCircle))
          (fun Δ : ℝ ↦ (((p - if Δ ≤ p then (1 : ℝ) else 0) *
            (p - if Int.fract (Δ + u) ≤ p then (1 : ℝ) else 0) : ℝ) : ℂ)) (Ioo 0 1) := by
        intro Δ hΔ
        dsimp [f, g]
        rw [centeredStepCircle_coe_eq_of_mem_Ico (Ioo_subset_Ico_self hΔ),
          ← QuotientAddGroup.mk_add, centeredStepCircle_coe_eq]
        push_cast
        rfl
      rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ico]
      exact setIntegral_congr_fun measurableSet_Ioo hae
    rw [hIoc_Ico, integral_complex_ofReal, integral_shiftIndicator_mul hp u]
  have hterm_g : ∀ h : ℤ, fourierCoeff g h = fourier h (u : UnitAddCircle) * fourierCoeff f h := by
    intro h
    change (∫ t : UnitAddCircle,
        fourier (-h) t • centeredStepCircle p (t + (u : UnitAddCircle))
          ∂AddCircle.haarAddCircle) =
      fourier h (u : UnitAddCircle) *
        ∫ t : UnitAddCircle, fourier (-h) t • centeredStepCircle p t ∂AddCircle.haarAddCircle
    have hfun : (fun t : UnitAddCircle ↦
        fourier (-h) (t + (u : UnitAddCircle) - (u : UnitAddCircle)) •
          centeredStepCircle p (t + (u : UnitAddCircle))) =
        fun t : UnitAddCircle ↦
          fourier (-h) t • centeredStepCircle p (t + (u : UnitAddCircle)) := by
      funext t
      rw [add_sub_cancel_right]
    have hshift : (∫ t : UnitAddCircle,
        fourier (-h) t • centeredStepCircle p (t + (u : UnitAddCircle))
          ∂AddCircle.haarAddCircle) =
        ∫ t : UnitAddCircle,
          fourier (-h) (t - (u : UnitAddCircle)) • centeredStepCircle p t
            ∂AddCircle.haarAddCircle := by
      rw [← hfun]
      exact MeasureTheory.integral_add_right_eq_self
        (fun t : UnitAddCircle ↦
          fourier (-h) (t - (u : UnitAddCircle)) • centeredStepCircle p t)
        (u : UnitAddCircle) (μ := AddCircle.haarAddCircle)
    rw [hshift]
    have hmul : (fun t : UnitAddCircle ↦
        fourier (-h) (t - (u : UnitAddCircle)) • centeredStepCircle p t) =
        fun t : UnitAddCircle ↦
          fourier h (u : UnitAddCircle) * (fourier (-h) t • centeredStepCircle p t) := by
      funext t
      rw [smul_eq_mul, smul_eq_mul, fourier_apply, fourier_apply, fourier_apply,
        smul_sub, sub_eq_add_neg, ← neg_smul, neg_neg, AddCircle.toCircle_add, Circle.coe_mul]
      ring
    rw [hmul, integral_const_mul]
  have hterm : ∀ h : ℤ,
      inner ℂ xLp (fourierBasis h) * inner ℂ (fourierBasis h) yLp =
        (‖fourierCoeff f h‖ ^ 2 : ℂ) * fourier h (u : UnitAddCircle) := by
    intro h
    rw [← inner_conj_symm xLp (fourierBasis h),
      ← (fourierBasis (T := (1 : ℝ))).repr_apply_apply xLp h,
      ← (fourierBasis (T := (1 : ℝ))).repr_apply_apply yLp h,
      fourierBasis_repr xLp h, fourierBasis_repr yLp h]
    change starRingEnd ℂ (fourierCoeff xLp h) * fourierCoeff yLp h = _
    rw [fourierCoeff_congr_ae hf_mem.coeFn_toLp, fourierCoeff_congr_ae hg_mem.coeFn_toLp,
      hterm_g h, ← mul_assoc, mul_right_comm, RCLike.conj_mul]
    rfl
  rw [hinner_xy] at hhas
  simp_rw [hterm] at hhas
  have hdrop := (hasSum_subtype_iff_of_support_subset (s := {h : ℤ | h ≠ 0})
    (f := fun h : ℤ ↦ (‖fourierCoeff f h‖ ^ 2 : ℂ) * fourier h (u : UnitAddCircle))
    (fun h hh ↦ by
      by_contra h0
      rw [Set.mem_ofPred_eq, not_not] at h0
      subst h0
      apply hh
      simp [f, fourierCoeff_centeredStepCircle_zero hp, -fourier_apply])).mpr hhas
  have hcoeff_sq : ∀ {h : ℤ}, h ≠ 0 →
      ‖fourierCoeff f h‖ ^ 2 = (Real.sin (Real.pi * (h : ℝ) * p)) ^ 2 / (Real.pi * (h : ℝ)) ^ 2 :=
    fun hh ↦ norm_sq_fourierCoeff_centeredStepCircle hp hh
  refine hdrop.congr_fun fun ⟨h, hh⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← Complex.ofReal_pow, hcoeff_sq hh]

/-- Real cosine Fourier series representation of `shiftWindow p (Int.fract u)`:
for $p \in [0, 1]$ and $u \in \mathbb{R}$,
$\sum_{h \in \mathbb{Z} \setminus \{0\}} \frac{\sin^2(\pi h p)}{(\pi h)^2} \cos(2\pi h u)
  = \mathrm{shiftWindow}(p, \mathrm{fract}(u))$. -/
theorem hasSum_shiftWindow_cos {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    HasSum
      (fun h : {h : ℤ // h ≠ 0} ↦
        ((Real.sin (Real.pi * (h.1 : ℝ) * p)) ^ 2 / (Real.pi * (h.1 : ℝ)) ^ 2) *
          Real.cos (2 * Real.pi * (h.1 : ℝ) * u))
      (shiftWindow p (Int.fract u)) := by
  have hre := Complex.reCLM.hasSum (shiftWindow_eq_tsum_fourier hp u)
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  refine hre.congr_fun fun ⟨h, _⟩ ↦ ?_
  rw [Complex.re_ofReal_mul, fourier_coe_apply]
  congr 1
  have harg : (2 : ℂ) * Real.pi * Complex.I * (h : ℂ) * (u : ℂ) / (1 : ℝ) =
      (((2 * Real.pi * (h : ℝ) * u : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

/-- `tsum` form of the real cosine Fourier identity for `shiftWindow`. -/
theorem shiftWindow_eq_tsum_fourier_real {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    shiftWindow p (Int.fract u) =
      ∑' h : {h : ℤ // h ≠ 0},
        ((Real.sin (Real.pi * (h.1 : ℝ) * p)) ^ 2 / (Real.pi * (h.1 : ℝ)) ^ 2) *
          Real.cos (2 * Real.pi * (h.1 : ℝ) * u) :=
  (hasSum_shiftWindow_cos hp u).tsum_eq.symm

/-- Exact Parseval evaluation at $u = 0$: for every $p \in [0, 1]$,
$\sum_{h \in \mathbb{Z} \setminus \{0\}} \frac{\sin^2(\pi h p)}{(\pi h)^2} = p (1 - p)$. -/
theorem hasSum_sq_sin_div_pi_sq {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasSum
      (fun h : {h : ℤ // h ≠ 0} ↦
        (Real.sin (Real.pi * (h.1 : ℝ) * p)) ^ 2 / (Real.pi * (h.1 : ℝ)) ^ 2)
      (p * (1 - p)) := by
  have h0 := hasSum_shiftWindow_cos hp 0
  simp only [mul_zero, Real.cos_zero, mul_one, Int.fract_zero, shiftWindow_zero hp] at h0
  exact h0

/-- Absolute bound on the shift-overlap kernel: for $p \in [0, 1]$ and $u \in \mathbb{R}$,
$|\mathrm{shiftWindow}(p, \mathrm{fract}(u))| \le p(1 - p)$. -/
theorem abs_shiftWindow_le {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    |shiftWindow p (Int.fract u)| ≤ p * (1 - p) := by
  have hsum_cos := hasSum_shiftWindow_cos hp u
  have hsum_abs := hasSum_sq_sin_div_pi_sq hp
  rw [← hsum_cos.tsum_eq, ← hsum_abs.tsum_eq, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsum_cos.summable.norm).trans ?_
  refine hsum_cos.summable.norm.tsum_le_tsum (fun ⟨h, _⟩ ↦ ?_) hsum_abs.summable
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact mul_le_of_le_one_right (div_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.abs_cos_le_one _)

end CircleParseval

end Papers.arxiv_2503_05334

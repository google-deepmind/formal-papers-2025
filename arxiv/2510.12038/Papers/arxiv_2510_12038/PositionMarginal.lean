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
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2510_12038.FeynmanFormula

/-!
# Position Marginals and Basis Probability-Difference Representation

This file formalizes the position marginal probability distribution `Ξ_n` of a one-dimensional
discrete-time quantum walk together with its rescaled step-integral representation, as well as the
representation of basis-started homogeneous rotation walk amplitudes as signed differences of
joint probabilities of the Markov additive pair `(S_n, T_n)`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.12038».posPMF`, `Papers.«arxiv-2510.12038».xiLaw`: position marginal PMF and
  probability measure on `ℤ` for unit-norm states and homogeneous rotation walks.
* `Papers.«arxiv-2510.12038».sum_Ioc_eq_mul_intervalIntegral_ceil`,
  `Papers.«arxiv-2510.12038».xiLaw_real_Ioc_eq_intervalIntegral`: discrete-to-continuous
  step-integral identity and rescaled interval probability formula for `Ξ_n / n`.
* `Papers.«arxiv-2510.12038».rotQuantumWalk_basisVec_same`,
  `Papers.«arxiv-2510.12038».rotQuantumWalk_basisVec_neg`,
  `Papers.«arxiv-2510.12038».rotQuantumWalk_basisVec_eq_prob_sub`: Feynman probability-difference
  formulas for basis-started homogeneous rotation quantum walks.

## Source correspondence

Formalizes Section 3.1 (up to the probability-difference representation) of `arXiv:2510.12038v2`:
* Section 3.1 (`\label{eq: Psin}`, `\label{eqns: quantum_walk_cdf}`, `Section3.tex` lines 5–32):
  `posPMF`, `xiLaw`, `xiLaw_real_singleton`, `sum_Ioc_eq_mul_intervalIntegral_ceil`,
  `xiLaw_real_Ioc_eq_sum`, `xiLaw_real_Ioc_eq_intervalIntegral`.
* Section 3.1, Proposition (`\label{eqns: Feynman_Formula_Probability_difference}`, lines 53–72):
  `rotQuantumWalk_basisVec_same`, `rotQuantumWalk_basisVec_neg`,
  `rotQuantumWalk_basisVec_eq_prob_sub`.

## Formalization notes

None.
-/

public section

open scoped NNReal ENNReal Nat ComplexConjugate Matrix
open MeasureTheory ProbabilityTheory Filter Topology

namespace Papers.arxiv_2510_12038

/-! ### Position marginal law `Ξ_n` and step-integral identity -/

private lemma hasSum_posPMF_aux (ψ : StateSpace) (hψ : ‖ψ‖ = 1) :
    HasSum (fun x : ℤ ↦ ENNReal.ofReal (‖ψ (x, 1)‖ ^ 2 + ‖ψ (x, -1)‖ ^ 2)) 1 := by
  have hprod := summable_norm_sq_state ψ
  have hsum_real : Summable fun x : ℤ ↦ ‖ψ (x, 1)‖ ^ 2 + ‖ψ (x, -1)‖ ^ 2 := by
    have hf := ((summable_prod_of_nonneg (f := fun p : ℤ × ℤˣ ↦ ‖ψ p‖ ^ 2)
      (fun _ ↦ sq_nonneg _)).mp hprod).2
    exact hf.congr fun x ↦ by rw [tsum_fintype, sum_unitsInt]
  have htsum_eq : ∑' x : ℤ, (‖ψ (x, 1)‖ ^ 2 + ‖ψ (x, -1)‖ ^ 2) = 1 := by
    have h1 := norm_sq_eq_tsum_state ψ
    rw [hψ, one_pow] at h1
    rw [h1, hprod.tsum_prod' (fun _ ↦ (hasSum_fintype _).summable)]
    exact tsum_congr fun x ↦ by rw [tsum_fintype, sum_unitsInt]
  have h_enn : ∑' x : ℤ, ENNReal.ofReal (‖ψ (x, 1)‖ ^ 2 + ‖ψ (x, -1)‖ ^ 2) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real, htsum_eq,
      ENNReal.ofReal_one]
  rw [← h_enn]
  exact CompleteLattice.summable.hasSum

/-- Position marginal probability mass function on `ℤ` associated to a unit-norm quantum state
`ψ : StateSpace`, assigning mass `‖ψ (x, 1)‖ ^ 2 + ‖ψ (x, -1)‖ ^ 2` to site `x`. -/
noncomputable def posPMF (ψ : StateSpace) (hψ : ‖ψ‖ = 1) : PMF ℤ :=
  ⟨fun x ↦ ENNReal.ofReal (‖ψ (x, 1)‖ ^ 2 + ‖ψ (x, -1)‖ ^ 2), hasSum_posPMF_aux ψ hψ⟩

@[simp]
theorem posPMF_apply (ψ : StateSpace) (hψ : ‖ψ‖ = 1) (x : ℤ) :
    posPMF ψ hψ x = ENNReal.ofReal (‖ψ (x, 1)‖ ^ 2 + ‖ψ (x, -1)‖ ^ 2) := by rfl

/-- Singleton real probability under `(posPMF ψ hψ).toMeasure`. -/
@[simp]
theorem posPMF_toMeasure_real_singleton (ψ : StateSpace) (hψ : ‖ψ‖ = 1) (x : ℤ) :
    (posPMF ψ hψ).toMeasure.real {x} = ‖ψ (x, 1)‖ ^ 2 + ‖ψ (x, -1)‖ ^ 2 := by
  have hsing := PMF.toMeasure_apply_singleton (posPMF ψ hψ) x (MeasurableSet.singleton x)
  rw [measureReal_def, hsing, posPMF_apply, ENNReal.toReal_ofReal (by positivity)]

/-- Position marginal law `Ξ_n` on `ℤ` at step `n` of the homogeneous rotation quantum walk with
angle `θ` starting from a unit-norm state `ψ₀`. -/
noncomputable def xiLaw (θ : ℝ) (ψ₀ : StateSpace) (hψ₀ : ‖ψ₀‖ = 1) (n : ℕ) : Measure ℤ :=
  (posPMF (rotQuantumWalk θ ψ₀ n) (by simp [hψ₀])).toMeasure

theorem xiLaw_def (θ : ℝ) (ψ₀ : StateSpace) (hψ₀ : ‖ψ₀‖ = 1) (n : ℕ) :
    xiLaw θ ψ₀ hψ₀ n = (posPMF (rotQuantumWalk θ ψ₀ n) (by simp [hψ₀])).toMeasure := by rfl

/-- For every step `n`, `xiLaw θ ψ₀ hψ₀ n` is a probability measure on `ℤ`. -/
instance instIsProbabilityMeasureXiLaw (θ : ℝ) (ψ₀ : StateSpace) (hψ₀ : ‖ψ₀‖ = 1) (n : ℕ) :
    IsProbabilityMeasure (xiLaw θ ψ₀ hψ₀ n) := by
  rw [xiLaw_def]; infer_instance

/-- At site `x : ℤ`, `xiLaw θ ψ₀ hψ₀ n` assigns real probability
`‖rotQuantumWalk θ ψ₀ n (x, 1)‖ ^ 2 + ‖rotQuantumWalk θ ψ₀ n (x, -1)‖ ^ 2`. -/
@[simp]
theorem xiLaw_real_singleton (θ : ℝ) (ψ₀ : StateSpace) (hψ₀ : ‖ψ₀‖ = 1) (n : ℕ) (x : ℤ) :
    (xiLaw θ ψ₀ hψ₀ n).real {x} =
      ‖rotQuantumWalk θ ψ₀ n (x, 1)‖ ^ 2 + ‖rotQuantumWalk θ ψ₀ n (x, -1)‖ ^ 2 := by
  rw [xiLaw_def, posPMF_toMeasure_real_singleton]

private lemma ceil_mul_eq_on_Ioc {n : ℕ} (hn : 1 ≤ n) (k : ℤ) {a : ℝ}
    (ha : a ∈ Set.Ioc ((k : ℝ) / (n : ℝ)) (((k + 1 : ℤ) : ℝ) / (n : ℝ))) :
    ⌈a * (n : ℝ)⌉ = k + 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Int.ceil_eq_iff]
  rcases ha with ⟨ha1, ha2⟩
  rw [div_lt_iff₀ hn_pos] at ha1
  rw [le_div_iff₀ hn_pos] at ha2
  push_cast at ha2 ⊢
  exact ⟨by linarith, ha2⟩

/-- Any lattice function composed with `a ↦ ⌈a * n⌉` is interval-integrable on
`((k₁ : ℝ) / n)..((k₂ : ℝ) / n)` for `n ≥ 1` and `k₁ ≤ k₂`. -/
theorem intervalIntegrable_ceil_mul {E : Type*} [NormedAddCommGroup E]
    (g : ℤ → E) {n : ℕ} (hn : 1 ≤ n) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    IntervalIntegrable (fun a : ℝ ↦ g ⌈a * (n : ℝ)⌉) volume
      ((k₁ : ℝ) / (n : ℝ)) ((k₂ : ℝ) / (n : ℝ)) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hk)
  have hk₂ : k₂ = k₁ + (m : ℤ) := by omega
  subst hk₂; clear hm hk
  induction m with
  | zero => simp
  | succ m ih =>
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    set k : ℤ := k₁ + (m : ℤ)
    have hle : (k : ℝ) / (n : ℝ) ≤ ((k + 1 : ℤ) : ℝ) / (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ hn_pos.le; push_cast; linarith
    have hstep : IntervalIntegrable (fun a : ℝ ↦ g ⌈a * (n : ℝ)⌉) volume
        ((k : ℝ) / (n : ℝ)) (((k + 1 : ℤ) : ℝ) / (n : ℝ)) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      exact (integrableOn_const (C := g (k + 1)) (hs := by simp)).congr_fun
        (fun a ha ↦ congr_arg g (ceil_mul_eq_on_Ioc hn k ha).symm) measurableSet_Ioc
    have hcast : ((k₁ + ↑(m + 1) : ℤ) : ℝ) = ((k + 1 : ℤ) : ℝ) := by push_cast [k]; ring
    rw [hcast]
    exact ih.trans hstep

/-- Discrete sums over `Finset.Ioc k₁ k₂` equal `(n : ℝ)` times the step-function interval integral
of `a ↦ g ⌈a * n⌉` over `((k₁ : ℝ) / n)..((k₂ : ℝ) / n)`. -/
theorem sum_Ioc_eq_mul_intervalIntegral_ceil {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : ℤ → E) {n : ℕ} (hn : 1 ≤ n)
    {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    ∑ x ∈ Finset.Ioc k₁ k₂, g x =
      (n : ℝ) • ∫ a in ((k₁ : ℝ) / (n : ℝ))..((k₂ : ℝ) / (n : ℝ)), g ⌈a * (n : ℝ)⌉ := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hk)
  have hk₂ : k₂ = k₁ + (m : ℤ) := by omega
  subst hk₂; clear hm hk
  induction m with
  | zero => simp
  | succ m ih =>
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    set k : ℤ := k₁ + (m : ℤ)
    have hk_le : k₁ ≤ k := by omega
    have hIoc : Finset.Ioc k₁ (k₁ + ↑(m + 1)) = insert (k + 1) (Finset.Ioc k₁ k) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Ioc k₁ k := by simp
    rw [hIoc, Finset.sum_insert hnotmem, ih]
    have hle : (k : ℝ) / (n : ℝ) ≤ ((k + 1 : ℤ) : ℝ) / (n : ℝ) := by
      apply div_le_div_of_nonneg_right _ hn_pos.le; push_cast; linarith
    have hint1 := intervalIntegrable_ceil_mul g hn hk_le
    have hint2 : IntervalIntegrable (fun a : ℝ ↦ g ⌈a * (n : ℝ)⌉) volume
        ((k : ℝ) / (n : ℝ)) (((k + 1 : ℤ) : ℝ) / (n : ℝ)) := by
      simpa [k, add_assoc] using intervalIntegrable_ceil_mul g hn (show k ≤ k + 1 by omega)
    have hcast : ((k₁ + ↑(m + 1) : ℤ) : ℝ) = ((k + 1 : ℤ) : ℝ) := by push_cast [k]; ring
    rw [hcast, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, smul_add]
    set invN : ℝ := 1 / (n : ℝ)
    have hstep_int :
        (∫ a in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℤ) : ℝ) / (n : ℝ)), g ⌈a * (n : ℝ)⌉) =
          invN • g (k + 1) := by
      rw [intervalIntegral.integral_of_le hle,
        setIntegral_congr_fun measurableSet_Ioc
          (fun a ha ↦ congr_arg g (ceil_mul_eq_on_Ioc hn k ha)),
        setIntegral_const (g (k + 1)), Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
      have hlen : ((k + 1 : ℤ) : ℝ) / (n : ℝ) - (k : ℝ) / (n : ℝ) = invN := by
        dsimp [invN]; push_cast; ring
      rw [hlen]
    rw [hstep_int, ← mul_smul, show (n : ℝ) * invN = 1 from mul_one_div_cancel hn_ne,
      one_smul, add_comm]

private lemma measureReal_coe_finset (μ : Measure ℤ) [IsFiniteMeasure μ] (S : Finset ℤ) :
    μ.real (S : Set ℤ) = ∑ x ∈ S, μ.real {x} := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, measureReal_union
      (Set.disjoint_singleton_left.mpr (by simpa using ha)) MeasurableSet.of_discrete,
      Finset.sum_insert ha, ih]

/-- Real measure of `{x : ℤ | n * y₁ < x ∧ x ≤ n * y₂}` under `(posPMF ψ hψ).toMeasure` equals the
finite sum over `Finset.Ioc ⌊n * y₁⌋ ⌊n * y₂⌋`. -/
theorem posPMF_toMeasure_real_Ioc_eq_sum (ψ : StateSpace) (hψ : ‖ψ‖ = 1) (n : ℕ) (y₁ y₂ : ℝ) :
    (posPMF ψ hψ).toMeasure.real {x : ℤ | (n : ℝ) * y₁ < (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) * y₂} =
      ∑ x ∈ Finset.Ioc ⌊(n : ℝ) * y₁⌋ ⌊(n : ℝ) * y₂⌋,
        (‖ψ (x, 1)‖ ^ 2 + ‖ψ (x, -1)‖ ^ 2) := by
  have hset :
      {x : ℤ | (n : ℝ) * y₁ < (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) * y₂} =
        ((Finset.Ioc ⌊(n : ℝ) * y₁⌋ ⌊(n : ℝ) * y₂⌋ : Finset ℤ) : Set ℤ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ioc, Int.floor_lt, Int.le_floor]
  rw [hset, measureReal_coe_finset]
  exact Finset.sum_congr rfl fun x _ ↦ posPMF_toMeasure_real_singleton ψ hψ x

/-- Step-integral identity for squared state amplitudes over `Finset.Ioc ⌊n * y₁⌋ ⌊n * y₂⌋`. -/
theorem sum_posPMF_Ioc_eq_intervalIntegral (ψ : StateSpace) {n : ℕ} (hn : 1 ≤ n)
    {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    ∑ x ∈ Finset.Ioc ⌊(n : ℝ) * y₁⌋ ⌊(n : ℝ) * y₂⌋, (‖ψ (x, 1)‖ ^ 2 + ‖ψ (x, -1)‖ ^ 2) =
      (n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
        (‖ψ (⌈a * (n : ℝ)⌉, 1)‖ ^ 2 + ‖ψ (⌈a * (n : ℝ)⌉, -1)‖ ^ 2) := by
  have hk : ⌊(n : ℝ) * y₁⌋ ≤ ⌊(n : ℝ) * y₂⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg n))
  simpa [smul_eq_mul] using
    sum_Ioc_eq_mul_intervalIntegral_ceil (fun x ↦ ‖ψ (x, 1)‖ ^ 2 + ‖ψ (x, -1)‖ ^ 2) hn hk

/-- Rescaled interval probability `(xiLaw θ ψ₀ hψ₀ n).real {x | n * y₁ < x ≤ n * y₂}` as a discrete
sum over `Finset.Ioc ⌊n * y₁⌋ ⌊n * y₂⌋`. -/
theorem xiLaw_real_Ioc_eq_sum (θ : ℝ) (ψ₀ : StateSpace) (hψ₀ : ‖ψ₀‖ = 1) (n : ℕ) (y₁ y₂ : ℝ) :
    (xiLaw θ ψ₀ hψ₀ n).real {x : ℤ | (n : ℝ) * y₁ < (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) * y₂} =
      ∑ x ∈ Finset.Ioc ⌊(n : ℝ) * y₁⌋ ⌊(n : ℝ) * y₂⌋,
        (‖rotQuantumWalk θ ψ₀ n (x, 1)‖ ^ 2 + ‖rotQuantumWalk θ ψ₀ n (x, -1)‖ ^ 2) := by
  rw [xiLaw_def, posPMF_toMeasure_real_Ioc_eq_sum]

/-- Rescaled interval probability `(xiLaw θ ψ₀ hψ₀ n).real {x | n * y₁ < x ≤ n * y₂}` expressed as
`(n : ℝ)` times the step-function interval integral over `[⌊n * y₁⌋ / n, ⌊n * y₂⌋ / n]`. -/
theorem xiLaw_real_Ioc_eq_intervalIntegral (θ : ℝ) (ψ₀ : StateSpace) (hψ₀ : ‖ψ₀‖ = 1)
    {n : ℕ} (hn : 1 ≤ n) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    (xiLaw θ ψ₀ hψ₀ n).real {x : ℤ | (n : ℝ) * y₁ < (x : ℝ) ∧ (x : ℝ) ≤ (n : ℝ) * y₂} =
      (n : ℝ) * ∫ a in ((⌊(n : ℝ) * y₁⌋ : ℝ) / (n : ℝ))..((⌊(n : ℝ) * y₂⌋ : ℝ) / (n : ℝ)),
        (‖rotQuantumWalk θ ψ₀ n (⌈a * (n : ℝ)⌉, 1)‖ ^ 2 +
          ‖rotQuantumWalk θ ψ₀ n (⌈a * (n : ℝ)⌉, -1)‖ ^ 2) := by
  rw [xiLaw_real_Ioc_eq_sum, sum_posPMF_Ioc_eq_intervalIntegral _ hn hy]

/-! ### Feynman probability-difference representation for basis initial states -/

/-- Any probability space carrying i.i.d. `Poisson(θ)` variables is a probability measure. -/
theorem isProbabilityMeasure_of_hasLaw_poisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {θ : ℝ≥0} {N : ℕ → Ω → ℕ}
    (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P) : IsProbabilityMeasure P := by
  refine ⟨?_⟩
  have hmap := (hLaw 0).map_eq
  have huniv : (P.map (N 0)) Set.univ = 1 := by rw [hmap]; exact measure_univ
  rwa [Measure.map_apply_of_aemeasurable (hLaw 0).aemeasurable MeasurableSet.univ,
    Set.preimage_univ] at huniv

/-- `maState N n` is `P`-a.e. measurable when each `N j` has law `poissonMeasure θ`. -/
theorem aemeasurable_maState {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℝ≥0} {N : ℕ → Ω → ℕ} (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P) (n : ℕ) :
    AEMeasurable (maState N n) P := by
  have hsum : AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range n, N j ω) P := by
    induction n with
    | zero => exact aemeasurable_const
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (hLaw m).aemeasurable
  have hfn : maState N n = (fun m : ℕ ↦ (m : ZMod 4)) ∘ (fun ω ↦ ∑ j ∈ Finset.range n, N j ω) :=
    funext (maState_def N n)
  rw [hfn]
  exact (Measurable.of_discrete : Measurable fun m : ℕ ↦ (m : ZMod 4)).comp_aemeasurable hsum

/-- `maAdditive N n` is `P`-a.e. measurable when each `N j` has law `poissonMeasure θ`. -/
theorem aemeasurable_maAdditive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℝ≥0} {N : ℕ → Ω → ℕ} (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P) (n : ℕ) :
    AEMeasurable (maAdditive N n) P := by
  induction n with
  | zero =>
    have h0 : maAdditive N 0 = fun _ ↦ 0 := funext (maAdditive_zero N)
    rw [h0]; exact aemeasurable_const
  | succ m ih =>
    let stepFn : ZMod 4 → ℤ := fun s ↦ (-1 : ℤ) ^ s.val
    have hstep : maAdditive N (m + 1) = fun ω ↦ maAdditive N m ω + (stepFn ∘ maState N m) ω :=
      funext (maAdditive_succ N m)
    rw [hstep]
    exact ih.add ((Measurable.of_discrete : Measurable stepFn).comp_aemeasurable
      (aemeasurable_maState hLaw m))

/-- Every joint fiber `{ω | maAdditive N n ω = t ∧ maState N n ω = s}` is `P`-null-measurable. -/
theorem nullMeasurableSet_joint_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℝ≥0} {N : ℕ → Ω → ℕ} (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P)
    (n : ℕ) (t : ℤ) (s : ZMod 4) :
    NullMeasurableSet {ω | maAdditive N n ω = t ∧ maState N n ω = s} P := by
  have hpair : AEMeasurable (fun ω ↦ (maAdditive N n ω, maState N n ω)) P :=
    (aemeasurable_maAdditive hLaw n).prodMk (aemeasurable_maState hLaw n)
  have hpre : {ω | maAdditive N n ω = t ∧ maState N n ω = s} =
      (fun ω ↦ (maAdditive N n ω, maState N n ω)) ⁻¹' {(t, s)} := by
    ext ω; simp [Set.mem_ofPred_eq]
  rw [hpre]
  exact hpair.nullMeasurable (MeasurableSet.singleton (t, s))

private lemma integral_indicator_one_of_nullMeasurableSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : Set Ω} (hs : NullMeasurableSet s P) :
    ∫ ω, s.indicator (fun _ ↦ (1 : ℂ)) ω ∂P = (P.real s : ℂ) := by
  rw [integral_indicator₀ hs, setIntegral_const, Complex.real_smul, mul_one]

private lemma integrable_indicator_one_of_nullMeasurableSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {s : Set Ω} (hs : NullMeasurableSet s P) :
    Integrable (s.indicator (fun _ ↦ (1 : ℂ))) P :=
  (integrable_const (1 : ℂ)).indicator₀ hs

private lemma sub_mul_unitsInt_eq_zero_iff (x t : ℤ) (z : ℤˣ) :
    x - (z : ℤ) * t = 0 ↔ t = x * (z : ℤ) := by
  have hsq : (z : ℤ) * (z : ℤ) = 1 := by simp [← sq]
  constructor <;> intro h
  · calc
      t = ((z : ℤ) * (z : ℤ)) * t := by rw [hsq, one_mul]
      _ = ((z : ℤ) * t) * (z : ℤ) := by ring
      _ = x * (z : ℤ) := by
        have hx : (z : ℤ) * t = x := by omega
        rw [hx]
  · subst h
    calc
      x - (z : ℤ) * (x * (z : ℤ)) = x - x * ((z : ℤ) * (z : ℤ)) := by ring
      _ = 0 := by rw [hsq]; ring

private lemma zmod4_cases (s : ZMod 4) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
  have hlt : s.val < 4 := s.val_lt
  have heq : (s.val : ZMod 4) = s := ZMod.natCast_zmod_val s
  rw [← heq]
  match hv : s.val with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr rfl))
  | n + 4 => omega

/-- When `z = ξ`, the amplitude `rotQuantumWalk θ (basisVec 0 ξ) n (x, z)` equals `exp(n θ)` times
`P(T_n = x z, S_n = 0) - P(T_n = x z, S_n = 2)`. -/
theorem rotQuantumWalk_basisVec_same {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : ℝ≥0) (N : ℕ → Ω → ℕ)
    (hInd : iIndepFun N P) (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P)
    (ξ : ℤˣ) (n : ℕ) (x : ℤ) {z : ℤˣ} (hz : z = ξ) :
    rotQuantumWalk (θ : ℝ) (basisVec 0 ξ) n (x, z) =
      Complex.exp ((n : ℂ) * (θ : ℝ)) *
        ((P.real {ω | maAdditive N n ω = x * (z : ℤ) ∧ maState N n ω = 0} : ℂ) -
          (P.real {ω | maAdditive N n ω = x * (z : ℤ) ∧ maState N n ω = 2} : ℂ)) := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_poisson hLaw
  subst hz
  rw [feynman_formula_maAdditive θ N hInd hLaw (basisVec 0 z) n x z]
  congr 1
  set A₀ : Set Ω := {ω | maAdditive N n ω = x * (z : ℤ) ∧ maState N n ω = 0}
  set A₂ : Set Ω := {ω | maAdditive N n ω = x * (z : ℤ) ∧ maState N n ω = 2}
  have hpoint :
      (fun ω ↦ Complex.I ^ (maState N n ω).val *
          basisVec 0 z (x - (z : ℤ) * maAdditive N n ω, (-1 : ℤˣ) ^ (maState N n ω).val * z)) =
        fun ω ↦ A₀.indicator (fun _ ↦ (1 : ℂ)) ω - A₂.indicator (fun _ ↦ (1 : ℂ)) ω := by
    ext ω
    rw [basisVec_apply]
    simp only [Prod.mk.injEq, sub_mul_unitsInt_eq_zero_iff, mul_eq_right]
    rcases zmod4_cases (maState N n ω) with hs | hs | hs | hs
    · simp [A₀, A₂, Set.indicator_apply, Set.mem_ofPred_eq, hs,
        show (0 : ZMod 4).val = 0 from rfl, show (0 : ZMod 4) ≠ 2 by decide]
    · simp [A₀, A₂, Set.mem_ofPred_eq, hs,
        show (1 : ZMod 4).val = 1 from rfl, show (1 : ZMod 4) ≠ 0 by decide,
        show (1 : ZMod 4) ≠ 2 by decide]
    · simp only [A₀, A₂, Set.indicator_apply, Set.mem_ofPred_eq, hs,
        show (2 : ZMod 4).val = 2 from rfl, show (-1 : ℤˣ) ^ 2 = 1 by decide,
        show (2 : ZMod 4) ≠ 0 by decide, and_true, and_false, ↓reduceIte, zero_sub]
      split_ifs <;> simp [Complex.I_sq]
    · simp [A₀, A₂, Set.mem_ofPred_eq, hs,
        show (3 : ZMod 4).val = 3 from rfl, show (-1 : ℤˣ) ^ 3 = -1 by decide,
        show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 2 by decide]
  rw [hpoint, integral_sub
    (integrable_indicator_one_of_nullMeasurableSet (nullMeasurableSet_joint_event hLaw n _ 0))
    (integrable_indicator_one_of_nullMeasurableSet (nullMeasurableSet_joint_event hLaw n _ 2)),
    integral_indicator_one_of_nullMeasurableSet (nullMeasurableSet_joint_event hLaw n _ 0),
    integral_indicator_one_of_nullMeasurableSet (nullMeasurableSet_joint_event hLaw n _ 2)]

/-- When `z = -ξ`, the amplitude `rotQuantumWalk θ (basisVec 0 ξ) n (x, z)` equals `i exp(n θ)`
times `P(T_n = x z, S_n = 1) - P(T_n = x z, S_n = 3)`. -/
theorem rotQuantumWalk_basisVec_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : ℝ≥0) (N : ℕ → Ω → ℕ)
    (hInd : iIndepFun N P) (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P)
    (ξ : ℤˣ) (n : ℕ) (x : ℤ) {z : ℤˣ} (hz : z = -ξ) :
    rotQuantumWalk (θ : ℝ) (basisVec 0 ξ) n (x, z) =
      Complex.I * Complex.exp ((n : ℂ) * (θ : ℝ)) *
        ((P.real {ω | maAdditive N n ω = x * (z : ℤ) ∧ maState N n ω = 1} : ℂ) -
          (P.real {ω | maAdditive N n ω = x * (z : ℤ) ∧ maState N n ω = 3} : ℂ)) := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_poisson hLaw
  rw [feynman_formula_maAdditive θ N hInd hLaw (basisVec 0 ξ) n x z]
  set A₁ : Set Ω := {ω | maAdditive N n ω = x * (z : ℤ) ∧ maState N n ω = 1}
  set A₃ : Set Ω := {ω | maAdditive N n ω = x * (z : ℤ) ∧ maState N n ω = 3}
  have hpoint :
      (fun ω ↦ Complex.I ^ (maState N n ω).val *
          basisVec 0 ξ (x - (z : ℤ) * maAdditive N n ω, (-1 : ℤˣ) ^ (maState N n ω).val * z)) =
        fun ω ↦ Complex.I * (A₁.indicator (fun _ ↦ (1 : ℂ)) ω -
          A₃.indicator (fun _ ↦ (1 : ℂ)) ω) := by
    ext ω
    rw [basisVec_apply]
    have hmul : ((-1 : ℤˣ) ^ (maState N n ω).val * z = ξ) ↔
        (-1 : ℤˣ) ^ (maState N n ω).val = -1 := by
      subst hz
      rcases unitsInt_cases ξ with rfl | rfl <;>
        (set u := (-1 : ℤˣ) ^ (maState N n ω).val; rcases unitsInt_cases u with h | h <;> simp [h])
    simp only [Prod.mk.injEq, sub_mul_unitsInt_eq_zero_iff, hmul]
    rcases zmod4_cases (maState N n ω) with hs | hs | hs | hs
    · simp [A₁, A₃, Set.mem_ofPred_eq, hs,
        show (0 : ZMod 4).val = 0 from rfl, show (0 : ZMod 4) ≠ 1 by decide,
        show (0 : ZMod 4) ≠ 3 by decide]
    · simp [A₁, A₃, Set.indicator_apply, Set.mem_ofPred_eq, hs,
        show (1 : ZMod 4).val = 1 from rfl, show (1 : ZMod 4) ≠ 3 by decide]
    · simp [A₁, A₃, Set.mem_ofPred_eq, hs,
        show (2 : ZMod 4).val = 2 from rfl, show (2 : ZMod 4) ≠ 1 by decide,
        show (2 : ZMod 4) ≠ 3 by decide]
    · simp only [A₁, A₃, Set.indicator_apply, Set.mem_ofPred_eq, hs,
        show (3 : ZMod 4).val = 3 from rfl,
        show (-1 : ℤˣ) ^ 3 = -1 by decide, show (3 : ZMod 4) ≠ 1 by decide, and_false, and_true,
        ↓reduceIte, zero_sub, mul_neg]
      split_ifs with ht
      · rw [Complex.I_pow_three]; ring
      · ring
  rw [hpoint, integral_const_mul, integral_sub
    (integrable_indicator_one_of_nullMeasurableSet (nullMeasurableSet_joint_event hLaw n _ 1))
    (integrable_indicator_one_of_nullMeasurableSet (nullMeasurableSet_joint_event hLaw n _ 3)),
    integral_indicator_one_of_nullMeasurableSet (nullMeasurableSet_joint_event hLaw n _ 1),
    integral_indicator_one_of_nullMeasurableSet (nullMeasurableSet_joint_event hLaw n _ 3)]
  ring

/-- Unified probability-difference formula for `rotQuantumWalk θ (basisVec 0 ξ) n (x, z)` across
both chirality cases `z = ξ` and `z = -ξ`. -/
theorem rotQuantumWalk_basisVec_eq_prob_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : ℝ≥0) (N : ℕ → Ω → ℕ)
    (hInd : iIndepFun N P) (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P)
    (ξ : ℤˣ) (n : ℕ) (x : ℤ) (z : ℤˣ) :
    rotQuantumWalk (θ : ℝ) (basisVec 0 ξ) n (x, z) =
      if z = ξ then
        Complex.exp ((n : ℂ) * (θ : ℝ)) *
          ((P.real {ω | maAdditive N n ω = x * (z : ℤ) ∧ maState N n ω = 0} : ℂ) -
            (P.real {ω | maAdditive N n ω = x * (z : ℤ) ∧ maState N n ω = 2} : ℂ))
      else
        Complex.I * Complex.exp ((n : ℂ) * (θ : ℝ)) *
          ((P.real {ω | maAdditive N n ω = x * (z : ℤ) ∧ maState N n ω = 1} : ℂ) -
            (P.real {ω | maAdditive N n ω = x * (z : ℤ) ∧ maState N n ω = 3} : ℂ)) := by
  split_ifs with hz
  · exact rotQuantumWalk_basisVec_same θ N hInd hLaw ξ n x hz
  · have hneg : z = -ξ := by
      rcases unitsInt_cases z with rfl | rfl <;> rcases unitsInt_cases ξ with rfl | rfl <;> simp_all
    exact rotQuantumWalk_basisVec_neg θ N hInd hLaw ξ n x hneg

end Papers.arxiv_2510_12038

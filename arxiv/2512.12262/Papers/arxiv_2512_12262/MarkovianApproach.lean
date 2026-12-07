module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Camellini, Wissam Ghantous,
   Andrea M. Lanocita, Layna E. Mangiapanello, Steven J. Miller, Garrett Tresch, Elif Z.
   Yildirim, "On a Roll Again: Analysis of a Dice Removal Game", arXiv:2512.12262,
   https://arxiv.org/abs/2512.12262v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.HittingTime
public import Papers.arxiv_2512_12262.InitialConsiderations
public import Papers.arxiv_2512_12262.SeriesAndGeneratingFunctions
public import TauCeti.Probability.MarkovChain.MarkovProperty

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Markovian Approach: Discrete-Time Chain and Absorption Moments

This module formalizes Section 4 ("Markovian Approach") of Camellini, Ghantous, Lanocita,
Mangiapanello, Miller, Tresch, and Yildirim, *On a Roll Again: Analysis of a Dice Removal Game*
(`arXiv:2512.12262v3`), and connects the Markovian absorption moments to the closed-form alternating
binomial formulas via the recurrence-uniqueness theorems of `SeriesAndGeneratingFunctions`. All
proofs are carried out in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2512_12262.diceTransitionKernel`,
  `Papers.arxiv_2512_12262.diceTransitionKernel_real_singleton`,
  `Papers.arxiv_2512_12262.diceTransitionKernel_eq_sum_dirac`,
  `Papers.arxiv_2512_12262.diceTransitionKernel_eq_dirac_iff`: transition kernel of active-dice
  counts, explicit binomial transition weights, characterization of `0` as the unique absorbing
  state for `0 < s`, and law-level bridge from `InitialConsiderations.uniformTurnMeasure`.
* `Papers.arxiv_2512_12262.diceChainLaw`,
  `Papers.arxiv_2512_12262.ae_antitone_diceChainLaw`,
  `Papers.arxiv_2512_12262.ae_mem_stateSpace_diceChainLaw`,
  `Papers.arxiv_2512_12262.diceChainLaw_map_shift`: path law of the homogeneous Markov chain
  started at `n`, pathwise monotonicity and state-space invariance `{0, ..., n}`, and the
  one-step shift decomposition.
* `Papers.arxiv_2512_12262.absorptionTime`,
  `Papers.arxiv_2512_12262.absorptionRealTime`,
  `Papers.arxiv_2512_12262.measureReal_lt_absorptionTime_le`,
  `Papers.arxiv_2512_12262.ae_absorptionTime_ne_top`,
  `Papers.arxiv_2512_12262.memLp_absorptionRealTime`: absorption time $T_n^s$, exponential tail
  bound, almost-sure finite termination, and $L^2$ integrability.
* `Papers.arxiv_2512_12262.expectedAbsorptionTime`,
  `Papers.arxiv_2512_12262.secondMomentAbsorptionTime`,
  `Papers.arxiv_2512_12262.varianceAbsorptionTime`,
  `Papers.arxiv_2512_12262.expectedAbsorptionTime_recurrence`,
  `Papers.arxiv_2512_12262.secondMomentAbsorptionTime_recurrence`,
  `Papers.arxiv_2512_12262.varianceAbsorptionTime_recurrence`: Markovian moment recurrences and
  closed-form moment identifications `expectedAbsorptionTime_eq_formula`,
  `secondMomentAbsorptionTime_eq_formula`, and `varianceAbsorptionTime_eq_formula`.

## Source correspondence

* Section 4, Subsection 4.1: `diceTransitionKernel`,
  `hasLaw_sub_removedCount_diceTransitionKernel`, `diceTransitionKernel_real_singleton_eq_binomial`,
  `diceTransitionKernel_real_singleton`,
  `diceTransitionKernel_zero`, `diceTransitionKernel_zero_real_of_ne_zero`,
  `diceTransitionKernel_eq_dirac_iff`, `diceChainLaw`, `ae_mem_stateSpace_diceChainLaw`,
  `absorptionTime`, `absorptionRealTime`, `ae_absorptionTime_ne_top`.
* Subsection 4.2, Theorem 4.1: `expectedAbsorptionTime`, `expectedAbsorptionTime_recurrence`,
  `expectedAbsorptionTime_eq_formula`.
* Subsection 4.3, Theorem 4.2:
  `secondMomentAbsorptionTime`, `varianceAbsorptionTime`, `secondMomentAbsorptionTime_recurrence`,
  `varianceAbsorptionTime_recurrence`, `secondMomentAbsorptionTime_eq_formula`,
  `varianceAbsorptionTime_eq_formula`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_12262

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory unitInterval

/-! ### Transition kernel and Equation (4.1) -/

/-- The Markov transition kernel on active-dice counts `ℕ` for `s`-faced dice: from `i` active
dice, draw a binomial number `b ~ Bin(i, diceSuccessProb s)` of successful dice and transition to
`i - b`. -/
noncomputable def diceTransitionKernel (s : ℕ) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun i ↦ (binomial i (diceSuccessProb s)).map (fun b ↦ i - b)

/-- Unfolding equation for `diceTransitionKernel`. -/
theorem diceTransitionKernel_def (s : ℕ) :
    diceTransitionKernel s =
      Kernel.ofFunOfCountable fun i ↦ (binomial i (diceSuccessProb s)).map (fun b ↦ i - b) := by
  rfl

/-- Evaluation of `diceTransitionKernel s` at state `i`. -/
theorem diceTransitionKernel_apply (s i : ℕ) :
    diceTransitionKernel s i = (binomial i (diceSuccessProb s)).map (fun b ↦ i - b) := by
  rfl

/-- `diceTransitionKernel s` is a Markov kernel for every face count `s`. -/
instance instIsMarkovKernelDiceTransitionKernel (s : ℕ) :
    IsMarkovKernel (diceTransitionKernel s) :=
  ⟨fun i ↦ by rw [diceTransitionKernel_apply]; infer_instance⟩

private theorem diceTransitionKernel_eq_sum_dirac_binom (s i : ℕ) :
    diceTransitionKernel s i =
      ∑ j ∈ Finset.Iic i,
        ENNReal.ofReal ((i.choose j : ℝ) * (diceSuccessProb s : ℝ) ^ (i - j) *
          (1 - (diceSuccessProb s : ℝ)) ^ j) • Measure.dirac j := by
  rw [diceTransitionKernel_apply, binomial_eq_sum_dirac, Measure.map_finset_sum .of_discrete]
  have hterm : ∀ k ∈ Finset.Iic i,
      (ENNReal.ofReal ((i.choose k : ℝ) * (diceSuccessProb s : ℝ) ^ k *
          (1 - (diceSuccessProb s : ℝ)) ^ (i - k)) • Measure.dirac k).map (fun b ↦ i - b) =
        ENNReal.ofReal ((i.choose k : ℝ) * (diceSuccessProb s : ℝ) ^ k *
          (1 - (diceSuccessProb s : ℝ)) ^ (i - k)) • Measure.dirac (i - k) := by
    intro k _
    rw [Measure.map_smul _ (AEMeasurable.of_discrete),
      Measure.map_dirac' (Measurable.of_discrete)]
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_nbij' (fun k ↦ i - k) (fun j ↦ i - j) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Iic] at hk ⊢; omega
  · intro j hj; rw [Finset.mem_Iic] at hj ⊢; omega
  · intro k hk; rw [Finset.mem_Iic] at hk; omega
  · intro j hj; rw [Finset.mem_Iic] at hj; omega
  · intro k hk
    rw [Finset.mem_Iic] at hk
    have hch : i.choose k = i.choose (i - k) := (Nat.choose_symm hk).symm
    have hsub : i - (i - k) = k := Nat.sub_sub_self hk
    rw [hch, hsub]

private theorem diceTransitionKernel_singleton (s i j : ℕ) :
    diceTransitionKernel s i {j} =
      if j ≤ i then
        ENNReal.ofReal ((i.choose j : ℝ) * (diceSuccessProb s : ℝ) ^ (i - j) *
          (1 - (diceSuccessProb s : ℝ)) ^ j)
      else 0 := by
  rw [diceTransitionKernel_eq_sum_dirac_binom]
  have hsum :
      (∑ k ∈ Finset.Iic i,
          ENNReal.ofReal ((i.choose k : ℝ) * (diceSuccessProb s : ℝ) ^ (i - k) *
            (1 - (diceSuccessProb s : ℝ)) ^ k) • Measure.dirac k) {j} =
        ∑ k ∈ Finset.Iic i,
          ENNReal.ofReal ((i.choose k : ℝ) * (diceSuccessProb s : ℝ) ^ (i - k) *
            (1 - (diceSuccessProb s : ℝ)) ^ k) * (Measure.dirac k) {j} := by
    simp [smul_eq_mul]
  rw [hsum]
  split_ifs with hji
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Measure.dirac_apply' _ (measurableSet_singleton j), hkj.symm]
    · intro hj_not
      exact absurd (Finset.mem_Iic.mpr hji) hj_not
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hki : k ≤ i := Finset.mem_Iic.mp hk
    have hkj : j ≠ k := fun h ↦ hji (h ▸ hki)
    simp [Measure.dirac_apply' _ (measurableSet_singleton j), hkj]

/-- Real singleton transition probability in terms of `binomial (i - j)` when `j ≤ i` and `0`
otherwise. -/
theorem diceTransitionKernel_real_singleton_eq_binomial (s i j : ℕ) :
    (diceTransitionKernel s i).real {j} =
      if j ≤ i then (binomial i (diceSuccessProb s)).real {i - j} else 0 := by
  rw [measureReal_def, diceTransitionKernel_singleton]
  split_ifs with hji
  · have hnonneg :
        0 ≤ (i.choose j : ℝ) * (diceSuccessProb s : ℝ) ^ (i - j) *
          (1 - (diceSuccessProb s : ℝ)) ^ j :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (unitInterval.nonneg _) _))
        (pow_nonneg (unitInterval.one_sub_nonneg _) _)
    rw [ENNReal.toReal_ofReal hnonneg, binomial_real_singleton, Nat.choose_symm hji,
      Nat.sub_sub_self hji]
  · simp

/-- Explicit transition probabilities for `0 < s`: for `j ≤ i`,
$P_{i, j} = \binom{i}{j} (1/s)^{i-j} (1 - 1/s)^j$, and $0$ otherwise. -/
theorem diceTransitionKernel_real_singleton {s : ℕ} (hs : 0 < s) (i j : ℕ) :
    (diceTransitionKernel s i).real {j} =
      if j ≤ i then (i.choose j : ℝ) * ((s : ℝ)⁻¹) ^ (i - j) * (1 - (s : ℝ)⁻¹) ^ j else 0 := by
  rw [diceTransitionKernel_real_singleton_eq_binomial]
  split_ifs with hji
  · rw [binomial_real_singleton, coe_diceSuccessProb hs, Nat.choose_symm hji, Nat.sub_sub_self hji]
  · rfl

/-- Decomposition of the transition kernel row `diceTransitionKernel s i` as a finite weighted sum
of Dirac masses over `{0, ..., i}`. -/
theorem diceTransitionKernel_eq_sum_dirac (s i : ℕ) :
    diceTransitionKernel s i =
      ∑ j ∈ Finset.Iic i,
        ENNReal.ofReal ((diceTransitionKernel s i).real {j}) • Measure.dirac j := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  have hsum :
      (∑ j ∈ Finset.Iic i,
          ENNReal.ofReal ((diceTransitionKernel s i).real {j}) • Measure.dirac j) {k} =
        ∑ j ∈ Finset.Iic i,
          ENNReal.ofReal ((diceTransitionKernel s i).real {j}) * (Measure.dirac j) {k} := by
    simp [smul_eq_mul]
  rw [hsum]
  by_cases hki : k ≤ i
  · rw [Finset.sum_eq_single k]
    · simp [measureReal_def]
    · intro j _ hjk
      simp [Measure.dirac_apply' _ (measurableSet_singleton k), hjk.symm]
    · intro hk_not
      exact absurd (Finset.mem_Iic.mpr hki) hk_not
  · have hzero : diceTransitionKernel s i {k} = 0 := by
      rw [diceTransitionKernel_singleton, ite_eq_right hki]
    rw [hzero]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : k ≠ j := fun h ↦ hki (h ▸ Finset.mem_Iic.mp hj)
    simp [Measure.dirac_apply' _ (measurableSet_singleton k), hjk]

/-- Combinatorial bridge from `InitialConsiderations`: under the uniform probability measure on a
turn with `i` active `s`-faced dice (`0 < s`, `i ≤ s`), the remaining active-dice count
`i - removedCount t` has law `diceTransitionKernel s i`. -/
theorem hasLaw_sub_removedCount_diceTransitionKernel {i s : ℕ} (hs : 0 < s) (his : i ≤ s) :
    HasLaw (fun t : Turn i s ↦ i - removedCount t) (diceTransitionKernel s i)
      (uniformTurnMeasure i s) := by
  have hrem := hasLaw_removedCount_of_le hs his
  have hmap :=
    (hasLaw_map (Measurable.of_discrete (f := fun b : ℕ ↦ i - b)).aemeasurable).comp hrem
  change HasLaw (fun t : Turn i s ↦ i - removedCount t)
    ((binomial i (diceSuccessProb s)).map (fun b ↦ i - b)) (uniformTurnMeasure i s) at hmap
  rwa [← diceTransitionKernel_apply s i] at hmap

/-! ### Absorbing state `0` and state-space preservation -/

/-- State `0` is absorbing: `diceTransitionKernel s 0 = Measure.dirac 0`. -/
@[simp]
theorem diceTransitionKernel_zero (s : ℕ) :
    diceTransitionKernel s 0 = Measure.dirac 0 := by
  rw [diceTransitionKernel_apply, binomial_zero, Measure.map_dirac' (Measurable.of_discrete)]

/-- From state `0`, every nonzero target state `y ≠ 0` has transition probability `0`. -/
theorem diceTransitionKernel_zero_real_of_ne_zero (s : ℕ) {y : ℕ} (hy : y ≠ 0) :
    (diceTransitionKernel s 0).real {y} = 0 := by
  rw [diceTransitionKernel_zero, measureReal_def,
    Measure.dirac_apply' _ (measurableSet_singleton y)]
  simp [hy]

/-- For `0 < s`, `0` is the unique absorbing state of `diceTransitionKernel s`. -/
theorem diceTransitionKernel_eq_dirac_iff {s : ℕ} (hs : 0 < s) (i : ℕ) :
    diceTransitionKernel s i = Measure.dirac i ↔ i = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ diceTransitionKernel_zero s⟩
  by_contra hi
  have hreal : (diceTransitionKernel s i).real {0} = 0 := by
    rw [h, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton 0)]
    simp [Ne.symm hi]
  rw [diceTransitionKernel_real_singleton hs i 0, ite_eq_left (Nat.zero_le i)] at hreal
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one]
    at hreal
  have hspos : (0 : ℝ) < ((s : ℝ)⁻¹) ^ i := by positivity
  exact hspos.ne' hreal

private theorem diceTransitionKernel_real_zero_ge {n s : ℕ} (hs : 0 < s) {i : ℕ} (hi : i ≤ n) :
    ((s : ℝ)⁻¹) ^ n ≤ (diceTransitionKernel s i).real {0} := by
  rw [diceTransitionKernel_real_singleton hs i 0, ite_eq_left (Nat.zero_le i)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, pow_zero, mul_one]
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hs)) hi

private theorem ae_le_diceTransitionKernel (s i : ℕ) :
    ∀ᵐ j ∂diceTransitionKernel s i, j ≤ i := by
  rw [ae_iff_of_countable]
  intro j hj
  by_contra hji
  exact hj (by rw [diceTransitionKernel_singleton, ite_eq_right hji])

/-! ### Homogeneous Markov chain path law -/

/-- Path law on `ℕ → ℕ` of the homogeneous Markov chain with transition kernel
`diceTransitionKernel s` started deterministically at `n` active dice. -/
noncomputable def diceChainLaw (n s : ℕ) : Measure (ℕ → ℕ) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac n) (diceTransitionKernel s)

/-- Unfolding equation for `diceChainLaw`. -/
theorem diceChainLaw_def (n s : ℕ) :
    diceChainLaw n s =
      TauCeti.Probability.markovChainLaw (Measure.dirac n) (diceTransitionKernel s) := by
  rfl

/-- `diceChainLaw n s` is a probability measure for all `n` and `s`. -/
instance instIsProbabilityMeasureDiceChainLaw (n s : ℕ) :
    IsProbabilityMeasure (diceChainLaw n s) := by
  rw [diceChainLaw_def]; infer_instance

/-- Almost every path under `diceChainLaw n s` starts at `n`. -/
theorem ae_eval_zero_diceChainLaw (n s : ℕ) :
    ∀ᵐ ω ∂diceChainLaw n s, ω 0 = n :=
  TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (diceTransitionKernel s) n

/-- Almost every path under `diceChainLaw n s` is non-increasing (antitone). -/
theorem ae_antitone_diceChainLaw (n s : ℕ) :
    ∀ᵐ ω ∂diceChainLaw n s, Antitone ω := by
  have hstep : ∀ t, ∀ᵐ ω ∂diceChainLaw n s, ω (t + 1) ≤ ω t := by
    intro t
    have hpair : Measurable (fun ω : ℕ → ℕ ↦ (ω t, ω (t + 1))) := by fun_prop
    rw [← ae_map_iff hpair.aemeasurable (p := fun p : ℕ × ℕ ↦ p.2 ≤ p.1)
        (Set.to_countable _).measurableSet,
      diceChainLaw_def, TauCeti.Probability.markovChainLaw_map_pair_succ]
    refine (Measure.ae_compProd_iff (Set.to_countable _).measurableSet).2 ?_
    exact ae_of_all _ fun i ↦ ae_le_diceTransitionKernel s i
  filter_upwards [ae_all_iff.2 hstep] with ω hω
  exact antitone_nat_of_succ_le hω

/-- Almost every path under `diceChainLaw n s` remains in the finite state space `{0, ..., n}`
at all times. -/
theorem ae_mem_stateSpace_diceChainLaw (n s : ℕ) :
    ∀ᵐ ω ∂diceChainLaw n s, ∀ t, ω t ∈ Set.Icc 0 n := by
  filter_upwards [ae_eval_zero_diceChainLaw n s, ae_antitone_diceChainLaw n s] with ω h0 hant t
  exact ⟨Nat.zero_le _, h0 ▸ hant (Nat.zero_le t)⟩

private theorem bind_finset_sum_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ι : Type*} (t : Finset ι) (μ : ι → Measure α) (K : Kernel α β) :
    K ∘ₘ (∑ i ∈ t, μ i) = ∑ i ∈ t, (K ∘ₘ μ i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    ext A _
    simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.comp_add, ih]

/-- One-step shift decomposition of the path law: pushing `diceChainLaw n s` forward by the
one-sided shift yields the mixture of `diceChainLaw k s` weighted by the one-step transition
probabilities from `n` to `k ∈ {0, ..., n}`. -/
theorem diceChainLaw_map_shift (n s : ℕ) :
    (diceChainLaw n s).map (TauCeti.Probability.shift ℕ) =
      ∑ k ∈ Finset.range (n + 1),
        ENNReal.ofReal ((diceTransitionKernel s n).real {k}) • diceChainLaw k s := by
  have hshift1 : TauCeti.Probability.shift ℕ = (TauCeti.Probability.shift ℕ)^[1] :=
    (Function.iterate_one _).symm
  rw [hshift1, diceChainLaw_def,
    Measure.markovChainLaw_map_shift_iterate (Measure.dirac n) (diceTransitionKernel s) 1,
    pow_one, Measure.dirac_bind (Kernel.measurable _), Measure.markovChainLaw_eq_comp]
  nth_rw 1 [diceTransitionKernel_eq_sum_dirac s n]
  rw [← n.range_succ_eq_Iic, bind_finset_sum_left]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Measure.comp_smul, ← Measure.markovChainLaw_eq_comp, ← diceChainLaw_def]

/-! ### Absorption time, exponential tail bound, and $L^2$ integrability -/

/-- Absorption time `T_n^s` of a path `ω : ℕ → ℕ` at state `0`, defined as the first hitting time
`hittingAfter (fun t x ↦ x t) {0} 0 ω` in `WithTop ℕ`. -/
noncomputable def absorptionTime (ω : ℕ → ℕ) : WithTop ℕ :=
  hittingAfter (fun t x ↦ x t) {0} 0 ω

/-- Unfolding equation for `absorptionTime`. -/
theorem absorptionTime_def (ω : ℕ → ℕ) :
    absorptionTime ω = hittingAfter (fun t x ↦ x t) {0} 0 ω := by
  rfl

/-- `absorptionTime` is measurable on path space `ℕ → ℕ`. -/
theorem measurable_absorptionTime : Measurable absorptionTime :=
  (Filtration.adapted_piLE.isStoppingTime_hittingAfter
    (f := Filtration.piLE (X := fun _ : ℕ ↦ ℕ)) (measurableSet_singleton 0)).measurable'

/-- Real-valued absorption time `(ENat.toENNReal (absorptionTime ω)).toReal`, taking value `k`
when `absorptionTime ω = k` and `0` on the null event `absorptionTime ω = ⊤`. -/
noncomputable def absorptionRealTime (ω : ℕ → ℕ) : ℝ :=
  (ENat.toENNReal (absorptionTime ω)).toReal

/-- Unfolding equation for `absorptionRealTime`. -/
theorem absorptionRealTime_def (ω : ℕ → ℕ) :
    absorptionRealTime ω = (ENat.toENNReal (absorptionTime ω)).toReal := by
  rfl

/-- `absorptionRealTime` is measurable on path space `ℕ → ℕ`. -/
theorem measurable_absorptionRealTime : Measurable absorptionRealTime :=
  ENNReal.measurable_toReal.comp ((measurable_of_countable _).comp measurable_absorptionTime)

/-- `absorptionRealTime` is everywhere nonnegative. -/
theorem absorptionRealTime_nonneg (ω : ℕ → ℕ) : 0 ≤ absorptionRealTime ω :=
  ENNReal.toReal_nonneg

/-- If a path starts at `0`, its absorption time and real absorption time are `0`. -/
theorem absorptionTime_eq_zero_of_eval_zero {ω : ℕ → ℕ} (h0 : ω 0 = 0) :
    absorptionTime ω = 0 :=
  le_antisymm (hittingAfter_le_of_mem (le_refl 0) h0) (le_hittingAfter ω)

/-- If a path starts at `0`, its real-valued absorption time is `0`. -/
theorem absorptionRealTime_eq_zero_of_eval_zero {ω : ℕ → ℕ} (h0 : ω 0 = 0) :
    absorptionRealTime ω = 0 := by
  rw [absorptionRealTime, absorptionTime_eq_zero_of_eval_zero h0]
  change ((0 : ℕ∞) : ℝ≥0∞).toReal = 0
  simp

/-- When `absorptionTime ω = (k : WithTop ℕ)`, `absorptionRealTime ω = (k : ℝ)`. -/
theorem absorptionRealTime_of_eq_coe {ω : ℕ → ℕ} {k : ℕ}
    (hk : absorptionTime ω = (k : WithTop ℕ)) : absorptionRealTime ω = (k : ℝ) := by
  rw [absorptionRealTime, hk]
  change ((k : ℕ∞) : ℝ≥0∞).toReal = (k : ℝ)
  simp

private theorem absorptionTime_eq_succ_shift {ω : ℕ → ℕ} (h0 : ω 0 ≠ 0)
    (hfin : absorptionTime ω ≠ ⊤) :
    ∃ k : ℕ, absorptionTime (TauCeti.Probability.shift ℕ ω) = (k : WithTop ℕ) ∧
      absorptionTime ω = ((k + 1 : ℕ) : WithTop ℕ) := by
  have hex : ∃ j, 0 ≤ j ∧ ω j = 0 := by
    simpa [absorptionTime, hittingAfter_eq_top_iff] using hfin
  obtain ⟨j, _, hj⟩ := hex
  have hj0 : j ≠ 0 := fun h ↦ h0 (h ▸ hj)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hshift_fin : absorptionTime (TauCeti.Probability.shift ℕ ω) ≠ ⊤ := by
    rw [absorptionTime, ne_eq, hittingAfter_eq_top_iff]
    push Not
    exact ⟨m, Nat.zero_le m, by simpa [TauCeti.Probability.shift_apply] using hj⟩
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hshift_fin
  have hk' : absorptionTime (TauCeti.Probability.shift ℕ ω) = (k : WithTop ℕ) := hk.symm
  refine ⟨k, hk', ?_⟩
  have hle_k : absorptionTime (TauCeti.Probability.shift ℕ ω) ≤ WithTop.some k := hk'.le
  rw [absorptionTime, hittingAfter_le_iff] at hle_k
  obtain ⟨j', hj'_mem, hj'_zero⟩ := hle_k
  rw [Set.mem_singleton_iff] at hj'_zero
  have hj'_lt : ¬ (j' < k) := by
    intro hlt
    have hlt_coe : (j' : WithTop ℕ) < absorptionTime (TauCeti.Probability.shift ℕ ω) := by
      rw [← hk]; exact WithTop.coe_lt_coe.mpr hlt
    exact notMem_of_lt_hittingAfter (k := j') hlt_coe (Nat.zero_le j') hj'_zero
  have hj'_eq : j' = k := le_antisymm (Set.mem_Icc.mp hj'_mem).2 (Nat.le_of_not_lt hj'_lt)
  have hk_hit : (TauCeti.Probability.shift ℕ ω) k = 0 := hj'_eq ▸ hj'_zero
  have hk_le : absorptionTime ω ≤ ((k + 1 : ℕ) : WithTop ℕ) :=
    hittingAfter_le_of_mem (Nat.zero_le _) (by simpa [TauCeti.Probability.shift_apply] using hk_hit)
  refine le_antisymm hk_le ?_
  by_contra! hlt
  have hlt' : hittingAfter (fun t x ↦ x t) {0} 0 ω < WithTop.some (k + 1) := hlt
  rw [hittingAfter_lt_iff] at hlt'
  obtain ⟨i, hi_mem, hi_zero⟩ := hlt'
  rw [Set.mem_Ico] at hi_mem
  rw [Set.mem_singleton_iff] at hi_zero
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · exact h0 hi_zero
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi_pos)
    have hr_lt : WithTop.some r < absorptionTime (TauCeti.Probability.shift ℕ ω) := by
      rw [← hk]
      exact WithTop.coe_lt_coe.mpr (by omega)
    have hr_ne := notMem_of_lt_hittingAfter (k := r) hr_lt (Nat.zero_le r)
    exact hr_ne (by simpa [TauCeti.Probability.shift_apply] using hi_zero)

/-- If a path does not start at `0` and hits `0` in finite time, then the shifted path also hits
`0` in finite time. -/
theorem absorptionTime_shift_ne_top {ω : ℕ → ℕ} (h0 : ω 0 ≠ 0) (hfin : absorptionTime ω ≠ ⊤) :
    absorptionTime (TauCeti.Probability.shift ℕ ω) ≠ ⊤ := by
  obtain ⟨k, hk, _⟩ := absorptionTime_eq_succ_shift h0 hfin
  rw [hk]
  exact WithTop.coe_ne_top

/-- Shift equation for `absorptionRealTime`: when `ω 0 ≠ 0` and `absorptionTime ω ≠ ⊤`,
`absorptionRealTime ω = 1 + absorptionRealTime (shift ℕ ω)`. -/
theorem absorptionRealTime_eq_one_add_shift {ω : ℕ → ℕ} (h0 : ω 0 ≠ 0)
    (hfin : absorptionTime ω ≠ ⊤) :
    absorptionRealTime ω = 1 + absorptionRealTime (TauCeti.Probability.shift ℕ ω) := by
  obtain ⟨k, hk_shift, hk_self⟩ := absorptionTime_eq_succ_shift h0 hfin
  rw [absorptionRealTime_of_eq_coe hk_self, absorptionRealTime_of_eq_coe hk_shift]
  push_cast
  ring

/-- On an antitone path, absorption occurs strictly after time `t` if and only if the path has not
yet reached `0` at time `t`. -/
theorem lt_absorptionTime_iff_of_antitone {ω : ℕ → ℕ} (hω : Antitone ω) (t : ℕ) :
    (t : WithTop ℕ) < absorptionTime ω ↔ ω t ≠ 0 := by
  refine ⟨fun hlt ↦ ?_, fun ht ↦ ?_⟩
  · exact notMem_of_lt_hittingAfter (k := t) hlt (Nat.zero_le t)
  · by_contra hle
    have hle' : hittingAfter (fun t x ↦ x t) {0} 0 ω ≤ WithTop.some t := le_of_not_gt hle
    rw [hittingAfter_le_iff] at hle'
    obtain ⟨j, hj_mem, hj_zero⟩ := hle'
    have hle_val : ω t ≤ ω j := hω (Set.mem_Icc.mp hj_mem).2
    rw [Set.mem_singleton_iff] at hj_zero
    exact ht (Nat.le_zero.mp (hj_zero ▸ hle_val))

/-- On an antitone path, absorption has occurred by time `t` if and only if `ω t = 0`. -/
theorem absorptionTime_le_iff_of_antitone {ω : ℕ → ℕ} (hω : Antitone ω) (t : ℕ) :
    absorptionTime ω ≤ (t : WithTop ℕ) ↔ ω t = 0 := by
  rw [← not_lt, lt_absorptionTime_iff_of_antitone hω t, not_not]

/-- Exponential survival tail bound at step `t` for `0 < s`:
$\mathbb{P}(X_t^s \neq 0 \mid X_0^s = n) \leq (1 - s^{-n})^t$. -/
theorem measureReal_eval_ne_zero_le {n s : ℕ} (hs : 0 < s) (t : ℕ) :
    (diceChainLaw n s).real {ω | ω t ≠ 0} ≤ (1 - ((s : ℝ)⁻¹) ^ n) ^ t := by
  set q : ℝ := 1 - ((s : ℝ)⁻¹) ^ n
  have hs_pos : (0 : ℝ) < (s : ℝ)⁻¹ := by positivity
  have hs_le : (s : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hs)
  have hsn_le : ((s : ℝ)⁻¹) ^ n ≤ 1 := pow_le_one₀ hs_pos.le hs_le
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  induction t with
  | zero => simp [q]
  | succ t ih =>
    have hmeas_c : MeasurableSet ({y : ℕ | y ≠ 0} : Set ℕ) := (Set.to_countable _).measurableSet
    have hmeas_t : MeasurableSet {ω : ℕ → ℕ | ω t ≠ 0} :=
      hmeas_c.preimage (measurable_pi_apply t)
    have hpair : Measurable (fun ω : ℕ → ℕ ↦ (ω t, ω (t + 1))) := by fun_prop
    have hmeas_eq :
        diceChainLaw n s {ω | ω (t + 1) ≠ 0} =
          ∫⁻ ω, diceTransitionKernel s (ω t) {y | y ≠ 0} ∂diceChainLaw n s := by
      have hpre : (fun ω : ℕ → ℕ ↦ (ω t, ω (t + 1))) ⁻¹' (Set.univ ×ˢ {y : ℕ | y ≠ 0}) =
          {ω | ω (t + 1) ≠ 0} := by
        ext ω; simp
      rw [← hpre, ← Measure.map_apply hpair (.prod .univ hmeas_c), diceChainLaw_def,
        TauCeti.Probability.markovChainLaw_map_pair_succ,
        Measure.compProd_apply_prod .univ hmeas_c, setLIntegral_univ,
        lintegral_map (Kernel.measurable_coe _ hmeas_c) (measurable_pi_apply t)]
    have hae_le :
        (fun ω : ℕ → ℕ ↦ diceTransitionKernel s (ω t) {y | y ≠ 0}) ≤ᵐ[diceChainLaw n s]
          ({ω : ℕ → ℕ | ω t ≠ 0}).indicator (fun _ ↦ ENNReal.ofReal q) := by
      filter_upwards [ae_mem_stateSpace_diceChainLaw n s] with ω hω
      by_cases hwt : ω t = 0
      · simp [hwt, diceTransitionKernel_zero]
      · have hle_n : ω t ≤ n := (hω t).2
        have hcomp : ({y : ℕ | y ≠ 0} : Set ℕ) = ({0} : Set ℕ)ᶜ := by ext y; simp
        rw [Set.indicator_of_mem hwt, hcomp, measure_compl (measurableSet_singleton 0)
            (measure_ne_top _ _), measure_univ]
        have h0_ge : ENNReal.ofReal (((s : ℝ)⁻¹) ^ n) ≤ diceTransitionKernel s (ω t) {0} := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
          exact ENNReal.ofReal_le_ofReal (diceTransitionKernel_real_zero_ge hs hle_n)
        calc
          1 - diceTransitionKernel s (ω t) {0} ≤ 1 - ENNReal.ofReal (((s : ℝ)⁻¹) ^ n) :=
            tsub_le_tsub_left h0_ge 1
          _ = ENNReal.ofReal q := by
            rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (by positivity)]
    have h_enorm_le :
        diceChainLaw n s {ω | ω (t + 1) ≠ 0} ≤
          ENNReal.ofReal q * diceChainLaw n s {ω | ω t ≠ 0} := by
      calc
        diceChainLaw n s {ω | ω (t + 1) ≠ 0} =
            ∫⁻ ω, diceTransitionKernel s (ω t) {y | y ≠ 0} ∂diceChainLaw n s := hmeas_eq
        _ ≤ ∫⁻ ω, ({ω' : ℕ → ℕ | ω' t ≠ 0}).indicator (fun _ ↦ ENNReal.ofReal q) ω
              ∂diceChainLaw n s := lintegral_mono_ae hae_le
        _ = ENNReal.ofReal q * diceChainLaw n s {ω | ω t ≠ 0} := by
            rw [lintegral_indicator hmeas_t, setLIntegral_const, mul_comm]
    have hreal_step :
        (diceChainLaw n s).real {ω | ω (t + 1) ≠ 0} ≤
          q * (diceChainLaw n s).real {ω | ω t ≠ 0} := by
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h_enorm_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq0, ← measureReal_def,
        ← measureReal_def] at htr
    calc
      (diceChainLaw n s).real {ω | ω (t + 1) ≠ 0} ≤
          q * (diceChainLaw n s).real {ω | ω t ≠ 0} := hreal_step
      _ ≤ q * q ^ t := mul_le_mul_of_nonneg_left ih hq0
      _ = q ^ (t + 1) := (pow_succ' q t).symm

/-- Exponential tail bound for the absorption time `T_n^s` when `0 < s`:
$\mathbb{P}(T_n^s > t) \leq (1 - s^{-n})^t$. -/
theorem measureReal_lt_absorptionTime_le {n s : ℕ} (hs : 0 < s) (t : ℕ) :
    (diceChainLaw n s).real {ω | (t : WithTop ℕ) < absorptionTime ω} ≤
      (1 - ((s : ℝ)⁻¹) ^ n) ^ t := by
  have hsub : {ω : ℕ → ℕ | (t : WithTop ℕ) < absorptionTime ω} ⊆ {ω | ω t ≠ 0} :=
    fun ω hlt ↦ notMem_of_lt_hittingAfter (k := t) hlt (Nat.zero_le t)
  exact (measureReal_mono hsub).trans (measureReal_eval_ne_zero_le hs t)

/-- With probability `1` (almost surely under `diceChainLaw n s` for `0 < s`), absorption occurs in
finitely many turns (`absorptionTime ω ≠ ⊤`). -/
theorem ae_absorptionTime_ne_top {n s : ℕ} (hs : 0 < s) :
    ∀ᵐ ω ∂diceChainLaw n s, absorptionTime ω ≠ ⊤ := by
  rw [ae_iff]
  have htop_le : ∀ t : ℕ,
      (diceChainLaw n s).real {ω | absorptionTime ω = ⊤} ≤ (1 - ((s : ℝ)⁻¹) ^ n) ^ t := by
    intro t
    have hsub : {ω : ℕ → ℕ | absorptionTime ω = ⊤} ⊆
        {ω : ℕ → ℕ | (t : WithTop ℕ) < absorptionTime ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hω]
      exact WithTop.coe_lt_top t
    exact (measureReal_mono hsub).trans (measureReal_lt_absorptionTime_le hs t)
  have hq0 : 0 ≤ 1 - ((s : ℝ)⁻¹) ^ n := by
    have hs_le : (s : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hs)
    have hsn_le : ((s : ℝ)⁻¹) ^ n ≤ 1 := pow_le_one₀ (by positivity) hs_le
    linarith
  have hq1 : 1 - ((s : ℝ)⁻¹) ^ n < 1 := by
    have hsn_pos : (0 : ℝ) < ((s : ℝ)⁻¹) ^ n := by positivity
    linarith
  have htend : Filter.Tendsto (fun t : ℕ ↦ (1 - ((s : ℝ)⁻¹) ^ n) ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hreal_le : (diceChainLaw n s).real {ω | absorptionTime ω = ⊤} ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend htop_le
  have hreal_zero : (diceChainLaw n s).real {ω | absorptionTime ω = ⊤} = 0 :=
    le_antisymm hreal_le measureReal_nonneg
  have hnot_not : {ω : ℕ → ℕ | ¬ absorptionTime ω ≠ ⊤} = {ω | absorptionTime ω = ⊤} := by
    ext ω; simp
  rw [hnot_not]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal_zero

/-- The real-valued absorption time `absorptionRealTime` has finite second moment (`MemLp · 2`)
under `diceChainLaw n s` whenever `0 < s`. -/
theorem memLp_absorptionRealTime {n s : ℕ} (hs : 0 < s) :
    MemLp absorptionRealTime 2 (diceChainLaw n s) := by
  refine (memLp_two_iff_integrable_sq measurable_absorptionRealTime.aestronglyMeasurable).2 ?_
  refine ⟨(measurable_absorptionRealTime.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  set q : ℝ := 1 - ((s : ℝ)⁻¹) ^ n
  have hs_le : (s : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hs)
  have hq0 : 0 ≤ q := by
    dsimp [q]
    have hsn : ((s : ℝ)⁻¹) ^ n ≤ 1 := pow_le_one₀ (by positivity) hs_le
    linarith
  have hq1 : q < 1 := by
    dsimp [q]
    have hsn : (0 : ℝ) < ((s : ℝ)⁻¹) ^ n := by positivity
    linarith
  have hq_abs : |q| < 1 := by rwa [abs_of_nonneg hq0]
  let E : ℕ → Set (ℕ → ℕ) := fun k ↦ {ω | absorptionTime ω = (k : WithTop ℕ)}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
    (measurableSet_singleton (k : WithTop ℕ)).preimage measurable_absorptionTime
  have hpt : ∀ ω, ‖(absorptionRealTime ω) ^ 2‖ₑ =
      ∑' k : ℕ, (E k).indicator (fun _ ↦ ENNReal.ofReal ((k : ℝ) ^ 2)) ω := by
    intro ω
    rw [Real.eNorm_of_nonneg (sq_nonneg _)]
    cases hω : absorptionTime ω with
    | top =>
      have hreal0 : absorptionRealTime ω = 0 := by
        rw [absorptionRealTime, hω]
        change ((⊤ : ℕ∞) : ℝ≥0∞).toReal = 0
        simp
      rw [hreal0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.ofReal_zero]
      symm
      rw [tsum_eq_zero_iff]
      intro k
      have hnot : ω ∉ E k := by simp [E, hω]
      simp [Set.indicator_of_notMem hnot]
    | coe m =>
      have hω' : absorptionTime ω = (m : WithTop ℕ) := hω
      have hreal_m : absorptionRealTime ω = (m : ℝ) := absorptionRealTime_of_eq_coe hω'
      rw [hreal_m, tsum_eq_single m]
      · have hmem : ω ∈ E m := by simp [E, hω']
        rw [Set.indicator_of_mem hmem]
      · intro k hkm
        have hnot : ω ∉ E k := by
          simp only [E, Set.mem_ofPred_eq, hω', Nat.cast_inj]
          exact hkm.symm
        simp [Set.indicator_of_notMem hnot]
  simp_rw [hpt]
  rw [lintegral_tsum fun k ↦ (measurable_const.indicator (hE_meas k)).aemeasurable]
  have hterm_le : ∀ k : ℕ,
      (∫⁻ ω, (E k).indicator (fun _ ↦ ENNReal.ofReal ((k : ℝ) ^ 2)) ω ∂diceChainLaw n s) ≤
        ENNReal.ofReal ((k : ℝ) ^ 2 * q ^ (k - 1)) := by
    intro k
    rw [lintegral_indicator (hE_meas k), setLIntegral_const, ENNReal.ofReal_mul (sq_nonneg _)]
    gcongr
    cases k with
    | zero =>
      simp only [Nat.zero_sub, pow_zero, ENNReal.ofReal_one]
      exact prob_le_one
    | succ m =>
      have hsub : E (m + 1) ⊆ {ω | (m : WithTop ℕ) < absorptionTime ω} := by
        intro ω hω
        simp only [E, Set.mem_ofPred_eq] at hω ⊢
        change WithTop.some m < absorptionTime ω
        rw [hω]
        exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m)
      have hle := (measureReal_mono hsub).trans (measureReal_lt_absorptionTime_le hs m)
      rw [← ENNReal.ofReal_toReal (measure_ne_top (diceChainLaw n s) (E (m + 1))),
        ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal hle
  have hsum_real : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * q ^ (k - 1)) := by
    rw [← summable_nat_add_iff 1]
    have hde : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * q ^ (k + 1 - 1)) =
        fun k : ℕ ↦ (k : ℝ) ^ 2 * q ^ k + 2 * ((k : ℝ) * q ^ k) + q ^ k := by
      ext k; simp only [Nat.add_sub_cancel]; push_cast; ring
    rw [hde]
    exact (((summable_sq_mul_pow_of_abs_lt_one hq_abs).add
      ((summable_mul_pow_of_abs_lt_one hq_abs).mul_left 2)).add
      (summable_geometric_of_lt_one hq0 hq1))
  exact (tsum_le_tsum hterm_le).trans_lt hsum_real.tsum_ofReal_lt_top

/-- The real-valued absorption time is integrable under `diceChainLaw n s` for `0 < s`. -/
theorem integrable_absorptionRealTime {n s : ℕ} (hs : 0 < s) :
    Integrable absorptionRealTime (diceChainLaw n s) :=
  (memLp_absorptionRealTime hs).integrable one_le_two

/-- The squared absorption time is integrable under `diceChainLaw n s` for `0 < s`. -/
theorem integrable_sq_absorptionRealTime {n s : ℕ} (hs : 0 < s) :
    Integrable (fun ω ↦ (absorptionRealTime ω) ^ 2) (diceChainLaw n s) :=
  (memLp_absorptionRealTime hs).integrable_sq

/-! ### Moments, Theorems 4.1 & 4.2, and Closed-Form Equivalence -/

/-- Expected absorption time $\mathbb{E}[T_n^s]$ under `diceChainLaw n s`. -/
noncomputable def expectedAbsorptionTime (n s : ℕ) : ℝ :=
  (diceChainLaw n s)[absorptionRealTime]

/-- Unfolding equation for `expectedAbsorptionTime`. -/
theorem expectedAbsorptionTime_def (n s : ℕ) :
    expectedAbsorptionTime n s = (diceChainLaw n s)[absorptionRealTime] := by
  rfl

/-- Second moment $\mathbb{E}[(T_n^s)^2]$ of the absorption time under `diceChainLaw n s`. -/
noncomputable def secondMomentAbsorptionTime (n s : ℕ) : ℝ :=
  (diceChainLaw n s)[fun ω ↦ (absorptionRealTime ω) ^ 2]

/-- Unfolding equation for `secondMomentAbsorptionTime`. -/
theorem secondMomentAbsorptionTime_def (n s : ℕ) :
    secondMomentAbsorptionTime n s = (diceChainLaw n s)[fun ω ↦ (absorptionRealTime ω) ^ 2] := by
  rfl

/-- Variance $\mathrm{Var}(T_n^s)$ of the absorption time under `diceChainLaw n s`. -/
noncomputable def varianceAbsorptionTime (n s : ℕ) : ℝ :=
  variance absorptionRealTime (diceChainLaw n s)

/-- Unfolding equation for `varianceAbsorptionTime`. -/
theorem varianceAbsorptionTime_def (n s : ℕ) :
    varianceAbsorptionTime n s = variance absorptionRealTime (diceChainLaw n s) := by
  rfl

private theorem ae_absorptionRealTime_zero (s : ℕ) :
    absorptionRealTime =ᵐ[diceChainLaw 0 s] 0 := by
  filter_upwards [ae_eval_zero_diceChainLaw 0 s] with ω hω
  exact absorptionRealTime_eq_zero_of_eval_zero hω

/-- Starting with `0` dice, the expected absorption time is `0`. -/
@[simp]
theorem expectedAbsorptionTime_zero (s : ℕ) : expectedAbsorptionTime 0 s = 0 := by
  rw [expectedAbsorptionTime_def, integral_congr_ae (ae_absorptionRealTime_zero s)]
  exact integral_zero _ _

/-- Starting with `0` dice, the second moment of the absorption time is `0`. -/
@[simp]
theorem secondMomentAbsorptionTime_zero (s : ℕ) : secondMomentAbsorptionTime 0 s = 0 := by
  have hae : (fun ω ↦ (absorptionRealTime ω) ^ 2) =ᵐ[diceChainLaw 0 s] fun _ ↦ 0 := by
    filter_upwards [ae_absorptionRealTime_zero s] with ω hω
    simp [hω]
  rw [secondMomentAbsorptionTime_def, integral_congr_ae hae, integral_zero]

/-- Starting with `0` dice, the variance of the absorption time is `0`. -/
@[simp]
theorem varianceAbsorptionTime_zero (s : ℕ) : varianceAbsorptionTime 0 s = 0 := by
  rw [varianceAbsorptionTime_def, variance_congr (ae_absorptionRealTime_zero s), variance_zero]

/-- For `0 < s`, $\mathrm{Var}(T_n^s) = \mathbb{E}[(T_n^s)^2] - (\mathbb{E}[T_n^s])^2$. -/
theorem varianceAbsorptionTime_eq_sub (n : ℕ) {s : ℕ} (hs : 0 < s) :
    varianceAbsorptionTime n s =
      secondMomentAbsorptionTime n s - (expectedAbsorptionTime n s) ^ 2 := by
  rw [varianceAbsorptionTime_def, variance_eq_sub (memLp_absorptionRealTime hs)]
  rfl

private theorem integrable_shift_absorptionRealTime (n : ℕ) {s : ℕ} (hs : 0 < s) :
    Integrable (fun ω ↦ absorptionRealTime (TauCeti.Probability.shift ℕ ω))
      (diceChainLaw n s) := by
  refine (integrable_map_measure measurable_absorptionRealTime.aestronglyMeasurable
    TauCeti.Probability.measurable_shift.aemeasurable).mp ?_
  rw [diceChainLaw_map_shift]
  refine integrable_finsetSum_measure.mpr fun k _ ↦ ?_
  exact (integrable_absorptionRealTime hs).smul_measure ENNReal.ofReal_lt_top.ne

private theorem integrable_shift_sq_absorptionRealTime (n : ℕ) {s : ℕ} (hs : 0 < s) :
    Integrable (fun ω ↦ (absorptionRealTime (TauCeti.Probability.shift ℕ ω)) ^ 2)
      (diceChainLaw n s) := by
  refine (integrable_map_measure (measurable_absorptionRealTime.pow_const 2).aestronglyMeasurable
    TauCeti.Probability.measurable_shift.aemeasurable).mp ?_
  rw [diceChainLaw_map_shift]
  refine integrable_finsetSum_measure.mpr fun k _ ↦ ?_
  exact (integrable_sq_absorptionRealTime hs).smul_measure ENNReal.ofReal_lt_top.ne

private theorem integral_shift_absorptionRealTime (n : ℕ) {s : ℕ} (hs : 0 < s) :
    (diceChainLaw n s)[fun ω ↦ absorptionRealTime (TauCeti.Probability.shift ℕ ω)] =
      ∑ k ∈ Finset.range (n + 1),
        (diceTransitionKernel s n).real {k} * expectedAbsorptionTime k s := by
  rw [← integral_map TauCeti.Probability.measurable_shift.aemeasurable
      measurable_absorptionRealTime.aestronglyMeasurable,
    diceChainLaw_map_shift, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal measureReal_nonneg,
      expectedAbsorptionTime_def]
  · exact fun k _ ↦ (integrable_absorptionRealTime hs).smul_measure ENNReal.ofReal_lt_top.ne

private theorem integral_shift_sq_absorptionRealTime (n : ℕ) {s : ℕ} (hs : 0 < s) :
    (diceChainLaw n s)[fun ω ↦ (absorptionRealTime (TauCeti.Probability.shift ℕ ω)) ^ 2] =
      ∑ k ∈ Finset.range (n + 1),
        (diceTransitionKernel s n).real {k} * secondMomentAbsorptionTime k s := by
  rw [← integral_map TauCeti.Probability.measurable_shift.aemeasurable
      (measurable_absorptionRealTime.pow_const 2).aestronglyMeasurable,
    diceChainLaw_map_shift, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal measureReal_nonneg,
      secondMomentAbsorptionTime_def]
  · exact fun k _ ↦ (integrable_sq_absorptionRealTime hs).smul_measure ENNReal.ofReal_lt_top.ne

private theorem expectedAbsorptionTime_eq_one_add_sum {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    expectedAbsorptionTime n s =
      1 + ∑ k ∈ Finset.range (n + 1),
        (diceTransitionKernel s n).real {k} * expectedAbsorptionTime k s := by
  have hae : absorptionRealTime =ᵐ[diceChainLaw n s]
      fun ω ↦ 1 + absorptionRealTime (TauCeti.Probability.shift ℕ ω) := by
    filter_upwards [ae_eval_zero_diceChainLaw n s, ae_absorptionTime_ne_top hs] with ω h0 hfin
    exact absorptionRealTime_eq_one_add_shift (by rw [h0]; exact Nat.ne_of_gt hn) hfin
  rw [expectedAbsorptionTime_def, integral_congr_ae hae,
    integral_add (integrable_const 1) (integrable_shift_absorptionRealTime n hs),
    integral_const, probReal_univ, smul_eq_mul, mul_one,
    integral_shift_absorptionRealTime n hs]

private theorem one_sub_one_sub_inv_pow_ne_zero {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    1 - (1 - (s : ℝ)⁻¹) ^ n ≠ 0 := by
  have h1s_nonneg : 0 ≤ 1 - (s : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hs))
  have h1s_lt : 1 - (s : ℝ)⁻¹ < 1 := by
    have hs_pos : (0 : ℝ) < (s : ℝ)⁻¹ := by positivity
    linarith
  have hpow : (1 - (s : ℝ)⁻¹) ^ n < 1 := pow_lt_one₀ h1s_nonneg h1s_lt (Nat.ne_of_gt hn)
  linarith

/-- Recursive formula for the expected absorption time for all positive `n` and `s`:
$\mathbb{E}[T_n^s] = \frac{1 + \sum_{k=0}^{n-1} \binom{n}{k} s^{-(n-k)} (1 - s^{-1})^k
\mathbb{E}[T_k^s]}{1 - (1 - s^{-1})^n}$. -/
theorem expectedAbsorptionTime_recurrence_of_pos {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    expectedAbsorptionTime n s =
      (1 + ∑ k ∈ Finset.range n,
        (n.choose k : ℝ) * ((s : ℝ)⁻¹) ^ (n - k) * (1 - (s : ℝ)⁻¹) ^ k *
          expectedAbsorptionTime k s) /
        (1 - (1 - (s : ℝ)⁻¹) ^ n) := by
  have hstep := expectedAbsorptionTime_eq_one_add_sum hn hs
  rw [Finset.sum_range_succ] at hstep
  have hsum :
      (∑ k ∈ Finset.range n, (diceTransitionKernel s n).real {k} * expectedAbsorptionTime k s) =
        ∑ k ∈ Finset.range n,
          (n.choose k : ℝ) * ((s : ℝ)⁻¹) ^ (n - k) * (1 - (s : ℝ)⁻¹) ^ k *
            expectedAbsorptionTime k s := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [diceTransitionKernel_real_singleton hs n k,
      ite_eq_left (Nat.le_of_lt (Finset.mem_range.mp hk))]
  have hdiag : (diceTransitionKernel s n).real {n} = (1 - (s : ℝ)⁻¹) ^ n := by
    rw [diceTransitionKernel_real_singleton hs n n, ite_eq_left (le_refl n)]
    simp
  rw [hsum, hdiag] at hstep
  rw [eq_div_iff (one_sub_one_sub_inv_pow_ne_zero hn hs)]
  linarith

/-- Markovian recursive formula for the expected absorption time $\mathbb{E}[T_n^s]$ under
$0 < n \le s$. -/
theorem expectedAbsorptionTime_recurrence {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) :
    expectedAbsorptionTime n s =
      (1 + ∑ k ∈ Finset.range n,
        (n.choose k : ℝ) * ((s : ℝ)⁻¹) ^ (n - k) * (1 - (s : ℝ)⁻¹) ^ k *
          expectedAbsorptionTime k s) /
        (1 - (1 - (s : ℝ)⁻¹) ^ n) :=
  expectedAbsorptionTime_recurrence_of_pos hn (lt_of_lt_of_le hn hns)

/-- Recursive formula for the second moment of the absorption time for all positive `n` and `s`:
$\mathbb{E}[(T_n^s)^2] = \frac{\sum_{k=0}^{n-1} \binom{n}{k} s^{-(n-k)} (1 - s^{-1})^k
\mathbb{E}[(T_k^s)^2] - 1 + 2\mathbb{E}[T_n^s]}{1 - (1 - s^{-1})^n}$. -/
theorem secondMomentAbsorptionTime_recurrence_of_pos {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    secondMomentAbsorptionTime n s =
      ((∑ k ∈ Finset.range n,
          (n.choose k : ℝ) * ((s : ℝ)⁻¹) ^ (n - k) * (1 - (s : ℝ)⁻¹) ^ k *
            secondMomentAbsorptionTime k s) -
        1 + 2 * expectedAbsorptionTime n s) /
        (1 - (1 - (s : ℝ)⁻¹) ^ n) := by
  have hae : (fun ω ↦ (absorptionRealTime ω) ^ 2) =ᵐ[diceChainLaw n s]
      fun ω ↦ (1 + 2 * absorptionRealTime (TauCeti.Probability.shift ℕ ω)) +
        (absorptionRealTime (TauCeti.Probability.shift ℕ ω)) ^ 2 := by
    filter_upwards [ae_eval_zero_diceChainLaw n s, ae_absorptionTime_ne_top hs] with ω h0 hfin
    rw [absorptionRealTime_eq_one_add_shift (by rw [h0]; exact Nat.ne_of_gt hn) hfin]
    ring
  have h12 : Integrable
      (fun ω ↦ 1 + 2 * absorptionRealTime (TauCeti.Probability.shift ℕ ω)) (diceChainLaw n s) :=
    (integrable_const 1).add ((integrable_shift_absorptionRealTime n hs).const_mul 2)
  have hsq : secondMomentAbsorptionTime n s =
      1 + 2 * ∑ k ∈ Finset.range (n + 1),
          (diceTransitionKernel s n).real {k} * expectedAbsorptionTime k s +
        ∑ k ∈ Finset.range (n + 1),
          (diceTransitionKernel s n).real {k} * secondMomentAbsorptionTime k s := by
    rw [secondMomentAbsorptionTime_def, integral_congr_ae hae,
      integral_add h12 (integrable_shift_sq_absorptionRealTime n hs),
      integral_add (integrable_const 1) ((integrable_shift_absorptionRealTime n hs).const_mul 2),
      integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
      integral_shift_absorptionRealTime n hs, integral_shift_sq_absorptionRealTime n hs]
  have hev_step := expectedAbsorptionTime_eq_one_add_sum hn hs
  nth_rw 2 [Finset.sum_range_succ] at hsq
  have hsum :
      (∑ k ∈ Finset.range n,
          (diceTransitionKernel s n).real {k} * secondMomentAbsorptionTime k s) =
        ∑ k ∈ Finset.range n,
          (n.choose k : ℝ) * ((s : ℝ)⁻¹) ^ (n - k) * (1 - (s : ℝ)⁻¹) ^ k *
            secondMomentAbsorptionTime k s := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [diceTransitionKernel_real_singleton hs n k,
      ite_eq_left (Nat.le_of_lt (Finset.mem_range.mp hk))]
  have hdiag : (diceTransitionKernel s n).real {n} = (1 - (s : ℝ)⁻¹) ^ n := by
    rw [diceTransitionKernel_real_singleton hs n n, ite_eq_left (le_refl n)]
    simp
  rw [hsum, hdiag] at hsq
  rw [eq_div_iff (one_sub_one_sub_inv_pow_ne_zero hn hs)]
  linarith

/-- Markovian recursive formula for the second moment $\mathbb{E}[(T_n^s)^2]$ under
$0 < n \le s$. -/
theorem secondMomentAbsorptionTime_recurrence {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) :
    secondMomentAbsorptionTime n s =
      ((∑ k ∈ Finset.range n,
          (n.choose k : ℝ) * ((s : ℝ)⁻¹) ^ (n - k) * (1 - (s : ℝ)⁻¹) ^ k *
            secondMomentAbsorptionTime k s) -
        1 + 2 * expectedAbsorptionTime n s) /
        (1 - (1 - (s : ℝ)⁻¹) ^ n) :=
  secondMomentAbsorptionTime_recurrence_of_pos hn (lt_of_lt_of_le hn hns)

/-- Recursive formula for the variance $\mathrm{Var}(T_n^s)$ for all positive `n` and `s`. -/
theorem varianceAbsorptionTime_recurrence_of_pos {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    varianceAbsorptionTime n s =
      ((∑ k ∈ Finset.range n,
          (n.choose k : ℝ) * ((s : ℝ)⁻¹) ^ (n - k) * (1 - (s : ℝ)⁻¹) ^ k *
            secondMomentAbsorptionTime k s) -
        1 + 2 * expectedAbsorptionTime n s) /
        (1 - (1 - (s : ℝ)⁻¹) ^ n) -
        (expectedAbsorptionTime n s) ^ 2 := by
  rw [varianceAbsorptionTime_eq_sub n hs, secondMomentAbsorptionTime_recurrence_of_pos hn hs]

/-- Markovian recursive formula for the variance $\mathrm{Var}(T_n^s)$ under $0 < n \le s$. -/
theorem varianceAbsorptionTime_recurrence {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) :
    varianceAbsorptionTime n s =
      ((∑ k ∈ Finset.range n,
          (n.choose k : ℝ) * ((s : ℝ)⁻¹) ^ (n - k) * (1 - (s : ℝ)⁻¹) ^ k *
            secondMomentAbsorptionTime k s) -
        1 + 2 * expectedAbsorptionTime n s) /
        (1 - (1 - (s : ℝ)⁻¹) ^ n) -
        (expectedAbsorptionTime n s) ^ 2 :=
  varianceAbsorptionTime_recurrence_of_pos hn (lt_of_lt_of_le hn hns)

/-- Identification of the expected absorption time with the closed-form alternating binomial
formula `nonRecExpectedValueFormula n (s⁻¹)` for all `0 < s` and `n`. -/
theorem expectedAbsorptionTime_eq_formula {s : ℕ} (hs : 0 < s) (n : ℕ) :
    expectedAbsorptionTime n s = nonRecExpectedValueFormula n (s : ℝ)⁻¹ :=
  eq_nonRecExpectedValueFormula_of_recurrence (p := (s : ℝ)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hs)) (expectedAbsorptionTime_zero s)
    (fun _ hm ↦ expectedAbsorptionTime_recurrence_of_pos hm hs) n

/-- Identification of the second moment of the absorption time with the closed-form alternating
binomial formula `nonRecSecondMomentFormula n (s⁻¹)` for all `0 < s` and `n`. -/
theorem secondMomentAbsorptionTime_eq_formula {s : ℕ} (hs : 0 < s) (n : ℕ) :
    secondMomentAbsorptionTime n s = nonRecSecondMomentFormula n (s : ℝ)⁻¹ :=
  eq_nonRecSecondMomentFormula_of_recurrence (p := (s : ℝ)⁻¹)
    (y := fun m ↦ secondMomentAbsorptionTime m s) (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hs)) (secondMomentAbsorptionTime_zero s)
    (fun m hm ↦ by
      rw [secondMomentAbsorptionTime_recurrence_of_pos hm hs,
        expectedAbsorptionTime_eq_formula hs m])
    n

/-- Identification of the variance of the absorption time with the closed-form formula
`nonRecVarianceFormula n (s⁻¹)` for all `0 < s` and `n`. -/
theorem varianceAbsorptionTime_eq_formula {s : ℕ} (hs : 0 < s) (n : ℕ) :
    varianceAbsorptionTime n s = nonRecVarianceFormula n (s : ℝ)⁻¹ := by
  rw [varianceAbsorptionTime_eq_sub n hs, nonRecVarianceFormula_def,
    secondMomentAbsorptionTime_eq_formula hs n, expectedAbsorptionTime_eq_formula hs n]

/-- Single-die benchmark (`n = 1`, `0 < s`): expected absorption time is `s`. -/
@[simp]
theorem expectedAbsorptionTime_one {s : ℕ} (hs : 0 < s) :
    expectedAbsorptionTime 1 s = (s : ℝ) := by
  rw [expectedAbsorptionTime_eq_formula hs 1, nonRecExpectedValueFormula_one (by positivity)]
  simp

/-- Single-die benchmark (`n = 1`, `0 < s`): second moment is `2 * s^2 - s`. -/
@[simp]
theorem secondMomentAbsorptionTime_one {s : ℕ} (hs : 0 < s) :
    secondMomentAbsorptionTime 1 s = 2 * (s : ℝ) ^ 2 - (s : ℝ) := by
  rw [secondMomentAbsorptionTime_eq_formula hs 1, nonRecSecondMomentFormula_one (by positivity)]
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  field_simp [hs0]

/-- Single-die benchmark (`n = 1`, `0 < s`): variance is `s^2 - s`. -/
@[simp]
theorem varianceAbsorptionTime_one {s : ℕ} (hs : 0 < s) :
    varianceAbsorptionTime 1 s = (s : ℝ) ^ 2 - (s : ℝ) := by
  rw [varianceAbsorptionTime_eq_formula hs 1, nonRecVarianceFormula_one (by positivity)]
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  field_simp [hs0]

/-- Two-dice benchmark (`n = 2`, `0 < s`): expected absorption time is
`(3 * s^2 - 2 * s) / (2 * s - 1)`. -/
theorem expectedAbsorptionTime_two {s : ℕ} (hs : 0 < s) :
    expectedAbsorptionTime 2 s = (3 * (s : ℝ) ^ 2 - 2 * (s : ℝ)) / (2 * (s : ℝ) - 1) := by
  rw [expectedAbsorptionTime_eq_formula hs 2, ← one_div,
    nonRecExpectedValueFormula_two_inv (by exact_mod_cast hs)]

/-- One-sided-die boundary (`s = 1`, `n > 0`): every die is removed on the first turn, so the
expected absorption time and second moment equal `1`, and the variance equals `0`. -/
theorem expectedAbsorptionTime_faces_one {n : ℕ} (hn : 0 < n) :
    expectedAbsorptionTime n 1 = 1 := by
  rw [expectedAbsorptionTime_eq_formula one_pos n]
  simpa using nonRecExpectedValueFormula_at_one hn

/-- One-sided-die boundary (`s = 1`, `n > 0`): the second moment equals `1`. -/
theorem secondMomentAbsorptionTime_faces_one {n : ℕ} (hn : 0 < n) :
    secondMomentAbsorptionTime n 1 = 1 := by
  rw [secondMomentAbsorptionTime_eq_formula one_pos n]
  simpa using nonRecSecondMomentFormula_at_one hn

/-- One-sided-die boundary (`s = 1`): the variance of the absorption time vanishes. -/
@[simp]
theorem varianceAbsorptionTime_faces_one (n : ℕ) :
    varianceAbsorptionTime n 1 = 0 := by
  rw [varianceAbsorptionTime_eq_formula one_pos n]
  simp

end Papers.arxiv_2512_12262

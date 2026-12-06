module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Shenoy, "The discrete renewal theorem
   with bounded interevent times", arXiv:2510.14020 (v1), https://arxiv.org/abs/2510.14020, DOI:
   https://doi.org/10.1017/mag.2023.73. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2510_14020.Theorem1
public import TauCeti.Probability.GeneratingFunction
public import TauCeti.Probability.Renewal.Countdown.Basic

import TauCeti.Probability.Renewal.Lattice.Blackwell

/-!
# Repaired Erdős–Feller–Pollard Theorem, Generating Functions, and Countdown Link

This module formalizes the unbounded-support discrete renewal convergence theorem, the formal
power series and discrete generating function identities, the polynomial specialization under
bounded jump support, and the countdown Markov chain representation.

## Main declarations

* `Papers.«arxiv-2510.14020».one_le_jumpMeanENN`,
  `Papers.«arxiv-2510.14020».jumpMeanENN_inv_le_one`,
  `Papers.«arxiv-2510.14020».jumpMeanENN_inv_ne_top`: lower bound `1 ≤ jumpMeanENN P X` and
  finiteness of its reciprocal `(jumpMeanENN P X)⁻¹` for positive jumps.
* `Papers.«arxiv-2510.14020».erdos_feller_pollard_repaired`,
  `Papers.«arxiv-2510.14020».erdos_feller_pollard_finite_mean`,
  `Papers.«arxiv-2510.14020».erdos_feller_pollard_infinite_mean`,
  `Papers.«arxiv-2510.14020».erdos_feller_pollard_iff_isAperiodicJump_of_finiteMean`,
  `Papers.«arxiv-2510.14020».exists_tendsto_renewalProb_iff`,
  `Papers.«arxiv-2510.14020».erdos_feller_pollard_iff`: repaired unbounded-support
  Erdős–Feller–Pollard convergence theorem (`uₙ → (𝔼[X₀])⁻¹` under aperiodicity, and `uₙ → 0`
  whenever `𝔼[X₀] = ∞` even without aperiodicity), together with sharp characterizations of
  convergence.
* `Papers.«arxiv-2510.14020».jumpDGF`, `Papers.«arxiv-2510.14020».renewalDGF`,
  `Papers.«arxiv-2510.14020».jumpDGF_eq_pgf`, `Papers.«arxiv-2510.14020».jumpPowerSeries`,
  `Papers.«arxiv-2510.14020».renewalPowerSeries`,
  `Papers.«arxiv-2510.14020».one_sub_jumpPowerSeries_mul_renewalPowerSeries`,
  `Papers.«arxiv-2510.14020».renewalPowerSeries_eq_inv`,
  `Papers.«arxiv-2510.14020».abs_jumpDGF_lt_one_of_abs_lt_one`,
  `Papers.«arxiv-2510.14020».one_sub_jumpDGF_ne_zero`,
  `Papers.«arxiv-2510.14020».one_sub_jumpDGF_mul_renewalDGF`,
  `Papers.«arxiv-2510.14020».renewalDGF_eq_one_div_one_sub_jumpDGF`: formal power series and
  discrete generating functions `F(s)` and `U(s)` satisfying `U(s) = 1 / (1 - F(s))` for `|s| < 1`.
* `Papers.«arxiv-2510.14020».oneSubJumpPoly`, `Papers.«arxiv-2510.14020».oneSubJumpPoly_eval`,
  `Papers.«arxiv-2510.14020».oneSubJumpPoly_natDegree_le`,
  `Papers.«arxiv-2510.14020».oneSubJumpPoly_eval_eq_one_sub_jumpDGF`,
  `Papers.«arxiv-2510.14020».oneSubJumpPoly_eval_eq_one_sub_pgf`,
  `Papers.«arxiv-2510.14020».renewalDGF_eq_one_div_oneSubJumpPoly_eval`: polynomial representation
  of `1 - F(s)` under `HasBoundedJumpSupport`.
* `Papers.«arxiv-2510.14020».renewalProb_eq_countdownKernel_pow`,
  `Papers.«arxiv-2510.14020».tendsto_countdownKernel_of_isAperiodicJump`: Markov chain
  countdown-kernel link `uₙ = ((countdownKernel ^ n) 0).real {0}` and its convergence.

## Source correspondence

* `3.Background_and_History.tex`:
  - Lines 1--5 (unbounded-support Erdős–Feller–Pollard theorem):
    `Papers.«arxiv-2510.14020».erdos_feller_pollard_repaired`,
    `Papers.«arxiv-2510.14020».erdos_feller_pollard_finite_mean`,
    `Papers.«arxiv-2510.14020».erdos_feller_pollard_infinite_mean`,
    `Papers.«arxiv-2510.14020».erdos_feller_pollard_iff_isAperiodicJump_of_finiteMean`,
    `Papers.«arxiv-2510.14020».exists_tendsto_renewalProb_iff`, and
    `Papers.«arxiv-2510.14020».erdos_feller_pollard_iff`.
  - Lines 1--5, Eq. (5): `Papers.«arxiv-2510.14020».jumpDGF`,
    `Papers.«arxiv-2510.14020».renewalDGF`, `Papers.«arxiv-2510.14020».jumpPowerSeries`,
    `Papers.«arxiv-2510.14020».renewalPowerSeries`,
    `Papers.«arxiv-2510.14020».renewalPowerSeries_eq_inv`,
    `Papers.«arxiv-2510.14020».renewalDGF_eq_one_div_one_sub_jumpDGF`.
  - Lines 7--9 (bounded-support polynomial `1 - F(s)`):
    `Papers.«arxiv-2510.14020».oneSubJumpPoly`,
    `Papers.«arxiv-2510.14020».oneSubJumpPoly_natDegree_le`,
    `Papers.«arxiv-2510.14020».oneSubJumpPoly_eval_eq_one_sub_jumpDGF`,
    `Papers.«arxiv-2510.14020».renewalDGF_eq_one_div_oneSubJumpPoly_eval`.
  - Line 11 (Markov chain link): `Papers.«arxiv-2510.14020».renewalProb_eq_countdownKernel_pow`,
    `Papers.«arxiv-2510.14020».tendsto_countdownKernel_of_isAperiodicJump`.

## Formalization notes

* `3.Background_and_History.tex` (lines 1--5) omits the aperiodicity
  hypothesis `IsAperiodicJump P X` in the unbounded-support convergence statement when the mean is
  finite (refuted by the finite-mean period-`2` counterexample
  `Papers.«arxiv-2510.14020».erratum_efp_periodic` in
  `Papers/arxiv_2510_14020/EfpCounterexamples.lean`). The theorems `erdos_feller_pollard_repaired`
  and `erdos_feller_pollard_finite_mean` supply the repaired statement under `IsAperiodicJump P X`,
  `erdos_feller_pollard_infinite_mean` proves `uₙ → 0` when `jumpMeanENN P X = ⊤` without
  assuming aperiodicity, `erdos_feller_pollard_iff_isAperiodicJump_of_finiteMean` proves necessity
  of aperiodicity when the mean is finite, and `erdos_feller_pollard_iff` characterizes
  convergence globally by `jumpMeanENN P X = ⊤ ∨ IsAperiodicJump P X`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2510_14020

section ErdosFellerPollard

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℕ}

/-- For positive jumps on a probability space, the extended mean satisfies `1 ≤ jumpMeanENN P X`.
-/
theorem one_le_jumpMeanENN [IsProbabilityMeasure P] (hpos : P {ω | X 0 ω = 0} = 0) :
    1 ≤ jumpMeanENN P X := by
  have hae : ∀ᵐ ω ∂P, (1 : ℝ≥0∞) ≤ (X 0 ω : ℝ≥0∞) := by
    have hne : ∀ᵐ ω ∂P, X 0 ω ≠ 0 := ae_iff.2 (by simpa using hpos)
    filter_upwards [hne] with ω hω
    exact_mod_cast Nat.pos_of_ne_zero hω
  calc
    (1 : ℝ≥0∞) = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := by simp
    _ ≤ ∫⁻ ω, (X 0 ω : ℝ≥0∞) ∂P := lintegral_mono_ae hae
    _ = jumpMeanENN P X := (jumpMeanENN_def P X).symm

/-- For positive jumps on a probability space, `(jumpMeanENN P X)⁻¹ ≤ 1`. -/
theorem jumpMeanENN_inv_le_one [IsProbabilityMeasure P] (hpos : P {ω | X 0 ω = 0} = 0) :
    (jumpMeanENN P X)⁻¹ ≤ 1 :=
  ENNReal.inv_le_one.2 (one_le_jumpMeanENN hpos)

/-- For positive jumps on a probability space, `(jumpMeanENN P X)⁻¹ ≠ ⊤` (including when the mean
is infinite, where the inverse is `0`). -/
theorem jumpMeanENN_inv_ne_top [IsProbabilityMeasure P] (hpos : P {ω | X 0 ω = 0} = 0) :
    (jumpMeanENN P X)⁻¹ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (jumpMeanENN_inv_le_one hpos)

/-- Repaired Erdős–Feller–Pollard discrete renewal theorem for arbitrary positive integer jump
distributions without bounded jump support: if the jump law is aperiodic, then
`renewalProb P X n` converges to `((jumpMeanENN P X)⁻¹).toReal`. -/
theorem erdos_feller_pollard_repaired (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0)
    (haper : IsAperiodicJump P X) :
    Tendsto (renewalProb P X) atTop (𝓝 ((jumpMeanENN P X)⁻¹).toReal) := by
  have := hindep.isProbabilityMeasure
  have hX0 : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  have : IsProbabilityMeasure (nnrealJumpLaw P X) := isProbabilityMeasure_nnrealJumpLaw hX0
  have hspan : (nnrealJumpLaw P X).IsLatticeSpan 1 := isLatticeSpan_nnrealJumpLaw_one hX0
  have hmax : IsGreatest {b | (nnrealJumpLaw P X).IsLatticeSpan b} 1 :=
    (isGreatest_isLatticeSpan_nnrealJumpLaw_one_iff hX0).2 haper
  have hlim := hspan.tendsto_renewalMeasure_real_mul hmax
  rw [← jumpMeanENN_eq_lintegral_nnrealJumpLaw hX0] at hlim
  simp only [mul_one, NNReal.coe_one, one_mul] at hlim
  refine hlim.congr fun n ↦ ?_
  exact (renewalProb_eq_renewalMeasure_real hindep hid hpos n).symm

/-- Finite-mean specialization of the Erdős–Feller–Pollard theorem: if `X₀` is integrable and
aperiodic, then `renewalProb P X n → 1 / ∫ ω, (X₀ ω : ℝ) ∂P`. -/
theorem erdos_feller_pollard_finite_mean (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0)
    (haper : IsAperiodicJump P X) (hint : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) :
    Tendsto (renewalProb P X) atTop (𝓝 (1 / ∫ ω, (X 0 ω : ℝ) ∂P)) := by
  have := hindep.isProbabilityMeasure
  rw [one_div_integral_eq_toReal_inv_jumpMeanENN hpos hint]
  exact erdos_feller_pollard_repaired hindep hid hpos haper

private lemma setGcd_pos_of_pos [IsProbabilityMeasure P] (hX0 : AEMeasurable (X 0) P)
    (hpos : P {ω | X 0 ω = 0} = 0) :
    0 < Nat.setGcd {j : ℕ | 0 < j ∧ 0 < jumpProb P X j} := by
  let s : Set ℕ := {j : ℕ | 0 < j ∧ 0 < jumpProb P X j}
  have hex_pos : ∃ j, 0 < j ∧ 0 < jumpProb P X j := by
    by_contra! hall
    have hzero : ∀ j : ℕ, jumpProb P X (j + 1) = 0 := fun j ↦
      le_antisymm (hall (j + 1) (Nat.succ_pos j)) (jumpProb_nonneg P X (j + 1))
    have hsum := (hasSum_jumpProb hX0 hpos).tsum_eq
    simp [hzero] at hsum
  obtain ⟨j₀, hj₀_pos, hj₀⟩ := hex_pos
  exact Nat.pos_of_dvd_of_pos (Nat.setGcd_dvd_of_mem (s := s) ⟨hj₀_pos, hj₀⟩) hj₀_pos

private lemma setGcd_dvd_of_pos_jumpProb {j : ℕ} (hj : 0 < jumpProb P X j) :
    Nat.setGcd {k : ℕ | 0 < k ∧ 0 < jumpProb P X k} ∣ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · exact dvd_zero _
  · exact Nat.setGcd_dvd_of_mem ⟨hj_pos, hj⟩

private lemma renewalProb_eq_zero_of_not_dvd {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℕ} (hid : ∀ n, IdentDistrib (X n) (X 0) P P) {d : ℕ}
    (hdvd : ∀ j : ℕ, 0 < jumpProb P X j → d ∣ j) {n : ℕ} (hn : ¬ d ∣ n) :
    renewalProb P X n = 0 := by
  have hae_step : ∀ᵐ ω ∂P, ∀ m : ℕ, d ∣ X m ω := by
    classical
    refine ae_all_iff.2 fun m ↦ ?_
    rw [ae_iff]
    have hsub : {ω | ¬ d ∣ X m ω} ⊆ ⋃ j : ℕ, if d ∣ j then ∅ else {ω | X m ω = j} := by
      intro ω hω
      refine Set.mem_iUnion.2 ⟨X m ω, ?_⟩
      simp only [Set.mem_ofPred_eq] at hω
      simp [hω]
    refine measure_mono_null hsub (measure_iUnion_null fun j ↦ ?_)
    by_cases hj : d ∣ j
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      have h0 : jumpProb P X j = 0 := by
        by_contra hne
        exact hj (hdvd j (lt_of_le_of_ne (jumpProb_nonneg P X j) (Ne.symm hne)))
      have hmeas : P {ω | X m ω = j} = P {ω | X 0 ω = j} :=
        (hid m).measure_mem_eq (measurableSet_singleton j)
      rw [hmeas, ← measureReal_eq_zero_iff (measure_ne_top P _), ← jumpProb_def, h0]
  have hae_sum : ∀ᵐ ω ∂P, ∀ m : ℕ, d ∣ jumpSum X m ω := by
    filter_upwards [hae_step] with ω hω m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [jumpSum_succ]
      exact dvd_add ih (hω m)
  have hnull : P (hitsSquare X n) = 0 := by
    refine measure_mono_null (fun ω hw ↦ ?_) (ae_iff.1 hae_sum)
    obtain ⟨m, hm⟩ := (mem_hitsSquare X n ω).1 hw
    intro h
    exact hn (hm ▸ h m)
  rw [renewalProb_def, measureReal_eq_zero_iff (measure_ne_top P _)]
  exact hnull

private lemma tendsto_renewalProb_mul_setGcd (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0) :
    Tendsto
      (fun k : ℕ ↦ renewalProb P X (k * Nat.setGcd {j : ℕ | 0 < j ∧ 0 < jumpProb P X j}))
      atTop
      (𝓝 ((Nat.setGcd {j : ℕ | 0 < j ∧ 0 < jumpProb P X j} : ℝ) *
        ((jumpMeanENN P X)⁻¹).toReal)) := by
  have := hindep.isProbabilityMeasure
  have hX0 : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  let s : Set ℕ := {j : ℕ | 0 < j ∧ 0 < jumpProb P X j}
  let d : ℕ := Nat.setGcd s
  have : IsProbabilityMeasure (nnrealJumpLaw P X) := isProbabilityMeasure_nnrealJumpLaw hX0
  have h1 : (nnrealJumpLaw P X).IsLatticeSpan 1 := isLatticeSpan_nnrealJumpLaw_one hX0
  have h0compl : (nnrealJumpLaw P X) {0}ᶜ ≠ 0 := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton 0), nnrealJumpLaw_singleton_zero hX0 hpos]
    norm_num
  have hset_eq : {n : ℕ | 0 < n ∧ 0 < (nnrealJumpLaw P X) {(n : ℝ≥0) * 1}} = s := by
    ext j
    simp only [s, Set.mem_ofPred_eq, mul_one, nnrealJumpLaw_singleton_nat hX0 j, jumpProb_def,
      Measure.real_def, ENNReal.toReal_pos_iff, measure_lt_top P _, and_true]
  have hmax : IsGreatest {b | (nnrealJumpLaw P X).IsLatticeSpan b} (d : ℝ≥0) := by
    have hg := h1.isGreatest_setGcd_mul h0compl
    rw [hset_eq, mul_one] at hg
    exact hg
  have hlim_mul := hmax.1.tendsto_renewalMeasure_real_mul hmax
  rw [← jumpMeanENN_eq_lintegral_nnrealJumpLaw hX0] at hlim_mul
  refine hlim_mul.congr fun k ↦ ?_
  rw [renewalProb_eq_renewalMeasure_real hindep hid hpos (k * d)]
  congr 2
  push_cast
  rfl

/-- Infinite-mean specialization of the Erdős–Feller–Pollard theorem: if `jumpMeanENN P X = ⊤`,
then `renewalProb P X n → 0` regardless of whether the jump law is aperiodic or periodic. -/
theorem erdos_feller_pollard_infinite_mean (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0)
    (hinf : jumpMeanENN P X = ⊤) :
    Tendsto (renewalProb P X) atTop (𝓝 0) := by
  have := hindep.isProbabilityMeasure
  have hX0 : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  let d : ℕ := Nat.setGcd {j : ℕ | 0 < j ∧ 0 < jumpProb P X j}
  have hd_pos : 0 < d := setGcd_pos_of_pos hX0 hpos
  have hlim_mul := tendsto_renewalProb_mul_setGcd hindep hid hpos
  rw [hinf, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero] at hlim_mul
  rw [tendsto_nhds]
  intro U hU_open h0U
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim_mul (hU_open.mem_nhds h0U))
  refine eventually_atTop.2 ⟨K * d, fun n hn ↦ ?_⟩
  by_cases hdvd : d ∣ n
  · obtain ⟨k, rfl⟩ := hdvd
    have hk : K ≤ k := Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_comm] using hn) hd_pos
    simpa [Nat.mul_comm] using hK k hk
  · rw [renewalProb_eq_zero_of_not_dvd hid (fun _ hj ↦ setGcd_dvd_of_pos_jumpProb hj) hdvd]
    exact h0U

/-- When the jump mean is finite, convergence of `renewalProb P X` is equivalent to aperiodicity
of the jump distribution. -/
theorem erdos_feller_pollard_iff_isAperiodicJump_of_finiteMean (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0)
    (hne : jumpMeanENN P X ≠ ⊤) :
    (∃ L : ℝ, Tendsto (renewalProb P X) atTop (𝓝 L)) ↔ IsAperiodicJump P X := by
  refine ⟨?_, fun haper ↦ ⟨_, erdos_feller_pollard_repaired hindep hid hpos haper⟩⟩
  rintro ⟨L, hL⟩
  by_contra hnot
  have := hindep.isProbabilityMeasure
  have hX0 : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  let d : ℕ := Nat.setGcd {j : ℕ | 0 < j ∧ 0 < jumpProb P X j}
  have hd_pos : 0 < d := setGcd_pos_of_pos hX0 hpos
  have hd_ne_one : d ≠ 1 := by
    rwa [isAperiodicJump_iff] at hnot
  have hd_ge_two : 2 ≤ d := by omega
  have hodd_zero (k : ℕ) : renewalProb P X (k * d + 1) = 0 := by
    refine renewalProb_eq_zero_of_not_dvd hid (fun _ hj ↦ setGcd_dvd_of_pos_jumpProb hj)
      fun hdvd ↦ ?_
    have hd1 : d ∣ 1 := (Nat.dvd_add_right (dvd_mul_left d k)).1 hdvd
    have hle : d ≤ 1 := Nat.le_of_dvd one_pos hd1
    omega
  have hlim_even := tendsto_renewalProb_mul_setGcd hindep hid hpos
  have hlim_odd : Tendsto (fun k : ℕ ↦ renewalProb P X (k * d + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (hodd_zero k).symm)
  have ht_mul : Tendsto (fun k : ℕ ↦ k * d) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun k hk ↦ le_trans hk (Nat.le_mul_of_pos_right k hd_pos)⟩
  have ht_add : Tendsto (fun k : ℕ ↦ k * d + 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦
      ⟨b, fun k hk ↦ le_trans hk (le_trans (Nat.le_mul_of_pos_right k hd_pos) (Nat.le_succ _))⟩
  have hL_mul : L = (d : ℝ) * ((jumpMeanENN P X)⁻¹).toReal :=
    tendsto_nhds_unique (hL.comp ht_mul) hlim_even
  have hL_add : L = 0 := tendsto_nhds_unique (hL.comp ht_add) hlim_odd
  have hinv_pos : 0 < ((jumpMeanENN P X)⁻¹).toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hne) (jumpMeanENN_inv_ne_top hpos)
  have hd_real : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hprod_pos : 0 < (d : ℝ) * ((jumpMeanENN P X)⁻¹).toReal := mul_pos hd_real hinv_pos
  linarith

/-- Sharp global characterization of convergence for arbitrary positive integer jump distributions:
`renewalProb P X` has a finite limit if and only if either the mean is infinite or the jump
distribution is aperiodic. -/
theorem exists_tendsto_renewalProb_iff (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0) :
    (∃ L : ℝ, Tendsto (renewalProb P X) atTop (𝓝 L)) ↔
      (jumpMeanENN P X = ⊤ ∨ IsAperiodicJump P X) := by
  constructor
  · intro hex
    by_cases hinf : jumpMeanENN P X = ⊤
    · exact Or.inl hinf
    · exact Or.inr
        ((erdos_feller_pollard_iff_isAperiodicJump_of_finiteMean hindep hid hpos hinf).1 hex)
  · rintro (hinf | haper)
    · exact ⟨0, erdos_feller_pollard_infinite_mean hindep hid hpos hinf⟩
    · exact ⟨_, erdos_feller_pollard_repaired hindep hid hpos haper⟩

/-- Sharp global characterization of convergence to `((jumpMeanENN P X)⁻¹).toReal` for arbitrary
positive integer jump distributions. -/
theorem erdos_feller_pollard_iff (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0) :
    Tendsto (renewalProb P X) atTop (𝓝 ((jumpMeanENN P X)⁻¹).toReal) ↔
      (jumpMeanENN P X = ⊤ ∨ IsAperiodicJump P X) := by
  constructor
  · intro hlim
    exact (exists_tendsto_renewalProb_iff hindep hid hpos).1 ⟨_, hlim⟩
  · rintro (hinf | haper)
    · rw [hinf, ENNReal.inv_top, ENNReal.toReal_zero]
      exact erdos_feller_pollard_infinite_mean hindep hid hpos hinf
    · exact erdos_feller_pollard_repaired hindep hid hpos haper

end ErdosFellerPollard

section GeneratingFunctions

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℕ}

/-- The discrete generating function `F(s) = ∑' n, fₙ sⁿ` of the single-jump probabilities. -/
@[nolint defsWithUnderscore]
def jumpDGF (P : Measure Ω) (X : ℕ → Ω → ℕ) (s : ℝ) : ℝ :=
  ∑' n : ℕ, jumpProb P X n * s ^ n

/-- Definitional formula for `Papers.«arxiv-2510.14020».jumpDGF`. -/
theorem jumpDGF_def (P : Measure Ω) (X : ℕ → Ω → ℕ) (s : ℝ) :
    jumpDGF P X s = ∑' n : ℕ, jumpProb P X n * s ^ n := (rfl)

@[simp]
theorem jumpDGF_zero (P : Measure Ω) (X : ℕ → Ω → ℕ) :
    jumpDGF P X 0 = jumpProb P X 0 := by
  rw [jumpDGF_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- If `X₀` vanishes with probability `0`, then `jumpDGF P X 0 = 0`. -/
theorem jumpDGF_zero_of_eq_zero (hpos : P {ω | X 0 ω = 0} = 0) :
    jumpDGF P X 0 = 0 := by
  rw [jumpDGF_zero, jumpProb_zero_of_eq_zero hpos]

/-- Under a probability measure with almost-everywhere measurable `X₀`, `jumpDGF P X 1 = 1`. -/
theorem jumpDGF_one [IsProbabilityMeasure P] (hX0 : AEMeasurable (X 0) P) :
    jumpDGF P X 1 = 1 := by
  rw [jumpDGF_def]
  simp [tsum_jumpProb hX0]

/-- Absolute summability of the jump generating series on `[-1, 1]`. -/
theorem summable_norm_jumpDGF_of_abs_le_one [IsFiniteMeasure P] (hX0 : AEMeasurable (X 0) P)
    {s : ℝ} (hs : |s| ≤ 1) : Summable fun n : ℕ ↦ ‖jumpProb P X n * s ^ n‖ := by
  refine (summable_jumpProb hX0).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jumpProb_nonneg P X n), abs_pow]
  exact mul_le_of_le_one_right (jumpProb_nonneg P X n) (pow_le_one₀ (abs_nonneg s) hs)

/-- Summability of the jump generating series on `[-1, 1]`. -/
theorem summable_jumpDGF_of_abs_le_one [IsFiniteMeasure P] (hX0 : AEMeasurable (X 0) P)
    {s : ℝ} (hs : |s| ≤ 1) : Summable fun n : ℕ ↦ jumpProb P X n * s ^ n :=
  (summable_norm_jumpDGF_of_abs_le_one hX0 hs).of_norm

/-- On `[-1, 1]`, `jumpDGF P X` coincides with `TauCeti.Probability.pgf (X 0) P`. -/
theorem jumpDGF_eq_pgf [IsFiniteMeasure P] (hX0 : AEMeasurable (X 0) P) {s : ℝ} (hs : |s| ≤ 1) :
    jumpDGF P X s = TauCeti.Probability.pgf (X 0) P s := by
  have : IsFiniteMeasure (P.map (X 0)) := Measure.isFiniteMeasure_map P (X 0)
  rw [← TauCeti.Probability.pgf_map hX0 s, TauCeti.Probability.pgf_eq_tsum (P.map (X 0)) hs,
    jumpDGF_def]
  refine tsum_congr fun n ↦ ?_
  rw [Measure.real_def, Measure.map_apply_of_aemeasurable hX0 (measurableSet_singleton n),
    jumpProb_def, Measure.real_def]
  rfl

/-- The discrete generating function `U(s) = ∑' n, uₙ sⁿ` of the renewal probabilities. -/
@[nolint defsWithUnderscore]
def renewalDGF (P : Measure Ω) (X : ℕ → Ω → ℕ) (s : ℝ) : ℝ :=
  ∑' n : ℕ, renewalProb P X n * s ^ n

/-- Definitional formula for `Papers.«arxiv-2510.14020».renewalDGF`. -/
theorem renewalDGF_def (P : Measure Ω) (X : ℕ → Ω → ℕ) (s : ℝ) :
    renewalDGF P X s = ∑' n : ℕ, renewalProb P X n * s ^ n := (rfl)

@[simp]
theorem renewalDGF_zero (P : Measure Ω) (X : ℕ → Ω → ℕ) :
    renewalDGF P X 0 = renewalProb P X 0 := by
  rw [renewalDGF_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- Absolute summability of the renewal generating series on `(-1, 1)`. -/
theorem summable_norm_renewalDGF_of_abs_lt_one [IsFiniteMeasure P] (X : ℕ → Ω → ℕ)
    {s : ℝ} (hs : |s| < 1) : Summable fun n : ℕ ↦ ‖renewalProb P X n * s ^ n‖ := by
  refine ((summable_geometric_of_lt_one (abs_nonneg s) hs).mul_left
      (P.real Set.univ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (renewalProb_nonneg P X n), abs_pow]
  have hle : renewalProb P X n ≤ P.real Set.univ := by
    rw [renewalProb_def]
    exact measureReal_mono (Set.subset_univ _)
  exact mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg s) n)

/-- Summability of the renewal generating series on `(-1, 1)`. -/
theorem summable_renewalDGF_of_abs_lt_one [IsFiniteMeasure P] (X : ℕ → Ω → ℕ)
    {s : ℝ} (hs : |s| < 1) : Summable fun n : ℕ ↦ renewalProb P X n * s ^ n :=
  (summable_norm_renewalDGF_of_abs_lt_one X hs).of_norm

/-- Formal power series `∑ fₙ Xⁿ` of the single-jump probabilities. -/
@[nolint defsWithUnderscore]
def jumpPowerSeries (P : Measure Ω) (X : ℕ → Ω → ℕ) : PowerSeries ℝ :=
  PowerSeries.mk (jumpProb P X)

/-- Definitional formula for `Papers.«arxiv-2510.14020».jumpPowerSeries`. -/
theorem jumpPowerSeries_def (P : Measure Ω) (X : ℕ → Ω → ℕ) :
    jumpPowerSeries P X = PowerSeries.mk (jumpProb P X) := (rfl)

@[simp, grind =]
theorem jumpPowerSeries_coeff (P : Measure Ω) (X : ℕ → Ω → ℕ) (n : ℕ) :
    PowerSeries.coeff n (jumpPowerSeries P X) = jumpProb P X n := by
  rw [jumpPowerSeries_def, PowerSeries.coeff_mk]

/-- Formal power series `∑ uₙ Xⁿ` of the renewal probabilities. -/
@[nolint defsWithUnderscore]
def renewalPowerSeries (P : Measure Ω) (X : ℕ → Ω → ℕ) : PowerSeries ℝ :=
  PowerSeries.mk (renewalProb P X)

/-- Definitional formula for `Papers.«arxiv-2510.14020».renewalPowerSeries`. -/
theorem renewalPowerSeries_def (P : Measure Ω) (X : ℕ → Ω → ℕ) :
    renewalPowerSeries P X = PowerSeries.mk (renewalProb P X) := (rfl)

@[simp, grind =]
theorem renewalPowerSeries_coeff (P : Measure Ω) (X : ℕ → Ω → ℕ) (n : ℕ) :
    PowerSeries.coeff n (renewalPowerSeries P X) = renewalProb P X n := by
  rw [renewalPowerSeries_def, PowerSeries.coeff_mk]

private lemma sum_range_one_sub_jumpProb_mul_renewalProb (hindep : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ((if k = 0 then (1 : ℝ) else 0) - jumpProb P X k) * renewalProb P X (n - k) =
      if n = 0 then 1 else 0 := by
  have := hindep.isProbabilityMeasure
  cases n with
  | zero =>
    simp [jumpProb_zero_of_eq_zero hpos, renewalProb_zero]
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.sub_zero,
      zero_sub, neg_mul, Finset.sum_neg_distrib, Nat.add_sub_add_right]
    rw [jumpProb_zero_of_eq_zero hpos, sub_zero, one_mul]
    have hsplit : ∑ x ∈ Finset.range (m + 1), jumpProb P X (x + 1) * renewalProb P X (m - x) =
        ∑ j ∈ Finset.Icc 1 (m + 1), jumpProb P X j * renewalProb P X (m + 1 - j) := by
      refine Finset.sum_bij (fun x _ ↦ x + 1) ?_ ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_Icc.2
          ⟨Nat.succ_pos x, Nat.succ_le_succ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hx))⟩
      · intro x₁ _ x₂ _ h
        omega
      · intro j hj
        have hj_mem := Finset.mem_Icc.1 hj
        exact ⟨j - 1, Finset.mem_range.2 (by omega), by omega⟩
      · intro x _
        rw [Nat.add_sub_add_right]
    have hrec := theorem1_a hindep hid hpos (Nat.succ_pos m)
    rw [← hsplit] at hrec
    linarith

/-- Formal power series renewal identity `(1 - F(X)) * U(X) = 1`. -/
theorem one_sub_jumpPowerSeries_mul_renewalPowerSeries (hindep : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0) :
    (1 - jumpPowerSeries P X) * renewalPowerSeries P X = 1 := by
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (1 - jumpPowerSeries P X) *
        PowerSeries.coeff j (renewalPowerSeries P X))]
  have hterm (k : ℕ) :
      PowerSeries.coeff k (1 - jumpPowerSeries P X) *
          PowerSeries.coeff (n - k) (renewalPowerSeries P X) =
        ((if k = 0 then (1 : ℝ) else 0) - jumpProb P X k) * renewalProb P X (n - k) := by
    rw [map_sub, PowerSeries.coeff_one, jumpPowerSeries_coeff, renewalPowerSeries_coeff]
  simp_rw [hterm]
  exact sum_range_one_sub_jumpProb_mul_renewalProb hindep hid hpos n

/-- Formal power series reciprocal identity `U(X) = (1 - F(X))⁻¹`. -/
theorem renewalPowerSeries_eq_inv (hindep : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0) :
    renewalPowerSeries P X = (1 - jumpPowerSeries P X)⁻¹ := by
  have hcc : PowerSeries.constantCoeff (1 - jumpPowerSeries P X) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, map_sub, PowerSeries.coeff_one,
      jumpPowerSeries_coeff, jumpProb_zero_of_eq_zero hpos]
    norm_num
  rw [PowerSeries.eq_inv_iff_mul_eq_one hcc, mul_comm]
  exact one_sub_jumpPowerSeries_mul_renewalPowerSeries hindep hid hpos

/-- For positive integer jumps under a probability measure, `|jumpDGF P X s| < 1` whenever
`|s| < 1`. -/
theorem abs_jumpDGF_lt_one_of_abs_lt_one [IsProbabilityMeasure P] (hX0 : AEMeasurable (X 0) P)
    (hpos : P {ω | X 0 ω = 0} = 0) {s : ℝ} (hs : |s| < 1) :
    |jumpDGF P X s| < 1 := by
  have hsum_norm := summable_norm_jumpDGF_of_abs_le_one hX0 hs.le
  have hsum_prob := summable_jumpProb hX0
  have hex : ∃ j : ℕ, 0 < j ∧ 0 < jumpProb P X j := by
    by_contra! hall
    have hzero : ∀ j : ℕ, jumpProb P X (j + 1) = 0 := fun j ↦
      le_antisymm (hall (j + 1) (Nat.succ_pos j)) (jumpProb_nonneg P X (j + 1))
    have h1 := (hasSum_jumpProb hX0 hpos).tsum_eq
    simp [hzero] at h1
  obtain ⟨j, hj_pos, hj_prob⟩ := hex
  have hle : ∀ n : ℕ, ‖jumpProb P X n * s ^ n‖ ≤ jumpProb P X n := fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jumpProb_nonneg P X n), abs_pow]
    exact mul_le_of_le_one_right (jumpProb_nonneg P X n) (pow_le_one₀ (abs_nonneg s) hs.le)
  have hlt_j : ‖jumpProb P X j * s ^ j‖ < jumpProb P X j := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jumpProb_nonneg P X j), abs_pow]
    have hpow : |s| ^ j < 1 := pow_lt_one₀ (abs_nonneg s) hs hj_pos.ne'
    exact mul_lt_of_lt_one_right hj_prob hpow
  calc
    |jumpDGF P X s| = ‖∑' n : ℕ, jumpProb P X n * s ^ n‖ := rfl
    _ ≤ ∑' n : ℕ, ‖jumpProb P X n * s ^ n‖ := norm_tsum_le_tsum_norm hsum_norm
    _ < ∑' n : ℕ, jumpProb P X n := hsum_norm.tsum_lt_tsum hle hlt_j hsum_prob
    _ = 1 := tsum_jumpProb hX0

/-- For positive integer jumps under a probability measure, `1 - jumpDGF P X s ≠ 0` whenever
`|s| < 1`. -/
theorem one_sub_jumpDGF_ne_zero [IsProbabilityMeasure P] (hX0 : AEMeasurable (X 0) P)
    (hpos : P {ω | X 0 ω = 0} = 0) {s : ℝ} (hs : |s| < 1) :
    1 - jumpDGF P X s ≠ 0 := by
  have hlt := (abs_lt.1 (abs_jumpDGF_lt_one_of_abs_lt_one hX0 hpos hs)).2
  linarith

/-- Discrete generating function identity `(1 - F(s)) * U(s) = 1` on `(-1, 1)`. -/
theorem one_sub_jumpDGF_mul_renewalDGF (hindep : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0)
    {s : ℝ} (hs : |s| < 1) :
    (1 - jumpDGF P X s) * renewalDGF P X s = 1 := by
  have := hindep.isProbabilityMeasure
  have hX0 : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  let f : ℕ → ℝ := fun n ↦ ((if n = 0 then (1 : ℝ) else 0) - jumpProb P X n) * s ^ n
  let g : ℕ → ℝ := fun n ↦ renewalProb P X n * s ^ n
  have hf_sum : ∑' n : ℕ, f n = 1 - jumpDGF P X s := by
    have hf0 : Summable fun n : ℕ ↦ (if n = 0 then (1 : ℝ) else 0) * s ^ n :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [Finset.mem_singleton.not.1 hn]
    have hf1 := summable_jumpDGF_of_abs_le_one hX0 hs.le
    have hsplit : (fun n : ℕ ↦ f n) = fun n : ℕ ↦
        (if n = 0 then (1 : ℝ) else 0) * s ^ n - jumpProb P X n * s ^ n := by
      ext n
      simp [f, sub_mul]
    rw [hsplit, hf0.tsum_sub hf1, jumpDGF_def, tsum_eq_single 0]
    · simp
    · intro n hn
      simp [hn]
  have hf_norm : Summable fun n : ℕ ↦ ‖f n‖ := by
    have h0 : Summable fun n : ℕ ↦ ‖(if n = 0 then (1 : ℝ) else 0) * s ^ n‖ :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [Finset.mem_singleton.not.1 hn]
    have h1 := summable_norm_jumpDGF_of_abs_le_one hX0 hs.le
    refine (h0.add h1).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hsub : f n = (if n = 0 then (1 : ℝ) else 0) * s ^ n - jumpProb P X n * s ^ n := by
      simp [f, sub_mul]
    rw [hsub]
    exact norm_sub_le _ _
  have hg_norm : Summable fun n : ℕ ↦ ‖g n‖ := summable_norm_renewalDGF_of_abs_lt_one X hs
  rw [← hf_sum, renewalDGF_def,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm]
  have hterm (n : ℕ) :
      ∑ k ∈ Finset.range (n + 1), f k * g (n - k) = if n = 0 then 1 else 0 := by
    have hmul : ∀ k ∈ Finset.range (n + 1),
        f k * g (n - k) =
          (((if k = 0 then (1 : ℝ) else 0) - jumpProb P X k) * renewalProb P X (n - k)) *
            s ^ n := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      dsimp only [f, g]
      calc
        (((if k = 0 then (1 : ℝ) else 0) - jumpProb P X k) * s ^ k) *
            (renewalProb P X (n - k) * s ^ (n - k))
            = (((if k = 0 then (1 : ℝ) else 0) - jumpProb P X k) * renewalProb P X (n - k)) *
                (s ^ k * s ^ (n - k)) := by ring
        _ = (((if k = 0 then (1 : ℝ) else 0) - jumpProb P X k) * renewalProb P X (n - k)) *
              s ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [Finset.sum_congr rfl hmul, ← Finset.sum_mul,
      sum_range_one_sub_jumpProb_mul_renewalProb hindep hid hpos n]
    split_ifs with hn
    · simp [hn]
    · simp
  simp_rw [hterm, tsum_ite_eq]

/-- Reciprocal discrete generating function formula `U(s) = 1 / (1 - F(s))` on `(-1, 1)`. -/
theorem renewalDGF_eq_one_div_one_sub_jumpDGF (hindep : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0)
    {s : ℝ} (hs : |s| < 1) :
    renewalDGF P X s = 1 / (1 - jumpDGF P X s) := by
  have := hindep.isProbabilityMeasure
  have hne := one_sub_jumpDGF_ne_zero (hid 0).aemeasurable_fst hpos hs
  rw [eq_div_iff hne, mul_comm]
  exact one_sub_jumpDGF_mul_renewalDGF hindep hid hpos hs

/-- Polynomial `1 - ∑ j ∈ Finset.Icc 1 S, fⱼ Xʲ` representing `1 - F(s)` under bounded jump
support `S`. -/
@[nolint defsWithUnderscore]
def oneSubJumpPoly (P : Measure Ω) (X : ℕ → Ω → ℕ) (S : ℕ) : Polynomial ℝ :=
  1 - ∑ j ∈ Finset.Icc 1 S, Polynomial.C (jumpProb P X j) * Polynomial.X ^ j

/-- Definitional formula for `Papers.«arxiv-2510.14020».oneSubJumpPoly`. -/
theorem oneSubJumpPoly_def (P : Measure Ω) (X : ℕ → Ω → ℕ) (S : ℕ) :
    oneSubJumpPoly P X S =
      1 - ∑ j ∈ Finset.Icc 1 S, Polynomial.C (jumpProb P X j) * Polynomial.X ^ j := (rfl)

@[simp]
theorem oneSubJumpPoly_eval (P : Measure Ω) (X : ℕ → Ω → ℕ) (S : ℕ) (s : ℝ) :
    (oneSubJumpPoly P X S).eval s = 1 - ∑ j ∈ Finset.Icc 1 S, jumpProb P X j * s ^ j := by
  rw [oneSubJumpPoly_def, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_finsetSum]
  simp

/-- The polynomial `oneSubJumpPoly P X S` has degree at most `S`. -/
theorem oneSubJumpPoly_natDegree_le (P : Measure Ω) (X : ℕ → Ω → ℕ) (S : ℕ) :
    (oneSubJumpPoly P X S).natDegree ≤ S := by
  rw [oneSubJumpPoly_def]
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
  · simp
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by
      rw [Polynomial.natDegree_X_pow]
      exact (Finset.mem_Icc.1 hj).2)

/-- Under bounded jump support `S`, `oneSubJumpPoly P X S` evaluates to `1 - jumpDGF P X s` for
every `s : ℝ`. -/
theorem oneSubJumpPoly_eval_eq_one_sub_jumpDGF {S : ℕ} (hpos : P {ω | X 0 ω = 0} = 0)
    (hbdd : HasBoundedJumpSupport P X S) (s : ℝ) :
    (oneSubJumpPoly P X S).eval s = 1 - jumpDGF P X s := by
  rw [oneSubJumpPoly_eval, jumpDGF_def]
  congr 1
  symm
  refine tsum_eq_sum fun j hj ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
  rcases hj with hj0 | hjS
  · have hj0' : j = 0 := by omega
    rw [hj0', jumpProb_zero_of_eq_zero hpos, zero_mul]
  · rw [hasBoundedJumpSupport_iff.1 hbdd j hjS, zero_mul]

/-- Under bounded jump support `S`, `oneSubJumpPoly P X S` evaluates to
`1 - TauCeti.Probability.pgf (X 0) P s` on `[-1, 1]`. -/
theorem oneSubJumpPoly_eval_eq_one_sub_pgf [IsFiniteMeasure P] (hX0 : AEMeasurable (X 0) P)
    {S : ℕ} (hpos : P {ω | X 0 ω = 0} = 0) (hbdd : HasBoundedJumpSupport P X S)
    {s : ℝ} (hs : |s| ≤ 1) :
    (oneSubJumpPoly P X S).eval s = 1 - TauCeti.Probability.pgf (X 0) P s := by
  rw [← jumpDGF_eq_pgf hX0 hs]
  exact oneSubJumpPoly_eval_eq_one_sub_jumpDGF hpos hbdd s

/-- Under bounded jump support `S`, `renewalDGF P X s` is the reciprocal of the polynomial
`(oneSubJumpPoly P X S).eval s` for `|s| < 1`. -/
theorem renewalDGF_eq_one_div_oneSubJumpPoly_eval (hindep : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0)
    {S : ℕ} (hbdd : HasBoundedJumpSupport P X S) {s : ℝ} (hs : |s| < 1) :
    renewalDGF P X s = 1 / (oneSubJumpPoly P X S).eval s := by
  rw [oneSubJumpPoly_eval_eq_one_sub_jumpDGF hpos hbdd s]
  exact renewalDGF_eq_one_div_one_sub_jumpDGF hindep hid hpos hs

end GeneratingFunctions

section MarkovCountdownLink

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℕ}

/-- Identification of the renewal probability `renewalProb P X n` with the `n`-step return
probability at `0` of the Markov countdown kernel associated with `(P.map (X 0)).map Nat.pred`.
-/
theorem renewalProb_eq_countdownKernel_pow (hindep : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0) (n : ℕ) :
    renewalProb P X n =
      ((((P.map (X 0)).map Nat.pred).countdownKernel ^ n) 0).real {0} := by
  have := hindep.isProbabilityMeasure
  have hX0 : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  have : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff hX0).2 inferInstance
  have h0 : (P.map (X 0)) {0} = 0 := by
    rw [Measure.map_apply_of_aemeasurable hX0 (measurableSet_singleton 0)]
    exact hpos
  rw [renewalProb_eq_natRenewalMeasure_real hindep hid hpos n, Measure.real_def,
    Measure.renewalMeasure_apply_singleton_eq_countdownKernel_pow (P.map (X 0)) h0 n,
    Measure.real_def]

/-- Convergence of the `n`-step return probability of the countdown chain to
`((jumpMeanENN P X)⁻¹).toReal` under aperiodicity. -/
theorem tendsto_countdownKernel_of_isAperiodicJump (hindep : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (hpos : P {ω | X 0 ω = 0} = 0)
    (haper : IsAperiodicJump P X) :
    Tendsto
      (fun n : ℕ ↦ ((((P.map (X 0)).map Nat.pred).countdownKernel ^ n) 0).real {0})
      atTop (𝓝 ((jumpMeanENN P X)⁻¹).toReal) := by
  refine (erdos_feller_pollard_repaired hindep hid hpos haper).congr fun n ↦ ?_
  exact renewalProb_eq_countdownKernel_pow hindep hid hpos n

end MarkovCountdownLink

end Papers.arxiv_2510_14020

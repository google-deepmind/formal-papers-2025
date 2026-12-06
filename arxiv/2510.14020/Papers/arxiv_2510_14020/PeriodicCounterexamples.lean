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

public import Papers.arxiv_2510_14020.ProductSpace

import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Bounded-Support Periodic Counterexamples for Discrete Renewal Convergence

This module formalizes concrete bounded-support periodic counterexamples on canonical product
probability spaces (`Papers.«arxiv-2510.14020».pmfProductMeasure`) showing that the unguarded
bounded-support convergence claims in `arXiv:2510.14020` fail without an
aperiodicity hypothesis and documenting proof-level gaps in the informal convergence argument:

1. **Deterministic period-two bounded-support counterexample** (`periodicDetPMF`,
   `periodicDetMeasure`, `periodicDetJump`): `f₂ = 1` (`S = 2`, `𝔼[X₀] = 2`), giving
   `uₙ = 1` for even `n` and `0` for odd `n`. Satisfies all stated bounded-support hypotheses yet
   fails to converge to `1 / 𝔼[X₀]` or to any limit, and moreover satisfies `u₂ = max(u₀, u₁)`
   despite `u` being non-constant.
2. **Nondeterministic periodic bounded-support counterexample** (`periodicTwoFourPMF`,
   `periodicTwoFourMeasure`, `periodicTwoFourJump`): `f₂ = f₄ = 1/2` (`S = 4`, `𝔼[X₀] = 3`).
   Vanishes at odd indices (`u_{2k+1} = 0`) and converges along even indices to `2 / 3` via
   `TauCeti`'s lattice Blackwell theorem at greatest span `2`, while illustrating that zero
   entries such as `f₁ = 0` invalidate the paper's uniform condition `k * fⱼ > 1` for `1 ≤ j ≤ S`.
3. **Universally quantified refutation** (`not_theorem2_without_aperiodicity`): modifies
   `periodicTwoFourJump` on the null set `{w | w k = 0}` to obtain everywhere strictly positive
   i.i.d. bounded-support jumps whose renewal probabilities fail to converge.

## Main declarations

* `Papers.«arxiv-2510.14020».periodicDetPMF`, `Papers.«arxiv-2510.14020».periodicDetMeasure`,
  `Papers.«arxiv-2510.14020».periodicDetJump`,
  `Papers.«arxiv-2510.14020».renewalProb_periodicDet`,
  `Papers.«arxiv-2510.14020».periodicDet_hits_windowMax`,
  `Papers.«arxiv-2510.14020».erratum_theorem2_periodic_deterministic`: deterministic period-`2`
  bounded-support counterexample and convergence disproof.
* `Papers.«arxiv-2510.14020».periodicTwoFourPMF`,
  `Papers.«arxiv-2510.14020».periodicTwoFourMeasure`,
  `Papers.«arxiv-2510.14020».periodicTwoFourJump`,
  `Papers.«arxiv-2510.14020».renewalProb_periodicTwoFour_odd`,
  `Papers.«arxiv-2510.14020».tendsto_renewalProb_periodicTwoFour_even`,
  `Papers.«arxiv-2510.14020».periodicTwoFour_jumpProb_one_eq_zero`,
  `Papers.«arxiv-2510.14020».erratum_theorem2_periodic_nondeterministic`,
  `Papers.«arxiv-2510.14020».not_theorem2_without_aperiodicity`: nondeterministic period-`2`
  bounded-support counterexample and universal convergence refutation.

## Source correspondence

* `1.Probabilistic_Sequence.tex` (lines 11--17) and
  `2.Convergence.tex` (Theorem 2, lines 2--7):
  `erratum_theorem2_periodic_deterministic`, `erratum_theorem2_periodic_nondeterministic`,
  `not_theorem2_without_aperiodicity`.
* `2.Convergence.tex` (lines 11--39):
  `periodicDet_hits_windowMax`, `periodicTwoFour_jumpProb_one_eq_zero`.

## Formalization notes

* Missing aperiodicity hypothesis in the bounded-support limit theorem (`2.Convergence.tex`,
  Theorem 2, lines 2--7; `1.Probabilistic_Sequence.tex`, lines 14--17): refuted by
  `periodicDet` (`f₂ = 1`) and `periodicTwoFour` (`f₂ = f₄ = 1/2`), and universally refuted by
  `not_theorem2_without_aperiodicity`.
* Proof-level notes in `2.Convergence.tex` (lines 11--33): strict inequality `uₙ < Mₙ` fails on
  non-constant periodic sequences (`u₂ = max(u₀, u₁)` for `periodicDet`), and `k * fⱼ > 1`
  cannot hold for all `1 ≤ j ≤ S` when some `fⱼ = 0` (such as `f₁ = 0` in `periodicTwoFour`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_14020

private lemma ae_jumpSum_eq_mul_of_pure {c : ℕ} :
    ∀ᵐ w ∂pmfProductMeasure (PMF.pure c), ∀ k : ℕ,
      jumpSum (fun n w ↦ w n) k w = c * k := by
  have hmem : ∀ᵐ w ∂pmfProductMeasure (PMF.pure c), ∀ k : ℕ, w k ∈ ({c} : Set ℕ) :=
    ae_forall_jump_mem_of_pmf fun j hj ↦ PMF.pure_apply_of_ne c j (by simpa using hj)
  filter_upwards [hmem] with w hw k
  induction k with
  | zero => simp
  | succ k ih =>
    have hwk : w k = c := hw k
    rw [jumpSum_succ, ih, hwk, Nat.mul_succ]

private lemma renewalProb_pure_eq {c : ℕ} (hc : 0 < c) (n : ℕ) :
    renewalProb (pmfProductMeasure (PMF.pure c)) (fun n w ↦ w n) n =
      if c ∣ n then 1 else 0 := by
  have hid (m : ℕ) : IdentDistrib (fun w : ℕ → ℕ ↦ w m) (fun w : ℕ → ℕ ↦ w 0)
      (pmfProductMeasure (PMF.pure c)) (pmfProductMeasure (PMF.pure c)) :=
    identDistrib_eval_pmfProductMeasure (PMF.pure c) m 0
  have hpos : pmfProductMeasure (PMF.pure c) {w : ℕ → ℕ | w 0 = 0} = 0 :=
    pmfProductMeasure_eval_zero_eq_zero (PMF.pure_apply_of_ne c 0 hc.ne'.symm)
  rw [renewalProb_eq_sum_arrival_real hid hpos n]
  have hterm (k : ℕ) :
      (pmfProductMeasure (PMF.pure c)).real {w : ℕ → ℕ | jumpSum (fun n w ↦ w n) k w = n} =
        if c * k = n then 1 else 0 := by
    have hae := ae_jumpSum_eq_mul_of_pure (c := c)
    split_ifs with hck
    · have hmeas : pmfProductMeasure (PMF.pure c)
          {w : ℕ → ℕ | jumpSum (fun n w ↦ w n) k w = n} = 1 := by
        rw [← measure_univ (μ := pmfProductMeasure (PMF.pure c))]
        refine measure_congr ?_
        filter_upwards [hae] with w hw
        exact ⟨fun _ ↦ trivial, fun _ ↦ (hw k).trans hck⟩
      rw [Measure.real_def, hmeas, ENNReal.toReal_one]
    · have hsub : {w : ℕ → ℕ | jumpSum (fun n w ↦ w n) k w = n} ⊆
          {w : ℕ → ℕ | ¬ ∀ m : ℕ, jumpSum (fun n w ↦ w n) m w = c * m} := by
        intro w hw h
        change jumpSum (fun n w ↦ w n) k w = n at hw
        exact hck ((h k).symm.trans hw)
      have hmeas : pmfProductMeasure (PMF.pure c)
          {w : ℕ → ℕ | jumpSum (fun n w ↦ w n) k w = n} = 0 :=
        measure_mono_null hsub (ae_iff.1 hae)
      rw [Measure.real_def, hmeas, ENNReal.toReal_zero]
  simp_rw [hterm]
  split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd
    have hm : m ∈ Finset.range (c * m + 1) := by
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left m hc)
    rw [Finset.sum_eq_single_of_mem m hm]
    · simp
    · intro k _ hkm
      rw [ite_eq_right_iff]
      intro hck
      exact absurd (mul_left_cancel₀ hc.ne' hck) hkm
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right_iff]
    intro hck
    exact absurd ⟨k, hck.symm⟩ hdvd

section PeriodicDeterministic

/-- Point mass distribution concentrated at jump size `2`. -/
@[nolint defsWithUnderscore]
def periodicDetPMF : PMF ℕ := PMF.pure 2

/-- Pointwise evaluation of `Papers.«arxiv-2510.14020».periodicDetPMF`. -/
theorem periodicDetPMF_apply (j : ℕ) :
    periodicDetPMF j = if j = 2 then 1 else 0 := by
  rw [periodicDetPMF]
  by_cases hj : j = 2 <;> simp [hj]

/-- Canonical product probability measure for deterministic jumps of size `2`. -/
@[nolint defsWithUnderscore]
def periodicDetMeasure : Measure (ℕ → ℕ) := pmfProductMeasure periodicDetPMF

/-- Definitional formula for `Papers.«arxiv-2510.14020».periodicDetMeasure`. -/
theorem periodicDetMeasure_def :
    periodicDetMeasure = pmfProductMeasure periodicDetPMF := (rfl)

/-- `periodicDetMeasure` is a probability measure. -/
instance isProbabilityMeasure_periodicDetMeasure :
    IsProbabilityMeasure periodicDetMeasure := by
  rw [periodicDetMeasure_def]; infer_instance

/-- The `n`-th jump of the deterministic period-`2` renewal process. -/
@[nolint defsWithUnderscore]
def periodicDetJump (n : ℕ) (w : ℕ → ℕ) : ℕ := w n

/-- Definitional formula for `Papers.«arxiv-2510.14020».periodicDetJump`. -/
theorem periodicDetJump_def (n : ℕ) (w : ℕ → ℕ) : periodicDetJump n w = w n := (rfl)

/-- Pointwise evaluation of `Papers.«arxiv-2510.14020».periodicDetJump`. -/
@[simp]
theorem periodicDetJump_apply (n : ℕ) (w : ℕ → ℕ) : periodicDetJump n w = w n := (rfl)

/-- Measurability of the `n`-th deterministic period-`2` jump coordinate. -/
@[fun_prop]
theorem measurable_periodicDetJump (n : ℕ) : Measurable (periodicDetJump n) := by
  simpa only [funext (periodicDetJump_def n)] using measurable_pi_apply n

/-- The deterministic period-`2` jumps are mutually independent under `periodicDetMeasure`. -/
theorem iIndepFun_periodicDetJump : iIndepFun periodicDetJump periodicDetMeasure := by
  simpa only [periodicDetMeasure_def, funext (fun n ↦ funext (periodicDetJump_def n))] using
    iIndepFun_eval_pmfProductMeasure periodicDetPMF

/-- Any two deterministic period-`2` jumps are identically distributed under
`periodicDetMeasure`. -/
theorem identDistrib_periodicDetJump (n m : ℕ) :
    IdentDistrib (periodicDetJump n) (periodicDetJump m)
      periodicDetMeasure periodicDetMeasure := by
  simpa only [periodicDetMeasure_def, funext (periodicDetJump_def n),
    funext (periodicDetJump_def m)] using identDistrib_eval_pmfProductMeasure periodicDetPMF n m

/-- The deterministic period-`2` jump vanishes with probability `0`. -/
theorem periodicDet_zero_prob :
    periodicDetMeasure {w : ℕ → ℕ | periodicDetJump 0 w = 0} = 0 := by
  rw [periodicDetMeasure_def]
  simpa [periodicDetJump_def] using
    pmfProductMeasure_eval_zero_eq_zero (p := periodicDetPMF) (by simp [periodicDetPMF_apply])

/-- Single-jump probability of the deterministic period-`2` process: `1` at `2` and `0` elsewhere.
-/
theorem jumpProb_periodicDet (j : ℕ) :
    jumpProb periodicDetMeasure periodicDetJump j = if j = 2 then 1 else 0 := by
  have heq : jumpProb periodicDetMeasure periodicDetJump j =
      jumpProb (pmfProductMeasure periodicDetPMF) (fun n w ↦ w n) j := by
    simp [jumpProb_def, periodicDetMeasure_def]
  rw [heq, jumpProb_pmfProductMeasure, periodicDetPMF_apply]
  by_cases hj : j = 2 <;> simp [hj]

/-- The deterministic period-`2` jump distribution has bounded support at most `2`. -/
theorem hasBoundedJumpSupport_periodicDet :
    HasBoundedJumpSupport periodicDetMeasure periodicDetJump 2 := by
  rw [hasBoundedJumpSupport_iff]
  intro j hj
  rw [jumpProb_periodicDet, ite_eq_right_iff]
  intro h2
  omega

/-- The deterministic period-`2` jump distribution is not aperiodic. -/
theorem not_isAperiodicJump_periodicDet :
    ¬ IsAperiodicJump periodicDetMeasure periodicDetJump := by
  refine not_isAperiodicJump_of_even fun j hj ↦ ?_
  rw [jumpProb_periodicDet] at hj
  split_ifs at hj with h2
  · rw [h2]; exact ⟨1, rfl⟩
  · linarith

/-- Expected value of a single deterministic period-`2` jump: `2`. -/
theorem integral_periodicDet :
    ∫ w : ℕ → ℕ, (periodicDetJump 0 w : ℝ) ∂periodicDetMeasure = 2 := by
  have hmeas : AEMeasurable (periodicDetJump 0) periodicDetMeasure :=
    (measurable_periodicDetJump 0).aemeasurable
  rw [integral_eq_sum_mul_jumpProb_of_hasBoundedJumpSupport hmeas
    hasBoundedJumpSupport_periodicDet]
  norm_num [Finset.sum_Icc_succ_top, jumpProb_periodicDet]

/-- Renewal probability of the deterministic period-`2` process: `1` at even squares and `0` at
odd squares. -/
theorem renewalProb_periodicDet (n : ℕ) :
    renewalProb periodicDetMeasure periodicDetJump n = if Even n then 1 else 0 := by
  have heq : renewalProb periodicDetMeasure periodicDetJump n =
      renewalProb (pmfProductMeasure (PMF.pure 2)) (fun m w ↦ w m) n := by
    simp [renewalProb_def, hitsSquare_def, jumpSum_def, periodicDetMeasure_def, periodicDetPMF]
  rw [heq, renewalProb_pure_eq (c := 2) (by decide) n]
  simp only [← even_iff_two_dvd]

/-- Non-constant deterministic period-`2` witness showing that `u₂` equals the window maximum
`max(u₀, u₁)`, refuting the strict-inequality claim `uₙ < Mₙ` for non-constant sequences. -/
theorem periodicDet_hits_windowMax :
    renewalProb periodicDetMeasure periodicDetJump 0 ≠
      renewalProb periodicDetMeasure periodicDetJump 1 ∧
      renewalProb periodicDetMeasure periodicDetJump 2 =
        max (renewalProb periodicDetMeasure periodicDetJump 0)
          (renewalProb periodicDetMeasure periodicDetJump 1) := by
  simp [renewalProb_periodicDet]

/-- Disproof of the unguarded bounded-support renewal limit claim without an aperiodicity
hypothesis, via deterministic jumps of size `2`: all independence, identical-distribution,
positivity, and bounded-support (`S = 2`) hypotheses hold, yet `renewalProb` oscillates between
`1` and `0` and has no limit (in particular, does not converge to `1 / 𝔼[X₀]`). -/
theorem erratum_theorem2_periodic_deterministic :
    iIndepFun periodicDetJump periodicDetMeasure ∧
      (∀ n, IdentDistrib (periodicDetJump n) (periodicDetJump 0)
        periodicDetMeasure periodicDetMeasure) ∧
      periodicDetMeasure {w : ℕ → ℕ | periodicDetJump 0 w = 0} = 0 ∧
      HasBoundedJumpSupport periodicDetMeasure periodicDetJump 2 ∧
      ¬ Tendsto (renewalProb periodicDetMeasure periodicDetJump) atTop
          (𝓝 (1 / ∫ w : ℕ → ℕ, (periodicDetJump 0 w : ℝ) ∂periodicDetMeasure)) ∧
      ¬ ∃ L : ℝ, Tendsto (renewalProb periodicDetMeasure periodicDetJump) atTop (𝓝 L) := by
  have hno : ¬ ∃ L : ℝ, Tendsto (renewalProb periodicDetMeasure periodicDetJump) atTop (𝓝 L) := by
    refine not_exists_tendsto_of_even_odd (L₁ := 1) (L₂ := 0) one_ne_zero ?_ ?_
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
      simp [renewalProb_periodicDet]
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
      simp [renewalProb_periodicDet]
  refine ⟨iIndepFun_periodicDetJump, fun n ↦ identDistrib_periodicDetJump n 0,
    periodicDet_zero_prob, hasBoundedJumpSupport_periodicDet, ?_, hno⟩
  exact fun h ↦ hno ⟨_, h⟩

end PeriodicDeterministic

section PeriodicTwoFour

/-- Uniform probability mass function on `{2, 4}`. -/
@[nolint defsWithUnderscore]
def periodicTwoFourPMF : PMF ℕ :=
  PMF.ofFinset (fun j ↦ if j = 2 ∨ j = 4 then (2 : ℝ≥0∞)⁻¹ else 0) ({2, 4} : Finset ℕ)
    (by
      have h24 : (2 : ℕ) ∉ ({4} : Finset ℕ) := by decide
      rw [Finset.sum_insert h24, Finset.sum_singleton]
      simp only [true_or, or_true, ↓reduceIte]
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
    (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hj.1, hj.2])

/-- Pointwise evaluation of `Papers.«arxiv-2510.14020».periodicTwoFourPMF`. -/
theorem periodicTwoFourPMF_apply (j : ℕ) :
    periodicTwoFourPMF j = if j = 2 ∨ j = 4 then (2 : ℝ≥0∞)⁻¹ else 0 := (rfl)

/-- Canonical product probability measure for i.i.d. jumps equally distributed on `{2, 4}`. -/
@[nolint defsWithUnderscore]
def periodicTwoFourMeasure : Measure (ℕ → ℕ) := pmfProductMeasure periodicTwoFourPMF

/-- Definitional formula for `Papers.«arxiv-2510.14020».periodicTwoFourMeasure`. -/
theorem periodicTwoFourMeasure_def :
    periodicTwoFourMeasure = pmfProductMeasure periodicTwoFourPMF := (rfl)

/-- `periodicTwoFourMeasure` is a probability measure. -/
instance isProbabilityMeasure_periodicTwoFourMeasure :
    IsProbabilityMeasure periodicTwoFourMeasure := by
  rw [periodicTwoFourMeasure_def]; infer_instance

/-- The `n`-th jump of the `{2, 4}`-valued periodic renewal process. -/
@[nolint defsWithUnderscore]
def periodicTwoFourJump (n : ℕ) (w : ℕ → ℕ) : ℕ := w n

/-- Definitional formula for `Papers.«arxiv-2510.14020».periodicTwoFourJump`. -/
theorem periodicTwoFourJump_def (n : ℕ) (w : ℕ → ℕ) : periodicTwoFourJump n w = w n := (rfl)

/-- Pointwise evaluation of `Papers.«arxiv-2510.14020».periodicTwoFourJump`. -/
@[simp]
theorem periodicTwoFourJump_apply (n : ℕ) (w : ℕ → ℕ) : periodicTwoFourJump n w = w n := (rfl)

/-- Measurability of the `n`-th `{2, 4}`-valued jump coordinate. -/
@[fun_prop]
theorem measurable_periodicTwoFourJump (n : ℕ) : Measurable (periodicTwoFourJump n) := by
  simpa only [funext (periodicTwoFourJump_def n)] using measurable_pi_apply n

/-- The `{2, 4}`-valued jump lengths are mutually independent under `periodicTwoFourMeasure`. -/
theorem iIndepFun_periodicTwoFourJump :
    iIndepFun periodicTwoFourJump periodicTwoFourMeasure := by
  simpa only [periodicTwoFourMeasure_def, funext (fun n ↦ funext (periodicTwoFourJump_def n))]
    using iIndepFun_eval_pmfProductMeasure periodicTwoFourPMF

/-- Any two `{2, 4}`-valued jump lengths are identically distributed under
`periodicTwoFourMeasure`. -/
theorem identDistrib_periodicTwoFourJump (n m : ℕ) :
    IdentDistrib (periodicTwoFourJump n) (periodicTwoFourJump m)
      periodicTwoFourMeasure periodicTwoFourMeasure := by
  simpa only [periodicTwoFourMeasure_def, funext (periodicTwoFourJump_def n),
    funext (periodicTwoFourJump_def m)] using
    identDistrib_eval_pmfProductMeasure periodicTwoFourPMF n m

/-- The `{2, 4}`-valued jump vanishes with probability `0`. -/
theorem periodicTwoFour_zero_prob :
    periodicTwoFourMeasure {w : ℕ → ℕ | periodicTwoFourJump 0 w = 0} = 0 := by
  rw [periodicTwoFourMeasure_def]
  simpa [periodicTwoFourJump_def] using
    pmfProductMeasure_eval_zero_eq_zero (p := periodicTwoFourPMF)
      (by simp [periodicTwoFourPMF_apply])

/-- Single-jump probability of the `{2, 4}`-valued process: `1 / 2` on `{2, 4}` and `0`
elsewhere. -/
theorem jumpProb_periodicTwoFour (j : ℕ) :
    jumpProb periodicTwoFourMeasure periodicTwoFourJump j =
      if j = 2 ∨ j = 4 then (1 / 2 : ℝ) else 0 := by
  have heq : jumpProb periodicTwoFourMeasure periodicTwoFourJump j =
      jumpProb (pmfProductMeasure periodicTwoFourPMF) (fun n w ↦ w n) j := by
    simp [jumpProb_def, periodicTwoFourMeasure_def]
  rw [heq, jumpProb_pmfProductMeasure, periodicTwoFourPMF_apply]
  split_ifs <;> norm_num

/-- The `{2, 4}`-valued jump distribution has bounded support at most `4`. -/
theorem hasBoundedJumpSupport_periodicTwoFour :
    HasBoundedJumpSupport periodicTwoFourMeasure periodicTwoFourJump 4 := by
  rw [hasBoundedJumpSupport_iff]
  intro j hj
  rw [jumpProb_periodicTwoFour, ite_eq_right_iff]
  intro h24
  omega

/-- Expected value of a single `{2, 4}`-valued jump: `3`. -/
theorem integral_periodicTwoFour :
    ∫ w : ℕ → ℕ, (periodicTwoFourJump 0 w : ℝ) ∂periodicTwoFourMeasure = 3 := by
  have hmeas : AEMeasurable (periodicTwoFourJump 0) periodicTwoFourMeasure :=
    (measurable_periodicTwoFourJump 0).aemeasurable
  rw [integral_eq_sum_mul_jumpProb_of_hasBoundedJumpSupport hmeas
    hasBoundedJumpSupport_periodicTwoFour]
  norm_num [Finset.sum_Icc_succ_top, jumpProb_periodicTwoFour]

/-- The `{2, 4}`-valued jump distribution is not aperiodic. -/
theorem not_isAperiodicJump_periodicTwoFour :
    ¬ IsAperiodicJump periodicTwoFourMeasure periodicTwoFourJump := by
  refine not_isAperiodicJump_of_even fun j hj ↦ ?_
  rw [jumpProb_periodicTwoFour] at hj
  split_ifs at hj with h24
  · rcases h24 with rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · linarith

private lemma ae_mem_two_four_periodicTwoFour :
    ∀ᵐ w ∂periodicTwoFourMeasure, ∀ k : ℕ, w k ∈ ({2, 4} : Set ℕ) := by
  rw [periodicTwoFourMeasure_def]
  exact ae_forall_jump_mem_of_pmf fun j hj ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hj
    simp [periodicTwoFourPMF_apply, hj.1, hj.2]

private lemma ae_even_periodicTwoFour :
    ∀ᵐ w ∂periodicTwoFourMeasure, ∀ k : ℕ, Even (periodicTwoFourJump k w) := by
  filter_upwards [ae_mem_two_four_periodicTwoFour] with w hw k
  rcases hw k with h2 | h4
  · rw [periodicTwoFourJump_apply, h2]; exact ⟨1, rfl⟩
  · rw [periodicTwoFourJump_apply, h4]; exact ⟨2, rfl⟩

/-- Renewal probability of the `{2, 4}`-valued process vanishes at every odd square. -/
theorem renewalProb_periodicTwoFour_odd (k : ℕ) :
    renewalProb periodicTwoFourMeasure periodicTwoFourJump (2 * k + 1) = 0 :=
  renewalProb_odd_eq_zero_of_ae_even ae_even_periodicTwoFour k

/-- Extended mean of the `{2, 4}`-valued jump distribution: `3`. -/
theorem jumpMeanENN_periodicTwoFour :
    jumpMeanENN periodicTwoFourMeasure periodicTwoFourJump = 3 := by
  have heq : jumpMeanENN periodicTwoFourMeasure periodicTwoFourJump =
      jumpMeanENN (pmfProductMeasure periodicTwoFourPMF) (fun n w ↦ w n) := by
    simp [jumpMeanENN_def, periodicTwoFourMeasure_def]
  rw [heq, jumpMeanENN_pmfProductMeasure]
  rw [tsum_eq_sum (s := ({2, 4} : Finset ℕ)) fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [periodicTwoFourPMF_apply, hj.1, hj.2]]
  have h24 : (2 : ℕ) ∉ ({4} : Finset ℕ) := by decide
  rw [Finset.sum_insert h24, Finset.sum_singleton]
  simp only [periodicTwoFourPMF_apply, true_or, or_true, ↓reduceIte, Nat.cast_ofNat]
  calc
    (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹
        = (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) := by ring
    _ = 1 + 2 * 1 := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    _ = 3 := by norm_num

/-- Along even squares, the renewal probability of the `{2, 4}`-valued process converges to
`2 / 3`. -/
theorem tendsto_renewalProb_periodicTwoFour_even :
    Tendsto (fun k ↦ renewalProb periodicTwoFourMeasure periodicTwoFourJump (2 * k)) atTop
      (𝓝 (2 / 3)) := by
  have hj2 : 0 < jumpProb periodicTwoFourMeasure periodicTwoFourJump 2 := by
    rw [jumpProb_periodicTwoFour]; norm_num
  rw [jumpProb_def, Measure.real_def, ENNReal.toReal_pos_iff] at hj2
  have hlim := tendsto_renewalProb_even_of_span_two iIndepFun_periodicTwoFourJump
    (fun n ↦ identDistrib_periodicTwoFourJump n 0) periodicTwoFour_zero_prob
    (ae_even_periodicTwoFour.mono fun w hw ↦ hw 0) hj2.1
  rw [jumpMeanENN_periodicTwoFour] at hlim
  convert hlim using 2
  norm_num

/-- For the `{2, 4}`-valued jump distribution, `f₁ = 0`, so no constant `k` satisfies
`k * f₁ > 1`. -/
theorem periodicTwoFour_jumpProb_one_eq_zero :
    jumpProb periodicTwoFourMeasure periodicTwoFourJump 1 = 0 ∧
      ∀ k : ℝ, ¬ k * jumpProb periodicTwoFourMeasure periodicTwoFourJump 1 > 1 := by
  have h1 : jumpProb periodicTwoFourMeasure periodicTwoFourJump 1 = 0 := by
    rw [jumpProb_periodicTwoFour]
    norm_num
  refine ⟨h1, fun k hk ↦ ?_⟩
  rw [h1, mul_zero] at hk
  norm_num at hk

/-- Disproof of the unguarded bounded-support renewal limit claim without an aperiodicity
hypothesis, via non-degenerate period-`2` jumps equally distributed on `{2, 4}`: all
independence, identical-distribution, positivity, bounded-support (`S = 4`), and non-degeneracy
hypotheses hold, yet `renewalProb` vanishes on odd indices and tends to `2 / 3` on even indices,
so it has no limit and does not converge to `1 / 𝔼[X₀]`. -/
theorem erratum_theorem2_periodic_nondeterministic :
    iIndepFun periodicTwoFourJump periodicTwoFourMeasure ∧
      (∀ n, IdentDistrib (periodicTwoFourJump n) (periodicTwoFourJump 0)
        periodicTwoFourMeasure periodicTwoFourMeasure) ∧
      periodicTwoFourMeasure {w : ℕ → ℕ | periodicTwoFourJump 0 w = 0} = 0 ∧
      HasBoundedJumpSupport periodicTwoFourMeasure periodicTwoFourJump 4 ∧
      0 < jumpProb periodicTwoFourMeasure periodicTwoFourJump 2 ∧
      jumpProb periodicTwoFourMeasure periodicTwoFourJump 2 < 1 ∧
      0 < jumpProb periodicTwoFourMeasure periodicTwoFourJump 4 ∧
      jumpProb periodicTwoFourMeasure periodicTwoFourJump 4 < 1 ∧
      ¬ Tendsto (renewalProb periodicTwoFourMeasure periodicTwoFourJump) atTop
          (𝓝 (1 / ∫ w : ℕ → ℕ, (periodicTwoFourJump 0 w : ℝ) ∂periodicTwoFourMeasure)) ∧
      ¬ ∃ L : ℝ, Tendsto (renewalProb periodicTwoFourMeasure periodicTwoFourJump) atTop (𝓝 L) := by
  have h2 : jumpProb periodicTwoFourMeasure periodicTwoFourJump 2 = 1 / 2 := by
    rw [jumpProb_periodicTwoFour]; norm_num
  have h4 : jumpProb periodicTwoFourMeasure periodicTwoFourJump 4 = 1 / 2 := by
    rw [jumpProb_periodicTwoFour]; norm_num
  have hno : ¬ ∃ L : ℝ, Tendsto (renewalProb periodicTwoFourMeasure periodicTwoFourJump)
      atTop (𝓝 L) := by
    refine not_exists_tendsto_of_even_odd (L₁ := 2 / 3) (L₂ := 0) (by norm_num)
      tendsto_renewalProb_periodicTwoFour_even ?_
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
    exact (renewalProb_periodicTwoFour_odd k).symm
  refine ⟨iIndepFun_periodicTwoFourJump, fun n ↦ identDistrib_periodicTwoFourJump n 0,
    periodicTwoFour_zero_prob, hasBoundedJumpSupport_periodicTwoFour,
    by linarith, by linarith, by linarith, by linarith, ?_, hno⟩
  exact fun h ↦ hno ⟨_, h⟩

/-- Universally quantified refutation of the unguarded bounded-support renewal limit theorem:
there exist a probability space `(Ω, P)`, i.i.d. everywhere strictly positive integer-valued
jumps `X : ℕ → Ω → ℕ`, and a support bound `S : ℕ` such that `renewalProb P X` does not converge
to `1 / 𝔼[X₀]` (nor to any real limit). -/
theorem not_theorem2_without_aperiodicity :
    ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℕ) (S : ℕ),
      iIndepFun X P →
      (∀ k, IdentDistrib (X k) (X 0) P P) →
      (∀ k ω, 0 < X k ω) →
      HasBoundedJumpSupport P X S →
      ∃ L : ℝ, Tendsto (renewalProb P X) atTop (𝓝 L) ∧
        L = 1 / ∫ ω, (X 0 ω : ℝ) ∂P) := by
  intro hclaim
  let X : ℕ → (ℕ → ℕ) → ℕ := fun k w ↦ if w k = 0 then 2 else w k
  have hae_all : ∀ᵐ w ∂periodicTwoFourMeasure, ∀ k, X k w = periodicTwoFourJump k w := by
    filter_upwards [ae_mem_two_four_periodicTwoFour] with w hw k
    dsimp only [X]
    rcases hw k with h2 | h4
    · rw [periodicTwoFourJump_apply, h2]; norm_num
    · rw [periodicTwoFourJump_apply, h4]; norm_num
  have hX_ae (k : ℕ) : X k =ᵐ[periodicTwoFourMeasure] periodicTwoFourJump k :=
    hae_all.mono fun w hw ↦ hw k
  have hX_meas (k : ℕ) : AEMeasurable (X k) periodicTwoFourMeasure :=
    (measurable_periodicTwoFourJump k).aemeasurable.congr (hX_ae k).symm
  have hindep : iIndepFun X periodicTwoFourMeasure :=
    iIndepFun_periodicTwoFourJump.congr fun k ↦ (hX_ae k).symm
  have hid (k : ℕ) : IdentDistrib (X k) (X 0)
      periodicTwoFourMeasure periodicTwoFourMeasure :=
    (IdentDistrib.of_ae_eq (hX_meas k) (hX_ae k)).trans
      ((identDistrib_periodicTwoFourJump k 0).trans
        (IdentDistrib.of_ae_eq (hX_meas 0) (hX_ae 0)).symm)
  have hpos : ∀ k w, 0 < X k w := fun k w ↦ by dsimp [X]; split_ifs <;> omega
  have hbdd : HasBoundedJumpSupport periodicTwoFourMeasure X 4 := by
    rw [hasBoundedJumpSupport_iff]
    intro j hj
    suffices jumpProb periodicTwoFourMeasure X j =
        jumpProb periodicTwoFourMeasure periodicTwoFourJump j by
      rw [this]; exact hasBoundedJumpSupport_iff.1 hasBoundedJumpSupport_periodicTwoFour j hj
    rw [jumpProb_def, jumpProb_def, Measure.real_def, Measure.real_def]
    congr 1
    refine measure_congr (hX_ae 0 |>.mono fun w hw ↦ ?_)
    exact ⟨fun h ↦ hw.symm.trans h, fun h ↦ hw.trans h⟩
  obtain ⟨L, hL, _⟩ := hclaim (ℕ → ℕ) periodicTwoFourMeasure X 4 hindep hid hpos hbdd
  have hren : renewalProb periodicTwoFourMeasure X =
      renewalProb periodicTwoFourMeasure periodicTwoFourJump := by
    ext n
    rw [renewalProb_def, renewalProb_def, Measure.real_def, Measure.real_def]
    congr 1
    refine measure_congr (hae_all.mono fun w hw ↦ ?_)
    have hsum_eq (m : ℕ) : jumpSum X m w = jumpSum periodicTwoFourJump m w := by
      simp only [jumpSum_def]
      exact Finset.sum_congr rfl fun i _ ↦ hw i
    simp only [mem_hitsSquare]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, (hsum_eq m).symm.trans hm⟩,
      fun ⟨m, hm⟩ ↦ ⟨m, (hsum_eq m).trans hm⟩⟩
  rw [hren] at hL
  exact erratum_theorem2_periodic_nondeterministic.2.2.2.2.2.2.2.2.2 ⟨L, hL⟩

end PeriodicTwoFour

end Papers.arxiv_2510_14020

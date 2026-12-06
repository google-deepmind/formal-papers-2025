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

public import Papers.arxiv_2510_14020.Setup

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Lattice.Blackwell

/-!
# Canonical Product Realization and Fair Cubical Die Example

Canonical i.i.d. product probability space `pmfProductMeasure` for `ℕ`-valued jump distributions
and the fair cubical die example (`fⱼ = 1 / 6` for `1 ≤ j ≤ 6`) from
`1.Probabilistic_Sequence.tex` (lines 7--9).

## Main declarations

* `Papers.«arxiv-2510.14020».pmfProductMeasure`: canonical infinite product probability measure on
  `ℕ → ℕ` realizing i.i.d. jumps with law `p : PMF ℕ`.
* `Papers.«arxiv-2510.14020».fairDiePMF`, `Papers.«arxiv-2510.14020».fairDieMeasure`,
  `Papers.«arxiv-2510.14020».fairDieJump`, `Papers.«arxiv-2510.14020».jumpProb_fairDie`,
  `Papers.«arxiv-2510.14020».hasBoundedJumpSupport_fairDie`,
  `Papers.«arxiv-2510.14020».isAperiodicJump_fairDie`,
  `Papers.«arxiv-2510.14020».integral_fairDie`: fair cubical die renewal process (`S = 6`,
  `𝔼[X₀] = 7 / 2`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2510_14020

section ProductRealization

/-- Canonical infinite product probability space realizing i.i.d. `ℕ`-valued jumps with
distribution `p : PMF ℕ`. -/
@[nolint defsWithUnderscore]
def pmfProductMeasure (p : PMF ℕ) : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun _ : ℕ ↦ p.toMeasure

/-- Definitional formula for `Papers.«arxiv-2510.14020».pmfProductMeasure`. -/
theorem pmfProductMeasure_def (p : PMF ℕ) :
    pmfProductMeasure p = Measure.infinitePi fun _ : ℕ ↦ p.toMeasure := (rfl)

/-- `pmfProductMeasure p` is a probability measure. -/
instance isProbabilityMeasure_pmfProductMeasure (p : PMF ℕ) :
    IsProbabilityMeasure (pmfProductMeasure p) := by rw [pmfProductMeasure_def]; infer_instance

/-- The coordinate projections under `pmfProductMeasure p` are mutually independent. -/
theorem iIndepFun_eval_pmfProductMeasure (p : PMF ℕ) :
    iIndepFun (fun n (w : ℕ → ℕ) ↦ w n) (pmfProductMeasure p) := by
  rw [pmfProductMeasure_def]; exact TauCeti.Probability.iIndepFun_eval_infinitePi _

/-- Any two coordinate projections under `pmfProductMeasure p` are identically distributed. -/
theorem identDistrib_eval_pmfProductMeasure (p : PMF ℕ) (n m : ℕ) :
    IdentDistrib (fun w : ℕ → ℕ ↦ w n) (fun w : ℕ → ℕ ↦ w m)
      (pmfProductMeasure p) (pmfProductMeasure p) := by
  rw [pmfProductMeasure_def]; exact Measure.identDistrib_eval_infinitePi p.toMeasure n m

/-- Single-jump probability of the coordinate process under `pmfProductMeasure p`. -/
theorem jumpProb_pmfProductMeasure (p : PMF ℕ) (j : ℕ) :
    jumpProb (pmfProductMeasure p) (fun n w ↦ w n) j = (p j).toReal := by
  rw [jumpProb_def, Measure.real_def, pmfProductMeasure_def]
  have hev : {w : ℕ → ℕ | w 0 = j} = (fun w : ℕ → ℕ ↦ w 0) ⁻¹' {j} := rfl
  rw [hev, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton j),
    Measure.infinitePi_map_eval _ 0, p.toMeasure_apply_singleton j (measurableSet_singleton j)]

/-- If `p 0 = 0`, then the first coordinate vanishes with probability `0` under
`pmfProductMeasure p`. -/
theorem pmfProductMeasure_eval_zero_eq_zero {p : PMF ℕ} (hp0 : p 0 = 0) :
    pmfProductMeasure p {w : ℕ → ℕ | w 0 = 0} = 0 := by
  rw [pmfProductMeasure_def]
  have hev : {w : ℕ → ℕ | w 0 = 0} = (fun w : ℕ → ℕ ↦ w 0) ⁻¹' {0} := rfl
  rw [hev, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0),
    Measure.infinitePi_map_eval _ 0, p.toMeasure_apply_singleton 0 (measurableSet_singleton 0), hp0]

/-- Extended mean of the first coordinate under `pmfProductMeasure p`. -/
theorem jumpMeanENN_pmfProductMeasure (p : PMF ℕ) :
    jumpMeanENN (pmfProductMeasure p) (fun n w ↦ w n) = ∑' j : ℕ, (j : ℝ≥0∞) * p j := by
  rw [jumpMeanENN_def, pmfProductMeasure_def, ← lintegral_map (measurable_from_top)
    (measurable_pi_apply 0), Measure.infinitePi_map_eval _ 0, lintegral_countable']
  refine tsum_congr fun j ↦ ?_
  rw [p.toMeasure_apply_singleton j (measurableSet_singleton j), mul_comm]

/-- Bochner expectation of the first coordinate under `pmfProductMeasure p` when
`∑' j, j * (p j).toReal` converges. -/
theorem integral_pmfProductMeasure_of_summable {p : PMF ℕ}
    (hsum : Summable fun j : ℕ ↦ (j : ℝ) * (p j).toReal) :
    ∫ w : ℕ → ℕ, (w 0 : ℝ) ∂pmfProductMeasure p = ∑' j : ℕ, (j : ℝ) * (p j).toReal := by
  have hint_map : Integrable (fun j : ℕ ↦ (j : ℝ)) p.toMeasure := by
    rw [← Measure.sum_smul_dirac p.toMeasure,
      integrable_sum_dirac_iff (fun j ↦ measure_ne_top _ _)]
    refine hsum.congr fun j ↦ ?_
    rw [Real.norm_of_nonneg (Nat.cast_nonneg j),
      p.toMeasure_apply_singleton j (measurableSet_singleton j), mul_comm]
  have hmap : (pmfProductMeasure p).map (fun w : ℕ → ℕ ↦ w 0) = p.toMeasure := by
    rw [pmfProductMeasure_def, Measure.infinitePi_map_eval _ 0]
  calc
    ∫ w : ℕ → ℕ, (w 0 : ℝ) ∂pmfProductMeasure p
        = ∫ j : ℕ, (j : ℝ) ∂((pmfProductMeasure p).map fun w : ℕ → ℕ ↦ w 0) :=
      (integral_map (measurable_pi_apply 0).aemeasurable
        measurable_from_top.aestronglyMeasurable).symm
    _ = ∫ j : ℕ, (j : ℝ) ∂p.toMeasure := by rw [hmap]
    _ = ∑' j : ℕ, (j : ℝ) * (p j).toReal := by
      rw [integral_countable hint_map]
      refine tsum_congr fun j ↦ ?_
      rw [Measure.real_def, p.toMeasure_apply_singleton j (measurableSet_singleton j),
        smul_eq_mul, mul_comm]

end ProductRealization

section FairDie

/-- Uniform probability mass function on `{1, 2, 3, 4, 5, 6}`. -/
@[nolint defsWithUnderscore]
def fairDiePMF : PMF ℕ :=
  PMF.ofFinset (fun j ↦ if j ∈ Finset.Icc 1 6 then (6 : ℝ≥0∞)⁻¹ else 0) (Finset.Icc 1 6)
    (by
      have hcard : (Finset.Icc 1 6).card = 6 := by decide
      rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, hcard, nsmul_eq_mul]
      push_cast; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
    (fun j hj ↦ by simp [hj])

/-- Pointwise evaluation of `Papers.«arxiv-2510.14020».fairDiePMF`. -/
theorem fairDiePMF_apply (j : ℕ) :
    fairDiePMF j = if j ∈ Finset.Icc 1 6 then (6 : ℝ≥0∞)⁻¹ else 0 := (rfl)

/-- Canonical product measure for repeated independent rolls of a fair cubical die. -/
@[nolint defsWithUnderscore]
def fairDieMeasure : Measure (ℕ → ℕ) := pmfProductMeasure fairDiePMF

/-- Definitional formula for `Papers.«arxiv-2510.14020».fairDieMeasure`. -/
theorem fairDieMeasure_def : fairDieMeasure = pmfProductMeasure fairDiePMF := (rfl)

/-- `fairDieMeasure` is a probability measure. -/
instance isProbabilityMeasure_fairDieMeasure : IsProbabilityMeasure fairDieMeasure := by
  rw [fairDieMeasure_def]; infer_instance

/-- The `n`-th jump of the fair die renewal process. -/
@[nolint defsWithUnderscore]
def fairDieJump (n : ℕ) (w : ℕ → ℕ) : ℕ := w n

/-- Definitional formula for `Papers.«arxiv-2510.14020».fairDieJump`. -/
theorem fairDieJump_def (n : ℕ) (w : ℕ → ℕ) : fairDieJump n w = w n := (rfl)

@[simp]
theorem fairDieJump_apply (n : ℕ) (w : ℕ → ℕ) : fairDieJump n w = w n := (rfl)

/-- Measurability of the `n`-th fair die jump coordinate. -/
@[fun_prop]
theorem measurable_fairDieJump (n : ℕ) : Measurable (fairDieJump n) := by
  simpa only [funext (fairDieJump_def n)] using measurable_pi_apply n

/-- The fair die jump lengths are mutually independent under `fairDieMeasure`. -/
theorem iIndepFun_fairDieJump : iIndepFun fairDieJump fairDieMeasure := by
  simpa only [fairDieMeasure_def, funext (fun n ↦ funext (fairDieJump_def n))] using
    iIndepFun_eval_pmfProductMeasure fairDiePMF

/-- The fair die jump lengths are identically distributed under `fairDieMeasure`. -/
theorem identDistrib_fairDieJump (n m : ℕ) :
    IdentDistrib (fairDieJump n) (fairDieJump m) fairDieMeasure fairDieMeasure := by
  simpa only [fairDieMeasure_def, funext (fairDieJump_def n), funext (fairDieJump_def m)] using
    identDistrib_eval_pmfProductMeasure fairDiePMF n m

/-- Single-jump probabilities of the fair cubical die: `1/6` on `1..6` and `0` elsewhere. -/
theorem jumpProb_fairDie (j : ℕ) :
    jumpProb fairDieMeasure fairDieJump j = if j ∈ Finset.Icc 1 6 then (1 / 6 : ℝ) else 0 := by
  have heq : jumpProb fairDieMeasure fairDieJump j =
      jumpProb (pmfProductMeasure fairDiePMF) (fun n w ↦ w n) j := by
    simp [jumpProb_def, fairDieMeasure_def]
  rw [heq, jumpProb_pmfProductMeasure, fairDiePMF_apply]
  split_ifs <;> norm_num

/-- A fair cubical die almost surely takes values at most `6`. -/
theorem hasBoundedJumpSupport_fairDie : HasBoundedJumpSupport fairDieMeasure fairDieJump 6 := by
  rw [hasBoundedJumpSupport_iff]
  intro j hj
  rw [jumpProb_fairDie, ite_eq_right_iff.2 fun hmem ↦ by simp [Finset.mem_Icc] at hmem; omega]

/-- A fair cubical die has aperiodic jump distribution. -/
theorem isAperiodicJump_fairDie : IsAperiodicJump fairDieMeasure fairDieJump := by
  refine isAperiodicJump_of_pos_Icc (a := 1) (b := 6) one_pos (by decide) fun j hj ↦ ?_
  rw [jumpProb_fairDie, ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot hj)]; norm_num

/-- A fair cubical die takes value `0` with probability `0`. -/
theorem fairDie_zero_prob : fairDieMeasure {w : ℕ → ℕ | fairDieJump 0 w = 0} = 0 := by
  rw [fairDieMeasure_def]
  simpa [fairDieJump_def] using
    pmfProductMeasure_eval_zero_eq_zero (p := fairDiePMF) (by simp [fairDiePMF_apply])

/-- Expected value of a single fair cubical die roll: `7 / 2`. -/
theorem integral_fairDie : ∫ w : ℕ → ℕ, (fairDieJump 0 w : ℝ) ∂fairDieMeasure = 7 / 2 := by
  have hmeas : AEMeasurable (fairDieJump 0) fairDieMeasure :=
    (measurable_fairDieJump 0).aemeasurable
  rw [integral_eq_sum_mul_jumpProb_of_hasBoundedJumpSupport hmeas hasBoundedJumpSupport_fairDie]
  have hsum : ∑ j ∈ Finset.Icc (1 : ℕ) 6, (j : ℝ) * jumpProb fairDieMeasure fairDieJump j =
      ∑ j ∈ Finset.Icc (1 : ℕ) 6, (j : ℝ) * (1 / 6 : ℝ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [jumpProb_fairDie, ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot hj)]
  rw [hsum]
  norm_num [Finset.sum_Icc_succ_top]

end FairDie

section PeriodicProductHelpers

/-- Under `pmfProductMeasure p`, if `p j = 0` outside `s`, then almost surely `w k ∈ s` for all
`k : ℕ`. -/
theorem ae_forall_jump_mem_of_pmf {p : PMF ℕ} {s : Set ℕ}
    (hs : ∀ j, j ∉ s → p j = 0) :
    ∀ᵐ w ∂pmfProductMeasure p, ∀ k : ℕ, w k ∈ s := by
  classical
  refine ae_all_iff.2 fun k ↦ ?_
  rw [ae_iff]
  have hsub : {w : ℕ → ℕ | w k ∉ s} ⊆
      ⋃ j : ℕ, if j ∉ s then {w : ℕ → ℕ | w k = j} else ∅ :=
    fun w hw ↦ Set.mem_iUnion.2 ⟨w k, by simp [show w k ∉ s from hw]⟩
  refine measure_mono_null hsub (measure_iUnion_null fun j ↦ ?_)
  by_cases hj : j ∈ s
  · simp [hj]
  · simp only [hj, not_false_eq_true, ↓reduceIte]
    have hmem : pmfProductMeasure p {w : ℕ → ℕ | w k = j} =
        pmfProductMeasure p {w : ℕ → ℕ | w 0 = j} :=
      (identDistrib_eval_pmfProductMeasure p k 0).measure_mem_eq (measurableSet_singleton j)
    rw [hmem, ← measureReal_eq_zero_iff (measure_ne_top _ _),
      ← jumpProb_def (pmfProductMeasure p) (fun n w ↦ w n) j,
      jumpProb_pmfProductMeasure, hs j hj, ENNReal.toReal_zero]

/-- If all jump coordinates are almost surely even, then `renewalProb` vanishes at every odd
square `2 * k + 1`. -/
theorem renewalProb_odd_eq_zero_of_ae_even {P : Measure (ℕ → ℕ)} [IsFiniteMeasure P]
    {X : ℕ → (ℕ → ℕ) → ℕ} (heven : ∀ᵐ w ∂P, ∀ k : ℕ, Even (X k w)) (k : ℕ) :
    renewalProb P X (2 * k + 1) = 0 := by
  have hae : ∀ᵐ w ∂P, ∀ m : ℕ, Even (jumpSum X m w) := by
    filter_upwards [heven] with w hw m
    induction m with
    | zero => simp
    | succ m ih => rw [jumpSum_succ]; exact ih.add (hw m)
  have hnull : P (hitsSquare X (2 * k + 1)) = 0 := by
    refine measure_mono_null (fun w hw ↦ ?_) (ae_iff.1 hae)
    obtain ⟨m, hm⟩ := (mem_hitsSquare X (2 * k + 1) w).1 hw
    intro h
    have hev : Even (2 * k + 1) := hm ▸ h m
    rw [even_iff_two_dvd] at hev
    omega
  rw [renewalProb_def, measureReal_eq_zero_iff (measure_ne_top P _)]
  exact hnull

/-- If every jump value of positive probability is even, then the jump distribution is not
aperiodic. -/
theorem not_isAperiodicJump_of_even {P : Measure (ℕ → ℕ)} {X : ℕ → (ℕ → ℕ) → ℕ}
    (h : ∀ j, 0 < jumpProb P X j → Even j) : ¬ IsAperiodicJump P X := by
  rw [isAperiodicJump_iff]
  intro hgcd
  have h2 : 2 ∣ Nat.setGcd {j : ℕ | 0 < j ∧ 0 < jumpProb P X j} :=
    Nat.dvd_setGcd_iff.2 fun j hj ↦ even_iff_two_dvd.1 (h j hj.2)
  rw [hgcd] at h2
  norm_num at h2

/-- For i.i.d. almost surely even jumps with `P(X₀ = 2) > 0`, `renewalProb P X (2 * k)` converges
to `2 * ((jumpMeanENN P X)⁻¹).toReal`. -/
theorem tendsto_renewalProb_even_of_span_two {P : Measure (ℕ → ℕ)} [IsProbabilityMeasure P]
    {X : ℕ → (ℕ → ℕ) → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hpos : P {w | X 0 w = 0} = 0)
    (heven : ∀ᵐ w ∂P, Even (X 0 w)) (h2 : 0 < P {w | X 0 w = 2}) :
    Tendsto (fun k ↦ renewalProb P X (2 * k)) atTop
      (𝓝 ((2 : ℝ) * ((jumpMeanENN P X)⁻¹).toReal)) := by
  have hX0 : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  have : IsProbabilityMeasure (nnrealJumpLaw P X) := isProbabilityMeasure_nnrealJumpLaw hX0
  have hspan : (nnrealJumpLaw P X).IsLatticeSpan 2 := by
    rw [Measure.isLatticeSpan_iff]
    refine ⟨by norm_num, ?_⟩
    rw [nnrealJumpLaw_def]
    refine (mem_ae_map_iff
      ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ≥0)).comp_aemeasurable hX0)
      (Set.countable_range _).measurableSet).2 ?_
    filter_upwards [heven] with w ⟨m, hm⟩
    refine ⟨m, ?_⟩
    dsimp only [Function.comp_def]
    rw [hm]; push_cast; ring
  have hpos2 : 0 < nnrealJumpLaw P X {(2 : ℝ≥0)} := by
    simpa using (nnrealJumpLaw_singleton_nat hX0 2).symm ▸ h2
  have hmax : IsGreatest {b | (nnrealJumpLaw P X).IsLatticeSpan b} 2 :=
    hspan.isGreatest_of_measure_singleton_pos hpos2
  have hlim := hspan.tendsto_renewalMeasure_real_mul hmax
  rw [← jumpMeanENN_eq_lintegral_nnrealJumpLaw hX0] at hlim
  refine hlim.congr fun k ↦ ?_
  rw [renewalProb_eq_renewalMeasure_real hindep hid hpos (2 * k)]
  congr 2; push_cast; ring

/-- If even and odd subsequences of `u : ℕ → ℝ` converge to distinct limits `L₁ ≠ L₂`, then `u`
has no limit at `atTop`. -/
theorem not_exists_tendsto_of_even_odd {u : ℕ → ℝ} {L₁ L₂ : ℝ} (hne : L₁ ≠ L₂)
    (h1 : Tendsto (fun k ↦ u (2 * k)) atTop (𝓝 L₁))
    (h2 : Tendsto (fun k ↦ u (2 * k + 1)) atTop (𝓝 L₂)) :
    ¬ ∃ L : ℝ, Tendsto u atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hev : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have hod : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  exact hne ((tendsto_nhds_unique (hL.comp hev) h1).symm.trans
    (tendsto_nhds_unique (hL.comp hod) h2))

end PeriodicProductHelpers

end Papers.arxiv_2510_14020

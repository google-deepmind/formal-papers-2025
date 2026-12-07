module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Narayan Ravi, Ilan Shomorony,
   "Fundamental Limits of Non-Adaptive Group Testing with Markovian Correlation",
   arXiv:2501.12588 (v3), https://arxiv.org/abs/2501.12588. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Finite.RealShannon
public import Papers.arxiv_2501_12588.MarkovConcentration

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Information-Theoretic Strong Converse for Non-Adaptive Group Testing with Markovian Correlation

Formalization of the base-2 Shannon entropy asymptotics, sample-path likelihood upper bound via
infection burst starts, and strong converse lower bound `τ^* ≥ β` on achievable group testing rates
from Aditya Narayan Ravi and Ilan Shomorony, *"Fundamental Limits of Non-Adaptive Group Testing with
Markovian Correlation"* (`arXiv:2501.12588v3`, Theorem 1 and Appendix C).

## Main declarations

- **Base-2 Shannon entropy of the infection process**:
  `pmfShannonEntropyBits_twoStatePrefixPMF`, `tendsto_entropy_bits_div_asymptoticQ_logb`.
- **Sample-path probability bound via burst starts**:
  `toReal_markovInfectionPMF_le_pow_burstStartCount`.
- **Strong converse and Theorem 1**: `IsAchievableRate.le_rate`,
  `converse_minGroupTestingRate`, `exists_nontrivial_converse_entropy_witness`.

## Source correspondence

- **Appendix C (`Appendix/Converse.tex`)**:
  - Base-2 chain-rule entropy formula `H_2(U^n) = H_2(U_1) + (n - 1) H_2(U_2 | U_1)` and
    asymptotic scaling `H_2(U^n) / (n q_n log_2 n) → β`: `InformationTheory.pmfShannonEntropyBits`,
    `pmfShannonEntropyBits_twoStatePrefixPMF`, `tendsto_entropy_bits_div_asymptoticQ_logb`.
  - Burst-start probability upper bound `P(U^n = u) ≤ α_n^{B(u)}`:
    `toReal_markovInfectionPMF_le_pow_burstStartCount`.
  - Typical-set strong converse via burst-start concentration and Fano/cardinality lower bound:
    `IsAchievableRate.le_rate`.
- **Section III (`Main_Results/mainresult.tex`, Theorem 1 `\label{thm:converse}`)**:
  - Lower bound `\tau^* ≥ β` on the minimal group testing rate: `converse_minGroupTestingRate`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_12588

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

/-! ### Base-2 Shannon entropy of the stationary two-state Markov infection process -/

section EntropyBits

/-- Exact base-2 Shannon entropy of the stationary two-state Markov prefix `PMF` of length
`n + 1`. -/
theorem pmfShannonEntropyBits_twoStatePrefixPMF (α β : unitInterval)
    (h : 0 < (α : ℝ) + (β : ℝ)) (n : ℕ) :
    InformationTheory.pmfShannonEntropyBits
        (ProbabilityTheory.twoStatePrefixPMF α β (ProbabilityTheory.twoStateStatPMF α β h)
          (n + 1)) =
      (Real.binEntropy (ProbabilityTheory.twoStateStatProb α β) +
        (n : ℝ) *
          (ProbabilityTheory.twoStateStatProb α β * Real.binEntropy (β : ℝ) +
            (1 - ProbabilityTheory.twoStateStatProb α β) * Real.binEntropy (α : ℝ))) /
        Real.log 2 := by
  rw [InformationTheory.pmfShannonEntropyBits_def,
    InformationTheory.pmfShannonEntropyReal_twoStatePrefixPMF]

private lemma tendsto_logb_two_natCast : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

private lemma tendsto_logb_mul_logb_div_logb {k' : ℝ} (hk' : 0 < k') :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (k' * Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ))
      atTop (nhds 0) := by
  have hlog_div : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlogn_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ ↦ Real.log k' / Real.log (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlogn_top
  have h2 : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) :=
    hlog_div.comp hlogn_top
  have h3 : Tendsto (fun n : ℕ ↦ Real.log (Real.log 2) / Real.log (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlogn_top
  have hsum :
      Tendsto
        (fun n : ℕ ↦
          Real.log k' / Real.log (n : ℝ) +
            (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) -
              Real.log (Real.log 2) / Real.log (n : ℝ)))
        atTop (nhds 0) := by
    simpa using h1.add (h2.sub h3)
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 2] with n hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2lt : (2 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := by
    calc 0 < Real.log 2 := hlog2_pos
      _ < Real.log (n : ℝ) := Real.log_lt_log (by norm_num) h2lt
  have hlogb_pos : 0 < Real.logb 2 (n : ℝ) := div_pos hlogn_pos hlog2_pos
  rw [Real.logb, Real.log_mul hk'.ne' hlogb_pos.ne', Real.logb,
    Real.log_div hlogn_pos.ne' hlog2_pos.ne']
  field_simp [hlog2_pos.ne', hlogn_pos.ne']

private lemma negMulLog_one_sub_le {x : ℝ} (hx1 : x < 1) :
    Real.negMulLog (1 - x) ≤ x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hlog : 1 - (1 - x)⁻¹ ≤ Real.log (1 - x) := Real.one_sub_inv_le_log_of_pos h1x
  rw [Real.negMulLog]
  have hmul : (1 - x) * (-Real.log (1 - x)) ≤ (1 - x) * ((1 - x)⁻¹ - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) h1x.le
  have hid : (1 - x) * ((1 - x)⁻¹ - 1) = x := by
    rw [mul_sub, mul_inv_cancel₀ h1x.ne', mul_one]
    ring
  linarith [hmul, hid]

/-- Asymptotic base-2 entropy rate of the stationary two-state Markov infection process:
`H_2(U^n) / (n q_n log_2 n) → β` as `n → ∞`, where `q_n = (k' / β) log_2 n / n`. -/
theorem tendsto_entropy_bits_div_asymptoticQ_logb {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) :
    Tendsto
      (fun n : ℕ ↦
        InformationTheory.pmfShannonEntropyBits (markovInfectionPMF k' β hβ n) /
          ((n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n))
      atTop (nhds (β : ℝ)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  let denom : ℕ → ℝ := fun n ↦ (n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdenom_pos : ∀ n : ℕ, 1 < n → 0 < denom n := fun n hn ↦ by
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hn)
    have hq : 0 < markovAsymptoticQ (k' / (β : ℝ)) n :=
      markovAsymptoticQ_pos_of_lt (div_pos hk' hβ) hn
    dsimp only [denom]; positivity
  have hdenom_top : Tendsto denom atTop atTop := by
    refine (Tendsto.const_mul_atTop (div_pos hk' hβ)
      (tendsto_logb_two_natCast.atTop_mul_atTop₀ tendsto_logb_two_natCast)).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [denom]; rw [markovAsymptoticQ_def]; field_simp [hn0]
  have hq_zero : Tendsto (fun n : ℕ ↦ markovStationaryQ (markovAlpha k' n) β) atTop (nhds 0) := by
    have hdiv := (tendsto_markovAlpha_atTop k').div
      ((tendsto_markovAlpha_atTop k').add tendsto_const_nhds) (by linarith : (0 : ℝ) + (β : ℝ) ≠ 0)
    rw [zero_div] at hdiv
    exact hdiv.congr fun n ↦ (markovStationaryQ_def (markovAlpha k' n) β).symm
  have hsub1 : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 - 1 / ((m + 1 : ℕ) : ℝ)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    rw [sub_zero] at h1; refine h1.congr fun m ↦ ?_
    have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [Nat.cast_succ]; field_simp [hm0]; ring
  have hterm1 :
      Tendsto
        (fun m : ℕ ↦
          Real.binEntropy (markovStationaryQ (markovAlpha k' (m + 1)) β) /
            (Real.log 2 * denom (m + 1)))
        atTop (nhds 0) := by
    have hbin :
        Tendsto (fun m : ℕ ↦ Real.binEntropy (markovStationaryQ (markovAlpha k' (m + 1)) β))
          atTop (nhds (Real.binEntropy 0)) :=
      (Real.binEntropy_continuous.tendsto 0).comp (hq_zero.comp (tendsto_add_atTop_nat 1))
    rw [Real.binEntropy_zero] at hbin
    exact hbin.div_atTop
      (Tendsto.const_mul_atTop hlog2_pos (hdenom_top.comp (tendsto_add_atTop_nat 1)))
  have hterm2 :
      Tendsto
        (fun m : ℕ ↦
          ((m : ℝ) * (markovStationaryQ (markovAlpha k' (m + 1)) β * Real.binEntropy (β : ℝ))) /
            (Real.log 2 * denom (m + 1)))
        atTop (nhds 0) := by
    have hbinβ : 0 ≤ Real.binEntropy (β : ℝ) := Real.binEntropy_nonneg hβ.le hβ1.le
    refine squeeze_zero' ?_ ?_
      (tendsto_const_nhds.div_atTop
        (tendsto_logb_two_natCast.comp (tendsto_add_atTop_nat 1)) :
        Tendsto (fun m : ℕ ↦ (Real.binEntropy (β : ℝ) / Real.log 2) /
          Real.logb 2 ((m + 1 : ℕ) : ℝ)) atTop (nhds 0))
    · filter_upwards [eventually_gt_atTop 1] with m hm
      have hn1 : 1 < m + 1 := by omega
      have hα0 : 0 ≤ markovAlpha k' (m + 1) := markovAlpha_nonneg hk'.le (m + 1)
      have hq0 : 0 ≤ markovStationaryQ (markovAlpha k' (m + 1)) β :=
        markovStationaryQ_nonneg hα0 hβ.le
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg m) (mul_nonneg hq0 hbinβ))
        (mul_nonneg hlog2_pos.le (hdenom_pos (m + 1) hn1).le)
    · filter_upwards [eventually_gt_atTop 1] with m hm
      have hn1 : 1 < m + 1 := by omega
      have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogb_pos : 0 < Real.logb 2 ((m + 1 : ℕ) : ℝ) :=
        Real.logb_pos (by norm_num) (by exact_mod_cast hn1)
      have hα0 : 0 ≤ markovAlpha k' (m + 1) := markovAlpha_nonneg hk'.le (m + 1)
      have hq_le : markovStationaryQ (markovAlpha k' (m + 1)) β ≤
          markovAsymptoticQ (k' / (β : ℝ)) (m + 1) := by
        rw [markovStationaryQ_def, markovAsymptoticQ_def, markovAlpha_def]
        have hnum_nn : 0 ≤ k' * Real.logb 2 ((m + 1 : ℕ) : ℝ) := mul_nonneg hk'.le hlogb_pos.le
        calc (k' * Real.logb 2 ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) /
              (k' * Real.logb 2 ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) + (β : ℝ))
            ≤ (k' * Real.logb 2 ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) / (β : ℝ) :=
              div_le_div_of_nonneg_left (div_nonneg hnum_nn hn_pos.le) hβ
                (le_add_of_nonneg_left (div_nonneg hnum_nn hn_pos.le))
          _ = k' / (β : ℝ) * Real.logb 2 ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by ring
      have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      have hasym_pos : 0 < markovAsymptoticQ (k' / (β : ℝ)) (m + 1) :=
        markovAsymptoticQ_pos_of_lt (div_pos hk' hβ) hn1
      have hnum_le :
          (m : ℝ) * (markovStationaryQ (markovAlpha k' (m + 1)) β * Real.binEntropy (β : ℝ)) ≤
            ((m + 1 : ℕ) : ℝ) *
              (markovAsymptoticQ (k' / (β : ℝ)) (m + 1) * Real.binEntropy (β : ℝ)) :=
        mul_le_mul hm_le (mul_le_mul_of_nonneg_right hq_le hbinβ)
          (mul_nonneg (markovStationaryQ_nonneg hα0 hβ.le) hbinβ) (Nat.cast_nonneg (m + 1))
      calc ((m : ℝ) * (markovStationaryQ (markovAlpha k' (m + 1)) β * Real.binEntropy (β : ℝ))) /
            (Real.log 2 * denom (m + 1))
          ≤ (((m + 1 : ℕ) : ℝ) *
              (markovAsymptoticQ (k' / (β : ℝ)) (m + 1) * Real.binEntropy (β : ℝ))) /
            (Real.log 2 * denom (m + 1)) :=
            div_le_div_of_nonneg_right hnum_le (mul_nonneg hlog2_pos.le (hdenom_pos (m + 1) hn1).le)
        _ = (Real.binEntropy (β : ℝ) / Real.log 2) / Real.logb 2 ((m + 1 : ℕ) : ℝ) := by
            dsimp only [denom]
            field_simp [hn_pos.ne', hlogb_pos.ne', hasym_pos.ne', hlog2_pos.ne']
  have hterm3 :
      Tendsto
        (fun m : ℕ ↦
          ((m : ℝ) *
              ((1 - markovStationaryQ (markovAlpha k' (m + 1)) β) *
                Real.negMulLog (markovAlpha k' (m + 1)))) /
            (Real.log 2 * denom (m + 1)))
        atTop (nhds (β : ℝ)) := by
    have h1q :
        Tendsto (fun m : ℕ ↦ 1 - markovStationaryQ (markovAlpha k' (m + 1)) β) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (hq_zero.comp (tendsto_add_atTop_nat 1))
    have hlog_ratio :
        Tendsto
          (fun m : ℕ ↦
            1 - Real.logb 2 (k' * Real.logb 2 ((m + 1 : ℕ) : ℝ)) /
              Real.logb 2 ((m + 1 : ℕ) : ℝ))
          atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_logb_mul_logb_div_logb hk').comp (tendsto_add_atTop_nat 1))
    have hprod :
        Tendsto
          (fun m : ℕ ↦
            ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) *
              (1 - markovStationaryQ (markovAlpha k' (m + 1)) β) *
              (β : ℝ) *
              (1 - Real.logb 2 (k' * Real.logb 2 ((m + 1 : ℕ) : ℝ)) /
                Real.logb 2 ((m + 1 : ℕ) : ℝ)))
          atTop (nhds (1 * 1 * (β : ℝ) * 1)) :=
      ((hsub1.mul h1q).mul tendsto_const_nhds).mul hlog_ratio
    rw [one_mul, one_mul, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with m hm
    have hn1 : 1 < m + 1 := by omega
    have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogb_pos : 0 < Real.logb 2 ((m + 1 : ℕ) : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast hn1)
    have hkl_pos : 0 < k' * Real.logb 2 ((m + 1 : ℕ) : ℝ) := mul_pos hk' hlogb_pos
    have hneglog :
        -Real.log (markovAlpha k' (m + 1)) / Real.log 2 =
          Real.logb 2 ((m + 1 : ℕ) : ℝ) - Real.logb 2 (k' * Real.logb 2 ((m + 1 : ℕ) : ℝ)) := by
      rw [markovAlpha_def, Real.log_div hkl_pos.ne' hn_pos.ne', Real.logb, Real.logb]
      ring
    dsimp only [denom]
    rw [Real.negMulLog, markovAsymptoticQ_def]
    have heq :
        ((m : ℝ) *
            ((1 - markovStationaryQ (markovAlpha k' (m + 1)) β) *
              (-markovAlpha k' (m + 1) * Real.log (markovAlpha k' (m + 1))))) /
          (Real.log 2 *
            (((m + 1 : ℕ) : ℝ) * (k' / (β : ℝ) * Real.logb 2 ((m + 1 : ℕ) : ℝ) /
              ((m + 1 : ℕ) : ℝ)) * Real.logb 2 ((m + 1 : ℕ) : ℝ))) =
        ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          (1 - markovStationaryQ (markovAlpha k' (m + 1)) β) *
          (β : ℝ) *
          ((-Real.log (markovAlpha k' (m + 1)) / Real.log 2) /
            Real.logb 2 ((m + 1 : ℕ) : ℝ)) := by
      rw [markovAlpha_def]
      field_simp [hn_pos.ne', hlogb_pos.ne', hk'.ne', hβ.ne', hlog2_pos.ne']
    rw [heq, hneglog, sub_div, div_self hlogb_pos.ne']
  have hterm4 :
      Tendsto
        (fun m : ℕ ↦
          ((m : ℝ) *
              ((1 - markovStationaryQ (markovAlpha k' (m + 1)) β) *
                Real.negMulLog (1 - markovAlpha k' (m + 1)))) /
            (Real.log 2 * denom (m + 1)))
        atTop (nhds 0) := by
    have hbound_top :
        Tendsto (fun m : ℕ ↦ ((β : ℝ) / Real.log 2) / Real.logb 2 ((m + 1 : ℕ) : ℝ))
          atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_logb_two_natCast.comp (tendsto_add_atTop_nat 1))
    refine squeeze_zero' ?_ ?_ hbound_top
    · filter_upwards [eventually_gt_atTop 1,
        (tendsto_add_atTop_nat 1).eventually (markovAlpha_lt_one_eventually k')] with m hm hα1
      have hn1 : 1 < m + 1 := by omega
      have hα0 : 0 ≤ markovAlpha k' (m + 1) := markovAlpha_nonneg hk'.le (m + 1)
      have hq1 : markovStationaryQ (markovAlpha k' (m + 1)) β ≤ 1 :=
        (markovStationaryQ_lt_one hα0 hβ).le
      have hneg : 0 ≤ Real.negMulLog (1 - markovAlpha k' (m + 1)) :=
        Real.negMulLog_nonneg (sub_nonneg.mpr hα1.le) (sub_le_self 1 hα0)
      exact div_nonneg
        (mul_nonneg (Nat.cast_nonneg m) (mul_nonneg (sub_nonneg.mpr hq1) hneg))
        (mul_nonneg hlog2_pos.le (hdenom_pos (m + 1) hn1).le)
    · filter_upwards [eventually_gt_atTop 1,
        (tendsto_add_atTop_nat 1).eventually (markovAlpha_lt_one_eventually k')] with m hm hα1
      have hn1 : 1 < m + 1 := by omega
      have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogb_pos : 0 < Real.logb 2 ((m + 1 : ℕ) : ℝ) :=
        Real.logb_pos (by norm_num) (by exact_mod_cast hn1)
      have hα0 : 0 ≤ markovAlpha k' (m + 1) := markovAlpha_nonneg hk'.le (m + 1)
      have hq1 : markovStationaryQ (markovAlpha k' (m + 1)) β ≤ 1 :=
        (markovStationaryQ_lt_one hα0 hβ).le
      have h1q : 1 - markovStationaryQ (markovAlpha k' (m + 1)) β ≤ 1 :=
        sub_le_self 1 (markovStationaryQ_nonneg hα0 hβ.le)
      have hneg : 0 ≤ Real.negMulLog (1 - markovAlpha k' (m + 1)) :=
        Real.negMulLog_nonneg (sub_nonneg.mpr hα1.le) (sub_le_self 1 hα0)
      have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      have hnum_le :
          (m : ℝ) *
              ((1 - markovStationaryQ (markovAlpha k' (m + 1)) β) *
                Real.negMulLog (1 - markovAlpha k' (m + 1))) ≤
            ((m + 1 : ℕ) : ℝ) * markovAlpha k' (m + 1) := by
        calc (m : ℝ) *
              ((1 - markovStationaryQ (markovAlpha k' (m + 1)) β) *
                Real.negMulLog (1 - markovAlpha k' (m + 1)))
            ≤ ((m + 1 : ℕ) : ℝ) * (1 * markovAlpha k' (m + 1)) :=
              mul_le_mul hm_le (mul_le_mul h1q (negMulLog_one_sub_le hα1) hneg zero_le_one)
                (mul_nonneg (sub_nonneg.mpr hq1) hneg) (Nat.cast_nonneg (m + 1))
          _ = ((m + 1 : ℕ) : ℝ) * markovAlpha k' (m + 1) := by ring
      calc ((m : ℝ) *
              ((1 - markovStationaryQ (markovAlpha k' (m + 1)) β) *
                Real.negMulLog (1 - markovAlpha k' (m + 1)))) /
            (Real.log 2 * denom (m + 1))
          ≤ (((m + 1 : ℕ) : ℝ) * markovAlpha k' (m + 1)) / (Real.log 2 * denom (m + 1)) :=
            div_le_div_of_nonneg_right hnum_le (mul_nonneg hlog2_pos.le (hdenom_pos (m + 1) hn1).le)
        _ = ((β : ℝ) / Real.log 2) / Real.logb 2 ((m + 1 : ℕ) : ℝ) := by
            dsimp only [denom]; rw [markovAlpha_def, markovAsymptoticQ_def]
            field_simp [hn_pos.ne', hlogb_pos.ne', hk'.ne', hβ.ne', hlog2_pos.ne']
  have htotal :
      Tendsto
        (fun m : ℕ ↦
          Real.binEntropy (markovStationaryQ (markovAlpha k' (m + 1)) β) /
              (Real.log 2 * denom (m + 1)) +
            ((m : ℝ) * (markovStationaryQ (markovAlpha k' (m + 1)) β * Real.binEntropy (β : ℝ))) /
              (Real.log 2 * denom (m + 1)) +
            ((m : ℝ) *
                ((1 - markovStationaryQ (markovAlpha k' (m + 1)) β) *
                  Real.negMulLog (markovAlpha k' (m + 1)))) /
              (Real.log 2 * denom (m + 1)) +
            ((m : ℝ) *
                ((1 - markovStationaryQ (markovAlpha k' (m + 1)) β) *
                  Real.negMulLog (1 - markovAlpha k' (m + 1)))) /
              (Real.log 2 * denom (m + 1)))
        atTop (nhds (β : ℝ)) := by
    simpa using ((hterm1.add hterm2).add hterm3).add hterm4
  refine htotal.congr' ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (coe_markovAlphaUnit_eq_eventually hk')]
    with m hunit
  rw [markovInfectionPMF_def, pmfShannonEntropyBits_twoStatePrefixPMF,
    ← markovStationaryQ_eq_twoStateStatProb, hunit,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  dsimp only [denom]
  ring

end EntropyBits

/-! ### Path probability upper bound via burst-start count -/

section BurstStartPathBound

/-- Sample-path probability upper bound under `markovInfectionPMF`: every configuration `u` with
`burstStartCount n u` infection burst starts has probability at most `α_n^{burstStartCount n u}`. -/
theorem toReal_markovInfectionPMF_le_pow_burstStartCount (k' : ℝ) (β : unitInterval)
    (hβ : 0 < (β : ℝ)) (n : ℕ) (u : Fin n → Bool) :
    (markovInfectionPMF k' β hβ n u).toReal ≤
      (markovAlphaUnit k' n : ℝ) ^ burstStartCount n u := by
  cases n with
  | zero =>
    rw [burstStartCount_zero, pow_zero]
    exact ENNReal.toReal_mono ENNReal.one_ne_top ((markovInfectionPMF k' β hβ 0).coe_le_one u)
  | succ m =>
    let αu := markovAlphaUnit k' (m + 1)
    let μ₀ := ProbabilityTheory.twoStateStatPMF αu β
      (add_pos_of_nonneg_of_pos αu.2.1 hβ)
    let g : Fin m → ℝ := fun i ↦ if u i.castSucc = false ∧ u i.succ = true then (αu : ℝ) else 1
    have hprod_le :
        (∏ i : Fin m, (ProbabilityTheory.twoStateStepPMF αu β (u i.castSucc) (u i.succ)).toReal) ≤
          ∏ i : Fin m, g i := by
      gcongr with i _
      dsimp only [g]
      cases h1 : u i.castSucc <;> cases h2 : u i.succ
      · simp [ENNReal.toReal_ofReal (sub_nonneg.mpr αu.2.2), αu.2.1]
      · simp [ENNReal.toReal_ofReal αu.2.1]
      · simp [ENNReal.toReal_ofReal β.2.1, β.2.2]
      · simp [ENNReal.toReal_ofReal (sub_nonneg.mpr β.2.2), β.2.1]
    have hprod_eq : (∏ i : Fin m, g i) = (αu : ℝ) ^ burstStartCount (m + 1) u := by
      have hg_pow :
          (∏ i : Fin m, g i) =
            ∏ i : Fin m, (αu : ℝ) ^ (if u i.castSucc = false ∧ u i.succ = true then 1 else 0) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [g]
        split_ifs <;> simp
      rw [hg_pow, Finset.prod_pow_eq_pow_sum, burstStartCount_def]
      congr 1
      rw [Finset.card_filter]
      rfl
    have hμ₀ : (μ₀ (u 0)).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (μ₀.coe_le_one (u 0))
    rw [markovInfectionPMF_def, ProbabilityTheory.twoStatePrefixPMF_succ, ENNReal.toReal_mul,
      ENNReal.toReal_prod]
    calc (μ₀ (u 0)).toReal *
          ∏ i : Fin m, (ProbabilityTheory.twoStateStepPMF αu β (u i.castSucc) (u i.succ)).toReal
        ≤ 1 * ∏ i : Fin m, g i :=
          mul_le_mul hμ₀ hprod_le (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) zero_le_one
      _ = (αu : ℝ) ^ burstStartCount (m + 1) u := by rw [one_mul, hprod_eq]

end BurstStartPathBound

/-! ### Strong converse on achievable testing rates and Theorem 1 -/

section StrongConverse

/-- **Strong converse on achievable testing rates**: for `0 < k'` and `0 < β < 1`, every
achievable group testing rate `τ` satisfies `β ≤ τ`. -/
theorem IsAchievableRate.le_rate {k' : ℝ} (hk' : 0 < k') {β : unitInterval} (hβ : 0 < (β : ℝ))
    (hβ1 : (β : ℝ) < 1) {τ : ℝ} (hτ : IsAchievableRate k' β τ) :
    (β : ℝ) ≤ τ := by
  by_contra! hlt
  rw [isAchievableRate_def] at hτ
  obtain ⟨T, X, g, hT_lim, herr_lim⟩ := hτ
  have herr := herr_lim hβ
  let δ : ℝ := min (1 / 2) (((β : ℝ) - τ) / (2 * (β : ℝ)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) (by positivity))
  have hτ_lt : τ < (1 - δ) * (β : ℝ) := by
    have hδ_le : δ ≤ ((β : ℝ) - τ) / (2 * (β : ℝ)) := min_le_right _ _
    have hmul : δ * (2 * (β : ℝ)) ≤ (β : ℝ) - τ := (le_div_iff₀ (by positivity)).mp hδ_le
    nlinarith
  let B : ℕ → ℕ := fun n ↦ Nat.ceil ((1 - δ) * (k' * Real.logb 2 n))
  let S : ∀ n : ℕ, Finset (Fin n → Bool) := fun n ↦
    Finset.univ.filter fun u ↦ B n ≤ burstStartCount n u
  have hcompl : ∀ n : ℕ,
      {u : Fin n → Bool | u ∉ S n} =
        {u : Fin n → Bool | (burstStartCount n u : ℝ) < (1 - δ) * (k' * Real.logb 2 n)} := by
    intro n; ext u
    simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, S, B, Nat.ceil_le,
      not_le]
  have htail :
      Tendsto (fun n : ℕ ↦ ((markovInfectionPMF k' β hβ n).toMeasure).real {u | u ∉ S n})
        atTop (nhds 0) := by
    simpa only [hcompl] using tendsto_prob_burstStartCount_lt hk' hβ hβ1 hδ_pos
  let denom : ℕ → ℝ := fun n ↦ (n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n
  have hev_lower :
      ∀ᶠ n : ℕ in atTop,
        -1 / denom n ≤
          (T n : ℝ) / denom n +
            (1 - δ) * (β : ℝ) * (Real.logb 2 (markovAlpha k' n) / Real.logb 2 n) := by
    filter_upwards [eventually_gt_atTop 1, coe_markovAlphaUnit_eq_eventually hk',
      markovAlpha_lt_one_eventually k', htail.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4),
      herr.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)] with
        n hn hunit hα1 htail_lt herr_lt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogb_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hn)
    have hα_pos : 0 < markovAlpha k' n := markovAlpha_pos_of_lt hk' hn
    have hdenom_pos : 0 < denom n := by
      have hq : 0 < markovAsymptoticQ (k' / (β : ℝ)) n :=
        markovAsymptoticQ_pos_of_lt (div_pos hk' hβ) hn
      dsimp only [denom]; positivity
    have hS_bound : ∀ u ∈ S n, (markovInfectionPMF k' β hβ n u).toReal ≤
        (markovAlpha k' n) ^ (B n) := by
      intro u hu
      have hBu : B n ≤ burstStartCount n u := (Finset.mem_filter.mp hu).2
      calc (markovInfectionPMF k' β hβ n u).toReal
          ≤ (markovAlphaUnit k' n : ℝ) ^ burstStartCount n u :=
            toReal_markovInfectionPMF_le_pow_burstStartCount k' β hβ n u
        _ = (markovAlpha k' n) ^ burstStartCount n u := by rw [hunit]
        _ ≤ (markovAlpha k' n) ^ (B n) := pow_le_pow_of_le_one hα_pos.le hα1.le hBu
    have herr_ge := InformationTheory.le_groupTestErrorProb
      (markovInfectionPMF k' β hβ n) (X n) (g n (X n)) (S n)
      ((markovAlpha k' n) ^ (B n)) (pow_nonneg hα_pos.le _) hS_bound
    have herr_eq :
        InformationTheory.groupTestErrorProb (markovInfectionPMF k' β hβ n) (X n)
          (fun _ ↦ g n (X n)) =
        InformationTheory.groupTestErrorProb (markovInfectionPMF k' β hβ n) (X n) (g n) := by
      simp only [InformationTheory.groupTestErrorProb_def]
    rw [herr_eq] at herr_ge
    have hhalf : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (T n) * (markovAlpha k' n) ^ (B n) := by linarith
    have hlog_ineq :
        -1 ≤ (T n : ℝ) + (B n : ℝ) * Real.logb 2 (markovAlpha k' n) := by
      have hlogb_le := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by positivity)).mpr hhalf
      have hlog_half : Real.logb 2 (1 / 2 : ℝ) = -1 := by
        rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
      have hlog_rhs :
          Real.logb 2 ((2 : ℝ) ^ (T n) * (markovAlpha k' n) ^ (B n)) =
            (T n : ℝ) + (B n : ℝ) * Real.logb 2 (markovAlpha k' n) := by
        rw [Real.logb_mul (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hα_pos.ne'),
          Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow]
      linarith
    have hlogα_nonpos : Real.logb 2 (markovAlpha k' n) ≤ 0 :=
      Real.logb_nonpos (by norm_num) hα_pos.le hα1.le
    have hB_ge : (1 - δ) * (k' * Real.logb 2 (n : ℝ)) ≤ (B n : ℝ) := Nat.le_ceil _
    have hB_mul :
        (B n : ℝ) * Real.logb 2 (markovAlpha k' n) ≤
          ((1 - δ) * (k' * Real.logb 2 (n : ℝ))) * Real.logb 2 (markovAlpha k' n) :=
      mul_le_mul_of_nonpos_right hB_ge hlogα_nonpos
    have hdiv :
        -1 / denom n ≤
          ((T n : ℝ) + ((1 - δ) * (k' * Real.logb 2 (n : ℝ))) *
            Real.logb 2 (markovAlpha k' n)) / denom n :=
      div_le_div_of_nonneg_right (by linarith) hdenom_pos.le
    have hsimp :
        ((T n : ℝ) + ((1 - δ) * (k' * Real.logb 2 (n : ℝ))) *
            Real.logb 2 (markovAlpha k' n)) / denom n =
          (T n : ℝ) / denom n +
            (1 - δ) * (β : ℝ) * (Real.logb 2 (markovAlpha k' n) / Real.logb 2 (n : ℝ)) := by
      dsimp only [denom]; rw [markovAsymptoticQ_def]
      field_simp [hn_pos.ne', hlogb_pos.ne', hk'.ne', hβ.ne']
    rwa [hsimp] at hdiv
  have hdenom_top : Tendsto denom atTop atTop := by
    refine (Tendsto.const_mul_atTop (div_pos hk' hβ)
      (tendsto_logb_two_natCast.atTop_mul_atTop₀ tendsto_logb_two_natCast)).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [denom]; rw [markovAsymptoticQ_def]; field_simp [hn0]
  have hlog_ratio :
      Tendsto (fun n : ℕ ↦ Real.logb 2 (markovAlpha k' n) / Real.logb 2 (n : ℝ))
        atTop (nhds (-1)) := by
    have h1 :
        Tendsto
          (fun n : ℕ ↦ Real.logb 2 (k' * Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) - 1)
          atTop (nhds (0 - 1)) :=
      (tendsto_logb_mul_logb_div_logb hk').sub tendsto_const_nhds
    rw [zero_sub] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogb_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hn)
    have hkl_pos : 0 < k' * Real.logb 2 (n : ℝ) := mul_pos hk' hlogb_pos
    rw [markovAlpha_def, Real.logb_div hkl_pos.ne' hn_pos.ne', sub_div, div_self hlogb_pos.ne']
  have hrhs_lim :
      Tendsto
        (fun n : ℕ ↦
          (T n : ℝ) / denom n +
            (1 - δ) * (β : ℝ) * (Real.logb 2 (markovAlpha k' n) / Real.logb 2 (n : ℝ)))
        atTop (nhds (τ + (1 - δ) * (β : ℝ) * (-1))) :=
    hT_lim.add (tendsto_const_nhds.mul hlog_ratio)
  have hlhs_lim : Tendsto (fun n : ℕ ↦ -1 / denom n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hdenom_top
  have hlim_le : 0 ≤ τ + (1 - δ) * (β : ℝ) * (-1) :=
    le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hev_lower
  linarith

/-- **Converse bound on minimal group testing rate**: for `0 < k'` and `0 < β < 1`, whenever the
set of achievable rates is nonempty, `β ≤ minGroupTestingRate k' β`. -/
theorem converse_minGroupTestingRate {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1)
    (hne : {τ : ℝ | IsAchievableRate k' β τ}.Nonempty) :
    (β : ℝ) ≤ minGroupTestingRate k' β := by
  rw [minGroupTestingRate_def]
  exact le_csInf hne fun _ hτ ↦ hτ.le_rate hk' hβ hβ1

/-- Non-vacuity witness: there exist `0 < k'` and `0 < β < 1` (`k' = 1 / 4`, `β = 1 / 2`) for
which the length-4 stationary Markov infection `PMF` has strictly positive base-2 Shannon entropy.
-/
theorem exists_nontrivial_converse_entropy_witness :
    ∃ (k' : ℝ) (β : unitInterval) (hβ : 0 < (β : ℝ)),
      0 < k' ∧ (β : ℝ) < 1 ∧
        0 < InformationTheory.pmfShannonEntropyBits (markovInfectionPMF k' β hβ 4) := by
  let β : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hβ : 0 < (β : ℝ) := by norm_num [β]
  refine ⟨1 / 4, β, hβ, by norm_num, by norm_num [β], ?_⟩
  have hlog4 : Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
    have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hα : markovAlpha (1 / 4) 4 = 1 / 8 := by
    rw [markovAlpha_def, hlog4]
    norm_num
  have hunit : (markovAlphaUnit (1 / 4) 4 : ℝ) = 1 / 8 :=
    coe_markovAlphaUnit_eq_of_bounds (by linarith) (by linarith) |>.trans hα
  have hq : ProbabilityTheory.twoStateStatProb (markovAlphaUnit (1 / 4) 4) β = 1 / 5 := by
    rw [ProbabilityTheory.twoStateStatProb_def, hunit]
    norm_num [β]
  rw [markovInfectionPMF_def, pmfShannonEntropyBits_twoStatePrefixPMF]
  have hbin_q :
      0 < Real.binEntropy (ProbabilityTheory.twoStateStatProb (markovAlphaUnit (1 / 4) 4) β) :=
    Real.binEntropy_pos (by rw [hq]; norm_num) (by rw [hq]; norm_num)
  have hbin_β : 0 ≤ Real.binEntropy (β : ℝ) := Real.binEntropy_nonneg β.2.1 β.2.2
  have hbin_α : 0 ≤ Real.binEntropy (markovAlphaUnit (1 / 4) 4 : ℝ) :=
    Real.binEntropy_nonneg (markovAlphaUnit (1 / 4) 4).2.1 (markovAlphaUnit (1 / 4) 4).2.2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine div_pos ?_ hlog2
  have hq_nn : 0 ≤ ProbabilityTheory.twoStateStatProb (markovAlphaUnit (1 / 4) 4) β := by
    rw [hq]; norm_num
  have h1q_nn : 0 ≤ 1 - ProbabilityTheory.twoStateStatProb (markovAlphaUnit (1 / 4) 4) β := by
    rw [hq]; norm_num
  have hterm : 0 ≤ (3 : ℝ) *
      (ProbabilityTheory.twoStateStatProb (markovAlphaUnit (1 / 4) 4) β * Real.binEntropy (β : ℝ) +
        (1 - ProbabilityTheory.twoStateStatProb (markovAlphaUnit (1 / 4) 4) β) *
          Real.binEntropy (markovAlphaUnit (1 / 4) 4 : ℝ)) := by positivity
  linarith

end StrongConverse

end Papers.arxiv_2501_12588

end

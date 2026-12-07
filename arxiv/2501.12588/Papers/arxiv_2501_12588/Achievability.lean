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

public import Papers.arxiv_2501_12588.AsymptoticLimits
public import Papers.arxiv_2501_12588.TwoPhaseScheme

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Per-Item Rate Achievability for Finite Block Sizes (`arXiv:2501.12588v3`)

Formalization of the finite-block-size per-item rate achievability theorem from Aditya Narayan
Ravi and Ilan Shomorony, *"Fundamental Limits of Non-Adaptive Group Testing with Markovian
Correlation"* (`arXiv:2501.12588v3`, Section IV-B and Appendix B).

## Main declarations

- `isPerItemAchievableRate_of_gt_nu`: for any `k' > 0`, `0 < β < 1`, block size `C ≥ 1`, `ν > 0`,
  and testing rate `τ > (ln 2 · (β + (1 - β) / C)) / (-ν ln (1 - e^{-ν}))`, `τ` is per-item
  achievable (`IsPerItemAchievableRate k' β τ`).
- `isPerItemAchievableRate_of_gt_div_log_two`: specializing to `ν = ln 2`, any
  `τ > (β + (1 - β) / C) / ln 2` is per-item achievable.

## Source correspondence

- **Section IV-B & Appendix B (`Proof_of_thm_1/proof.tex`, `Appendix/testlowerbound.tex`)**:
  - Repaired two-phase non-adaptive block-item achievability at finite block size `C`:
    `isPerItemAchievableRate_of_gt_nu` and `isPerItemAchievableRate_of_gt_div_log_two`.

## Formalization notes

- Establishes achievability via the non-adaptive two-phase design (`twoPhaseMatrixPMF`,
  `twoPhaseDecoder`) by proving asymptotic vanishing of the four-term error bound of
  `randomGroupTestErrorProb_twoPhase_le` under `markovInfectionPMF`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2501_12588

/-! ### Auxiliary asymptotic and algebraic bounds -/

section AchievabilityHelpers

private lemma tendsto_logb_two_natCast : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

private lemma one_sub_inv_add_one_pow_ge_exp_neg_one (d : ℕ) :
    Real.exp (-1) ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hbase_pos : 0 < 1 - 1 / ((d : ℝ) + 1) := by
      rw [sub_pos, div_lt_one (by linarith)]
      linarith
    have hinv_eq : (1 - 1 / ((d : ℝ) + 1))⁻¹ = 1 + 1 / (d : ℝ) := by
      field_simp [hd_pos.ne']
      ring
    have hexp_le : 1 + 1 / (d : ℝ) ≤ Real.exp (1 / (d : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (d : ℝ))]
    have hpow_le : (1 + 1 / (d : ℝ)) ^ d ≤ Real.exp 1 := by
      calc
        (1 + 1 / (d : ℝ)) ^ d ≤ (Real.exp (1 / (d : ℝ))) ^ d :=
          pow_le_pow_left₀ (by positivity) hexp_le d
        _ = Real.exp ((d : ℝ) * (1 / (d : ℝ))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp 1 := by congr 1; field_simp [hd_pos.ne']
    have hinv_pow : ((1 - 1 / ((d : ℝ) + 1)) ^ d)⁻¹ ≤ Real.exp 1 := by
      rw [← inv_pow, hinv_eq]
      exact hpow_le
    calc
      Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ ≤ ((1 - 1 / ((d : ℝ) + 1)) ^ d)⁻¹⁻¹ :=
        inv_anti₀ (inv_pos.mpr (pow_pos hbase_pos d)) hinv_pow
      _ = (1 - 1 / ((d : ℝ) + 1)) ^ d := inv_inv _

private lemma one_sub_mul_le_one_sub_pow {α : ℝ} (hα1 : α ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * α ≤ (1 - α) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have hmul : (1 - (m : ℝ) * α) * (1 - α) ≤ (1 - α) ^ m * (1 - α) :=
      mul_le_mul_of_nonneg_right ih h1α
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg α)]

private lemma tendsto_div_mul_const {C : ℕ} (hC : 0 < C) :
    Tendsto (fun n : ℕ ↦ ((n / C * C : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
  have hlow : Tendsto (fun n : ℕ ↦ 1 - (C : ℝ) / (n : ℝ)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlt : n < n / C * C + C := Nat.lt_div_mul_add hC
    have hlt_real : (n : ℝ) < ((n / C * C : ℕ) : ℝ) + (C : ℝ) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos, one_mul]
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hle : (n / C * C : ℕ) ≤ n := Nat.div_mul_le_self n C
    exact (div_le_one hn_pos).mpr (by exact_mod_cast hle)

private lemma tendsto_logb_div_mul_div_logb {C : ℕ} (hC : 0 < C) :
    Tendsto (fun n : ℕ ↦ Real.logb 2 ((n / C * C : ℕ) : ℝ) / Real.logb 2 (n : ℝ))
      atTop (nhds 1) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (((n / C * C : ℕ) : ℝ) / (n : ℝ)))
      atTop (nhds (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_div_mul_const hC)
  rw [Real.log_one] at hlog_div
  have hratio0 : Tendsto
      (fun n : ℕ ↦ Real.log (((n / C * C : ℕ) : ℝ) / (n : ℝ)) / Real.log (n : ℝ))
      atTop (nhds 0) :=
    hlog_div.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsum := tendsto_const_nhds (x := (1 : ℝ)).add hratio0
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * C)] with n hn
  have hn_gt2 : (2 : ℝ) < (n : ℝ) := by
    have : 2 < n := by omega
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hm_pos_nat : 0 < n / C := Nat.div_pos (by omega) hC
  have hmC_pos : (0 : ℝ) < ((n / C * C : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hm_pos_nat hC)
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    calc 0 < Real.log 2 := hlog2_pos
      _ < Real.log (n : ℝ) := Real.log_lt_log (by norm_num) hn_gt2
  rw [Real.logb, Real.logb, Real.log_div hmC_pos.ne' hn_pos.ne']
  field_simp [hlog2_pos.ne', hlog_pos.ne']
  ring

private lemma tendsto_markovAlpha_div_mul {k' : ℝ} (hk' : 0 < k') {C : ℕ} (hC : 0 < C) :
    Tendsto (fun n : ℕ ↦ markovAlpha k' (n / C * C) / markovAlpha k' n) atTop (nhds 1) := by
  have h1 := (tendsto_logb_div_mul_div_logb hC).div (tendsto_div_mul_const hC) one_ne_zero
  rw [div_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * C)] with n hn
  have hn_gt1 : 1 < n := by omega
  have hm_ge2 : 2 ≤ n / C := (Nat.le_div_iff_mul_le hC).mpr (by omega)
  have hmC_gt1 : 1 < n / C * C := by nlinarith [hm_ge2, hC]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmC0 : ((n / C * C : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogn0 : Real.logb 2 (n : ℝ) ≠ 0 :=
    (Real.logb_pos (by norm_num) (by exact_mod_cast hn_gt1)).ne'
  have hlogmC0 : Real.logb 2 ((n / C * C : ℕ) : ℝ) ≠ 0 :=
    (Real.logb_pos (by norm_num) (by exact_mod_cast hmC_gt1)).ne'
  dsimp only [Pi.div_apply]
  rw [markovAlpha_def, markovAlpha_def]
  field_simp [hn0, hmC0, hlogn0, hlogmC0, hk'.ne']

private lemma tendsto_blockInfectionProb_ratio {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) {C : ℕ} (hC : 0 < C) :
    Tendsto
      (fun n : ℕ ↦
        blockInfectionProb (markovStationaryQ (markovAlpha k' n) β) (markovAlpha k' n) C /
          blockInfectionProb (markovStationaryQ (markovAlpha k' (n / C * C)) β)
            (markovAlpha k' (n / C * C)) C)
      atTop (nhds 1) := by
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have hqc_div_α :
      Tendsto
        (fun n : ℕ ↦
          blockInfectionProb (markovStationaryQ (markovAlpha k' n) β) (markovAlpha k' n) C /
            markovAlpha k' n)
        atTop (nhds (1 / (β : ℝ) + ((C : ℝ) - 1))) := by
    have hinv := (tendsto_inv_mul_lemma2P1_lemma2P2_logb hk' hβ hC zero_lt_one).mul
      tendsto_lemma2P2_atTop
    simp only [one_div, div_one, mul_one] at hinv
    have hlim :
        Tendsto
          (fun n : ℕ ↦
            (C : ℝ) *
              ((lemma2P1 k' β C 1 n * lemma2P2 n * Real.logb 2 n)⁻¹ * lemma2P2 n) / k')
          atTop (nhds ((C : ℝ) * (k' + (k' / (β : ℝ) - k') / (C : ℝ)) / k')) :=
      (hinv.const_mul (C : ℝ)).div_const k'
    have hconst_eq :
        (C : ℝ) * (k' + (k' / (β : ℝ) - k') / (C : ℝ)) / k' = 1 / (β : ℝ) + ((C : ℝ) - 1) := by
      field_simp [hk'.ne', hβ.ne', hC_pos.ne']
      ring
    rw [hconst_eq] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 1, markovAlpha_lt_one_eventually k'] with n hn hα1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogb_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hn)
    have hp2_pos : 0 < lemma2P2 n := lemma2P2_pos_of_lt hn
    have hα_pos : 0 < markovAlpha k' n := markovAlpha_pos_of_lt hk' hn
    have hq_pos : 0 < markovStationaryQ (markovAlpha k' n) β :=
      markovStationaryQ_pos hα_pos hβ.le
    have hqc_pos :
        0 < blockInfectionProb
          (markovStationaryQ (markovAlpha k' n) β) (markovAlpha k' n) C :=
      blockInfectionProb_pos hq_pos.le (markovStationaryQ_lt_one hα_pos.le hβ) hα_pos.le
        hα1.le (Or.inl hq_pos)
    rw [lemma2P1_def, markovAlpha_def]
    field_simp [hn_pos.ne', hlogb_pos.ne', hp2_pos.ne', hC_pos.ne', hqc_pos.ne', hk'.ne']
  have hmulC : Tendsto (fun n : ℕ ↦ n / C * C) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b ↦ ⟨(b + 1) * C, fun n hn ↦ ?_⟩
    have hdiv : b + 1 ≤ n / C := (Nat.le_div_iff_mul_le hC).mpr hn
    nlinarith
  have hqc_div_α_mul := hqc_div_α.comp hmulC
  have hC1_nn : 0 ≤ (C : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hC)
  have hL_pos : 0 < 1 / (β : ℝ) + ((C : ℝ) - 1) := by positivity
  have hquot := (hqc_div_α.div hqc_div_α_mul hL_pos.ne').div
    (tendsto_markovAlpha_div_mul hk' hC) one_ne_zero
  rw [div_self hL_pos.ne', div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * C), markovAlpha_lt_one_eventually k',
    hmulC.eventually (markovAlpha_lt_one_eventually k')] with n hn hα1 hα2_1
  have hn_gt1 : 1 < n := by omega
  have hm_ge2 : 2 ≤ n / C := (Nat.le_div_iff_mul_le hC).mpr (by omega)
  have hmC_gt1 : 1 < n / C * C := by nlinarith [hm_ge2, hC]
  have hα1_pos := markovAlpha_pos_of_lt hk' hn_gt1
  have hα2_pos := markovAlpha_pos_of_lt hk' hmC_gt1
  have hq2_pos := markovStationaryQ_pos hα2_pos hβ.le
  have hqc2_pos :
      0 < blockInfectionProb (markovStationaryQ (markovAlpha k' (n / C * C)) β)
        (markovAlpha k' (n / C * C)) C :=
    blockInfectionProb_pos hq2_pos.le (markovStationaryQ_lt_one hα2_pos.le hβ) hα2_pos.le
      hα2_1.le (Or.inl hq2_pos)
  dsimp only [Pi.div_apply, Function.comp_def]
  field_simp [hα1_pos.ne', hα2_pos.ne', hqc2_pos.ne']

end AchievabilityHelpers

/-! ### Parameter schedules and asymptotic vanishing of the four error terms -/

section FiniteBlockSchedules

private def achDenom (k' : ℝ) (β : unitInterval) (n : ℕ) : ℝ :=
  (n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n

private def achT₁ (k' : ℝ) (β : unitInterval) (τ : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (τ * achDenom k' β n)

private def achT₂ (n : ℕ) : ℕ :=
  Nat.ceil ((Real.log (n : ℝ)) ^ (3 / 2 : ℝ))

private def achT (k' : ℝ) (β : unitInterval) (τ : ℝ) (n : ℕ) : ℕ :=
  achT₁ k' β τ n + achT₂ n

private def achP₁ (k' : ℝ) (β : unitInterval) (C : ℕ) (ν : ℝ) (n : ℕ) : unitInterval :=
  let raw := lemma2P1 k' β C ν (n / C * C)
  if h : 0 < raw ∧ raw < 1 then ⟨raw, h.1.le, h.2.le⟩ else ⟨1 / 2, by norm_num, by norm_num⟩

private def achQcStat (k' : ℝ) (β : unitInterval) (C : ℕ) (n : ℕ) : ℝ :=
  blockInfectionProb (markovStationaryQ (markovAlpha k' n) β) (markovAlpha k' n) C

private def achKBlk (k' : ℝ) (β : unitInterval) (C : ℕ) (η : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil ((1 + η) * (((n / C : ℕ) : ℝ) * achQcStat k' β C n))

private def achD (k' : ℝ) (β : unitInterval) (C : ℕ) (η : ℝ) (n : ℕ) : ℕ :=
  C * achKBlk k' β C η n + C

private def achP₂' (k' : ℝ) (β : unitInterval) (C : ℕ) (η : ℝ) (n : ℕ) : unitInterval :=
  ⟨1 / ((achD k' β C η n : ℝ) + 1), by positivity, by
    have : (0 : ℝ) ≤ (achD k' β C η n : ℝ) := Nat.cast_nonneg _
    rw [div_le_one (by linarith)]
    linarith⟩

private lemma achP₁_pos (k' : ℝ) (β : unitInterval) (C : ℕ) (ν : ℝ) (n : ℕ) :
    0 < (achP₁ k' β C ν n : ℝ) := by
  dsimp only [achP₁]; split_ifs with h
  · exact h.1
  · norm_num

private lemma achP₁_lt_one (k' : ℝ) (β : unitInterval) (C : ℕ) (ν : ℝ) (n : ℕ) :
    (achP₁ k' β C ν n : ℝ) < 1 := by
  dsimp only [achP₁]; split_ifs with h
  · exact h.2
  · norm_num

private lemma tendsto_mul_const_atTop {C : ℕ} (hC : 0 < C) :
    Tendsto (fun n : ℕ ↦ n / C * C) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b ↦ ⟨(b + 1) * C, fun n hn ↦ ?_⟩
  have hdiv : b + 1 ≤ n / C := (Nat.le_div_iff_mul_le hC).mpr hn
  nlinarith

private lemma achP₁_eq_eventually {k' : ℝ} (hk' : 0 < k') {β : unitInterval} (hβ : 0 < (β : ℝ))
    {C : ℕ} (hC : 0 < C) {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ n : ℕ in atTop, (achP₁ k' β C ν n : ℝ) = lemma2P1 k' β C ν (n / C * C) := by
  filter_upwards [(tendsto_mul_const_atTop hC).eventually
    (tendsto_lemma2P1_pos_and_lt_one hk' hβ hC hν).1] with n h
  dsimp only [achP₁]
  rw [dite_eq_left h]

private lemma achDenom_pos {k' : ℝ} (hk' : 0 < k') {β : unitInterval} (hβ : 0 < (β : ℝ))
    {n : ℕ} (hn : 1 < n) : 0 < achDenom k' β n := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogb : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hn)
  have hq : 0 < markovAsymptoticQ (k' / (β : ℝ)) n :=
    markovAsymptoticQ_pos_of_lt (div_pos hk' hβ) hn
  dsimp only [achDenom]; positivity

private lemma achDenom_nonneg {k' : ℝ} (hk' : 0 < k') {β : unitInterval} (hβ : 0 < (β : ℝ))
    (n : ℕ) : 0 ≤ achDenom k' β n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [achDenom]
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn1
    · subst h1; simp [achDenom]
    · exact (achDenom_pos hk' hβ hn1).le

private lemma tendsto_achDenom_atTop {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) : Tendsto (achDenom k' β) atTop atTop := by
  refine (Tendsto.const_mul_atTop (div_pos hk' hβ)
    (tendsto_logb_two_natCast.atTop_mul_atTop₀ tendsto_logb_two_natCast)).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [achDenom]; rw [markovAsymptoticQ_def]; field_simp [hn0]

private lemma tendsto_achT₁_div_denom {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n : ℕ ↦ (achT₁ k' β τ n : ℝ) / achDenom k' β n) atTop (nhds τ) := by
  have hup : Tendsto (fun n : ℕ ↦ τ + 1 / achDenom k' β n) atTop (nhds (τ + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_achDenom_atTop hk' hβ))
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hd_pos := achDenom_pos hk' hβ hn
    rw [le_div_iff₀ hd_pos]
    exact Nat.le_ceil _
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hd_pos := achDenom_pos hk' hβ hn
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hτ.le hd_pos.le)
    rw [div_le_iff₀ hd_pos, add_mul, div_mul_cancel₀ _ hd_pos.ne']
    dsimp only [achT₁]
    linarith

private lemma tendsto_achT₂_div_denom {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) :
    Tendsto (fun n : ℕ ↦ (achT₂ n : ℝ) / achDenom k' β n) atTop (nhds 0) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_sub :
      Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / (Real.log (n : ℝ)) ^ 2)
        atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    refine (h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    dsimp only [Function.comp_def]
    rw [← Real.rpow_natCast (Real.log (n : ℝ)) 2, ← Real.rpow_sub hlog_pos]
    norm_num
  have hub : Tendsto
      (fun n : ℕ ↦ ((β : ℝ) * (Real.log 2) ^ 2 / k') *
        ((Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / (Real.log (n : ℝ)) ^ 2) + 1 / achDenom k' β n)
      atTop (nhds (((β : ℝ) * (Real.log 2) ^ 2 / k') * 0 + 0)) :=
    (hlog_sub.const_mul _).add (tendsto_const_nhds.div_atTop (tendsto_achDenom_atTop hk' hβ))
  simp only [mul_zero, add_zero] at hub
  refine squeeze_zero' (Eventually.of_forall fun n ↦
    div_nonneg (Nat.cast_nonneg _) (achDenom_nonneg hk' hβ n)) ?_ hub
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos := achDenom_pos hk' hβ hn
  have hceil : (achT₂ n : ℝ) ≤ (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hn.le)) _)).le
  have hdenom_eq :
      achDenom k' β n = (k' / ((β : ℝ) * (Real.log 2) ^ 2)) * (Real.log (n : ℝ)) ^ 2 := by
    dsimp only [achDenom]; rw [markovAsymptoticQ_def, Real.logb]; field_simp [hn_pos.ne']
  calc
    (achT₂ n : ℝ) / achDenom k' β n ≤ ((Real.log (n : ℝ)) ^ (3 / 2 : ℝ) + 1) / achDenom k' β n :=
      div_le_div_of_nonneg_right hceil hd_pos.le
    _ = ((β : ℝ) * (Real.log 2) ^ 2 / k') *
          ((Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / (Real.log (n : ℝ)) ^ 2) + 1 / achDenom k' β n := by
      rw [add_div, hdenom_eq]
      field_simp [hk'.ne', hβ.ne', hlog2_pos.ne']

private lemma tendsto_achT_rate {k' : ℝ} (hk' : 0 < k') {β : unitInterval} (hβ : 0 < (β : ℝ))
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n : ℕ ↦ (achT k' β τ n : ℝ) / achDenom k' β n) atTop (nhds τ) := by
  have hsum := (tendsto_achT₁_div_denom hk' hβ hτ).add (tendsto_achT₂_div_denom hk' hβ)
  rw [add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  dsimp only [achT]
  rw [Nat.cast_add, add_div]

private lemma tendsto_achP₁_logb {k' : ℝ} (hk' : 0 < k') {β : unitInterval} (hβ : 0 < (β : ℝ))
    {C : ℕ} (hC : 0 < C) {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun n : ℕ ↦ (achP₁ k' β C ν n : ℝ) * Real.logb 2 (n : ℝ))
      atTop (nhds (ν / (k' + (k' / (β : ℝ) - k') / (C : ℝ)))) := by
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have hL_pos : 0 < k' + (k' / (β : ℝ) - k') / (C : ℝ) := by
    have hk_ge : k' ≤ k' / (β : ℝ) := (le_div_iff₀ hβ).mpr (mul_le_of_le_one_right hk'.le β.2.2)
    have h2 : 0 ≤ (k' / (β : ℝ) - k') / (C : ℝ) := div_nonneg (sub_nonneg.mpr hk_ge) hC_pos.le
    linarith
  have hinv := tendsto_inv_mul_lemma2P1_lemma2P2_logb hk' hβ hC hν
  have hLν_ne : (k' + (k' / (β : ℝ) - k') / (C : ℝ)) / ν ≠ 0 := (div_pos hL_pos hν).ne'
  have hmulC_top := tendsto_mul_const_atTop hC
  have hmulC_lim := (hinv.inv₀ hLν_ne).comp hmulC_top
  simp only [one_div, inv_div] at hmulC_lim
  have hprod := (hmulC_lim.div (tendsto_logb_div_mul_div_logb hC) one_ne_zero).div
    (tendsto_lemma2P2_atTop.comp hmulC_top) one_ne_zero
  rw [div_one, div_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * C), achP₁_eq_eventually hk' hβ hC hν,
    hmulC_top.eventually (eventually_gt_atTop 1)] with n hn hp1 hmC_gt1
  have hlogn_ne : Real.logb 2 (n : ℝ) ≠ 0 :=
    (Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))).ne'
  have hlogmC_ne : Real.logb 2 ((n / C * C : ℕ) : ℝ) ≠ 0 :=
    (Real.logb_pos (by norm_num) (by exact_mod_cast hmC_gt1)).ne'
  have hp2_ne : lemma2P2 (n / C * C) ≠ 0 := (lemma2P2_pos_of_lt hmC_gt1).ne'
  dsimp only [Pi.div_apply, Function.comp_def] at hp1 ⊢
  rw [hp1, inv_inv]
  field_simp [hlogn_ne, hlogmC_ne, hp2_ne]

private lemma tendsto_achMeanBlk_atTop {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) {C : ℕ} (hC : 0 < C) :
    Tendsto (fun n : ℕ ↦ ((n / C : ℕ) : ℝ) * achQcStat k' β C n) atTop atTop := by
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have hbase :
      Tendsto (fun n : ℕ ↦ (1 / (C : ℝ)) * ((n : ℝ) * markovStationaryQ (markovAlpha k' n) β))
        atTop atTop := by
    refine ((tendsto_const_nhds (x := 1 / (C : ℝ)).mul
        (tendsto_markovStationaryQ_div_markovAsymptoticQ hk'.ne' hβ)).pos_mul_atTop
      (by positivity)
      (Tendsto.const_mul_atTop (div_pos hk' hβ) tendsto_logb_two_natCast)).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog0 : Real.logb 2 (n : ℝ) ≠ 0 :=
      (Real.logb_pos (by norm_num) (by exact_mod_cast hn)).ne'
    rw [markovAsymptoticQ_def]
    field_simp [hn0, hlog0, hk'.ne', hβ.ne']
  have hsub_lim :
      Tendsto (fun n : ℕ ↦ (1 / (C : ℝ)) * ((n : ℝ) * markovStationaryQ (markovAlpha k' n) β) - 1)
        atTop atTop := tendsto_atTop_add_const_right atTop (-1) hbase
  refine tendsto_atTop_mono' atTop ?_ hsub_lim
  filter_upwards [eventually_gt_atTop 1, coe_markovAlphaUnit_eq_eventually hk',
    (tendsto_markovAlpha_atTop k').eventually_lt_const (sub_pos.2 hβ1)] with n hn hunit hαβ
  have hα0 : 0 ≤ markovAlpha k' n := markovAlpha_nonneg hk'.le n
  have hα1 : markovAlpha k' n ≤ 1 := by rw [← hunit]; exact (markovAlphaUnit k' n).2.2
  have hq0 : 0 ≤ markovStationaryQ (markovAlpha k' n) β := markovStationaryQ_nonneg hα0 hβ.le
  have hq1 : markovStationaryQ (markovAlpha k' n) β ≤ 1 := (markovStationaryQ_lt_one hα0 hβ).le
  have hq_le_qc : markovStationaryQ (markovAlpha k' n) β ≤ achQcStat k' β C n := by
    dsimp only [achQcStat]; rw [blockInfectionProb_def]
    have hpow : (1 - markovAlpha k' n) ^ (C - 1) ≤ 1 :=
      pow_le_one₀ (sub_nonneg.2 hα1) (by linarith)
    nlinarith [sub_nonneg.2 hq1]
  have hlt : n < n / C * C + C := Nat.lt_div_mul_add hC
  have hlt_real : (n : ℝ) < ((n / C : ℕ) : ℝ) * (C : ℝ) + (C : ℝ) := by exact_mod_cast hlt
  have hm_ge : (n : ℝ) / (C : ℝ) - 1 ≤ ((n / C : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hC_pos]; linarith
  calc
    (1 / (C : ℝ)) * ((n : ℝ) * markovStationaryQ (markovAlpha k' n) β) - 1
      ≤ ((n : ℝ) / (C : ℝ) - 1) * markovStationaryQ (markovAlpha k' n) β := by
          have : 1 * markovStationaryQ (markovAlpha k' n) β ≤ 1 := by linarith
          nlinarith [show (1 / (C : ℝ)) * ((n : ℝ) * markovStationaryQ (markovAlpha k' n) β) =
            ((n : ℝ) / (C : ℝ)) * markovStationaryQ (markovAlpha k' n) β by ring]
    _ ≤ ((n / C : ℕ) : ℝ) * achQcStat k' β C n := mul_le_mul hm_ge hq_le_qc hq0 (Nat.cast_nonneg _)

private lemma tendsto_achTerm1_overflow {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) {C : ℕ} (hC : 0 < C) {η : ℝ} (hη : 0 < η) :
    Tendsto
      (fun n : ℕ ↦
        ((markovInfectionPMF k' β hβ n).toMeasure).real
          {u : Fin n → Bool | achKBlk k' β C η n < infectedBlockCount (n / C) C
            (fun j ↦ u ⟨j.1, lt_of_lt_of_le j.2 (Nat.div_mul_le_self n C)⟩)})
      atTop (nhds 0) := by
  have hmean_top := tendsto_achMeanBlk_atTop hk' hβ hβ1 hC
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using tendsto_const_nhds.div_atTop hmean_top :
      Tendsto (fun n : ℕ ↦ ((3 + 2 / (β : ℝ)) / η ^ 2) / (((n / C : ℕ) : ℝ) * achQcStat k' β C n))
        atTop (nhds 0))
  filter_upwards [eventually_gt_atTop (2 * C), coe_markovAlphaUnit_eq_eventually hk',
    (tendsto_markovAlpha_atTop k').eventually_lt_const (sub_pos.2 hβ1)] with n hn hunit hαβ
  have hm_pos : 0 < n / C := Nat.div_pos (by omega) hC
  have hα_pos : 0 < markovAlpha k' n := markovAlpha_pos_of_lt hk' (by omega)
  have hq_pos : 0 < markovStationaryQ (markovAlpha k' n) β := markovStationaryQ_pos hα_pos hβ.le
  have hqc_pos : 0 < achQcStat k' β C n :=
    blockInfectionProb_pos hq_pos.le (markovStationaryQ_lt_one hα_pos.le hβ) hα_pos.le
      (by linarith [hβ]) (Or.inl hq_pos)
  have hmean_pos : 0 < ((n / C : ℕ) : ℝ) * achQcStat k' β C n :=
    mul_pos (Nat.cast_pos.mpr hm_pos) hqc_pos
  let αu := markovAlphaUnit k' n
  let μ₀ := ProbabilityTheory.twoStateStatPMF αu β (add_pos_of_nonneg_of_pos αu.2.1 hβ)
  let trunc : (Fin n → Bool) → Fin (n / C * C) → Bool :=
    fun u j ↦ u ⟨j.1, lt_of_lt_of_le j.2 (Nat.div_mul_le_self n C)⟩
  have hmeas_eq : ((markovInfectionPMF k' β hβ n).map trunc).toMeasure =
      (ProbabilityTheory.twoStatePrefixPMF αu β μ₀ (n / C * C)).toMeasure := by
    rw [← PMF.toMeasure_map trunc _ Measurable.of_discrete, toMeasure_markovInfectionPMF,
      Measure.map_map Measurable.of_discrete
        (measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.1),
      ProbabilityTheory.toMeasure_twoStatePrefixPMF]
    rfl
  have hev_eq :
      ((markovInfectionPMF k' β hβ n).toMeasure).real
        {u : Fin n → Bool | achKBlk k' β C η n < infectedBlockCount (n / C) C (trunc u)} =
      ((ProbabilityTheory.twoStatePrefixPMF αu β μ₀ (n / C * C)).toMeasure).real
        {w : Fin (n / C * C) → Bool |
          (achKBlk k' β C η n : ℝ) < (infectedBlockCount (n / C) C w : ℝ)} := by
    have hpre :
        {u : Fin n → Bool | achKBlk k' β C η n < infectedBlockCount (n / C) C (trunc u)} =
        trunc ⁻¹' {w : Fin (n / C * C) → Bool |
          (achKBlk k' β C η n : ℝ) < (infectedBlockCount (n / C) C w : ℝ)} := by
      ext u; simp [Nat.cast_lt]
    rw [hpre, Measure.real, Measure.real,
      ← PMF.toMeasure_map_apply trunc _ _ Measurable.of_discrete MeasurableSet.of_discrete,
      hmeas_eq]
  have hsub_set :
      {w : Fin (n / C * C) → Bool |
        (achKBlk k' β C η n : ℝ) < (infectedBlockCount (n / C) C w : ℝ)} ⊆
      {w : Fin (n / C * C) → Bool |
        η * (((n / C : ℕ) : ℝ) * achQcStat k' β C n) ≤
          |(infectedBlockCount (n / C) C w : ℝ) - ((n / C : ℕ) : ℝ) * achQcStat k' β C n|} := by
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw ⊢
    have hK_ge : (1 + η) * (((n / C : ℕ) : ℝ) * achQcStat k' β C n) ≤ (achKBlk k' β C η n : ℝ) :=
      Nat.le_ceil _
    exact (show η * (((n / C : ℕ) : ℝ) * achQcStat k' β C n) ≤
        (infectedBlockCount (n / C) C w : ℝ) -
          ((n / C : ℕ) : ℝ) * achQcStat k' β C n by linarith).trans
      (le_abs_self _)
  have hvar := sum_toReal_infectedBlockCount_sub_sq_le αu β
    (add_pos_of_nonneg_of_pos αu.2.1 hβ) (by rw [hunit]; linarith) hβ (n / C) hC
  have hqc_eq :
      blockInfectionProb (ProbabilityTheory.twoStateStatProb αu β) (αu : ℝ) C =
        achQcStat k' β C n := by
    dsimp only [achQcStat]; rw [hunit, markovStationaryQ_eq_twoStateStatProb]
  rw [hqc_eq] at hvar
  rw [hev_eq]
  calc
    ((ProbabilityTheory.twoStatePrefixPMF αu β μ₀ (n / C * C)).toMeasure).real
        {w | (achKBlk k' β C η n : ℝ) < (infectedBlockCount (n / C) C w : ℝ)}
      ≤ ((ProbabilityTheory.twoStatePrefixPMF αu β μ₀ (n / C * C)).toMeasure).real
          {w | η * (((n / C : ℕ) : ℝ) * achQcStat k' β C n) ≤
            |(infectedBlockCount (n / C) C w : ℝ) - ((n / C : ℕ) : ℝ) * achQcStat k' β C n|} :=
          measureReal_mono hsub_set
    _ ≤ (∑ w : Fin (n / C * C) → Bool,
          (ProbabilityTheory.twoStatePrefixPMF αu β μ₀ (n / C * C) w).toReal *
            ((infectedBlockCount (n / C) C w : ℝ) - ((n / C : ℕ) : ℝ) * achQcStat k' β C n) ^ 2) /
          (η * (((n / C : ℕ) : ℝ) * achQcStat k' β C n)) ^ 2 :=
          pmf_real_abs_sub_ge_le _ _ _ _ (mul_pos hη hmean_pos)
    _ ≤ ((3 + 2 / (β : ℝ)) * ((n / C : ℕ) : ℝ) * achQcStat k' β C n) /
          (η * (((n / C : ℕ) : ℝ) * achQcStat k' β C n)) ^ 2 :=
          div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ = ((3 + 2 / (β : ℝ)) / η ^ 2) / (((n / C : ℕ) : ℝ) * achQcStat k' β C n) := by
          field_simp [hmean_pos.ne', hη.ne']

private lemma tendsto_achTerm2_phase1FN {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) {C : ℕ} (hC : 0 < C) {ν τ ε : ℝ} (hν : 0 < ν) (hτ : 0 < τ)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto
      (fun n : ℕ ↦
        (∑ u : Fin n → Bool,
            (markovInfectionPMF k' β hβ n u).toReal * (InformationTheory.defectiveCount u : ℝ)) *
          Real.exp (-(achT₁ k' β τ n : ℝ) *
            InformationTheory.binaryKLDiv ((achP₁ k' β C ν n : ℝ) * (1 - ε))
              (achP₁ k' β C ν n : ℝ)))
      atTop (nhds 0) := by
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_pos : 0 < k' + (k' / (β : ℝ) - k') / (C : ℝ) := by
    have hk_ge : k' ≤ k' / (β : ℝ) := (le_div_iff₀ hβ).mpr (mul_le_of_le_one_right hk'.le β.2.2)
    have h2 : 0 ≤ (k' / (β : ℝ) - k') / (C : ℝ) := div_nonneg (sub_nonneg.mpr hk_ge) hC_pos.le
    linarith
  have hp₁_logb_lim := tendsto_achP₁_logb hk' hβ hC hν
  have hp₁_logb_pos : 0 < ν / (k' + (k' / (β : ℝ) - k') / (C : ℝ)) := div_pos hν hL_pos
  let c₀ : ℝ :=
    (τ * (k' / (β : ℝ)) * ε ^ 2 / (2 * Real.log 2)) *
      (ν / (k' + (k' / (β : ℝ) - k') / (C : ℝ)))
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hconst_lim :
      Tendsto
        (fun n : ℕ ↦ (k' / ((β : ℝ) * Real.log 2)) * (Real.log (n : ℝ) / (n : ℝ) ^ (c₀ / 2)))
        atTop (nhds 0) := by
    simpa using
      ((isLittleO_log_rpow_atTop (by positivity : 0 < c₀ / 2)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul (k' / ((β : ℝ) * Real.log 2))
  refine squeeze_zero' ?_ ?_ hconst_lim
  · filter_upwards with n
    refine mul_nonneg (Finset.sum_nonneg fun u _ ↦ ?_) (Real.exp_pos _).le
    exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop 1, coe_markovAlphaUnit_eq_eventually hk',
      hp₁_logb_lim (Ioi_mem_nhds (half_lt_self hp₁_logb_pos))] with n hn hunit hp₁_gt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hlogb_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by exact_mod_cast hn)
    have hα_pos : 0 < markovAlpha k' n := markovAlpha_pos_of_lt hk' hn
    have hsum_def :
        (∑ u : Fin n → Bool,
            (markovInfectionPMF k' β hβ n u).toReal * (InformationTheory.defectiveCount u : ℝ)) ≤
          (k' / (β : ℝ)) * Real.logb 2 (n : ℝ) := by
      have hα_nn : 0 ≤ k' * Real.logb 2 (n : ℝ) / (n : ℝ) := by
        simpa [markovAlpha_def] using hα_pos.le
      rw [markovInfectionPMF_def, sum_toReal_defectiveCount, hunit,
        ← markovStationaryQ_eq_twoStateStatProb, markovStationaryQ_def, markovAlpha_def]
      calc
        (n : ℝ) * (k' * Real.logb 2 (n : ℝ) / (n : ℝ) /
            (k' * Real.logb 2 (n : ℝ) / (n : ℝ) + (β : ℝ)))
          = (k' * Real.logb 2 (n : ℝ)) / (k' * Real.logb 2 (n : ℝ) / (n : ℝ) + (β : ℝ)) := by
              field_simp [hn_pos.ne']
        _ ≤ (k' * Real.logb 2 (n : ℝ)) / (β : ℝ) :=
              div_le_div_of_nonneg_left (mul_nonneg hk'.le hlogb_pos.le) hβ
                (le_add_of_nonneg_left hα_nn)
        _ = (k' / (β : ℝ)) * Real.logb 2 (n : ℝ) := by ring
    have hkl := binaryKLDiv_sub_mul_ge (achP₁_pos k' β C ν n)
      (achP₁_lt_one k' β C ν n) hε0.le hε1.le
    have hT₁_ge : τ * (k' / (β : ℝ)) * (Real.logb 2 (n : ℝ)) ^ 2 ≤ (achT₁ k' β τ n : ℝ) := by
      have h1 : τ * achDenom k' β n ≤ (achT₁ k' β τ n : ℝ) := Nat.le_ceil _
      have hd_eq : achDenom k' β n = (k' / (β : ℝ)) * (Real.logb 2 (n : ℝ)) ^ 2 := by
        dsimp only [achDenom]; rw [markovAsymptoticQ_def]; field_simp [hn_pos.ne']
      rwa [hd_eq, ← mul_assoc] at h1
    have hT₁_nn : 0 ≤ (achT₁ k' β τ n : ℝ) := Nat.cast_nonneg _
    have hp₁_nn : 0 ≤ (achP₁ k' β C ν n : ℝ) := (achP₁_pos k' β C ν n).le
    have hTp_ge :
        (c₀ / 2) * Real.log (n : ℝ) ≤
          (achT₁ k' β τ n : ℝ) * ((achP₁ k' β C ν n : ℝ) * ε ^ 2 / 2) := by
      have h1 :
          (τ * (k' / (β : ℝ)) * (Real.logb 2 (n : ℝ)) ^ 2) * ((achP₁ k' β C ν n : ℝ) * ε ^ 2 / 2) ≤
            (achT₁ k' β τ n : ℝ) * ((achP₁ k' β C ν n : ℝ) * ε ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hT₁_ge (by positivity)
      have h2 :
          (c₀ / 2) * Real.log (n : ℝ) ≤
            (τ * (k' / (β : ℝ)) * (Real.logb 2 (n : ℝ)) ^ 2) *
              ((achP₁ k' β C ν n : ℝ) * ε ^ 2 / 2) := by
        have hid :
            (τ * (k' / (β : ℝ)) * (Real.logb 2 (n : ℝ)) ^ 2) *
                ((achP₁ k' β C ν n : ℝ) * ε ^ 2 / 2) =
              ((τ * (k' / (β : ℝ)) * ε ^ 2 / (2 * Real.log 2)) *
                ((achP₁ k' β C ν n : ℝ) * Real.logb 2 (n : ℝ))) * Real.log (n : ℝ) := by
          rw [Real.logb]; field_simp [hlog2_pos.ne']
        rw [hid]
        refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
        dsimp only [c₀]
        have hpref : 0 ≤ τ * (k' / (β : ℝ)) * ε ^ 2 / (2 * Real.log 2) := by positivity
        calc
          (τ * (k' / (β : ℝ)) * ε ^ 2 / (2 * Real.log 2)) *
              (ν / (k' + (k' / (β : ℝ) - k') / (C : ℝ))) / 2
            = (τ * (k' / (β : ℝ)) * ε ^ 2 / (2 * Real.log 2)) *
                ((ν / (k' + (k' / (β : ℝ) - k') / (C : ℝ))) / 2) := by ring
          _ ≤ (τ * (k' / (β : ℝ)) * ε ^ 2 / (2 * Real.log 2)) *
                ((achP₁ k' β C ν n : ℝ) * Real.logb 2 (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hp₁_gt.le hpref
      exact h2.trans h1
    have hexp_le :
        Real.exp (-(achT₁ k' β τ n : ℝ) *
          InformationTheory.binaryKLDiv ((achP₁ k' β C ν n : ℝ) * (1 - ε))
            (achP₁ k' β C ν n : ℝ)) ≤
        (n : ℝ) ^ (-(c₀ / 2)) := by
      have hkl_mul :
          (achT₁ k' β τ n : ℝ) * ((achP₁ k' β C ν n : ℝ) * ε ^ 2 / 2) ≤
            (achT₁ k' β τ n : ℝ) *
              InformationTheory.binaryKLDiv ((achP₁ k' β C ν n : ℝ) * (1 - ε))
                (achP₁ k' β C ν n : ℝ) :=
        mul_le_mul_of_nonneg_left hkl hT₁_nn
      calc
        Real.exp (-(achT₁ k' β τ n : ℝ) *
            InformationTheory.binaryKLDiv ((achP₁ k' β C ν n : ℝ) * (1 - ε))
              (achP₁ k' β C ν n : ℝ))
          ≤ Real.exp (-((achT₁ k' β τ n : ℝ) * ((achP₁ k' β C ν n : ℝ) * ε ^ 2 / 2))) :=
              Real.exp_le_exp.mpr (by linarith)
        _ ≤ Real.exp (-(c₀ / 2) * Real.log (n : ℝ)) :=
              Real.exp_le_exp.mpr (by linarith)
        _ = (n : ℝ) ^ (-(c₀ / 2)) := by
              rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
    calc
      (∑ u : Fin n → Bool,
          (markovInfectionPMF k' β hβ n u).toReal * (InformationTheory.defectiveCount u : ℝ)) *
        Real.exp (-(achT₁ k' β τ n : ℝ) *
          InformationTheory.binaryKLDiv ((achP₁ k' β C ν n : ℝ) * (1 - ε))
            (achP₁ k' β C ν n : ℝ))
        ≤ ((k' / (β : ℝ)) * Real.logb 2 (n : ℝ)) * (n : ℝ) ^ (-(c₀ / 2)) :=
          mul_le_mul hsum_def hexp_le (Real.exp_pos _).le (by positivity)
      _ = (k' / ((β : ℝ) * Real.log 2)) * (Real.log (n : ℝ) / (n : ℝ) ^ (c₀ / 2)) := by
          rw [Real.logb, Real.rpow_neg hn_pos.le, div_eq_mul_inv]; ring

private lemma tendsto_achTerm3_phase1FP {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) {C : ℕ} (hC : 0 < C) {ν ν' τ ε η : ℝ} (hν : 0 < ν)
    (hν'_gt : (1 + η) * ν < ν') (hη : 0 < η) (hε1 : ε < 1)
    (hν'_spec : Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ)) <
      τ * (1 - ε) * (-ν * Real.log (1 - Real.exp (-ν')))) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * (1 - (1 - (achP₁ k' β C ν n : ℝ)) ^ achKBlk k' β C η n) ^
          ((achP₁ k' β C ν n : ℝ) * (1 - ε) * (achT₁ k' β τ n : ℝ)))
      atTop (nhds 0) := by
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβC_pos : 0 < (β : ℝ) + (1 - (β : ℝ)) / (C : ℝ) := by
    have h1β : 0 ≤ 1 - (β : ℝ) := sub_nonneg.mpr β.2.2
    positivity
  have hν'_pos : ν < ν' := by nlinarith
  have h1mexp'_pos : 0 < 1 - Real.exp (-ν') :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hν.trans hν'_pos)))
  have h1mexp'_lt1 : 1 - Real.exp (-ν') < 1 := sub_lt_self 1 (Real.exp_pos (-ν'))
  have hp₁_mqc_lim :
      Tendsto (fun n : ℕ ↦ (achP₁ k' β C ν n : ℝ) * (((n / C : ℕ) : ℝ) * achQcStat k' β C n))
        atTop (nhds ν) := by
    have hprod := (tendsto_blockInfectionProb_ratio hk' hβ hC).const_mul ν
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (2 * C), achP₁_eq_eventually hk' hβ hC hν,
      (tendsto_mul_const_atTop hC).eventually
        (tendsto_lemma2P1_pos_and_lt_one hk' hβ hC hν).1] with n hn hp1 hp1_mul
    have hm_pos : 0 < n / C := Nat.div_pos (by omega) hC
    have hm_ne : ((n / C : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hqc_mul_ne :
        blockInfectionProb (markovStationaryQ (markovAlpha k' (n / C * C)) β)
          (markovAlpha k' (n / C * C)) C ≠ 0 := by
      intro h0; simp [lemma2P1_def, h0] at hp1_mul
    dsimp only [Function.comp_def, achQcStat] at hp1 ⊢
    rw [hp1, lemma2P1_def, Nat.cast_mul]
    field_simp [hm_ne, hC_pos.ne', hqc_mul_ne]
  have hp₁_zero : Tendsto (fun n : ℕ ↦ (achP₁ k' β C ν n : ℝ)) atTop (nhds 0) := by
    refine ((tendsto_lemma2P1_pos_and_lt_one hk' hβ hC hν).2.comp
      (tendsto_mul_const_atTop hC)).congr' ?_
    filter_upwards [achP₁_eq_eventually hk' hβ hC hν] with n hp1
    exact hp1.symm
  have h1mp₁_lim : Tendsto (fun n : ℕ ↦ 1 - (achP₁ k' β C ν n : ℝ)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hp₁_zero
  have hp₁_K_le :
      ∀ᶠ n : ℕ in atTop,
        ((achP₁ k' β C ν n : ℝ) * (achKBlk k' β C η n : ℝ)) /
          (1 - (achP₁ k' β C ν n : ℝ)) ≤ ν' := by
    have hnum_lim :
        Tendsto
          (fun n : ℕ ↦
            (1 + η) * ((achP₁ k' β C ν n : ℝ) * (((n / C : ℕ) : ℝ) * achQcStat k' β C n)) +
              (achP₁ k' β C ν n : ℝ))
          atTop (nhds ((1 + η) * ν)) := by
      simpa using (hp₁_mqc_lim.const_mul (1 + η)).add hp₁_zero
    have hratio_lim :
        Tendsto
          (fun n : ℕ ↦
            ((1 + η) * ((achP₁ k' β C ν n : ℝ) * (((n / C : ℕ) : ℝ) * achQcStat k' β C n)) +
              (achP₁ k' β C ν n : ℝ)) / (1 - (achP₁ k' β C ν n : ℝ)))
          atTop (nhds ((1 + η) * ν)) := by
      have h := hnum_lim.div h1mp₁_lim one_ne_zero
      rw [div_one] at h
      exact h.congr fun _ ↦ rfl
    filter_upwards [hratio_lim (Iio_mem_nhds hν'_gt),
      eventually_gt_atTop 1, markovAlpha_lt_one_eventually k'] with n hn_lt hn hα1
    have h1p_pos : 0 < 1 - (achP₁ k' β C ν n : ℝ) := sub_pos.mpr (achP₁_lt_one k' β C ν n)
    have hα0 : 0 ≤ markovAlpha k' n := markovAlpha_nonneg hk'.le n
    have hq0 : 0 ≤ markovStationaryQ (markovAlpha k' n) β := markovStationaryQ_nonneg hα0 hβ.le
    have hqc_nn : 0 ≤ achQcStat k' β C n := blockInfectionProb_nonneg hq0 hα0 hα1.le C
    have hK_le :
        (achKBlk k' β C η n : ℝ) ≤ (1 + η) * (((n / C : ℕ) : ℝ) * achQcStat k' β C n) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (by linarith)
        (mul_nonneg (Nat.cast_nonneg _) hqc_nn))).le
    have hmul :
        (achP₁ k' β C ν n : ℝ) * (achKBlk k' β C η n : ℝ) ≤
          (1 + η) * ((achP₁ k' β C ν n : ℝ) * (((n / C : ℕ) : ℝ) * achQcStat k' β C n)) +
            (achP₁ k' β C ν n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hK_le (achP₁_pos k' β C ν n).le
      linarith
    exact (div_le_div_of_nonneg_right hmul h1p_pos.le).trans (le_of_lt hn_lt)
  let B' : ℝ :=
    1 + (ν / (k' + (k' / (β : ℝ) - k') / (C : ℝ))) *
      (τ * (k' / (β : ℝ)) * (1 - ε) * Real.log (1 - Real.exp (-ν')) / Real.log 2)
  have hB'_neg : B' < 0 := by
    dsimp only [B']
    have hL_alg :
        k' + (k' / (β : ℝ) - k') / (C : ℝ) =
          (k' / (β : ℝ)) * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ)) := by
      field_simp [hβ.ne', hC_pos.ne']
    have hB'_simp :
        1 + (ν / (k' + (k' / (β : ℝ) - k') / (C : ℝ))) *
            (τ * (k' / (β : ℝ)) * (1 - ε) * Real.log (1 - Real.exp (-ν')) / Real.log 2) =
          1 - τ * (1 - ε) * (-ν * Real.log (1 - Real.exp (-ν'))) /
            (Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ))) := by
      rw [hL_alg]
      field_simp [hk'.ne', hβ.ne', hβC_pos.ne', hlog2_pos.ne']
      ring
    rw [hB'_simp, sub_lt_zero]
    exact (one_lt_div (mul_pos hlog2_pos hβC_pos)).mpr (by linarith)
  have hbracket_lim :
      Tendsto
        (fun n : ℕ ↦
          1 + ((achP₁ k' β C ν n : ℝ) * Real.logb 2 (n : ℝ)) *
            (τ * (k' / (β : ℝ)) * (1 - ε) * Real.log (1 - Real.exp (-ν')) / Real.log 2))
        atTop (nhds B') :=
    tendsto_const_nhds.add ((tendsto_achP₁_logb hk' hβ hC hν).mul tendsto_const_nhds)
  have hlogn_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp_atBot :
      Tendsto
        (fun n : ℕ ↦
          Real.log (n : ℝ) +
            ((achP₁ k' β C ν n : ℝ) * Real.logb 2 (n : ℝ)) *
              (τ * (k' / (β : ℝ)) * (1 - ε) * Real.log (1 - Real.exp (-ν')) / Real.log 2) *
              Real.log (n : ℝ))
        atTop atBot := by
    have hmul := Tendsto.atTop_mul_neg hB'_neg hlogn_atTop hbracket_lim
    refine hmul.congr fun n ↦ ?_
    ring
  have hub_lim :
      Tendsto
        (fun n : ℕ ↦
          Real.exp (Real.log (n : ℝ) +
            ((achP₁ k' β C ν n : ℝ) * Real.logb 2 (n : ℝ)) *
              (τ * (k' / (β : ℝ)) * (1 - ε) * Real.log (1 - Real.exp (-ν')) / Real.log 2) *
              Real.log (n : ℝ)))
        atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hexp_atBot
  refine squeeze_zero' ?_ ?_ hub_lim
  · filter_upwards with n
    have hbase_nn : 0 ≤ 1 - (1 - (achP₁ k' β C ν n : ℝ)) ^ achKBlk k' β C η n :=
      sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (achP₁_lt_one k' β C ν n).le)
        (sub_le_self 1 (achP₁_pos k' β C ν n).le))
    exact mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg hbase_nn _)
  · filter_upwards [eventually_gt_atTop 1, hp₁_K_le] with n hn hp₁K
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1p_pos : 0 < 1 - (achP₁ k' β C ν n : ℝ) := sub_pos.mpr (achP₁_lt_one k' β C ν n)
    have hpow_ge : Real.exp (-ν') ≤ (1 - (achP₁ k' β C ν n : ℝ)) ^ achKBlk k' β C η n := by
      have hinv_log : -(achP₁ k' β C ν n : ℝ) / (1 - (achP₁ k' β C ν n : ℝ)) ≤
          Real.log (1 - (achP₁ k' β C ν n : ℝ)) := by
        have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1p_pos)
        rw [Real.log_inv] at hle
        have hid : (1 - (achP₁ k' β C ν n : ℝ))⁻¹ - 1 =
            (achP₁ k' β C ν n : ℝ) / (1 - (achP₁ k' β C ν n : ℝ)) := by
          field_simp [h1p_pos.ne']
          ring
        rw [neg_div]
        linarith
      have hmul_log :
          -((achP₁ k' β C ν n : ℝ) * (achKBlk k' β C η n : ℝ)) / (1 - (achP₁ k' β C ν n : ℝ)) ≤
            (achKBlk k' β C η n : ℝ) * Real.log (1 - (achP₁ k' β C ν n : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hinv_log (Nat.cast_nonneg (achKBlk k' β C η n))
        linarith [show (achKBlk k' β C η n : ℝ) *
            (-(achP₁ k' β C ν n : ℝ) / (1 - (achP₁ k' β C ν n : ℝ))) =
          -((achP₁ k' β C ν n : ℝ) * (achKBlk k' β C η n : ℝ)) / (1 - (achP₁ k' β C ν n : ℝ)) by
            ring]
      have hlog_ge : -ν' ≤ (achKBlk k' β C η n : ℝ) * Real.log (1 - (achP₁ k' β C ν n : ℝ)) := by
        have hneg : -ν' ≤
            -((achP₁ k' β C ν n : ℝ) * (achKBlk k' β C η n : ℝ)) /
              (1 - (achP₁ k' β C ν n : ℝ)) := by
          linarith [show -((achP₁ k' β C ν n : ℝ) * (achKBlk k' β C η n : ℝ)) /
              (1 - (achP₁ k' β C ν n : ℝ)) =
            -(((achP₁ k' β C ν n : ℝ) * (achKBlk k' β C η n : ℝ)) /
              (1 - (achP₁ k' β C ν n : ℝ))) by ring]
        exact hneg.trans hmul_log
      calc
        Real.exp (-ν') ≤
            Real.exp ((achKBlk k' β C η n : ℝ) * Real.log (1 - (achP₁ k' β C ν n : ℝ))) :=
          Real.exp_le_exp.mpr hlog_ge
        _ = (Real.exp (Real.log (1 - (achP₁ k' β C ν n : ℝ)))) ^ achKBlk k' β C η n := by
          rw [Real.exp_nat_mul]
        _ = (1 - (achP₁ k' β C ν n : ℝ)) ^ achKBlk k' β C η n := by
          rw [Real.exp_log h1p_pos]
    have hbase_nn : 0 ≤ 1 - (1 - (achP₁ k' β C ν n : ℝ)) ^ achKBlk k' β C η n :=
      sub_nonneg.mpr (pow_le_one₀ h1p_pos.le (sub_le_self 1 (achP₁_pos k' β C ν n).le))
    have hbase_le :
        1 - (1 - (achP₁ k' β C ν n : ℝ)) ^ achKBlk k' β C η n ≤ 1 - Real.exp (-ν') := by linarith
    have hexp_nn : 0 ≤ (achP₁ k' β C ν n : ℝ) * (1 - ε) * (achT₁ k' β τ n : ℝ) :=
      mul_nonneg (mul_nonneg (achP₁_pos k' β C ν n).le (sub_nonneg.mpr hε1.le)) (Nat.cast_nonneg _)
    have hT₁_ge : τ * (k' / (β : ℝ)) * (Real.logb 2 (n : ℝ)) ^ 2 ≤ (achT₁ k' β τ n : ℝ) := by
      have h1 : τ * achDenom k' β n ≤ (achT₁ k' β τ n : ℝ) := Nat.le_ceil _
      have hd_eq : achDenom k' β n = (k' / (β : ℝ)) * (Real.logb 2 (n : ℝ)) ^ 2 := by
        dsimp only [achDenom]; rw [markovAsymptoticQ_def]; field_simp [hn_pos.ne']
      rwa [hd_eq, ← mul_assoc] at h1
    have hlog_neg : Real.log (1 - Real.exp (-ν')) < 0 := Real.log_neg h1mexp'_pos h1mexp'_lt1
    have hprod_ge :
        ((achP₁ k' β C ν n : ℝ) * Real.logb 2 (n : ℝ)) *
            (τ * (k' / (β : ℝ)) * (1 - ε) / Real.log 2) * Real.log (n : ℝ) ≤
          (achP₁ k' β C ν n : ℝ) * (1 - ε) * (achT₁ k' β τ n : ℝ) := by
      have h1 :
          (achP₁ k' β C ν n : ℝ) * (1 - ε) * (τ * (k' / (β : ℝ)) * (Real.logb 2 (n : ℝ)) ^ 2) ≤
            (achP₁ k' β C ν n : ℝ) * (1 - ε) * (achT₁ k' β τ n : ℝ) :=
        mul_le_mul_of_nonneg_left hT₁_ge
          (mul_nonneg (achP₁_pos k' β C ν n).le (sub_nonneg.mpr hε1.le))
      have hid :
          ((achP₁ k' β C ν n : ℝ) * Real.logb 2 (n : ℝ)) *
              (τ * (k' / (β : ℝ)) * (1 - ε) / Real.log 2) * Real.log (n : ℝ) =
            (achP₁ k' β C ν n : ℝ) * (1 -
              ε) * (τ * (k' / (β : ℝ)) * (Real.logb 2 (n : ℝ)) ^ 2) := by
        rw [Real.logb]; field_simp [hlog2_pos.ne']
      rwa [hid]
    calc
      (n : ℝ) * (1 - (1 - (achP₁ k' β C ν n : ℝ)) ^ achKBlk k' β C η n) ^
          ((achP₁ k' β C ν n : ℝ) * (1 - ε) * (achT₁ k' β τ n : ℝ))
        ≤ (n : ℝ) * (1 - Real.exp (-ν')) ^
            ((achP₁ k' β C ν n : ℝ) * (1 - ε) * (achT₁ k' β τ n : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hbase_nn hbase_le hexp_nn) hn_pos.le
      _ = Real.exp (Real.log (n : ℝ) +
            (achP₁ k' β C ν n : ℝ) * (1 - ε) * (achT₁ k' β τ n : ℝ) *
              Real.log (1 - Real.exp (-ν'))) := by
            rw [Real.exp_add, Real.exp_log hn_pos, Real.rpow_def_of_pos h1mexp'_pos]
            congr 2; ring
      _ ≤ Real.exp (Real.log (n : ℝ) +
            ((achP₁ k' β C ν n : ℝ) * Real.logb 2 (n : ℝ)) *
              (τ * (k' / (β : ℝ)) * (1 - ε) * Real.log (1 - Real.exp (-ν')) / Real.log 2) *
              Real.log (n : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hmul := mul_le_mul_of_nonpos_right hprod_ge hlog_neg.le
            linarith [show ((achP₁ k' β C ν n : ℝ) * Real.logb 2 (n : ℝ)) *
                (τ * (k' / (β : ℝ)) * (1 - ε) / Real.log 2) * Real.log (n : ℝ) *
                Real.log (1 - Real.exp (-ν')) =
              ((achP₁ k' β C ν n : ℝ) * Real.logb 2 (n : ℝ)) *
                (τ * (k' / (β : ℝ)) * (1 - ε) * Real.log (1 - Real.exp (-ν')) / Real.log 2) *
                Real.log (n : ℝ) by ring]

private lemma eventually_achD_le_log {k' : ℝ} (hk' : 0 < k') {β : unitInterval} (hβ : 0 < (β : ℝ))
    {C : ℕ} (hC : 0 < C) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      (achD k' β C η n : ℝ) ≤
        ((1 + η) * (k' / (β : ℝ) + (C : ℝ) * k') / Real.log 2 + 2 * (C : ℝ)) *
          Real.log (n : ℝ) := by
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_gt_atTop 2, markovAlpha_lt_one_eventually k'] with n hn hα1
  have hn_gt2 : (2 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have h3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h3_le : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
    have h1 : 1 ≤ Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) h3.le
    exact h1.trans (Real.log_le_log (by norm_num) h3_le)
  have hα0 : 0 ≤ markovAlpha k' n := markovAlpha_nonneg hk'.le n
  have hq0 : 0 ≤ markovStationaryQ (markovAlpha k' n) β := markovStationaryQ_nonneg hα0 hβ.le
  have hq1 : markovStationaryQ (markovAlpha k' n) β ≤ 1 := (markovStationaryQ_lt_one hα0 hβ).le
  have hqc_le :
      achQcStat k' β C n ≤ markovStationaryQ (markovAlpha k' n) β + (C : ℝ) * markovAlpha k' n := by
    dsimp only [achQcStat]; rw [blockInfectionProb_def]
    have hbern : 1 - ((C - 1 : ℕ) : ℝ) * markovAlpha k' n ≤ (1 - markovAlpha k' n) ^ (C - 1) :=
      one_sub_mul_le_one_sub_pow hα1.le (C - 1)
    have hC1_le : ((C - 1 : ℕ) : ℝ) ≤ (C : ℝ) := by exact_mod_cast Nat.sub_le C 1
    have h1q_nn : 0 ≤ 1 - markovStationaryQ (markovAlpha k' n) β := sub_nonneg.mpr hq1
    have h1q_le1 : 1 - markovStationaryQ (markovAlpha k' n) β ≤ 1 := sub_le_self 1 hq0
    calc
      1 - (1 - markovStationaryQ (markovAlpha k' n) β) * (1 - markovAlpha k' n) ^ (C - 1)
        ≤ 1 - (1 - markovStationaryQ (markovAlpha k' n) β) *
            (1 - ((C - 1 : ℕ) : ℝ) * markovAlpha k' n) := by
          gcongr
      _ = markovStationaryQ (markovAlpha k' n) β +
            (1 - markovStationaryQ (markovAlpha k' n) β) *
              (((C - 1 : ℕ) : ℝ) * markovAlpha k' n) := by ring
      _ ≤ markovStationaryQ (markovAlpha k' n) β + 1 * ((C : ℝ) * markovAlpha k' n) := by
          have hmul : ((C - 1 : ℕ) : ℝ) * markovAlpha k' n ≤ (C : ℝ) * markovAlpha k' n :=
            mul_le_mul_of_nonneg_right hC1_le hα0
          have hmul2 := mul_le_mul h1q_le1 hmul
            (mul_nonneg (Nat.cast_nonneg (α := ℝ) (C - 1)) hα0) zero_le_one
          linarith
      _ = markovStationaryQ (markovAlpha k' n) β + (C : ℝ) * markovAlpha k' n := by ring
  have hq_le : markovStationaryQ (markovAlpha k' n) β ≤ markovAlpha k' n / (β : ℝ) := by
    rw [markovStationaryQ_def]; exact div_le_div_of_nonneg_left hα0 hβ (by linarith)
  have hm_le : ((n / C : ℕ) : ℝ) ≤ (n : ℝ) / (C : ℝ) := by
    rw [le_div_iff₀ hC_pos]; exact_mod_cast Nat.div_mul_le_self n C
  have hCmqc_le : (C : ℝ) * (((n / C : ℕ) : ℝ) * achQcStat k' β C n) ≤
      ((k' / (β : ℝ) + (C : ℝ) * k') / Real.log 2) * Real.log (n : ℝ) := by
    have hqc_bound : achQcStat k' β C n ≤
        ((k' / (β : ℝ) + (C : ℝ) * k') / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)) := by
      calc
        achQcStat k' β C n ≤ markovAlpha k' n / (β : ℝ) + (C : ℝ) * markovAlpha k' n := by linarith
        _ = (1 / (β : ℝ) + (C : ℝ)) * markovAlpha k' n := by ring
        _ = ((k' / (β : ℝ) + (C : ℝ) * k') / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)) := by
              rw [markovAlpha_def, Real.logb]
              field_simp [hk'.ne', hβ.ne', hlog2_pos.ne', hn_pos.ne']
    have hmqc : ((n / C : ℕ) : ℝ) * achQcStat k' β C n ≤
        ((n : ℝ) / (C : ℝ)) *
          (((k' / (β : ℝ) + (C : ℝ) * k') / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ))) :=
      mul_le_mul hm_le hqc_bound (blockInfectionProb_nonneg hq0 hα0 hα1.le C) (by positivity)
    calc
      (C : ℝ) * (((n / C : ℕ) : ℝ) * achQcStat k' β C n)
        ≤ (C : ℝ) * (((n : ℝ) / (C : ℝ)) *
            (((k' / (β : ℝ) + (C : ℝ) * k') / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left hmqc hC_pos.le
      _ = ((k' / (β : ℝ) + (C : ℝ) * k') / Real.log 2) * Real.log (n : ℝ) := by
          field_simp [hn_pos.ne', hC_pos.ne']
  have hK_le : (achKBlk k' β C η n : ℝ) ≤ (1 + η) * (((n / C : ℕ) : ℝ) * achQcStat k' β C n) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by linarith)
      (mul_nonneg (Nat.cast_nonneg _) (blockInfectionProb_nonneg hq0 hα0 hα1.le C)))).le
  dsimp only [achD]
  rw [Nat.cast_add, Nat.cast_mul]
  have h1 : (C : ℝ) * (achKBlk k' β C η n : ℝ) + (C : ℝ) ≤
      (1 + η) * ((C : ℝ) * (((n / C : ℕ) : ℝ) * achQcStat k' β C n)) + 2 * (C : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hK_le hC_pos.le
    linarith
  have h2 : (1 + η) * ((C : ℝ) * (((n / C : ℕ) : ℝ) * achQcStat k' β C n)) ≤
      (1 + η) * (((k' / (β : ℝ) + (C : ℝ) * k') / Real.log 2) * Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hCmqc_le (by linarith)
  have h3 : 2 * (C : ℝ) ≤ 2 * (C : ℝ) * Real.log (n : ℝ) := by nlinarith
  have hrhs :
      (1 + η) * (((k' / (β : ℝ) + (C : ℝ) * k') / Real.log 2) * Real.log (n : ℝ)) +
        2 * (C : ℝ) * Real.log (n : ℝ) =
      ((1 + η) * (k' / (β : ℝ) + (C : ℝ) * k') / Real.log 2 + 2 * (C : ℝ)) *
        Real.log (n : ℝ) := by ring
  linarith

private lemma tendsto_achTerm4_phase2FP {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) {C : ℕ} (hC : 0 < C) {η : ℝ} (hη : 0 < η) :
    Tendsto
      (fun n : ℕ ↦
        (achD k' β C η n : ℝ) *
          (1 - (achP₂' k' β C η n : ℝ) * (1 - (achP₂' k' β C η n : ℝ)) ^ achD k' β C η n) ^
            achT₂ n)
      atTop (nhds 0) := by
  let C_D : ℝ := (1 + η) * (k' / (β : ℝ) + (C : ℝ) * k') / Real.log 2 + 2 * (C : ℝ)
  have hC_D_pos : 0 < C_D := by dsimp only [C_D]; positivity
  let c₂ : ℝ := Real.exp (-1) / (C_D + 1)
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  have hub_lim :
      Tendsto
        (fun n : ℕ ↦
          C_D * (((Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 *
            Real.exp (-c₂ * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ))))
        atTop (nhds 0) := by
    have hpow_exp := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have hcomp := (hpow_exp.comp ((tendsto_const_nhds (x := c₂).pos_mul_atTop hc₂_pos
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))))).const_mul (C_D / c₂ ^ 2)
    rw [mul_zero] at hcomp
    refine hcomp.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    field_simp [hc₂_pos.ne']
  refine squeeze_zero' ?_ ?_ hub_lim
  · filter_upwards with n
    have hbase_nn : 0 ≤ 1 - (achP₂' k' β C η n : ℝ) *
        (1 - (achP₂' k' β C η n : ℝ)) ^ achD k' β C η n :=
      sub_nonneg.mpr ((mul_le_of_le_one_right (achP₂' k' β C η n).2.1
        (pow_le_one₀ (sub_nonneg.mpr (achP₂' k' β C η n).2.2)
          (sub_le_self 1 (achP₂' k' β C η n).2.1))).trans (achP₂' k' β C η n).2.2)
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hbase_nn _)
  · filter_upwards [eventually_gt_atTop 2, eventually_achD_le_log hk' hβ hC hη] with n hn hD_log
    have hn_gt2 : (2 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
      have h3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h3_le : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
      have h1 : 1 ≤ Real.log 3 := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) h3.le
      exact h1.trans (Real.log_le_log (by norm_num) h3_le)
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hD_nn : (0 : ℝ) ≤ (achD k' β C η n : ℝ) := Nat.cast_nonneg _
    have hp₂_prod_ge : c₂ / Real.log (n : ℝ) ≤
        (achP₂' k' β C η n : ℝ) * (1 - (achP₂' k' β C η n : ℝ)) ^ achD k' β C η n := by
      have h1 := one_sub_inv_add_one_pow_ge_exp_neg_one (achD k' β C η n)
      have h2 : Real.exp (-1) / ((achD k' β C η n : ℝ) + 1) ≤
          (1 / ((achD k' β C η n : ℝ) + 1)) *
            (1 - 1 / ((achD k' β C η n : ℝ) + 1)) ^ achD k' β C η n := by
        rw [div_eq_mul_inv, mul_comm (Real.exp (-1)), ← one_div]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : c₂ / Real.log (n : ℝ) ≤ Real.exp (-1) / ((achD k' β C η n : ℝ) + 1) := by
        dsimp only [c₂]
        rw [div_div]
        exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) (by linarith)
      exact h3.trans h2
    have h1p₂_nn : 0 ≤ 1 - (achP₂' k' β C η n : ℝ) *
        (1 - (achP₂' k' β C η n : ℝ)) ^ achD k' β C η n :=
      sub_nonneg.mpr ((mul_le_of_le_one_right (achP₂' k' β C η n).2.1
        (pow_le_one₀ (sub_nonneg.mpr (achP₂' k' β C η n).2.2)
          (sub_le_self 1 (achP₂' k' β C η n).2.1))).trans (achP₂' k' β C η n).2.2)
    have hT₂_ge : (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) ≤ (achT₂ n : ℝ) := Nat.le_ceil _
    have hpow_le :
        (1 - (achP₂' k' β C η n : ℝ) * (1 - (achP₂' k' β C η n : ℝ)) ^ achD k' β C η n) ^
          achT₂ n ≤
          Real.exp (-c₂ * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) := by
      calc
        (1 - (achP₂' k' β C η n : ℝ) * (1 - (achP₂' k' β C η n : ℝ)) ^ achD k' β C η n) ^ achT₂ n
          ≤ (Real.exp (-((achP₂' k' β C η n : ℝ) *
              (1 - (achP₂' k' β C η n : ℝ)) ^ achD k' β C η n))) ^ achT₂ n :=
              pow_le_pow_left₀ h1p₂_nn (Real.one_sub_le_exp_neg _) _
        _ = Real.exp (-((achT₂ n : ℝ) *
              ((achP₂' k' β C η n : ℝ) * (1 - (achP₂' k' β C η n : ℝ)) ^ achD k' β C η n))) := by
              rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-((Real.log (n : ℝ)) ^ (3 / 2 : ℝ) * (c₂ / Real.log (n : ℝ)))) := by
              refine Real.exp_le_exp.mpr ?_
              have hmul := mul_le_mul hT₂_ge hp₂_prod_ge (by positivity) (Nat.cast_nonneg _)
              linarith
        _ = Real.exp (-c₂ * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) := by
              congr 1
              have hrpow_eq : (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) =
                  (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
                calc
                  (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) =
                      (Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + 1) := by norm_num
                  _ = (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (1 : ℝ) :=
                      Real.rpow_add hlog_pos _ _
                  _ = (Real.log (n : ℝ)) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
                      rw [Real.rpow_one]
              rw [hrpow_eq]
              field_simp [hlog_pos.ne']
    have hlog_sq : ((Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 = Real.log (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]
      norm_num
    rw [hlog_sq, ← mul_assoc]
    exact mul_le_mul hD_log hpow_le (pow_nonneg h1p₂_nn _) (by positivity)

end FiniteBlockSchedules

/-! ### Per-item rate achievability for any fixed block size `C ≥ 1` -/

section FiniteBlockAchievability

/-- **Finite-block-size per-item rate achievability** (Section IV-B & Appendix B):
for any `k' > 0`, `0 < β < 1`, block size `C ≥ 1`, `ν > 0`, and testing rate
`τ > (ln 2 · (β + (1 - β) / C)) / (-ν ln (1 - e^{-ν}))`, there exists a sequence of non-adaptive
two-phase test matrices and per-item decoders achieving rate `τ` with vanishing error probability.
-/
theorem isPerItemAchievableRate_of_gt_nu {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) {C : ℕ} (hC : 0 < C) {ν τ : ℝ} (hν : 0 < ν)
    (hτ : (Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ))) /
      (-ν * Real.log (1 - Real.exp (-ν))) < τ) :
    IsPerItemAchievableRate k' β τ := by
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1mexp_pos : 0 < 1 - Real.exp (-ν) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hν))
  have h1mexp_lt1 : 1 - Real.exp (-ν) < 1 := sub_lt_self 1 (Real.exp_pos (-ν))
  have hneg_log_pos : 0 < -ν * Real.log (1 - Real.exp (-ν)) :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr hν) (Real.log_neg h1mexp_pos h1mexp_lt1)
  have hβC_pos : 0 < (β : ℝ) + (1 - (β : ℝ)) / (C : ℝ) := by
    have h1β : 0 ≤ 1 - (β : ℝ) := sub_nonneg.mpr β.2.2
    positivity
  set A : ℝ :=
    (Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ))) / (-ν * Real.log (1 - Real.exp (-ν)))
  have hA_pos : 0 < A := div_pos (mul_pos hlog2_pos hβC_pos) hneg_log_pos
  have hτ_pos : 0 < τ := hA_pos.trans hτ
  let ε : ℝ := (1 - A / τ) / 2
  have hA_lt_τ : A / τ < 1 := (div_lt_one hτ_pos).mpr hτ
  have hε0 : 0 < ε := by dsimp only [ε]; linarith
  have hε1 : ε < 1 := by
    have : 0 ≤ A / τ := div_nonneg hA_pos.le hτ_pos.le
    dsimp only [ε]; linarith
  have h1ε_gt : A / τ < 1 - ε := by dsimp only [ε]; linarith
  have hstrict_ε :
      Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ)) <
        τ * (1 - ε) * (-ν * Real.log (1 - Real.exp (-ν))) := by
    have hA_mul : A * (-ν * Real.log (1 - Real.exp (-ν))) =
        Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ)) :=
      div_mul_cancel₀ _ hneg_log_pos.ne'
    have hA_lt_prod : A < τ * (1 - ε) := (div_lt_iff₀ hτ_pos).mp h1ε_gt |>.trans_eq (mul_comm _ _)
    nlinarith
  have hcont_fn :
      ContinuousAt (fun x : ℝ ↦ τ * (1 - ε) * (-ν * Real.log (1 - Real.exp (-x)))) ν := by
    have h1 : ContinuousAt (fun x : ℝ ↦ 1 - Real.exp (-x)) ν :=
      (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousAt
    have h2 : ContinuousAt (fun x : ℝ ↦ Real.log (1 - Real.exp (-x))) ν :=
      (Real.continuousAt_log h1mexp_pos.ne').comp (f := fun x : ℝ ↦ 1 - Real.exp (-x)) h1
    exact continuousAt_const.mul (continuousAt_const.mul h2)
  obtain ⟨δ_ν, hδ_ν_pos, hδ_ν_spec⟩ :=
    Metric.continuousAt_iff.mp hcont_fn
      (τ * (1 - ε) * (-ν * Real.log (1 - Real.exp (-ν))) -
        Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ)))
      (sub_pos.mpr hstrict_ε)
  let η : ℝ := min (1 / 2) (δ_ν / (3 * ν))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hδ_ν_pos (by linarith))
  let ν' : ℝ := ν * (1 + 2 * η)
  have hν'_gt : (1 + η) * ν < ν' := by dsimp only [ν']; nlinarith
  have hν'_spec :
      Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ)) <
        τ * (1 - ε) * (-ν * Real.log (1 - Real.exp (-ν'))) := by
    have hdist : dist ν' ν < δ_ν := by
      rw [Real.dist_eq, abs_of_pos (by dsimp only [ν']; nlinarith)]
      have hη_le : η ≤ δ_ν / (3 * ν) := min_le_right _ _
      have hmul : η * (3 * ν) ≤ δ_ν := (le_div_iff₀ (by linarith)).mp hη_le
      dsimp only [ν']; nlinarith
    have hlt := hδ_ν_spec hdist
    rw [Real.dist_eq, abs_lt] at hlt
    linarith [hlt.1]
  let g : ∀ n : ℕ, (Fin (achT k' β τ n) → Fin n → Bool) → (Fin (achT k' β τ n) → Bool) →
      (Fin n → Bool) :=
    fun n ↦ twoPhaseDecoder (n / C) C n (Nat.div_mul_le_self n C) (achP₁ k' β C ν n) ε
      (achT₁ k' β τ n) (achT₂ n)
  let ν_mat : ∀ n : ℕ, PMF (Fin (achT k' β τ n) → Fin n → Bool) :=
    fun n ↦ twoPhaseMatrixPMF (n / C) C n (achT₁ k' β τ n) (achT₂ n) hC
      (Nat.div_mul_le_self n C) (achP₁ k' β C ν n) (achP₂' k' β C η n)
  have hrand_lim :
      Tendsto
        (fun n : ℕ ↦
          InformationTheory.randomGroupTestErrorProb (markovInfectionPMF k' β hβ n)
            (ν_mat n) (g n))
        atTop (nhds 0) := by
    have hsum4 := (((tendsto_achTerm1_overflow hk' hβ hβ1 hC hη_pos).add
      (tendsto_achTerm2_phase1FN hk' hβ hC hν hτ_pos hε0 hε1)).add
      (tendsto_achTerm3_phase1FP hk' hβ hC hν hν'_gt hη_pos hε1 hν'_spec)).add
      (tendsto_achTerm4_phase2FP hk' hβ hC hη_pos)
    simp only [add_zero] at hsum4
    refine squeeze_zero' (Eventually.of_forall fun n ↦
      InformationTheory.randomGroupTestErrorProb_nonneg _ _ _) ?_ hsum4
    filter_upwards with n
    exact randomGroupTestErrorProb_twoPhase_le (markovInfectionPMF k' β hβ n) (n / C) C
      (achT₁ k' β τ n) (achT₂ n) hC (Nat.div_mul_le_self n C) (Nat.lt_div_mul_add hC)
      (achP₁ k' β C ν n) (achP₂' k' β C η n) (achP₁_pos k' β C ν n) (achP₁_lt_one k' β C ν n)
      ε hε0 hε1 (achKBlk k' β C η n)
  have hex : ∀ n : ℕ, ∃ Xn : Fin (achT k' β τ n) → Fin n → Bool,
      InformationTheory.groupTestErrorProb (markovInfectionPMF k' β hβ n) Xn (g n) ≤
        InformationTheory.randomGroupTestErrorProb (markovInfectionPMF k' β hβ n)
          (ν_mat n) (g n) :=
    fun n ↦ InformationTheory.exists_deterministic_groupTestMatrix _ (ν_mat n) (g n) le_rfl
  choose X hX using hex
  rw [isPerItemAchievableRate_def]
  refine ⟨achT k' β τ, X, g, fun n ↦ isPerItemDecoder_twoPhaseDecoder (n / C) C n
    (Nat.div_mul_le_self n C) (achP₁ k' β C ν n) ε (achT₁ k' β τ n) (achT₂ n),
    tendsto_achT_rate hk' hβ hτ_pos, fun hβ' ↦ ?_⟩
  have hsub : Subsingleton (0 < (β : ℝ)) := inferInstance
  rw [hsub.elim hβ' hβ]
  exact squeeze_zero
    (fun n ↦ InformationTheory.groupTestErrorProb_nonneg _ (X n) (g n)) hX hrand_lim

/-- **Finite-block-size per-item achievability at `ν = ln 2`**: for any `k' > 0`, `0 < β < 1`,
block size `C ≥ 1`, and testing rate `τ > (β + (1 - β) / C) / ln 2`, `τ` is per-item
achievable. -/
theorem isPerItemAchievableRate_of_gt_div_log_two {k' : ℝ} (hk' : 0 < k') {β : unitInterval}
    (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) {C : ℕ} (hC : 0 < C) {τ : ℝ}
    (hτ : ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ)) / Real.log 2 < τ) :
    IsPerItemAchievableRate k' β τ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrew :
      (Real.log 2 * ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ))) /
        (-(Real.log 2) * Real.log (1 - Real.exp (-(Real.log 2)))) =
      ((β : ℝ) + (1 - (β : ℝ)) / (C : ℝ)) / Real.log 2 := by
    rw [neg_mul_log_one_sub_exp_neg_log_two, sq]
    field_simp [hlog2_pos.ne']
  exact isPerItemAchievableRate_of_gt_nu hk' hβ hβ1 hC hlog2_pos (hrew.symm ▸ hτ)

end FiniteBlockAchievability

end Papers.arxiv_2501_12588

end

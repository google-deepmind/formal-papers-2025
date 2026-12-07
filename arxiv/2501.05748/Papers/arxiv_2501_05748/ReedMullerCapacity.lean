module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry D. Pfister, Oscar Sprumont, Gilles
   Zémor, "From Bit to Block: Decoding on Erasure Channels", arXiv:2501.05748 (v2),
   https://arxiv.org/abs/2501.05748. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05748.GeneralCodes
public import Papers.arxiv_2501_05748.ReedMuller

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Reed–Muller Block-Erasure Capacity Bounds and Concrete Witness

This module formalizes the binary Reed–Muller bit-to-block capacity theorem, the weaker bit-decay
remark, and a concrete joint witness from *From Bit to Block: Decoding on Erasure Channels*
(`arXiv:2501.05748v2`) over canonical `TauCeti` and `PaperLib` carriers under standard Lean
axioms:

* `rmcapacity_extrinsic`: asymptotic upper bound `2 ^ (-(ε ^ 2 * n / 100))` on the block-erasure
  probability of near-half-rate `RM(n, d)` at `pStar - ε` under the extrinsic bit-erasure
  half-threshold formulation.
* `rm_ghw_ratio_ge_pow_ten` and `rmcapacity_of_weaker_bit_decay`: polynomial lower bound `n ^ 10`
  on `d_r(RM(n, d)) / r` up to `2 ^ (n - 10 * sqrt (n * log₂ n))` and the resulting `2 / n ^ 4`
  block-erasure probability bound under weaker subexponential bit-error decay.
* `exists_extrinsicBitHalfThreshold_reedMullerCode` and `exists_rm_extrinsic_capacity_witness`:
  existence of extrinsic bit-erasure half-thresholds for all nontrivial proper binary Reed–Muller
  codes (`d < n`) and a joint non-degenerate witness on `RM(4, 2)`.
-/

public section

namespace Papers.arxiv_2501_05748

section AsymptoticHelpers

private lemma logb_two_tendsto_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun x : ℝ ↦ Real.log x) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop
  have hdiv := hlog.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  exact hdiv.comp tendsto_natCast_atTop_atTop

private lemma logb_two_div_tendsto_zero :
    Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 : ℝ)) Filter.atTop (nhds 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hreal : Filter.Tendsto (fun x : ℝ ↦ Real.logb 2 x / x) Filter.atTop (nhds 0) := by
    have hdiv := hlog.div_const (Real.log 2)
    rw [zero_div] at hdiv
    refine hdiv.congr fun x ↦ ?_
    rw [Real.logb, Real.rpow_one, div_div, mul_comm (x : ℝ) (Real.log 2), ← div_div]
  exact hreal.comp tendsto_natCast_atTop_atTop

private lemma sqrt_div_mul_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Real.sqrt (a / b) * b = Real.sqrt (b * a) := by
  nth_rw 2 [← Real.sqrt_sq hb.le]
  rw [← Real.sqrt_mul (div_nonneg ha hb.le)]
  congr 1
  field_simp [hb.ne']

private lemma card_fin_zmod_two (n : ℕ) :
    Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
  simp [ZMod.card]

private lemma logb_two_pow_sub_one_ge {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) - 1 ≤ Real.logb 2 ((2 : ℝ) ^ n - 1) := by
  have hnat : 2 ^ (n - 1) ≤ 2 ^ n - 1 := by
    have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      nth_rw 1 [this]
      rw [pow_succ, mul_two]
    have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  have hreal : (2 : ℝ) ^ ((n : ℝ) - 1) ≤ (2 : ℝ) ^ n - 1 := by
    have hcast : ((2 ^ (n - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ n - 1 := by
      have h1 : ((2 ^ (n - 1) : ℕ) : ℝ) ≤ ((2 ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hle1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
      rw [Nat.cast_sub hle1] at h1
      simpa using h1
    refine hcast.trans_eq' ?_
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) (n - 1), Nat.cast_sub hn, Nat.cast_one]
  have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hreal
  rwa [Real.logb_rpow two_pos (by norm_num)] at hle

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hlog_s := Real.log_le_sub_one_of_pos hs
  have hlog_eq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    nth_rw 1 [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]
    norm_num
  linarith only [hlog_s, hlog_eq]

private lemma sqrt_mul_logb_ge_three_sqrt {n : ℕ} (hlog : 9 ≤ Real.logb 2 (n : ℝ)) :
    3 * Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.logb 2 n) := by
  have hmul : (3 : ℝ) ^ 2 * (n : ℝ) ≤ (n : ℝ) * Real.logb 2 n := by
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (3 : ℝ) ^ 2 * (n : ℝ) = (n : ℝ) * 9 := by ring
      _ ≤ (n : ℝ) * Real.logb 2 n := mul_le_mul_of_nonneg_left hlog hn_nn
  have hsq : Real.sqrt ((3 : ℝ) ^ 2 * (n : ℝ)) ≤ Real.sqrt ((n : ℝ) * Real.logb 2 n) :=
    Real.sqrt_le_sqrt hmul
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)] at hsq
  exact hsq

private lemma near_half_dim_ge_two_rpow_sub_ten_sqrt :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ d : ℕ,
      (n : ℝ) / 2 - Real.sqrt ((n : ℝ) * Real.logb 2 n) ≤ d →
      (2 : ℝ) ^ ((n : ℝ) - 10 * Real.sqrt ((n : ℝ) * Real.logb 2 n)) ≤
        (Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) : ℝ) := by
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, 10 ≤ Real.logb 2 (n : ℝ) :=
    logb_two_tendsto_atTop.eventually (Filter.eventually_ge_atTop 10)
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  filter_upwards [dim_reedMullerCode_ge_of_near_half, h1, h2] with n hdim hlog10 hn1 d hd
  have hdim_ge := hdim d hd
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_le : 6 * Real.log (n : ℝ) ≤ 12 * Real.sqrt (n : ℝ) := by
    linarith only [log_le_two_sqrt hn_pos]
  have hsqrt_ge : 3 * Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.logb 2 n) :=
    sqrt_mul_logb_ge_three_sqrt (by linarith only [hlog10])
  have hexp_cmp :
      6 * Real.log (n : ℝ) ≤ 10 * Real.log 2 * Real.sqrt ((n : ℝ) * Real.logb 2 n) := by
    have hs_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have h1 : 12 * Real.sqrt (n : ℝ) ≤ 10 * (0.6931471803 : ℝ) * (3 * Real.sqrt (n : ℝ)) := by
      linarith only [hs_nn]
    have h2 : 10 * (0.6931471803 : ℝ) * (3 * Real.sqrt (n : ℝ)) ≤
        10 * Real.log 2 * Real.sqrt ((n : ℝ) * Real.logb 2 n) := by
      gcongr
    exact hlog_le.trans (h1.trans h2)
  have hrpow_le :
      (2 : ℝ) ^ ((n : ℝ) - 10 * Real.sqrt ((n : ℝ) * Real.logb 2 n)) ≤
        (2 : ℝ) ^ n * Real.exp (-6 * Real.log (n : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_natCast,
      Real.rpow_def_of_pos two_pos]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.exp_le_exp]
    linarith only [hexp_cmp]
  exact hrpow_le.trans hdim_ge

end AsymptoticHelpers

section ReedMullerCapacityTheorem

/-- **Reed–Muller capacity theorem (extrinsic bit-erasure half-threshold formulation)**: for all
sufficiently large `n`, every `d` in `[n / 2 - √(n log₂ n), n / 2 + √(n log₂ n)]`, every
`ε ≥ 20 √(log₂ n / n)`, and every extrinsic bit-erasure half-threshold `pStar` of `RM(n, d)`, the
block-erasure probability at `max 0 (pStar - ε)` is at most `2 ^ (-(ε ^ 2 * n / 100))`. -/
theorem rmcapacity_extrinsic :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ d : ℕ,
      (n : ℝ) / 2 - Real.sqrt ((n : ℝ) * Real.logb 2 n) ≤ d →
      (d : ℝ) ≤ (n : ℝ) / 2 + Real.sqrt ((n : ℝ) * Real.logb 2 n) →
      ∀ ε : ℝ, ∀ (hε : 20 * Real.sqrt (Real.logb 2 n / n) ≤ ε),
      ∀ pStar : unitInterval,
        IsExtrinsicBitHalfThreshold (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) 0 pStar →
        (ProbabilityTheory.bernoulliHomMeasure (Fin n → ZMod 2)
            (shiftUnitInterval pStar (le_trans (by positivity) hε))).real
          (blockErasureEvent (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n)) ≤
          (2 : ℝ) ^ (-(ε ^ 2 * n / 100)) := by
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, 100 ≤ n := Filter.eventually_ge_atTop 100
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, 10 ≤ Real.logb 2 (n : ℝ) :=
    logb_two_tendsto_atTop.eventually (Filter.eventually_ge_atTop 10)
  filter_upwards [h1, h2, ratiorm, dim_reedMullerCode_ge_of_near_half] with
      n hn100 hlog10 hratio hdim_ge d hd_lo hd_hi ε hε pStar hpStar
  let C := TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n
  have hε_nn : 0 ≤ ε := le_trans (by positivity) hε
  by_cases hpε : (pStar : ℝ) < ε
  · have hshift0 : shiftUnitInterval pStar hε_nn = 0 :=
      Subtype.ext (coe_shiftUnitInterval_of_lt pStar hε_nn hpε)
    rw [hshift0, prob_blockErasureEvent_zero]
    positivity
  · push Not at hpε
    have hε_le_one : ε ≤ 1 := hpε.trans (unitInterval.le_one pStar)
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn100_r : (100 : ℝ) ≤ n := by exact_mod_cast hn100
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn100_r]
    have hratio_pos : 0 < Real.sqrt (Real.logb 2 (n : ℝ) / n) :=
      Real.sqrt_pos.mpr (div_pos (by linarith only [hlog10]) hn_pos)
    have hε_pos : 0 < ε := by linarith only [hε, hratio_pos]
    have hn_frac_le : (n : ℝ) / ((n : ℝ) - 1) ≤ 9 / 8 := by
      rw [div_le_div_iff₀ hn1_pos (by norm_num)]
      linarith only [hn100_r]
    let δp : ℝ := 2 * ε / 3 * ((n : ℝ) / ((n : ℝ) - 1))
    have hδp_nonneg : 0 ≤ δp := by dsimp [δp]; positivity
    have hδp_le : δp ≤ 3 * ε / 4 := by
      dsimp [δp]
      have h_mul := mul_le_mul_of_nonneg_left hn_frac_le (by positivity : 0 ≤ 2 * ε / 3)
      linarith only [h_mul]
    have hp_lo : 0 ≤ (pStar : ℝ) - δp := by linarith only [hpε, hδp_le, hε_pos]
    have hp_hi : (pStar : ℝ) - δp ≤ 1 := by linarith only [unitInterval.le_one pStar, hδp_nonneg]
    let p : unitInterval := ⟨(pStar : ℝ) - δp, hp_lo, hp_hi⟩
    have hp_le_pStar : p ≤ pStar := Subtype.coe_le_coe.mp (by dsimp [p]; linarith only [hδp_nonneg])
    have hcard : Fintype.card (Fin n → ZMod 2) = 2 ^ n := card_fin_zmod_two n
    have hN10 : 10 ≤ Fintype.card (Fin n → ZMod 2) := by
      rw [hcard]
      exact (by decide : 10 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hlog_card_sub_ge : (n : ℝ) - 1 ≤
        Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1) := by
      rw [hcard]
      push_cast
      exact logb_two_pow_sub_one_ge (by omega)
    have hp_sub : (pStar : ℝ) - (p : ℝ) = δp := by dsimp [p]; ring
    have hexp_mid : ε * (n : ℝ) / 3 ≤
        ((pStar : ℝ) - (p : ℝ)) / 2 * Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1) := by
      rw [hp_sub]
      have h2 : δp / 2 * ((n : ℝ) - 1) = ε * (n : ℝ) / 3 := by
        dsimp [δp]
        field_simp [hn1_pos.ne']
      have hmul := mul_le_mul_of_nonneg_left hlog_card_sub_ge (by positivity : 0 ≤ δp / 2)
      linarith only [hmul, h2]
    have hexp_decay_le :
        Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
          Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)) ≤
          Real.exp (-(ε * (n : ℝ) / 3)) := by
      refine Real.exp_le_exp.mpr ?_
      linarith only [hexp_mid]
    have hεn_sqrt : 20 * Real.sqrt ((n : ℝ) * Real.logb 2 n) ≤ ε * n := by
      have hmul := mul_le_mul_of_nonneg_right hε hn_pos.le
      have hsq := sqrt_div_mul_eq (by linarith only [hlog10]) hn_pos
      linarith only [hmul, hsq]
    have h6log_le : 6 * Real.log (n : ℝ) ≤ ε * (n : ℝ) / 3 := by
      have h_log : 6 * Real.log (n : ℝ) ≤ 12 * Real.sqrt (n : ℝ) := by
        linarith only [log_le_two_sqrt hn_pos]
      have h_sq := sqrt_mul_logb_ge_three_sqrt (by linarith only [hlog10])
      have h_sn := Real.sqrt_nonneg ((n : ℝ) * Real.logb 2 n)
      linarith only [h_log, h_sq, hεn_sqrt, h_sn]
    have hdim_exp : (Fintype.card (Fin n → ZMod 2) : ℝ) *
        Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
          Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)) ≤
        Module.finrank (ZMod 2) C := by
      have hdim_rm := hdim_ge d hd_lo
      have hexp6 : Real.exp (-(ε * (n : ℝ) / 3)) ≤ Real.exp (-6 * Real.log (n : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith only [h6log_le])
      have hcard_r : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by
        rw [hcard]; push_cast; rfl
      nth_rw 1 [hcard_r]
      calc (2 : ℝ) ^ n *
            Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
              Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1))
          ≤ (2 : ℝ) ^ n * Real.exp (-(ε * (n : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left hexp_decay_le (by positivity)
        _ ≤ (2 : ℝ) ^ n * Real.exp (-6 * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp6 (by positivity)
        _ ≤ (Module.finrank (ZMod 2) C : ℝ) := hdim_rm
    have h2trans : MulAction.IsMultiplyPretransitive
        (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) (Fin n → ZMod 2) 2 :=
      ReedMuller.isMultiplyPretransitive_permutationAut_reedMullerCode (ZMod 2) (d : ℤ) n
    have hthm := thm2transitive_extrinsic hN10 C h2trans 0 hpStar hp_le_pStar hdim_exp
    dsimp only at hthm
    set M := Nat.floor ((Fintype.card (Fin n → ZMod 2) : ℝ) *
      Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
        Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)))
    set hM : 1 ≤ M := one_le_floor_card_mul_exp hN10 p pStar
    set Δ := minGhwRatio C M hM
    set shift := Real.sqrt (Real.logb 2 (Fintype.card (Fin n → ZMod 2)) / Δ)
    let ε' : ℝ := ε / (3 * Real.log 2)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hε'_lo : 6 * Real.sqrt (Real.logb 2 n / n) ≤ ε' := by
      dsimp [ε']
      rw [le_div_iff₀ (by positivity)]
      have hc : 6 * (3 * Real.log 2) ≤ 20 := by linarith only [hlog2_lt]
      calc 6 * Real.sqrt (Real.logb 2 n / n) * (3 * Real.log 2)
          = (6 * (3 * Real.log 2)) * Real.sqrt (Real.logb 2 n / n) := by ring
        _ ≤ 20 * Real.sqrt (Real.logb 2 n / n) :=
            mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
        _ ≤ ε := hε
    have hε'_hi : ε' ≤ 1 / 2 := by
      dsimp [ε']
      rw [div_le_iff₀ (by positivity)]
      linarith only [hε_le_one, hlog2_gt]
    have hM_le_dim : M ≤ Module.finrank (ZMod 2) C := by
      have hfl : (M : ℝ) ≤ (Fintype.card (Fin n → ZMod 2) : ℝ) *
          Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
            Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)) :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      exact_mod_cast hfl.trans hdim_exp
    have hM_le_rpow : (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - ε' * n) := by
      have hfl : (M : ℝ) ≤ (Fintype.card (Fin n → ZMod 2) : ℝ) *
          Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
            Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)) :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      have hcard_r : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by
        rw [hcard]; push_cast; rfl
      have hexp_eq : Real.exp (-(ε * (n : ℝ) / 3)) = (2 : ℝ) ^ (-(ε' * n)) := by
        rw [Real.rpow_def_of_pos two_pos]
        congr 1
        dsimp [ε']
        field_simp [hlog2_pos.ne']
      calc (M : ℝ)
          ≤ (Fintype.card (Fin n → ZMod 2) : ℝ) *
              Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
                Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)) := hfl
        _ ≤ (2 : ℝ) ^ n * Real.exp (-(ε * (n : ℝ) / 3)) := by
            nth_rw 1 [hcard_r]
            exact mul_le_mul_of_nonneg_left hexp_decay_le (by positivity)
        _ = (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(ε' * n)) := by
            rw [hexp_eq, Real.rpow_natCast]
        _ = (2 : ℝ) ^ ((n : ℝ) - ε' * n) := by
            rw [← Real.rpow_add two_pos, sub_eq_add_neg]
    have hΔ_ge : (2 : ℝ) ^ (ε' ^ 2 * n / 10) ≤ Δ := by
      dsimp [Δ]
      rw [le_minGhwRatio_iff]
      intro r hr1 hrM
      have hr_le_rpow : (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - ε' * n) :=
        (Nat.cast_le.mpr hrM).trans hM_le_rpow
      exact hratio d hd_hi ε' hε'_lo hε'_hi r hr1 (hrM.trans hM_le_dim) hr_le_rpow
    have h400 : 400 * Real.logb 2 (n : ℝ) ≤ ε ^ 2 * n := by
      have hsq : (20 * Real.sqrt (Real.logb 2 (n : ℝ) / n)) ^ 2 ≤ ε ^ 2 :=
        pow_le_pow_left₀ (by positivity) hε 2
      have hsq_eq : (20 * Real.sqrt (Real.logb 2 (n : ℝ) / n)) ^ 2 =
          400 * (Real.logb 2 (n : ℝ) / n) := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith only [hlog10]) hn_pos.le)]
        norm_num
      rw [hsq_eq] at hsq
      have hmul := mul_le_mul_of_nonneg_right hsq hn_pos.le
      have hcalc : 400 * (Real.logb 2 (n : ℝ) / n) * n = 400 * Real.logb 2 (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith only [hmul, hcalc]
    have hconst_sq : 90 * (Real.log 2) ^ 2 ≤ 173 / 4 := by
      nlinarith only [hlog2_pos, hlog2_lt]
    have hexp_rpow_ge : ε ^ 2 * n / 50 + 2 + Real.logb 2 (n : ℝ) ≤ ε' ^ 2 * n / 10 := by
      have h_div : ε ^ 2 * n / (173 / 4) ≤ ε' ^ 2 * n / 10 := by
        have heq : ε' ^ 2 * n / 10 = ε ^ 2 * n / (90 * (Real.log 2) ^ 2) := by
          dsimp [ε']
          ring
        rw [heq]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hconst_sq
      linarith only [h_div, h400, hlog10]
    have hΔ_ge_prod : (4 * (n : ℝ)) * (2 : ℝ) ^ (ε ^ 2 * n / 50) ≤ Δ := by
      have h2pow : (2 : ℝ) ^ (ε ^ 2 * n / 50 + 2 + Real.logb 2 (n : ℝ)) ≤
          (2 : ℝ) ^ (ε' ^ 2 * n / 10) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_rpow_ge
      have hpow_eq : (2 : ℝ) ^ (ε ^ 2 * n / 50 + 2 + Real.logb 2 (n : ℝ)) =
          (4 * (n : ℝ)) * (2 : ℝ) ^ (ε ^ 2 * n / 50) := by
        rw [Real.rpow_add two_pos, Real.rpow_add two_pos,
          Real.rpow_logb two_pos (by norm_num) hn_pos]
        norm_num
        ring
      exact hpow_eq ▸ h2pow.trans hΔ_ge
    have hlog_card_eq : Real.logb 2 (Fintype.card (Fin n → ZMod 2)) = (n : ℝ) := by
      rw [hcard]
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) n, Real.logb_rpow two_pos (by norm_num)]
    have hshift_le : shift ≤ (2 : ℝ) ^ (-(ε ^ 2 * n / 100) - 1) := by
      have hdiv : (n : ℝ) / Δ ≤ (2 : ℝ) ^ (-(ε ^ 2 * n / 50) - 2) := by
        have hpos_rhs : 0 < (4 * (n : ℝ)) * (2 : ℝ) ^ (ε ^ 2 * n / 50) := by positivity
        have h_div := div_le_div_of_nonneg_left hn_pos.le hpos_rhs hΔ_ge_prod
        refine h_div.trans_eq ?_
        have hneg : (2 : ℝ) ^ (-(ε ^ 2 * n / 50) - 2) =
            (2 : ℝ) ^ (-(ε ^ 2 * n / 50)) * (4 : ℝ)⁻¹ := by
          rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_neg two_pos.le]
          norm_num
        rw [hneg, Real.rpow_neg two_pos.le]
        field_simp [hn_pos.ne']
      have hsq : Real.sqrt ((n : ℝ) / Δ) ≤ Real.sqrt ((2 : ℝ) ^ (-(ε ^ 2 * n / 50) - 2)) :=
        Real.sqrt_le_sqrt hdiv
      have hsqrt_eq : Real.sqrt ((2 : ℝ) ^ (-(ε ^ 2 * n / 50) - 2)) =
          (2 : ℝ) ^ (-(ε ^ 2 * n / 100) - 1) := by
        have heq : -(ε ^ 2 * n / 50) - 2 =
            (-(ε ^ 2 * n / 100) - 1) + (-(ε ^ 2 * n / 100) - 1) := by ring
        rw [heq, Real.rpow_add two_pos, ← sq, Real.sqrt_sq (by positivity)]
      dsimp [shift]
      rw [hlog_card_eq]
      exact hsq.trans_eq hsqrt_eq
    have hexp_le : Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
          Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)) ≤
        (2 : ℝ) ^ (-(ε ^ 2 * n / 100) - 1) := by
      refine hexp_decay_le.trans ?_
      rw [Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
      have h_neg : Real.log 2 * (-(ε ^ 2 * n / 100) - 1) =
          -(Real.log 2 * (ε ^ 2 * n / 100 + 1)) := by ring
      rw [h_neg, neg_le_neg_iff]
      have hsq_le : ε ^ 2 ≤ ε := by nlinarith only [hε_pos, hε_le_one]
      have hterm : Real.log 2 * (ε ^ 2 * n / 100 + 1) ≤ ε * n / 100 + 1 := by
        have hlog_lt1 : Real.log 2 ≤ 1 := by linarith only [hlog2_lt]
        have ha : ε ^ 2 * n / 100 + 1 ≤ ε * n / 100 + 1 := by
          have : ε ^ 2 * n ≤ ε * n := mul_le_mul_of_nonneg_right hsq_le hn_pos.le
          linarith only [this]
        have hb : Real.log 2 * (ε * n / 100 + 1) ≤ 1 * (ε * n / 100 + 1) :=
          mul_le_mul_of_nonneg_right hlog_lt1 (by positivity)
        have hc := mul_le_mul_of_nonneg_left ha hlog2_pos.le
        linarith only [hc, hb]
      have hbig : (600 : ℝ) ≤ ε * n := by
        have hsqrt_big : (30 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.logb 2 n) := by
          have h900 : (30 : ℝ) ^ 2 ≤ (n : ℝ) * Real.logb 2 n := by
            nlinarith only [hn100_r, hlog10]
          exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 30)).symm.trans_le (Real.sqrt_le_sqrt h900)
        linarith only [hsqrt_big, hεn_sqrt]
      linarith only [hterm, hbig]
    have hshift_le_quarter : shift ≤ ε / 4 := by
      have hpow_le : (2 : ℝ) ^ (-(ε ^ 2 * n / 100) - 1) ≤ (2 : ℝ) ^ (-4 * Real.logb 2 (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h400])
      have hpow_eq : (2 : ℝ) ^ (-4 * Real.logb 2 (n : ℝ)) = ((n : ℝ) ^ 4)⁻¹ := by
        rw [show (-4 : ℝ) * Real.logb 2 (n : ℝ) = -(Real.logb 2 (n : ℝ) * ((4 : ℕ) : ℝ)) by ring,
          Real.rpow_neg two_pos.le, Real.rpow_mul two_pos.le,
          Real.rpow_logb two_pos (by norm_num) hn_pos, Real.rpow_natCast]
      have hinv_le : ((n : ℝ) ^ 4)⁻¹ ≤ ε / 4 := by
        have hsqrt_ge_inv : 1 / (n : ℝ) ≤ Real.sqrt (Real.logb 2 (n : ℝ) / n) := by
          have h_div_sq : (1 / (n : ℝ)) ^ 2 ≤ Real.logb 2 (n : ℝ) / n := by
            rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hn_pos]
            nlinarith only [hn100_r, hlog10]
          exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt h_div_sq)
        have hinv4_le : ((n : ℝ) ^ 4)⁻¹ ≤ 5 * (1 / (n : ℝ)) := by
          rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) hn_pos]
          have hpow : (n : ℝ) ≤ (n : ℝ) ^ 4 :=
            le_self_pow₀ (by linarith only [hn100_r]) (by decide)
          linarith only [hpow, hn_pos]
        have h5_le : 5 * (1 / (n : ℝ)) ≤ ε / 4 := by
          have h5s : 5 * (1 / (n : ℝ)) ≤ 5 * Real.sqrt (Real.logb 2 (n : ℝ) / n) := by
            linarith only [hsqrt_ge_inv]
          linarith only [h5s, hε]
        exact hinv4_le.trans h5_le
      exact hshift_le.trans (hpow_le.trans (hpow_eq ▸ hinv_le))
    have hp_mono : shiftUnitInterval pStar hε_nn ≤
        shiftUnitInterval p
          (Real.sqrt_nonneg (Real.logb 2 (Fintype.card (Fin n → ZMod 2)) / Δ)) := by
      rw [← Subtype.coe_le_coe, coe_shiftUnitInterval, coe_shiftUnitInterval]
      refine max_le_max_left 0 ?_
      dsimp [p]
      linarith only [hδp_le, hshift_le_quarter]
    have hprob_mono := prob_blockErasureEvent_mono C hp_mono
    have hsum_le : shift + Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
          Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)) ≤
        (2 : ℝ) ^ (-(ε ^ 2 * n / 100)) := by
      have hadd := add_le_add hshift_le hexp_le
      have h2eq : (2 : ℝ) ^ (-(ε ^ 2 * n / 100) - 1) + (2 : ℝ) ^ (-(ε ^ 2 * n / 100) - 1) =
          (2 : ℝ) ^ (-(ε ^ 2 * n / 100)) := by
        rw [← two_mul]
        nth_rw 1 [← Real.rpow_one (2 : ℝ)]
        rw [← Real.rpow_add two_pos]
        congr 1
        ring
      exact hadd.trans_eq h2eq
    exact hprob_mono.trans (hthm.trans hsum_le)

end ReedMullerCapacityTheorem

section WeakerBitDecayRemark

/-- **Polynomial generalized Hamming weight ratio lower bound**: for all sufficiently large `n` and
every `d ≤ n / 2 + √(n log₂ n)`, every `1 ≤ r ≤ dim RM(n, d)` with
`r ≤ 2 ^ (n - 10 √(n log₂ n))` satisfies `n ^ 10 ≤ d_r(RM(n, d)) / r`. -/
theorem rm_ghw_ratio_ge_pow_ten :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ d : ℕ,
      (d : ℝ) ≤ (n : ℝ) / 2 + Real.sqrt ((n : ℝ) * Real.logb 2 n) →
      ∀ r : ℕ, 1 ≤ r →
        r ≤ Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) →
        (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - 10 * Real.sqrt ((n : ℝ) * Real.logb 2 n)) →
        (n : ℝ) ^ 10 ≤
          (TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) r : ℝ) /
            r := by
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, Real.logb 2 (n : ℝ) / (n : ℝ) ≤ 1 / 400 :=
    logb_two_div_tendsto_zero.eventually (Iic_mem_nhds (by norm_num))
  have h3 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.logb 2 (n : ℝ) :=
    logb_two_tendsto_atTop.eventually (Filter.eventually_ge_atTop 1)
  filter_upwards [ratiorm, h1, h2, h3] with n hratio hn1 hdiv hlog1 d hd r hr1 hr_dim hr_up
  have hn_pos : (0 : ℝ) < n := by positivity
  let ε₀ : ℝ := 10 * Real.sqrt (Real.logb 2 n / n)
  have hε₀_lo : 6 * Real.sqrt (Real.logb 2 n / n) ≤ ε₀ := by
    have hs_nn : 0 ≤ Real.sqrt (Real.logb 2 n / n) := Real.sqrt_nonneg _
    dsimp [ε₀]
    linarith only [hs_nn]
  have hε₀_hi : ε₀ ≤ 1 / 2 := by
    have hsq : Real.sqrt (Real.logb 2 (n : ℝ) / n) ≤ 1 / 20 := by
      have h120 : (1 / 20 : ℝ) ^ 2 = 1 / 400 := by norm_num
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 20), h120]
      exact Real.sqrt_le_sqrt hdiv
    dsimp [ε₀]
    linarith only [hsq]
  have hmul_eq : ε₀ * (n : ℝ) = 10 * Real.sqrt ((n : ℝ) * Real.logb 2 n) := by
    dsimp [ε₀]
    have hsq := sqrt_div_mul_eq (by linarith only [hlog1]) hn_pos
    linarith only [hsq]
  have hr_up' : (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - ε₀ * n) := by
    rw [hmul_eq]
    exact hr_up
  have hres := hratio d hd ε₀ hε₀_lo hε₀_hi r hr1 hr_dim hr_up'
  have hexp_eq : ε₀ ^ 2 * n / 10 = 10 * Real.logb 2 (n : ℝ) := by
    dsimp [ε₀]
    rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith only [hlog1]) hn_pos.le)]
    field_simp [hn_pos.ne']
  have hpow_eq : (2 : ℝ) ^ (ε₀ ^ 2 * n / 10) = (n : ℝ) ^ 10 := by
    rw [hexp_eq, show (10 : ℝ) * Real.logb 2 (n : ℝ) =
        Real.logb 2 (n : ℝ) * ((10 : ℕ) : ℝ) by ring,
      Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hn_pos, Real.rpow_natCast]
  exact hpow_eq ▸ hres

private lemma minGhwRatio_congr {ι : Type*} (C : TauCeti.LinearCode (ZMod 2) ι)
    {M₁ M₂ : ℕ} (h : M₁ = M₂) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) :
    minGhwRatio C M₁ hM₁ = minGhwRatio C M₂ hM₂ := by
  subst h
  rfl

/-- **Block capacity from weaker bit-error decay**: for all sufficiently large `n`,
every `d` with `n / 2 - √(n log₂ n) ≤ d ≤ n / 2 + √(n log₂ n)`, every `a > 0`, and every
`pStar : unitInterval`, if at `p = max 0 (pStar - 20 log 2 / a)` all bit-erasure probabilities are
at most `exp(-(pStar - p) * a * √(n log₂ n))`, then `Δ ≥ n ^ 10` on
`[1, ⌊2 ^ (n - 10 √(n log₂ n))⌋]` and the block-erasure probability at
`max 0 (pStar - (20 log 2 / a + 1 / n ^ 4))` is at most `2 / n ^ 4`. -/
theorem rmcapacity_of_weaker_bit_decay :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ d : ℕ,
      (n : ℝ) / 2 - Real.sqrt ((n : ℝ) * Real.logb 2 n) ≤ d →
      (d : ℝ) ≤ (n : ℝ) / 2 + Real.sqrt ((n : ℝ) * Real.logb 2 n) →
      ∀ a : ℝ, ∀ (ha : 0 < a),
      ∀ pStar : unitInterval,
        let C := TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n
        let p := shiftUnitInterval pStar
          (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) (Real.log_nonneg one_le_two)) ha.le)
        (∀ i : Fin n → ZMod 2,
          (ProbabilityTheory.bernoulliHomMeasure (Fin n → ZMod 2) p).real
            (C.bitErasureEvent i) ≤
            Real.exp (-((pStar : ℝ) - (p : ℝ)) * a * Real.sqrt ((n : ℝ) * Real.logb 2 n))) →
        ∃ hM : 1 ≤ Nat.floor ((2 : ℝ) ^ ((n : ℝ) - 10 * Real.sqrt ((n : ℝ) * Real.logb 2 n))),
          (n : ℝ) ^ 10 ≤ minGhwRatio C _ hM ∧
          (ProbabilityTheory.bernoulliHomMeasure (Fin n → ZMod 2)
              (shiftUnitInterval pStar
                (add_nonneg
                  (div_nonneg
                    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) (Real.log_nonneg one_le_two)) ha.le)
                  (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4))))).real
              (blockErasureEvent C) ≤
            2 / (n : ℝ) ^ 4 := by
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, 10 ≤ n := Filter.eventually_ge_atTop 10
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, 10 ≤ Real.logb 2 (n : ℝ) :=
    logb_two_tendsto_atTop.eventually (Filter.eventually_ge_atTop 10)
  have h3 : ∀ᶠ n : ℕ in Filter.atTop, Real.logb 2 (n : ℝ) / (n : ℝ) ≤ 1 / 400 :=
    logb_two_div_tendsto_zero.eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [h1, h2, h3, rm_ghw_ratio_ge_pow_ten, near_half_dim_ge_two_rpow_sub_ten_sqrt] with
      n hn10 hlog10 hdiv hratio10 hdim_ten d hd_lo hd_hi a ha pStar
  dsimp only
  intro hbit
  let C := TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn10_r : (10 : ℝ) ≤ n := by exact_mod_cast hn10
  have hsqrt_le_half : 10 * Real.sqrt ((n : ℝ) * Real.logb 2 n) ≤ (n : ℝ) / 2 := by
    have hsq : Real.sqrt (Real.logb 2 (n : ℝ) / n) ≤ 1 / 20 := by
      have h120 : (1 / 20 : ℝ) ^ 2 = 1 / 400 := by norm_num
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 20), h120]
      exact Real.sqrt_le_sqrt hdiv
    have hmul := sqrt_div_mul_eq (by linarith only [hlog10]) hn_pos
    nlinarith only [hsq, hmul, hn10_r]
  let M : ℕ := Nat.floor ((2 : ℝ) ^ ((n : ℝ) - 10 * Real.sqrt ((n : ℝ) * Real.logb 2 n)))
  have hM1 : 1 ≤ M := by
    refine (Nat.le_floor_iff (by positivity)).mpr ?_
    rw [Nat.cast_one]
    exact Real.one_le_rpow one_le_two (by linarith only [hsqrt_le_half, hn10_r])
  have hdim_ge : (2 : ℝ) ^ ((n : ℝ) - 10 * Real.sqrt ((n : ℝ) * Real.logb 2 n)) ≤
      (Module.finrank (ZMod 2) C : ℝ) := hdim_ten d hd_lo
  have hM_le_dim : M ≤ Module.finrank (ZMod 2) C := by
    exact_mod_cast (Nat.floor_le (by positivity)).trans hdim_ge
  have hΔ_ge : (n : ℝ) ^ 10 ≤ minGhwRatio C M hM1 := by
    rw [le_minGhwRatio_iff]
    intro r hr1 hrM
    have hr_up : (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - 10 * Real.sqrt ((n : ℝ) * Real.logb 2 n)) :=
      (Nat.cast_le.mpr hrM).trans (Nat.floor_le (by positivity))
    exact hratio10 d hd_hi r hr1 (hrM.trans hM_le_dim) hr_up
  refine ⟨hM1, hΔ_ge, ?_⟩
  let hs₀ : 0 ≤ 20 * Real.log 2 / a :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg one_le_two)) ha.le
  let hs₁ : 0 ≤ 20 * Real.log 2 / a + 1 / (n : ℝ) ^ 4 :=
    add_nonneg hs₀ (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg n) 4))
  by_cases hp_lt : (pStar : ℝ) < 20 * Real.log 2 / a
  · have hp_lt₁ : (pStar : ℝ) < 20 * Real.log 2 / a + 1 / (n : ℝ) ^ 4 := by
      have hpos4 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 4 := by positivity
      linarith only [hp_lt, hpos4]
    have hshift0 : shiftUnitInterval pStar hs₁ = 0 :=
      Subtype.ext (coe_shiftUnitInterval_of_lt pStar hs₁ hp_lt₁)
    rw [hshift0, prob_blockErasureEvent_zero]
    positivity
  · push Not at hp_lt
    let p := shiftUnitInterval pStar hs₀
    have hp_coe : (p : ℝ) = (pStar : ℝ) - 20 * Real.log 2 / a :=
      coe_shiftUnitInterval_of_le pStar hs₀ hp_lt
    let δ_val : ℝ := (2 : ℝ) ^ (-20 * Real.sqrt ((n : ℝ) * Real.logb 2 n))
    have hδ_nn : 0 ≤ δ_val := by positivity
    have hδ_le_one : δ_val ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos one_le_two ?_
      have hsq_nn := Real.sqrt_nonneg ((n : ℝ) * Real.logb 2 n)
      linarith only [hsq_nn]
    let δ : unitInterval := ⟨δ_val, hδ_nn, hδ_le_one⟩
    have hsqrt_δ : Real.sqrt (δ : ℝ) =
        (2 : ℝ) ^ (-10 * Real.sqrt ((n : ℝ) * Real.logb 2 n)) := by
      dsimp [δ, δ_val]
      have heq : -20 * Real.sqrt ((n : ℝ) * Real.logb 2 n) =
          (-10 * Real.sqrt ((n : ℝ) * Real.logb 2 n)) +
            (-10 * Real.sqrt ((n : ℝ) * Real.logb 2 n)) := by ring
      rw [heq, Real.rpow_add two_pos, ← sq, Real.sqrt_sq (by positivity)]
    have hcard : Fintype.card (Fin n → ZMod 2) = 2 ^ n := card_fin_zmod_two n
    have hN10 : 10 ≤ Fintype.card (Fin n → ZMod 2) := by
      rw [hcard]
      exact (by decide : 10 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hmul_eq : Real.sqrt (δ : ℝ) * Fintype.card (Fin n → ZMod 2) =
        (2 : ℝ) ^ ((n : ℝ) - 10 * Real.sqrt ((n : ℝ) * Real.logb 2 n)) := by
      rw [hsqrt_δ, hcard]
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add two_pos, mul_comm]
      ring_nf
    have hM_eq : Nat.floor (Real.sqrt (δ : ℝ) * Fintype.card (Fin n → ZMod 2)) = M := by
      rw [hmul_eq]
    have hM_bit : 1 ≤ Nat.floor (Real.sqrt (δ : ℝ) * Fintype.card (Fin n → ZMod 2)) :=
      hM_eq ▸ hM1
    have hbit_δ : ∀ i : Fin n → ZMod 2,
        (ProbabilityTheory.bernoulliHomMeasure (Fin n → ZMod 2) p).real
          (C.bitErasureEvent i) ≤ (δ : ℝ) := by
      intro i
      refine (hbit i).trans_eq ?_
      dsimp [δ, δ_val]
      rw [hp_coe, Real.rpow_def_of_pos two_pos]
      congr 1
      field_simp [ha.ne']
      ring
    have hbt := bittoblock hN10 C p δ (hmul_eq.symm ▸ hdim_ge) hbit_δ hM_bit
    dsimp only at hbt
    set M_bit := Nat.floor (Real.sqrt (δ : ℝ) * Fintype.card (Fin n → ZMod 2))
    set Δ_bit := minGhwRatio C M_bit hM_bit
    set shift_bit := Real.sqrt (Real.logb 2 (Fintype.card (Fin n → ZMod 2)) / Δ_bit)
    have hΔ_eq : Δ_bit = minGhwRatio C M hM1 := minGhwRatio_congr C hM_eq hM_bit hM1
    have hΔ_bit_ge : (n : ℝ) ^ 10 ≤ Δ_bit := hΔ_eq ▸ hΔ_ge
    have hlog_card_eq : Real.logb 2 (Fintype.card (Fin n → ZMod 2)) = (n : ℝ) := by
      rw [hcard]
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) n, Real.logb_rpow two_pos (by norm_num)]
    have hshift_le : shift_bit ≤ 1 / (n : ℝ) ^ 4 := by
      dsimp [shift_bit]
      rw [hlog_card_eq]
      have hdiv_le : (n : ℝ) / Δ_bit ≤ 1 / (n : ℝ) ^ 8 := by
        have h_le10 : (n : ℝ) / Δ_bit ≤ (n : ℝ) / (n : ℝ) ^ 10 :=
          div_le_div_of_nonneg_left hn_pos.le (by positivity) hΔ_bit_ge
        refine h_le10.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have h9 : (n : ℝ) * (n : ℝ) ^ 8 = (n : ℝ) ^ 9 := by ring
        rw [h9]
        exact pow_le_pow_right₀ (by linarith only [hn10_r]) (by omega)
      have hsq : Real.sqrt ((n : ℝ) / Δ_bit) ≤ Real.sqrt (1 / (n : ℝ) ^ 8) :=
        Real.sqrt_le_sqrt hdiv_le
      refine hsq.trans_eq ?_
      rw [show 1 / (n : ℝ) ^ 8 = (1 / (n : ℝ) ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hsqrt_δ_le : Real.sqrt (δ : ℝ) ≤ 1 / (n : ℝ) ^ 4 := by
      rw [hsqrt_δ]
      have hlog_le_sqrt : 4 * Real.logb 2 (n : ℝ) ≤ 10 * Real.sqrt ((n : ℝ) * Real.logb 2 n) := by
        have hlog_le_n : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
          have h_400 : Real.logb 2 (n : ℝ) ≤ (n : ℝ) / 400 :=
            (div_le_iff₀ hn_pos).mp hdiv |>.trans_eq (by ring)
          linarith only [h_400, hn_pos]
        have hsq : (4 * Real.logb 2 (n : ℝ)) ^ 2 ≤
            (10 * Real.sqrt ((n : ℝ) * Real.logb 2 n)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) := by linarith only [hlog10]
          calc (4 : ℝ) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 2
              ≤ 16 * ((n : ℝ) * Real.logb 2 n) := by
                have hsq_le : (Real.logb 2 (n : ℝ)) ^ 2 ≤ (n : ℝ) * Real.logb 2 n := by
                  rw [sq]
                  exact mul_le_mul_of_nonneg_right hlog_le_n hlog_nn
                linarith only [hsq_le]
            _ ≤ 10 ^ 2 * ((n : ℝ) * Real.logb 2 n) := by
                have hm_nn : 0 ≤ (n : ℝ) * Real.logb 2 n := mul_nonneg hn_pos.le hlog_nn
                linarith only [hm_nn]
        have hpos_r : 0 ≤ 10 * Real.sqrt ((n : ℝ) * Real.logb 2 n) :=
          mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
        exact le_of_sq_le_sq hsq hpos_r
      have hpow_le : (2 : ℝ) ^ (-10 * Real.sqrt ((n : ℝ) * Real.logb 2 n)) ≤
          (2 : ℝ) ^ (-4 * Real.logb 2 (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hlog_le_sqrt])
      refine hpow_le.trans_eq ?_
      rw [show (-4 : ℝ) * Real.logb 2 (n : ℝ) = -(Real.logb 2 (n : ℝ) * ((4 : ℕ) : ℝ)) by ring,
        Real.rpow_neg two_pos.le, Real.rpow_mul two_pos.le,
        Real.rpow_logb two_pos (by norm_num) hn_pos, Real.rpow_natCast, one_div]
    have hp_mono : shiftUnitInterval pStar hs₁ ≤
        shiftUnitInterval p
          (Real.sqrt_nonneg (Real.logb 2 (Fintype.card (Fin n → ZMod 2)) / Δ_bit)) := by
      rw [← Subtype.coe_le_coe, coe_shiftUnitInterval, coe_shiftUnitInterval, hp_coe]
      refine max_le_max_left 0 ?_
      linarith only [hshift_le]
    have hprob_mono := prob_blockErasureEvent_mono C hp_mono
    have hfin : (ProbabilityTheory.bernoulliHomMeasure (Fin n → ZMod 2)
        (shiftUnitInterval pStar hs₁)).real (blockErasureEvent C) ≤ 2 / (n : ℝ) ^ 4 :=
      calc (ProbabilityTheory.bernoulliHomMeasure (Fin n → ZMod 2)
              (shiftUnitInterval pStar hs₁)).real (blockErasureEvent C)
          ≤ (ProbabilityTheory.bernoulliHomMeasure (Fin n → ZMod 2)
              (shiftUnitInterval p (Real.sqrt_nonneg
                (Real.logb 2 (Fintype.card (Fin n → ZMod 2)) / Δ_bit)))).real
              (blockErasureEvent C) := hprob_mono
        _ ≤ Real.sqrt (δ : ℝ) + shift_bit := hbt
        _ ≤ 1 / (n : ℝ) ^ 4 + 1 / (n : ℝ) ^ 4 := add_le_add hsqrt_δ_le hshift_le
        _ = 2 / (n : ℝ) ^ 4 := by ring
    exact hfin

end WeakerBitDecayRemark

section Witness

/-- Every nontrivial proper binary Reed–Muller code (`d < n`) admits an extrinsic bit-erasure
half-threshold `pStar ∈ (0, 1)` at any coordinate `i₀ : Fin n → ZMod 2`. -/
theorem exists_extrinsicBitHalfThreshold_reedMullerCode {n d : ℕ} (hdn : d < n)
    (i₀ : Fin n → ZMod 2) :
    ∃ pStar : unitInterval, 0 < (pStar : ℝ) ∧ (pStar : ℝ) < 1 ∧
      IsExtrinsicBitHalfThreshold (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) i₀ pStar := by
  let C := TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n
  have hdim_eq : Module.finrank (ZMod 2) C = ∑ k ∈ Finset.range (d + 1), n.choose k :=
    ReedMuller.finrank_reedMullerCode_zmod_two n d
  have hbot : C ≠ ⊥ := by
    intro h
    have h0 : Module.finrank (ZMod 2) C = 0 := by rw [h]; simp
    have hpos : 0 < ∑ k ∈ Finset.range (d + 1), n.choose k :=
      Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ d), by simp⟩
    omega
  have htop : C ≠ ⊤ := by
    intro h
    have hfull : Module.finrank (ZMod 2) C = 2 ^ n := by
      rw [h, finrank_top, Module.finrank_fintype_fun_eq_card, card_fin_zmod_two]
    have hlt : ∑ k ∈ Finset.range (d + 1), n.choose k <
        ∑ k ∈ Finset.range (n + 1), n.choose k := by
      have hsub : Finset.range (d + 1) ⊆ Finset.range (n + 1) :=
        Finset.range_mono (Nat.succ_le_succ hdn.le)
      refine Finset.sum_lt_sum_of_subset hsub (Finset.mem_range.mpr (Nat.lt_succ_self n))
        (by simp; omega) (by simp) (fun _ _ _ ↦ Nat.zero_le _)
    rw [Nat.sum_range_choose] at hlt
    omega
  have h2trans : MulAction.IsMultiplyPretransitive
      (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) (Fin n → ZMod 2) 2 :=
    ReedMuller.isMultiplyPretransitive_permutationAut_reedMullerCode (ZMod 2) (d : ℤ) n
  have : MulAction.IsMultiplyPretransitive
      (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) (Fin n → ZMod 2) 2 := h2trans
  have h1trans : MulAction.IsPretransitive
      (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) (Fin n → ZMod 2) :=
    MulAction.isPretransitive_of_is_two_pretransitive
  obtain ⟨pStar, hp0, hp1, hpStar⟩ :=
    TauCeti.LinearCode.exists_extrinsicBitThreshold_eq_half C hbot htop h1trans i₀
  exact ⟨pStar, hp0, hp1, (isExtrinsicBitHalfThreshold_def C i₀ pStar).mpr hpStar⟩

private lemma sum_eval_rm4_three_eq_zero {f : (Fin 4 → ZMod 2) → ZMod 2}
    (hf : f ∈ TauCeti.reedMullerCode (ZMod 2) 3 4) :
    ∑ x : Fin 4 → ZMod 2, f x = 0 := by
  have hmem : f ∈ Submodule.span (ZMod 2)
      ((TauCeti.monomialFun (ZMod 2)) ''
        (TauCeti.reducedExponentsLE 2 3 4 : Set (Fin 4 → ℕ))) := by
    simpa [TauCeti.reedMullerCode_def, ZMod.card] using hf
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by simp [Finset.sum_add_distrib, ha, hb])
    (fun a _ _ hx ↦ by simp [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx]) hmem
  rintro _ ⟨i, hi, rfl⟩
  rw [Finset.mem_coe, TauCeti.mem_reducedExponentsLE_iff] at hi
  have hsum_le : ∑ j : Fin 4, i j ≤ 3 := by exact_mod_cast hi.2
  have hnot_all : ¬ ∀ j : Fin 4, 1 ≤ i j := by
    intro hall
    have hsum : 4 ≤ ∑ j : Fin 4, i j := by
      calc (4 : ℕ) = ∑ _ : Fin 4, 1 := by simp
        _ ≤ ∑ j : Fin 4, i j := Finset.sum_le_sum fun j _ ↦ hall j
    omega
  push Not at hnot_all
  obtain ⟨j₀, hj₀⟩ := hnot_all
  have hj₀_eq : i j₀ = 0 := by omega
  have hsum_eq : ∑ x : Fin 4 → ZMod 2, TauCeti.monomialFun (ZMod 2) i x =
      ∏ j : Fin 4, ∑ v : ZMod 2, v ^ i j := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [TauCeti.monomialFun_apply]
  rw [hsum_eq]
  refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
  rw [hj₀_eq]
  decide

private lemma linearMap_eval_mem_rm4_one (φ : (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    (fun x ↦ 1 + φ x) ∈ TauCeti.reedMullerCode (ZMod 2) 1 4 := by
  have h0 : TauCeti.monomialFun (ZMod 2) (0 : Fin 4 → ℕ) ∈
      TauCeti.reedMullerCode (ZMod 2) 1 4 :=
    TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) (by simp)
  have h1 : ∀ j : Fin 4,
      TauCeti.monomialFun (ZMod 2) (Pi.single j 1) ∈
        TauCeti.reedMullerCode (ZMod 2) 1 4 := fun j ↦
    TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) (by simp)
  have heq : (fun x : Fin 4 → ZMod 2 ↦ 1 + φ x) =
      TauCeti.monomialFun (ZMod 2) (0 : Fin 4 → ℕ) +
        ∑ j : Fin 4, φ (Pi.single j 1) • TauCeti.monomialFun (ZMod 2) (Pi.single j 1) := by
    ext x
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      TauCeti.monomialFun_zero, Pi.one_apply]
    congr 1
    have hx : x = ∑ j : Fin 4, x j • Pi.single j (1 : ZMod 2) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    congr 1
    rw [TauCeti.monomialFun_apply]
    simp [Pi.single_apply]
  rw [heq]
  exact Submodule.add_mem _ h0
    (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (h1 j))

private lemma rm4_two_mul_one_mem_three {c h : (Fin 4 → ZMod 2) → ZMod 2}
    (hc : c ∈ TauCeti.reedMullerCode (ZMod 2) 2 4)
    (hh : h ∈ TauCeti.reedMullerCode (ZMod 2) 1 4) :
    c * h ∈ TauCeti.reedMullerCode (ZMod 2) 3 4 := by
  have hc_span : c ∈ Submodule.span (ZMod 2)
      ((TauCeti.monomialFun (ZMod 2)) ''
        (TauCeti.reducedExponentsLE 2 2 4 : Set (Fin 4 → ℕ))) := by
    simpa [TauCeti.reedMullerCode_def, ZMod.card] using hc
  have hh_span : h ∈ Submodule.span (ZMod 2)
      ((TauCeti.monomialFun (ZMod 2)) ''
        (TauCeti.reducedExponentsLE 2 1 4 : Set (Fin 4 → ℕ))) := by
    simpa [TauCeti.reedMullerCode_def, ZMod.card] using hh
  refine Submodule.span_induction
    (p := fun c _ ↦ c * h ∈ TauCeti.reedMullerCode (ZMod 2) 3 4)
    ?_ (by rw [zero_mul]; exact Submodule.zero_mem _)
    (fun x y _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
    (fun a x _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx) hc_span
  rintro _ ⟨i, hi, rfl⟩
  rw [Finset.mem_coe, TauCeti.mem_reducedExponentsLE_iff] at hi
  have hi' : ∑ k : Fin 4, i k ≤ 2 := by exact_mod_cast hi.2
  refine Submodule.span_induction
    (p := fun h _ ↦ TauCeti.monomialFun (ZMod 2) i * h ∈ TauCeti.reedMullerCode (ZMod 2) 3 4)
    ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
    (fun x y _ _ hx hy ↦ by rw [mul_add]; exact Submodule.add_mem _ hx hy)
    (fun a x _ hx ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx) hh_span
  rintro _ ⟨j, hj, rfl⟩
  rw [Finset.mem_coe, TauCeti.mem_reducedExponentsLE_iff] at hj
  have hj' : ∑ k : Fin 4, j k ≤ 1 := by exact_mod_cast hj.2
  rw [← TauCeti.monomialFun_add]
  refine TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) ?_
  calc ∑ k : Fin 4, (i + j) k = ∑ k : Fin 4, i k + ∑ k : Fin 4, j k := by
        simp [Finset.sum_add_distrib]
    _ ≤ 3 := by omega

private lemma rm4_two_weight_four_collinear {c : (Fin 4 → ZMod 2) → ZMod 2}
    (hc : c ∈ TauCeti.reedMullerCode (ZMod 2) 2 4) (hc0 : c 0 = 1)
    {a b d : Fin 4 → ZMod 2} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hd0 : d ≠ 0)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hsupp : ∀ x : Fin 4 → ZMod 2, c x ≠ 0 → x = 0 ∨ x = a ∨ x = b ∨ x = d) :
    d = a + b := by
  by_contra hne
  have hsum_ne : a + b + d ≠ 0 := by
    intro h0
    apply hne
    have h1 : a + b + d + (a + b) = 0 + (a + b) := congrArg (· + (a + b)) h0
    have h2 : ∀ u : Fin 4 → ZMod 2, u + u = 0 := fun u ↦ by
      ext k; simp [CharTwo.add_self_eq_zero]
    calc d = d + (a + b + (a + b)) := by rw [h2, add_zero]
      _ = a + b + d + (a + b) := by abel
      _ = a + b := by rw [h1, zero_add]
  let v : Fin 3 → (Fin 4 → ZMod 2) := ![a, b, d]
  have hli : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hcases : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    have hsum : g 0 • a + g 1 • b + g 2 • d = 0 := by
      simpa [v, Fin.sum_univ_three, add_assoc] using hg
    rcases hcases (g 0) with h0 | h0 <;> rcases hcases (g 1) with h1 | h1 <;>
      rcases hcases (g 2) with h2 | h2
    · fin_cases i <;> simp [h0, h1, h2]
    · exfalso; simp only [h0, h1, h2, zero_smul, one_smul, zero_add] at hsum; exact hd0 hsum
    · exfalso; simp only [h0, h1, h2, zero_smul, one_smul, zero_add, add_zero] at hsum
      exact hb0 hsum
    · exfalso; simp only [h0, h1, h2, zero_smul, one_smul, zero_add] at hsum
      have : b = d := by
        have := congrArg (· + d) hsum
        have h2d : d + d = 0 := by ext k; simp [CharTwo.add_self_eq_zero]
        simpa [add_assoc, h2d] using this
      exact hbd this
    · exfalso; simp only [h0, h1, h2, zero_smul, one_smul, add_zero] at hsum; exact ha0 hsum
    · exfalso; simp only [h0, h1, h2, zero_smul, one_smul, add_zero] at hsum
      have : a = d := by
        have := congrArg (· + d) hsum
        have h2d : d + d = 0 := by ext k; simp [CharTwo.add_self_eq_zero]
        simpa [add_assoc, h2d] using this
      exact had this
    · exfalso; simp only [h0, h1, h2, zero_smul, one_smul, add_zero] at hsum
      have : a = b := by
        have := congrArg (· + b) hsum
        have h2b : b + b = 0 := by ext k; simp [CharTwo.add_self_eq_zero]
        simpa [add_assoc, h2b] using this
      exact hab this
    · exfalso; simp only [h0, h1, h2, one_smul] at hsum; exact hsum_ne hsum
  let B := Module.Basis.span hli
  let φ₀ : Submodule.span (ZMod 2) (Set.range v) →ₗ[ZMod 2] ZMod 2 :=
    B.constr (ZMod 2) (fun _ ↦ 1)
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (Submodule.span (ZMod 2) (Set.range v))
  let φ : (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    φ₀.comp (Submodule.projectionOnto _ K hK)
  have hφv : ∀ i : Fin 3, φ (v i) = 1 := fun i ↦ by
    have hmem : v i ∈ Submodule.span (ZMod 2) (Set.range v) := Submodule.subset_span ⟨i, rfl⟩
    change φ₀ ((Submodule.projectionOnto _ K hK) (v i)) = 1
    rw [Submodule.projectionOnto_apply_left hK ⟨v i, hmem⟩]
    have hv_eq : (⟨v i, hmem⟩ : Submodule.span (ZMod 2) (Set.range v)) = B i := by
      simp [B, Module.Basis.span_apply]
    rw [hv_eq]
    simp [φ₀]
  have hφa : φ a = 1 := hφv 0
  have hφb : φ b = 1 := hφv 1
  have hφd : φ d = 1 := hφv 2
  let h : (Fin 4 → ZMod 2) → ZMod 2 := fun x ↦ 1 + φ x
  have hh : h ∈ TauCeti.reedMullerCode (ZMod 2) 1 4 := linearMap_eval_mem_rm4_one φ
  have hsum0 := sum_eval_rm4_three_eq_zero (rm4_two_mul_one_mem_three hc hh)
  have hsum_single : ∑ x : Fin 4 → ZMod 2, (c * h) x = (c * h) 0 := by
    refine Finset.sum_eq_single 0 (fun x _ hx0 ↦ ?_)
      (fun h0 ↦ False.elim (h0 (Finset.mem_univ 0)))
    by_cases hcx : c x = 0
    · simp [hcx]
    · have hone : (1 : ZMod 2) + 1 = 0 := by decide
      rcases hsupp x hcx with rfl | rfl | rfl | rfl
      · exact False.elim (hx0 rfl)
      · simp [h, hφa, hone]
      · simp [h, hφb, hone]
      · simp [h, hφd, hone]
  rw [hsum_single] at hsum0
  have hch0 : (c * h) 0 = 1 := by simp [h, hc0]
  rw [hch0] at hsum0
  exact one_ne_zero hsum0

private noncomputable def rm4ErasedFinset
    (ω' : ({(0 : Fin 4 → ZMod 2)}ᶜ : Set (Fin 4 → ZMod 2)) → Bool) :
    Finset ({(0 : Fin 4 → ZMod 2)}ᶜ : Set (Fin 4 → ZMod 2)) := by
  classical
  exact Finset.univ.filter fun j ↦ ω' j = true

private lemma mem_rm4ErasedFinset
    {ω' : ({(0 : Fin 4 → ZMod 2)}ᶜ : Set (Fin 4 → ZMod 2)) → Bool}
    {j : ({(0 : Fin 4 → ZMod 2)}ᶜ : Set (Fin 4 → ZMod 2))} :
    j ∈ rm4ErasedFinset ω' ↔ ω' j = true := by
  classical
  simp [rm4ErasedFinset]

private def rm4OmegaPair
    (a b : ({(0 : Fin 4 → ZMod 2)}ᶜ : Set (Fin 4 → ZMod 2))) :
    ({(0 : Fin 4 → ZMod 2)}ᶜ : Set (Fin 4 → ZMod 2)) → Bool :=
  fun j ↦ decide (j.1 = a.1 ∨ j.1 = b.1 ∨ j.1 = a.1 + b.1)

private lemma rm4_two_omegaPair_eq
    {ω' : ({(0 : Fin 4 → ZMod 2)}ᶜ : Set (Fin 4 → ZMod 2)) → Bool}
    {a b d : ({(0 : Fin 4 → ZMod 2)}ᶜ : Set (Fin 4 → ZMod 2))}
    (hS : rm4ErasedFinset ω' = {a, b, d}) (hd_eq : d.1 = a.1 + b.1) :
    ω' = rm4OmegaPair a b := by
  ext j
  have hj_mem : ω' j = true ↔ j ∈ rm4ErasedFinset ω' := mem_rm4ErasedFinset.symm
  cases hωj : ω' j
  · symm
    rw [Bool.eq_false_iff]
    intro htr
    have hnot : j ∉ rm4ErasedFinset ω' := by simp [mem_rm4ErasedFinset, hωj]
    rw [hS] at hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp only [rm4OmegaPair, decide_eq_true_eq] at htr
    rcases htr with h1 | h1 | h1
    · exact hnot.1 (Subtype.ext h1)
    · exact hnot.2.1 (Subtype.ext h1)
    · exact hnot.2.2 (Subtype.ext (h1.trans hd_eq.symm))
  · symm
    have hj_in : j ∈ rm4ErasedFinset ω' := hj_mem.mp hωj
    rw [hS] at hj_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj_in
    simp only [rm4OmegaPair, decide_eq_true_eq]
    rcases hj_in with rfl | rfl | rfl
    · left; rfl
    · right; left; rfl
    · right; right; exact hd_eq

private lemma rm4_two_extrinsic_card_pair_le
    {ω' : ({(0 : Fin 4 → ZMod 2)}ᶜ : Set (Fin 4 → ZMod 2)) → Bool}
    (hω' : ω' ∈ (TauCeti.reedMullerCode (ZMod 2) 2 4).extrinsicBitErasureEvent 0) :
    3 ≤ (rm4ErasedFinset ω').card ∧
      ((rm4ErasedFinset ω').card = 3 →
        ∃ a b : ({(0 : Fin 4 → ZMod 2)}ᶜ : Set (Fin 4 → ZMod 2)),
          ω' = rm4OmegaPair a b) := by
  classical
  let C := TauCeti.reedMullerCode (ZMod 2) 2 4
  let ι' := ({(0 : Fin 4 → ZMod 2)}ᶜ : Set (Fin 4 → ZMod 2))
  rw [TauCeti.LinearCode.mem_extrinsicBitErasureEvent] at hω'
  rcases hω' with ⟨c, hcC, hc0, hsupp⟩
  have hne : c ≠ 0 := fun h ↦ hc0 (by simp [h])
  have hmin : 4 ≤ hammingNorm c := by
    have hm := Set.hammingMinDist_le_hammingNorm
      (C := (C : Set ((Fin 4 → ZMod 2) → ZMod 2))) C.zero_mem hcC hne
    have hdm : (C : Set ((Fin 4 → ZMod 2) → ZMod 2)).hammingMinDist = 4 := by
      simpa [C] using TauCeti.hammingMinDist_reedMullerCode_zmod_two (r := 2) (m := 4) (by omega)
    omega
  let S_c : Finset ι' := Finset.univ.filter fun j : ι' ↦ c j.1 ≠ 0
  have hS_c_sub : S_c ⊆ rm4ErasedFinset ω' := fun j hj ↦ by
    simp only [S_c, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact mem_rm4ErasedFinset.mpr (hsupp j.1 j.2 hj)
  have hS_c_card : 3 ≤ S_c.card := by
    have hnorm : hammingNorm c = (Finset.univ.filter fun x : Fin 4 → ZMod 2 ↦ c x ≠ 0).card :=
      rfl
    have hsplit : (Finset.univ.filter fun x : Fin 4 → ZMod 2 ↦ c x ≠ 0).card ≤ S_c.card + 1 := by
      have hmap : Finset.univ.filter (fun x : Fin 4 → ZMod 2 ↦ c x ≠ 0) ⊆
          insert (0 : Fin 4 → ZMod 2) (S_c.map ⟨Subtype.val, Subtype.val_injective⟩) := by
        intro x hx
        by_cases hx0 : x = 0
        · exact hx0 ▸ Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨x, hx0⟩, ?_, rfl⟩)
          simpa [S_c] using (Finset.mem_filter.mp hx).2
      calc (Finset.univ.filter fun x : Fin 4 → ZMod 2 ↦ c x ≠ 0).card
          ≤ (insert (0 : Fin 4 → ZMod 2)
              (S_c.map ⟨Subtype.val, Subtype.val_injective⟩)).card := Finset.card_le_card hmap
        _ ≤ (S_c.map ⟨Subtype.val, Subtype.val_injective⟩).card + 1 := Finset.card_insert_le _ _
        _ = S_c.card + 1 := by simp
    omega
  refine ⟨hS_c_card.trans (Finset.card_le_card hS_c_sub), fun h3 ↦ ?_⟩
  have hS_c_le : S_c.card ≤ (rm4ErasedFinset ω').card := Finset.card_le_card hS_c_sub
  have hS_eq : S_c = rm4ErasedFinset ω' :=
    Finset.eq_of_subset_of_card_le hS_c_sub (by omega)
  have hS_c_eq3 : S_c.card = 3 := by omega
  rcases Finset.card_eq_three.mp hS_c_eq3 with ⟨a, b, d, hab, had, hbd, hS_c_set⟩
  have hc0_one : c 0 = 1 := by
    have hcases : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    rcases hcases (c 0) with h | h
    · exact False.elim (hc0 h)
    · exact h
  have hd_eq : d.1 = a.1 + b.1 := by
    refine rm4_two_weight_four_collinear hcC hc0_one a.2 b.2 d.2
      (fun h ↦ hab (Subtype.ext h)) (fun h ↦ had (Subtype.ext h)) (fun h ↦ hbd (Subtype.ext h))
      fun x hcx ↦ ?_
    by_cases hx0 : x = 0
    · left; exact hx0
    · have hx_mem : (⟨x, hx0⟩ : ι') ∈ S_c := by simp [S_c, hcx]
      rw [hS_c_set] at hx_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
      rcases hx_mem with h | h | h
      · right; left; exact congrArg Subtype.val h
      · right; right; left; exact congrArg Subtype.val h
      · right; right; right; exact congrArg Subtype.val h
  exact ⟨a, b, rm4_two_omegaPair_eq (hS_eq ▸ hS_c_set) hd_eq⟩

private lemma rm4_card_compl_eq_fifteen :
    Fintype.card ({(0 : Fin 4 → ZMod 2)}ᶜ : Set (Fin 4 → ZMod 2)) = 15 := by
  classical
  rw [Fintype.card_compl_set, card_fin_zmod_two, Fintype.card_unique]
  norm_num

private lemma rm4_two_bernoulli_singleton
    (ω' : ({(0 : Fin 4 → ZMod 2)}ᶜ : Set (Fin 4 → ZMod 2)) → Bool) :
    (ProbabilityTheory.bernoulliHomMeasure ({(0 : Fin 4 → ZMod 2)}ᶜ : Set (Fin 4 → ZMod 2))
        ⟨1 / 5, by norm_num, by norm_num⟩).real {ω'} =
      (1 / 5 : ℝ) ^ (rm4ErasedFinset ω').card *
        (4 / 5 : ℝ) ^ (15 - (rm4ErasedFinset ω').card) := by
  classical
  let ι' := ({(0 : Fin 4 → ZMod 2)}ᶜ : Set (Fin 4 → ZMod 2))
  let p₀ : unitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
  rw [ProbabilityTheory.bernoulliHomMeasure_def ι' p₀,
    ProbabilityTheory.bernoulliProdMeasure_real_singleton]
  have hprod_split :
      ∏ i : ι', (if ω' i = true then (p₀ : ℝ) else 1 - (p₀ : ℝ)) =
        (∏ _ ∈ rm4ErasedFinset ω', (p₀ : ℝ)) *
          ∏ _ ∈ (Finset.univ.filter fun j : ι' ↦ ω' j ≠ true), (1 - (p₀ : ℝ)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : ι' ↦ ω' j = true)
      (fun i ↦ if ω' i = true then (p₀ : ℝ) else 1 - (p₀ : ℝ))]
    have hfilt_eq : Finset.univ.filter (fun j : ι' ↦ ω' j = true) = rm4ErasedFinset ω' := by
      ext j
      rw [Finset.mem_filter, mem_rm4ErasedFinset]
      simp
    rw [hfilt_eq]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [mem_rm4ErasedFinset.mp hj]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [(Finset.mem_filter.mp hj).2]
  rw [hprod_split, Finset.prod_const, Finset.prod_const]
  have hcompl_card :
      (Finset.univ.filter fun j : ι' ↦ ω' j ≠ true).card = 15 - (rm4ErasedFinset ω').card := by
    have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun j : ι' ↦ ω' j = true)
    have hfilt_eq : Finset.univ.filter (fun j : ι' ↦ ω' j = true) = rm4ErasedFinset ω' := by
      ext j
      rw [Finset.mem_filter, mem_rm4ErasedFinset]
      simp
    rw [Finset.card_univ, rm4_card_compl_eq_fifteen, hfilt_eq,
      Finset.filter_congr (q := fun j : ι' ↦ ω' j ≠ true) (fun _ _ ↦ Iff.rfl)] at hadd
    omega
  rw [hcompl_card]
  have hp₀ : (p₀ : ℝ) = 1 / 5 := rfl
  have hq₀ : 1 - (p₀ : ℝ) = 4 / 5 := by rw [hp₀]; norm_num
  rw [hp₀, hq₀]

private noncomputable def rm4FilterCard (k : ℕ) :
    Finset (({(0 : Fin 4 → ZMod 2)}ᶜ : Set (Fin 4 → ZMod 2)) → Bool) := by
  classical
  exact Finset.univ.filter fun ω' ↦ (rm4ErasedFinset ω').card = k

private lemma mem_rm4FilterCard
    {k : ℕ} {ω' : ({(0 : Fin 4 → ZMod 2)}ᶜ : Set (Fin 4 → ZMod 2)) → Bool} :
    ω' ∈ rm4FilterCard k ↔ (rm4ErasedFinset ω').card = k := by
  classical
  simp [rm4FilterCard]

private lemma rm4_two_card_filterCard (k : ℕ) :
    (rm4FilterCard k).card = (15 : ℕ).choose k := by
  classical
  let ι' := ({(0 : Fin 4 → ZMod 2)}ᶜ : Set (Fin 4 → ZMod 2))
  let e : {ω' : ι' → Bool // (rm4ErasedFinset ω').card = k} ≃
      {s : Finset ι' // s.card = k} :=
    { toFun := fun ω' ↦ ⟨rm4ErasedFinset ω'.1, ω'.2⟩
      invFun := fun s ↦ ⟨fun j ↦ decide (j ∈ s.1), by
        have : rm4ErasedFinset (fun j ↦ decide (j ∈ s.1)) = s.1 := by
          ext j
          rw [mem_rm4ErasedFinset]
          simp
        rw [this]; exact s.2⟩
      left_inv := fun ω' ↦ Subtype.ext (by
        ext j
        dsimp only
        by_cases hj : ω'.1 j = true
        · simp [hj, mem_rm4ErasedFinset.mpr hj]
        · simp [Bool.eq_false_iff.mpr hj, mt mem_rm4ErasedFinset.mp hj])
      right_inv := fun s ↦ Subtype.ext (by ext j; rw [mem_rm4ErasedFinset]; simp) }
  have hc1 := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_subtype] at hc1
  have hfilt_eq : (Finset.univ.filter fun ω' : ι' → Bool ↦ (rm4ErasedFinset ω').card = k) =
      rm4FilterCard k := by
    ext ω'
    rw [Finset.mem_filter, mem_rm4FilterCard]
    simp
  have hpow : (Finset.univ.filter fun s : Finset ι' ↦ s.card = k) =
      Finset.powersetCard k (Finset.univ : Finset ι') := by
    ext s; simp [Finset.mem_powersetCard]
  rw [hfilt_eq, hpow, Finset.card_powersetCard, Finset.card_univ,
    rm4_card_compl_eq_fifteen] at hc1
  exact hc1

private lemma rm4_two_prob_le_three :
    (ProbabilityTheory.bernoulliHomMeasure ({(0 : Fin 4 → ZMod 2)}ᶜ : Set (Fin 4 → ZMod 2))
        ⟨1 / 5, by norm_num, by norm_num⟩).real
      {ω' | (rm4ErasedFinset ω').card ≤ 3} =
      1179 * (4 : ℝ) ^ 12 / (5 : ℝ) ^ 15 := by
  classical
  let ι' := ({(0 : Fin 4 → ZMod 2)}ᶜ : Set (Fin 4 → ZMod 2))
  let p₀ : unitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
  let μ := ProbabilityTheory.bernoulliHomMeasure ι' p₀
  have hpart : {ω' : ι' → Bool | (rm4ErasedFinset ω').card ≤ 3} =
      ⋃ k ∈ Finset.range 4, (rm4FilterCard k : Set (ι' → Bool)) := by
    ext ω'
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h ↦ ⟨(rm4ErasedFinset ω').card, by omega, mem_rm4FilterCard.mpr rfl⟩,
      fun ⟨k, hk, hmem⟩ ↦ (mem_rm4FilterCard.mp hmem) ▸ by omega⟩
  have hdisj : (Finset.range 4 : Set ℕ).PairwiseDisjoint
      (fun k ↦ (rm4FilterCard k : Set (ι' → Bool))) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω' h₁ h₂
    rw [Finset.mem_coe, mem_rm4FilterCard] at h₁ h₂
    exact hne (h₁.symm.trans h₂)
  have hm : ∀ k ∈ Finset.range 4, MeasurableSet (rm4FilterCard k : Set (ι' → Bool)) := fun _ _ ↦ by
    rw [MeasurableSet, ProbabilityTheory.measurableSpace_pi_bool_eq_top]; trivial
  have hterm : ∀ k ∈ Finset.range 4,
      μ.real (rm4FilterCard k : Set (ι' → Bool)) =
        ((15 : ℕ).choose k : ℝ) * ((1 / 5 : ℝ) ^ k * (4 / 5 : ℝ) ^ (15 - k)) := by
    intro k _
    rw [← MeasureTheory.sum_measureReal_singleton]
    have heq : ∑ ω' ∈ rm4FilterCard k, μ.real {ω'} =
        ∑ _ ∈ rm4FilterCard k, ((1 / 5 : ℝ) ^ k * (4 / 5 : ℝ) ^ (15 - k)) := by
      refine Finset.sum_congr rfl fun ω' hω' ↦ ?_
      rw [rm4_two_bernoulli_singleton, mem_rm4FilterCard.mp hω']
    rw [heq, Finset.sum_const, rm4_two_card_filterCard k, nsmul_eq_mul]
  rw [hpart, MeasureTheory.measureReal_biUnion_finset hdisj hm, Finset.sum_congr rfl hterm]
  norm_num [Finset.sum_range_succ, Nat.choose]

private lemma rm4_two_pStar_gt_one_fifth {pStar : unitInterval}
    (hpStar : IsExtrinsicBitHalfThreshold (TauCeti.reedMullerCode (ZMod 2) 2 4) 0 pStar) :
    (1 / 5 : ℝ) < (pStar : ℝ) := by
  classical
  let C := TauCeti.reedMullerCode (ZMod 2) 2 4
  let ι' := ({(0 : Fin 4 → ZMod 2)}ᶜ : Set (Fin 4 → ZMod 2))
  let p₀ : unitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
  let μ := ProbabilityTheory.bernoulliHomMeasure ι' p₀
  let bad3 : Finset (ι' → Bool) :=
    (Finset.univ.image fun q : ι' × ι' ↦ rm4OmegaPair q.1 q.2).filter fun ω' ↦
      (rm4ErasedFinset ω').card = 3
  let filterLe3Set : Set (ι' → Bool) := {ω' | (rm4ErasedFinset ω').card ≤ 3}
  let good : Set (ι' → Bool) := filterLe3Set \ (bad3 : Set (ι' → Bool))
  have hgood_sub : good ⊆ (C.extrinsicBitErasureEvent 0)ᶜ := by
    intro ω' hω' hmem
    have h3 := rm4_two_extrinsic_card_pair_le hmem
    have hle3 : (rm4ErasedFinset ω').card ≤ 3 := hω'.1
    have heq3 : (rm4ErasedFinset ω').card = 3 := by omega
    rcases h3.2 heq3 with ⟨a, b, rfl⟩
    apply hω'.2
    simp only [Finset.mem_coe, bad3, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨(a, b), rfl⟩, heq3⟩
  have hbad3_prob : μ.real ↑bad3 ≤ 225 * (4 : ℝ) ^ 12 / (5 : ℝ) ^ 15 := by
    rw [← MeasureTheory.sum_measureReal_singleton]
    have hsum : ∑ ω' ∈ bad3, μ.real {ω'} =
        ∑ _ ∈ bad3, ((1 / 5 : ℝ) ^ 3 * (4 / 5 : ℝ) ^ 12) := by
      refine Finset.sum_congr rfl fun ω' hω' ↦ ?_
      rw [rm4_two_bernoulli_singleton, (Finset.mem_filter.mp hω').2]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    have hcard_bad : bad3.card ≤ 225 := by
      calc bad3.card
          ≤ (Finset.univ.image fun q : ι' × ι' ↦ rm4OmegaPair q.1 q.2).card :=
            Finset.card_filter_le _ _
        _ ≤ (Finset.univ : Finset (ι' × ι')).card := Finset.card_image_le
        _ = 225 := by rw [Finset.card_univ, Fintype.card_prod, rm4_card_compl_eq_fifteen]
    have hcard_r : (bad3.card : ℝ) ≤ 225 := by exact_mod_cast hcard_bad
    have hmul := mul_le_mul_of_nonneg_right hcard_r
      (by positivity : 0 ≤ (1 / 5 : ℝ) ^ 3 * (4 / 5 : ℝ) ^ 12)
    linarith only [hmul]
  have hgood_gt : (1 / 2 : ℝ) < μ.real good := by
    have hdiff : μ.real filterLe3Set - μ.real ↑bad3 ≤ μ.real good := by
      have hunion : filterLe3Set ⊆ good ∪ (bad3 : Set (ι' → Bool)) := by
        intro ω' hω'
        by_cases hb : ω' ∈ (bad3 : Set (ι' → Bool))
        · right; exact hb
        · left; exact ⟨hω', hb⟩
      have hmu := (MeasureTheory.measureReal_mono (μ := μ) hunion).trans
        (MeasureTheory.measureReal_union_le (μ := μ) good ↑bad3)
      linarith only [hmu]
    have hnum : (1 / 2 : ℝ) < 1179 * (4 : ℝ) ^ 12 / (5 : ℝ) ^ 15 -
        225 * (4 : ℝ) ^ 12 / (5 : ℝ) ^ 15 := by norm_num
    linarith only [hdiff, rm4_two_prob_le_three, hbad3_prob, hnum]
  have hm_ev : MeasurableSet (C.extrinsicBitErasureEvent 0) := by
    rw [MeasurableSet, ProbabilityTheory.measurableSpace_pi_bool_eq_top]; trivial
  have hcompl_gt : (1 / 2 : ℝ) < μ.real (C.extrinsicBitErasureEvent 0)ᶜ :=
    hgood_gt.trans_le (MeasureTheory.measureReal_mono hgood_sub)
  have hev_lt : μ.real (C.extrinsicBitErasureEvent 0) < 1 / 2 := by
    rw [MeasureTheory.measureReal_compl hm_ev, MeasureTheory.probReal_univ] at hcompl_gt
    linarith only [hcompl_gt]
  by_contra hle
  push Not at hle
  have hp_le : pStar ≤ p₀ := Subtype.coe_le_coe.mp hle
  have hsub := ProbabilityTheory.bernoulliHomMeasure_real_sub_eq_integral_pivotalSet
    (C.isUpperSet_extrinsicBitErasureEvent 0) pStar p₀
  have hnonneg : 0 ≤ ∫ t in (pStar : ℝ)..(p₀ : ℝ), ∑ i : ι',
      (ProbabilityTheory.bernoulliHomMeasure ι' (Set.projIcc 0 1 zero_le_one t)).real
        (ProbabilityTheory.pivotalSet (C.extrinsicBitErasureEvent 0) i) := by
    refine intervalIntegral.integral_nonneg hp_le fun t _ ↦ ?_
    exact Finset.sum_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg
  have hstar_eq : (ProbabilityTheory.bernoulliHomMeasure ι' pStar).real
      (C.extrinsicBitErasureEvent 0) = 1 / 2 := by
    rw [C.bernoulliHomMeasure_real_extrinsicBitErasureEvent_eq pStar 0]
    exact (isExtrinsicBitHalfThreshold_def C 0 pStar).mp hpStar
  linarith only [hsub, hnonneg, hstar_eq, hev_lt]

/-- Concrete non-degenerate witness on the `[16, 11, 4]_2` binary Reed–Muller code `RM(4, 2)`
jointly inhabiting `exists_extrinsicBitHalfThreshold_reedMullerCode`,
`wei_rm_prefix_subcode_optimal`, `straightshot`, and `thm2transitive_extrinsic`. -/
theorem exists_rm_extrinsic_capacity_witness :
    let C : TauCeti.LinearCode (ZMod 2) (Fin 4 → ZMod 2) :=
      TauCeti.reedMullerCode (ZMod 2) 2 4
    ∃ (pStar : unitInterval)
      (hdim2 : 2 ≤ Module.finrank (ZMod 2) C)
      (hαγ : (0 : ℝ) + Real.sqrt (∑ r ∈ Finset.Ico 1 2,
        1 / (TauCeti.generalizedHammingWeight C r : ℝ)) ≤ 1),
      10 ≤ Fintype.card (Fin 4 → ZMod 2) ∧
      Module.finrank (ZMod 2) C = 11 ∧
      TauCeti.generalizedHammingWeight C 1 = 4 ∧
      Module.finrank (ZMod 2) (ReedMuller.reedMullerPrefixSubcode 4 2 1) = 4 ∧
      TauCeti.generalizedHammingWeight C 4 = 8 ∧
      MulAction.IsMultiplyPretransitive
        (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) (Fin 4 → ZMod 2) 2 ∧
      0 < (pStar : ℝ) ∧ (pStar : ℝ) < 1 ∧ (1 / 5 : ℝ) < (pStar : ℝ) ∧
      IsExtrinsicBitHalfThreshold C 0 pStar ∧
      ((invThreshold C 2 (by omega) hdim2 0 : unitInterval) : ℝ) -
          Real.sqrt (∑ r ∈ Finset.Ico 1 2,
            1 / (TauCeti.generalizedHammingWeight C r : ℝ)) ≤
        ((invThreshold C 1 le_rfl (by omega)
          ⟨(0 : ℝ) + Real.sqrt (∑ r ∈ Finset.Ico 1 2,
            1 / (TauCeti.generalizedHammingWeight C r : ℝ)),
            add_nonneg (unitInterval.nonneg 0) (Real.sqrt_nonneg _), hαγ⟩ :
          unitInterval) : ℝ) ∧
      (ProbabilityTheory.bernoulliHomMeasure (Fin 4 → ZMod 2)
        (shiftUnitInterval 0 (Real.sqrt_nonneg (Real.logb 2 (Fintype.card (Fin 4 → ZMod 2)) /
          minGhwRatio C _ (one_le_floor_card_mul_exp
            (N := Fintype.card (Fin 4 → ZMod 2)) (by decide) 0 pStar))))).real
        (blockErasureEvent C) ≤
        Real.sqrt (Real.logb 2 (Fintype.card (Fin 4 → ZMod 2)) /
          minGhwRatio C _ (one_le_floor_card_mul_exp
            (N := Fintype.card (Fin 4 → ZMod 2)) (by decide) 0 pStar)) +
          Real.exp (-((pStar : ℝ) - (0 : ℝ)) / 2 *
            Real.logb 2 ((Fintype.card (Fin 4 → ZMod 2) : ℝ) - 1)) := by
  let C : TauCeti.LinearCode (ZMod 2) (Fin 4 → ZMod 2) :=
    TauCeti.reedMullerCode (ZMod 2) 2 4
  have hcard : Fintype.card (Fin 4 → ZMod 2) = 16 := by
    rw [card_fin_zmod_two]; norm_num
  have hN10 : 10 ≤ Fintype.card (Fin 4 → ZMod 2) := by omega
  have hdim : Module.finrank (ZMod 2) C = 11 := by
    simpa [C] using (ReedMuller.finrank_reedMullerCode_zmod_two 4 2).trans (by decide)
  have hdim2 : 2 ≤ Module.finrank (ZMod 2) C := by omega
  have hne : C ≠ ⊥ := by
    intro h
    have h0 : Module.finrank (ZMod 2) C = 0 := by rw [h]; simp
    omega
  have hd1 : TauCeti.generalizedHammingWeight C 1 = 4 := by
    rw [TauCeti.generalizedHammingWeight_one_eq_hammingMinDist hne]
    simpa [C] using TauCeti.hammingMinDist_reedMullerCode_zmod_two (r := 2) (m := 4) (by omega)
  have hwei := wei_rm_prefix_subcode_optimal (n := 4) (d := 2) (t := 1) (by omega) (by omega)
  have hdim_s1 : Module.finrank (ZMod 2) (ReedMuller.reedMullerPrefixSubcode 4 2 1) = 4 :=
    hwei.2.1.trans (by decide)
  have hd4 : TauCeti.generalizedHammingWeight C 4 = 8 := by
    have h := hwei.2.2.2.2.2
    rw [hdim_s1] at h
    exact h
  have h2trans : MulAction.IsMultiplyPretransitive
      (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) (Fin 4 → ZMod 2) 2 :=
    ReedMuller.isMultiplyPretransitive_permutationAut_reedMullerCode (ZMod 2) 2 4
  have hαγ : (0 : ℝ) + Real.sqrt (∑ r ∈ Finset.Ico 1 2,
      1 / (TauCeti.generalizedHammingWeight C r : ℝ)) ≤ 1 := by
    have hsum : ∑ r ∈ Finset.Ico 1 2, 1 / (TauCeti.generalizedHammingWeight C r : ℝ) = 1 / 4 := by
      simp [hd1]
    rw [zero_add, hsum, Real.sqrt_le_one]
    norm_num
  obtain ⟨pStar, hp0, hp1, hpStar⟩ :=
    exists_extrinsicBitHalfThreshold_reedMullerCode (n := 4) (d := 2) (by omega) 0
  have hp_gt : (1 / 5 : ℝ) < (pStar : ℝ) := rm4_two_pStar_gt_one_fifth hpStar
  have hlogb15_gt : (39 / 10 : ℝ) < Real.logb 2 15 := by
    have hlog_pow : Real.log ((2 : ℝ) ^ 39) < Real.log ((15 : ℝ) ^ 10) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    norm_num at hlog_pow
    rw [Real.logb, lt_div_iff₀ (Real.log_pos (by norm_num))]
    linarith only [hlog_pow]
  have hdim_exp : (Fintype.card (Fin 4 → ZMod 2) : ℝ) *
      Real.exp (-((pStar : ℝ) - (0 : ℝ)) / 2 *
        Real.logb 2 ((Fintype.card (Fin 4 → ZMod 2) : ℝ) - 1)) ≤ Module.finrank (ZMod 2) C := by
    rw [hdim, hcard]
    norm_num
    have hmul : (39 / 100 : ℝ) ≤ ((pStar : ℝ) / 2) * Real.logb 2 15 := by
      have h1 : (1 / 10 : ℝ) ≤ (pStar : ℝ) / 2 := by linarith only [hp_gt]
      have h2 : (39 / 10 : ℝ) ≤ Real.logb 2 15 := hlogb15_gt.le
      nlinarith only [h1, h2]
    have hexp_ge : (16 / 11 : ℝ) ≤ Real.exp (((pStar : ℝ) / 2) * Real.logb 2 15) := by
      have hnn : 0 ≤ ((pStar : ℝ) / 2) * Real.logb 2 15 := by linarith only [hmul]
      have hpoly := Real.sum_le_exp_of_nonneg hnn 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hpoly
      have hsq : (39 / 100 : ℝ) ^ 2 ≤ (((pStar : ℝ) / 2) * Real.logb 2 15) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hmul 2
      linarith only [hpoly, hmul, hsq]
    have hexp_le : Real.exp (-(pStar : ℝ) / 2 * Real.logb 2 15) ≤ 11 / 16 := by
      rw [show -(pStar : ℝ) / 2 * Real.logb 2 15 = -(((pStar : ℝ) / 2) * Real.logb 2 15) by ring,
        Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith only [hexp_ge]
    linarith only [hexp_le]
  refine ⟨pStar, hdim2, hαγ, hN10, hdim, hd1, hdim_s1, hd4, h2trans, hp0, hp1, hp_gt, hpStar,
    straightshot C (by omega) hdim2 0 hαγ, ?_⟩
  exact thm2transitive_extrinsic hN10 C h2trans 0 hpStar
    (Subtype.coe_le_coe.mp (unitInterval.nonneg pStar)) hdim_exp

end Witness

end Papers.arxiv_2501_05748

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
public import Papers.arxiv_2501_05748.Counterexamples

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum

/-!
# Literal Reed–Muller Counterexamples (`arXiv:2501.05748v2`)

This module formalizes the remaining two literal refutations of the intrinsic-threshold
statements in *From Bit to Block: Decoding on Erasure Channels* (`arXiv:2501.05748v2`) over
canonical `TauCeti` and `PaperLib` carriers under standard Lean axioms:

* `exists_counterexample_thm2transitive_intrinsic` and `not_thm2transitive_intrinsic`: literal
  disproof of the intrinsic-threshold statement of Theorem 7
  using near-half-rate binary Reed–Muller codes `RM(n, d)` at `p = 1 / 3`.
* `exists_counterexample_rmcapacity_intrinsic` and `not_rmcapacity_intrinsic`: literal disproof of
  the intrinsic-threshold statement of Theorem 10 for all
  sufficiently large `n` using near-half-rate binary Reed–Muller codes `RM(n, d)` at `ε = 1 / 4`.
-/

public section

namespace Papers.arxiv_2501_05748

section AsymptoticHelpers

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

private lemma reedMuller_nearHalf_setup {n : ℕ} (hn_big : 2000000000 ≤ n)
    (hratio : Real.logb 2 (n : ℝ) / (n : ℝ) ≤ 1 / 10000) :
    let d := Nat.floor ((n : ℝ) / 2 + Real.sqrt ((n : ℝ) * Real.logb 2 n))
    let C := TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n
    10 ≤ Fintype.card (Fin n → ZMod 2) ∧
      C ≠ ⊥ ∧ C ≠ ⊤ ∧
      (n : ℝ) / 2 - Real.sqrt ((n : ℝ) * Real.logb 2 n) ≤ d ∧
      (d : ℝ) ≤ (n : ℝ) / 2 + Real.sqrt ((n : ℝ) * Real.logb 2 n) ∧
      20 * Real.sqrt (Real.logb 2 n / n) ≤ (1 / 4 : ℝ) ∧
      6 * Real.sqrt (Real.logb 2 n / n) ≤ (1 / 10 : ℝ) ∧
      (7 / 8 : ℝ) * (Fintype.card (Fin n → ZMod 2) : ℝ) ≤
        (Module.finrank (ZMod 2) C : ℝ) := by
  classical
  dsimp only
  set d : ℕ := Nat.floor ((n : ℝ) / 2 + Real.sqrt ((n : ℝ) * Real.logb 2 n))
  set C : TauCeti.LinearCode (ZMod 2) (Fin n → ZMod 2) :=
    TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hcard_eq : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hcard10 : 10 ≤ Fintype.card (Fin n → ZMod 2) := by
    rw [hcard_eq]
    have hpow : 2 ^ 10 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hlogb_ge : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hle : (2 : ℝ) ^ (1 : ℕ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hle
    simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h1
  have hsqrt_div : Real.sqrt (Real.logb 2 (n : ℝ) / n) ≤ 1 / 100 := by
    have hsq : (1 / 100 : ℝ) ^ 2 = 1 / 10000 := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 100), hsq]
    exact Real.sqrt_le_sqrt hratio
  have hsqrt_mul_le : Real.sqrt ((n : ℝ) * Real.logb 2 n) ≤ (n : ℝ) / 100 := by
    have heq : Real.sqrt (Real.logb 2 (n : ℝ) / n) * n = Real.sqrt ((n : ℝ) * Real.logb 2 n) :=
      sqrt_div_mul_eq (by linarith) hn_pos
    nlinarith [hsqrt_div, hn_pos, heq]
  have hsqrt_ge_one : 1 ≤ Real.sqrt ((n : ℝ) * Real.logb 2 n) := by
    have hprod : (1 : ℝ) ^ 2 ≤ (n : ℝ) * Real.logb 2 n := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      nlinarith
    exact (Real.sqrt_sq zero_le_one).symm.trans_le (Real.sqrt_le_sqrt hprod)
  have hd_le : (d : ℝ) ≤ (n : ℝ) / 2 + Real.sqrt ((n : ℝ) * Real.logb 2 n) :=
    Nat.floor_le (by positivity)
  have hd_gt : (n : ℝ) / 2 + Real.sqrt ((n : ℝ) * Real.logb 2 n) - 1 < (d : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) / 2 + Real.sqrt ((n : ℝ) * Real.logb 2 n))
    linarith
  have hd_lo : (n : ℝ) / 2 - Real.sqrt ((n : ℝ) * Real.logb 2 n) ≤ (d : ℝ) := by
    linarith [hsqrt_ge_one, hd_gt]
  have hd_lt_n : d < n := by
    have : (d : ℝ) < (n : ℝ) := by linarith [hd_le, hsqrt_mul_le, hn_pos]
    exact_mod_cast this
  have hbot : C ≠ ⊥ := by
    intro h
    have h1_mem : (1 : (Fin n → ZMod 2) → ZMod 2) ∈ C := by
      rw [← TauCeti.monomialFun_zero (ZMod 2) (n := n)]
      exact TauCeti.monomialFun_mem_reedMullerCode_of_sum_le (ZMod 2) (by simp)
    rw [h, Submodule.mem_bot] at h1_mem
    exact one_ne_zero (congrFun h1_mem 0)
  have htop : C ≠ ⊤ := by
    intro h
    have hdim_C : Module.finrank (ZMod 2) C = ∑ k ∈ Finset.range (d + 1), n.choose k :=
      ReedMuller.finrank_reedMullerCode_zmod_two n d
    have hsum_lt : ∑ k ∈ Finset.range (d + 1), n.choose k < 2 ^ n := by
      have hsub : Finset.range (d + 1) ⊆ Finset.range n := Finset.range_mono hd_lt_n
      have h1 : ∑ k ∈ Finset.range (d + 1), n.choose k ≤ ∑ k ∈ Finset.range n, n.choose k :=
        Finset.sum_le_sum_of_subset hsub
      have h2 : (∑ k ∈ Finset.range n, n.choose k) + n.choose n = 2 ^ n := by
        rw [← Finset.sum_range_succ, Nat.sum_range_choose n]
      rw [Nat.choose_self] at h2
      omega
    have hdim_top : Module.finrank (ZMod 2) C = 2 ^ n := by
      rw [h, finrank_top, Module.finrank_fintype_fun_eq_card, hcard_eq]
    omega
  have hdim_78 : (7 / 8 : ℝ) * (Fintype.card (Fin n → ZMod 2) : ℝ) ≤
      (Module.finrank (ZMod 2) C : ℝ) := by
    have hred := card_sub_dim_reedMullerCode_le (n := n) (d := d) (by omega) (by linarith [hd_gt])
    have hn2_ge : (8 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hn_r : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 10 ≤ n)
      nlinarith
    have hdiv8 : (2 : ℝ) ^ n / (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n / 8 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hn2_ge
    rw [hcard_eq]
    push_cast
    linarith [hred, hdiv8]
  exact ⟨hcard10, hbot, htop, hd_lo, hd_le, by linarith, by linarith, hdim_78⟩

private lemma exp_half_sub_logb_le_rpow {n : ℕ} (hn_big : 2000000000 ≤ n)
    {pStar p : unitInterval} (hp : (1 / 6 : ℝ) ≤ (pStar : ℝ) - (p : ℝ)) :
    Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
        Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)) ≤
      (2 : ℝ) ^ (-(1 / 10 : ℝ) * (n : ℝ)) := by
  have hcard_eq : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hpow_le : (2 ^ (n - 1) : ℕ) ≤ 2 ^ n - 1 := by
    have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 ^ n = 2 ^ (n - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [Nat.pow_succ]
    omega
  have hpow_real : ((2 : ℝ) ^ (n - 1 : ℕ)) ≤ (Fintype.card (Fin n → ZMod 2) : ℝ) - 1 := by
    rw [hcard_eq]
    have hcast : ((2 ^ (n - 1) : ℕ) : ℝ) ≤ ((2 ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast hpow_le
    have hge1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
    rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
    exact_mod_cast hcast
  have hlog_ge : (n : ℝ) - 1 ≤ Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1) := by
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow_real
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hle
    exact hle
  have hdiff_nn : 0 ≤ ((pStar : ℝ) - (p : ℝ)) / 2 := by linarith
  have hmul_ge : (1 / 12 : ℝ) * ((n : ℝ) - 1) ≤
      ((pStar : ℝ) - (p : ℝ)) / 2 * Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1) := by
    have h1 : (1 / 12 : ℝ) ≤ ((pStar : ℝ) - (p : ℝ)) / 2 := by linarith
    have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    exact mul_le_mul h1 hlog_ge hn1_nn hdiff_nn
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlin : (1 / 10 : ℝ) * (n : ℝ) * Real.log 2 ≤ (1 / 12 : ℝ) * ((n : ℝ) - 1) := by
    have hn_r : (2000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
    nlinarith [hlog2_lt, hn_r]
  have hexp_arg : -((pStar : ℝ) - (p : ℝ)) / 2 *
      Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1) ≤
      (-(1 / 10 : ℝ) * (n : ℝ)) * Real.log 2 := by
    rw [neg_div, neg_mul]
    linarith [hmul_ge, hlin]
  calc
    Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
        Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)) ≤
        Real.exp ((-(1 / 10 : ℝ) * (n : ℝ)) * Real.log 2) := Real.exp_le_exp.mpr hexp_arg
    _ = (2 : ℝ) ^ (-(1 / 10 : ℝ) * (n : ℝ)) := by
      rw [Real.rpow_def_of_pos two_pos, mul_comm]

private lemma linear_le_two_rpow_div_thousand {n : ℕ} (hn_big : 2000000000 ≤ n) :
    (144 : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 1000) := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  let y : ℝ := (n : ℝ) / 1000 * Real.log 2
  have hy_ge : (n : ℝ) / 2000 ≤ y :=
    calc
      (n : ℝ) / 2000 = (n : ℝ) / 1000 * (1 / 2) := by ring
      _ ≤ y := mul_le_mul_of_nonneg_left hlog2.le (by positivity)
  have hy_nn : 0 ≤ y := by positivity
  have hquad := Real.pow_div_factorial_le_exp y hy_nn 2
  norm_num at hquad
  have hpow_ge : (144 : ℝ) * (n : ℝ) ≤ y ^ 2 / 2 := by
    have hn_r : (2000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
    have h1 : (144 : ℝ) * (n : ℝ) ≤ ((n : ℝ) / 2000) ^ 2 / 2 := by nlinarith
    have h2 : ((n : ℝ) / 2000) ^ 2 / 2 ≤ y ^ 2 / 2 := by gcongr
    exact h1.trans h2
  calc
    (144 : ℝ) * (n : ℝ) ≤ Real.exp y := hpow_ge.trans hquad
    _ = (2 : ℝ) ^ ((n : ℝ) / 1000) := by
      rw [Real.rpow_def_of_pos two_pos]
      dsimp [y]
      ring_nf

end AsymptoticHelpers

section Thm2TransitiveDisproof

/-- Asymptotic counterexample family to the literal intrinsic-threshold doubly transitive
bit-to-block statement: for all sufficiently large `n`, near-half-rate
`RM(n, d)` at `p = 1 / 3` satisfies all standing hypotheses while exceeding the claimed bound. -/
theorem eventually_counterexample_thm2transitive_intrinsic :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ (d : ℕ) (pStar p : unitInterval) (hN : 10 ≤ Fintype.card (Fin n → ZMod 2)),
        let C := TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n
        C ≠ ⊥ ∧ C ≠ ⊤ ∧
        MulAction.IsMultiplyPretransitive
          (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) (Fin n → ZMod 2) 2 ∧
        IsIntrinsicBitHalfThreshold C 0 pStar ∧
        p ≤ pStar ∧
        (Fintype.card (Fin n → ZMod 2) : ℝ) *
            Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
              Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)) ≤
          Module.finrank (ZMod 2) C ∧
        let M := Nat.floor ((Fintype.card (Fin n → ZMod 2) : ℝ) *
          Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
            Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)))
        let Δ := minGhwRatio C M (one_le_floor_card_mul_exp hN p pStar)
        let shift := Real.sqrt (Real.logb 2 (Fintype.card (Fin n → ZMod 2)) / Δ)
        shift +
            Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
              Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)) <
          (ProbabilityTheory.bernoulliHomMeasure (Fin n → ZMod 2)
            (shiftUnitInterval p
              (Real.sqrt_nonneg (Real.logb 2 (Fintype.card (Fin n → ZMod 2)) / Δ)))).real
            (blockErasureEvent C) := by
  have h_big : ∀ᶠ n : ℕ in Filter.atTop, 2000000000 ≤ n :=
    Filter.eventually_ge_atTop 2000000000
  have h_ratio : ∀ᶠ n : ℕ in Filter.atTop, Real.logb 2 (n : ℝ) / (n : ℝ) ≤ 1 / 10000 :=
    logb_two_div_tendsto_zero.eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [ratiorm, h_big, h_ratio] with n hratiorm hn_big hratio
  let d : ℕ := Nat.floor ((n : ℝ) / 2 + Real.sqrt ((n : ℝ) * Real.logb 2 n))
  let C : TauCeti.LinearCode (ZMod 2) (Fin n → ZMod 2) :=
    TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n
  obtain ⟨hN, hbot, htop, _, hd_le, _, h6sqrt, hdim_78⟩ :=
    reedMuller_nearHalf_setup hn_big hratio
  have h2trans : MulAction.IsMultiplyPretransitive
      (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) (Fin n → ZMod 2) 2 :=
    ReedMuller.isMultiplyPretransitive_permutationAut_reedMullerCode (ZMod 2) (d : ℤ) n
  obtain ⟨pStar, hpStar, hpStar_half⟩ := exists_intrinsicBitThreshold_reedMuller n d
  let p : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  have hp_coe : (p : ℝ) = 1 / 3 := rfl
  have hp_le : p ≤ pStar := by
    rw [← Subtype.coe_le_coe, hp_coe]
    linarith
  have hdiff : (1 / 6 : ℝ) ≤ (pStar : ℝ) - (p : ℝ) := by
    rw [hp_coe]
    linarith
  have hexp_rpow := exp_half_sub_logb_le_rpow hn_big hdiff
  have hrpow_lt_100 : (2 : ℝ) ^ (-(1 / 10 : ℝ) * (n : ℝ)) < 1 / 100 := by
    have hn_r : (2000000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
    have hexp_le : -(1 / 10 : ℝ) * (n : ℝ) ≤ (-10 : ℝ) := by linarith
    calc
      (2 : ℝ) ^ (-(1 / 10 : ℝ) * (n : ℝ)) ≤ (2 : ℝ) ^ (-10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ < 1 / 100 := by norm_num
  have hexp_lt_100 : Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
      Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)) < 1 / 100 :=
    hexp_rpow.trans_lt hrpow_lt_100
  have hdim_exp : (Fintype.card (Fin n → ZMod 2) : ℝ) *
      Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
        Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)) ≤
      (Module.finrank (ZMod 2) C : ℝ) := by
    have h1 : (Fintype.card (Fin n → ZMod 2) : ℝ) *
        Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
          Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)) ≤
        (Fintype.card (Fin n → ZMod 2) : ℝ) * (7 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_left (hexp_lt_100.le.trans (by norm_num)) (Nat.cast_nonneg _)
    linarith [h1, hdim_78]
  let M : ℕ := Nat.floor ((Fintype.card (Fin n → ZMod 2) : ℝ) *
    Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
      Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)))
  have hM1 : 1 ≤ M := one_le_floor_card_mul_exp hN p pStar
  have hM_le_dim : M ≤ Module.finrank (ZMod 2) C := by
    have hfl : (M : ℝ) ≤ (Fintype.card (Fin n → ZMod 2) : ℝ) *
        Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
          Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)) :=
      Nat.floor_le (by positivity)
    exact_mod_cast hfl.trans hdim_exp
  have hcard_eq : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hM_le_pow : (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (1 / 10 : ℝ) * n) := by
    have hfl : (M : ℝ) ≤ (Fintype.card (Fin n → ZMod 2) : ℝ) *
        Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
          Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)) :=
      Nat.floor_le (by positivity)
    calc
      (M : ℝ) ≤ (Fintype.card (Fin n → ZMod 2) : ℝ) *
          (2 : ℝ) ^ (-(1 / 10 : ℝ) * (n : ℝ)) :=
        hfl.trans (mul_le_mul_of_nonneg_left hexp_rpow (Nat.cast_nonneg _))
      _ = (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(1 / 10 : ℝ) * (n : ℝ)) := by
        rw [hcard_eq, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((n : ℝ) - (1 / 10 : ℝ) * n) := by
        rw [← Real.rpow_add two_pos]
        congr 1
        ring
  let Δ : ℝ := minGhwRatio C M hM1
  have hΔ_ge : (2 : ℝ) ^ ((n : ℝ) / 1000) ≤ Δ := by
    rw [le_minGhwRatio_iff]
    intro r hr1 hrM
    have hr_dim : r ≤ Module.finrank (ZMod 2) C := hrM.trans hM_le_dim
    have hr_pow : (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (1 / 10 : ℝ) * n) :=
      (Nat.cast_le.mpr hrM).trans hM_le_pow
    have hrat := hratiorm d hd_le (1 / 10) h6sqrt (by norm_num) r hr1 hr_dim hr_pow
    have hexp_eq : (1 / 10 : ℝ) ^ 2 * (n : ℝ) / 10 = (n : ℝ) / 1000 := by ring
    rwa [hexp_eq] at hrat
  have hΔ_ge_lin : (144 : ℝ) * (n : ℝ) ≤ Δ :=
    (linear_le_two_rpow_div_thousand hn_big).trans hΔ_ge
  have hlog_card : Real.logb 2 (Fintype.card (Fin n → ZMod 2) : ℝ) = (n : ℝ) := by
    rw [hcard_eq, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
  let shift : ℝ := Real.sqrt (Real.logb 2 (Fintype.card (Fin n → ZMod 2)) / Δ)
  have hshift_le : shift ≤ 1 / 12 := by
    dsimp [shift]
    rw [hlog_card, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 12)]
    apply Real.sqrt_le_sqrt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hΔ_pos : 0 < Δ := by linarith
    rw [div_le_iff₀ hΔ_pos]
    calc
      (n : ℝ) = (1 / 12 : ℝ) ^ 2 * ((144 : ℝ) * (n : ℝ)) := by ring
      _ ≤ (1 / 12 : ℝ) ^ 2 * Δ := mul_le_mul_of_nonneg_left hΔ_ge_lin (by positivity)
  have hshift_coe : (1 / 4 : ℝ) ≤
      ((shiftUnitInterval p
        (Real.sqrt_nonneg (Real.logb 2 (Fintype.card (Fin n → ZMod 2)) / Δ))) : ℝ) := by
    rw [coe_shiftUnitInterval, hp_coe]
    exact le_max_of_le_right (by linarith [hshift_le])
  have hN1 : 1 ≤ Fintype.card (Fin n → ZMod 2) := by omega
  have hprob_ge : (1 / 7 : ℝ) ≤ (ProbabilityTheory.bernoulliHomMeasure (Fin n → ZMod 2)
      (shiftUnitInterval p
        (Real.sqrt_nonneg (Real.logb 2 (Fintype.card (Fin n → ZMod 2)) / Δ)))).real
      (blockErasureEvent C) :=
    one_seventh_le_prob_blockErasureEvent C hN1 hdim_78 hshift_coe
  have hrhs_lt : shift + Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
      Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)) < 1 / 7 := by
    linarith [hshift_le, hexp_lt_100]
  exact ⟨d, pStar, p, hN, hbot, htop, h2trans, hpStar, hp_le, hdim_exp,
    lt_of_lt_of_le hrhs_lt hprob_ge⟩

/-- Explicit counterexample to the literal intrinsic-threshold doubly transitive bit-to-block
statement. -/
theorem exists_counterexample_thm2transitive_intrinsic :
    ∃ (n d : ℕ) (pStar p : unitInterval) (hN : 10 ≤ Fintype.card (Fin n → ZMod 2)),
      let C := TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n
      C ≠ ⊥ ∧ C ≠ ⊤ ∧
      MulAction.IsMultiplyPretransitive
        (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) (Fin n → ZMod 2) 2 ∧
      IsIntrinsicBitHalfThreshold C 0 pStar ∧
      p ≤ pStar ∧
      (Fintype.card (Fin n → ZMod 2) : ℝ) *
          Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
            Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)) ≤
        Module.finrank (ZMod 2) C ∧
      let M := Nat.floor ((Fintype.card (Fin n → ZMod 2) : ℝ) *
        Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
          Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)))
      let Δ := minGhwRatio C M (one_le_floor_card_mul_exp hN p pStar)
      let shift := Real.sqrt (Real.logb 2 (Fintype.card (Fin n → ZMod 2)) / Δ)
      shift +
          Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
            Real.logb 2 ((Fintype.card (Fin n → ZMod 2) : ℝ) - 1)) <
        (ProbabilityTheory.bernoulliHomMeasure (Fin n → ZMod 2)
          (shiftUnitInterval p
            (Real.sqrt_nonneg (Real.logb 2 (Fintype.card (Fin n → ZMod 2)) / Δ)))).real
          (blockErasureEvent C) :=
  eventually_counterexample_thm2transitive_intrinsic.exists

/-- Full literal disproof of the intrinsic-threshold statement of the doubly transitive
bit-to-block theorem under all standing and local hypotheses and
standard Lean axioms only. -/
theorem not_thm2transitive_intrinsic :
    ¬ (∀ {ι : Type} [Fintype ι] [Nonempty ι] (C : TauCeti.LinearCode (ZMod 2) ι)
      (hN : 10 ≤ Fintype.card ι), C ≠ ⊥ → C ≠ ⊤ →
      MulAction.IsMultiplyPretransitive
        (TauCeti.AdditiveCode.permutationAut C.toAddSubgroup) ι 2 →
      ∀ (i₀ : ι) (pStar p : unitInterval),
        IsIntrinsicBitHalfThreshold C i₀ pStar →
        p ≤ pStar →
        (Fintype.card ι : ℝ) *
            Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
              Real.logb 2 ((Fintype.card ι : ℝ) - 1)) ≤
          Module.finrank (ZMod 2) C →
        let M := Nat.floor ((Fintype.card ι : ℝ) *
          Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
            Real.logb 2 ((Fintype.card ι : ℝ) - 1)))
        let Δ := minGhwRatio C M (one_le_floor_card_mul_exp hN p pStar)
        let shift := Real.sqrt (Real.logb 2 (Fintype.card ι) / Δ)
        (ProbabilityTheory.bernoulliHomMeasure ι
          (shiftUnitInterval p (Real.sqrt_nonneg (Real.logb 2 (Fintype.card ι) / Δ)))).real
          (blockErasureEvent C) ≤
          shift +
            Real.exp (-((pStar : ℝ) - (p : ℝ)) / 2 *
              Real.logb 2 ((Fintype.card ι : ℝ) - 1))) := by
  intro h
  obtain ⟨n, d, pStar, p, hN, hbot, htop, h2trans, hpStar, hp_le, hdim, hlt⟩ :=
    exists_counterexample_thm2transitive_intrinsic
  have hle := h (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) hN hbot htop h2trans 0 pStar p
    hpStar hp_le hdim
  exact not_lt_of_ge hle hlt

end Thm2TransitiveDisproof

section RmCapacityDisproof

/-- Asymptotic counterexample family to the literal intrinsic-threshold Reed–Muller capacity
statement: for all sufficiently large `n`, near-half-rate `RM(n, d)` at
`ε = 1 / 4` satisfies all hypotheses while having block-erasure probability at least `1 / 7`. -/
theorem exists_counterexample_rmcapacity_intrinsic :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ (d : ℕ) (pStar : unitInterval),
        let C := TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n
        C ≠ ⊥ ∧ C ≠ ⊤ ∧
        (n : ℝ) / 2 - Real.sqrt ((n : ℝ) * Real.logb 2 n) ≤ d ∧
        (d : ℝ) ≤ (n : ℝ) / 2 + Real.sqrt ((n : ℝ) * Real.logb 2 n) ∧
        20 * Real.sqrt (Real.logb 2 n / n) ≤ (1 / 4 : ℝ) ∧
        IsIntrinsicBitHalfThreshold C 0 pStar ∧
        (2 : ℝ) ^ (-((1 / 4 : ℝ) ^ 2 * (n : ℝ) / 100)) <
          (ProbabilityTheory.bernoulliHomMeasure (Fin n → ZMod 2)
            (shiftUnitInterval pStar (by norm_num : (0 : ℝ) ≤ 1 / 4))).real
            (blockErasureEvent C) := by
  have h_big : ∀ᶠ n : ℕ in Filter.atTop, 2000000000 ≤ n :=
    Filter.eventually_ge_atTop 2000000000
  have h_ratio : ∀ᶠ n : ℕ in Filter.atTop, Real.logb 2 (n : ℝ) / (n : ℝ) ≤ 1 / 10000 :=
    logb_two_div_tendsto_zero.eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [h_big, h_ratio] with n hn_big hratio
  let d : ℕ := Nat.floor ((n : ℝ) / 2 + Real.sqrt ((n : ℝ) * Real.logb 2 n))
  let C : TauCeti.LinearCode (ZMod 2) (Fin n → ZMod 2) :=
    TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n
  obtain ⟨hN, hbot, htop, hd_lo, hd_le, h20sqrt, _, hdim_78⟩ :=
    reedMuller_nearHalf_setup hn_big hratio
  obtain ⟨pStar, hpStar, hpStar_half⟩ := exists_intrinsicBitThreshold_reedMuller n d
  have hshift_coe : (1 / 4 : ℝ) ≤
      ((shiftUnitInterval pStar (by norm_num : (0 : ℝ) ≤ 1 / 4)) : ℝ) := by
    rw [coe_shiftUnitInterval]
    exact le_max_of_le_right (by linarith [hpStar_half])
  have hN1 : 1 ≤ Fintype.card (Fin n → ZMod 2) := by omega
  have hprob_ge : (1 / 7 : ℝ) ≤ (ProbabilityTheory.bernoulliHomMeasure (Fin n → ZMod 2)
      (shiftUnitInterval pStar (by norm_num : (0 : ℝ) ≤ 1 / 4))).real
      (blockErasureEvent C) :=
    one_seventh_le_prob_blockErasureEvent C hN1 hdim_78 hshift_coe
  have hrhs_lt : (2 : ℝ) ^ (-((1 / 4 : ℝ) ^ 2 * (n : ℝ) / 100)) < 1 / 7 := by
    have hn_r : (4800 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4800 ≤ n)
    have hexp_le : -((1 / 4 : ℝ) ^ 2 * (n : ℝ) / 100) ≤ (-3 : ℝ) := by linarith
    calc
      (2 : ℝ) ^ (-((1 / 4 : ℝ) ^ 2 * (n : ℝ) / 100)) ≤ (2 : ℝ) ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ < 1 / 7 := by norm_num
  exact ⟨d, pStar, hbot, htop, hd_lo, hd_le, h20sqrt, hpStar, lt_of_lt_of_le hrhs_lt hprob_ge⟩

/-- Full literal disproof of the intrinsic-threshold Reed–Muller capacity statement under
standard Lean axioms only. -/
theorem not_rmcapacity_intrinsic :
    ¬ (∀ᶠ n : ℕ in Filter.atTop, ∀ d : ℕ,
      (n : ℝ) / 2 - Real.sqrt ((n : ℝ) * Real.logb 2 n) ≤ d →
      (d : ℝ) ≤ (n : ℝ) / 2 + Real.sqrt ((n : ℝ) * Real.logb 2 n) →
      ∀ ε : ℝ, (hε : 20 * Real.sqrt (Real.logb 2 n / n) ≤ ε) →
      ∀ pStar : unitInterval,
        IsIntrinsicBitHalfThreshold (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) 0 pStar →
        (ProbabilityTheory.bernoulliHomMeasure (Fin n → ZMod 2)
          (shiftUnitInterval pStar (le_trans (by positivity) hε))).real
          (blockErasureEvent (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n)) ≤
          (2 : ℝ) ^ (-(ε ^ 2 * n / 100))) := by
  intro h
  obtain ⟨n, hfor, d, pStar, _, _, hd_lo, hd_le, h20sqrt, hpStar, hlt⟩ :=
    (h.and exists_counterexample_rmcapacity_intrinsic).exists
  have hle := hfor d hd_lo hd_le (1 / 4) h20sqrt pStar hpStar
  have hshift_eq : shiftUnitInterval pStar (le_trans (by positivity) h20sqrt) =
      shiftUnitInterval pStar (by norm_num : (0 : ℝ) ≤ 1 / 4) := by
    ext
    simp
  rw [hshift_eq] at hle
  exact not_lt_of_ge hle hlt

end RmCapacityDisproof

end Papers.arxiv_2501_05748

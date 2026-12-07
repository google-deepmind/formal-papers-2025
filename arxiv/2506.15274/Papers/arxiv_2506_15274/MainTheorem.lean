module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmoy Bera, E. Malavika, "Metric
   Poissonian pair correlation and additive energy", arXiv:2506.15274 (v2),
   https://arxiv.org/abs/2506.15274. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15274.Defs
public import Papers.arxiv_2506_15274.GaraevEnergy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2506_15274.GCDSums
import Papers.arxiv_2506_15274.PairCorrelationMPPC
import Papers.arxiv_2506_15274.PairCorrelationVariance

/-!
# Main Additive Energy Criterion and Garaev MPPC Corollary

This module establishes the main results of Section 1 and Section 4 of Bera–Malavika
(*Metric Poissonian pair correlation and additive energy*, `arXiv:2506.15274v2`), all proved under
standard Lean axioms:

- **Numerical enclosure and Remark 1 threshold**: `betaConst_lt_170319`,
  `remark1_threshold_lt`, and `remark1_threshold_iff` verify that
  $(\beta + 1) + 4 + 2\sqrt{2(\beta + 1) + 5} < 13.155$ and prove the equivalence
  $C - \beta - 2\sqrt{2C + 1} > 1 \iff C > (\beta + 1) + 4 + 2\sqrt{2(\beta + 1) + 5}$.
- **Main MPPC criterion (Theorem 1.1 and Remark 1)**: `main_theorem_of_energy_bound`,
  `main_theorem_remark`, `main_theorem` establish the ceiling-free bounds (`C ≥ 13.155`), and
  `main_theorem_remark_v2`, `main_theorem_v2` deduce the `arXiv:2506.15274v2` ceiling and
  `C ≥ 14.71` forms.
- **Garaev corollary (Corollary 1.2)**: `garaev_cor2_mppc_shifted` (`K ≥ 14.155`),
  `garaev_cor2_mppc` (`K ≥ 14.155`), `garaev_cor2_mppc_shifted_v2` (`K ≥ 15.71`), and
  `garaev_cor2_mppc_v2` (`K ≥ 15.71`) prove `HasMPPC` for $\lfloor (n+2)(\log(n+2))^K \rfloor$ and
  $\lfloor n(\log n)^K \rfloor$.
- **Intended-domain witnesses**: `exists_main_theorem_witness` and
  `exists_main_theorem_witness_v2` confirm joint satisfiability of all hypotheses of `main_theorem`
  and `main_theorem_v2` on `garaevSeqShifted 16`.

## Main declarations

- `Papers.arxiv_2506_15274.betaConst_lt_170319`
- `Papers.arxiv_2506_15274.remark1_threshold_lt`
- `Papers.arxiv_2506_15274.remark1_threshold_iff`
- `Papers.arxiv_2506_15274.main_theorem_of_energy_bound`
- `Papers.arxiv_2506_15274.main_theorem_remark`
- `Papers.arxiv_2506_15274.main_theorem`
- `Papers.arxiv_2506_15274.main_theorem_remark_v2`
- `Papers.arxiv_2506_15274.main_theorem_v2`
- `Papers.arxiv_2506_15274.garaev_cor2_mppc_shifted`
- `Papers.arxiv_2506_15274.garaev_cor2_mppc`
- `Papers.arxiv_2506_15274.garaev_cor2_mppc_shifted_v2`
- `Papers.arxiv_2506_15274.garaev_cor2_mppc_v2`
- `Papers.arxiv_2506_15274.exists_main_theorem_witness`
- `Papers.arxiv_2506_15274.exists_main_theorem_witness_v2`

## Source correspondence

- Section 1 (`MPPC_and_additive_energy.tex`, lines 140–144, Theorem 1.1):
  `main_theorem`, `main_theorem_v2`, `main_theorem_of_energy_bound`.
- Section 1 (`MPPC_and_additive_energy.tex`, lines 147–153, Remark 1):
  `betaConst_lt_170319`, `remark1_threshold_lt`, `remark1_threshold_iff`, `main_theorem_remark`,
  `main_theorem_remark_v2`.
- Section 1 (`MPPC_and_additive_energy.tex`, lines 160–163, Corollary 1.2):
  `garaev_cor2_mppc_shifted`, `garaev_cor2_mppc`, `garaev_cor2_mppc_shifted_v2`,
  `garaev_cor2_mppc_v2`.
- Section 4 (`MPPC_and_additive_energy.tex`, lines 360–393): assembly of
  `main_theorem_of_energy_bound`.
-/

public section

open Filter Set
open scoped Combinatorics.Additive

namespace Papers.arxiv_2506_15274

/-! ### 1. Refined Bound on $\beta$ and Threshold Equivalence -/

/-- Tighter numerical upper bound `betaConst < 1.70319` showing the critical exponent threshold
lies strictly below `13.155`. -/
theorem betaConst_lt_170319 : betaConst < 1.70319 := by
  have hsq3_lo : (1.7320508 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq3_pos : 0 < Real.sqrt 3 := by linarith
  have hinv_lt : 1 / Real.sqrt 3 < (0.577350275 : ℝ) := by
    calc 1 / Real.sqrt 3 < 1 / (1.7320508 : ℝ) :=
          one_div_lt_one_div_of_lt (by norm_num) hsq3_lo
      _ < (0.577350275 : ℝ) := by norm_num
  have harg_lo : (0.422649725 : ℝ) < 1 - 1 / Real.sqrt 3 := by linarith
  have harg_pos : 0 < 1 - 1 / Real.sqrt 3 := by linarith
  have hexp_lo : Real.exp (-0.861215 : ℝ) < 0.422649725 := by
    have h1 := Real.exp_bound (x := (-0.861215 : ℝ)) (by norm_num) (n := 10) (Nat.succ_pos 9)
    rw [abs_le] at h1
    have hsum : (∑ m ∈ Finset.range 10, (-0.861215 : ℝ) ^ m / m.factorial) +
        |(-0.861215 : ℝ)| ^ 10 * (11 / ((10 : ℕ).factorial * 10)) < 0.422649725 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith [h1.2]
  have hlog_lo : (-0.861215 : ℝ) < Real.log (1 - 1 / Real.sqrt 3) := by
    rw [Real.lt_log_iff_exp_lt harg_pos]
    exact hexp_lo.trans harg_lo
  rw [betaConst_def]
  linarith

/-- The critical exponent threshold `(betaConst + 1) + 4 + 2√(2(betaConst + 1) + 5)` is strictly
less than `13.155`. -/
theorem remark1_threshold_lt :
    (betaConst + 1) + 4 + 2 * Real.sqrt (2 * (betaConst + 1) + 5) < 13.155 := by
  have hbeta := betaConst_lt_170319
  have hrad : 2 * (betaConst + 1) + 5 < 10.40638 := by linarith
  have hsqrt_lt : Real.sqrt (2 * (betaConst + 1) + 5) < 3.2259 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [show (3.2259 : ℝ) ^ 2 = 10.40643081 by norm_num]
  linarith

/-- Equivalence of the two forms of the exponent threshold condition: for `-1 / 2 ≤ C`,
`1 < C - β - 2√(2C + 1) ↔ (β + 1) + 4 + 2√(2(β + 1) + 5) < C`. -/
theorem remark1_threshold_iff {C : ℝ} (hC : -1 / 2 ≤ C) :
    1 < C - betaConst - 2 * Real.sqrt (2 * C + 1) ↔
      (betaConst + 1) + 4 + 2 * Real.sqrt (2 * (betaConst + 1) + 5) < C := by
  set u : ℝ := betaConst + 1
  set R : ℝ := Real.sqrt (2 * u + 5)
  have hu_lo : 2.7 < u := by dsimp [u]; linarith [one_point_seven_lt_betaConst.1]
  have h2u5_pos : 0 < 2 * u + 5 := by linarith
  have hR_gt3 : 3 < R := by
    dsimp [R]; rw [Real.lt_sqrt (by norm_num)]; linarith
  have hR_sq : R ^ 2 = 2 * u + 5 := Real.sq_sqrt h2u5_pos.le
  have h2C_nn : 0 ≤ 2 * C + 1 := by linarith
  have hsq_root : Real.sqrt (2 * C + 1) ^ 2 = 2 * C + 1 := Real.sq_sqrt h2C_nn
  have hid : (C - (u + 4)) ^ 2 - 4 * (2 * u + 5) = (C - u) ^ 2 - 4 * (2 * C + 1) := by ring
  constructor
  · intro hgt
    have hlt1 : 2 * Real.sqrt (2 * C + 1) < C - u := by dsimp [u]; linarith
    have hCu_pos : 0 < C - u := lt_of_le_of_lt (by positivity) hlt1
    have hsq1 : 4 * (2 * C + 1) < (C - u) ^ 2 := by
      have h := pow_lt_pow_left₀ hlt1 (by positivity) (by decide : 2 ≠ 0)
      nlinarith [hsq_root]
    have hsq2 : (2 * R) ^ 2 < (C - (u + 4)) ^ 2 := by nlinarith [hid, hR_sq]
    have hlow : -(2 * R) < C - (u + 4) := by linarith
    by_contra hle
    push Not at hle
    have hC_le : C - (u + 4) ≤ 2 * R := by linarith
    have habs : |C - (u + 4)| ≤ 2 * R := abs_le.mpr ⟨hlow.le, hC_le⟩
    have hsq3 : (C - (u + 4)) ^ 2 ≤ (2 * R) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs] at h
    linarith
  · intro hlt
    have h2R_lt : 2 * R < C - (u + 4) := by linarith
    have hCu_pos : 0 < C - u := by linarith
    have hsq2 : 4 * (2 * u + 5) < (C - (u + 4)) ^ 2 := by
      have h := pow_lt_pow_left₀ h2R_lt (by positivity) (by decide : 2 ≠ 0)
      nlinarith [hR_sq]
    have hsq1 : (2 * Real.sqrt (2 * C + 1)) ^ 2 < (C - u) ^ 2 := by nlinarith [hid, hsq_root]
    have hsqrt_lt : 2 * Real.sqrt (2 * C + 1) < C - u := by
      by_contra hle
      push Not at hle
      have h := pow_le_pow_left₀ hCu_pos.le hle 2
      linarith
    dsimp [u] at hsqrt_lt
    linarith

/-! ### 2. Main Criterion and Garaev MPPC Corollary -/

/-- **Main additive energy criterion (general asymptotic form)**: if `a : ℕ → ℕ` is strictly
increasing, `C` satisfies `1 < C - β - 2√(2C + 1)`, and `E[prefixSet a N] ≤ M * N³ / (log N)^C`
for some constant `M > 0` and all sufficiently large `N`, then `a` has metric Poissonian pair
correlation (`HasMPPC a`). -/
theorem main_theorem_of_energy_bound {a : ℕ → ℕ} (ha : StrictMono a) {C : ℝ}
    (hC : 1 < C - betaConst - 2 * Real.sqrt (2 * C + 1))
    (hE : ∃ M > 0, ∀ᶠ N in atTop,
      (E[prefixSet a N] : ℝ) ≤ M * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ C) :
    HasMPPC a := by
  obtain ⟨M, hM_pos, hE_ev⟩ := hE
  have hC_ge_half : -1 / 2 ≤ C := by
    have hbeta := one_point_seven_lt_betaConst.1
    have hsqrt_nn : 0 ≤ Real.sqrt (2 * C + 1) := Real.sqrt_nonneg _
    linarith
  have hC_thr : (betaConst + 1) + 4 + 2 * Real.sqrt (2 * (betaConst + 1) + 5) < C :=
    (remark1_threshold_iff hC_ge_half).mp hC
  have hC_gt12 : 12.7 < C := by
    have hbeta := one_point_seven_lt_betaConst.1
    have h3 : (3 : ℝ) < Real.sqrt (2 * (betaConst + 1) + 5) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    linarith
  set η : ℝ := (C - betaConst - 2 * Real.sqrt (2 * C + 1)) - 1
  have hη_pos : 0 < η := sub_pos.mpr hC
  set ε : ℝ := min (η / 2) 1
  have hε_pos : 0 < ε := lt_min (by linarith) zero_lt_one
  have hε_le_half : ε ≤ η / 2 := min_le_left _ _
  have hε_le_one : ε ≤ 1 := min_le_right _ _
  set C' : ℝ := C - ε
  have hC'_ge : 15 / 2 ≤ C' := by dsimp [C']; linarith
  have hC'_rem : 1 < C' - betaConst - 2 * Real.sqrt (2 * C' + 1) := by
    have hsqrt_le : Real.sqrt (2 * C' + 1) ≤ Real.sqrt (2 * C + 1) :=
      Real.sqrt_le_sqrt (by dsimp [C']; linarith)
    dsimp [C', η] at hε_le_half ⊢
    linarith
  set δ : ℝ := (C' - betaConst - 2 * Real.sqrt (2 * C' + 1)) - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hC'_rem
  have htend_log : Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε_pos).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hM_ev : ∀ᶠ N : ℕ in atTop, M ≤ (Real.log (N : ℝ)) ^ ε := htend_log.eventually_ge_atTop M
  have hE'_ev : ∀ᶠ N in atTop,
      55 ≤ N ∧ (E[prefixSet a N] : ℝ) ≤ (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ C' := by
    filter_upwards [eventually_ge_atTop 55, hE_ev, hM_ev] with N hN55 hEN hMN
    refine ⟨hN55, ?_⟩
    have hN_ge55 : (55 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN55
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have hpowC_pos : 0 < (Real.log (N : ℝ)) ^ C := Real.rpow_pos_of_pos hlog_pos C
    have hpowC'_pos : 0 < (Real.log (N : ℝ)) ^ C' := Real.rpow_pos_of_pos hlog_pos C'
    have hpow_mul : (Real.log (N : ℝ)) ^ C = (Real.log (N : ℝ)) ^ ε * (Real.log (N : ℝ)) ^ C' := by
      rw [← Real.rpow_add hlog_pos]
      congr 1; dsimp [C']; ring
    calc (E[prefixSet a N] : ℝ) ≤ M * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ C := hEN
      _ ≤ (Real.log (N : ℝ)) ^ ε * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ C := by gcongr
      _ = (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ C' := by
          rw [hpow_mul]
          field_simp [(Real.rpow_pos_of_pos hlog_pos ε).ne', hpowC'_pos.ne']
  refine hasMPPC_of_pairCorrelationVar_decay_real hδ_pos fun s hs ↦ ?_
  obtain ⟨Cv, hCv_pos, N₀, hN₀⟩ := pairCorrelationVar_le_eventually ha hs
  set C_tot : ℝ := Cv * (2050 * (1 + Real.exp 8))
  have hC_tot_pos : 0 < C_tot := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((eventually_ge_atTop N₀).and hE'_ev)
  refine ⟨C_tot, hC_tot_pos, N₁, fun N hN ↦ ?_⟩
  obtain ⟨hN_ge0, hN55, hEN⟩ := hN₁ N hN
  have hcard_eq : (prefixSet a N).card = N := card_prefixSet_of_strictMono ha N
  have hcard55 : 55 ≤ (prefixSet a N).card := hcard_eq.symm ▸ hN55
  have hEN_A : (E[prefixSet a N] : ℝ) ≤
      ((prefixSet a N).card : ℝ) ^ 3 / (Real.log ((prefixSet a N).card : ℝ)) ^ C' := by
    simpa [hcard_eq] using hEN
  have hvar := hN₀ N hN_ge0
  have hgcd := gcdSumReal_repFun_le_const hC'_ge hcard55 hEN_A
  rw [hcard_eq] at hgcd
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge55 : (55 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN55
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hcoeff_nn : 0 ≤ Cv * (Real.log (N : ℝ) / (N : ℝ) ^ 3) := by positivity
  have hmul_le := hvar.trans (mul_le_mul_of_nonneg_left hgcd hcoeff_nn)
  have hlog_eq : Real.log (N : ℝ) *
      (Real.log (N : ℝ)) ^ (betaConst - 1 + 2 * Real.sqrt (2 * C' + 1) - C') =
      1 / (Real.log (N : ℝ)) ^ (1 + δ) := by
    have hneg : betaConst - 1 + 2 * Real.sqrt (2 * C' + 1) - C' + 1 = -(1 + δ) := by
      dsimp [δ]; ring
    rw [mul_comm, ← Real.rpow_add_one hlog_pos.ne', hneg, Real.rpow_neg hlog_pos.le, one_div]
  calc pairCorrelationVar s a N
      ≤ Cv * (Real.log (N : ℝ) / (N : ℝ) ^ 3) *
          (2050 * (1 + Real.exp 8) * (N : ℝ) ^ 3 *
            (Real.log (N : ℝ)) ^ (betaConst - 1 + 2 * Real.sqrt (2 * C' + 1) - C')) := hmul_le
    _ = C_tot * (Real.log (N : ℝ) *
          (Real.log (N : ℝ)) ^ (betaConst - 1 + 2 * Real.sqrt (2 * C' + 1) - C')) := by
        dsimp [C_tot]
        field_simp [hN_pos.ne']
    _ = C_tot / (Real.log (N : ℝ)) ^ (1 + δ) := by rw [hlog_eq, mul_one_div]

/-- **Main MPPC criterion (sharp exponent condition)**: if `a : ℕ → ℕ` is strictly increasing, `C`
satisfies `1 < C - β - 2√(2C + 1)`, and `E[prefixSet a N] ≤ N³ / (log N)^C` for all sufficiently
large `N`, then `a` has metric Poissonian pair correlation (`HasMPPC a`). -/
theorem main_theorem_remark {a : ℕ → ℕ} (ha : StrictMono a) {C : ℝ}
    (hC : 1 < C - betaConst - 2 * Real.sqrt (2 * C + 1))
    (hE : ∀ᶠ N in atTop, (E[prefixSet a N] : ℝ) ≤ (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ C) :
    HasMPPC a :=
  main_theorem_of_energy_bound ha hC ⟨1, zero_lt_one, by simpa using hE⟩

/-- **Main additive energy criterion (`13.155 ≤ C` form)**: if `a : ℕ → ℕ` is strictly increasing,
`13.155 ≤ C`, and `E[prefixSet a N] ≤ N³ / (log N)^C` for all sufficiently large `N`, then `a`
has metric Poissonian pair correlation (`HasMPPC a`). -/
theorem main_theorem {a : ℕ → ℕ} (ha : StrictMono a) {C : ℝ} (hC : 13.155 ≤ C)
    (hE : ∀ᶠ N in atTop, (E[prefixSet a N] : ℝ) ≤ (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ C) :
    HasMPPC a :=
  main_theorem_remark ha
    ((remark1_threshold_iff (by linarith)).mpr (remark1_threshold_lt.trans_le hC)) hE

/-- **Garaev corollary (shifted strictly monotone version)**: for any `K ≥ 14.155`, the sequence
$n \mapsto \lfloor (n + 2)(\log (n + 2))^K \rfloor$ has metric Poissonian pair correlation. -/
theorem garaev_cor2_mppc_shifted {K : ℝ} (hK : 14.155 ≤ K) :
    HasMPPC (garaevSeqShifted K) := by
  have hK1 : 1 ≤ K := by linarith
  have hC : 13.155 ≤ K - 1 := by linarith
  obtain ⟨CG, hCG_pos, hCG⟩ := garaev_cor2_addEnergy_shifted_le hK1
  exact main_theorem_of_energy_bound (garaevSeqShifted_strictMono hK1)
    ((remark1_threshold_iff (by linarith)).mpr (remark1_threshold_lt.trans_le hC))
    ⟨CG, hCG_pos, eventually_atTop.mpr ⟨2, hCG⟩⟩

/-- **Garaev MPPC criterion**: for any `K ≥ 14.155`, the sequence
$n \mapsto \lfloor n (\log n)^K \rfloor$ has metric Poissonian pair correlation (`HasMPPC`). -/
theorem garaev_cor2_mppc {K : ℝ} (hK : 14.155 ≤ K) : HasMPPC (garaevSeq K) := by
  have hK1 : 1 ≤ K := by linarith
  have ha1 : garaevSeq K 1 = 0 := by simp [garaevSeq_def, Real.zero_rpow (by linarith : K ≠ 0)]
  have hlog2_lt : Real.log 2 < 3 / 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 := Real.exp_bound (x := (3 / 4 : ℝ)) (by norm_num) (n := 4) (Nat.succ_pos 3)
    rw [abs_le] at h1
    have hsum : (2 : ℝ) <
        (∑ m ∈ Finset.range 4, (3 / 4 : ℝ) ^ m / m.factorial) -
          |(3 / 4 : ℝ)| ^ 4 * (5 / ((4 : ℕ).factorial * 4)) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith [h1.1]
  have ha2 : garaevSeq K 2 = 0 := by
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hpow : (Real.log 2) ^ K ≤ (Real.log 2) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge' hlog2_nn (hlog2_lt.le.trans (by norm_num))
        (by norm_num) (by linarith)
    have hcub : (Real.log 2) ^ (3 : ℝ) ≤ (3 / 4 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast (3 / 4 : ℝ) 3]
      exact Real.rpow_le_rpow hlog2_nn hlog2_lt.le (by norm_num)
    have h2 : (2 : ℝ) * (Real.log 2) ^ K < 1 := by
      calc (2 : ℝ) * (Real.log 2) ^ K ≤ 2 * (3 / 4 : ℝ) ^ (3 : ℕ) := by linarith
        _ < 1 := by norm_num
    rw [garaevSeq_def, Nat.cast_ofNat]
    exact Nat.floor_eq_zero.mpr h2
  have ha3 : 3 ≤ garaevSeq K 3 := by
    have hlog3 : 1 < Real.log 3 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
    have hpow : 1 ≤ (Real.log 3) ^ K := Real.one_le_rpow hlog3.le (by positivity)
    rw [garaevSeq_def, Nat.cast_ofNat]
    exact Nat.le_floor (by norm_num; nlinarith)
  have hne : ∀ m, 3 ≤ m → garaevSeq K m ≠ garaevSeq K 1 ∧ garaevSeq K m ≠ garaevSeq K 2 := by
    intro m hm
    have hm3 : 3 ≤ garaevSeq K m := by
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact ha3
      · exact le_trans ha3 (garaevSeq_strictMonoOn hK1 (by simp) (by simp; omega) hlt).le
    rw [ha1, ha2]
    exact ⟨by omega, by omega⟩
  exact hasMPPC_of_shift_two (fun n _ ↦ garaevSeqShifted_eq K n) hne (garaev_cor2_mppc_shifted hK)

/-- **Intended-domain non-vacuity witness**: the hypotheses of `main_theorem` are jointly
satisfied by `a = garaevSeqShifted 16` and `C = 13.155`. -/
theorem exists_main_theorem_witness :
    ∃ (a : ℕ → ℕ) (C : ℝ), StrictMono a ∧ 13.155 ≤ C ∧
      (∀ᶠ N in atTop, (E[prefixSet a N] : ℝ) ≤ (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ C) ∧
      HasMPPC a := by
  obtain ⟨CG, _, hCG⟩ := garaev_cor2_addEnergy_shifted_le (K := 16) (by norm_num)
  have hlog :
      Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ ((16 - 1 : ℝ) - 13.155)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hE : ∀ᶠ N in atTop,
      (E[prefixSet (garaevSeqShifted 16) N] : ℝ) ≤
        (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (13.155 : ℝ) := by
    filter_upwards [eventually_ge_atTop 3, hlog.eventually_ge_atTop CG] with N hN3 hNlog
    have hE_N := hCG N (by omega)
    have hN3' : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have hpow_pos : 0 < (Real.log (N : ℝ)) ^ (13.155 : ℝ) := Real.rpow_pos_of_pos hlog_pos _
    have hpow_eq : (Real.log (N : ℝ)) ^ (16 - 1 : ℝ) =
        (Real.log (N : ℝ)) ^ ((16 - 1 : ℝ) - 13.155) * (Real.log (N : ℝ)) ^ (13.155 : ℝ) := by
      rw [← Real.rpow_add hlog_pos]
      congr 1; ring
    calc (E[prefixSet (garaevSeqShifted 16) N] : ℝ)
        ≤ CG * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (16 - 1 : ℝ) := hE_N
      _ ≤ (Real.log (N : ℝ)) ^ ((16 - 1 : ℝ) - 13.155) * (N : ℝ) ^ 3 /
            (Real.log (N : ℝ)) ^ (16 - 1 : ℝ) := by gcongr
      _ = (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (13.155 : ℝ) := by
          rw [hpow_eq]
          field_simp [(Real.rpow_pos_of_pos hlog_pos _).ne', hpow_pos.ne']
  exact ⟨garaevSeqShifted 16, 13.155, garaevSeqShifted_strictMono (by norm_num), le_rfl, hE,
    main_theorem (garaevSeqShifted_strictMono (by norm_num)) le_rfl hE⟩

/-- **Main MPPC criterion (`arXiv:2506.15274v2` Remark 1, ceiling condition)**: if `a : ℕ → ℕ`
is strictly increasing, `C` satisfies `1 < C - β - 4 ⌈√(2C + 1 + 10⁻¹⁸)/2⌉`, and
`E[prefixSet a N] ≤ N³ / (log N)^C` for all sufficiently large `N`, then `HasMPPC a`. -/
theorem main_theorem_remark_v2 {a : ℕ → ℕ} (ha : StrictMono a) {C : ℝ}
    (hC : 1 < C - betaConst -
      4 * (Nat.ceil (Real.sqrt (2 * C + 1 + 1 / (10 : ℝ) ^ 18) / 2) : ℝ))
    (hE : ∀ᶠ N in atTop, (E[prefixSet a N] : ℝ) ≤ (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ C) :
    HasMPPC a := by
  have hsqrt_le : 2 * Real.sqrt (2 * C + 1) ≤
      4 * (Nat.ceil (Real.sqrt (2 * C + 1 + 1 / (10 : ℝ) ^ 18) / 2) : ℝ) := by
    have h1 : Real.sqrt (2 * C + 1) ≤ Real.sqrt (2 * C + 1 + 1 / (10 : ℝ) ^ 18) :=
      Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ 1 / (10 : ℝ) ^ 18 by positivity])
    have h2 : Real.sqrt (2 * C + 1 + 1 / (10 : ℝ) ^ 18) / 2 ≤
        (Nat.ceil (Real.sqrt (2 * C + 1 + 1 / (10 : ℝ) ^ 18) / 2) : ℝ) := Nat.le_ceil _
    linarith
  exact main_theorem_remark ha (by linarith) hE

/-- **Main additive energy criterion (`arXiv:2506.15274v2` Theorem 1.1, `14.71 ≤ C`)**: if
`a : ℕ → ℕ` is strictly increasing, `14.71 ≤ C`, and `E[prefixSet a N] ≤ N³ / (log N)^C` for
all sufficiently large `N`, then `a` has metric Poissonian pair correlation (`HasMPPC a`). -/
theorem main_theorem_v2 {a : ℕ → ℕ} (ha : StrictMono a) {C : ℝ} (hC : 14.71 ≤ C)
    (hE : ∀ᶠ N in atTop, (E[prefixSet a N] : ℝ) ≤ (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ C) :
    HasMPPC a :=
  main_theorem ha (by linarith) hE

/-- **Garaev corollary (`arXiv:2506.15274v2` shifted form, `15.71 ≤ K`)**: for any `K ≥ 15.71`,
$n \mapsto \lfloor (n + 2) (\log (n + 2))^K \rfloor$ has `HasMPPC`. -/
theorem garaev_cor2_mppc_shifted_v2 {K : ℝ} (hK : 15.71 ≤ K) :
    HasMPPC (garaevSeqShifted K) :=
  garaev_cor2_mppc_shifted (by linarith)

/-- **Garaev corollary (`arXiv:2506.15274v2` Corollary 1.2, `15.71 ≤ K`)**: for any `K ≥ 15.71`,
$n \mapsto \lfloor n (\log n)^K \rfloor$ has metric Poissonian pair correlation (`HasMPPC`). -/
theorem garaev_cor2_mppc_v2 {K : ℝ} (hK : 15.71 ≤ K) : HasMPPC (garaevSeq K) :=
  garaev_cor2_mppc (by linarith)

/-- **Intended-domain non-vacuity witness for `main_theorem_v2`**: the hypotheses of
`main_theorem_v2` are jointly satisfied by `a = garaevSeqShifted 16` and `C = 14.71`. -/
theorem exists_main_theorem_witness_v2 :
    ∃ (a : ℕ → ℕ) (C : ℝ), StrictMono a ∧ 14.71 ≤ C ∧
      (∀ᶠ N in atTop, (E[prefixSet a N] : ℝ) ≤ (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ C) ∧
      HasMPPC a := by
  obtain ⟨CG, _, hCG⟩ := garaev_cor2_addEnergy_shifted_le (K := 16) (by norm_num)
  have hlog :
      Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ ((16 - 1 : ℝ) - 14.71)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hE : ∀ᶠ N in atTop,
      (E[prefixSet (garaevSeqShifted 16) N] : ℝ) ≤
        (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (14.71 : ℝ) := by
    filter_upwards [eventually_ge_atTop 3, hlog.eventually_ge_atTop CG] with N hN3 hNlog
    have hE_N := hCG N (by omega)
    have hN3' : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have hpow_pos : 0 < (Real.log (N : ℝ)) ^ (14.71 : ℝ) := Real.rpow_pos_of_pos hlog_pos _
    have hpow_eq : (Real.log (N : ℝ)) ^ (16 - 1 : ℝ) =
        (Real.log (N : ℝ)) ^ ((16 - 1 : ℝ) - 14.71) * (Real.log (N : ℝ)) ^ (14.71 : ℝ) := by
      rw [← Real.rpow_add hlog_pos]
      congr 1; ring
    calc (E[prefixSet (garaevSeqShifted 16) N] : ℝ)
        ≤ CG * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (16 - 1 : ℝ) := hE_N
      _ ≤ (Real.log (N : ℝ)) ^ ((16 - 1 : ℝ) - 14.71) * (N : ℝ) ^ 3 /
            (Real.log (N : ℝ)) ^ (16 - 1 : ℝ) := by gcongr
      _ = (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (14.71 : ℝ) := by
          rw [hpow_eq]
          field_simp [(Real.rpow_pos_of_pos hlog_pos _).ne', hpow_pos.ne']
  exact ⟨garaevSeqShifted 16, 14.71, garaevSeqShifted_strictMono (by norm_num), le_rfl, hE,
    main_theorem_v2 (garaevSeqShifted_strictMono (by norm_num)) le_rfl hE⟩

end Papers.arxiv_2506_15274

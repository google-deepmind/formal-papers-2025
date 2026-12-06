module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie and Wouter van Doorn,
"Resolution of two conjectures by Erdős and Hall concerning separable numbers",
arXiv:2510.19727 (v1), https://arxiv.org/abs/2510.19727.
Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import Papers.arxiv_2510_19727.Defs
public import Papers.arxiv_2510_19727.DivisorGrowth
public import Papers.arxiv_2510_19727.PrimeGapBounds

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Positive Lower Density of Separable Powers of Two

This module formalizes Theorem 6 (`\label{thm:posdens_2^kseparable}`, lines 165–211) of Section 2
of Cambie and van Doorn (`arXiv:2510.19727v1`), proving that the set of positive integers $k$ for
which $2 ^ k$ is separable has strictly positive lower asymptotic natural density at least
$1 / 2 ^ {t + 1}$.

Building on the consecutive-divisor growth set $S$ and lower bound $|S(x)| > x / 2$ established in
`Papers.arxiv_2510_19727.DivisorGrowth` (Lemmas 4–5) and the prime-factor tower estimates
established in `Papers.arxiv_2510_19727.PrimeGapBounds` (Lemma 3 and Claims 7–8), we show that
$2 ^ k$ is separable for every $k \in 2 ^ t S$ via an explicit interlocking prime-power product
$m = 231 \prod_{i = 3}^{r - 1} p_i^{e_i}$ (indexed from $i = 3$, matching the fourth prime factor
$p_4$ in $1$-based paper notation), record the non-vacuity witness $2 ^ t \in 2 ^ t S$, and deduce
the lower asymptotic density bound.

## Main declarations

* `Papers.arxiv_2510_19727.isSeparable_two_pow_of_mem_divisorExpBoundedSet`,
  `Papers.arxiv_2510_19727.isSeparable_two_pow_of_mem_separableBaseSet`,
  `Papers.arxiv_2510_19727.isSeparable_two_pow_of_mem_two_pow_smul`:
  $2 ^ k$ is separable for every $k \in 2 ^ t S$.
* `Papers.arxiv_2510_19727.two_pow_separableExpShift_mem_two_pow_smul`:
  non-vacuity witness $2 ^ t \in 2 ^ t S$ realized at $1 \in S$.
* `Papers.arxiv_2510_19727.one_div_two_pow_le_lowerAsymptoticDensity_isSeparable_two_pow`,
  `Papers.arxiv_2510_19727.one_div_two_pow_le_lowerAsymptoticDensity_isSeparable_two_pow'`,
  `Papers.arxiv_2510_19727.lowerAsymptoticDensity_isSeparable_two_pow_pos`: the lower asymptotic
  natural density of exponents $k$ for which $2 ^ k$ is separable is at least
  $1 / 2 ^ {t + 1} > 0$.

## Source correspondence

* Abstract (`arXiv:2510.19727v1`, line 73) and Section 2 (lines 121, 163):
  `lowerAsymptoticDensity_isSeparable_two_pow_pos`.
* Section 2, Lemma 3 (`\label{lem:bhp}`, lines 123–125): see
  `Papers.arxiv_2510_19727.PrimeGapBounds`.
* Section 2, Lemma 4 (`\label{lem:tenenbaum}`, lines 129–131) and Lemma 5
  (`\label{lem:rela_consec_divisors}`, lines 133–161): see
  `Papers.arxiv_2510_19727.DivisorGrowth`.
* Section 2, Claim 7 (`\label{claim:est_ej}`, lines 176–182) and Claim 8
  (`\label{claim:pi_lower_bound}`, lines 186–200): see
  `Papers.arxiv_2510_19727.PrimeGapBounds`.
* Section 2, Theorem 6 (`\label{thm:posdens_2^kseparable}`, lines 165–211):
  `isSeparable_two_pow_of_mem_divisorExpBoundedSet`,
  `isSeparable_two_pow_of_mem_separableBaseSet`,
  `isSeparable_two_pow_of_mem_two_pow_smul`,
  `two_pow_separableExpShift_mem_two_pow_smul`,
  `one_div_two_pow_le_lowerAsymptoticDensity_isSeparable_two_pow`,
  `one_div_two_pow_le_lowerAsymptoticDensity_isSeparable_two_pow'`,
  `lowerAsymptoticDensity_isSeparable_two_pow_pos`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_19727

/-! ### Separability of $2^k$ for $k \in 2^t S$ and positive lower asymptotic density -/

/-- Base-case divisors of $231 = 3 \cdot 7 \cdot 11$ covering the eight dyadic intervals
$[2^d, 2^{d+1})$ for $0 \le d < 8$ with upper slack $10 / 11$. -/
private lemma exists_dvd_231_dyadic {d : ℕ} (hd : d < 8) :
    ∃ d' : ℕ, d' ∣ 231 ∧ (2 : ℝ) ^ d ≤ (d' : ℝ) ∧ (1 ≤ d → (2 : ℝ) ^ d < (d' : ℝ)) ∧
      (d' : ℝ) / (2 : ℝ) ^ (d + 1) ≤ 10 / 11 := by
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | d
  · exact ⟨1, by decide, by norm_num, fun h ↦ by omega, by norm_num⟩
  · exact ⟨3, by decide, by norm_num, fun _ ↦ by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by norm_num, fun _ ↦ by norm_num, by norm_num⟩
  · exact ⟨11, by decide, by norm_num, fun _ ↦ by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by norm_num, fun _ ↦ by norm_num, by norm_num⟩
  · exact ⟨33, by decide, by norm_num, fun _ ↦ by norm_num, by norm_num⟩
  · exact ⟨77, by decide, by norm_num, fun _ ↦ by norm_num, by norm_num⟩
  · exact ⟨231, by decide, by norm_num, fun _ ↦ by norm_num, by norm_num⟩
  · omega

/-- Finite geometric bound $\sum_{i = 3}^{r - 1} 4 ^ {-(i + 1)} \le 1 / 192$ for all
$r \in \mathbb{N}$. -/
private lemma sum_Ico_three_inv_four_pow_le (r : ℕ) :
    ∑ i ∈ Finset.Ico 3 r, 1 / (4 : ℝ) ^ (i + 1) ≤ 1 / 192 := by
  rcases lt_or_ge r 3 with hr | hr
  · rw [Finset.Ico_eq_empty_of_le hr.le, Finset.sum_empty]; norm_num
  · have htel : ∀ m : ℕ, 3 ≤ m →
        3 * ∑ i ∈ Finset.Ico 3 m, 1 / (4 : ℝ) ^ (i + 1) = 1 / 64 - 1 / (4 : ℝ) ^ m := by
      intro m hm; induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ j hj ih => rw [Finset.sum_Ico_succ_top hj, mul_add, ih, pow_succ]; field_simp; ring
    linarith [htel r hr, show (0 : ℝ) ≤ 1 / (4 : ℝ) ^ r by positivity]

/-- Stage-$j$ partial witness product $m_j := 231 \prod_{3 \le i < j} p_i ^ {e_i}$. -/
private noncomputable def towerWitnessPartial (k j : ℕ) : ℕ :=
  231 * ∏ i ∈ Finset.Ico 3 j, prefixPrimeNext k i ^ primeFactorPred k i

/-- Strict growth $p_{i_1} < p_{i_2}$ of `prefixPrimeNext (2 ^ t * k')` for $3 \le i_1 < i_2 < r$,
together with $11 < p_3$. -/
private lemma prefixPrimeNext_strictMono {t k' : ℕ} (ht : 50 ≤ t)
    (hk' : k' ∈ divisorExpBoundedSet (Real.log 2 * (2 : ℝ) ^ (t - 2))) :
    11 < prefixPrimeNext (2 ^ t * k') 3 ∧
      ∀ {i₁ i₂ : ℕ}, 3 ≤ i₁ → i₁ < i₂ → i₂ < (2 ^ t * k').primeFactorsList.length →
        prefixPrimeNext (2 ^ t * k') i₁ < prefixPrimeNext (2 ^ t * k') i₂ := by
  set k : ℕ := 2 ^ t * k'
  have hk'_pos : 0 < k' := (mem_divisorExpBoundedSet_iff.mp hk').1
  have hL : k.primeFactorsList = List.replicate t 2 ++ k'.primeFactorsList :=
    primeFactorsList_two_pow_mul t hk'_pos
  have htake3 : (k.primeFactorsList.take 3).prod = 8 := by
    rw [hL, List.take_append_of_le_length (by simpa using (by omega : 3 ≤ t)),
      List.take_replicate, min_eq_left (by omega : 3 ≤ t), List.prod_replicate]; norm_num
  have hp3 : 11 < prefixPrimeNext k 3 := by
    have hn3 : prefixPrimeProdPowTwo k 3 = 256 := by
      rw [prefixPrimeProdPowTwo_def, htake3]; norm_num
    have := lt_nextPrimeAbove (prefixPrimeProdPowTwo k 3)
    rw [prefixPrimeNext_def]; omega
  have hexp_lt2 : Real.exp (1 / 256) < 2 := by
    have h1 : (255 / 256 : ℝ) ≤ Real.exp (-(1 / 256 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 256 : ℝ))]
    have h2 : (255 / 256 : ℝ) * Real.exp (1 / 256) ≤ 1 :=
      (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    linarith
  have hstep : ∀ i : ℕ, 3 ≤ i → i + 1 < k.primeFactorsList.length →
      prefixPrimeNext k i < prefixPrimeNext k (i + 1) := by
    intro i hi3 hi1
    have hi_lt : i < k.primeFactorsList.length := by omega
    have hclaim8 := nextPrime_div_pow_lt_exp ht hk' hi3 hi_lt
    have hp2 : 2 ≤ k.primeFactorsList[i] :=
      (Nat.prime_of_mem_primeFactorsList (List.getElem_mem hi_lt)).two_le
    have he_succ : primeFactorPred k i + 1 = k.primeFactorsList[i] := by
      rw [primeFactorPred_def, List.getElem?_eq_getElem hi_lt, Option.getD_some]; omega
    have hrat_ge1 : 1 ≤ (prefixPrimeNext k i : ℝ) / (prefixPrimeProdPowTwo k i : ℝ) := by
      rw [one_le_div (by rw [prefixPrimeProdPowTwo_def]; positivity)]
      exact_mod_cast (lt_nextPrimeAbove (prefixPrimeProdPowTwo k i)).le
    have hle_pow : (prefixPrimeNext k i : ℝ) / (prefixPrimeProdPowTwo k i : ℝ) ≤
        ((prefixPrimeNext k i : ℝ) / (prefixPrimeProdPowTwo k i : ℝ)) ^ (primeFactorPred k i) := by
      simpa using pow_le_pow_right₀ hrat_ge1 (by omega : 1 ≤ primeFactorPred k i)
    have hexp_le : Real.exp (1 / (4 : ℝ) ^ (i + 1)) ≤ Real.exp (1 / 256) :=
      Real.exp_le_exp.mpr (one_div_le_one_div_of_le (by norm_num)
        (by rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num]
            exact pow_le_pow_right₀ (by norm_num) (by omega)))
    have hp_lt_2n : prefixPrimeNext k i < 2 * prefixPrimeProdPowTwo k i := by
      exact_mod_cast (div_lt_iff₀ (by rw [prefixPrimeProdPowTwo_def]; positivity)).mp
        ((hle_pow.trans_lt hclaim8).trans (hexp_le.trans_lt hexp_lt2))
    have h2n_le : 2 * prefixPrimeProdPowTwo k i ≤ prefixPrimeProdPowTwo k (i + 1) := by
      rw [prefixPrimeProdPowTwo_def, prefixPrimeProdPowTwo_def, ← pow_succ', List.take_add_one,
        List.getElem?_eq_getElem hi_lt, Option.toList_some, List.prod_append, List.prod_singleton,
        ← he_succ]
      refine Nat.pow_le_pow_right Nat.two_pos ?_
      have hpos1 : 1 ≤ (k.primeFactorsList.take i).prod :=
        Nat.one_le_two_pow.trans (two_pow_le_prod_take_primeFactorsList k i hi_lt.le)
      nlinarith
    exact lt_of_lt_of_le hp_lt_2n h2n_le |>.trans (lt_nextPrimeAbove _)
  refine ⟨hp3, fun {i₁ i₂} hi₁ hlt hi₂ ↦ ?_⟩
  induction i₂, hlt using Nat.le_induction with
  | base => exact hstep i₁ hi₁ hi₂
  | succ j _ ih => exact (ih (by omega)).trans (hstep j (by omega) hi₂)

/-- Divisor-count evaluation `#(towerWitnessPartial (2 ^ t * k') j).divisors =
((2 ^ t * k').primeFactorsList.take j).prod` for $3 \le j \le r$. -/
private lemma card_divisors_towerWitnessPartial {t k' j : ℕ} (ht : 50 ≤ t)
    (hk' : k' ∈ divisorExpBoundedSet (Real.log 2 * (2 : ℝ) ^ (t - 2)))
    (hj3 : 3 ≤ j) (hjr : j ≤ (2 ^ t * k').primeFactorsList.length) :
    (towerWitnessPartial (2 ^ t * k') j).divisors.card =
      ((2 ^ t * k').primeFactorsList.take j).prod := by
  obtain ⟨hp3_gt11, hp_mono⟩ := prefixPrimeNext_strictMono ht hk'
  set k : ℕ := 2 ^ t * k'
  have hk'_pos : 0 < k' := (mem_divisorExpBoundedSet_iff.mp hk').1
  have hL : k.primeFactorsList = List.replicate t 2 ++ k'.primeFactorsList :=
    primeFactorsList_two_pow_mul t hk'_pos
  induction j, hj3 using Nat.le_induction with
  | base =>
    have htake3 : (k.primeFactorsList.take 3).prod = 8 := by
      rw [hL, List.take_append_of_le_length (by simpa using (by omega : 3 ≤ t)),
        List.take_replicate, min_eq_left (by omega : 3 ≤ t), List.prod_replicate]; norm_num
    dsimp [towerWitnessPartial]; rw [Finset.Ico_self, Finset.prod_empty, mul_one, htake3]; decide
  | succ j hj3 ih =>
    have hj_lt : j < k.primeFactorsList.length := by omega
    have hm_succ : towerWitnessPartial k (j + 1) =
        towerWitnessPartial k j * prefixPrimeNext k j ^ primeFactorPred k j := by
      dsimp [towerWitnessPartial]; rw [Finset.prod_Ico_succ_top hj3, mul_assoc]
    have hp_pr : (prefixPrimeNext k j).Prime := nextPrimeAbove_prime _
    have hp_gt11 : 11 < prefixPrimeNext k j := by
      rcases eq_or_lt_of_le hj3 with rfl | hgt
      · exact hp3_gt11
      · exact hp3_gt11.trans (hp_mono le_rfl hgt hj_lt)
    have hnot_dvd : ¬ prefixPrimeNext k j ∣ towerWitnessPartial k j := by
      dsimp [towerWitnessPartial]; intro hdvd
      rcases hp_pr.dvd_mul.mp hdvd with h231 | hprod
      · rw [show (231 : ℕ) = 3 * 7 * 11 by rfl] at h231
        rcases hp_pr.dvd_mul.mp h231 with h21 | h11
        · rcases hp_pr.dvd_mul.mp h21 with h3 | h7
          · have := Nat.le_of_dvd (by decide) h3; omega
          · have := Nat.le_of_dvd (by decide) h7; omega
        · have := Nat.le_of_dvd (by decide) h11; omega
      · obtain ⟨i, hiIco, hp_dvd_pow⟩ := (hp_pr.prime.dvd_finsetProd_iff _).mp hprod
        have heq : prefixPrimeNext k j = prefixPrimeNext k i :=
          ((Nat.dvd_prime (nextPrimeAbove_prime _)).mp
            (hp_pr.dvd_of_dvd_pow hp_dvd_pow)).resolve_left hp_pr.ne_one
        have hlt_ij := hp_mono (Finset.mem_Ico.mp hiIco).1 (Finset.mem_Ico.mp hiIco).2 hj_lt
        exact hlt_ij.ne heq.symm
    have hcop : (towerWitnessPartial k j).Coprime (prefixPrimeNext k j ^ primeFactorPred k j) :=
      (hp_pr.coprime_iff_not_dvd.mpr hnot_dvd).symm.pow_right _
    have he_succ : primeFactorPred k j + 1 = k.primeFactorsList[j] := by
      have hp2 := (Nat.prime_of_mem_primeFactorsList (List.getElem_mem hj_lt)).two_le
      rw [primeFactorPred_def, List.getElem?_eq_getElem hj_lt, Option.getD_some]; omega
    rw [hm_succ, hcop.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product,
      ih hj_lt.le, Nat.divisors_prime_pow hp_pr, Finset.card_map, Finset.card_range,
      List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some, List.prod_append,
      List.prod_singleton, he_succ]

/-- Mixed-radix stage induction producing, for every $0 \le d < \prod_{i < j} q_i$, a divisor $d'$
of `towerWitnessPartial k j` in $[2^d, 2^{d+1})$ (strictly $> 2^d$ when $d \ge 1$). -/
private lemma exists_dvd_towerWitnessPartial_dyadic {t k' j : ℕ} (ht : 50 ≤ t)
    (hk' : k' ∈ divisorExpBoundedSet (Real.log 2 * (2 : ℝ) ^ (t - 2)))
    (hj3 : 3 ≤ j) (hjr : j ≤ (2 ^ t * k').primeFactorsList.length)
    {d : ℕ} (hd : d < ((2 ^ t * k').primeFactorsList.take j).prod) :
    ∃ d' : ℕ, d' ∣ towerWitnessPartial (2 ^ t * k') j ∧ (2 : ℝ) ^ d ≤ (d' : ℝ) ∧
      (1 ≤ d → (2 : ℝ) ^ d < (d' : ℝ)) ∧
      (d' : ℝ) / (2 : ℝ) ^ (d + 1) ≤ (10 / 11 : ℝ) *
        ∏ i ∈ Finset.Ico 3 j,
          ((prefixPrimeNext (2 ^ t * k') i : ℝ) /
            (prefixPrimeProdPowTwo (2 ^ t * k') i : ℝ)) ^
              (primeFactorPred (2 ^ t * k') i) := by
  set k : ℕ := 2 ^ t * k'
  have hk'_pos : 0 < k' := (mem_divisorExpBoundedSet_iff.mp hk').1
  have hL : k.primeFactorsList = List.replicate t 2 ++ k'.primeFactorsList :=
    primeFactorsList_two_pow_mul t hk'_pos
  revert d
  induction j, hj3 using Nat.le_induction with
  | base =>
    intro d hd
    have htake3 : (k.primeFactorsList.take 3).prod = 8 := by
      rw [hL, List.take_append_of_le_length (by simpa using (by omega : 3 ≤ t)),
        List.take_replicate, min_eq_left (by omega : 3 ≤ t), List.prod_replicate]; norm_num
    obtain ⟨d', hd'231, hlo_le, hlo_lt, hhi_le⟩ := exists_dvd_231_dyadic (htake3 ▸ hd)
    exact ⟨d', by dsimp [towerWitnessPartial]; simpa using hd'231, hlo_le, hlo_lt,
      by simpa using hhi_le⟩
  | succ j hj3 ih =>
    intro d hd
    have hj_lt : j < k.primeFactorsList.length := by omega
    let M : ℕ := (k.primeFactorsList.take j).prod
    have hM_pos : 0 < M :=
      (Nat.two_pow_pos j).trans_le (two_pow_le_prod_take_primeFactorsList k j hj_lt.le)
    have he_succ : primeFactorPred k j + 1 = k.primeFactorsList[j] := by
      have hp2 := (Nat.prime_of_mem_primeFactorsList (List.getElem_mem hj_lt)).two_le
      rw [primeFactorPred_def, List.getElem?_eq_getElem hj_lt, Option.getD_some]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some, List.prod_append,
      List.prod_singleton, ← he_succ] at hd
    let q : ℕ := d % M
    let c : ℕ := d / M
    have hd_eq : d = M * c + q := (Nat.div_add_mod d M).symm
    have hc_le : c ≤ primeFactorPred k j := by
      have hc_lt : c < primeFactorPred k j + 1 :=
        (Nat.div_lt_iff_lt_mul hM_pos).mpr (mul_comm M (primeFactorPred k j + 1) ▸ hd)
      omega
    obtain ⟨d₀, hd₀_dvd, hd₀_le, hd₀_lt, hd₀_ub⟩ := ih hj_lt.le (Nat.mod_lt d hM_pos)
    have hn_lt_p : (prefixPrimeProdPowTwo k j : ℝ) < (prefixPrimeNext k j : ℝ) := by
      exact_mod_cast lt_nextPrimeAbove _
    have hn_pos : (0 : ℝ) < prefixPrimeProdPowTwo k j := by
      rw [prefixPrimeProdPowTwo_def]; positivity
    have h2d : (2 : ℝ) ^ d = (2 : ℝ) ^ q * (prefixPrimeProdPowTwo k j : ℝ) ^ c := by
      rw [prefixPrimeProdPowTwo_def, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add, hd_eq,
        add_comm]
    refine ⟨d₀ * prefixPrimeNext k j ^ c, ?_, ?_, ?_, ?_⟩
    · dsimp [towerWitnessPartial]; rw [Finset.prod_Ico_succ_top hj3, ← mul_assoc]
      exact mul_dvd_mul hd₀_dvd (pow_dvd_pow _ hc_le)
    · rw [h2d, Nat.cast_mul, Nat.cast_pow]
      exact mul_le_mul hd₀_le (pow_le_pow_left₀ hn_pos.le hn_lt_p.le c)
        (by positivity) (by positivity)
    · intro hd1; rw [h2d, Nat.cast_mul, Nat.cast_pow]
      by_cases hq1 : 1 ≤ q
      · calc (2 : ℝ) ^ q * (prefixPrimeProdPowTwo k j : ℝ) ^ c
            < (d₀ : ℝ) * (prefixPrimeProdPowTwo k j : ℝ) ^ c :=
              mul_lt_mul_of_pos_right (hd₀_lt hq1) (pow_pos hn_pos c)
          _ ≤ (d₀ : ℝ) * (prefixPrimeNext k j : ℝ) ^ c :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn_pos.le hn_lt_p.le c) (by positivity)
      · have hc1 : c ≠ 0 := by
          intro hc0; rw [hc0, mul_zero, zero_add] at hd_eq; omega
        calc (2 : ℝ) ^ q * (prefixPrimeProdPowTwo k j : ℝ) ^ c
            ≤ (d₀ : ℝ) * (prefixPrimeProdPowTwo k j : ℝ) ^ c :=
              mul_le_mul_of_nonneg_right hd₀_le (pow_pos hn_pos c).le
          _ < (d₀ : ℝ) * (prefixPrimeNext k j : ℝ) ^ c :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hn_lt_p hn_pos.le hc1)
                (lt_of_lt_of_le (by positivity) hd₀_le)
    · have h2d1 : (2 : ℝ) ^ (d + 1) =
          (2 : ℝ) ^ (q + 1) * (prefixPrimeProdPowTwo k j : ℝ) ^ c := by
        rw [prefixPrimeProdPowTwo_def, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add,
          show q + 1 + M * c = d + 1 by omega]
      have hrat_ge1 : 1 ≤ (prefixPrimeNext k j : ℝ) / (prefixPrimeProdPowTwo k j : ℝ) :=
        (one_le_div hn_pos).mpr hn_lt_p.le
      rw [h2d1, Nat.cast_mul, Nat.cast_pow, mul_div_mul_comm, ← div_pow,
        Finset.prod_Ico_succ_top hj3, ← mul_assoc]
      exact mul_le_mul hd₀_ub (pow_le_pow_right₀ hrat_ge1 hc_le) (by positivity)
        (mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ ↦ by positivity))

/-- For every integer $t \ge 50$ and every
$k' \in \mathrm{divisorExpBoundedSet}(\log 2 \cdot 2^{t - 2})$, the power of two $2 ^ {2 ^ t k'}$
is separable. -/
theorem isSeparable_two_pow_of_mem_divisorExpBoundedSet {t k' : ℕ} (ht : 50 ≤ t)
    (hk' : k' ∈ divisorExpBoundedSet (Real.log 2 * (2 : ℝ) ^ (t - 2))) :
    IsSeparable (2 ^ (2 ^ t * k')) := by
  set k : ℕ := 2 ^ t * k'
  have hk'_pos : 0 < k' := (mem_divisorExpBoundedSet_iff.mp hk').1
  have hk_pos : 0 < k := Nat.mul_pos (by positivity) hk'_pos
  let r : ℕ := k.primeFactorsList.length
  have h3_le_r : 3 ≤ r := by
    dsimp [r]
    rw [primeFactorsList_two_pow_mul t hk'_pos, List.length_append, List.length_replicate]
    omega
  let m : ℕ := towerWitnessPartial k r
  have hm_pos : 0 < m :=
    Nat.mul_pos (by decide) (Finset.prod_pos fun _ _ ↦ pow_pos (nextPrimeAbove_prime _).pos _)
  have hm_div_card : m.divisors.card = k := by
    have hcard := card_divisors_towerWitnessPartial ht hk' h3_le_r le_rfl
    dsimp [m, r] at hcard ⊢
    rwa [List.take_length, Nat.prod_primeFactorsList hk_pos.ne'] at hcard
  have hexists_dyadic : ∀ d : ℕ, 1 ≤ d → d < k →
      ∃ d' ∈ m.divisors, 2 ^ d < d' ∧ d' < 2 ^ (d + 1) := by
    intro d hd1 hdk
    have hdr : d < (k.primeFactorsList.take r).prod := by
      dsimp [r]; rwa [List.take_length, Nat.prod_primeFactorsList hk_pos.ne']
    obtain ⟨d', hd'_dvd, _, hd'_gt, hd'_ub⟩ :=
      exists_dvd_towerWitnessPartial_dyadic ht hk' h3_le_r le_rfl hdr
    refine ⟨d', Nat.mem_divisors.mpr ⟨hd'_dvd, hm_pos.ne'⟩, by exact_mod_cast hd'_gt hd1, ?_⟩
    have hprod_le : (∏ i ∈ Finset.Ico 3 r,
        ((prefixPrimeNext k i : ℝ) / (prefixPrimeProdPowTwo k i : ℝ)) ^
          (primeFactorPred k i)) ≤ Real.exp (1 / 192) := by
      have h1 := Finset.prod_le_prod₀ (fun i _ ↦ by rw [prefixPrimeProdPowTwo_def]; positivity)
        fun i hi ↦ (nextPrime_div_pow_lt_exp ht hk'
          (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2).le
      exact (h1.trans_eq (Real.exp_sum _ _).symm).trans
        (Real.exp_le_exp.mpr (sum_Ico_three_inv_four_pow_le r))
    have hexp_192 : Real.exp (1 / 192) < 11 / 10 := by
      have h1 : (191 / 192 : ℝ) ≤ Real.exp (-(1 / 192 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 192 : ℝ))]
      have h2 : (191 / 192 : ℝ) * Real.exp (1 / 192) ≤ 1 :=
        (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
          (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
      linarith
    have hdiv_lt1 : (d' : ℝ) / (2 : ℝ) ^ (d + 1) < 1 :=
      (hd'_ub.trans (mul_le_mul_of_nonneg_left hprod_le (by norm_num))).trans_lt
        (by linarith [mul_lt_mul_of_pos_left hexp_192 (by norm_num : (0 : ℝ) < 10 / 11)])
    exact_mod_cast (div_lt_one (by positivity)).mp hdiv_lt1
  rw [isSeparable_iff]
  refine ⟨m, areInterlocking_iff.mpr ⟨hm_pos, by positivity, ?_, ?_⟩⟩
  · intro a ha b hb ha1 hab
    obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.dvd_of_mem_divisors ha)
    obtain ⟨j, hj_le, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.dvd_of_mem_divisors hb)
    have hi1 : 1 ≤ i := by rcases eq_or_ne i 0 with rfl | _ <;> [simp at ha1; omega]
    have hij : i < j := (Nat.pow_lt_pow_iff_right one_lt_two).mp hab
    obtain ⟨d', hd'_mem, hd'_lo, hd'_hi⟩ := hexists_dyadic i hi1 (by omega)
    exact ⟨d', hd'_mem, hd'_lo, hd'_hi.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))⟩
  · classical
    let gtOneM := m.divisors.filter (1 < ·)
    have hm_split : m.divisors = insert 1 gtOneM := by
      ext x; simp only [Finset.mem_insert, gtOneM, Finset.mem_filter]
      refine ⟨fun hx ↦ ?_, ?_⟩
      · have hx1 : 1 ≤ x := Nat.pos_of_mem_divisors hx
        rcases eq_or_lt_of_le hx1 with rfl | hgt
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hgt⟩
      · rintro (rfl | ⟨hx, _⟩)
        · exact Nat.mem_divisors.mpr ⟨one_dvd m, hm_pos.ne'⟩
        · exact hx
    have hcard_gtOneM : gtOneM.card = k - 1 := by
      have hins : m.divisors.card = gtOneM.card + 1 := by
        rw [hm_split, Finset.card_insert_of_notMem (by simp [gtOneM])]
      omega
    let g : ℕ → ℕ := fun d ↦
      if hd : 1 ≤ d ∧ d < k then (hexists_dyadic d hd.1 hd.2).choose else 0
    have hg_spec : ∀ d ∈ Finset.Ico 1 k, g d ∈ gtOneM ∧ 2 ^ d < g d ∧ g d < 2 ^ (d + 1) := by
      intro d hd; rcases Finset.mem_Ico.mp hd with ⟨hd1, hdk⟩
      have hch := (hexists_dyadic d hd1 hdk).choose_spec
      have hge2 : 2 ≤ 2 ^ d := le_self_pow₀ (by decide) (by omega)
      simp only [g, hd1, hdk, and_self, ↓reduceDIte]
      exact ⟨Finset.mem_filter.mpr ⟨hch.1, by omega⟩, hch.2.1, hch.2.2⟩
    have hg_inj : Set.InjOn g (Finset.Ico 1 k : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ heq
      obtain ⟨_, hlo₁, hhi₁⟩ := hg_spec d₁ hd₁
      obtain ⟨_, hlo₂, hhi₂⟩ := hg_spec d₂ hd₂
      have h12 := (Nat.pow_lt_pow_iff_right one_lt_two).mp (hlo₁.trans (heq ▸ hhi₂))
      have h21 := (Nat.pow_lt_pow_iff_right one_lt_two).mp (hlo₂.trans (heq.symm ▸ hhi₁))
      omega
    have himg_eq : (Finset.Ico 1 k).image g = gtOneM :=
      Finset.eq_of_subset_of_card_le
        (fun _ hx ↦ by rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩; exact (hg_spec d hd).1)
        (by rw [Finset.card_image_of_injOn hg_inj, Nat.card_Ico, hcard_gtOneM])
    intro u₁ hu₁ u₂ hu₂ hu₁_gt1 hu_lt
    have hu₁_gt : u₁ ∈ gtOneM := Finset.mem_filter.mpr ⟨hu₁, hu₁_gt1⟩
    have hu₂_gt : u₂ ∈ gtOneM := Finset.mem_filter.mpr ⟨hu₂, hu₁_gt1.trans hu_lt⟩
    rw [← himg_eq] at hu₁_gt hu₂_gt
    rcases Finset.mem_image.mp hu₁_gt with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_image.mp hu₂_gt with ⟨i₂, hi₂, rfl⟩
    obtain ⟨_, hlo₁, hhi₁⟩ := hg_spec i₁ hi₁
    obtain ⟨_, hlo₂, hhi₂⟩ := hg_spec i₂ hi₂
    have hi₁_lt_i₂ : i₁ < i₂ := by
      by_contra! hle; rcases lt_or_eq_of_le hle with hlt | rfl
      · have := Nat.pow_le_pow_right Nat.two_pos (by omega : i₂ + 1 ≤ i₁); omega
      · omega
    have hi₂_lt_k : i₂ < k := (Finset.mem_Ico.mp hi₂).2
    refine ⟨2 ^ (i₁ + 1), Nat.mem_divisors.mpr
      ⟨pow_dvd_pow 2 (by omega : i₁ + 1 ≤ k), by positivity⟩, hhi₁, ?_⟩
    exact (Nat.pow_le_pow_right Nat.two_pos (by omega : i₁ + 1 ≤ i₂)).trans_lt hlo₂

/-- For every $k' \in S$, the power of two $2 ^ {2 ^ t k'}$ is separable. -/
theorem isSeparable_two_pow_of_mem_separableBaseSet {k' : ℕ} (hk' : k' ∈ separableBaseSet) :
    IsSeparable (2 ^ (2 ^ separableExpShift * k')) := by
  rw [mem_separableBaseSet_iff, separableCutoffC_def] at hk'
  exact isSeparable_two_pow_of_mem_divisorExpBoundedSet
    (by rw [separableExpShift_eq_fifty]) hk'

/-- For every integer $k$ in the image
$\{2^{\mathrm{separableExpShift}} k' : k' \in \mathrm{separableBaseSet}\}$, the power of two $2^k$
is separable. -/
theorem isSeparable_two_pow_of_mem_two_pow_smul {k : ℕ}
    (hk : k ∈ (fun k' : ℕ ↦ 2 ^ separableExpShift * k') '' separableBaseSet) :
    IsSeparable (2 ^ k) := by
  rcases hk with ⟨k', hk', rfl⟩
  exact isSeparable_two_pow_of_mem_separableBaseSet hk'

/-- Non-vacuity witness: $2^t \in 2^t S$, realized at $k' = 1 \in S$. -/
theorem two_pow_separableExpShift_mem_two_pow_smul :
    2 ^ separableExpShift ∈ (fun k' : ℕ ↦ 2 ^ separableExpShift * k') '' separableBaseSet :=
  ⟨1, one_mem_divisorExpBoundedSet _, mul_one _⟩

/-- The set of positive integers $k \ge 1$ for which $2 ^ k$ is separable has lower asymptotic
natural density at least $1 / 2 ^ {t + 1}$. -/
theorem one_div_two_pow_le_lowerAsymptoticDensity_isSeparable_two_pow :
    (1 : ℝ) / (2 : ℝ) ^ (separableExpShift + 1) ≤
      ProbabilityTheory.lowerAsymptoticDensity {k : ℕ | 1 ≤ k ∧ IsSeparable (2 ^ k)} := by
  let A : Set ℕ := {k : ℕ | 1 ≤ k ∧ IsSeparable (2 ^ k)}
  let Q : ℕ := 2 ^ separableExpShift
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  have hQ_real_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ_pos
  rw [ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_Iic_div]
  let f : ℕ → ℝ := fun N ↦ 1 / (2 * (Q : ℝ)) - (1 / 2 : ℝ) * (1 / (N : ℝ))
  let g : ℕ → ℝ := fun N ↦ ((Set.Iic N ∩ A).ncard : ℝ) / (N : ℝ)
  have hf_tendsto : Filter.Tendsto f Filter.atTop
      (nhds (1 / (2 * (Q : ℝ)) - (1 / 2 : ℝ) * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat)
  simp only [mul_zero, sub_zero] at hf_tendsto
  have hg_le_two : ∀ N : ℕ, g N ≤ 2 := fun N ↦ by
    rcases eq_or_ne N 0 with rfl | hN0
    · simp [g]
    · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      rw [div_le_iff₀ hN_pos]
      have hncard : (Set.Iic N ∩ A).ncard ≤ N + 1 := by
        have hle : (Set.Iic N ∩ A).ncard ≤ (Set.Iic N).ncard :=
          Set.ncard_le_ncard Set.inter_subset_left (Set.finite_Iic N)
        have hIic : (Set.Iic N).ncard = N + 1 := by
          rw [← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
        omega
      have hcast : ((Set.Iic N ∩ A).ncard : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hncard
      have h1N : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN0
      linarith
  have hev : f ≤ᶠ[Filter.atTop] g := by
    refine Filter.eventually_atTop.mpr ⟨Q, fun N hNQ ↦ ?_⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le hQ_pos hNQ)
    let x : ℕ := N / Q
    have hx1 : 1 ≤ x := (Nat.le_div_iff_mul_le hQ_pos).mpr (by simpa using hNQ)
    let imgSet : Finset ℕ := (separableBaseFinset x).image (Q * ·)
    have himg_sub : (imgSet : Set ℕ) ⊆ Set.Iic N ∩ A := by
      intro k hk
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hk) with ⟨k', hk', rfl⟩
      rcases mem_separableBaseFinset_iff.mp hk' with ⟨⟨hk'1, hk'x⟩, hk'S⟩
      exact ⟨Set.mem_Iic.mpr ((Nat.mul_le_mul_left Q hk'x).trans (Nat.mul_div_le N Q)),
        Nat.mul_pos hQ_pos hk'1, isSeparable_two_pow_of_mem_separableBaseSet hk'S⟩
    have hcard_le : (separableBaseFinset x).card ≤ (Set.Iic N ∩ A).ncard := by
      have hinj : Function.Injective (Q * ·) := mul_right_injective₀ hQ_pos.ne'
      have h1 : (separableBaseFinset x).card = (imgSet : Set ℕ).ncard := by
        rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj]
      exact h1 ▸ Set.ncard_le_ncard himg_sub ((Set.finite_Iic N).subset Set.inter_subset_left)
    have hhalf_lt : (x : ℝ) / 2 < ((Set.Iic N ∩ A).ncard : ℝ) :=
      (half_lt_card_separableBaseFinset hx1).trans_le (by exact_mod_cast hcard_le)
    have hdiv_ge : (N : ℝ) / (Q : ℝ) - 1 ≤ (x : ℝ) := by
      have hmod : (N : ℝ) = (Q : ℝ) * (x : ℝ) + ((N % Q : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod N Q).symm
      have hlt_Q : ((N % Q : ℕ) : ℝ) < (Q : ℝ) := by exact_mod_cast Nat.mod_lt N hQ_pos
      rw [sub_le_iff_le_add, div_le_iff₀ hQ_real_pos]; linarith
    have hnum_ge : (N : ℝ) / (2 * (Q : ℝ)) - 1 / 2 ≤ ((Set.Iic N ∩ A).ncard : ℝ) := by
      linarith [show (N : ℝ) / (2 * (Q : ℝ)) - 1 / 2 = ((N : ℝ) / (Q : ℝ) - 1) / 2 by ring]
    dsimp [f, g]
    have hfeq : 1 / (2 * (Q : ℝ)) - (1 / 2 : ℝ) * (1 / (N : ℝ)) =
        ((N : ℝ) / (2 * (Q : ℝ)) - 1 / 2) / (N : ℝ) := by
      field_simp [hN_pos.ne', hQ_real_pos.ne']
    exact hfeq ▸ div_le_div_of_nonneg_right hnum_ge hN_pos.le
  have hlim_le := Filter.liminf_le_liminf hev hf_tendsto.isBoundedUnder_ge
    (Filter.isCoboundedUnder_ge_of_le Filter.atTop hg_le_two)
  rw [hf_tendsto.liminf_eq] at hlim_le
  have hpow_eq : (1 : ℝ) / (2 : ℝ) ^ (separableExpShift + 1) = 1 / (2 * (Q : ℝ)) := by
    dsimp [Q]; rw [_root_.pow_succ', Nat.cast_pow, Nat.cast_ofNat]
  exact hpow_eq ▸ hlim_le

/-- Unconditional-index variant: the set of all natural numbers $k$ for which $2 ^ k$ is separable
has lower asymptotic natural density at least $1 / 2 ^ {t + 1}$. -/
theorem one_div_two_pow_le_lowerAsymptoticDensity_isSeparable_two_pow' :
    (1 : ℝ) / (2 : ℝ) ^ (separableExpShift + 1) ≤
      ProbabilityTheory.lowerAsymptoticDensity {k : ℕ | IsSeparable (2 ^ k)} :=
  one_div_two_pow_le_lowerAsymptoticDensity_isSeparable_two_pow.trans
    (ProbabilityTheory.lowerAsymptoticDensity_mono fun _ hk ↦ hk.2)

/-- The lower asymptotic natural density of positive integers $k$ for which $2 ^ k$ is separable is
strictly positive. -/
theorem lowerAsymptoticDensity_isSeparable_two_pow_pos :
    0 < ProbabilityTheory.lowerAsymptoticDensity {k : ℕ | 1 ≤ k ∧ IsSeparable (2 ^ k)} :=
  lt_of_lt_of_le (by positivity)
    one_div_two_pow_le_lowerAsymptoticDensity_isSeparable_two_pow

end Papers.arxiv_2510_19727

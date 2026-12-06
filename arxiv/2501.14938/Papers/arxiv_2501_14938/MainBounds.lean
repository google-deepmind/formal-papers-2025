/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Jasper, Dustin G. Mixon, "Nearly tight
   weighted 2-designs in complex projective spaces of every dimension", arXiv:2501.14938,
   https://arxiv.org/abs/2501.14938. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2501_14938.ChannelRank
public import Papers.arxiv_2501_14938.DenseSidon
public import Papers.arxiv_2501_14938.KnownConstructions

import PaperLib.NumberTheory.Sieve.ShortIntervalPrimes

/-!
# Main Asymptotic Bound and Known-Construction Synthesis (`arXiv:2501.14938`)

Entanglement breaking rank formulations of the SIC-POVM lower bound, Singer and Bose weighted
`2`-design bounds, unified known-construction summaries, Sidon subset monotonicity, parameter-tie
bounds, and the asymptotic upper bound `n(d) ≤ d ^ 2 + O(d ^ 1.525)` via Erdős--Turán parabolic
Sidon sets and Baker--Harman--Pintz short-interval primes.

## Main declarations

* `sq_le_entanglementBreakingRank_pandeyChannel`,
  `entanglementBreakingRank_pandeyChannel_eq_sq_iff_zaunerConjectureFor`
* `minWeightedTwoDesignSize_le_sq_add_one_of_isPrimePow_sub_one`,
  `minWeightedTwoDesignSize_le_sq_add_sub_one_of_isPrimePow`,
  `prop_knownConstructions`, `prop_knownConstructions_ebr`
* `minSidonGroupSize_mono`, `minSidonGroupSize_le_hughes_of_le`,
  `minWeightedTwoDesignSize_le_hughes_of_le`,
  `minWeightedTwoDesignSize_le_singer_tie`, `minWeightedTwoDesignSize_le_bose_tie`,
  `minWeightedTwoDesignSize_le_spence_tie`
* `exists_minSidonGroupSize_le_sq_add_const_mul_rpow_atTop`, `minSidonGroupSize_sub_sq_isBigO`,
  `exists_minWeightedTwoDesignSize_le_sq_add_const_mul_rpow_atTop`,
  `minWeightedTwoDesignSize_sub_sq_isBigO`, `entanglementBreakingRank_pandeyChannel_sub_sq_isBigO`,
  `exists_minWeightedTwoDesignSize_le_sq_add_rpow`

## Source correspondence

* `main.tex` (`arXiv:2501.14938`):
  * `\label{prop.bound of zauner}` (`main.tex:54-59, 64`):
    `sq_le_entanglementBreakingRank_pandeyChannel`,
    `entanglementBreakingRank_pandeyChannel_eq_sq_iff_zaunerConjectureFor`.
  * `\label{prop.known constructions}` (`main.tex:76-97`):
    `minWeightedTwoDesignSize_le_sq_add_one_of_isPrimePow_sub_one`,
    `minWeightedTwoDesignSize_le_sq_add_sub_one_of_isPrimePow`, `prop_knownConstructions`,
    `prop_knownConstructions_ebr`.
  * Subset monotonicity & parameter ties (`main.tex:290, 308, 314-315`):
    `minSidonGroupSize_mono`, `minSidonGroupSize_le_hughes_of_le`,
    `minWeightedTwoDesignSize_le_hughes_of_le`, `minWeightedTwoDesignSize_le_singer_tie`,
    `minWeightedTwoDesignSize_le_bose_tie`, `minWeightedTwoDesignSize_le_spence_tie`.
  * `\label{thm.main}` (`main.tex:102-105, 293-297`):
    `exists_minSidonGroupSize_le_sq_add_const_mul_rpow_atTop`, `minSidonGroupSize_sub_sq_isBigO`,
    `exists_minWeightedTwoDesignSize_le_sq_add_const_mul_rpow_atTop`,
    `minWeightedTwoDesignSize_sub_sq_isBigO`,
    `entanglementBreakingRank_pandeyChannel_sub_sq_isBigO`,
    `exists_minWeightedTwoDesignSize_le_sq_add_rpow` (via Baker--Harman--Pintz
    `PaperLib.Nat.baker_harman_pintz_short_interval_primes` in
    `PaperLib.NumberTheory.Sieve.ShortIntervalPrimes`).

## Formalization Notes

None directly; uses `minSidonGroupSize_le_bose` from the sharp trace-`1` Bose repair in
`DenseSidon.lean`.
-/

public section

namespace Papers.arxiv_2501_14938

/-! ### 1. Entanglement Breaking Rank Formulations of the SIC-POVM Bound -/

section ZaunerEBR

/-- For every `1 ≤ d`, the entanglement breaking rank of `pandeyChannel d` satisfies
`d ^ 2 ≤ ebr(Φ_d)`. -/
theorem sq_le_entanglementBreakingRank_pandeyChannel {d : ℕ} (hd : 1 ≤ d) :
    d ^ 2 ≤ entanglementBreakingRank (pandeyChannel d) := by
  rw [entanglementBreakingRank_pandeyChannel_eq_minWeightedTwoDesignSize hd]
  exact sq_le_minWeightedTwoDesignSize hd

/-- For every `1 ≤ d`, `ebr(Φ_d) = d ^ 2` iff a SIC-POVM (`Projectivization.ZaunerConjectureFor d`)
exists in `ℂℙ^{d-1}`. -/
theorem entanglementBreakingRank_pandeyChannel_eq_sq_iff_zaunerConjectureFor {d : ℕ}
    (hd : 1 ≤ d) :
    entanglementBreakingRank (pandeyChannel d) = d ^ 2 ↔
      Projectivization.ZaunerConjectureFor d := by
  rw [entanglementBreakingRank_pandeyChannel_eq_minWeightedTwoDesignSize hd]
  exact minWeightedTwoDesignSize_eq_sq_iff_zaunerConjectureFor hd

end ZaunerEBR

/-! ### 2. Singer/Bose Weighted `2`-Design Bounds and Unified Construction Summary -/

section KnownConstructionsSynthesis

/-- Whenever `d - 1` is a prime power, `n(d) ≤ d ^ 2 + 1`, proved by applying the Bodmann--Haas
construction to the Singer Sidon set of size `(d - 1) + 1 = d`. -/
theorem minWeightedTwoDesignSize_le_sq_add_one_of_isPrimePow_sub_one {d : ℕ}
    (hq : IsPrimePow (d - 1)) :
    minWeightedTwoDesignSize d ≤ d ^ 2 + 1 := by
  have hq2 : 2 ≤ d - 1 := hq.two_le
  have hsub_add : (d - 1) + 1 = d := by omega
  have hle_bh := minWeightedTwoDesignSize_le_minSidonGroupSize_add (by omega : 1 ≤ d)
  have hle_s := minSidonGroupSize_le_singer hq
  rw [hsub_add] at hle_s
  have hle1 : minWeightedTwoDesignSize d ≤ ((d - 1) ^ 2 + (d - 1) + 1) + d :=
    hle_bh.trans (Nat.add_le_add_right hle_s d)
  have hsq : (d - 1) ^ 2 + (d - 1) + 1 + d = d ^ 2 + 1 := by
    zify [show 1 ≤ d by omega]
    ring
  exact hle1.trans_eq hsq

/-- Whenever `d` is a prime power, `n(d) ≤ d ^ 2 + d - 1`, proved by applying the Bodmann--Haas
construction to the trace-`1` Bose Sidon set of size `d`. -/
theorem minWeightedTwoDesignSize_le_sq_add_sub_one_of_isPrimePow {d : ℕ} (hd : IsPrimePow d) :
    minWeightedTwoDesignSize d ≤ d ^ 2 + d - 1 := by
  have hd2 : 2 ≤ d := hd.two_le
  have hle_bh := minWeightedTwoDesignSize_le_minSidonGroupSize_add (by omega : 1 ≤ d)
  have hle_b := minSidonGroupSize_le_bose hd
  have hle1 : minWeightedTwoDesignSize d ≤ (d ^ 2 - 1) + d :=
    hle_bh.trans (Nat.add_le_add_right hle_b d)
  have h1 : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d (by omega)
  omega

/-- Unified known-construction upper bounds for `minWeightedTwoDesignSize d` (`1 ≤ d`). -/
theorem prop_knownConstructions {d : ℕ} (hd : 1 ≤ d) :
    (Projectivization.ZaunerConjectureFor d → minWeightedTwoDesignSize d = d ^ 2) ∧
    (∀ {k : ℕ}, 1 ≤ k → IsPrimePow (k * d + 1) →
      minWeightedTwoDesignSize d ≤ k * d ^ 2 + 2 * d) ∧
    (IsPrimePow (d - 1) → minWeightedTwoDesignSize d ≤ d ^ 2 + 1) ∧
    (IsPrimePow d → minWeightedTwoDesignSize d ≤ d ^ 2 + d - 1) ∧
    minWeightedTwoDesignSize d ≤ ((d + 1).choose 2) ^ 2 :=
  ⟨minWeightedTwoDesignSize_eq_sq_of_zaunerConjectureFor hd,
    fun hk hq ↦ minWeightedTwoDesignSize_le_of_isPrimePow_mul_add_one hk hd hq,
    minWeightedTwoDesignSize_le_sq_add_one_of_isPrimePow_sub_one,
    minWeightedTwoDesignSize_le_sq_add_sub_one_of_isPrimePow,
    minWeightedTwoDesignSize_le_choose_sq hd⟩

/-- Unified known-construction upper bounds stated directly in terms of the entanglement breaking
rank `ebr(Φ_d)` of `pandeyChannel d` (`1 ≤ d`). -/
theorem prop_knownConstructions_ebr {d : ℕ} (hd : 1 ≤ d) :
    (Projectivization.ZaunerConjectureFor d →
      entanglementBreakingRank (pandeyChannel d) = d ^ 2) ∧
    (∀ {k : ℕ}, 1 ≤ k → IsPrimePow (k * d + 1) →
      entanglementBreakingRank (pandeyChannel d) ≤ k * d ^ 2 + 2 * d) ∧
    (IsPrimePow (d - 1) → entanglementBreakingRank (pandeyChannel d) ≤ d ^ 2 + 1) ∧
    (IsPrimePow d → entanglementBreakingRank (pandeyChannel d) ≤ d ^ 2 + d - 1) ∧
    entanglementBreakingRank (pandeyChannel d) ≤ ((d + 1).choose 2) ^ 2 := by
  rw [entanglementBreakingRank_pandeyChannel_eq_minWeightedTwoDesignSize hd]
  exact prop_knownConstructions hd

end KnownConstructionsSynthesis

/-! ### 3. Sidon Subset Monotonicity and Parameter Ties -/

section SubsetsAndTies

/-- Subset monotonicity: since every subset of a Sidon set is again a Sidon set, `m(d₁) ≤ m(d₂)`
whenever `1 ≤ d₁ ≤ d₂`. -/
theorem minSidonGroupSize_mono {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hle : d₁ ≤ d₂) :
    minSidonGroupSize d₁ ≤ minSidonGroupSize d₂ := by
  obtain ⟨G, _, _, S, hSne, hScard, hS⟩ := exists_isAddSidon_of_pos (hd₁.trans hle)
  have hne : {N : ℕ | ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (S : Finset G),
      Fintype.card G = N ∧ S.Nonempty ∧ S.card = d₂ ∧ Set.IsAddSidon (S : Set G)}.Nonempty :=
    ⟨Fintype.card G, G, inferInstance, inferInstance, S, rfl, hSne, hScard, hS⟩
  obtain ⟨G₀, _, _, S₀, hG₀, _, hS₀card, hS₀⟩ := Nat.sInf_mem hne
  have hm := minSidonGroupSize_le_card_of_isAddSidon hd₁ (hS₀card.symm ▸ hle) hS₀
  rwa [hG₀, ← minSidonGroupSize_def] at hm

/-- Hughes subset bound: for any prime power `q` and any `1 ≤ d ≤ q - 2`, removing points from
the Hughes Sidon set yields `m(d) ≤ (q - 1) ^ 2`. -/
theorem minSidonGroupSize_le_hughes_of_le {q d : ℕ} (hq : IsPrimePow q) (hd : 1 ≤ d)
    (hdq : d ≤ q - 2) :
    minSidonGroupSize d ≤ (q - 1) ^ 2 :=
  (minSidonGroupSize_mono hd hdq).trans (minSidonGroupSize_le_hughes hq (by omega))

/-- Weighted `2`-design bound from subsets of the Hughes Sidon set: for any prime power `q` and
`1 ≤ d ≤ q - 2`, `n(d) ≤ (q - 1) ^ 2 + d`. -/
theorem minWeightedTwoDesignSize_le_hughes_of_le {q d : ℕ} (hq : IsPrimePow q) (hd : 1 ≤ d)
    (hdq : d ≤ q - 2) :
    minWeightedTwoDesignSize d ≤ (q - 1) ^ 2 + d :=
  (minWeightedTwoDesignSize_le_minSidonGroupSize_add hd).trans
    (Nat.add_le_add_right (minSidonGroupSize_le_hughes_of_le hq hd hdq) d)

/-- Whenever `d - 1` is a prime power, the Singer Sidon construction bound ties the Bodmann--Haas
bound `d ^ 2 + 1`. -/
theorem minWeightedTwoDesignSize_le_singer_tie {d : ℕ} (hq : IsPrimePow (d - 1)) :
    minWeightedTwoDesignSize d ≤ ((d - 1) ^ 2 + (d - 1) + 1) + d ∧
      ((d - 1) ^ 2 + (d - 1) + 1) + d = d ^ 2 + 1 := by
  have hq2 : 2 ≤ d - 1 := hq.two_le
  have hsub_add : (d - 1) + 1 = d := by omega
  have hle_bh := minWeightedTwoDesignSize_le_minSidonGroupSize_add (by omega : 1 ≤ d)
  have hle_s := minSidonGroupSize_le_singer hq
  rw [hsub_add] at hle_s
  refine ⟨hle_bh.trans (Nat.add_le_add_right hle_s d), ?_⟩
  zify [show 1 ≤ d by omega]
  ring

/-- Whenever `d` is a prime power, the trace-`1` Bose Sidon construction bound ties the
Bodmann--Haas bound `d ^ 2 + d - 1`. -/
theorem minWeightedTwoDesignSize_le_bose_tie {d : ℕ} (hd : IsPrimePow d) :
    minWeightedTwoDesignSize d ≤ (d ^ 2 - 1) + d ∧
      (d ^ 2 - 1) + d = d ^ 2 + d - 1 := by
  have hd2 : 2 ≤ d := hd.two_le
  have hle_bh := minWeightedTwoDesignSize_le_minSidonGroupSize_add (by omega : 1 ≤ d)
  have hle_b := minSidonGroupSize_le_bose hd
  have h1 : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d (by omega)
  exact ⟨hle_bh.trans (Nat.add_le_add_right hle_b d), by omega⟩

/-- Whenever `d + 1` is a prime power (`1 ≤ d`), both the Roy--Scott bound with parameter `1`
and the Spence Sidon construction yield the same upper bound `n(d) ≤ d ^ 2 + 2 * d`. -/
theorem minWeightedTwoDesignSize_le_spence_tie {d : ℕ} (hd : 1 ≤ d) (hq : IsPrimePow (d + 1)) :
    minWeightedTwoDesignSize d ≤ (d + 1) * ((d + 1) - 1) + d ∧
      (d + 1) * ((d + 1) - 1) + d = 1 * d ^ 2 + 2 * d := by
  have hbh := minWeightedTwoDesignSize_le_minSidonGroupSize_add hd
  have hsp := minSidonGroupSize_le_spence hq
  rw [Nat.add_sub_cancel] at hsp ⊢
  exact ⟨hbh.trans (Nat.add_le_add_right hsp d), by ring⟩

end SubsetsAndTies

/-! ### 4. Main Asymptotic Bound `n(d) ≤ d ^ 2 + O(d ^ 1.525)` -/

section MainTheorem

/-- Eventual upper bound on `m(d)`: for sufficiently large `d`,
`m(d) ≤ d ^ 2 + 8 * d ^ 1.525`. -/
theorem exists_minSidonGroupSize_le_sq_add_const_mul_rpow_atTop :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ d : ℕ, D₀ ≤ d →
      (minSidonGroupSize d : ℝ) ≤ (d : ℝ) ^ 2 + 8 * (d : ℝ) ^ (1.525 : ℝ) := by
  obtain ⟨X₁, hX₁, hprime⟩ := PaperLib.Nat.exists_prime_Ioc_add_two_mul_rpow
  refine ⟨Nat.ceil X₁ + 1, by omega, fun d hd ↦ ?_⟩
  have hd1_ge : X₁ ≤ (d : ℝ) - 1 := by
    have hceil : X₁ ≤ (Nat.ceil X₁ : ℝ) := Nat.le_ceil X₁
    have hd_cast : (Nat.ceil X₁ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨p, hp, hgt, hle⟩ := hprime ((d : ℝ) - 1) hd1_ge
  have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by linarith
  have hd_nat_ge3 : 3 ≤ d := by exact_mod_cast hd_ge3
  have hd_pos_real : (0 : ℝ) < d := by linarith
  have hdp : d ≤ p := by
    have hlt : d - 1 < p := by
      have : ((d - 1 : ℕ) : ℝ) < (p : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        exact hgt
      exact_mod_cast this
    omega
  have hm : minSidonGroupSize d ≤ p ^ 2 :=
    minSidonGroupSize_le_sq_of_prime hp (by omega) hdp (by omega)
  have hm_real : (minSidonGroupSize d : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hm
  have hexp : ((21 : ℝ) / 40) = (0.525 : ℝ) := by norm_num
  have hrpow_mono : ((d : ℝ) - 1) ^ ((21 : ℝ) / 40) ≤ (d : ℝ) ^ (0.525 : ℝ) := by
    rw [hexp]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have hp_bound : (p : ℝ) ≤ (d : ℝ) + 2 * (d : ℝ) ^ (0.525 : ℝ) := by
    linarith
  have hsq_le : (p : ℝ) ^ 2 ≤ ((d : ℝ) + 2 * (d : ℝ) ^ (0.525 : ℝ)) ^ 2 := by
    have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    nlinarith [hp_nn]
  have hterm1 : (d : ℝ) * (d : ℝ) ^ (0.525 : ℝ) = (d : ℝ) ^ (1.525 : ℝ) := by
    calc (d : ℝ) * (d : ℝ) ^ (0.525 : ℝ)
        = (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (0.525 : ℝ) := by rw [Real.rpow_one]
      _ = (d : ℝ) ^ ((1 : ℝ) + 0.525) := (Real.rpow_add hd_pos_real 1 0.525).symm
      _ = (d : ℝ) ^ (1.525 : ℝ) := by norm_num
  have hterm2 : ((d : ℝ) ^ (0.525 : ℝ)) ^ 2 ≤ (d : ℝ) ^ (1.525 : ℝ) := by
    calc ((d : ℝ) ^ (0.525 : ℝ)) ^ 2
        = ((d : ℝ) ^ (0.525 : ℝ)) ^ (2 : ℝ) := (Real.rpow_two _).symm
      _ = (d : ℝ) ^ ((0.525 : ℝ) * 2) := (Real.rpow_mul hd_pos_real.le 0.525 2).symm
      _ = (d : ℝ) ^ (1.05 : ℝ) := by norm_num
      _ ≤ (d : ℝ) ^ (1.525 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  calc (minSidonGroupSize d : ℝ)
      ≤ (p : ℝ) ^ 2 := hm_real
    _ ≤ ((d : ℝ) + 2 * (d : ℝ) ^ (0.525 : ℝ)) ^ 2 := hsq_le
    _ = (d : ℝ) ^ 2 + 4 * ((d : ℝ) * (d : ℝ) ^ (0.525 : ℝ)) +
          4 * ((d : ℝ) ^ (0.525 : ℝ)) ^ 2 := by ring
    _ ≤ (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ (1.525 : ℝ) + 4 * (d : ℝ) ^ (1.525 : ℝ) := by
          rw [hterm1]
          linarith [hterm2]
    _ = (d : ℝ) ^ 2 + 8 * (d : ℝ) ^ (1.525 : ℝ) := by ring

/-- Asymptotic upper bound `m(d) - d ^ 2 = O(d ^ 1.525)` as `d → ∞`. -/
theorem minSidonGroupSize_sub_sq_isBigO :
    (fun d : ℕ ↦ (minSidonGroupSize d : ℝ) - (d : ℝ) ^ 2) =O[Filter.atTop]
      (fun d : ℕ ↦ (d : ℝ) ^ (1.525 : ℝ)) := by
  obtain ⟨D₀, hD₀, hbound⟩ := exists_minSidonGroupSize_le_sq_add_const_mul_rpow_atTop
  refine Asymptotics.IsBigO.of_bound 8 (Filter.eventually_atTop.mpr ⟨D₀, fun d hd ↦ ?_⟩)
  have hd1 : 1 ≤ d := hD₀.trans hd
  have hupper : (minSidonGroupSize d : ℝ) - (d : ℝ) ^ 2 ≤ 8 * (d : ℝ) ^ (1.525 : ℝ) := by
    linarith [hbound d hd]
  have hlower_nat : d ^ 2 ≤ minSidonGroupSize d + d := by
    have hl := sq_sub_add_one_le_minSidonGroupSize hd1
    have hdd : d ≤ d ^ 2 := by nlinarith
    omega
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hdrpow : (d : ℝ) ≤ (d : ℝ) ^ (1.525 : ℝ) := by
    calc (d : ℝ) = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (d : ℝ) ^ (1.525 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd_ge1 (by norm_num)
  have hlower : -(8 * (d : ℝ) ^ (1.525 : ℝ)) ≤ (minSidonGroupSize d : ℝ) - (d : ℝ) ^ 2 := by
    have hcast : (d : ℝ) ^ 2 ≤ (minSidonGroupSize d : ℝ) + (d : ℝ) := by exact_mod_cast hlower_nat
    linarith
  have hrpow_nn : 0 ≤ (d : ℝ) ^ (1.525 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrpow_nn, abs_le]
  exact ⟨hlower, hupper⟩

/-- Eventual upper bound on `n(d)`: for sufficiently large `d`,
`n(d) ≤ d ^ 2 + 9 * d ^ 1.525`. -/
theorem exists_minWeightedTwoDesignSize_le_sq_add_const_mul_rpow_atTop :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ d : ℕ, D₀ ≤ d →
      (minWeightedTwoDesignSize d : ℝ) ≤ (d : ℝ) ^ 2 + 9 * (d : ℝ) ^ (1.525 : ℝ) := by
  obtain ⟨D₀, hD₀, hbound⟩ := exists_minSidonGroupSize_le_sq_add_const_mul_rpow_atTop
  refine ⟨D₀, hD₀, fun d hd ↦ ?_⟩
  have hd1 : 1 ≤ d := hD₀.trans hd
  have hcor : (minWeightedTwoDesignSize d : ℝ) ≤ (minSidonGroupSize d : ℝ) + (d : ℝ) := by
    exact_mod_cast minWeightedTwoDesignSize_le_minSidonGroupSize_add hd1
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hdrpow : (d : ℝ) ≤ (d : ℝ) ^ (1.525 : ℝ) := by
    calc (d : ℝ) = (d : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (d : ℝ) ^ (1.525 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd_ge1 (by norm_num)
  linarith [hbound d hd]

/-- Asymptotic upper bound `n(d) - d ^ 2 = O(d ^ 1.525)` as `d → ∞`. -/
theorem minWeightedTwoDesignSize_sub_sq_isBigO :
    (fun d : ℕ ↦ (minWeightedTwoDesignSize d : ℝ) - (d : ℝ) ^ 2) =O[Filter.atTop]
      (fun d : ℕ ↦ (d : ℝ) ^ (1.525 : ℝ)) := by
  obtain ⟨D₀, hD₀, hbound⟩ := exists_minWeightedTwoDesignSize_le_sq_add_const_mul_rpow_atTop
  refine Asymptotics.IsBigO.of_bound 9 (Filter.eventually_atTop.mpr ⟨D₀, fun d hd ↦ ?_⟩)
  have hd1 : 1 ≤ d := hD₀.trans hd
  have hsq : (d : ℝ) ^ 2 ≤ (minWeightedTwoDesignSize d : ℝ) := by
    exact_mod_cast sq_le_minWeightedTwoDesignSize hd1
  have hrpow_nn : 0 ≤ (d : ℝ) ^ (1.525 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hsq), Real.norm_of_nonneg hrpow_nn]
  linarith [hbound d hd]

/-- Asymptotic upper bound on the entanglement breaking rank of `pandeyChannel d`:
`ebr(Φ_d) - d ^ 2 = O(d ^ 1.525)` as `d → ∞`. -/
theorem entanglementBreakingRank_pandeyChannel_sub_sq_isBigO :
    (fun d : ℕ ↦ (entanglementBreakingRank (pandeyChannel d) : ℝ) - (d : ℝ) ^ 2) =O[Filter.atTop]
      (fun d : ℕ ↦ (d : ℝ) ^ (1.525 : ℝ)) := by
  obtain ⟨D₀, hD₀, hbound⟩ := exists_minWeightedTwoDesignSize_le_sq_add_const_mul_rpow_atTop
  refine Asymptotics.IsBigO.of_bound 9 (Filter.eventually_atTop.mpr ⟨D₀, fun d hd ↦ ?_⟩)
  have hd1 : 1 ≤ d := hD₀.trans hd
  have heq : entanglementBreakingRank (pandeyChannel d) = minWeightedTwoDesignSize d :=
    entanglementBreakingRank_pandeyChannel_eq_minWeightedTwoDesignSize hd1
  have hsq : (d : ℝ) ^ 2 ≤ (minWeightedTwoDesignSize d : ℝ) := by
    exact_mod_cast sq_le_minWeightedTwoDesignSize hd1
  have hrpow_nn : 0 ≤ (d : ℝ) ^ (1.525 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  rw [heq, Real.norm_of_nonneg (sub_nonneg.mpr hsq), Real.norm_of_nonneg hrpow_nn]
  linarith [hbound d hd]

/-- Uniform global bound: there exists `C > 0` such that `n(d) ≤ d ^ 2 + C * d ^ 1.525` for
every `1 ≤ d`. -/
theorem exists_minWeightedTwoDesignSize_le_sq_add_rpow :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      (minWeightedTwoDesignSize d : ℝ) ≤ (d : ℝ) ^ 2 + C * (d : ℝ) ^ (1.525 : ℝ) := by
  obtain ⟨D₀, hD₀, hbound⟩ := exists_minWeightedTwoDesignSize_le_sq_add_const_mul_rpow_atTop
  let B : ℝ := ∑ k ∈ Finset.range D₀, (minWeightedTwoDesignSize k : ℝ)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg _
  refine ⟨max 9 B, by positivity, fun d hd1 ↦ ?_⟩
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hrpow_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ (1.525 : ℝ) := by
    calc (1 : ℝ) = (d : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (d : ℝ) ^ (1.525 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd_ge1 (by norm_num)
  have hrpow_nn : 0 ≤ (d : ℝ) ^ (1.525 : ℝ) := by linarith
  by_cases hd : D₀ ≤ d
  · have h9 : (9 : ℝ) ≤ max 9 B := le_max_left 9 B
    exact (hbound d hd).trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right h9 hrpow_nn))
  · have hmem : d ∈ Finset.range D₀ := Finset.mem_range.mpr (lt_of_not_ge hd)
    have hle_B : (minWeightedTwoDesignSize d : ℝ) ≤ B :=
      Finset.single_le_sum (f := fun k ↦ (minWeightedTwoDesignSize k : ℝ))
        (fun k _ ↦ Nat.cast_nonneg _) hmem
    have hB_le : B ≤ max 9 B := le_max_right 9 B
    calc (minWeightedTwoDesignSize d : ℝ)
        ≤ B := hle_B
      _ ≤ B * (d : ℝ) ^ (1.525 : ℝ) := le_mul_of_one_le_right hB_nn hrpow_ge1
      _ ≤ max 9 B * (d : ℝ) ^ (1.525 : ℝ) := mul_le_mul_of_nonneg_right hB_le hrpow_nn
      _ ≤ (d : ℝ) ^ 2 + max 9 B * (d : ℝ) ^ (1.525 : ℝ) :=
          le_add_of_nonneg_left (sq_nonneg _)

end MainTheorem

end Papers.arxiv_2501_14938

module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mircea Merca, Ken Ono, and Wei-Lun Tsai,
"Do perfect powers repel partition numbers?", arXiv:2501.03754v2,
https://arxiv.org/abs/2501.03754v2. Original paper copyright (c) 2025 Mircea Merca, Ken Ono,
and Wei-Lun Tsai, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.Partition.SunConjecture
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Asymptotics.Lemmas
import Papers.arxiv_2501_03754.PartitionValues

/-!
# Nearest-Power Distance, Extremal Thresholds, and Power-Repulsion Conjectures for Partitions

This module formalizes the second half of Mircea Merca, Ken Ono, and Wei-Lun Tsai, *Do perfect
powers repel partition numbers?* (`arXiv:2501.03754v2`), establishing unconditional identities,
bounds, multiplicity laws, and sample evaluations under standard Lean axioms alongside canonical
`Prop` formulations of the authors' four open power-repulsion and large-exponent stabilization
conjectures and proved logical implications among them:

1. **Nearest $k$-th power distance $\Delta_k(n)$ (`nearestPowerDist`)**:
   Defined as $\Delta_k(n) = \min_{m \in \mathbb{Z}} |p(n) - m^k|$, equipped with attainment and
   order characterizations, boundary evaluations $\Delta_k(0) = \Delta_k(1) = \Delta_1(n) = 0$,
   the unconditional upper bound $\Delta_k(n) \le p(n) - 1$
   (`nearestPowerDist_le_card_partition_sub_one`), pointwise large-$k$ stabilization
   $\Delta_k(n) = p(n) - 1$ whenever $2 p(n) \le 2^k$
   (`nearestPowerDist_eq_card_partition_sub_one_of_two_mul_le_two_pow`), a two-sided bracketing
   formula (`nearestPowerDist_eq_min_of_pow_le_of_le_pow`), the square near-misses
   $\Delta_2(13) = \Delta_2(35) = 1$, and all $15$ sample entries for $n \in \{10, 20, 30, 40, 50\}$
   and $k \in \{2, 3, 4\}$ (`nearestPowerDist_table_one`).
2. **Finiteness and sub-polynomial growth conjectures for $M_k(d)$ (`lastNearPowerIndex`)**:
   Formulates the finiteness conjecture (`PowerRepulsionFiniteAt`,
   `PowerRepulsionFinitenessConjecture`) with real-threshold equivalence and sharpness at $k = 1$
   (`not_powerRepulsionFiniteAt_one`), defines $M_k(d) = \sup \{n : \Delta_k(n) \le d\}$ with
   guarded `IsGreatest` and monotonicity properties under finiteness, proves the unconditional
   equivalence $M_k(0) = 1 \iff$ `SunPowerConjectureAt k` (`lastNearPowerIndex_zero_eq_one_iff`),
   and formulates the sub-polynomial growth refinement (`PowerRepulsionGrowthConjecture`) together
   with its limit characterization and implications to `PowerRepulsionFinitenessConjecture` and
   `SunPowerConjecture`.
3. **Cumulative unitless partition counts $\psi(n)$, threshold $L(d)$, multiplicity law, and
   large-$k$ stabilization**:
   Formulates eventual $k$-aspect stabilization (`PowerRepulsionStabilizationConjecture`), defines
   $\psi(n) = \sum_{j=1}^n p_1(j)$ (`cumulativeUnitlessCount`) and its formal generating series
   $\Psi(X)$ (`cumulativeUnitlessSeries`), proves the combinatorial sigma-set formula, the identity
   $\psi(n) = p(n) - 1$, and the infinite series expansion
   $\Psi(X) = \sum_{n \ge 2} X^n / \prod_{j=1}^n (1 - X^j)$ (`hasSum_cumulativeUnitlessSeries`),
   defines $L(d) = \max \{n : \psi(n) \le d\} = \max \{n : p(n) - 1 \le d\}$
   (`unitlessThresholdIndex`), proves the exact interval and multiplicity law
   $|\{d : L(d) = n\}| = p_1(n + 1)$ (`setOf_unitlessThresholdIndex_eq`,
   `ncard_setOf_unitlessThresholdIndex_eq`) and the unconditional lower bound $L(d) \le M_k(d)$
   (`unitlessThresholdIndex_le_lastNearPowerIndex`), and formulates stabilization to $L(d)$
   (`PowerRepulsionStabilizationToLConjecture`) with proved implications to
   `PowerRepulsionStabilizationConjecture` and eventual `SunPowerConjectureAt k`.

## Main declarations

- `Papers.arxiv_2501_03754.nearestPowerDist`, `Papers.arxiv_2501_03754.nearestPowerDist_def`,
  `Papers.arxiv_2501_03754.exists_natAbs_sub_pow_eq_nearestPowerDist`,
  `Papers.arxiv_2501_03754.exists_abs_sub_pow_eq_nearestPowerDist`,
  `Papers.arxiv_2501_03754.nearestPowerDist_le_natAbs`,
  `Papers.arxiv_2501_03754.le_nearestPowerDist_iff`,
  `Papers.arxiv_2501_03754.nearestPowerDist_le_iff`,
  `Papers.arxiv_2501_03754.nearestPowerDist_eq_zero_iff`,
  `Papers.arxiv_2501_03754.nearestPowerDist_zero_right`,
  `Papers.arxiv_2501_03754.nearestPowerDist_one_right`,
  `Papers.arxiv_2501_03754.nearestPowerDist_one_left`
- `Papers.arxiv_2501_03754.nearestPowerDist_le_card_partition_sub_one`,
  `Papers.arxiv_2501_03754.nearestPowerDist_eq_card_partition_sub_one_of_two_mul_le_two_pow`,
  `Papers.arxiv_2501_03754.nearestPowerDist_eq_min_of_pow_le_of_le_pow`,
  `Papers.arxiv_2501_03754.nearestPowerDist_two_thirteen`,
  `Papers.arxiv_2501_03754.nearestPowerDist_two_thirty_five`,
  `Papers.arxiv_2501_03754.nearestPowerDist_table_one`
- `Papers.arxiv_2501_03754.PowerRepulsionFiniteAt`,
  `Papers.arxiv_2501_03754.powerRepulsionFiniteAt_def`,
  `Papers.arxiv_2501_03754.PowerRepulsionFinitenessConjecture`,
  `Papers.arxiv_2501_03754.powerRepulsionFinitenessConjecture_def`,
  `Papers.arxiv_2501_03754.powerRepulsionFinitenessConjecture_iff_real`,
  `Papers.arxiv_2501_03754.not_powerRepulsionFiniteAt_one`
- `Papers.arxiv_2501_03754.lastNearPowerIndex`, `Papers.arxiv_2501_03754.lastNearPowerIndex_def`,
  `Papers.arxiv_2501_03754.isGreatest_lastNearPowerIndex`,
  `Papers.arxiv_2501_03754.one_le_lastNearPowerIndex`,
  `Papers.arxiv_2501_03754.nearestPowerDist_lastNearPowerIndex_le`,
  `Papers.arxiv_2501_03754.le_lastNearPowerIndex_of_nearestPowerDist_le`,
  `Papers.arxiv_2501_03754.lastNearPowerIndex_mono_right`,
  `Papers.arxiv_2501_03754.lastNearPowerIndex_zero_eq_one_iff`
- `Papers.arxiv_2501_03754.PowerRepulsionGrowthConjecture`,
  `Papers.arxiv_2501_03754.powerRepulsionGrowthConjecture_def`,
  `Papers.arxiv_2501_03754.forall_lastNearPowerIndex_zero_eq_one_iff_sunPowerConjecture`,
  `Papers.arxiv_2501_03754.isLittleO_lastNearPowerIndex_iff_tendsto`,
  `Papers.arxiv_2501_03754.PowerRepulsionGrowthConjecture.powerRepulsionFinitenessConjecture`,
  `Papers.arxiv_2501_03754.PowerRepulsionGrowthConjecture.sunPowerConjecture`
- `Papers.arxiv_2501_03754.PowerRepulsionStabilizationConjecture`,
  `Papers.arxiv_2501_03754.powerRepulsionStabilizationConjecture_def`,
  `Papers.arxiv_2501_03754.powerRepulsionStabilizationConjecture_iff_int`
- `Papers.arxiv_2501_03754.cumulativeUnitlessCount`,
  `Papers.arxiv_2501_03754.cumulativeUnitlessCount_def`,
  `Papers.arxiv_2501_03754.cumulativeUnitlessCount_zero`,
  `Papers.arxiv_2501_03754.cumulativeUnitlessCount_one`,
  `Papers.arxiv_2501_03754.cumulativeUnitlessCount_succ`,
  `Papers.arxiv_2501_03754.cumulativeUnitlessCount_mono`,
  `Papers.arxiv_2501_03754.cumulativeUnitlessCount_eq_card_sigma`,
  `Papers.arxiv_2501_03754.cumulativeUnitlessCount_eq_card_partition_sub_one`,
  `Papers.arxiv_2501_03754.cumulativeUnitlessCount_add_one`,
  `Papers.arxiv_2501_03754.cumulativeUnitlessSeries`,
  `Papers.arxiv_2501_03754.cumulativeUnitlessSeries_def`,
  `Papers.arxiv_2501_03754.coeff_cumulativeUnitlessSeries`,
  `Papers.arxiv_2501_03754.constantCoeff_cumulativeUnitlessSeries`,
  `Papers.arxiv_2501_03754.map_cumulativeUnitlessSeries`,
  `Papers.arxiv_2501_03754.hasSum_cumulativeUnitlessSeries`,
  `Papers.arxiv_2501_03754.cumulativeUnitlessCount_small_table`
- `Papers.arxiv_2501_03754.unitlessThresholdIndex`,
  `Papers.arxiv_2501_03754.unitlessThresholdIndex_def`,
  `Papers.arxiv_2501_03754.nonempty_setOf_cumulativeUnitlessCount_le`,
  `Papers.arxiv_2501_03754.finite_setOf_cumulativeUnitlessCount_le`,
  `Papers.arxiv_2501_03754.unitlessThresholdIndex_eq_sSup_card_partition_sub_one`,
  `Papers.arxiv_2501_03754.isGreatest_unitlessThresholdIndex`,
  `Papers.arxiv_2501_03754.cumulativeUnitlessCount_unitlessThresholdIndex_le`,
  `Papers.arxiv_2501_03754.le_unitlessThresholdIndex_iff`,
  `Papers.arxiv_2501_03754.one_le_unitlessThresholdIndex`,
  `Papers.arxiv_2501_03754.unitlessThresholdIndex_mono`,
  `Papers.arxiv_2501_03754.unitlessThresholdIndex_eq_iff`,
  `Papers.arxiv_2501_03754.setOf_unitlessThresholdIndex_eq`,
  `Papers.arxiv_2501_03754.ncard_setOf_unitlessThresholdIndex_eq`,
  `Papers.arxiv_2501_03754.unitlessThresholdIndex_small_table`
- `Papers.arxiv_2501_03754.unitlessThresholdIndex_le_lastNearPowerIndex`,
  `Papers.arxiv_2501_03754.PowerRepulsionStabilizationToLConjecture`,
  `Papers.arxiv_2501_03754.powerRepulsionStabilizationToLConjecture_def`,
  `Papers.arxiv_2501_03754.finite_of_lastNearPowerIndex_eq_unitlessThresholdIndex`,
  `Papers.arxiv_2501_03754.powerRepulsionStabilizationToLConjecture_iff_finite_and_eq`, and
  projections `PowerRepulsionStabilizationToLConjecture.powerRepulsionStabilizationConjecture` and
  `PowerRepulsionStabilizationToLConjecture.exists_forall_ge_sunPowerConjectureAt`

## Source correspondence

Source file: `main.tex` (`arXiv:2501.03754v2`, declarations in `namespace Papers.arxiv_2501_03754`):
- Section "Further Conjectures", near-miss scan, eq. (1) defining $\Delta_k(n)$, and Table 1
  (lines 262, 370, 373–395):
  `nearestPowerDist`, `exists_abs_sub_pow_eq_nearestPowerDist`,
  `nearestPowerDist_le_card_partition_sub_one`,
  `nearestPowerDist_eq_card_partition_sub_one_of_two_mul_le_two_pow`,
  `nearestPowerDist_eq_min_of_pow_le_of_le_pow`, `nearestPowerDist_two_thirteen`,
  `nearestPowerDist_two_thirty_five`, `nearestPowerDist_table_one`.
- Conjecture 1 (line 402) and eq. (2) defining $M_k(d)$ (lines 405–409):
  `PowerRepulsionFiniteAt`, `PowerRepulsionFinitenessConjecture`,
  `powerRepulsionFinitenessConjecture_iff_real`, `not_powerRepulsionFiniteAt_one`,
  `lastNearPowerIndex`, `isGreatest_lastNearPowerIndex`, `lastNearPowerIndex_zero_eq_one_iff`.
- Conjecture 2 and following Remark (lines 444–458):
  `PowerRepulsionGrowthConjecture`, `forall_lastNearPowerIndex_zero_eq_one_iff_sunPowerConjecture`,
  `isLittleO_lastNearPowerIndex_iff_tendsto`,
  `PowerRepulsionGrowthConjecture.powerRepulsionFinitenessConjecture`,
  `PowerRepulsionGrowthConjecture.sunPowerConjecture`.
- Conjecture 3 (lines 705–710):
  `PowerRepulsionStabilizationConjecture`, `powerRepulsionStabilizationConjecture_iff_int`.
- Auxiliary function $\psi(n)$ (eq. (3), lines 718–722) and generating series $\Psi(q)$ together
  with $\psi(n) = p(n) - 1$ (lines 723–727):
  `cumulativeUnitlessCount`, `cumulativeUnitlessCount_eq_card_sigma`,
  `cumulativeUnitlessCount_eq_card_partition_sub_one`, `cumulativeUnitlessSeries`,
  `hasSum_cumulativeUnitlessSeries`, `cumulativeUnitlessCount_small_table`.
- Threshold function $L(d)$ (eq. (4), line 730) and multiplicity table/law (lines 732–745):
  `unitlessThresholdIndex`, `unitlessThresholdIndex_eq_sSup_card_partition_sub_one`,
  `unitlessThresholdIndex_eq_iff`, `setOf_unitlessThresholdIndex_eq`,
  `ncard_setOf_unitlessThresholdIndex_eq`, `unitlessThresholdIndex_small_table`.
- Lower bound $L(d) \le M_k(d)$ and Conjecture 4 (lines 745–752):
  `unitlessThresholdIndex_le_lastNearPowerIndex`, `PowerRepulsionStabilizationToLConjecture`,
  `finite_of_lastNearPowerIndex_eq_unitlessThresholdIndex`,
  `powerRepulsionStabilizationToLConjecture_iff_finite_and_eq`,
  `PowerRepulsionStabilizationToLConjecture.powerRepulsionStabilizationConjecture`,
  `PowerRepulsionStabilizationToLConjecture.exists_forall_ge_sunPowerConjectureAt`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology Topology
open Nat.Partition

namespace Papers.arxiv_2501_03754

/-! ### 1. Nearest $k$-th Power Distance $\Delta_k(n)$ and Sample Evaluations -/

/-- Distance $\Delta_k(n) = \min \{|p(n) - m^k| : m \in \mathbb{Z}\}$ between the partition number
$p(n)$ and the nearest integer $k$-th power. -/
noncomputable def nearestPowerDist (k n : ℕ) : ℕ :=
  sInf (Set.range fun m : ℤ ↦ ((Fintype.card n.Partition : ℤ) - m ^ k).natAbs)

/-- Definitional unfolding of `Papers.arxiv_2501_03754.nearestPowerDist`. -/
theorem nearestPowerDist_def (k n : ℕ) :
    nearestPowerDist k n =
      sInf (Set.range fun m : ℤ ↦ ((Fintype.card n.Partition : ℤ) - m ^ k).natAbs) := by
  rfl

/-- Attainment of `nearestPowerDist k n` in `natAbs` form by some integer base
$m \in \mathbb{Z}$. -/
theorem exists_natAbs_sub_pow_eq_nearestPowerDist (k n : ℕ) :
    ∃ m : ℤ, ((Fintype.card n.Partition : ℤ) - m ^ k).natAbs = nearestPowerDist k n :=
  Nat.sInf_mem (Set.range_nonempty _)

/-- Attainment of `nearestPowerDist k n` in absolute-value form over $\mathbb{Z}$ by some integer
base $m \in \mathbb{Z}$. -/
theorem exists_abs_sub_pow_eq_nearestPowerDist (k n : ℕ) :
    ∃ m : ℤ, |(Fintype.card n.Partition : ℤ) - m ^ k| = (nearestPowerDist k n : ℤ) := by
  obtain ⟨m, hm⟩ := exists_natAbs_sub_pow_eq_nearestPowerDist k n
  exact ⟨m, by rw [← Int.natCast_natAbs, hm]⟩

/-- Every integer $k$-th power $m^k$ lies at distance at least `nearestPowerDist k n` from
$p(n)$. -/
theorem nearestPowerDist_le_natAbs (k n : ℕ) (m : ℤ) :
    nearestPowerDist k n ≤ ((Fintype.card n.Partition : ℤ) - m ^ k).natAbs :=
  Nat.sInf_le ⟨m, rfl⟩

/-- Greatest-lower-bound characterization $d \le \Delta_k(n) \iff \forall m \in \mathbb{Z},\,
d \le |p(n) - m^k|$. -/
@[simp, grind =]
theorem le_nearestPowerDist_iff {d k n : ℕ} :
    d ≤ nearestPowerDist k n ↔
      ∀ m : ℤ, d ≤ ((Fintype.card n.Partition : ℤ) - m ^ k).natAbs := by
  constructor
  · exact fun hd m ↦ hd.trans (nearestPowerDist_le_natAbs k n m)
  · intro h
    obtain ⟨m, hm⟩ := exists_natAbs_sub_pow_eq_nearestPowerDist k n
    rw [← hm]
    exact h m

/-- Upper-bound characterization $\Delta_k(n) \le d \iff \exists m \in \mathbb{Z},\,
|p(n) - m^k| \le d$. -/
@[simp, grind =]
theorem nearestPowerDist_le_iff {k n d : ℕ} :
    nearestPowerDist k n ≤ d ↔
      ∃ m : ℤ, ((Fintype.card n.Partition : ℤ) - m ^ k).natAbs ≤ d := by
  constructor
  · intro hd
    obtain ⟨m, hm⟩ := exists_natAbs_sub_pow_eq_nearestPowerDist k n
    exact ⟨m, hm.le.trans hd⟩
  · rintro ⟨m, hm⟩
    exact (nearestPowerDist_le_natAbs k n m).trans hm

/-- Vanishing characterization $\Delta_k(n) = 0 \iff \exists m \in \mathbb{Z},\, p(n) = m^k$. -/
@[simp]
theorem nearestPowerDist_eq_zero_iff {k n : ℕ} :
    nearestPowerDist k n = 0 ↔ ∃ m : ℤ, (Fintype.card n.Partition : ℤ) = m ^ k := by
  rw [← Nat.le_zero, nearestPowerDist_le_iff]
  refine exists_congr fun m ↦ ?_
  rw [Nat.le_zero, Int.natAbs_eq_zero, sub_eq_zero]

/-- Since $p(0) = 1 = 1^k$, we have $\Delta_k(0) = 0$ for every $k \in \mathbb{N}$. -/
@[simp]
theorem nearestPowerDist_zero_right (k : ℕ) : nearestPowerDist k 0 = 0 := by
  rw [nearestPowerDist_eq_zero_iff]
  exact ⟨1, card_partition_zero_eq_one_pow k⟩

/-- Since $p(1) = 1 = 1^k$, we have $\Delta_k(1) = 0$ for every $k \in \mathbb{N}$. -/
@[simp]
theorem nearestPowerDist_one_right (k : ℕ) : nearestPowerDist k 1 = 0 := by
  rw [nearestPowerDist_eq_zero_iff]
  exact ⟨1, card_partition_one_eq_one_pow k⟩

/-- At exponent $k = 1$, $p(n) = p(n)^1$ so $\Delta_1(n) = 0$ for every $n \in \mathbb{N}$. -/
@[simp]
theorem nearestPowerDist_one_left (n : ℕ) : nearestPowerDist 1 n = 0 := by
  rw [nearestPowerDist_eq_zero_iff]
  exact ⟨Fintype.card n.Partition, (pow_one _).symm⟩

/-- Witnessing $m = 1$ shows that $\Delta_k(n) \le p(n) - 1$ for all $k, n \in \mathbb{N}$. -/
theorem nearestPowerDist_le_card_partition_sub_one (k n : ℕ) :
    nearestPowerDist k n ≤ Fintype.card n.Partition - 1 := by
  have h1 := one_le_card_partition n
  have hle := nearestPowerDist_le_natAbs k n 1
  rw [one_pow] at hle
  omega

/-- Pointwise large-exponent stabilization at the $k$-th power $1^k = 1$: whenever $1 \le k$ and
$2 p(n) \le 2^k$, every integer $m$ with $|m| \ge 2$ satisfies $|m^k| \ge 2 p(n)$, so $1$ is a
closest $k$-th power to $p(n)$ and $\Delta_k(n) = p(n) - 1$. -/
theorem nearestPowerDist_eq_card_partition_sub_one_of_two_mul_le_two_pow {k n : ℕ} (hk : 1 ≤ k)
    (hpow : 2 * Fintype.card n.Partition ≤ 2 ^ k) :
    nearestPowerDist k n = Fintype.card n.Partition - 1 := by
  apply le_antisymm (nearestPowerDist_le_card_partition_sub_one k n)
  rw [le_nearestPowerDist_iff]
  intro m
  have hp1 : 1 ≤ Fintype.card n.Partition := one_le_card_partition n
  rcases lt_or_ge m.natAbs 2 with hm2 | hm2
  · have hm_cases : m = 0 ∨ m = 1 ∨ m = -1 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · rw [zero_pow (by omega)]
      omega
    · rw [one_pow]
      omega
    · rcases neg_one_pow_eq_or ℤ k with hneg | hneg <;> rw [hneg] <;> omega
  · have h2pow : 2 ^ k ≤ (m ^ k).natAbs := by
      rw [Int.natAbs_pow]
      exact Nat.pow_le_pow_left hm2 k
    have hbig : 2 * Fintype.card n.Partition ≤ (m ^ k).natAbs := hpow.trans h2pow
    rcases Int.natAbs_eq (m ^ k) with hmk | hmk <;> omega

/-- Two-sided bracketing formula for `nearestPowerDist`: if $1 \le k$ and
$m^k \le p(n) \le (m + 1)^k$, then
$\Delta_k(n) = \min(p(n) - m^k,\, (m + 1)^k - p(n))$. -/
theorem nearestPowerDist_eq_min_of_pow_le_of_le_pow {k n m : ℕ} (hk : 1 ≤ k)
    (hlo : m ^ k ≤ Fintype.card n.Partition) (hhi : Fintype.card n.Partition ≤ (m + 1) ^ k) :
    nearestPowerDist k n =
      min (Fintype.card n.Partition - m ^ k) ((m + 1) ^ k - Fintype.card n.Partition) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · have hle := nearestPowerDist_le_natAbs k n m
      rw [← Int.natCast_pow] at hle
      omega
    · have hle := nearestPowerDist_le_natAbs k n (m + 1 : ℕ)
      rw [← Int.natCast_pow] at hle
      omega
  · rw [le_nearestPowerDist_iff]
    intro z
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [zero_pow (by omega)]
      have hmin : min (Fintype.card n.Partition - m ^ k)
          ((m + 1) ^ k - Fintype.card n.Partition) ≤ Fintype.card n.Partition - m ^ k :=
        min_le_left _ _
      omega
    · rcases le_or_gt (z ^ k) 0 with hzk | hzk
      · have hmin : min (Fintype.card n.Partition - m ^ k)
            ((m + 1) ^ k - Fintype.card n.Partition) ≤ Fintype.card n.Partition - m ^ k :=
          min_le_left _ _
        omega
      · have hzpow : z ^ k = ((z.natAbs ^ k : ℕ) : ℤ) := by
          rw [← Int.natAbs_pow]
          omega
        rw [hzpow]
        rcases le_or_gt z.natAbs m with hzm | hzm
        · have huz : z.natAbs ^ k ≤ m ^ k := Nat.pow_le_pow_left hzm k
          have hmin : min (Fintype.card n.Partition - m ^ k)
              ((m + 1) ^ k - Fintype.card n.Partition) ≤ Fintype.card n.Partition - m ^ k :=
            min_le_left _ _
          omega
        · have huz : (m + 1) ^ k ≤ z.natAbs ^ k := Nat.pow_le_pow_left hzm k
          have hmin : min (Fintype.card n.Partition - m ^ k)
              ((m + 1) ^ k - Fintype.card n.Partition) ≤ (m + 1) ^ k - Fintype.card n.Partition :=
            min_le_right _ _
          omega

private lemma eval_nearestPowerDist {k n p m d : ℕ} (hk : 1 ≤ k)
    (hp : Fintype.card n.Partition = p) (hlo : m ^ k ≤ p) (hhi : p ≤ (m + 1) ^ k)
    (hmin : min (p - m ^ k) ((m + 1) ^ k - p) = d) :
    nearestPowerDist k n = d := by
  rw [nearestPowerDist_eq_min_of_pow_le_of_le_pow hk (hp ▸ hlo) (hp ▸ hhi), hp, hmin]

/-- Near-miss evaluation $\Delta_2(13) = 1$, since $p(13) = 101 = 10^2 + 1$. -/
theorem nearestPowerDist_two_thirteen : nearestPowerDist 2 13 = 1 :=
  eval_nearestPowerDist (m := 10) (by decide) card_partition_thirteen (by decide) (by decide)
    (by decide)

/-- Near-miss evaluation $\Delta_2(35) = 1$, since $p(35) = 14883 = 122^2 - 1$. -/
theorem nearestPowerDist_two_thirty_five : nearestPowerDist 2 35 = 1 :=
  eval_nearestPowerDist (m := 121) (by decide) card_partition_thirty_five (by decide) (by decide)
    (by decide)

/-- Exact evaluations of $\Delta_k(n)$ for $n \in \{10, 20, 30, 40, 50\}$ and
$k \in \{2, 3, 4\}$. -/
theorem nearestPowerDist_table_one :
    nearestPowerDist 2 10 = 6 ∧ nearestPowerDist 3 10 = 15 ∧ nearestPowerDist 4 10 = 26 ∧
    nearestPowerDist 2 20 = 2 ∧ nearestPowerDist 3 20 = 102 ∧ nearestPowerDist 4 20 = 2 ∧
    nearestPowerDist 2 30 = 21 ∧ nearestPowerDist 3 30 = 228 ∧ nearestPowerDist 4 30 = 957 ∧
    nearestPowerDist 2 40 = 89 ∧ nearestPowerDist 3 40 = 1401 ∧ nearestPowerDist 4 40 = 1078 ∧
    nearestPowerDist 2 50 = 78 ∧ nearestPowerDist 3 50 = 1153 ∧ nearestPowerDist 4 50 = 9745 :=
  ⟨eval_nearestPowerDist (m := 6) (by decide) card_partition_ten (by decide) (by decide)
      (by decide),
   eval_nearestPowerDist (m := 3) (by decide) card_partition_ten (by decide) (by decide)
      (by decide),
   eval_nearestPowerDist (m := 2) (by decide) card_partition_ten (by decide) (by decide)
      (by decide),
   eval_nearestPowerDist (m := 25) (by decide) card_partition_twenty (by decide) (by decide)
      (by decide),
   eval_nearestPowerDist (m := 8) (by decide) card_partition_twenty (by decide) (by decide)
      (by decide),
   eval_nearestPowerDist (m := 5) (by decide) card_partition_twenty (by decide) (by decide)
      (by decide),
   eval_nearestPowerDist (m := 74) (by decide) card_partition_thirty (by decide) (by decide)
      (by decide),
   eval_nearestPowerDist (m := 17) (by decide) card_partition_thirty (by decide) (by decide)
      (by decide),
   eval_nearestPowerDist (m := 8) (by decide) card_partition_thirty (by decide) (by decide)
      (by decide),
   eval_nearestPowerDist (m := 193) (by decide) card_partition_forty (by decide) (by decide)
      (by decide),
   eval_nearestPowerDist (m := 33) (by decide) card_partition_forty (by decide) (by decide)
      (by decide),
   eval_nearestPowerDist (m := 13) (by decide) card_partition_forty (by decide) (by decide)
      (by decide),
   eval_nearestPowerDist (m := 451) (by decide) card_partition_fifty (by decide) (by decide)
      (by decide),
   eval_nearestPowerDist (m := 58) (by decide) card_partition_fifty (by decide) (by decide)
      (by decide),
   eval_nearestPowerDist (m := 21) (by decide) card_partition_fifty (by decide) (by decide)
      (by decide)⟩

/-! ### 2. Finiteness Conjecture, $M_k(d)$, and Sub-Polynomial Growth Conjecture -/

/-- Fixed-exponent power-repulsion finiteness property: for every distance threshold
$d \in \mathbb{N}$, at most finitely many indices $n \in \mathbb{N}$ satisfy
$\Delta_k(n) \le d$. -/
def PowerRepulsionFiniteAt (k : ℕ) : Prop :=
  ∀ d : ℕ, {n : ℕ | nearestPowerDist k n ≤ d}.Finite

/-- Definitional unfolding of `Papers.arxiv_2501_03754.PowerRepulsionFiniteAt`. -/
theorem powerRepulsionFiniteAt_def (k : ℕ) :
    PowerRepulsionFiniteAt k = ∀ d : ℕ, {n : ℕ | nearestPowerDist k n ≤ d}.Finite := by
  rfl

/-- **Merca–Ono–Tsai power-repulsion finiteness conjecture**: for every exponent $k > 1$ and every
non-negative threshold $d$, at most finitely many $n \in \mathbb{N}$ satisfy $\Delta_k(n) \le d$.

Reference: Mircea Merca, Ken Ono, and Wei-Lun Tsai, *Do perfect powers repel partition numbers?*,
`arXiv:2501.03754v2` (2025). -/
def PowerRepulsionFinitenessConjecture : Prop :=
  ∀ k : ℕ, 1 < k → PowerRepulsionFiniteAt k

/-- Definitional unfolding of `Papers.arxiv_2501_03754.PowerRepulsionFinitenessConjecture`. -/
theorem powerRepulsionFinitenessConjecture_def :
    PowerRepulsionFinitenessConjecture = ∀ k : ℕ, 1 < k → PowerRepulsionFiniteAt k := by
  rfl

/-- Equivalence between `PowerRepulsionFinitenessConjecture` over natural-number thresholds
$d \in \mathbb{N}$ and over arbitrary non-negative real thresholds $d \ge 0$. -/
theorem powerRepulsionFinitenessConjecture_iff_real :
    PowerRepulsionFinitenessConjecture ↔
      ∀ k : ℕ, 1 < k → ∀ d : ℝ, 0 ≤ d → {n : ℕ | (nearestPowerDist k n : ℝ) ≤ d}.Finite := by
  rw [powerRepulsionFinitenessConjecture_def]
  refine forall₂_congr fun k _ ↦ ?_
  rw [powerRepulsionFiniteAt_def]
  constructor
  · intro h d hd
    have heq : {n : ℕ | (nearestPowerDist k n : ℝ) ≤ d} =
        {n : ℕ | nearestPowerDist k n ≤ ⌊d⌋₊} := by
      ext n
      exact (Nat.le_floor_iff hd).symm
    rw [heq]
    exact h ⌊d⌋₊
  · intro h d
    have heq : {n : ℕ | nearestPowerDist k n ≤ d} =
        {n : ℕ | (nearestPowerDist k n : ℝ) ≤ (d : ℝ)} := by
      ext n
      simp only [Set.mem_ofPred_eq, Nat.cast_le]
    rw [heq]
    exact h (d : ℝ) (Nat.cast_nonneg d)

/-- Sharpness of the hypothesis $k > 1$: `PowerRepulsionFiniteAt 1` fails because
$\Delta_1(n) = 0$ for every $n \in \mathbb{N}$. -/
theorem not_powerRepulsionFiniteAt_one : ¬ PowerRepulsionFiniteAt 1 := by
  intro h
  have hfin := h 0
  have huniv : {n : ℕ | nearestPowerDist 1 n ≤ 0} = Set.univ := by
    ext n
    simp
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

/-- Last index $M_k(d) = \sup \{n \in \mathbb{N} : \Delta_k(n) \le d\}$ for which $p(n)$ lies
within distance $d$ of a $k$-th power (attaining the maximum whenever the sublevel set is
finite). -/
noncomputable def lastNearPowerIndex (k d : ℕ) : ℕ :=
  sSup {n : ℕ | nearestPowerDist k n ≤ d}

/-- Definitional unfolding of `Papers.arxiv_2501_03754.lastNearPowerIndex`. -/
theorem lastNearPowerIndex_def (k d : ℕ) :
    lastNearPowerIndex k d = sSup {n : ℕ | nearestPowerDist k n ≤ d} := by
  rfl

/-- Whenever `{n : ℕ | nearestPowerDist k n ≤ d}` is finite, `lastNearPowerIndex k d` is its
greatest element. -/
theorem isGreatest_lastNearPowerIndex {k d : ℕ}
    (hfin : {n : ℕ | nearestPowerDist k n ≤ d}.Finite) :
    IsGreatest {n : ℕ | nearestPowerDist k n ≤ d} (lastNearPowerIndex k d) := by
  have hne : {n : ℕ | nearestPowerDist k n ≤ d}.Nonempty :=
    ⟨1, show nearestPowerDist k 1 ≤ d by simp⟩
  rw [lastNearPowerIndex_def]
  exact ⟨Nat.sSup_mem hne hfin.bddAbove, fun n hn ↦ le_csSup hfin.bddAbove hn⟩

/-- Whenever `{n : ℕ | nearestPowerDist k n ≤ d}` is finite, $1 \le M_k(d)$ since
$\Delta_k(1) = 0 \le d$. -/
theorem one_le_lastNearPowerIndex {k d : ℕ}
    (hfin : {n : ℕ | nearestPowerDist k n ≤ d}.Finite) :
    1 ≤ lastNearPowerIndex k d :=
  (isGreatest_lastNearPowerIndex hfin).2 (show nearestPowerDist k 1 ≤ d by simp)

/-- Whenever `{n : ℕ | nearestPowerDist k n ≤ d}` is finite, its maximum $M_k(d)$ satisfies
$\Delta_k(M_k(d)) \le d$. -/
theorem nearestPowerDist_lastNearPowerIndex_le {k d : ℕ}
    (hfin : {n : ℕ | nearestPowerDist k n ≤ d}.Finite) :
    nearestPowerDist k (lastNearPowerIndex k d) ≤ d :=
  (isGreatest_lastNearPowerIndex hfin).1

/-- Whenever `{n : ℕ | nearestPowerDist k n ≤ d}` is finite, every index $n$ with
$\Delta_k(n) \le d$ satisfies $n \le M_k(d)$. -/
theorem le_lastNearPowerIndex_of_nearestPowerDist_le {k d n : ℕ}
    (hfin : {n : ℕ | nearestPowerDist k n ≤ d}.Finite) (hn : nearestPowerDist k n ≤ d) :
    n ≤ lastNearPowerIndex k d :=
  (isGreatest_lastNearPowerIndex hfin).2 hn

/-- Monotonicity of $M_k(d)$ in $d$: if $d_1 \le d_2$ and `{n | nearestPowerDist k n ≤ d₂}` is
finite, then $M_k(d_1) \le M_k(d_2)$. -/
theorem lastNearPowerIndex_mono_right {k d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (hfin₂ : {n : ℕ | nearestPowerDist k n ≤ d₂}.Finite) :
    lastNearPowerIndex k d₁ ≤ lastNearPowerIndex k d₂ := by
  have hfin₁ : {n : ℕ | nearestPowerDist k n ≤ d₁}.Finite :=
    hfin₂.subset fun n hn ↦ le_trans hn hd
  exact le_lastNearPowerIndex_of_nearestPowerDist_le hfin₂
    ((nearestPowerDist_lastNearPowerIndex_le hfin₁).trans hd)

/-- Unconditional characterization of $M_k(0) = 1$: in $\mathbb{N}$ (where `sSup` of an unbounded
set equals $0 \ne 1$), `lastNearPowerIndex k 0 = 1` holds if and only if `SunPowerConjectureAt k`
holds. -/
theorem lastNearPowerIndex_zero_eq_one_iff {k : ℕ} :
    lastNearPowerIndex k 0 = 1 ↔ SunPowerConjectureAt k := by
  rw [lastNearPowerIndex_def, sunPowerConjectureAt_def]
  constructor
  · intro h1 n hn m heq
    have hbdd : BddAbove {n : ℕ | nearestPowerDist k n ≤ 0} := by
      by_contra hnbdd
      have h0 : sSup {n : ℕ | nearestPowerDist k n ≤ 0} = 0 := by
        rw [csSup_of_not_bddAbove hnbdd, csSup_empty]
        rfl
      omega
    have hmem : n ∈ {n : ℕ | nearestPowerDist k n ≤ 0} := by
      simp only [Set.mem_ofPred_eq, Nat.le_zero, nearestPowerDist_eq_zero_iff]
      exact ⟨m, heq⟩
    have hle : n ≤ sSup {n : ℕ | nearestPowerDist k n ≤ 0} := le_csSup hbdd hmem
    omega
  · intro hsun
    have hset : {n : ℕ | nearestPowerDist k n ≤ 0} = Set.Iic 1 := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_Iic, Nat.le_zero, nearestPowerDist_eq_zero_iff]
      constructor
      · rintro ⟨m, hm⟩
        by_contra hgt
        exact hsun n (by omega) m hm
      · intro hn
        have hn_cases : n = 0 ∨ n = 1 := by omega
        rcases hn_cases with rfl | rfl
        · exact ⟨1, card_partition_zero_eq_one_pow k⟩
        · exact ⟨1, card_partition_one_eq_one_pow k⟩
    rw [hset, csSup_Iic]

/-- **Merca–Ono–Tsai sub-polynomial growth conjecture for $M_k(d)$**: for every exponent $k > 1$,
each sublevel set $\{n : \Delta_k(n) \le d\}$ is finite, $M_k(0) = 1$, and for every
$\varepsilon > 0$ we have $M_k(d) = o(d^\varepsilon)$ as $d \to +\infty$.

Reference: Mircea Merca, Ken Ono, and Wei-Lun Tsai, *Do perfect powers repel partition numbers?*,
`arXiv:2501.03754v2` (2025). -/
def PowerRepulsionGrowthConjecture : Prop :=
  ∀ k : ℕ, 1 < k →
    PowerRepulsionFiniteAt k ∧
      lastNearPowerIndex k 0 = 1 ∧
      ∀ ε : ℝ, 0 < ε →
        (fun d : ℕ ↦ (lastNearPowerIndex k d : ℝ)) =o[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ ε)

/-- Definitional unfolding of `Papers.arxiv_2501_03754.PowerRepulsionGrowthConjecture`. -/
theorem powerRepulsionGrowthConjecture_def :
    PowerRepulsionGrowthConjecture =
      (∀ k : ℕ, 1 < k →
        PowerRepulsionFiniteAt k ∧
          lastNearPowerIndex k 0 = 1 ∧
          ∀ ε : ℝ, 0 < ε →
            (fun d : ℕ ↦ (lastNearPowerIndex k d : ℝ)) =o[Filter.atTop]
              (fun d : ℕ ↦ (d : ℝ) ^ ε)) := by
  rfl

/-- Equivalence between the $d = 0$ clause $\forall k > 1,\, M_k(0) = 1$ and Zhi-Wei Sun's full
perfect-power partition conjecture `SunPowerConjecture`. -/
theorem forall_lastNearPowerIndex_zero_eq_one_iff_sunPowerConjecture :
    (∀ k : ℕ, 1 < k → lastNearPowerIndex k 0 = 1) ↔ SunPowerConjecture := by
  rw [sunPowerConjecture_iff_forall_gt_one]
  exact forall₂_congr fun k _ ↦ lastNearPowerIndex_zero_eq_one_iff

/-- Limit reformulation of the little-$o$ bound $M_k(d) = o(d^\varepsilon)$: since $d^\varepsilon$
is strictly positive for all $d \ge 1$, the asymptotic bound holds if and only if
$\lim_{d \to +\infty} M_k(d) / d^\varepsilon = 0$. -/
theorem isLittleO_lastNearPowerIndex_iff_tendsto (k : ℕ) {ε : ℝ} :
    ((fun d : ℕ ↦ (lastNearPowerIndex k d : ℝ)) =o[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ ε)) ↔
      Filter.Tendsto (fun d : ℕ ↦ (lastNearPowerIndex k d : ℝ) / (d : ℝ) ^ ε)
        Filter.atTop (nhds 0) := by
  refine Asymptotics.isLittleO_iff_tendsto' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd hzero
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  exact absurd hzero (Real.rpow_pos_of_pos hd_pos ε).ne'

/-- `PowerRepulsionGrowthConjecture` refines and implies `PowerRepulsionFinitenessConjecture`. -/
theorem PowerRepulsionGrowthConjecture.powerRepulsionFinitenessConjecture
    (h : PowerRepulsionGrowthConjecture) :
    PowerRepulsionFinitenessConjecture :=
  fun k hk ↦ (h k hk).1

/-- `PowerRepulsionGrowthConjecture` implies Zhi-Wei Sun's perfect-power conjecture
`SunPowerConjecture`. -/
theorem PowerRepulsionGrowthConjecture.sunPowerConjecture
    (h : PowerRepulsionGrowthConjecture) :
    SunPowerConjecture :=
  forall_lastNearPowerIndex_zero_eq_one_iff_sunPowerConjecture.mp fun k hk ↦ (h k hk).2.1

/-! ### 3. Cumulative Unitless Counts $\psi(n)$, Threshold $L(d)$, and $k$-Aspect Stabilization -/

/-- **Merca–Ono–Tsai $k$-aspect stabilization conjecture**: for every fixed $d \in \mathbb{N}$,
there exists $L_d \in \mathbb{N}$ such that for all sufficiently large $k$, the sublevel set
$\{n : \Delta_k(n) \le d\}$ is finite and $M_k(d) = L_d$.

Reference: Mircea Merca, Ken Ono, and Wei-Lun Tsai, *Do perfect powers repel partition numbers?*,
`arXiv:2501.03754v2` (2025). -/
def PowerRepulsionStabilizationConjecture : Prop :=
  ∀ d : ℕ, ∃ L_d : ℕ, ∀ᶠ k in Filter.atTop,
    {n : ℕ | nearestPowerDist k n ≤ d}.Finite ∧ lastNearPowerIndex k d = L_d

/-- Definitional unfolding of `Papers.arxiv_2501_03754.PowerRepulsionStabilizationConjecture`. -/
theorem powerRepulsionStabilizationConjecture_def :
    PowerRepulsionStabilizationConjecture =
      (∀ d : ℕ, ∃ L_d : ℕ, ∀ᶠ k in Filter.atTop,
        {n : ℕ | nearestPowerDist k n ≤ d}.Finite ∧ lastNearPowerIndex k d = L_d) := by
  rfl

/-- Equivalence between `PowerRepulsionStabilizationConjecture` with natural-number limits
$L_d \in \mathbb{N}$ and with integer limits $L_d \in \mathbb{Z}$. -/
theorem powerRepulsionStabilizationConjecture_iff_int :
    PowerRepulsionStabilizationConjecture ↔
      ∀ d : ℕ, ∃ L_d : ℤ, ∀ᶠ k in Filter.atTop,
        {n : ℕ | nearestPowerDist k n ≤ d}.Finite ∧ (lastNearPowerIndex k d : ℤ) = L_d := by
  rw [powerRepulsionStabilizationConjecture_def]
  refine forall_congr' fun d ↦ ⟨?_, ?_⟩
  · rintro ⟨L_d, hL⟩
    refine ⟨L_d, hL.mono fun k hk ↦ ⟨hk.1, ?_⟩⟩
    exact_mod_cast hk.2
  · rintro ⟨L_d, hL⟩
    obtain ⟨k₀, hk₀⟩ := hL.exists
    have hnonneg : 0 ≤ L_d := by omega
    lift L_d to ℕ using hnonneg
    refine ⟨L_d, hL.mono fun k hk ↦ ⟨hk.1, ?_⟩⟩
    exact Int.ofNat_inj.mp hk.2

/-- Cumulative unitless partition count $\psi(n) = \sum_{j=1}^n p_1(j)$, enumerating non-empty
partitions of positive integers $\le n$ with no parts of size $1$. -/
def cumulativeUnitlessCount (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 n, unitlessCount j

/-- Definitional unfolding of `Papers.arxiv_2501_03754.cumulativeUnitlessCount`. -/
theorem cumulativeUnitlessCount_def (n : ℕ) :
    cumulativeUnitlessCount n = ∑ j ∈ Finset.Icc 1 n, unitlessCount j := by
  rfl

/-- Empty-interval evaluation $\psi(0) = 0$. -/
@[simp]
theorem cumulativeUnitlessCount_zero : cumulativeUnitlessCount 0 = 0 := by
  simp [cumulativeUnitlessCount_def]

/-- Since $p_1(1) = 0$, we have $\psi(1) = 0$. -/
@[simp]
theorem cumulativeUnitlessCount_one : cumulativeUnitlessCount 1 = 0 := by
  simp [cumulativeUnitlessCount_def]

/-- Step recurrence $\psi(n + 1) = \psi(n) + p_1(n + 1)$ for every $n \in \mathbb{N}$. -/
theorem cumulativeUnitlessCount_succ (n : ℕ) :
    cumulativeUnitlessCount (n + 1) = cumulativeUnitlessCount n + unitlessCount (n + 1) := by
  rw [cumulativeUnitlessCount_def, cumulativeUnitlessCount_def,
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]

/-- Monotonicity of `cumulativeUnitlessCount` on $\mathbb{N}$. -/
theorem cumulativeUnitlessCount_mono : Monotone cumulativeUnitlessCount :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [cumulativeUnitlessCount_succ]
    exact Nat.le_add_right _ _

/-- Combinatorial interpretation of $\psi(n)$: `cumulativeUnitlessCount n` is the cardinality of
the disjoint union $\bigsqcup_{j=1}^n \mathrm{unitless}(j)$ of non-empty unitless partitions of
size at most $n$. -/
theorem cumulativeUnitlessCount_eq_card_sigma (n : ℕ) :
    cumulativeUnitlessCount n = #((Finset.Icc 1 n).sigma unitless) := by
  rw [cumulativeUnitlessCount_def, Finset.card_sigma]
  simp_rw [← unitlessCount_def]

/-- Partition-number identity $\psi(n) = p(n) - 1$ for every $n \in \mathbb{N}$. -/
theorem cumulativeUnitlessCount_eq_card_partition_sub_one (n : ℕ) :
    cumulativeUnitlessCount n = Fintype.card n.Partition - 1 := by
  rw [cumulativeUnitlessCount_def, sum_Icc_unitlessCount_eq_card_partition_sub_one]

/-- Additive form $\psi(n) + 1 = p(n)$ for every $n \in \mathbb{N}$. -/
theorem cumulativeUnitlessCount_add_one (n : ℕ) :
    cumulativeUnitlessCount n + 1 = Fintype.card n.Partition := by
  rw [cumulativeUnitlessCount_def, add_comm, one_add_sum_Icc_unitlessCount]

/-- Ordinary generating formal power series $\Psi(X) = \sum_{n=0}^\infty \psi(n) X^n$ of
`cumulativeUnitlessCount`. -/
noncomputable def cumulativeUnitlessSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (cumulativeUnitlessCount n : R)

/-- Definitional unfolding of `Papers.arxiv_2501_03754.cumulativeUnitlessSeries`. -/
theorem cumulativeUnitlessSeries_def (R : Type*) [Semiring R] :
    cumulativeUnitlessSeries R = PowerSeries.mk fun n ↦ (cumulativeUnitlessCount n : R) := by
  rfl

/-- The $n$-th coefficient of `cumulativeUnitlessSeries R` is `(cumulativeUnitlessCount n : R)`. -/
@[simp, grind =]
theorem coeff_cumulativeUnitlessSeries (R : Type*) [Semiring R] (n : ℕ) :
    (cumulativeUnitlessSeries R).coeff n = (cumulativeUnitlessCount n : R) := by
  rw [cumulativeUnitlessSeries_def, PowerSeries.coeff_mk]

/-- The constant term of `cumulativeUnitlessSeries R` is $0$. -/
@[simp]
theorem constantCoeff_cumulativeUnitlessSeries (R : Type*) [Semiring R] :
    (cumulativeUnitlessSeries R).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_cumulativeUnitlessSeries,
    cumulativeUnitlessCount_zero, Nat.cast_zero]

/-- Applying a semiring homomorphism `f : R →+* S` coefficientwise maps `cumulativeUnitlessSeries R`
to `cumulativeUnitlessSeries S`. -/
@[simp]
theorem map_cumulativeUnitlessSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (cumulativeUnitlessSeries R) = cumulativeUnitlessSeries S := by
  ext n
  simp

/-- Generating-function expansion
$\Psi(X) = \sum_{i=0}^\infty X^{i+2} \prod_{j=0}^{i+1} (1 - X^{j+1})^{-1}$ in the coefficientwise
topology on $R\llbracket X \rrbracket$. -/
theorem hasSum_cumulativeUnitlessSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum
      (fun i : ℕ ↦ (PowerSeries.X : R⟦X⟧) ^ (i + 2) *
        ∏ j ∈ Finset.range (i + 2),
          PowerSeries.invOfUnit (1 - (PowerSeries.X : R⟦X⟧) ^ (j + 1)) 1)
      (cumulativeUnitlessSeries R) := by
  have heq : cumulativeUnitlessSeries R =
      PowerSeries.mk fun n ↦ ((Fintype.card n.Partition - 1 : ℕ) : R) := by
    ext n
    simp [cumulativeUnitlessCount_eq_card_partition_sub_one]
  rw [heq]
  exact hasSum_X_pow_mul_prod_invOfUnit_card_partition_sub_one R

/-- Explicit values of $\psi(0), \psi(1), \dots, \psi(10)$:
`[0, 0, 1, 2, 4, 6, 10, 14, 21, 29, 41]`. -/
theorem cumulativeUnitlessCount_small_table :
    (List.range 11).map cumulativeUnitlessCount = [0, 0, 1, 2, 4, 6, 10, 14, 21, 29, 41] := by
  have h11 : List.range 11 = (List.range 21).take 11 := by decide
  have hsub : (List.range 11).map cumulativeUnitlessCount =
      (((List.range 21).map (fun n ↦ Fintype.card n.Partition)).take 11).map (· - 1) := by
    rw [h11, ← List.map_take, List.map_map]
    refine List.map_congr_left fun n _ ↦ ?_
    exact cumulativeUnitlessCount_eq_card_partition_sub_one n
  rw [hsub, card_partition_small_table]
  decide

/-- Limiting threshold function $L(d) = \max \{n \in \mathbb{N} : \psi(n) \le d\}$. -/
noncomputable def unitlessThresholdIndex (d : ℕ) : ℕ :=
  sSup {n : ℕ | cumulativeUnitlessCount n ≤ d}

/-- Definitional unfolding of `Papers.arxiv_2501_03754.unitlessThresholdIndex`. -/
theorem unitlessThresholdIndex_def (d : ℕ) :
    unitlessThresholdIndex d = sSup {n : ℕ | cumulativeUnitlessCount n ≤ d} := by
  rfl

/-- For every $d \in \mathbb{N}$, the sublevel set $\{n : \psi(n) \le d\}$ is nonempty (containing
$1$). -/
theorem nonempty_setOf_cumulativeUnitlessCount_le (d : ℕ) :
    {n : ℕ | cumulativeUnitlessCount n ≤ d}.Nonempty :=
  ⟨1, show cumulativeUnitlessCount 1 ≤ d by simp⟩

/-- For every $d \in \mathbb{N}$, the sublevel set $\{n : \psi(n) \le d\}$ is finite (bounded
above by $d + 1$). -/
theorem finite_setOf_cumulativeUnitlessCount_le (d : ℕ) :
    {n : ℕ | cumulativeUnitlessCount n ≤ d}.Finite := by
  refine (Set.finite_le_nat (d + 1)).subset fun n hn ↦ ?_
  rw [Set.mem_ofPred_eq] at hn ⊢
  have hle := le_card_partition n
  have hadd := cumulativeUnitlessCount_add_one n
  omega

/-- Equivalent partition-number expression $L(d) = \max \{n \in \mathbb{N} : p(n) - 1 \le d\}$. -/
theorem unitlessThresholdIndex_eq_sSup_card_partition_sub_one (d : ℕ) :
    unitlessThresholdIndex d = sSup {n : ℕ | Fintype.card n.Partition - 1 ≤ d} := by
  rw [unitlessThresholdIndex_def]
  simp_rw [cumulativeUnitlessCount_eq_card_partition_sub_one]

/-- For every $d \in \mathbb{N}$, `unitlessThresholdIndex d` is the greatest element of
$\{n \in \mathbb{N} : \psi(n) \le d\}$. -/
theorem isGreatest_unitlessThresholdIndex (d : ℕ) :
    IsGreatest {n : ℕ | cumulativeUnitlessCount n ≤ d} (unitlessThresholdIndex d) := by
  have hfin := finite_setOf_cumulativeUnitlessCount_le d
  rw [unitlessThresholdIndex_def]
  exact ⟨Nat.sSup_mem (nonempty_setOf_cumulativeUnitlessCount_le d) hfin.bddAbove,
    fun n hn ↦ le_csSup hfin.bddAbove hn⟩

/-- Evaluation bound $\psi(L(d)) \le d$ for every $d \in \mathbb{N}$. -/
theorem cumulativeUnitlessCount_unitlessThresholdIndex_le (d : ℕ) :
    cumulativeUnitlessCount (unitlessThresholdIndex d) ≤ d :=
  (isGreatest_unitlessThresholdIndex d).1

/-- Galois-connection equivalence $n \le L(d) \iff \psi(n) \le d$ for all $n, d \in \mathbb{N}$. -/
@[simp, grind =]
theorem le_unitlessThresholdIndex_iff {n d : ℕ} :
    n ≤ unitlessThresholdIndex d ↔ cumulativeUnitlessCount n ≤ d :=
  ⟨fun h ↦
    (cumulativeUnitlessCount_mono h).trans (cumulativeUnitlessCount_unitlessThresholdIndex_le d),
   fun h ↦ (isGreatest_unitlessThresholdIndex d).2 h⟩

/-- Positivity $1 \le L(d)$ for every $d \in \mathbb{N}$. -/
theorem one_le_unitlessThresholdIndex (d : ℕ) : 1 ≤ unitlessThresholdIndex d := by
  rw [le_unitlessThresholdIndex_iff, cumulativeUnitlessCount_one]
  exact Nat.zero_le d

/-- Monotonicity of `unitlessThresholdIndex` on $\mathbb{N}$. -/
theorem unitlessThresholdIndex_mono : Monotone unitlessThresholdIndex :=
  fun _ _ hd ↦ le_unitlessThresholdIndex_iff.mpr
    ((cumulativeUnitlessCount_unitlessThresholdIndex_le _).trans hd)

/-- Exact interval characterization of $L(d) = n$ for $n \ge 1$: we have $L(d) = n$ if and only if
$\psi(n) \le d < \psi(n + 1)$. -/
theorem unitlessThresholdIndex_eq_iff {d n : ℕ} (hn : 1 ≤ n) :
    unitlessThresholdIndex d = n ↔
      cumulativeUnitlessCount n ≤ d ∧ d < cumulativeUnitlessCount (n + 1) := by
  constructor
  · rintro rfl
    refine ⟨cumulativeUnitlessCount_unitlessThresholdIndex_le d, ?_⟩
    by_contra! hle
    have hge : unitlessThresholdIndex d + 1 ≤ unitlessThresholdIndex d :=
      le_unitlessThresholdIndex_iff.mpr hle
    omega
  · rintro ⟨hlo, hhi⟩
    have hge : n ≤ unitlessThresholdIndex d := le_unitlessThresholdIndex_iff.mpr hlo
    have hlt : ¬ n + 1 ≤ unitlessThresholdIndex d := by
      rw [le_unitlessThresholdIndex_iff]
      exact not_le_of_gt hhi
    omega

/-- Fiber description of $L$: for every positive integer $n \ge 1$, the set of thresholds $d$ with
$L(d) = n$ is the half-open interval $[\psi(n), \psi(n + 1))$. -/
theorem setOf_unitlessThresholdIndex_eq {n : ℕ} (hn : 1 ≤ n) :
    {d : ℕ | unitlessThresholdIndex d = n} =
      Set.Ico (cumulativeUnitlessCount n) (cumulativeUnitlessCount (n + 1)) := by
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_Ico, unitlessThresholdIndex_eq_iff hn]

/-- **Multiplicity law for $L(d)$**: every positive integer $n \ge 1$ occurs in the sequence
$(L(d))_{d \ge 0}$ with exact multiplicity $p_1(n + 1) = \mathrm{unitlessCount}(n + 1)$. -/
theorem ncard_setOf_unitlessThresholdIndex_eq {n : ℕ} (hn : 1 ≤ n) :
    {d : ℕ | unitlessThresholdIndex d = n}.ncard = unitlessCount (n + 1) := by
  rw [setOf_unitlessThresholdIndex_eq hn, ← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico,
    cumulativeUnitlessCount_succ, Nat.add_sub_cancel_left]

private lemma eval_unitlessThresholdIndex {d n : ℕ} (m : ℕ) (hn : 1 ≤ n) (hmn : n + 1 = m)
    (hlo : cumulativeUnitlessCount n ≤ d) (hhi : d < cumulativeUnitlessCount m) :
    unitlessThresholdIndex d = n :=
  (unitlessThresholdIndex_eq_iff hn).mpr ⟨hlo, hmn ▸ hhi⟩

/-- Explicit values of $L(0), L(1), \dots, L(9)$: `[1, 2, 3, 3, 4, 4, 5, 5, 5, 5]`. -/
theorem unitlessThresholdIndex_small_table :
    (List.range 10).map unitlessThresholdIndex = [1, 2, 3, 3, 4, 4, 5, 5, 5, 5] := by
  have hpsi := cumulativeUnitlessCount_small_table
  have hv1 : cumulativeUnitlessCount 1 = 0 := cumulativeUnitlessCount_one
  have hv2 : cumulativeUnitlessCount 2 = 1 := by
    simpa using congrArg (fun l ↦ l.getD 2 0) hpsi
  have hv3 : cumulativeUnitlessCount 3 = 2 := by
    simpa using congrArg (fun l ↦ l.getD 3 0) hpsi
  have hv4 : cumulativeUnitlessCount 4 = 4 := by
    simpa using congrArg (fun l ↦ l.getD 4 0) hpsi
  have hv5 : cumulativeUnitlessCount 5 = 6 := by
    simpa using congrArg (fun l ↦ l.getD 5 0) hpsi
  have hv6 : cumulativeUnitlessCount 6 = 10 := by
    simpa using congrArg (fun l ↦ l.getD 6 0) hpsi
  have hl0 : unitlessThresholdIndex 0 = 1 :=
    eval_unitlessThresholdIndex 2 (by decide) rfl (by omega) (by omega)
  have hl1 : unitlessThresholdIndex 1 = 2 :=
    eval_unitlessThresholdIndex 3 (by decide) rfl (by omega) (by omega)
  have hl2 : unitlessThresholdIndex 2 = 3 :=
    eval_unitlessThresholdIndex 4 (by decide) rfl (by omega) (by omega)
  have hl3 : unitlessThresholdIndex 3 = 3 :=
    eval_unitlessThresholdIndex 4 (by decide) rfl (by omega) (by omega)
  have hl4 : unitlessThresholdIndex 4 = 4 :=
    eval_unitlessThresholdIndex 5 (by decide) rfl (by omega) (by omega)
  have hl5 : unitlessThresholdIndex 5 = 4 :=
    eval_unitlessThresholdIndex 5 (by decide) rfl (by omega) (by omega)
  have hl6 : unitlessThresholdIndex 6 = 5 :=
    eval_unitlessThresholdIndex 6 (by decide) rfl (by omega) (by omega)
  have hl7 : unitlessThresholdIndex 7 = 5 :=
    eval_unitlessThresholdIndex 6 (by decide) rfl (by omega) (by omega)
  have hl8 : unitlessThresholdIndex 8 = 5 :=
    eval_unitlessThresholdIndex 6 (by decide) rfl (by omega) (by omega)
  have hl9 : unitlessThresholdIndex 9 = 5 :=
    eval_unitlessThresholdIndex 6 (by decide) rfl (by omega) (by omega)
  have hr : List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  simp [hr, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9]

/-! ### 4. Unconditional Lower Bound $L(d) \le M_k(d)$ and Stabilization to $L(d)$ -/

/-- Unconditional lower bound $L(d) \le M_k(d)$ whenever $\{n : \Delta_k(n) \le d\}$ is finite,
since $\Delta_k(L(d)) \le p(L(d)) - 1 = \psi(L(d)) \le d$. -/
theorem unitlessThresholdIndex_le_lastNearPowerIndex {k d : ℕ}
    (hfin : {n : ℕ | nearestPowerDist k n ≤ d}.Finite) :
    unitlessThresholdIndex d ≤ lastNearPowerIndex k d := by
  refine le_lastNearPowerIndex_of_nearestPowerDist_le hfin ?_
  calc
    nearestPowerDist k (unitlessThresholdIndex d)
        ≤ Fintype.card (unitlessThresholdIndex d).Partition - 1 :=
          nearestPowerDist_le_card_partition_sub_one k (unitlessThresholdIndex d)
    _ = cumulativeUnitlessCount (unitlessThresholdIndex d) :=
          (cumulativeUnitlessCount_eq_card_partition_sub_one _).symm
    _ ≤ d := cumulativeUnitlessCount_unitlessThresholdIndex_le d

/-- **Merca–Ono–Tsai stabilization-to-$L(d)$ conjecture**: for each $d \in \mathbb{N}$, there is a
positive integer $N_d \ge 1$ such that $M_k(d) = L(d)$ for all $k \ge N_d$.

Reference: Mircea Merca, Ken Ono, and Wei-Lun Tsai, *Do perfect powers repel partition numbers?*,
`arXiv:2501.03754v2` (2025). -/
def PowerRepulsionStabilizationToLConjecture : Prop :=
  ∀ d : ℕ, ∃ N_d : ℕ, 1 ≤ N_d ∧ ∀ k : ℕ, N_d ≤ k →
    lastNearPowerIndex k d = unitlessThresholdIndex d

/-- Definitional unfolding of `Papers.arxiv_2501_03754.PowerRepulsionStabilizationToLConjecture`. -/
theorem powerRepulsionStabilizationToLConjecture_def :
    PowerRepulsionStabilizationToLConjecture =
      (∀ d : ℕ, ∃ N_d : ℕ, 1 ≤ N_d ∧ ∀ k : ℕ, N_d ≤ k →
        lastNearPowerIndex k d = unitlessThresholdIndex d) := by
  rfl

/-- Since $L(d) \ge 1$ whereas `sSup` of an unbounded set in $\mathbb{N}$ equals $0$, the equality
$M_k(d) = L(d)$ automatically forces the sublevel set $\{n : \Delta_k(n) \le d\}$ to be finite. -/
theorem finite_of_lastNearPowerIndex_eq_unitlessThresholdIndex {k d : ℕ}
    (h : lastNearPowerIndex k d = unitlessThresholdIndex d) :
    {n : ℕ | nearestPowerDist k n ≤ d}.Finite := by
  have h1 : 1 ≤ unitlessThresholdIndex d := one_le_unitlessThresholdIndex d
  have hbdd : BddAbove {n : ℕ | nearestPowerDist k n ≤ d} := by
    by_contra hnbdd
    have h0 : lastNearPowerIndex k d = 0 := by
      rw [lastNearPowerIndex_def, csSup_of_not_bddAbove hnbdd, csSup_empty]
      rfl
    omega
  obtain ⟨B, hB⟩ := hbdd
  exact (Set.finite_le_nat B).subset hB

/-- Equivalence confirming that `PowerRepulsionStabilizationToLConjecture` carries the same content
with an explicit sublevel-finiteness conjunct. -/
theorem powerRepulsionStabilizationToLConjecture_iff_finite_and_eq :
    PowerRepulsionStabilizationToLConjecture ↔
      ∀ d : ℕ, ∃ N_d : ℕ, 1 ≤ N_d ∧ ∀ k : ℕ, N_d ≤ k →
        {n : ℕ | nearestPowerDist k n ≤ d}.Finite ∧
          lastNearPowerIndex k d = unitlessThresholdIndex d := by
  rw [powerRepulsionStabilizationToLConjecture_def]
  refine forall_congr' fun d ↦ exists_congr fun N_d ↦ and_congr_right fun _ ↦
    forall₂_congr fun k _ ↦ ?_
  exact ⟨fun h ↦ ⟨finite_of_lastNearPowerIndex_eq_unitlessThresholdIndex h, h⟩, And.right⟩

/-- `PowerRepulsionStabilizationToLConjecture` implies `PowerRepulsionStabilizationConjecture` with
limiting value $L_d = L(d)$. -/
theorem PowerRepulsionStabilizationToLConjecture.powerRepulsionStabilizationConjecture
    (h : PowerRepulsionStabilizationToLConjecture) :
    PowerRepulsionStabilizationConjecture := by
  intro d
  obtain ⟨N_d, _, hN⟩ := h d
  refine ⟨unitlessThresholdIndex d, Filter.eventually_atTop.mpr ⟨N_d, fun k hk ↦ ?_⟩⟩
  have heq := hN k hk
  exact ⟨finite_of_lastNearPowerIndex_eq_unitlessThresholdIndex heq, heq⟩

/-- Specializing `PowerRepulsionStabilizationToLConjecture` at $d = 0$ (where $L(0) = 1$) yields an
exponent threshold $N_0 \ge 1$ above which `SunPowerConjectureAt k` holds for every $k \ge N_0$. -/
theorem PowerRepulsionStabilizationToLConjecture.exists_forall_ge_sunPowerConjectureAt
    (h : PowerRepulsionStabilizationToLConjecture) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ k : ℕ, N₀ ≤ k → SunPowerConjectureAt k := by
  obtain ⟨N₀, hN₀, hk⟩ := h 0
  have hl0 : unitlessThresholdIndex 0 = 1 :=
    eval_unitlessThresholdIndex 2 (by decide) rfl
      (by rw [cumulativeUnitlessCount_one])
      (by
        rw [cumulativeUnitlessCount_succ 1, cumulativeUnitlessCount_one, zero_add]
        exact one_le_unitlessCount (by decide))
  refine ⟨N₀, hN₀, fun k hle ↦ ?_⟩
  rw [← lastNearPowerIndex_zero_eq_one_iff, hk k hle, hl0]

end Papers.arxiv_2501_03754

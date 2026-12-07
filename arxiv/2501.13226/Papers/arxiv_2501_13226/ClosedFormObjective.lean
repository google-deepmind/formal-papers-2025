module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Saad Kriouile, Mohamad Assaad, and Touraj Soleymani, "Semantics of Instability in Networked
Control", arXiv:2501.13226 (v2), https://arxiv.org/abs/2501.13226. Original paper copyright (c)
2025 Saad Kriouile, Mohamad Assaad, and Touraj Soleymani, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2501_13226.StationaryDistribution

/-!
# Closed-Form Steady-State Objective (Table I) and Ergodic Convergence

This module formalizes Section III.B.1 (Eqs. (3)–(6) and Eqs. (10)–(18)) and Table I (`F(n_1, n_2)`)
of Kriouile, Assaad, and Soleymani (`arXiv:2501.13226v2`), together with ergodic convergence of
`expectedFiniteAvgCost` and `longRunAvgCost` to `closedFormCost`:

* Closed-form steady-state average AoSI (`steadyStateAoSI_eq`, Eqs. (11)–(13)).
* Closed-form steady-state compressed and uncompressed transmission fractions
  (`steadyStateCompressedFrac_eq`, `steadyStateUncompressedFrac_eq`, Eqs. (14)–(16)).
* Closed-form objective function `closedFormCost` (Table I, Eq. (18)) and its identity
  `steadyStateTotalCost_eq_closedFormCost` (Eq. (10)).
* Ergodic convergence `tendsto_expectedFiniteAvgCost_multiThresholdPolicy` and
  `longRunAvgCost_multiThresholdPolicy` from arbitrary initial state `s₀ : ℕ`.

## Main declarations

* `Papers.arxiv_2501_13226.summable_nat_mul_stationaryDist`,
  `Papers.arxiv_2501_13226.steadyStateAoSI_eq`,
  `Papers.arxiv_2501_13226.steadyStateCompressedFrac_eq`,
  `Papers.arxiv_2501_13226.steadyStateUncompressedFrac_eq`,
  `Papers.arxiv_2501_13226.closedFormCost`,
  `Papers.arxiv_2501_13226.steadyStateTotalCost_eq_closedFormCost`.
* `Papers.arxiv_2501_13226.tendsto_expectedFiniteAvgCost_multiThresholdPolicy`,
  `Papers.arxiv_2501_13226.longRunAvgCost_multiThresholdPolicy`.

## Source correspondence

`arXiv:2501.13226v2` (`main_appendix_conf.tex`), Section III.B.1 (Eqs. (3)–(6), Eqs. (10)–(18))
and Table I (lines 417–503).

## Formalization notes

See `Papers/arxiv_2501_13226/StationaryDistribution.lean` and `README.md`
regarding the Section III.B.1 (line 361) expression `f = (1 - r_0)(1 - ρ)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_13226

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal Topology

/-! ### Closed-Form Steady-State Metrics and Table I Objective `F(n₁, n₂)` -/

private theorem tsum_coe_succ_mul_const_geom {c x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (c * x ^ k)) = c * (1 / (1 - x) ^ 2) := by
  have hrew : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (c * x ^ k)) =
      fun k : ℕ ↦ c * (((k + 1 : ℕ) : ℝ) * x ^ k) := funext fun k ↦ by ring
  rw [hrew, tsum_mul_left, tsum_succ_mul_geom hx₀ hx₁]

private theorem tsum_coe_add_mul_const_geom {c x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) (M : ℕ) :
    (∑' k : ℕ, ((k + M : ℕ) : ℝ) * (c * x ^ k)) =
      c * ((-x * (M : ℝ) + (M : ℝ) + x) / (1 - x) ^ 2) := by
  have hrew : (fun k : ℕ ↦ ((k + M : ℕ) : ℝ) * (c * x ^ k)) =
      fun k : ℕ ↦ c * (((k + M : ℕ) : ℝ) * x ^ k) := funext fun k ↦ by ring
  rw [hrew, tsum_mul_left, tsum_nat_add_mul_geom hx₀ hx₁ M]

/-- Summability of `i ↦ (i : ℝ) * stationaryDist r₀ r₁ ρ p q n₁ n₂ i`. -/
theorem summable_nat_mul_stationaryDist (r₀ : ℝ) {r₁ ρ : ℝ} (p : ℝ) {q : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    Summable (fun i : ℕ ↦ (i : ℝ) * stationaryDist r₀ r₁ ρ p q n₁ n₂ i) := by
  have hc₀ : 0 ≤ dtmcC r₁ ρ q := dtmcC_nonneg hr₁ hρ₀ hρ₁ hq₁
  have hc₁ : dtmcC r₁ ρ q < 1 := dtmcC_lt_one hr₁ hr₁lt hρ₀ hq₀
  rw [← summable_nat_add_iff (n₂ + 1)]
  have hs_add := (summable_succ_mul_geom hc₀ hc₁).add
    ((summable_geometric_of_lt_one hc₀ hc₁).mul_left (n₂ : ℝ))
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
    · exact ((summable_succ_mul_geom hc₀ hc₁).mul_left
        (dtmcF r₀ ρ q * stationaryZeroProb r₀ r₁ ρ p q 0 0)).congr fun k ↦ by
        rw [stationaryDist_of_zero_zero_pos r₀ r₁ ρ p q rfl rfl (by omega),
          Nat.add_sub_cancel]; ring
    · exact (hs_add.mul_left (dtmcE r₀ ρ p * dtmcB r₁ ρ p ^ (n₂ - 1) * dtmcC r₁ ρ q *
        stationaryZeroProb r₀ r₁ ρ p q 0 n₂)).congr fun k ↦ by
        rw [stationaryDist_of_zero_pos_gt r₀ r₁ ρ p q rfl hn₂ (by omega),
          show k + (n₂ + 1) - n₂ = k + 1 by omega, pow_succ]; push_cast; ring
  · exact (hs_add.mul_left (dtmcD r₀ * dtmcA r₁ ^ (n₁ - 1) * dtmcB r₁ ρ p ^ (n₂ - n₁) *
      dtmcC r₁ ρ q * stationaryZeroProb r₀ r₁ ρ p q n₁ n₂)).congr fun k ↦ by
      rw [stationaryDist_of_pos_gt r₀ r₁ ρ p q hn₁ hn (by omega),
        show k + (n₂ + 1) - n₂ = k + 1 by omega, pow_succ]; push_cast; ring

/-- Closed-form steady-state average AoSI `\overline{s^n}` matching Eqs. (11), (12), and (13). -/
theorem steadyStateAoSI_eq {r₀ r₁ ρ p q : ℝ} (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    (∑' i : ℕ, (i : ℝ) * stationaryDist r₀ r₁ ρ p q n₁ n₂ i) =
      let a := dtmcA r₁; let b := dtmcB r₁ ρ p; let c := dtmcC r₁ ρ q
      let d := dtmcD r₀; let e := dtmcE r₀ ρ p; let f := dtmcF r₀ ρ q
      let u₀ := stationaryZeroProb r₀ r₁ ρ p q n₁ n₂
      if 0 < n₁ ∧ 0 < n₂ then
        u₀ * (d * (a ^ (n₁ + 1) * (n₁ : ℝ) - (n₁ : ℝ) * a ^ n₁ - a ^ n₁ + 1) / (1 - a) ^ 2) +
          u₀ * (d * b * a ^ (n₁ - 1) *
            (b ^ (n₂ - n₁) * (b * (n₂ : ℝ) - (n₂ : ℝ) - 1) - b * (n₁ : ℝ) + (n₁ : ℝ) + 1) /
            (1 - b) ^ 2) +
          u₀ * (d * c * b ^ (n₂ - n₁) * a ^ (n₁ - 1) * (-c * (n₂ : ℝ) + (n₂ : ℝ) + 1) /
            (1 - c) ^ 2)
      else if n₁ = 0 ∧ 0 < n₂ then
        u₀ * (e * (b ^ (n₂ + 1) * (n₂ : ℝ) - (n₂ : ℝ) * b ^ n₂ - b ^ n₂ + 1) / (1 - b) ^ 2) +
          u₀ * (e * c * b ^ (n₂ - 1) * (-c * (n₂ : ℝ) + (n₂ : ℝ) + 1) / (1 - c) ^ 2)
      else
        u₀ * (f / (1 - c) ^ 2) := by
  have ha₁ : dtmcA r₁ < 1 := by rw [dtmcA_def]; exact hr₁lt
  have hb₁ : dtmcB r₁ ρ p < 1 := dtmcB_lt_one hr₁ hr₁lt hρ₀ hp₀
  have hc₀ : 0 ≤ dtmcC r₁ ρ q := dtmcC_nonneg hr₁ hρ₀ hρ₁ hq₁
  have hc₁ : dtmcC r₁ ρ q < 1 := dtmcC_lt_one hr₁ hr₁lt hρ₀ hq₀
  rw [← (summable_nat_mul_stationaryDist r₀ p hr₁ hr₁lt hρ₀ hρ₁ hq₀ hq₁ hn).sum_add_tsum_nat_add
    (n₂ + 1)]
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
    · simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul,
        lt_self_iff_false, true_and, and_self, ↓reduceIte]
      have htail : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * stationaryDist r₀ r₁ ρ p q 0 0 (k + 1)) =
          (dtmcF r₀ ρ q * stationaryZeroProb r₀ r₁ ρ p q 0 0) * (1 / (1 - dtmcC r₁ ρ q) ^ 2) := by
        rw [← tsum_coe_succ_mul_const_geom hc₀ hc₁]
        exact tsum_congr fun k ↦ by
          rw [stationaryDist_of_zero_zero_pos r₀ r₁ ρ p q rfl rfl (by omega),
            Nat.add_sub_cancel]; ring
      rw [htail]; ring
    · simp only [Finset.sum_range_succ', Nat.cast_zero, zero_mul, add_zero,
        lt_self_iff_false, false_and, ↓reduceIte, hn₂, and_self]
      have htail :
          (∑' k : ℕ, ((k + (n₂ + 1) : ℕ) : ℝ) * stationaryDist r₀ r₁ ρ p q 0 n₂ (k + (n₂ + 1))) =
            (dtmcE r₀ ρ p * dtmcB r₁ ρ p ^ (n₂ - 1) * dtmcC r₁ ρ q *
              stationaryZeroProb r₀ r₁ ρ p q 0 n₂) *
              ((-dtmcC r₁ ρ q * ((n₂ + 1 : ℕ) : ℝ) + ((n₂ + 1 : ℕ) : ℝ) + dtmcC r₁ ρ q) /
                (1 - dtmcC r₁ ρ q) ^ 2) := by
        rw [← tsum_coe_add_mul_const_geom hc₀ hc₁ (n₂ + 1)]
        exact tsum_congr fun k ↦ by
          rw [stationaryDist_of_zero_pos_gt r₀ r₁ ρ p q rfl hn₂ (by omega),
            show k + (n₂ + 1) - n₂ = k + 1 by omega, pow_succ]; ring
      rw [sum_range_mul_arith_geom (c := dtmcE r₀ ρ p * stationaryZeroProb r₀ r₁ ρ p q 0 n₂)
          hb₁.ne n₂ fun k hk ↦ by
          rw [stationaryDist_of_zero_pos_le r₀ r₁ ρ p q rfl hn₂ (by omega) (by omega),
            Nat.add_sub_cancel]; ring,
        htail]
      push_cast; ring
  · have hn₂ : 0 < n₂ := lt_of_lt_of_le hn₁ hn
    simp only [sum_range_split_three hn, Nat.cast_zero, zero_mul, zero_add,
      hn₁, hn₂, and_self, ↓reduceIte]
    have hs2 : (∑ k ∈ Finset.range (n₂ - n₁),
        ((k + (n₁ + 1) : ℕ) : ℝ) * stationaryDist r₀ r₁ ρ p q n₁ n₂ (k + (n₁ + 1))) =
        dtmcD r₀ * dtmcA r₁ ^ (n₁ - 1) * dtmcB r₁ ρ p * stationaryZeroProb r₀ r₁ ρ p q n₁ n₂ *
          (((dtmcB r₁ ρ p ^ (n₂ - n₁ + 1) * ((n₂ - n₁ : ℕ) : ℝ) -
              ((n₂ - n₁ : ℕ) : ℝ) * dtmcB r₁ ρ p ^ (n₂ - n₁) -
              dtmcB r₁ ρ p ^ (n₂ - n₁) + 1) / (1 - dtmcB r₁ ρ p) ^ 2) +
            (n₁ : ℝ) * ((1 - dtmcB r₁ ρ p ^ (n₂ - n₁)) / (1 - dtmcB r₁ ρ p))) := by
      rw [← arith_geom_finset_sum_eq hb₁.ne, ← geom_finset_sum_eq hb₁.ne, Finset.mul_sum,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < n₂ - n₁ := Finset.mem_range.mp hk
      rw [stationaryDist_of_pos_gt_le r₀ r₁ ρ p q hn₁ (by omega) (by omega),
        show k + (n₁ + 1) - n₁ = k + 1 by omega, pow_succ]; push_cast; ring
    have htail :
        (∑' k : ℕ, ((k + (n₂ + 1) : ℕ) : ℝ) * stationaryDist r₀ r₁ ρ p q n₁ n₂ (k + (n₂ + 1))) =
          (dtmcD r₀ * dtmcA r₁ ^ (n₁ - 1) * dtmcB r₁ ρ p ^ (n₂ - n₁) * dtmcC r₁ ρ q *
            stationaryZeroProb r₀ r₁ ρ p q n₁ n₂) *
            ((-dtmcC r₁ ρ q * ((n₂ + 1 : ℕ) : ℝ) + ((n₂ + 1 : ℕ) : ℝ) + dtmcC r₁ ρ q) /
              (1 - dtmcC r₁ ρ q) ^ 2) := by
      rw [← tsum_coe_add_mul_const_geom hc₀ hc₁ (n₂ + 1)]
      exact tsum_congr fun k ↦ by
        rw [stationaryDist_of_pos_gt r₀ r₁ ρ p q hn₁ hn (by omega),
          show k + (n₂ + 1) - n₂ = k + 1 by omega, pow_succ]; ring
    rw [sum_range_mul_arith_geom (c := dtmcD r₀ * stationaryZeroProb r₀ r₁ ρ p q n₁ n₂)
        ha₁.ne n₁ fun k hk ↦ by
        rw [stationaryDist_of_pos_le r₀ r₁ ρ p q hn₁ hn (by omega) (by omega), Nat.add_sub_cancel]
        ring,
      hs2, htail, Nat.cast_sub hn]
    have hpowb : dtmcB r₁ ρ p ^ (n₂ - n₁ + 1) = dtmcB r₁ ρ p * dtmcB r₁ ρ p ^ (n₂ - n₁) :=
      pow_succ' _ _
    push_cast; rw [hpowb]; field_simp [sub_ne_zero.mpr hb₁.ne']; ring

/-- Closed-form steady-state compressed-transmission fraction `\overline{\delta_1^n}`
matching Eqs. (14), (15), and (16). -/
theorem steadyStateCompressedFrac_eq {r₀ r₁ ρ p q : ℝ} (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1)
    (hρ₀ : 0 ≤ ρ) (hp₀ : 0 ≤ p) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    (∑' i : ℕ, if multiThresholdPolicy n₁ n₂ i = 1 then
        stationaryDist r₀ r₁ ρ p q n₁ n₂ i else 0) =
      let a := dtmcA r₁; let b := dtmcB r₁ ρ p; let d := dtmcD r₀; let e := dtmcE r₀ ρ p
      let u₀ := stationaryZeroProb r₀ r₁ ρ p q n₁ n₂
      if 0 < n₁ ∧ 0 < n₂ then u₀ * d * a ^ (n₁ - 1) * ((1 - b ^ (n₂ - n₁)) / (1 - b))
      else if n₁ = 0 ∧ 0 < n₂ then u₀ * (1 + e * ((1 - b ^ (n₂ - 1)) / (1 - b)))
      else 0 := by
  have hb₁ : dtmcB r₁ ρ p < 1 := dtmcB_lt_one hr₁ hr₁lt hρ₀ hp₀
  rw [tsum_eq_sum fun i hi ↦ by
    rw [multiThresholdPolicy_of_ge n₁ n₂ hn (not_lt.mp (Finset.mem_range.not.mp hi))]; simp]
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
    · simp
    · simp only [lt_self_iff_false, false_and, ↓reduceIte, hn₂, and_self]
      have hsum1 :
          (∑ i ∈ Finset.range n₂,
            if multiThresholdPolicy 0 n₂ i = 1 then stationaryDist r₀ r₁ ρ p q 0 n₂ i else 0) =
          ∑ i ∈ Finset.range n₂, stationaryDist r₀ r₁ ρ p q 0 n₂ i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [multiThresholdPolicy_of_ge_of_lt 0 n₂ (Nat.zero_le _) (Finset.mem_range.mp hi)]
        simp
      rw [hsum1]
      have hpos : n₂ = (n₂ - 1) + 1 := (Nat.sub_add_cancel hn₂).symm
      have hsum_succ : ∀ g : ℕ → ℝ,
          (∑ i ∈ Finset.range n₂, g i) = (∑ k ∈ Finset.range (n₂ - 1), g (k + 1)) + g 0 := by
        intro g; conv_lhs => rw [hpos]
        rw [Finset.sum_range_succ']
      rw [hsum_succ, stationaryDist_zero]
      rw [sum_range_mul_geom (c := dtmcE r₀ ρ p * stationaryZeroProb r₀ r₁ ρ p q 0 n₂)
          hb₁.ne (n₂ - 1) fun k hk ↦ by
          rw [stationaryDist_of_zero_pos_le r₀ r₁ ρ p q rfl hn₂ (by omega) (by omega),
            Nat.add_sub_cancel]; ring]; ring
  · have hn₂ : 0 < n₂ := lt_of_lt_of_le hn₁ hn
    simp only [hn₁, hn₂, and_self, ↓reduceIte]
    have hsplit : n₂ = n₁ + (n₂ - n₁) := (Nat.add_sub_of_le hn).symm
    have hsum_split : ∀ g : ℕ → ℝ,
        (∑ i ∈ Finset.range n₂, g i) =
          (∑ i ∈ Finset.range n₁, g i) + ∑ k ∈ Finset.range (n₂ - n₁), g (n₁ + k) := by
      intro g; conv_lhs => rw [hsplit]
      rw [Finset.sum_range_add]
    rw [hsum_split, Finset.sum_eq_zero (fun i hi ↦ by
      rw [multiThresholdPolicy_of_lt n₁ n₂ (Finset.mem_range.mp hi)]; simp), zero_add]
    have hrange :
        (∑ k ∈ Finset.range (n₂ - n₁),
          if multiThresholdPolicy n₁ n₂ (n₁ + k) = 1 then
            stationaryDist r₀ r₁ ρ p q n₁ n₂ (n₁ + k) else 0) =
        ∑ k ∈ Finset.range (n₂ - n₁), stationaryDist r₀ r₁ ρ p q n₁ n₂ (n₁ + k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : n₁ + k < n₂ := by have := Finset.mem_range.mp hk; omega
      rw [multiThresholdPolicy_of_ge_of_lt n₁ n₂ (Nat.le_add_right n₁ k) hk']; simp
    rw [hrange]
    rcases eq_or_lt_of_le hn with rfl | hlt
    · simp
    · have hpos : n₂ - n₁ = (n₂ - n₁ - 1) + 1 := by omega
      have hsum_succ2 : ∀ g : ℕ → ℝ,
          (∑ k ∈ Finset.range (n₂ - n₁), g k) =
            (∑ k ∈ Finset.range (n₂ - n₁ - 1), g (k + 1)) + g 0 := by
        intro g; conv_lhs => rw [hpos]
        rw [Finset.sum_range_succ']
      rw [hsum_succ2, add_zero]
      rw [stationaryDist_of_pos_le r₀ r₁ ρ p q hn₁ hlt.le hn₁ le_rfl,
        sum_range_mul_geom (c := dtmcD r₀ * dtmcA r₁ ^ (n₁ - 1) * dtmcB r₁ ρ p *
          stationaryZeroProb r₀ r₁ ρ p q n₁ n₂) hb₁.ne (n₂ - n₁ - 1) fun k hk ↦ by
          rw [stationaryDist_of_pos_gt_le r₀ r₁ ρ p q hn₁ (by omega) (by omega),
            show n₁ + (k + 1) - n₁ = k + 1 by omega, pow_succ]; ring]
      have hbpow : dtmcB r₁ ρ p ^ (n₂ - n₁) = dtmcB r₁ ρ p * dtmcB r₁ ρ p ^ (n₂ - n₁ - 1) := by
        conv_lhs => rw [hpos, pow_succ']
      field_simp [sub_ne_zero.mpr hb₁.ne']; rw [hbpow]; ring

/-- Closed-form steady-state uncompressed-transmission fraction `\overline{\delta_2^n}`
matching Eqs. (14), (15), and (16). -/
theorem steadyStateUncompressedFrac_eq {r₀ r₁ ρ p q : ℝ} (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁)
    (hr₁lt : r₁ < 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    (∑' i : ℕ, if multiThresholdPolicy n₁ n₂ i = 2 then
        stationaryDist r₀ r₁ ρ p q n₁ n₂ i else 0) =
      let a := dtmcA r₁; let b := dtmcB r₁ ρ p; let c := dtmcC r₁ ρ q
      let d := dtmcD r₀; let e := dtmcE r₀ ρ p
      let u₀ := stationaryZeroProb r₀ r₁ ρ p q n₁ n₂
      if 0 < n₁ ∧ 0 < n₂ then u₀ * d * a ^ (n₁ - 1) * b ^ (n₂ - n₁) * (1 / (1 - c))
      else if n₁ = 0 ∧ 0 < n₂ then u₀ * e * b ^ (n₂ - 1) * (1 / (1 - c))
      else 1 := by
  have hc₀ : 0 ≤ dtmcC r₁ ρ q := dtmcC_nonneg hr₁ hρ₀ hρ₁ hq₁
  have hc₁ : dtmcC r₁ ρ q < 1 := dtmcC_lt_one hr₁ hr₁lt hρ₀ hq₀
  let f : ℕ → ℝ := fun i ↦
    if multiThresholdPolicy n₁ n₂ i = 2 then stationaryDist r₀ r₁ ρ p q n₁ n₂ i else 0
  have hsum : Summable f :=
    (summable_stationaryDist r₀ p hr₁ hr₁lt hρ₀ hρ₁ hq₀ hq₁ hn).of_nonneg_of_le
      (fun i ↦ by dsimp only [f]; split_ifs <;>
        simp [stationaryDist_nonneg hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁])
      (fun i ↦ by dsimp only [f]; split_ifs <;>
        simp [stationaryDist_nonneg hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁])
  have htail_eq : (∑' k : ℕ, f (k + n₂)) =
      ∑' k : ℕ, stationaryDist r₀ r₁ ρ p q n₁ n₂ (k + n₂) :=
    tsum_congr fun k ↦ by
      simp [f, multiThresholdPolicy_of_ge n₁ n₂ hn (s := k + n₂) (by omega)]
  change ∑' i, f i = _
  rw [← hsum.sum_add_tsum_nat_add n₂, Finset.sum_eq_zero fun i hi ↦ by
    have hilt : i < n₂ := Finset.mem_range.mp hi
    by_cases hi1 : i < n₁
    · simp [f, multiThresholdPolicy_of_lt n₁ n₂ hi1]
    · simp [f, multiThresholdPolicy_of_ge_of_lt n₁ n₂ (not_lt.mp hi1) hilt], zero_add, htail_eq]
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
    · simp only [lt_self_iff_false, true_and, and_self, ↓reduceIte, Nat.add_zero]
      exact tsum_stationaryDist hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ le_rfl
    · simp only [lt_self_iff_false, false_and, ↓reduceIte, hn₂, and_self]
      refine tsum_mul_geom hc₀ hc₁ fun k ↦ ?_
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [Nat.zero_add,
          stationaryDist_of_zero_pos_le r₀ r₁ ρ p q rfl hn₂ hn₂ le_rfl,
          pow_zero, mul_one]; ring
      · rw [stationaryDist_of_zero_pos_gt r₀ r₁ ρ p q rfl hn₂ (by omega),
          Nat.add_sub_cancel]; ring
  · have hn₂ : 0 < n₂ := lt_of_lt_of_le hn₁ hn
    simp only [hn₁, hn₂, and_self, ↓reduceIte]
    refine tsum_mul_geom hc₀ hc₁ fun k ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Nat.zero_add]
      rcases eq_or_lt_of_le hn with rfl | hlt
      · rw [stationaryDist_of_pos_le r₀ r₁ ρ p q hn₁ le_rfl hn₁ le_rfl,
          Nat.sub_self, pow_zero, pow_zero, mul_one, mul_one]; ring
      · rw [stationaryDist_of_pos_gt_le r₀ r₁ ρ p q hn₁ hlt le_rfl,
          pow_zero, mul_one]; ring
    · rw [stationaryDist_of_pos_gt r₀ r₁ ρ p q hn₁ hn (by omega),
        Nat.add_sub_cancel]; ring

/-- Closed-form steady-state objective function `F(n₁, n₂)` from Table I
(Eq. (18), lines 483–498 of `main_appendix_conf.tex`). -/
@[nolint defsWithUnderscore]
def closedFormCost (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  let a := dtmcA r₁; let b := dtmcB r₁ ρ p; let c := dtmcC r₁ ρ q
  let d := dtmcD r₀; let e := dtmcE r₀ ρ p; let f := dtmcF r₀ ρ q
  if 0 < n₁ ∧ 0 < n₂ then
    (1 / ((1 - a + d) * (1 - c) * (1 - b) + (1 - c) * (b - a) * d * a ^ (n₁ - 1) +
      d * (1 - a) * (c - b) * b ^ (n₂ - n₁) * a ^ (n₁ - 1))) *
      ((1 - b) * (1 - c) * d * (a ^ (n₁ + 1) * (n₁ : ℝ) - (n₁ : ℝ) * a ^ n₁ - a ^ n₁ + 1) /
        (1 - a) +
      d * b * (1 - a) * (1 - c) * a ^ (n₁ - 1) *
        (b ^ (n₂ - n₁) * (b * (n₂ : ℝ) - (n₂ : ℝ) - 1) - b * (n₁ : ℝ) + (n₁ : ℝ) + 1) /
        (1 - b) +
      d * c * (1 - a) * (1 - b) * b ^ (n₂ - n₁) * a ^ (n₁ - 1) *
        (-c * (n₂ : ℝ) + (n₂ : ℝ) + 1) / (1 - c) +
      lam₁ * d * (1 - a) * (1 - c) * a ^ (n₁ - 1) * (1 - b ^ (n₂ - n₁)) +
      lam₂ * d * a ^ (n₁ - 1) * (1 - a) * (1 - b) * b ^ (n₂ - n₁))
  else if n₁ = 0 ∧ 0 < n₂ then
    (1 / ((1 - b + e) * (1 - c) + (c - b) * e * b ^ (n₂ - 1))) *
      ((1 - c) * e * (b ^ (n₂ + 1) * (n₂ : ℝ) - (n₂ : ℝ) * b ^ n₂ - b ^ n₂ + 1) / (1 - b) +
      (1 - b) * e * c * b ^ (n₂ - 1) * (-c * (n₂ : ℝ) + (n₂ : ℝ) + 1) / (1 - c) +
      lam₁ * ((1 - b) * (1 - c) + e * (1 - c) * (1 - b ^ (n₂ - 1))) +
      lam₂ * (1 - b) * e * b ^ (n₂ - 1))
  else
    f / ((1 - c + f) * (1 - c)) + lam₂

theorem closedFormCost_def (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (n₁ n₂ : ℕ) :
    closedFormCost r₀ r₁ ρ p q lam₁ lam₂ n₁ n₂ =
      let a := dtmcA r₁; let b := dtmcB r₁ ρ p; let c := dtmcC r₁ ρ q
      let d := dtmcD r₀; let e := dtmcE r₀ ρ p; let f := dtmcF r₀ ρ q
      if 0 < n₁ ∧ 0 < n₂ then
        (1 / ((1 - a + d) * (1 - c) * (1 - b) + (1 - c) * (b - a) * d * a ^ (n₁ - 1) +
          d * (1 - a) * (c - b) * b ^ (n₂ - n₁) * a ^ (n₁ - 1))) *
          ((1 - b) * (1 - c) * d * (a ^ (n₁ + 1) * (n₁ : ℝ) - (n₁ : ℝ) * a ^ n₁ - a ^ n₁ + 1) /
            (1 - a) +
          d * b * (1 - a) * (1 - c) * a ^ (n₁ - 1) *
            (b ^ (n₂ - n₁) * (b * (n₂ : ℝ) - (n₂ : ℝ) - 1) - b * (n₁ : ℝ) + (n₁ : ℝ) + 1) /
            (1 - b) +
          d * c * (1 - a) * (1 - b) * b ^ (n₂ - n₁) * a ^ (n₁ - 1) *
            (-c * (n₂ : ℝ) + (n₂ : ℝ) + 1) / (1 - c) +
          lam₁ * d * (1 - a) * (1 - c) * a ^ (n₁ - 1) * (1 - b ^ (n₂ - n₁)) +
          lam₂ * d * a ^ (n₁ - 1) * (1 - a) * (1 - b) * b ^ (n₂ - n₁))
      else if n₁ = 0 ∧ 0 < n₂ then
        (1 / ((1 - b + e) * (1 - c) + (c - b) * e * b ^ (n₂ - 1))) *
          ((1 - c) * e * (b ^ (n₂ + 1) * (n₂ : ℝ) - (n₂ : ℝ) * b ^ n₂ - b ^ n₂ + 1) / (1 - b) +
          (1 - b) * e * c * b ^ (n₂ - 1) * (-c * (n₂ : ℝ) + (n₂ : ℝ) + 1) / (1 - c) +
          lam₁ * ((1 - b) * (1 - c) + e * (1 - c) * (1 - b ^ (n₂ - 1))) +
          lam₂ * (1 - b) * e * b ^ (n₂ - 1))
      else
        f / ((1 - c + f) * (1 - c)) + lam₂ := by
  unfold closedFormCost; rfl

/-- Exact equality between the stationary expected stage cost
`∑' i, aosiStageCost lam₁ lam₂ i (multiThresholdPolicy n₁ n₂ i) * stationaryDist ... i` and
Table I's `closedFormCost` (Eq. (10), Table I, and Eq. (18)). -/
theorem steadyStateTotalCost_eq_closedFormCost {r₀ r₁ ρ p q : ℝ} (lam₁ lam₂ : ℝ)
    (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    (∑' i : ℕ, aosiStageCost lam₁ lam₂ i (multiThresholdPolicy n₁ n₂ i) *
        stationaryDist r₀ r₁ ρ p q n₁ n₂ i) =
      closedFormCost r₀ r₁ ρ p q lam₁ lam₂ n₁ n₂ := by
  let u := stationaryDist r₀ r₁ ρ p q n₁ n₂; let σ := multiThresholdPolicy n₁ n₂
  have hsu : Summable u := summable_stationaryDist r₀ p hr₁ hr₁lt hρ₀ hρ₁ hq₀ hq₁ hn
  have hsiu : Summable (fun i : ℕ ↦ (i : ℝ) * u i) :=
    summable_nat_mul_stationaryDist r₀ p hr₁ hr₁lt hρ₀ hρ₁ hq₀ hq₁ hn
  have hu_nn : ∀ i, 0 ≤ u i :=
    stationaryDist_nonneg hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂
  have hs1 : Summable (fun i : ℕ ↦ if σ i = 1 then u i else 0) :=
    hsu.of_nonneg_of_le (fun i ↦ by split_ifs <;> simp [hu_nn i])
      (fun i ↦ by split_ifs <;> simp [hu_nn i])
  have hs2 : Summable (fun i : ℕ ↦ if σ i = 2 then u i else 0) :=
    hsu.of_nonneg_of_le (fun i ↦ by split_ifs <;> simp [hu_nn i])
      (fun i ↦ by split_ifs <;> simp [hu_nn i])
  have hdecomp :
      (fun i : ℕ ↦ aosiStageCost lam₁ lam₂ i (σ i) * u i) =
      fun i : ℕ ↦ (i : ℝ) * u i +
        (lam₁ * (if σ i = 1 then u i else 0) + lam₂ * (if σ i = 2 then u i else 0)) := by
    funext i; rw [aosiStageCost_apply, actionEnergy_eq_ite_add]; split_ifs <;> ring
  rw [hdecomp, hsiu.tsum_add ((hs1.mul_left lam₁).add (hs2.mul_left lam₂)),
    (hs1.mul_left lam₁).tsum_add (hs2.mul_left lam₂), tsum_mul_left, tsum_mul_left,
    steadyStateAoSI_eq hr₁ hr₁lt hρ₀ hρ₁ hp₀ hq₀ hq₁ hn,
    steadyStateCompressedFrac_eq hr₁ hr₁lt hρ₀ hp₀ hn,
    steadyStateUncompressedFrac_eq hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hn,
    closedFormCost_def]
  have ha₁ : 1 - dtmcA r₁ ≠ 0 := by rw [dtmcA_def]; exact sub_ne_zero.mpr hr₁lt.ne'
  have hb₀ : 0 ≤ dtmcB r₁ ρ p := dtmcB_nonneg hr₁ hρ₀ hρ₁ hp₁
  have hb₁_lt : dtmcB r₁ ρ p < 1 := dtmcB_lt_one hr₁ hr₁lt hρ₀ hp₀
  have hb₁ : 1 - dtmcB r₁ ρ p ≠ 0 := sub_ne_zero.mpr hb₁_lt.ne'
  have hc₀ : 0 ≤ dtmcC r₁ ρ q := dtmcC_nonneg hr₁ hρ₀ hρ₁ hq₁
  have hc₁_lt : dtmcC r₁ ρ q < 1 := dtmcC_lt_one hr₁ hr₁lt hρ₀ hq₀
  have hc₁ : 1 - dtmcC r₁ ρ q ≠ 0 := sub_ne_zero.mpr hc₁_lt.ne'
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
    · simp only [lt_self_iff_false, true_and, and_self, ↓reduceIte,
        stationaryZeroProb_of_zero_zero r₀ r₁ ρ p q rfl rfl]
      have hf₀ : 0 ≤ dtmcF r₀ ρ q := dtmcF_nonneg hr₀₁ hρ₀ hρ₁ hq₁
      have h1c : 0 < 1 - dtmcC r₁ ρ q := sub_pos.mpr hc₁_lt
      field_simp [hc₁, show 1 - dtmcC r₁ ρ q + dtmcF r₀ ρ q ≠ 0 by linarith]; ring
    · simp only [lt_self_iff_false, false_and, ↓reduceIte, hn₂, and_self,
        stationaryZeroProb_of_zero_pos r₀ r₁ ρ p q rfl hn₂]
      have hbpow : dtmcB r₁ ρ p ^ n₂ = dtmcB r₁ ρ p * dtmcB r₁ ρ p ^ (n₂ - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn₂, pow_succ']
      field_simp [hb₁, hc₁,
        (denom_case2_pos hb₀ hb₁_lt hc₀ hc₁_lt (dtmcE_nonneg hr₀₁ hρ₀ hρ₁ hp₁) hn₂).ne']
      rw [hbpow]; ring
  · have hn₂ : 0 < n₂ := lt_of_lt_of_le hn₁ hn
    simp only [hn₁, hn₂, and_self, ↓reduceIte, stationaryZeroProb_of_pos r₀ r₁ ρ p q hn₁ hn₂]
    field_simp [ha₁, hb₁, hc₁,
      (denom_case1_pos hr₁ hr₁lt hb₀ hb₁_lt hc₀ hc₁_lt (dtmcD_nonneg hr₀₁) hn₁ n₂).ne']
    ring

/-! ### Ergodic Convergence of `expectedFiniteAvgCost` and `longRunAvgCost` -/

private theorem abs_actionEnergy_le (lam₁ lam₂ : ℝ) (δ : Fin 3) :
    |actionEnergy lam₁ lam₂ δ| ≤ |lam₁| + |lam₂| := by
  fin_cases δ <;> simp; linarith [abs_nonneg lam₁, abs_nonneg lam₂]

private def expectedStageCost (r₀ r₁ ρ p q lam₁ lam₂ : ℝ) (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1)
    (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (n₁ n₂ s₀ t : ℕ) : ℝ :=
  ∫ ω, aosiStageCost lam₁ lam₂ (ω t) (multiThresholdPolicy n₁ n₂ (ω t))
    ∂(aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀
      (stationaryCausalPolicy (multiThresholdPolicy n₁ n₂)))

private theorem aosiTrajLaw_stationaryCausalPolicy_map_eval {r₀ r₁ ρ p q : ℝ} {hr₀ : 0 ≤ r₀}
    {hr₀₁ : r₀ ≤ 1} {hr₁ : 0 ≤ r₁} {hr₁₁ : r₁ ≤ 1} {hρ₀ : 0 ≤ ρ} {hρ₁ : ρ ≤ 1}
    {hp₀ : 0 ≤ p} {hp₁ : p ≤ 1} {hq₀ : 0 ≤ q} {hq₁ : q ≤ 1} (σ : ℕ → Fin 3) (s₀ t : ℕ) :
    (aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀
        (stationaryCausalPolicy σ)).map (fun ω ↦ ω t) =
      ((aosiPolicyKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ σ) ^ t) s₀ := by
  rw [aosiTrajLaw_stationaryCausalPolicy_eq_markovChainLaw, Measure.markovChainLaw_map_eval]
  exact Measure.dirac_bind
    (aosiPolicyKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ σ ^ t).measurable s₀

private theorem expectedStageCost_succ {r₀ r₁ ρ p q : ℝ} (lam₁ lam₂ : ℝ) (hr₀ : 0 ≤ r₀)
    (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (n₁ n₂ s₀ t : ℕ) :
    expectedStageCost r₀ r₁ ρ p q lam₁ lam₂
        hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ s₀ (t + 1) =
      aosiIncrementProb r₀ r₁ ρ p q s₀ (multiThresholdPolicy n₁ n₂ s₀) *
        expectedStageCost r₀ r₁ ρ p q lam₁ lam₂
          hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ (s₀ + 1) t +
      aosiResetProb r₀ r₁ ρ p q s₀ (multiThresholdPolicy n₁ n₂ s₀) *
        expectedStageCost r₀ r₁ ρ p q lam₁ lam₂
          hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ 0 t := by
  let σ := multiThresholdPolicy n₁ n₂
  let κ := aosiPolicyKernel r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ σ
  let g : ℕ → ℝ := fun s ↦ aosiStageCost lam₁ lam₂ s (σ s)
  have hint_pow : ∀ s, Integrable g ((κ ^ t) s) := fun s ↦ by
    rw [← aosiTrajLaw_stationaryCausalPolicy_map_eval σ s t,
      integrable_map_measure (measurable_of_countable g).aestronglyMeasurable
        (measurable_pi_apply t).aemeasurable]
    exact integrable_eval_aosiTrajLaw s (stationaryCausalPolicy σ) g t
  have heq_pow : ∀ s k, expectedStageCost r₀ r₁ ρ p q lam₁ lam₂
      hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ s k = ∫ x, g x ∂((κ ^ k) s) := fun s k ↦ by
    unfold expectedStageCost
    rw [← aosiTrajLaw_stationaryCausalPolicy_map_eval σ s k,
      integral_map (measurable_pi_apply k).aemeasurable
        (measurable_of_countable g).aestronglyMeasurable]
  have hpow : (κ ^ (t + 1)) s₀ =
      ENNReal.ofReal (aosiIncrementProb r₀ r₁ ρ p q s₀ (σ s₀)) • ((κ ^ t) (s₀ + 1)) +
        ENNReal.ofReal (aosiResetProb r₀ r₁ ρ p q s₀ (σ s₀)) • ((κ ^ t) 0) := by
    rw [Kernel.pow_add, pow_one, Kernel.comp_apply, aosiPolicyKernel_apply,
      aosiStepPMF_toMeasure_eq]
    ext A hA
    rw [Measure.bind_apply hA (κ ^ t).aemeasurable, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac' _ ((κ ^ t).measurable_coe hA),
      lintegral_dirac' _ ((κ ^ t).measurable_coe hA)]; simp
  rw [heq_pow s₀ (t + 1), heq_pow (s₀ + 1) t, heq_pow 0 t, hpow,
    integral_add_measure ((hint_pow (s₀ + 1)).smul_measure ENNReal.ofReal_ne_top)
      ((hint_pow 0).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (aosiIncrementProb_nonneg hr₀₁ hr₁ hρ₀ hρ₁ hp₁ hq₁ _ _),
    ENNReal.toReal_ofReal (aosiResetProb_nonneg hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hp₀ hq₀ _ _)]

private theorem abs_expectedStageCost_le {r₀ r₁ ρ p q : ℝ} (lam₁ lam₂ : ℝ) (hr₀ : 0 ≤ r₀)
    (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1) (hsum : 1 ≤ r₀ + r₁) (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (n₁ n₂ s₀ t : ℕ) :
    |expectedStageCost r₀ r₁ ρ p q lam₁ lam₂
        hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ s₀ t| ≤
      (s₀ : ℝ) + r₁ / (1 - r₁) + (|lam₁| + |lam₂|) := by
  let σ := multiThresholdPolicy n₁ n₂
  let μ := aosiTrajLaw r₀ r₁ ρ p q hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀
    (stationaryCausalPolicy σ)
  have hpt : ∀ ω : ℕ → ℕ,
      ‖aosiStageCost lam₁ lam₂ (ω t) (σ (ω t))‖ ≤ (ω t : ℝ) + (|lam₁| + |lam₂|) := fun ω ↦ by
    rw [Real.norm_eq_abs, aosiStageCost_apply]
    exact (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact add_le_add le_rfl (abs_actionEnergy_le lam₁ lam₂ _))
  have hint := (integrable_eval_aosiTrajLaw s₀ (stationaryCausalPolicy σ)
    (fun n ↦ (n : ℝ)) t).add (integrable_const (μ := μ) (|lam₁| + |lam₂|))
  unfold expectedStageCost; rw [← Real.norm_eq_abs]
  calc
    ‖∫ ω, aosiStageCost lam₁ lam₂ (ω t) (σ (ω t)) ∂μ‖ ≤
        ∫ ω, ‖aosiStageCost lam₁ lam₂ (ω t) (σ (ω t))‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ((ω t : ℝ) + (|lam₁| + |lam₂|)) ∂μ := integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint (Filter.Eventually.of_forall hpt)
    _ = (∫ ω, (ω t : ℝ) ∂μ) + (|lam₁| + |lam₂|) := by
        rw [integral_add (integrable_eval_aosiTrajLaw s₀ (stationaryCausalPolicy σ)
          (fun n ↦ (n : ℝ)) t) (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ (s₀ : ℝ) + r₁ / (1 - r₁) + (|lam₁| + |lam₂|) :=
        add_le_add (integral_state_le_aosiTrajLaw hsum hr₁lt s₀ _ t) le_rfl

private theorem expectedFiniteAvgCost_multiThreshold_eq_sum {r₀ r₁ ρ p q : ℝ} (lam₁ lam₂ : ℝ)
    (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (n₁ n₂ s₀ T : ℕ) :
    expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂
        hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀
        (stationaryCausalPolicy (multiThresholdPolicy n₁ n₂)) T =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        expectedStageCost r₀ r₁ ρ p q lam₁ lam₂
          hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ s₀ t := by
  rw [expectedFiniteAvgCost_eq_sum_integral]
  exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ by
    simp only [stationaryCausalPolicy_apply]; rfl)

private theorem abs_expectedFiniteAvgCost_le {r₀ r₁ ρ p q : ℝ} (lam₁ lam₂ : ℝ) (hr₀ : 0 ≤ r₀)
    (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1) (hsum : 1 ≤ r₀ + r₁) (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (n₁ n₂ s₀ : ℕ) {T : ℕ} (hT : 0 < T) :
    |expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂
        hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀
        (stationaryCausalPolicy (multiThresholdPolicy n₁ n₂)) T| ≤
      (s₀ : ℝ) + r₁ / (1 - r₁) + (|lam₁| + |lam₂|) := by
  let B := (s₀ : ℝ) + r₁ / (1 - r₁) + (|lam₁| + |lam₂|)
  rw [expectedFiniteAvgCost_multiThreshold_eq_sum, abs_mul,
    abs_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg T))]
  have hsum_le : |∑ t ∈ Finset.range T,
      expectedStageCost r₀ r₁ ρ p q lam₁ lam₂
        hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ s₀ t| ≤ (T : ℝ) * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ ↦
      abs_expectedStageCost_le lam₁ lam₂
        hr₀ hr₀₁ hr₁ hr₁lt hsum hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ s₀ t).trans_eq
      (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, B]))
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  exact (mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hTpos.le)).trans_eq
    (by rw [← mul_assoc, one_div_mul_cancel hTpos.ne', one_mul])

private theorem summable_stationaryDist_mul_expectedStageCost {r₀ r₁ ρ p q : ℝ} (lam₁ lam₂ : ℝ)
    (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1) (hsum : 1 ≤ r₀ + r₁)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (t : ℕ) :
    Summable (fun s₀ : ℕ ↦ stationaryDist r₀ r₁ ρ p q n₁ n₂ s₀ *
      expectedStageCost r₀ r₁ ρ p q lam₁ lam₂
        hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ s₀ t) := by
  have hsu := summable_stationaryDist r₀ p hr₁ hr₁lt hρ₀ hρ₁ hq₀ hq₁ hn
  have hsiu := summable_nat_mul_stationaryDist r₀ p hr₁ hr₁lt hρ₀ hρ₁ hq₀ hq₁ hn
  have hu_nn := stationaryDist_nonneg hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂
  refine Summable.of_norm_bounded
    (hsiu.add (hsu.mul_left (r₁ / (1 - r₁) + (|lam₁| + |lam₂|)))) fun s₀ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu_nn s₀)]
  exact (mul_le_mul_of_nonneg_left (abs_expectedStageCost_le lam₁ lam₂
    hr₀ hr₀₁ hr₁ hr₁lt hsum hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ s₀ t) (hu_nn s₀)).trans_eq (by ring)

private theorem tsum_stationaryDist_mul_expectedStageCost {r₀ r₁ ρ p q : ℝ} (lam₁ lam₂ : ℝ)
    (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1) (hsum : 1 ≤ r₀ + r₁)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (t : ℕ) :
    (∑' s₀ : ℕ, stationaryDist r₀ r₁ ρ p q n₁ n₂ s₀ *
        expectedStageCost r₀ r₁ ρ p q lam₁ lam₂
          hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ s₀ t) =
      closedFormCost r₀ r₁ ρ p q lam₁ lam₂ n₁ n₂ := by
  let u := stationaryDist r₀ r₁ ρ p q n₁ n₂; let σ := multiThresholdPolicy n₁ n₂
  let g_t := expectedStageCost r₀ r₁ ρ p q lam₁ lam₂
    hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂
  have hsu := summable_stationaryDist r₀ p hr₁ hr₁lt hρ₀ hρ₁ hq₀ hq₁ hn
  have hu_nn := stationaryDist_nonneg hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂
  have hsumm_t := summable_stationaryDist_mul_expectedStageCost lam₁ lam₂
    hr₀ hr₀₁ hr₁ hr₁lt hsum hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hn
  induction t with
  | zero =>
    have h0 : (fun s₀ : ℕ ↦ u s₀ * g_t s₀ 0) =
        fun s₀ : ℕ ↦ aosiStageCost lam₁ lam₂ s₀ (σ s₀) * u s₀ := funext fun s₀ ↦ by
      simp only [g_t, expectedStageCost]
      rw [integral_eval_zero_aosiTrajLaw s₀ _ (fun s ↦ aosiStageCost lam₁ lam₂ s (σ s)), mul_comm]
    rw [h0]
    exact steadyStateTotalCost_eq_closedFormCost lam₁ lam₂ hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hn
  | succ t ih =>
    have hsplit : (fun s₀ : ℕ ↦ u s₀ * g_t s₀ (t + 1)) =
        fun s₀ : ℕ ↦ u (s₀ + 1) * g_t (s₀ + 1) t +
          (aosiResetProb r₀ r₁ ρ p q s₀ (σ s₀) * u s₀) * g_t 0 t := funext fun s₀ ↦ by
      dsimp only [g_t]
      rw [expectedStageCost_succ, mul_add, ← mul_assoc, mul_comm (u s₀),
        stationaryDist_succ_eq r₀ r₁ ρ p q hn s₀, ← mul_assoc, mul_comm (u s₀)]
    have hs_res : Summable (fun s₀ : ℕ ↦ (aosiResetProb r₀ r₁ ρ p q s₀ (σ s₀) * u s₀) * g_t 0 t) :=
      (hsu.of_nonneg_of_le
        (fun s₀ ↦ mul_nonneg
          (aosiResetProb_nonneg hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hp₀ hq₀ _ _) (hu_nn s₀))
        (fun s₀ ↦ mul_le_of_le_one_left (hu_nn s₀)
          (aosiResetProb_le_one hr₀₁ hr₁ hρ₀ hρ₁ hp₁ hq₁ _ _))).mul_right _
    have hbal0 : (∑' s₀ : ℕ, aosiResetProb r₀ r₁ ρ p q s₀ (σ s₀) * u s₀) = u 0 := by
      simpa only [aosiTransProb_zero] using
        (stationaryDist_balance hr₁ hr₁lt hρ₀ hρ₁ hq₀ hq₁ hn 0).symm
    rw [hsplit, ((summable_nat_add_iff 1).mpr (hsumm_t t)).tsum_add hs_res, tsum_mul_right,
      hbal0, add_comm, ← (hsumm_t t).tsum_eq_zero_add]
    exact ih

private def noResetProd (r₀ r₁ ρ p q : ℝ) (n₁ n₂ s₀ t : ℕ) : ℝ :=
  ∏ k ∈ Finset.range t,
    aosiIncrementProb r₀ r₁ ρ p q (s₀ + k) (multiThresholdPolicy n₁ n₂ (s₀ + k))

private def firstResetProb (r₀ r₁ ρ p q : ℝ) (n₁ n₂ s₀ m : ℕ) : ℝ :=
  noResetProd r₀ r₁ ρ p q n₁ n₂ s₀ m *
    aosiResetProb r₀ r₁ ρ p q (s₀ + m) (multiThresholdPolicy n₁ n₂ (s₀ + m))

private theorem noResetProd_nonneg {r₀ r₁ ρ p q : ℝ} (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₁ : p ≤ 1) (hq₁ : q ≤ 1) (n₁ n₂ s₀ t : ℕ) :
    0 ≤ noResetProd r₀ r₁ ρ p q n₁ n₂ s₀ t :=
  Finset.prod_nonneg fun _ _ ↦ aosiIncrementProb_nonneg hr₀₁ hr₁ hρ₀ hρ₁ hp₁ hq₁ _ _

private theorem noResetProd_le_pow {r₀ r₁ ρ p q : ℝ} (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁)
    (hsum : 1 ≤ r₀ + r₁) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (n₁ n₂ s₀ t : ℕ) :
    noResetProd r₀ r₁ ρ p q n₁ n₂ s₀ t ≤ r₁ ^ t := by
  induction t with
  | zero => simp [noResetProd]
  | succ t ih =>
    rw [noResetProd, Finset.prod_range_succ, pow_succ]
    exact mul_le_mul ih (aosiIncrementProb_le hr₀₁ hr₁ hsum hρ₀ hp₀ hq₀ _ _)
      (aosiIncrementProb_nonneg hr₀₁ hr₁ hρ₀ hρ₁ hp₁ hq₁ _ _) (pow_nonneg hr₁ _)

private theorem firstResetProb_nonneg {r₀ r₁ ρ p q : ℝ} (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1)
    (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (n₁ n₂ s₀ m : ℕ) : 0 ≤ firstResetProb r₀ r₁ ρ p q n₁ n₂ s₀ m :=
  mul_nonneg (noResetProd_nonneg hr₀₁ hr₁ hρ₀ hρ₁ hp₁ hq₁ n₁ n₂ s₀ m)
    (aosiResetProb_nonneg hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hp₀ hq₀ _ _)

private theorem firstResetProb_le_pow {r₀ r₁ ρ p q : ℝ} (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁)
    (hsum : 1 ≤ r₀ + r₁) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (n₁ n₂ s₀ m : ℕ) : firstResetProb r₀ r₁ ρ p q n₁ n₂ s₀ m ≤ r₁ ^ m :=
  (mul_le_of_le_one_right (noResetProd_nonneg hr₀₁ hr₁ hρ₀ hρ₁ hp₁ hq₁ n₁ n₂ s₀ m)
    (aosiResetProb_le_one hr₀₁ hr₁ hρ₀ hρ₁ hp₁ hq₁ _ _)).trans
    (noResetProd_le_pow hr₀₁ hr₁ hsum hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ s₀ m)

private theorem noResetProd_succ_left (r₀ r₁ ρ p q : ℝ) (n₁ n₂ s₀ t : ℕ) :
    aosiIncrementProb r₀ r₁ ρ p q s₀ (multiThresholdPolicy n₁ n₂ s₀) *
        noResetProd r₀ r₁ ρ p q n₁ n₂ (s₀ + 1) t = noResetProd r₀ r₁ ρ p q n₁ n₂ s₀ (t + 1) := by
  unfold noResetProd; rw [Finset.prod_range_succ']
  simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]; ring

private theorem firstResetProb_succ_left (r₀ r₁ ρ p q : ℝ) (n₁ n₂ s₀ m : ℕ) :
    aosiIncrementProb r₀ r₁ ρ p q s₀ (multiThresholdPolicy n₁ n₂ s₀) *
        firstResetProb r₀ r₁ ρ p q n₁ n₂ (s₀ + 1) m =
      firstResetProb r₀ r₁ ρ p q n₁ n₂ s₀ (m + 1) := by
  unfold firstResetProb; rw [← mul_assoc, noResetProd_succ_left, Nat.add_assoc, Nat.add_comm 1 m]

private theorem noResetProd_add_sum_firstResetProb (r₀ r₁ ρ p q : ℝ) (n₁ n₂ s₀ T : ℕ) :
    noResetProd r₀ r₁ ρ p q n₁ n₂ s₀ T +
      ∑ m ∈ Finset.range T, firstResetProb r₀ r₁ ρ p q n₁ n₂ s₀ m = 1 := by
  induction T generalizing s₀ with
  | zero => simp [noResetProd]
  | succ T ih =>
    rw [Finset.sum_range_succ', ← add_assoc, add_right_comm, ← noResetProd_succ_left]
    simp_rw [← firstResetProb_succ_left]
    rw [← Finset.mul_sum, add_right_comm, ← mul_add, ih (s₀ + 1), mul_one]
    simp [firstResetProb, noResetProd]

private theorem expectedStageCost_eq_renewal {r₀ r₁ ρ p q : ℝ} (lam₁ lam₂ : ℝ) (hr₀ : 0 ≤ r₀)
    (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁₁ : r₁ ≤ 1) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (n₁ n₂ s₀ t : ℕ) :
    expectedStageCost r₀ r₁ ρ p q lam₁ lam₂
        hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ s₀ t =
      noResetProd r₀ r₁ ρ p q n₁ n₂ s₀ t *
        aosiStageCost lam₁ lam₂ (s₀ + t) (multiThresholdPolicy n₁ n₂ (s₀ + t)) +
      ∑ m ∈ Finset.range t,
        firstResetProb r₀ r₁ ρ p q n₁ n₂ s₀ m *
          expectedStageCost r₀ r₁ ρ p q lam₁ lam₂
            hr₀ hr₀₁ hr₁ hr₁₁ hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ 0 (t - 1 - m) := by
  induction t generalizing s₀ with
  | zero =>
    simp only [noResetProd, Finset.range_zero, Finset.prod_empty, one_mul, Finset.sum_empty,
      add_zero, expectedStageCost]
    exact integral_eval_zero_aosiTrajLaw s₀ _
      (fun s ↦ aosiStageCost lam₁ lam₂ s (multiThresholdPolicy n₁ n₂ s))
  | succ t ih =>
    rw [expectedStageCost_succ, ih (s₀ + 1), mul_add, ← mul_assoc, noResetProd_succ_left,
      Nat.add_assoc, Nat.add_comm 1 t, Finset.mul_sum, Finset.sum_range_succ']
    simp_rw [← mul_assoc, firstResetProb_succ_left]
    have h0 : firstResetProb r₀ r₁ ρ p q n₁ n₂ s₀ 0 =
        aosiResetProb r₀ r₁ ρ p q s₀ (multiThresholdPolicy n₁ n₂ s₀) := by
      simp [firstResetProb, noResetProd]
    have hsub : ∀ x : ℕ, t - 1 - x = t - (x + 1) := fun x ↦ by omega
    simp only [Nat.add_sub_cancel, Nat.sub_zero, hsub, h0]
    rw [add_assoc]

private theorem sum_range_triangle_swap (F : ℕ → ℕ → ℝ) (T : ℕ) :
    (∑ t ∈ Finset.range T, ∑ m ∈ Finset.range t, F m (t - 1 - m)) =
      ∑ m ∈ Finset.range T, ∑ j ∈ Finset.range (T - 1 - m), F m j := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
      Finset.range_zero, Finset.sum_empty, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmT : m < T := Finset.mem_range.mp hm
    have hsplit : T - m = (T - 1 - m) + 1 := by omega
    conv_rhs => rw [hsplit, Finset.sum_range_succ]

private theorem sum_abs_le_const_add_arith_geom {f : ℕ → ℝ} {r₁ A : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1) (hA : 0 ≤ A) (T : ℕ)
    (hf : ∀ k ∈ Finset.range T, |f k| ≤ A * r₁ ^ k + ((k + 1 : ℕ) : ℝ) * r₁ ^ k) :
    |∑ k ∈ Finset.range T, f k| ≤ A / (1 - r₁) + 1 / (1 - r₁) ^ 2 := by
  have hgeom : (∑ k ∈ Finset.range T, r₁ ^ k) ≤ 1 / (1 - r₁) := by
    rw [← tsum_geom_of_nonneg_lt_one hr₁ hr₁lt]
    exact (summable_geometric_of_lt_one hr₁ hr₁lt).sum_le_tsum _ (fun _ _ ↦ pow_nonneg hr₁ _)
  have harith : (∑ k ∈ Finset.range T, ((k + 1 : ℕ) : ℝ) * r₁ ^ k) ≤ 1 / (1 - r₁) ^ 2 := by
    rw [← tsum_succ_mul_geom hr₁ hr₁lt]
    exact (summable_succ_mul_geom hr₁ hr₁lt).sum_le_tsum _ (fun _ _ ↦ by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hf).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left hgeom hA) harith).trans_eq (by ring)

private theorem abs_expectedFiniteAvgCost_sub_zero_le {r₀ r₁ ρ p q : ℝ} (lam₁ lam₂ : ℝ)
    (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1) (hsum : 1 ≤ r₀ + r₁)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (n₁ n₂ s₀ T : ℕ) (hT : 0 < T) :
    let π := stationaryCausalPolicy (multiThresholdPolicy n₁ n₂)
    let C := |lam₁| + |lam₂|; let B := r₁ / (1 - r₁) + C
    |expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂
        hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀ π T -
      expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂
        hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ 0 π T| ≤
      (((s₀ : ℝ) + C) / (1 - r₁) + (1 + B) / (1 - r₁) ^ 2) / (T : ℝ) + B * r₁ ^ T := by
  intro π C B
  let g_t := expectedStageCost r₀ r₁ ρ p q lam₁ lam₂
    hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂
  let q_t := noResetProd r₀ r₁ ρ p q n₁ n₂ s₀
  let p_t := firstResetProb r₀ r₁ ρ p q n₁ n₂ s₀
  have h1r₁ : 0 < 1 - r₁ := sub_pos.mpr hr₁lt
  have hB : 0 ≤ B := by positivity
  have hS0_le : |(1 / (T : ℝ)) * ∑ j ∈ Finset.range T, g_t 0 j| ≤ B := by
    have h0 := abs_expectedFiniteAvgCost_le lam₁ lam₂
      hr₀ hr₀₁ hr₁ hr₁lt hsum hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ 0 hT
    rw [expectedFiniteAvgCost_multiThreshold_eq_sum] at h0; simpa [B, C] using h0
  have hdiff :
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, g_t s₀ t -
        (1 / (T : ℝ)) * ∑ j ∈ Finset.range T, g_t 0 j =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        q_t t * aosiStageCost lam₁ lam₂ (s₀ + t) (multiThresholdPolicy n₁ n₂ (s₀ + t)) -
      q_t T * ((1 / (T : ℝ)) * ∑ j ∈ Finset.range T, g_t 0 j) -
      (1 / (T : ℝ)) * ∑ m ∈ Finset.range T, p_t m * ∑ j ∈ Finset.Ico (T - 1 - m) T, g_t 0 j := by
    have hren : (∑ t ∈ Finset.range T, g_t s₀ t) =
        (∑ t ∈ Finset.range T,
          q_t t * aosiStageCost lam₁ lam₂ (s₀ + t) (multiThresholdPolicy n₁ n₂ (s₀ + t))) +
        ∑ m ∈ Finset.range T, p_t m * ∑ j ∈ Finset.range (T - 1 - m), g_t 0 j := by
      rw [Finset.sum_congr rfl fun t _ ↦ expectedStageCost_eq_renewal lam₁ lam₂
          hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ s₀ t,
        Finset.sum_add_distrib, sum_range_triangle_swap (fun m j ↦ p_t m * g_t 0 j) T]
      exact congrArg₂ _ rfl (Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm)
    rw [hren, mul_add]
    conv_lhs =>
      rhs; rw [show (1 / (T : ℝ)) * ∑ j ∈ Finset.range T, g_t 0 j =
        (q_t T + ∑ m ∈ Finset.range T, p_t m) * ((1 / (T : ℝ)) * ∑ j ∈ Finset.range T, g_t 0 j) by
        rw [noResetProd_add_sum_firstResetProb, one_mul]]
    rw [add_mul, Finset.sum_mul]
    have hsum_eq :
        (∑ m ∈ Finset.range T, p_t m * ((1 / (T : ℝ)) * ∑ j ∈ Finset.range T, g_t 0 j)) =
        (1 / (T : ℝ)) * ∑ m ∈ Finset.range T, p_t m * ∑ j ∈ Finset.range (T - 1 - m), g_t 0 j +
        (1 / (T : ℝ)) * ∑ m ∈ Finset.range T, p_t m * ∑ j ∈ Finset.Ico (T - 1 - m) T, g_t 0 j := by
      simp_rw [← mul_assoc, mul_comm (p_t _) (1 / (T : ℝ)), mul_assoc]
      rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun m hm ↦ ?_)
      rw [← mul_add, Finset.sum_range_add_sum_Ico _ (by have := Finset.mem_range.mp hm; omega)]
    rw [hsum_eq]; ring
  have h1 : |(1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      q_t t * aosiStageCost lam₁ lam₂ (s₀ + t) (multiThresholdPolicy n₁ n₂ (s₀ + t))| ≤
      (((s₀ : ℝ) + C) / (1 - r₁) + 1 / (1 - r₁) ^ 2) / (T : ℝ) := by
    rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg T))]
    refine (mul_le_mul_of_nonneg_left
      (sum_abs_le_const_add_arith_geom (A := (s₀ : ℝ) + C) hr₁ hr₁lt (by positivity) T fun t _ ↦ ?_)
      (one_div_nonneg.mpr (Nat.cast_nonneg T))).trans_eq (by ring)
    rw [abs_mul, abs_of_nonneg (noResetProd_nonneg hr₀₁ hr₁ hρ₀ hρ₁ hp₁ hq₁ n₁ n₂ s₀ t)]
    have hg : |aosiStageCost lam₁ lam₂ (s₀ + t) (multiThresholdPolicy n₁ n₂ (s₀ + t))| ≤
        ((s₀ : ℝ) + C) + ((t + 1 : ℕ) : ℝ) := by
      rw [aosiStageCost_apply]; exact (abs_add_le _ _).trans (by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]; push_cast
        linarith [abs_actionEnergy_le lam₁ lam₂ (multiThresholdPolicy n₁ n₂ (s₀ + t))])
    exact (mul_le_mul (noResetProd_le_pow hr₀₁ hr₁ hsum hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ s₀ t)
      hg (abs_nonneg _) (pow_nonneg hr₁ _)).trans_eq (by ring)
  have h2 : |q_t T * ((1 / (T : ℝ)) * ∑ j ∈ Finset.range T, g_t 0 j)| ≤ B * r₁ ^ T := by
    rw [abs_mul, abs_of_nonneg (noResetProd_nonneg hr₀₁ hr₁ hρ₀ hρ₁ hp₁ hq₁ n₁ n₂ s₀ T)]
    exact (mul_le_mul (noResetProd_le_pow hr₀₁ hr₁ hsum hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ s₀ T)
      hS0_le (abs_nonneg _) (pow_nonneg hr₁ _)).trans_eq (mul_comm _ _)
  have h3 :
      |(1 / (T : ℝ)) * ∑ m ∈ Finset.range T, p_t m * ∑ j ∈ Finset.Ico (T - 1 - m) T, g_t 0 j| ≤
        (B / (1 - r₁) ^ 2) / (T : ℝ) := by
    rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg T))]
    have hs : |∑ m ∈ Finset.range T, p_t m * ∑ j ∈ Finset.Ico (T - 1 - m) T, g_t 0 j| ≤
        B * (1 / (1 - r₁) ^ 2) := by
      calc
        |∑ m ∈ Finset.range T, p_t m * ∑ j ∈ Finset.Ico (T - 1 - m) T, g_t 0 j| ≤
            ∑ m ∈ Finset.range T, |p_t m * ∑ j ∈ Finset.Ico (T - 1 - m) T, g_t 0 j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range T, B * (((m + 1 : ℕ) : ℝ) * r₁ ^ m) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hmT : m < T := Finset.mem_range.mp hm
          rw [abs_mul, abs_of_nonneg
            (firstResetProb_nonneg hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ s₀ m)]
          have hico : |∑ j ∈ Finset.Ico (T - 1 - m) T, g_t 0 j| ≤ ((m + 1 : ℕ) : ℝ) * B :=
            (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
              simpa [B, C] using abs_expectedStageCost_le lam₁ lam₂
                hr₀ hr₀₁ hr₁ hr₁lt hsum hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ 0 j).trans_eq
              (by rw [Finset.sum_const, Nat.card_Ico,
                    show T - (T - 1 - m) = m + 1 by omega, nsmul_eq_mul]))
          exact (mul_le_mul (firstResetProb_le_pow hr₀₁ hr₁ hsum hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ s₀ m)
            hico (abs_nonneg _) (pow_nonneg hr₁ _)).trans_eq (by ring)
        _ ≤ B * (1 / (1 - r₁) ^ 2) := by
          rw [← Finset.mul_sum, ← tsum_succ_mul_geom hr₁ hr₁lt]
          exact mul_le_mul_of_nonneg_left
            ((summable_succ_mul_geom hr₁ hr₁lt).sum_le_tsum _ fun _ _ ↦ by positivity) hB
    exact (mul_le_mul_of_nonneg_left hs (one_div_nonneg.mpr (Nat.cast_nonneg T))).trans_eq (by ring)
  rw [expectedFiniteAvgCost_multiThreshold_eq_sum, expectedFiniteAvgCost_multiThreshold_eq_sum,
    hdiff]
  exact ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
    ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring))

private theorem tsum_stationaryDist_mul_expectedFiniteAvgCost {r₀ r₁ ρ p q : ℝ} (lam₁ lam₂ : ℝ)
    (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1)
    (hsum : 1 ≤ r₀ + r₁) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) {T : ℕ} (hT : 0 < T) :
    (∑' s₀ : ℕ, stationaryDist r₀ r₁ ρ p q n₁ n₂ s₀ *
        expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂
          hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀
          (stationaryCausalPolicy (multiThresholdPolicy n₁ n₂)) T) =
      closedFormCost r₀ r₁ ρ p q lam₁ lam₂ n₁ n₂ := by
  let u := stationaryDist r₀ r₁ ρ p q n₁ n₂
  let g_t := expectedStageCost r₀ r₁ ρ p q lam₁ lam₂
    hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂
  have hrew : (fun s₀ : ℕ ↦ u s₀ * expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂
      hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀
      (stationaryCausalPolicy (multiThresholdPolicy n₁ n₂)) T) =
      fun s₀ : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, u s₀ * g_t s₀ t := funext fun s₀ ↦ by
    rw [expectedFiniteAvgCost_multiThreshold_eq_sum, ← mul_assoc, mul_comm (u s₀) (1 / (T : ℝ)),
      mul_assoc, Finset.mul_sum]
  rw [hrew, tsum_mul_left, Summable.tsum_finsetSum fun t _ ↦
      summable_stationaryDist_mul_expectedStageCost lam₁ lam₂
        hr₀ hr₀₁ hr₁ hr₁lt hsum hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hn t,
    Finset.sum_congr rfl fun t _ ↦ tsum_stationaryDist_mul_expectedStageCost lam₁ lam₂
      hr₀ hr₀₁ hr₁ hr₁lt hsum hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hn t,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [← mul_assoc, one_div_mul_cancel hTpos.ne', one_mul]

private theorem tendsto_zero_of_abs_le_rate {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1)
    {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) {f : ℕ → ℝ}
    (hf : ∀ {T : ℕ}, 0 < T → |f T| ≤ K / (T : ℝ) + B * r₁ ^ T) :
    Filter.Tendsto f Filter.atTop (𝓝 0) := by
  have hrate : Filter.Tendsto (fun T : ℕ ↦ K / (T : ℝ) + B * r₁ ^ T) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₁ hr₁lt).const_mul B)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hrate ε hε
  refine ⟨max N 1, fun T hT ↦ ?_⟩
  have hTpos : 0 < T := Nat.succ_le_iff.mp (le_trans (le_max_right N 1) hT)
  have hN' := hN T (le_trans (le_max_left N 1) hT)
  have hr_nn : 0 ≤ K / (T : ℝ) + B * r₁ ^ T := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hr_nn] at hN'
  rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt (hf hTpos) hN'

/-- Ergodic convergence of the finite-horizon expected average cost `expectedFiniteAvgCost`
to Table I's closed-form objective `closedFormCost` for every initial AoSI state `s₀ : ℕ` and
multi-threshold policy `(n₁, n₂)` with `n₁ ≤ n₂`. -/
theorem tendsto_expectedFiniteAvgCost_multiThresholdPolicy {r₀ r₁ ρ p q : ℝ} (lam₁ lam₂ : ℝ)
    (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1)
    (hsum : 1 ≤ r₀ + r₁) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (s₀ : ℕ) :
    Filter.Tendsto
      (expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂
        hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀
        (stationaryCausalPolicy (multiThresholdPolicy n₁ n₂)))
      Filter.atTop (𝓝 (closedFormCost r₀ r₁ ρ p q lam₁ lam₂ n₁ n₂)) := by
  let π := stationaryCausalPolicy (multiThresholdPolicy n₁ n₂)
  let S : ℕ → ℕ → ℝ := fun s T ↦ expectedFiniteAvgCost r₀ r₁ ρ p q lam₁ lam₂
    hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s π T
  let L := closedFormCost r₀ r₁ ρ p q lam₁ lam₂ n₁ n₂; let u := stationaryDist r₀ r₁ ρ p q n₁ n₂
  let C := |lam₁| + |lam₂|; let B := r₁ / (1 - r₁) + C
  have hsu := summable_stationaryDist r₀ p hr₁ hr₁lt hρ₀ hρ₁ hq₀ hq₁ hn
  have hsiu := summable_nat_mul_stationaryDist r₀ p hr₁ hr₁lt hρ₀ hρ₁ hq₀ hq₁ hn
  have hu_nn := stationaryDist_nonneg hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂
  have h1r₁ : 0 < 1 - r₁ := sub_pos.mpr hr₁lt
  have hB : 0 ≤ B := by positivity
  have hbound_s := abs_expectedFiniteAvgCost_sub_zero_le lam₁ lam₂
    hr₀ hr₀₁ hr₁ hr₁lt hsum hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂
  have hsiu_nn : 0 ≤ ∑' s : ℕ, (s : ℝ) * u s :=
    tsum_nonneg fun s ↦ mul_nonneg (Nat.cast_nonneg s) (hu_nn s)
  have hK₀ : 0 ≤ ((∑' s : ℕ, (s : ℝ) * u s) + C) / (1 - r₁) + (1 + B) / (1 - r₁) ^ 2 := by
    positivity
  have hS0 : Filter.Tendsto (fun T : ℕ ↦ S 0 T) Filter.atTop (𝓝 L) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_zero_of_abs_le_rate hr₁ hr₁lt hK₀ hB fun {T} hTpos ↦ ?_
    rw [Real.norm_eq_abs, abs_abs, abs_sub_comm]
    let maj : ℕ → ℝ := fun s ↦
      (((s : ℝ) + C) / (1 - r₁) + (1 + B) / (1 - r₁) ^ 2) / (T : ℝ) + B * r₁ ^ T
    have hsum_s : Summable (fun s : ℕ ↦ u s * S s T) := by
      refine Summable.of_norm_bounded (hsiu.add (hsu.mul_left B)) fun s ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu_nn s)]
      have hS_le : |S s T| ≤ (s : ℝ) + B := by
        simpa [B, C, add_assoc] using abs_expectedFiniteAvgCost_le lam₁ lam₂
          hr₀ hr₀₁ hr₁ hr₁lt hsum hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ n₁ n₂ s hTpos
      exact (mul_le_mul_of_nonneg_left hS_le (hu_nn s)).trans_eq (by ring)
    have heq : (fun s : ℕ ↦ u s * (S s T - S 0 T)) = fun s : ℕ ↦ u s * S s T - u s * S 0 T :=
      funext fun s ↦ mul_sub _ _ _
    have hsum_diff : Summable (fun s : ℕ ↦ u s * (S s T - S 0 T)) := by
      rw [heq]; exact hsum_s.sub (hsu.mul_right _)
    have hmaj_eq : (fun s : ℕ ↦ u s * maj s) =
        fun s : ℕ ↦ ((1 / (1 - r₁)) / (T : ℝ)) * ((s : ℝ) * u s) +
          ((C / (1 - r₁) + (1 + B) / (1 - r₁) ^ 2) / (T : ℝ) + B * r₁ ^ T) * u s :=
      funext fun s ↦ by dsimp [maj]; ring
    have hsum_maj : Summable (fun s : ℕ ↦ u s * maj s) := by
      rw [hmaj_eq]; exact (hsiu.mul_left _).add (hsu.mul_left _)
    have hL_sub : L - S 0 T = ∑' s : ℕ, u s * (S s T - S 0 T) := by
      rw [heq, hsum_s.tsum_sub (hsu.mul_right _),
        tsum_stationaryDist_mul_expectedFiniteAvgCost lam₁ lam₂
          hr₀ hr₀₁ hr₁ hr₁lt hsum hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hn hTpos,
        tsum_mul_right, tsum_stationaryDist hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hn, one_mul]
    rw [hL_sub]
    calc
      |∑' s : ℕ, u s * (S s T - S 0 T)| ≤ ∑' s : ℕ, ‖u s * (S s T - S 0 T)‖ :=
        norm_tsum_le_tsum_norm hsum_diff.norm
      _ ≤ ∑' s : ℕ, u s * maj s := hsum_diff.norm.tsum_le_tsum (fun s ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu_nn s)]
        exact mul_le_mul_of_nonneg_left (hbound_s s T hTpos) (hu_nn s)) hsum_maj
      _ = (((∑' s : ℕ, (s : ℝ) * u s) + C) / (1 - r₁) + (1 + B) / (1 - r₁) ^ 2) / (T : ℝ) +
          B * r₁ ^ T := by
        rw [hmaj_eq, (hsiu.mul_left _).tsum_add (hsu.mul_left _), tsum_mul_left, tsum_mul_left,
          tsum_stationaryDist hr₀₁ hr₁ hr₁lt hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hn]; ring
  have hdiff0 : Filter.Tendsto (fun T : ℕ ↦ S s₀ T - S 0 T) Filter.atTop (𝓝 0) :=
    tendsto_zero_of_abs_le_rate hr₁ hr₁lt (by positivity) hB fun {T} hTpos ↦ hbound_s s₀ T hTpos
  simpa using hdiff0.add hS0

/-- Coincidence of the infinite-horizon `longRunAvgCost` with Table I's closed-form objective
`closedFormCost` for every initial AoSI state `s₀ : ℕ` and multi-threshold policy `(n₁, n₂)`
with `n₁ ≤ n₂` (Eqs. (4)–(6), Table I, and Eq. (18) of `arXiv:2501.13226v2`). -/
theorem longRunAvgCost_multiThresholdPolicy {r₀ r₁ ρ p q : ℝ} (lam₁ lam₂ : ℝ)
    (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ ≤ 1) (hr₁ : 0 ≤ r₁) (hr₁lt : r₁ < 1)
    (hsum : 1 ≤ r₀ + r₁) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (s₀ : ℕ) :
    longRunAvgCost r₀ r₁ ρ p q lam₁ lam₂
      hr₀ hr₀₁ hr₁ hr₁lt.le hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ s₀
      (stationaryCausalPolicy (multiThresholdPolicy n₁ n₂)) =
    closedFormCost r₀ r₁ ρ p q lam₁ lam₂ n₁ n₂ :=
  tendsto_longRunAvgCost_eq
    (tendsto_expectedFiniteAvgCost_multiThresholdPolicy lam₁ lam₂
      hr₀ hr₀₁ hr₁ hr₁lt hsum hρ₀ hρ₁ hp₀ hp₁ hq₀ hq₁ hn s₀)

end Papers.arxiv_2501_13226

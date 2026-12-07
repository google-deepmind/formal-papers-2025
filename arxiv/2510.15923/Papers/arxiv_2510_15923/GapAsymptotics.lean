module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, June Duvivier, Pedro
   Espinosa, Michael Lucas, Steven J. Miller, Tiancheng Pan, Arman Rysmakhanov, Iana Vranesko,
   Ren Watson, Steven Zanetti, "Properties of Multidimensional Vector Zeckendorf
   Representations", arXiv:2510.15923, https://arxiv.org/abs/2510.15923. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2510_15923.ProbabilitySpaces
public import Papers.arxiv_2510_15923.SpectralBinet

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_15923.GeneratingFunctions

/-!
# Limiting Spacing Gap Distribution for Vector Zeckendorf Decompositions

This module proves Theorem 1.25 of `arXiv:2510.15923` under standard
Lean axioms, establishing the exact limiting probabilities $P(l) = \lim_{n \to \infty} P_n(l)$ of
consecutive index gaps of length $l$ in satisfying vector Zeckendorf representations on shells
$D_n \setminus D_{n-1}$, together with geometric decay for $l \ge 2$, vanishing of $P(1)$ at
$k = 2$, positivity of $P(1)$ for $k \ge 3$, nonnegativity, and $\sum'_l P(l) = 1$.

## Main declarations

- **Asymptotic total gaps**: `tendsto_totalGaps_div`.
- **Exact combinatorial gap counts**: `HasWordGap`, `hasWordGap_iff`,
  `gapLengthCount_eq_sum_card_hasWordGap`, `gapLengthCount_eq_sum_validWord`.
- **Limiting gap distribution (Theorem 1.25)**: `limitingGapProb`, `limitingGapProb_zero`,
  `limitingGapProb_one`, `limitingGapProb_of_two_le`, `limitingGapProb_of_two_le_zpow`,
  `tendsto_gapProb_limitingGapProb`, `limitingGapProb_geometric_decay`,
  `limitingGapProb_pos_of_two_le`, `limitingGapProb_one_k2`, `limitingGapProb_one_pos`,
  `limitingGapProb_nonneg`, `hasSum_limitingGapProb`, `tsum_limitingGapProb`,
  `limiting_gap_distribution`.

## Source correspondence

- Theorem 1.25 (Section 1 and Section 3.3): `limitingGapProb`,
  `tendsto_gapProb_limitingGapProb`, `limitingGapProb_geometric_decay`, `limitingGapProb_one_k2`,
  `limitingGapProb_nonneg`, `hasSum_limitingGapProb`, `limiting_gap_distribution`.
-/

public section
noncomputable section
namespace Papers.arxiv_2510_15923

open Filter Topology

/-! ### 1. Generalized Binet Bounds and Discrete Convolution Engine -/

private theorem kbonacciNat_real_init_and_rec {k : ℕ} (hk : 2 ≤ k) :
    (kbonacciNat k 1 : ℝ) = 1 ∧
      (∀ n : ℕ, 1 ≤ n → n < k →
        (kbonacciNat k (n + 1) : ℝ) = ∑ j ∈ Finset.Icc 1 n, (kbonacciNat k (n - j + 1) : ℝ)) ∧
      (∀ n : ℕ, (kbonacciNat k (n + k + 1) : ℝ) =
        ∑ j ∈ Finset.range k, (kbonacciNat k (n + j + 1) : ℝ)) := by
  have hcoe : ∀ m : ℕ, (kbonacciNat k (m + 1) : ℝ) = (kbonacci k ((m : ℤ) + 1) : ℝ) := fun m ↦ by
    exact_mod_cast coe_kbonacciNat hk (m + 1)
  refine ⟨by rw [show (1 : ℕ) = 0 + 1 from rfl, hcoe 0]; simp [kbonacci_one (by omega : 1 ≤ k)],
    fun n hn1 hnk ↦ ?_, fun n ↦ ?_⟩
  · rw [hcoe n, kbonacci_recurrence (by omega : 1 ≤ k) ((n : ℤ) + 1), Int.cast_sum]
    have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) k) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
    rw [show Finset.Icc 1 k = Finset.Icc 1 n ∪ Finset.Icc (n + 1) k by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union hdisj, Finset.sum_eq_zero (s := Finset.Icc (n + 1) k) fun j hj ↦ by
        have := Finset.mem_Icc.mp hj
        rw [kbonacci_eq_zero_of_mem_Icc (by omega) (by omega), Int.cast_zero], add_zero]
    exact Finset.sum_congr rfl fun j hj ↦ by
      have := Finset.mem_Icc.mp hj; rw [hcoe (n - j)]; congr 2; omega
  · rw [hcoe (n + k), kbonacci_recurrence (by omega : 1 ≤ k) (((n + k : ℕ) : ℤ) + 1),
      Int.cast_sum]
    exact Finset.sum_bij (fun j _ ↦ k - j)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun a ha b hb _ ↦ by
        have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
      (fun j hj ↦ ⟨k - j, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩,
        by have := Finset.mem_range.mp hj; omega⟩)
      fun j hj ↦ by have := Finset.mem_Icc.mp hj; rw [hcoe (n + (k - j))]; congr 2; omega

private theorem kbonacciNat_binet_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ C > 0, ∀ m : ℕ,
      |(kbonacciNat k (m + 1) : ℝ) - kbonacciBinetCoeff k * kbonacciDomRoot k ^ m| ≤
        C * ρ ^ m := by
  obtain ⟨hinj, hroots, hord⟩ := kbonacciOrderedRoots_spec hk
  obtain ⟨_, hρ_pos, hρ_lt1⟩ := orderedRoots_dom_and_subdom hk hinj hroots hord
  obtain ⟨hu0, hui, hur⟩ := kbonacciNat_real_init_and_rec hk
  obtain ⟨C, hC_pos, hC⟩ := generalized_binet_bound hk hinj hroots hord hu0 hui hur
  exact ⟨‖kbonacciOrderedRoots hk ⟨1, hk⟩‖, hρ_pos, hρ_lt1, C, hC_pos, hC⟩

private theorem kbonacci_constants_pos {k : ℕ} (hk : 2 ≤ k) :
    1 < kbonacciDomRoot k ∧ 0 < kbonacciDomRoot k ∧ 0 < kbonacciDomRoot k - 1 ∧
      0 < kbonacciBinetCoeff k ∧ 0 < kbonacciLekkerkerkerConst k := by
  have hgt := one_lt_kbonacciDomRoot hk
  exact ⟨hgt, by linarith, sub_pos.mpr hgt, (kbonacciBinetCoeff_mem_Ioo hk).1,
    (kbonacciLekkerkerkerConst_mem_Ioo hk).1⟩

private theorem extend_exp_bound_all {f : ℕ → ℝ} {α r ρ C : ℝ} {N : ℕ}
    (hρ : 0 < ρ) (hC : 0 < C) (hbound : ∀ n ≥ N, |f n - α * r ^ n| ≤ C * ρ ^ n) :
    ∃ C' > 0, ∀ n : ℕ, |f n - α * r ^ n| ≤ C' * ρ ^ n := by
  let B : ℝ := ∑ m ∈ Finset.range N, |f m - α * r ^ m| / ρ ^ m
  have hB : 0 ≤ B := Finset.sum_nonneg fun m _ ↦ by positivity
  refine ⟨C + B, by linarith, fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact (hbound n hn).trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hρ.le n))
  · have hle : |f n - α * r ^ n| / ρ ^ n ≤ B :=
      Finset.single_le_sum (f := fun m ↦ |f m - α * r ^ m| / ρ ^ m)
        (fun m _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
    exact ((div_le_iff₀ (pow_pos hρ n)).mp hle).trans
      (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hρ.le n))

private theorem geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ t ∈ Finset.range n, r ^ t ≤ (1 - r)⁻¹ := by
  have hmul : (1 - r) * ∑ t ∈ Finset.range n, r ^ t = 1 - r ^ n := by
    have := geom_sum_mul r n; linarith
  rw [← one_div, le_div_iff₀' (sub_pos.mpr hr1)]; linarith [pow_nonneg hr0 n]

private theorem pow_sub_eq_mul_inv_pow {x : ℝ} {n l : ℕ} (hx : x ≠ 0) (h : l ≤ n) :
    x ^ (n - l) = x ^ n * x⁻¹ ^ l := by
  rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero l hx), ← pow_add, Nat.sub_add_cancel h]

private theorem tendsto_of_abs_sub_le_div_nat {f : ℕ → ℝ} {L C : ℝ} {N₀ : ℕ} (hC : 0 ≤ C)
    (hb : ∀ n ≥ N₀, |f n - L| ≤ C / (n : ℝ)) : Tendsto f atTop (𝓝 L) := by
  have hzero : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hzero ε hε
  refine ⟨max N N₀, fun n hn ↦ ?_⟩
  have hN' := hN n (le_trans (le_max_left _ _) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
  rw [Real.dist_eq]; exact lt_of_le_of_lt (hb n (le_trans (le_max_right _ _) hn)) hN'

private theorem convolution_binet_bound {f g : ℕ → ℝ} {α β r ρ C₁ C₂ : ℝ}
    (hρ0 : 0 ≤ ρ) (hr_pos : 0 < r) (hρr : ρ < r) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hf : ∀ m : ℕ, |f m - α * r ^ m| ≤ C₁ * ρ ^ m)
    (hg : ∀ t : ℕ, |g t - β * r ^ t| ≤ C₂ * ρ ^ t) :
    ∃ K > 0, ∀ n : ℕ,
      |(∑ t ∈ Finset.range (n + 1), f (n - t) * g t) - ((n + 1 : ℕ) : ℝ) * (α * β) * r ^ n| ≤
        K * r ^ n := by
  set q := ρ / r
  have hq0 : 0 ≤ q := div_nonneg hρ0 hr_pos.le
  have hq1 : q < 1 := (div_lt_one hr_pos).mpr hρr
  let K : ℝ := 1 + (C₁ * |β| + |α| * C₂ + C₁ * C₂) * (1 - q)⁻¹
  have hinv : 0 < (1 - q)⁻¹ := inv_pos.mpr (sub_pos.mpr hq1)
  refine ⟨K, by dsimp [K]; positivity, fun n ↦ ?_⟩
  have hmain : ((n + 1 : ℕ) : ℝ) * (α * β) * r ^ n =
      ∑ _t ∈ Finset.range (n + 1), α * β * r ^ n := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [hmain, ← Finset.sum_sub_distrib]
  have hterm : ∀ t ∈ Finset.range (n + 1),
      |f (n - t) * g t - α * β * r ^ n| ≤
        (C₁ * |β| * q ^ (n - t) + (|α| * C₂ + C₁ * C₂) * q ^ t) * r ^ n := fun t ht ↦ by
    have htn : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hpow : r ^ (n - t) * r ^ t = r ^ n := by rw [← pow_add, Nat.sub_add_cancel htn]
    set a := f (n - t) - α * r ^ (n - t); set b := g t - β * r ^ t
    have hsplit : f (n - t) * g t - α * β * r ^ n =
        a * (β * r ^ t) + (α * r ^ (n - t)) * b + a * b := by
      dsimp [a, b]; linear_combination (α * β) * hpow
    have hq1_eq : ρ ^ (n - t) * r ^ t = q ^ (n - t) * r ^ n := by
      rw [div_pow, div_mul_eq_mul_div, ← hpow]; field_simp [hr_pos.ne']
    have hq2_eq : r ^ (n - t) * ρ ^ t = q ^ t * r ^ n := by
      rw [div_pow, div_mul_eq_mul_div, ← hpow]; field_simp [hr_pos.ne']
    have hq3_eq : ρ ^ (n - t) * ρ ^ t = q ^ n * r ^ n := by
      rw [← pow_add, Nat.sub_add_cancel htn, div_pow, div_mul_cancel₀ _ (pow_ne_zero n hr_pos.ne')]
    have h1 : |a * (β * r ^ t)| ≤ C₁ * |β| * q ^ (n - t) * r ^ n := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hr_pos t)]
      exact (mul_le_mul_of_nonneg_right (hf (n - t)) (by positivity)).trans_eq
        (by linear_combination C₁ * |β| * hq1_eq)
    have h2 : |(α * r ^ (n - t)) * b| ≤ |α| * C₂ * q ^ t * r ^ n := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hr_pos (n - t))]
      exact (mul_le_mul_of_nonneg_left (hg t) (by positivity)).trans_eq
        (by linear_combination |α| * C₂ * hq2_eq)
    have h3 : |a * b| ≤ C₁ * C₂ * q ^ t * r ^ n := by
      rw [abs_mul]
      have hqn_le : q ^ n ≤ q ^ t := pow_le_pow_of_le_one hq0 hq1.le htn
      have hle : |a| * |b| ≤ C₁ * C₂ * q ^ n * r ^ n :=
        (mul_le_mul (hf (n - t)) (hg t) (abs_nonneg _) (by positivity)).trans_eq
          (by linear_combination C₁ * C₂ * hq3_eq)
      have : 0 ≤ C₁ * C₂ * r ^ n := by positivity
      nlinarith
    rw [hsplit]
    linarith [abs_add_le (a * (β * r ^ t) + (α * r ^ (n - t)) * b) (a * b),
      abs_add_le (a * (β * r ^ t)) ((α * r ^ (n - t)) * b)]
  have hsum_rev : ∑ t ∈ Finset.range (n + 1), q ^ (n - t) = ∑ t ∈ Finset.range (n + 1), q ^ t :=
    Finset.sum_nbij' (fun t ↦ n - t) (fun t ↦ n - t)
      (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega))
      (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega))
      (fun t ht ↦ by have := Finset.mem_range.mp ht; omega)
      (fun t ht ↦ by have := Finset.mem_range.mp ht; omega) fun _ _ ↦ rfl
  have hgeom := geom_sum_le_inv_one_sub hq0 hq1 (n + 1)
  calc |∑ t ∈ Finset.range (n + 1), (f (n - t) * g t - α * β * r ^ n)|
      ≤ ∑ t ∈ Finset.range (n + 1), |f (n - t) * g t - α * β * r ^ n| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ (C₁ * |β| + |α| * C₂ + C₁ * C₂) * (∑ t ∈ Finset.range (n + 1), q ^ t) * r ^ n := by
        refine (Finset.sum_le_sum hterm).trans_eq ?_
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hsum_rev]; ring
    _ ≤ (C₁ * |β| + |α| * C₂ + C₁ * C₂) * (1 - q)⁻¹ * r ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom (by positivity))
          (pow_nonneg hr_pos.le n)
    _ ≤ K * r ^ n := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (pow_nonneg hr_pos.le n)

/-! ### 2. Asymptotic Growth of Total Gaps `totalGaps k hk n` -/

private theorem sum_avoidingWordCount_eq_kbonacciNat {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), avoidingWordCount k n m = kbonacciNat k (n + 2) := by
  induction n with
  | zero =>
    rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton,
      avoidingWordCount_zero_len (by omega : 1 ≤ k), ite_eq_left rfl]
    exact_mod_cast (show (1 : ℤ) = kbonacci k 2 by rw [kbonacci_two hk]).trans
      (coe_kbonacciNat hk 2).symm
  | succ n ih =>
    have hdecomp : ∑ m ∈ Finset.range (n + 2), avoidingWordCount k (n + 1) m =
        (∑ m ∈ Finset.range (n + 2), avoidingWordCount k n m) +
        ∑ m ∈ Finset.range (n + 2), fixedWordCount k (n + 1) m := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦
        avoidingWordCount_succ_eq_add_fixedWordCount (by omega : 1 ≤ k) n m
    have hfirst : ∑ m ∈ Finset.range (n + 2), avoidingWordCount k n m = kbonacciNat k (n + 2) := by
      rw [Finset.sum_range_succ, avoidingWordCount_eq_zero_of_gt (by omega), add_zero, ih]
    have hsecond : ∑ m ∈ Finset.range (n + 2), fixedWordCount k (n + 1) m =
        kbonacciNat k (n + 3) - kbonacciNat k (n + 2) := by
      rw [show Finset.range (n + 2) = insert 0 (Finset.Icc 1 (n + 1)) by
          ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp), fixedWordCount_zero_ones, zero_add, sum_fixedWordCount,
        card_validWord hk (by omega : 1 ≤ n + 1)]
    have hle : kbonacciNat k (n + 2) ≤ kbonacciNat k (n + 3) :=
      (kbonacciNat_lt_succ_of_one_le hk (by omega : 1 ≤ n + 1)).le
    rw [hdecomp, hfirst, hsecond, show n + 1 + 2 = n + 3 by omega]; omega

private def totalAvoidingOnes (k n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (n + 1), m * avoidingWordCount k n m

private def totalFixedOnes (k n : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 n, m * fixedWordCount k n m

private theorem totalAvoidingOnes_succ {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    totalAvoidingOnes k (n + 1) = totalAvoidingOnes k n + totalFixedOnes k (n + 1) := by
  rw [totalAvoidingOnes, totalAvoidingOnes, totalFixedOnes]
  have h1 : ∑ m ∈ Finset.range (n + 2), m * avoidingWordCount k (n + 1) m =
      (∑ m ∈ Finset.range (n + 2), m * avoidingWordCount k n m) +
      ∑ m ∈ Finset.range (n + 2), m * fixedWordCount k (n + 1) m := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [avoidingWordCount_succ_eq_add_fixedWordCount (by omega : 1 ≤ k), mul_add]
  have h2 : ∑ m ∈ Finset.range (n + 2), m * avoidingWordCount k n m =
      ∑ m ∈ Finset.range (n + 1), m * avoidingWordCount k n m := by
    rw [Finset.sum_range_succ, avoidingWordCount_eq_zero_of_gt (by omega), mul_zero, add_zero]
  have h3 : ∑ m ∈ Finset.range (n + 2), m * fixedWordCount k (n + 1) m =
      ∑ m ∈ Finset.Icc 1 (n + 1), m * fixedWordCount k (n + 1) m := by
    rw [show Finset.range (n + 2) = insert 0 (Finset.Icc 1 (n + 1)) by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), zero_mul, zero_add]
  rw [h1, h2, h3]

private theorem totalFixedOnes_eq_sum_onesCount (k n : ℕ) :
    totalFixedOnes k n = ∑ w : ValidWord n k, w.onesCount := by
  classical
  have hmaps : ∀ w ∈ (Finset.univ : Finset (ValidWord n k)), w.onesCount ∈ Finset.Icc 1 n := by
    intro w _
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · obtain ⟨⟨h0, hw0⟩, _⟩ := isValidWord_iff.mp w.2; rw [ValidWord.onesCount_def]
      have hge := Finset.single_le_sum (f := fun i : Fin n ↦ (w.1 i).1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, h0⟩ : Fin n))
      rw [hw0] at hge; exact hge
    · rw [ValidWord.onesCount_def]
      have hle : ∑ i : Fin n, (w.1 i).1 ≤ ∑ _i : Fin n, 1 :=
        Finset.sum_le_sum fun i _ ↦ by have := (w.1 i).2; omega
      simpa using hle
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, totalFixedOnes]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_congr rfl fun w hw ↦ (Finset.mem_filter.mp hw).2, Finset.sum_const, smul_eq_mul,
    mul_comm, fixedWordCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem totalGaps_add_card_eq_totalFixedOnes {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    totalGaps k hk n + Fintype.card (ValidWord n k) = totalFixedOnes k n := by
  have hcard : (exactIndexFinset k hk n).card = ∑ _v ∈ exactIndexFinset k hk n, 1 := by simp
  have hsum : ∑ v ∈ exactIndexFinset k hk n, srSummandCount k hk v =
      totalGaps k hk n + (exactIndexFinset k hk n).card := by
    rw [totalGaps_def, hcard, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v hv ↦ by
      have := srSummandCount_pos_of_mem_exactIndexFinset hk hn hv; omega
  have heq : ∑ v ∈ exactIndexFinset k hk n, srSummandCount k hk v =
      ∑ w : ValidWord n k, w.onesCount := by
    rw [← Finset.sum_attach (exactIndexFinset k hk n) (srSummandCount k hk),
      ← Equiv.sum_comp (wordEquiv hk hn) ValidWord.onesCount]
    exact Finset.sum_congr rfl fun v _ ↦ (onesCount_wordEquiv hk hn v).symm
  rw [totalFixedOnes_eq_sum_onesCount, ← heq, hsum, card_validWord hk hn,
    card_exactIndexFinset hk hn]

private def onesForcing (k n : ℕ) : ℝ :=
  (if n < k then (n : ℝ) else 0) +
    ∑ r ∈ Finset.range k,
      if r + 1 ≤ n then (r : ℝ) * (kbonacciNat k (n - (r + 1) + 2) : ℝ) else 0

private theorem totalAvoidingOnes_rec {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (totalAvoidingOnes k n : ℝ) = onesForcing k n +
      ∑ r ∈ Finset.range k,
        if r + 1 ≤ n then (totalAvoidingOnes k (n - (r + 1)) : ℝ) else 0 := by
  have hnat : totalAvoidingOnes k n = (if n < k then n else 0) +
      ∑ r ∈ Finset.range k,
        if r + 1 ≤ n then
          totalAvoidingOnes k (n - (r + 1)) + r * kbonacciNat k (n - (r + 1) + 2)
        else 0 := by
    rw [totalAvoidingOnes]
    have hsplit : ∑ m ∈ Finset.range (n + 1), m * avoidingWordCount k n m =
        (∑ m ∈ Finset.range (n + 1), m * (if n < k ∧ m = n then 1 else 0)) +
        ∑ m ∈ Finset.range (n + 1), ∑ r ∈ Finset.range k,
          m * (if r + 1 ≤ n ∧ r ≤ m then avoidingWordCount k (n - (r + 1)) (m - r) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [avoidingWordCount_eq_run_decomp (by omega : 1 ≤ k) n m, mul_add, Finset.mul_sum]
    have hhead : ∑ m ∈ Finset.range (n + 1), m * (if n < k ∧ m = n then 1 else 0) =
        if n < k then n else 0 := by
      by_cases hnk : n < k
      · rw [ite_eq_left hnk, Finset.sum_eq_single n]
        · simp [hnk]
        · intro m _ hmn; simp [hmn]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
      · rw [ite_eq_right hnk]; exact Finset.sum_eq_zero fun m _ ↦ by simp [hnk]
    rw [hsplit, hhead, Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hrn : r + 1 ≤ n
    · rw [ite_eq_left hrn]
      have hfilt : ∑ m ∈ Finset.range (n + 1),
            m * (if r + 1 ≤ n ∧ r ≤ m then avoidingWordCount k (n - (r + 1)) (m - r) else 0) =
          ∑ m ∈ Finset.Icc r n, m * avoidingWordCount k (n - (r + 1)) (m - r) := by
        rw [← Finset.sum_subset (s₁ := Finset.Icc r n) (s₂ := Finset.range (n + 1))
          (fun m hm ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hm).2; omega))
          (fun m hm hnot ↦ by
            have := Finset.mem_range.mp hm
            have hlt : ¬ (r ≤ m) := by rw [Finset.mem_Icc] at hnot; omega
            simp [hlt])]
        exact Finset.sum_congr rfl fun m hm ↦ by simp [hrn, (Finset.mem_Icc.mp hm).1]
      have hshift : ∑ m ∈ Finset.Icc r n, m * avoidingWordCount k (n - (r + 1)) (m - r) =
          ∑ j ∈ Finset.range (n - r + 1), (j + r) * avoidingWordCount k (n - (r + 1)) j :=
        Finset.sum_nbij' (· - r) (· + r)
          (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
          (fun m hm ↦ by have := Finset.mem_Icc.mp hm; omega) (fun _ _ ↦ by omega)
          fun m hm ↦ by have := Finset.mem_Icc.mp hm; rw [Nat.sub_add_cancel this.1]
      rw [hfilt, hshift, show n - r = (n - (r + 1)) + 1 by omega, Finset.sum_range_succ,
        avoidingWordCount_eq_zero_of_gt (Nat.lt_succ_self _), mul_zero, add_zero]
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← totalAvoidingOnes,
        sum_avoidingWordCount_eq_kbonacciNat hk (n - (r + 1))]
    · rw [ite_eq_right hrn]; exact Finset.sum_eq_zero fun m _ ↦ by simp [hrn]
  have hcast := congrArg (Nat.cast : ℕ → ℝ) hnat
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_zero] at hcast
  rw [hcast, onesForcing, add_assoc]; congr 1; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring

private theorem kbonacci_convolution_inversion {k : ℕ} (hk : 2 ≤ k) {f c : ℕ → ℝ}
    (hf : ∀ n : ℕ, f n = c n + ∑ r ∈ Finset.range k, if r + 1 ≤ n then f (n - (r + 1)) else 0)
    (n : ℕ) :
    f n = ∑ t ∈ Finset.range (n + 1), (kbonacciNat k (n - t + 1) : ℝ) * c t := by
  obtain ⟨hu0, hui, hur⟩ := kbonacciNat_real_init_and_rec hk
  let u : ℕ → ℝ := fun m ↦ (kbonacciNat k (m + 1) : ℝ)
  let g : ℕ → ℝ := fun m ↦ ∑ t ∈ Finset.range (m + 1), u (m - t) * c t
  have hu_step : ∀ s : ℕ, 1 ≤ s →
      ∑ r ∈ Finset.range k, (if r + 1 ≤ s then u (s - (r + 1)) else 0) = u s := fun s hs ↦ by
    by_cases hsk : s < k
    · have hsub : ∑ r ∈ Finset.range k, (if r + 1 ≤ s then u (s - (r + 1)) else 0) =
          ∑ r ∈ Finset.range s, u (s - (r + 1)) := by
        rw [← Finset.sum_subset (Finset.range_mono hsk.le) fun r hr hnot ↦ by
          have := Finset.mem_range.mp hr; have : s ≤ r := by rw [Finset.mem_range] at hnot; omega
          rw [ite_eq_right (by omega)]]
        exact Finset.sum_congr rfl fun r hr ↦
          ite_eq_left (by have := Finset.mem_range.mp hr; omega)
      rw [hsub]; dsimp only [u]; rw [hui s hs hsk]
      exact Finset.sum_nbij' (· + 1) (· - 1)
        (fun r hr ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun _ _ ↦ by omega) (fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega) fun _ _ ↦ rfl
    · have hall : ∑ r ∈ Finset.range k, (if r + 1 ≤ s then u (s - (r + 1)) else 0) =
          ∑ r ∈ Finset.range k, u (s - (r + 1)) :=
        Finset.sum_congr rfl fun r hr ↦ ite_eq_left (by have := Finset.mem_range.mp hr; omega)
      rw [hall, show s = (s - k) + k by omega]; dsimp only [u]; rw [hur (s - k)]
      exact Finset.sum_nbij' (fun r ↦ k - 1 - r) (fun j ↦ k - 1 - j)
        (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun r hr ↦ by have := Finset.mem_range.mp hr; omega)
        (fun j hj ↦ by have := Finset.mem_range.mp hj; omega)
        fun r hr ↦ by have := Finset.mem_range.mp hr; congr 2; omega
  have hg_rec : ∀ m : ℕ,
      g m = c m + ∑ r ∈ Finset.range k, if r + 1 ≤ m then g (m - (r + 1)) else 0 := fun m ↦ by
    have hsum_eq : ∑ r ∈ Finset.range k, (if r + 1 ≤ m then g (m - (r + 1)) else 0) =
        ∑ r ∈ Finset.range k, ∑ t ∈ Finset.range m,
          if r + 1 ≤ m - t then u (m - t - (r + 1)) * c t else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hrm : r + 1 ≤ m
      · rw [ite_eq_left hrm]; dsimp only [g]
        rw [← Finset.sum_subset (s₁ := Finset.range (m - (r + 1) + 1)) (s₂ := Finset.range m)
          (Finset.range_mono (by omega)) fun t ht hnot ↦ by
            have := Finset.mem_range.mp ht
            have : m - (r + 1) + 1 ≤ t := by rw [Finset.mem_range] at hnot; omega
            rw [ite_eq_right (by omega)]]
        exact Finset.sum_congr rfl fun t ht ↦ by
          have := Finset.mem_range.mp ht
          rw [ite_eq_left (by omega), show m - (r + 1) - t = m - t - (r + 1) by omega]
      · rw [ite_eq_right hrm]; exact (Finset.sum_eq_zero fun t _ ↦ ite_eq_right (by omega)).symm
    rw [hsum_eq, Finset.sum_comm]
    have hinner : ∀ t ∈ Finset.range m,
        (∑ r ∈ Finset.range k, if r + 1 ≤ m - t then u (m - t - (r + 1)) * c t else 0) =
          u (m - t) * c t := fun t ht ↦ by
      have hmt : 1 ≤ m - t := by have := Finset.mem_range.mp ht; omega
      have hmul : ∑ r ∈ Finset.range k, (if r + 1 ≤ m - t then u (m - t - (r + 1)) * c t else 0) =
          (∑ r ∈ Finset.range k, if r + 1 ≤ m - t then u (m - t - (r + 1)) else 0) * c t := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
      rw [hmul, hu_step (m - t) hmt]
    rw [Finset.sum_congr rfl hinner]; dsimp only [g]
    rw [Finset.sum_range_succ, Nat.sub_self, show u 0 = 1 from hu0, one_mul, add_comm]
  change f n = g n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [hf n, hg_rec n]; congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by
      split_ifs with hr
      · exact ih (n - (r + 1)) (by omega)
      · rfl

private theorem sum_Icc_zpow_kbonacciDomRoot {k : ℕ} (hk : 2 ≤ k) :
    ∑ j ∈ Finset.Icc 1 k, (kbonacciDomRoot k) ^ (-(j : ℤ)) = 1 := by
  rw [← sum_inv_pow_kbonacciDomRoot hk]
  exact Finset.sum_nbij' (· - 1) (· + 1)
    (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
    (fun r hr ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩)
    (fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega) (fun _ _ ↦ by omega) fun j hj ↦ by
      have hj1 := (Finset.mem_Icc.mp hj).1
      rw [show j - 1 + 1 = j by omega, zpow_neg, zpow_natCast, inv_pow]

private theorem weighted_inv_pow_sum_sub_one {k : ℕ} (hk : 2 ≤ k) :
    ∑ r ∈ Finset.range k, (r : ℝ) * (kbonacciDomRoot k) ^ (-((r + 1 : ℕ) : ℤ)) =
      kbonacciLekkerkerkerConst k / kbonacciBinetCoeff k := by
  have ha1_pos : 0 < kbonacciBinetCoeff k := (kbonacciBinetCoeff_mem_Ioo hk).1
  have h2 : ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * (kbonacciDomRoot k) ^ (-(j : ℤ)) =
      (kbonacciBinetCoeff k)⁻¹ := by rw [kbonacciBinetCoeff_def, one_div, inv_inv]
  have hbij : ∑ r ∈ Finset.range k, (r : ℝ) * (kbonacciDomRoot k) ^ (-((r + 1 : ℕ) : ℤ)) =
      ∑ j ∈ Finset.Icc 1 k, ((j : ℝ) - 1) * (kbonacciDomRoot k) ^ (-(j : ℤ)) :=
    Finset.sum_nbij' (· + 1) (· - 1)
      (fun r hr ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun _ _ ↦ by omega) (fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega) fun r _ ↦ by
        push_cast; ring
  rw [hbij]; simp_rw [sub_mul, one_mul]
  rw [Finset.sum_sub_distrib, h2, sum_Icc_zpow_kbonacciDomRoot hk, kbonacciLekkerkerkerConst_def]
  field_simp [ha1_pos.ne']

private theorem totalGaps_asymptotic_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ K > 0, ∀ n : ℕ, 1 ≤ n →
      |(totalGaps k hk n : ℝ) -
        (n : ℝ) * kbonacciBinetCoeff k * kbonacciLekkerkerkerConst k *
          (kbonacciDomRoot k - 1) * kbonacciDomRoot k ^ n| ≤
        K * kbonacciDomRoot k ^ n := by
  obtain ⟨hlam_gt1, hlam_pos, _, ha1_pos, hcLek_pos⟩ := kbonacci_constants_pos hk
  set lam := kbonacciDomRoot k; set a1 := kbonacciBinetCoeff k
  set cLek := kbonacciLekkerkerkerConst k
  obtain ⟨ρ, hρ_pos, hρ_lt1, C_u, hCu_pos, hCu⟩ := kbonacciNat_binet_bound hk
  have hc_tail : ∃ C_c > 0, ∀ t ≥ k, |onesForcing k t - (cLek * lam) * lam ^ t| ≤ C_c * ρ ^ t := by
    let C_c : ℝ := 1 + C_u * ∑ r ∈ Finset.range k, (r : ℝ) * ρ ^ (-(r : ℤ))
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.range k, (r : ℝ) * ρ ^ (-(r : ℤ)) :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (Nat.cast_nonneg r) (zpow_pos hρ_pos _).le
    refine ⟨C_c, by dsimp [C_c]; nlinarith, fun t ht ↦ ?_⟩
    have hlead : (cLek * lam) * lam ^ t =
        ∑ r ∈ Finset.range k, (r : ℝ) * (a1 * lam ^ (t - r)) := by
      have hterm : ∀ r ∈ Finset.range k, (r : ℝ) * (a1 * lam ^ (t - r)) =
          (a1 * lam ^ (t + 1)) * ((r : ℝ) * lam ^ (-((r + 1 : ℕ) : ℤ))) := fun r hr ↦ by
        have hrk : r < k := Finset.mem_range.mp hr
        have hpow : lam ^ (t + 1) * lam ^ (-((r + 1 : ℕ) : ℤ)) = lam ^ (t - r) := by
          rw [← zpow_natCast, ← zpow_add₀ hlam_pos.ne',
            show ((t + 1 : ℕ) : ℤ) + -((r + 1 : ℕ) : ℤ) = ((t - r : ℕ) : ℤ) by omega, zpow_natCast]
        rw [← hpow]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, weighted_inv_pow_sum_sub_one hk, pow_succ]
      change cLek * lam * lam ^ t = a1 * (lam ^ t * lam) * (cLek / a1)
      field_simp [ha1_pos.ne']
    have hcf : onesForcing k t =
        ∑ r ∈ Finset.range k, (r : ℝ) * (kbonacciNat k (t - r + 1) : ℝ) := by
      rw [onesForcing, ite_eq_right (by omega), zero_add]
      exact Finset.sum_congr rfl fun r hr ↦ by
        have hrk := Finset.mem_range.mp hr
        rw [ite_eq_left (by omega), show t - (r + 1) + 2 = t - r + 1 by omega]
    rw [hcf, hlead, ← Finset.sum_sub_distrib]
    calc |∑ r ∈ Finset.range k,
            ((r : ℝ) * (kbonacciNat k (t - r + 1) : ℝ) - (r : ℝ) * (a1 * lam ^ (t - r)))|
        ≤ ∑ r ∈ Finset.range k, (r : ℝ) * (C_u * ρ ^ (t - r)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ by
            rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
            exact mul_le_mul_of_nonneg_left (hCu (t - r)) (Nat.cast_nonneg r))
      _ = (C_u * ∑ r ∈ Finset.range k, (r : ℝ) * ρ ^ (-(r : ℤ))) * ρ ^ t := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrk := Finset.mem_range.mp hr
          have hpow : ρ ^ (-(r : ℤ)) * ρ ^ t = ρ ^ (t - r) := by
            rw [← zpow_natCast, ← zpow_add₀ hρ_pos.ne',
              show -(r : ℤ) + (t : ℤ) = ((t - r : ℕ) : ℤ) by omega, zpow_natCast]
          rw [← hpow]; ring
      _ ≤ C_c * ρ ^ t :=
          mul_le_mul_of_nonneg_right (by dsimp [C_c]; linarith) (pow_nonneg hρ_pos.le t)
  obtain ⟨C_c0, hCc0_pos, hCc0⟩ := hc_tail
  obtain ⟨C_c, hCc_pos, hCc⟩ := extend_exp_bound_all hρ_pos hCc0_pos hCc0
  obtain ⟨K_T, hKT_pos, hKT⟩ := convolution_binet_bound hρ_pos.le hlam_pos (by linarith)
    hCu_pos.le hCc_pos.le hCu hCc
  have hT_eq : ∀ n : ℕ, (totalAvoidingOnes k n : ℝ) =
      ∑ t ∈ Finset.range (n + 1), (kbonacciNat k (n - t + 1) : ℝ) * onesForcing k t :=
    kbonacci_convolution_inversion hk (totalAvoidingOnes_rec hk)
  have hW_bound : ∀ n : ℕ, 1 ≤ n → (Fintype.card (ValidWord n k) : ℝ) ≤
      (a1 * (lam - 1) + 2 * C_u) * lam ^ n := fun n hn ↦ by
    have hcard : (Fintype.card (ValidWord n k) : ℝ) =
        (kbonacciNat k (n + 2) : ℝ) - (kbonacciNat k (n + 1) : ℝ) := by
      rw [card_validWord hk hn, Nat.cast_sub (kbonacciNat_lt_succ_of_one_le hk hn).le]
    have hρn : ρ ^ n ≤ lam ^ n := pow_le_pow_left₀ hρ_pos.le (by linarith) n
    have hρn1 : ρ ^ (n + 1) ≤ lam ^ n := by rw [pow_succ]; nlinarith [pow_nonneg hρ_pos.le n]
    have h1 : (kbonacciNat k (n + 2) : ℝ) - a1 * (lam ^ n * lam) ≤ C_u * ρ ^ (n + 1) := by
      have := (abs_le.mp (hCu (n + 1))).2; rw [pow_succ] at this; exact this
    have h2 := (abs_le.mp (hCu n)).1
    rw [hcard]; nlinarith
  let K : ℝ := 2 * K_T + a1 * cLek * lam + (a1 * (lam - 1) + 2 * C_u)
  refine ⟨K, by dsimp [K]; nlinarith [mul_pos ha1_pos hcLek_pos], fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have htot_eq : (totalGaps k hk (m + 1) : ℝ) = (totalAvoidingOnes k (m + 1) : ℝ) -
      (totalAvoidingOnes k m : ℝ) - (Fintype.card (ValidWord (m + 1) k) : ℝ) := by
    have h1r : (totalAvoidingOnes k (m + 1) : ℝ) =
        (totalAvoidingOnes k m : ℝ) + (totalFixedOnes k (m + 1) : ℝ) := by
      exact_mod_cast totalAvoidingOnes_succ hk m
    have h2r : (totalGaps k hk (m + 1) : ℝ) + (Fintype.card (ValidWord (m + 1) k) : ℝ) =
        (totalFixedOnes k (m + 1) : ℝ) := by
      exact_mod_cast totalGaps_add_card_eq_totalFixedOnes hk (by omega : 1 ≤ m + 1)
    linarith
  set e1 := (totalAvoidingOnes k (m + 1) : ℝ) -
    ((m + 1 + 1 : ℕ) : ℝ) * (a1 * (cLek * lam)) * lam ^ (m + 1)
  set e0 := (totalAvoidingOnes k m : ℝ) - ((m + 1 : ℕ) : ℝ) * (a1 * (cLek * lam)) * lam ^ m
  have hT1 : |e1| ≤ K_T * lam ^ (m + 1) := by simpa [e1, hT_eq] using hKT (m + 1)
  have hT0_raw : |e0| ≤ K_T * lam ^ m := by simpa [e0, hT_eq] using hKT m
  have hT0 : |e0| ≤ K_T * lam ^ (m + 1) := hT0_raw.trans (mul_le_mul_of_nonneg_left
    (by rw [pow_succ]; nlinarith [pow_nonneg hlam_pos.le m]) hKT_pos.le)
  have hdiff : (totalGaps k hk (m + 1) : ℝ) -
      ((m + 1 : ℕ) : ℝ) * a1 * cLek * (lam - 1) * lam ^ (m + 1) =
      e1 - e0 + a1 * cLek * lam * lam ^ (m + 1) - (Fintype.card (ValidWord (m + 1) k) : ℝ) := by
    dsimp [e1, e0]; rw [htot_eq]; push_cast; rw [pow_succ lam m]; ring
  have hW_nn : 0 ≤ (Fintype.card (ValidWord (m + 1) k) : ℝ) := Nat.cast_nonneg _
  have hW_le := hW_bound (m + 1) (by omega)
  have hpos_term : 0 ≤ a1 * cLek * lam * lam ^ (m + 1) := by positivity
  rw [hdiff]
  have htri : |e1 - e0 + a1 * cLek * lam * lam ^ (m + 1) -
        (Fintype.card (ValidWord (m + 1) k) : ℝ)| ≤
      |e1| + |e0| + a1 * cLek * lam * lam ^ (m + 1) + (Fintype.card (ValidWord (m + 1) k) : ℝ) := by
    linarith [abs_sub (e1 - e0 + a1 * cLek * lam * lam ^ (m + 1))
        (Fintype.card (ValidWord (m + 1) k) : ℝ),
      abs_add_le (e1 - e0) (a1 * cLek * lam * lam ^ (m + 1)), abs_sub e1 e0,
      abs_of_nonneg hpos_term, abs_of_nonneg hW_nn]
  dsimp [K]; linarith

/-- Leading asymptotic growth of the total number of spacing gaps `N_{\mathrm{gaps}}(n)` on
`D_n \ D_{n-1}`: `N_{\mathrm{gaps}}(n) / (n a₁ (λ₁ - 1) λ₁^n) → C_{\mathrm{Lek}}` as `n → ∞`. -/
theorem tendsto_totalGaps_div {k : ℕ} (hk : 2 ≤ k) :
    Tendsto
      (fun n : ℕ ↦ (totalGaps k hk n : ℝ) /
        ((n : ℝ) * kbonacciBinetCoeff k * (kbonacciDomRoot k - 1) * kbonacciDomRoot k ^ n))
      atTop (𝓝 (kbonacciLekkerkerkerConst k)) := by
  obtain ⟨_, hlam_pos, hsub_pos, ha1_pos, _⟩ := kbonacci_constants_pos hk
  set lam := kbonacciDomRoot k; set a1 := kbonacciBinetCoeff k
  set cLek := kbonacciLekkerkerkerConst k
  obtain ⟨K, hK_pos, hK⟩ := totalGaps_asymptotic_bound hk
  refine tendsto_of_abs_sub_le_div_nat (N₀ := 1) (C := K / (a1 * (lam - 1))) (by positivity) ?_
  intro n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < (n : ℝ) * a1 * (lam - 1) * lam ^ n := by positivity
  have hsub : (totalGaps k hk n : ℝ) / ((n : ℝ) * a1 * (lam - 1) * lam ^ n) - cLek =
      ((totalGaps k hk n : ℝ) - (n : ℝ) * a1 * cLek * (lam - 1) * lam ^ n) /
        ((n : ℝ) * a1 * (lam - 1) * lam ^ n) := by field_simp [hden_pos.ne']
  rw [hsub, abs_div, abs_of_pos hden_pos]
  calc |(totalGaps k hk n : ℝ) - (n : ℝ) * a1 * cLek * (lam - 1) * lam ^ n| /
          ((n : ℝ) * a1 * (lam - 1) * lam ^ n)
      ≤ (K * lam ^ n) / ((n : ℝ) * a1 * (lam - 1) * lam ^ n) :=
        div_le_div_of_nonneg_right (hK n hn) hden_pos.le
    _ = (K / (a1 * (lam - 1))) / (n : ℝ) := by
        field_simp [hden_pos.ne', hn_pos.ne', ha1_pos.ne', hsub_pos.ne', (pow_pos hlam_pos n).ne']

/-! ### 3. Exact Combinatorial Identity for `gapLengthCount k hk n l` -/

/-- Predicate that a valid binary word `w ∈ W_{n,k}` exhibits a gap of length `l` starting at
`0`-based position `i`: `w_i = 1`, `w_{i+l} = 1`, and `w_{i+j} = 0` for all `0 < j < l`. -/
def HasWordGap {n k : ℕ} (w : ValidWord n k) (l i : ℕ) : Prop :=
  ∃ hi : i + l < n,
    w.1 ⟨i, by omega⟩ = 1 ∧
    (∀ j : ℕ, 0 < j → ∀ hjl : j < l, w.1 ⟨i + j, by omega⟩ = 0) ∧
    w.1 ⟨i + l, hi⟩ = 1

/-- Unfolding characterization of `HasWordGap`. -/
theorem hasWordGap_iff {n k : ℕ} {w : ValidWord n k} {l i : ℕ} :
    HasWordGap w l i ↔
      ∃ hi : i + l < n,
        w.1 ⟨i, by omega⟩ = 1 ∧
        (∀ j : ℕ, 0 < j → ∀ hjl : j < l, w.1 ⟨i + j, by omega⟩ = 0) ∧
        w.1 ⟨i + l, hi⟩ = 1 :=
  Iff.rfl

instance instDecidableHasWordGap {n k : ℕ} (w : ValidWord n k) (l i : ℕ) :
    Decidable (HasWordGap w l i) :=
  if hi : i + l < n then
    decidable_of_iff
      (w.1 ⟨i, by omega⟩ = 1 ∧
        (∀ j : Fin l, 0 < j.1 → w.1 ⟨i + j.1, by have := j.2; omega⟩ = 0) ∧
        w.1 ⟨i + l, hi⟩ = 1)
      ⟨fun h ↦ hasWordGap_iff.mpr ⟨hi, h.1, fun j hj0 hjl ↦ h.2.1 ⟨j, hjl⟩ hj0, h.2.2⟩,
       fun h ↦ let ⟨_, h1, h2, h3⟩ := hasWordGap_iff.mp h; ⟨h1, fun j hj0 ↦ h2 j.1 hj0 j.2, h3⟩⟩
  else isFalse fun h ↦ hi (hasWordGap_iff.mp h).1

private def wordToRepLocal {n : ℕ} (w : Fin n → Fin 2) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.Icc 1 n)
    (fun i ↦ if h : 1 ≤ i ∧ i ≤ n then (w ⟨n - i, by omega⟩).1 else 0) fun i hi ↦ by
      by_cases h : 1 ≤ i ∧ i ≤ n
      · exact Finset.mem_Icc.mpr h
      · simp [h] at hi

private theorem wordToRepLocal_apply {n : ℕ} (w : Fin n → Fin 2) (i : ℕ) :
    wordToRepLocal w i = if h : 1 ≤ i ∧ i ≤ n then (w ⟨n - i, by omega⟩).1 else 0 := rfl

private theorem isSatisfyingRep_wordToRepLocal {k n : ℕ} (hk : 2 ≤ k) (w : ValidWord n k) :
    IsSatisfyingRep k (wordToRepLocal w.1) := by
  rw [isSatisfyingRep_iff]
  refine ⟨fun i hi ↦ ?_, fun i ↦ ?_, fun m hm hall ↦ ?_⟩
  · have hne := Finsupp.mem_support_iff.mp hi; rw [wordToRepLocal_apply] at hne
    by_cases h : 1 ≤ i ∧ i ≤ n
    · exact h.1
    · simp [h] at hne
  · rw [wordToRepLocal_apply]; split_ifs with h
    · have := (w.1 ⟨n - i, by omega⟩).2; omega
    · exact Nat.zero_le _
  · have htop := hall (k - 1) (by omega); rw [wordToRepLocal_apply] at htop
    have hmn : m + (k - 1) ≤ n := by
      by_contra h
      rw [dite_eq_right (fun h' ↦ h h'.2)] at htop; omega
    refine (isValidWord_iff.mp w.2).2 (n - (m + (k - 1))) (by omega) fun j ↦ ?_
    have hjlt := j.2
    have hr := hall (k - 1 - j.1) (by omega); rw [wordToRepLocal_apply] at hr
    rw [dite_eq_left (by omega : 1 ≤ m + (k - 1 - j.1) ∧ m + (k - 1 - j.1) ≤ n)] at hr
    rw [show (⟨n - (m + (k - 1 - j.1)), by omega⟩ : Fin n) =
        ⟨n - (m + (k - 1)) + j.1, by omega⟩ from Fin.ext (by dsimp; omega)] at hr
    exact Fin.ext hr

private def shellWordEquiv {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ShellVec k hk n ≃ ValidWord n k where
  toFun v :=
    ⟨fun t ↦ if satisfyingRep k hk v.1 (n - t.1) = 1 then 1 else 0, by
      rw [isValidWord_iff]
      have hJ : maxKbonacciIndex k hk v.1 = n := (mem_exactIndexFinset hk hn).mp v.2
      have hv0 : v.1 ≠ 0 := (maxKbonacciIndex_pos_iff hk).mp (by omega)
      have hmem_n : n ∈ (satisfyingRep k hk v.1).support := by
        have hm := mem_support_maxKbonacciIndex hk hv0; rwa [hJ] at hm
      have hc := isSatisfyingRep_iff.mp (satisfyingRep_isSatisfyingRep hk v.1)
      have hcn : satisfyingRep k hk v.1 n = 1 := by
        have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem_n); have := hc.2.1 n; omega
      refine ⟨⟨by omega, by simp [hcn]⟩, fun m hmk hall ↦ ?_⟩
      refine hc.2.2 (n - m - k + 1) (by omega) fun r hr ↦ ?_
      have hj := hall ⟨k - 1 - r, by omega⟩; simp only at hj
      split_ifs at hj with hc1
      · convert hc1 using 2; omega
      · exact absurd hj (by decide)⟩
  invFun w :=
    ⟨vecRepEval k (wordToRepLocal w.1), by
      have hsr_eq : satisfyingRep k hk (vecRepEval k (wordToRepLocal w.1)) = wordToRepLocal w.1 :=
        (eq_satisfyingRep_of_isSatisfyingRepOf hk
          (isSatisfyingRepOf_iff.mpr ⟨isSatisfyingRep_wordToRepLocal hk w, rfl⟩)).symm
      rw [mem_exactIndexFinset hk hn]; refine le_antisymm ?_ ?_
      · rw [maxKbonacciIndex_le_iff hk, hsr_eq]; intro i hi
        have hne := Finsupp.mem_support_iff.mp hi; rw [wordToRepLocal_apply] at hne
        by_cases h : 1 ≤ i ∧ i ≤ n
        · exact h.2
        · simp [h] at hne
      · rw [maxKbonacciIndex_def, hsr_eq]
        refine Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr ?_); rw [wordToRepLocal_apply]
        obtain ⟨h0, hw0⟩ := (isValidWord_iff.mp w.2).1
        rw [dite_eq_left ⟨hn, le_rfl⟩]
        rw [show (⟨n - n, by omega⟩ : Fin n) = ⟨0, h0⟩ from Fin.ext (by dsimp; omega), hw0]; decide⟩
  left_inv v := by
    apply Subtype.ext; dsimp only
    have hsupp := (maxKbonacciIndex_le_iff hk).mp (le_of_eq ((mem_exactIndexFinset hk hn).mp v.2))
    have hc := isSatisfyingRep_iff.mp (satisfyingRep_isSatisfyingRep hk v.1)
    suffices h : wordToRepLocal (fun t : Fin n ↦
        if satisfyingRep k hk v.1 (n - t.1) = 1 then (1 : Fin 2) else 0) =
        satisfyingRep k hk v.1 by rw [h, vecRepEval_satisfyingRep]
    ext i; rw [wordToRepLocal_apply]; by_cases hb : 1 ≤ i ∧ i ≤ n
    · rw [dite_eq_left hb]; simp only [show n - (n - i) = i by omega]
      have := hc.2.1 i; split_ifs <;> [change 1 = _; change 0 = _] <;> omega
    · rw [dite_eq_right hb]; symm; by_contra hne
      exact hb ⟨hc.1 i (Finsupp.mem_support_iff.mpr hne), hsupp i (Finsupp.mem_support_iff.mpr hne)⟩
  right_inv w := by
    apply Subtype.ext; ext t; dsimp only
    have hsr_eq : satisfyingRep k hk (vecRepEval k (wordToRepLocal w.1)) = wordToRepLocal w.1 :=
      (eq_satisfyingRep_of_isSatisfyingRepOf hk
        (isSatisfyingRepOf_iff.mpr ⟨isSatisfyingRep_wordToRepLocal hk w, rfl⟩)).symm
    rw [hsr_eq, wordToRepLocal_apply, dite_eq_left (by omega : 1 ≤ n - t.1 ∧ n - t.1 ≤ n)]
    rw [show (⟨n - (n - t.1), by omega⟩ : Fin n) = t from Fin.ext (by dsimp; omega)]
    have := (w.1 t).2; split_ifs <;> [change 1 = _; change 0 = _] <;> omega

private theorem shellWordEquiv_eq_one_iff {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (v : ShellVec k hk n) (t : Fin n) :
    (shellWordEquiv hk hn v).1 t = 1 ↔ n - t.1 ∈ (satisfyingRep k hk v.1).support := by
  have hc := isSatisfyingRep_iff.mp (satisfyingRep_isSatisfyingRep hk v.1)
  change (if satisfyingRep k hk v.1 (n - t.1) = 1 then (1 : Fin 2) else 0) = 1 ↔ _
  rw [Finsupp.mem_support_iff]; have hle := hc.2.1 (n - t.1)
  split_ifs with h1 <;> constructor <;> intro h <;> omega

private theorem shellWordEquiv_eq_zero_iff {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (v : ShellVec k hk n) (t : Fin n) :
    (shellWordEquiv hk hn v).1 t = 0 ↔ n - t.1 ∉ (satisfyingRep k hk v.1).support := by
  have h := shellWordEquiv_eq_one_iff hk hn v t
  have hlt := ((shellWordEquiv hk hn v).1 t).2
  constructor
  · intro h0 hmem; have h1 := h.mpr hmem; rw [h0] at h1; exact absurd h1 (by decide)
  · intro hnot; by_contra hne
    have hne' : ((shellWordEquiv hk hn v).1 t).1 ≠ 0 := fun hz ↦ hne (Fin.ext hz)
    exact hnot (h.mp (Fin.ext (by omega)))

private theorem count_ofFn_eq_card_filter :
    ∀ {m : ℕ} (f : Fin m → ℕ) (l : ℕ),
      (List.ofFn f).count l = (Finset.univ.filter fun j : Fin m ↦ f j = l).card
  | 0, _, _ => by simp
  | m + 1, f, l => by
    rw [List.ofFn_succ, List.count_cons, count_ofFn_eq_card_filter (fun j : Fin m ↦ f j.succ) l]
    have huniv : (Finset.univ.filter fun j : Fin (m + 1) ↦ f j = l) =
        (if f 0 = l then {0} else ∅) ∪
          (Finset.univ.filter fun j : Fin m ↦ f j.succ = l).map
            ⟨Fin.succ, Fin.succ_injective m⟩ := by
      ext j; cases j using Fin.cases with
      | zero => by_cases h0 : f 0 = l <;> simp [h0]
      | succ i => by_cases h0 : f 0 = l <;> simp [h0]
    rw [huniv, Finset.card_union_of_disjoint, Finset.card_map]
    · by_cases h0 : f 0 = l
      · simp [h0, add_comm]
      · simp [h0, beq_false_of_ne h0]
    · split_ifs
      · simp
      · exact Finset.disjoint_empty_left _

private theorem count_srGaps_eq_card_hasWordGap {k n l : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hl : 1 ≤ l) (v : ShellVec k hk n) :
    (srGaps k hk v.1).count l =
      ((Finset.range (n - l)).filter fun i ↦ HasWordGap (shellWordEquiv hk hn v) l i).card := by
  have hpair : (srOrderedIndices k hk v.1).Pairwise (· < ·) := pairwise_lt_srOrderedIndices k hk v.1
  have hlt_idx : ∀ {a b : ℕ} (ha : a < (srOrderedIndices k hk v.1).length)
      (hb : b < (srOrderedIndices k hk v.1).length),
      (srOrderedIndices k hk v.1)[a]'ha < (srOrderedIndices k hk v.1)[b]'hb → a < b := by
    intro a b ha hb hlt
    by_contra hle; push Not at hle; rcases hle.eq_or_lt with rfl | hba
    · omega
    · have := List.pairwise_iff_getElem.mp hpair b a hb ha hba; omega
  have hsupp_le := (maxKbonacciIndex_le_iff hk).mp (le_of_eq ((mem_exactIndexFinset hk hn).mp v.2))
  have hc := isSatisfyingRep_iff.mp (satisfyingRep_isSatisfyingRep hk v.1)
  have hL_mem : ∀ (p : ℕ) (hp : p < (srOrderedIndices k hk v.1).length),
      1 ≤ (srOrderedIndices k hk v.1)[p]'hp ∧ (srOrderedIndices k hk v.1)[p]'hp ≤ n :=
    fun p hp ↦ by
      have hmem := (mem_srOrderedIndices hk).mp (List.getElem_mem hp)
      exact ⟨hc.1 _ hmem, hsupp_le _ hmem⟩
  rw [srGaps_def, count_ofFn_eq_card_filter]
  refine Finset.card_bij
    (fun (j : Fin ((srOrderedIndices k hk v.1).length - 1)) _ ↦
      n - (srOrderedIndices k hk v.1)[j.1 + 1]'(by omega))
    (fun j hj ↦ ?_) (fun j₁ _ j₂ _ heq ↦ ?_) (fun i hi ↦ ?_)
  · have hj_eq : (srOrderedIndices k hk v.1)[j.1 + 1]'(by omega) -
        (srOrderedIndices k hk v.1)[j.1]'(by omega) = l := (Finset.mem_filter.mp hj).2
    have hj_lt : (srOrderedIndices k hk v.1)[j.1]'(by omega) <
        (srOrderedIndices k hk v.1)[j.1 + 1]'(by omega) :=
      List.pairwise_iff_getElem.mp hpair j.1 (j.1 + 1) (by omega) (by omega) (by omega)
    obtain ⟨h0_ge, _⟩ := hL_mem j.1 (by omega)
    obtain ⟨_, h1_le⟩ := hL_mem (j.1 + 1) (by omega)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, ?_, ?_, ?_⟩⟩
    · rw [shellWordEquiv_eq_one_iff,
        show n - (n - (srOrderedIndices k hk v.1)[j.1 + 1]'(by omega)) =
          (srOrderedIndices k hk v.1)[j.1 + 1]'(by omega) by omega]
      exact (mem_srOrderedIndices hk).mp (List.getElem_mem _)
    · intro r hr0 hrl; rw [shellWordEquiv_eq_zero_iff]; intro hmem_r
      obtain ⟨p, hp, hLp⟩ := List.getElem_of_mem ((mem_srOrderedIndices hk).mpr hmem_r)
      dsimp only at hLp
      have hjp := hlt_idx (a := j.1) (b := p) (by omega) hp (by omega)
      have hpj1 := hlt_idx (a := p) (b := j.1 + 1) hp (by omega) (by omega)
      omega
    · rw [shellWordEquiv_eq_one_iff,
        show n - (n - (srOrderedIndices k hk v.1)[j.1 + 1]'(by omega) + l) =
          (srOrderedIndices k hk v.1)[j.1]'(by omega) by omega]
      exact (mem_srOrderedIndices hk).mp (List.getElem_mem _)
  · obtain ⟨_, h1_le⟩ := hL_mem (j₁.1 + 1) (by omega)
    obtain ⟨_, h2_le⟩ := hL_mem (j₂.1 + 1) (by omega)
    have hval_eq : (srOrderedIndices k hk v.1)[j₁.1 + 1]'(by omega) =
        (srOrderedIndices k hk v.1)[j₂.1 + 1]'(by omega) := by omega
    by_contra hne; have hne' : j₁.1 + 1 ≠ j₂.1 + 1 := fun h ↦ hne (Fin.ext (by omega))
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have := List.pairwise_iff_getElem.mp hpair (j₁.1 + 1) (j₂.1 + 1) (by omega) (by omega) hlt
      omega
    · have := List.pairwise_iff_getElem.mp hpair (j₂.1 + 1) (j₁.1 + 1) (by omega) (by omega) hgt
      omega
  · obtain ⟨_, ⟨hil, hwi, hmid, hwil⟩⟩ := Finset.mem_filter.mp hi
    obtain ⟨p, hp, hLp⟩ := List.getElem_of_mem
      ((mem_srOrderedIndices hk).mpr ((shellWordEquiv_eq_one_iff hk hn v ⟨i, by omega⟩).mp hwi))
    obtain ⟨q, hq, hLq⟩ := List.getElem_of_mem
      ((mem_srOrderedIndices hk).mpr ((shellWordEquiv_eq_one_iff hk hn v ⟨i + l, hil⟩).mp hwil))
    change (srOrderedIndices k hk v.1)[p]'hp = n - i at hLp
    change (srOrderedIndices k hk v.1)[q]'hq = n - (i + l) at hLq
    have hqlp : q < p := hlt_idx hq hp (by omega)
    have hpeq : p = q + 1 := by
      by_contra hne
      have hgt := List.pairwise_iff_getElem.mp hpair q (q + 1) hq (by omega) (by omega)
      have hlt := List.pairwise_iff_getElem.mp hpair (q + 1) p (by omega) hp (by omega)
      let r : ℕ := (n - i) - (srOrderedIndices k hk v.1)[q + 1]'(by omega)
      have hnot := (shellWordEquiv_eq_zero_iff hk hn v ⟨i + r, by omega⟩).mp
        (hmid r (by dsimp [r]; omega) (by dsimp [r]; omega))
      have hmem_q1 := (mem_srOrderedIndices hk).mp
        (List.getElem_mem (l := srOrderedIndices k hk v.1) (n := q + 1) (by omega))
      exact hnot (by rwa [show n - (i + r) = (srOrderedIndices k hk v.1)[q + 1]'(by omega) by
        dsimp [r]; omega])
    have hL1 : (srOrderedIndices k hk v.1)[q + 1]'(by omega) = n - i := by simpa [hpeq] using hLp
    refine ⟨⟨q, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · dsimp only; omega
    · dsimp only; omega

/-- Exact word-level counting identity for `gapLengthCount k hk n l` (`1 ≤ n`, `1 ≤ l`). -/
theorem gapLengthCount_eq_sum_card_hasWordGap {k n l : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hl : 1 ≤ l) :
    gapLengthCount k hk n l =
      ∑ i ∈ Finset.range (n - l), Fintype.card {w : ValidWord n k // HasWordGap w l i} := by
  rw [gapLengthCount_def, ← Finset.sum_attach (exactIndexFinset k hk n)]
  have h1 : ∑ v ∈ (exactIndexFinset k hk n).attach, (srGaps k hk v.1).count l =
      ∑ v : ShellVec k hk n,
        ((Finset.range (n - l)).filter fun i ↦ HasWordGap (shellWordEquiv hk hn v) l i).card :=
    Finset.sum_congr rfl fun v _ ↦ count_srGaps_eq_card_hasWordGap hk hn hl v
  rw [h1, Equiv.sum_comp (shellWordEquiv hk hn)
    (fun w ↦ ((Finset.range (n - l)).filter fun i ↦ HasWordGap w l i).card)]
  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Fintype.card_subtype, Finset.card_filter]

private def hasWordGapEquiv {k n l i : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (hi : i < n - l) :
    {w : ValidWord n k // HasWordGap w l i} ≃
      {u : ValidWord (i + 1) k // u.1 ⟨i, by omega⟩ = 1} × ValidWord (n - i - l) k where
  toFun w :=
    (⟨⟨fun t ↦ w.1.1 ⟨t.1, by omega⟩, by
        rw [isValidWord_iff]
        obtain ⟨⟨_, hw0⟩, hno⟩ := isValidWord_iff.mp w.1.2
        exact ⟨⟨by omega, hw0⟩, fun m hmk hall ↦ hno m (by omega) fun j ↦ hall j⟩⟩,
      w.2.2.1⟩,
     ⟨fun t ↦ w.1.1 ⟨i + l + t.1, by omega⟩, by
        rw [isValidWord_iff]
        obtain ⟨_, hno⟩ := isValidWord_iff.mp w.1.2
        refine ⟨⟨by omega, by simpa using w.2.2.2.2⟩, fun m hmk hall ↦
          hno (i + l + m) (by omega) fun j ↦
            (congrArg w.1.1 (Fin.ext (by dsimp; omega))).symm.trans (hall j)⟩⟩)
  invFun p :=
    let f : Fin n → Fin 2 := fun t ↦
      if h1 : t.1 ≤ i then p.1.1.1 ⟨t.1, by omega⟩
      else if h2 : t.1 < i + l then 0
      else p.2.1 ⟨t.1 - (i + l), by omega⟩
    have hf_mid : ∀ (t : Fin n), i < t.1 → t.1 < i + l → f t = 0 := fun t ht1 ht2 ↦ by
      dsimp [f]; rw [dite_eq_right (by omega), dite_eq_left ht2]
    ⟨⟨f, by
      rw [isValidWord_iff]
      obtain ⟨⟨_, hu0⟩, huno⟩ := isValidWord_iff.mp p.1.1.2
      obtain ⟨⟨_, hv0⟩, hvno⟩ := isValidWord_iff.mp p.2.2
      refine ⟨⟨by omega, by dsimp [f]; exact hu0⟩, fun m hmk hall ↦ ?_⟩
      by_cases hm : m + k ≤ i + 1
      · refine huno m hm fun j ↦ ?_
        have hj := hall j; dsimp [f] at hj
        rwa [dite_eq_left (by have := j.2; omega)] at hj
      · have hm_ge : i + l ≤ m := by
          by_contra hlt
          by_cases hmi : m ≤ i + 1
          · have hj := hall ⟨i + 1 - m, by omega⟩
            have hidx : (⟨m + (i + 1 - m), by omega⟩ : Fin n) = ⟨i + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx, hf_mid ⟨i + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)] at hj
            exact absurd hj (by decide)
          · have hj := hall ⟨0, by omega⟩
            have hidx : (⟨m + 0, by omega⟩ : Fin n) = ⟨m, by omega⟩ := Fin.ext (Nat.add_zero m)
            rw [hidx, hf_mid ⟨m, by omega⟩ (by dsimp; omega) (by dsimp; omega)] at hj
            exact absurd hj (by decide)
        refine hvno (m - (i + l)) (by omega) fun j ↦ ?_
        have hj := hall j; dsimp [f] at hj
        rw [dite_eq_right (by omega), dite_eq_right (by omega)] at hj
        exact (congrArg p.2.1 (Fin.ext (by dsimp; omega))).symm.trans hj⟩,
      ⟨by omega, by dsimp [f]; rw [dite_eq_left le_rfl]; exact p.1.2,
        fun j hj0 hjl ↦ hf_mid ⟨i + j, by omega⟩ (by dsimp; omega) (by dsimp; omega),
        by obtain ⟨_, hv0⟩ := (isValidWord_iff.mp p.2.2).1
           dsimp [f]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
           exact (congrArg p.2.1 (Fin.ext (by dsimp; omega))).trans hv0⟩⟩
  left_inv w := by
    apply Subtype.ext; apply Subtype.ext; funext t; dsimp only
    split_ifs with h1 h2
    · rfl
    · obtain ⟨_, _, hmid, _⟩ := w.2
      have h := hmid (t.1 - i) (by omega) (by omega)
      rw [show (⟨i + (t.1 - i), by omega⟩ : Fin n) = t from Fin.ext (by dsimp; omega)] at h
      exact h.symm
    · exact congrArg w.1.1 (Fin.ext (by dsimp; omega))
  right_inv p := by
    refine Prod.ext (Subtype.ext (Subtype.ext (funext fun t ↦ ?_)))
      (Subtype.ext (funext fun t ↦ ?_))
    · dsimp only; rw [dite_eq_left (by have := t.2; omega)]
    · dsimp only; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      exact congrArg p.2.1 (Fin.ext (by dsimp; omega))

private def validWordEndingZeroEquiv {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    {u : ValidWord (m + 1) k // u.1 ⟨m, by omega⟩ = 0} ≃ ValidWord m k where
  toFun u :=
    ⟨fun t ↦ u.1.1 ⟨t.1, by omega⟩, by
      rw [isValidWord_iff]
      obtain ⟨⟨_, hu0⟩, huno⟩ := isValidWord_iff.mp u.1.2
      exact ⟨⟨by omega, hu0⟩, fun s hsk hall ↦ huno s (by omega) fun j ↦ hall j⟩⟩
  invFun v :=
    ⟨⟨fun t ↦ if h : t.1 < m then v.1 ⟨t.1, h⟩ else 0, by
      rw [isValidWord_iff]
      obtain ⟨⟨_, hv0⟩, hvno⟩ := isValidWord_iff.mp v.2
      refine ⟨⟨by omega, by simp [show 0 < m by omega, hv0]⟩, fun s hsk hall ↦ ?_⟩
      have hsm : s + k ≤ m := by
        by_contra hgt
        have hj := hall ⟨m - s, by omega⟩; dsimp only at hj
        rw [dite_eq_right (by omega)] at hj; exact absurd hj (by decide)
      refine hvno s hsm fun j ↦ ?_
      have hj := hall j; dsimp only at hj
      rwa [dite_eq_left (by have := j.2; omega)] at hj⟩,
      by simp⟩
  left_inv u := by
    apply Subtype.ext; apply Subtype.ext; funext t; dsimp only
    split_ifs with h
    · rfl
    · rw [show t = ⟨m, by omega⟩ from Fin.ext (by dsimp; omega), u.2]
  right_inv v := by
    apply Subtype.ext; funext t; dsimp only; simp [t.2]

private theorem card_validWord_ending_one_zero {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card {u : ValidWord 1 k // u.1 ⟨0, by omega⟩ = 1} = 1 := by
  have hun : Unique {u : ValidWord 1 k // u.1 ⟨0, by omega⟩ = 1} :=
    { default := ⟨⟨fun _ ↦ 1, isValidWord_iff.mpr ⟨⟨by omega, rfl⟩, fun m hmk _ ↦ by omega⟩⟩, rfl⟩
      uniq := fun u ↦ Subtype.ext (Subtype.ext (funext fun t ↦ by
        rw [show t = ⟨0, by omega⟩ from Fin.ext (by have := t.2; omega), u.2])) }
  exact Fintype.card_unique

private theorem card_validWord_ending_one_succ {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    Fintype.card {u : ValidWord (m + 1) k // u.1 ⟨m, by omega⟩ = 1} +
      Fintype.card (ValidWord m k) = Fintype.card (ValidWord (m + 1) k) := by
  classical
  rw [← Fintype.card_congr (validWordEndingZeroEquiv hk hm), Fintype.card_subtype,
    Fintype.card_subtype]
  have hdisj : Disjoint (Finset.univ.filter fun u : ValidWord (m + 1) k ↦ u.1 ⟨m, by omega⟩ = 1)
      (Finset.univ.filter fun u : ValidWord (m + 1) k ↦ u.1 ⟨m, by omega⟩ = 0) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h0 ↦ by rw [h1] at h0; exact absurd h0 (by decide)
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (Finset.univ.filter fun u : ValidWord (m + 1) k ↦ u.1 ⟨m, by omega⟩ = 1) ∪
      (Finset.univ.filter fun u : ValidWord (m + 1) k ↦ u.1 ⟨m, by omega⟩ = 0) = Finset.univ := by
    ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hlt := (u.1 ⟨m, by omega⟩).2
    by_cases h0 : (u.1 ⟨m, by omega⟩).1 = 0
    · exact Or.inr (Fin.ext h0)
    · exact Or.inl (Fin.ext (by omega))
  rw [hunion, Finset.card_univ]

private def validWordEndOneCount (k t : ℕ) : ℕ :=
  Fintype.card {u : ValidWord (t + 1) k // u.1 ⟨t, by omega⟩ = 1}

private theorem gapLengthCount_eq_conv {k n l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (hnl : l < n) :
    gapLengthCount k hk n l =
      ∑ t ∈ Finset.range (n - l),
        validWordEndOneCount k t * Fintype.card (ValidWord (n - l - t) k) := by
  rw [gapLengthCount_eq_sum_card_hasWordGap hk (by omega) (by omega)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htl : t < n - l := Finset.mem_range.mp ht
  rw [Fintype.card_congr (hasWordGapEquiv hk hl htl), Fintype.card_prod, validWordEndOneCount,
    show n - t - l = n - l - t by omega]

/-- Exact combinatorial convolution identity for the number of gaps of length `l ≥ 2` across
`D_n \ D_{n-1}` (`l < n`). -/
theorem gapLengthCount_eq_sum_validWord {k n l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (hnl : l < n) :
    gapLengthCount k hk n l =
      Fintype.card (ValidWord (n - l) k) +
        ∑ m ∈ Finset.Icc 2 (n - l),
          (Fintype.card (ValidWord m k) - Fintype.card (ValidWord (m - 1) k)) *
            Fintype.card (ValidWord (n - m - l + 1) k) := by
  rw [gapLengthCount_eq_conv hk hl hnl]
  have hrange : Finset.range (n - l) = insert 0 (Finset.Icc 1 (n - l - 1)) := by
    ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), validWordEndOneCount,
    card_validWord_ending_one_zero hk, one_mul, Nat.sub_zero]
  congr 1
  refine Finset.sum_nbij' (· + 1) (· - 1)
    (fun t ht ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp ht; omega,
      by have := Finset.mem_Icc.mp ht; omega⟩)
    (fun m hm ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hm; omega,
      by have := Finset.mem_Icc.mp hm; omega⟩)
    (fun _ _ ↦ by omega) (fun m hm ↦ by have := Finset.mem_Icc.mp hm; omega) fun t ht ↦ ?_
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have ht2 : t ≤ n - l - 1 := (Finset.mem_Icc.mp ht).2
  have hsub : validWordEndOneCount k t =
      Fintype.card (ValidWord (t + 1) k) - Fintype.card (ValidWord t k) := by
    have h := card_validWord_ending_one_succ hk ht1; rw [validWordEndOneCount]; omega
  rw [hsub, Nat.add_sub_cancel, show n - (t + 1) - l + 1 = n - l - t by omega]

/-! ### 4. Limiting Spacing Gap Probabilities (Theorem 1.25) -/

/-- Exact limiting spacing gap probability `P(l) = \lim_{n \to \infty} P_n(l)` for `k`-bonacci
vector Zeckendorf representations (`2 ≤ k`). -/
def limitingGapProb (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 =>
    (kbonacciDomRoot k)⁻¹ * (1 / kbonacciLekkerkerkerConst k) *
      (kbonacciDomRoot k * (1 - 2 * kbonacciBinetCoeff k) + kbonacciBinetCoeff k)
  | l + 2 =>
    (kbonacciDomRoot k - 1) ^ 2 * (kbonacciBinetCoeff k / kbonacciLekkerkerkerConst k) *
      (kbonacciDomRoot k)⁻¹ ^ (l + 2)

/-- At `l = 0`, the limiting gap probability vanishes: `P(0) = 0`. -/
@[simp, grind =]
theorem limitingGapProb_zero (k : ℕ) : limitingGapProb k 0 = 0 := by rfl

/-- Closed-form formula for the limiting gap probability at `l = 1`. -/
theorem limitingGapProb_one (k : ℕ) :
    limitingGapProb k 1 =
      (kbonacciDomRoot k)⁻¹ * (1 / kbonacciLekkerkerkerConst k) *
        (kbonacciDomRoot k * (1 - 2 * kbonacciBinetCoeff k) + kbonacciBinetCoeff k) := by rfl

/-- Closed-form geometric formula for the limiting gap probability at `l ≥ 2`. -/
theorem limitingGapProb_of_two_le (k : ℕ) {l : ℕ} (hl : 2 ≤ l) :
    limitingGapProb k l =
      (kbonacciDomRoot k - 1) ^ 2 * (kbonacciBinetCoeff k / kbonacciLekkerkerkerConst k) *
        (kbonacciDomRoot k)⁻¹ ^ l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl; rfl

/-- Negative integer power form of `limitingGapProb` for `l ≥ 2`. -/
theorem limitingGapProb_of_two_le_zpow (k : ℕ) {l : ℕ} (hl : 2 ≤ l) :
    limitingGapProb k l =
      (kbonacciDomRoot k - 1) ^ 2 * (kbonacciBinetCoeff k / kbonacciLekkerkerkerConst k) *
        (kbonacciDomRoot k) ^ (-(l : ℤ)) := by
  rw [limitingGapProb_of_two_le k hl, zpow_neg, zpow_natCast, inv_pow]

/-- Geometric decay with decay constant `λ₁ = kbonacciDomRoot k`:
`P(l + 1) = λ₁⁻¹ * P(l)` for all `l ≥ 2`. -/
theorem limitingGapProb_geometric_decay (k : ℕ) {l : ℕ} (hl : 2 ≤ l) :
    limitingGapProb k (l + 1) = (kbonacciDomRoot k)⁻¹ * limitingGapProb k l := by
  rw [limitingGapProb_of_two_le k (by omega), limitingGapProb_of_two_le k hl, pow_succ]; ring

/-- Strict positivity `0 < P(l)` for every `2 ≤ k` and every `2 ≤ l`. -/
theorem limitingGapProb_pos_of_two_le {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    0 < limitingGapProb k l := by
  rw [limitingGapProb_of_two_le k hl]
  obtain ⟨_, hlam_pos, hsub, ha1, hc⟩ := kbonacci_constants_pos hk
  positivity

/-- At `k = 2` (Zeckendorf decompositions), consecutive summands cannot occur, so `P(1) = 0`. -/
theorem limitingGapProb_one_k2 : limitingGapProb 2 1 = 0 := by
  rw [limitingGapProb_one, kbonacciBinetCoeff_eq_div le_rfl, kbonacciDomRoot_two]
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  generalize Real.goldenRatio = φ at hsq ⊢
  have hden : (((2 : ℕ) : ℝ) + 1) * φ - 2 * (2 : ℕ) = 3 * φ - 4 := by norm_num
  have hne : 3 * φ - 4 ≠ 0 := fun h ↦ by nlinarith
  have hfactor : φ * (1 - 2 * ((φ - 1) / (3 * φ - 4))) + (φ - 1) / (3 * φ - 4) = 0 := by
    apply mul_right_cancel₀ hne
    rw [zero_mul, add_mul, mul_assoc, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hne]
    linear_combination hsq
  rw [hden, hfactor, mul_zero]

/-- For every `k ≥ 3`, gaps of length `1` occur with strictly positive limiting probability. -/
theorem limitingGapProb_one_pos {k : ℕ} (hk : 3 ≤ k) : 0 < limitingGapProb k 1 := by
  have hk2 : 2 ≤ k := by omega
  obtain ⟨_, hlam_pos, _, ha1_pos, hc_pos⟩ := kbonacci_constants_pos hk2
  set lam := kbonacciDomRoot k
  have hsum_j : ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * lam ^ (-(j : ℤ)) = (kbonacciBinetCoeff k)⁻¹ := by
    rw [kbonacciBinetCoeff_def, one_div, inv_inv]
  have hgt : 2 - lam⁻¹ < (kbonacciBinetCoeff k)⁻¹ := by
    have hdiff : (kbonacciBinetCoeff k)⁻¹ - (2 - lam⁻¹) =
        lam⁻¹ + ∑ j ∈ Finset.Icc 1 k, ((j : ℝ) - 2) * lam ^ (-(j : ℤ)) := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_j, sum_Icc_zpow_kbonacciDomRoot hk2]; ring
    have hsplit : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at hdiff
    have h1term : (((1 : ℕ) : ℝ) - 2) * lam ^ (-(1 : ℕ) : ℤ) = -lam⁻¹ := by norm_num
    rw [h1term] at hdiff
    have hpos_rest : 0 < ∑ j ∈ Finset.Icc 2 k, ((j : ℝ) - 2) * lam ^ (-(j : ℤ)) := by
      refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨3, Finset.mem_Icc.mpr ⟨by omega, hk⟩, ?_⟩
      · have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        exact mul_nonneg (by linarith) (zpow_pos hlam_pos _).le
      · exact mul_pos (by norm_num : (0 : ℝ) < ((3 : ℕ) : ℝ) - 2) (zpow_pos hlam_pos _)
    linarith
  have hnum_pos : 0 < lam * (1 - 2 * kbonacciBinetCoeff k) + kbonacciBinetCoeff k := by
    have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hgt hlam_pos) ha1_pos
    have h1 : lam * (2 - lam⁻¹) * kbonacciBinetCoeff k = (2 * lam - 1) * kbonacciBinetCoeff k := by
      field_simp [hlam_pos.ne']
    have h2 : lam * (kbonacciBinetCoeff k)⁻¹ * kbonacciBinetCoeff k = lam := by
      field_simp [ha1_pos.ne']
    rw [h1, h2] at hmul; linarith
  rw [limitingGapProb_one]; positivity

private theorem gapLengthCount_asymptotic_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ K > 0, ∀ n l : ℕ, 2 ≤ l → l < n →
      |(gapLengthCount k hk n l : ℝ) -
        ((n - l : ℕ) : ℝ) * kbonacciBinetCoeff k ^ 2 * (kbonacciDomRoot k - 1) ^ 3 *
          kbonacciDomRoot k ^ (n - l)| ≤
        K * kbonacciDomRoot k ^ (n - l) := by
  obtain ⟨hlam_gt1, hlam_pos, _, _, _⟩ := kbonacci_constants_pos hk
  set lam := kbonacciDomRoot k
  set a1 := kbonacciBinetCoeff k
  obtain ⟨ρ, hρ_pos, hρ_lt1, C_u, hCu_pos, hCu⟩ := kbonacciNat_binet_bound hk
  let w' : ℕ → ℝ := fun s ↦ (Fintype.card (ValidWord (s + 1) k) : ℝ)
  let d : ℕ → ℝ := fun t ↦ (validWordEndOneCount k t : ℝ)
  have hw'_bound : ∀ s : ℕ, |w' s - (a1 * (lam - 1) * lam) * lam ^ s| ≤ (2 * C_u * ρ) * ρ ^ s := by
    intro s
    have hcard : w' s = (kbonacciNat k (s + 3) : ℝ) - (kbonacciNat k (s + 2) : ℝ) := by
      dsimp [w']
      rw [card_validWord hk (by omega : 1 ≤ s + 1),
        Nat.cast_sub (kbonacciNat_lt_succ_of_one_le hk (by omega : 1 ≤ s + 1)).le]
    have hρ2 : C_u * ρ ^ (s + 2) ≤ C_u * ρ ^ (s + 1) :=
      mul_le_mul_of_nonneg_left (by rw [pow_succ]; nlinarith [pow_nonneg hρ_pos.le (s + 1)])
        hCu_pos.le
    have hdiff : w' s - (a1 * (lam - 1) * lam) * lam ^ s =
        ((kbonacciNat k (s + 3) : ℝ) - a1 * lam ^ (s + 2)) -
          ((kbonacciNat k (s + 2) : ℝ) - a1 * lam ^ (s + 1)) := by
      rw [hcard, pow_succ lam (s + 1), pow_succ lam s]; ring
    rw [hdiff]
    have hsum : |((kbonacciNat k (s + 3) : ℝ) - a1 * lam ^ (s + 2)) -
        ((kbonacciNat k (s + 2) : ℝ) - a1 * lam ^ (s + 1))| ≤
        C_u * ρ ^ (s + 2) + C_u * ρ ^ (s + 1) :=
      (abs_sub _ _).trans (add_le_add (hCu (s + 2)) (hCu (s + 1)))
    rw [pow_succ ρ s] at hρ2 hsum; linarith
  have hd_tail : ∀ t ≥ 1, |d t - (a1 * (lam - 1) ^ 2) * lam ^ t| ≤ (4 * C_u) * ρ ^ t := by
    intro t ht
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have hdeq : d (s + 1) = w' (s + 1) - w' s := by
      have hr : (validWordEndOneCount k (s + 1) : ℝ) +
          (Fintype.card (ValidWord (s + 1) k) : ℝ) =
          (Fintype.card (ValidWord (s + 2) k) : ℝ) := by
        rw [validWordEndOneCount]; exact_mod_cast card_validWord_ending_one_succ hk (by omega)
      dsimp [d, w']; linarith
    have hρ1 : (2 * C_u * ρ) * ρ ^ (s + 1) ≤ (2 * C_u * ρ) * ρ ^ s :=
      mul_le_mul_of_nonneg_left (by rw [pow_succ]; nlinarith [pow_nonneg hρ_pos.le s])
        (by positivity)
    have hdiff : d (s + 1) - (a1 * (lam - 1) ^ 2) * lam ^ (s + 1) =
        (w' (s + 1) - (a1 * (lam - 1) * lam) * lam ^ (s + 1)) -
          (w' s - (a1 * (lam - 1) * lam) * lam ^ s) := by
      rw [hdeq, pow_succ lam s]; ring
    rw [hdiff]
    have hsum := (abs_sub _ _).trans (add_le_add (hw'_bound (s + 1)) (hw'_bound s))
    rw [pow_succ ρ s]; linarith
  obtain ⟨C_d, hCd_pos, hCd⟩ := extend_exp_bound_all hρ_pos (by positivity : 0 < 4 * C_u) hd_tail
  obtain ⟨K, hK_pos, hK⟩ := convolution_binet_bound hρ_pos.le hlam_pos (by linarith)
    (by positivity : 0 ≤ 2 * C_u * ρ) hCd_pos.le hw'_bound hCd
  refine ⟨K, hK_pos, fun n l hl hnl ↦ ?_⟩
  set M := n - l - 1
  have hM1 : M + 1 = n - l := by omega
  have hconv_eq : (gapLengthCount k hk n l : ℝ) = ∑ t ∈ Finset.range (M + 1), w' (M - t) * d t := by
    rw [gapLengthCount_eq_conv hk hl hnl, hM1, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hlt := Finset.mem_range.mp ht
    have hidx : n - l - t = M - t + 1 := by dsimp [M]; omega
    rw [Nat.cast_mul, mul_comm, hidx]
  have hlead_eq : ((M + 1 : ℕ) : ℝ) * ((a1 * (lam - 1) * lam) * (a1 * (lam - 1) ^ 2)) * lam ^ M =
      ((n - l : ℕ) : ℝ) * a1 ^ 2 * (lam - 1) ^ 3 * lam ^ (n - l) := by
    rw [← hM1, pow_succ lam M]; ring
  rw [hconv_eq, ← hlead_eq]
  refine (hK M).trans (mul_le_mul_of_nonneg_left ?_ hK_pos.le)
  rw [← hM1, pow_succ lam M]; nlinarith [pow_nonneg hlam_pos.le M]

private theorem tendsto_gapProb_of_two_le {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) :
    Tendsto (fun n : ℕ ↦ gapProb k hk n l) atTop (𝓝 (limitingGapProb k l)) := by
  obtain ⟨_, hlam_pos, hsub_pos, ha1_pos, hcLek_pos⟩ := kbonacci_constants_pos hk
  set lam := kbonacciDomRoot k
  set a1 := kbonacciBinetCoeff k
  set cLek := kbonacciLekkerkerkerConst k
  obtain ⟨K, hK_pos, hK⟩ := gapLengthCount_asymptotic_bound hk
  set Lnum := a1 * (lam - 1) ^ 2 * lam⁻¹ ^ l
  have hnum : Tendsto
      (fun n : ℕ ↦ (gapLengthCount k hk n l : ℝ) / ((n : ℝ) * a1 * (lam - 1) * lam ^ n))
      atTop (𝓝 Lnum) := by
    refine tendsto_of_abs_sub_le_div_nat (N₀ := l + 1)
      (C := ((l : ℝ) * a1 * (lam - 1) ^ 2 + K / (a1 * (lam - 1))) * lam⁻¹ ^ l) (by positivity) ?_
    intro n hn
    have hnl : l < n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_pos : 0 < (n : ℝ) * a1 * (lam - 1) * lam ^ n := by positivity
    have hpow_split := pow_sub_eq_mul_inv_pow hlam_pos.ne' hnl.le
    have hsub_cast : ((n - l : ℕ) : ℝ) = (n : ℝ) - (l : ℝ) := Nat.cast_sub hnl.le
    set err1 := ((gapLengthCount k hk n l : ℝ) -
        ((n - l : ℕ) : ℝ) * a1 ^ 2 * (lam - 1) ^ 3 * lam ^ (n - l)) /
        ((n : ℝ) * a1 * (lam - 1) * lam ^ n)
    set err2 := ((l : ℝ) * a1 * (lam - 1) ^ 2 * lam⁻¹ ^ l) / (n : ℝ)
    have hrew : (gapLengthCount k hk n l : ℝ) / ((n : ℝ) * a1 * (lam - 1) * lam ^ n) - Lnum =
        err1 - err2 := by
      dsimp [err1, err2, Lnum]; rw [hpow_split, hsub_cast]
      field_simp [hden_pos.ne', hn_pos.ne', (pow_pos hlam_pos n).ne', ha1_pos.ne', hsub_pos.ne']
      ring
    have hterm1 : |err1| ≤ (K / (a1 * (lam - 1))) * lam⁻¹ ^ l / (n : ℝ) := by
      dsimp [err1]; rw [abs_div, abs_of_pos hden_pos]
      calc |(gapLengthCount k hk n l : ℝ) -
              ((n - l : ℕ) : ℝ) * a1 ^ 2 * (lam - 1) ^ 3 * lam ^ (n - l)| /
              ((n : ℝ) * a1 * (lam - 1) * lam ^ n)
          ≤ (K * lam ^ (n - l)) / ((n : ℝ) * a1 * (lam - 1) * lam ^ n) :=
            div_le_div_of_nonneg_right (hK n l hl hnl) hden_pos.le
        _ = (K / (a1 * (lam - 1))) * lam⁻¹ ^ l / (n : ℝ) := by
            rw [hpow_split]
            field_simp [hden_pos.ne', hn_pos.ne', (pow_pos hlam_pos n).ne', ha1_pos.ne',
              hsub_pos.ne']
    have hterm2 : |err2| = err2 := abs_of_nonneg (by dsimp [err2]; positivity)
    have hsum : (K / (a1 * (lam - 1))) * lam⁻¹ ^ l / (n : ℝ) + err2 =
        (((l : ℝ) * a1 * (lam - 1) ^ 2 + K / (a1 * (lam - 1))) * lam⁻¹ ^ l) / (n : ℝ) := by
      dsimp [err2]; ring
    rw [hrew]; linarith [abs_sub err1 err2]
  have hdiv := hnum.div (tendsto_totalGaps_div hk) hcLek_pos.ne'
  have hlim : Lnum / cLek = limitingGapProb k l := by
    rw [limitingGapProb_of_two_le k hl]; dsimp [Lnum, lam, a1, cLek]; ring
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hden_pos : 0 < (n : ℝ) * a1 * (lam - 1) * lam ^ n := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  dsimp only [Pi.div_apply]; rw [gapProb_def, div_div_div_cancel_right₀ hden_pos.ne']

private theorem gapProb_eq_zero_of_le {k n l : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (hnl : n ≤ l) :
    gapProb k hk n l = 0 := by
  rw [gapProb_def, gapLengthCount_def]
  have hz : ∑ v ∈ exactIndexFinset k hk n, (srGaps k hk v).count l = 0 :=
    Finset.sum_eq_zero fun v hv ↦ List.count_eq_zero.mpr fun hmem ↦ by
      have := (mem_srGaps_bounds hk hn hv hmem).2; omega
  rw [hz, Nat.cast_zero, zero_div]

private theorem gapProb_uniform_geom_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ M > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ l ≥ 2, gapProb k hk n l ≤ M * (kbonacciDomRoot k)⁻¹ ^ l := by
  obtain ⟨_, hlam_pos, hsub_pos, ha1_pos, hcLek_pos⟩ := kbonacci_constants_pos hk
  set lam := kbonacciDomRoot k
  set a1 := kbonacciBinetCoeff k
  set cLek := kbonacciLekkerkerkerConst k
  obtain ⟨K_g, hKg_pos, hKg⟩ := gapLengthCount_asymptotic_bound hk
  have hev : ∀ᶠ n : ℕ in atTop,
      cLek / 2 < (totalGaps k hk n : ℝ) / ((n : ℝ) * a1 * (lam - 1) * lam ^ n) :=
    (tendsto_totalGaps_div hk).eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
  let M : ℝ := 2 * (a1 ^ 2 * (lam - 1) ^ 3 + K_g) / (cLek * a1 * (lam - 1))
  refine ⟨M, by dsimp [M]; positivity, max N₁ 1, fun n hn l hl ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₁ 1) hn
  by_cases hnl : l < n
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_pos : 0 < (n : ℝ) * a1 * (lam - 1) * lam ^ n := by positivity
    have hlow : (cLek / 2) * ((n : ℝ) * a1 * (lam - 1) * lam ^ n) < (totalGaps k hk n : ℝ) :=
      (lt_div_iff₀ hden_pos).mp (hN₁ n (le_trans (le_max_left N₁ 1) hn))
    have hpow_split := pow_sub_eq_mul_inv_pow hlam_pos.ne' hnl.le
    have hup : (gapLengthCount k hk n l : ℝ) ≤
        (a1 ^ 2 * (lam - 1) ^ 3 + K_g) * (n : ℝ) * lam ^ n * lam⁻¹ ^ l := by
      have h1 := (abs_le.mp (hKg n l hl hnl)).2
      have hmul1 : ((n - l : ℕ) : ℝ) * (a1 ^ 2 * (lam - 1) ^ 3 * lam ^ (n - l)) ≤
          (n : ℝ) * (a1 ^ 2 * (lam - 1) ^ 3 * lam ^ (n - l)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n l) (by positivity)
      have hmul2 : 1 * (K_g * lam ^ (n - l)) ≤ (n : ℝ) * (K_g * lam ^ (n - l)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn1) (by positivity)
      have hrhs : (n : ℝ) * (a1 ^ 2 * (lam - 1) ^ 3 * lam ^ (n - l)) +
          (n : ℝ) * (K_g * lam ^ (n - l)) =
          (a1 ^ 2 * (lam - 1) ^ 3 + K_g) * (n : ℝ) * lam ^ n * lam⁻¹ ^ l := by
        rw [hpow_split]; ring
      linarith
    rw [gapProb_def]
    calc (gapLengthCount k hk n l : ℝ) / (totalGaps k hk n : ℝ)
        ≤ ((a1 ^ 2 * (lam - 1) ^ 3 + K_g) * (n : ℝ) * lam ^ n * lam⁻¹ ^ l) /
            ((cLek / 2) * ((n : ℝ) * a1 * (lam - 1) * lam ^ n)) :=
          div_le_div₀ (by positivity) hup (by positivity) hlow.le
      _ = M * lam⁻¹ ^ l := by
          dsimp [M]
          field_simp [hden_pos.ne', hn_pos.ne', hcLek_pos.ne', ha1_pos.ne', hsub_pos.ne',
            (pow_pos hlam_pos n).ne']
  · rw [gapProb_eq_zero_of_le hk hn1 (by omega)]; positivity

private theorem sum_list_count_eq_length {S : Finset ℕ} :
    ∀ (L : List ℕ), (∀ g ∈ L, g ∈ S) → ∑ l ∈ S, L.count l = L.length
  | [], _ => by simp
  | g :: L, hL => by
    have hg : g ∈ S := hL g List.mem_cons_self
    have ih := sum_list_count_eq_length L fun x hx ↦ hL x (List.mem_cons_of_mem g hx)
    have hsplit : ∑ l ∈ S, (g :: L).count l =
        (∑ l ∈ S, L.count l) + ∑ l ∈ S, if l = g then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hlg : l = g
      · subst hlg; simp
      · simp [List.count_cons, hlg, beq_false_of_ne (Ne.symm hlg)]
    rw [hsplit, ih, Finset.sum_ite_eq' S g, ite_eq_left hg, List.length_cons]

private theorem sum_gapProb_Icc_one_eq_one {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hkn : 5 ≤ k + n) :
    ∑ l ∈ Finset.Icc 1 (n - 1), gapProb k hk n l = 1 := by
  have hsum_nat : ∑ l ∈ Finset.Icc 1 (n - 1), gapLengthCount k hk n l = totalGaps k hk n := by
    simp_rw [gapLengthCount_def]; rw [Finset.sum_comm, totalGaps_def]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [sum_list_count_eq_length (srGaps k hk v) fun g hg ↦
        Finset.mem_Icc.mpr (mem_srGaps_bounds hk (by omega) hv hg),
      length_srGaps]
  have hpos : (0 : ℝ) < (totalGaps k hk n : ℝ) := Nat.cast_pos.mpr (totalGaps_pos hk hn hkn)
  simp_rw [gapProb_def]
  rw [← Finset.sum_div, ← Nat.cast_sum, hsum_nat, div_self hpos.ne']

private theorem gapProb_one_eq_one_sub_tsum {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hkn : 5 ≤ k + n) :
    gapProb k hk n 1 = 1 - ∑' l : ℕ, if 2 ≤ l then gapProb k hk n l else 0 := by
  have htsum : (∑' l : ℕ, if 2 ≤ l then gapProb k hk n l else 0) =
      ∑ l ∈ Finset.Icc 2 (n - 1), gapProb k hk n l := by
    rw [tsum_eq_sum (s := Finset.Icc 2 (n - 1))]
    · exact Finset.sum_congr rfl fun l hl ↦ ite_eq_left (Finset.mem_Icc.mp hl).1
    · intro l hl
      by_cases h2 : 2 ≤ l
      · have hnl : n ≤ l := by rw [Finset.mem_Icc] at hl; omega
        rw [ite_eq_left h2, gapProb_eq_zero_of_le hk (by omega) hnl]
      · exact ite_eq_right h2
  have hIcc : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
    ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have htot := sum_gapProb_Icc_one_eq_one hk hn hkn
  rw [hIcc, Finset.sum_insert (by simp)] at htot
  rw [htsum]; linarith

private theorem hasSum_limitingGapProb_tail {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun l : ℕ ↦ if 2 ≤ l then limitingGapProb k l else 0)
      ((kbonacciDomRoot k - 1) * (kbonacciBinetCoeff k / kbonacciLekkerkerkerConst k) *
        (kbonacciDomRoot k)⁻¹) := by
  obtain ⟨hlam_gt1, hlam_pos, _, _, hcLek_pos⟩ := kbonacci_constants_pos hk
  set lam := kbonacciDomRoot k
  set a1 := kbonacciBinetCoeff k
  set cLek := kbonacciLekkerkerkerConst k
  set q := lam⁻¹
  have hq0 : 0 ≤ q := inv_nonneg.mpr hlam_pos.le
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hlam_gt1
  set A := (lam - 1) ^ 2 * (a1 / cLek)
  let f : ℕ → ℝ := fun l ↦ if 2 ≤ l then limitingGapProb k l else 0
  have hrange : ∑ l ∈ Finset.range 2, f l = 0 :=
    Finset.sum_eq_zero fun l hl ↦ ite_eq_right (by have := Finset.mem_range.mp hl; omega)
  have hshift : HasSum (fun m : ℕ ↦ f (m + 2))
      (A * q ^ 2 * (1 - q)⁻¹ - ∑ l ∈ Finset.range 2, f l) := by
    rw [hrange, sub_zero]
    refine ((hasSum_geometric_of_lt_one hq0 hq1).mul_left (A * q ^ 2)).congr_fun fun m ↦ ?_
    dsimp only [f]
    rw [ite_eq_left (by omega : 2 ≤ m + 2), limitingGapProb_of_two_le k (by omega), pow_add]
    dsimp [A, q, lam, a1, cLek]; ring
  have hsum : HasSum f (A * q ^ 2 * (1 - q)⁻¹) := (hasSum_nat_add_iff' 2).mp hshift
  convert hsum using 1
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  dsimp [A, q]; field_simp [hlam_pos.ne', hcLek_pos.ne', h1q]

private theorem limitingGapProb_one_add_tail {k : ℕ} (hk : 2 ≤ k) :
    limitingGapProb k 1 +
      (kbonacciDomRoot k - 1) * (kbonacciBinetCoeff k / kbonacciLekkerkerkerConst k) *
        (kbonacciDomRoot k)⁻¹ = 1 := by
  obtain ⟨_, hlam_pos, _, _, hcLek_pos⟩ := kbonacci_constants_pos hk
  rw [limitingGapProb_one]
  have hdef : kbonacciLekkerkerkerConst k = 1 - kbonacciBinetCoeff k :=
    kbonacciLekkerkerkerConst_def k
  field_simp [hlam_pos.ne', hcLek_pos.ne']
  linear_combination -(kbonacciDomRoot k) * hdef

private theorem tendsto_gapProb_one {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ gapProb k hk n 1) atTop (𝓝 (limitingGapProb k 1)) := by
  obtain ⟨hlam_gt1, hlam_pos, _, _, _⟩ := kbonacci_constants_pos hk
  set lam := kbonacciDomRoot k
  have hq0 : 0 ≤ lam⁻¹ := inv_nonneg.mpr hlam_pos.le
  have hq1 : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam_gt1
  obtain ⟨M, hM_pos, N₀, hbound⟩ := gapProb_uniform_geom_bound hk
  have hdom : Tendsto (fun n : ℕ ↦ ∑' l : ℕ, if 2 ≤ l then gapProb k hk n l else 0)
      atTop (𝓝 (∑' l : ℕ, if 2 ≤ l then limitingGapProb k l else 0)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun l : ℕ ↦ M * lam⁻¹ ^ l)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left M) (fun l ↦ ?_) ?_
    · by_cases hl : 2 ≤ l
      · simpa [hl] using tendsto_gapProb_of_two_le hk hl
      · simp [hl]
    · filter_upwards [eventually_ge_atTop N₀] with n hn l
      by_cases hl : 2 ≤ l
      · rw [ite_eq_left hl, Real.norm_eq_abs, abs_of_nonneg (gapProb_nonneg k hk n l)]
        exact hbound n hn l hl
      · rw [ite_eq_right hl, norm_zero]; positivity
  have hlim_tsum : (∑' l : ℕ, if 2 ≤ l then limitingGapProb k l else 0) =
      (lam - 1) * (kbonacciBinetCoeff k / kbonacciLekkerkerkerConst k) * lam⁻¹ :=
    (hasSum_limitingGapProb_tail hk).tsum_eq
  have hsub : Tendsto (fun n : ℕ ↦ 1 - ∑' l : ℕ, if 2 ≤ l then gapProb k hk n l else 0)
      atTop (𝓝 (limitingGapProb k 1)) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)).sub hdom
    rw [hlim_tsum] at h; convert h using 2; linarith [limitingGapProb_one_add_tail hk]
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact (gapProb_one_eq_one_sub_tsum hk (by omega) (by omega)).symm

/-- For every `k ≥ 2` and every gap length `l : ℕ`, the empirical spacing gap probability
`P_n(l)` on `D_n \ D_{n-1}` converges to `limitingGapProb k l` as `n → ∞`. -/
theorem tendsto_gapProb_limitingGapProb {k : ℕ} (hk : 2 ≤ k) (l : ℕ) :
    Tendsto (fun n : ℕ ↦ gapProb k hk n l) atTop (𝓝 (limitingGapProb k l)) := by
  match l with
  | 0 =>
    rw [limitingGapProb_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (gapProb_zero_length hk hn).symm
  | 1 => exact tendsto_gapProb_one hk
  | l + 2 => exact tendsto_gapProb_of_two_le hk (by omega)

/-- Nonnegativity `0 ≤ P(l)` of the limiting spacing gap probability for all `k ≥ 2` and `l : ℕ`.
-/
theorem limitingGapProb_nonneg {k : ℕ} (hk : 2 ≤ k) (l : ℕ) : 0 ≤ limitingGapProb k l :=
  ge_of_tendsto' (tendsto_gapProb_limitingGapProb hk l) (fun n ↦ gapProb_nonneg k hk n l)

/-- Total probability `HasSum (limitingGapProb k) 1` for every `k ≥ 2`. -/
theorem hasSum_limitingGapProb {k : ℕ} (hk : 2 ≤ k) : HasSum (limitingGapProb k) 1 := by
  have h1 : HasSum (fun l : ℕ ↦ if l = 1 then limitingGapProb k 1 else 0) (limitingGapProb k 1) :=
    hasSum_ite_eq 1 (limitingGapProb k 1)
  have hsum := h1.add (hasSum_limitingGapProb_tail hk)
  rw [limitingGapProb_one_add_tail hk] at hsum
  refine hsum.congr_fun fun l ↦ ?_
  match l with
  | 0 => simp
  | 1 => simp
  | l + 2 => simp

/-- Infinite-sum normalization `∑' l : ℕ, P(l) = 1` for every `k ≥ 2`. -/
theorem tsum_limitingGapProb {k : ℕ} (hk : 2 ≤ k) : ∑' l : ℕ, limitingGapProb k l = 1 :=
  (hasSum_limitingGapProb hk).tsum_eq

/-- Limiting spacing gap distribution on `D_n \ D_{n-1}`: convergence `P_n(l) → P(l)` for all `l`,
closed forms at `l = 0`, `l = 1`, and `l ≥ 2`, geometric decay with constant `λ₁` for `l ≥ 2`,
nonnegativity, and total probability `1`. -/
theorem limiting_gap_distribution {k : ℕ} (hk : 2 ≤ k) :
    (∀ l : ℕ, Tendsto (fun n : ℕ ↦ gapProb k hk n l) atTop (𝓝 (limitingGapProb k l))) ∧
    limitingGapProb k 0 = 0 ∧
    limitingGapProb k 1 =
      (kbonacciDomRoot k)⁻¹ * (1 / kbonacciLekkerkerkerConst k) *
        (kbonacciDomRoot k * (1 - 2 * kbonacciBinetCoeff k) + kbonacciBinetCoeff k) ∧
    (∀ l : ℕ, 2 ≤ l →
      limitingGapProb k l =
        (kbonacciDomRoot k - 1) ^ 2 * (kbonacciBinetCoeff k / kbonacciLekkerkerkerConst k) *
          (kbonacciDomRoot k)⁻¹ ^ l) ∧
    (∀ l : ℕ, 2 ≤ l → limitingGapProb k (l + 1) = (kbonacciDomRoot k)⁻¹ * limitingGapProb k l) ∧
    (∀ l : ℕ, 0 ≤ limitingGapProb k l) ∧
    HasSum (limitingGapProb k) 1 :=
  ⟨tendsto_gapProb_limitingGapProb hk, limitingGapProb_zero k, limitingGapProb_one k,
    fun _ hl ↦ limitingGapProb_of_two_le k hl, fun _ hl ↦ limitingGapProb_geometric_decay k hl,
    limitingGapProb_nonneg hk, hasSum_limitingGapProb hk⟩

end Papers.arxiv_2510_15923

end

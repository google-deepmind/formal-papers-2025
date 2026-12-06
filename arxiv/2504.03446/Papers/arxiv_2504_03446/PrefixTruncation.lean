module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Lebowitz-Lockard, "On a theorem of
   Erdős and Loxton", arXiv:2504.03446v1, https://arxiv.org/abs/2504.03446v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.Kalmar.Constant
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.NumberTheory.ArithmeticFunction.DivisorOrder
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators

/-!
# Prefix Ratio Tuples and Small-Parts Truncation for `B(x)`

Formalizes the prefix ratio tuples, partial-product sums, and small-parts truncation step in
Section 2 (`main.tex:121-128`) of Noah Lebowitz-Lockard, *On a theorem of Erdős and Loxton*
(`arXiv:2504.03446v1`):
- `RatioTuple k`: `k`-tuples `(d₁, ..., d_k)` of integers `> 1`, together with `prefixProdNat`,
  `prefixProdSumNat`, and `prefixProdSum` ($d_1 + d_1 d_2 + \cdots + d_1 \cdots d_k$).
- `shortStrictPartitions k x` and `tailStrictPartitions k x`: splitting $B(x)$ into strict
  divisor-chain partitions with $\le k$ parts and $> k$ parts.
- `sum_Icc_card_divisors_pow_isLittleO` and `shortStrictPartitions_isLittleO`: showing
  $B_{\le k}(x) = o(x^\rho)$ via Hardy–Wright Theorem 317 (`Nat.eventually_card_divisors_le_rpow`).
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2504_03446

/-! ### 1. Prefix ratio tuples and partial-product sums -/

/-- A tuple `(d₁, ..., d_k)` of `k` integers strictly greater than `1`. -/
abbrev RatioTuple (k : ℕ) := Fin k → {m : ℕ // 1 < m}

/-- Full product `d₁ * d₂ * ... * d_k` of a `RatioTuple k`. -/
def prefixProdNat {k : ℕ} (d : RatioTuple k) : ℕ :=
  ∏ i : Fin k, (d i).1

/-- Partial-product sum `d₁ + d₁ d₂ + ... + d₁ d₂ ... d_k` (equals `0` when `k = 0`). -/
def prefixProdSumNat : {k : ℕ} → RatioTuple k → ℕ
  | 0, _ => 0
  | _ + 1, d => prefixProdSumNat (d ∘ Fin.castSucc) + prefixProdNat d

/-- Real-valued partial-product sum `d₁ + d₁ d₂ + ... + d₁ d₂ ... d_k`. -/
noncomputable def prefixProdSum {k : ℕ} (d : RatioTuple k) : ℝ :=
  (prefixProdSumNat d : ℝ)

/-- `prefixProdSumNat` is `0` on empty tuples. -/
@[simp] theorem prefixProdSumNat_zero (d : RatioTuple 0) : prefixProdSumNat d = 0 := by rfl

/-- Recursive identity for `prefixProdSumNat` on `(k + 1)`-tuples. -/
theorem prefixProdSumNat_succ {k : ℕ} (d : RatioTuple (k + 1)) :
    prefixProdSumNat d = prefixProdSumNat (d ∘ Fin.castSucc) + prefixProdNat d := by rfl

/-- Unfolded equality for `prefixProdNat`. -/
theorem prefixProdNat_def {k : ℕ} (d : RatioTuple k) :
    prefixProdNat d = ∏ i : Fin k, (d i).1 := by rfl

/-- Unfolded equality for `prefixProdSum`. -/
theorem prefixProdSum_def {k : ℕ} (d : RatioTuple k) :
    prefixProdSum d = (prefixProdSumNat d : ℝ) := by rfl

/-- Explicit sum-of-products formula for `prefixProdSumNat`. -/
theorem prefixProdSumNat_eq_sum : ∀ {k : ℕ} (d : RatioTuple k),
    prefixProdSumNat d =
      ∑ i : Fin k, ∏ j : Fin (i.1 + 1),
        (d ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩).1
  | 0, _ => by simp [prefixProdSumNat]
  | k + 1, d => by
    rw [prefixProdSumNat, prefixProdSumNat_eq_sum (d ∘ Fin.castSucc), Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
      simp
    · rw [prefixProdNat_def]
      exact Finset.prod_congr rfl fun j _ ↦ by simp

/-- The full product `prefixProdNat d` is strictly positive. -/
theorem prefixProdNat_pos {k : ℕ} (d : RatioTuple k) : 0 < prefixProdNat d := by
  rw [prefixProdNat_def]
  exact Finset.prod_pos fun i _ ↦ lt_trans zero_lt_one (d i).2

/-- Every `k`-tuple of integers `> 1` has full product at least `2 ^ k`. -/
theorem two_pow_le_prefixProdNat : ∀ {k : ℕ} (d : RatioTuple k), 2 ^ k ≤ prefixProdNat d
  | 0, _ => by simp [prefixProdNat]
  | k + 1, d => by
    rw [prefixProdNat_def, Fin.prod_univ_castSucc, pow_succ]
    have hk := two_pow_le_prefixProdNat (d ∘ Fin.castSucc)
    rw [prefixProdNat_def] at hk
    exact Nat.mul_le_mul hk (d (Fin.last k)).2

/-- Every entry `(d i).1` divides `prefixProdNat d` and hence is at most `prefixProdNat d`. -/
theorem le_prefixProdNat {k : ℕ} (d : RatioTuple k) (i : Fin k) :
    (d i).1 ≤ prefixProdNat d := by
  rw [prefixProdNat_def]
  exact Nat.le_of_dvd (Finset.prod_pos fun j _ ↦ lt_trans zero_lt_one (d j).2)
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

/-- For `1 ≤ k`, the full product `d₁ ... d_k` is at most `prefixProdSumNat d`. -/
theorem prefixProdNat_le_prefixProdSumNat {k : ℕ} (hk : 1 ≤ k) (d : RatioTuple k) :
    prefixProdNat d ≤ prefixProdSumNat d := by
  cases k with
  | zero => omega
  | succ _ =>
    rw [prefixProdSumNat]
    exact Nat.le_add_left _ _

/-- For `1 ≤ k`, `2 ^ k ≤ prefixProdSumNat d`. -/
theorem two_pow_le_prefixProdSumNat {k : ℕ} (hk : 1 ≤ k) (d : RatioTuple k) :
    2 ^ k ≤ prefixProdSumNat d :=
  (two_pow_le_prefixProdNat d).trans (prefixProdNat_le_prefixProdSumNat hk d)

/-- For `1 ≤ k`, `0 < prefixProdSumNat d`. -/
theorem prefixProdSumNat_pos {k : ℕ} (hk : 1 ≤ k) (d : RatioTuple k) :
    0 < prefixProdSumNat d :=
  lt_of_lt_of_le (pow_pos (by decide : 0 < 2) k) (two_pow_le_prefixProdSumNat hk d)

/-- `prefixProdSum d` is always nonnegative. -/
theorem prefixProdSum_nonneg {k : ℕ} (d : RatioTuple k) : 0 ≤ prefixProdSum d :=
  Nat.cast_nonneg _

/-- For `1 ≤ k`, `(2 : ℝ) ^ k ≤ prefixProdSum d`. -/
theorem two_pow_le_prefixProdSum {k : ℕ} (hk : 1 ≤ k) (d : RatioTuple k) :
    (2 : ℝ) ^ k ≤ prefixProdSum d := by
  rw [prefixProdSum_def]
  exact_mod_cast two_pow_le_prefixProdSumNat hk d

/-- For `1 ≤ k`, `0 < prefixProdSum d`. -/
theorem prefixProdSum_pos {k : ℕ} (hk : 1 ≤ k) (d : RatioTuple k) :
    0 < prefixProdSum d := by
  rw [prefixProdSum_def]
  exact_mod_cast prefixProdSumNat_pos hk d

/-! ### 2. Small-parts truncation `B_{≤ k}(x) + B_{> k}(x) = B(x)` and `o(x^ρ)` bound -/

/-- Number of strict divisor-chain partitions of `1 ≤ n ≤ x` having at most `k` parts. -/
noncomputable def shortStrictPartitions (k : ℕ) (x : ℝ) : ℝ :=
  (#(((Finset.Icc 1 ⌊x⌋₊).sigma Nat.strictDivisorChainPartitions).filter
    fun p ↦ p.2.parts.card ≤ k) : ℝ)

/-- Number of strict divisor-chain partitions of `1 ≤ n ≤ x` having strictly more than `k`
parts. -/
noncomputable def tailStrictPartitions (k : ℕ) (x : ℝ) : ℝ :=
  (#(((Finset.Icc 1 ⌊x⌋₊).sigma Nat.strictDivisorChainPartitions).filter
    fun p ↦ k < p.2.parts.card) : ℝ)

/-- Unfolded definition of `shortStrictPartitions`. -/
theorem shortStrictPartitions_def (k : ℕ) (x : ℝ) :
    shortStrictPartitions k x =
      (#(((Finset.Icc 1 ⌊x⌋₊).sigma Nat.strictDivisorChainPartitions).filter
        fun p ↦ p.2.parts.card ≤ k) : ℝ) := by rfl

/-- Unfolded definition of `tailStrictPartitions`. -/
theorem tailStrictPartitions_def (k : ℕ) (x : ℝ) :
    tailStrictPartitions k x =
      (#(((Finset.Icc 1 ⌊x⌋₊).sigma Nat.strictDivisorChainPartitions).filter
        fun p ↦ k < p.2.parts.card) : ℝ) := by rfl

/-- Exact partition split `B(x) = B_{≤ k}(x) + B_{> k}(x)`. -/
theorem strictDivisorChainSum_eq_short_add_tail (k : ℕ) (x : ℝ) :
    Nat.strictDivisorChainSum x = shortStrictPartitions k x + tailStrictPartitions k x := by
  rw [Nat.strictDivisorChainSum_def, shortStrictPartitions, tailStrictPartitions]
  simp_rw [Nat.strictDivisorChainCount_def]
  have hcard :
      #((Finset.Icc 1 ⌊x⌋₊).sigma Nat.strictDivisorChainPartitions) =
        #(((Finset.Icc 1 ⌊x⌋₊).sigma Nat.strictDivisorChainPartitions).filter
          fun p ↦ p.2.parts.card ≤ k) +
        #(((Finset.Icc 1 ⌊x⌋₊).sigma Nat.strictDivisorChainPartitions).filter
          fun p ↦ k < p.2.parts.card) := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.Icc 1 ⌊x⌋₊).sigma Nat.strictDivisorChainPartitions)
      (p := fun p ↦ p.2.parts.card ≤ k)
    have hnot :
        (((Finset.Icc 1 ⌊x⌋₊).sigma Nat.strictDivisorChainPartitions).filter
          fun p ↦ ¬ p.2.parts.card ≤ k) =
        ((Finset.Icc 1 ⌊x⌋₊).sigma Nat.strictDivisorChainPartitions).filter
          fun p ↦ k < p.2.parts.card := by
      ext p; simp only [Finset.mem_filter, Nat.not_le]
    rw [hnot] at hsplit
    exact hsplit.symm
  rw [← Nat.cast_sum, ← Finset.card_sigma, hcard, Nat.cast_add]

/-- `shortStrictPartitions k x` is always nonnegative. -/
theorem shortStrictPartitions_nonneg (k : ℕ) (x : ℝ) : 0 ≤ shortStrictPartitions k x :=
  Nat.cast_nonneg _

/-- `tailStrictPartitions k x` is always nonnegative. -/
theorem tailStrictPartitions_nonneg (k : ℕ) (x : ℝ) : 0 ≤ tailStrictPartitions k x :=
  Nat.cast_nonneg _

private def headOrZero' : List ℕ → ℕ
  | [] => 0
  | a :: _ => a

private lemma isChain_dvd_le_headOrZero' :
    ∀ {l : List ℕ}, l.IsChain (fun a b ↦ b ∣ a) → ∀ y ∈ l, y ∣ headOrZero' l
  | [], _, _, hy => by simp at hy
  | [a], _, y, hy => by rw [List.mem_singleton.1 hy]; simp [headOrZero']
  | a :: b :: t, hc, y, hy => by
    have hbt := List.isChain_cons_cons.1 hc
    rcases List.mem_cons.1 hy with rfl | hy_bt
    · simp [headOrZero']
    · exact (isChain_dvd_le_headOrZero' hbt.2 y hy_bt).trans hbt.1

/-- For every fixed integer exponent `m`, `∑_{1 ≤ n ≤ x} d(n) ^ m = o(x ^ ρ)` as `x → ∞`. -/
theorem sum_Icc_card_divisors_pow_isLittleO (m : ℕ) :
    (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) ^ m) =o[atTop]
      fun x : ℝ ↦ x ^ Real.kalmarConstant := by
  have hm_pos : 0 < (max m 1 : ℝ) := by positivity
  let ε : ℝ := (Real.kalmarConstant - 1) / (2 * (max m 1 : ℝ))
  have hε : 0 < ε := div_pos (sub_pos.2 Real.one_lt_kalmarConstant) (by positivity)
  rcases Filter.eventually_atTop.1 (Nat.eventually_card_divisors_le_rpow hε) with ⟨N₀, hN₀⟩
  let C₀ : ℝ := ∑ n ∈ Finset.Icc 1 N₀, (n.divisors.card : ℝ) ^ m
  have hlim_C₀ : Tendsto (fun x : ℝ ↦ C₀ / x ^ Real.kalmarConstant) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_rpow_atTop (zero_lt_one.trans Real.one_lt_kalmarConstant))
  have hexp_pos : 0 < (Real.kalmarConstant - 1) / 2 :=
    half_pos (sub_pos.2 Real.one_lt_kalmarConstant)
  have hlim_main : Tendsto (fun x : ℝ ↦ x ^ (-((Real.kalmarConstant - 1) / 2))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hexp_pos
  have hlim_sum :
      Tendsto
        (fun x : ℝ ↦
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) ^ m) / x ^ Real.kalmarConstant)
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hlim_C₀.add hlim_main) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (Real.rpow_nonneg (by linarith) _)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      have hsplit :
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) ^ m =
            (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (· ≤ N₀), (n.divisors.card : ℝ) ^ m) +
              (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ n ≤ N₀),
                (n.divisors.card : ℝ) ^ m) :=
        (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊) (· ≤ N₀)
          (fun n ↦ (n.divisors.card : ℝ) ^ m)).symm
      have h1 :
          (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (· ≤ N₀), (n.divisors.card : ℝ) ^ m) ≤ C₀ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun _ _ _ ↦ by positivity
        rcases Finset.mem_filter.1 hn with ⟨hn1, hnN⟩
        exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hn1).1, hnN⟩
      have hm_le : (m : ℝ) ≤ (max m 1 : ℝ) := by exact_mod_cast le_max_left m 1
      have hεm : ε * (m : ℝ) ≤ (Real.kalmarConstant - 1) / 2 := by
        have : ε * (m : ℝ) ≤ ε * (max m 1 : ℝ) := mul_le_mul_of_nonneg_left hm_le hε.le
        refine this.trans_eq ?_
        dsimp only [ε]
        field_simp [hm_pos.ne']
      have hterm :
          ∀ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ n ≤ N₀),
            (n.divisors.card : ℝ) ^ m ≤ x ^ ((Real.kalmarConstant - 1) / 2) := by
        intro n hn
        rcases Finset.mem_filter.1 hn with ⟨hn_icc, hn_gt⟩
        obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.1 hn_icc
        have hnN : N₀ ≤ n := by omega
        have hn_real1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have hnx_real : (n : ℝ) ≤ x := (Nat.cast_le.2 hnx).trans (Nat.floor_le hx0.le)
        have hd_le : (n.divisors.card : ℝ) ≤ (n : ℝ) ^ ε := hN₀ n hnN
        calc
          (n.divisors.card : ℝ) ^ m ≤ ((n : ℝ) ^ ε) ^ m :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le m
          _ = (n : ℝ) ^ (ε * (m : ℝ)) := by rw [← Real.rpow_mul_natCast (by linarith)]
          _ ≤ (n : ℝ) ^ ((Real.kalmarConstant - 1) / 2) :=
            Real.rpow_le_rpow_of_exponent_le hn_real1 hεm
          _ ≤ x ^ ((Real.kalmarConstant - 1) / 2) :=
            Real.rpow_le_rpow (by linarith) hnx_real hexp_pos.le
      have hcard_le :
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ n ≤ N₀)).card : ℝ) ≤ x := by
        have hnat : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ n ≤ N₀)).card ≤ ⌊x⌋₊ := by
          calc
            ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ n ≤ N₀)).card
                ≤ (Finset.Icc 1 ⌊x⌋₊).card := Finset.card_filter_le _ _
            _ = ⌊x⌋₊ := by rw [Nat.card_Icc]; omega
        exact (Nat.cast_le.2 hnat).trans (Nat.floor_le hx0.le)
      have h2 :
          (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ n ≤ N₀),
              (n.divisors.card : ℝ) ^ m) ≤
            x * x ^ ((Real.kalmarConstant - 1) / 2) := by
        calc
          ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ n ≤ N₀), (n.divisors.card : ℝ) ^ m
              ≤ ∑ _n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ n ≤ N₀),
                  x ^ ((Real.kalmarConstant - 1) / 2) := Finset.sum_le_sum hterm
          _ = (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ n ≤ N₀)).card : ℝ) *
                x ^ ((Real.kalmarConstant - 1) / 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ x * x ^ ((Real.kalmarConstant - 1) / 2) :=
                mul_le_mul_of_nonneg_right hcard_le (Real.rpow_nonneg hx0.le _)
      have hdiv2 :
          (x * x ^ ((Real.kalmarConstant - 1) / 2)) / x ^ Real.kalmarConstant =
            x ^ (-((Real.kalmarConstant - 1) / 2)) := by
        calc
          (x * x ^ ((Real.kalmarConstant - 1) / 2)) / x ^ Real.kalmarConstant
              = (x ^ (1 : ℝ) * x ^ ((Real.kalmarConstant - 1) / 2)) / x ^ Real.kalmarConstant := by
                rw [Real.rpow_one]
          _ = x ^ (1 + (Real.kalmarConstant - 1) / 2) / x ^ Real.kalmarConstant := by
                rw [← Real.rpow_add hx0]
          _ = x ^ (1 + (Real.kalmarConstant - 1) / 2 - Real.kalmarConstant) := by
                rw [← Real.rpow_sub hx0]
          _ = x ^ (-((Real.kalmarConstant - 1) / 2)) := by
                congr 1; ring
      rw [hsplit, add_div]
      calc
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (· ≤ N₀), (n.divisors.card : ℝ) ^ m) /
              x ^ Real.kalmarConstant +
            (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ n ≤ N₀),
                (n.divisors.card : ℝ) ^ m) / x ^ Real.kalmarConstant
            ≤ C₀ / x ^ Real.kalmarConstant +
                (x * x ^ ((Real.kalmarConstant - 1) / 2)) / x ^ Real.kalmarConstant := by
              gcongr
        _ = C₀ / x ^ Real.kalmarConstant + x ^ (-((Real.kalmarConstant - 1) / 2)) := by
              rw [hdiv2]
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 hlim_sum
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h0
  exact absurd h0 (Real.rpow_pos_of_pos hx _).ne'

/-- The contribution `shortStrictPartitions k x` from strict divisor-chain partitions with at
most `k` parts is `o(x ^ ρ)` as `x → ∞`. -/
theorem shortStrictPartitions_isLittleO (k : ℕ) :
    shortStrictPartitions k =o[atTop] fun x : ℝ ↦ x ^ Real.kalmarConstant := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have hzero : shortStrictPartitions 0 = fun _ ↦ 0 := by
      ext x
      have hemp :
          ((Finset.Icc 1 ⌊x⌋₊).sigma Nat.strictDivisorChainPartitions).filter
            (fun p ↦ p.2.parts.card ≤ 0) = ∅ := by
        ext ⟨n, p⟩
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.notMem_empty,
          iff_false, not_and, Nat.le_zero]
        rintro ⟨⟨hn1, _⟩, _⟩ hcard
        have hemp_parts : p.parts = 0 := Multiset.card_eq_zero.1 hcard
        have hsum := p.parts_sum
        rw [hemp_parts, Multiset.sum_zero] at hsum
        omega
      rw [shortStrictPartitions, hemp]
      simp
    rw [hzero]
    exact Asymptotics.isLittleO_zero _ _
  have hbd :
      ∀ x : ℝ, shortStrictPartitions k x ≤
        ∑ a₁ ∈ Finset.Icc 1 ⌊x⌋₊, (a₁.divisors.card : ℝ) ^ (k - 1) := by
    intro x
    rw [shortStrictPartitions]
    let S := ((Finset.Icc 1 ⌊x⌋₊).sigma Nat.strictDivisorChainPartitions).filter
      fun p ↦ p.2.parts.card ≤ k
    let T := (Finset.Icc 1 ⌊x⌋₊).sigma fun a₁ ↦ Fintype.piFinset fun _ : Fin (k - 1) ↦ a₁.divisors
    let f : (Σ n : ℕ, Nat.Partition n) → (Σ _ : ℕ, Fin (k - 1) → ℕ) := fun ⟨_, p⟩ ↦
      let s := p.parts.sort (· ≥ ·)
      ⟨headOrZero' s, fun i ↦ s.getD (i.1 + 1) 1⟩
    have hcard : #S ≤ #T := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · rintro ⟨n, p⟩ hp
        rcases Finset.mem_filter.1 (Finset.mem_coe.1 hp) with ⟨hp_sig, _⟩
        rcases Finset.mem_sigma.1 hp_sig with ⟨hn_icc, hp_mem⟩
        dsimp only at hn_icc hp_mem
        obtain ⟨hn1, hn_fl⟩ := Finset.mem_Icc.1 hn_icc
        obtain ⟨hp_dist, _⟩ := Nat.mem_strictDivisorChainPartitions.1 hp_mem
        have hch := Nat.Partition.isDivisorChain_iff.1
          (Nat.Partition.isDistinctDivisorChain_iff.1 hp_dist).2
        have hsort_sum : (p.parts.sort (· ≥ ·)).sum = n := by
          rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
        have hs_ne : p.parts.sort (· ≥ ·) ≠ [] := fun h0 ↦ by
          rw [h0, List.sum_nil] at hsort_sum; omega
        obtain ⟨a₁, tl, hs_eq⟩ := List.exists_cons_of_ne_nil hs_ne
        have ha₁_eq : headOrZero' (p.parts.sort (· ≥ ·)) = a₁ := by rw [hs_eq]; rfl
        have ha₁_pos : 1 ≤ a₁ := p.parts_pos ((Multiset.mem_sort _).1 (hs_eq ▸ List.mem_cons_self))
        have ha₁_le_n : a₁ ≤ n := by rw [← hsort_sum, hs_eq, List.sum_cons]; omega
        refine Finset.mem_sigma.2 ⟨Finset.mem_Icc.2 ⟨by dsimp only [f]; rw [ha₁_eq]; exact ha₁_pos,
          by dsimp only [f]; rw [ha₁_eq]; exact ha₁_le_n.trans hn_fl⟩,
          Fintype.mem_piFinset.2 fun i ↦ ?_⟩
        dsimp only [f]
        by_cases hi : i.1 + 1 < (p.parts.sort (· ≥ ·)).length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          have hmem_s : (p.parts.sort (· ≥ ·))[i.1 + 1] ∈ p.parts.sort (· ≥ ·) :=
            List.getElem_mem hi
          have hdvd := isChain_dvd_le_headOrZero' hch _ hmem_s
          exact Nat.mem_divisors.2 ⟨hdvd, by rw [ha₁_eq]; omega⟩
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
            Option.getD_none]
          exact Nat.one_mem_divisors.2 (by rw [ha₁_eq]; omega)
      · rintro ⟨n₁, p₁⟩ hp₁ ⟨n₂, p₂⟩ hp₂ heq
        rcases Finset.mem_filter.1 (Finset.mem_coe.1 hp₁) with ⟨hp_sig₁, hlen₁⟩
        rcases Finset.mem_filter.1 (Finset.mem_coe.1 hp₂) with ⟨hp_sig₂, hlen₂⟩
        rcases Finset.mem_sigma.1 hp_sig₁ with ⟨hn_icc₁, hp_mem₁⟩
        rcases Finset.mem_sigma.1 hp_sig₂ with ⟨hn_icc₂, hp_mem₂⟩
        dsimp only at hn_icc₁ hp_mem₁ hn_icc₂ hp_mem₂ hlen₁ hlen₂
        have recover :
            ∀ {n : ℕ} {p : Nat.Partition n},
              1 ≤ n → p ∈ Nat.strictDivisorChainPartitions n → p.parts.card ≤ k →
              let s := p.parts.sort (· ≥ ·)
              (headOrZero' s :: List.ofFn (fun i : Fin (k - 1) ↦ s.getD (i.1 + 1) 1)).filter
                (fun z ↦ decide (1 < z)) = s := by
          intro n p hn hp_mem hcard_le
          dsimp only
          set s := p.parts.sort (· ≥ ·)
          obtain ⟨_, hp1⟩ := Nat.mem_strictDivisorChainPartitions.1 hp_mem
          have hs_len : s.length = p.parts.card := by simp [s]
          have hsort_sum : s.sum = n := by
            rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
          have hs_ne : s ≠ [] := fun h0 ↦ by rw [h0, List.sum_nil] at hsort_sum; omega
          have hs_pos : 1 ≤ s.length := List.length_pos_of_ne_nil hs_ne
          have h2 : ∀ z ∈ s, 2 ≤ z := fun z hz ↦ by
            have hz_mem : z ∈ p.parts := (Multiset.mem_sort _).1 hz
            have hpos := p.parts_pos hz_mem
            have hne1 : z ≠ 1 := fun h1 ↦ hp1 (h1 ▸ hz_mem)
            omega
          have hlist_eq :
              headOrZero' s :: List.ofFn (fun i : Fin (k - 1) ↦ s.getD (i.1 + 1) 1) =
                s ++ List.replicate (k - s.length) 1 := by
            refine List.ext_getElem ?_ fun j hj₁ hj₂ ↦ ?_
            · simp only [List.length_cons, List.length_ofFn, List.length_append,
                List.length_replicate]
              omega
            · cases j with
              | zero =>
                obtain ⟨hd, tl, hseq⟩ := List.exists_cons_of_ne_nil hs_ne
                simp only [List.getElem_cons_zero, hseq, headOrZero', List.cons_append]
              | succ m =>
                simp only [List.getElem_cons_succ, List.getElem_ofFn]
                by_cases hm : m + 1 < s.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some,
                    List.getElem_append_left hm]
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hm),
                    Option.getD_none, List.getElem_append_right (Nat.le_of_not_lt hm),
                    List.getElem_replicate]
          rw [hlist_eq, List.filter_append]
          have hfs : s.filter (fun z ↦ decide (1 < z)) = s :=
            List.filter_eq_self.2 fun z hz ↦ decide_eq_true (by have := h2 z hz; omega)
          have hfr : (List.replicate (k - s.length) 1).filter (fun z ↦ decide (1 < z)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro z hz
            rw [(List.mem_replicate.1 hz).2]
            decide
          rw [hfs, hfr, List.append_nil]
        have hr₁ := recover (Finset.mem_Icc.1 hn_icc₁).1 hp_mem₁ hlen₁
        have hr₂ := recover (Finset.mem_Icc.1 hn_icc₂).1 hp_mem₂ hlen₂
        dsimp only at hr₁ hr₂
        have ha_eq : headOrZero' (p₁.parts.sort (· ≥ ·)) =
            headOrZero' (p₂.parts.sort (· ≥ ·)) := congrArg Sigma.fst heq
        have hf_eq :
            (fun i : Fin (k - 1) ↦ (p₁.parts.sort (· ≥ ·)).getD (i.1 + 1) 1) =
              (fun i : Fin (k - 1) ↦ (p₂.parts.sort (· ≥ ·)).getD (i.1 + 1) 1) := by
          have := congrArg Sigma.snd heq
          simpa [f] using this
        have hsort : p₁.parts.sort (· ≥ ·) = p₂.parts.sort (· ≥ ·) := by
          rw [← hr₁, ← hr₂, ha_eq, hf_eq]
        have hparts : p₁.parts = p₂.parts := by
          rw [← Multiset.sort_eq p₁.parts (· ≥ ·), hsort, Multiset.sort_eq]
        have hn_eq : n₁ = n₂ := by
          have := congrArg Multiset.sum hparts
          rwa [p₁.parts_sum, p₂.parts_sum] at this
        subst hn_eq
        congr 1
        exact Nat.Partition.ext hparts
    have hT_card : #T = ∑ a₁ ∈ Finset.Icc 1 ⌊x⌋₊, a₁.divisors.card ^ (k - 1) := by
      dsimp only [T]
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Fintype.card_piFinset_const]
    have hle : (#S : ℝ) ≤ (#T : ℝ) := by exact_mod_cast hcard
    rw [hT_card, Nat.cast_sum] at hle
    exact_mod_cast hle
  refine (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x ↦ ?_)).trans_isLittleO
    (sum_Icc_card_divisors_pow_isLittleO (k - 1))
  rw [one_mul, Real.norm_of_nonneg (shortStrictPartitions_nonneg k x),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  exact hbd x

/-- Ratio limit `shortStrictPartitions k x / x ^ ρ → 0` as `x → ∞`. -/
theorem shortStrictPartitions_div_rpow_tendsto (k : ℕ) :
    Tendsto (fun x : ℝ ↦ shortStrictPartitions k x / x ^ Real.kalmarConstant) atTop (𝓝 0) :=
  (shortStrictPartitions_isLittleO k).tendsto_div_nhds_zero

end Papers.arxiv_2504_03446

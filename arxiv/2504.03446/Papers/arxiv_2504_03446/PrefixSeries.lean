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
public import Papers.arxiv_2504_03446.PrefixBounds
public import Papers.arxiv_2504_03446.PrefixLowerBound
public import Papers.arxiv_2504_03446.PrefixTruncation

import PaperLib.NumberTheory.ArithmeticFunction.Kalmar.Asymptotics
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Convergence, Ratio Bounds, and Asymptotics of Prefix Kalmár Sums

Formalizes the analytic series steps of Section 1 (`main.tex:67-77`) and Section 2
(`main.tex:138`) of Noah Lebowitz-Lockard, *On a theorem of Erdős and Loxton*
(`arXiv:2504.03446v1`):
- `hasSum_prefixProd_rpow_neg`: $\sum_{d_1,\dots,d_k > 1} (d_1 \cdots d_k)^{-\rho} =
  (\zeta(\rho) - 1)^k = 1$;
- `summable_add_prefixProdSum_rpow_neg` and `tsum_add_prefixProdSum_rpow_neg_lt_one`:
  convergence and strict `< 1` bound for $\sum (a + S(d))^{-\rho}$ ($a > 0$, $k \ge 1$);
- `tsum_one_add_lt_mul_tsum_two_add` and `tsum_zero_add_lt_mul_tsum_one_add`: the ratio factor
  $(1 + 2^{-k})^\rho$ separating the lower, upper, and unshifted prefix sums;
- `tendsto_tailPrefixSumUpper_div_rpow`, `tendsto_tailPrefixSumLower_div_rpow`, and
  `strictDivisorChainSum_div_rpow_eventually_between`: dominated convergence termwise limit of
  `tailPrefixSumUpper k x / x ^ ρ` and `tailPrefixSumLower k x / x ^ ρ`, yielding the asymptotic
  sandwich for `B(x) / x ^ ρ`.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2504_03446

private lemma hasSum_subtype_gt_one_rpow_neg :
    HasSum (fun m : {m : ℕ // 1 < m} ↦ (m.1 : ℝ) ^ (-Real.kalmarConstant)) 1 := by
  let e : ℕ ≃ {m : ℕ // 1 < m} :=
    { toFun := fun n ↦ ⟨n + 2, by omega⟩
      invFun := fun m ↦ m.1 - 2
      left_inv := fun _ ↦ by dsimp only; omega
      right_inv := fun m ↦ by ext; dsimp only; have := m.2; omega }
  have h := (e.symm.hasSum_iff (f := fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ (-Real.kalmarConstant))).2
    Real.hasSum_nat_rpow_neg_kalmarConstant_sub_one
  refine h.congr_fun fun m ↦ ?_
  have hm : m.1 - 2 + 2 = m.1 := by have := m.2; omega
  change (m.1 : ℝ) ^ (-Real.kalmarConstant) = ((m.1 - 2 + 2 : ℕ) : ℝ) ^ (-Real.kalmarConstant)
  rw [hm]

private lemma finset_prod_natCast_rpow :
    ∀ {k : ℕ} (f : Fin k → ℕ) (s : ℝ),
      ((∏ i : Fin k, f i : ℕ) : ℝ) ^ s = ∏ i : Fin k, (f i : ℝ) ^ s
  | 0, _, _ => by simp
  | _ + 1, f, s => by
    rw [Fin.prod_univ_castSucc, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      finset_prod_natCast_rpow (fun i ↦ f i.castSucc) s, Fin.prod_univ_castSucc]

private lemma hasSum_prod_rpow_neg :
    ∀ k : ℕ, HasSum (fun d : RatioTuple k ↦ ∏ i : Fin k, ((d i).1 : ℝ) ^ (-Real.kalmarConstant)) 1
  | 0 => by
    have : Unique (RatioTuple 0) :=
      { default := Fin.elim0
        uniq := fun _ ↦ funext fun i ↦ i.elim0 }
    have h := hasSum_fintype
      (fun d : RatioTuple 0 ↦ ∏ i : Fin 0, ((d i).1 : ℝ) ^ (-Real.kalmarConstant))
    simp only [Fin.prod_univ_zero, Finset.univ_unique, Finset.sum_singleton] at h
    exact h
  | k + 1 => by
    have ih := hasSum_prod_rpow_neg k
    have hbase := hasSum_subtype_gt_one_rpow_neg
    have hmul_sum :
        Summable (fun p : RatioTuple k × {m : ℕ // 1 < m} ↦
          (∏ i : Fin k, ((p.1 i).1 : ℝ) ^ (-Real.kalmarConstant)) *
            (p.2.1 : ℝ) ^ (-Real.kalmarConstant)) :=
      ih.summable.mul_of_nonneg hbase.summable
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hprod :
        HasSum
          (fun p : RatioTuple k × {m : ℕ // 1 < m} ↦
            (∏ i : Fin k, ((p.1 i).1 : ℝ) ^ (-Real.kalmarConstant)) *
              (p.2.1 : ℝ) ^ (-Real.kalmarConstant))
          (1 * 1) :=
      ih.mul hbase hmul_sum
    rw [one_mul] at hprod
    let e : RatioTuple (k + 1) ≃ RatioTuple k × {m : ℕ // 1 < m} :=
      { toFun := fun d ↦ (d ∘ Fin.castSucc, d (Fin.last k))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun d ↦ by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
        right_inv := fun p ↦ by
          ext i <;> simp }
    refine ((e.hasSum_iff).2 hprod).congr_fun fun d ↦ ?_
    dsimp only [Function.comp_def, e]
    rw [Fin.prod_univ_castSucc]
    rfl

/-- Exact Dirichlet-series sum over all `k`-tuples `d₁, ..., d_k > 1`:
`∑' d : RatioTuple k, (d₁ ⋯ d_k) ^ (-ρ) = (ζ(ρ) - 1) ^ k = 1`. -/
theorem hasSum_prefixProd_rpow_neg (k : ℕ) :
    HasSum (fun d : RatioTuple k ↦ (prefixProdNat d : ℝ) ^ (-Real.kalmarConstant)) 1 := by
  refine (hasSum_prod_rpow_neg k).congr_fun fun d ↦ ?_
  rw [prefixProdNat_def, finset_prod_natCast_rpow (fun i ↦ (d i).1) (-Real.kalmarConstant)]

/-- For `k ≥ 1` and `a ≥ 0`, the prefix sum series `∑' d, (a + S(d)) ^ (-ρ)` is summable. -/
theorem summable_add_prefixProdSum_rpow_neg {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) :
    Summable (fun d : RatioTuple k ↦ (a + prefixProdSum d) ^ (-Real.kalmarConstant)) := by
  refine (hasSum_prefixProd_rpow_neg k).summable.of_nonneg_of_le
    (fun d ↦ Real.rpow_nonneg (by linarith [prefixProdSum_nonneg d]) _) fun d ↦ ?_
  have hprod_pos : (0 : ℝ) < (prefixProdNat d : ℝ) := by
    exact_mod_cast prefixProdNat_pos d
  have hprod_le : (prefixProdNat d : ℝ) ≤ a + prefixProdSum d := by
    rw [prefixProdSum_def]
    have hnat : (prefixProdNat d : ℝ) ≤ (prefixProdSumNat d : ℝ) := by
      exact_mod_cast prefixProdNat_le_prefixProdSumNat hk d
    linarith
  exact Real.rpow_le_rpow_of_nonpos hprod_pos hprod_le
    (neg_nonpos.2 (zero_lt_one.trans Real.one_lt_kalmarConstant).le)

/-- For `k ≥ 1` and `a > 0`, `∑' d : RatioTuple k, (a + S(d)) ^ (-ρ) < 1`. -/
theorem tsum_add_prefixProdSum_rpow_neg_lt_one {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) :
    (∑' d : RatioTuple k, (a + prefixProdSum d) ^ (-Real.kalmarConstant)) < 1 := by
  have hsumm := summable_add_prefixProdSum_rpow_neg hk ha.le
  have hmaj := (hasSum_prefixProd_rpow_neg k).summable
  have hρ_neg : -Real.kalmarConstant < 0 :=
    neg_neg_iff_pos.2 (zero_lt_one.trans Real.one_lt_kalmarConstant)
  have hle :
      ∀ d : RatioTuple k,
        (a + prefixProdSum d) ^ (-Real.kalmarConstant) ≤
          (prefixProdNat d : ℝ) ^ (-Real.kalmarConstant) := fun d ↦ by
    have hprod_pos : (0 : ℝ) < (prefixProdNat d : ℝ) := by exact_mod_cast prefixProdNat_pos d
    have hprod_le : (prefixProdNat d : ℝ) ≤ a + prefixProdSum d := by
      rw [prefixProdSum_def]
      have hnat : (prefixProdNat d : ℝ) ≤ (prefixProdSumNat d : ℝ) := by
        exact_mod_cast prefixProdNat_le_prefixProdSumNat hk d
      linarith
    exact Real.rpow_le_rpow_of_nonpos hprod_pos hprod_le hρ_neg.le
  let d₀ : RatioTuple k := fun _ ↦ ⟨2, by decide⟩
  have hlt :
      (a + prefixProdSum d₀) ^ (-Real.kalmarConstant) <
        (prefixProdNat d₀ : ℝ) ^ (-Real.kalmarConstant) := by
    have hprod_pos : (0 : ℝ) < (prefixProdNat d₀ : ℝ) := by exact_mod_cast prefixProdNat_pos d₀
    have hprod_lt : (prefixProdNat d₀ : ℝ) < a + prefixProdSum d₀ := by
      rw [prefixProdSum_def]
      have hnat : (prefixProdNat d₀ : ℝ) ≤ (prefixProdSumNat d₀ : ℝ) := by
        exact_mod_cast prefixProdNat_le_prefixProdSumNat hk d₀
      linarith
    exact Real.rpow_lt_rpow_of_neg hprod_pos hprod_lt hρ_neg
  exact (hsumm.tsum_lt_tsum hle hlt hmaj).trans_eq (hasSum_prefixProd_rpow_neg k).tsum_eq

/-- Positivity `0 < ∑' d : RatioTuple k, (a + S(d)) ^ (-ρ)` for `k ≥ 1` and `a ≥ 0`. -/
theorem tsum_add_prefixProdSum_rpow_neg_pos {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) :
    0 < ∑' d : RatioTuple k, (a + prefixProdSum d) ^ (-Real.kalmarConstant) := by
  let d₀ : RatioTuple k := fun _ ↦ ⟨2, by decide⟩
  have hden : 0 < a + prefixProdSum d₀ := by linarith [prefixProdSum_pos hk d₀]
  have hterm : 0 < (a + prefixProdSum d₀) ^ (-Real.kalmarConstant) :=
    Real.rpow_pos_of_pos hden _
  exact hterm.trans_le ((summable_add_prefixProdSum_rpow_neg hk ha).le_tsum d₀
    fun d _ ↦ Real.rpow_nonneg (by linarith [prefixProdSum_nonneg d]) _)

/-- Termwise ratio bound `((2 + S(d)) / (1 + S(d))) ^ ρ < (1 + 2 ^ (-k)) ^ ρ` for `k ≥ 1`. -/
theorem rpow_ratio_two_add_div_one_add_lt {k : ℕ} (hk : 1 ≤ k) (d : RatioTuple k) :
    ((2 + prefixProdSum d) / (1 + prefixProdSum d)) ^ Real.kalmarConstant <
      (1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant := by
  have hS_ge : (2 : ℝ) ^ k ≤ prefixProdSum d := two_pow_le_prefixProdSum hk d
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos two_pos k
  have hS_pos : 0 < prefixProdSum d := prefixProdSum_pos hk d
  have h1S_pos : 0 < 1 + prefixProdSum d := by linarith
  have hdiv_lt : (2 + prefixProdSum d) / (1 + prefixProdSum d) < 1 + 1 / (2 : ℝ) ^ k := by
    have h1 : (2 + prefixProdSum d) / (1 + prefixProdSum d) = 1 + 1 / (1 + prefixProdSum d) := by
      field_simp; ring
    have h2 : 1 / (1 + prefixProdSum d) < 1 / (2 : ℝ) ^ k :=
      one_div_lt_one_div_of_lt h2k_pos (by linarith)
    linarith
  exact Real.rpow_lt_rpow (div_nonneg (by linarith) h1S_pos.le) hdiv_lt
    (zero_lt_one.trans Real.one_lt_kalmarConstant)

/-- Series ratio inequality
`∑' d, (1 + S(d)) ^ (-ρ) < (1 + 2 ^ (-k)) ^ ρ * ∑' d, (2 + S(d)) ^ (-ρ)` for `k ≥ 1`. -/
theorem tsum_one_add_lt_mul_tsum_two_add {k : ℕ} (hk : 1 ≤ k) :
    (∑' d : RatioTuple k, (1 + prefixProdSum d) ^ (-Real.kalmarConstant)) <
      (1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant *
        ∑' d : RatioTuple k, (2 + prefixProdSum d) ^ (-Real.kalmarConstant) := by
  have hsumm1 := summable_add_prefixProdSum_rpow_neg hk zero_le_one
  have hsumm2 := (summable_add_prefixProdSum_rpow_neg hk (by norm_num : (0 : ℝ) ≤ 2)).mul_left
    ((1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant)
  let d₀ : RatioTuple k := fun _ ↦ ⟨2, by decide⟩
  have hpt :
      ∀ d : RatioTuple k,
        (1 + prefixProdSum d) ^ (-Real.kalmarConstant) <
          (1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant *
            (2 + prefixProdSum d) ^ (-Real.kalmarConstant) := fun d ↦ by
    have h1S_pos : 0 < 1 + prefixProdSum d := by linarith [prefixProdSum_pos hk d]
    have h2S_pos : 0 < 2 + prefixProdSum d := by linarith [prefixProdSum_pos hk d]
    have hrat := rpow_ratio_two_add_div_one_add_lt hk d
    rw [Real.div_rpow h2S_pos.le h1S_pos.le] at hrat
    have hρ1 : (0 : ℝ) < (1 + prefixProdSum d) ^ Real.kalmarConstant :=
      Real.rpow_pos_of_pos h1S_pos _
    have hρ2 : (0 : ℝ) < (2 + prefixProdSum d) ^ Real.kalmarConstant :=
      Real.rpow_pos_of_pos h2S_pos _
    rw [div_lt_iff₀ hρ1] at hrat
    rw [Real.rpow_neg h1S_pos.le, Real.rpow_neg h2S_pos.le, inv_eq_one_div]
    calc
      (1 : ℝ) / (1 + prefixProdSum d) ^ Real.kalmarConstant
          = ((2 + prefixProdSum d) ^ Real.kalmarConstant /
              (1 + prefixProdSum d) ^ Real.kalmarConstant) *
              ((2 + prefixProdSum d) ^ Real.kalmarConstant)⁻¹ := by
            field_simp [hρ2.ne']
      _ < (1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant *
            ((2 + prefixProdSum d) ^ Real.kalmarConstant)⁻¹ := by
          refine mul_lt_mul_of_pos_right ((div_lt_iff₀ hρ1).2 ?_) (inv_pos.2 hρ2)
          linarith [mul_comm ((1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant)
            ((1 + prefixProdSum d) ^ Real.kalmarConstant)]
  rw [← tsum_mul_left]
  exact hsumm1.tsum_lt_tsum (fun d ↦ (hpt d).le) (hpt d₀) hsumm2

/-- Unshifted-to-upper series ratio inequality
`∑' d, S(d) ^ (-ρ) < (1 + 2 ^ (-k)) ^ ρ * ∑' d, (1 + S(d)) ^ (-ρ)` for `k ≥ 1`. -/
theorem tsum_zero_add_lt_mul_tsum_one_add {k : ℕ} (hk : 1 ≤ k) :
    (∑' d : RatioTuple k, (prefixProdSum d) ^ (-Real.kalmarConstant)) <
      (1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant *
        ∑' d : RatioTuple k, (1 + prefixProdSum d) ^ (-Real.kalmarConstant) := by
  have hsumm0 : Summable (fun d : RatioTuple k ↦ (prefixProdSum d) ^ (-Real.kalmarConstant)) := by
    simpa using summable_add_prefixProdSum_rpow_neg hk le_rfl
  have hsumm1 := (summable_add_prefixProdSum_rpow_neg hk zero_le_one).mul_left
    ((1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant)
  have hle_pt :
      ∀ d : RatioTuple k,
        (prefixProdSum d) ^ (-Real.kalmarConstant) ≤
          (1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant *
            (1 + prefixProdSum d) ^ (-Real.kalmarConstant) := fun d ↦ by
    have hS_pos : 0 < prefixProdSum d := prefixProdSum_pos hk d
    have h1S_pos : 0 < 1 + prefixProdSum d := by linarith
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos two_pos k
    have hS_ge : (2 : ℝ) ^ k ≤ prefixProdSum d := two_pow_le_prefixProdSum hk d
    have hdiv_le : (1 + prefixProdSum d) / prefixProdSum d ≤ 1 + 1 / (2 : ℝ) ^ k := by
      have h1 : (1 + prefixProdSum d) / prefixProdSum d = 1 + 1 / prefixProdSum d := by
        field_simp; ring
      have h2 : 1 / prefixProdSum d ≤ 1 / (2 : ℝ) ^ k := one_div_le_one_div_of_le h2k_pos hS_ge
      linarith
    have hpow_le :
        ((1 + prefixProdSum d) / prefixProdSum d) ^ Real.kalmarConstant ≤
          (1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant :=
      Real.rpow_le_rpow (div_nonneg h1S_pos.le hS_pos.le) hdiv_le
        (zero_lt_one.trans Real.one_lt_kalmarConstant).le
    have hρS : (0 : ℝ) < (prefixProdSum d) ^ Real.kalmarConstant :=
      Real.rpow_pos_of_pos hS_pos _
    have hρ1 : (0 : ℝ) < (1 + prefixProdSum d) ^ Real.kalmarConstant :=
      Real.rpow_pos_of_pos h1S_pos _
    rw [Real.div_rpow h1S_pos.le hS_pos.le, div_le_iff₀ hρS] at hpow_le
    rw [Real.rpow_neg hS_pos.le, Real.rpow_neg h1S_pos.le, ← div_eq_mul_inv, le_div_iff₀ hρ1,
      mul_comm, ← div_eq_mul_inv, div_le_iff₀ hρS]
    exact hpow_le
  let d₃ : RatioTuple k := fun _ ↦ ⟨3, by decide⟩
  have hlt_pt :
      (prefixProdSum d₃) ^ (-Real.kalmarConstant) <
        (1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant *
          (1 + prefixProdSum d₃) ^ (-Real.kalmarConstant) := by
    have hS_pos : 0 < prefixProdSum d₃ := prefixProdSum_pos hk d₃
    have h1S_pos : 0 < 1 + prefixProdSum d₃ := by linarith
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos two_pos k
    have h3_gt : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
    have hprod_d3 : prefixProdNat d₃ = 3 ^ k := by
      simp [prefixProdNat_def, d₃]
    have hS_gt : (2 : ℝ) ^ k < prefixProdSum d₃ := by
      have hnat : 2 ^ k < prefixProdSumNat d₃ :=
        h3_gt.trans_le (hprod_d3 ▸ prefixProdNat_le_prefixProdSumNat hk d₃)
      rw [prefixProdSum_def]
      exact_mod_cast hnat
    have hdiv_lt : (1 + prefixProdSum d₃) / prefixProdSum d₃ < 1 + 1 / (2 : ℝ) ^ k := by
      have h1 : (1 + prefixProdSum d₃) / prefixProdSum d₃ = 1 + 1 / prefixProdSum d₃ := by
        field_simp; ring
      have h2 : 1 / prefixProdSum d₃ < 1 / (2 : ℝ) ^ k := one_div_lt_one_div_of_lt h2k_pos hS_gt
      linarith
    have hpow_lt :
        ((1 + prefixProdSum d₃) / prefixProdSum d₃) ^ Real.kalmarConstant <
          (1 + 1 / (2 : ℝ) ^ k) ^ Real.kalmarConstant :=
      Real.rpow_lt_rpow (div_nonneg h1S_pos.le hS_pos.le) hdiv_lt
        (zero_lt_one.trans Real.one_lt_kalmarConstant)
    have hρS : (0 : ℝ) < (prefixProdSum d₃) ^ Real.kalmarConstant :=
      Real.rpow_pos_of_pos hS_pos _
    have hρ1 : (0 : ℝ) < (1 + prefixProdSum d₃) ^ Real.kalmarConstant :=
      Real.rpow_pos_of_pos h1S_pos _
    rw [Real.div_rpow h1S_pos.le hS_pos.le, div_lt_iff₀ hρS] at hpow_lt
    rw [Real.rpow_neg hS_pos.le, Real.rpow_neg h1S_pos.le, ← div_eq_mul_inv, lt_div_iff₀ hρ1,
      mul_comm, ← div_eq_mul_inv, div_lt_iff₀ hρS]
    exact hpow_lt
  rw [← tsum_mul_left]
  exact hsumm0.tsum_lt_tsum hle_pt hlt_pt hsumm1

private lemma kalmarSum_global_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y → Real.kalmarSum y ≤ C * y ^ Real.kalmarConstant := by
  rcases Asymptotics.isBigO_iff.1 Real.kalmarSum_isBigO_rpow with ⟨C₁, hC₁⟩
  rcases Filter.eventually_atTop.1 hC₁ with ⟨Y₀, hY₀⟩
  let Y := max Y₀ 1
  let C := max C₁ (max (Real.kalmarSum Y) 1)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨C, hC_pos, fun y hy ↦ ?_⟩
  by_cases hy1 : y < 1
  · rw [Real.kalmarSum_of_lt_one hy1]
    exact mul_nonneg hC_pos.le (Real.rpow_nonneg hy.le _)
  push Not at hy1
  by_cases hyY : Y ≤ y
  · have hbig := hY₀ y (le_trans (le_max_left Y₀ 1) hyY)
    rw [Real.norm_of_nonneg (Real.kalmarSum_nonneg y),
      Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)] at hbig
    exact hbig.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy.le _))
  push Not at hyY
  have hmono : Real.kalmarSum y ≤ Real.kalmarSum Y := Real.kalmarSum_mono hyY.le
  have hrpow1 : 1 ≤ y ^ Real.kalmarConstant :=
    Real.one_le_rpow hy1 (zero_lt_one.trans Real.one_lt_kalmarConstant).le
  have hC_ge : Real.kalmarSum Y ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  calc
    Real.kalmarSum y ≤ Real.kalmarSum Y := hmono
    _ ≤ C := hC_ge
    _ = C * 1 := (mul_one C).symm
    _ ≤ C * y ^ Real.kalmarConstant := mul_le_mul_of_nonneg_left hrpow1 hC_pos.le

private lemma tendsto_sum_kalmarSum_div_rpow {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto
      (fun x : ℝ ↦
        (∑' d : RatioTuple k, Real.kalmarSum (x / (a + prefixProdSum d))) /
          x ^ Real.kalmarConstant)
      atTop
      (𝓝 (Real.kalmarAsympConst *
        ∑' d : RatioTuple k, (a + prefixProdSum d) ^ (-Real.kalmarConstant))) := by
  obtain ⟨C, hC_pos, hC_bd⟩ := kalmarSum_global_bound
  have hsumm_bd :
      Summable (fun d : RatioTuple k ↦ C * (a + prefixProdSum d) ^ (-Real.kalmarConstant)) :=
    (summable_add_prefixProdSum_rpow_neg hk ha).mul_left C
  have hpt :
      ∀ d : RatioTuple k,
        Tendsto (fun x : ℝ ↦ Real.kalmarSum (x / (a + prefixProdSum d)) / x ^ Real.kalmarConstant)
          atTop
          (𝓝 (Real.kalmarAsympConst * (a + prefixProdSum d) ^ (-Real.kalmarConstant))) := by
    intro d
    let c := a + prefixProdSum d
    have hc_pos : 0 < c := by dsimp only [c]; linarith [prefixProdSum_pos hk d]
    have hsub := Real.tendsto_rpow_inv_mul_kalmarSum.comp (tendsto_id.atTop_div_const hc_pos)
    have hmul := hsub.mul_const (c ^ (-Real.kalmarConstant))
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_def, id_eq]
    rw [Real.div_rpow hx.le hc_pos.le, inv_div, Real.rpow_neg hc_pos.le]
    have hcp : c ^ Real.kalmarConstant ≠ 0 := (Real.rpow_pos_of_pos hc_pos _).ne'
    dsimp only [c] at hcp ⊢
    field_simp [hcp]
  have hdom :
      ∀ᶠ x : ℝ in atTop, ∀ d : RatioTuple k,
        ‖Real.kalmarSum (x / (a + prefixProdSum d)) / x ^ Real.kalmarConstant‖ ≤
          C * (a + prefixProdSum d) ^ (-Real.kalmarConstant) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx d
    have hc_pos : 0 < a + prefixProdSum d := by linarith [prefixProdSum_pos hk d]
    have hxp : 0 < x ^ Real.kalmarConstant := Real.rpow_pos_of_pos hx _
    have hterm_nonneg :
        0 ≤ Real.kalmarSum (x / (a + prefixProdSum d)) / x ^ Real.kalmarConstant :=
      div_nonneg (Real.kalmarSum_nonneg _) hxp.le
    rw [Real.norm_of_nonneg hterm_nonneg, div_le_iff₀ hxp]
    calc
      Real.kalmarSum (x / (a + prefixProdSum d))
          ≤ C * (x / (a + prefixProdSum d)) ^ Real.kalmarConstant :=
            hC_bd _ (div_pos hx hc_pos)
      _ = C * (a + prefixProdSum d) ^ (-Real.kalmarConstant) * x ^ Real.kalmarConstant := by
            rw [Real.div_rpow hx.le hc_pos.le, Real.rpow_neg hc_pos.le]
            ring
  have hlim := tendsto_tsum_of_dominated_convergence hsumm_bd hpt hdom
  rw [tsum_mul_left] at hlim
  exact hlim.congr fun x ↦ tsum_div_const

/-- Limit of `tailPrefixSumUpper k x / x ^ ρ` as `x → ∞` (`k ≥ 1`). -/
theorem tendsto_tailPrefixSumUpper_div_rpow {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun x : ℝ ↦ tailPrefixSumUpper k x / x ^ Real.kalmarConstant) atTop
      (𝓝 ((-1 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
        ∑' d : RatioTuple k, (1 + prefixProdSum d) ^ (-Real.kalmarConstant))) := by
  simpa only [← Real.kalmarAsympConst_def, ← tailPrefixSumUpper_def] using
    tendsto_sum_kalmarSum_div_rpow hk zero_le_one

/-- Limit of `tailPrefixSumLower k x / x ^ ρ` as `x → ∞` (`k ≥ 1`). -/
theorem tendsto_tailPrefixSumLower_div_rpow {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun x : ℝ ↦ tailPrefixSumLower k x / x ^ Real.kalmarConstant) atTop
      (𝓝 ((-1 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
        ∑' d : RatioTuple k, (2 + prefixProdSum d) ^ (-Real.kalmarConstant))) := by
  simpa only [← Real.kalmarAsympConst_def, ← tailPrefixSumLower_def] using
    tendsto_sum_kalmarSum_div_rpow hk (by norm_num : (0 : ℝ) ≤ 2)

/-- Asymptotic sandwich for `B(x) / x ^ ρ` at every level `k ≥ 1`: for every `ε > 0`,
eventually `C_k^- - ε ≤ B(x) / x ^ ρ ≤ C_k^+ + ε`. -/
theorem strictDivisorChainSum_div_rpow_eventually_between {k : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      (-1 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
          (∑' d : RatioTuple k, (2 + prefixProdSum d) ^ (-Real.kalmarConstant)) - ε ≤
        Nat.strictDivisorChainSum x / x ^ Real.kalmarConstant ∧
      Nat.strictDivisorChainSum x / x ^ Real.kalmarConstant ≤
        (-1 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
          (∑' d : RatioTuple k, (1 + prefixProdSum d) ^ (-Real.kalmarConstant)) + ε := by
  have h_lo_lim :
      Tendsto
        (fun x : ℝ ↦
          (shortStrictPartitions k x + tailPrefixSumLower k x - unitTailCorrection k x) /
            x ^ Real.kalmarConstant)
        atTop
        (𝓝 ((-1 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
          ∑' d : RatioTuple k, (2 + prefixProdSum d) ^ (-Real.kalmarConstant))) := by
    have h0 := ((shortStrictPartitions_div_rpow_tendsto k).add
      (tendsto_tailPrefixSumLower_div_rpow hk)).sub (unitTailCorrection_div_rpow_tendsto hk)
    rw [zero_add, sub_zero] at h0
    exact h0.congr fun x ↦ by ring
  have h_hi_lim :
      Tendsto
        (fun x : ℝ ↦
          (shortStrictPartitions k x + tailPrefixSumUpper k x) / x ^ Real.kalmarConstant)
        atTop
        (𝓝 ((-1 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
          ∑' d : RatioTuple k, (1 + prefixProdSum d) ^ (-Real.kalmarConstant))) := by
    have h0 := (shortStrictPartitions_div_rpow_tendsto k).add
      (tendsto_tailPrefixSumUpper_div_rpow hk)
    rw [zero_add] at h0
    exact h0.congr fun x ↦ by ring
  have hlo_ev := h_lo_lim.eventually (eventually_ge_nhds (sub_lt_self _ hε))
  have hhi_ev := h_hi_lim.eventually (eventually_le_nhds (lt_add_of_pos_right _ hε))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlo_ev, hhi_ev] with x hx hlo hhi
  have hxp : 0 < x ^ Real.kalmarConstant := Real.rpow_pos_of_pos hx _
  have hsplit := strictDivisorChainSum_eq_short_add_tail k x
  have hlow_cmp := tailPrefixSumLower_sub_le_tailStrictPartitions hk x
  have hhi_cmp := tailStrictPartitions_le_tailPrefixSumUpper hk x
  refine ⟨hlo.trans ?_, ?_⟩
  · rw [hsplit]
    exact div_le_div_of_nonneg_right (by linarith) hxp.le
  · refine (div_le_div_of_nonneg_right ?_ hxp.le).trans hhi
    rw [hsplit]
    linarith

end Papers.arxiv_2504_03446

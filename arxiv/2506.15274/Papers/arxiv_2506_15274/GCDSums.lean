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

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2506_15274.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2506_15274.BloomWalkerEnergy
import Papers.arxiv_2506_15274.RandomZeta

/-!
# GCD Sum Bounds, Normalization Counterexample, and Representation-Function Estimates

This module formalizes Section 3 of Bera–Malavika (*Metric Poissonian pair correlation and additive
energy*, `arXiv:2506.15274v2`), combining the random zeta moment estimates from `RandomZeta` with
the Bloom–Walker multiplicative energy bound from `BloomWalkerEnergy`:

- **Zeta lower bound and $\sigma = 1/2 \to \sigma$ comparison**:
  `inv_two_mul_sub_one_le_riemannZeta_re` proves `(2 * σ - 1)⁻¹ ≤ (riemannZeta (2 * σ)).re` for
  `1 / 2 < σ`; `gcdSumReal_le_l2NormSq` proves `l2NormSq f ≤ gcdSumReal f σ`; and
  `gcdSumReal_half_le_of_one_le_l2NormSq` / `gcdSumReal_repFun_half_le` pass from `σ = 1 / 2` to
  `σ = 1 / 2 + 1 / log ‖f‖₁` and `σ = 1 / 2 + 1 / log |A|` respectively.
- **Repaired Section 3 GCD-sum bound**: `gcdSum_upper_bound` proves the explicit upper bound on
  `gcdSumReal f (1 / 2)` with the required normalization `1 ≤ l2NormSq f` and `f 0 = 0`.
- **Counterexample to the unnormalized bound**: `unnormCounterexample`,
  `unnormCounterexample_ratio_tendsto_atTop`, and `exists_counterexample_unnorm_gcdSum_thm` exhibit
  weights on `[1, m]` satisfying all hypotheses of the unnormalized bound while making the ratio
  to the right-hand side diverge to `+∞` as `m → ∞`.
- **Representation-function GCD-sum bound**: `gcdSumReal_repFun_half_eq_sum`,
  `gcdSumReal_repFun_le_const`, `gcdSumReal_repFun_le` establish the explicit ceiling-free
  exponent $\beta - 1 + 2\sqrt{2C + 1} - C$ for `55 ≤ A.card` and `15 / 2 ≤ C`, and
  `gcdSumReal_repFun_le_const_v2`, `gcdSumReal_repFun_le_v2` deduce the `arXiv:2506.15274v2`
  ceiling form.

## Main declarations

- `Papers.arxiv_2506_15274.inv_two_mul_sub_one_le_riemannZeta_re`
- `Papers.arxiv_2506_15274.gcdSumReal_le_l2NormSq`
- `Papers.arxiv_2506_15274.gcdSumReal_half_le_of_one_le_l2NormSq`
- `Papers.arxiv_2506_15274.gcdSumReal_repFun_half_le`
- `Papers.arxiv_2506_15274.gcdSum_upper_bound`
- `Papers.arxiv_2506_15274.gcdSum_upper_bound_v2`
- `Papers.arxiv_2506_15274.unnormCounterexample`
- `Papers.arxiv_2506_15274.unnormCounterexample_ratio_tendsto_atTop`
- `Papers.arxiv_2506_15274.exists_counterexample_unnorm_gcdSum_thm`
- `Papers.arxiv_2506_15274.exists_counterexample_unnorm_gcdSum_v2`
- `Papers.arxiv_2506_15274.gcdSumReal_repFun_half_eq_sum`
- `Papers.arxiv_2506_15274.gcdSumReal_repFun_le_const`
- `Papers.arxiv_2506_15274.gcdSumReal_repFun_le`
- `Papers.arxiv_2506_15274.gcdSumReal_repFun_le_const_v2`
- `Papers.arxiv_2506_15274.gcdSumReal_repFun_le_v2`

## Source correspondence

- Section 3 (`MPPC_and_additive_energy.tex`, lines 279–327): `gcdSumReal_le_l2NormSq`,
  `gcdSumReal_half_le_of_one_le_l2NormSq`, `inv_two_mul_sub_one_le_riemannZeta_re`, and the
  repaired `gcdSum_upper_bound` / `gcdSum_upper_bound_v2`.
- Section 3 (`MPPC_and_additive_energy.tex`, lines 334–358): `gcdSumReal_repFun_half_eq_sum`,
  `gcdSumReal_repFun_half_le`, `gcdSumReal_repFun_le_const`, `gcdSumReal_repFun_le`,
  `gcdSumReal_repFun_le_const_v2`, `gcdSumReal_repFun_le_v2`.

## Formalization notes

- Section 3 (`MPPC_and_additive_energy.tex`, lines 281–289): the printed statement lacks a lower
  normalization such as `1 ≤ l2NormSq f` (or homogeneity in `f`). Scaling `f` to
  `unnormCounterexample m` keeps `l1Norm f = exp 4` fixed while `l2NormSq f = exp 8 / m → 0`,
  violating the printed bound by an unbounded factor (`unnormCounterexample_ratio_tendsto_atTop`,
  `exists_counterexample_unnorm_gcdSum_thm`, `exists_counterexample_unnorm_gcdSum_v2`). Adding
  `1 ≤ l2NormSq f` and `f 0 = 0` (positive-integer indexing) repairs the theorem
  (`gcdSum_upper_bound`, `gcdSum_upper_bound_v2`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators Combinatorics.Additive

namespace Papers.arxiv_2506_15274

/-! ### 1. Zeta Lower Bound and GCD-Sum Comparison (`1/2 → σ`) -/

/-- Lower bound `1 / (2 * σ - 1) ≤ (riemannZeta (2 * σ)).re` for `1 / 2 < σ`, proved by comparing
the Dirichlet series `∑' n : ℕ, (n + 1) ^ (-(2 * σ))` with
`∫ x in (1 : ℝ)..(N + 1 : ℝ), x ^ (-(2 * σ))` as `N → ∞`. -/
theorem inv_two_mul_sub_one_le_riemannZeta_re {σ : ℝ} (hσ : 1 / 2 < σ) :
    1 / (2 * σ - 1) ≤ (riemannZeta (2 * σ)).re := by
  have h2σ_gt1 : 1 < 2 * σ := by linarith
  have hs_eq : (2 : ℂ) * (σ : ℂ) = ((2 * σ : ℝ) : ℂ) := by push_cast; rfl
  have hzeta_eq := zeta_eq_tsum_one_div_nat_add_one_cpow
    (by simpa using h2σ_gt1 : 1 < ((2 * σ : ℝ) : ℂ).re)
  have hterm_eq : ∀ n : ℕ,
      (1 : ℂ) / ((n : ℂ) + 1) ^ ((2 * σ : ℝ) : ℂ) = (((n + 1 : ℝ) ^ (-(2 * σ)) : ℝ) : ℂ) :=
    fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [show ((n : ℂ) + 1) = (((n + 1 : ℝ) : ℂ)) by push_cast; rfl,
        ← Complex.ofReal_cpow hn.le, ← Complex.ofReal_one, ← Complex.ofReal_div,
        one_div, ← Real.rpow_neg hn.le]
  have hsum_real : Summable fun n : ℕ ↦ (n + 1 : ℝ) ^ (-(2 * σ)) :=
    ((Real.summable_nat_rpow_inv.mpr h2σ_gt1).comp_injective Nat.succ_injective).congr fun n ↦ by
      simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  have hzeta_re : (riemannZeta (2 * σ)).re = ∑' n : ℕ, (n + 1 : ℝ) ^ (-(2 * σ)) := by
    rw [hs_eq, hzeta_eq]
    simp_rw [hterm_eq]
    simpa using Complex.reCLM.map_tsum (Complex.summable_ofReal.mpr hsum_real)
  have hint_le : ∀ N : ℕ,
      (1 - (N + 1 : ℝ) ^ (-(2 * σ - 1))) / (2 * σ - 1) ≤
        ∑ k ∈ Finset.range N, (k + 1 : ℝ) ^ (-(2 * σ)) := fun N ↦ by
    have hint_k : ∀ k : ℕ, IntervalIntegrable (fun x : ℝ ↦ x ^ (-(2 * σ))) volume
        (k + 1 : ℝ) (k + 2 : ℝ) := fun k ↦
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl <| by
        rw [uIcc_of_le (by linarith)] at hx
        change x ≠ 0
        linarith [hx.1, (by positivity : (0 : ℝ) < k + 1)]).intervalIntegrable
    have hstep : ∀ k : ℕ,
        ∫ x in (k + 1 : ℝ)..(k + 2 : ℝ), x ^ (-(2 * σ)) ≤ (k + 1 : ℝ) ^ (-(2 * σ)) := fun k ↦ by
      rw [show (k + 1 : ℝ) ^ (-(2 * σ)) =
          ∫ _ in (k + 1 : ℝ)..(k + 2 : ℝ), (k + 1 : ℝ) ^ (-(2 * σ)) by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
      exact intervalIntegral.integral_mono_on (by linarith) (hint_k k) intervalIntegrable_const
        fun x hx ↦ Real.rpow_le_rpow_of_nonpos (by positivity) hx.1 (by linarith)
    let a_seq : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    have hcon := intervalIntegral.sum_integral_adjacent_intervals (a := a_seq)
      (f := fun x : ℝ ↦ x ^ (-(2 * σ))) (n := N) fun k _ ↦ by
      dsimp only [a_seq]
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hint_k k
    have hsum_int :
        ∫ x in (1 : ℝ)..(N + 1 : ℝ), x ^ (-(2 * σ)) ≤
          ∑ k ∈ Finset.range N, (k + 1 : ℝ) ^ (-(2 * σ)) := by
      calc ∫ x in (1 : ℝ)..(N + 1 : ℝ), x ^ (-(2 * σ))
          = ∫ x in a_seq 0..a_seq N, x ^ (-(2 * σ)) := by dsimp only [a_seq]; simp
        _ = ∑ k ∈ Finset.range N, ∫ x in a_seq k..a_seq (k + 1), x ^ (-(2 * σ)) := hcon.symm
        _ = ∑ k ∈ Finset.range N, ∫ x in (k + 1 : ℝ)..(k + 2 : ℝ), x ^ (-(2 * σ)) :=
            Finset.sum_congr rfl fun k _ ↦ by dsimp only [a_seq]; norm_num [add_assoc]
        _ ≤ ∑ k ∈ Finset.range N, (k + 1 : ℝ) ^ (-(2 * σ)) :=
            Finset.sum_le_sum fun k _ ↦ hstep k
    have hnot0 : (0 : ℝ) ∉ uIcc (1 : ℝ) (N + 1 : ℝ) := by
      rw [uIcc_of_le (by linarith)]; intro h; linarith [h.1]
    have heval := integral_rpow (Or.inr ⟨show -(2 * σ) ≠ -1 by linarith, hnot0⟩)
    rw [heval, Real.one_rpow, show -(2 * σ) + 1 = -(2 * σ - 1) by ring, div_neg,
      ← neg_div, neg_sub] at hsum_int
    exact hsum_int
  have htend_nat : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have htend_pow : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ) ^ (-(2 * σ - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * σ - 1)).comp htend_nat
  have htend_lhs :
      Tendsto (fun N : ℕ ↦ (1 - (N + 1 : ℝ) ^ (-(2 * σ - 1))) / (2 * σ - 1)) atTop
        (𝓝 (1 / (2 * σ - 1))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub htend_pow).div_const (2 * σ - 1)
  have htend_rhs :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (k + 1 : ℝ) ^ (-(2 * σ))) atTop
        (𝓝 ((riemannZeta (2 * σ)).re)) := by
    rw [hzeta_re]
    exact hsum_real.hasSum.tendsto_sum_nat
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hint_le)

private lemma gcd_pair_rpow_diag {a : ℕ} (ha : 0 < a) (σ : ℝ) :
    (Nat.gcd a a : ℝ) ^ (2 * σ) / ((a * a : ℕ) : ℝ) ^ σ = 1 := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  rw [Nat.gcd_self, show ((a * a : ℕ) : ℝ) = (a : ℝ) ^ (2 : ℕ) by push_cast; ring,
    ← Real.rpow_natCast (a : ℝ) 2, ← Real.rpow_mul ha_pos.le,
    show ((2 : ℕ) : ℝ) * σ = 2 * σ by norm_num]
  exact div_self (Real.rpow_pos_of_pos ha_pos (2 * σ)).ne'

/-- Diagonal lower bound `l2NormSq f ≤ gcdSumReal f σ` for any finitely supported nonnegative
`f : ℕ → ℝ` with `f 0 = 0` and any `σ : ℝ`. -/
theorem gcdSumReal_le_l2NormSq {f : ℕ → ℝ} (hf0 : f 0 = 0) (hf_nn : ∀ n, 0 ≤ f n)
    (hf_supp : (Function.support f).Finite) (σ : ℝ) :
    l2NormSq f ≤ gcdSumReal f σ := by
  obtain ⟨S, hS⟩ := hf_supp.exists_finset_coe
  have hsub : ∀ n, f n ≠ 0 → n ∈ S.erase 0 := fun n hn ↦
    Finset.mem_erase.mpr ⟨fun h0 ↦ hn (h0 ▸ hf0), (Set.ext_iff.mp hS n).mpr hn⟩
  rw [l2NormSq_eq_sum hsub, gcdSumReal_eq_sum hsub σ, Finset.erase_idem]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  have ha0 : 0 < a := Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
  have hsingle :
      f a * f a * ((Nat.gcd a a : ℝ) ^ (2 * σ) / ((a * a : ℕ) : ℝ) ^ σ) ≤
        ∑ b ∈ S.erase 0, f a * f b * ((Nat.gcd a b : ℝ) ^ (2 * σ) / ((a * b : ℕ) : ℝ) ^ σ) :=
    Finset.single_le_sum
      (f := fun b ↦ f a * f b * ((Nat.gcd a b : ℝ) ^ (2 * σ) / ((a * b : ℕ) : ℝ) ^ σ))
      (fun b _ ↦ mul_nonneg (mul_nonneg (hf_nn a) (hf_nn b)) (by positivity)) ha
  rw [gcd_pair_rpow_diag ha0 σ, mul_one, ← sq] at hsingle
  exact hsingle

private lemma gcdSumReal_nonneg {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    (hf_supp : (Function.support f).Finite) (σ : ℝ) :
    0 ≤ gcdSumReal f σ := by
  obtain ⟨S, hS⟩ := hf_supp.exists_finset_coe
  rw [gcdSumReal_eq_sum (fun n hn ↦ (Set.ext_iff.mp hS n).mpr hn) σ]
  exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by
    have hfa := hf_nn a
    have hfb := hf_nn b
    positivity

private lemma gcdSumReal_half_le_general {f : ℕ → ℝ} (hf0 : f 0 = 0) (hf_nn : ∀ n, 0 ≤ f n)
    (hf_supp : (Function.support f).Finite) (hnorm2 : 1 ≤ l2NormSq f)
    {X c : ℝ} (hX : 1 < X) (hl1 : (l1Norm f) ^ 4 ≤ X ^ c) :
    gcdSumReal f (1 / 2) ≤
      (1 + Real.exp c) * gcdSumReal f (1 / 2 + 1 / Real.log X) := by
  classical
  obtain ⟨S, hS⟩ := hf_supp.exists_finset_coe
  have hsub : ∀ n, f n ≠ 0 → n ∈ S.erase 0 := fun n hn ↦
    Finset.mem_erase.mpr ⟨fun h0 ↦ hn (h0 ▸ hf0), (Set.ext_iff.mp hS n).mpr hn⟩
  set S' : Finset ℕ := S.erase 0
  set σ : ℝ := 1 / 2 + 1 / Real.log X
  have hlogX : 0 < Real.log X := Real.log_pos hX
  have hX_pos : 0 < X := zero_lt_one.trans hX
  have hl1_pos : 0 < l1Norm f := by
    by_contra hle
    push Not at hle
    have hl1_0 : l1Norm f = 0 := le_antisymm hle (l1Norm_nonneg f)
    rw [l1Norm_eq_sum hsub hf_nn] at hl1_0
    have hfz : ∀ n ∈ S', f n = 0 := fun n hn ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hf_nn k)).mp hl1_0 n hn
    have hl2_0 : l2NormSq f = 0 := by
      rw [l2NormSq_eq_sum hsub]
      exact Finset.sum_eq_zero fun n hn ↦ by simp [hfz n hn]
    linarith
  let r : ℕ → ℕ → ℝ := fun a b ↦ (Nat.gcd a b : ℝ) ^ 2 / ((a * b : ℕ) : ℝ)
  have hr_pos : ∀ a ∈ S', ∀ b ∈ S', 0 < r a b := fun a ha b hb ↦ by
    have ha0 : 0 < a := Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
    have hb0 : 0 < b := Nat.pos_of_ne_zero (Finset.mem_erase.mp hb).1
    have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha0
    dsimp only [r]
    positivity
  have hr_half : ∀ a ∈ S', ∀ b ∈ S',
      (Nat.gcd a b : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ) = (r a b) ^ (1 / 2 : ℝ) := by
    intro a ha b hb
    have hg0 : (0 : ℝ) ≤ (Nat.gcd a b : ℝ) := Nat.cast_nonneg _
    have hab0 : (0 : ℝ) ≤ ((a * b : ℕ) : ℝ) := Nat.cast_nonneg _
    dsimp only [r]
    rw [Real.div_rpow (sq_nonneg _) hab0, ← Real.rpow_natCast (Nat.gcd a b : ℝ) 2,
      ← Real.rpow_mul hg0, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hr_sig : ∀ a ∈ S', ∀ b ∈ S',
      (Nat.gcd a b : ℝ) ^ (2 * σ) / ((a * b : ℕ) : ℝ) ^ σ = (r a b) ^ σ := by
    intro a ha b hb
    have hg0 : (0 : ℝ) ≤ (Nat.gcd a b : ℝ) := Nat.cast_nonneg _
    have hab0 : (0 : ℝ) ≤ ((a * b : ℕ) : ℝ) := Nat.cast_nonneg _
    dsimp only [r]
    rw [Real.div_rpow (sq_nonneg _) hab0, ← Real.rpow_natCast (Nat.gcd a b : ℝ) 2,
      ← Real.rpow_mul hg0, show ((2 : ℕ) : ℝ) * σ = 2 * σ by norm_num]
  let T : ℝ := (l2NormSq f / (l1Norm f) ^ 2) ^ 2
  let P : Finset (ℕ × ℕ) := S' ×ˢ S'
  let P₁ : Finset (ℕ × ℕ) := P.filter fun p ↦ r p.1 p.2 < T
  let P₂ : Finset (ℕ × ℕ) := P.filter fun p ↦ T ≤ r p.1 p.2
  have hpart1 :
      ∑ p ∈ P₁, f p.1 * f p.2 * (r p.1 p.2) ^ (1 / 2 : ℝ) ≤ gcdSumReal f σ := by
    have hterm : ∀ p ∈ P₁,
        f p.1 * f p.2 * (r p.1 p.2) ^ (1 / 2 : ℝ) ≤
          f p.1 * f p.2 * (l2NormSq f / (l1Norm f) ^ 2) := fun p hp ↦ by
      have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
      have hp1 : p.1 ∈ S' := (Finset.mem_product.mp hpP).1
      have hp2 : p.2 ∈ S' := (Finset.mem_product.mp hpP).2
      have hlt : r p.1 p.2 < T := (Finset.mem_filter.mp hp).2
      have hrp : (r p.1 p.2) ^ (1 / 2 : ℝ) ≤ l2NormSq f / (l1Norm f) ^ 2 := by
        have h1 : (r p.1 p.2) ^ (1 / 2 : ℝ) ≤ T ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (hr_pos p.1 hp1 p.2 hp2).le hlt.le (by norm_num)
        have h2 : T ^ (1 / 2 : ℝ) = l2NormSq f / (l1Norm f) ^ 2 := by
          dsimp only [T]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
            show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
        exact h1.trans_eq h2
      exact mul_le_mul_of_nonneg_left hrp (mul_nonneg (hf_nn p.1) (hf_nn p.2))
    calc ∑ p ∈ P₁, f p.1 * f p.2 * (r p.1 p.2) ^ (1 / 2 : ℝ)
        ≤ ∑ p ∈ P₁, f p.1 * f p.2 * (l2NormSq f / (l1Norm f) ^ 2) := Finset.sum_le_sum hterm
      _ ≤ ∑ p ∈ P, f p.1 * f p.2 * (l2NormSq f / (l1Norm f) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ ↦
            mul_nonneg (mul_nonneg (hf_nn p.1) (hf_nn p.2)) (by positivity)
      _ = (∑ a ∈ S', ∑ b ∈ S', f a * f b) * (l2NormSq f / (l1Norm f) ^ 2) := by
          rw [← Finset.sum_mul]
          congr 1
          exact Finset.sum_product' (s := S') (t := S') (fun a b ↦ f a * f b)
      _ = (l1Norm f) ^ 2 * (l2NormSq f / (l1Norm f) ^ 2) := by
          rw [l1Norm_eq_sum hsub hf_nn, sq]
          congr 1
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = l2NormSq f := by field_simp [hl1_pos.ne']
      _ ≤ gcdSumReal f σ := gcdSumReal_le_l2NormSq hf0 hf_nn hf_supp σ
  have hpart2 :
      ∑ p ∈ P₂, f p.1 * f p.2 * (r p.1 p.2) ^ (1 / 2 : ℝ) ≤
        Real.exp c * gcdSumReal f σ := by
    have hXc_le_T : X ^ (-c) ≤ T := by
      have hpow_le : (l1Norm f) ^ (4 : ℕ) ≤ X ^ c := hl1
      have hinv1 : (X ^ c)⁻¹ ≤ ((l1Norm f) ^ (4 : ℕ))⁻¹ :=
        inv_anti₀ (pow_pos hl1_pos 4) hpow_le
      have hinv2 : ((l1Norm f) ^ (4 : ℕ))⁻¹ ≤ T := by
        have h1 : 1 ≤ l2NormSq f ^ 2 := by nlinarith
        have heq : T = l2NormSq f ^ 2 * ((l1Norm f) ^ (4 : ℕ))⁻¹ := by
          dsimp only [T]; ring
        rw [heq]
        exact le_mul_of_one_le_left (by positivity) h1
      rw [← Real.rpow_neg hX_pos.le] at hinv1
      exact hinv1.trans hinv2
    have hterm : ∀ p ∈ P₂,
        f p.1 * f p.2 * (r p.1 p.2) ^ (1 / 2 : ℝ) ≤
          Real.exp c * (f p.1 * f p.2 * (r p.1 p.2) ^ σ) := fun p hp ↦ by
      have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
      have hp1 : p.1 ∈ S' := (Finset.mem_product.mp hpP).1
      have hp2 : p.2 ∈ S' := (Finset.mem_product.mp hpP).2
      have hge : T ≤ r p.1 p.2 := (Finset.mem_filter.mp hp).2
      have hXc_pos : 0 < X ^ (-c) := Real.rpow_pos_of_pos hX_pos _
      have hexp_neg : 1 / 2 - σ ≤ 0 := by dsimp only [σ]; linarith [one_div_pos.mpr hlogX]
      have hr_pow : (r p.1 p.2) ^ (1 / 2 - σ) ≤ Real.exp c := by
        have h1 : (r p.1 p.2) ^ (1 / 2 - σ) ≤ (X ^ (-c)) ^ (1 / 2 - σ) :=
          Real.rpow_le_rpow_of_nonpos hXc_pos (hXc_le_T.trans hge) hexp_neg
        have h2 : (X ^ (-c)) ^ (1 / 2 - σ) = Real.exp c := by
          rw [← Real.rpow_mul hX_pos.le, Real.rpow_def_of_pos hX_pos]
          congr 1
          dsimp only [σ]
          field_simp [hlogX.ne']
          ring
        exact h1.trans_eq h2
      have hsplit_r : (r p.1 p.2) ^ (1 / 2 : ℝ) =
          (r p.1 p.2) ^ (1 / 2 - σ) * (r p.1 p.2) ^ σ := by
        rw [← Real.rpow_add (hr_pos p.1 hp1 p.2 hp2), sub_add_cancel]
      rw [hsplit_r]
      calc f p.1 * f p.2 * ((r p.1 p.2) ^ (1 / 2 - σ) * (r p.1 p.2) ^ σ)
          ≤ f p.1 * f p.2 * (Real.exp c * (r p.1 p.2) ^ σ) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hr_pow (Real.rpow_nonneg (hr_pos _ hp1 _ hp2).le _))
              (mul_nonneg (hf_nn p.1) (hf_nn p.2))
        _ = Real.exp c * (f p.1 * f p.2 * (r p.1 p.2) ^ σ) := by ring
    calc ∑ p ∈ P₂, f p.1 * f p.2 * (r p.1 p.2) ^ (1 / 2 : ℝ)
        ≤ ∑ p ∈ P₂, Real.exp c * (f p.1 * f p.2 * (r p.1 p.2) ^ σ) := Finset.sum_le_sum hterm
      _ = Real.exp c * ∑ p ∈ P₂, f p.1 * f p.2 * (r p.1 p.2) ^ σ := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp c * ∑ p ∈ P, f p.1 * f p.2 * (r p.1 p.2) ^ σ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ ↦ by
              have hpP := Finset.mem_product.mp hp
              exact mul_nonneg (mul_nonneg (hf_nn p.1) (hf_nn p.2))
                (Real.rpow_nonneg (hr_pos p.1 hpP.1 p.2 hpP.2).le _))
            (Real.exp_pos _).le
      _ = Real.exp c * gcdSumReal f σ := by
          congr 1
          rw [gcdSumReal_eq_sum hsub σ, Finset.erase_idem]
          dsimp only [P]
          rw [Finset.sum_product]
          exact (Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by
            rw [hr_sig a ha b hb]).symm
  have hsplit_sum :
      gcdSumReal f (1 / 2) =
        ∑ p ∈ P₁, f p.1 * f p.2 * (r p.1 p.2) ^ (1 / 2 : ℝ) +
          ∑ p ∈ P₂, f p.1 * f p.2 * (r p.1 p.2) ^ (1 / 2 : ℝ) := by
    rw [gcdSumReal_half_eq_sum hsub, Finset.erase_idem]
    have hcongr :
        ∑ a ∈ S', ∑ b ∈ S',
            f a * f b * ((Nat.gcd a b : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ)) =
          ∑ p ∈ P, f p.1 * f p.2 * (r p.1 p.2) ^ (1 / 2 : ℝ) := by
      dsimp only [P]
      rw [Finset.sum_product]
      exact Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by
        rw [hr_half a ha b hb]
    rw [hcongr]
    have hflt := Finset.sum_filter_add_sum_filter_not P (fun p ↦ r p.1 p.2 < T)
      (fun p ↦ f p.1 * f p.2 * (r p.1 p.2) ^ (1 / 2 : ℝ))
    simpa only [P₁, P₂, not_lt] using hflt.symm
  linarith

/-- Comparison lemma from `σ = 1 / 2` to `σ = 1 / 2 + 1 / log ‖f‖₁` when `1 ≤ ‖f‖₂²` and
`4 ≤ log ‖f‖₁`. -/
theorem gcdSumReal_half_le_of_one_le_l2NormSq {f : ℕ → ℝ} (hf0 : f 0 = 0)
    (hf_nn : ∀ n, 0 ≤ f n) (hf_supp : (Function.support f).Finite)
    (hnorm1 : 4 ≤ Real.log (l1Norm f)) (hnorm2 : 1 ≤ l2NormSq f) :
    gcdSumReal f (1 / 2) ≤
      (1 + Real.exp 4) * gcdSumReal f (1 / 2 + 1 / Real.log (l1Norm f)) := by
  have hl1_pos : 0 < l1Norm f := by
    by_contra h
    push Not at h
    have h0 : l1Norm f = 0 := le_antisymm h (l1Norm_nonneg f)
    rw [h0, Real.log_zero] at hnorm1
    linarith
  have hexp_le : Real.exp 4 ≤ l1Norm f := (Real.le_log_iff_exp_le hl1_pos).mp hnorm1
  have hl1_gt1 : 1 < l1Norm f := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hexp_le
  have hl1_pow : (l1Norm f) ^ 4 ≤ (l1Norm f) ^ (4 : ℝ) := by norm_num
  exact gcdSumReal_half_le_general hf0 hf_nn hf_supp hnorm2 hl1_gt1 hl1_pow

private def posRep (A : Finset ℕ) (n : ℕ) : ℝ :=
  if 0 < n then (repFun A (n : ℤ) : ℝ) else 0

private lemma posRep_support_subset (A : Finset ℕ) :
    ∀ n, posRep A n ≠ 0 → n ∈ Finset.Icc 1 (A.sup id) := by
  intro n hn
  simp only [posRep, ne_eq, ite_eq_right_iff, Nat.cast_eq_zero, not_forall] at hn
  obtain ⟨hnpos, hrep⟩ := hn
  have hle := abs_le_sup_of_repFun_ne_zero hrep
  rw [abs_of_nonneg (Int.natCast_nonneg n)] at hle
  exact Finset.mem_Icc.mpr ⟨hnpos, by exact_mod_cast hle⟩

private lemma posRep_nonneg (A : Finset ℕ) (n : ℕ) : 0 ≤ posRep A n := by
  dsimp only [posRep]; split_ifs <;> positivity

private lemma posRep_zero (A : Finset ℕ) : posRep A 0 = 0 := by simp [posRep]

private lemma finite_support_posRep (A : Finset ℕ) : (Function.support (posRep A)).Finite :=
  (Finset.Icc 1 (A.sup id)).finite_toSet.subset fun n hn ↦
    Finset.mem_coe.mpr (posRep_support_subset A n hn)

private lemma l1Norm_posRep (A : Finset ℕ) :
    l1Norm (posRep A) = ((A.card * (A.card - 1) / 2 : ℕ) : ℝ) := by
  rw [l1Norm_eq_sum (posRep_support_subset A) (posRep_nonneg A)]
  have hsum : ∑ n ∈ Finset.Icc 1 (A.sup id), posRep A n =
      ((∑ n ∈ Finset.Icc 1 (A.sup id), repFun A (n : ℤ) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 0 < n := (Finset.mem_Icc.mp hn).1
    simp [posRep, hn1]
  rw [hsum, sum_pos_repFun_eq]

private lemma two_mul_sum_pos_repFun_sq_eq (A : Finset ℕ) :
    A.card ^ 2 + 2 * ∑ v ∈ Finset.Icc 1 (A.sup (id : ℕ → ℕ)), repFun A (v : ℤ) ^ 2 = E[A] := by
  have hIcc :
      Finset.Icc (-((A.sup id : ℕ) : ℤ)) ((A.sup id : ℕ) : ℤ) =
        insert 0 ((Finset.Icc 1 (A.sup (id : ℕ → ℕ))).image (fun v : ℕ ↦ (v : ℤ)) ∪
          (Finset.Icc 1 (A.sup (id : ℕ → ℕ))).image (fun v : ℕ ↦ -(v : ℤ))) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · intro ⟨hlo, hhi⟩
      rcases lt_trichotomy z 0 with hz | rfl | hz
      · right; right; exact ⟨(-z).toNat, ⟨by omega, by omega⟩, by omega⟩
      · left; rfl
      · right; left; exact ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> omega
  have hdisj1 :
      Disjoint ((Finset.Icc 1 (A.sup (id : ℕ → ℕ))).image (fun v : ℕ ↦ (v : ℤ)))
        ((Finset.Icc 1 (A.sup (id : ℕ → ℕ))).image (fun v : ℕ ↦ -(v : ℤ))) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_image, Finset.mem_Icc] at hz1 hz2
    obtain ⟨v1, _, rfl⟩ := hz1
    obtain ⟨v2, _, h2⟩ := hz2
    omega
  have hnotmem :
      (0 : ℤ) ∉ (Finset.Icc 1 (A.sup (id : ℕ → ℕ))).image (fun v : ℕ ↦ (v : ℤ)) ∪
        (Finset.Icc 1 (A.sup (id : ℕ → ℕ))).image (fun v : ℕ ↦ -(v : ℤ)) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
    constructor <;> intro v _ <;> omega
  rw [← sum_repFun_sq_eq_addEnergy, hIcc, Finset.sum_insert hnotmem, Finset.sum_union hdisj1,
    Finset.sum_image (fun x _ y _ h ↦ by exact_mod_cast h),
    Finset.sum_image (fun x _ y _ h ↦ by omega)]
  simp only [repFun_neg, repFun_zero]
  ring

private lemma l2NormSq_posRep_eq (A : Finset ℕ) :
    l2NormSq (posRep A) = ((E[A] : ℝ) - (A.card : ℝ) ^ 2) / 2 := by
  rw [l2NormSq_eq_sum (posRep_support_subset A)]
  have hsum : ∑ n ∈ Finset.Icc 1 (A.sup id), posRep A n ^ 2 =
      ((∑ n ∈ Finset.Icc 1 (A.sup id), repFun A (n : ℤ) ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 0 < n := (Finset.mem_Icc.mp hn).1
    simp [posRep, hn1]
  have hE : (A.card : ℝ) ^ 2 +
      2 * ((∑ v ∈ Finset.Icc 1 (A.sup id), repFun A (v : ℤ) ^ 2 : ℕ) : ℝ) = (E[A] : ℝ) := by
    exact_mod_cast two_mul_sum_pos_repFun_sq_eq A
  rw [hsum]
  linarith

private lemma one_le_l2NormSq_posRep {A : Finset ℕ} (hA : 2 ≤ A.card) :
    1 ≤ l2NormSq (posRep A) := by
  have hl1_le_l2 : l1Norm (posRep A) ≤ l2NormSq (posRep A) := by
    rw [l1Norm_eq_sum (posRep_support_subset A) (posRep_nonneg A),
      l2NormSq_eq_sum (posRep_support_subset A)]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn1 : 0 < n := (Finset.mem_Icc.mp hn).1
    simp only [posRep, hn1, ↓reduceIte]
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (repFun A (n : ℤ))
  have hl1_ge1 : (1 : ℝ) ≤ l1Norm (posRep A) := by
    rw [l1Norm_posRep]
    have hnat : 1 ≤ A.card * (A.card - 1) / 2 := by
      have hmul : 2 ≤ A.card * (A.card - 1) :=
        Nat.mul_le_mul hA (by omega : 1 ≤ A.card - 1)
      exact Nat.div_pos hmul (by decide)
    exact_mod_cast hnat
  exact hl1_ge1.trans hl1_le_l2

/-- Representation-function comparison lemma from `σ = 1 / 2` to `σ = 1 / 2 + 1 / log |A|` for
finite `A : Finset ℕ` with `55 ≤ A.card`. -/
theorem gcdSumReal_repFun_half_le {A : Finset ℕ} (hA : 55 ≤ A.card) :
    gcdSumReal (fun n : ℕ ↦ if 0 < n then (repFun A (n : ℤ) : ℝ) else 0) (1 / 2) ≤
      (1 + Real.exp 8) *
        gcdSumReal (fun n : ℕ ↦ if 0 < n then (repFun A (n : ℤ) : ℝ) else 0)
          (1 / 2 + 1 / Real.log (A.card : ℝ)) := by
  change gcdSumReal (posRep A) (1 / 2) ≤
    (1 + Real.exp 8) * gcdSumReal (posRep A) (1 / 2 + 1 / Real.log (A.card : ℝ))
  have hnorm2 : 1 ≤ l2NormSq (posRep A) := one_le_l2NormSq_posRep (by omega)
  have hN_gt1 : (1 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 1 < A.card)
  have hl1_le : l1Norm (posRep A) ≤ (A.card : ℝ) ^ 2 := by
    rw [l1Norm_posRep]
    have hnat : A.card * (A.card - 1) / 2 ≤ A.card ^ 2 := by
      have h1 : A.card * (A.card - 1) ≤ A.card ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_left A.card (Nat.sub_le A.card 1)
      exact (Nat.div_le_self _ 2).trans h1
    exact_mod_cast hnat
  have hl1_pow : (l1Norm (posRep A)) ^ 4 ≤ (A.card : ℝ) ^ (8 : ℝ) := by
    have h1 : (l1Norm (posRep A)) ^ 4 ≤ ((A.card : ℝ) ^ 2) ^ 4 :=
      pow_le_pow_left₀ (l1Norm_nonneg (posRep A)) hl1_le 4
    have h2 : ((A.card : ℝ) ^ 2) ^ 4 = (A.card : ℝ) ^ (8 : ℝ) := by
      rw [← pow_mul]
      norm_num
    exact h1.trans_eq h2
  exact gcdSumReal_half_le_general (posRep_zero A) (posRep_nonneg A)
    (finite_support_posRep A) hnorm2 hN_gt1 hl1_pow

/-- Explicit finite-sum form of `gcdSumReal` at `σ = 1 / 2` for the positive-difference
representation function of `A : Finset ℕ`. -/
theorem gcdSumReal_repFun_half_eq_sum (A : Finset ℕ) :
    gcdSumReal (fun n : ℕ ↦ if 0 < n then (repFun A (n : ℤ) : ℝ) else 0) (1 / 2) =
      ∑ a ∈ Finset.Icc 1 (A.sup id), ∑ b ∈ Finset.Icc 1 (A.sup id),
        (repFun A (a : ℤ) : ℝ) * (repFun A (b : ℤ) : ℝ) *
          ((Nat.gcd a b : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ)) := by
  change gcdSumReal (posRep A) (1 / 2) = _
  have her : (Finset.Icc 1 (A.sup id)).erase 0 = Finset.Icc 1 (A.sup id) :=
    Finset.erase_eq_of_notMem (by simp)
  rw [gcdSumReal_half_eq_sum (posRep_support_subset A), her]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  have ha0 : 0 < a := (Finset.mem_Icc.mp ha).1
  have hb0 : 0 < b := (Finset.mem_Icc.mp hb).1
  simp [posRep, ha0, hb0]

/-! ### 2. Repaired Section 3 GCD-Sum Upper Bound -/

private lemma gcdSumReal_half_le_l1Norm_sq {f : ℕ → ℝ} (hf0 : f 0 = 0)
    (hf_nn : ∀ n, 0 ≤ f n) (hf_supp : (Function.support f).Finite) :
    gcdSumReal f (1 / 2) ≤ (l1Norm f) ^ 2 := by
  obtain ⟨S, hS⟩ := hf_supp.exists_finset_coe
  have hsub : ∀ n, f n ≠ 0 → n ∈ S.erase 0 := fun n hn ↦
    Finset.mem_erase.mpr ⟨fun h0 ↦ hn (h0 ▸ hf0), (Set.ext_iff.mp hS n).mpr hn⟩
  rw [gcdSumReal_half_eq_sum hsub, l1Norm_eq_sum hsub hf_nn, Finset.erase_idem]
  have hterm : ∀ a ∈ S.erase 0, ∀ b ∈ S.erase 0,
      f a * f b * ((Nat.gcd a b : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ)) ≤ f a * f b :=
    fun a ha b hb ↦ by
    have ha0 : 0 < a := Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
    have hb0 : 0 < b := Nat.pos_of_ne_zero (Finset.mem_erase.mp hb).1
    have hsq : Nat.gcd a b ^ 2 ≤ a * b := by
      rw [sq]
      exact Nat.mul_le_mul (Nat.gcd_le_left b ha0) (Nat.gcd_le_right a hb0)
    have hsqrt : (Nat.gcd a b : ℝ) ≤ Real.sqrt ((a * b : ℕ) : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast hsq)
    have hpos : (0 : ℝ) < Real.sqrt ((a * b : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos ha0 hb0)
    have hdiv : (Nat.gcd a b : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hpos).mpr hsqrt
    exact mul_le_of_le_one_right (mul_nonneg (hf_nn a) (hf_nn b)) hdiv
  calc ∑ a ∈ S.erase 0, ∑ b ∈ S.erase 0,
        f a * f b * ((Nat.gcd a b : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ))
      ≤ ∑ a ∈ S.erase 0, ∑ b ∈ S.erase 0, f a * f b :=
        Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ hterm a ha b hb
    _ = (∑ a ∈ S.erase 0, f a) ^ 2 := by
        rw [sq]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- **Repaired GCD-sum upper bound**: for finitely supported nonnegative `f : ℕ → ℝ` with
`f 0 = 0`, `4 ≤ log ‖f‖₁`, `1 ≤ ‖f‖₂²`, `(log ‖f‖₁)^4 ≤ K`, and
`multEnergySum f ≤ K * (‖f‖₂²)²`,
`S_f(1 / 2) ≤ 4 (1 + e^4) (log ‖f‖₁)^(β - 1) exp((5/2) √(log K) √(log log ‖f‖₁)) ‖f‖₂²`. -/
theorem gcdSum_upper_bound {f : ℕ → ℝ} (hf0 : f 0 = 0) (hf_nn : ∀ n, 0 ≤ f n)
    (hf_supp : (Function.support f).Finite) (hnorm1 : 4 ≤ Real.log (l1Norm f))
    (hnorm2 : 1 ≤ l2NormSq f) {K : ℝ} (hK : (Real.log (l1Norm f)) ^ 4 ≤ K)
    (hmul : multEnergySum f ≤ K * (l2NormSq f) ^ 2) :
    gcdSumReal f (1 / 2) ≤
      4 * (1 + Real.exp 4) * (Real.log (l1Norm f)) ^ (betaConst - 1) *
        Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) *
          Real.sqrt (Real.log (Real.log (l1Norm f)))) *
        l2NormSq f := by
  have hl1_pos : 0 < l1Norm f := by
    by_contra h
    push Not at h
    have h0 : l1Norm f = 0 := le_antisymm h (l1Norm_nonneg f)
    rw [h0, Real.log_zero] at hnorm1
    linarith
  set L : ℝ := Real.log (l1Norm f)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hlogK_ge : 4 * Real.log L ≤ Real.log K := by
    have hpow_pos : 0 < L ^ 4 := pow_pos (by linarith) 4
    have h1 := Real.log_le_log hpow_pos hK
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hlogK_pos : 0 < Real.log K := by linarith
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rcases eq_or_lt_of_le hnorm1 with hL_eq | hL_gt4
  · have hl1_eq : l1Norm f = Real.exp 4 := by
      have hlog_eq : Real.log (l1Norm f) = Real.log (Real.exp 4) := by
        rw [Real.log_exp]; exact hL_eq.symm
      exact Real.log_injOn_pos (Set.mem_Ioi.mpr hl1_pos) (Set.mem_Ioi.mpr (Real.exp_pos 4))
        hlog_eq
    have hgcd_le : gcdSumReal f (1 / 2) ≤ Real.exp 4 * Real.exp 4 := by
      calc gcdSumReal f (1 / 2) ≤ (l1Norm f) ^ 2 := gcdSumReal_half_le_l1Norm_sq hf0 hf_nn hf_supp
        _ = Real.exp 4 * Real.exp 4 := by rw [hl1_eq, sq]
    have hexp4_lt : Real.exp 4 < 81 := by
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h4 : (Real.exp 1) ^ (4 : ℕ) < 3 ^ (4 : ℕ) :=
        pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h4
      linarith [show (3 : ℝ) ^ (4 : ℕ) = 81 by norm_num]
    have hexp4_le : Real.exp 4 ≤ 1 + Real.exp 4 := by linarith
    have hbeta_ge1 : (1 : ℝ) ≤ L ^ (betaConst - 1) := by
      have h1 : 0 ≤ betaConst - 1 := by linarith [betaConst_bounds.1]
      exact Real.one_le_rpow (by linarith) h1
    have hsqrt_ge : 2 * Real.log L ≤ Real.sqrt (Real.log K) * Real.sqrt (Real.log L) := by
      have h1 : 2 * Real.sqrt (Real.log L) ≤ Real.sqrt (Real.log K) := by
        calc 2 * Real.sqrt (Real.log L)
            = Real.sqrt (4 * Real.log L) := by rw [Real.sqrt_mul (by norm_num), hsqrt4]
          _ ≤ Real.sqrt (Real.log K) := Real.sqrt_le_sqrt hlogK_ge
      calc 2 * Real.log L = (2 * Real.sqrt (Real.log L)) * Real.sqrt (Real.log L) := by
            rw [mul_assoc, Real.mul_self_sqrt hlogL_pos.le]
        _ ≤ Real.sqrt (Real.log K) * Real.sqrt (Real.log L) :=
            mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    have hexp_ge : (1024 : ℝ) ≤ Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) *
        Real.sqrt (Real.log L)) := by
      have h5 : 5 * Real.log 4 ≤
          (5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log L) := by
        rw [hL_eq]
        linarith
      have h1024 : (1024 : ℝ) = Real.exp (5 * Real.log 4) := by
        rw [show (5 : ℝ) * Real.log 4 = ((5 : ℕ) : ℝ) * Real.log 4 by norm_num,
          ← Real.log_pow, Real.exp_log (by positivity)]
        norm_num
      exact h1024 ▸ Real.exp_le_exp.mpr h5
    have hmul_rhs :
        Real.exp 4 ≤ 4 * L ^ (betaConst - 1) *
          Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log L)) *
          l2NormSq f := by
      have h4_le : (4 : ℝ) ≤ 4 * L ^ (betaConst - 1) := by linarith
      have h1 : (4096 : ℝ) ≤ 4 * L ^ (betaConst - 1) *
          Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log L)) := by
        calc (4096 : ℝ) = 4 * 1024 := by norm_num
          _ ≤ (4 * L ^ (betaConst - 1)) * Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) *
                Real.sqrt (Real.log L)) := mul_le_mul h4_le hexp_ge (by positivity) (by positivity)
      have h2 : (4096 : ℝ) ≤ 4 * L ^ (betaConst - 1) *
          Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log L)) *
          l2NormSq f := h1.trans (le_mul_of_one_le_right (by positivity) hnorm2)
      linarith
    calc gcdSumReal f (1 / 2) ≤ Real.exp 4 * Real.exp 4 := hgcd_le
      _ ≤ (1 + Real.exp 4) * (4 * L ^ (betaConst - 1) *
            Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log L)) *
            l2NormSq f) := mul_le_mul hexp4_le hmul_rhs (Real.exp_pos 4).le (by positivity)
      _ = 4 * (1 + Real.exp 4) * L ^ (betaConst - 1) *
            Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log L)) *
            l2NormSq f := by ring
  · set σ : ℝ := 1 / 2 + 1 / L
    have hσ0 : 1 / 2 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr (by linarith : 0 < L)]
    have hσ1 : σ < 3 / 4 := by
      dsimp only [σ]
      have hdiv : 1 / L < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) hL_gt4
      linarith
    have hσ_inv : (σ - 1 / 2)⁻¹ = L := by
      dsimp only [σ]
      rw [add_sub_cancel_left, one_div, inv_inv]
    set l : ℝ := Real.sqrt (Real.log K) / Real.sqrt (Real.log L) - 1
    have hl : 1 ≤ l := by
      have hsq_ge : 2 * Real.sqrt (Real.log L) ≤ Real.sqrt (Real.log K) := by
        calc 2 * Real.sqrt (Real.log L)
            = Real.sqrt (4 * Real.log L) := by rw [Real.sqrt_mul (by norm_num), hsqrt4]
          _ ≤ Real.sqrt (Real.log K) := Real.sqrt_le_sqrt hlogK_ge
      have hdiv_ge : 2 ≤ Real.sqrt (Real.log K) / Real.sqrt (Real.log L) :=
        (le_div_iff₀ (Real.sqrt_pos.mpr hlogL_pos)).mpr hsq_ge
      dsimp only [l]; linarith
    set V : ℝ := Real.exp ((betaConst / 2 + (5 / 4 : ℝ) * (l + 1)) * Real.log L)
    have hV : 0 < V := Real.exp_pos _
    have hbound := integral_norm_sq_randomDirichlet_mul_zetaX_bound hf_supp hσ0 hσ1 hV hl
    rw [integral_norm_sq_randomDirichlet_mul_zetaX hf_supp hσ0, hσ_inv] at hbound
    have hl1_eq : l + 1 = Real.sqrt (Real.log K) / Real.sqrt (Real.log L) := by
      dsimp only [l]; ring
    have hl1_mul : (l + 1) * Real.log L = Real.sqrt (Real.log K) * Real.sqrt (Real.log L) := by
      rw [hl1_eq]
      have hsq : Real.log L = Real.sqrt (Real.log L) * Real.sqrt (Real.log L) :=
        (Real.mul_self_sqrt hlogL_pos.le).symm
      conv_lhs => rhs; rw [hsq]
      field_simp [(Real.sqrt_pos.mpr hlogL_pos).ne']
    have hV2_eq : V ^ 2 = L ^ betaConst *
        Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log L)) := by
      dsimp only [V]
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, show 2 * ((betaConst / 2 + (5 / 4 : ℝ) * (l + 1)) *
          Real.log L) = betaConst * Real.log L + (5 / 2 : ℝ) * ((l + 1) * Real.log L) by ring,
        hl1_mul, Real.exp_add, Real.rpow_def_of_pos (by linarith : 0 < L), mul_comm betaConst]
      ring_nf
    have hsqrt_mult : Real.sqrt (multEnergySum f) ≤ Real.sqrt K * l2NormSq f := by
      calc Real.sqrt (multEnergySum f)
          ≤ Real.sqrt (K * (l2NormSq f) ^ 2) := Real.sqrt_le_sqrt hmul
        _ = Real.sqrt K * Real.sqrt ((l2NormSq f) ^ 2) := Real.sqrt_mul hK_pos.le _
        _ = Real.sqrt K * l2NormSq f := by rw [Real.sqrt_sq (by linarith)]
    have hsqrtK_eq : Real.sqrt K = Real.exp ((1 / 2 : ℝ) * (l + 1) ^ 2 * Real.log L) := by
      have hsq_log : (l + 1) ^ 2 * Real.log L = Real.log K := by
        rw [hl1_eq, div_pow, Real.sq_sqrt hlogK_pos.le, Real.sq_sqrt hlogL_pos.le]
        field_simp [hlogL_pos.ne']
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hK_pos, mul_comm (Real.log K), ← hsq_log]
      ring_nf
    have hVneg_eq :
        V ^ (-(2 * l)) * Real.sqrt K *
            Real.exp ((2 * (l + 1) ^ 2 + betaConst * (l + 1)) * Real.log L) = V ^ 2 := by
      have hVn : V ^ (-(2 * l)) =
          Real.exp ((-(2 * l) * (betaConst / 2 + (5 / 4 : ℝ) * (l + 1))) * Real.log L) := by
        dsimp only [V]
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 1; ring
      have hV2' : V ^ 2 =
          Real.exp ((2 * (betaConst / 2 + (5 / 4 : ℝ) * (l + 1))) * Real.log L) := by
        dsimp only [V]
        rw [← Real.exp_nat_mul, Nat.cast_ofNat]
        congr 1; ring
      rw [hVn, hsqrtK_eq, ← Real.exp_add, ← Real.exp_add, hV2']
      congr 1
      ring
    have hterm2_le :
        V ^ (-(2 * l)) * Real.sqrt (multEnergySum f) *
            Real.exp ((2 * (l + 1) ^ 2 + betaConst * (l + 1)) * Real.log L) ≤
          l2NormSq f * V ^ 2 := by
      calc V ^ (-(2 * l)) * Real.sqrt (multEnergySum f) *
              Real.exp ((2 * (l + 1) ^ 2 + betaConst * (l + 1)) * Real.log L)
          ≤ V ^ (-(2 * l)) * (Real.sqrt K * l2NormSq f) *
              Real.exp ((2 * (l + 1) ^ 2 + betaConst * (l + 1)) * Real.log L) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsqrt_mult (Real.rpow_nonneg hV.le _)) (Real.exp_pos _).le
        _ = l2NormSq f * (V ^ (-(2 * l)) * Real.sqrt K *
              Real.exp ((2 * (l + 1) ^ 2 + betaConst * (l + 1)) * Real.log L)) := by ring
        _ = l2NormSq f * V ^ 2 := by rw [hVneg_eq]
    have hmoment_le : (riemannZeta (2 * σ)).re * gcdSumReal f σ ≤ 2 * l2NormSq f * V ^ 2 := by
      linarith
    have hzeta_ge : L / 2 ≤ (riemannZeta (2 * σ)).re := by
      have h1 := inv_two_mul_sub_one_le_riemannZeta_re hσ0
      have h2 : 1 / (2 * σ - 1) = L / 2 := by
        dsimp only [σ]
        field_simp [show (0 : ℝ) < L by linarith]
        ring
      rwa [h2] at h1
    have hgcd_sig_nn : 0 ≤ gcdSumReal f σ := gcdSumReal_nonneg hf_nn hf_supp σ
    have hsig_le : (L / 2) * gcdSumReal f σ ≤ 2 * l2NormSq f * V ^ 2 :=
      (mul_le_mul_of_nonneg_right hzeta_ge hgcd_sig_nn).trans hmoment_le
    have hgcd_sig_le : gcdSumReal f σ ≤
        4 * L ^ (betaConst - 1) *
          Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log L)) *
          l2NormSq f := by
      have hL_pos : 0 < L := by linarith
      have hdiv_le : gcdSumReal f σ ≤ (4 / L) * l2NormSq f * V ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hsig_le (by positivity : 0 ≤ 2 / L)
        have hL_ne : L ≠ 0 := hL_pos.ne'
        have hl : 2 / L * (L / 2 * gcdSumReal f σ) = gcdSumReal f σ := by
          field_simp [hL_ne]
        have hr : 2 / L * (2 * l2NormSq f * V ^ 2) = 4 / L * l2NormSq f * V ^ 2 := by
          field_simp [hL_ne]; ring
        linarith [hl, hr]
      have hpow_sub : L ^ (betaConst - 1) = L ^ betaConst / L := by
        rw [Real.rpow_sub hL_pos, Real.rpow_one, div_eq_mul_inv]
      refine hdiv_le.trans_eq ?_
      rw [hV2_eq, hpow_sub]
      ring
    have hhalf := gcdSumReal_half_le_of_one_le_l2NormSq hf0 hf_nn hf_supp hnorm1 hnorm2
    change gcdSumReal f (1 / 2) ≤ (1 + Real.exp 4) * gcdSumReal f σ at hhalf
    calc gcdSumReal f (1 / 2) ≤ (1 + Real.exp 4) * gcdSumReal f σ := hhalf
      _ ≤ (1 + Real.exp 4) * (4 * L ^ (betaConst - 1) *
            Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log L)) *
            l2NormSq f) := mul_le_mul_of_nonneg_left hgcd_sig_le (by positivity)
      _ = 4 * (1 + Real.exp 4) * L ^ (betaConst - 1) *
            Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log L)) *
            l2NormSq f := by ring

/-- **Repaired `arXiv:2506.15274v2` Theorem 3.1 (integer-ceiling form)**: for finitely supported
nonnegative `f : ℕ → ℝ` with `f 0 = 0`, `4 ≤ log ‖f‖₁`, `1 ≤ ‖f‖₂²`, `(log ‖f‖₁)^4 ≤ K`, and
`multEnergySum f ≤ K * (‖f‖₂²)²`, `S_f(1/2)` is bounded by
`4(1+e^4) ((log ‖f‖₁)^β / log ‖f‖₁) exp((5/2)⌈√(log K / log log ‖f‖₁)⌉ log log ‖f‖₁) ‖f‖₂²`. -/
theorem gcdSum_upper_bound_v2 {f : ℕ → ℝ} (hf0 : f 0 = 0) (hf_nn : ∀ n, 0 ≤ f n)
    (hf_supp : (Function.support f).Finite) (hnorm1 : 4 ≤ Real.log (l1Norm f))
    (hnorm2 : 1 ≤ l2NormSq f) {K : ℝ} (hK : (Real.log (l1Norm f)) ^ 4 ≤ K)
    (hmul : multEnergySum f ≤ K * (l2NormSq f) ^ 2) :
    gcdSumReal f (1 / 2) ≤
      4 * (1 + Real.exp 4) *
        ((Real.log (l1Norm f)) ^ betaConst / Real.log (l1Norm f)) *
        Real.exp ((5 / 2 : ℝ) *
          (Nat.ceil (Real.sqrt (Real.log K / Real.log (Real.log (l1Norm f)))) : ℝ) *
          Real.log (Real.log (l1Norm f))) *
        l2NormSq f := by
  set L : ℝ := Real.log (l1Norm f)
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hK_ge : (4 : ℝ) ^ 4 ≤ K := (pow_le_pow_left₀ (by norm_num) hnorm1 4).trans hK
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  have hrpow_eq : L ^ (betaConst - 1) = L ^ betaConst / L := by
    rw [Real.rpow_sub hL_pos, Real.rpow_one]
  have hsqrt_le :
      Real.sqrt (Real.log K) * Real.sqrt (Real.log L) ≤
        (Nat.ceil (Real.sqrt (Real.log K / Real.log L)) : ℝ) * Real.log L := by
    calc Real.sqrt (Real.log K) * Real.sqrt (Real.log L)
        = Real.sqrt (Real.log K / Real.log L) * Real.sqrt (Real.log L) *
            Real.sqrt (Real.log L) := by
          rw [Real.sqrt_div hlogK_nn, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hlogL_pos)]
      _ = Real.sqrt (Real.log K / Real.log L) * Real.log L := by
          rw [mul_assoc, Real.mul_self_sqrt hlogL_pos.le]
      _ ≤ (Nat.ceil (Real.sqrt (Real.log K / Real.log L)) : ℝ) * Real.log L :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) hlogL_pos.le
  have hexp_le :
      Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log L)) ≤
        Real.exp ((5 / 2 : ℝ) *
          (Nat.ceil (Real.sqrt (Real.log K / Real.log L)) : ℝ) * Real.log L) := by
    refine Real.exp_le_exp.mpr ?_
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 5 / 2)
  have hbase := gcdSum_upper_bound hf0 hf_nn hf_supp hnorm1 hnorm2 hK hmul
  rw [hrpow_eq] at hbase
  refine hbase.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    (l2NormSq_nonneg f)

/-! ### 3. Counterexample to the Unnormalized Section 3 Bound -/

/-- Counterexample weight family `f_m(n) = (e^4 / m) * 1_{[1, m]}(n)` having fixed `‖f_m‖₁ = e^4`
(`log ‖f_m‖₁ = 4`) and vanishing `‖f_m‖₂² = e^8 / m`. -/
noncomputable def unnormCounterexample (m n : ℕ) : ℝ :=
  if 1 ≤ n ∧ n ≤ m then Real.exp 4 / (m : ℝ) else 0

/-- Definitional expansion of `unnormCounterexample`. -/
theorem unnormCounterexample_def (m n : ℕ) :
    unnormCounterexample m n = if 1 ≤ n ∧ n ≤ m then Real.exp 4 / (m : ℝ) else 0 := by rfl

private lemma unnormCounterexample_zero (m : ℕ) : unnormCounterexample m 0 = 0 := by
  simp [unnormCounterexample]

private lemma unnormCounterexample_nonneg (m n : ℕ) : 0 ≤ unnormCounterexample m n := by
  unfold unnormCounterexample
  split_ifs <;> positivity

private lemma unnormCounterexample_support_subset (m : ℕ) :
    ∀ n, unnormCounterexample m n ≠ 0 → n ∈ Finset.Icc 1 m := by
  intro n hn
  unfold unnormCounterexample at hn
  split_ifs at hn with h
  · exact Finset.mem_Icc.mpr h
  · exact False.elim (hn rfl)

private lemma finite_support_unnormCounterexample (m : ℕ) :
    (Function.support (unnormCounterexample m)).Finite :=
  (Finset.Icc 1 m).finite_toSet.subset fun n hn ↦
    Finset.mem_coe.mpr (unnormCounterexample_support_subset m n hn)

private lemma l1Norm_unnormCounterexample {m : ℕ} (hm : 1 ≤ m) :
    l1Norm (unnormCounterexample m) = Real.exp 4 := by
  rw [l1Norm_eq_sum (unnormCounterexample_support_subset m) (unnormCounterexample_nonneg m)]
  have hsum : ∑ n ∈ Finset.Icc 1 m, unnormCounterexample m n =
      ∑ _n ∈ Finset.Icc 1 m, Real.exp 4 / (m : ℝ) :=
    Finset.sum_congr rfl fun n hn ↦ by
      simp [unnormCounterexample, Finset.mem_Icc.mp hn]
  rw [hsum, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  field_simp [hm_pos.ne']

private lemma l2NormSq_unnormCounterexample {m : ℕ} (hm : 1 ≤ m) :
    l2NormSq (unnormCounterexample m) = Real.exp 8 / (m : ℝ) := by
  rw [l2NormSq_eq_sum (unnormCounterexample_support_subset m)]
  have hsum : ∑ n ∈ Finset.Icc 1 m, unnormCounterexample m n ^ 2 =
      ∑ _n ∈ Finset.Icc 1 m, (Real.exp 4 / (m : ℝ)) ^ 2 :=
    Finset.sum_congr rfl fun n hn ↦ by
      simp [unnormCounterexample, Finset.mem_Icc.mp hn]
  rw [hsum, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hexp8 : Real.exp 4 ^ 2 = Real.exp 8 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [div_pow, hexp8]
  field_simp [hm_pos.ne']

private lemma multEnergySum_unnormCounterexample_le {m : ℕ} (hm : 1 ≤ m) :
    multEnergySum (unnormCounterexample m) ≤
      2 * (1 + Real.log (m : ℝ)) * (l2NormSq (unnormCounterexample m)) ^ 2 := by
  rw [multEnergySum_eq_sum (unnormCounterexample_support_subset m)]
  have her : (Finset.Icc 1 m).erase 0 = Finset.Icc 1 m := Finset.erase_eq_of_notMem (by simp)
  rw [her]
  let Q : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m) ×ˢ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m)).filter
      fun q ↦ q.1.1 * q.1.2 = q.2.1 * q.2.2
  have h1 :
      ∑ a ∈ Finset.Icc 1 m, ∑ b ∈ Finset.Icc 1 m, ∑ c ∈ Finset.Icc 1 m, ∑ d ∈ Finset.Icc 1 m,
          (if a * b = c * d then
            unnormCounterexample m a * unnormCounterexample m b *
              unnormCounterexample m c * unnormCounterexample m d
          else 0) =
        ∑ q ∈ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m) ×ˢ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m),
          if q.1.1 * q.1.2 = q.2.1 * q.2.2 then (Real.exp 4 / (m : ℝ)) ^ 4 else 0 := by
    rw [Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun d hd ↦ ?_
    simp only [unnormCounterexample, Finset.mem_Icc.mp ha, Finset.mem_Icc.mp hb,
      Finset.mem_Icc.mp hc, Finset.mem_Icc.mp hd, and_self, ↓reduceIte]
    split_ifs <;> ring
  have hsum_eq :
      (∑ q ∈ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m) ×ˢ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m),
          if q.1.1 * q.1.2 = q.2.1 * q.2.2 then (Real.exp 4 / (m : ℝ)) ^ 4 else 0) =
        (Q.card : ℝ) * (Real.exp 4 / (m : ℝ)) ^ 4 := by
    rw [← Finset.sum_filter]
    change ∑ _q ∈ Q, (Real.exp 4 / (m : ℝ)) ^ 4 = _
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [h1, hsum_eq]
  have hcard := card_mul_eq_mul_Icc_le hm
  change (Q.card : ℝ) ≤ 2 * (m : ℝ) ^ 2 * (1 + Real.log (m : ℝ)) at hcard
  have hlog_nn : 0 ≤ 1 + Real.log (m : ℝ) := by
    have : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    linarith [Real.log_nonneg this]
  have hpow4 : ((Real.exp 4 / (m : ℝ)) ^ 4) = ((Real.exp 8 / (m : ℝ)) ^ 2) / (m : ℝ) ^ 2 := by
    have hexp8 : Real.exp 4 ^ 4 = Real.exp 8 ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [div_pow, div_pow, hexp8]
    field_simp [hm_pos.ne']
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  calc (Q.card : ℝ) * (Real.exp 4 / (m : ℝ)) ^ 4
      ≤ (2 * (m : ℝ) ^ 2 * (1 + Real.log (m : ℝ))) * (Real.exp 4 / (m : ℝ)) ^ 4 :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * (1 + Real.log (m : ℝ)) * (Real.exp 8 / (m : ℝ)) ^ 2 := by
        rw [hpow4]
        field_simp [hm_pos.ne']
    _ = 2 * (1 + Real.log (m : ℝ)) * (l2NormSq (unnormCounterexample m)) ^ 2 := by
        rw [l2NormSq_unnormCounterexample hm]

private lemma gcdSumReal_unnormCounterexample_ge {m : ℕ} (hm : 4 ≤ m) :
    (1 / 12 : ℝ) * Real.log ((m : ℝ) / 4) * l2NormSq (unnormCounterexample m) ≤
      gcdSumReal (unnormCounterexample m) (1 / 2) := by
  have hm1 : 1 ≤ m := by omega
  rw [gcdSumReal_half_eq_sum (unnormCounterexample_support_subset m)]
  have her : (Finset.Icc 1 m).erase 0 = Finset.Icc 1 m := Finset.erase_eq_of_notMem (by simp)
  rw [her]
  have hcongr :
      ∑ a ∈ Finset.Icc 1 m, ∑ b ∈ Finset.Icc 1 m,
          unnormCounterexample m a * unnormCounterexample m b *
            ((Nat.gcd a b : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ)) =
        (Real.exp 4 / (m : ℝ)) ^ 2 *
          ∑ a ∈ Finset.Icc 1 m, ∑ b ∈ Finset.Icc 1 m,
            (Nat.gcd a b : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    simp only [unnormCounterexample, Finset.mem_Icc.mp ha, Finset.mem_Icc.mp hb, and_self,
      ↓reduceIte]
    ring
  rw [hcongr]
  have hsum_ge := sum_gcd_div_sqrt_Icc_ge hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hexp8 : Real.exp 4 ^ 2 = Real.exp 8 := by
    rw [← Real.exp_nat_mul]; norm_num
  calc (1 / 12 : ℝ) * Real.log ((m : ℝ) / 4) * l2NormSq (unnormCounterexample m)
      = (Real.exp 4 / (m : ℝ)) ^ 2 * ((1 / 12 : ℝ) * (m : ℝ) * Real.log ((m : ℝ) / 4)) := by
        rw [l2NormSq_unnormCounterexample hm1, div_pow, hexp8]
        field_simp [hm_pos.ne']
    _ ≤ (Real.exp 4 / (m : ℝ)) ^ 2 *
          ∑ a ∈ Finset.Icc 1 m, ∑ b ∈ Finset.Icc 1 m,
            (Nat.gcd a b : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)

/-- **Counterexample divergence**: for `f_m = unnormCounterexample m` and
`K_m = max 256 (2 * (1 + log m))`, the ratio of `gcdSumReal f_m (1/2)` to the Section 3
right-hand side `‖f_m‖₂² * exp((5/2) √(log K_m) √(log 4))` tends to `+∞` as `m → ∞`. -/
theorem unnormCounterexample_ratio_tendsto_atTop :
    Tendsto (fun m : ℕ ↦
      gcdSumReal (unnormCounterexample m) (1 / 2) /
        (l2NormSq (unnormCounterexample m) *
          Real.exp ((5 / 2 : ℝ) *
            Real.sqrt (Real.log (max 256 (2 * (1 + Real.log (m : ℝ))))) *
            Real.sqrt (Real.log 4))))
      atTop atTop := by
  let c : ℝ := (5 / 2 : ℝ) * Real.sqrt (Real.log 4)
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have htend_log : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htend_sqrt : Tendsto (fun m : ℕ ↦ (1 / 24 : ℝ) * Real.sqrt (Real.log (m : ℝ)))
      atTop atTop := by
    have h1 : Tendsto (fun m : ℕ ↦ Real.sqrt (Real.log (m : ℝ))) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp htend_log) ((max b 0) ^ 2)
      refine ⟨N, fun m hm ↦ ?_⟩
      exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le (hN m hm))
    exact Tendsto.const_mul_atTop (by norm_num) h1
  have htend_log4t : Tendsto (fun m : ℕ ↦ Real.log (4 * Real.log (m : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Tendsto.const_mul_atTop (by norm_num) htend_log)
  have hev_m : ∀ᶠ m : ℕ in atTop, 4 ≤ m := eventually_ge_atTop 4
  have hev_t : ∀ᶠ m : ℕ in atTop, 128 ≤ Real.log (m : ℝ) := htend_log.eventually_ge_atTop 128
  have hev_w : ∀ᶠ m : ℕ in atTop, 16 * c ^ 2 ≤ Real.log (4 * Real.log (m : ℝ)) :=
    htend_log4t.eventually_ge_atTop (16 * c ^ 2)
  have hev_le : ∀ᶠ m : ℕ in atTop,
      (1 / 24 : ℝ) * Real.sqrt (Real.log (m : ℝ)) ≤
        gcdSumReal (unnormCounterexample m) (1 / 2) /
          (l2NormSq (unnormCounterexample m) *
            Real.exp ((5 / 2 : ℝ) *
              Real.sqrt (Real.log (max 256 (2 * (1 + Real.log (m : ℝ))))) *
              Real.sqrt (Real.log 4))) := by
    filter_upwards [hev_m, hev_t, hev_w] with m hm ht hw
    set t : ℝ := Real.log (m : ℝ)
    set K : ℝ := max 256 (2 * (1 + t))
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hl2_eq : l2NormSq (unnormCounterexample m) = Real.exp 8 / (m : ℝ) :=
      l2NormSq_unnormCounterexample hm1
    have hl2_pos : 0 < l2NormSq (unnormCounterexample m) := by rw [hl2_eq]; positivity
    have hK_eq : K = 2 * (1 + t) := max_eq_right (by linarith)
    have hK_le : K ≤ 4 * t := by rw [hK_eq]; linarith
    have hK_pos : 0 < K := by linarith
    have hlogK_le : Real.log K ≤ Real.log (4 * t) := Real.log_le_log hK_pos hK_le
    have hlog4t_nn : 0 ≤ Real.log (4 * t) := by
      exact Real.log_nonneg (by linarith)
    have hcw_le : c * Real.sqrt (Real.log (4 * t)) ≤ (1 / 4 : ℝ) * Real.log (4 * t) := by
      have hsq : (c * Real.sqrt (Real.log (4 * t))) ^ 2 ≤ ((1 / 4 : ℝ) * Real.log (4 * t)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hlog4t_nn]
        nlinarith [hw]
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq
    have h4t_le : 4 * t ≤ t ^ 2 := by nlinarith
    have hlog4t_le : Real.log (4 * t) ≤ 2 * Real.log t := by
      have h1 : Real.log (4 * t) ≤ Real.log (t ^ 2) := Real.log_le_log (by linarith) h4t_le
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hexp_le_sqrt :
        Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log 4)) ≤
          Real.sqrt t := by
      have harg : (5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log 4) ≤
          (1 / 2 : ℝ) * Real.log t := by
        calc (5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log 4)
            = c * Real.sqrt (Real.log K) := by dsimp only [c]; ring
          _ ≤ c * Real.sqrt (Real.log (4 * t)) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlogK_le) hc_nn
          _ ≤ (1 / 4 : ℝ) * Real.log (4 * t) := hcw_le
          _ ≤ (1 / 4 : ℝ) * (2 * Real.log t) := by linarith
          _ = (1 / 2 : ℝ) * Real.log t := by ring
      calc Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log 4))
          ≤ Real.exp ((1 / 2 : ℝ) * Real.log t) := Real.exp_le_exp.mpr harg
        _ = Real.sqrt t := by
            rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith : 0 < t), mul_comm]
    have hlog4_lt : Real.log 4 < 4 := by
      have h4_lt : (4 : ℝ) < Real.exp 4 := by
        have h1 : (2 : ℝ) < Real.exp 1 := by
          linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        have h4 : (2 : ℝ) ^ (4 : ℕ) < (Real.exp 1) ^ (4 : ℕ) :=
          pow_lt_pow_left₀ h1 (by norm_num) (by decide)
        rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h4
        linarith [show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num]
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h4_lt
    have hlogm4_ge : t / 2 ≤ Real.log ((m : ℝ) / 4) := by
      rw [Real.log_div hm_pos.ne' (by norm_num)]
      linarith
    have hgcd_ge := gcdSumReal_unnormCounterexample_ge hm
    have hdiv_ge : (1 / 12 : ℝ) * Real.log ((m : ℝ) / 4) ≤
        gcdSumReal (unnormCounterexample m) (1 / 2) / l2NormSq (unnormCounterexample m) :=
      (le_div_iff₀ hl2_pos).mpr hgcd_ge
    have hdiv_ge' : t / 24 ≤
        gcdSumReal (unnormCounterexample m) (1 / 2) / l2NormSq (unnormCounterexample m) := by
      linarith
    have hsqrt_t_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
    have hden_pos :
        0 < Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log 4)) :=
      Real.exp_pos _
    calc (1 / 24 : ℝ) * Real.sqrt t
        = (t / 24) / Real.sqrt t := by
          have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt (by linarith)
          field_simp [hsqrt_t_pos.ne']
          linarith [hsq]
      _ ≤ (gcdSumReal (unnormCounterexample m) (1 / 2) / l2NormSq (unnormCounterexample m)) /
            Real.sqrt t := div_le_div_of_nonneg_right hdiv_ge' hsqrt_t_pos.le
      _ ≤ (gcdSumReal (unnormCounterexample m) (1 / 2) / l2NormSq (unnormCounterexample m)) /
            Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log 4)) :=
          div_le_div_of_nonneg_left (div_nonneg (gcdSumReal_nonneg (unnormCounterexample_nonneg m)
            (finite_support_unnormCounterexample m) (1 / 2)) hl2_pos.le) hden_pos hexp_le_sqrt
      _ = gcdSumReal (unnormCounterexample m) (1 / 2) /
            (l2NormSq (unnormCounterexample m) *
              Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log 4))) := by
          rw [div_div]
  exact tendsto_atTop_mono' atTop hev_le htend_sqrt

/-- **Counterexample to the unnormalized Section 3 GCD-sum bound**: without a normalization
hypothesis such as `1 ≤ l2NormSq f`, for every `C : ℝ` there exist finitely supported
nonnegative `f : ℕ → ℝ` with `f 0 = 0`, `4 ≤ log ‖f‖₁`, `(log ‖f‖₁)^4 ≤ K`, and
`multEnergySum f ≤ K * (‖f‖₂²)²` that exceed `C` times the printed upper bound. -/
theorem exists_counterexample_unnorm_gcdSum_thm :
    ∀ C : ℝ, ∃ (f : ℕ → ℝ) (K : ℝ),
      f 0 = 0 ∧ (∀ n, 0 ≤ f n) ∧ (Function.support f).Finite ∧
      4 ≤ Real.log (l1Norm f) ∧ (Real.log (l1Norm f)) ^ 4 ≤ K ∧
      multEnergySum f ≤ K * (l2NormSq f) ^ 2 ∧
      C * ((Real.log (l1Norm f)) ^ betaConst / Real.log (l1Norm f)) *
        Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) *
          Real.sqrt (Real.log (Real.log (l1Norm f)))) * l2NormSq f <
        gcdSumReal f (1 / 2) := by
  intro C
  let B : ℝ := max 0 (C * ((4 : ℝ) ^ betaConst / 4)) + 1
  have hev_m : ∀ᶠ m : ℕ in atTop, 1 ≤ m := eventually_ge_atTop 1
  have hev_rat := unnormCounterexample_ratio_tendsto_atTop.eventually_ge_atTop B
  obtain ⟨m, hm1, hm_rat⟩ := (hev_m.and hev_rat).exists
  let f : ℕ → ℝ := unnormCounterexample m
  let K : ℝ := max 256 (2 * (1 + Real.log (m : ℝ)))
  refine ⟨f, K, unnormCounterexample_zero m, unnormCounterexample_nonneg m,
    finite_support_unnormCounterexample m, ?_, ?_, ?_, ?_⟩
  · rw [l1Norm_unnormCounterexample hm1, Real.log_exp]
  · rw [l1Norm_unnormCounterexample hm1, Real.log_exp]
    calc (4 : ℝ) ^ 4 = 256 := by norm_num
      _ ≤ K := le_max_left _ _
  · refine (multEnergySum_unnormCounterexample_le hm1).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  · have hlog_f : Real.log (l1Norm f) = 4 := by
      rw [show f = unnormCounterexample m from rfl, l1Norm_unnormCounterexample hm1, Real.log_exp]
    rw [hlog_f]
    have hl2_pos : 0 < l2NormSq f := by
      dsimp only [f]
      rw [l2NormSq_unnormCounterexample hm1]
      positivity
    have hden_pos :
        0 < l2NormSq f * Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) *
          Real.sqrt (Real.log 4)) := mul_pos hl2_pos (Real.exp_pos _)
    have hlt : C * ((4 : ℝ) ^ betaConst / 4) <
        gcdSumReal f (1 / 2) /
          (l2NormSq f * Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) *
            Real.sqrt (Real.log 4))) := by
      have hB : C * ((4 : ℝ) ^ betaConst / 4) < B := by
        dsimp only [B]
        linarith [le_max_right 0 (C * ((4 : ℝ) ^ betaConst / 4))]
      exact hB.trans_le hm_rat
    have hmul := (lt_div_iff₀ hden_pos).mp hlt
    linarith [show C * ((4 : ℝ) ^ betaConst / 4) *
        (l2NormSq f * Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log 4))) =
      C * ((4 : ℝ) ^ betaConst / 4) *
        Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log 4)) *
        l2NormSq f by ring]

/-- **Counterexample to the unnormalized `arXiv:2506.15274v2` Theorem 3.1 (ceiling form)**:
without a lower normalization such as `1 ≤ l2NormSq f`, for every `C : ℝ` there exist finitely
supported nonnegative `f : ℕ → ℝ` with `f 0 = 0`, `4 ≤ log ‖f‖₁`, `(log ‖f‖₁)^4 ≤ K`, and
`multEnergySum f ≤ K * (‖f‖₂²)²` that exceed `C` times the printed ceiling-form upper bound. -/
theorem exists_counterexample_unnorm_gcdSum_v2 :
    ∀ C : ℝ, ∃ (f : ℕ → ℝ) (K : ℝ),
      f 0 = 0 ∧ (∀ n, 0 ≤ f n) ∧ (Function.support f).Finite ∧
      4 ≤ Real.log (l1Norm f) ∧ (Real.log (l1Norm f)) ^ 4 ≤ K ∧
      multEnergySum f ≤ K * (l2NormSq f) ^ 2 ∧
      C * ((Real.log (l1Norm f)) ^ betaConst / Real.log (l1Norm f)) *
        Real.exp ((5 / 2 : ℝ) *
          (Nat.ceil (Real.sqrt (Real.log K / Real.log (Real.log (l1Norm f)))) : ℝ) *
          Real.log (Real.log (l1Norm f))) * l2NormSq f <
        gcdSumReal f (1 / 2) := by
  intro C
  let B : ℝ := max 0 (C * ((4 : ℝ) ^ betaConst / 4) * 32) + 1
  have hev_m : ∀ᶠ m : ℕ in atTop, 1 ≤ m := eventually_ge_atTop 1
  have hev_rat := unnormCounterexample_ratio_tendsto_atTop.eventually_ge_atTop B
  obtain ⟨m, hm1, hm_rat⟩ := (hev_m.and hev_rat).exists
  let f : ℕ → ℝ := unnormCounterexample m
  let K : ℝ := max 256 (2 * (1 + Real.log (m : ℝ)))
  refine ⟨f, K, unnormCounterexample_zero m, unnormCounterexample_nonneg m,
    finite_support_unnormCounterexample m, ?_, ?_, ?_, ?_⟩
  · rw [l1Norm_unnormCounterexample hm1, Real.log_exp]
  · rw [l1Norm_unnormCounterexample hm1, Real.log_exp]
    calc (4 : ℝ) ^ 4 = 256 := by norm_num
      _ ≤ K := le_max_left _ _
  · refine (multEnergySum_unnormCounterexample_le hm1).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  · have hlog_f : Real.log (l1Norm f) = 4 := by
      rw [show f = unnormCounterexample m from rfl, l1Norm_unnormCounterexample hm1, Real.log_exp]
    rw [hlog_f]
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg (by
      have : (256 : ℝ) ≤ K := le_max_left _ _
      linarith)
    have hl2_pos : 0 < l2NormSq f := by
      dsimp only [f]
      rw [l2NormSq_unnormCounterexample hm1]
      positivity
    have hceil_lt :
        (Nat.ceil (Real.sqrt (Real.log K / Real.log 4)) : ℝ) <
          Real.sqrt (Real.log K / Real.log 4) + 1 :=
      Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have hexp_ceil :
        Real.exp ((5 / 2 : ℝ) *
            (Nat.ceil (Real.sqrt (Real.log K / Real.log 4)) : ℝ) * Real.log 4) ≤
          Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log 4)) * 32 := by
      have hsqrt_eq :
          Real.sqrt (Real.log K / Real.log 4) * Real.log 4 =
            Real.sqrt (Real.log K) * Real.sqrt (Real.log 4) := by
        calc Real.sqrt (Real.log K / Real.log 4) * Real.log 4
            = (Real.sqrt (Real.log K) / Real.sqrt (Real.log 4)) *
                (Real.sqrt (Real.log 4) * Real.sqrt (Real.log 4)) := by
              rw [Real.sqrt_div hlogK_nn, Real.mul_self_sqrt hlog4_pos.le]
          _ = Real.sqrt (Real.log K) * Real.sqrt (Real.log 4) := by
              field_simp [(Real.sqrt_pos.mpr hlog4_pos).ne']
      have harg_le :
          (5 / 2 : ℝ) * (Nat.ceil (Real.sqrt (Real.log K / Real.log 4)) : ℝ) * Real.log 4 ≤
            (5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log 4) +
              (5 / 2 : ℝ) * Real.log 4 := by
        have h1 :
            (Nat.ceil (Real.sqrt (Real.log K / Real.log 4)) : ℝ) * Real.log 4 ≤
              Real.sqrt (Real.log K) * Real.sqrt (Real.log 4) + Real.log 4 := by
          calc (Nat.ceil (Real.sqrt (Real.log K / Real.log 4)) : ℝ) * Real.log 4
              ≤ (Real.sqrt (Real.log K / Real.log 4) + 1) * Real.log 4 :=
                mul_le_mul_of_nonneg_right hceil_lt.le hlog4_pos.le
            _ = Real.sqrt (Real.log K / Real.log 4) * Real.log 4 + Real.log 4 := by ring
            _ = Real.sqrt (Real.log K) * Real.sqrt (Real.log 4) + Real.log 4 := by rw [hsqrt_eq]
        nlinarith
      have hexp32 : Real.exp ((5 / 2 : ℝ) * Real.log 4) = 32 := by
        have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        rw [h4, show (5 / 2 : ℝ) * (2 * Real.log 2) = ((5 : ℕ) : ℝ) * Real.log 2 by ring,
          ← Real.log_pow, Real.exp_log (by positivity)]
        norm_num
      calc Real.exp ((5 / 2 : ℝ) *
              (Nat.ceil (Real.sqrt (Real.log K / Real.log 4)) : ℝ) * Real.log 4)
          ≤ Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log 4) +
              (5 / 2 : ℝ) * Real.log 4) := Real.exp_le_exp.mpr harg_le
        _ = Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log 4)) *
              Real.exp ((5 / 2 : ℝ) * Real.log 4) := Real.exp_add _ _
        _ = Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log 4)) * 32 := by
            rw [hexp32]
    have hden_pos :
        0 < l2NormSq f * Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) *
          Real.sqrt (Real.log 4)) := mul_pos hl2_pos (Real.exp_pos _)
    have hB : C * ((4 : ℝ) ^ betaConst / 4) * 32 < B := by
      dsimp only [B]
      linarith [le_max_right 0 (C * ((4 : ℝ) ^ betaConst / 4) * 32)]
    have hlt_main :
        C * ((4 : ℝ) ^ betaConst / 4) * 32 *
            Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log 4)) *
            l2NormSq f <
          gcdSumReal f (1 / 2) := by
      have h1 := (lt_div_iff₀ hden_pos).mp (hB.trans_le hm_rat)
      linarith [show C * ((4 : ℝ) ^ betaConst / 4) * 32 *
          (l2NormSq f * Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log 4))) =
        C * ((4 : ℝ) ^ betaConst / 4) * 32 *
          Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log 4)) *
          l2NormSq f by ring]
    rcases le_or_gt C 0 with hC0 | hC0
    · have hle0 :
          C * ((4 : ℝ) ^ betaConst / 4) *
              Real.exp ((5 / 2 : ℝ) *
                (Nat.ceil (Real.sqrt (Real.log K / Real.log 4)) : ℝ) * Real.log 4) *
              l2NormSq f ≤ 0 := by
        have hp : 0 ≤ ((4 : ℝ) ^ betaConst / 4) *
            Real.exp ((5 / 2 : ℝ) *
              (Nat.ceil (Real.sqrt (Real.log K / Real.log 4)) : ℝ) * Real.log 4) *
            l2NormSq f := by positivity
        nlinarith
      have hgcd_pos : 0 < gcdSumReal f (1 / 2) := by
        have h4 : 0 < B * (l2NormSq f * Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) *
            Real.sqrt (Real.log 4))) := by
          have hBpos : 0 < B := by
            dsimp only [B]; linarith [le_max_left 0 (C * ((4 : ℝ) ^ betaConst / 4) * 32)]
          exact mul_pos hBpos hden_pos
        exact h4.trans_le ((le_div_iff₀ hden_pos).mp hm_rat)
      exact hle0.trans_lt hgcd_pos
    · have hle_ceil :
          C * ((4 : ℝ) ^ betaConst / 4) *
              Real.exp ((5 / 2 : ℝ) *
                (Nat.ceil (Real.sqrt (Real.log K / Real.log 4)) : ℝ) * Real.log 4) *
              l2NormSq f ≤
            C * ((4 : ℝ) ^ betaConst / 4) * 32 *
              Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log 4)) *
              l2NormSq f := by
        have hcoeff_nn : 0 ≤ C * ((4 : ℝ) ^ betaConst / 4) := by positivity
        calc C * ((4 : ℝ) ^ betaConst / 4) *
              Real.exp ((5 / 2 : ℝ) *
                (Nat.ceil (Real.sqrt (Real.log K / Real.log 4)) : ℝ) * Real.log 4) *
              l2NormSq f
            ≤ C * ((4 : ℝ) ^ betaConst / 4) *
                (Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log 4)) * 32) *
                l2NormSq f :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_ceil hcoeff_nn) hl2_pos.le
          _ = C * ((4 : ℝ) ^ betaConst / 4) * 32 *
                Real.exp ((5 / 2 : ℝ) * Real.sqrt (Real.log K) * Real.sqrt (Real.log 4)) *
                l2NormSq f := by ring
      exact hle_ceil.trans_lt hlt_main

/-! ### 4. Representation-Function GCD-Sum Bound (Theorem 3.3) -/

/-- Explicit constant form of the Section 3 representation-function GCD-sum bound: for `15 / 2 ≤ C`
and `A : Finset ℕ` with `55 ≤ A.card` and `E[A] ≤ |A|³ / (log |A|)^C`,
`gcdSumReal (posRep A) (1 / 2) ≤ 2050 (1 + e^8) |A|³ (log |A|)^(β - 1 + 2√(2C + 1) - C)`. -/
theorem gcdSumReal_repFun_le_const {C : ℝ} (hC : 15 / 2 ≤ C) {A : Finset ℕ} (hA : 55 ≤ A.card)
    (hE : (E[A] : ℝ) ≤ (A.card : ℝ) ^ 3 / (Real.log (A.card : ℝ)) ^ C) :
    gcdSumReal (fun n : ℕ ↦ if 0 < n then (repFun A (n : ℤ) : ℝ) else 0) (1 / 2) ≤
      2050 * (1 + Real.exp 8) * (A.card : ℝ) ^ 3 *
        (Real.log (A.card : ℝ)) ^ (betaConst - 1 + 2 * Real.sqrt (2 * C + 1) - C) := by
  change gcdSumReal (posRep A) (1 / 2) ≤ _
  have hN_ge55 : (55 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA
  have hN_pos : (0 : ℝ) < (A.card : ℝ) := by linarith
  have hexp4_lt : Real.exp 4 < 55 := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h4 : (Real.exp 1) ^ (4 : ℕ) < (2.7182818286 : ℝ) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h4
    linarith [show (2.7182818286 : ℝ) ^ (4 : ℕ) < 55 by norm_num]
  set L : ℝ := Real.log (A.card : ℝ)
  have hL_gt4 : 4 < L := (Real.lt_log_iff_exp_lt hN_pos).mpr (hexp4_lt.trans_le hN_ge55)
  have hL_pos : 0 < L := by linarith
  set σ : ℝ := 1 / 2 + 1 / L
  have hσ0 : 1 / 2 < σ := by dsimp only [σ]; linarith [one_div_pos.mpr hL_pos]
  have hσ1 : σ < 3 / 4 := by
    dsimp only [σ]
    have hdiv : 1 / L < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) hL_gt4
    linarith
  have hσ_inv : (σ - 1 / 2)⁻¹ = L := by
    dsimp only [σ]
    rw [add_sub_cancel_left, one_div, inv_inv]
  set s : ℝ := Real.sqrt (2 * C + 1)
  have hs_ge4 : 4 ≤ s := by
    have h16 : (4 : ℝ) ^ 2 ≤ 2 * C + 1 := by linarith
    exact Real.le_sqrt_of_sq_le h16
  have hs_sq : s ^ 2 = 2 * C + 1 := Real.sq_sqrt (by linarith)
  set l : ℝ := (s - 2) / 2
  have hl : 1 ≤ l := by dsimp only [l]; linarith
  have hl1 : l + 1 = s / 2 := by dsimp only [l]; ring
  set V : ℝ := Real.exp ((betaConst / 2 + s) * Real.log L)
  have hV : 0 < V := Real.exp_pos _
  have hbound := integral_norm_sq_randomDirichlet_mul_zetaX_bound (finite_support_posRep A)
    hσ0 hσ1 hV hl
  rw [integral_norm_sq_randomDirichlet_mul_zetaX (finite_support_posRep A) hσ0, hσ_inv] at hbound
  have hV2_eq : V ^ 2 = L ^ (betaConst + 2 * s) := by
    dsimp only [V]
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, Real.rpow_def_of_pos hL_pos]
    congr 1; ring
  have hl2_le_E : l2NormSq (posRep A) ≤ (E[A] : ℝ) := by
    rw [l2NormSq_posRep_eq]
    have hnn : 0 ≤ (E[A] : ℝ) := Nat.cast_nonneg _
    have hsq : 0 ≤ (A.card : ℝ) ^ 2 := sq_nonneg _
    linarith
  have hterm1_le :
      l2NormSq (posRep A) * V ^ 2 ≤ (A.card : ℝ) ^ 3 * L ^ (betaConst + 2 * s - C) := by
    calc l2NormSq (posRep A) * V ^ 2
        ≤ ((A.card : ℝ) ^ 3 / L ^ C) * L ^ (betaConst + 2 * s) := by
          rw [hV2_eq]
          exact mul_le_mul_of_nonneg_right (hl2_le_E.trans hE) (Real.rpow_nonneg hL_pos.le _)
      _ = (A.card : ℝ) ^ 3 * (L ^ (betaConst + 2 * s) / L ^ C) := by ring
      _ = (A.card : ℝ) ^ 3 * L ^ (betaConst + 2 * s - C) := by
          rw [← Real.rpow_sub hL_pos]
  have hbw := bloomWalker_multEnergy_repFun_le_const A
  change multEnergySum (posRep A) ≤ (2 ^ 20 : ℝ) * (A.card : ℝ) ^ 6 * L at hbw
  have hsqrt_bw : Real.sqrt (multEnergySum (posRep A)) ≤
      1024 * (A.card : ℝ) ^ 3 * Real.exp ((1 / 2 : ℝ) * Real.log L) := by
    have h1 : Real.sqrt (multEnergySum (posRep A)) ≤
        Real.sqrt (((1024 : ℝ) * (A.card : ℝ) ^ 3) ^ 2 * L) := by
      refine Real.sqrt_le_sqrt (hbw.trans_eq ?_)
      ring
    calc Real.sqrt (multEnergySum (posRep A))
        ≤ Real.sqrt (((1024 : ℝ) * (A.card : ℝ) ^ 3) ^ 2 * L) := h1
      _ = Real.sqrt (((1024 : ℝ) * (A.card : ℝ) ^ 3) ^ 2) * Real.sqrt L :=
          Real.sqrt_mul (sq_nonneg _) L
      _ = 1024 * (A.card : ℝ) ^ 3 * Real.exp ((1 / 2 : ℝ) * Real.log L) := by
          rw [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow, Real.rpow_def_of_pos hL_pos,
            mul_comm (Real.log L)]
  have hexp_comb :
      V ^ (-(2 * l)) * Real.exp ((1 / 2 : ℝ) * Real.log L) *
          Real.exp ((2 * (l + 1) ^ 2 + betaConst * (l + 1)) * Real.log L) =
        L ^ (betaConst + 2 * s - C) := by
    have hVn : V ^ (-(2 * l)) = Real.exp ((-(s - 2) * (betaConst / 2 + s)) * Real.log L) := by
      dsimp only [V]
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      have h2l : 2 * l = s - 2 := by dsimp only [l]; ring
      rw [mul_assoc, mul_comm (Real.log L), ← mul_assoc, h2l]
      ring
    rw [hVn, ← Real.exp_add, ← Real.exp_add, Real.rpow_def_of_pos hL_pos]
    congr 1
    rw [hl1]
    have hexp_eq :
        -(s - 2) * (betaConst / 2 + s) + 1 / 2 + (2 * (s / 2) ^ 2 + betaConst * (s / 2)) =
          betaConst + 2 * s - (s ^ 2 - 1) / 2 := by ring
    have hC_eq : (s ^ 2 - 1) / 2 = C := by rw [hs_sq]; ring
    rw [← add_mul, ← add_mul, hexp_eq, hC_eq, mul_comm (Real.log L)]
  have hterm2_le :
      V ^ (-(2 * l)) * Real.sqrt (multEnergySum (posRep A)) *
          Real.exp ((2 * (l + 1) ^ 2 + betaConst * (l + 1)) * Real.log L) ≤
        1024 * (A.card : ℝ) ^ 3 * L ^ (betaConst + 2 * s - C) := by
    calc V ^ (-(2 * l)) * Real.sqrt (multEnergySum (posRep A)) *
            Real.exp ((2 * (l + 1) ^ 2 + betaConst * (l + 1)) * Real.log L)
        ≤ V ^ (-(2 * l)) * (1024 * (A.card : ℝ) ^ 3 * Real.exp ((1 / 2 : ℝ) * Real.log L)) *
            Real.exp ((2 * (l + 1) ^ 2 + betaConst * (l + 1)) * Real.log L) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsqrt_bw (Real.rpow_nonneg hV.le _)) (Real.exp_pos _).le
      _ = 1024 * (A.card : ℝ) ^ 3 *
            (V ^ (-(2 * l)) * Real.exp ((1 / 2 : ℝ) * Real.log L) *
              Real.exp ((2 * (l + 1) ^ 2 + betaConst * (l + 1)) * Real.log L)) := by ring
      _ = 1024 * (A.card : ℝ) ^ 3 * L ^ (betaConst + 2 * s - C) := by rw [hexp_comb]
  have hmoment_le : (riemannZeta (2 * σ)).re * gcdSumReal (posRep A) σ ≤
      1025 * (A.card : ℝ) ^ 3 * L ^ (betaConst + 2 * s - C) := by
    linarith
  have hzeta_ge : L / 2 ≤ (riemannZeta (2 * σ)).re := by
    have h1 := inv_two_mul_sub_one_le_riemannZeta_re hσ0
    have h2 : 1 / (2 * σ - 1) = L / 2 := by
      dsimp only [σ]
      field_simp [hL_pos.ne']
      ring
    rwa [h2] at h1
  have hgcd_sig_nn : 0 ≤ gcdSumReal (posRep A) σ :=
    gcdSumReal_nonneg (posRep_nonneg A) (finite_support_posRep A) σ
  have hsig_le : (L / 2) * gcdSumReal (posRep A) σ ≤
      1025 * (A.card : ℝ) ^ 3 * L ^ (betaConst + 2 * s - C) :=
    (mul_le_mul_of_nonneg_right hzeta_ge hgcd_sig_nn).trans hmoment_le
  have hgcd_sig_le : gcdSumReal (posRep A) σ ≤
      2050 * (A.card : ℝ) ^ 3 * L ^ (betaConst - 1 + 2 * s - C) := by
    have hmul := mul_le_mul_of_nonneg_left hsig_le (by positivity : 0 ≤ 2 / L)
    have hl : 2 / L * (L / 2 * gcdSumReal (posRep A) σ) = gcdSumReal (posRep A) σ := by
      field_simp [hL_pos.ne']
    have hr : 2 / L * (1025 * (A.card : ℝ) ^ 3 * L ^ (betaConst + 2 * s - C)) =
        2050 * (A.card : ℝ) ^ 3 * L ^ (betaConst - 1 + 2 * s - C) := by
      have hpow : L ^ (betaConst - 1 + 2 * s - C) = L ^ (betaConst + 2 * s - C) / L := by
        rw [show betaConst - 1 + 2 * s - C = (betaConst + 2 * s - C) - 1 by ring,
          Real.rpow_sub hL_pos, Real.rpow_one]
      rw [hpow]
      field_simp [hL_pos.ne']
      ring
    linarith
  have hhalf := gcdSumReal_repFun_half_le hA
  change gcdSumReal (posRep A) (1 / 2) ≤ (1 + Real.exp 8) * gcdSumReal (posRep A) σ at hhalf
  calc gcdSumReal (posRep A) (1 / 2) ≤ (1 + Real.exp 8) * gcdSumReal (posRep A) σ := hhalf
    _ ≤ (1 + Real.exp 8) * (2050 * (A.card : ℝ) ^ 3 * L ^ (betaConst - 1 + 2 * s - C)) :=
        mul_le_mul_of_nonneg_left hgcd_sig_le (by positivity)
    _ = 2050 * (1 + Real.exp 8) * (A.card : ℝ) ^ 3 *
          L ^ (betaConst - 1 + 2 * s - C) := by ring

/-- **Section 3 representation-function GCD-sum bound**: there exists an absolute positive
constant `C₂ > 0` (independent of `C` and `A`) such that for every `C ≥ 15 / 2` and every finite
`A : Finset ℕ` with `55 ≤ A.card` and `E[A] ≤ |A|³ / (log |A|)^C`,
`gcdSumReal (fun n ↦ if 0 < n then (repFun A n : ℝ) else 0) (1 / 2) ≤
  C₂ * |A|³ * (log |A|)^(β - 1 + 2√(2C + 1) - C)`. -/
theorem gcdSumReal_repFun_le :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (C : ℝ), 15 / 2 ≤ C → ∀ (A : Finset ℕ), 55 ≤ A.card →
        (E[A] : ℝ) ≤ (A.card : ℝ) ^ 3 / (Real.log (A.card : ℝ)) ^ C →
        gcdSumReal (fun n : ℕ ↦ if 0 < n then (repFun A (n : ℤ) : ℝ) else 0) (1 / 2) ≤
          C₂ * (A.card : ℝ) ^ 3 *
            (Real.log (A.card : ℝ)) ^ (betaConst - 1 + 2 * Real.sqrt (2 * C + 1) - C) :=
  ⟨2050 * (1 + Real.exp 8), by positivity, fun _ hC _ hA hE ↦
    gcdSumReal_repFun_le_const hC hA hE⟩

/-- Explicit constant form of `arXiv:2506.15274v2` Theorem 3.3 (ceiling exponent): for
`15 / 2 ≤ C`, `55 ≤ A.card`, and `E[A] ≤ |A|³ / (log |A|)^C`,
`S_{r_A 1_{>0}}(1/2) ≤ 2050(1+e^8)|A|³(log |A|)^(β - 1 + 4⌈√(2C + 1 + 10⁻¹⁸)/2⌉ - C)`. -/
theorem gcdSumReal_repFun_le_const_v2 {C : ℝ} (hC : 15 / 2 ≤ C) {A : Finset ℕ}
    (hA : 55 ≤ A.card) (hE : (E[A] : ℝ) ≤ (A.card : ℝ) ^ 3 / (Real.log (A.card : ℝ)) ^ C) :
    gcdSumReal (fun n : ℕ ↦ if 0 < n then (repFun A (n : ℤ) : ℝ) else 0) (1 / 2) ≤
      2050 * (1 + Real.exp 8) * (A.card : ℝ) ^ 3 *
        (Real.log (A.card : ℝ)) ^
          (betaConst - 1 +
            4 * (Nat.ceil (Real.sqrt (2 * C + 1 + 1 / (10 : ℝ) ^ 18) / 2) : ℝ) - C) := by
  have hsqrt_le : 2 * Real.sqrt (2 * C + 1) ≤
      4 * (Nat.ceil (Real.sqrt (2 * C + 1 + 1 / (10 : ℝ) ^ 18) / 2) : ℝ) := by
    have h1 : Real.sqrt (2 * C + 1) ≤ Real.sqrt (2 * C + 1 + 1 / (10 : ℝ) ^ 18) :=
      Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ 1 / (10 : ℝ) ^ 18 by positivity])
    have h2 : Real.sqrt (2 * C + 1 + 1 / (10 : ℝ) ^ 18) / 2 ≤
        (Nat.ceil (Real.sqrt (2 * C + 1 + 1 / (10 : ℝ) ^ 18) / 2) : ℝ) := Nat.le_ceil _
    linarith
  have hlog_ge : 1 ≤ Real.log (A.card : ℝ) := by
    have h55 : (55 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_d9.le.trans (by linarith))
  have hrpow_le : (Real.log (A.card : ℝ)) ^ (betaConst - 1 + 2 * Real.sqrt (2 * C + 1) - C) ≤
      (Real.log (A.card : ℝ)) ^ (betaConst - 1 +
        4 * (Nat.ceil (Real.sqrt (2 * C + 1 + 1 / (10 : ℝ) ^ 18) / 2) : ℝ) - C) :=
    Real.rpow_le_rpow_of_exponent_le hlog_ge (by linarith)
  refine (gcdSumReal_repFun_le_const hC hA hE).trans ?_
  exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)

/-- **`arXiv:2506.15274v2` Theorem 3.3 (ceiling exponent)**: there exists `C₂ > 0` such that for
all `15 / 2 ≤ C`, `55 ≤ A.card`, and `E[A] ≤ |A|³ / (log |A|)^C`,
`S_{r_A 1_{>0}}(1/2) ≤ C₂ |A|³ (log |A|)^(β - 1 + 4⌈√(2C + 1 + 10⁻¹⁸)/2⌉ - C)`. -/
theorem gcdSumReal_repFun_le_v2 :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (C : ℝ), 15 / 2 ≤ C → ∀ (A : Finset ℕ), 55 ≤ A.card →
      (E[A] : ℝ) ≤ (A.card : ℝ) ^ 3 / (Real.log (A.card : ℝ)) ^ C →
      gcdSumReal (fun n : ℕ ↦ if 0 < n then (repFun A (n : ℤ) : ℝ) else 0) (1 / 2) ≤
        C₂ * (A.card : ℝ) ^ 3 * (Real.log (A.card : ℝ)) ^
          (betaConst - 1 +
            4 * (Nat.ceil (Real.sqrt (2 * C + 1 + 1 / (10 : ℝ) ^ 18) / 2) : ℝ) - C) :=
  ⟨2050 * (1 + Real.exp 8), by positivity, fun _ hC _ hA hE ↦
    gcdSumReal_repFun_le_const_v2 hC hA hE⟩

end Papers.arxiv_2506_15274

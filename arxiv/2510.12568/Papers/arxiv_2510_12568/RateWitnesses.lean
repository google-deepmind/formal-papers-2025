module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilek Söylemez, Mehmet Ünver, "On
   Korovkin-type theorems including exponential test functions on infinite intervals through
   power series convergence", arXiv:2510.12568, https://arxiv.org/abs/2510.12568. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12568.RatesOfConvergence
public import Papers.arxiv_2510_12568.SummabilityExamples

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Sqrt

/-!
# Quantitative Rate-of-Convergence Witnesses for Examples 1 and 3

This module establishes explicit quantitative Szász–Mirakjan error estimates of order
`O(1 / (m + 1))` and constructs concrete non-vacuity rate witnesses for the repaired Section 5 rate
Theorems 5 and 6 (`main.tex:1124-1211`) of Dilek Söylemez and Mehmet Ünver, *"On Korovkin-type
theorems including exponential test functions on infinite intervals through power series
convergence"* (`arXiv:2510.12568`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_12568.norm_szaszOp_expTestFun_one_sub_le_inv` and
  `Papers.arxiv_2510_12568.norm_szaszOp_expTestFun_two_sub_le_two_div`: quantitative uniform
  error bounds `O(1 / (m + 1))` for Szász–Mirakjan operators on `φ_1` and `φ_2`.
* `Papers.arxiv_2510_12568.example1Op_rate_witness`: concrete positive decreasing rate witness
  `ς(y) = (y + 1)⁻¹`, `lam(y) = (y + 1)^(-1/4)` satisfying all hypotheses of Theorem 5 on
  `example1Op`, `borelMethod`, and `φ = expTestFun 1`.
* `Papers.arxiv_2510_12568.example3Op_rate_witness`: concrete positive decreasing rate witness
  `π₁(s) = (s + 1)^(-1/4)`, `π₂(s) = (s + 1)^(-1/8)` satisfying all hypotheses of Theorem 6 on
  `example3Op`, `abelIntegralMethod`, `borelMethod`, and `φ = expTestFun 1`.

## Source correspondence

* Section 5, Theorem 5 (`main.tex:1124-1148`) and Theorem 6 (`main.tex:1188-1211`), combined with
  Section 3 Example 1 (`main.tex:398-478`) and Section 4 Example 3 (`main.tex:919-1081`).

## Formalization Notes

None (uses the repaired `RatesOfConvergence.lean` statements).
-/

public section

noncomputable section

open Asymptotics Filter Finset Metric Set Topology

open scoped ENNReal

namespace Papers.arxiv_2510_12568

/-! ### 1. Quantitative `O(1 / (m + 1))` Szász–Mirakjan Bounds -/

private lemma exp_neg_le_one_sub_add_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hd : ∀ t : ℝ, HasDerivAt f (-1 + t + Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      exact h0.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) ((2 : ℕ) * t ^ (2 - 1) * 1) t :=
        (hasDerivAt_id t).pow 2
      exact (hp.div_const 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_neg t).exp
    exact ((h1.add h2).sub h3).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hd t).deriv]
    linarith [Real.add_one_le_exp (-t)]
  have h0 := hmono le_rfl hu hu
  have hf0 : f 0 = 0 := by
    dsimp [f]
    norm_num
  rw [hf0] at h0
  dsimp [f] at h0
  linarith

private lemma one_sub_holhos_ratio_le {u : ℝ} (hu0 : 0 < u) :
    1 - (1 - Real.exp (-u)) / u ≤ u / 2 := by
  have hexp := exp_neg_le_one_sub_add_sq_div_two hu0.le
  rw [sub_le_iff_le_add]
  have hle : 1 - u / 2 ≤ (1 - Real.exp (-u)) / u := by
    rw [le_div_iff₀ hu0]
    nlinarith
  linarith

/-- Quantitative uniform Szász–Mirakjan error bound `‖S_{m+1} φ_1 - φ_1‖ ≤ 1 / (m + 1)`. -/
theorem norm_szaszOp_expTestFun_one_sub_le_inv (m : ℕ) :
    ‖szaszOp m.succPNat (expTestFun 1) - expTestFun 1‖ ≤ 1 / ((m : ℝ) + 1) := by
  have hm1 : 1 ≤ m.succPNat.1 := Nat.succ_le_of_lt m.succPNat.pos
  have hu0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm1_ge : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hβ_def : holhosBeta m.succPNat =
      (1 - Real.exp (-(1 / ((m : ℝ) + 1)))) / (1 / ((m : ℝ) + 1)) := by
    rw [holhosBeta_def]
    have hcast : (m.succPNat : ℝ) = (m : ℝ) + 1 := by simp [Nat.succPNat_coe]
    rw [hcast]
    field_simp
  have h1_sub : 1 - holhosBeta m.succPNat ≤ 1 / (2 * ((m : ℝ) + 1)) := by
    rw [hβ_def]
    have h := one_sub_holhos_ratio_le hu0
    have hdiv : (1 / ((m : ℝ) + 1)) / 2 = 1 / (2 * ((m : ℝ) + 1)) := by
      rw [div_div, mul_comm]
    exact h.trans_eq hdiv
  have h12 : 1 / (2 * ((m : ℝ) + 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    linarith
  have hβ_ge : 1 / 2 ≤ holhosBeta m.succPNat := by linarith
  have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hβ_le1 : holhosBeta m.succPNat ≤ 1 := holhosBeta_le_one hm1
  have hnum : 1 - holhosBeta m.succPNat ^ 2 ≤ 1 / ((m : ℝ) + 1) := by
    have hfac : 1 - holhosBeta m.succPNat ^ 2 =
        (1 - holhosBeta m.succPNat) * (1 + holhosBeta m.succPNat) := by ring
    rw [hfac]
    calc (1 - holhosBeta m.succPNat) * (1 + holhosBeta m.succPNat)
        ≤ (1 / (2 * ((m : ℝ) + 1))) * (1 + 1) := by gcongr
      _ = 1 / ((m : ℝ) + 1) := by
          have h2 : (1 : ℝ) + 1 = 2 := by norm_num
          rw [h2]
          field_simp [(by linarith : (m : ℝ) + 1 ≠ 0)]
  have hden : (2 : ℝ) ≤ 2 * Real.exp 1 * holhosBeta m.succPNat := by nlinarith
  have hdiv : (1 - holhosBeta m.succPNat ^ 2) / (2 * Real.exp 1 * holhosBeta m.succPNat) ≤
      1 / ((m : ℝ) + 1) := by
    calc (1 - holhosBeta m.succPNat ^ 2) / (2 * Real.exp 1 * holhosBeta m.succPNat)
        ≤ (1 - holhosBeta m.succPNat ^ 2) / 2 :=
          div_le_div_of_nonneg_left (by nlinarith [hβ_ge, hβ_le1]) zero_lt_two hden
      _ ≤ (1 / ((m : ℝ) + 1)) / 2 := div_le_div_of_nonneg_right hnum zero_le_two
      _ ≤ 1 / ((m : ℝ) + 1) := half_le_self (by positivity)
  exact (norm_szaszOp_expTestFun_one_sub_le m.succPNat).trans hdiv

/-- Quantitative uniform Szász–Mirakjan error bound `‖S_{m+1} φ_2 - φ_2‖ ≤ 2 / (m + 1)`. -/
theorem norm_szaszOp_expTestFun_two_sub_le_two_div (m : ℕ) :
    ‖szaszOp m.succPNat (expTestFun 2) - expTestFun 2‖ ≤ 2 / ((m : ℝ) + 1) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hnorm : ‖szaszOp (0 : ℕ).succPNat (expTestFun 2) - expTestFun 2‖ ≤ 2 := by
      have hplm := szaszOp_norm_apply_le (0 : ℕ).succPNat (expTestFun 2)
      rw [norm_expTestFun] at hplm
      calc ‖szaszOp (0 : ℕ).succPNat (expTestFun 2) - expTestFun 2‖
          ≤ ‖szaszOp (0 : ℕ).succPNat (expTestFun 2)‖ + ‖expTestFun 2‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by rw [norm_expTestFun]; exact add_le_add hplm le_rfl
        _ = 2 := by norm_num
    simpa only [Nat.cast_zero, zero_add, div_one] using hnorm
  · have hm_ge : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hm1 : 1 ≤ m.succPNat.1 := Nat.succ_le_of_lt m.succPNat.pos
    have hu0 : (0 : ℝ) < 2 / ((m : ℝ) + 1) := by positivity
    have hθ_def : holhosEta m.succPNat =
        (1 - Real.exp (-(2 / ((m : ℝ) + 1)))) / (2 / ((m : ℝ) + 1)) := by
      rw [holhosEta_def]
      have hcast : (m.succPNat : ℝ) = (m : ℝ) + 1 := by simp [Nat.succPNat_coe]
      rw [hcast]
      field_simp
    have h1_sub : 1 - holhosEta m.succPNat ≤ 1 / ((m : ℝ) + 1) := by
      rw [hθ_def]
      have h := one_sub_holhos_ratio_le hu0
      have hdiv : (2 / ((m : ℝ) + 1)) / 2 = 1 / ((m : ℝ) + 1) := by ring
      exact h.trans_eq hdiv
    have h12 : 1 / ((m : ℝ) + 1) ≤ 1 / 2 := by
      have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    have hθ_ge : 1 / 2 ≤ holhosEta m.succPNat := by linarith
    have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hθ_le1 : holhosEta m.succPNat ≤ 1 := holhosEta_le_one hm1
    have hnum : 1 - holhosEta m.succPNat ^ 2 ≤ 2 / ((m : ℝ) + 1) := by
      have hfac : 1 - holhosEta m.succPNat ^ 2 =
          (1 - holhosEta m.succPNat) * (1 + holhosEta m.succPNat) := by ring
      rw [hfac]
      calc (1 - holhosEta m.succPNat) * (1 + holhosEta m.succPNat)
          ≤ (1 / ((m : ℝ) + 1)) * (1 + 1) := by gcongr
        _ = 2 / ((m : ℝ) + 1) := by ring
    have hden : (2 : ℝ) ≤ 2 * Real.exp 1 * holhosEta m.succPNat := by nlinarith
    have hdiv : (1 - holhosEta m.succPNat ^ 2) / (2 * Real.exp 1 * holhosEta m.succPNat) ≤
        2 / ((m : ℝ) + 1) := by
      calc (1 - holhosEta m.succPNat ^ 2) / (2 * Real.exp 1 * holhosEta m.succPNat)
          ≤ (1 - holhosEta m.succPNat ^ 2) / 2 :=
            div_le_div_of_nonneg_left (by nlinarith [hθ_ge, hθ_le1]) zero_lt_two hden
        _ ≤ (2 / ((m : ℝ) + 1)) / 2 := div_le_div_of_nonneg_right hnum zero_le_two
        _ ≤ 2 / ((m : ℝ) + 1) := half_le_self (by positivity)
    exact (norm_szaszOp_expTestFun_two_sub_le m.succPNat).trans hdiv

/-! ### 2. Non-Vacuity Witness for Theorem 5 (`main.tex:1124`, `example1Op`) -/

private lemma borel_inv_succ_bound {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) * ∑' m : ℕ, (1 / ((m : ℝ) + 1)) * (y ^ m / (m.factorial : ℝ)) ≤ 1 / y := by
  have hterm : ∀ m : ℕ, (1 / ((m : ℝ) + 1)) * (y ^ m / (m.factorial : ℝ)) =
      (1 / y) * (y ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
    intro m
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ]
    field_simp [hy.ne', (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m))]
  have htsum_le : (∑' m : ℕ, y ^ (m + 1) / ((m + 1).factorial : ℝ)) ≤ Real.exp y := by
    have hadd := ((Real.summable_pow_div_factorial y).sum_add_tsum_nat_add 1)
    rw [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hadd
    have hexp_tsum : (∑' m : ℕ, y ^ m / (m.factorial : ℝ)) = Real.exp y := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [hexp_tsum] at hadd
    linarith [show 0 ≤ ∑' m : ℕ, y ^ (m + 1) / ((m + 1).factorial : ℝ) from
      tsum_nonneg fun m ↦ by positivity]
  simp_rw [hterm, tsum_mul_left]
  calc Real.exp (-y) * ((1 / y) * ∑' m : ℕ, y ^ (m + 1) / ((m + 1).factorial : ℝ))
      ≤ Real.exp (-y) * ((1 / y) * Real.exp y) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htsum_le (by positivity))
          (Real.exp_pos _).le
    _ = 1 / y := by
        rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma example1Op_borel_test_bound {y : ℝ} (hy : 1 ≤ y) (ν : ℕ) (hν : ν ≤ 2) :
    Real.exp (-y) * ‖∑' m : ℕ, (y ^ m / (m.factorial : ℝ)) •
        (example1Op m (expTestFun ν) - expTestFunB ν)‖ ≤ 5 / y := by
  have hy0 : 0 < y := by linarith
  have hnorm_le : ∀ m : ℕ, ‖szaszOp m.succPNat (expTestFun ν) - expTestFun ν‖ ≤
      2 / ((m : ℝ) + 1) := by
    intro m
    interval_cases ν
    · rw [norm_szaszOp_expTestFun_zero_sub]; positivity
    · exact (norm_szaszOp_expTestFun_one_sub_le_inv m).trans
        (div_le_div_of_nonneg_right one_le_two (by positivity))
    · exact norm_szaszOp_expTestFun_two_sub_le_two_div m
  let f₁ : ℕ → BConv := fun m ↦
    (1 + altSign m) • (cConvToBConv (szaszOp m.succPNat (expTestFun ν)) - expTestFunB ν)
  let f₂ : ℕ → BConv := fun m ↦ altSign m • expTestFunB ν
  have hdecomp : ∀ m : ℕ, example1Op m (expTestFun ν) - expTestFunB ν = f₁ m + f₂ m := by
    intro m
    ext ξ
    simp only [f₁, f₂, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, lp.coeFn_add,
      lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      example1Op_eq_smul]
    ring
  have hyR : ENNReal.ofReal y < borelMethod.radius := borelMethod_radius ▸ ENNReal.ofReal_lt_top
  have hexp_eq : expTestFunB ν = cConvToBConv (expTestFun ν) := by
    ext ξ; rw [expTestFunB_apply, cConvToBConv_apply, expTestFun_apply]
  have hf₁_sum : Summable (fun m : ℕ ↦ (y ^ m / (m.factorial : ℝ)) • f₁ m) := by
    refine (borelMethod.summable_smul_of_norm_le hy0.le hyR (f := f₁) (C := 4) fun m ↦ ?_).congr
      fun m ↦ by rw [borelMethod_coeff, inv_mul_eq_div]
    dsimp only [f₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (one_add_altSign_nonneg m),
      hexp_eq, ← map_sub, norm_cConvToBConv]
    have hdiff : ‖szaszOp m.succPNat (expTestFun ν) - expTestFun ν‖ ≤ 2 := by
      have := (norm_sub_le (szaszOp m.succPNat (expTestFun ν)) (expTestFun ν)).trans
        (add_le_add (szaszOp_norm_apply_le _ _) le_rfl)
      rw [norm_expTestFun] at this
      linarith
    calc (1 + altSign m) * ‖szaszOp m.succPNat (expTestFun ν) - expTestFun ν‖
        ≤ 2 * 2 := mul_le_mul (one_add_altSign_le_two m) hdiff (norm_nonneg _) zero_le_two
      _ = 4 := by norm_num
  have hf₂_sum : Summable (fun m : ℕ ↦ (y ^ m / (m.factorial : ℝ)) • f₂ m) := by
    refine (borelMethod.summable_smul_of_norm_le hy0.le hyR (f := f₂) (C := 1) fun m ↦ ?_).congr
      fun m ↦ by rw [borelMethod_coeff, inv_mul_eq_div]
    dsimp only [f₂]
    rw [norm_smul, Real.norm_eq_abs, abs_altSign, one_mul, norm_expTestFunB]
  have htsum_eq : (∑' m : ℕ, (y ^ m / (m.factorial : ℝ)) •
        (example1Op m (expTestFun ν) - expTestFunB ν)) =
      (∑' m : ℕ, (y ^ m / (m.factorial : ℝ)) • f₁ m) +
        (∑' m : ℕ, (y ^ m / (m.factorial : ℝ)) • f₂ m) := by
    rw [← hf₁_sum.tsum_add hf₂_sum]
    exact tsum_congr fun m ↦ by rw [hdecomp m, smul_add]
  have hnorm₁ : Real.exp (-y) * ‖∑' m : ℕ, (y ^ m / (m.factorial : ℝ)) • f₁ m‖ ≤ 4 / y := by
    have hdom : Summable (fun m : ℕ ↦ 4 * ((1 / ((m : ℝ) + 1)) * (y ^ m / (m.factorial : ℝ)))) :=
      ((Real.summable_pow_div_factorial y).of_nonneg_of_le (fun _ ↦ by positivity)
        fun m ↦ mul_le_of_le_one_left (by positivity)
          (div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
            (by positivity))).mul_left 4
    have hle : ∀ m : ℕ, ‖(y ^ m / (m.factorial : ℝ)) • f₁ m‖ ≤
        4 * ((1 / ((m : ℝ) + 1)) * (y ^ m / (m.factorial : ℝ))) := by
      intro m
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      dsimp only [f₁]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (one_add_altSign_nonneg m),
        hexp_eq, ← map_sub, norm_cConvToBConv]
      calc (y ^ m / (m.factorial : ℝ)) *
            ((1 + altSign m) * ‖szaszOp m.succPNat (expTestFun ν) - expTestFun ν‖)
          ≤ (y ^ m / (m.factorial : ℝ)) * (2 * (2 / ((m : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (one_add_altSign_le_two m) (hnorm_le m) (norm_nonneg _) zero_le_two)
              (by positivity)
        _ = 4 * ((1 / ((m : ℝ) + 1)) * (y ^ m / (m.factorial : ℝ))) := by ring
    have hnorm_sum : Summable (fun m : ℕ ↦ ‖(y ^ m / (m.factorial : ℝ)) • f₁ m‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hdom
    have htsum : ‖∑' m : ℕ, (y ^ m / (m.factorial : ℝ)) • f₁ m‖ ≤
        4 * ∑' m : ℕ, (1 / ((m : ℝ) + 1)) * (y ^ m / (m.factorial : ℝ)) :=
      (norm_tsum_le_tsum_norm hnorm_sum).trans
        ((hnorm_sum.tsum_le_tsum hle hdom).trans_eq tsum_mul_left)
    calc Real.exp (-y) * ‖∑' m : ℕ, (y ^ m / (m.factorial : ℝ)) • f₁ m‖
        ≤ Real.exp (-y) * (4 * ∑' m : ℕ, (1 / ((m : ℝ) + 1)) * (y ^ m / (m.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left htsum (Real.exp_pos _).le
      _ = 4 * (Real.exp (-y) * ∑' m : ℕ, (1 / ((m : ℝ) + 1)) * (y ^ m / (m.factorial : ℝ))) := by
          ring
      _ ≤ 4 * (1 / y) := mul_le_mul_of_nonneg_left (borel_inv_succ_bound hy0) (by norm_num)
      _ = 4 / y := by ring
  have hnorm₂ : Real.exp (-y) * ‖∑' m : ℕ, (y ^ m / (m.factorial : ℝ)) • f₂ m‖ ≤ 1 / y := by
    have hscalar_sum : Summable (fun m : ℕ ↦ altSign m * (y ^ m / (m.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial (-y)).congr fun m ↦ by
        rw [altSign_def, neg_eq_neg_one_mul y, mul_pow]; ring
    have hfun : (fun m : ℕ ↦ (y ^ m / (m.factorial : ℝ)) • f₂ m) =
        fun m : ℕ ↦ (altSign m * (y ^ m / (m.factorial : ℝ))) • expTestFunB ν := by
      ext m; dsimp only [f₂]; rw [smul_smul, mul_comm]
    have hscalar_eval : (∑' m : ℕ, altSign m * (y ^ m / (m.factorial : ℝ))) = Real.exp (-y) := by
      have hfun' : (fun m : ℕ ↦ altSign m * (y ^ m / (m.factorial : ℝ))) =
          fun m : ℕ ↦ (-y) ^ m / (m.factorial : ℝ) := by
        ext m; rw [altSign_def, neg_eq_neg_one_mul y, mul_pow]; ring
      rw [hfun', Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [hfun, hscalar_sum.tsum_smul_const (expTestFunB ν), hscalar_eval, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_expTestFunB, mul_one]
    have hexp_le : Real.exp (-(2 * y)) ≤ 1 / y := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ hy0 ?_
      linarith [Real.add_one_le_exp (2 * y)]
    calc Real.exp (-y) * Real.exp (-y) = Real.exp (-(2 * y)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ 1 / y := hexp_le
  calc Real.exp (-y) * ‖∑' m : ℕ, (y ^ m / (m.factorial : ℝ)) •
        (example1Op m (expTestFun ν) - expTestFunB ν)‖
      ≤ Real.exp (-y) * (‖∑' m : ℕ, (y ^ m / (m.factorial : ℝ)) • f₁ m‖ +
          ‖∑' m : ℕ, (y ^ m / (m.factorial : ℝ)) • f₂ m‖) :=
        mul_le_mul_of_nonneg_left (htsum_eq ▸ norm_add_le _ _) (Real.exp_pos _).le
    _ = Real.exp (-y) * ‖∑' m : ℕ, (y ^ m / (m.factorial : ℝ)) • f₁ m‖ +
          Real.exp (-y) * ‖∑' m : ℕ, (y ^ m / (m.factorial : ℝ)) • f₂ m‖ := by ring
    _ ≤ 4 / y + 1 / y := add_le_add hnorm₁ hnorm₂
    _ = 5 / y := by ring

private lemma tendsto_inv_div_rpow_neg_quarter :
    Tendsto (fun y : ℝ ↦ Real.sqrt (20 / y) / (y + 1) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ (y + 1) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hbound : ∀ᶠ y : ℝ in atTop,
      0 ≤ Real.sqrt (20 / y) / (y + 1) ^ (-(1 / 4 : ℝ)) ∧
        Real.sqrt (20 / y) / (y + 1) ^ (-(1 / 4 : ℝ)) ≤
          Real.sqrt 40 * (y + 1) ^ (-(1 / 4 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hy1 : 0 < y + 1 := by linarith
    have hdiv : 20 / y ≤ 40 / (y + 1) := by
      rw [div_le_div_iff₀ (by linarith) hy1]; linarith
    have hsqrt : Real.sqrt (20 / y) ≤ Real.sqrt 40 * (y + 1) ^ (-(1 / 2 : ℝ)) := by
      calc Real.sqrt (20 / y) ≤ Real.sqrt (40 / (y + 1)) := Real.sqrt_le_sqrt hdiv
        _ = Real.sqrt 40 / Real.sqrt (y + 1) := Real.sqrt_div (by norm_num) (y + 1)
        _ = Real.sqrt 40 * (y + 1) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow (y + 1), Real.rpow_neg hy1.le, div_eq_mul_inv]
    have hpow : (y + 1) ^ (-(1 / 2 : ℝ)) / (y + 1) ^ (-(1 / 4 : ℝ)) =
        (y + 1) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_sub hy1]; norm_num
    refine ⟨div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hy1.le _), ?_⟩
    calc Real.sqrt (20 / y) / (y + 1) ^ (-(1 / 4 : ℝ))
        ≤ (Real.sqrt 40 * (y + 1) ^ (-(1 / 2 : ℝ))) / (y + 1) ^ (-(1 / 4 : ℝ)) :=
          div_le_div_of_nonneg_right hsqrt (Real.rpow_nonneg hy1.le _)
      _ = Real.sqrt 40 * ((y + 1) ^ (-(1 / 2 : ℝ)) / (y + 1) ^ (-(1 / 4 : ℝ))) := by ring
      _ = Real.sqrt 40 * (y + 1) ^ (-(1 / 4 : ℝ)) := by rw [hpow]
  refine squeeze_zero' (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2) ?_
  simpa only [mul_zero] using h1.const_mul (Real.sqrt 40)

/-- Non-vacuity witness for **Theorem 5** (`main.tex:1124`): `example1Op` under `borelMethod` on
`φ = expTestFun 1` satisfies all hypotheses with positive decreasing functions
`ς(y) = (y + 1)⁻¹` and `lam(y) = (y + 1)^(-1/4)`. -/
theorem example1Op_rate_witness :
    let hsum : ∀ {y : ℝ}, 0 < y → ENNReal.ofReal y < borelMethod.radius →
        Summable (fun m : ℕ ↦ ‖example1Op m (expTestFun 0)‖ * borelMethod.coeff m * y ^ m) :=
      fun hy _ ↦ by
        simpa only [mul_assoc] using summable_norm_example1Op_expTestFun_zero_borel hy.le
    let ς : ℝ → ℝ := fun y ↦ (y + 1)⁻¹
    let lam : ℝ → ℝ := fun y ↦ (y + 1) ^ (-(1 / 4 : ℝ))
    (∀ y : ℝ, 0 ≤ y → 0 < ς y) ∧ AntitoneOn ς (Set.Ici 0) ∧
    (∀ y : ℝ, 0 ≤ y → 0 < lam y) ∧ AntitoneOn lam (Set.Ici 0) ∧
    ((fun y : ℝ ↦ (borelMethod.eval y)⁻¹ * ‖∑' m : ℕ, (borelMethod.coeff m * y ^ m) •
        (example1Op m (expTestFun 0) - expTestFunB 0)‖) =o[borelMethod.leftFilter] ς) ∧
    ((fun y : ℝ ↦ if hy : 0 < y ∧ ENNReal.ofReal y < borelMethod.radius then
        expModulus (expTestFun 1) (expKorovkinScale
          (powerSeriesOpAvg borelMethod example1Op y hy.1.le hy.2 (hsum hy.1 hy.2)))
      else 0) =o[borelMethod.leftFilter] lam) ∧
    ((fun y : ℝ ↦ (borelMethod.eval y)⁻¹ * ‖∑' m : ℕ, (borelMethod.coeff m * y ^ m) •
        (example1Op m (expTestFun 1) - cConvToBConv (expTestFun 1))‖)
      =o[borelMethod.leftFilter] (fun y : ℝ ↦ max (ς y) (lam y))) := by
  intro hsum ς lam
  have hς_pos : ∀ y : ℝ, 0 ≤ y → 0 < ς y := fun y hy ↦ inv_pos.mpr (by linarith)
  have hlam_pos : ∀ y : ℝ, 0 ≤ y → 0 < lam y := fun y hy ↦ Real.rpow_pos_of_pos (by linarith) _
  have hς_anti : AntitoneOn ς (Set.Ici 0) := fun y₁ hy₁ y₂ hy₂ hle ↦
    inv_anti₀ (by linarith [show (0 : ℝ) ≤ y₁ from hy₁]) (by linarith)
  have hlam_anti : AntitoneOn lam (Set.Ici 0) := fun y₁ hy₁ y₂ hy₂ hle ↦
    Real.rpow_le_rpow_of_nonpos (by linarith [show (0 : ℝ) ≤ y₁ from hy₁]) (by linarith)
      (by norm_num)
  have h0 : (fun y : ℝ ↦ (borelMethod.eval y)⁻¹ * ‖∑' m : ℕ, (borelMethod.coeff m * y ^ m) •
        (example1Op m (expTestFun 0) - expTestFunB 0)‖) =o[borelMethod.leftFilter] ς := by
    rw [borelMethod_leftFilter, Asymptotics.isLittleO_iff_tendsto']
    · have hexp_eq :
          (fun y : ℝ ↦ ((borelMethod.eval y)⁻¹ * ‖∑' m : ℕ, (borelMethod.coeff m * y ^ m) •
            (example1Op m (expTestFun 0) - expTestFunB 0)‖) / ς y) =ᶠ[atTop]
          fun y : ℝ ↦ Real.exp (-2 * y) * (y + 1) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _
        have hsum_0 : (∑' m : ℕ, (borelMethod.coeff m * y ^ m) •
            (example1Op m (expTestFun 0) - expTestFunB 0)) = Real.exp (-y) • (1 : BConv) := by
          have hpt : ∀ m : ℕ, (borelMethod.coeff m * y ^ m) •
              (example1Op m (expTestFun 0) - expTestFunB 0) =
              ((-y) ^ m / (m.factorial : ℝ)) • (1 : BConv) := by
            intro m
            rw [example1Op_expTestFun_zero, expTestFunB_zero, add_smul, one_smul,
              add_sub_cancel_left, smul_smul, borelMethod_coeff, altSign_def,
              neg_eq_neg_one_mul y, mul_pow, div_eq_inv_mul]
            congr 1; ring
          simp_rw [hpt]
          rw [((Real.summable_pow_div_factorial (-y)).hasSum.smul_const (1 : BConv)).tsum_eq]
          congr 1
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        rw [hsum_0, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_one, mul_one,
          borelMethod_eval, ← Real.exp_neg]
        dsimp [ς]
        rw [div_inv_eq_mul, ← Real.exp_add]
        congr 1; ring_nf
      refine Tendsto.congr' hexp_eq.symm ?_
      have hlim := ((isLittleO_exp_mul_rpow_of_lt (1 : ℝ) (a := (0 : ℝ)) (b := 2)
        (by norm_num)).tendsto_div_nhds_zero).comp
          (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have heq_f : (fun y : ℝ ↦ (Real.exp (0 * (y + 1)) * (y + 1) ^ (1 : ℝ)) /
          Real.exp (2 * (y + 1))) =ᶠ[atTop]
          fun y : ℝ ↦ Real.exp (-2 * y - 2) * (y + 1) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _
        rw [zero_mul, Real.exp_zero, one_mul, Real.rpow_one, div_eq_mul_inv, ← Real.exp_neg,
          mul_comm]
        congr 2; ring
      have hmul := (Tendsto.congr' heq_f hlim).const_mul (Real.exp 2)
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy hς0
      exact absurd hς0 (inv_ne_zero (by linarith))
  have hω : (fun y : ℝ ↦ if hy : 0 < y ∧ ENNReal.ofReal y < borelMethod.radius then
        expModulus (expTestFun 1) (expKorovkinScale
          (powerSeriesOpAvg borelMethod example1Op y hy.1.le hy.2 (hsum hy.1 hy.2)))
      else 0) =o[borelMethod.leftFilter] lam := by
    rw [borelMethod_leftFilter, Asymptotics.isLittleO_iff_tendsto']
    · refine squeeze_zero_norm' ?_ tendsto_inv_div_rpow_neg_quarter
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy1
      have hy0 : 0 < y := by linarith
      have hyR : ENNReal.ofReal y < borelMethod.radius := borelMethod_radius ▸ ENNReal.ofReal_lt_top
      have hcond : 0 < y ∧ ENNReal.ofReal y < borelMethod.radius := ⟨hy0, hyR⟩
      simp only [hcond, and_self, ↓reduceDIte]
      have hsc_nn : 0 ≤ expKorovkinScale (powerSeriesOpAvg borelMethod example1Op y hy0.le hyR
          (hsum hy0 hyR)) := expKorovkinScale_nonneg _
      have hmod_le : expModulus (expTestFun 1) (expKorovkinScale
          (powerSeriesOpAvg borelMethod example1Op y hy0.le hyR (hsum hy0 hyR))) ≤
          expKorovkinScale
            (powerSeriesOpAvg borelMethod example1Op y hy0.le hyR (hsum hy0 hyR)) := by
        have h := expModulus_expTestFun_one_le (expKorovkinScale
          (powerSeriesOpAvg borelMethod example1Op y hy0.le hyR (hsum hy0 hyR)))
        rwa [max_eq_right hsc_nn] at h
      have hsec_le : expSecondMoment
          (powerSeriesOpAvg borelMethod example1Op y hy0.le hyR (hsum hy0 hyR)) ≤ 20 / y := by
        have hle := expSecondMoment_le_testFuns
          (powerSeriesOpAvg borelMethod example1Op y hy0.le hyR (hsum hy0 hyR))
        have htest_le : ∀ ν : ℕ, ν ≤ 2 →
            ‖powerSeriesOpAvg borelMethod example1Op y hy0.le hyR (hsum hy0 hyR) (expTestFun ν) -
              expTestFunB ν‖ ≤ 5 / y := by
          intro ν hν
          have heq_b : expTestFunB ν = cConvToBConv (expTestFun ν) := by
            ext ξ; rw [expTestFunB_apply, cConvToBConv_apply, expTestFun_apply]
          rw [heq_b, norm_powerSeriesOpAvg_sub borelMethod example1Op y hy0.le hyR (hsum hy0 hyR)
            (expTestFun ν), borelMethod_eval, ← Real.exp_neg]
          have hcongr : (∑' m : ℕ, (borelMethod.coeff m * y ^ m) •
              (example1Op m (expTestFun ν) - cConvToBConv (expTestFun ν))) =
              ∑' m : ℕ, (y ^ m / (m.factorial : ℝ)) •
                (example1Op m (expTestFun ν) - expTestFunB ν) := by
            refine tsum_congr fun m ↦ ?_
            rw [borelMethod_coeff, inv_mul_eq_div, heq_b]
          rw [hcongr]
          exact example1Op_borel_test_bound hy1 ν hν
        have h0' := htest_le 0 (by omega)
        have h1' := htest_le 1 (by omega)
        have h2' := htest_le 2 (by omega)
        linarith [show (5 : ℝ) / y + 2 * (5 / y) + 5 / y = 20 / y by ring]
      have hsc_le : expKorovkinScale
          (powerSeriesOpAvg borelMethod example1Op y hy0.le hyR (hsum hy0 hyR)) ≤
          Real.sqrt (20 / y) := Real.sqrt_le_sqrt hsec_le
      have hdiv_nn : 0 ≤ expModulus (expTestFun 1) (expKorovkinScale
          (powerSeriesOpAvg borelMethod example1Op y hy0.le hyR (hsum hy0 hyR))) / lam y :=
        div_nonneg (expModulus_nonneg _ _) (hlam_pos y (by linarith)).le
      rw [Real.norm_eq_abs, abs_of_nonneg hdiv_nn]
      exact div_le_div_of_nonneg_right (hmod_le.trans hsc_le) (hlam_pos y (by linarith)).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy hlam0
      exact absurd hlam0 (hlam_pos y (by linarith)).ne'
  exact ⟨hς_pos, hς_anti, hlam_pos, hlam_anti, h0, hω,
    isLittleO_powerSeries_korovkin_rate borelMethod example1Op hsum hς_pos hlam_pos h0
      (expTestFun 1) hω⟩

/-! ### 3. Non-Vacuity Witness for Theorem 6 (`main.tex:1188`, `example3Op`) -/

private lemma geom_sq_tail_bound {N : ℕ} (hN : 0 < N) {y : ℝ} (hy_pos : 0 < y) (hy1 : y < 1)
    (hsum_sq : Summable (fun k : ℕ ↦ y ^ (k ^ 2))) :
    (1 - y) * ∑' j : ℕ, y ^ ((j + N) ^ 2) ≤ 1 / (N : ℝ) := by
  have hy0 : 0 ≤ y := hy_pos.le
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hyN1 : y ^ N < 1 := pow_lt_one₀ hy0 hy1 hN.ne'
  have hdom : Summable (fun j : ℕ ↦ y ^ (N ^ 2) * (y ^ N) ^ j) :=
    (summable_geometric_of_lt_one (pow_nonneg hy0 N) hyN1).mul_left (y ^ (N ^ 2))
  have hterm_le : ∀ j : ℕ, y ^ ((j + N) ^ 2) ≤ y ^ (N ^ 2) * (y ^ N) ^ j := fun j ↦ by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one hy0 hy1.le (by nlinarith)
  have htsum_tail : ∑' j : ℕ, y ^ ((j + N) ^ 2) ≤ y ^ (N ^ 2) * (1 - y ^ N)⁻¹ := by
    have hs1 := Summable.tsum_le_tsum hterm_le ((summable_nat_add_iff N).2 hsum_sq) hdom
    have hs2 : ∑' j : ℕ, y ^ (N ^ 2) * (y ^ N) ^ j = y ^ (N ^ 2) * (1 - y ^ N)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg hy0 N) hyN1]
    exact hs1.trans_eq hs2
  have hyN_pos : 0 < y ^ N := pow_pos hy_pos N
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy1
  have hmul_geom : (1 - y) * ∑ i ∈ Finset.range N, y ^ i = 1 - y ^ N := by
    have := geom_sum_mul_neg y N
    linarith
  have hsum_y_ge : (N : ℝ) * y ^ N ≤ ∑ i ∈ Finset.range N, y ^ i := by
    have h1 : (N : ℝ) * y ^ N = ∑ _i ∈ Finset.range N, y ^ N := by simp
    rw [h1]
    exact Finset.sum_le_sum fun i hi ↦ pow_le_pow_of_le_one hy0 hy1.le (Finset.mem_range.1 hi).le
  have hden_pos : 0 < (1 - y) * ((N : ℝ) * y ^ N) := mul_pos h1y_pos (mul_pos hN_real_pos hyN_pos)
  have hyN_sq : y ^ (N ^ 2) ≤ y ^ N :=
    pow_le_pow_of_le_one hy0 hy1.le (by nlinarith : N ≤ N ^ 2)
  have hfrac_le : y ^ (N ^ 2) * ((1 - y) / (1 - y ^ N)) ≤ 1 / (N : ℝ) := by
    calc y ^ (N ^ 2) * ((1 - y) / (1 - y ^ N))
        ≤ y ^ N * ((1 - y) / (1 - y ^ N)) :=
          mul_le_mul_of_nonneg_right hyN_sq (div_nonneg h1y_pos.le (sub_pos.mpr hyN1).le)
      _ ≤ y ^ N * ((1 - y) / ((1 - y) * ((N : ℝ) * y ^ N))) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hy0 N)
          rw [← hmul_geom]
          exact div_le_div_of_nonneg_left h1y_pos.le hden_pos
            (mul_le_mul_of_nonneg_left hsum_y_ge h1y_pos.le)
      _ = 1 / (N : ℝ) := by field_simp [h1y_pos.ne', hyN_pos.ne', hN_real_pos.ne']
  calc (1 - y) * ∑' j : ℕ, y ^ ((j + N) ^ 2)
      ≤ (1 - y) * (y ^ (N ^ 2) * (1 - y ^ N)⁻¹) := mul_le_mul_of_nonneg_left htsum_tail h1y_pos.le
    _ = y ^ (N ^ 2) * ((1 - y) / (1 - y ^ N)) := by rw [div_eq_mul_inv]; ring
    _ ≤ 1 / (N : ℝ) := hfrac_le

private lemma abel_sq_mul_le_three_div_sqrt {s : ℝ} (hs : 1 ≤ s) :
    (1 - s / (s + 1)) * ∑' k : ℕ, (s / (s + 1)) ^ (k ^ 2) ≤ 3 / Real.sqrt (s + 1) := by
  let y : ℝ := s / (s + 1)
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hy0 : 0 ≤ y := hy_pos.le
  have hy1 : y < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1y : 1 - y = (s + 1)⁻¹ := by
    dsimp [y]
    field_simp [(by linarith : s + 1 ≠ 0)]
    ring
  let N : ℕ := Nat.sqrt ⌊s + 1⌋₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_sq_gt : s + 1 < (N : ℝ) ^ 2 := by
    have hnat : ⌊s + 1⌋₊ < N ^ 2 := Nat.lt_succ_sqrt' ⌊s + 1⌋₊
    have hcast : ((⌊s + 1⌋₊ : ℕ) : ℝ) + 1 ≤ ((N ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith [Nat.lt_floor_add_one (s + 1)]
  have hsqrt_lt_N : Real.sqrt (s + 1) ≤ (N : ℝ) :=
    (Real.sqrt_le_sqrt hN_sq_gt.le).trans_eq (Real.sqrt_sq hN_real_pos.le)
  have hN_le_two_sqrt : (N : ℝ) ≤ 2 * Real.sqrt (s + 1) := by
    have hnat : Nat.sqrt ⌊s + 1⌋₊ ^ 2 ≤ ⌊s + 1⌋₊ := Nat.sqrt_le' ⌊s + 1⌋₊
    have hcast : ((Nat.sqrt ⌊s + 1⌋₊ : ℕ) : ℝ) ^ 2 ≤ s + 1 :=
      (by exact_mod_cast hnat : ((Nat.sqrt ⌊s + 1⌋₊ : ℕ) : ℝ) ^ 2 ≤ (⌊s + 1⌋₊ : ℝ)).trans
        (Nat.floor_le (by linarith))
    have hsqrt_le : (Nat.sqrt ⌊s + 1⌋₊ : ℝ) ≤ Real.sqrt (s + 1) := by
      have h := Real.sqrt_le_sqrt hcast
      rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h
    have h1_le_sqrt : 1 ≤ Real.sqrt (s + 1) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ s + 1)
    have hN_cast : (N : ℝ) = (Nat.sqrt ⌊s + 1⌋₊ : ℝ) + 1 := by simp [N]
    linarith
  have hsum_sq : Summable (fun k : ℕ ↦ y ^ (k ^ 2)) :=
    (summable_geometric_of_lt_one hy0 hy1).of_nonneg_of_le (fun _ ↦ pow_nonneg hy0 _)
      fun k ↦ pow_le_pow_of_le_one hy0 hy1.le (by nlinarith : k ≤ k ^ 2)
  have hhead : (1 - y) * ∑ k ∈ Finset.range N, y ^ (k ^ 2) ≤ 2 / Real.sqrt (s + 1) := by
    have hsum_le : ∑ k ∈ Finset.range N, y ^ (k ^ 2) ≤ (N : ℝ) :=
      (Finset.sum_le_sum fun k _ ↦ pow_le_one₀ hy0 hy1.le).trans_eq (by simp)
    have hmul : (1 - y) * ∑ k ∈ Finset.range N, y ^ (k ^ 2) ≤ (N : ℝ) / (s + 1) := by
      calc (1 - y) * ∑ k ∈ Finset.range N, y ^ (k ^ 2)
          ≤ (1 - y) * (N : ℝ) := mul_le_mul_of_nonneg_left hsum_le (sub_pos.mpr hy1).le
        _ = (N : ℝ) / (s + 1) := by rw [h1y, inv_mul_eq_div]
    have hdiv : (N : ℝ) / (s + 1) ≤ 2 / Real.sqrt (s + 1) := by
      rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by linarith))]
      calc (N : ℝ) * Real.sqrt (s + 1) ≤ (2 * Real.sqrt (s + 1)) * Real.sqrt (s + 1) :=
            mul_le_mul_of_nonneg_right hN_le_two_sqrt (Real.sqrt_nonneg _)
        _ = 2 * (s + 1) := by rw [mul_assoc, Real.mul_self_sqrt (by linarith)]
    exact hmul.trans hdiv
  have htail : (1 - y) * ∑' j : ℕ, y ^ ((j + N) ^ 2) ≤ 1 / Real.sqrt (s + 1) :=
    (geom_sq_tail_bound hN_pos hy_pos hy1 hsum_sq).trans
      (div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by linarith)) hsqrt_lt_N)
  have hsplit : (1 - y) * ∑' k : ℕ, y ^ (k ^ 2) =
      (1 - y) * ∑ k ∈ Finset.range N, y ^ (k ^ 2) + (1 - y) * ∑' j : ℕ, y ^ ((j + N) ^ 2) := by
    rw [← mul_add, hsum_sq.sum_add_tsum_nat_add N]
  have hsum3 : 2 / Real.sqrt (s + 1) + 1 / Real.sqrt (s + 1) = 3 / Real.sqrt (s + 1) := by ring
  calc (1 - y) * ∑' k : ℕ, y ^ (k ^ 2)
      = (1 - y) * ∑ k ∈ Finset.range N, y ^ (k ^ 2) +
          (1 - y) * ∑' j : ℕ, y ^ ((j + N) ^ 2) := hsplit
    _ ≤ 2 / Real.sqrt (s + 1) + 1 / Real.sqrt (s + 1) := add_le_add hhead htail
    _ = 3 / Real.sqrt (s + 1) := hsum3

private lemma abel_inv_succ_le_three_div_sqrt {s : ℝ} (hs : 1 ≤ s) :
    (1 - s / (s + 1)) * ∑' m : ℕ, (1 / ((m : ℝ) + 1)) * (s / (s + 1)) ^ m ≤
      3 / Real.sqrt (s + 1) := by
  let y : ℝ := s / (s + 1)
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1y : 1 - y = (s + 1)⁻¹ := by
    dsimp [y]; field_simp [(by linarith : s + 1 ≠ 0)]; ring
  let N : ℕ := Nat.sqrt ⌊s + 1⌋₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_sq_gt : s + 1 < (N : ℝ) ^ 2 := by
    have hnat : ⌊s + 1⌋₊ < N ^ 2 := Nat.lt_succ_sqrt' ⌊s + 1⌋₊
    have hcast : ((⌊s + 1⌋₊ : ℕ) : ℝ) + 1 ≤ ((N ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith [Nat.lt_floor_add_one (s + 1)]
  have hsqrt_lt_N : Real.sqrt (s + 1) ≤ (N : ℝ) :=
    (Real.sqrt_le_sqrt hN_sq_gt.le).trans_eq (Real.sqrt_sq hN_real_pos.le)
  have hN_le_two_sqrt : (N : ℝ) ≤ 2 * Real.sqrt (s + 1) := by
    have hnat : Nat.sqrt ⌊s + 1⌋₊ ^ 2 ≤ ⌊s + 1⌋₊ := Nat.sqrt_le' ⌊s + 1⌋₊
    have hcast : ((Nat.sqrt ⌊s + 1⌋₊ : ℕ) : ℝ) ^ 2 ≤ s + 1 :=
      (by exact_mod_cast hnat : ((Nat.sqrt ⌊s + 1⌋₊ : ℕ) : ℝ) ^ 2 ≤ (⌊s + 1⌋₊ : ℝ)).trans
        (Nat.floor_le (by linarith))
    have hsqrt_le : (Nat.sqrt ⌊s + 1⌋₊ : ℝ) ≤ Real.sqrt (s + 1) := by
      have h := Real.sqrt_le_sqrt hcast
      rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h
    have h1_le_sqrt : 1 ≤ Real.sqrt (s + 1) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ s + 1)
    have hN_cast : (N : ℝ) = (Nat.sqrt ⌊s + 1⌋₊ : ℝ) + 1 := by simp [N]
    linarith
  have hsum : Summable (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) * y ^ m) :=
    (summable_geometric_of_lt_one hy0 hy1).of_nonneg_of_le (fun _ ↦ by positivity)
      fun m ↦ mul_le_of_le_one_left (pow_nonneg hy0 m)
        (div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]) (by positivity))
  have hhead : (1 - y) * ∑ m ∈ Finset.range N, (1 / ((m : ℝ) + 1)) * y ^ m ≤
      2 / Real.sqrt (s + 1) := by
    have hsum_le : ∑ m ∈ Finset.range N, (1 / ((m : ℝ) + 1)) * y ^ m ≤ (N : ℝ) := by
      calc ∑ m ∈ Finset.range N, (1 / ((m : ℝ) + 1)) * y ^ m
          ≤ ∑ _m ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ by
            have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀
              (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]) (by positivity)
            exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hy0 hy1.le)).trans h1
        _ = (N : ℝ) := by simp
    have hmul : (1 - y) * ∑ m ∈ Finset.range N, (1 / ((m : ℝ) + 1)) * y ^ m ≤
        (N : ℝ) / (s + 1) := by
      calc (1 - y) * ∑ m ∈ Finset.range N, (1 / ((m : ℝ) + 1)) * y ^ m
          ≤ (1 - y) * (N : ℝ) := mul_le_mul_of_nonneg_left hsum_le (sub_pos.mpr hy1).le
        _ = (N : ℝ) / (s + 1) := by rw [h1y, inv_mul_eq_div]
    have hdiv : (N : ℝ) / (s + 1) ≤ 2 / Real.sqrt (s + 1) := by
      rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr (by linarith))]
      calc (N : ℝ) * Real.sqrt (s + 1) ≤ (2 * Real.sqrt (s + 1)) * Real.sqrt (s + 1) :=
            mul_le_mul_of_nonneg_right hN_le_two_sqrt (Real.sqrt_nonneg _)
        _ = 2 * (s + 1) := by rw [mul_assoc, Real.mul_self_sqrt (by linarith)]
    exact hmul.trans hdiv
  have htail : (1 - y) * ∑' j : ℕ, (1 / (((j + N : ℕ) : ℝ) + 1)) * y ^ (j + N) ≤
      1 / Real.sqrt (s + 1) := by
    have hdom : Summable (fun j : ℕ ↦ (1 / (N : ℝ)) * y ^ j) :=
      (summable_geometric_of_lt_one hy0 hy1).mul_left (1 / (N : ℝ))
    have hterm_le : ∀ j : ℕ, (1 / (((j + N : ℕ) : ℝ) + 1)) * y ^ (j + N) ≤
        (1 / (N : ℝ)) * y ^ j := fun j ↦ by
      have h1 : 1 / (((j + N : ℕ) : ℝ) + 1) ≤ 1 / (N : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one hN_real_pos (by push_cast; linarith)
      have h2 : y ^ (j + N) ≤ y ^ j := by
        rw [pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hy0 j) (pow_le_one₀ hy0 hy1.le)
      exact mul_le_mul h1 h2 (pow_nonneg hy0 _) (by positivity)
    have htsum_le : ∑' j : ℕ, (1 / (((j + N : ℕ) : ℝ) + 1)) * y ^ (j + N) ≤
        (1 / (N : ℝ)) * (1 - y)⁻¹ := by
      have hs1 := Summable.tsum_le_tsum hterm_le ((summable_nat_add_iff N).2 hsum) hdom
      have hs2 : ∑' j : ℕ, (1 / (N : ℝ)) * y ^ j = (1 / (N : ℝ)) * (1 - y)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hy0 hy1]
      exact hs1.trans_eq hs2
    calc (1 - y) * ∑' j : ℕ, (1 / (((j + N : ℕ) : ℝ) + 1)) * y ^ (j + N)
        ≤ (1 - y) * ((1 / (N : ℝ)) * (1 - y)⁻¹) :=
          mul_le_mul_of_nonneg_left htsum_le (sub_pos.mpr hy1).le
      _ = 1 / (N : ℝ) := by field_simp [(sub_pos.mpr hy1).ne', hN_real_pos.ne']
      _ ≤ 1 / Real.sqrt (s + 1) :=
          div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by linarith)) hsqrt_lt_N
  have hsplit : (1 - y) * ∑' m : ℕ, (1 / ((m : ℝ) + 1)) * y ^ m =
      (1 - y) * ∑ m ∈ Finset.range N, (1 / ((m : ℝ) + 1)) * y ^ m +
        (1 - y) * ∑' j : ℕ, (1 / (((j + N : ℕ) : ℝ) + 1)) * y ^ (j + N) := by
    rw [← mul_add, hsum.sum_add_tsum_nat_add N]
  have hsum3 : 2 / Real.sqrt (s + 1) + 1 / Real.sqrt (s + 1) = 3 / Real.sqrt (s + 1) := by ring
  calc (1 - y) * ∑' m : ℕ, (1 / ((m : ℝ) + 1)) * y ^ m
      = (1 - y) * ∑ m ∈ Finset.range N, (1 / ((m : ℝ) + 1)) * y ^ m +
          (1 - y) * ∑' j : ℕ, (1 / (((j + N : ℕ) : ℝ) + 1)) * y ^ (j + N) := hsplit
    _ ≤ 2 / Real.sqrt (s + 1) + 1 / Real.sqrt (s + 1) := add_le_add hhead htail
    _ = 3 / Real.sqrt (s + 1) := hsum3

private lemma example3Op_abelBorel_test_bound {s : ℝ} (hs : 1 ≤ s) (ν : ℕ) (hν : ν ≤ 2) :
    ‖integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius example3Op
        uniformPowerSeriesBound_example3Op (max 0 s) (le_max_left 0 s) (expTestFun ν) -
      expTestFunB ν‖ ≤ 9 / Real.sqrt (s + 1) := by
  have hs0 : 0 ≤ s := by linarith
  have hs_pos : 0 < s := by linarith
  have heq_op : integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius
        example3Op uniformPowerSeriesBound_example3Op (max 0 s) (le_max_left 0 s) =
      integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius
        example3Op uniformPowerSeriesBound_example3Op s hs0 := by
    ext ψ ξ
    rw [integralPowerSeriesOp_apply, integralPowerSeriesOp_apply, max_eq_right hs0]
  rw [heq_op, bConv_norm_le_iff]
  intro ξ
  let y : ℝ := s / (s + 1)
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1y : 1 - y = (s + 1)⁻¹ := by
    dsimp [y]; field_simp [(by linarith : s + 1 ≠ 0)]; ring
  have hsum_1 : Summable (fun m : ℕ ↦ y ^ m) := summable_geometric_of_lt_one hy0 hy1
  have hnorm_le : ∀ m : ℕ, ‖szaszOp m.succPNat (expTestFun ν) - expTestFun ν‖ ≤
      2 / ((m : ℝ) + 1) := by
    intro m
    interval_cases ν
    · rw [norm_szaszOp_expTestFun_zero_sub]; positivity
    · exact (norm_szaszOp_expTestFun_one_sub_le_inv m).trans
        (div_le_div_of_nonneg_right one_le_two (by positivity))
    · exact norm_szaszOp_expTestFun_two_sub_le_two_div m
  have hsum_op : Summable (fun m : ℕ ↦ y ^ m • example3Op m (expTestFun ν)) := by
    refine Summable.of_norm_bounded hsum_1 fun m ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hy0 m)]
    have h1 : ‖example3Op m (expTestFun ν)‖ ≤ 1 := by
      have hplm : ‖example3Op m (expTestFun ν)‖ ≤
          ‖example3Op m (expTestFun 0)‖ * ‖expTestFun ν‖ := by
        simpa only [expTestFun_zero] using
          positiveLinearMap_norm_apply_le (example3Op m) (expTestFun ν)
      rw [norm_expTestFun, mul_one] at hplm
      exact hplm.trans (norm_example3Op_expTestFun_zero_le m)
    exact mul_le_of_le_one_right (pow_nonneg hy0 m) h1
  have hsum_eval : Summable (fun m : ℕ ↦ y ^ m * (example3Op m (expTestFun ν)).1 ξ) :=
    (((bConvEvalCLM ξ).hasSum hsum_op.hasSum).summable).congr fun m ↦ by
      rw [bConvEvalCLM_apply]; rfl
  have hsum_exp : Summable (fun m : ℕ ↦ y ^ m * (expTestFun ν).1 ξ) := hsum_1.mul_right _
  have hpt_eq : (integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius
        example3Op uniformPowerSeriesBound_example3Op s hs0 (expTestFun ν) - expTestFunB ν).1 ξ =
      (1 - y) * ∑' m : ℕ, (y ^ m * (example3Op m (expTestFun ν)).1 ξ -
        y ^ m * (expTestFun ν).1 ξ) := by
    rw [Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply,
      integralPowerSeriesOp_abel_borel_apply example3Op uniformPowerSeriesBound_example3Op hs_pos,
      expTestFunB_apply, ← expTestFun_apply]
    change (s + 1)⁻¹ * ∑' m : ℕ, y ^ m * (example3Op m (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ = _
    rw [hsum_eval.tsum_sub hsum_exp, tsum_mul_right,
      tsum_geometric_of_lt_one hy0 hy1, h1y, mul_sub]
    have hinv : (s + 1)⁻¹ * ((s + 1)⁻¹⁻¹ * (expTestFun ν).1 ξ) = (expTestFun ν).1 ξ := by
      rw [inv_inv, inv_mul_cancel_left₀ (by linarith)]
    rw [hinv]
  have hterm_pt : ∀ m : ℕ,
      y ^ m * (example3Op m (expTestFun ν)).1 ξ - y ^ m * (expTestFun ν).1 ξ =
        (if IsSquare m then (0 : ℝ) else
          y ^ m * ((szaszOp m.succPNat (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ)) -
        (if IsSquare m then y ^ m * (expTestFun ν).1 ξ else 0) := by
    intro m
    rw [example3Op_apply]
    split_ifs <;> ring
  have hsum_b : Summable (fun m : ℕ ↦ (2 / ((m : ℝ) + 1)) * y ^ m) :=
    (hsum_1.mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity)
      fun m ↦ mul_le_mul_of_nonneg_right
        (div_le_of_le_mul₀ (by positivity) (by positivity)
          (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])) (pow_nonneg hy0 m)
  have hs_first : Summable (fun m : ℕ ↦
      if IsSquare m then (0 : ℝ) else
        y ^ m * ((szaszOp m.succPNat (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ)) := by
    refine Summable.of_norm_bounded hsum_b fun m ↦ ?_
    split_ifs
    · rw [norm_zero]; positivity
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hy0 m)]
      have hsz := cConv_abs_apply_le_norm (szaszOp m.succPNat (expTestFun ν) - expTestFun ν) ξ
      exact (mul_le_mul_of_nonneg_left (hsz.trans (hnorm_le m)) (pow_nonneg hy0 m)).trans_eq
        (mul_comm _ _)
  have hs_second : Summable (fun m : ℕ ↦ if IsSquare m then y ^ m * (expTestFun ν).1 ξ else 0) :=
    Summable.of_norm_bounded hsum_1 fun m ↦ by
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hy0 m),
          abs_of_pos (expTestFun_pos ν ξ)]
        exact mul_le_of_le_one_right (pow_nonneg hy0 m)
          (by simpa only [cConv_one_apply] using (cConv_le_iff.mp (expTestFun_le_one ν)) ξ)
      · simp [pow_nonneg hy0 m]
  rw [hpt_eq]
  simp_rw [hterm_pt]
  rw [hs_first.tsum_sub hs_second, mul_sub]
  have hfirst_abs : |(1 - y) * ∑' m : ℕ, if IsSquare m then (0 : ℝ) else
      y ^ m * ((szaszOp m.succPNat (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ)| ≤
      6 / Real.sqrt (s + 1) := by
    rw [abs_mul, abs_of_nonneg (sub_pos.mpr hy1).le]
    have hts : |∑' m : ℕ, if IsSquare m then (0 : ℝ) else
        y ^ m * ((szaszOp m.succPNat (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ)| ≤
        ∑' m : ℕ, (2 / ((m : ℝ) + 1)) * y ^ m := by
      refine (norm_tsum_le_tsum_norm hs_first.norm).trans ?_
      refine hs_first.norm.tsum_le_tsum (fun m ↦ ?_) hsum_b
      split_ifs
      · rw [norm_zero]; positivity
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hy0 m)]
        have hsz := cConv_abs_apply_le_norm (szaszOp m.succPNat (expTestFun ν) - expTestFun ν) ξ
        exact (mul_le_mul_of_nonneg_left (hsz.trans (hnorm_le m)) (pow_nonneg hy0 m)).trans_eq
          (mul_comm _ _)
    have hmul := mul_le_mul_of_nonneg_left hts (sub_pos.mpr hy1).le
    have hsum2 : (∑' m : ℕ, (2 / ((m : ℝ) + 1)) * y ^ m) =
        2 * ∑' m : ℕ, (1 / ((m : ℝ) + 1)) * y ^ m := by
      rw [← tsum_mul_left]
      exact tsum_congr fun m ↦ by ring
    rw [hsum2] at hmul
    calc (1 - y) * |∑' m : ℕ, if IsSquare m then (0 : ℝ) else
          y ^ m * ((szaszOp m.succPNat (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ)|
        ≤ 2 * ((1 - y) * ∑' m : ℕ, (1 / ((m : ℝ) + 1)) * y ^ m) := by linarith
      _ ≤ 2 * (3 / Real.sqrt (s + 1)) := mul_le_mul_of_nonneg_left
          (abel_inv_succ_le_three_div_sqrt hs) zero_le_two
      _ = 6 / Real.sqrt (s + 1) := by ring
  have hsecond_abs : |(1 - y) * ∑' m : ℕ, if IsSquare m then y ^ m * (expTestFun ν).1 ξ else 0| ≤
      3 / Real.sqrt (s + 1) := by
    have hsum_sq_m : Summable (fun m : ℕ ↦ if IsSquare m then y ^ m else 0) :=
      Summable.of_nonneg_of_le (fun m ↦ by by_cases hm : IsSquare m <;> simp [hm, pow_nonneg hy0 m])
        (fun m ↦ by by_cases hm : IsSquare m <;> simp [hm, pow_nonneg hy0 m]) hsum_1
    have hsq_eq : (∑' m : ℕ, if IsSquare m then y ^ m else 0) = ∑' k : ℕ, y ^ (k ^ 2) := by
      have hinj : Function.Injective (fun k : ℕ ↦ k ^ 2) := fun a b hab ↦ by nlinarith
      have hout : ∀ m : ℕ, m ∉ Set.range (fun k : ℕ ↦ k ^ 2) →
          (if IsSquare m then y ^ m else 0) = 0 := fun m hm ↦ by
        have hnot : ¬ IsSquare m := fun ⟨k, hk⟩ ↦ hm ⟨k, by dsimp; rw [hk, sq]⟩
        simp [hnot]
      exact ((hinj.hasSum_iff hout).2 hsum_sq_m.hasSum).tsum_eq.symm.trans
        (tsum_congr fun k ↦ by have hIs : IsSquare (k ^ 2) := ⟨k, sq k⟩; simp [hIs])
    rw [abs_mul, abs_of_nonneg (sub_pos.mpr hy1).le]
    have hnonneg_t : 0 ≤ ∑' m : ℕ, if IsSquare m then y ^ m * (expTestFun ν).1 ξ else 0 := by
      refine tsum_nonneg fun m ↦ ?_
      by_cases hm : IsSquare m
      · simp only [hm, ↓reduceIte]
        exact mul_nonneg (pow_nonneg hy0 m) (expTestFun_pos ν ξ).le
      · simp [hm]
    rw [abs_of_nonneg hnonneg_t]
    have hts_le : (∑' m : ℕ, if IsSquare m then y ^ m * (expTestFun ν).1 ξ else 0) ≤
        ∑' k : ℕ, y ^ (k ^ 2) := by
      rw [← hsq_eq]
      refine hs_second.tsum_le_tsum (fun m ↦ ?_) hsum_sq_m
      by_cases hm : IsSquare m
      · simp only [hm, ↓reduceIte]
        exact mul_le_of_le_one_right (pow_nonneg hy0 m)
          (by simpa only [cConv_one_apply] using (cConv_le_iff.mp (expTestFun_le_one ν)) ξ)
      · simp [hm]
    exact (mul_le_mul_of_nonneg_left hts_le (sub_pos.mpr hy1).le).trans
      (abel_sq_mul_le_three_div_sqrt hs)
  calc |(1 - y) * _ - (1 - y) * _|
      ≤ |(1 - y) * _| + |(1 - y) * _| := abs_sub _ _
    _ ≤ 6 / Real.sqrt (s + 1) + 3 / Real.sqrt (s + 1) := add_le_add hfirst_abs hsecond_abs
    _ = 9 / Real.sqrt (s + 1) := by ring

/-- Non-vacuity witness for **Theorem 6** (`main.tex:1188`): `example3Op` under Abel–Borel
summability on `φ = expTestFun 1` satisfies all hypotheses with positive decreasing functions
`π₁(s) = (s + 1)^(-1/4)` and `π₂(s) = (s + 1)^(-1/8)`. -/
theorem example3Op_rate_witness :
    let π₁ : ℝ → ℝ := fun s ↦ (s + 1) ^ (-(1 / 4 : ℝ))
    let π₂ : ℝ → ℝ := fun s ↦ (s + 1) ^ (-(1 / 8 : ℝ))
    (∀ s : ℝ, 0 ≤ s → 0 < π₁ s) ∧ AntitoneOn π₁ (Set.Ici 0) ∧
    (∀ s : ℝ, 0 ≤ s → 0 < π₂ s) ∧ AntitoneOn π₂ (Set.Ici 0) ∧
    ((fun s : ℝ ↦
        ‖integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius example3Op
            uniformPowerSeriesBound_example3Op (max 0 s) (le_max_left 0 s) (expTestFun 0) -
          expTestFunB 0‖) =o[atTop] π₁) ∧
    ((fun s : ℝ ↦ expModulus (expTestFun 1) (expKorovkinScale
        (integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius example3Op
          uniformPowerSeriesBound_example3Op (max 0 s) (le_max_left 0 s)))) =o[atTop] π₂) ∧
    ((fun s : ℝ ↦
        ‖integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius example3Op
            uniformPowerSeriesBound_example3Op (max 0 s) (le_max_left 0 s) (expTestFun 1) -
          cConvToBConv (expTestFun 1)‖) =o[atTop] (fun s : ℝ ↦ max (π₁ s) (π₂ s))) := by
  intro π₁ π₂
  have hπ₁_pos : ∀ s : ℝ, 0 ≤ s → 0 < π₁ s := fun s hs ↦ Real.rpow_pos_of_pos (by linarith) _
  have hπ₂_pos : ∀ s : ℝ, 0 ≤ s → 0 < π₂ s := fun s hs ↦ Real.rpow_pos_of_pos (by linarith) _
  have hπ₁_anti : AntitoneOn π₁ (Set.Ici 0) := fun s₁ hs₁ s₂ hs₂ hle ↦
    Real.rpow_le_rpow_of_nonpos (by linarith [show (0 : ℝ) ≤ s₁ from hs₁]) (by linarith)
      (by norm_num)
  have hπ₂_anti : AntitoneOn π₂ (Set.Ici 0) := fun s₁ hs₁ s₂ hs₂ hle ↦
    Real.rpow_le_rpow_of_nonpos (by linarith [show (0 : ℝ) ≤ s₁ from hs₁]) (by linarith)
      (by norm_num)
  have h0 : (fun s : ℝ ↦
      ‖integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius example3Op
          uniformPowerSeriesBound_example3Op (max 0 s) (le_max_left 0 s) (expTestFun 0) -
        expTestFunB 0‖) =o[atTop] π₁ := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have h1 : Tendsto (fun s : ℝ ↦ 9 * (s + 1) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
        have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
          (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).const_mul 9
        rw [mul_zero] at ht
        exact ht.congr fun _ ↦ rfl
      refine squeeze_zero' ?_ ?_ h1
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
        exact div_nonneg (norm_nonneg _) (hπ₁_pos s (by linarith)).le
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
        have hs1 : 0 < s + 1 := by linarith
        have hle := example3Op_abelBorel_test_bound hs 0 (by omega)
        have hsqrt : 9 / Real.sqrt (s + 1) / π₁ s = 9 * (s + 1) ^ (-(1 / 4 : ℝ)) := by
          dsimp [π₁]
          rw [Real.sqrt_eq_rpow, div_eq_mul_inv (9 : ℝ), ← Real.rpow_neg hs1.le, mul_div_assoc,
            ← Real.rpow_sub hs1]
          norm_num
        exact (div_le_div_of_nonneg_right hle (hπ₁_pos s (by linarith)).le).trans_eq hsqrt
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs h0'
      exact absurd h0' (hπ₁_pos s (by linarith)).ne'
  have hω : (fun s : ℝ ↦ expModulus (expTestFun 1) (expKorovkinScale
      (integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius example3Op
        uniformPowerSeriesBound_example3Op (max 0 s) (le_max_left 0 s)))) =o[atTop] π₂ := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have h1 : Tendsto (fun s : ℝ ↦ 6 * (s + 1) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
        have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
          (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).const_mul 6
        rw [mul_zero] at ht
        exact ht.congr fun _ ↦ rfl
      refine squeeze_zero' ?_ ?_ h1
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
        exact div_nonneg (expModulus_nonneg _ _) (hπ₂_pos s (by linarith)).le
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
        have hs1 : 0 < s + 1 := by linarith
        have hsc_nn := expKorovkinScale_nonneg
          (integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius example3Op
            uniformPowerSeriesBound_example3Op (max 0 s) (le_max_left 0 s))
        have hmod_le : expModulus (expTestFun 1) (expKorovkinScale
            (integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius example3Op
              uniformPowerSeriesBound_example3Op (max 0 s) (le_max_left 0 s))) ≤
            expKorovkinScale
              (integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius example3Op
                uniformPowerSeriesBound_example3Op (max 0 s) (le_max_left 0 s)) := by
          have h := expModulus_expTestFun_one_le
            (expKorovkinScale (integralPowerSeriesOp abelIntegralMethod borelMethod
              borelMethod_radius example3Op uniformPowerSeriesBound_example3Op
              (max 0 s) (le_max_left 0 s)))
          rwa [max_eq_right hsc_nn] at h
        have hsec_le : expSecondMoment
            (integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius example3Op
              uniformPowerSeriesBound_example3Op (max 0 s) (le_max_left 0 s)) ≤
            36 / Real.sqrt (s + 1) := by
          have hle := expSecondMoment_le_testFuns
            (integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius example3Op
              uniformPowerSeriesBound_example3Op (max 0 s) (le_max_left 0 s))
          have h0' := example3Op_abelBorel_test_bound hs 0 (by omega)
          have h1' := example3Op_abelBorel_test_bound hs 1 (by omega)
          have h2' := example3Op_abelBorel_test_bound hs 2 (by omega)
          have hsum36 : 9 / Real.sqrt (s + 1) + 2 * (9 / Real.sqrt (s + 1)) +
              9 / Real.sqrt (s + 1) = 36 / Real.sqrt (s + 1) := by ring
          linarith
        have hsc_le : expKorovkinScale
            (integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius example3Op
              uniformPowerSeriesBound_example3Op (max 0 s) (le_max_left 0 s)) ≤
            6 * (s + 1) ^ (-(1 / 4 : ℝ)) := by
          calc expKorovkinScale _ ≤ Real.sqrt (36 / Real.sqrt (s + 1)) :=
                Real.sqrt_le_sqrt hsec_le
            _ = 6 / Real.sqrt (Real.sqrt (s + 1)) := by
                rw [Real.sqrt_div (by norm_num), show (36 : ℝ) = 6 ^ 2 by norm_num,
                  Real.sqrt_sq (by norm_num)]
            _ = 6 * (s + 1) ^ (-(1 / 4 : ℝ)) := by
                rw [Real.sqrt_eq_rpow (Real.sqrt (s + 1)), Real.sqrt_eq_rpow (s + 1),
                  ← Real.rpow_mul hs1.le, div_eq_mul_inv, ← Real.rpow_neg hs1.le]
                norm_num
        have hdiv : (6 * (s + 1) ^ (-(1 / 4 : ℝ))) / π₂ s = 6 * (s + 1) ^ (-(1 / 8 : ℝ)) := by
          dsimp [π₂]
          rw [mul_div_assoc, ← Real.rpow_sub hs1]
          norm_num
        exact (div_le_div_of_nonneg_right (hmod_le.trans hsc_le)
          (hπ₂_pos s (by linarith)).le).trans_eq hdiv
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs h0'
      exact absurd h0' (hπ₂_pos s (by linarith)).ne'
  exact ⟨hπ₁_pos, hπ₁_anti, hπ₂_pos, hπ₂_anti, h0, hω,
    isLittleO_integral_powerSeries_korovkin_rate abelIntegralMethod borelMethod borelMethod_radius
      example3Op uniformPowerSeriesBound_example3Op hπ₁_pos hπ₂_pos h0 (expTestFun 1) hω⟩

end Papers.arxiv_2510_12568

end

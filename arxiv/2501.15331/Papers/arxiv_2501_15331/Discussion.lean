module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexin Pan, Peter Kritzer, Takashi Goda,
   "$L_2$-approximation using median lattice algorithms", arXiv:2501.15331,
   https://arxiv.org/abs/2501.15331, DOI: https://doi.org/10.1007/s00365-026-09763-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15331.DiscussionBase

import Mathlib.NumberTheory.Bertrand

/-!
# Randomized `L_2`-Approximation Rates for Median Lattice Algorithms

Near-optimal `O(M^{-α + ε})` randomized `L_2`-approximation rates for the median rank-1 lattice
algorithm on weighted Korobov spaces (`arXiv:2501.15331v3`): fixed-dimension rates,
dimension-independent rates under `∑_j γ_j^{1/(2α)} < ∞`, and polynomial-in-dimension rates under
logarithmic weight growth.

## Main declarations

- `Papers.arxiv_2501_15331.exists_arbitrarily_large_randomizedApproxError_rate`,
  `Papers.arxiv_2501_15331.exists_dimIndependent_randomizedApproxError_rate`,
  `Papers.arxiv_2501_15331.exists_polyDim_randomizedApproxError_rate`,
  `Papers.arxiv_2501_15331.exists_polyDim_bounded_prime_randomizedApproxError_rate`:
  fixed-dimension, dimension-independent, and polynomial-in-dimension `O(M^{-α + ε})` randomized
  `L_2`-approximation rates.

## Source correspondence

- `L2_approximation_median_lattice_v2.tex`:
  `\label{sec:discussion}`, `\label{eqn:failureasym}`.
-/

public section

open scoped BigOperators ENNReal Topology Papers.arxiv_2501_15331
open MeasureTheory ProbabilityTheory Set Filter QMC

namespace Papers.arxiv_2501_15331

private lemma one_add_log_rpow_le {p β : ℝ} (hp : 0 < p) (hβ : 0 < β) {x : ℝ} (hx : 1 ≤ x) :
    (1 + Real.log x) ^ p ≤ (1 + (β / p)⁻¹) ^ p * x ^ β := by
  set θ := β / p; have hθ : 0 < θ := div_pos hβ hp; have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hlog : Real.log x ≤ θ⁻¹ * x ^ θ := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos θ)
    rw [Real.log_rpow hx_pos] at h1; rw [← div_eq_inv_mul, le_div_iff₀ hθ, mul_comm]; linarith
  have hbase : 1 + Real.log x ≤ (1 + θ⁻¹) * x ^ θ := by linarith [Real.one_le_rpow hx hθ.le]
  exact (Real.rpow_le_rpow (by linarith [Real.log_nonneg hx]) hbase hp.le).trans_eq <| by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx_pos.le θ), ← Real.rpow_mul hx_pos.le,
      show θ * p = β by dsimp only [θ]; exact div_mul_cancel₀ β hp.ne']
private lemma korobovRateConst_half_le {N : ℕ} (hN : 2 ≤ N) {τ α : ℝ} (hα : 0 < α) (hτ : 0 < τ) :
    korobovRateConst N τ (1 / 2) α ≤
      4 * (6 : ℝ) ^ (2 * α) * Real.exp (τ⁻¹) * (1 + Real.log (N : ℝ)) ^ (2 * α + 1) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hf1 : ((N : ℝ) / ((N : ℝ) - 1)) ^ (2 * α) ≤ (2 : ℝ) ^ (2 * α) :=
    Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hN1_pos).mpr (by linarith)) (by positivity)
  have h4e : (1 : ℝ) ≤ 4 * Real.exp 1 := by linarith [Real.one_le_exp (zero_le_one' ℝ)]
  have harg_ge1 : 1 ≤ 1 + ((N : ℝ) - 1) / (4 * Real.exp 1) :=
    le_add_of_nonneg_right (div_nonneg hN1_pos.le (by positivity))
  have hlog1 : Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (zero_lt_one.trans_le harg_ge1) (by linarith [div_le_self hN1_pos.le h4e])
  have hlog_inv : Real.log ((1 / 2 : ℝ)⁻¹) ≤ 1 := by
    rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]; linarith [Real.log_le_sub_one_of_pos two_pos]
  have hmid_nn : 0 ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) +
      2 * Real.log ((1 / 2 : ℝ)⁻¹) + 1 := by
    linarith [Real.log_nonneg harg_ge1, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ (1 / 2 : ℝ)⁻¹)]
  have hf2 := (Real.rpow_le_rpow hmid_nn (by linarith : 2 * Real.log (1 + ((N : ℝ) - 1) /
    (4 * Real.exp 1)) + 2 * Real.log ((1 / 2 : ℝ)⁻¹) + 1 ≤ 3 * (1 + Real.log (N : ℝ)))
    (by positivity : 0 ≤ 2 * α)).trans_eq (Real.mul_rpow (by norm_num) (by linarith))
  have hf3 : 2 * τ⁻¹ + 1 + 2 * (N : ℝ) / ((N : ℝ) - 1) * Real.log ((N : ℝ) - 1) ≤
      4 * Real.exp (τ⁻¹) * (1 + Real.log (N : ℝ)) := by
    have h2div : 2 * (N : ℝ) / ((N : ℝ) - 1) ≤ 4 := by
      rw [mul_div_assoc]
      linarith [(div_le_iff₀ hN1_pos).mpr (by linarith : (N : ℝ) ≤ 2 * ((N : ℝ) - 1))]
    have hmul_log := mul_le_mul h2div
      (Real.log_le_log hN1_pos (by linarith : (N : ℝ) - 1 ≤ (N : ℝ)))
      (Real.log_nonneg (by linarith)) (by norm_num)
    nlinarith [inv_pos.mpr hτ, Real.add_one_le_exp (τ⁻¹), Real.one_le_exp (inv_nonneg.mpr hτ.le)]
  rw [korobovRateConst_def]
  have hprod12 := (mul_le_mul hf1 hf2 (Real.rpow_nonneg hmid_nn _) (by positivity)).trans_eq
    (by rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num :
      (2 : ℝ) ^ (2 * α) * ((3 : ℝ) ^ (2 * α) * (1 + Real.log (N : ℝ)) ^ (2 * α)) =
        (6 : ℝ) ^ (2 * α) * (1 + Real.log (N : ℝ)) ^ (2 * α))
  refine (mul_le_mul hprod12 hf3 (add_nonneg (add_nonneg (by positivity) zero_le_one)
    (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))) (by positivity)).trans_eq ?_
  rw [show (6 : ℝ) ^ (2 * α) * (1 + Real.log (N : ℝ)) ^ (2 * α) *
      (4 * Real.exp (τ⁻¹) * (1 + Real.log (N : ℝ))) = 4 * (6 : ℝ) ^ (2 * α) * Real.exp (τ⁻¹) *
      ((1 + Real.log (N : ℝ)) ^ (2 * α) * (1 + Real.log (N : ℝ))) by ring,
    ← Real.rpow_add_one (by positivity : 1 + Real.log (N : ℝ) ≠ 0) (2 * α)]
private lemma prod_one_add_zeta_le_exp {d : ℕ} {α : ℝ} (hα : 1 / 2 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) :
    (∏ j : Fin d, (1 + 2 * γ j * realZeta (2 * α))) ≤
      Real.exp (realZeta (2 * α) * (2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α)))) := by
  have hz_pos : 0 < realZeta (2 * α) := realZeta_pos (by linarith)
  rw [show realZeta (2 * α) * (2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α))) =
      ∑ j : Fin d, 2 * (γ j) ^ (1 / (2 * α)) * realZeta (2 * α) by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j _ ↦ by have := (hγ j).1; positivity) fun j _ ↦ ?_
  have hrpow : γ j ≤ (γ j) ^ (1 / (2 * α)) := (Real.rpow_one (γ j)).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge (hγ j).1 (hγ j).2
      ((div_le_one (by linarith : (0 : ℝ) < 2 * α)).mpr (by linarith)))
  exact (by linarith [Real.add_one_le_exp (2 * γ j * realZeta (2 * α))] :
    1 + 2 * γ j * realZeta (2 * α) ≤ Real.exp (2 * γ j * realZeta (2 * α))).trans
    (Real.exp_le_exp.mpr (by nlinarith))
private lemma bad_event_term_le {d N R : ℕ} {α τ : ℝ} (hα : 1 / 2 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) (hN : 2 ≤ N) (hR : Odd R) (hτ : 0 < τ)
    (hN_c : korobovProdFactor τ α γ (N : ℝ) *
      Real.exp ((4 * τ⁻¹ + 4) / Real.exp (-(4 * α + 3))) + 1 ≤ (N : ℝ))
    (hR_lo : 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) +
      2 * Real.log ((1 / 2 : ℝ)⁻¹) - 1 ≤ (R : ℝ))
    (hR_hi : (R : ℝ) ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) +
      2 * Real.log ((1 / 2 : ℝ)⁻¹) + 1) :
    (1 / 2 : ℝ) * (4 * Real.exp 1 * (1 + τ) /
        (1 + τ * Real.log (korobovNStar N τ α γ))) ^ ⌈(R : ℝ) / 2⌉₊ *
        (1 + Real.sqrt ((N : ℝ) * ∏ j : Fin d, (1 + 2 * γ j * realZeta (2 * α)))) ^ 2 ≤
      2 * (16 * Real.exp 1) ^ (4 * α + 2) *
        Real.exp (realZeta (2 * α) * (2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α)))) /
        ((R * N : ℕ) : ℝ) ^ (2 * α) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_two.trans_le hN2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR.pos
  have hM_pos : (0 : ℝ) < ((R * N : ℕ) : ℝ) := by push_cast; positivity
  obtain ⟨hNstar, -, -, hq_le_c, -⟩ := less_than_c_of_exp_bound hτ (fun j ↦ (hγ j).1.le)
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith only [hα])⟩ hN_c
  set D := 1 + τ * Real.log (korobovNStar N τ α γ); set k := ⌈(R : ℝ) / 2⌉₊
  have hD_pos : 0 < D :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hτ.le (Real.log_nonneg hNstar))
  have hbase_le : 4 * Real.exp 1 * (1 + τ) / D ≤ Real.exp (-(4 * α + 2)) :=
    (((by ring : 4 * Real.exp 1 * (1 + τ) / D = Real.exp 1 * (4 * (1 + τ) / D)).trans_le
      (mul_le_mul_of_nonneg_left hq_le_c (Real.exp_pos 1).le))).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  have hN_div_le : (N : ℝ) / (8 * Real.exp 1) ≤ 1 + ((N : ℝ) - 1) / (4 * Real.exp 1) := by
    have hdiv := div_le_div_of_nonneg_right (by linarith only [hN2] : (N : ℝ) / 2 ≤ (N : ℝ) - 1)
      (by positivity : 0 ≤ 4 * Real.exp 1)
    rw [div_div, show (2 : ℝ) * (4 * Real.exp 1) = 8 * Real.exp 1 by ring] at hdiv; linarith [hdiv]
  have hlog_le_k : Real.log ((N : ℝ) / (8 * Real.exp 1)) ≤ (k : ℝ) := by
    rw [cast_ceil_div_two_of_odd hR]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ (1 / 2 : ℝ)⁻¹),
      Real.log_le_log (by positivity) hN_div_le]
  have hpow_le : (4 * Real.exp 1 * (1 + τ) / D) ^ k ≤
      (8 * Real.exp 1) ^ (4 * α + 2) * (N : ℝ) ^ (-(4 * α + 2)) := by
    refine (pow_le_pow_left₀ (by positivity) hbase_le k).trans ?_; rw [← Real.exp_nat_mul]
    refine (Real.exp_le_exp.mpr (by nlinarith only [hlog_le_k, hα] : (k : ℝ) * -(4 * α + 2) ≤
      Real.log ((N : ℝ) / (8 * Real.exp 1)) * -(4 * α + 2))).trans_eq ?_
    rw [← Real.rpow_def_of_pos (by positivity : 0 < (N : ℝ) / (8 * Real.exp 1)),
      Real.rpow_neg (by positivity), Real.div_rpow hN_pos.le (by positivity), inv_div,
      div_eq_mul_inv, ← Real.rpow_neg hN_pos.le]
  set P := ∏ j : Fin d, (1 + 2 * γ j * realZeta (2 * α))
  have hP_ge1 : 1 ≤ P := Finset.one_le_prod₀ fun j _ ↦ le_add_of_nonneg_right
    (by have := (hγ j).1; have := realZeta_pos (by linarith only [hα] : 1 < 2 * α); positivity)
  have hW_sq : (1 + Real.sqrt ((N : ℝ) * P)) ^ 2 ≤ 4 * (N : ℝ) * P :=
    (pow_le_pow_left₀ (by positivity) (by
      have := Real.one_le_sqrt.mpr (by nlinarith only [hN2, hP_ge1] : (1 : ℝ) ≤ (N : ℝ) * P)
      linarith only [this] : 1 + Real.sqrt ((N : ℝ) * P) ≤ 2 * Real.sqrt ((N : ℝ) * P))
      2).trans_eq (by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring)
  have hR_le_4N : (R : ℝ) ≤ 4 * (N : ℝ) := by
    have h4e : (1 : ℝ) ≤ 4 * Real.exp 1 := by linarith [Real.one_le_exp (zero_le_one' ℝ)]
    have hd := div_le_self (by linarith only [hN2] : 0 ≤ (N : ℝ) - 1) h4e
    have hlog1 : Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) ≤ (N : ℝ) - 1 :=
      (Real.log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg
        (by linarith only [hN2]) (by positivity))) (by linarith only [hd])).trans
        (Real.log_le_sub_one_of_pos hN_pos)
    have hlog2 : Real.log ((1 / 2 : ℝ)⁻¹) ≤ 1 := by
      rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]; linarith [Real.log_le_sub_one_of_pos two_pos]
    linarith only [hR_hi, hlog1, hlog2, hN2]
  have hN_rpow_le : (N : ℝ) ^ (-(4 * α + 2)) * (N : ℝ) ≤
      (2 : ℝ) ^ (4 * α + 2) / ((R * N : ℕ) : ℝ) ^ (2 * α) := by
    have hr := Real.rpow_le_rpow (by positivity)
      (by push_cast; nlinarith only [hR_le_4N, hN_pos] : ((R * N : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ 2)
      (by positivity : 0 ≤ 2 * α)
    rw [← Real.rpow_natCast (2 * (N : ℝ)) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (2 * α) = 4 * α by push_cast; ring,
      Real.mul_rpow two_pos.le hN_pos.le] at hr
    have h1 : (N : ℝ) ^ (-(4 * α + 2)) * (N : ℝ) = (N : ℝ) ^ (-(4 * α + 1)) := by
      rw [← Real.rpow_add_one hN_pos.ne']; congr 1; ring
    refine (h1 ▸ Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hN2)
      (by linarith only [hα] : -(4 * α + 1) ≤ -(4 * α))).trans ?_
    rw [Real.rpow_neg hN_pos.le, inv_eq_one_div,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hN_pos _) (Real.rpow_pos_of_pos hM_pos _), one_mul]
    exact hr.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hα])) (by positivity))
  have hstep1 := (mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by norm_num : (0 : ℝ) ≤ 1 / 2))
    hW_sq (sq_nonneg _) (by positivity)).trans_eq
    (by ring : (1 / 2 : ℝ) * ((8 * Real.exp 1) ^ (4 * α + 2) * (N : ℝ) ^ (-(4 * α + 2))) *
      (4 * (N : ℝ) * P) = 2 * (8 * Real.exp 1) ^ (4 * α + 2) * P *
        ((N : ℝ) ^ (-(4 * α + 2)) * (N : ℝ)))
  refine (hstep1.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (prod_one_add_zeta_le_exp hα hγ) (by positivity))
    hN_rpow_le (by positivity) (by positivity))).trans_eq ?_
  have h16 : (8 * Real.exp 1) ^ (4 * α + 2) * (2 : ℝ) ^ (4 * α + 2) =
      (16 * Real.exp 1) ^ (4 * α + 2) := by
    rw [← Real.mul_rpow (by positivity) two_pos.le]; congr 1; ring
  rw [show 2 * (8 * Real.exp 1) ^ (4 * α + 2) *
      Real.exp (realZeta (2 * α) * (2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α)))) *
      ((2 : ℝ) ^ (4 * α + 2) / ((R * N : ℕ) : ℝ) ^ (2 * α)) =
    2 * ((8 * Real.exp 1) ^ (4 * α + 2) * (2 : ℝ) ^ (4 * α + 2)) *
      Real.exp (realZeta (2 * α) * (2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α)))) /
      ((R * N : ℕ) : ℝ) ^ (2 * α) by ring, h16]
private lemma rpow_div_rpow_le_rate {N R : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R) {α ε ξ : ℝ}
    (hξ₀ : 0 ≤ ξ) (hξ : ξ ≤ 2 * ε) :
    (N : ℝ) ^ ξ / ((R * N : ℕ) : ℝ) ^ (2 * α) ≤ ((R * N : ℕ) : ℝ) ^ (-2 * α + 2 * ε) := by
  have hNM : (N : ℝ) ≤ ((R * N : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left N hR
  have hM1 : (1 : ℝ) ≤ ((R * N : ℕ) : ℝ) := (by exact_mod_cast hN : (1 : ℝ) ≤ N).trans hNM
  have h1 := div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hNM hξ₀)
    (by positivity : 0 ≤ ((R * N : ℕ) : ℝ) ^ (2 * α))
  rw [← Real.rpow_sub (zero_lt_one.trans_le hM1)] at h1
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith only [hξ]))
private lemma exists_prime_odd_above (M₀ : ℕ) (B : ℝ) :
    ∃ N R : ℕ, Nat.Prime N ∧ Odd R ∧ M₀ ≤ R * N ∧ B ≤ (N : ℝ) ∧
      (N : ℝ) ≤ max (2 * (M₀ : ℝ)) (2 * (max B 1 + 3)) ∧
      2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) +
        2 * Real.log ((1 / 2 : ℝ)⁻¹) - 1 ≤ (R : ℝ) ∧
      (R : ℝ) ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) +
        2 * Real.log ((1 / 2 : ℝ)⁻¹) + 1 := by
  let T := max B 1; let n₀ : ℕ := max M₀ (⌈T⌉₊ + 2)
  obtain ⟨N, hN, hn₀_lt, hN_le⟩ := Nat.exists_prime_lt_and_le_two_mul n₀ (by dsimp only [n₀]; omega)
  obtain ⟨R, hR, hR_lo, hR_hi, -⟩ :=
    exists_odd_repetitions_coro (δ := 1 / 2) hN.two_le ⟨by norm_num, by norm_num⟩
  have hT_le_N : T ≤ (N : ℝ) := by
    have hc : ((⌈T⌉₊ + 2 : ℕ) : ℝ) ≤ (N : ℝ) :=
      by exact_mod_cast (le_max_right M₀ _).trans hn₀_lt.le
    push_cast at hc; linarith [Nat.le_ceil T]
  have hcast : (N : ℝ) ≤ 2 * (n₀ : ℝ) := by exact_mod_cast hN_le
  have hceil : ((⌈T⌉₊ + 2 : ℕ) : ℝ) ≤ T + 3 := by
    push_cast; linarith [Nat.ceil_lt_add_one (le_max_of_le_right zero_le_one : 0 ≤ T)]
  rw [show (n₀ : ℝ) = max (M₀ : ℝ) ((⌈T⌉₊ + 2 : ℕ) : ℝ) by dsimp only [n₀]; push_cast; rfl,
    mul_max_of_nonneg _ _ zero_le_two] at hcast
  exact ⟨N, R, hN, hR, ((le_max_left _ _).trans hn₀_lt.le).trans (Nat.le_mul_of_pos_left N hR.pos),
    (le_max_left B 1).trans hT_le_N, hcast.trans (max_le_max le_rfl (by linarith)), hR_lo, hR_hi⟩
private lemma exp_cond_and_korobovNStar_ge_one {d N : ℕ} {α τ K_P η : ℝ}
    (hα : 1 / 2 < α) {γ : Fin d → ℝ} (hγ : ∀ j, 0 ≤ γ j) (hN : 1 ≤ N)
    (hτ : 0 < τ) (hK_P : 1 ≤ K_P) (hη_half : η ≤ 1 / 2)
    (hP_bound : korobovProdFactor τ α γ (N : ℝ) ≤ K_P * (N : ℝ) ^ η)
    (hN_A : (2 * K_P * Real.exp ((4 * τ⁻¹ + 4) / Real.exp (-(4 * α + 3)))) ^ 2 ≤ (N : ℝ)) :
    korobovProdFactor τ α γ (N : ℝ) *
        Real.exp ((4 * τ⁻¹ + 4) / Real.exp (-(4 * α + 3))) + 1 ≤ (N : ℝ) ∧
      korobovProdFactor τ α γ (N : ℝ) * Real.exp ((4 * τ⁻¹ + 4) / Real.exp (-1)) + 1 ≤ (N : ℝ) ∧
      1 ≤ korobovNStar N τ α γ := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
  have hP_pos := korobovProdFactor_pos (α := α) hτ.le hγ hN1
  set E_c := Real.exp ((4 * τ⁻¹ + 4) / Real.exp (-(4 * α + 3)))
  have hN_c : korobovProdFactor τ α γ (N : ℝ) * E_c + 1 ≤ (N : ℝ) := by
    have hη_sqrt : (N : ℝ) ^ η ≤ Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hN1 hη_half
    have hPE : korobovProdFactor τ α γ (N : ℝ) * E_c ≤ K_P * E_c * Real.sqrt (N : ℝ) :=
      ((mul_le_mul_of_nonneg_right hP_bound (Real.exp_pos _).le).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hη_sqrt (by positivity))
    have h2A : 2 * (K_P * E_c) ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le
      ((by ring : (2 * (K_P * E_c)) ^ 2 = (2 * K_P * E_c) ^ 2).trans_le hN_A)
    have hmul := (mul_le_mul_of_nonneg_right h2A (Real.sqrt_nonneg (N : ℝ))).trans_eq
      (Real.mul_self_sqrt hN_pos.le)
    have h1 : 1 ≤ K_P * E_c * Real.sqrt (N : ℝ) := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hK_P (Real.one_le_exp (by positivity)))
      (Real.one_le_sqrt.mpr hN1)
    exact ((add_le_add hPE h1).trans_eq (by ring)).trans hmul
  have hN_cond : korobovProdFactor τ α γ (N : ℝ) *
      Real.exp ((4 * τ⁻¹ + 4) / Real.exp (-1)) + 1 ≤ (N : ℝ) := by
    have hle1 : -(4 * α + 3) ≤ (-1 : ℝ) := neg_le_neg
      (le_trans (by norm_num) (add_le_add_left (mul_le_mul_of_nonneg_left hα.le (by norm_num)) 3))
    have hexp_le : Real.exp ((4 * τ⁻¹ + 4) / Real.exp (-1)) ≤ E_c :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _)
        (Real.exp_le_exp.mpr hle1))
    exact (add_le_add_left (mul_le_mul_of_nonneg_left hexp_le hP_pos.le) 1).trans hN_c
  exact ⟨hN_c, hN_cond, (less_than_c_of_exp_bound hτ hγ
    ⟨Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num)⟩ hN_cond).1⟩

private lemma master_randomized_sq_bound {d N R : ℕ} {α ε τ K_P η : ℝ}
    (hα : 1 / 2 < α) (hε : 0 < ε) {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1)
    (hN : Nat.Prime N) (hR : Odd R) (hτ : 0 < τ) (hK_P : 1 ≤ K_P)
    (hη₀ : 0 < η) (hη_half : η ≤ 1 / 2) (hη_eps : 2 * α * η ≤ ε / 2)
    (hP_bound : korobovProdFactor τ α γ (N : ℝ) ≤ K_P * (N : ℝ) ^ η)
    (hP_two : 2 ≤ korobovProdFactor τ α γ (N : ℝ))
    (hN_A : (2 * K_P * Real.exp ((4 * τ⁻¹ + 4) / Real.exp (-(4 * α + 3)))) ^ 2 ≤ (N : ℝ))
    (hR_lo : 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) +
      2 * Real.log ((1 / 2 : ℝ)⁻¹) - 1 ≤ (R : ℝ))
    (hR_hi : (R : ℝ) ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) +
      2 * Real.log ((1 / 2 : ℝ)⁻¹) + 1) :
    (randomizedApproxError α γ (medianLatticeMeasure R N d) (medianLatticeAlg N τ α γ)) ^ 2 ≤
      (4 * (6 : ℝ) ^ (2 * α) * (1 + (ε / (2 * α + 1))⁻¹) ^ (2 * α + 1) *
          Real.exp ((2 * α + 1) * τ⁻¹) * K_P ^ (2 * α) +
        2 * (16 * Real.exp 1) ^ (4 * α + 2) *
          Real.exp (realZeta (2 * α) * (2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α))))) *
        ((R * N : ℕ) : ℝ) ^ (-2 * α + 2 * ε) := by
  have hα0 : 0 < α := (by norm_num : (0 : ℝ) < 1 / 2).trans hα
  have hK_P_pos : 0 < K_P := zero_lt_one.trans_le hK_P
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN.one_le
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
  have hP_pos := korobovProdFactor_pos (α := α) hτ.le (fun j ↦ (hγ j).1.le) hN1
  obtain ⟨hN_c, hN_cond, -⟩ := exp_cond_and_korobovNStar_ge_one hα (fun j ↦ (hγ j).1.le)
    hN.one_le hτ hK_P hη_half hP_bound hN_A
  have hNstar₂ := korobovNStar_lt_half_of_two_le_mul hN.one_le
    ((one_mul (2 : ℝ)).symm.trans_le (mul_le_mul (Real.one_le_exp (inv_nonneg.mpr hτ.le)) hP_two
      zero_le_two (Real.exp_pos _).le))
  refine (randomizedApproxError_medianLatticeAlg_sq_le hα hγ hN hR hτ
    (by norm_num : (0 : ℝ) < 1 / 2) hNstar₂ hN_cond hR_lo hR_hi).trans ?_
  set C₁ := 4 * (6 : ℝ) ^ (2 * α) * (1 + (ε / (2 * α + 1))⁻¹) ^ (2 * α + 1)
  set K_good := C₁ * Real.exp ((2 * α + 1) * τ⁻¹) * K_P ^ (2 * α)
  set K_bad := 2 * (16 * Real.exp 1) ^ (4 * α + 2) *
    Real.exp (realZeta (2 * α) * (2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α))))
  have hgood : korobovRateConst N τ (1 / 2) α / ((R * N : ℕ) : ℝ) ^ (2 * α) *
      Real.exp (2 * α * τ⁻¹) * (korobovProdFactor τ α γ (N : ℝ)) ^ (2 * α) ≤
      K_good * ((R * N : ℕ) : ℝ) ^ (-2 * α + 2 * ε) := by
    have hrc' : korobovRateConst N τ (1 / 2) α ≤ C₁ * Real.exp (τ⁻¹) * (N : ℝ) ^ ε :=
      ((korobovRateConst_half_le hN.two_le hα0 hτ).trans
        (mul_le_mul_of_nonneg_left (one_add_log_rpow_le (by positivity) hε hN1)
          (by positivity))).trans_eq (by dsimp only [C₁]; ring)
    have hP_rpow := (Real.rpow_le_rpow hP_pos.le hP_bound (by positivity : 0 ≤ 2 * α)).trans_eq
      (by rw [Real.mul_rpow hK_P_pos.le (Real.rpow_nonneg hN_pos.le η),
        ← Real.rpow_mul hN_pos.le, mul_comm η (2 * α)])
    have hnum : korobovRateConst N τ (1 / 2) α * Real.exp (2 * α * τ⁻¹) *
        (korobovProdFactor τ α γ (N : ℝ)) ^ (2 * α) ≤ K_good * (N : ℝ) ^ (ε + 2 * α * η) := by
      refine (mul_le_mul (mul_le_mul_of_nonneg_right hrc' (Real.exp_pos (2 * α * τ⁻¹)).le) hP_rpow
        (Real.rpow_nonneg hP_pos.le _) (by positivity)).trans_eq ?_
      have hexp : Real.exp (τ⁻¹) * Real.exp (2 * α * τ⁻¹) = Real.exp ((2 * α + 1) * τ⁻¹) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [show C₁ * Real.exp (τ⁻¹) * (N : ℝ) ^ ε * Real.exp (2 * α * τ⁻¹) *
          (K_P ^ (2 * α) * (N : ℝ) ^ (2 * α * η)) =
        C₁ * (Real.exp (τ⁻¹) * Real.exp (2 * α * τ⁻¹)) * K_P ^ (2 * α) *
          ((N : ℝ) ^ ε * (N : ℝ) ^ (2 * α * η)) by ring, hexp, ← Real.rpow_add hN_pos]
    have hξ_le : ε + 2 * α * η ≤ 2 * ε :=
      (add_le_add_right hη_eps ε).trans ((by ring : ε + ε / 2 = 3 / 2 * ε).trans_le
        (mul_le_mul_of_nonneg_right (by norm_num) hε.le))
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    refine (div_le_div_of_nonneg_right hnum (by positivity)).trans ?_; rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (rpow_div_rpow_le_rate hN.one_le hR.pos (by positivity) hξ_le)
      (by positivity)
  have hbad : (1 / 2 : ℝ) * (4 * Real.exp 1 * (1 + τ) /
        (1 + τ * Real.log (korobovNStar N τ α γ))) ^ ⌈(R : ℝ) / 2⌉₊ *
        (1 + Real.sqrt ((N : ℝ) * ∏ j : Fin d, (1 + 2 * γ j * realZeta (2 * α)))) ^ 2 ≤
      K_bad * ((R * N : ℕ) : ℝ) ^ (-2 * α + 2 * ε) := by
    refine (bad_event_term_le hα hγ hN.two_le hR hτ hN_c hR_lo hR_hi).trans ?_
    have h0 := rpow_div_rpow_le_rate (α := α) hN.one_le hR.pos le_rfl (by positivity : 0 ≤ 2 * ε)
    rw [Real.rpow_zero] at h0
    have hm := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ K_bad); rwa [mul_one_div] at hm
  rw [add_mul]; exact add_le_add hgood hbad

/-- Fixed-dimension randomized `L_2`-approximation rate `O(M^{-α + ε})`: for any dimension `d`,
smoothness `1 / 2 < α`, weights `γ_j ∈ (0, 1]`, `τ > 0`, and `ε > 0`, there exists `C > 0` such
that arbitrarily large prime `N` and odd `R` achieve
`randomizedApproxError ≤ C * (R * N)^{-α + ε}`. -/
theorem exists_arbitrarily_large_randomizedApproxError_rate {d : ℕ} {α : ℝ} (hα : 1 / 2 < α)
    {γ : Fin d → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ C > 0, ∀ M₀ : ℕ, ∃ N R : ℕ, Nat.Prime N ∧ Odd R ∧ M₀ ≤ R * N ∧
      randomizedApproxError α γ (medianLatticeMeasure R N d) (medianLatticeAlg N τ α γ) ≤
        C * ((R * N : ℕ) : ℝ) ^ (-α + ε) := by
  have hα0 : 0 < α := (by norm_num : (0 : ℝ) < 1 / 2).trans hα
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, zero_lt_one, fun M₀ ↦ ?_⟩
    obtain ⟨N, hNM, hN_prime⟩ := Nat.exists_infinite_primes (max M₀ ⌈Real.exp (τ⁻¹) + 2⌉₊)
    have hNstar : 1 ≤ korobovNStar N τ α γ := by
      rw [one_le_korobovNStar_iff hN_prime.one_le hτ (fun j ↦ Fin.elim0 j)]
      have hge : (⌈Real.exp (τ⁻¹) + 2⌉₊ : ℝ) ≤ (N : ℝ) :=
        by exact_mod_cast (le_max_right _ _).trans hNM
      simp only [korobovProdFactor_def, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      linarith [Nat.le_ceil (Real.exp (τ⁻¹) + 2)]
    refine ⟨N, 1, hN_prime, odd_one, by simpa using (le_max_left _ _).trans hNM,
      randomizedApproxError_le_of_forall_sq_le (by positivity) fun f _ ↦ ?_⟩
    simp_rw [medianLatticeAlg_eq_toL2_of_dim_zero hα0 hN_prime.one_le zero_lt_one hNstar _ f,
      sub_self, norm_zero, zero_pow two_ne_zero]; rw [integral_zero]; positivity
  · let η : ℝ := min (1 / 2) (ε / (4 * α))
    have hη₀ : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
    have hη_eps : 2 * α * η ≤ ε / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (by positivity)).trans_eq (by field_simp [hα0.ne']; ring)
    let K_P : ℝ := ((3 + 2 * τ) * (1 + (η / (d : ℝ))⁻¹)) ^ d
    have hK_P_ge1 : 1 ≤ K_P := one_le_pow₀ <| by
      nlinarith [le_add_of_nonneg_right (a := (1 : ℝ)) (by positivity : 0 ≤ (η / (d : ℝ))⁻¹)]
    let C_sq : ℝ := 4 * (6 : ℝ) ^ (2 * α) * (1 + (ε / (2 * α + 1))⁻¹) ^ (2 * α + 1) *
        Real.exp ((2 * α + 1) * τ⁻¹) * K_P ^ (2 * α) + 2 * (16 * Real.exp 1) ^ (4 * α + 2) *
        Real.exp (realZeta (2 * α) * (2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α))))
    have hC_sq_pos : 0 < C_sq := by
      have : 0 < K_P := zero_lt_one.trans_le hK_P_ge1; dsimp only [C_sq]; positivity
    refine ⟨Real.sqrt C_sq, Real.sqrt_pos.mpr hC_sq_pos, fun M₀ ↦ ?_⟩
    let E_c : ℝ := Real.exp ((4 * τ⁻¹ + 4) / Real.exp (-(4 * α + 3)))
    let B_dim : ℝ := Real.exp (1 / (2 * (γ ⟨0, hd⟩) ^ (1 / (2 * α)) * τ))
    obtain ⟨N, R, hN_prime, hR_odd, hM_ge, hN_ge_max, -, hR_lo, hR_hi⟩ :=
      exists_prime_odd_above M₀ (max ((2 * K_P * E_c) ^ 2) B_dim)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_prime.one_le
    have hP_bound : korobovProdFactor τ α γ (N : ℝ) ≤ K_P * (N : ℝ) ^ η := by
      have hP_log : korobovProdFactor τ α γ (N : ℝ) ≤
          (3 + 2 * τ) ^ d * (1 + Real.log (N : ℝ)) ^ d := by
        rw [korobovProdFactor_def]
        refine (Finset.prod_le_prod₀ (g := fun _ ↦ (3 + 2 * τ) * (1 + Real.log (N : ℝ)))
            (fun j _ ↦ ?_) fun j _ ↦ ?_).trans_eq ?_
        · have := Real.rpow_nonneg (hγ j).1.le (1 / (2 * α))
          have := Real.log_nonneg hN1; positivity
        · have hγ1 := Real.rpow_le_one (hγ j).1.le (hγ j).2 (by positivity : 0 ≤ 1 / (2 * α))
          have hln := Real.log_nonneg hN1
          have h1l : 0 ≤ 1 + τ * Real.log (N : ℝ) := by nlinarith only [hτ, hln]
          have hm := mul_le_of_le_one_left h1l hγ1; nlinarith only [hm, hτ, hln]
        · rw [Finset.prod_const, Finset.card_fin, mul_pow]
      have hlog_η := one_add_log_rpow_le (p := (d : ℝ)) (by exact_mod_cast hd) hη₀ hN1
      rw [Real.rpow_natCast, Real.rpow_natCast] at hlog_η
      exact (hP_log.trans (mul_le_mul_of_nonneg_left hlog_η (by positivity))).trans_eq
        (by dsimp only [K_P]; rw [mul_pow]; ring)
    have hP_two : 2 ≤ korobovProdFactor τ α γ (N : ℝ) := by
      have hlog_ge : 1 / (2 * (γ ⟨0, hd⟩) ^ (1 / (2 * α)) * τ) ≤ Real.log (N : ℝ) := by
        simpa [B_dim] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hN_ge_max)
      have hb_pos : 0 < 2 * (γ ⟨0, hd⟩) ^ (1 / (2 * α)) :=
        mul_pos two_pos (Real.rpow_pos_of_pos (hγ ⟨0, hd⟩).1 _)
      have hsingle := Finset.single_le_sum
        (f := fun j : Fin d ↦ 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ * Real.log (N : ℝ)))
        (fun j _ ↦ mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (hγ j).1.le _))
          (by linarith [mul_nonneg hτ.le (Real.log_nonneg hN1)])) (Finset.mem_univ ⟨0, hd⟩)
      linarith [(div_le_iff₀ (mul_pos hb_pos hτ)).mp hlog_ge,
        one_add_sum_le_korobovProdFactor (α := α) hτ.le (fun j ↦ (hγ j).1.le) hN1]
    have hM_pos : (0 : ℝ) < ((R * N : ℕ) : ℝ) :=
      by exact_mod_cast Nat.mul_pos hR_odd.pos hN_prime.pos
    refine ⟨N, R, hN_prime, hR_odd, hM_ge, le_of_sq_le_sq ?_ (by positivity)⟩
    rw [mul_pow, Real.sq_sqrt hC_sq_pos.le,
      ← Real.rpow_natCast (((R * N : ℕ) : ℝ) ^ (-α + ε)) 2, ← Real.rpow_mul hM_pos.le,
      show (-α + ε) * ((2 : ℕ) : ℝ) = -2 * α + 2 * ε by push_cast; ring]
    exact master_randomized_sq_bound hα hε hγ hN_prime hR_odd hτ hK_P_ge1 hη₀
      (min_le_left _ _) hη_eps hP_bound hP_two ((le_max_left _ _).trans hN_ge_max) hR_lo hR_hi
private lemma exists_prime_odd_tractability_bound {α ε : ℝ} (hα : 1 / 2 < α) (hε : 0 < ε)
    (G_bar : ℝ) (M₀ : ℕ) :
    let η := min (1 / 2 : ℝ) (ε / (4 * α)); let c := Real.exp (-(4 * α + 3))
    let κ := 4 * η⁻¹ / c + 1; let Λ := max ((2 * α + 1) * η⁻¹ + 2 * α) (realZeta (2 * α))
    let C₀ := 4 * (6 : ℝ) ^ (2 * α) * (1 + (ε / (2 * α + 1))⁻¹) ^ (2 * α + 1) +
      2 * (16 * Real.exp 1) ^ (4 * α + 2)
    ∃ N R : ℕ, Nat.Prime N ∧ Odd R ∧ M₀ ≤ R * N ∧
      (N : ℝ) ≤ max (2 * (M₀ : ℝ))
        (2 * (max (4 * Real.exp (2 * κ * G_bar + 8 / c)) (Real.exp (η⁻¹)) + 3)) ∧
      (R : ℝ) ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log 2 + 1 ∧
      ∀ (d : ℕ), 1 ≤ d → ∀ (γ : Fin d → ℝ), (∀ j, γ j ∈ Ioc 0 1) →
        2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α)) ≤ G_bar →
        1 ≤ korobovNStar N (η / (2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α)))) α γ ∧
        randomizedApproxError α γ (medianLatticeMeasure R N d)
          (medianLatticeAlg N (η / (2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α)))) α γ) ≤
          Real.sqrt C₀ * Real.exp (Λ / 2 * G_bar) * ((R * N : ℕ) : ℝ) ^ (-α + ε) := by
  have hα0 : 0 < α := (by norm_num : (0 : ℝ) < 1 / 2).trans hα
  set η : ℝ := min (1 / 2) (ε / (4 * α)); set c : ℝ := Real.exp (-(4 * α + 3))
  set κ : ℝ := 4 * η⁻¹ / c + 1; set Λ := max ((2 * α + 1) * η⁻¹ + 2 * α) (realZeta (2 * α))
  set C₁ : ℝ := 4 * (6 : ℝ) ^ (2 * α) * (1 + (ε / (2 * α + 1))⁻¹) ^ (2 * α + 1)
  set C₂ : ℝ := 2 * (16 * Real.exp 1) ^ (4 * α + 2)
  have hη₀ : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hκ_pos : 0 < κ := by positivity
  have hΛ_pos : 0 < Λ := lt_max_of_lt_right (realZeta_pos (by linarith only [hα]))
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hC₀_pos : 0 < C₁ + C₂ := by positivity
  let T : ℝ := max (4 * Real.exp (2 * κ * G_bar + 8 / c)) (Real.exp (η⁻¹))
  have hT_ge1 : 1 ≤ T := (Real.one_le_exp (inv_nonneg.mpr hη₀.le)).trans (le_max_right _ _)
  obtain ⟨N, R, hN, hR, hM_ge, hT_le_N, hN_up, hR_lo, hR_hi⟩ := exists_prime_odd_above M₀ T
  rw [max_eq_left hT_ge1] at hN_up
  refine ⟨N, R, hN, hR, hM_ge, hN_up,
    (by have h := hR_hi; rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h; exact h),
    fun d hd γ hγ hG_le ↦ ?_⟩
  set G_d : ℝ := 2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α)); set τ_d : ℝ := η / G_d
  have hG_pos : 0 < G_d := mul_pos two_pos <| Finset.sum_pos
    (fun j _ ↦ Real.rpow_pos_of_pos (hγ j).1 _) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hτ_pos : 0 < τ_d := div_pos hη₀ hG_pos
  have hτ_inv : τ_d⁻¹ = η⁻¹ * G_d := by dsimp only [τ_d]; rw [inv_div, div_eq_inv_mul]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN.one_le
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
  have hM_pos : (0 : ℝ) < ((R * N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hR.pos hN.pos
  have hη_eps : 2 * α * η ≤ ε / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (by positivity)).trans_eq (by field_simp [hα0.ne']; ring)
  have hsum_eq : (∑ j : Fin d, 2 * (γ j) ^ (1 / (2 * α)) * (1 + τ_d * Real.log (N : ℝ))) =
      G_d + η * Real.log (N : ℝ) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    change G_d * (1 + (η / G_d) * Real.log (N : ℝ)) = _; field_simp [hG_pos.ne']
  have hP_bound : korobovProdFactor τ_d α γ (N : ℝ) ≤ Real.exp G_d * (N : ℝ) ^ η :=
    (korobovProdFactor_le_exp_sum hτ_pos.le (fun j ↦ (hγ j).1.le) hN1).trans_eq
      (by rw [hsum_eq, Real.exp_add, Real.rpow_def_of_pos hN_pos, mul_comm (Real.log (N : ℝ)) η])
  have hP_two : 2 ≤ korobovProdFactor τ_d α γ (N : ℝ) := by
    have hlog_ge : η⁻¹ ≤ Real.log (N : ℝ) :=
      by simpa using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hT_le_N)
    have hmul := (mul_inv_cancel₀ hη₀.ne').symm.trans_le (mul_le_mul_of_nonneg_left hlog_ge hη₀.le)
    linarith [one_add_sum_le_korobovProdFactor (α := α) hτ_pos.le (fun j ↦ (hγ j).1.le) hN1]
  have hN_A : (2 * Real.exp G_d * Real.exp ((4 * τ_d⁻¹ + 4) / c)) ^ 2 ≤ (N : ℝ) := by
    have hκG := mul_le_mul_of_nonneg_left hG_le hκ_pos.le
    have hsq_eq : (2 * Real.exp G_d * Real.exp ((4 * τ_d⁻¹ + 4) / c)) ^ 2 =
        4 * Real.exp (2 * (κ * G_d) + 8 / c) := by
      rw [mul_assoc, ← Real.exp_add, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, sq,
        ← Real.exp_add, hτ_inv]; congr 2; dsimp only [κ]; ring
    have hexp_le := Real.exp_le_exp.mpr (by linarith only [hκG] :
      2 * (κ * G_d) + 8 / c ≤ 2 * κ * G_bar + 8 / c)
    exact (hsq_eq.trans_le (mul_le_mul_of_nonneg_left hexp_le (by norm_num))).trans
      ((le_max_left _ _).trans hT_le_N)
  have hNstar := (exp_cond_and_korobovNStar_ge_one hα (fun j ↦ (hγ j).1.le) hN.one_le hτ_pos
    (Real.one_le_exp hG_pos.le) (min_le_left _ _) hP_bound hN_A).2.2
  refine ⟨hNstar, ?_⟩
  have hsq := master_randomized_sq_bound hα hε hγ hN hR hτ_pos (Real.one_le_exp hG_pos.le) hη₀
    (min_le_left _ _) hη_eps hP_bound hP_two hN_A hR_lo hR_hi
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hC₀_pos.le, sq (Real.exp _), ← Real.exp_add,
    show Λ / 2 * G_bar + Λ / 2 * G_bar = Λ * G_bar by ring,
    ← Real.rpow_natCast (((R * N : ℕ) : ℝ) ^ (-α + ε)) 2, ← Real.rpow_mul hM_pos.le,
    show (-α + ε) * ((2 : ℕ) : ℝ) = -2 * α + 2 * ε by push_cast; ring]
  refine hsq.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hexp1 : Real.exp ((2 * α + 1) * τ_d⁻¹) * (Real.exp G_d) ^ (2 * α) ≤
      Real.exp (Λ * G_bar) := by
    rw [← Real.exp_mul, mul_comm G_d (2 * α), ← Real.exp_add, hτ_inv]
    exact Real.exp_le_exp.mpr (((by ring : (2 * α + 1) * (η⁻¹ * G_d) + 2 * α * G_d =
      ((2 * α + 1) * η⁻¹ + 2 * α) * G_d).trans_le
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hG_pos.le)).trans
      (mul_le_mul_of_nonneg_left hG_le hΛ_pos.le))
  have hexp2 : Real.exp (realZeta (2 * α) * G_d) ≤ Real.exp (Λ * G_bar) :=
    Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_right _ _) hG_pos.le).trans
      (mul_le_mul_of_nonneg_left hG_le hΛ_pos.le))
  have h1 : C₁ * Real.exp ((2 * α + 1) * τ_d⁻¹) * (Real.exp G_d) ^ (2 * α) ≤
      C₁ * Real.exp (Λ * G_bar) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp1 hC₁_nn
  exact (add_le_add h1 (mul_le_mul_of_nonneg_left hexp2 hC₂_nn)).trans_eq (by ring)

/-- Dimension-independent randomized `L_2`-approximation rate `O(M^{-α + ε})` under
`∑_{j = 0}^∞ γ_j^{1 / (2α)} < ∞`: there exists `C > 0` independent of `d` such that for every
`M₀ : ℕ` there exist prime `N` and odd `R` (both independent of `d`) with `M₀ ≤ R * N` achieving
the bound uniformly across all dimensions `d ≥ 1`. -/
theorem exists_dimIndependent_randomizedApproxError_rate {α : ℝ} (hα : 1 / 2 < α)
    {γ : ℕ → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1) (hsum : Summable fun j : ℕ ↦ (γ j) ^ (1 / (2 * α)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ M₀ : ℕ, ∃ N R : ℕ, Nat.Prime N ∧ Odd R ∧ M₀ ≤ R * N ∧ ∀ d : ℕ, 1 ≤ d →
      randomizedApproxError α (fun j : Fin d ↦ γ j) (medianLatticeMeasure R N d)
        (medianLatticeAlg N (min (1 / 2) (ε / (4 * α)) / (2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α))))
          α (fun j : Fin d ↦ γ j)) ≤ C * ((R * N : ℕ) : ℝ) ^ (-α + ε) := by
  let G_inf : ℝ := 2 * ∑' j : ℕ, (γ j) ^ (1 / (2 * α))
  let Λ : ℝ := max ((2 * α + 1) * (min (1 / 2) (ε / (4 * α)))⁻¹ + 2 * α) (realZeta (2 * α))
  let C₀ : ℝ := 4 * (6 : ℝ) ^ (2 * α) * (1 + (ε / (2 * α + 1))⁻¹) ^ (2 * α + 1) +
    2 * (16 * Real.exp 1) ^ (4 * α + 2)
  refine ⟨Real.sqrt C₀ * Real.exp (Λ / 2 * G_inf),
    mul_pos (Real.sqrt_pos.mpr (by dsimp only [C₀]; positivity)) (Real.exp_pos _), fun M₀ ↦ ?_⟩
  obtain ⟨N, R, hN, hR, hM, -, -, hbound⟩ := exists_prime_odd_tractability_bound hα hε G_inf M₀
  refine ⟨N, R, hN, hR, hM, fun d hd ↦ (hbound d hd (fun j ↦ γ j) (fun j ↦ hγ j) ?_).2⟩
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (γ j) ^ (1 / (2 * α))) d]
  exact mul_le_mul_of_nonneg_left
    (hsum.sum_le_tsum (Finset.range d) fun j _ ↦ Real.rpow_nonneg (hγ j).1.le _) zero_le_two
private lemma exists_log_dim_bound_of_limsup_lt_top {α : ℝ} (hα : 1 / 2 < α)
    {γ : ℕ → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1)
    (hlim : Filter.limsup (fun d : ℕ ↦
      (((∑ j ∈ Finset.range d, (γ j) ^ (1 / (2 * α))) / Real.log (d : ℝ) : ℝ) : EReal))
      Filter.atTop < ⊤) :
    ∃ K₀ > (0 : ℝ), ∃ K₁ > (0 : ℝ), ∀ d : ℕ, 1 ≤ d →
      2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α)) ≤ K₀ + K₁ * Real.log (d : ℝ) := by
  let u : ℕ → EReal := fun d ↦
    (((∑ j ∈ Finset.range d, (γ j) ^ (1 / (2 * α))) / Real.log (d : ℝ) : ℝ) : EReal)
  obtain ⟨B, hB_pos, hL_lt_B⟩ : ∃ B > (0 : ℝ), Filter.limsup u Filter.atTop < (B : EReal) := by
    induction h : Filter.limsup u Filter.atTop using EReal.rec with
    | bot => exact ⟨1, zero_lt_one, EReal.bot_lt_coe 1⟩
    | coe r =>
      exact ⟨max r 0 + 1, by positivity, EReal.coe_lt_coe_iff.mpr (by linarith [le_max_left r 0])⟩
    | top => exact absurd (h ▸ hlim) (lt_irrefl ⊤)
  obtain ⟨d₀, hd₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hL_lt_B)
  let d₁ : ℕ := max d₀ 2
  refine ⟨2 * (d₁ : ℝ), by dsimp only [d₁]; positivity, 2 * B, by positivity, fun d hd ↦ ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (γ j) ^ (1 / (2 * α))) d]
  have hd1_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rcases lt_or_ge d d₁ with hlt | hge
  · have hsum_le : (∑ j ∈ Finset.range d, (γ j) ^ (1 / (2 * α))) ≤ (d : ℝ) :=
      (Finset.sum_le_sum fun j _ ↦
        Real.rpow_le_one (hγ j).1.le (hγ j).2 (by positivity)).trans_eq (by simp)
    have hd_lt : (d : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hlt.le
    nlinarith [Real.log_nonneg hd1_real]
  · have hd_ge2 : 2 ≤ d := (le_max_right d₀ 2).trans hge
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have hu_lt : (∑ j ∈ Finset.range d, (γ j) ^ (1 / (2 * α))) / Real.log (d : ℝ) < B :=
      EReal.coe_lt_coe_iff.mp (hd₀ d ((le_max_left d₀ 2).trans hge))
    linarith [(div_lt_iff₀ hlog_pos).mp hu_lt, show 0 ≤ 2 * (d₁ : ℝ) by positivity]
private lemma exists_polyDim_aux {α : ℝ} (hα : 1 / 2 < α) {γ : ℕ → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1)
    (hlim : Filter.limsup (fun d : ℕ ↦
      (((∑ j ∈ Finset.range d, (γ j) ^ (1 / (2 * α))) / Real.log (d : ℝ) : ℝ) : EReal))
      Filter.atTop < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∃ q > (0 : ℝ), ∃ C_N > (0 : ℝ), ∃ p > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ M₀ : ℕ,
      ∃ N R : ℕ, Nat.Prime N ∧ Odd R ∧ M₀ ≤ R * N ∧
        (N : ℝ) ≤ max (2 * (M₀ : ℝ)) (C_N * (d : ℝ) ^ p) ∧
        1 ≤ korobovNStar N
          (min (1 / 2) (ε / (4 * α)) / (2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α))))
          α (fun j : Fin d ↦ γ j) ∧
        (R : ℝ) ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log 2 + 1 ∧
        randomizedApproxError α (fun j : Fin d ↦ γ j) (medianLatticeMeasure R N d)
          (medianLatticeAlg N
            (min (1 / 2) (ε / (4 * α)) / (2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α))))
            α (fun j : Fin d ↦ γ j)) ≤ C * (d : ℝ) ^ q * ((R * N : ℕ) : ℝ) ^ (-α + ε) := by
  obtain ⟨K₀, -, K₁, hK₁, hG_bound⟩ := exists_log_dim_bound_of_limsup_lt_top hα hγ hlim
  let η : ℝ := min (1 / 2) (ε / (4 * α))
  let c : ℝ := Real.exp (-(4 * α + 3)); let κ : ℝ := 4 * η⁻¹ / c + 1
  let Λ : ℝ := max ((2 * α + 1) * η⁻¹ + 2 * α) (realZeta (2 * α))
  let C₀ : ℝ := 4 * (6 : ℝ) ^ (2 * α) * (1 + (ε / (2 * α + 1))⁻¹) ^ (2 * α + 1) +
    2 * (16 * Real.exp 1) ^ (4 * α + 2)
  let q : ℝ := Λ / 2 * K₁; let p : ℝ := 2 * κ * K₁
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  let C_A : ℝ := 4 * Real.exp (2 * κ * K₀ + 8 / c)
  let C_N : ℝ := 2 * (max C_A (Real.exp (η⁻¹)) + 3)
  refine ⟨Real.sqrt C₀ * Real.exp (Λ / 2 * K₀),
    mul_pos (Real.sqrt_pos.mpr (by dsimp only [C₀]; positivity)) (Real.exp_pos _), q,
    by dsimp only [q]; positivity, C_N, by dsimp only [C_N, C_A]; positivity, p, hp_pos,
    fun d hd M₀ ↦ ?_⟩
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans_le hd1
  obtain ⟨N, R, hN, hR, hM, hN_up, hR_hi, hbound⟩ :=
    exists_prime_odd_tractability_bound hα hε (K₀ + K₁ * Real.log (d : ℝ)) M₀
  have hN_poly : (N : ℝ) ≤ max (2 * (M₀ : ℝ)) (C_N * (d : ℝ) ^ p) := by
    have h1 : 4 * Real.exp (2 * κ * (K₀ + K₁ * Real.log (d : ℝ)) + 8 / c) = C_A * (d : ℝ) ^ p := by
      dsimp only [C_A, p]
      rw [show 2 * κ * (K₀ + K₁ * Real.log (d : ℝ)) + 8 / c =
        (2 * κ * K₀ + 8 / c) + Real.log (d : ℝ) * (2 * κ * K₁) by ring,
        Real.exp_add, ← Real.rpow_def_of_pos hd_pos]; ring
    have hdp_ge1 : 1 ≤ (d : ℝ) ^ p := Real.one_le_rpow hd1 hp_pos.le
    have hmax_le : max (C_A * (d : ℝ) ^ p) (Real.exp (η⁻¹)) ≤
        max C_A (Real.exp (η⁻¹)) * (d : ℝ) ^ p :=
      max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        ((le_mul_of_one_le_right (Real.exp_pos _).le hdp_ge1).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    rw [h1] at hN_up; exact hN_up.trans (max_le_max le_rfl (by dsimp only [C_N]; nlinarith))
  obtain ⟨hNstar, herr⟩ := hbound d hd (fun j ↦ γ j) (fun j ↦ hγ j) (hG_bound d hd)
  refine ⟨N, R, hN, hR, hM, hN_poly, hNstar, hR_hi, herr.trans_eq ?_⟩
  rw [mul_add, Real.exp_add, show Λ / 2 * (K₁ * Real.log (d : ℝ)) = Real.log (d : ℝ) * q by
    dsimp only [q]; ring, ← Real.rpow_def_of_pos hd_pos]; dsimp only [C₀, Λ, η]; ring

/-- Polynomial-in-dimension randomized `L_2`-approximation rate `O(d^q M^{-α + ε})` under
`limsup_{d → ∞} (∑_{j < d} γ_j^{1 / (2α)}) / log d < ∞`, for arbitrarily large evaluation budgets
`M = R * N ≥ M₀`. -/
theorem exists_polyDim_randomizedApproxError_rate {α : ℝ} (hα : 1 / 2 < α)
    {γ : ℕ → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1)
    (hlim : Filter.limsup (fun d : ℕ ↦
      (((∑ j ∈ Finset.range d, (γ j) ^ (1 / (2 * α))) / Real.log (d : ℝ) : ℝ) : EReal))
      Filter.atTop < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∃ q > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ M₀ : ℕ,
      ∃ N R : ℕ, Nat.Prime N ∧ Odd R ∧ M₀ ≤ R * N ∧
        randomizedApproxError α (fun j : Fin d ↦ γ j) (medianLatticeMeasure R N d)
          (medianLatticeAlg N (min (1 / 2) (ε / (4 * α)) / (2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α))))
            α (fun j : Fin d ↦ γ j)) ≤ C * (d : ℝ) ^ q * ((R * N : ℕ) : ℝ) ^ (-α + ε) := by
  obtain ⟨C, hC, q, hq, _, _, _, _, haux⟩ := exists_polyDim_aux hα hγ hlim hε
  refine ⟨C, hC, q, hq, fun d hd M₀ ↦ ?_⟩
  obtain ⟨N, R, hN, hR, hM, -, -, -, herr⟩ := haux d hd M₀; exact ⟨N, R, hN, hR, hM, herr⟩

/-- Polynomial-in-dimension randomized `L_2`-approximation rate `O(d^q M^{-α + ε})` for
arbitrarily large evaluation budgets `M = R * N ≥ M₀` with prime lattice size
`N ≤ max (2 * M₀) (C_N * d^p)`, `1 ≤ N_*`, and logarithmic repetition bound on `R`. -/
theorem exists_polyDim_bounded_prime_randomizedApproxError_rate {α : ℝ} (hα : 1 / 2 < α)
    {γ : ℕ → ℝ} (hγ : ∀ j, γ j ∈ Ioc 0 1)
    (hlim : Filter.limsup (fun d : ℕ ↦
      (((∑ j ∈ Finset.range d, (γ j) ^ (1 / (2 * α))) / Real.log (d : ℝ) : ℝ) : EReal))
      Filter.atTop < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∃ q > (0 : ℝ), ∃ C_N > (0 : ℝ), ∃ p > (0 : ℝ), ∀ d : ℕ, 1 ≤ d → ∀ M₀ : ℕ,
      ∃ N R : ℕ, Nat.Prime N ∧ Odd R ∧ M₀ ≤ R * N ∧
        (N : ℝ) ≤ max (2 * (M₀ : ℝ)) (C_N * (d : ℝ) ^ p) ∧
        1 ≤ korobovNStar N
          (min (1 / 2) (ε / (4 * α)) / (2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α))))
          α (fun j : Fin d ↦ γ j) ∧
        (R : ℝ) ≤ 2 * Real.log (1 + ((N : ℝ) - 1) / (4 * Real.exp 1)) + 2 * Real.log 2 + 1 ∧
        randomizedApproxError α (fun j : Fin d ↦ γ j) (medianLatticeMeasure R N d)
          (medianLatticeAlg N
            (min (1 / 2) (ε / (4 * α)) / (2 * ∑ j : Fin d, (γ j) ^ (1 / (2 * α))))
            α (fun j : Fin d ↦ γ j)) ≤ C * (d : ℝ) ^ q * ((R * N : ℕ) : ℝ) ^ (-α + ε) :=
  exists_polyDim_aux hα hγ hlim hε

end Papers.arxiv_2501_15331

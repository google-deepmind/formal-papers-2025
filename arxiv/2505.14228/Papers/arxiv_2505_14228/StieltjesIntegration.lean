module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramūnas Garunkštis, Athanasios Sourmelidis,
   Jörn Steuding, "The Lindelöf Hypothesis for Zeta Zero Ordinates", arXiv:2505.14228 (v1),
   https://arxiv.org/abs/2505.14228, DOI: https://doi.org/10.1007/s11139-025-01208-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2505_14228.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.TuringRH

/-!
# Stieltjes Integration Asymptotics and Unconditional Ranges of $\mathrm{LH}(\gamma)$

This module formalizes the discrete Stieltjes summation-by-parts identities, unconditional
asymptotic approximations via the Riemann–von Mangoldt formula, boundary counterexamples for
$\tau = 0$ and $x = 1$, unconditional validity of $\mathrm{LH}(\gamma)$ in the short range
$2 \le x \le |\tau|^\varepsilon$ and polynomial range $\tau^2 \le x \le |\tau|^B$, reduction of
$\mathrm{LH}(\gamma)$ to $2 \le x \le \tau^2$, and the unconditional $A = 1/2$ convexity bound
(`arXiv:2505.14228v1`, Sections 1 and 2).

## Main declarations

* `Papers.arxiv_2505_14228.zetaZeroOrdExpSum_eq_zetaZeroCount_sub_integral`: discrete
  summation-by-parts identity for `zetaZeroOrdExpSum` on $x \ge 2$.
* `Papers.arxiv_2505_14228.abs_rvmRemainder_le_of_two_le`,
  `Papers.arxiv_2505_14228.abs_rvmRemainder_le_of_one_le`,
  `Papers.arxiv_2505_14228.norm_zetaZeroOrdError_le_mul_x_log`: uniform logarithmic bounds on
  `rvmRemainder` and trivial `O(x log x)` bound on `zetaZeroOrdError`.
* `Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdExpSum_sub_mainTerm_le_of_two_le`,
  `Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdExpSum_sub_mainTerm_le_global`,
  `Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdExpSum_sub_mainTerm_le`,
  `Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdExpSum_sub_mainTerm_le_of_one_le_abs`:
  unconditional Stieltjes-integration asymptotics across global and restricted $(x, \tau)$-regimes.
* `Papers.arxiv_2505_14228.zetaZeroOrdExpSum_sub_mainTerm_ne_zero_at_two_zero`,
  `Papers.arxiv_2505_14228.zetaZeroOrdExpSum_sub_mainTerm_ne_zero_at_one_one`,
  `Papers.arxiv_2505_14228.not_exists_const_zetaZeroOrdExpSum_sub_mainTerm_le_all`,
  `Papers.arxiv_2505_14228.not_exists_const_zetaZeroOrdExpSum_sub_mainTerm_le_two_le`,
  `Papers.arxiv_2505_14228.not_exists_const_zetaZeroOrdExpSum_sub_mainTerm_le_pos_x_one_le_tau`:
  pointwise evaluations at $(2, 0)$ and $(1, 1)$ showing that $O(|\tau|(\log x)^2)$ requires
  bounding $|\tau|$ away from $0$ and $x$ away from $1$.
* `Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdError_le_of_le_rpow`,
  `Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdError_le_of_sq_le`,
  `Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdError_le_of_sq_le_rpow`,
  `Papers.arxiv_2505_14228.zetaZeroOrdinateLindelofHypothesis_iff_le_sq`,
  `Papers.arxiv_2505_14228.zetaZeroOrdinateLindelofHypothesis_iff_per_exponent`,
  `Papers.arxiv_2505_14228.exists_norm_zetaZeroOrdError_le_half_add`: unconditional validity of
  $\mathrm{LH}(\gamma)$ on $2 \le x \le |\tau|^\varepsilon$ and $\tau^2 \le x \le |\tau|^B$,
  reduction to $2 \le x \le \tau^2$, and the unconditional $A = 1/2$ convexity bound.

## Source correspondence

- `arXiv_version.tex`, Sections 1 and 2 (`arXiv:2505.14228v1`):
  - Line 80 (trivial range $2 \le x \le |\tau|^\varepsilon$):
    `exists_norm_zetaZeroOrdError_le_of_le_rpow`.
  - Theorem 1 (lines 99–104) and Section 2 (Eqs. (6)–(8), lines 189–228):
    `zetaZeroOrdExpSum_eq_zetaZeroCount_sub_integral`,
    `exists_norm_zetaZeroOrdExpSum_sub_mainTerm_le_of_two_le`,
    `exists_norm_zetaZeroOrdExpSum_sub_mainTerm_le_global`,
    `exists_norm_zetaZeroOrdExpSum_sub_mainTerm_le`,
    `exists_norm_zetaZeroOrdExpSum_sub_mainTerm_le_of_one_le_abs`.
  - Line 106 (unconditional validity for $\tau^2 \le x \le |\tau|^B$) and line 165 (reduction to
    $2 \le x \le \tau^2$): `exists_norm_zetaZeroOrdError_le_of_sq_le`,
    `exists_norm_zetaZeroOrdError_le_of_sq_le_rpow`,
    `zetaZeroOrdinateLindelofHypothesis_iff_le_sq`,
    `zetaZeroOrdinateLindelofHypothesis_iff_per_exponent`,
    `exists_norm_zetaZeroOrdError_le_half_add`.
-/

public section

namespace Papers.arxiv_2505_14228

open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Interval

/-! ### 1. Elementary Bounds and Discrete Summation by Parts -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  rw [le_iff_lt_or_eq]; left
  rw [Real.lt_log_iff_exp_lt two_pos]
  have h1 : (Real.exp (1 / 2 : ℝ)) ^ (2 : ℕ) = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]

private lemma log_two_pi_le_two : Real.log (2 * Real.pi) ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have hp : Real.pi < 3.15 := by linarith [Real.pi_lt_d20]
  have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71) he.le 2, he2]

private lemma norm_cpow_neg_ofReal_mul_I {u : ℝ} (hu : 0 < u) (τ : ℝ) :
    ‖(u : ℂ) ^ (-(τ : ℂ) * I)‖ = 1 := by
  rw [norm_cpow_eq_rpow_re_of_pos hu]; simp

private lemma hasDerivAt_ofReal_cpow_of_pos {u : ℝ} (hu : 0 < u) (c : ℂ) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ c) (c * (u : ℂ) ^ (c - 1)) u := by
  have h1 : HasDerivAt (fun z : ℂ ↦ z ^ c) (c * (u : ℂ) ^ (c - 1) * 1) (u : ℂ) :=
    (hasDerivAt_id (u : ℂ)).cpow_const (by simp [hu])
  rw [mul_one] at h1
  exact h1.comp_ofReal

private lemma hasDerivAt_log_div_two_pi {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun y : ℝ ↦ Real.log (y / (2 * Real.pi))) u⁻¹ u := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : HasDerivAt (fun y : ℝ ↦ y / (2 * Real.pi)) (1 / (2 * Real.pi)) u := by
    simpa using (hasDerivAt_id u).div_const (2 * Real.pi)
  refine ((Real.hasDerivAt_log (div_pos hu h2pi).ne').comp u h1).congr_deriv ?_
  field_simp [hu.ne', h2pi.ne']

private lemma step_term_intervalIntegrable {γ x : ℝ} (hγ2 : 2 ≤ γ) (hγx : γ ≤ x) (τ : ℝ) :
    IntervalIntegrable
      (fun u : ℝ ↦ if γ < u then (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I) else 0)
      volume 2 x := by
  let g : ℝ → ℂ := fun u ↦ if γ < u then (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I) else 0
  have hint1 : IntervalIntegrable g volume 2 γ :=
    (intervalIntegrable_congr fun u hu ↦ by
      rw [Set.uIoc_of_le hγ2] at hu; simp [g, not_lt.mpr hu.2]).mpr
      (intervalIntegrable_const (c := (0 : ℂ)))
  have hcont2 : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I))
      (Set.uIcc γ x) := fun u hu ↦ by
    rw [Set.uIcc_of_le hγx] at hu
    exact (hasDerivAt_ofReal_cpow_of_pos (by linarith [hu.1]) _).continuousAt.continuousWithinAt
  have hint2 : IntervalIntegrable g volume γ x :=
    (intervalIntegrable_congr fun u hu ↦ by
      rw [Set.uIoc_of_le hγx] at hu; simp [g, hu.1]).mpr
      hcont2.intervalIntegrable
  exact hint1.trans hint2

private lemma step_term_integral_eq {γ x : ℝ} (hγ2 : 2 ≤ γ) (hγx : γ ≤ x) (τ : ℝ) :
    I * (τ : ℂ) *
        (∫ u in (2 : ℝ)..x,
          if γ < u then (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I) else 0) =
      (γ : ℂ) ^ (-(τ : ℂ) * I) - (x : ℂ) ^ (-(τ : ℂ) * I) := by
  let g : ℝ → ℂ := fun u ↦ if γ < u then (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I) else 0
  have hg_left_zero : ∀ u ∈ Set.uIcc 2 γ, g u = 0 := fun u hu ↦ by
    rw [Set.uIcc_of_le hγ2] at hu; simp [g, not_lt.mpr hu.2]
  have hint_left : IntervalIntegrable g volume 2 γ :=
    (intervalIntegrable_congr fun u hu ↦ hg_left_zero u (Set.uIoc_subset_uIcc hu)).mpr
      intervalIntegrable_const
  have hcont_pow : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I))
      (Set.uIcc γ x) := fun u hu ↦ by
    rw [Set.uIcc_of_le hγx] at hu
    exact (hasDerivAt_ofReal_cpow_of_pos (by linarith [hu.1]) _).continuousAt.continuousWithinAt
  have hg_right_eq : ∀ u ∈ Set.uIoc γ x, g u = (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I) := fun u hu ↦ by
    rw [Set.uIoc_of_le hγx] at hu; simp [g, hu.1]
  have hint_right : IntervalIntegrable g volume γ x :=
    (intervalIntegrable_congr hg_right_eq).mpr hcont_pow.intervalIntegrable
  have hint_right_eq :
      ∫ u in γ..x, g u = ∫ u in γ..x, (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I) := by
    rw [intervalIntegral.integral_of_le hγx, intervalIntegral.integral_of_le hγx]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
      hg_right_eq u (by rwa [Set.uIoc_of_le hγx])
  change I * (τ : ℂ) * ∫ u in (2 : ℝ)..x, g u = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right,
    intervalIntegral.integral_congr hg_left_zero, intervalIntegral.integral_zero, zero_add,
    hint_right_eq]
  have hderiv : ∀ u ∈ Set.uIcc γ x,
      HasDerivAt (fun y : ℝ ↦ -(y : ℂ) ^ (-(τ : ℂ) * I))
        (I * (τ : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I)) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hγx] at hu
    refine (hasDerivAt_ofReal_cpow_of_pos (by linarith [hu.1]) (-(τ : ℂ) * I)).neg.congr_deriv ?_
    rw [show -(τ : ℂ) * I - 1 = -(1 : ℂ) - (τ : ℂ) * I by ring]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_pow.const_mul (I * (τ : ℂ))).intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  linear_combination hftc

private lemma zetaZeroCount_mul_cpow_eq_sum {x : ℝ} (hx : 2 ≤ x) (τ : ℝ)
    {u : ℝ} (hu : u ∈ Set.uIcc 2 x) :
    (zetaZeroCount u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I) =
      ∑ i ∈ (finite_zetaZeroIdx_im_mem_Ioo 0 x).toFinset,
        if (zetaZeroVal i).im < u then (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I) else 0 := by
  classical
  rw [Set.uIcc_of_le hx] at hu
  let F := (finite_zetaZeroIdx_im_mem_Ioo 0 x).toFinset
  have hfilt : (finite_zetaZeroIdx_im_mem_Ioo 0 u).toFinset =
      F.filter (fun i ↦ (zetaZeroVal i).im < u) := by
    ext i
    simp only [F, Finset.mem_filter, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Ioo]
    exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans_le hu.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  rw [zetaZeroCount_eq_card, hfilt, Finset.card_filter]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Discrete summation-by-parts identity for `zetaZeroOrdExpSum x τ` on `2 ≤ x`:
$$\sum_{0 < \gamma < x} \gamma^{-i\tau}
  = N(x)\, x^{-i\tau} + i\tau \int_2^x N(u)\, u^{-1 - i\tau}\,du.$$ -/
theorem zetaZeroOrdExpSum_eq_zetaZeroCount_sub_integral {x : ℝ} (hx : 2 ≤ x) (τ : ℝ) :
    zetaZeroOrdExpSum x τ =
      (zetaZeroCount x : ℂ) * (x : ℂ) ^ (-(τ : ℂ) * I) +
        I * (τ : ℂ) *
          ∫ u in (2 : ℝ)..x, (zetaZeroCount u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I) := by
  let F := (finite_zetaZeroIdx_im_mem_Ioo 0 x).toFinset
  have hint_each : ∀ i ∈ F,
      IntervalIntegrable
        (fun u : ℝ ↦ if (zetaZeroVal i).im < u then (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I) else 0)
        volume 2 x := fun i hi ↦ by
    have hi_ioo := (finite_zetaZeroIdx_im_mem_Ioo 0 x).mem_toFinset.mp hi
    have h14 := fourteen_lt_abs_im_zetaZeroVal i
    rw [abs_of_pos hi_ioo.1] at h14
    exact step_term_intervalIntegrable (by linarith) hi_ioo.2.le τ
  rw [intervalIntegral.integral_congr (fun u hu ↦ zetaZeroCount_mul_cpow_eq_sum hx τ hu),
    intervalIntegral.integral_finsetSum hint_each, Finset.mul_sum]
  have hterms :
      ∑ i ∈ F, I * (τ : ℂ) *
          (∫ u in (2 : ℝ)..x,
            if (zetaZeroVal i).im < u then (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I) else 0) =
        ∑ i ∈ F,
          ((((zetaZeroVal i).im : ℂ)) ^ (-(τ : ℂ) * I) - (x : ℂ) ^ (-(τ : ℂ) * I)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_ioo := (finite_zetaZeroIdx_im_mem_Ioo 0 x).mem_toFinset.mp hi
    have h14 := fourteen_lt_abs_im_zetaZeroVal i
    rw [abs_of_pos hi_ioo.1] at h14
    exact step_term_integral_eq (by linarith) hi_ioo.2.le τ
  rw [hterms, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← zetaZeroOrdExpSum_def, ← zetaZeroCount_eq_card]
  ring

private lemma abs_riemannVonMangoldtMain_le_of_le_ten {T : ℝ} (hT1 : 1 ≤ T) (hT10 : T ≤ 10) :
    |riemannVonMangoldtMain T| ≤ 7 := by
  rw [riemannVonMangoldtMain_eq]
  have hlogT_le : Real.log T ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by linarith)]
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he3 : (10 : ℝ) ≤ Real.exp 3 := by
      have hpow : (10 : ℝ) ≤ (Real.exp 1) ^ (3 : ℕ) :=
        (by norm_num : (10 : ℝ) ≤ (2.7 : ℝ) ^ (3 : ℕ)).trans
          (pow_le_pow_left₀ (by norm_num) he.le 3)
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
    exact hT10.trans he3
  have h2pie_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hlog_2pie_le : Real.log (2 * Real.pi * Real.exp 1) ≤ 3 := by
    rw [Real.log_le_iff_le_exp h2pie_pos]
    have hp : Real.pi < 3.15 := by linarith [Real.pi_lt_d20]
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have he2 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he3 : (2 * 3.15 * 2.72 : ℝ) ≤ (2.71 : ℝ) ^ (3 : ℕ) := by norm_num
    have hexp3 : (Real.exp 1) ^ (3 : ℕ) = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71) he2.le 3, hexp3]
  have hlog_div : |Real.log (T / (2 * Real.pi * Real.exp 1))| ≤ 3 := by
    rw [Real.log_div (by linarith) h2pie_pos.ne', abs_le]
    have hlo : 0 ≤ Real.log (2 * Real.pi * Real.exp 1) :=
      Real.log_nonneg (by have := Real.pi_gt_three; have := Real.exp_one_gt_d9; nlinarith)
    exact ⟨by linarith [Real.log_nonneg hT1], by linarith⟩
  have hT_div : T / (2 * Real.pi) ≤ 2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith [Real.pi_gt_three])
  have hT_div_pos : 0 < T / (2 * Real.pi) := div_pos (by linarith) (by positivity)
  have htri := abs_add_le (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)))
    (7 / 8 : ℝ)
  rw [abs_mul, abs_of_pos hT_div_pos, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 8)] at htri
  nlinarith [abs_nonneg (Real.log (T / (2 * Real.pi * Real.exp 1)))]

/-- Uniform upper bound `|rvmRemainder T| ≤ 5 * log T + 22` for all `T ≥ 1`. -/
theorem abs_rvmRemainder_le_of_one_le {T : ℝ} (hT : 1 ≤ T) :
    |rvmRemainder T| ≤ 5 * Real.log T + 22 := by
  rw [rvmRemainder_def]
  by_cases h10 : 10 ≤ T
  · exact abs_zetaZeroCount_sub_main_le h10
  · push Not at h10
    rw [zetaZeroCount_eq_zero_of_le_fourteen (by linarith), Nat.cast_zero, zero_sub, abs_neg]
    linarith [abs_riemannVonMangoldtMain_le_of_le_ten hT h10.le, Real.log_nonneg hT]

/-- Uniform upper bound `|rvmRemainder T| ≤ 5 * log T + 22` for all `T ≥ 2`. -/
theorem abs_rvmRemainder_le_of_two_le {T : ℝ} (hT : 2 ≤ T) :
    |rvmRemainder T| ≤ 5 * Real.log T + 22 :=
  abs_rvmRemainder_le_of_one_le (by linarith)

/-- Elementary power-over-logarithm inequality `log x ≤ x ^ δ / δ` for `x ≥ 1` and `δ > 0`. -/
theorem log_le_rpow_div {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have hx0 : 0 < x := by linarith
  have h1 : δ * Real.log x ≤ Real.exp (Real.log x * δ) := by
    rw [mul_comm (Real.log x)]
    linarith [Real.add_one_le_exp (δ * Real.log x)]
  rw [← Real.rpow_def_of_pos hx0] at h1
  exact (le_div_iff₀ hδ).mpr (by linarith)

/-- Trivial `O(x log x)` bound on `‖zetaZeroOrdError x τ‖` for all `x ≥ 2` and `τ ∈ ℝ`. -/
theorem norm_zetaZeroOrdError_le_mul_x_log {x : ℝ} (hx : 2 ≤ x) (τ : ℝ) :
    ‖zetaZeroOrdError x τ‖ ≤ 50 * x * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hlogx_ge : (1 / 2 : ℝ) ≤ Real.log x := half_le_log_two.trans (Real.log_le_log two_pos hx)
  have hlogx_pos : 0 < Real.log x := by linarith
  have hsum_bd : ‖zetaZeroOrdExpSum x τ‖ ≤ 30 * x * Real.log x := by
    by_cases hx14 : x ≤ 14
    · rw [zetaZeroOrdExpSum_eq_zero_of_le_fourteen hx14 τ, norm_zero]; positivity
    · push Not at hx14
      have hcnt := norm_zetaZeroOrdExpSum_le_zetaZeroCount x τ
      have hrvm := (abs_le.mp (abs_zetaZeroCount_sub_main_le (T := x) (by linarith))).2
      have hmain : riemannVonMangoldtMain x ≤ x * Real.log x + 1 := by
        rw [riemannVonMangoldtMain_eq, Real.log_div hx0.ne' (by positivity)]
        have hlog_nn : 0 ≤ Real.log (2 * Real.pi * Real.exp 1) :=
          Real.log_nonneg (by have := Real.pi_gt_three; have := Real.exp_one_gt_d9; nlinarith)
        have h1 : x / (2 * Real.pi) ≤ x := div_le_self hx0.le (by linarith [Real.pi_gt_three])
        have h2 : x / (2 * Real.pi) * (Real.log x - Real.log (2 * Real.pi * Real.exp 1)) ≤
            x * Real.log x :=
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans
            (mul_le_mul_of_nonneg_right h1 hlogx_pos.le)
        linarith
      calc ‖zetaZeroOrdExpSum x τ‖ ≤ (zetaZeroCount x : ℝ) := hcnt
        _ ≤ x * Real.log x + 5 * Real.log x + 23 := by linarith
        _ ≤ x * Real.log x + 5 * Real.log x + 46 * Real.log x := by linarith
        _ ≤ (30 * x) * Real.log x := by nlinarith
        _ = 30 * x * Real.log x := by ring
  have hint_bd : ‖zetaZeroOrdMainIntegral x τ‖ ≤ 20 * x * Real.log x := by
    rw [zetaZeroOrdMainIntegral_eq_sub_at_two hx0 τ]
    have hlog_div : |Real.log (x / (2 * Real.pi))| ≤ Real.log x + 2 := by
      rw [Real.log_div hx0.ne' (by positivity), abs_le]
      have hnn : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
      exact ⟨by linarith [log_two_pi_le_two], by linarith⟩
    have hx_bd : ‖zetaZeroOrdMainTerm x τ‖ ≤ x * (Real.log x + 3) := by
      calc ‖zetaZeroOrdMainTerm x τ‖
          ≤ (x / (2 * Real.pi)) * (|Real.log (x / (2 * Real.pi))| + 1) :=
            norm_zetaZeroOrdMainTerm_le hx0 τ
        _ ≤ x * (Real.log x + 3) :=
            mul_le_mul (div_le_self hx0.le (by linarith [Real.pi_gt_three]))
              (by linarith) (by positivity) hx0.le
    calc ‖zetaZeroOrdMainTerm x τ - zetaZeroOrdMainTerm 2 τ‖
        ≤ ‖zetaZeroOrdMainTerm x τ‖ + ‖zetaZeroOrdMainTerm 2 τ‖ := norm_sub_le _ _
      _ ≤ x * (Real.log x + 3) + 1 := add_le_add hx_bd (norm_zetaZeroOrdMainTerm_two_le_one τ)
      _ ≤ 20 * x * Real.log x := by nlinarith
  rw [zetaZeroOrdError_def]
  calc ‖zetaZeroOrdExpSum x τ - zetaZeroOrdMainIntegral x τ‖
      ≤ ‖zetaZeroOrdExpSum x τ‖ + ‖zetaZeroOrdMainIntegral x τ‖ := norm_sub_le _ _
    _ ≤ 30 * x * Real.log x + 20 * x * Real.log x := add_le_add hsum_bd hint_bd
    _ = 50 * x * Real.log x := by ring

/-- Trivial unconditional validity of the $\mathrm{LH}(\gamma)$ error bound in the short range
`2 ≤ x ≤ |τ| ^ ε`, with an absolute constant independent of `ε > 0`. -/
theorem exists_norm_zetaZeroOrdError_le_of_le_rpow :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ x τ : ℝ,
      2 ≤ x → x ≤ |τ| ^ ε → ‖zetaZeroOrdError x τ‖ ≤ C * |τ| ^ ε * x ^ (1 / 2 : ℝ) := by
  refine ⟨100, by norm_num, fun ε _ x τ hx hxr ↦ ?_⟩
  have hlog : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
    linarith [log_le_rpow_div (by linarith : (1 : ℝ) ≤ x) (by norm_num : (0 : ℝ) < 1 / 2)]
  calc ‖zetaZeroOrdError x τ‖
      ≤ 50 * x * Real.log x := norm_zetaZeroOrdError_le_mul_x_log hx τ
    _ = 50 * (x * Real.log x) := by ring
    _ ≤ 50 * (|τ| ^ ε * (2 * x ^ (1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hxr hlog (Real.log_nonneg (by linarith))
            ((by linarith : (0 : ℝ) ≤ x).trans hxr))
          (by norm_num)
    _ = 100 * |τ| ^ ε * x ^ (1 / 2 : ℝ) := by ring

/-! ### 2. Stieltjes Integration Asymptotics and Boundary Counterexamples -/

private lemma hasDerivAt_riemannVonMangoldtMain {u : ℝ} (hu : 0 < u) :
    HasDerivAt riemannVonMangoldtMain
      ((1 / (2 * Real.pi)) * Real.log (u / (2 * Real.pi))) u := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfeq : riemannVonMangoldtMain =ᶠ[𝓝 u]
      fun y : ℝ ↦ ((fun z ↦ z / (2 * Real.pi)) *
        (fun z ↦ Real.log (z / (2 * Real.pi)) - 1)) y + 7 / 8 := by
    filter_upwards [Ioi_mem_nhds hu] with y hy
    have hy0 : 0 < y := hy
    dsimp only [Pi.mul_apply]
    rw [riemannVonMangoldtMain_eq,
      show y / (2 * Real.pi * Real.exp 1) = (y / (2 * Real.pi)) / Real.exp 1 by ring,
      Real.log_div (div_pos hy0 h2pi).ne' (Real.exp_pos 1).ne', Real.log_exp]
  have h1 : HasDerivAt (fun y : ℝ ↦ y / (2 * Real.pi)) (1 / (2 * Real.pi)) u := by
    simpa using (hasDerivAt_id u).div_const (2 * Real.pi)
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (y / (2 * Real.pi)) - 1) u⁻¹ u := by
    simpa using (hasDerivAt_log_div_two_pi hu).sub_const 1
  refine (((h1.mul h2).add_const (7 / 8 : ℝ)).congr_of_eventuallyEq hfeq).congr_deriv ?_
  field_simp [hu.ne', h2pi.ne']; ring

private lemma continuousOn_mainIntegral_integrand (τ : ℝ) :
    ContinuousOn
      (fun u : ℝ ↦ ((u : ℂ) ^ (-(τ : ℂ) * I) / (2 * (Real.pi : ℂ))) *
        (Real.log (u / (2 * Real.pi)) : ℂ))
      (Set.Ioi 0) := fun _ hu ↦
  (((hasDerivAt_ofReal_cpow_of_pos hu (-(τ : ℂ) * I)).continuousAt.div_const _).mul
    (hasDerivAt_log_div_two_pi hu).ofReal_comp.continuousAt).continuousWithinAt

private lemma zetaZeroOrdMainIntegral_eq_rvm_ibp {x : ℝ} (hx : 2 ≤ x) (τ : ℝ) :
    zetaZeroOrdMainIntegral x τ =
      (riemannVonMangoldtMain x : ℂ) * (x : ℂ) ^ (-(τ : ℂ) * I) -
        (riemannVonMangoldtMain 2 : ℂ) * (2 : ℂ) ^ (-(τ : ℂ) * I) +
        I * (τ : ℂ) *
          ∫ u in (2 : ℝ)..x,
            (riemannVonMangoldtMain u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I) := by
  have hsub : Set.uIcc 2 x ⊆ Set.Ioi 0 := by
    rw [Set.uIcc_of_le hx]; exact fun _ hu ↦ lt_of_lt_of_le two_pos hu.1
  have hderiv : ∀ u ∈ Set.uIcc 2 x,
      HasDerivAt
        (fun y : ℝ ↦ (riemannVonMangoldtMain y : ℂ) * (y : ℂ) ^ (-(τ : ℂ) * I))
        (((u : ℂ) ^ (-(τ : ℂ) * I) / (2 * (Real.pi : ℂ))) *
            (Real.log (u / (2 * Real.pi)) : ℂ) -
          I * (τ : ℂ) *
            ((riemannVonMangoldtMain u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I)))
        u := fun u hu ↦ by
    have hu0 : 0 < u := hsub hu
    refine ((hasDerivAt_riemannVonMangoldtMain hu0).ofReal_comp.mul
      (hasDerivAt_ofReal_cpow_of_pos hu0 (-(τ : ℂ) * I))).congr_deriv ?_
    rw [show -(τ : ℂ) * I - 1 = -(1 : ℂ) - (τ : ℂ) * I by ring]; push_cast; ring
  have hint1 : IntervalIntegrable _ volume 2 x :=
    ((continuousOn_mainIntegral_integrand τ).mono hsub).intervalIntegrable
  have hcont_rvm : ContinuousOn
      (fun u : ℝ ↦ (riemannVonMangoldtMain u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I))
      (Set.uIcc 2 x) := fun u hu ↦
    ((hasDerivAt_riemannVonMangoldtMain (hsub hu)).ofReal_comp.continuousAt.mul
      (hasDerivAt_ofReal_cpow_of_pos (hsub hu) _).continuousAt).continuousWithinAt
  have hint2 : IntervalIntegrable _ volume 2 x :=
    (hcont_rvm.const_mul (I * (τ : ℂ))).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    ← zetaZeroOrdMainIntegral_def] at hftc
  linear_combination hftc

/-- Explicit `O(log x + |τ| (log x)^2)` bound on `zetaZeroOrdError x τ` for all `x ≥ 2` and
`τ ∈ ℝ`. -/
theorem norm_zetaZeroOrdError_le_log_add_tau_log_sq {x : ℝ} (hx : 2 ≤ x) (τ : ℝ) :
    ‖zetaZeroOrdError x τ‖ ≤ 65 * (Real.log x + |τ| * (Real.log x) ^ 2) := by
  have hsub_pos : Set.uIcc 2 x ⊆ Set.Ioi 0 := by
    rw [Set.uIcc_of_le hx]; exact fun _ hu ↦ lt_of_lt_of_le two_pos hu.1
  let F := (finite_zetaZeroIdx_im_mem_Ioo 0 x).toFinset
  have hint_N : IntervalIntegrable
      (fun u : ℝ ↦ (zetaZeroCount u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I))
      volume 2 x := by
    have hsum_int : IntervalIntegrable
        (∑ i ∈ F, fun u : ℝ ↦
          if (zetaZeroVal i).im < u then (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I) else 0)
        volume 2 x :=
      IntervalIntegrable.sum F fun i hi ↦ by
        have hi_ioo := (finite_zetaZeroIdx_im_mem_Ioo 0 x).mem_toFinset.mp hi
        have h14 := fourteen_lt_abs_im_zetaZeroVal i
        rw [abs_of_pos hi_ioo.1] at h14
        exact step_term_intervalIntegrable (by linarith) hi_ioo.2.le τ
    refine (intervalIntegrable_congr fun u hu ↦ ?_).mpr hsum_int
    rw [Finset.sum_apply]
    exact zetaZeroCount_mul_cpow_eq_sum hx τ (Set.uIoc_subset_uIcc hu)
  have hint_M : IntervalIntegrable
      (fun u : ℝ ↦ (riemannVonMangoldtMain u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I))
      volume 2 x :=
    ContinuousOn.intervalIntegrable fun u hu ↦
      ((hasDerivAt_riemannVonMangoldtMain (hsub_pos hu)).ofReal_comp.continuousAt.mul
        (hasDerivAt_ofReal_cpow_of_pos (hsub_pos hu) _).continuousAt).continuousWithinAt
  have herr_eq :
      zetaZeroOrdError x τ =
        (rvmRemainder x : ℂ) * (x : ℂ) ^ (-(τ : ℂ) * I) +
          (riemannVonMangoldtMain 2 : ℂ) * (2 : ℂ) ^ (-(τ : ℂ) * I) +
          I * (τ : ℂ) *
            ∫ u in (2 : ℝ)..x, (rvmRemainder u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I) := by
    rw [zetaZeroOrdError_def, zetaZeroOrdExpSum_eq_zetaZeroCount_sub_integral hx τ,
      zetaZeroOrdMainIntegral_eq_rvm_ibp hx τ]
    have hsub_int := intervalIntegral.integral_sub hint_N hint_M
    have hcongr :
        (∫ u in (2 : ℝ)..x,
          (zetaZeroCount u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I) -
            (riemannVonMangoldtMain u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I)) =
        ∫ u in (2 : ℝ)..x, (rvmRemainder u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I) :=
      intervalIntegral.integral_congr fun _ _ ↦ by rw [rvmRemainder_def]; push_cast; ring
    rw [hcongr] at hsub_int
    rw [show (rvmRemainder x : ℂ) = (zetaZeroCount x : ℂ) - (riemannVonMangoldtMain x : ℂ) by
      rw [rvmRemainder_def]; push_cast; rfl]
    linear_combination -I * (τ : ℂ) * hsub_int
  have hlogx_ge : (1 / 2 : ℝ) ≤ Real.log x := half_le_log_two.trans (Real.log_le_log two_pos hx)
  have hRx : ‖(rvmRemainder x : ℂ) * (x : ℂ) ^ (-(τ : ℂ) * I)‖ ≤ 49 * Real.log x := by
    rw [norm_mul, norm_cpow_neg_ofReal_mul_I (by linarith) τ, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_rvmRemainder_le_of_two_le hx]
  have hM2 : ‖(riemannVonMangoldtMain 2 : ℂ) * (2 : ℂ) ^ (-(τ : ℂ) * I)‖ ≤ 16 * Real.log x := by
    have h2pow : ‖(2 : ℂ) ^ (-(τ : ℂ) * I)‖ = 1 := by
      simpa using norm_cpow_neg_ofReal_mul_I two_pos τ
    rw [norm_mul, h2pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_riemannVonMangoldtMain_le_of_le_ten one_le_two (by norm_num)]
  have hint_R :
      ‖I * (τ : ℂ) * ∫ u in (2 : ℝ)..x,
          (rvmRemainder u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I)‖ ≤
        49 * |τ| * (Real.log x) ^ 2 := by
    rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hpt : ∀ u ∈ Set.Ioc 2 x,
        ‖(rvmRemainder u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I)‖ ≤
          (49 * Real.log x) * u⁻¹ := fun u hu ↦ by
      have hu0 : 0 < u := by linarith [hu.1]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos hu0,
        show (-(1 : ℂ) - (τ : ℂ) * I).re = -1 by simp, Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_right
        (by linarith [abs_rvmRemainder_le_of_two_le hu.1.le, Real.log_le_log hu0 hu.2])
        (inv_nonneg.mpr hu0.le)
    have hint_inv : IntervalIntegrable (fun u : ℝ ↦ (49 * Real.log x) * u⁻¹) volume 2 x :=
      ((continuousOn_inv₀.mono fun u hu ↦ (hsub_pos hu).ne').const_mul _).intervalIntegrable
    have hint_norm_le :=
      intervalIntegral.norm_integral_le_of_norm_le hx (Eventually.of_forall hpt) hint_inv
    rw [intervalIntegral.integral_const_mul,
      integral_inv_of_pos two_pos (by linarith : 0 < x)] at hint_norm_le
    calc |τ| * ‖∫ u in (2 : ℝ)..x, (rvmRemainder u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I)‖
        ≤ |τ| * ((49 * Real.log x) * Real.log (x / 2)) :=
          mul_le_mul_of_nonneg_left hint_norm_le (abs_nonneg τ)
      _ ≤ |τ| * ((49 * Real.log x) * Real.log x) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith))
              (by linarith)) (abs_nonneg τ)
      _ = 49 * |τ| * (Real.log x) ^ 2 := by ring
  rw [herr_eq]
  calc ‖(rvmRemainder x : ℂ) * (x : ℂ) ^ (-(τ : ℂ) * I) +
          (riemannVonMangoldtMain 2 : ℂ) * (2 : ℂ) ^ (-(τ : ℂ) * I) +
          I * (τ : ℂ) *
            ∫ u in (2 : ℝ)..x, (rvmRemainder u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I)‖
      ≤ ‖(rvmRemainder x : ℂ) * (x : ℂ) ^ (-(τ : ℂ) * I) +
          (riemannVonMangoldtMain 2 : ℂ) * (2 : ℂ) ^ (-(τ : ℂ) * I)‖ +
          ‖I * (τ : ℂ) *
            ∫ u in (2 : ℝ)..x, (rvmRemainder u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I)‖ :=
        norm_add_le _ _
    _ ≤ ‖(rvmRemainder x : ℂ) * (x : ℂ) ^ (-(τ : ℂ) * I)‖ +
          ‖(riemannVonMangoldtMain 2 : ℂ) * (2 : ℂ) ^ (-(τ : ℂ) * I)‖ +
          ‖I * (τ : ℂ) *
            ∫ u in (2 : ℝ)..x, (rvmRemainder u : ℂ) * (u : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * I)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 65 * (Real.log x + |τ| * (Real.log x) ^ 2) := by
        nlinarith [mul_nonneg (abs_nonneg τ) (sq_nonneg (Real.log x))]

private lemma norm_zetaZeroOrdError_le_mul_tau_log_sq {x τ : ℝ} (hx : 2 ≤ x) (hτ : 1 ≤ |τ|) :
    ‖zetaZeroOrdError x τ‖ ≤ 65 * (1 / Real.log 2 + 1) * (|τ| * (Real.log x) ^ 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  have hlogx_pos : 0 < Real.log x := hlog2_pos.trans_le hlogx
  have h1 : Real.log x ≤ (1 / Real.log 2) * (|τ| * (Real.log x) ^ 2) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hlog2_pos]
    calc Real.log x * Real.log 2
        ≤ Real.log x * (|τ| * Real.log x) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hlogx_pos.le
      _ = |τ| * (Real.log x) ^ 2 := by ring
  calc ‖zetaZeroOrdError x τ‖
      ≤ 65 * (Real.log x + |τ| * (Real.log x) ^ 2) :=
        norm_zetaZeroOrdError_le_log_add_tau_log_sq hx τ
    _ ≤ 65 * ((1 / Real.log 2) * (|τ| * (Real.log x) ^ 2) + |τ| * (Real.log x) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (by norm_num)
    _ = 65 * (1 / Real.log 2 + 1) * (|τ| * (Real.log x) ^ 2) := by ring

/-- Unconditional Stieltjes-integration asymptotic for `zetaZeroOrdExpSum x τ` across all `x ≥ 2`
and `τ ∈ ℝ`, retaining the boundary `log x` contribution when `τ` may approach `0`. -/
theorem exists_norm_zetaZeroOrdExpSum_sub_mainTerm_le_of_two_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ,
      2 ≤ x →
        ‖zetaZeroOrdExpSum x τ - zetaZeroOrdMainTerm x τ‖ ≤
          C * (Real.log x + |τ| * (Real.log x) ^ 2) := by
  refine ⟨70, by norm_num, fun x τ hx ↦ ?_⟩
  have hlogx : (1 / 2 : ℝ) ≤ Real.log x := half_le_log_two.trans (Real.log_le_log two_pos hx)
  have hsplit :
      zetaZeroOrdExpSum x τ - zetaZeroOrdMainTerm x τ =
        zetaZeroOrdError x τ - zetaZeroOrdMainTerm 2 τ := by
    rw [zetaZeroOrdError_def, zetaZeroOrdMainIntegral_eq_sub_at_two (by linarith) τ]; ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_zetaZeroOrdError_le_log_add_tau_log_sq hx τ
  have h2 := norm_zetaZeroOrdMainTerm_two_le_one τ
  nlinarith [mul_nonneg (abs_nonneg τ) (sq_nonneg (Real.log x))]

/-- Global unconditional asymptotic bound for `zetaZeroOrdExpSum x τ` valid for all `x > 0` and
`τ ∈ ℝ`, accounting for the `O(1 + |log x|)` behavior on `0 < x < 2`. -/
theorem exists_norm_zetaZeroOrdExpSum_sub_mainTerm_le_global :
    ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ,
      0 < x →
        ‖zetaZeroOrdExpSum x τ - zetaZeroOrdMainTerm x τ‖ ≤
          C * (1 + |Real.log x| + |τ| * (Real.log x) ^ 2) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_norm_zetaZeroOrdExpSum_sub_mainTerm_le_of_two_le
  refine ⟨max C₂ 3, lt_max_of_lt_left hC₂_pos, fun x τ hx ↦ ?_⟩
  by_cases hx2 : 2 ≤ x
  · have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    calc ‖zetaZeroOrdExpSum x τ - zetaZeroOrdMainTerm x τ‖
        ≤ C₂ * (Real.log x + |τ| * (Real.log x) ^ 2) := hC₂ x τ hx2
      _ ≤ max C₂ 3 * (1 + |Real.log x| + |τ| * (Real.log x) ^ 2) := by
          rw [abs_of_nonneg hlog_nn]
          exact mul_le_mul (le_max_left _ _) (by linarith) (by positivity)
            (hC₂_pos.le.trans (le_max_left _ _))
  · push Not at hx2
    rw [zetaZeroOrdExpSum_eq_zero_of_le_fourteen (by linarith) τ, zero_sub, norm_neg]
    have hlog2pi_nn : 0 ≤ Real.log (2 * Real.pi) :=
      Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hlog_div : |Real.log (x / (2 * Real.pi))| ≤ |Real.log x| + 2 := by
      rw [Real.log_div hx.ne' (by positivity)]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg hlog2pi_nn]; linarith [log_two_pi_le_two]
    have hf1 : x / (2 * Real.pi) ≤ 1 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith [Real.pi_gt_three])
    calc ‖zetaZeroOrdMainTerm x τ‖
        ≤ (x / (2 * Real.pi)) * (|Real.log (x / (2 * Real.pi))| + 1) :=
          norm_zetaZeroOrdMainTerm_le hx τ
      _ ≤ 1 * (|Real.log x| + 3) :=
          mul_le_mul hf1 (by linarith) (by positivity) zero_le_one
      _ ≤ 3 * (1 + |Real.log x| + |τ| * (Real.log x) ^ 2) := by
          nlinarith [abs_nonneg (Real.log x), mul_nonneg (abs_nonneg τ) (sq_nonneg (Real.log x))]
      _ ≤ max C₂ 3 * (1 + |Real.log x| + |τ| * (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Unconditional `O(|τ| (log x)^2)` asymptotic for `zetaZeroOrdExpSum x τ` across all `x ≥ 2` and
`|τ| ≥ τ₀` for any fixed positive threshold `τ₀ > 0`. -/
theorem exists_norm_zetaZeroOrdExpSum_sub_mainTerm_le {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ,
      2 ≤ x → τ₀ ≤ |τ| →
        ‖zetaZeroOrdExpSum x τ - zetaZeroOrdMainTerm x τ‖ ≤ C * (|τ| * (Real.log x) ^ 2) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_norm_zetaZeroOrdExpSum_sub_mainTerm_le_of_two_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₂ * (1 / (τ₀ * Real.log 2) + 1), by positivity, fun x τ hx hτ ↦ ?_⟩
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  have hlogx_pos : 0 < Real.log x := hlog2_pos.trans_le hlogx
  have h1 : Real.log x ≤ (1 / (τ₀ * Real.log 2)) * (|τ| * (Real.log x) ^ 2) := by
    rw [one_div_mul_eq_div, le_div_iff₀ (mul_pos hτ₀ hlog2_pos)]
    calc Real.log x * (τ₀ * Real.log 2)
        ≤ Real.log x * (|τ| * Real.log x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hτ hlogx hlog2_pos.le (hτ₀.le.trans hτ))
            hlogx_pos.le
      _ = |τ| * (Real.log x) ^ 2 := by ring
  calc ‖zetaZeroOrdExpSum x τ - zetaZeroOrdMainTerm x τ‖
      ≤ C₂ * (Real.log x + |τ| * (Real.log x) ^ 2) := hC₂ x τ hx
    _ ≤ C₂ * ((1 / (τ₀ * Real.log 2)) * (|τ| * (Real.log x) ^ 2) + |τ| * (Real.log x) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) hC₂_pos.le
    _ = C₂ * (1 / (τ₀ * Real.log 2) + 1) * (|τ| * (Real.log x) ^ 2) := by ring

/-- Specialization of `exists_norm_zetaZeroOrdExpSum_sub_mainTerm_le` to `1 ≤ |τ|` and `2 ≤ x`. -/
theorem exists_norm_zetaZeroOrdExpSum_sub_mainTerm_le_of_one_le_abs :
    ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ,
      2 ≤ x → 1 ≤ |τ| →
        ‖zetaZeroOrdExpSum x τ - zetaZeroOrdMainTerm x τ‖ ≤ C * (|τ| * (Real.log x) ^ 2) :=
  exists_norm_zetaZeroOrdExpSum_sub_mainTerm_le zero_lt_one

/-- At `(x, τ) = (2, 0)`, the zero sum vanishes while `zetaZeroOrdMainTerm 2 0` is strictly
negative, so `zetaZeroOrdExpSum 2 0 - zetaZeroOrdMainTerm 2 0 ≠ 0`. -/
theorem zetaZeroOrdExpSum_sub_mainTerm_ne_zero_at_two_zero :
    zetaZeroOrdExpSum 2 0 - zetaZeroOrdMainTerm 2 0 ≠ 0 := by
  rw [zetaZeroOrdExpSum_eq_zero_of_le_fourteen (by norm_num) 0, zero_sub, neg_ne_zero,
    zetaZeroOrdMainTerm_def]
  simp only [ofReal_zero, zero_mul, sub_zero, cpow_one, mul_one, div_one]
  intro h0
  have hre := congrArg Complex.re h0
  have hdiv : (2 : ℝ) / (2 * Real.pi) = Real.pi⁻¹ := by field_simp [Real.pi_pos.ne']
  have hlog : Real.log Real.pi > 0 := Real.log_pos (by linarith [Real.pi_gt_three])
  have h1 : (((2 : ℂ) / (2 * (Real.pi : ℂ))) *
      ((Real.log (2 / (2 * Real.pi)) : ℂ) - 1)).re =
      (1 / Real.pi) * (-Real.log Real.pi - 1) := by
    rw [hdiv, Real.log_inv]
    have h2 : (2 : ℂ) / (2 * (Real.pi : ℂ)) = ((1 / Real.pi : ℝ) : ℂ) := by
      push_cast; field_simp [Real.pi_pos.ne']
    rw [h2, ← ofReal_one, ← ofReal_sub, ← ofReal_mul, ofReal_re]
  rw [ofReal_ofNat] at hre
  rw [h1, zero_re] at hre
  linarith [mul_neg_of_pos_of_neg (by positivity : 0 < 1 / Real.pi)
    (by linarith : -Real.log Real.pi - 1 < 0)]

/-- At `(x, τ) = (1, 1)`, `zetaZeroOrdExpSum 1 1 = 0` whereas `zetaZeroOrdMainTerm 1 1 ≠ 0`. -/
theorem zetaZeroOrdExpSum_sub_mainTerm_ne_zero_at_one_one :
    zetaZeroOrdExpSum 1 1 - zetaZeroOrdMainTerm 1 1 ≠ 0 := by
  have h1i : (1 : ℂ) - I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this
  rw [zetaZeroOrdExpSum_eq_zero_of_le_fourteen (by norm_num) 1, zero_sub, neg_ne_zero,
    zetaZeroOrdMainTerm_def]
  simp only [ofReal_one, one_cpow, one_mul]
  refine mul_ne_zero (div_ne_zero one_ne_zero (mul_ne_zero ?_ h1i)) ?_
  · exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')
  · intro h0
    have hre := congrArg Complex.re h0
    have hinv : (1 : ℂ) / (1 - I) = (1 + I) / 2 := by
      field_simp [h1i]
      rw [show (1 - I) * (1 + I) = 1 - I ^ 2 by ring, I_sq]
      norm_num
    have hinv_re : ((1 : ℂ) / (1 - I)).re = 1 / 2 := by rw [hinv]; simp
    rw [sub_re, ofReal_re, hinv_re, zero_re] at hre
    have hlog : Real.log (1 / (2 * Real.pi)) < 0 := by
      rw [one_div, Real.log_inv]
      linarith [Real.log_pos (by linarith [Real.pi_gt_three] : 1 < 2 * Real.pi)]
    linarith

/-- No constant `C` can bound `‖zetaZeroOrdExpSum x τ - zetaZeroOrdMainTerm x τ‖` by
`C * (|τ| * (log x)^2)` over all `x > 0` and `τ ∈ ℝ`. -/
theorem not_exists_const_zetaZeroOrdExpSum_sub_mainTerm_le_all :
    ¬ ∃ C : ℝ, ∀ x τ : ℝ, 0 < x →
      ‖zetaZeroOrdExpSum x τ - zetaZeroOrdMainTerm x τ‖ ≤ C * (|τ| * (Real.log x) ^ 2) := by
  rintro ⟨C, hC⟩
  have h := hC 2 0 two_pos
  simp only [abs_zero, zero_mul, mul_zero, norm_le_zero_iff] at h
  exact zetaZeroOrdExpSum_sub_mainTerm_ne_zero_at_two_zero h

/-- Even restricting to `x ≥ 2`, no constant `C` can bound
`‖zetaZeroOrdExpSum x τ - zetaZeroOrdMainTerm x τ‖` by `C * (|τ| * (log x)^2)` uniformly down to
`τ = 0`. -/
theorem not_exists_const_zetaZeroOrdExpSum_sub_mainTerm_le_two_le :
    ¬ ∃ C : ℝ, ∀ x τ : ℝ, 2 ≤ x →
      ‖zetaZeroOrdExpSum x τ - zetaZeroOrdMainTerm x τ‖ ≤ C * (|τ| * (Real.log x) ^ 2) := by
  rintro ⟨C, hC⟩
  have h := hC 2 0 le_rfl
  simp only [abs_zero, zero_mul, mul_zero, norm_le_zero_iff] at h
  exact zetaZeroOrdExpSum_sub_mainTerm_ne_zero_at_two_zero h

/-- Even restricting to `1 ≤ |τ|`, no constant `C` can bound
`‖zetaZeroOrdExpSum x τ - zetaZeroOrdMainTerm x τ‖` by `C * (|τ| * (log x)^2)` across all `x > 0`
because `log 1 = 0`. -/
theorem not_exists_const_zetaZeroOrdExpSum_sub_mainTerm_le_pos_x_one_le_tau :
    ¬ ∃ C : ℝ, ∀ x τ : ℝ, 0 < x → 1 ≤ |τ| →
      ‖zetaZeroOrdExpSum x τ - zetaZeroOrdMainTerm x τ‖ ≤ C * (|τ| * (Real.log x) ^ 2) := by
  rintro ⟨C, hC⟩
  have h := hC 1 1 zero_lt_one (by simp)
  simp only [Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    norm_le_zero_iff] at h
  exact zetaZeroOrdExpSum_sub_mainTerm_ne_zero_at_one_one h

/-! ### 3. Unconditional Range of $\mathrm{LH}(\gamma)$, Reductions, and Convexity Bound -/

private lemma one_lt_abs_tau_of_rpow_ge_two {B x τ : ℝ} (hB : 0 < B) (hx : 2 ≤ x)
    (hxr : x ≤ |τ| ^ B) : 1 < |τ| := by
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le (abs_nonneg τ) with h0 | hpos
  · rw [← h0, Real.zero_rpow hB.ne'] at hxr; linarith
  · linarith [Real.rpow_le_one (abs_nonneg τ) hle hB.le]

/-- Unconditional validity of the $\mathrm{LH}(\gamma)$ bound across all `x ≥ 2`, `|τ| > 1`, and
`τ ^ 2 ≤ x` (with constant depending only on `ε > 0`). -/
theorem exists_norm_zetaZeroOrdError_le_of_sq_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ,
      2 ≤ x → 1 < |τ| → τ ^ 2 ≤ x →
        ‖zetaZeroOrdError x τ‖ ≤ C * |τ| ^ ε * x ^ (1 / 2 : ℝ) := by
  set δ : ℝ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨65 * (1 / Real.log 2 + 1) * (4 / δ) ^ 2, by positivity, fun x τ hx hτ hsq ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hτ0 : 0 < |τ| := zero_lt_one.trans hτ
  have hlogx_pos : 0 < Real.log x := hlog2_pos.trans_le (Real.log_le_log two_pos hx)
  have hτ_le_sqrt : |τ| ≤ x ^ (1 / 2 : ℝ) := by
    have hsq_abs : |τ| ^ (2 : ℝ) ≤ x := by rwa [Real.rpow_two, sq_abs]
    calc |τ| = (|τ| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul (abs_nonneg τ)]; norm_num
      _ ≤ x ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hsq_abs (by norm_num)
  have hτ_δ : |τ| ^ δ ≤ |τ| ^ ε := Real.rpow_le_rpow_of_exponent_le hτ.le hδ_le_ε
  have hτ_1mδ : |τ| ^ (1 - δ) ≤ x ^ (1 / 2 - δ / 2) := by
    calc |τ| ^ (1 - δ) ≤ (x ^ (1 / 2 : ℝ)) ^ (1 - δ) :=
          Real.rpow_le_rpow (abs_nonneg τ) hτ_le_sqrt (by linarith)
      _ = x ^ (1 / 2 - δ / 2) := by rw [← Real.rpow_mul hx0.le]; congr 1; ring
  have hlog_rpow : (Real.log x) ^ 2 ≤ (4 / δ) ^ 2 * x ^ (δ / 2) := by
    have h1 : Real.log x ≤ (4 / δ) * x ^ (δ / 4) := by
      calc Real.log x ≤ x ^ (δ / 4) / (δ / 4) :=
            log_le_rpow_div (by linarith : (1 : ℝ) ≤ x) (by positivity)
        _ = (4 / δ) * x ^ (δ / 4) := by ring
    calc (Real.log x) ^ 2 ≤ ((4 / δ) * x ^ (δ / 4)) ^ 2 := pow_le_pow_left₀ hlogx_pos.le h1 2
      _ = (4 / δ) ^ 2 * (x ^ (δ / 4)) ^ (2 : ℝ) := by rw [mul_pow, Real.rpow_two]
      _ = (4 / δ) ^ 2 * x ^ (δ / 2) := by rw [← Real.rpow_mul hx0.le]; congr 2; ring
  have hprod : |τ| * (Real.log x) ^ 2 ≤ (4 / δ) ^ 2 * |τ| ^ ε * x ^ (1 / 2 : ℝ) := by
    have hsplit_τ : |τ| = |τ| ^ δ * |τ| ^ (1 - δ) := by
      rw [← Real.rpow_add hτ0, add_sub_cancel, Real.rpow_one]
    have hsplit_x : x ^ (1 / 2 - δ / 2) * x ^ (δ / 2) = x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    calc |τ| * (Real.log x) ^ 2
        = (|τ| ^ δ * |τ| ^ (1 - δ)) * (Real.log x) ^ 2 := by rw [← hsplit_τ]
      _ ≤ (|τ| ^ ε * x ^ (1 / 2 - δ / 2)) * ((4 / δ) ^ 2 * x ^ (δ / 2)) :=
          mul_le_mul (mul_le_mul hτ_δ hτ_1mδ (by positivity) (by positivity))
            hlog_rpow (sq_nonneg _) (by positivity)
      _ = (4 / δ) ^ 2 * |τ| ^ ε * (x ^ (1 / 2 - δ / 2) * x ^ (δ / 2)) := by ring
      _ = (4 / δ) ^ 2 * |τ| ^ ε * x ^ (1 / 2 : ℝ) := by rw [hsplit_x]
  calc ‖zetaZeroOrdError x τ‖
      ≤ 65 * (1 / Real.log 2 + 1) * (|τ| * (Real.log x) ^ 2) :=
        norm_zetaZeroOrdError_le_mul_tau_log_sq hx hτ.le
    _ ≤ 65 * (1 / Real.log 2 + 1) * ((4 / δ) ^ 2 * |τ| ^ ε * x ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 65 * (1 / Real.log 2 + 1) * (4 / δ) ^ 2 * |τ| ^ ε * x ^ (1 / 2 : ℝ) := by ring

/-- Unconditional validity of $\mathrm{LH}(\gamma)$ in the polynomial range
`τ ^ 2 ≤ x ≤ |τ| ^ B` for every `B ≥ 2`, with an implicit constant depending only on `ε > 0`. -/
theorem exists_norm_zetaZeroOrdError_le_of_sq_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B → ∀ x τ : ℝ,
      2 ≤ x → τ ^ 2 ≤ x → x ≤ |τ| ^ B →
        ‖zetaZeroOrdError x τ‖ ≤ C * |τ| ^ ε * x ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_zetaZeroOrdError_le_of_sq_le ε hε
  exact ⟨C, hC_pos, fun B hB x τ hx hsq hxr ↦
    hC x τ hx (one_lt_abs_tau_of_rpow_ge_two (by linarith) hx hxr) hsq⟩

/-- Reduction of `ZetaZeroOrdinateLindelofHypothesis` from all polynomial ranges `2 ≤ x ≤ |τ| ^ B`
(`B > 0`) to the quadratic range `2 ≤ x ≤ τ ^ 2`. -/
theorem zetaZeroOrdinateLindelofHypothesis_iff_le_sq :
    ZetaZeroOrdinateLindelofHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ,
        2 ≤ x → x ≤ τ ^ 2 → ‖zetaZeroOrdError x τ‖ ≤ C * |τ| ^ ε * x ^ (1 / 2 : ℝ) := by
  rw [zetaZeroOrdinateLindelofHypothesis_iff]
  constructor
  · intro hLH ε hε
    obtain ⟨C, hC_pos, hC⟩ := hLH ε hε
    exact ⟨C, hC_pos, fun x τ hx hsq ↦ hC 2 two_pos x τ hx (by rwa [Real.rpow_two, sq_abs])⟩
  · intro hsq_bd ε hε
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := hsq_bd ε hε
    obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_norm_zetaZeroOrdError_le_of_sq_le ε hε
    refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁_pos, fun B hB x τ hx hxr ↦ ?_⟩
    have hτ1 : 1 < |τ| := one_lt_abs_tau_of_rpow_ge_two hB hx hxr
    rcases le_total x (τ ^ 2) with hle | hge
    · exact (hC₁ x τ hx hle).trans <|
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
    · exact (hC₂ x τ hx hτ1 hge).trans <|
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)

/-- Equivalence of `ZetaZeroOrdinateLindelofHypothesis` (where `C` depends only on `ε > 0`) with
the formulation allowing `C` to depend on both `B > 0` and `ε > 0`. -/
theorem zetaZeroOrdinateLindelofHypothesis_iff_per_exponent :
    ZetaZeroOrdinateLindelofHypothesis ↔
      ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ,
        2 ≤ x → x ≤ |τ| ^ B → ‖zetaZeroOrdError x τ‖ ≤ C * |τ| ^ ε * x ^ (1 / 2 : ℝ) := by
  constructor
  · intro hLH B hB ε hε
    obtain ⟨C, hC_pos, hC⟩ := zetaZeroOrdinateLindelofHypothesis_iff.mp hLH ε hε
    exact ⟨C, hC_pos, fun x τ hx hxr ↦ hC B hB x τ hx hxr⟩
  · intro hper
    rw [zetaZeroOrdinateLindelofHypothesis_iff_le_sq]
    intro ε hε
    obtain ⟨C, hC_pos, hC⟩ := hper 2 two_pos ε hε
    exact ⟨C, hC_pos, fun x τ hx hsq ↦ hC x τ hx (by rwa [Real.rpow_two, sq_abs])⟩

/-- Unconditional $A = 1/2$ convexity bound on `zetaZeroOrdError x τ` across the entire remaining
range `2 ≤ x ≤ τ ^ 2`: for every `ε > 0`, there exists `C > 0` such that
`‖zetaZeroOrdError x τ‖ ≤ C * |τ| ^ (1 / 2 + ε) * x ^ (1 / 2)`. -/
theorem exists_norm_zetaZeroOrdError_le_half_add (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x τ : ℝ,
      2 ≤ x → x ≤ τ ^ 2 →
        ‖zetaZeroOrdError x τ‖ ≤ C * |τ| ^ (1 / 2 + ε) * x ^ (1 / 2 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C₁ : ℝ := 100 / ε
  set C₂ : ℝ := 65 * (1 / Real.log 2 + 1) * (16 / ε ^ 2)
  refine ⟨max C₁ C₂, lt_max_of_lt_left (by positivity), fun x τ hx hsq ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hsq_rpow : x ≤ |τ| ^ (2 : ℝ) := by rwa [Real.rpow_two, sq_abs]
  have hτ1 : 1 < |τ| := one_lt_abs_tau_of_rpow_ge_two two_pos hx hsq_rpow
  have hτ0 : 0 < |τ| := zero_lt_one.trans hτ1
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_le : Real.log x ≤ 2 * Real.log |τ| := by
    have h := Real.log_le_log hx0 hsq_rpow
    rwa [Real.log_rpow hτ0] at h
  have hpow_add : |τ| ^ (1 / 2 : ℝ) * |τ| ^ ε = |τ| ^ (1 / 2 + ε) :=
    (Real.rpow_add hτ0 (1 / 2 : ℝ) ε).symm
  rcases le_total x |τ| with hxτ | hτx
  · have hsqrt : x ^ (1 / 2 : ℝ) ≤ |τ| ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hx0.le hxτ (by norm_num)
    have hlog_τ : Real.log |τ| ≤ (1 / ε) * |τ| ^ ε := by
      simpa [div_eq_inv_mul] using log_le_rpow_div hτ1.le hε
    have hx_split : x = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    calc ‖zetaZeroOrdError x τ‖
        ≤ 50 * x * Real.log x := norm_zetaZeroOrdError_le_mul_x_log hx τ
      _ = 50 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) * Real.log x := by rw [← hx_split]
      _ ≤ 50 * (|τ| ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) * (2 * ((1 / ε) * |τ| ^ ε)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hsqrt (by positivity)) (by norm_num))
            (hlogx_le.trans (mul_le_mul_of_nonneg_left hlog_τ zero_le_two))
            hlogx_pos.le (by positivity)
      _ = C₁ * (|τ| ^ (1 / 2 : ℝ) * |τ| ^ ε) * x ^ (1 / 2 : ℝ) := by dsimp [C₁]; ring
      _ = C₁ * |τ| ^ (1 / 2 + ε) * x ^ (1 / 2 : ℝ) := by rw [hpow_add]
      _ ≤ max C₁ C₂ * |τ| ^ (1 / 2 + ε) * x ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  · have hsqrt : |τ| ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hτ0.le hτx (by norm_num)
    have hτ_split : |τ| = |τ| ^ (1 / 2 : ℝ) * |τ| ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hτ0]; norm_num
    have hlog_sq : (Real.log x) ^ 2 ≤ (16 / ε ^ 2) * |τ| ^ ε := by
      have h1 : Real.log |τ| ≤ (2 / ε) * |τ| ^ (ε / 2) := by
        calc Real.log |τ| ≤ |τ| ^ (ε / 2) / (ε / 2) := log_le_rpow_div hτ1.le (half_pos hε)
          _ = (2 / ε) * |τ| ^ (ε / 2) := by ring
      have h2 : Real.log x ≤ (4 / ε) * |τ| ^ (ε / 2) := by
        calc Real.log x ≤ 2 * Real.log |τ| := hlogx_le
          _ ≤ 2 * ((2 / ε) * |τ| ^ (ε / 2)) := mul_le_mul_of_nonneg_left h1 zero_le_two
          _ = (4 / ε) * |τ| ^ (ε / 2) := by ring
      calc (Real.log x) ^ 2 ≤ ((4 / ε) * |τ| ^ (ε / 2)) ^ 2 :=
            pow_le_pow_left₀ hlogx_pos.le h2 2
        _ = (16 / ε ^ 2) * (|τ| ^ (ε / 2)) ^ (2 : ℝ) := by rw [mul_pow, Real.rpow_two]; ring
        _ = (16 / ε ^ 2) * |τ| ^ ε := by rw [← Real.rpow_mul hτ0.le]; congr 2; ring
    calc ‖zetaZeroOrdError x τ‖
        ≤ 65 * (1 / Real.log 2 + 1) * (|τ| * (Real.log x) ^ 2) :=
          norm_zetaZeroOrdError_le_mul_tau_log_sq hx hτ1.le
      _ = 65 * (1 / Real.log 2 + 1) *
            ((|τ| ^ (1 / 2 : ℝ) * |τ| ^ (1 / 2 : ℝ)) * (Real.log x) ^ 2) := by rw [← hτ_split]
      _ ≤ 65 * (1 / Real.log 2 + 1) *
            ((|τ| ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) * ((16 / ε ^ 2) * |τ| ^ ε)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by positivity)) hlog_sq
              (sq_nonneg _) (by positivity))
            (by positivity)
      _ = C₂ * (|τ| ^ (1 / 2 : ℝ) * |τ| ^ ε) * x ^ (1 / 2 : ℝ) := by dsimp [C₂]; ring
      _ = C₂ * |τ| ^ (1 / 2 + ε) * x ^ (1 / 2 : ℝ) := by rw [hpow_add]
      _ ≤ max C₁ C₂ * |τ| ^ (1 / 2 + ε) * x ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)

end Papers.arxiv_2505_14228

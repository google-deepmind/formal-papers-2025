module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Fuchs, "The Fejér-Dirichlet Lift:
   Entire Functions and $ζ$-Factorization Identities", arXiv:2509.12297 (v1),
   https://arxiv.org/abs/2509.12297v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12297.AlternatingRegime
public import Papers.arxiv_2509_12297.FejerKernelBounds
public import Papers.arxiv_2509_12297.LerchNegativeRegime
public import Papers.arxiv_2509_12297.TangentMatched

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Additional Source Discrepancy Witnesses (arXiv:2509.12297v1)

This module establishes genuine-carrier witnesses, proved under standard Lean axioms, for statement
and proof-step discrepancies in `fejer_kernel_lift.tex`
(`arXiv:2509.12297v1`) across local prime curvature, integer Taylor expansions of $\phi_i$,
rational-angle Lerch--$L$ identities, real-axis phase-locking relations, and the Appendix G
alternating renormalization formula. Every witness is evaluated on concrete parameters satisfying
all standing hypotheses of the corresponding section.

## Main declarations

* `prop_local_nonneg_second_deriv_ne`, `prop_local_nonneg_false_q2_p2`,
  `prop_local_nonneg_sign_reversal_q10_p2`: witnesses for `prop:local-nonneg` showing that
  $(\mathfrak{F}^{\sharp})''(p, q) \ne 2(q - 1)q K(q, p)$ for all $q > 1$ and $p \in \mathbb{N}$,
  that both curvatures and $\mathfrak{F}^{\sharp}(x, 2)$ immediately to the left of $p = 2$ are
  strictly negative at $q = 2$, and that $K(10, 2) < 0 < K^{\sharp}(10, 2)$ at $q = 10, p = 2$.
* `lem_second_derivatives_item1_not_O_eta_four`: witness at $m = 2, i = 3$ (`lem:second-derivatives`
  item 1) showing $\phi_3'''(2) \ne 0$ and refuting an $O(\eta^4)$ two-sided Taylor remainder.
* `literalLerchLUnitSum`, `literalLerchLUnitSum_def`,
  `prop_lerch_L_unit_literal_false_coprime`,
  `prop_lerch_L_unit_totient_only_false_noncoprime`: literal Gauss-sum $L$-combination from
  `prop:lerch-L-unit` and witnesses at $(m, a, s) = (2, 1, 2)$ and $(4, 2, 2)$.
* `prop_lerch_deformation_missing_m_pow_false`: witness at $(R, m, a, s) = (2, 2, 1, 2)$ showing
  that omitting $m^{-s}$ in `prop:lerch-deformation` alters a nonzero value by a factor of $4$.
* `prop_phase_locking_cos_zero_spurious`: witness at $q = -1, x = 1 / 2$ complementing
  `sharpIndicator_two_mul_exp_pi_div_four_three_eq_zero_and_phase_locking_fails` on
  `prop:phase-locking` when $\cos(\theta x) = 0$.
* `prop_qminus1_appendix_missing_two_false`: witness at $z = 2$ for the omitted factor $2$ in the
  Appendix G renormalization display of `prop:qminus1-entire-sym`.

## Source correspondence

* Section 4.6 (`prop:local-nonneg`, `fejer_kernel_lift.tex` L1059--1074).
* Section 6.3 (`prop:lerch-L-unit` L1492, `prop:lerch-deformation` L1511,
  `prop:phase-locking` L1570).
* Appendices D and F (`app:standard-tools` L2099, `lem:second-derivatives` item 1 L2570).
* Appendix G (`app:q-negative`, `prop:qminus1-entire-sym` proof display L2855).

## Formalization Notes

* `prop:local-nonneg` (L1059--1074): subtracting $C''(p) = -(\log q)^2 q^{-p}$ flips the sign of
  $(\log q)^2 q^{-p}$ in $(\mathfrak{F}^{\sharp})''(p, q) = 2(q - 1)q K^{\sharp}(q, p)$, and at
  $(q, p) = (2, 2)$ both $K(2, 2) < 0$ and $K^{\sharp}(2, 2) < 0$, so
  $\mathfrak{F}^{\sharp}(x, 2) < 0$ on $(2 - \delta_0, 2)$ for small $\delta_0 > 0$.
* `lem:second-derivatives` item 1 (L2570) and `app:standard-tools` (L2099): when $i \nmid m$ and
  $i \nmid 2m$ (such as $m = 2, i = 3$), $\phi_i'''(m) \ne 0$, so the local expansion around $m$
  has $O(|\eta|^3)$ remainder rather than $O(\eta^4)$.
* `prop:lerch-L-unit` (L1492): the displayed character sum carries an extra factor $m^{-s}$, omits
  $\varphi(m)^{-1}$, and omits the non-coprime divisor split over $d \mid m$.
* `prop:lerch-deformation` (L1511): the displayed Lerch sum omits the factor $m^{-s}$ derived in
  its proof sketch (L1521).
* `prop:phase-locking` (L1570): in addition to requiring $\mathrm{Im}\,S_q(x) = 0$ (witnessed for
  complex $q$ by `sharpIndicator_two_mul_exp_pi_div_four_three_eq_zero_and_phase_locking_fails`),
  dividing the sine-cosine relation by $\cos(\theta x)$ is singular at $\cos(\theta x) = 0$.
* Appendix G (`prop:qminus1-entire-sym` L2855): the displayed limit formula for
  $\mathfrak{S}(z, -1)$ omits the prefactor $2$ from L2847 before the renormalized series.
-/

public section

namespace Papers.arxiv_2509_12297

open Complex Real Finset Filter Set
open scoped Topology

/-! ### 1. Curvature Sign and Small-Prime Negativity (`prop:local-nonneg`) -/

/-- For every real $q > 1$ and every $p \in \mathbb{N}$, the second derivative of
$\mathfrak{F}^{\sharp}(\cdot, q)$ at $p$ is strictly larger than, and hence unequal to,
$2(q - 1)q K(q, p)$ because subtracting $C''(p) = -(\log q)^2 q^{-p}$ contributes
$+(\log q)^2 q^{-p}$ rather than $-(\log q)^2 q^{-p}$. -/
theorem prop_local_nonneg_second_deriv_ne {q : ℝ} (hq : 1 < q) (p : ℕ) :
    iteratedDeriv 2 (sharpIndicatorReal q) (p : ℝ) ≠
      2 * (q - 1) * q * curvatureK q p :=
  (iteratedDeriv_two_sharpIndicatorReal_gt hq p).ne'

private lemma iteratedDeriv_two_phiReal_at_two_two :
    iteratedDeriv 2 (fun x ↦ phiReal x 2) (2 : ℝ) = -π ^ 2 / 2 := by
  have h := iteratedDeriv_two_phiReal_of_dvd (m := 2) (i := 2) (by decide) (dvd_refl 2)
  norm_num at h ⊢
  linarith

private lemma iteratedDeriv_two_phiReal_at_two_three :
    iteratedDeriv 2 (fun x ↦ phiReal x 3) (2 : ℝ) = 8 * π ^ 2 / 27 := by
  have h := iteratedDeriv_two_phiReal_of_not_dvd (m := 2) (i := 3) (by decide) (by decide)
  have hsin : Real.sin (π * ((2 : ℤ) : ℝ) / (3 : ℕ)) ^ 2 = 3 / 4 := by
    have harg : π * ((2 : ℤ) : ℝ) / (3 : ℕ) = π - π / 3 := by push_cast; ring
    rw [harg, Real.sin_pi_sub, Real.sq_sin_pi_div_three]
  rw [hsin] at h
  norm_num at h ⊢
  linarith

private lemma not_dvd_two_of_ge_three {i : ℕ} (hi : 3 ≤ i) : ¬ ((i : ℤ) ∣ (2 : ℤ)) := by
  intro hdvd
  have hnat : i ∣ 2 := Int.ofNat_dvd.mp hdvd
  have hle : i ≤ 2 := Nat.le_of_dvd (by decide) hnat
  omega

private lemma sharpCurvature_two_two_neg : sharpCurvature 2 2 < 0 := by
  have hq : (1 : ℝ) < 2 := by norm_num
  let f : ℕ → ℝ := fun i ↦
    if i < 2 then 0 else (2 : ℝ) ^ (-(i : ℝ)) * iteratedDeriv 2 (fun t ↦ phiReal t i) (2 : ℝ)
  have hf_sum : Summable f := summable_iteratedDeriv_rawSumReal_term hq 2 (2 : ℝ)
  have hf2 : f 2 = -π ^ 2 / 8 := by
    dsimp [f]
    rw [iteratedDeriv_two_phiReal_at_two_two]
    norm_num
    ring
  have hf3 : f 3 = π ^ 2 / 27 := by
    dsimp [f]
    rw [iteratedDeriv_two_phiReal_at_two_three]
    norm_num
    ring
  have htail_sum : Summable (fun j : ℕ ↦ (2 : ℝ) ^ (-((j + 4 : ℕ) : ℝ)) * (π ^ 2 / 2)) :=
    ((summable_nat_add_iff 4).mpr (summable_rpow_neg_of_one_lt_real hq)).mul_right _
  have htail_eq :
      (∑' j : ℕ, (2 : ℝ) ^ (-((j + 4 : ℕ) : ℝ)) * (π ^ 2 / 2)) = π ^ 2 / 16 := by
    have hrew : (fun j : ℕ ↦ (2 : ℝ) ^ (-((j + 4 : ℕ) : ℝ)) * (π ^ 2 / 2)) =
        fun j : ℕ ↦ (1 / 2 : ℝ) ^ j * (π ^ 2 / 32) := by
      ext j
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, pow_add]
      norm_num
      ring
    rw [hrew, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have htail_le : ∑' j : ℕ, f (j + 4) ≤ π ^ 2 / 16 := by
    rw [← htail_eq]
    refine ((summable_nat_add_iff 4).mpr hf_sum).tsum_le_tsum (fun j ↦ ?_) htail_sum
    dsimp [f]
    exact mul_le_mul_of_nonneg_left
      (iteratedDeriv_two_phiReal_le_of_not_dvd (m := 2) (by omega)
        (not_dvd_two_of_ge_three (by omega)))
      (by positivity)
  have hraw_le : iteratedDeriv 2 (rawSumReal 2) (2 : ℝ) ≤ -(11 / 432 : ℝ) * π ^ 2 := by
    rw [iteratedDeriv_rawSumReal_eq_tsum hq 2 (2 : ℝ)]
    change ∑' i : ℕ, f i ≤ _
    rw [← hf_sum.sum_add_tsum_nat_add 4]
    have hhead : ∑ i ∈ Finset.range 4, f i = -π ^ 2 / 8 + π ^ 2 / 27 := by
      have hf0 : f 0 = 0 := by simp [f]
      have hf1 : f 1 = 0 := by simp [f]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hf0, hf1, hf2, hf3]
    linarith
  have hlog_sq : (Real.log 2) ^ 2 * (2 : ℝ) ^ (-(2 : ℝ)) < 49 / 400 := by
    have hlo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hhi : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    have hsq : (Real.log 2) ^ 2 < 49 / 100 := by nlinarith
    have hpow : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by norm_num
    rw [hpow]
    linarith
  have hpi2 : 9 < π ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [sharpCurvature_def]
  simp only [Nat.cast_ofNat]
  linarith

/-- Witness at $q = 2$ and the prime $p = 2$ (`prop:local-nonneg`): both $K(2, 2) < 0$ and
$K^{\sharp}(2, 2) < 0$, so $(\mathfrak{F}^{\sharp})''(2, 2) < 0$ and there exists $\delta_0 > 0$
such that $\mathfrak{F}^{\sharp}(x, 2) < 0$ for every $x \in (2 - \delta_0, 2)$. -/
theorem prop_local_nonneg_false_q2_p2 :
    (1 : ℝ) < 2 ∧ Nat.Prime 2 ∧
      curvatureK 2 2 < 0 ∧
      sharpCurvature 2 2 < 0 ∧
      iteratedDeriv 2 (sharpIndicatorReal 2) (2 : ℝ) < 0 ∧
      ∃ δ₀ > 0, ∀ x ∈ Set.Ioo (2 - δ₀) 2, sharpIndicatorReal 2 x < 0 := by
  have hq : (1 : ℝ) < 2 := by norm_num
  have hp : Nat.Prime 2 := Nat.prime_two
  have hsharp : sharpCurvature 2 2 < 0 := sharpCurvature_two_two_neg
  have hcurv : curvatureK 2 2 < 0 := (curvatureK_lt_sharpCurvature hq 2).trans hsharp
  have hd2 : iteratedDeriv 2 (sharpIndicatorReal 2) (2 : ℝ) < 0 := by
    have h := iteratedDeriv_two_sharpIndicatorReal_intCast hq 2
    norm_num at h ⊢
    linarith
  refine ⟨hq, hp, hcurv, hsharp, hd2, ?_⟩
  have hC3 : 0 < C3Tot 2 := C3Tot_pos hq
  have hneg_pos : 0 < -sharpCurvature 2 2 := neg_pos.mpr hsharp
  let δ₀ : ℝ := min 1 (3 * (-sharpCurvature 2 2) / C3Tot 2)
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (div_pos (mul_pos (by norm_num) hneg_pos) hC3)
  refine ⟨δ₀, hδ₀_pos, fun x hx ↦ ?_⟩
  have hδ₀_le1 : δ₀ ≤ 1 := min_le_left _ _
  have hδ₀_rat : δ₀ ≤ 3 * (-sharpCurvature 2 2) / C3Tot 2 := min_le_right _ _
  have hxne : (2 : ℝ) ≠ x := hx.2.ne'
  have hcd : ContDiffOn ℝ (2 + 1) (sharpIndicatorReal 2) (Set.uIcc (2 : ℝ) x) :=
    (contDiff_sharpIndicatorReal hq).contDiffOn
  obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hxne hcd
  have htw : taylorWithinEval (sharpIndicatorReal 2) 2 (Set.uIcc (2 : ℝ) x) (2 : ℝ) x =
      2 * sharpCurvature 2 2 * (2 - x) ^ 2 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hu := uniqueDiffOn_uIcc hxne
    have hp_mem : (2 : ℝ) ∈ Set.uIcc (2 : ℝ) x := Set.left_mem_uIcc
    have hid0 : iteratedDerivWithin 0 (sharpIndicatorReal 2) (Set.uIcc (2 : ℝ) x) (2 : ℝ) =
        sharpIndicatorReal 2 (2 : ℝ) := by simp [iteratedDerivWithin_zero]
    have hid1 : iteratedDerivWithin 1 (sharpIndicatorReal 2) (Set.uIcc (2 : ℝ) x) (2 : ℝ) =
        deriv (sharpIndicatorReal 2) (2 : ℝ) := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu
        (contDiff_sharpIndicatorReal hq (n := (1 : ℕ))).contDiffAt hp_mem, iteratedDeriv_one]
    have hid2 : iteratedDerivWithin 2 (sharpIndicatorReal 2) (Set.uIcc (2 : ℝ) x) (2 : ℝ) =
        iteratedDeriv 2 (sharpIndicatorReal 2) (2 : ℝ) :=
      iteratedDerivWithin_eq_iteratedDeriv hu
        (contDiff_sharpIndicatorReal hq (n := (2 : ℕ))).contDiffAt hp_mem
    have hval : sharpIndicatorReal 2 (2 : ℝ) = 0 := by
      simpa using sharpIndicatorReal_eq_zero_of_prime hq hp
    have hd1 : deriv (sharpIndicatorReal 2) (2 : ℝ) = 0 := by
      simpa using deriv_sharpIndicatorReal_intCast hq (2 : ℤ)
    have hd2_eq : iteratedDeriv 2 (sharpIndicatorReal 2) (2 : ℝ) = 4 * sharpCurvature 2 2 := by
      have h := iteratedDeriv_two_sharpIndicatorReal_intCast hq 2
      norm_num at h ⊢
      linarith
    rw [hid0, hid1, hid2, hval, hd1, hd2_eq]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, smul_eq_mul,
      Nat.factorial_one, pow_one, mul_zero, add_zero, zero_add, Nat.factorial_two]
    norm_num
    ring
  rw [htw] at hrem
  have hx'_nonneg : 0 ≤ x' := by
    have hx'_mem := Set.uIoo_subset_uIcc_self hx'
    rw [Set.mem_uIcc] at hx'_mem
    rcases hx'_mem with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [hx.1]
  have hd3 := abs_iteratedDeriv_three_sharpIndicatorReal_le hq hx'_nonneg
  have hpx_pos : 0 < 2 - x := sub_pos.mpr hx.2
  have habs : |sharpIndicatorReal 2 x - 2 * sharpCurvature 2 2 * (2 - x) ^ 2| ≤
      2 * (C3Tot 2 / 6) * (2 - x) ^ 3 := by
    rw [hrem, abs_div, abs_mul, abs_pow,
      show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num,
      abs_of_pos (by norm_num : (0 : ℝ) < 6),
      show |x - 2| = 2 - x by rw [← abs_neg, neg_sub, abs_of_pos hpx_pos]]
    calc |iteratedDeriv 3 (sharpIndicatorReal 2) x'| * (2 - x) ^ 3 / 6
      _ ≤ ((2 - 1) * 2 * C3Tot 2) * (2 - x) ^ 3 / 6 := by gcongr
      _ = 2 * (C3Tot 2 / 6) * (2 - x) ^ 3 := by ring
  have hup := (abs_le.mp habs).2
  have hrem_lt : (C3Tot 2 / 6) * (2 - x) < (-sharpCurvature 2 2) / 2 := by
    have hlt : 2 - x < δ₀ := by linarith [hx.1]
    calc (C3Tot 2 / 6) * (2 - x)
      _ < (C3Tot 2 / 6) * δ₀ := mul_lt_mul_of_pos_left hlt (by positivity)
      _ ≤ (C3Tot 2 / 6) * (3 * (-sharpCurvature 2 2) / C3Tot 2) := by gcongr
      _ = (-sharpCurvature 2 2) / 2 := by field_simp [hC3.ne']; ring
  have hcoeff_neg : sharpCurvature 2 2 + (C3Tot 2 / 6) * (2 - x) < 0 := by linarith
  have hsq_pos : 0 < (2 - x) ^ 2 := sq_pos_of_pos hpx_pos
  have hprod_neg : 2 * (sharpCurvature 2 2 + (C3Tot 2 / 6) * (2 - x)) * (2 - x) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hsq_pos
  nlinarith

/-- Sign-reversal witness at $q = 10$ and the prime $p = 2$ (`prop:local-nonneg`):
$K(10, 2) < 0$ whereas $0 < K^{\sharp}(10, 2)$, so flipping the sign of $(\log q)^2 q^{-p}$
reverses the sign of the second derivative itself. -/
theorem prop_local_nonneg_sign_reversal_q10_p2 :
    (1 : ℝ) < 10 ∧ Nat.Prime 2 ∧
      curvatureK 10 2 < 0 ∧ 0 < sharpCurvature 10 2 := by
  have hq : (1 : ℝ) < 10 := by norm_num
  let g : ℕ → ℝ := fun i ↦
    if i < 2 then 0 else (10 : ℝ) ^ (-(i : ℝ)) * iteratedDeriv 2 (fun t ↦ phiReal t i) (2 : ℝ)
  have hg_sum : Summable g := summable_iteratedDeriv_rawSumReal_term hq 2 (2 : ℝ)
  have hg2 : g 2 = -π ^ 2 / 200 := by
    dsimp [g]
    rw [iteratedDeriv_two_phiReal_at_two_two]
    norm_num
    ring
  have hhead : ∑ i ∈ Finset.range 3, g i = -π ^ 2 / 200 := by
    have hg0 : g 0 = 0 := by simp [g]
    have hg1 : g 1 = 0 := by simp [g]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hg0, hg1, hg2]
  have htail_nonneg : 0 ≤ ∑' i : ℕ, g (i + 3) := by
    refine tsum_nonneg fun j ↦ ?_
    dsimp [g]
    exact mul_nonneg (by positivity)
      (iteratedDeriv_two_phiReal_pos_of_not_dvd (m := 2) (by omega)
        (not_dvd_two_of_ge_three (by omega))).le
  have htail_sum : Summable (fun j : ℕ ↦ (10 : ℝ) ^ (-((j + 3 : ℕ) : ℝ)) * (π ^ 2 / 2)) :=
    ((summable_nat_add_iff 3).mpr (summable_rpow_neg_of_one_lt_real hq)).mul_right _
  have htail_eq :
      (∑' j : ℕ, (10 : ℝ) ^ (-((j + 3 : ℕ) : ℝ)) * (π ^ 2 / 2)) = π ^ 2 / 1800 := by
    have hrew : (fun j : ℕ ↦ (10 : ℝ) ^ (-((j + 3 : ℕ) : ℝ)) * (π ^ 2 / 2)) =
        fun j : ℕ ↦ (1 / 10 : ℝ) ^ j * (π ^ 2 / 2000) := by
      ext j
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, pow_add]
      norm_num
      ring
    rw [hrew, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have htail_le : ∑' i : ℕ, g (i + 3) ≤ π ^ 2 / 1800 := by
    rw [← htail_eq]
    refine ((summable_nat_add_iff 3).mpr hg_sum).tsum_le_tsum (fun j ↦ ?_) htail_sum
    dsimp [g]
    exact mul_le_mul_of_nonneg_left
      (iteratedDeriv_two_phiReal_le_of_not_dvd (m := 2) (by omega)
        (not_dvd_two_of_ge_three (by omega)))
      (by positivity)
  have hcurv_neg : curvatureK 10 2 < 0 := by
    rw [curvatureK_def]
    simp only [Nat.cast_ofNat]
    change (1 / 2) * ((∑' i : ℕ, g i) - (10 : ℝ) ^ (-2 : ℝ) * (Real.log 10) ^ 2) < 0
    rw [← hg_sum.sum_add_tsum_nat_add 3, hhead]
    have hpi2 : 0 < π ^ 2 := sq_pos_of_pos Real.pi_pos
    have hlog_nn : 0 ≤ (10 : ℝ) ^ (-2 : ℝ) * (Real.log 10) ^ 2 := by positivity
    nlinarith
  have hsharp_pos : 0 < sharpCurvature 10 2 := by
    rw [sharpCurvature_def]
    simp only [Nat.cast_ofNat]
    rw [iteratedDeriv_rawSumReal_eq_tsum hq 2 (2 : ℝ)]
    change 0 < (1 / 2) * ((∑' i : ℕ, g i) + (Real.log 10) ^ 2 * (10 : ℝ) ^ (-2 : ℝ))
    rw [← hg_sum.sum_add_tsum_nat_add 3, hhead]
    have hlog10 : (23 / 10 : ℝ) < Real.log 10 := by
      have h10 : (10 : ℝ) = 2 * 5 := by norm_num
      have h2 := (abs_le.mp Real.log_two_near_10).1
      have h5 := (abs_le.mp Real.log_five_near_10).1
      rw [h10, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    have hlog_sq : (529 / 10000 : ℝ) < (Real.log 10) ^ 2 * (10 : ℝ) ^ (-2 : ℝ) := by
      have hsq : (23 / 10 : ℝ) ^ 2 < (Real.log 10) ^ 2 := by nlinarith
      have hpow : (10 : ℝ) ^ (-2 : ℝ) = 1 / 100 := by norm_num
      rw [hpow]
      linarith
    have hpi_ub : π ^ 2 / 200 < 5 / 100 := by
      have hpi : π < 315 / 100 := by linarith [Real.pi_lt_d2]
      have hpi0 : 0 < π := Real.pi_pos
      nlinarith
    linarith
  exact ⟨hq, Nat.prime_two, hcurv_neg, hsharp_pos⟩

/-! ### 2. Nonzero Cubic Taylor Term of $\phi_i$ (`lem:second-derivatives` item 1) -/

/-- At $m = 2 \ge 2$ and $i = 3$ ($3 \nmid 2$), the third derivative $\phi_3'''(2)$ is strictly
nonzero, so the quadratic expansion of $\phi_3(2 + \eta)$ in `lem:second-derivatives` item 1 does
not satisfy an $O(\eta^4)$ two-sided remainder bound near $\eta = 0$. -/
theorem lem_second_derivatives_item1_not_O_eta_four :
    (2 : ℤ) ≤ 2 ∧ ¬ ((3 : ℤ) ∣ 2) ∧
      iteratedDeriv 3 (fun x ↦ phiReal x 3) (2 : ℝ) ≠ 0 ∧
      ¬ ∃ C > 0, ∃ δ > 0, ∀ η : ℝ, |η| < δ →
        |phiReal (2 + η) 3 - (π ^ 2 / (9 * Real.sin (2 * π / 3) ^ 2)) * η ^ 2| ≤ C * η ^ 4 := by
  have hd3_pos : 0 < iteratedDeriv 3 (fun x ↦ phiReal x 3) (2 : ℝ) := by
    have h := iteratedDeriv_three_phiReal_of_not_dvd (m := 2) (i := 3) (by decide) (by decide)
    have hcos : Real.cos (π * ((2 : ℤ) : ℝ) / (3 : ℕ)) = -1 / 2 := by
      have harg : π * ((2 : ℤ) : ℝ) / (3 : ℕ) = π - π / 3 := by push_cast; ring
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    have hsin_pos : 0 < Real.sin (π * ((2 : ℤ) : ℝ) / (3 : ℕ)) := by
      refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
      · push_cast; positivity
      · push_cast; linarith [Real.pi_pos]
    rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by rfl, h, hcos]
    have hnum : 0 < -(12 * π ^ 3 * (-1 / 2)) := by
      rw [show -(12 * π ^ 3 * (-1 / 2)) = 6 * π ^ 3 by ring]
      positivity
    have hden : 0 < ((3 : ℕ) : ℝ) ^ 3 * Real.sin (π * ((2 : ℤ) : ℝ) / (3 : ℕ)) ^ 3 := by
      positivity
    exact div_pos hnum hden
  refine ⟨le_rfl, by decide, hd3_pos.ne', ?_⟩
  rintro ⟨C, hC_pos, δ, hδ_pos, hbd⟩
  let φ : ℝ → ℝ := fun x ↦ phiReal x 3
  let D3 : ℝ := iteratedDeriv 3 φ (2 : ℝ)
  have hD3 : 0 < D3 := hd3_pos
  let M : ℝ := C + (2 * π) ^ 4 / 24
  have hM : 0 < M := by positivity
  let η : ℝ := min (δ / 2) (D3 / (12 * M))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_lt_δ : |η| < δ := by
    rw [abs_of_pos hη_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hη_le_rat : η ≤ D3 / (12 * M) := min_le_right _ _
  have hxne : (2 : ℝ) ≠ 2 + η := by linarith
  have hcd : ContDiffOn ℝ (3 + 1) φ (Set.uIcc (2 : ℝ) (2 + η)) :=
    (contDiff_phiReal 3).contDiffOn
  obtain ⟨x', _, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hxne hcd
  have htw : taylorWithinEval φ 3 (Set.uIcc (2 : ℝ) (2 + η)) (2 : ℝ) (2 + η) =
      (π ^ 2 / (9 * Real.sin (2 * π / 3) ^ 2)) * η ^ 2 + (D3 / 6) * η ^ 3 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hu := uniqueDiffOn_uIcc hxne
    have hmem : (2 : ℝ) ∈ Set.uIcc (2 : ℝ) (2 + η) := Set.left_mem_uIcc
    have hid0 : iteratedDerivWithin 0 φ (Set.uIcc (2 : ℝ) (2 + η)) 2 = φ 2 := by
      simp [iteratedDerivWithin_zero]
    have hid1 : iteratedDerivWithin 1 φ (Set.uIcc (2 : ℝ) (2 + η)) 2 = deriv φ 2 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (contDiff_phiReal 3 (n := (1 : ℕ))).contDiffAt
        hmem, iteratedDeriv_one]
    have hid2 : iteratedDerivWithin 2 φ (Set.uIcc (2 : ℝ) (2 + η)) 2 = iteratedDeriv 2 φ 2 :=
      iteratedDerivWithin_eq_iteratedDeriv hu (contDiff_phiReal 3 (n := (2 : ℕ))).contDiffAt hmem
    have hid3 : iteratedDerivWithin 3 φ (Set.uIcc (2 : ℝ) (2 + η)) 2 = D3 :=
      iteratedDerivWithin_eq_iteratedDeriv hu (contDiff_phiReal 3 (n := (3 : ℕ))).contDiffAt hmem
    have h0 : φ 2 = 0 := by
      dsimp [φ]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, phiReal_natCast 2 (by decide : 1 ≤ 3)]
      exact ite_eq_right_iff.mpr (by decide)
    have h1 : deriv φ 2 = 0 := by
      simpa [φ] using deriv_phiReal_intCast 2 3
    have h2 : iteratedDeriv 2 φ 2 = 2 * π ^ 2 / (9 * Real.sin (2 * π / 3) ^ 2) := by
      have hd2 := iteratedDeriv_two_phiReal_of_not_dvd (m := 2) (i := 3) (by decide) (by decide)
      have harg : π * ((2 : ℤ) : ℝ) / ((3 : ℕ) : ℝ) = 2 * π / 3 := by push_cast; ring
      rw [harg] at hd2
      norm_num at hd2
      exact hd2
    rw [hid0, hid1, hid2, hid3, h0, h1, h2]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, smul_eq_mul,
      Nat.factorial_one, pow_one, mul_zero, add_zero, zero_add, Nat.factorial_two,
      show Nat.factorial 3 = 6 by decide]
    norm_num
    ring
  rw [htw] at hrem
  have hd4 : |iteratedDeriv 4 φ x'| ≤ (2 * π) ^ 4 := abs_iteratedDeriv_phiReal_le 4 x' 3
  have habs_rem : |φ (2 + η) -
      ((π ^ 2 / (9 * Real.sin (2 * π / 3) ^ 2)) * η ^ 2 + (D3 / 6) * η ^ 3)| ≤
      ((2 * π) ^ 4 / 24) * η ^ 4 := by
    rw [hrem, abs_div, abs_mul, abs_pow,
      show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num,
      abs_of_pos (by norm_num : (0 : ℝ) < 24),
      show |2 + η - 2| = η by rw [add_sub_cancel_left, abs_of_pos hη_pos]]
    calc |iteratedDeriv 4 φ x'| * η ^ 4 / 24
      _ ≤ (2 * π) ^ 4 * η ^ 4 / 24 := by gcongr
      _ = ((2 * π) ^ 4 / 24) * η ^ 4 := by ring
  have hO4 := hbd η hη_lt_δ
  have hlow_rem := (abs_le.mp habs_rem).1
  have hup_O4 := (abs_le.mp hO4).2
  have hcube_le : (D3 / 6) * η ^ 3 ≤ M * η ^ 4 := by
    dsimp [M, φ] at *
    linarith
  have hdiv : D3 / 6 ≤ M * η := by
    have hη3_pos : 0 < η ^ 3 := pow_pos hη_pos 3
    have hrew : M * η ^ 4 = (M * η) * η ^ 3 := by ring
    rw [hrew] at hcube_le
    exact le_of_mul_le_mul_right hcube_le hη3_pos
  have hMη : M * η ≤ D3 / 12 := by
    calc M * η ≤ M * (D3 / (12 * M)) := mul_le_mul_of_nonneg_left hη_le_rat hM.le
      _ = D3 / 12 := by field_simp [hM.ne']
  linarith

/-! ### 3. Unit-Circle Gauss-Sum $L$-Combination (`prop:lerch-L-unit`) -/

/-- Literal Gauss-sum $L$-function combination displayed in `prop:lerch-L-unit` (L1492):
$m^{-s} \sum_{\chi \pmod m} \bigl(\sum_{r=1}^m \overline{\chi(r)}\,e^{-2\pi \mathrm{i} a r / m}
\bigr) L(s, \chi)$ for $m \ge 1$. -/
noncomputable def literalLerchLUnitSum (m : ℕ) [NeZero m] (a : ℕ) (s : ℂ) : ℂ :=
  (m : ℂ) ^ (-s) * ∑ χ : DirichletCharacter ℂ m,
    (∑ r ∈ Finset.Icc 1 m,
      star (χ (r : ZMod m)) * Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (r : ℂ) / (m : ℂ))) *
      χ.LFunction s

/-- Definitional unfolding of `literalLerchLUnitSum`. -/
theorem literalLerchLUnitSum_def (m : ℕ) [NeZero m] (a : ℕ) (s : ℂ) :
    literalLerchLUnitSum m a s =
      (m : ℂ) ^ (-s) * ∑ χ : DirichletCharacter ℂ m,
        (∑ r ∈ Finset.Icc 1 m,
          star (χ (r : ZMod m)) *
            Complex.exp (-2 * (π : ℂ) * I * (a : ℂ) * (r : ℂ) / (m : ℂ))) *
          χ.LFunction s := by
  rw [literalLerchLUnitSum]

private lemma dirichletCharacter_mod_two_eq_one (χ : DirichletCharacter ℂ 2) :
    χ = 1 := by
  ext x
  have hx : (x : ZMod 2) = 1 := by revert x; decide
  rw [hx]
  simp

private lemma two_cpow_neg_two : (2 : ℂ) ^ (-2 : ℂ) = 1 / 4 := by
  rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
  norm_num

private lemma four_cpow_neg_two : (4 : ℂ) ^ (-2 : ℂ) = 1 / 16 := by
  rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
  norm_num

private lemma two_cpow_one_sub_two : (2 : ℂ) ^ ((1 : ℂ) - 2) = 1 / 2 := by
  rw [show (1 : ℂ) - 2 = -1 by ring, Complex.cpow_neg_one]
  norm_num

private lemma LFunction_one_mod_two_at_two :
    (1 : DirichletCharacter ℂ 2).LFunction 2 = (π : ℂ) ^ 2 / 8 := by
  have h := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 2)
    (s := 2) (by norm_num)
  have hpf : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
  rw [DirichletCharacter.LFunctionTrivChar, hpf, Finset.prod_singleton, riemannZeta_two] at h
  rw [h, show ((2 : ℕ) : ℂ) = 2 by norm_num, two_cpow_neg_two]
  ring

/-- Coprime witness at $m = 2, a = 1, s = 2$ (`prop:lerch-L-unit` L1492): all standing assumptions
($m \ge 1$, $a \in \{0, 1\}$, $\gcd(a, m) = 1$, $\mathrm{Re}\,s > 1$) hold, the unit-circle
Dirichlet series equals $-\pi^2 / 12$, and `literalLerchLUnitSum 2 1 2` equals $-\pi^2 / 32 \ne
-\pi^2 / 12$ due to the extra prefactor $m^{-s}$. -/
theorem prop_lerch_L_unit_literal_false_coprime :
    1 ≤ (2 : ℕ) ∧ (1 : ℕ) ∈ Finset.range 2 ∧ Nat.Coprime 1 2 ∧ 1 < (2 : ℂ).re ∧
      LSeries (fun n ↦ Complex.exp (-2 * (π : ℂ) * I * (1 : ℂ) * (n : ℂ) / (2 : ℂ))) 2 =
        -(π : ℂ) ^ 2 / 12 ∧
      literalLerchLUnitSum 2 1 2 = -(π : ℂ) ^ 2 / 32 ∧
      LSeries (fun n ↦ Complex.exp (-2 * (π : ℂ) * I * (1 : ℂ) * (n : ℂ) / (2 : ℂ))) 2 ≠
        literalLerchLUnitSum 2 1 2 := by
  have hL :
      LSeries (fun n ↦ Complex.exp (-2 * (π : ℂ) * I * (1 : ℂ) * (n : ℂ) / (2 : ℂ))) 2 =
        -(π : ℂ) ^ 2 / 12 := by
    rw [LSeries_cexp_two_one_eq_neg_dirichletEta (by norm_num : 1 < (2 : ℂ).re),
      two_cpow_one_sub_two, riemannZeta_two]
    ring
  have hlit : literalLerchLUnitSum 2 1 2 = -(π : ℂ) ^ 2 / 32 := by
    rw [literalLerchLUnitSum_def]
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ 2)
      (fun χ _ hne ↦ absurd (dirichletCharacter_mod_two_eq_one χ) hne)
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
    have hicc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
    rw [hicc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have hχ1 : (1 : DirichletCharacter ℂ 2) ((1 : ℕ) : ZMod 2) = 1 := by simp
    have hχ2 : (1 : DirichletCharacter ℂ 2) ((2 : ℕ) : ZMod 2) = 0 :=
      (1 : DirichletCharacter ℂ 2).map_nonunit (by decide)
    have hexp1 : Complex.exp (-2 * (π : ℂ) * I * ((1 : ℕ) : ℂ) * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) =
        -1 := by
      rw [show -2 * (π : ℂ) * I * ((1 : ℕ) : ℂ) * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) =
        -((π : ℂ) * I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hχ1, hχ2, star_one, star_zero, zero_mul, add_zero, one_mul, hexp1,
      LFunction_one_mod_two_at_two, show ((2 : ℕ) : ℂ) = 2 by norm_num, two_cpow_neg_two]
    ring
  have hne : -(π : ℂ) ^ 2 / 12 ≠ -(π : ℂ) ^ 2 / 32 := by
    intro heq
    have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsq0 : (π : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hpi0
    apply hsq0
    linear_combination (-96 / 5 : ℂ) * heq
  exact ⟨by decide, by decide, by decide, by norm_num, hL, hlit, by rw [hL, hlit]; exact hne⟩

private lemma gauss_sum_mod_four_at_two_one :
    (∑ r ∈ Finset.Icc (1 : ℕ) 4,
      star ((1 : DirichletCharacter ℂ 4) (r : ZMod 4)) *
        Complex.exp (-2 * (π : ℂ) * I * (2 : ℂ) * (r : ℂ) / (4 : ℂ))) = -2 := by
  have hicc : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
  rw [hicc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  have h1 : (1 : DirichletCharacter ℂ 4) ((1 : ℕ) : ZMod 4) = 1 := by simp
  have h2 : (1 : DirichletCharacter ℂ 4) ((2 : ℕ) : ZMod 4) = 0 :=
    (1 : DirichletCharacter ℂ 4).map_nonunit (by decide)
  have h3 : (1 : DirichletCharacter ℂ 4) ((3 : ℕ) : ZMod 4) = 1 := MulChar.one_apply (by decide)
  have h4 : (1 : DirichletCharacter ℂ 4) ((4 : ℕ) : ZMod 4) = 0 :=
    (1 : DirichletCharacter ℂ 4).map_nonunit (by decide)
  have hexp1 : Complex.exp (-2 * (π : ℂ) * I * (2 : ℂ) * ((1 : ℕ) : ℂ) / (4 : ℂ)) = -1 := by
    rw [show -2 * (π : ℂ) * I * (2 : ℂ) * ((1 : ℕ) : ℂ) / (4 : ℂ) = -((π : ℂ) * I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hexp3 : Complex.exp (-2 * (π : ℂ) * I * (2 : ℂ) * ((3 : ℕ) : ℂ) / (4 : ℂ)) = -1 := by
    have harg : -2 * (π : ℂ) * I * (2 : ℂ) * ((3 : ℕ) : ℂ) / (4 : ℂ) =
        -((π : ℂ) * I) + ((-1 : ℤ) : ℂ) * (2 * (π : ℂ) * I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [h1, h2, h3, h4, star_one, star_zero, zero_mul, zero_mul, hexp1, hexp3]
  ring

private lemma gauss_sum_mod_four_at_two_of_ne_one {χ : DirichletCharacter ℂ 4} (h1 : χ ≠ 1) :
    (∑ r ∈ Finset.Icc (1 : ℕ) 4,
      star (χ (r : ZMod 4)) * Complex.exp (-2 * (π : ℂ) * I * (2 : ℂ) * (r : ℂ) / (4 : ℂ))) =
      0 := by
  have hicc : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
  rw [hicc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  have hχ1 : χ ((1 : ℕ) : ZMod 4) = 1 := by simp
  have hχ2 : χ ((2 : ℕ) : ZMod 4) = 0 := χ.map_nonunit (by decide)
  have hχ4 : χ ((4 : ℕ) : ZMod 4) = 0 := χ.map_nonunit (by decide)
  have hexp1 : Complex.exp (-2 * (π : ℂ) * I * (2 : ℂ) * ((1 : ℕ) : ℂ) / (4 : ℂ)) = -1 := by
    rw [show -2 * (π : ℂ) * I * (2 : ℂ) * ((1 : ℕ) : ℂ) / (4 : ℂ) = -((π : ℂ) * I) by
      push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hexp3 : Complex.exp (-2 * (π : ℂ) * I * (2 : ℂ) * ((3 : ℕ) : ℂ) / (4 : ℂ)) = -1 := by
    have harg : -2 * (π : ℂ) * I * (2 : ℂ) * ((3 : ℕ) : ℂ) / (4 : ℂ) =
        -((π : ℂ) * I) + ((-1 : ℤ) : ℂ) * (2 * (π : ℂ) * I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hsq : (χ ((3 : ℕ) : ZMod 4)) ^ 2 = 1 := by
    rw [← map_pow, show ((3 : ℕ) : ZMod 4) ^ 2 = 1 by decide, map_one]
  have hne1 : χ ((3 : ℕ) : ZMod 4) ≠ 1 := fun h31 ↦ h1 (by
    ext x
    have hx : (x : ZMod 4) = 1 ∨ (x : ZMod 4) = 3 := by revert x; decide
    rcases hx with hx | hx
    · rw [hx]; simp
    · change χ (x : ZMod 4) = (1 : DirichletCharacter ℂ 4) (x : ZMod 4)
      rw [hx]
      exact h31.trans (MulChar.one_apply (by decide)).symm)
  have hχ3 : χ ((3 : ℕ) : ZMod 4) = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
  rw [hχ1, hχ2, hχ3, hχ4, star_neg, star_one, star_zero, zero_mul, zero_mul, hexp1, hexp3]
  ring

private lemma LFunction_one_mod_four_at_two :
    (1 : DirichletCharacter ℂ 4).LFunction 2 = (π : ℂ) ^ 2 / 8 := by
  have h := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 4)
    (s := 2) (by norm_num)
  have hpf : (4 : ℕ).primeFactors = {2} := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl]
    exact Nat.primeFactors_prime_pow (by decide) Nat.prime_two
  rw [DirichletCharacter.LFunctionTrivChar, hpf, Finset.prod_singleton, riemannZeta_two] at h
  rw [h, show ((2 : ℕ) : ℂ) = 2 by norm_num, two_cpow_neg_two]
  ring

/-- Non-coprime witness at $m = 4, a = 2, s = 2$ ($\gcd(a, m) = 2 > 1$, `prop:lerch-L-unit`
L1492): even after dividing by $\varphi(4) = 2$ and omitting $4^{-s}$, the character sum modulo $4$
captures only odd indices ($\gcd(n, 4) = 1$) and evaluates to $-\pi^2 / 8$, whereas the full
Dirichlet series equals $-\pi^2 / 12$ (and `literalLerchLUnitSum 4 2 2` equals $-\pi^2 / 64$). -/
theorem prop_lerch_L_unit_totient_only_false_noncoprime :
    1 ≤ (4 : ℕ) ∧ (2 : ℕ) ∈ Finset.range 4 ∧ Nat.gcd 2 4 = 2 ∧ 1 < (2 : ℂ).re ∧
      LSeries (fun n ↦ Complex.exp (-2 * (π : ℂ) * I * (2 : ℂ) * (n : ℂ) / (4 : ℂ))) 2 =
        -(π : ℂ) ^ 2 / 12 ∧
      ((Nat.totient 4 : ℂ))⁻¹ * (∑ χ : DirichletCharacter ℂ 4,
        (∑ r ∈ Finset.Icc (1 : ℕ) 4,
          star (χ (r : ZMod 4)) *
            Complex.exp (-2 * (π : ℂ) * I * (2 : ℂ) * (r : ℂ) / (4 : ℂ))) *
          χ.LFunction 2) = -(π : ℂ) ^ 2 / 8 ∧
      literalLerchLUnitSum 4 2 2 = -(π : ℂ) ^ 2 / 64 ∧
      LSeries (fun n ↦ Complex.exp (-2 * (π : ℂ) * I * (2 : ℂ) * (n : ℂ) / (4 : ℂ))) 2 ≠
        ((Nat.totient 4 : ℂ))⁻¹ * (∑ χ : DirichletCharacter ℂ 4,
          (∑ r ∈ Finset.Icc (1 : ℕ) 4,
            star (χ (r : ZMod 4)) *
              Complex.exp (-2 * (π : ℂ) * I * (2 : ℂ) * (r : ℂ) / (4 : ℂ))) *
            χ.LFunction 2) := by
  have hL_congr :
      LSeries (fun n ↦ Complex.exp (-2 * (π : ℂ) * I * (2 : ℂ) * (n : ℂ) / (4 : ℂ))) 2 =
        LSeries (fun n ↦ Complex.exp (-2 * (π : ℂ) * I * (1 : ℂ) * (n : ℂ) / (2 : ℂ))) 2 :=
    LSeries_congr (fun {n} _ ↦ by congr 1; ring) 2
  have hL :
      LSeries (fun n ↦ Complex.exp (-2 * (π : ℂ) * I * (2 : ℂ) * (n : ℂ) / (4 : ℂ))) 2 =
        -(π : ℂ) ^ 2 / 12 := by
    rw [hL_congr, LSeries_cexp_two_one_eq_neg_dirichletEta (by norm_num : 1 < (2 : ℂ).re),
      two_cpow_one_sub_two, riemannZeta_two]
    ring
  have hchar_sum :
      (∑ χ : DirichletCharacter ℂ 4,
        (∑ r ∈ Finset.Icc (1 : ℕ) 4,
          star (χ (r : ZMod 4)) *
            Complex.exp (-2 * (π : ℂ) * I * (2 : ℂ) * (r : ℂ) / (4 : ℂ))) *
          χ.LFunction 2) = -(π : ℂ) ^ 2 / 4 := by
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ 4)]
    · rw [gauss_sum_mod_four_at_two_one, LFunction_one_mod_four_at_two]
      ring
    · intro χ _ hne
      rw [gauss_sum_mod_four_at_two_of_ne_one hne, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have htot : Nat.totient 4 = 2 := by decide
  have htot_val :
      ((Nat.totient 4 : ℂ))⁻¹ * (∑ χ : DirichletCharacter ℂ 4,
        (∑ r ∈ Finset.Icc (1 : ℕ) 4,
          star (χ (r : ZMod 4)) *
            Complex.exp (-2 * (π : ℂ) * I * (2 : ℂ) * (r : ℂ) / (4 : ℂ))) *
          χ.LFunction 2) = -(π : ℂ) ^ 2 / 8 := by
    rw [htot, hchar_sum]
    norm_num
    ring
  have hlit : literalLerchLUnitSum 4 2 2 = -(π : ℂ) ^ 2 / 64 := by
    rw [literalLerchLUnitSum_def]
    simp only [Nat.cast_ofNat]
    rw [hchar_sum, four_cpow_neg_two]
    ring
  have hne : -(π : ℂ) ^ 2 / 12 ≠ -(π : ℂ) ^ 2 / 8 := by
    intro heq
    have hpi0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsq0 : (π : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hpi0
    apply hsq0
    linear_combination (24 : ℂ) * heq
  exact ⟨by decide, by decide, by decide, by norm_num, hL, htot_val, hlit,
    by rw [hL, htot_val]; exact hne⟩

/-! ### 4. Omitted $m^{-s}$ Factor in Rational-Angle Lerch Deformation (`prop:lerch-deformation`) -/

/-- Witness at $R = 2, m = 2, a = 1, s = 2$ (`prop:lerch-deformation` L1511): all standing
assumptions ($R > 1$, $m \ge 1$, $a \in \{0, 1\}$, $\mathrm{Re}\,s > 1$) hold, and omitting the
prefactor $m^{-s} = 1 / 4$ multiplies the nonzero polylogarithm value $\mathrm{Li}_2(-1 / 2)$ by
$4$, refuting equality. -/
theorem prop_lerch_deformation_missing_m_pow_false :
    (1 : ℝ) < 2 ∧ 1 ≤ (2 : ℕ) ∧ (1 : ℕ) ∈ Finset.range 2 ∧ 1 < (2 : ℂ).re ∧
      Complex.polylog 2 (1 / ((2 : ℂ) * Complex.exp (2 * (π : ℂ) * I * (1 : ℂ) / (2 : ℂ)))) ≠
        ∑ r ∈ Finset.Icc (1 : ℕ) 2,
          Complex.exp (-2 * (π : ℂ) * I * (1 : ℂ) * (r : ℂ) / (2 : ℂ)) * (2 : ℂ) ^ (-(r : ℂ)) *
            hurwitzLerchZeta ((2 : ℂ) ^ (-(2 : ℂ))) 2 ((r : ℂ) / (2 : ℂ)) := by
  refine ⟨by norm_num, by decide, by decide, by norm_num, ?_⟩
  let S : ℂ := ∑ r ∈ Finset.Icc (1 : ℕ) 2,
    Complex.exp (-2 * (π : ℂ) * I * (1 : ℂ) * (r : ℂ) / (2 : ℂ)) * (2 : ℂ) ^ (-(r : ℂ)) *
      hurwitzLerchZeta ((2 : ℂ) ^ (-(2 : ℂ))) 2 ((r : ℂ) / (2 : ℂ))
  have hrep :
      Complex.polylog 2 (1 / ((2 : ℂ) * Complex.exp (2 * (π : ℂ) * I * (1 : ℂ) / (2 : ℂ)))) =
        (1 / 4 : ℂ) * S := by
    have h := polylog_inv_eq_hurwitzLerchZeta_sum (R := 2) one_lt_two (m := 2) (by decide) 1 2
    simp only [Nat.cast_one, Nat.cast_ofNat, Complex.ofReal_ofNat] at h
    rw [h]
    nth_rw 1 [two_cpow_neg_two]
  have harg : 1 / ((2 : ℂ) * Complex.exp (2 * (π : ℂ) * I * (1 : ℂ) / (2 : ℂ))) =
      1 / (-2 : ℂ) := by
    rw [show 2 * (π : ℂ) * I * (1 : ℂ) / (2 : ℂ) = (π : ℂ) * I by ring,
      Complex.exp_pi_mul_I]
    ring
  have hpoly_ne : Complex.polylog 2 (1 / (-2 : ℂ)) ≠ 0 := by
    have hq : 1 < ‖(-2 : ℂ)‖ := by norm_num
    have hsub := polylog_sub_inv_eq_tsum_add_two 2 hq
    have hsum : Summable (fun n : ℕ ↦ (1 / (-2 : ℂ)) ^ (n + 2) / ((n + 2 : ℂ) ^ (2 : ℂ))) := by
      have h := (summable_nat_add_iff 1).mpr
        (Complex.summable_polylog_term 2 (show ‖1 / (-2 : ℂ)‖ < 1 by norm_num))
      exact h.congr fun n ↦ by push_cast; ring_nf
    have htail_le : ‖∑' n : ℕ, (1 / (-2 : ℂ)) ^ (n + 2) / ((n + 2 : ℂ) ^ (2 : ℂ))‖ ≤ 1 / 8 := by
      have hdom : ∀ n : ℕ, ‖(1 / (-2 : ℂ)) ^ (n + 2) / ((n + 2 : ℂ) ^ (2 : ℂ))‖ ≤
          (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ n := fun n ↦ by
        rw [norm_div, norm_pow, show ‖(1 / (-2 : ℂ))‖ = (1 / 2 : ℝ) by norm_num,
          show (n + 2 : ℂ) = ((n + 2 : ℕ) : ℂ) by push_cast; rfl,
          Complex.norm_natCast_cpow_of_pos (by omega)]
        have hn2 : (4 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ (2 : ℂ).re := by
          rw [show (2 : ℂ).re = 2 by norm_num, Real.rpow_two]
          have h2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
          nlinarith
        calc (1 / 2 : ℝ) ^ (n + 2) / ((n + 2 : ℕ) : ℝ) ^ (2 : ℂ).re
          _ ≤ (1 / 2 : ℝ) ^ (n + 2) / 4 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hn2
          _ = (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ n := by rw [pow_add]; ring
      have hg : Summable (fun n : ℕ ↦ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ n) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      refine (norm_tsum_le_tsum_norm hsum.norm).trans ((hsum.norm.tsum_le_tsum hdom hg).trans ?_)
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    intro h0
    rw [h0, zero_sub] at hsub
    have hn : ‖-((-2 : ℂ)⁻¹)‖ ≤ 1 / 8 := by
      rw [hsub]
      exact htail_le
    norm_num at hn
  intro heq
  change Complex.polylog 2 (1 / ((2 : ℂ) * Complex.exp (2 * (π : ℂ) * I * (1 : ℂ) / (2 : ℂ)))) =
    S at heq
  have hS0 : S = 0 := by linear_combination -(4 / 3 : ℂ) * (hrep.symm.trans heq)
  rw [hS0, mul_zero, harg] at hrep
  exact hpoly_ne hrep

/-! ### 5. Singular Cosine Division in Phase Locking (`prop:phase-locking`) -/

/-- Witness at $q = -1$ ($R = 1, \theta = \pi$) and $x = 1 / 2$ (`prop:phase-locking` L1570):
$\cos(\pi / 2) = 0$ and $S_1(1 / 2) = 0$, so under totalized real tangent (`Real.tan (π / 2) = 0`)
the tangent equation holds spuriously at $x = 1 / 2$, whereas the cleared-denominator imaginary-part
relation evaluates to $-1 \ne 0$ and $\mathfrak{F}^{\sharp}(1 / 2, -1) \ne 0$. -/
theorem prop_phase_locking_cos_zero_spurious :
    Real.cos (π * (1 / 2 : ℝ)) = 0 ∧
      periodicNormalizer (1 / 2 : ℝ) = 0 ∧
      Real.tan (π * (1 / 2 : ℝ)) =
        (π * periodicNormalizer (1 / 2 : ℝ)) /
          (1 + Real.log 1 * periodicNormalizer (1 / 2 : ℝ)) ∧
      Real.cos (π * (1 / 2 : ℝ)) * (π * periodicNormalizer (1 / 2 : ℝ)) -
        Real.sin (π * (1 / 2 : ℝ)) * (1 + Real.log 1 * periodicNormalizer (1 / 2 : ℝ)) = -1 ∧
      altSharpIndicator ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
  have harg : π * (1 / 2 : ℝ) = π / 2 := by ring
  have hcos : Real.cos (π * (1 / 2 : ℝ)) = 0 := by rw [harg, Real.cos_pi_div_two]
  have hsin : Real.sin (π * (1 / 2 : ℝ)) = 1 := by rw [harg, Real.sin_pi_div_two]
  have hS1 : periodicNormalizer (1 / 2 : ℝ) = 0 := by
    rw [periodicNormalizer_def, show 2 * π * (1 / 2 : ℝ) = π by ring, Real.sin_pi, zero_div]
  have htan : Real.tan (π * (1 / 2 : ℝ)) =
      (π * periodicNormalizer (1 / 2 : ℝ)) /
        (1 + Real.log 1 * periodicNormalizer (1 / 2 : ℝ)) := by
    rw [harg, Real.tan_pi_div_two, hS1]
    norm_num
  have hsc : Real.cos (π * (1 / 2 : ℝ)) * (π * periodicNormalizer (1 / 2 : ℝ)) -
      Real.sin (π * (1 / 2 : ℝ)) * (1 + Real.log 1 * periodicNormalizer (1 / 2 : ℝ)) = -1 := by
    rw [hcos, hsin, hS1, Real.log_one]
    ring
  have hnz : altSharpIndicator ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
    intro hz
    obtain ⟨k, hk⟩ := altSharpIndicator_eq_zero_imp_exists_intCast hz
    have h2 : ((1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
    have hk2 : (1 : ℤ) = 2 * k := Int.cast_injective h2
    omega
  exact ⟨hcos, hS1, htan, hsc, hnz⟩

/-! ### 6. Omitted Prefactor $2$ in Appendix G (`prop:qminus1-entire-sym`) -/

/-- Witness at $z = 2$ for the Appendix G renormalization display (`app:q-negative`, L2855) of
`prop:qminus1-entire-sym`: the true Abel limit `altFejerSum 2` equals $2$, whereas omitting the
prefactor $2$ in front of $\sum_{i \ge 2} (-1)^i (\phi_i(z) - \phi_\infty(z))$ yields $1 \ne 2$. -/
theorem prop_qminus1_appendix_missing_two_false :
    altFejerSum (2 : ℂ) = 2 ∧
      (∑' i : ℕ, if i < 2 then 0 else (-1 : ℂ) ^ i * (fejerTerm (2 : ℂ) i - fejerInf (2 : ℂ))) +
        fejerInf (2 : ℂ) = 1 ∧
      altFejerSum (2 : ℂ) ≠
        (∑' i : ℕ,
          if i < 2 then 0 else (-1 : ℂ) ^ i * (fejerTerm (2 : ℂ) i - fejerInf (2 : ℂ))) +
          fejerInf (2 : ℂ) := by
  have halt : altFejerSum (2 : ℂ) = 2 := by
    have hdiv : ((2 : ℕ).divisors.filter fun d ↦ 2 ≤ d) = {2} := by decide
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, altFejerSum_natCast (by decide : 1 ≤ 2),
      hdiv, Finset.sum_singleton]
    norm_num
  have hinf : fejerInf (2 : ℂ) = 0 := by
    simpa using fejerInf_intCast (n := (2 : ℤ)) (by decide)
  let T : ℂ :=
    ∑' i : ℕ, if i < 2 then 0 else (-1 : ℂ) ^ i * (fejerTerm (2 : ℂ) i - fejerInf (2 : ℂ))
  have hdef : altFejerSum (2 : ℂ) = 2 * T + fejerInf (2 : ℂ) := altFejerSum_def (2 : ℂ)
  rw [halt, hinf, add_zero] at hdef
  have hT : T = 1 := by linear_combination -(1 / 2 : ℂ) * hdef
  refine ⟨halt, ?_, ?_⟩
  · change T + fejerInf (2 : ℂ) = 1
    rw [hT, hinf, add_zero]
  · change altFejerSum (2 : ℂ) ≠ T + fejerInf (2 : ℂ)
    rw [halt, hT, hinf, add_zero]
    norm_num

end Papers.arxiv_2509_12297

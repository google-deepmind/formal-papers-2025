module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Shobhit Singh, Aalok
   Thakkar, "Identity Testing for Stochastic Languages", arXiv:2508.03826v1,
   https://arxiv.org/abs/2508.03826v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03826.TolerantL1SmallBin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Large-Bin and Combined Per-Bin Moment Bounds for the Sublinear Tolerant `ℓ₁` Estimator

Conditional bias and variance analysis for the large-bin regime (`Δ₀ < q₀`,
`largeBinEst_moments`) and the combined per-bin hybrid estimator (`binEst_moments`), together
with the linear domination bound `binEst_linear_bound` needed for cross-bin covariance decoupling.
-/

namespace Papers.arxiv_2508_03826

open scoped BigOperators ENNReal Polynomial

public section

section LargeBinMomentTheorem

private lemma largeBin_varX_le {k m : ℕ} (hk : 2 ^ 150 ≤ k) {η lam Δ₀ p q₀ w : ℝ}
    (hη : 0 < η)
    (hlam_eq : lam = (10 ^ 16 : ℝ) * (k : ℝ) / (η ^ 2 * Real.log (k : ℝ)))
    (hm_eq : m = Nat.floor (Real.log (k : ℝ) / 100))
    (hΔ_eq : Δ₀ = (14400 : ℝ) * Real.log (k : ℝ) / lam)
    (hw_eq : w = 60 * Real.sqrt (q₀ * Real.log (k : ℝ) / lam))
    (hp0 : 0 ≤ p) (hqΔ : Δ₀ < q₀) (hpw : |p - q₀| ≤ w) :
    let P := poissonPMF (lam * p) (mul_nonneg (by
      have h103 := log_ge_103_of_ge_pow150 hk
      have _ : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) (k_ge_pow10_45 hk)
      rw [hlam_eq]; positivity) hp0)
    let Pu := unitAbsPoly m
    let T := w * Pu.eval ((p - q₀) / w)
    let X : ℕ → ℝ := fun z ↦ ∑ j ∈ Finset.range (m + 1),
      (w * Pu.coeff j * (w⁻¹) ^ j) * shiftedDescEst lam q₀ j z
    (∑' z : ℕ, (X z - T) ^ 2 * (P z).toReal) ≤ 10 ^ (-35 : ℤ) * η ^ 2 * q₀ ∧
    (∑' z : ℕ, (X z - T) ^ 2 * (P z).toReal) ≤
      ((m : ℝ) + 1) ^ 3 * w ^ 2 * (36 : ℝ) ^ m / 20000 := by
  classical
  have h103 := log_ge_103_of_ge_pow150 hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) (k_ge_pow10_45 hk)
  have hlam : 0 < lam := by rw [hlam_eq]; positivity
  have hΔ_pos : 0 < Δ₀ := by rw [hΔ_eq]; positivity
  have hq0 : 0 ≤ q₀ := (hΔ_pos.trans hqΔ).le
  have hq_pos : 0 < q₀ := hΔ_pos.trans hqΔ
  have hw_pos : 0 < w := by
    rw [hw_eq]; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hm_bds := m_bounds_of_ge_pow150 hk
  have hm1 : 1 ≤ m := hm_eq ▸ hm_bds.1
  have hm_le : (m : ℝ) ≤ Real.log (k : ℝ) / 100 := hm_eq ▸ hm_bds.2.2
  have hw_lt : w < q₀ / 2 := w_lt_half_q hk hlam hΔ_eq hqΔ hw_eq
  have hw2 := w_sq_eq hlam hq0 (by linarith) hw_eq
  have hw2_expr : w ^ 2 = (3600 / 10 ^ 16) * q₀ * η ^ 2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ) := by
    rw [hw2, hlam_eq]
    have hne_k := hk_pos.ne'
    have hne_η := hη.ne'
    have hne_log : Real.log (k : ℝ) ≠ 0 := by linarith
    field_simp
  intro P Pu T X
  have hPu := unitAbsPoly_spec hm1
  have hv := var_polyDescEst_le (fun j ↦ w * Pu.coeff j * (w⁻¹) ^ j) m hlam hp0 (q₀ := q₀)
  have heval_eq : ∑ j ∈ Finset.range (m + 1),
      (w * Pu.coeff j * (w⁻¹) ^ j) * (p - q₀) ^ j = T := by
    have hsum : ∑ j ∈ Finset.range (m + 1),
        (w * Pu.coeff j * (w⁻¹) ^ j) * (p - q₀) ^ j =
        w * ∑ j ∈ Finset.range (m + 1), Pu.coeff j * ((p - q₀) / w) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_eq_mul_inv, mul_pow]; ring
    rw [hsum, ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPu.1)]
  rw [heval_eq] at hv
  have hp2q : p ≤ 2 * q₀ := by
    have := (abs_le.mp hpw).2
    linarith
  have ht_icc : (p - q₀) / w ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 : |(p - q₀) / w| ≤ 1 := by
      rw [abs_div, abs_of_pos hw_pos]
      exact (div_le_one hw_pos).mpr hpw
    exact abs_le.mp h1
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (w * Pu.coeff j * (w⁻¹) ^ j) ^ 2 * ∑ r ∈ Finset.Icc 1 j,
        (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
          (p - q₀) ^ (2 * (j - r)) ≤
      w ^ 2 * (m : ℝ) * (36 : ℝ) ^ m / 20000 := by
    intro j hj
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hc_sq : (w * Pu.coeff j * (w⁻¹) ^ j) ^ 2 * w ^ (2 * j) ≤
        w ^ 2 * (9 * (9 : ℝ) ^ m) := by
      have hc1 := hPu.2.2 j
      have hc2 : (Pu.coeff j) ^ 2 ≤ 9 * (9 : ℝ) ^ m := by
        have hpow : |Pu.coeff j| ^ 2 ≤ (3 * (3 : ℝ) ^ m) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hc1 2
        have h9 : (3 * (3 : ℝ) ^ m) ^ 2 = 9 * (9 : ℝ) ^ m := by
          rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
        linarith [sq_abs (Pu.coeff j)]
      have hwj : (w⁻¹) ^ j * w ^ j = 1 := by rw [← mul_pow, inv_mul_cancel₀ hw_pos.ne', one_pow]
      have hpow_eq : (w * Pu.coeff j * (w⁻¹) ^ j) ^ 2 * w ^ (2 * j) =
          w ^ 2 * (Pu.coeff j) ^ 2 := by
        calc (w * Pu.coeff j * (w⁻¹) ^ j) ^ 2 * w ^ (2 * j)
            = w ^ 2 * (Pu.coeff j) ^ 2 * ((w⁻¹) ^ j * w ^ j) ^ 2 := by
              rw [two_mul j, pow_add]; ring
          _ = w ^ 2 * (Pu.coeff j) ^ 2 := by rw [hwj, one_pow, mul_one]
      rw [hpow_eq]
      exact mul_le_mul_of_nonneg_left hc2 (sq_nonneg _)
    have hwj_pos : (0 : ℝ) < w ^ (2 * j) := by positivity
    have hr_bound : ∀ r ∈ Finset.Icc 1 j,
        (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
          (p - q₀) ^ (2 * (j - r)) / w ^ (2 * j) ≤
        (4 : ℝ) ^ m / 180000 := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrj : r ≤ j := (Finset.mem_Icc.mp hr).2
      have hrm : r ≤ m := hrj.trans hj_le
      have hsplit_pow : w ^ (2 * j) = w ^ (2 * r) * w ^ (2 * (j - r)) := by
        rw [← pow_add]; congr 1; omega
      have hch_le : (Nat.choose j r : ℝ) ^ 2 ≤ (4 : ℝ) ^ m := by
        have h1 : Nat.choose j r ≤ 2 ^ j := by
          simpa [← Nat.sum_range_choose j] using
            Finset.single_le_sum (f := fun i ↦ Nat.choose j i) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hrj))
        have h2 : (Nat.choose j r : ℝ) ^ 2 ≤ ((2 : ℝ) ^ j) ^ 2 := by
          exact_mod_cast Nat.pow_le_pow_left h1 2
        calc (Nat.choose j r : ℝ) ^ 2 ≤ ((2 : ℝ) ^ j) ^ 2 := h2
          _ = (4 : ℝ) ^ j := by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
          _ ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hj_le
      have hfac_m : (r.factorial : ℝ) ≤ (m : ℝ) ^ r := factorial_le_pow_self r m hrm
      have hplam : (p / lam) / w ^ 2 ≤ 1 / (1800 * Real.log (k : ℝ)) := by
        have h1 : (p / lam) / w ^ 2 ≤ (2 * q₀ / lam) / w ^ 2 := by gcongr
        have h2 : (2 * q₀ / lam) / w ^ 2 = 1 / (1800 * Real.log (k : ℝ)) := by
          rw [hw2]
          have hne1 := hlam.ne'; have hne2 := hq_pos.ne'
          have hne3 : Real.log (k : ℝ) ≠ 0 := by linarith
          field_simp; ring
        linarith
      have hfac_term : (r.factorial : ℝ) * ((p / lam) / w ^ 2) ^ r ≤ 1 / 180000 := by
        have h1 : (r.factorial : ℝ) * ((p / lam) / w ^ 2) ^ r ≤
            ((m : ℝ) / (1800 * Real.log (k : ℝ))) ^ r := by
          calc (r.factorial : ℝ) * ((p / lam) / w ^ 2) ^ r
              ≤ (m : ℝ) ^ r * (1 / (1800 * Real.log (k : ℝ))) ^ r := by gcongr
            _ = ((m : ℝ) / (1800 * Real.log (k : ℝ))) ^ r := by
                rw [← mul_pow, mul_one_div]
        have hbase : (m : ℝ) / (1800 * Real.log (k : ℝ)) ≤ 1 / 180000 := by
          calc (m : ℝ) / (1800 * Real.log (k : ℝ))
              ≤ (Real.log (k : ℝ) / 100) / (1800 * Real.log (k : ℝ)) := by gcongr
            _ = 1 / 180000 := by
                have hne : Real.log (k : ℝ) ≠ 0 := by linarith
                field_simp; norm_num
        exact h1.trans ((pow_le_pow_left₀ (by positivity) hbase r).trans
          ((pow_le_pow_of_le_one (by positivity) (by norm_num) hr1).trans_eq (pow_one _)))
      have hpq_pow : (p - q₀) ^ (2 * (j - r)) / w ^ (2 * (j - r)) ≤ 1 := by
        have hle1 : ((p - q₀) / w) ^ 2 ≤ 1 := by
          have h1 : |(p - q₀) / w| ≤ 1 := abs_le.mpr ht_icc
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          simpa [sq_abs] using h2
        calc (p - q₀) ^ (2 * (j - r)) / w ^ (2 * (j - r))
            = ((p - q₀) / w) ^ (2 * (j - r)) := (div_pow _ _ _).symm
          _ = (((p - q₀) / w) ^ 2) ^ (j - r) := pow_mul _ 2 (j - r)
          _ ≤ 1 ^ (j - r) := pow_le_pow_left₀ (by positivity) hle1 _
          _ = 1 := one_pow _
      have hpq_nn : 0 ≤ (p - q₀) ^ (2 * (j - r)) / w ^ (2 * (j - r)) := by
        rw [pow_mul]; positivity
      calc (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
            (p - q₀) ^ (2 * (j - r)) / w ^ (2 * j)
          = (Nat.choose j r : ℝ) ^ 2 * ((r.factorial : ℝ) * ((p / lam) / w ^ 2) ^ r) *
              ((p - q₀) ^ (2 * (j - r)) / w ^ (2 * (j - r))) := by
              rw [hsplit_pow, pow_mul w 2 r, div_pow]; ring
        _ ≤ (4 : ℝ) ^ m * (1 / 180000) * 1 := by gcongr
        _ = (4 : ℝ) ^ m / 180000 := by ring
    have hsum_r : ∑ r ∈ Finset.Icc 1 j,
        (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
          (p - q₀) ^ (2 * (j - r)) / w ^ (2 * j) ≤
        (m : ℝ) * ((4 : ℝ) ^ m / 180000) := by
      refine (Finset.sum_le_sum fun r hr ↦ hr_bound r hr).trans ?_
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (by omega : j + 1 - 1 ≤ m)
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 j,
        (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
          (p - q₀) ^ (2 * (j - r)) := Finset.sum_nonneg fun _ _ ↦ by
      rw [pow_mul]; positivity
    calc (w * Pu.coeff j * (w⁻¹) ^ j) ^ 2 * ∑ r ∈ Finset.Icc 1 j,
          (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
            (p - q₀) ^ (2 * (j - r))
        ≤ (w ^ 2 * (9 * (9 : ℝ) ^ m) / w ^ (2 * j)) * ∑ r ∈ Finset.Icc 1 j,
            (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
              (p - q₀) ^ (2 * (j - r)) :=
            mul_le_mul_of_nonneg_right ((le_div_iff₀ hwj_pos).mpr hc_sq) hsum_nn
      _ = w ^ 2 * (9 * (9 : ℝ) ^ m) * ((∑ r ∈ Finset.Icc 1 j,
            (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
              (p - q₀) ^ (2 * (j - r))) / w ^ (2 * j)) := by
            rw [div_mul_eq_mul_div, mul_div_assoc]
      _ ≤ w ^ 2 * (9 * (9 : ℝ) ^ m) * ((m : ℝ) * ((4 : ℝ) ^ m / 180000)) := by
            rw [Finset.sum_div]; exact mul_le_mul_of_nonneg_left hsum_r (by positivity)
      _ = w ^ 2 * (m : ℝ) * (36 : ℝ) ^ m / 20000 := by
            have h36 : (9 : ℝ) ^ m * (4 : ℝ) ^ m = (36 : ℝ) ^ m := by
              rw [← mul_pow]; norm_num
            calc w ^ 2 * (9 * (9 : ℝ) ^ m) * ((m : ℝ) * ((4 : ℝ) ^ m / 180000))
                = w ^ 2 * (m : ℝ) * ((9 : ℝ) ^ m * (4 : ℝ) ^ m) * 9 / 180000 := by ring
              _ = w ^ 2 * (m : ℝ) * (36 : ℝ) ^ m / 20000 := by rw [h36]; ring
  have hv2 : (∑' z : ℕ, (X z - T) ^ 2 * (P z).toReal) ≤
      ((m : ℝ) + 1) ^ 3 * w ^ 2 * (36 : ℝ) ^ m / 20000 := by
    refine hv.trans ?_
    calc ((m : ℝ) + 1) * ∑ j ∈ Finset.range (m + 1),
          (w * Pu.coeff j * (w⁻¹) ^ j) ^ 2 * ∑ r ∈ Finset.Icc 1 j,
            (Nat.choose j r : ℝ) ^ 2 * (r.factorial : ℝ) * (p / lam) ^ r *
              (p - q₀) ^ (2 * (j - r))
        ≤ ((m : ℝ) + 1) * ∑ _j ∈ Finset.range (m + 1),
            (w ^ 2 * (m : ℝ) * (36 : ℝ) ^ m / 20000) := by
            gcongr with j hj; exact hterm j hj
      _ = ((m : ℝ) + 1) ^ 2 * (m : ℝ) * (w ^ 2 * (36 : ℝ) ^ m / 20000) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ ((m : ℝ) + 1) ^ 3 * w ^ 2 * (36 : ℝ) ^ m / 20000 := by
            have : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
            have : ((m : ℝ) + 1) ^ 2 * (m : ℝ) * (w ^ 2 * (36 : ℝ) ^ m / 20000) ≤
                ((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) * (w ^ 2 * (36 : ℝ) ^ m / 20000) := by
              gcongr
            linarith
  have hlg := large_growth_deg5_le hk
  rw [← hm_eq] at hlg
  refine ⟨?_, hv2⟩
  calc (∑' z : ℕ, (X z - T) ^ 2 * (P z).toReal)
      ≤ ((m : ℝ) + 1) ^ 3 * w ^ 2 * (36 : ℝ) ^ m / 20000 := hv2
    _ = (3600 / (20000 * 10 ^ 16)) * q₀ * η ^ 2 *
          (((m : ℝ) + 1) ^ 3 * (Real.log (k : ℝ)) ^ 2 * (36 : ℝ) ^ m) / (k : ℝ) := by
          rw [hw2_expr]; ring
    _ ≤ (3600 / (20000 * 10 ^ 16)) * q₀ * η ^ 2 * ((10 : ℝ) ^ (-20 : ℤ) * (k : ℝ)) /
          (k : ℝ) := by gcongr
    _ = (3600 / (20000 * 10 ^ 16) * 10 ^ (-20 : ℤ)) * (η ^ 2 * q₀) *
          ((k : ℝ) / (k : ℝ)) := by ring
    _ ≤ 10 ^ (-35 : ℤ) * η ^ 2 * q₀ := by
          rw [div_self hk_pos.ne', mul_one, mul_assoc (10 ^ (-35 : ℤ))]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private lemma largeBin_branch_le {k : ℕ}
    {η lam p q₀ α μA μB varA varB : ℝ}
    (hη : 0 < η) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q₀) (hq1 : q₀ ≤ 1)
    (hk_inv : (k : ℝ)⁻¹ ≤ 1)
    (hk39_le : ((k : ℝ) ^ 40)⁻¹ ≤ 10 ^ (-40 : ℤ) * (k : ℝ)⁻¹)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hVarA_nn : 0 ≤ varA) (hVarB_nn : 0 ≤ varB)
    (hVarA_le : varA ≤ 10 ^ (-35 : ℤ) * η ^ 2 * q₀)
    (hVarB_le : varB ≤ p / lam) (hp_lam_le : p / lam ≤ 10 ^ (-16 : ℤ) * η ^ 2 * p)
    (hμA_err : abs (μA - |p - q₀|) ≤ (1 / 500 : ℝ) * η * (q₀ + (k : ℝ)⁻¹))
    (hcase : (1 - α ≤ 2 * ((k : ℝ) ^ 40)⁻¹ ∧ abs (μB - |p - q₀|) ≤ 2 * Real.sqrt (p / lam)) ∨
      abs (μB - |p - q₀|) ≤ 2 * 10 ^ (-8 : ℤ) * η * (k : ℝ)⁻¹) :
    let μ := α * μA + (1 - α) * μB
    abs (μ - |p - q₀|) ≤ (1 / 100 : ℝ) * η * (q₀ + (k : ℝ)⁻¹ + p) ∧
    α * varA + (1 - α) * varB + α * (1 - α) * (μA - μB) ^ 2 ≤
      (1 / 1000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) := by
  intro μ
  have hk_inv_nn : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg k)
  rcases hcase with ⟨h1α, hμB_uncond⟩ | hμB_k
  · have hsqrt_p : Real.sqrt (p / lam) ≤ 10 ^ (-8 : ℤ) * η := by
      calc Real.sqrt (p / lam) ≤ Real.sqrt (10 ^ (-16 : ℤ) * η ^ 2 * 1) := by
              apply Real.sqrt_le_sqrt
              exact hp_lam_le.trans (mul_le_mul_of_nonneg_left hp1 (by positivity))
        _ = 10 ^ (-8 : ℤ) * η := by
              rw [show (10 : ℝ) ^ (-16 : ℤ) * η ^ 2 * 1 = (10 ^ (-8 : ℤ) * η) ^ 2 by
                norm_num; ring, Real.sqrt_sq (by positivity)]
    have hμB_1 : abs (μB - |p - q₀|) ≤ 2 * 10 ^ (-8 : ℤ) * η := by
      calc abs (μB - |p - q₀|) ≤ 2 * Real.sqrt (p / lam) := hμB_uncond
        _ ≤ 2 * (10 ^ (-8 : ℤ) * η) := by gcongr
        _ = 2 * 10 ^ (-8 : ℤ) * η := by ring
    have h1α_bias : (1 - α) * abs (μB - |p - q₀|) ≤ 10 ^ (-40 : ℤ) * η * (k : ℝ)⁻¹ := by
      calc (1 - α) * abs (μB - |p - q₀|)
          ≤ (2 * ((k : ℝ) ^ 40)⁻¹) * (2 * 10 ^ (-8 : ℤ) * η) := by gcongr
        _ ≤ (2 * (10 ^ (-40 : ℤ) * (k : ℝ)⁻¹)) * (2 * 10 ^ (-8 : ℤ) * η) := by gcongr
        _ = (4 * 10 ^ (-48 : ℤ)) * (η * (k : ℝ)⁻¹) := by norm_num; ring
        _ ≤ 10 ^ (-40 : ℤ) * (η * (k : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 10 ^ (-40 : ℤ) * η * (k : ℝ)⁻¹ := by ring
    constructor
    · have hconv : μ - |p - q₀| = α * (μA - |p - q₀|) + (1 - α) * (μB - |p - q₀|) := by
        dsimp only [μ]; ring
      rw [hconv]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg (sub_nonneg.mpr hα1)]
      have hqk_tot : q₀ + (k : ℝ)⁻¹ ≤ q₀ + (k : ℝ)⁻¹ + p := by linarith only [hp0]
      have hk_tot : (k : ℝ)⁻¹ ≤ q₀ + (k : ℝ)⁻¹ + p := by linarith only [hq0, hp0]
      have hA_term : α * abs (μA - |p - q₀|) ≤ (1 / 500 : ℝ) * η * (q₀ + (k : ℝ)⁻¹ + p) := by
        calc α * abs (μA - |p - q₀|)
            ≤ 1 * ((1 / 500 : ℝ) * η * (q₀ + (k : ℝ)⁻¹)) :=
              mul_le_mul hα1 hμA_err (abs_nonneg _) zero_le_one
          _ = (1 / 500 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := one_mul _
          _ ≤ (1 / 500 : ℝ) * η * (q₀ + (k : ℝ)⁻¹ + p) :=
              mul_le_mul_of_nonneg_left hqk_tot (by positivity)
      have hB_term : (1 - α) * abs (μB - |p - q₀|) ≤
          10 ^ (-40 : ℤ) * η * (q₀ + (k : ℝ)⁻¹ + p) := by
        calc (1 - α) * abs (μB - |p - q₀|) ≤ 10 ^ (-40 : ℤ) * η * (k : ℝ)⁻¹ := h1α_bias
          _ ≤ 10 ^ (-40 : ℤ) * η * (q₀ + (k : ℝ)⁻¹ + p) :=
              mul_le_mul_of_nonneg_left hk_tot (by positivity)
      calc α * abs (μA - |p - q₀|) + (1 - α) * abs (μB - |p - q₀|)
          ≤ (1 / 500 : ℝ) * η * (q₀ + (k : ℝ)⁻¹ + p) +
              10 ^ (-40 : ℤ) * η * (q₀ + (k : ℝ)⁻¹ + p) := add_le_add hA_term hB_term
        _ = (1 / 500 + 10 ^ (-40 : ℤ) : ℝ) * (η * (q₀ + (k : ℝ)⁻¹ + p)) := by ring
        _ ≤ (1 / 100 : ℝ) * (η * (q₀ + (k : ℝ)⁻¹ + p)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (1 / 100 : ℝ) * η * (q₀ + (k : ℝ)⁻¹ + p) := by ring
    · have h1 : α * varA ≤ 10 ^ (-35 : ℤ) * η ^ 2 * q₀ :=
        (mul_le_mul hα1 hVarA_le hVarA_nn zero_le_one).trans_eq (one_mul _)
      have h2 : (1 - α) * varB ≤ 10 ^ (-16 : ℤ) * η ^ 2 * p :=
        (mul_le_mul (sub_le_self 1 hα0) (hVarB_le.trans hp_lam_le) hVarB_nn zero_le_one).trans_eq
          (one_mul _)
      have hdiff_ab : |μA - μB| ≤ (1 / 100 : ℝ) * η := by
        have htri : |μA - μB| ≤ abs (μA - |p - q₀|) + abs (μB - |p - q₀|) := by
          rw [abs_sub_comm μB (|p - q₀|)]; exact abs_sub_le _ _ _
        have hq_2 : q₀ + (k : ℝ)⁻¹ ≤ 2 := by linarith only [hq1, hk_inv]
        calc |μA - μB| ≤ abs (μA - |p - q₀|) + abs (μB - |p - q₀|) := htri
          _ ≤ (1 / 500 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) + 2 * 10 ^ (-8 : ℤ) * η :=
              add_le_add hμA_err hμB_1
          _ ≤ (1 / 500 : ℝ) * η * 2 + 2 * 10 ^ (-8 : ℤ) * η := by gcongr
          _ = (2 / 500 + 2 * 10 ^ (-8 : ℤ) : ℝ) * η := by ring
          _ ≤ (1 / 100 : ℝ) * η := mul_le_mul_of_nonneg_right (by norm_num) hη.le
      have hdiff_sq : (μA - μB) ^ 2 ≤ 10 ^ (-4 : ℤ) * η ^ 2 := by
        rw [← sq_abs (μA - μB)]
        refine (pow_le_pow_left₀ (abs_nonneg _) hdiff_ab 2).trans_eq ?_
        norm_num; ring
      have h3 : α * (1 - α) * (μA - μB) ^ 2 ≤ 10 ^ (-40 : ℤ) * η ^ 2 * (k : ℝ)⁻¹ := by
        calc α * (1 - α) * (μA - μB) ^ 2
            ≤ 1 * (2 * ((k : ℝ) ^ 40)⁻¹) * (10 ^ (-4 : ℤ) * η ^ 2) := by gcongr
          _ ≤ 1 * (2 * (10 ^ (-40 : ℤ) * (k : ℝ)⁻¹)) * (10 ^ (-4 : ℤ) * η ^ 2) := by gcongr
          _ = (2 * 10 ^ (-44 : ℤ)) * (η ^ 2 * (k : ℝ)⁻¹) := by norm_num; ring
          _ ≤ 10 ^ (-40 : ℤ) * (η ^ 2 * (k : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 10 ^ (-40 : ℤ) * η ^ 2 * (k : ℝ)⁻¹ := by ring
      have hk_tot : (k : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ + p + q₀ := by linarith only [hp0, hq0]
      have hq_tot : q₀ ≤ (k : ℝ)⁻¹ + p + q₀ := by linarith only [hk_inv_nn, hp0]
      have hp_tot : p ≤ (k : ℝ)⁻¹ + p + q₀ := by linarith only [hk_inv_nn, hq0]
      have h1' : α * varA ≤ 10 ^ (-35 : ℤ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) :=
        h1.trans (mul_le_mul_of_nonneg_left hq_tot (by positivity))
      have h2' : (1 - α) * varB ≤ 10 ^ (-16 : ℤ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) :=
        h2.trans (mul_le_mul_of_nonneg_left hp_tot (by positivity))
      have h3' : α * (1 - α) * (μA - μB) ^ 2 ≤
          10 ^ (-40 : ℤ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) :=
        h3.trans (mul_le_mul_of_nonneg_left hk_tot (by positivity))
      calc α * varA + (1 - α) * varB + α * (1 - α) * (μA - μB) ^ 2
          ≤ 10 ^ (-35 : ℤ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) +
            10 ^ (-16 : ℤ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) +
            10 ^ (-40 : ℤ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) := add_le_add (add_le_add h1' h2') h3'
        _ = (10 ^ (-35 : ℤ) + 10 ^ (-16 : ℤ) + 10 ^ (-40 : ℤ) : ℝ) *
              (η ^ 2 * ((k : ℝ)⁻¹ + p + q₀)) := by ring
        _ ≤ (1 / 1000 : ℝ) * (η ^ 2 * ((k : ℝ)⁻¹ + p + q₀)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (1 / 1000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) := by ring
  · constructor
    · have hconv : μ - |p - q₀| = α * (μA - |p - q₀|) + (1 - α) * (μB - |p - q₀|) := by
        dsimp only [μ]; ring
      rw [hconv]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg (sub_nonneg.mpr hα1)]
      have hqk_tot : q₀ + (k : ℝ)⁻¹ ≤ q₀ + (k : ℝ)⁻¹ + p := by linarith only [hp0]
      have hk_tot : (k : ℝ)⁻¹ ≤ q₀ + (k : ℝ)⁻¹ + p := by linarith only [hq0, hp0]
      have hA_term : α * abs (μA - |p - q₀|) ≤ (1 / 500 : ℝ) * η * (q₀ + (k : ℝ)⁻¹ + p) := by
        calc α * abs (μA - |p - q₀|)
            ≤ 1 * ((1 / 500 : ℝ) * η * (q₀ + (k : ℝ)⁻¹)) :=
              mul_le_mul hα1 hμA_err (abs_nonneg _) zero_le_one
          _ = (1 / 500 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := one_mul _
          _ ≤ (1 / 500 : ℝ) * η * (q₀ + (k : ℝ)⁻¹ + p) :=
              mul_le_mul_of_nonneg_left hqk_tot (by positivity)
      have hB_term : (1 - α) * abs (μB - |p - q₀|) ≤
          2 * 10 ^ (-8 : ℤ) * η * (q₀ + (k : ℝ)⁻¹ + p) := by
        calc (1 - α) * abs (μB - |p - q₀|) ≤ 1 * (2 * 10 ^ (-8 : ℤ) * η * (k : ℝ)⁻¹) :=
              mul_le_mul (sub_le_self 1 hα0) hμB_k (abs_nonneg _) zero_le_one
          _ = 2 * 10 ^ (-8 : ℤ) * η * (k : ℝ)⁻¹ := one_mul _
          _ ≤ 2 * 10 ^ (-8 : ℤ) * η * (q₀ + (k : ℝ)⁻¹ + p) :=
              mul_le_mul_of_nonneg_left hk_tot (by positivity)
      calc α * abs (μA - |p - q₀|) + (1 - α) * abs (μB - |p - q₀|)
          ≤ (1 / 500 : ℝ) * η * (q₀ + (k : ℝ)⁻¹ + p) +
              2 * 10 ^ (-8 : ℤ) * η * (q₀ + (k : ℝ)⁻¹ + p) := add_le_add hA_term hB_term
        _ = (1 / 500 + 2 * 10 ^ (-8 : ℤ) : ℝ) * (η * (q₀ + (k : ℝ)⁻¹ + p)) := by ring
        _ ≤ (1 / 100 : ℝ) * (η * (q₀ + (k : ℝ)⁻¹ + p)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (1 / 100 : ℝ) * η * (q₀ + (k : ℝ)⁻¹ + p) := by ring
    · have h1 : α * varA ≤ 10 ^ (-35 : ℤ) * η ^ 2 * q₀ :=
        (mul_le_mul hα1 hVarA_le hVarA_nn zero_le_one).trans_eq (one_mul _)
      have h2 : (1 - α) * varB ≤ 10 ^ (-16 : ℤ) * η ^ 2 * p :=
        (mul_le_mul (sub_le_self 1 hα0) (hVarB_le.trans hp_lam_le) hVarB_nn zero_le_one).trans_eq
          (one_mul _)
      have hdiff_ab : |μA - μB| ≤ (1 / 400 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by
        have htri : |μA - μB| ≤ abs (μA - |p - q₀|) + abs (μB - |p - q₀|) := by
          rw [abs_sub_comm μB (|p - q₀|)]; exact abs_sub_le _ _ _
        have hk_tot : (k : ℝ)⁻¹ ≤ q₀ + (k : ℝ)⁻¹ := by linarith only [hq0]
        calc |μA - μB| ≤ abs (μA - |p - q₀|) + abs (μB - |p - q₀|) := htri
          _ ≤ (1 / 500 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) + 2 * 10 ^ (-8 : ℤ) * η * (k : ℝ)⁻¹ :=
              add_le_add hμA_err hμB_k
          _ ≤ (1 / 500 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) +
                2 * 10 ^ (-8 : ℤ) * η * (q₀ + (k : ℝ)⁻¹) := by gcongr
          _ = (1 / 500 + 2 * 10 ^ (-8 : ℤ) : ℝ) * (η * (q₀ + (k : ℝ)⁻¹)) := by ring
          _ ≤ (1 / 400 : ℝ) * (η * (q₀ + (k : ℝ)⁻¹)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = (1 / 400 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by ring
      have hdiff_sq : (μA - μB) ^ 2 ≤ (1 / 80000 : ℝ) * η ^ 2 * (q₀ + (k : ℝ)⁻¹) := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hdiff_ab 2
        have hq2 : (q₀ + (k : ℝ)⁻¹) ^ 2 ≤ 2 * (q₀ + (k : ℝ)⁻¹) := by
          have hsum2 : q₀ + (k : ℝ)⁻¹ ≤ 2 := by linarith only [hq1, hk_inv]
          nlinarith only [hsum2, hq0, hk_inv_nn]
        have hsq : ((1 / 400 : ℝ) * η * (q₀ + (k : ℝ)⁻¹)) ^ 2 =
            (1 / 160000 : ℝ) * η ^ 2 * (q₀ + (k : ℝ)⁻¹) ^ 2 := by ring
        have hmul : (1 / 160000 : ℝ) * η ^ 2 * (q₀ + (k : ℝ)⁻¹) ^ 2 ≤
            (1 / 160000 : ℝ) * η ^ 2 * (2 * (q₀ + (k : ℝ)⁻¹)) := by gcongr
        rw [← sq_abs (μA - μB)]
        linarith only [h1, hsq, hmul]
      have h3 : α * (1 - α) * (μA - μB) ^ 2 ≤ (1 / 80000 : ℝ) * η ^ 2 * (q₀ + (k : ℝ)⁻¹) := by
        have hα_prod : α * (1 - α) ≤ 1 := by
          calc α * (1 - α) ≤ 1 * 1 :=
                mul_le_mul hα1 (sub_le_self 1 hα0) (sub_nonneg.mpr hα1) zero_le_one
            _ = 1 := one_mul 1
        calc α * (1 - α) * (μA - μB) ^ 2 ≤ 1 * (μA - μB) ^ 2 :=
              mul_le_mul_of_nonneg_right hα_prod (sq_nonneg _)
          _ = (μA - μB) ^ 2 := one_mul _
          _ ≤ (1 / 80000 : ℝ) * η ^ 2 * (q₀ + (k : ℝ)⁻¹) := hdiff_sq
      have hq_tot : q₀ ≤ (k : ℝ)⁻¹ + p + q₀ := by linarith only [hk_inv_nn, hp0]
      have hp_tot : p ≤ (k : ℝ)⁻¹ + p + q₀ := by linarith only [hk_inv_nn, hq0]
      have hqk_tot : q₀ + (k : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ + p + q₀ := by linarith only [hp0]
      have h1' : α * varA ≤ 10 ^ (-35 : ℤ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) :=
        h1.trans (mul_le_mul_of_nonneg_left hq_tot (by positivity))
      have h2' : (1 - α) * varB ≤ 10 ^ (-16 : ℤ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) :=
        h2.trans (mul_le_mul_of_nonneg_left hp_tot (by positivity))
      have h3' : α * (1 - α) * (μA - μB) ^ 2 ≤
          (1 / 80000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) :=
        h3.trans (mul_le_mul_of_nonneg_left hqk_tot (by positivity))
      calc α * varA + (1 - α) * varB + α * (1 - α) * (μA - μB) ^ 2
          ≤ 10 ^ (-35 : ℤ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) +
            10 ^ (-16 : ℤ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) +
            (1 / 80000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) := add_le_add (add_le_add h1' h2') h3'
        _ = (10 ^ (-35 : ℤ) + 10 ^ (-16 : ℤ) + 1 / 80000 : ℝ) *
              (η ^ 2 * ((k : ℝ)⁻¹ + p + q₀)) := by ring
        _ ≤ (1 / 1000 : ℝ) * (η ^ 2 * ((k : ℝ)⁻¹ + p + q₀)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (1 / 1000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) := by ring

private lemma largeBin_branch_gt {k : ℕ} (hk_pos : (0 : ℝ) < (k : ℝ))
    {η lam p q₀ w M₂ α μA μB varA varB : ℝ}
    (hη : 0 < η) (hη2 : η ≤ 2) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q₀) (hq1 : q₀ ≤ 1)
    (hlam : 0 < lam) (hw0 : 0 ≤ w) (hM₂_eq : M₂ = (k : ℝ) * w)
    (hk_ge1 : (1 : ℝ) ≤ (k : ℝ))
    (hlog2_le_k : (Real.log (k : ℝ)) ^ 2 ≤ (10 : ℝ) ^ (-20 : ℤ) * (k : ℝ))
    (hk39_le : ((k : ℝ) ^ 40)⁻¹ ≤ 10 ^ (-40 : ℤ) * (k : ℝ)⁻¹)
    (hk38_le : ((k : ℝ) ^ 40)⁻¹ * (k : ℝ) ≤ 10 ^ (-40 : ℤ) * (k : ℝ)⁻¹)
    (hk37_le : ((k : ℝ) ^ 40)⁻¹ * (k : ℝ) ^ 2 ≤ 10 ^ (-40 : ℤ) * (k : ℝ)⁻¹)
    (hk36_le : ((k : ℝ) ^ 40)⁻¹ * (k : ℝ) ^ 3 ≤ 10 ^ (-40 : ℤ) * (k : ℝ)⁻¹)
    (hinv_lam_le : lam⁻¹ ≤ 10 ^ (-16 : ℤ) * η ^ 2)
    (hw_le_k : w ≤ (60 / 10 ^ 8) * η * (k : ℝ))
    (hw2_expr : w ^ 2 = (3600 / 10 ^ 16) * q₀ * η ^ 2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (_hVarA_nn : 0 ≤ varA) (hVarB_nn : 0 ≤ varB)
    (hμA_abs : |μA| ≤ M₂) (hVarA_uncond : varA ≤ 4 * M₂ ^ 2)
    (hVarB_le : varB ≤ p / lam) (hp_lam_le : p / lam ≤ 10 ^ (-16 : ℤ) * η ^ 2 * p)
    (hprob' : α ≤ 2 * ((k : ℝ) ^ 40)⁻¹)
    (hmd1 : α * |p - q₀| ≤ ((k : ℝ) ^ 40)⁻¹ * (4 * w + 1024 / (27 * lam)))
    (hmd2 : α * |p - q₀| ^ 2 ≤ ((k : ℝ) ^ 40)⁻¹ * (8 * w ^ 2 + 2 * (1024 / (27 * lam)) ^ 2))
    (hμB_k : abs (μB - |p - q₀|) ≤ 2 * 10 ^ (-8 : ℤ) * η * (k : ℝ)⁻¹) :
    let μ := α * μA + (1 - α) * μB
    abs (μ - |p - q₀|) ≤ (1 / 100 : ℝ) * η * (q₀ + (k : ℝ)⁻¹ + p) ∧
    α * varA + (1 - α) * varB + α * (1 - α) * (μA - μB) ^ 2 ≤
      (1 / 1000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) := by
  intro μ
  have hk_inv : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk_ge1
  have hM₂_le_k2 : M₂ ≤ (60 / 10 ^ 8) * η * (k : ℝ) ^ 2 := by
    calc M₂ = (k : ℝ) * w := hM₂_eq
      _ ≤ (k : ℝ) * ((60 / 10 ^ 8) * η * (k : ℝ)) := by gcongr
      _ = (60 / 10 ^ 8) * η * (k : ℝ) ^ 2 := by ring
  have hα_M₂ : α * M₂ ≤ 10 ^ (-40 : ℤ) * η * (k : ℝ)⁻¹ := by
    have hM₂_nn : 0 ≤ M₂ := by rw [hM₂_eq]; positivity
    calc α * M₂ ≤ (2 * ((k : ℝ) ^ 40)⁻¹) * ((60 / 10 ^ 8) * η * (k : ℝ) ^ 2) := by gcongr
      _ = (120 / 10 ^ 8) * η * (((k : ℝ) ^ 40)⁻¹ * (k : ℝ) ^ 2) := by ring
      _ ≤ (120 / 10 ^ 8) * η * (10 ^ (-40 : ℤ) * (k : ℝ)⁻¹) := by gcongr
      _ = (120 / 10 ^ 8 * 10 ^ (-40 : ℤ)) * (η * (k : ℝ)⁻¹) := by ring
      _ ≤ 10 ^ (-40 : ℤ) * (η * (k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 10 ^ (-40 : ℤ) * η * (k : ℝ)⁻¹ := by ring
  have hM₂_sq_le : M₂ ^ 2 ≤ (3600 / 10 ^ 16) * 10 ^ (-20 : ℤ) * η ^ 2 * (k : ℝ) ^ 3 := by
    have hqk : q₀ / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (hq1.trans hk_ge1)
    calc M₂ ^ 2 = (k : ℝ) ^ 2 * w ^ 2 := by rw [hM₂_eq]; ring
      _ = (k : ℝ) ^ 2 * ((3600 / 10 ^ 16) * (q₀ / (k : ℝ)) * η ^ 2 * (Real.log (k : ℝ)) ^ 2) := by
            rw [hw2_expr]; ring
      _ ≤ (k : ℝ) ^ 2 * ((3600 / 10 ^ 16) * 1 * η ^ 2 * (10 ^ (-20 : ℤ) * (k : ℝ))) := by gcongr
      _ = (3600 / 10 ^ 16) * 10 ^ (-20 : ℤ) * η ^ 2 * (k : ℝ) ^ 3 := by ring
  have hk40_M₂_sq : ((k : ℝ) ^ 40)⁻¹ * M₂ ^ 2 ≤ 10 ^ (-60 : ℤ) * η ^ 2 * (k : ℝ)⁻¹ := by
    calc ((k : ℝ) ^ 40)⁻¹ * M₂ ^ 2
        ≤ ((k : ℝ) ^ 40)⁻¹ * ((3600 / 10 ^ 16) * 10 ^ (-20 : ℤ) * η ^ 2 * (k : ℝ) ^ 3) := by
          gcongr
      _ = (3600 / 10 ^ 16) * 10 ^ (-20 : ℤ) * η ^ 2 * (((k : ℝ) ^ 40)⁻¹ * (k : ℝ) ^ 3) := by
          ring
      _ ≤ (3600 / 10 ^ 16) * 10 ^ (-20 : ℤ) * η ^ 2 * (10 ^ (-40 : ℤ) * (k : ℝ)⁻¹) := by gcongr
      _ = (3600 / 10 ^ 16 * 10 ^ (-20 : ℤ) * 10 ^ (-40 : ℤ)) * (η ^ 2 * (k : ℝ)⁻¹) := by ring
      _ ≤ 10 ^ (-60 : ℤ) * (η ^ 2 * (k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 10 ^ (-60 : ℤ) * η ^ 2 * (k : ℝ)⁻¹ := by ring
  have hα_M₂_sq : α * M₂ ^ 2 ≤ 2 * 10 ^ (-60 : ℤ) * η ^ 2 * (k : ℝ)⁻¹ := by
    calc α * M₂ ^ 2 ≤ (2 * ((k : ℝ) ^ 40)⁻¹) * M₂ ^ 2 := by gcongr
      _ = 2 * (((k : ℝ) ^ 40)⁻¹ * M₂ ^ 2) := by ring
      _ ≤ 2 * (10 ^ (-60 : ℤ) * η ^ 2 * (k : ℝ)⁻¹) := by gcongr
      _ = 2 * 10 ^ (-60 : ℤ) * η ^ 2 * (k : ℝ)⁻¹ := by ring
  have hk40_w : ((k : ℝ) ^ 40)⁻¹ * w ≤ 10 ^ (-40 : ℤ) * η * (k : ℝ)⁻¹ := by
    calc ((k : ℝ) ^ 40)⁻¹ * w ≤ ((k : ℝ) ^ 40)⁻¹ * ((60 / 10 ^ 8) * η * (k : ℝ)) := by gcongr
      _ = (60 / 10 ^ 8) * η * (((k : ℝ) ^ 40)⁻¹ * (k : ℝ)) := by ring
      _ ≤ (60 / 10 ^ 8) * η * (10 ^ (-40 : ℤ) * (k : ℝ)⁻¹) := by gcongr
      _ = (60 / 10 ^ 8 * 10 ^ (-40 : ℤ)) * (η * (k : ℝ)⁻¹) := by ring
      _ ≤ 10 ^ (-40 : ℤ) * (η * (k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 10 ^ (-40 : ℤ) * η * (k : ℝ)⁻¹ := by ring
  have hlam_inv_le_eta : lam⁻¹ ≤ 2 * 10 ^ (-16 : ℤ) * η := by
    calc lam⁻¹ ≤ 10 ^ (-16 : ℤ) * η ^ 2 := hinv_lam_le
      _ ≤ 10 ^ (-16 : ℤ) * (2 * η) := by gcongr; nlinarith
      _ = 2 * 10 ^ (-16 : ℤ) * η := by ring
  have hk40_lam : ((k : ℝ) ^ 40)⁻¹ * (1024 / (27 * lam)) ≤ 10 ^ (-50 : ℤ) * η * (k : ℝ)⁻¹ := by
    calc ((k : ℝ) ^ 40)⁻¹ * (1024 / (27 * lam))
        = (1024 / 27) * ((k : ℝ) ^ 40)⁻¹ * lam⁻¹ := by ring
      _ ≤ (1024 / 27) * (10 ^ (-40 : ℤ) * (k : ℝ)⁻¹) * (2 * 10 ^ (-16 : ℤ) * η) := by gcongr
      _ = (2048 / 27 * 10 ^ (-56 : ℤ)) * (η * (k : ℝ)⁻¹) := by norm_num; ring
      _ ≤ 10 ^ (-50 : ℤ) * (η * (k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 10 ^ (-50 : ℤ) * η * (k : ℝ)⁻¹ := by ring
  have hα_diff_le : α * |p - q₀| ≤ 10 ^ (-35 : ℤ) * η * (k : ℝ)⁻¹ := by
    calc α * |p - q₀| ≤ ((k : ℝ) ^ 40)⁻¹ * (4 * w + 1024 / (27 * lam)) := hmd1
      _ = 4 * (((k : ℝ) ^ 40)⁻¹ * w) + ((k : ℝ) ^ 40)⁻¹ * (1024 / (27 * lam)) := by ring
      _ ≤ 4 * (10 ^ (-40 : ℤ) * η * (k : ℝ)⁻¹) + 10 ^ (-50 : ℤ) * η * (k : ℝ)⁻¹ := by gcongr
      _ = (4 * 10 ^ (-40 : ℤ) + 10 ^ (-50 : ℤ) : ℝ) * (η * (k : ℝ)⁻¹) := by ring
      _ ≤ 10 ^ (-35 : ℤ) * (η * (k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 10 ^ (-35 : ℤ) * η * (k : ℝ)⁻¹ := by ring
  have hw_sq_le : w ^ 2 ≤ 10 ^ (-30 : ℤ) * η ^ 2 := by
    have hqk : q₀ / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (hq1.trans hk_ge1)
    calc w ^ 2 = (3600 / 10 ^ 16) * q₀ * η ^ 2 * ((Real.log (k : ℝ)) ^ 2 / (k : ℝ)) := by
          rw [hw2_expr]; ring
      _ ≤ (3600 / 10 ^ 16) * 1 * η ^ 2 * (10 ^ (-20 : ℤ)) := by
          gcongr; exact (div_le_iff₀ hk_pos).mpr (by linarith [hlog2_le_k])
      _ = (3600 / 10 ^ 16 * 10 ^ (-20 : ℤ)) * η ^ 2 := by ring
      _ ≤ 10 ^ (-30 : ℤ) * η ^ 2 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hk40_lam_sq : ((k : ℝ) ^ 40)⁻¹ * (1024 / (27 * lam)) ^ 2 ≤
      10 ^ (-60 : ℤ) * η ^ 2 * (k : ℝ)⁻¹ := by
    have hsq : (1024 / (27 * lam)) ^ 2 ≤ (1024 / 27 * 10 ^ (-16 : ℤ)) ^ 2 * (4 * η ^ 2) := by
      have h1 : 1024 / (27 * lam) ≤ (1024 / 27 * 10 ^ (-16 : ℤ)) * η ^ 2 := by
        calc 1024 / (27 * lam) = (1024 / 27) * lam⁻¹ := by ring
          _ ≤ (1024 / 27) * (10 ^ (-16 : ℤ) * η ^ 2) := by gcongr
          _ = (1024 / 27 * 10 ^ (-16 : ℤ)) * η ^ 2 := by ring
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have hη4 : η ^ 4 ≤ 4 * η ^ 2 := by
        calc η ^ 4 = η ^ 2 * η ^ 2 := by ring
          _ ≤ η ^ 2 * 2 ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le hη2 2) (sq_nonneg η)
          _ = 4 * η ^ 2 := by norm_num; ring
      calc (1024 / (27 * lam)) ^ 2
          ≤ ((1024 / 27 * 10 ^ (-16 : ℤ)) * η ^ 2) ^ 2 := h2
        _ = (1024 / 27 * 10 ^ (-16 : ℤ)) ^ 2 * η ^ 4 := by ring
        _ ≤ (1024 / 27 * 10 ^ (-16 : ℤ)) ^ 2 * (4 * η ^ 2) := by gcongr
    calc ((k : ℝ) ^ 40)⁻¹ * (1024 / (27 * lam)) ^ 2
        ≤ (10 ^ (-40 : ℤ) * (k : ℝ)⁻¹) * ((1024 / 27 * 10 ^ (-16 : ℤ)) ^ 2 * (4 * η ^ 2)) := by
          gcongr
      _ = (10 ^ (-40 : ℤ) * (1024 / 27 * 10 ^ (-16 : ℤ)) ^ 2 * 4) * (η ^ 2 * (k : ℝ)⁻¹) := by
          ring
      _ ≤ 10 ^ (-60 : ℤ) * (η ^ 2 * (k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 10 ^ (-60 : ℤ) * η ^ 2 * (k : ℝ)⁻¹ := by ring
  have hα_diff_sq_le : α * |p - q₀| ^ 2 ≤ 10 ^ (-59 : ℤ) * η ^ 2 * (k : ℝ)⁻¹ := by
    calc α * |p - q₀| ^ 2
        ≤ ((k : ℝ) ^ 40)⁻¹ * (8 * w ^ 2 + 2 * (1024 / (27 * lam)) ^ 2) := hmd2
      _ = 8 * (((k : ℝ) ^ 40)⁻¹ * w ^ 2) + 2 * (((k : ℝ) ^ 40)⁻¹ * (1024 / (27 * lam)) ^ 2) := by
          ring
      _ ≤ 8 * ((10 ^ (-40 : ℤ) * (k : ℝ)⁻¹) * (10 ^ (-30 : ℤ) * η ^ 2)) +
            2 * (10 ^ (-60 : ℤ) * η ^ 2 * (k : ℝ)⁻¹) := by gcongr
      _ = (8 * 10 ^ (-70 : ℤ) + 2 * 10 ^ (-60 : ℤ) : ℝ) * (η ^ 2 * (k : ℝ)⁻¹) := by
          norm_num; ring
      _ ≤ 10 ^ (-59 : ℤ) * (η ^ 2 * (k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 10 ^ (-59 : ℤ) * η ^ 2 * (k : ℝ)⁻¹ := by ring
  have hk_inv_nn : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg k)
  constructor
  · have hconv : μ - |p - q₀| = α * (μA - |p - q₀|) + (1 - α) * (μB - |p - q₀|) := by
      dsimp only [μ]; ring
    rw [hconv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg (sub_nonneg.mpr hα1)]
    have hA_term : α * abs (μA - |p - q₀|) ≤ α * M₂ + α * |p - q₀| := by
      have htri := abs_sub μA (|p - q₀|)
      have h1 : abs (μA - |p - q₀|) ≤ M₂ + |p - q₀| := by
        linarith only [htri, hμA_abs, abs_of_nonneg (abs_nonneg (p - q₀))]
      exact (mul_le_mul_of_nonneg_left h1 hα0).trans_eq (by ring)
    have hB_term : (1 - α) * abs (μB - |p - q₀|) ≤ 2 * 10 ^ (-8 : ℤ) * η * (k : ℝ)⁻¹ :=
      (mul_le_mul (sub_le_self 1 hα0) hμB_k (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hk_tot : (k : ℝ)⁻¹ ≤ q₀ + (k : ℝ)⁻¹ + p := by linarith only [hp0, hq0]
    calc α * abs (μA - |p - q₀|) + (1 - α) * abs (μB - |p - q₀|)
        ≤ (α * M₂ + α * |p - q₀|) + 2 * 10 ^ (-8 : ℤ) * η * (k : ℝ)⁻¹ :=
          add_le_add hA_term hB_term
      _ ≤ 10 ^ (-40 : ℤ) * η * (k : ℝ)⁻¹ + 10 ^ (-35 : ℤ) * η * (k : ℝ)⁻¹ +
            2 * 10 ^ (-8 : ℤ) * η * (k : ℝ)⁻¹ :=
          add_le_add (add_le_add hα_M₂ hα_diff_le) le_rfl
      _ = (10 ^ (-40 : ℤ) + 10 ^ (-35 : ℤ) + 2 * 10 ^ (-8 : ℤ) : ℝ) * (η * (k : ℝ)⁻¹) := by
          ring
      _ ≤ (1 / 100 : ℝ) * (η * (k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (1 / 100 : ℝ) * η * (k : ℝ)⁻¹ := by ring
      _ ≤ (1 / 100 : ℝ) * η * (q₀ + (k : ℝ)⁻¹ + p) :=
          mul_le_mul_of_nonneg_left hk_tot (by positivity)
  · have h1 : α * varA ≤ 8 * 10 ^ (-60 : ℤ) * η ^ 2 * (k : ℝ)⁻¹ := by
      calc α * varA ≤ α * (4 * M₂ ^ 2) := mul_le_mul_of_nonneg_left hVarA_uncond hα0
        _ = 4 * (α * M₂ ^ 2) := by ring
        _ ≤ 4 * (2 * 10 ^ (-60 : ℤ) * η ^ 2 * (k : ℝ)⁻¹) := by gcongr
        _ = 8 * 10 ^ (-60 : ℤ) * η ^ 2 * (k : ℝ)⁻¹ := by ring
    have h2 : (1 - α) * varB ≤ 10 ^ (-16 : ℤ) * η ^ 2 * p :=
      (mul_le_mul (sub_le_self 1 hα0) (hVarB_le.trans hp_lam_le) hVarB_nn zero_le_one).trans_eq
        (one_mul _)
    have hAB_sq : (μA - μB) ^ 2 ≤ 2 * (|p - q₀| - μB) ^ 2 + 4 * M₂ ^ 2 + 4 * |p - q₀| ^ 2 := by
      have htri : |μA - μB| ≤ |μA| + |p - q₀| + |(|p - q₀|) - μB| := by
        have h1 := abs_sub_le μA (|p - q₀|) μB
        have h2 := abs_sub μA (|p - q₀|)
        linarith only [h1, h2, abs_of_nonneg (abs_nonneg (p - q₀))]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
      have htri2_aux : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 2 * c ^ 2 + 4 * a ^ 2 + 4 * b ^ 2 := by
        intro a b c; nlinarith only [sq_nonneg (a + b - c), sq_nonneg (a - b)]
      have htri2 : (|μA| + |p - q₀| + |(|p - q₀|) - μB|) ^ 2 ≤
          2 * (|p - q₀| - μB) ^ 2 + 4 * |μA| ^ 2 + 4 * |p - q₀| ^ 2 := by
        rw [← sq_abs (|p - q₀| - μB)]
        exact htri2_aux |μA| |p - q₀| |(|p - q₀|) - μB|
      have hMsq : |μA| ^ 2 ≤ M₂ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hμA_abs 2
      linarith only [hsq, htri2, hMsq, sq_abs (μA - μB), sq_abs (|p - q₀|)]
    have hB_sq : α * (|p - q₀| - μB) ^ 2 ≤ 4 * 10 ^ (-16 : ℤ) * η ^ 2 * (k : ℝ)⁻¹ := by
      have hB' : (|p - q₀| - μB) ^ 2 ≤ (2 * 10 ^ (-8 : ℤ) * η * (k : ℝ)⁻¹) ^ 2 := by
        rw [← sq_abs (|p - q₀| - μB), abs_sub_comm]
        exact pow_le_pow_left₀ (abs_nonneg _) hμB_k 2
      calc α * (|p - q₀| - μB) ^ 2
          ≤ 1 * (4 * 10 ^ (-16 : ℤ) * η ^ 2 * (k : ℝ)⁻¹ ^ 2) := by
            refine mul_le_mul hα1 (hB'.trans_eq ?_) (sq_nonneg _) zero_le_one
            norm_num; ring
        _ ≤ 4 * 10 ^ (-16 : ℤ) * η ^ 2 * ((k : ℝ)⁻¹ * 1) := by
            rw [one_mul, sq ((k : ℝ)⁻¹)]; gcongr
        _ = 4 * 10 ^ (-16 : ℤ) * η ^ 2 * (k : ℝ)⁻¹ := by ring
    have h3 : α * (1 - α) * (μA - μB) ^ 2 ≤
        (8 * 10 ^ (-16 : ℤ) + 8 * 10 ^ (-60 : ℤ) + 4 * 10 ^ (-59 : ℤ)) * η ^ 2 * (k : ℝ)⁻¹ := by
      calc α * (1 - α) * (μA - μB) ^ 2 ≤ α * 1 * (μA - μB) ^ 2 := by
            gcongr; exact sub_le_self 1 hα0
        _ = α * (μA - μB) ^ 2 := by ring
        _ ≤ α * (2 * (|p - q₀| - μB) ^ 2 + 4 * M₂ ^ 2 + 4 * |p - q₀| ^ 2) := by gcongr
        _ = 2 * (α * (|p - q₀| - μB) ^ 2) + 4 * (α * M₂ ^ 2) + 4 * (α * |p - q₀| ^ 2) := by ring
        _ ≤ 2 * (4 * 10 ^ (-16 : ℤ) * η ^ 2 * (k : ℝ)⁻¹) +
              4 * (2 * 10 ^ (-60 : ℤ) * η ^ 2 * (k : ℝ)⁻¹) +
              4 * (10 ^ (-59 : ℤ) * η ^ 2 * (k : ℝ)⁻¹) := by gcongr
        _ = (8 * 10 ^ (-16 : ℤ) + 8 * 10 ^ (-60 : ℤ) + 4 * 10 ^ (-59 : ℤ)) * η ^ 2 *
              (k : ℝ)⁻¹ := by ring
    have hk_tot : (k : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ + p + q₀ := by linarith only [hp0, hq0]
    have hp_tot : p ≤ (k : ℝ)⁻¹ + p + q₀ := by linarith only [hk_inv_nn, hq0]
    have h1' : α * varA ≤ 8 * 10 ^ (-60 : ℤ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) :=
      h1.trans (mul_le_mul_of_nonneg_left hk_tot (by positivity))
    have h2' : (1 - α) * varB ≤ 10 ^ (-16 : ℤ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) :=
      h2.trans (mul_le_mul_of_nonneg_left hp_tot (by positivity))
    have h3' : α * (1 - α) * (μA - μB) ^ 2 ≤
        (8 * 10 ^ (-16 : ℤ) + 8 * 10 ^ (-60 : ℤ) + 4 * 10 ^ (-59 : ℤ)) * η ^ 2 *
          ((k : ℝ)⁻¹ + p + q₀) :=
      h3.trans (mul_le_mul_of_nonneg_left hk_tot (by positivity))
    calc α * varA + (1 - α) * varB + α * (1 - α) * (μA - μB) ^ 2
        ≤ 8 * 10 ^ (-60 : ℤ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) +
          10 ^ (-16 : ℤ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) +
          (8 * 10 ^ (-16 : ℤ) + 8 * 10 ^ (-60 : ℤ) + 4 * 10 ^ (-59 : ℤ)) * η ^ 2 *
            ((k : ℝ)⁻¹ + p + q₀) := add_le_add (add_le_add h1' h2') h3'
      _ = (8 * 10 ^ (-60 : ℤ) + 10 ^ (-16 : ℤ) +
            (8 * 10 ^ (-16 : ℤ) + 8 * 10 ^ (-60 : ℤ) + 4 * 10 ^ (-59 : ℤ))) *
            (η ^ 2 * ((k : ℝ)⁻¹ + p + q₀)) := by ring
      _ ≤ (1 / 1000 : ℝ) * (η ^ 2 * ((k : ℝ)⁻¹ + p + q₀)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (1 / 1000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) := by ring

private lemma largeBin_varA_le {P_real A X : ℕ → ℝ} {M₂ T μA : ℝ}
    (hP_nn : ∀ z : ℕ, 0 ≤ P_real z) (hP0 : Summable P_real) (hP1 : ∑' z : ℕ, P_real z = 1)
    (hM₂ : 0 < M₂) (hT_bound : |T| ≤ M₂ / 2)
    (hA_eq : ∀ z : ℕ, A z = clamp M₂ (X z))
    (hμA : μA = ∑' z : ℕ, A z * P_real z)
    (hAs_noabs : Summable (fun z : ℕ ↦ A z * P_real z))
    (hA2 : Summable (fun z : ℕ ↦ (A z) ^ 2 * P_real z))
    (hXs : Summable (fun z : ℕ ↦ X z * P_real z))
    (hXs2 : Summable (fun z : ℕ ↦ (X z) ^ 2 * P_real z)) :
    (∑' z : ℕ, (A z - μA) ^ 2 * P_real z) ≤ ∑' z : ℕ, (X z - T) ^ 2 * P_real z := by
  have hid : (∑' z : ℕ, (A z - T) ^ 2 * P_real z) =
      (∑' z : ℕ, (A z - μA) ^ 2 * P_real z) + (μA - T) ^ 2 := by
    have heq : (fun z : ℕ ↦ (A z - T) ^ 2 * P_real z) =
        fun z : ℕ ↦ (A z - μA) ^ 2 * P_real z +
          2 * (μA - T) * (A z * P_real z) +
          ((T - μA) ^ 2 - 2 * μA * (μA - T)) * P_real z := by ext z; ring
    have hA_sub_s : Summable (fun z : ℕ ↦ (A z - μA) ^ 2 * P_real z) := by
      have heq' : (fun z : ℕ ↦ (A z - μA) ^ 2 * P_real z) =
          fun z : ℕ ↦ (A z) ^ 2 * P_real z - 2 * μA * (A z * P_real z) +
            μA ^ 2 * P_real z := by ext z; ring
      rw [heq']; exact ((hA2.sub (hAs_noabs.mul_left _)).add (hP0.mul_left _))
    rw [heq, (hA_sub_s.add (hAs_noabs.mul_left _)).tsum_add (hP0.mul_left _),
      hA_sub_s.tsum_add (hAs_noabs.mul_left _), tsum_mul_left, tsum_mul_left, hP1, ← hμA]
    ring
  have hclamp_le : (∑' z : ℕ, (A z - T) ^ 2 * P_real z) ≤
      ∑' z : ℕ, (X z - T) ^ 2 * P_real z := by
    have hA_sub_s : Summable (fun z : ℕ ↦ (A z - T) ^ 2 * P_real z) := by
      have heq' : (fun z : ℕ ↦ (A z - T) ^ 2 * P_real z) =
          fun z : ℕ ↦ (A z) ^ 2 * P_real z - 2 * T * (A z * P_real z) +
            T ^ 2 * P_real z := by ext z; ring
      rw [heq']; exact ((hA2.sub (hAs_noabs.mul_left _)).add (hP0.mul_left _))
    have hX_sub_s : Summable (fun z : ℕ ↦ (X z - T) ^ 2 * P_real z) := by
      have heq' : (fun z : ℕ ↦ (X z - T) ^ 2 * P_real z) =
          fun z : ℕ ↦ (X z) ^ 2 * P_real z - 2 * T * (X z * P_real z) +
            T ^ 2 * P_real z := by ext z; ring
      rw [heq']; exact ((hXs2.sub (hXs.mul_left _)).add (hP0.mul_left _))
    refine hA_sub_s.tsum_le_tsum (fun z ↦ ?_) hX_sub_s
    refine mul_le_mul_of_nonneg_right ?_ (hP_nn z)
    have hc := abs_clamp_sub_target_le (M := M₂) (hT_bound.trans (by linarith)) (x := X z)
    rw [← hA_eq z] at hc
    have hsq := sq_le_sq' (abs_le.mp hc).1 (abs_le.mp hc).2
    linarith [sq_abs (A z - T), sq_abs (X z - T)]
  calc (∑' z : ℕ, (A z - μA) ^ 2 * P_real z)
      ≤ (∑' z : ℕ, (A z - μA) ^ 2 * P_real z) + (μA - T) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = ∑' z : ℕ, (A z - T) ^ 2 * P_real z := hid.symm
    _ ≤ ∑' z : ℕ, (X z - T) ^ 2 * P_real z := hclamp_le

private lemma largeBin_varB_le {P_real B : ℕ → ℝ} {p q₀ lam μB : ℝ}
    (hP_nn : ∀ z : ℕ, 0 ≤ P_real z) (hP0 : Summable P_real) (hP1 : ∑' z : ℕ, P_real z = 1)
    (hB_eq : ∀ z : ℕ, B z = |(z : ℝ) / lam - q₀|)
    (hμB : μB = ∑' z : ℕ, B z * P_real z)
    (hBs_noabs : Summable (fun z : ℕ ↦ B z * P_real z))
    (hB2 : Summable (fun z : ℕ ↦ (B z) ^ 2 * P_real z))
    (hEmp1 : Summable (fun z : ℕ ↦ ((z : ℝ) / lam - p) ^ 2 * P_real z))
    (hEmp2 : (∑' z : ℕ, ((z : ℝ) / lam - p) ^ 2 * P_real z) = p / lam) :
    (∑' z : ℕ, (B z - μB) ^ 2 * P_real z) ≤ p / lam := by
  have hid : (∑' z : ℕ, (B z - |p - q₀|) ^ 2 * P_real z) =
      (∑' z : ℕ, (B z - μB) ^ 2 * P_real z) + (μB - |p - q₀|) ^ 2 := by
    have heq : (fun z : ℕ ↦ (B z - |p - q₀|) ^ 2 * P_real z) =
        fun z : ℕ ↦ (B z - μB) ^ 2 * P_real z +
          2 * (μB - |p - q₀|) * (B z * P_real z) +
          ((|p - q₀| - μB) ^ 2 - 2 * μB * (μB - |p - q₀|)) * P_real z := by ext z; ring
    have hB_sub_s : Summable (fun z : ℕ ↦ (B z - μB) ^ 2 * P_real z) := by
      have heq' : (fun z : ℕ ↦ (B z - μB) ^ 2 * P_real z) =
          fun z : ℕ ↦ (B z) ^ 2 * P_real z - 2 * μB * (B z * P_real z) +
            μB ^ 2 * P_real z := by ext z; ring
      rw [heq']; exact ((hB2.sub (hBs_noabs.mul_left _)).add (hP0.mul_left _))
    rw [heq, (hB_sub_s.add (hBs_noabs.mul_left _)).tsum_add (hP0.mul_left _),
      hB_sub_s.tsum_add (hBs_noabs.mul_left _), tsum_mul_left, tsum_mul_left, hP1, ← hμB]
    ring
  have hpt_le : (∑' z : ℕ, (B z - |p - q₀|) ^ 2 * P_real z) ≤ p / lam := by
    have hsub_s : Summable (fun z : ℕ ↦ (B z - |p - q₀|) ^ 2 * P_real z) := by
      have heq' : (fun z : ℕ ↦ (B z - |p - q₀|) ^ 2 * P_real z) =
          fun z : ℕ ↦ (B z) ^ 2 * P_real z - 2 * |p - q₀| * (B z * P_real z) +
            |p - q₀| ^ 2 * P_real z := by ext z; ring
      rw [heq']; exact ((hB2.sub (hBs_noabs.mul_left _)).add (hP0.mul_left _))
    rw [← hEmp2]
    refine hsub_s.tsum_le_tsum (fun z ↦ ?_) hEmp1
    refine mul_le_mul_of_nonneg_right ?_ (hP_nn z)
    have htri : |(B z - |p - q₀|)| ≤ |(z : ℝ) / lam - p| := by
      simpa [hB_eq z, sub_sub_sub_cancel_right] using
        abs_abs_sub_abs_le_abs_sub ((z : ℝ) / lam - q₀) (p - q₀)
    have hsq := sq_le_sq' (abs_le.mp htri).1 (abs_le.mp htri).2
    linarith [sq_abs (B z - |p - q₀|), sq_abs ((z : ℝ) / lam - p)]
  calc (∑' z : ℕ, (B z - μB) ^ 2 * P_real z)
      ≤ (∑' z : ℕ, (B z - μB) ^ 2 * P_real z) + (μB - |p - q₀|) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
    _ = ∑' z : ℕ, (B z - |p - q₀|) ^ 2 * P_real z := hid.symm
    _ ≤ p / lam := hpt_le

private lemma largeBin_clamp_bias_le {k m : ℕ} (hk : 2 ^ 150 ≤ k) (hk_pos : 0 < (k : ℝ))
    {η q₀ w M₂ μA T varX : ℝ} (hη : 0 < η) (hq0 : 0 ≤ q₀) (hw_pos : 0 < w)
    (hlog_ge1 : 1 ≤ Real.log (k : ℝ))
    (hm_eq : m = Nat.floor (Real.log (k : ℝ) / 100))
    (hw_expr : w = (60 / 10 ^ 8) * η * Real.log (k : ℝ) * Real.sqrt (q₀ / (k : ℝ)))
    (hM₂_eq : M₂ = (k : ℝ) * w)
    (hcb : |μA - T| ≤ 2 * varX / M₂)
    (hVarX_le2 : varX ≤ ((m : ℝ) + 1) ^ 3 * w ^ 2 * (36 : ℝ) ^ m / 20000) :
    |μA - T| ≤ 10 ^ (-30 : ℤ) * η * (q₀ + (k : ℝ)⁻¹) := by
  have hlg := large_growth_deg5_le hk
  rw [← hm_eq] at hlg
  have hamgm : 2 * Real.sqrt (q₀ / (k : ℝ)) ≤ q₀ + (k : ℝ)⁻¹ := by
    have h0 : Real.sqrt (q₀ / (k : ℝ)) = Real.sqrt q₀ * Real.sqrt ((k : ℝ)⁻¹) := by
      rw [div_eq_mul_inv, Real.sqrt_mul hq0]
    rw [h0]
    have hsq_id : (Real.sqrt q₀ - Real.sqrt ((k : ℝ)⁻¹)) ^ 2 =
        Real.sqrt q₀ ^ 2 + Real.sqrt ((k : ℝ)⁻¹) ^ 2 -
          2 * (Real.sqrt q₀ * Real.sqrt ((k : ℝ)⁻¹)) := by ring
    linarith [sq_nonneg (Real.sqrt q₀ - Real.sqrt ((k : ℝ)⁻¹)),
      Real.sq_sqrt hq0, Real.sq_sqrt (inv_nonneg.mpr hk_pos.le)]
  calc |μA - T| ≤ 2 * varX / M₂ := hcb
    _ ≤ 2 * (((m : ℝ) + 1) ^ 3 * w ^ 2 * (36 : ℝ) ^ m / 20000) / ((k : ℝ) * w) := by
          rw [hM₂_eq]; gcongr
    _ = (2 / 20000) * (((m : ℝ) + 1) ^ 3 * (36 : ℝ) ^ m / (k : ℝ)) * w := by
          have := hw_pos.ne'; have := hk_pos.ne'; field_simp
    _ = (2 / 20000 * (60 / 10 ^ 8)) *
          (((m : ℝ) + 1) ^ 3 * Real.log (k : ℝ) * (36 : ℝ) ^ m / (k : ℝ)) *
          η * Real.sqrt (q₀ / (k : ℝ)) := by rw [hw_expr]; ring
    _ ≤ (2 / 20000 * (60 / 10 ^ 8)) *
          (((m : ℝ) + 1) ^ 3 * (Real.log (k : ℝ)) ^ 2 * (36 : ℝ) ^ m / (k : ℝ)) *
          η * Real.sqrt (q₀ / (k : ℝ)) := by
          have hlog12 : Real.log (k : ℝ) ≤ (Real.log (k : ℝ)) ^ 2 := by
            calc Real.log (k : ℝ) = Real.log (k : ℝ) * 1 := (mul_one _).symm
              _ ≤ Real.log (k : ℝ) * Real.log (k : ℝ) := by gcongr
              _ = (Real.log (k : ℝ)) ^ 2 := (sq _).symm
          gcongr
    _ ≤ (2 / 20000 * (60 / 10 ^ 8)) * ((10 : ℝ) ^ (-20 : ℤ) * (k : ℝ) / (k : ℝ)) *
          η * ((q₀ + (k : ℝ)⁻¹) / 2) := by
          gcongr; linarith
    _ = (2 / 20000 * (60 / 10 ^ 8) * 10 ^ (-20 : ℤ) / 2) * (η * (q₀ + (k : ℝ)⁻¹)) := by
          rw [mul_div_assoc, div_self hk_pos.ne', mul_one]; ring
    _ ≤ 10 ^ (-30 : ℤ) * (η * (q₀ + (k : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 10 ^ (-30 : ℤ) * η * (q₀ + (k : ℝ)⁻¹) := by ring

private lemma largeBin_μB_k_le {k : ℕ} {η p lam q₀ : ℝ}
    (hη : 0 ≤ η) (_hk_pos : 0 < (k : ℝ)) (hlam : 0 < lam) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hk40_le2 : ((k : ℝ) ^ 40)⁻¹ ≤ (k : ℝ)⁻¹ ^ 2)
    (hp_lam_le : p / lam ≤ 10 ^ (-16 : ℤ) * η ^ 2 * p)
    (htail : (if q₀ ≤ p then
        ((poissonPMF (lam * p) (mul_nonneg hlam.le hp0)).toOuterMeasure
          {Z : ℕ | (Z : ℝ) ≤ lam * q₀}).toReal
      else
        ((poissonPMF (lam * p) (mul_nonneg hlam.le hp0)).toOuterMeasure
          {Z : ℕ | lam * q₀ ≤ (Z : ℝ)}).toReal) ≤ ((k : ℝ) ^ 40)⁻¹) :
    abs ((∑' z : ℕ, |(z : ℝ) / lam - q₀| *
      (poissonPMF (lam * p) (mul_nonneg hlam.le hp0) z).toReal) - |p - q₀|) ≤
      2 * 10 ^ (-8 : ℤ) * η * (k : ℝ)⁻¹ := by
  have hb := emp_sign_flip_bias_le hlam hp0 htail
  have hsq : Real.sqrt (((k : ℝ) ^ 40)⁻¹ * (p / lam)) ≤ 10 ^ (-8 : ℤ) * η * (k : ℝ)⁻¹ := by
    calc Real.sqrt (((k : ℝ) ^ 40)⁻¹ * (p / lam))
        ≤ Real.sqrt ((k : ℝ)⁻¹ ^ 2 * (10 ^ (-16 : ℤ) * η ^ 2 * 1)) := by
          apply Real.sqrt_le_sqrt
          refine mul_le_mul hk40_le2
            (hp_lam_le.trans (mul_le_mul_of_nonneg_left hp1 (by positivity)))
            (by positivity) (by positivity)
      _ = 10 ^ (-8 : ℤ) * η * (k : ℝ)⁻¹ := by
          rw [show (k : ℝ)⁻¹ ^ 2 * (10 ^ (-16 : ℤ) * η ^ 2 * 1) =
            (10 ^ (-8 : ℤ) * η * (k : ℝ)⁻¹) ^ 2 by norm_num; ring,
            Real.sqrt_sq (by positivity)]
  linarith

theorem largeBinEst_moments {k m : ℕ} (hk : 2 ^ 150 ≤ k) {η lam Δ₀ p q₀ w : ℝ}
    (hη : 0 < η) (hη2 : η ≤ 2)
    (hlam_eq : lam = (10 ^ 16 : ℝ) * (k : ℝ) / (η ^ 2 * Real.log (k : ℝ)))
    (hm_eq : m = Nat.floor (Real.log (k : ℝ) / 100))
    (hΔ_eq : Δ₀ = (14400 : ℝ) * Real.log (k : ℝ) / lam)
    (hw_eq : w = 60 * Real.sqrt (q₀ * Real.log (k : ℝ) / lam))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hqΔ : Δ₀ < q₀) (hq1 : q₀ ≤ 1) :
    let P := poissonPMF (lam * p) (mul_nonneg (by
      have h103 := log_ge_103_of_ge_pow150 hk
      have _ : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) (k_ge_pow10_45 hk)
      rw [hlam_eq]; positivity) hp0)
    let μ := ∑' y : ℕ, ∑' z : ℕ, largeBinEst k m lam w q₀ y z * (P y).toReal * (P z).toReal
    abs (μ - |p - q₀|) ≤ (1 / 100 : ℝ) * η * (q₀ + (k : ℝ)⁻¹ + p) ∧
    (∑' y : ℕ, ∑' z : ℕ,
      (largeBinEst k m lam w q₀ y z - μ) ^ 2 * (P y).toReal * (P z).toReal) ≤
      (1 / 1000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) := by
  classical
  have h103 := log_ge_103_of_ge_pow150 hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) (k_ge_pow10_45 hk)
  have hk_ge45 : (10 : ℝ) ^ 45 ≤ (k : ℝ) := k_ge_pow10_45 hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hlam : 0 < lam := by rw [hlam_eq]; positivity
  have hΔ_pos : 0 < Δ₀ := by rw [hΔ_eq]; positivity
  have hq0 : 0 ≤ q₀ := (hΔ_pos.trans hqΔ).le
  have hq_pos : 0 < q₀ := hΔ_pos.trans hqΔ
  have hw_pos : 0 < w := by
    rw [hw_eq]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hw_lt : w < q₀ / 2 := w_lt_half_q hk hlam hΔ_eq hqΔ hw_eq
  have hw2 : w ^ 2 = 3600 * q₀ * Real.log (k : ℝ) / lam :=
    w_sq_eq hlam hq0 (by linarith) hw_eq
  have hm_bds := m_bounds_of_ge_pow150 hk
  have hm1 : 1 ≤ m := by rw [hm_eq]; exact hm_bds.1
  have hm_ge : Real.log (k : ℝ) / 200 ≤ (m : ℝ) := by rw [hm_eq]; exact hm_bds.2.1
  have hm_le : (m : ℝ) ≤ Real.log (k : ℝ) / 100 := by rw [hm_eq]; exact hm_bds.2.2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hk_inv : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk_ge1
  have hlog4 := log_pow_four_le_k hk
  have hlog_le_k : Real.log (k : ℝ) ≤ (k : ℝ) :=
    (Real.log_le_sub_one_of_pos hk_pos).trans (by linarith)
  have hlog2_le_k : (Real.log (k : ℝ)) ^ 2 ≤ (10 : ℝ) ^ (-20 : ℤ) * (k : ℝ) := by
    have : (Real.log (k : ℝ)) ^ 2 ≤ (Real.log (k : ℝ)) ^ 4 := by
      have : 1 ≤ Real.log (k : ℝ) := by linarith
      calc (Real.log (k : ℝ)) ^ 2 = (Real.log (k : ℝ)) ^ 2 * 1 ^ 2 := by ring
        _ ≤ (Real.log (k : ℝ)) ^ 2 * (Real.log (k : ℝ)) ^ 2 := by gcongr
        _ = (Real.log (k : ℝ)) ^ 4 := by ring
    exact this.trans hlog4
  have hk39_le : ((k : ℝ) ^ 40)⁻¹ ≤ 10 ^ (-40 : ℤ) * (k : ℝ)⁻¹ := by
    have hpow : ((k : ℝ) ^ 40)⁻¹ = ((k : ℝ) ^ 39)⁻¹ * (k : ℝ)⁻¹ := by
      have := hk_pos.ne'; field_simp
    have hk39 : (10 : ℝ) ^ 40 ≤ (k : ℝ) ^ 39 := by
      calc (10 : ℝ) ^ 40 ≤ (10 : ℝ) ^ 45 := by norm_num
        _ ≤ (k : ℝ) := hk_ge45
        _ = (k : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (k : ℝ) ^ 39 := pow_le_pow_right₀ hk_ge1 (by norm_num)
    have hk39_inv : ((k : ℝ) ^ 39)⁻¹ ≤ 10 ^ (-40 : ℤ) := by
      rw [show (10 : ℝ) ^ (-40 : ℤ) = ((10 : ℝ) ^ 40)⁻¹ by norm_num]
      exact inv_anti₀ (by positivity) hk39
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hk39_inv (by positivity)
  have hk40_le2 : ((k : ℝ) ^ 40)⁻¹ ≤ (k : ℝ)⁻¹ ^ 2 := by
    calc ((k : ℝ) ^ 40)⁻¹ ≤ ((k : ℝ) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ hk_ge1 (by norm_num : 2 ≤ 40))
      _ = (k : ℝ)⁻¹ ^ 2 := (inv_pow _ _).symm
  have hk38_le : ((k : ℝ) ^ 40)⁻¹ * (k : ℝ) ≤ 10 ^ (-40 : ℤ) * (k : ℝ)⁻¹ := by
    have hpow : ((k : ℝ) ^ 40)⁻¹ * (k : ℝ) = ((k : ℝ) ^ 38)⁻¹ * (k : ℝ)⁻¹ := by
      have := hk_pos.ne'; field_simp
    have hk38 : (10 : ℝ) ^ 40 ≤ (k : ℝ) ^ 38 := by
      calc (10 : ℝ) ^ 40 ≤ (10 : ℝ) ^ 45 := by norm_num
        _ ≤ (k : ℝ) := hk_ge45
        _ = (k : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (k : ℝ) ^ 38 := pow_le_pow_right₀ hk_ge1 (by norm_num)
    have hk38_inv : ((k : ℝ) ^ 38)⁻¹ ≤ 10 ^ (-40 : ℤ) := by
      rw [show (10 : ℝ) ^ (-40 : ℤ) = ((10 : ℝ) ^ 40)⁻¹ by norm_num]
      exact inv_anti₀ (by positivity) hk38
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hk38_inv (by positivity)
  have hk37_le : ((k : ℝ) ^ 40)⁻¹ * (k : ℝ) ^ 2 ≤ 10 ^ (-40 : ℤ) * (k : ℝ)⁻¹ := by
    have hpow : ((k : ℝ) ^ 40)⁻¹ * (k : ℝ) ^ 2 = ((k : ℝ) ^ 37)⁻¹ * (k : ℝ)⁻¹ := by
      have := hk_pos.ne'; field_simp
    have hk37 : (10 : ℝ) ^ 40 ≤ (k : ℝ) ^ 37 := by
      calc (10 : ℝ) ^ 40 ≤ (10 : ℝ) ^ 45 := by norm_num
        _ ≤ (k : ℝ) := hk_ge45
        _ = (k : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (k : ℝ) ^ 37 := pow_le_pow_right₀ hk_ge1 (by norm_num)
    have hk37_inv : ((k : ℝ) ^ 37)⁻¹ ≤ 10 ^ (-40 : ℤ) := by
      rw [show (10 : ℝ) ^ (-40 : ℤ) = ((10 : ℝ) ^ 40)⁻¹ by norm_num]
      exact inv_anti₀ (by positivity) hk37
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hk37_inv (by positivity)
  have hk36_le : ((k : ℝ) ^ 40)⁻¹ * (k : ℝ) ^ 3 ≤ 10 ^ (-40 : ℤ) * (k : ℝ)⁻¹ := by
    have hpow : ((k : ℝ) ^ 40)⁻¹ * (k : ℝ) ^ 3 = ((k : ℝ) ^ 36)⁻¹ * (k : ℝ)⁻¹ := by
      have := hk_pos.ne'; field_simp
    have hk36 : (10 : ℝ) ^ 40 ≤ (k : ℝ) ^ 36 := by
      calc (10 : ℝ) ^ 40 ≤ (10 : ℝ) ^ 45 := by norm_num
        _ ≤ (k : ℝ) := hk_ge45
        _ = (k : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (k : ℝ) ^ 36 := pow_le_pow_right₀ hk_ge1 (by norm_num)
    have hk36_inv : ((k : ℝ) ^ 36)⁻¹ ≤ 10 ^ (-40 : ℤ) := by
      rw [show (10 : ℝ) ^ (-40 : ℤ) = ((10 : ℝ) ^ 40)⁻¹ by norm_num]
      exact inv_anti₀ (by positivity) hk36
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hk36_inv (by positivity)
  have hinv_lam : lam⁻¹ = η ^ 2 * Real.log (k : ℝ) / (10 ^ 16 * (k : ℝ)) := by
    rw [hlam_eq]
    have hk_ne := hk_pos.ne'
    have hlog_ne : Real.log (k : ℝ) ≠ 0 := by linarith
    have hη_ne := hη.ne'
    field_simp
  have hinv_lam_le : lam⁻¹ ≤ 10 ^ (-16 : ℤ) * η ^ 2 := by
    calc lam⁻¹ = 10 ^ (-16 : ℤ) * η ^ 2 * (Real.log (k : ℝ) / (k : ℝ)) := by
          rw [hinv_lam]; norm_num; ring
      _ ≤ 10 ^ (-16 : ℤ) * η ^ 2 * 1 := by gcongr; exact (div_le_one hk_pos).mpr hlog_le_k
      _ = 10 ^ (-16 : ℤ) * η ^ 2 := mul_one _
  have hw_expr : w = (60 / 10 ^ 8) * η * Real.log (k : ℝ) * Real.sqrt (q₀ / (k : ℝ)) := by
    have hqlam : q₀ * Real.log (k : ℝ) / lam =
        (1 / 10 ^ 16) * (q₀ / (k : ℝ)) * (η * Real.log (k : ℝ)) ^ 2 := by
      rw [hlam_eq]
      have hk_ne := hk_pos.ne'; have hlog_ne : Real.log (k : ℝ) ≠ 0 := by linarith
      have hη_ne := hη.ne'; field_simp
    have hsq16 : Real.sqrt (1 / 10 ^ 16 : ℝ) = 1 / 10 ^ 8 := by
      rw [show (1 / 10 ^ 16 : ℝ) = (1 / 10 ^ 8) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    rw [hw_eq, hqlam, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hsq16,
      Real.sqrt_sq (by positivity)]
    ring
  have hw2_expr : w ^ 2 = (3600 / 10 ^ 16) * q₀ * η ^ 2 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ) := by
    rw [hw2, hlam_eq]
    have hk_ne := hk_pos.ne'; have hlog_ne : Real.log (k : ℝ) ≠ 0 := by linarith
    have hη_ne := hη.ne'; field_simp
  have hw_le_log : w ≤ (60 / 10 ^ 8) * η * Real.log (k : ℝ) := by
    have hqk1 : q₀ / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (hq1.trans hk_ge1)
    have hsqrt1 : Real.sqrt (q₀ / (k : ℝ)) ≤ 1 := by
      calc Real.sqrt (q₀ / (k : ℝ)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hqk1
        _ = 1 := Real.sqrt_one
    calc w = (60 / 10 ^ 8) * η * Real.log (k : ℝ) * Real.sqrt (q₀ / (k : ℝ)) := hw_expr
      _ ≤ (60 / 10 ^ 8) * η * Real.log (k : ℝ) * 1 := by gcongr
      _ = (60 / 10 ^ 8) * η * Real.log (k : ℝ) := mul_one _
  have hw_le_k : w ≤ (60 / 10 ^ 8) * η * (k : ℝ) := by
    calc w ≤ (60 / 10 ^ 8) * η * Real.log (k : ℝ) := hw_le_log
      _ ≤ (60 / 10 ^ 8) * η * (k : ℝ) := by gcongr
  let P := poissonPMF (lam * p) (mul_nonneg hlam.le hp0)
  let S : Set ℕ := {y : ℕ | |(y : ℝ) / lam - q₀| ≤ w / 2}
  let Pu := unitAbsPoly m
  let Pl := Polynomial.C w * Pu
  let M₂ := (k : ℝ) * w
  have hM₂ : 0 < M₂ := by positivity
  let X : ℕ → ℝ := fun z ↦
    ∑ j ∈ Finset.range (m + 1), (w * Pu.coeff j * (w⁻¹) ^ j) * shiftedDescEst lam q₀ j z
  let A : ℕ → ℝ := fun z ↦ clamp M₂ (X z)
  let B : ℕ → ℝ := fun z ↦ |(z : ℝ) / lam - q₀|
  have hPu := unitAbsPoly_spec hm1
  have hPl_deg : Pl.natDegree ≤ m := (Polynomial.natDegree_C_mul_le w Pu).trans hPu.1
  have hP0 := poisson_summable_one (mul_nonneg hlam.le hp0)
  change Summable (fun z : ℕ ↦ (P z).toReal) at hP0
  have hP1 := poisson_tsum_one (mul_nonneg hlam.le hp0)
  change ∑' z : ℕ, (P z).toReal = 1 at hP1
  have hem := emp_poisson_moments hlam hp0 (q₀ := q₀)
  have hAs : Summable (fun z : ℕ ↦ |A z| * (P z).toReal) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦ ?_) (hP0.mul_left M₂)
    exact mul_le_mul_of_nonneg_right (abs_clamp_le hM₂.le (X z)) ENNReal.toReal_nonneg
  have hA2 : Summable (fun z : ℕ ↦ (A z) ^ 2 * (P z).toReal) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦ ?_) (hP0.mul_left (M₂ ^ 2))
    have h1 : (A z) ^ 2 ≤ M₂ ^ 2 :=
      (sq_abs (A z)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (abs_clamp_le hM₂.le (X z)) 2)
    exact mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg
  have hXs2 : Summable (fun z : ℕ ↦ (X z) ^ 2 * (P z).toReal) :=
    summable_polyDescEst_sq_poisson (fun j ↦ w * Pu.coeff j * (w⁻¹) ^ j) m hlam hp0
  have hXs_abs : Summable (fun z : ℕ ↦ |X z| * (P z).toReal) := by
    have hdom : Summable (fun z : ℕ ↦ ((X z) ^ 2 + 1) * (P z).toReal) := by
      have heq : (fun z : ℕ ↦ ((X z) ^ 2 + 1) * (P z).toReal) =
          fun z : ℕ ↦ (X z) ^ 2 * (P z).toReal + (P z).toReal := by ext z; ring
      rw [heq]; exact hXs2.add hP0
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun z ↦ ?_) hdom
    have hxt : |X z| ≤ (X z) ^ 2 + 1 := by nlinarith [sq_nonneg (|X z| - 1), sq_abs (X z)]
    exact mul_le_mul_of_nonneg_right hxt ENNReal.toReal_nonneg
  have hXs : Summable (fun z : ℕ ↦ X z * (P z).toReal) :=
    Summable.of_norm_bounded hXs_abs fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  let T : ℝ := w * Pu.eval ((p - q₀) / w)
  have hX_mean : ∑' z : ℕ, X z * (P z).toReal = T := by
    have hX_eq : ∀ z : ℕ, X z =
        ∑ j ∈ Finset.range (m + 1), (Pl.coeff j * (w⁻¹) ^ j) * shiftedDescEst lam q₀ j z := by
      intro z; simp only [X, Pl, Polynomial.coeff_C_mul]
    simp_rw [hX_eq]
    rw [tsum_polyDescEst_eq Pl m hPl_deg hlam hp0 (q₀ := q₀) (scale := w⁻¹)]
    simp [Pl, T, div_eq_mul_inv, mul_comm]
  have hAs_noabs : Summable (fun z : ℕ ↦ A z * (P z).toReal) :=
    Summable.of_norm_bounded hAs fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have hBs : Summable (fun z : ℕ ↦ |B z| * (P z).toReal) := by
    simpa [B, abs_abs] using hem.2.1
  have hB2_noabs : Summable (fun z : ℕ ↦ (B z) ^ 2 * (P z).toReal) := by
    simpa [B] using hem.2.2.1
  have hsplit := bin_cond_split (mul_nonneg hlam.le hp0) S A B hAs hBs hA2 hB2_noabs
  have hf_eq : ∀ y z : ℕ, largeBinEst k m lam w q₀ y z = if y ∈ S then A z else B z := by
    intro y z
    rw [largeBinEst_def]
    simp only [S, Set.mem_ofPred_eq, A, B, X, Pu, M₂]
  set α := (P.toOuterMeasure S).toReal
  set μA := ∑' z : ℕ, A z * (P z).toReal
  set μB := ∑' z : ℕ, B z * (P z).toReal
  set μ := α * μA + (1 - α) * μB
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  have hα1 : α ≤ 1 := prob_le_one
  have hμA_abs : |μA| ≤ M₂ := by
    have hnorm := norm_tsum_le_tsum_norm (hAs.congr fun z ↦ by
      rw [← abs_of_nonneg ENNReal.toReal_nonneg, ← abs_mul, ← Real.norm_eq_abs])
    calc |μA| ≤ ∑' z : ℕ, |A z| * (P z).toReal := by
          simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using hnorm
      _ ≤ ∑' z : ℕ, M₂ * (P z).toReal :=
          hAs.tsum_le_tsum (fun z ↦ mul_le_mul_of_nonneg_right (abs_clamp_le hM₂.le (X z))
            ENNReal.toReal_nonneg) (hP0.mul_left M₂)
      _ = M₂ := by rw [tsum_mul_left, hP1, mul_one]
  have hμ_eq : (∑' y : ℕ, ∑' z : ℕ,
      largeBinEst k m lam w q₀ y z * (P y).toReal * (P z).toReal) = μ := by
    have hc : (fun y : ℕ ↦ ∑' z : ℕ,
        largeBinEst k m lam w q₀ y z * (P y).toReal * (P z).toReal) =
        fun y : ℕ ↦ ∑' z : ℕ, (if y ∈ S then A z else B z) * (P y).toReal * (P z).toReal := by
      ext y; refine tsum_congr fun z ↦ by rw [hf_eq y z]
    rw [hc]
    exact hsplit.1
  have hvar_eq : (∑' y : ℕ, ∑' z : ℕ,
      (largeBinEst k m lam w q₀ y z - μ) ^ 2 * (P y).toReal * (P z).toReal) =
      α * (∑' z : ℕ, (A z - μA) ^ 2 * (P z).toReal) +
        (1 - α) * (∑' z : ℕ, (B z - μB) ^ 2 * (P z).toReal) +
        α * (1 - α) * (μA - μB) ^ 2 := by
    have hc : (fun y : ℕ ↦ ∑' z : ℕ,
        (largeBinEst k m lam w q₀ y z - μ) ^ 2 * (P y).toReal * (P z).toReal) =
        fun y : ℕ ↦ ∑' z : ℕ,
          ((if y ∈ S then A z else B z) - μ) ^ 2 * (P y).toReal * (P z).toReal := by
      ext y; refine tsum_congr fun z ↦ by rw [hf_eq y z]
    rw [hc]
    exact hsplit.2
  dsimp only
  rw [hμ_eq, hvar_eq]
  have hVarA_uncond : (∑' z : ℕ, (A z - μA) ^ 2 * (P z).toReal) ≤ 4 * M₂ ^ 2 := by
    have hA_sub_s : Summable (fun z : ℕ ↦ (A z - μA) ^ 2 * (P z).toReal) := by
      have heq' : (fun z : ℕ ↦ (A z - μA) ^ 2 * (P z).toReal) =
          fun z : ℕ ↦ (A z) ^ 2 * (P z).toReal - 2 * μA * (A z * (P z).toReal) +
            μA ^ 2 * (P z).toReal := by ext z; ring
      rw [heq']; exact ((hA2.sub (hAs_noabs.mul_left _)).add (hP0.mul_left _))
    calc (∑' z : ℕ, (A z - μA) ^ 2 * (P z).toReal)
        ≤ ∑' z : ℕ, (4 * M₂ ^ 2) * (P z).toReal := by
          refine hA_sub_s.tsum_le_tsum (fun z ↦ ?_) (hP0.mul_left _)
          refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
          have h1 : |A z - μA| ≤ 2 * M₂ :=
            (abs_sub _ _).trans (by linarith [abs_clamp_le hM₂.le (X z), hμA_abs])
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          linarith [sq_abs (A z - μA), show (2 * M₂) ^ 2 = 4 * M₂ ^ 2 by ring]
      _ = 4 * M₂ ^ 2 := by rw [tsum_mul_left, hP1, mul_one]
  have hVarB_le : (∑' z : ℕ, (B z - μB) ^ 2 * (P z).toReal) ≤ p / lam := by
    have hBs_noabs : Summable (fun z : ℕ ↦ B z * (P z).toReal) :=
      Summable.of_norm_bounded hBs fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact largeBin_varB_le (fun _ ↦ ENNReal.toReal_nonneg) hP0 hP1 (fun _ ↦ rfl) rfl
      hBs_noabs hB2_noabs hem.1 hem.2.2.2
  have hVarB_nn : 0 ≤ ∑' z : ℕ, (B z - μB) ^ 2 * (P z).toReal :=
    tsum_nonneg fun z ↦ mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hVarA_nn : 0 ≤ ∑' z : ℕ, (A z - μA) ^ 2 * (P z).toReal :=
    tsum_nonneg fun z ↦ mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hμB_uncond : abs (μB - |p - q₀|) ≤ 2 * Real.sqrt (p / lam) := by
    rw [← one_mul (p / lam)]
    refine emp_sign_flip_bias_le hlam hp0 (q₀ := q₀) (tailProb := 1) ?_
    split_ifs <;> exact prob_le_one
  have hp_lam_le : p / lam ≤ 10 ^ (-16 : ℤ) * η ^ 2 * p := by
    calc p / lam = p * lam⁻¹ := div_eq_mul_inv p lam
      _ ≤ p * (10 ^ (-16 : ℤ) * η ^ 2) := by gcongr
      _ = 10 ^ (-16 : ℤ) * η ^ 2 * p := by ring
  by_cases hpw : |p - q₀| ≤ w
  · have ht_icc : (p - q₀) / w ∈ Set.Icc (-1 : ℝ) 1 := by
      have h1 : |(p - q₀) / w| ≤ 1 := by
        rw [abs_div, abs_of_pos hw_pos]
        exact (div_le_one hw_pos).mpr hpw
      exact abs_le.mp h1
    have hjac_u := hPu.2.1 ((p - q₀) / w) ht_icc
    have hjac_err : |(|p - q₀|) - T| ≤ 16 * w / (m : ℝ) := by
      have h1 : |(|p - q₀|) - T| = w * |(|(p - q₀) / w|) - Pu.eval ((p - q₀) / w)| := by
        have heq1 : |(p - q₀) / w| = |p - q₀| / w := by rw [abs_div, abs_of_pos hw_pos]
        have heq2 : w * (|(p - q₀) / w| - Pu.eval ((p - q₀) / w)) = |p - q₀| - T := by
          rw [heq1, mul_sub, mul_div_cancel₀ _ hw_pos.ne']
        rw [← heq2, abs_mul, abs_of_pos hw_pos]
      calc |(|p - q₀|) - T|
          = w * |(|(p - q₀) / w|) - Pu.eval ((p - q₀) / w)| := h1
        _ ≤ w * (16 / (m : ℝ)) := mul_le_mul_of_nonneg_left hjac_u hw_pos.le
        _ = 16 * w / (m : ℝ) := by ring
    have h16w_le : 16 * w / (m : ℝ) ≤ (1 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by
      have hamgm : 2 * Real.sqrt (q₀ / (k : ℝ)) ≤ q₀ + (k : ℝ)⁻¹ := by
        have h0 : Real.sqrt (q₀ / (k : ℝ)) = Real.sqrt q₀ * Real.sqrt ((k : ℝ)⁻¹) := by
          rw [div_eq_mul_inv, Real.sqrt_mul hq0]
        rw [h0]
        have hsq_id : (Real.sqrt q₀ - Real.sqrt ((k : ℝ)⁻¹)) ^ 2 =
            Real.sqrt q₀ ^ 2 + Real.sqrt ((k : ℝ)⁻¹) ^ 2 -
              2 * (Real.sqrt q₀ * Real.sqrt ((k : ℝ)⁻¹)) := by ring
        linarith [sq_nonneg (Real.sqrt q₀ - Real.sqrt ((k : ℝ)⁻¹)),
          Real.sq_sqrt hq0, Real.sq_sqrt (inv_nonneg.mpr hk_pos.le)]
      have hdiv_m : Real.log (k : ℝ) / (m : ℝ) ≤ 200 := (div_le_iff₀ hm_pos).mpr (by linarith)
      calc 16 * w / (m : ℝ)
          = 16 * (60 / 10 ^ 8) * η * (Real.log (k : ℝ) / (m : ℝ)) * Real.sqrt (q₀ / (k : ℝ)) := by
            rw [hw_expr]; ring
        _ ≤ 16 * (60 / 10 ^ 8) * η * 200 * ((q₀ + (k : ℝ)⁻¹) / 2) := by gcongr; linarith
        _ ≤ (1 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by
            have h0 : 0 ≤ η * (q₀ + (k : ℝ)⁻¹) := by positivity
            calc 16 * (60 / 10 ^ 8 : ℝ) * η * 200 * ((q₀ + (k : ℝ)⁻¹) / 2)
                = (16 * (60 / 10 ^ 8 : ℝ) * 200 / 2) * (η * (q₀ + (k : ℝ)⁻¹)) := by ring
              _ ≤ (1 / 1000 : ℝ) * (η * (q₀ + (k : ℝ)⁻¹)) := by
                  exact mul_le_mul_of_nonneg_right (by norm_num) h0
              _ = (1 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by ring
    have hT_bound : |T| ≤ M₂ / 2 := by
      have h16 : 16 * w / (m : ℝ) ≤ 16 * w := by
        have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) hm1').trans_eq (div_one _)
      have h1 : |T| ≤ 17 * w := by
        have htri := abs_sub_abs_le_abs_sub T (|p - q₀|)
        rw [abs_abs] at htri
        linarith [abs_sub_comm (|p - q₀|) T]
      have hk34 : (17 : ℝ) ≤ (k : ℝ) / 2 := by linarith
      calc |T| ≤ 17 * w := h1
        _ ≤ ((k : ℝ) / 2) * w := by gcongr
        _ = M₂ / 2 := by dsimp only [M₂]; ring
    have hVarX_le : (∑' z : ℕ, (X z - T) ^ 2 * (P z).toReal) ≤
        10 ^ (-35 : ℤ) * η ^ 2 * q₀ ∧
        (∑' z : ℕ, (X z - T) ^ 2 * (P z).toReal) ≤
        ((m : ℝ) + 1) ^ 3 * w ^ 2 * (36 : ℝ) ^ m / 20000 :=
      largeBin_varX_le hk hη hlam_eq hm_eq hΔ_eq hw_eq hp0 hqΔ hpw
    have hVarA_le : (∑' z : ℕ, (A z - μA) ^ 2 * (P z).toReal) ≤ 10 ^ (-35 : ℤ) * η ^ 2 * q₀ :=
      (largeBin_varA_le (fun _ ↦ ENNReal.toReal_nonneg) hP0 hP1 hM₂ hT_bound
        (fun _ ↦ rfl) rfl hAs_noabs hA2 hXs hXs2).trans hVarX_le.1
    have hμA_clamp : |μA - T| ≤ 10 ^ (-30 : ℤ) * η * (q₀ + (k : ℝ)⁻¹) := by
      have hX_sub_s : Summable (fun z : ℕ ↦ (X z - T) ^ 2 * (P z).toReal) := by
        have heq' : (fun z : ℕ ↦ (X z - T) ^ 2 * (P z).toReal) =
            fun z : ℕ ↦ (X z) ^ 2 * (P z).toReal - 2 * T * (X z * (P z).toReal) +
              T ^ 2 * (P z).toReal := by ext z; ring
        rw [heq']; exact ((hXs2.sub (hXs.mul_left _)).add (hP0.mul_left _))
      have hcb := clamp_bias_le_of_mean (fun _ ↦ ENNReal.toReal_nonneg) hM₂ hT_bound
        hXs hX_mean hAs_noabs hX_sub_s
      exact largeBin_clamp_bias_le hk hk_pos hη hq0 hw_pos (by linarith) hm_eq hw_expr rfl
        hcb hVarX_le.2
    have hμA_err : abs (μA - |p - q₀|) ≤ (1 / 500 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by
      have htri : abs (μA - |p - q₀|) ≤ |μA - T| + |(|p - q₀|) - T| := by
        rw [abs_sub_comm (|p - q₀|) T]; exact abs_sub_le _ _ _
      calc abs (μA - |p - q₀|) ≤ |μA - T| + |(|p - q₀|) - T| := htri
        _ ≤ 10 ^ (-30 : ℤ) * η * (q₀ + (k : ℝ)⁻¹) + (1 / 1000 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) :=
              add_le_add hμA_clamp (hjac_err.trans h16w_le)
        _ = (10 ^ (-30 : ℤ) + 1 / 1000 : ℝ) * (η * (q₀ + (k : ℝ)⁻¹)) := by ring
        _ ≤ (1 / 500 : ℝ) * (η * (q₀ + (k : ℝ)⁻¹)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (1 / 500 : ℝ) * η * (q₀ + (k : ℝ)⁻¹) := by ring
    by_cases hpw4 : |p - q₀| ≤ w / 4
    · have htail := large_S_compl_prob_le hk hlam hp0 hΔ_eq hqΔ hw_eq hpw4
      have h1α_eq : 1 - α =
          (P.toOuterMeasure {Y : ℕ | w / 2 < |(Y : ℝ) / lam - q₀|}).toReal :=
        poisson_one_sub_event_prob (mul_nonneg hlam.le hp0) S _
          (fun y ↦ by simp only [Set.mem_ofPred_eq, S, not_le])
      have h1α : 1 - α ≤ 2 * ((k : ℝ) ^ 40)⁻¹ := by rw [h1α_eq]; exact htail
      exact largeBin_branch_le hη hp0 hp1 hq0 hq1 hk_inv hk39_le hα0 hα1 hVarA_nn hVarB_nn
        hVarA_le hVarB_le hp_lam_le hμA_err (Or.inl ⟨h1α, hμB_uncond⟩)
    · push Not at hpw4
      have htail := large_emp_flip_prob_le hk hlam hp0 hΔ_eq hqΔ hw_eq hpw4
      have hμB_k : abs (μB - |p - q₀|) ≤ 2 * 10 ^ (-8 : ℤ) * η * (k : ℝ)⁻¹ :=
        largeBin_μB_k_le hη.le hk_pos hlam hp0 hp1 hk40_le2 hp_lam_le htail
      exact largeBin_branch_le hη hp0 hp1 hq0 hq1 hk_inv hk39_le hα0 hα1 hVarA_nn hVarB_nn
        hVarA_le hVarB_le hp_lam_le hμA_err (Or.inr hμB_k)
  · push Not at hpw
    have hpw4 : w / 4 < |p - q₀| := by linarith
    have hprob := large_S_mem_prob_le hk hlam hp0 hΔ_eq hqΔ hw_eq hpw
    have hmd := large_S_mem_mul_diff_le hk hlam hp0 hΔ_eq hqΔ hw_eq hpw
    have htail := large_emp_flip_prob_le hk hlam hp0 hΔ_eq hqΔ hw_eq hpw4
    have hμB_k : abs (μB - |p - q₀|) ≤ 2 * 10 ^ (-8 : ℤ) * η * (k : ℝ)⁻¹ :=
      largeBin_μB_k_le hη.le hk_pos hlam hp0 hp1 hk40_le2 hp_lam_le htail
    exact largeBin_branch_gt hk_pos hη hη2 hp0 hq0 hq1 hlam hw_pos.le rfl hk_ge1 hlog2_le_k
      hk39_le hk38_le hk37_le hk36_le hinv_lam_le hw_le_k hw2_expr hα0 hα1 hVarA_nn hVarB_nn
      hμA_abs hVarA_uncond hVarB_le hp_lam_le hprob hmd.1 hmd.2 hμB_k

end LargeBinMomentTheorem

section CombinedBinMoments

theorem binEst_moments {k m : ℕ} (hk : 2 ^ 150 ≤ k) {η lam Δ₀ p q₀ : ℝ}
    (hη : 0 < η) (hη2 : η ≤ 2)
    (hlam_eq : lam = (10 ^ 16 : ℝ) * (k : ℝ) / (η ^ 2 * Real.log (k : ℝ)))
    (hm_eq : m = Nat.floor (Real.log (k : ℝ) / 100))
    (hΔ_eq : Δ₀ = (14400 : ℝ) * Real.log (k : ℝ) / lam)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q₀) (hq1 : q₀ ≤ 1) :
    let P := poissonPMF (lam * p) (mul_nonneg (by
      have h103 := log_ge_103_of_ge_pow150 hk
      have _ : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) (k_ge_pow10_45 hk)
      rw [hlam_eq]; positivity) hp0)
    let μ := ∑' y : ℕ, ∑' z : ℕ, binEst k m lam Δ₀ q₀ y z * (P y).toReal * (P z).toReal
    abs (μ - |p - q₀|) ≤ (1 / 100 : ℝ) * η * (q₀ + (k : ℝ)⁻¹ + p) ∧
    (∑' y : ℕ, ∑' z : ℕ,
      (binEst k m lam Δ₀ q₀ y z - μ) ^ 2 * (P y).toReal * (P z).toReal) ≤
      (1 / 1000 : ℝ) * η ^ 2 * ((k : ℝ)⁻¹ + p + q₀) := by
  by_cases hqΔ : q₀ ≤ Δ₀
  · simpa only [binEst_def, hqΔ, ↓reduceIte] using
      smallBinEst_moments hk hη hη2 hlam_eq hm_eq hΔ_eq hp0 hp1 hq0 hqΔ
  · push Not at hqΔ
    have hnot : ¬ q₀ ≤ Δ₀ := not_le.mpr hqΔ
    simpa only [binEst_def, hnot, ↓reduceIte] using
      largeBinEst_moments hk hη hη2 hlam_eq hm_eq hΔ_eq rfl hp0 hp1 hqΔ hq1

theorem binEst_linear_bound (k m : ℕ) {lam Δ₀ q₀ : ℝ} (hlam : 0 < lam)
    (hΔ0 : 0 ≤ Δ₀) (hq0 : 0 ≤ q₀) (hk0 : 0 ≤ (k : ℝ)) (_hk_log : 0 ≤ Real.log (k : ℝ)) :
    let w := 60 * Real.sqrt (q₀ * Real.log (k : ℝ) / lam)
    ∀ y z : ℕ, |binEst k m lam Δ₀ q₀ y z| ≤
      max ((k : ℝ) * Δ₀) ((k : ℝ) * w) + q₀ + lam⁻¹ * (z : ℝ) := by
  intro w y z
  have hw0 : 0 ≤ w := by dsimp only [w]; positivity
  have hB : |(z : ℝ) / lam - q₀| ≤ q₀ + lam⁻¹ * (z : ℝ) := by
    calc |(z : ℝ) / lam - q₀| ≤ |(z : ℝ) / lam| + |q₀| := abs_sub _ _
      _ = lam⁻¹ * (z : ℝ) + q₀ := by
          rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hlam.le), abs_of_nonneg hq0,
            div_eq_mul_inv, mul_comm]
      _ = q₀ + lam⁻¹ * (z : ℝ) := add_comm _ _
  rw [binEst_def]
  split_ifs with hqΔ
  · rw [smallBinEst_def]
    split_ifs with hy
    · have hc := abs_clamp_le (mul_nonneg hk0 hΔ0)
        (∑ j ∈ Finset.range (m + 1), (smallBinPoly m Δ₀ q₀).coeff j * shiftedDescEst lam 0 j z)
      have hm1 : (k : ℝ) * Δ₀ ≤ max ((k : ℝ) * Δ₀) ((k : ℝ) * w) := le_max_left _ _
      linarith [show 0 ≤ lam⁻¹ * (z : ℝ) by positivity]
    · have hm1 : 0 ≤ max ((k : ℝ) * Δ₀) ((k : ℝ) * w) := le_max_of_le_left (mul_nonneg hk0 hΔ0)
      rw [abs_abs]; linarith
  · rw [largeBinEst_def]
    split_ifs with hy
    · have hc := abs_clamp_le (mul_nonneg hk0 hw0)
        (∑ j ∈ Finset.range (m + 1),
          (w * (unitAbsPoly m).coeff j * (w⁻¹) ^ j) * shiftedDescEst lam q₀ j z)
      have hm2 : (k : ℝ) * w ≤ max ((k : ℝ) * Δ₀) ((k : ℝ) * w) := le_max_right _ _
      linarith [show 0 ≤ lam⁻¹ * (z : ℝ) by positivity]
    · have hm1 : 0 ≤ max ((k : ℝ) * Δ₀) ((k : ℝ) * w) := le_max_of_le_left (mul_nonneg hk0 hΔ0)
      rw [abs_abs]; linarith

end CombinedBinMoments

end

end Papers.arxiv_2508_03826

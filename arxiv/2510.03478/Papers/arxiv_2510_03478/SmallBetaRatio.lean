module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan Nguyen, "How to Set $β_1, β_2$ in
   Adam: An Online Learning Perspective", arXiv:2510.03478 (v1),
   https://arxiv.org/abs/2510.03478v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.GeomSum
public import Papers.arxiv_2510_03478.FtrlAnalysis

/-!
# Discounted Regret Bound and Tightness for $\beta_1 \leq \sqrt{\beta_2}$ (`arXiv:2510.03478v1`)

Formalizes Section 2 and Appendix Section A
(`Technical Lemmas`) of Quan Nguyen, *How to Set $\beta_1, \beta_2$ in Adam: An Online Learning
Perspective* (`arXiv:2510.03478v1`).

## Main declarations

- **Appendix Lemmas 13 and 14**: `Papers.arxiv_2510_03478.technicalLemma1`,
  `Papers.arxiv_2510_03478.technicalLemma1_of_lt_one`,
  `Papers.arxiv_2510_03478.technicalLemma2`.
- **Geometric-gradient closed forms & no-clipping**:
  `Papers.arxiv_2510_03478.ftrlLearningRate_geom`,
  `Papers.arxiv_2510_03478.ftrlUnclippedUpdate_geom`,
  `Papers.arxiv_2510_03478.abs_ftrlUnclippedUpdate_geom_le_half_radius`,
  `Papers.arxiv_2510_03478.ftrlUpdate_geom_eq_unclipped`.
- **Theorem 1**:
  `Papers.arxiv_2510_03478.ftrlRegret_le_of_pRatio_le_one`,
  `Papers.arxiv_2510_03478.adam_general_regret_bound_of_convex`,
  `Papers.arxiv_2510_03478.adam_general_regret_bound_bounded`,
  `Papers.arxiv_2510_03478.adam_general_regret_bound_unbounded`.
- **Corollary 2 & Remarks 3–4**:
  `Papers.arxiv_2510_03478.adam_constant_alpha_regret_bound_of_convex`,
  `Papers.arxiv_2510_03478.adam_constant_alpha_regret_bound_bounded`,
  `Papers.arxiv_2510_03478.adam_constant_alpha_regret_bound_unbounded`,
  `Papers.arxiv_2510_03478.adam_discounted_regret_bound_constant_alpha`,
  `Papers.arxiv_2510_03478.adam_discounted_regret_bound_beta_eq`,
  `Papers.arxiv_2510_03478.adam_discounted_regret_bound_constant_alpha_bounded`,
  `Papers.arxiv_2510_03478.adam_discounted_regret_bound_constant_alpha_unbounded`,
  `Papers.arxiv_2510_03478.adam_discounted_regret_bound_beta_eq_bounded`,
  `Papers.arxiv_2510_03478.adam_discounted_regret_bound_beta_eq_single_sqrt`,
  `Papers.arxiv_2510_03478.adam_discounted_regret_bound_beta_eq_unbounded`,
  `Papers.arxiv_2510_03478.adam_oblivious_bound_minimized_at_beta_eq`.
- **Theorem 5**:
  `Papers.arxiv_2510_03478.exists_tight_sequence_of_pRatio_le_one`.

## Source correspondence

Corresponds to `alt2026-sample.tex`:
- Section 2.1: Theorem 1 (Eq. 6), Corollary 2 (Eq. 7), Remark 3 (Eq. 8), and Remark 4.
- Section 2.3: Theorem 5 (Eq. 21) and Lemma 6 (Eqs. 22–23).
- Appendix Section A: Lemma 13 and Lemma 14.

## Formalization notes

1. In Appendix Lemma 13 (`alt2026-sample.tex:639-642`), the point
   `(x, y) = (1, 1)` produces a `0 / 0` singularity in the denominator `√((x² y²)^t - 1)`;
   `technicalLemma1` adds `x * y ≠ 1` to guard `/ 0`, while `technicalLemma1_of_lt_one` gives
   the unguarded inequality on `x ∈ (0, 1)` (covering all `p ≤ 0.6` in Lemma 6 and Theorem 5).
-/

public section

namespace Papers.arxiv_2510_03478

/-! ### Appendix Lemmas 13 and 14 -/

/-- Appendix Lemma 13:
for any `x ∈ (0, 1]`, `y ≥ 1 / x²` with `x * y ≠ 1` (ensuring a strictly positive denominator),
and `t ≥ 1`, `x^t (y^t - 1) / √((x² y²)^t - 1) ≤ 1`. -/
theorem technicalLemma1 {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hy : 1 / x ^ 2 ≤ y)
    (hxy : x * y ≠ 1) {t : ℕ} (ht : 1 ≤ t) :
    x ^ t * (y ^ t - 1) / Real.sqrt ((x ^ 2 * y ^ 2) ^ t - 1) ≤ 1 := by
  have hx_sq_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
  have hy_ge_one : 1 ≤ y :=
    (one_le_div hx_sq_pos).mpr (pow_le_one₀ hx0.le hx1) |>.trans hy
  have hxy_ge_one : 1 ≤ x * y := by
    have h1 : 1 ≤ y * x ^ 2 := (div_le_iff₀ hx_sq_pos).mp hy
    have hx_sq_le : x ^ 2 ≤ x := by nlinarith only [hx0, hx1]
    have h2 : y * x ^ 2 ≤ x * y := by nlinarith only [hx_sq_le, hy_ge_one]
    linarith
  have hxy_gt_one : 1 < x * y := lt_of_le_of_ne hxy_ge_one (Ne.symm hxy)
  have hxy_sq_gt_one : 1 < x ^ 2 * y ^ 2 := by
    have h1 : (1 : ℝ) ^ 2 < (x * y) ^ 2 :=
      pow_lt_pow_left₀ hxy_gt_one zero_le_one (by norm_num)
    linarith [show (x * y) ^ 2 = x ^ 2 * y ^ 2 by ring]
  have ht_ne : t ≠ 0 := by omega
  have hxyt_gt_one : 1 < (x ^ 2 * y ^ 2) ^ t := one_lt_pow₀ hxy_sq_gt_one ht_ne
  have hden_pos : 0 < Real.sqrt ((x ^ 2 * y ^ 2) ^ t - 1) :=
    Real.sqrt_pos.mpr (sub_pos.mpr hxyt_gt_one)
  have hnum_nonneg : 0 ≤ x ^ t * (y ^ t - 1) :=
    mul_nonneg (pow_nonneg hx0.le _) (sub_nonneg.mpr (one_le_pow₀ hy_ge_one))
  rw [div_le_one hden_pos]
  have hsq : (x ^ t * (y ^ t - 1)) ^ 2 ≤ (x ^ 2 * y ^ 2) ^ t - 1 := by
    have hxt_pos : 0 < x ^ (2 * t) := pow_pos hx0 _
    have hxt_le_one : x ^ (2 * t) ≤ 1 := pow_le_one₀ hx0.le hx1
    have hinv_le_yt : (x ^ (2 * t))⁻¹ ≤ y ^ t := by
      have h1 : (1 / x ^ 2) ^ t ≤ y ^ t := pow_le_pow_left₀ (by positivity) hy t
      have h2 : (1 / x ^ 2) ^ t = (x ^ (2 * t))⁻¹ := by
        rw [one_div, inv_pow, ← pow_mul]
      rwa [h2] at h1
    have hone_le_inv : 1 ≤ (x ^ (2 * t))⁻¹ := (one_le_inv₀ hxt_pos).mpr hxt_le_one
    have hkey : 1 ≤ x ^ (2 * t) * (2 * y ^ t - 1) := by
      have h1 : 1 + (x ^ (2 * t))⁻¹ ≤ 2 * y ^ t := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hxt_pos.le
      rw [mul_add, mul_one, mul_inv_cancel₀ hxt_pos.ne'] at h2
      linarith
    have hid : (x ^ 2 * y ^ 2) ^ t - 1 - (x ^ t * (y ^ t - 1)) ^ 2 =
        x ^ (2 * t) * (2 * y ^ t - 1) - 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      ring
    linarith
  calc
    x ^ t * (y ^ t - 1)
      = Real.sqrt ((x ^ t * (y ^ t - 1)) ^ 2) := (Real.sqrt_sq hnum_nonneg).symm
    _ ≤ Real.sqrt ((x ^ 2 * y ^ 2) ^ t - 1) := Real.sqrt_le_sqrt hsq

/-- Appendix Lemma 13 on the strict interior
`x ∈ (0, 1)`, where `x * y ≥ 1 / x > 1` holds automatically without an explicit `x * y ≠ 1`
hypothesis. -/
theorem technicalLemma1_of_lt_one {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy : 1 / x ^ 2 ≤ y)
    {t : ℕ} (ht : 1 ≤ t) :
    x ^ t * (y ^ t - 1) / Real.sqrt ((x ^ 2 * y ^ 2) ^ t - 1) ≤ 1 := by
  have hxy_ne : x * y ≠ 1 := by
    have hx_sq_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
    have h1 : 1 ≤ y * x ^ 2 := (div_le_iff₀ hx_sq_pos).mp hy
    have h2 : y * x ^ 2 < x * y := by
      have hy_pos : 0 < y := lt_of_lt_of_le (div_pos one_pos hx_sq_pos) hy
      have hsub : 0 < x * y - y * x ^ 2 := by
        have hfac : x * y - y * x ^ 2 = y * (x * (1 - x)) := by ring
        rw [hfac]
        exact mul_pos hy_pos (mul_pos hx0 (sub_pos.mpr hx1))
      linarith
    linarith
  exact technicalLemma1 hx0 hx1.le hy hxy_ne ht

/-- Appendix Lemma 14:
for any `x ∈ (0, 3 / 5]` and `y ≥ 1 / x²`,
`√(x² y² - 1) / (x (y - 1)) ≤ 2`. -/
theorem technicalLemma2 {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 3 / 5) (hy : 1 / x ^ 2 ≤ y) :
    Real.sqrt (x ^ 2 * y ^ 2 - 1) / (x * (y - 1)) ≤ 2 := by
  have hx_sq_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
  have hx_sq_le : x ^ 2 ≤ 9 / 25 := by nlinarith only [hx0, hx1]
  have hy_ge : 25 / 9 ≤ y := by
    have h1 : 25 / 9 ≤ 1 / x ^ 2 := by
      rw [le_div_iff₀ hx_sq_pos]
      linarith
    linarith
  have hy_sub_pos : 0 < y - 1 := by linarith
  have hden_pos : 0 < x * (y - 1) := mul_pos hx0 hy_sub_pos
  have hnum_nonneg : 0 ≤ x ^ 2 * y ^ 2 - 1 := by
    have h1 : 1 ≤ y * x ^ 2 := (div_le_iff₀ hx_sq_pos).mp hy
    nlinarith only [h1, hy_ge, hx_sq_pos]
  rw [div_le_iff₀ hden_pos]
  have hsq : x ^ 2 * y ^ 2 - 1 ≤ (2 * (x * (y - 1))) ^ 2 := by
    have hquad : 0 ≤ x ^ 2 * (3 * y ^ 2 - 8 * y + 4) + 1 := by
      have hpoly : 0 < 3 * y ^ 2 - 8 * y + 4 := by nlinarith only [hy_ge]
      nlinarith only [hx_sq_pos, hpoly]
    have hid : (2 * (x * (y - 1))) ^ 2 - (x ^ 2 * y ^ 2 - 1) =
        x ^ 2 * (3 * y ^ 2 - 8 * y + 4) + 1 := by ring
    linarith
  calc
    Real.sqrt (x ^ 2 * y ^ 2 - 1)
      ≤ Real.sqrt ((2 * (x * (y - 1))) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 2 * (x * (y - 1)) := Real.sqrt_sq (by positivity)

/-! ### Geometric-gradient closed forms and no-clipping lemma (Section 2.3) -/

/-- Closed-form learning rate for geometric losses `v_s = κ^s v₀` (`p > 0`, `κ > 0`, `p κ ≠ 1`,
`1 ≤ t`):
`η_t = α_t * (p^(t - 1) / |v₀|) * √((p² κ² - 1) / ((p² κ²)^t - 1))`. -/
theorem ftrlLearningRate_geom {p κ : ℝ} (hp : 0 < p) (hκ : 0 < κ) (hpκ : p * κ ≠ 1)
    (v₀ : ℝ) (α : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ftrlLearningRate p α (fun s ↦ κ ^ s * v₀) t =
      α t * (p ^ (t - 1) / |v₀|) *
        Real.sqrt ((p ^ 2 * κ ^ 2 - 1) / ((p ^ 2 * κ ^ 2) ^ t - 1)) := by
  have hr_pos : 0 < p ^ 2 * κ ^ 2 := by positivity
  have hr_ne : p ^ 2 * κ ^ 2 ≠ 1 := by
    intro h
    have hsq : (p * κ) ^ 2 = 1 ^ 2 := by linarith [show (p * κ) ^ 2 = p ^ 2 * κ ^ 2 by ring]
    have h1 : p * κ = 1 ∨ p * κ = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    rcases h1 with h2 | h2
    · exact hpκ h2
    · linarith [mul_pos hp hκ]
  have hsum : ∑ s ∈ Finset.range t, (p ^ s * (κ ^ s * v₀)) ^ 2 =
      v₀ ^ 2 * (((p ^ 2 * κ ^ 2) ^ t - 1) / (p ^ 2 * κ ^ 2 - 1)) := by
    have hterm : ∀ s ∈ Finset.range t,
        (p ^ s * (κ ^ s * v₀)) ^ 2 = v₀ ^ 2 * (p ^ 2 * κ ^ 2) ^ s := by
      intro s _
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul p 2 s, ← pow_mul κ 2 s,
        mul_comm 2 s]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geom_sum_eq hr_ne]
  have hfrac_nonneg : 0 ≤ ((p ^ 2 * κ ^ 2) ^ t - 1) / (p ^ 2 * κ ^ 2 - 1) := by
    rcases lt_trichotomy (p ^ 2 * κ ^ 2) 1 with hlt | heq | hgt
    · have h1 : (p ^ 2 * κ ^ 2) ^ t < 1 := pow_lt_one₀ hr_pos.le hlt (by omega)
      exact div_nonneg_of_nonpos (by linarith) (by linarith)
    · exact absurd heq hr_ne
    · have h1 : 1 < (p ^ 2 * κ ^ 2) ^ t := one_lt_pow₀ hgt (by omega)
      exact div_nonneg (by linarith) (by linarith)
  have hsqrt_sum : Real.sqrt (∑ s ∈ Finset.range t, (p ^ s * (κ ^ s * v₀)) ^ 2) =
      |v₀| * Real.sqrt (((p ^ 2 * κ ^ 2) ^ t - 1) / (p ^ 2 * κ ^ 2 - 1)) := by
    rw [hsum, Real.sqrt_mul (sq_nonneg v₀), Real.sqrt_sq_eq_abs]
  have hsqrt_inv : (Real.sqrt (((p ^ 2 * κ ^ 2) ^ t - 1) / (p ^ 2 * κ ^ 2 - 1)))⁻¹ =
      Real.sqrt ((p ^ 2 * κ ^ 2 - 1) / ((p ^ 2 * κ ^ 2) ^ t - 1)) := by
    rw [← Real.sqrt_inv, inv_div]
  rw [ftrlLearningRate_def, hsqrt_sum, div_mul_eq_div_div, div_eq_mul_inv (p ^ (t - 1) / |v₀|),
    hsqrt_inv, mul_assoc]

/-- Closed-form unclipped update (Equation 23) for geometric losses `v_s = κ^s v₀` (`p > 0`,
`κ > 0`, `p κ ≠ 1`, `κ ≠ 1`, `v₀ > 0`, `1 ≤ t`):
`Δ̄_t = -α_t * p^(t - 1) * ((κ^t - 1) / (κ - 1)) * √((p² κ² - 1) / ((p² κ²)^t - 1))`. -/
theorem ftrlUnclippedUpdate_geom {p κ v₀ : ℝ} (hp : 0 < p) (hκ : 0 < κ) (hpκ : p * κ ≠ 1)
    (hκ1 : κ ≠ 1) (hv₀ : 0 < v₀) (α : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ftrlUnclippedUpdate p α (fun s ↦ κ ^ s * v₀) t =
      -α t * p ^ (t - 1) * ((κ ^ t - 1) / (κ - 1)) *
        Real.sqrt ((p ^ 2 * κ ^ 2 - 1) / ((p ^ 2 * κ ^ 2) ^ t - 1)) := by
  have hsum : ∑ s ∈ Finset.range t, κ ^ s * v₀ = v₀ * ((κ ^ t - 1) / (κ - 1)) := by
    rw [← Finset.sum_mul, geom_sum_eq hκ1]
    ring
  rw [ftrlUnclippedUpdate_def, ftrlLearningRate_geom hp hκ hpκ v₀ α ht, hsum,
    abs_of_pos hv₀]
  have hv₀_ne : v₀ ≠ 0 := hv₀.ne'
  field_simp [hv₀_ne]

/-- Lemma 6: for `D > 0`, `p ∈ (0, 3 / 5]`,
`κ ≥ 1 / p²`, `v₀ > 0`, and `1 ≤ t`, the unclipped FTRL update with constant `α_t = D / 4`
satisfies `|Δ̄_t| ≤ D / 2`. -/
theorem abs_ftrlUnclippedUpdate_geom_le_half_radius
    {D p κ v₀ : ℝ} (hD : 0 < D) (hp0 : 0 < p) (hp1 : p ≤ 3 / 5)
    (hκ : 1 / p ^ 2 ≤ κ) (hv₀ : 0 < v₀) {t : ℕ} (ht : 1 ≤ t) :
    |ftrlUnclippedUpdate p (fun _ ↦ D / 4) (fun s ↦ κ ^ s * v₀) t| ≤ D / 2 := by
  have hp_lt_one : p < 1 := by linarith
  have hp_sq_pos : 0 < p ^ 2 := sq_pos_of_pos hp0
  have hκ_gt_one : 1 < κ := by
    have h1 : 1 < 1 / p ^ 2 :=
      (one_lt_div hp_sq_pos).mpr (pow_lt_one₀ hp0.le hp_lt_one (by norm_num))
    linarith
  have hpκ_gt_one : 1 < p * κ := by
    have h1 : 1 / p ≤ κ := by
      have h2 : p ≤ 1 := hp_lt_one.le
      have h3 : 1 / p ≤ 1 / p ^ 2 := by
        rw [div_le_div_iff₀ hp0 hp_sq_pos]
        nlinarith only [hp0, h2]
      linarith
    have h2 : 1 ≤ κ * p := (div_le_iff₀ hp0).mp h1
    have h3 : 1 / p < κ := by
      have h4 : 1 / p < 1 / p ^ 2 := by
        rw [div_lt_div_iff₀ hp0 hp_sq_pos]
        nlinarith only [hp0, hp_lt_one]
      linarith
    linarith [(div_lt_iff₀ hp0).mp h3]
  have hpκ_sq_gt_one : 1 < p ^ 2 * κ ^ 2 := by
    have h1 : (1 : ℝ) ^ 2 < (p * κ) ^ 2 := pow_lt_pow_left₀ hpκ_gt_one zero_le_one (by norm_num)
    linarith [show (p * κ) ^ 2 = p ^ 2 * κ ^ 2 by ring]
  have hnum1_pos : 0 < p ^ 2 * κ ^ 2 - 1 := sub_pos.mpr hpκ_sq_gt_one
  have hden1_pos : 0 < (p ^ 2 * κ ^ 2) ^ t - 1 :=
    sub_pos.mpr (one_lt_pow₀ hpκ_sq_gt_one (by omega))
  have hden2_pos : 0 < p * (κ - 1) := mul_pos hp0 (sub_pos.mpr hκ_gt_one)
  have hfactor1 : p ^ t * (κ ^ t - 1) / Real.sqrt ((p ^ 2 * κ ^ 2) ^ t - 1) ≤ 1 :=
    technicalLemma1 hp0 hp_lt_one.le hκ hpκ_gt_one.ne' ht
  have hfactor2 : Real.sqrt (p ^ 2 * κ ^ 2 - 1) / (p * (κ - 1)) ≤ 2 :=
    technicalLemma2 hp0 hp1 hκ
  have hfactor1_nonneg : 0 ≤ p ^ t * (κ ^ t - 1) / Real.sqrt ((p ^ 2 * κ ^ 2) ^ t - 1) :=
    div_nonneg (mul_nonneg (pow_nonneg hp0.le _) (sub_nonneg.mpr (one_le_pow₀ hκ_gt_one.le)))
      (Real.sqrt_nonneg _)
  have hfactor2_nonneg : 0 ≤ Real.sqrt (p ^ 2 * κ ^ 2 - 1) / (p * (κ - 1)) :=
    div_nonneg (Real.sqrt_nonneg _) hden2_pos.le
  rw [ftrlUnclippedUpdate_geom hp0 (zero_lt_one.trans hκ_gt_one) hpκ_gt_one.ne'
    hκ_gt_one.ne' hv₀ _ ht]
  have hrew : |-(D / 4) * p ^ (t - 1) * ((κ ^ t - 1) / (κ - 1)) *
      Real.sqrt ((p ^ 2 * κ ^ 2 - 1) / ((p ^ 2 * κ ^ 2) ^ t - 1))| =
      (D / 4) * ((Real.sqrt (p ^ 2 * κ ^ 2 - 1) / (p * (κ - 1))) *
        (p ^ t * (κ ^ t - 1) / Real.sqrt ((p ^ 2 * κ ^ 2) ^ t - 1))) := by
    rw [Real.sqrt_div hnum1_pos.le]
    have hpt : p ^ t = p * p ^ (t - 1) := by
      cases t with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel, pow_succ']
    have hpos : 0 ≤ (D / 4) * p ^ (t - 1) * ((κ ^ t - 1) / (κ - 1)) *
        (Real.sqrt (p ^ 2 * κ ^ 2 - 1) / Real.sqrt ((p ^ 2 * κ ^ 2) ^ t - 1)) := by
      have hκt : 0 ≤ κ ^ t - 1 := sub_nonneg.mpr (one_le_pow₀ hκ_gt_one.le)
      have hκsub : 0 < κ - 1 := sub_pos.mpr hκ_gt_one
      positivity
    have habs : |-(D / 4) * p ^ (t - 1) * ((κ ^ t - 1) / (κ - 1)) *
        (Real.sqrt (p ^ 2 * κ ^ 2 - 1) / Real.sqrt ((p ^ 2 * κ ^ 2) ^ t - 1))| =
        (D / 4) * p ^ (t - 1) * ((κ ^ t - 1) / (κ - 1)) *
          (Real.sqrt (p ^ 2 * κ ^ 2 - 1) / Real.sqrt ((p ^ 2 * κ ^ 2) ^ t - 1)) := by
      rw [show -(D / 4) * p ^ (t - 1) * ((κ ^ t - 1) / (κ - 1)) *
          (Real.sqrt (p ^ 2 * κ ^ 2 - 1) / Real.sqrt ((p ^ 2 * κ ^ 2) ^ t - 1)) =
          -((D / 4) * p ^ (t - 1) * ((κ ^ t - 1) / (κ - 1)) *
            (Real.sqrt (p ^ 2 * κ ^ 2 - 1) / Real.sqrt ((p ^ 2 * κ ^ 2) ^ t - 1))) by ring,
        abs_neg, abs_of_nonneg hpos]
    rw [habs, hpt]
    field_simp [hp0.ne', (sub_pos.mpr hκ_gt_one).ne',
      (Real.sqrt_pos.mpr hden1_pos).ne']
  rw [hrew]
  have hprod : (Real.sqrt (p ^ 2 * κ ^ 2 - 1) / (p * (κ - 1))) *
      (p ^ t * (κ ^ t - 1) / Real.sqrt ((p ^ 2 * κ ^ 2) ^ t - 1)) ≤ 2 := by
    nlinarith only [hfactor1, hfactor2, hfactor1_nonneg, hfactor2_nonneg]
  nlinarith only [hD, hprod]

/-- Under the assumptions of Lemma 6, clipping onto
`[-D, D]` is inactive: `ftrlUpdate = ftrlUnclippedUpdate` for all `1 ≤ t`. -/
theorem ftrlUpdate_geom_eq_unclipped
    {D p κ v₀ : ℝ} (hD : 0 < D) (hp0 : 0 < p) (hp1 : p ≤ 3 / 5)
    (hκ : 1 / p ^ 2 ≤ κ) (hv₀ : 0 < v₀) {t : ℕ} (ht : 1 ≤ t) :
    ftrlUpdate p D (fun _ ↦ D / 4) (fun s ↦ κ ^ s * v₀) t =
      ftrlUnclippedUpdate p (fun _ ↦ D / 4) (fun s ↦ κ ^ s * v₀) t := by
  rw [ftrlUpdate_def]
  exact clipToRadius_eq_self
    ((abs_ftrlUnclippedUpdate_geom_le_half_radius hD hp0 hp1 hκ hv₀ ht).trans (by linarith))

/-! ### Theorem 1, Corollary 2, and Remarks 3–4 (`β₁ ≤ √β₂`) -/

/-- FTRL regret bound (Equation 20) for `0 < p ≤ 1` over an arbitrary convex domain `𝒳 ⊆ ℝ`. -/
theorem ftrlRegret_le_of_pRatio_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {α : ℕ → ℝ} {v Δ : ℕ → ℝ} {𝒳 : Set ℝ} {T : ℕ} (hT : 1 ≤ T) {u D_T : ℝ}
    (hconv : Convex ℝ 𝒳) (hu : u ∈ 𝒳)
    (hmem : ∀ t ∈ Finset.Icc 1 (T + 1), Δ t ∈ 𝒳)
    (hmin : ∀ t ∈ Finset.Icc 1 (T + 1), IsMinOn (ftrlObjective p α v t) 𝒳 (Δ t))
    (hα_pos : ∀ t ∈ Finset.Icc 1 (T + 1), 0 < α t)
    (hα_anti : ∀ t ∈ Finset.Icc 1 T, α (t + 1) ≤ α t)
    (hv0 : v 0 ≠ 0) (hDT : 0 ≤ D_T)
    (hdiff : ∀ t ∈ Finset.Icc 1 T, |Δ t - Δ (t + 1)| ≤ 2 * D_T) :
    let M_α := (Finset.Icc 1 T).sup' (nonempty_Icc_one hT) (fun t ↦ α t / p ^ t)
    ftrlRegret v Δ T u ≤
      (u ^ 2 / (α (T + 1) * p ^ T) + (Real.sqrt 6 / (2 * p)) * M_α) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), (p ^ t * v t) ^ 2) +
      7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T) (fun t ↦ |v t|) := by
  intro M_α
  have hη_pos : ∀ t ∈ Finset.Icc 1 (T + 1), 0 < ftrlLearningRate p α v t := by
    intro t ht
    exact ftrlLearningRate_pos hp0 (hα_pos t ht) (Finset.mem_Icc.mp ht).1 hv0
  have hη_anti : ∀ t ∈ Finset.Icc 1 T,
      ftrlLearningRate p α v (t + 1) ≤ ftrlLearningRate p α v t := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    have hαt1_nonneg : 0 ≤ α (t + 1) :=
      (hα_pos (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).le
    exact ftrlLearningRate_antitone hp0 hp1 hαt1_nonneg (hα_anti t ht) ht1 hv0
  have hbase := ftrlRegret_le_sum_min hT hconv hu hmem hmin hη_pos hη_anti hdiff
  have hterm_eq : ∑ t ∈ Finset.Icc 1 T,
      min (ftrlLearningRate p α v t * (v t) ^ 2 / 2) (2 * D_T * |v t|) =
      ∑ t ∈ Finset.Icc 1 T,
        min ((α t / 2) * (p ^ (t - 1) * (v t) ^ 2 /
          Real.sqrt (prefixWeightedSqSum p v (t - 1)))) (2 * D_T * |v t|) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    congr 1
    rw [ftrlLearningRate_def, prefixWeightedSqSum_pred p v ht1]
    ring
  have hsum_le := sum_min_bound_le_sqrt hp0 hp1 hT hDT
    (fun t ht ↦ hα_pos t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1,
      (Finset.mem_Icc.mp ht).2.trans (Nat.le_succ T)⟩)) hv0
  dsimp only at hsum_le
  have hQ0_sqrt : Real.sqrt (prefixWeightedSqSum p v 0) = |v 0| := by
    rw [prefixWeightedSqSum_def]
    simp [Real.sqrt_sq_eq_abs]
  have hv0_init : ftrlLearningRate p α v 1 * (v 0) ^ 2 ≤
      (Real.sqrt 6 / (2 * p)) * M_α * Real.sqrt (prefixWeightedSqSum p v 0) := by
    have hη1 : ftrlLearningRate p α v 1 * (v 0) ^ 2 = α 1 * |v 0| := by
      rw [ftrlLearningRate_def, ← prefixWeightedSqSum_pred p v le_rfl, Nat.sub_self, hQ0_sqrt,
        pow_zero, ← sq_abs]
      have hv0_abs : |v 0| ≠ 0 := abs_ne_zero.mpr hv0
      field_simp [hv0_abs]
    have h1_mem : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
    have h1_mem' : 1 ∈ Finset.Icc 1 (T + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hα1_le : α 1 ≤ M_α * p := by
      have h1 : α 1 / p ^ 1 ≤ M_α := Finset.le_sup' (fun s ↦ α s / p ^ s) h1_mem
      rw [pow_one] at h1
      exact (div_le_iff₀ hp0).mp h1
    have hs6_ge : (1 : ℝ) ≤ Real.sqrt 6 / 2 := by
      have h1 : (2 : ℝ) ^ 2 ≤ (Real.sqrt 6) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [h1, Real.sqrt_nonneg 6]
    have hMα_nonneg : 0 ≤ M_α :=
      (div_nonneg (hα_pos 1 h1_mem').le (pow_nonneg hp0.le _)).trans
        (Finset.le_sup' (fun s ↦ α s / p ^ s) h1_mem)
    have hcoeff : α 1 ≤ (Real.sqrt 6 / (2 * p)) * M_α := by
      have hp_sq : p ^ 2 ≤ 1 := pow_le_one₀ hp0.le hp1
      have hmul1 : α 1 * p ≤ M_α * p ^ 2 := by
        calc
          α 1 * p ≤ (M_α * p) * p := mul_le_mul_of_nonneg_right hα1_le hp0.le
          _ = M_α * p ^ 2 := by ring
      have hmul2 : α 1 * p ≤ (Real.sqrt 6 / 2) * M_α := by
        calc
          α 1 * p ≤ M_α * p ^ 2 := hmul1
          _ ≤ M_α * 1 := mul_le_mul_of_nonneg_left hp_sq hMα_nonneg
          _ = 1 * M_α := by ring
          _ ≤ (Real.sqrt 6 / 2) * M_α := mul_le_mul_of_nonneg_right hs6_ge hMα_nonneg
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      linarith
    rw [hη1, hQ0_sqrt]
    exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
  have hpot : u ^ 2 / ftrlLearningRate p α v (T + 1) =
      (u ^ 2 / (α (T + 1) * p ^ T)) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), (p ^ t * v t) ^ 2) := by
    rw [ftrlLearningRate_def, Nat.add_sub_cancel]
    have hαT1_ne : α (T + 1) ≠ 0 :=
      (hα_pos (T + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).ne'
    have hpT_ne : p ^ T ≠ 0 := pow_ne_zero T hp0.ne'
    field_simp [hαT1_ne, hpT_ne]
  rw [hterm_eq, hpot] at hbase
  rw [← prefixWeightedSqSum_def] at hbase
  rw [← prefixWeightedSqSum_def, ← prefixMaxAbs_def]
  have hadd : (u ^ 2 / (α (T + 1) * p ^ T) + Real.sqrt 6 / (2 * p) * M_α) *
      Real.sqrt (prefixWeightedSqSum p v T) =
      u ^ 2 / (α (T + 1) * p ^ T) * Real.sqrt (prefixWeightedSqSum p v T) +
        Real.sqrt 6 / (2 * p) * M_α * Real.sqrt (prefixWeightedSqSum p v T) := by ring
  linarith

private lemma sqrt_beta2_pow_mul_sum_eq {β₂ : ℝ} (hβ₂ : 0 < β₂) (g : ℕ → ℝ) (T : ℕ) :
    Real.sqrt (β₂ ^ T) * Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₂ ^ t)⁻¹ * (g t) ^ 2) =
      Real.sqrt (∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2) := by
  rw [← Real.sqrt_mul (pow_nonneg hβ₂.le T), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htT : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [← mul_assoc, ← pow_sub₀ β₂ hβ₂.ne' htT]

/-- Theorem 1 (Equation 6) over an
arbitrary convex domain `𝒳 ⊆ ℝ` (`0 < β₁`, `0 < β₂`, `β₁ ≤ √β₂`, `1 ≤ T`). -/
theorem adam_general_regret_bound_of_convex {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ : β₁ ≤ Real.sqrt β₂) {α : ℕ → ℝ} {g Δ : ℕ → ℝ} {𝒳 : Set ℝ} {T : ℕ} (hT : 1 ≤ T)
    {u D_T : ℝ} (hconv : Convex ℝ 𝒳) (hu : u ∈ 𝒳)
    (hmem : ∀ t ∈ Finset.Icc 1 (T + 1), Δ t ∈ 𝒳)
    (hmin : ∀ t ∈ Finset.Icc 1 (T + 1), IsMinOn (adamObjective β₁ β₂ α g t) 𝒳 (Δ t))
    (hα_pos : ∀ t ∈ Finset.Icc 1 (T + 1), 0 < α t)
    (hα_anti : ∀ t ∈ Finset.Icc 1 T, α (t + 1) ≤ α t)
    (hg0 : g 0 ≠ 0) (hDT : 0 ≤ D_T)
    (hdiff : ∀ t ∈ Finset.Icc 1 T, |Δ t - Δ (t + 1)| ≤ 2 * D_T) :
    let M_beta := (Finset.Icc 1 T).sup' (nonempty_Icc_one hT)
      (fun t ↦ α t * Real.sqrt (β₂ ^ t) / β₁ ^ t)
    ftrlRegret (normalizedLoss β₁ g) Δ T u ≤
      u ^ 2 / (α (T + 1) * β₁ ^ T) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2) +
      (Real.sqrt (6 * β₂) / (2 * β₁)) * M_beta *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₂ ^ t)⁻¹ * (g t) ^ 2) +
      7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |(β₁ ^ t)⁻¹ * g t|) := by
  intro M_beta
  set p := pRatio β₁ β₂
  set v := normalizedLoss β₁ g
  have hp0 : 0 < p := pRatio_pos hβ₁ hβ₂
  have hp1 : p ≤ 1 := pRatio_le_one hβ₂ hβ
  have hv0 : v 0 ≠ 0 := by
    dsimp only [v]
    rw [normalizedLoss_def]
    simp [hg0]
  have hmin' : ∀ t ∈ Finset.Icc 1 (T + 1), IsMinOn (ftrlObjective p α v t) 𝒳 (Δ t) := by
    intro t ht x hx
    have h1 := hmin t ht hx
    dsimp only [p, v]
    simp only [Set.mem_ofPred_eq] at h1 ⊢
    rwa [← ftrlObjective_eq_adamObjective hβ₁ hβ₂ α g t (Δ t),
      ← ftrlObjective_eq_adamObjective hβ₁ hβ₂ α g t x] at h1
  have hbase := ftrlRegret_le_of_pRatio_le_one hp0 hp1 hT hconv hu hmem hmin' hα_pos hα_anti
    hv0 hDT hdiff
  dsimp only at hbase
  have hsum_eq : ∑ t ∈ Finset.range (T + 1), (p ^ t * v t) ^ 2 =
      ∑ t ∈ Finset.range (T + 1), (β₂ ^ t)⁻¹ * (g t) ^ 2 :=
    Finset.sum_congr rfl fun t _ ↦ pRatio_pow_mul_normalizedLoss_sq hβ₁ hβ₂ g t
  have hpow_sqrt : ∀ k : ℕ, (Real.sqrt β₂) ^ k = Real.sqrt (β₂ ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg hβ₂.le m)]
  have hM_eq : (Finset.Icc 1 T).sup' (nonempty_Icc_one hT) (fun t ↦ α t / p ^ t) = M_beta := by
    dsimp only [M_beta, p]
    congr 1
    ext t
    rw [pRatio_def, div_pow, div_div_eq_mul_div, hpow_sqrt t]
  have hsqrt_pT : (p ^ T)⁻¹ = Real.sqrt (β₂ ^ T) / β₁ ^ T := by
    dsimp only [p]
    rw [pRatio_def, div_pow, inv_div, hpow_sqrt T]
  have hterm1 : u ^ 2 / (α (T + 1) * p ^ T) *
      Real.sqrt (∑ t ∈ Finset.range (T + 1), (p ^ t * v t) ^ 2) =
      u ^ 2 / (α (T + 1) * β₁ ^ T) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2) := by
    rw [hsum_eq, ← sqrt_beta2_pow_mul_sum_eq hβ₂ g T]
    have h1 : u ^ 2 / (α (T + 1) * p ^ T) =
        u ^ 2 / (α (T + 1) * β₁ ^ T) * Real.sqrt (β₂ ^ T) := by
      calc
        u ^ 2 / (α (T + 1) * p ^ T) = (u ^ 2 / α (T + 1)) * (p ^ T)⁻¹ := by ring
        _ = (u ^ 2 / α (T + 1)) * (Real.sqrt (β₂ ^ T) / β₁ ^ T) := by rw [hsqrt_pT]
        _ = u ^ 2 / (α (T + 1) * β₁ ^ T) * Real.sqrt (β₂ ^ T) := by ring
    rw [h1, mul_assoc]
  have hterm2 : Real.sqrt 6 / (2 * p) *
      (Finset.Icc 1 T).sup' (nonempty_Icc_one hT) (fun t ↦ α t / p ^ t) =
      Real.sqrt (6 * β₂) / (2 * β₁) * M_beta := by
    rw [hM_eq]
    have hp_eq : Real.sqrt 6 / (2 * p) = Real.sqrt (6 * β₂) / (2 * β₁) := by
      dsimp only [p]
      rw [pRatio_def, Real.sqrt_mul (by norm_num)]
      have hsβ₂ : Real.sqrt β₂ ≠ 0 := (Real.sqrt_pos.mpr hβ₂).ne'
      field_simp [hβ₁.ne', hsβ₂]
    rw [hp_eq]
  have hterm3 : (Finset.range (T + 1)).sup' (nonempty_range_succ T) (fun t ↦ |v t|) =
      (Finset.range (T + 1)).sup' (nonempty_range_succ T) (fun t ↦ |(β₁ ^ t)⁻¹ * g t|) := rfl
  rw [add_mul, hterm1, hterm2, hsum_eq, hterm3] at hbase
  exact hbase

private lemma bounded_setup_le_one {β₁ β₂ D : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ : β₁ ≤ Real.sqrt β₂) (hD : 0 < D) {α : ℕ → ℝ} {g : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hα_pos : ∀ t ∈ Finset.Icc 1 (T + 1), 0 < α t)
    (hα_anti : ∀ t ∈ Finset.Icc 1 T, α (t + 1) ≤ α t) (hg0 : g 0 ≠ 0) :
    let Δ := adamUpdate β₁ β₂ D α g
    let D_T := maxUpdateNorm Δ hT
    (∀ t ∈ Finset.Icc 1 (T + 1), Δ t ∈ Set.Icc (-D) D) ∧
      (∀ t ∈ Finset.Icc 1 (T + 1),
        IsMinOn (adamObjective β₁ β₂ α g t) (Set.Icc (-D) D) (Δ t)) ∧
      (0 ≤ D_T) ∧
      (∀ t ∈ Finset.Icc 1 T, |Δ t - Δ (t + 1)| ≤ 2 * D_T) := by
  intro Δ D_T
  set p := pRatio β₁ β₂
  set v := normalizedLoss β₁ g
  have hp0 : 0 < p := pRatio_pos hβ₁ hβ₂
  have hp1 : p ≤ 1 := pRatio_le_one hβ₂ hβ
  have hv0 : v 0 ≠ 0 := by dsimp only [v]; rw [normalizedLoss_def]; simp [hg0]
  have hΔ_eq : Δ = ftrlUpdate p D α v := by
    ext t; exact (ftrlUpdate_eq_adamUpdate hβ₁ hβ₂ D α g t).symm
  refine ⟨fun t _ ↦ ?_, fun t ht y hy ↦ ?_, maxUpdateNorm_nonneg Δ hT, fun t ht ↦ ?_⟩
  · dsimp only [Δ]; rw [adamUpdate_def]; exact clipToRadius_mem_Icc hD.le _
  · have hη : 0 < ftrlLearningRate p α v t :=
      ftrlLearningRate_pos hp0 (hα_pos t ht) (Finset.mem_Icc.mp ht).1 hv0
    have h1 := isMinOn_ftrlUpdate_Icc (D := D) hη hy
    dsimp only [p, v] at h1
    simp only [Set.mem_ofPred_eq] at h1 ⊢
    rwa [← hΔ_eq, ftrlObjective_eq_adamObjective hβ₁ hβ₂ α g t (Δ t),
      ftrlObjective_eq_adamObjective hβ₁ hβ₂ α g t y] at h1
  · dsimp only [D_T]; rw [hΔ_eq]
    exact abs_ftrlUpdate_sub_succ_le hp0 hp1 hD hT hα_pos hα_anti hv0 ht

private lemma unbounded_setup_le_one {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ : β₁ ≤ Real.sqrt β₂) {α : ℕ → ℝ} {g : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hα_pos : ∀ t ∈ Finset.Icc 1 (T + 1), 0 < α t)
    (hα_anti : ∀ t ∈ Finset.Icc 1 T, α (t + 1) ≤ α t) (hg0 : g 0 ≠ 0) :
    let Δ := adamUnclippedUpdate β₁ β₂ α g
    let D_T := maxUpdateNorm Δ hT
    (∀ t ∈ Finset.Icc 1 (T + 1), IsMinOn (adamObjective β₁ β₂ α g t) Set.univ (Δ t)) ∧
      (0 ≤ D_T) ∧
      (∀ t ∈ Finset.Icc 1 T, |Δ t - Δ (t + 1)| ≤ 2 * D_T) := by
  intro Δ D_T
  set p := pRatio β₁ β₂
  set v := normalizedLoss β₁ g
  have hp0 : 0 < p := pRatio_pos hβ₁ hβ₂
  have hp1 : p ≤ 1 := pRatio_le_one hβ₂ hβ
  have hv0 : v 0 ≠ 0 := by dsimp only [v]; rw [normalizedLoss_def]; simp [hg0]
  have hΔ_eq : Δ = ftrlUnclippedUpdate p α v := by
    ext t; exact (ftrlUnclippedUpdate_eq_adamUnclippedUpdate hβ₁ hβ₂ α g t).symm
  refine ⟨fun t ht y hy ↦ ?_, maxUpdateNorm_nonneg Δ hT, fun t ht ↦ ?_⟩
  · have hη : 0 < ftrlLearningRate p α v t :=
      ftrlLearningRate_pos hp0 (hα_pos t ht) (Finset.mem_Icc.mp ht).1 hv0
    have h1 := isMinOn_ftrlUnclippedUpdate_univ hη hy
    dsimp only [p, v] at h1
    simp only [Set.mem_ofPred_eq] at h1 ⊢
    rwa [← hΔ_eq, ftrlObjective_eq_adamObjective hβ₁ hβ₂ α g t (Δ t),
      ftrlObjective_eq_adamObjective hβ₁ hβ₂ α g t y] at h1
  · dsimp only [D_T]; rw [hΔ_eq]
    exact abs_ftrlUnclippedUpdate_sub_succ_le hp0 hp1 hT hα_pos hα_anti hv0 ht

/-- Right-hand side of Theorem 1 (Equation 6) for step-size
schedule `α`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def generalRegretBoundRHS (β₁ β₂ : ℝ) (α : ℕ → ℝ) (g : ℕ → ℝ) (T : ℕ)
    (hT : 1 ≤ T) (D_T u : ℝ) : ℝ :=
  let M_beta := (Finset.Icc 1 T).sup' (nonempty_Icc_one hT)
    (fun t ↦ α t * Real.sqrt (β₂ ^ t) / β₁ ^ t)
  u ^ 2 / (α (T + 1) * β₁ ^ T) *
      Real.sqrt (∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2) +
    (Real.sqrt (6 * β₂) / (2 * β₁)) * M_beta *
      Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₂ ^ t)⁻¹ * (g t) ^ 2) +
    7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
      (fun t ↦ |(β₁ ^ t)⁻¹ * g t|)

/-- Definitional unfolding of `generalRegretBoundRHS`. -/
theorem generalRegretBoundRHS_def (β₁ β₂ : ℝ) (α : ℕ → ℝ) (g : ℕ → ℝ) (T : ℕ)
    (hT : 1 ≤ T) (D_T u : ℝ) :
    generalRegretBoundRHS β₁ β₂ α g T hT D_T u =
      u ^ 2 / (α (T + 1) * β₁ ^ T) *
          Real.sqrt (∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2) +
        (Real.sqrt (6 * β₂) / (2 * β₁)) *
          ((Finset.Icc 1 T).sup' (nonempty_Icc_one hT)
            (fun t ↦ α t * Real.sqrt (β₂ ^ t) / β₁ ^ t)) *
          Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₂ ^ t)⁻¹ * (g t) ^ 2) +
        7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
          (fun t ↦ |(β₁ ^ t)⁻¹ * g t|) := rfl

/-- Theorem 1 specialized to the bounded domain
`𝒳 = [-D, D]` (`0 < D`). -/
theorem adam_general_regret_bound_bounded {β₁ β₂ D : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ : β₁ ≤ Real.sqrt β₂) (hD : 0 < D) {α : ℕ → ℝ} {g : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    {u : ℝ} (hu : u ∈ Set.Icc (-D) D)
    (hα_pos : ∀ t ∈ Finset.Icc 1 (T + 1), 0 < α t)
    (hα_anti : ∀ t ∈ Finset.Icc 1 T, α (t + 1) ≤ α t)
    (hg0 : g 0 ≠ 0) :
    let Δ := adamUpdate β₁ β₂ D α g
    let D_T := maxUpdateNorm Δ hT
    ftrlRegret (normalizedLoss β₁ g) Δ T u ≤ generalRegretBoundRHS β₁ β₂ α g T hT D_T u := by
  obtain ⟨hmem, hmin, hDT, hdiff⟩ :=
    bounded_setup_le_one hβ₁ hβ₂ hβ hD hT hα_pos hα_anti hg0
  exact adam_general_regret_bound_of_convex hβ₁ hβ₂ hβ hT (convex_Icc (-D) D) hu hmem hmin
    hα_pos hα_anti hg0 hDT hdiff

/-- Theorem 1 specialized to the unbounded domain
`𝒳 = ℝ`. -/
theorem adam_general_regret_bound_unbounded {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ : β₁ ≤ Real.sqrt β₂) {α : ℕ → ℝ} {g : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) (u : ℝ)
    (hα_pos : ∀ t ∈ Finset.Icc 1 (T + 1), 0 < α t)
    (hα_anti : ∀ t ∈ Finset.Icc 1 T, α (t + 1) ≤ α t)
    (hg0 : g 0 ≠ 0) :
    let Δ := adamUnclippedUpdate β₁ β₂ α g
    let D_T := maxUpdateNorm Δ hT
    ftrlRegret (normalizedLoss β₁ g) Δ T u ≤ generalRegretBoundRHS β₁ β₂ α g T hT D_T u := by
  obtain ⟨hmin, hDT, hdiff⟩ := unbounded_setup_le_one hβ₁ hβ₂ hβ hT hα_pos hα_anti hg0
  exact adam_general_regret_bound_of_convex hβ₁ hβ₂ hβ hT convex_univ (Set.mem_univ u)
    (fun _ _ ↦ Set.mem_univ _) hmin hα_pos hα_anti hg0 hDT hdiff

/-- Corollary 2 (Equation 7) over an
arbitrary convex domain `𝒳 ⊆ ℝ` with constant `α_t = α > 0`. -/
theorem adam_constant_alpha_regret_bound_of_convex {β₁ β₂ α : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ : β₁ ≤ Real.sqrt β₂) (hα : 0 < α) {g Δ : ℕ → ℝ} {𝒳 : Set ℝ} {T : ℕ} (hT : 1 ≤ T)
    {u D_T : ℝ} (hconv : Convex ℝ 𝒳) (hu : u ∈ 𝒳)
    (hmem : ∀ t ∈ Finset.Icc 1 (T + 1), Δ t ∈ 𝒳)
    (hmin : ∀ t ∈ Finset.Icc 1 (T + 1), IsMinOn (adamObjective β₁ β₂ (fun _ ↦ α) g t) 𝒳 (Δ t))
    (hg0 : g 0 ≠ 0) (hDT : 0 ≤ D_T)
    (hdiff : ∀ t ∈ Finset.Icc 1 T, |Δ t - Δ (t + 1)| ≤ 2 * D_T) :
    ftrlRegret (normalizedLoss β₁ g) Δ T u ≤
      (u ^ 2 / α + α * Real.sqrt (6 * β₂) / (2 * β₁)) * (1 / β₁ ^ T) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2) +
      7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |(β₁ ^ t)⁻¹ * g t|) := by
  have hgen := adam_general_regret_bound_of_convex hβ₁ hβ₂ hβ hT hconv hu hmem hmin
    (fun _ _ ↦ hα) (fun _ _ ↦ le_rfl) hg0 hDT hdiff
  dsimp only at hgen
  set p := pRatio β₁ β₂
  have hp0 : 0 < p := pRatio_pos hβ₁ hβ₂
  have hp1 : p ≤ 1 := pRatio_le_one hβ₂ hβ
  have hM_le : (Finset.Icc 1 T).sup' (nonempty_Icc_one hT)
      (fun t ↦ α * Real.sqrt (β₂ ^ t) / β₁ ^ t) ≤ α * Real.sqrt (β₂ ^ T) / β₁ ^ T := by
    rw [Finset.sup'_le_iff]
    intro t ht
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    have hrewrite : ∀ k : ℕ, α * Real.sqrt (β₂ ^ k) / β₁ ^ k = α * (p ^ k)⁻¹ := by
      intro k
      dsimp only [p]
      rw [pRatio_def, div_pow, inv_div]
      have hsqrt_k : (Real.sqrt β₂) ^ k = Real.sqrt (β₂ ^ k) := by
        induction k with
        | zero => simp
        | succ m ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg hβ₂.le m)]
      rw [hsqrt_k]
      ring
    rw [hrewrite t, hrewrite T]
    refine mul_le_mul_of_nonneg_left ?_ hα.le
    exact inv_anti₀ (pow_pos hp0 T) (pow_le_pow_of_le_one hp0.le hp1 htT)
  have hsecond_le : Real.sqrt (6 * β₂) / (2 * β₁) *
      (Finset.Icc 1 T).sup' (nonempty_Icc_one hT) (fun t ↦ α * Real.sqrt (β₂ ^ t) / β₁ ^ t) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₂ ^ t)⁻¹ * (g t) ^ 2) ≤
      (α * Real.sqrt (6 * β₂) / (2 * β₁)) * (1 / β₁ ^ T) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2) := by
    calc
      Real.sqrt (6 * β₂) / (2 * β₁) *
          (Finset.Icc 1 T).sup' (nonempty_Icc_one hT) (fun t ↦ α * Real.sqrt (β₂ ^ t) / β₁ ^ t) *
          Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₂ ^ t)⁻¹ * (g t) ^ 2)
        ≤ Real.sqrt (6 * β₂) / (2 * β₁) * (α * Real.sqrt (β₂ ^ T) / β₁ ^ T) *
            Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₂ ^ t)⁻¹ * (g t) ^ 2) := by gcongr
      _ = (α * Real.sqrt (6 * β₂) / (2 * β₁)) * (1 / β₁ ^ T) *
            (Real.sqrt (β₂ ^ T) *
              Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₂ ^ t)⁻¹ * (g t) ^ 2)) := by ring
      _ = (α * Real.sqrt (6 * β₂) / (2 * β₁)) * (1 / β₁ ^ T) *
            Real.sqrt (∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2) := by
          rw [sqrt_beta2_pow_mul_sum_eq hβ₂ g T]
  have hcomb : u ^ 2 / (α * β₁ ^ T) *
      Real.sqrt (∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2) +
      (α * Real.sqrt (6 * β₂) / (2 * β₁)) * (1 / β₁ ^ T) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2) =
      (u ^ 2 / α + α * Real.sqrt (6 * β₂) / (2 * β₁)) * (1 / β₁ ^ T) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2) := by ring
  linarith

/-- Corollary 2 specialized to the bounded domain
`𝒳 = [-D, D]`. -/
theorem adam_constant_alpha_regret_bound_bounded {β₁ β₂ D α : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ : β₁ ≤ Real.sqrt β₂) (hD : 0 < D) (hα : 0 < α) {g : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    {u : ℝ} (hu : u ∈ Set.Icc (-D) D) (hg0 : g 0 ≠ 0) :
    let Δ := adamUpdate β₁ β₂ D (fun _ ↦ α) g
    let D_T := maxUpdateNorm Δ hT
    ftrlRegret (normalizedLoss β₁ g) Δ T u ≤
      (u ^ 2 / α + α * Real.sqrt (6 * β₂) / (2 * β₁)) * (1 / β₁ ^ T) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2) +
      7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |(β₁ ^ t)⁻¹ * g t|) := by
  obtain ⟨hmem, hmin, hDT, hdiff⟩ :=
    bounded_setup_le_one hβ₁ hβ₂ hβ hD hT (fun _ _ ↦ hα) (fun _ _ ↦ le_rfl) hg0
  exact adam_constant_alpha_regret_bound_of_convex hβ₁ hβ₂ hβ hα hT (convex_Icc (-D) D) hu hmem
    hmin hg0 hDT hdiff

/-- Corollary 2 specialized to the unbounded domain `𝒳 = ℝ`. -/
theorem adam_constant_alpha_regret_bound_unbounded {β₁ β₂ α : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ : β₁ ≤ Real.sqrt β₂) (hα : 0 < α) {g : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) (u : ℝ)
    (hg0 : g 0 ≠ 0) :
    let Δ := adamUnclippedUpdate β₁ β₂ (fun _ ↦ α) g
    let D_T := maxUpdateNorm Δ hT
    ftrlRegret (normalizedLoss β₁ g) Δ T u ≤
      (u ^ 2 / α + α * Real.sqrt (6 * β₂) / (2 * β₁)) * (1 / β₁ ^ T) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2) +
      7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |(β₁ ^ t)⁻¹ * g t|) := by
  obtain ⟨hmin, hDT, hdiff⟩ :=
    unbounded_setup_le_one hβ₁ hβ₂ hβ hT (fun _ _ ↦ hα) (fun _ _ ↦ le_rfl) hg0
  exact adam_constant_alpha_regret_bound_of_convex hβ₁ hβ₂ hβ hα hT convex_univ (Set.mem_univ u)
    (fun _ _ ↦ Set.mem_univ _) hmin hg0 hDT hdiff

/-- Remark 3 (Equation 8): multiplying Corollary 2 by `β₁^T` yields the
`β₁`-discounted regret bound
`R_{T, β₁}(u) ≤ (u² / α + α √(6 β₂) / (2 β₁)) √(∑_{t=0}^T β₂^{T-t} g_t²) +
7 D_T max_{0 ≤ t ≤ T} |β₁^{T-t} g_t|`. -/
theorem adam_discounted_regret_bound_constant_alpha {β₁ β₂ α : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hβ : β₁ ≤ Real.sqrt β₂) (hα : 0 < α) {g Δ : ℕ → ℝ} {𝒳 : Set ℝ} {T : ℕ} (hT : 1 ≤ T)
    {u D_T : ℝ} (hconv : Convex ℝ 𝒳) (hu : u ∈ 𝒳)
    (hmem : ∀ t ∈ Finset.Icc 1 (T + 1), Δ t ∈ 𝒳)
    (hmin : ∀ t ∈ Finset.Icc 1 (T + 1), IsMinOn (adamObjective β₁ β₂ (fun _ ↦ α) g t) 𝒳 (Δ t))
    (hg0 : g 0 ≠ 0) (hDT : 0 ≤ D_T)
    (hdiff : ∀ t ∈ Finset.Icc 1 T, |Δ t - Δ (t + 1)| ≤ 2 * D_T) :
    discountedRegret β₁ g Δ T u ≤
      (u ^ 2 / α + α * Real.sqrt (6 * β₂) / (2 * β₁)) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2) +
      7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |β₁ ^ (T - t) * g t|) := by
  have hcor := adam_constant_alpha_regret_bound_of_convex hβ₁ hβ₂ hβ hα hT hconv hu hmem hmin
    hg0 hDT hdiff
  rw [discountedRegret_eq_mul_ftrlRegret]
  have hβ₁T_pos : 0 < β₁ ^ T := pow_pos hβ₁ T
  have hmul := mul_le_mul_of_nonneg_left hcor hβ₁T_pos.le
  have hterm1 : β₁ ^ T * ((u ^ 2 / α + α * Real.sqrt (6 * β₂) / (2 * β₁)) * (1 / β₁ ^ T) *
      Real.sqrt (∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2)) =
      (u ^ 2 / α + α * Real.sqrt (6 * β₂) / (2 * β₁)) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2) := by
    field_simp [hβ₁T_pos.ne']
  have hsup_eq : β₁ ^ T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
      (fun t ↦ |(β₁ ^ t)⁻¹ * g t|) =
      (Finset.range (T + 1)).sup' (nonempty_range_succ T) (fun t ↦ |β₁ ^ (T - t) * g t|) := by
    apply le_antisymm
    · rw [mul_comm, ← le_div_iff₀ hβ₁T_pos, Finset.sup'_le_iff]
      intro t ht
      rw [le_div_iff₀ hβ₁T_pos, mul_comm]
      have htT : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hitem : β₁ ^ T * |(β₁ ^ t)⁻¹ * g t| = |β₁ ^ (T - t) * g t| := by
        rw [← abs_of_pos hβ₁T_pos, ← abs_mul, ← mul_assoc, ← pow_sub₀ β₁ hβ₁.ne' htT]
      rw [hitem]
      exact Finset.le_sup' (fun s ↦ |β₁ ^ (T - s) * g s|) ht
    · rw [Finset.sup'_le_iff]
      intro t ht
      have htT : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hitem : |β₁ ^ (T - t) * g t| = β₁ ^ T * |(β₁ ^ t)⁻¹ * g t| := by
        rw [← abs_of_pos hβ₁T_pos, ← abs_mul, ← mul_assoc, ← pow_sub₀ β₁ hβ₁.ne' htT]
      rw [hitem]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun s ↦ |(β₁ ^ s)⁻¹ * g s|) ht) hβ₁T_pos.le
  rw [mul_add, hterm1, show β₁ ^ T * (7 * D_T *
      (Finset.range (T + 1)).sup' (nonempty_range_succ T) (fun t ↦ |(β₁ ^ t)⁻¹ * g t|)) =
      7 * D_T * (β₁ ^ T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |(β₁ ^ t)⁻¹ * g t|)) by ring, hsup_eq] at hmul
  exact hmul

/-- Remark 3 specialization to `β₂ = β₁²`: the factor `√(6 β₂) / (2 β₁)` simplifies to
`√6 / 2` and `β₂^{T-t} = β₁^{2(T-t)}`. -/
theorem adam_discounted_regret_bound_beta_eq {β₁ α : ℝ} (hβ₁ : 0 < β₁) (hα : 0 < α)
    {g Δ : ℕ → ℝ} {𝒳 : Set ℝ} {T : ℕ} (hT : 1 ≤ T) {u D_T : ℝ}
    (hconv : Convex ℝ 𝒳) (hu : u ∈ 𝒳)
    (hmem : ∀ t ∈ Finset.Icc 1 (T + 1), Δ t ∈ 𝒳)
    (hmin : ∀ t ∈ Finset.Icc 1 (T + 1),
      IsMinOn (adamObjective β₁ (β₁ ^ 2) (fun _ ↦ α) g t) 𝒳 (Δ t))
    (hg0 : g 0 ≠ 0) (hDT : 0 ≤ D_T)
    (hdiff : ∀ t ∈ Finset.Icc 1 T, |Δ t - Δ (t + 1)| ≤ 2 * D_T) :
    discountedRegret β₁ g Δ T u ≤
      (u ^ 2 / α + α * Real.sqrt 6 / 2) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₁ ^ 2) ^ (T - t) * (g t) ^ 2) +
      7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |β₁ ^ (T - t) * g t|) := by
  have hβ : β₁ ≤ Real.sqrt (β₁ ^ 2) := by rw [Real.sqrt_sq hβ₁.le]
  have hrem := adam_discounted_regret_bound_constant_alpha hβ₁ (sq_pos_of_pos hβ₁) hβ hα hT
    hconv hu hmem hmin hg0 hDT hdiff
  have hcoeff : α * Real.sqrt (6 * β₁ ^ 2) / (2 * β₁) = α * Real.sqrt 6 / 2 := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hβ₁.le]
    field_simp [hβ₁.ne']
  rwa [hcoeff] at hrem

/-- Remark 3 (Equation 8) specialized to the bounded domain `𝒳 = [-D, D]`. -/
theorem adam_discounted_regret_bound_constant_alpha_bounded {β₁ β₂ D α : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ≤ Real.sqrt β₂) (hD : 0 < D) (hα : 0 < α)
    {g : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) {u : ℝ} (hu : u ∈ Set.Icc (-D) D) (hg0 : g 0 ≠ 0) :
    let Δ := adamUpdate β₁ β₂ D (fun _ ↦ α) g
    let D_T := maxUpdateNorm Δ hT
    discountedRegret β₁ g Δ T u ≤
      (u ^ 2 / α + α * Real.sqrt (6 * β₂) / (2 * β₁)) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2) +
      7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |β₁ ^ (T - t) * g t|) := by
  obtain ⟨hmem, hmin, hDT, hdiff⟩ :=
    bounded_setup_le_one hβ₁ hβ₂ hβ hD hT (fun _ _ ↦ hα) (fun _ _ ↦ le_rfl) hg0
  exact adam_discounted_regret_bound_constant_alpha hβ₁ hβ₂ hβ hα hT (convex_Icc (-D) D) hu hmem
    hmin hg0 hDT hdiff

/-- Remark 3 (Equation 8) specialized to the unbounded domain `𝒳 = ℝ`. -/
theorem adam_discounted_regret_bound_constant_alpha_unbounded {β₁ β₂ α : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ≤ Real.sqrt β₂) (hα : 0 < α)
    {g : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) (u : ℝ) (hg0 : g 0 ≠ 0) :
    let Δ := adamUnclippedUpdate β₁ β₂ (fun _ ↦ α) g
    let D_T := maxUpdateNorm Δ hT
    discountedRegret β₁ g Δ T u ≤
      (u ^ 2 / α + α * Real.sqrt (6 * β₂) / (2 * β₁)) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2) +
      7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |β₁ ^ (T - t) * g t|) := by
  obtain ⟨hmin, hDT, hdiff⟩ :=
    unbounded_setup_le_one hβ₁ hβ₂ hβ hT (fun _ _ ↦ hα) (fun _ _ ↦ le_rfl) hg0
  exact adam_discounted_regret_bound_constant_alpha hβ₁ hβ₂ hβ hα hT convex_univ (Set.mem_univ u)
    (fun _ _ ↦ Set.mem_univ _) hmin hg0 hDT hdiff

/-- Remark 3 specialization at `β₂ = β₁²` on the bounded domain
`𝒳 = [-D, D]`. -/
theorem adam_discounted_regret_bound_beta_eq_bounded {β₁ D α : ℝ}
    (hβ₁ : 0 < β₁) (hD : 0 < D) (hα : 0 < α)
    {g : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) {u : ℝ} (hu : u ∈ Set.Icc (-D) D) (hg0 : g 0 ≠ 0) :
    let Δ := adamUpdate β₁ (β₁ ^ 2) D (fun _ ↦ α) g
    let D_T := maxUpdateNorm Δ hT
    discountedRegret β₁ g Δ T u ≤
      (u ^ 2 / α + α * Real.sqrt 6 / 2) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₁ ^ 2) ^ (T - t) * (g t) ^ 2) +
      7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |β₁ ^ (T - t) * g t|) := by
  have hβ : β₁ ≤ Real.sqrt (β₁ ^ 2) := by rw [Real.sqrt_sq hβ₁.le]
  obtain ⟨hmem, hmin, hDT, hdiff⟩ :=
    bounded_setup_le_one hβ₁ (sq_pos_of_pos hβ₁) hβ hD hT (fun _ _ ↦ hα) (fun _ _ ↦ le_rfl) hg0
  exact adam_discounted_regret_bound_beta_eq hβ₁ hα hT (convex_Icc (-D) D) hu hmem hmin hg0 hDT
    hdiff

/-- Remark 3 (Ahn et al. 2024b Theorem 9 recovery): on `𝒳 = [-D, D]` with
`β₂ = β₁²`, `|u| ≤ D`, and `α = D`, the `β₁`-discounted regret satisfies
`R_{T, β₁}(u) ≤ (8 + √6 / 2) * D * √(∑_{t=0}^T (β₁²)^{T-t} g_t²)`. -/
theorem adam_discounted_regret_bound_beta_eq_single_sqrt {β₁ D : ℝ}
    (hβ₁ : 0 < β₁) (hD : 0 < D) {g : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    {u : ℝ} (hu : u ∈ Set.Icc (-D) D) (hg0 : g 0 ≠ 0) :
    let Δ := adamUpdate β₁ (β₁ ^ 2) D (fun _ ↦ D) g
    discountedRegret β₁ g Δ T u ≤
      (8 + Real.sqrt 6 / 2) * D *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₁ ^ 2) ^ (T - t) * (g t) ^ 2) := by
  intro Δ
  have hmain := adam_discounted_regret_bound_beta_eq_bounded hβ₁ hD hD hT hu hg0
  change discountedRegret β₁ g Δ T u ≤
      (u ^ 2 / D + D * Real.sqrt 6 / 2) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₁ ^ 2) ^ (T - t) * (g t) ^ 2) +
      7 * maxUpdateNorm Δ hT * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |β₁ ^ (T - t) * g t|) at hmain
  have hu_abs : |u| ≤ D := abs_le.mpr hu
  have hu_sq : u ^ 2 ≤ D ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
  have hu_div : u ^ 2 / D ≤ D := (div_le_iff₀ hD).mpr (by nlinarith)
  have hcoeff : u ^ 2 / D + D * Real.sqrt 6 / 2 ≤ (1 + Real.sqrt 6 / 2) * D := by linarith
  have hDT : maxUpdateNorm Δ hT ≤ D :=
    maxUpdateNorm_le_of_mem_Icc hT fun t _ ↦ clipToRadius_mem_Icc hD.le _
  have hsup : (Finset.range (T + 1)).sup' (nonempty_range_succ T)
      (fun t ↦ |β₁ ^ (T - t) * g t|) ≤
      Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₁ ^ 2) ^ (T - t) * (g t) ^ 2) := by
    rw [Finset.sup'_le_iff]
    intro t ht
    have hsq_eq : |β₁ ^ (T - t) * g t| ^ 2 = (β₁ ^ 2) ^ (T - t) * (g t) ^ 2 := by
      rw [sq_abs, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 (T - t)]
    have hle_sum : (β₁ ^ 2) ^ (T - t) * (g t) ^ 2 ≤
        ∑ s ∈ Finset.range (T + 1), (β₁ ^ 2) ^ (T - s) * (g s) ^ 2 :=
      Finset.single_le_sum (f := fun s ↦ (β₁ ^ 2) ^ (T - s) * (g s) ^ 2)
        (fun s _ ↦ by positivity) ht
    rw [← Real.sqrt_sq (abs_nonneg _)]
    exact Real.sqrt_le_sqrt (hsq_eq ▸ hle_sum)
  have hsup_nonneg : 0 ≤ (Finset.range (T + 1)).sup' (nonempty_range_succ T)
      (fun t ↦ |β₁ ^ (T - t) * g t|) :=
    le_trans (abs_nonneg _)
      (Finset.le_sup' (fun t ↦ |β₁ ^ (T - t) * g t|) (Finset.mem_range.mpr (Nat.succ_pos T)))
  have hsqrt_nonneg : 0 ≤ Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₁ ^ 2) ^ (T - t) * (g t) ^ 2) :=
    Real.sqrt_nonneg _
  nlinarith

/-- Remark 3 specialization at `β₂ = β₁²` on the unbounded domain `𝒳 = ℝ`. -/
theorem adam_discounted_regret_bound_beta_eq_unbounded {β₁ α : ℝ}
    (hβ₁ : 0 < β₁) (hα : 0 < α) {g : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T) (u : ℝ) (hg0 : g 0 ≠ 0) :
    let Δ := adamUnclippedUpdate β₁ (β₁ ^ 2) (fun _ ↦ α) g
    let D_T := maxUpdateNorm Δ hT
    discountedRegret β₁ g Δ T u ≤
      (u ^ 2 / α + α * Real.sqrt 6 / 2) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₁ ^ 2) ^ (T - t) * (g t) ^ 2) +
      7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |β₁ ^ (T - t) * g t|) := by
  have hβ : β₁ ≤ Real.sqrt (β₁ ^ 2) := by rw [Real.sqrt_sq hβ₁.le]
  obtain ⟨hmin, hDT, hdiff⟩ :=
    unbounded_setup_le_one hβ₁ (sq_pos_of_pos hβ₁) hβ hT (fun _ _ ↦ hα) (fun _ _ ↦ le_rfl) hg0
  exact adam_discounted_regret_bound_beta_eq hβ₁ hα hT convex_univ (Set.mem_univ u)
    (fun _ _ ↦ Set.mem_univ _) hmin hg0 hDT hdiff

/-- Remark 4: for a fixed oblivious gradient sequence `(g_t)_t` and any `0 < β₁`, `β₁² ≤ β₂`,
the Remark 3 upper-bound expression is minimized over `β₂ ≥ β₁²` at `β₂ = β₁²`. -/
theorem adam_oblivious_bound_minimized_at_beta_eq {β₁ β₂ α u D_T : ℝ} (hβ₁ : 0 < β₁)
    (hβ : β₁ ^ 2 ≤ β₂) (hα : 0 < α) (g : ℕ → ℝ) (T : ℕ) :
    (u ^ 2 / α + α * Real.sqrt (6 * β₁ ^ 2) / (2 * β₁)) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₁ ^ 2) ^ (T - t) * (g t) ^ 2) +
      7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |β₁ ^ (T - t) * g t|) ≤
    (u ^ 2 / α + α * Real.sqrt (6 * β₂) / (2 * β₁)) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2) +
      7 * D_T * (Finset.range (T + 1)).sup' (nonempty_range_succ T)
        (fun t ↦ |β₁ ^ (T - t) * g t|) := by
  have hβ₁_sq_pos : 0 < β₁ ^ 2 := sq_pos_of_pos hβ₁
  have hcoeff : u ^ 2 / α + α * Real.sqrt (6 * β₁ ^ 2) / (2 * β₁) ≤
      u ^ 2 / α + α * Real.sqrt (6 * β₂) / (2 * β₁) := by
    gcongr
  have hcoeff_nonneg : 0 ≤ u ^ 2 / α + α * Real.sqrt (6 * β₁ ^ 2) / (2 * β₁) := by
    positivity
  have hsum_le : ∑ t ∈ Finset.range (T + 1), (β₁ ^ 2) ^ (T - t) * (g t) ^ 2 ≤
      ∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2 := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    gcongr
  have hsqrt_le : Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₁ ^ 2) ^ (T - t) * (g t) ^ 2) ≤
      Real.sqrt (∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2) :=
    Real.sqrt_le_sqrt hsum_le
  have hprod : (u ^ 2 / α + α * Real.sqrt (6 * β₁ ^ 2) / (2 * β₁)) *
      Real.sqrt (∑ t ∈ Finset.range (T + 1), (β₁ ^ 2) ^ (T - t) * (g t) ^ 2) ≤
      (u ^ 2 / α + α * Real.sqrt (6 * β₂) / (2 * β₁)) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), β₂ ^ (T - t) * (g t) ^ 2) :=
    mul_le_mul hcoeff hsqrt_le (Real.sqrt_nonneg _) (hcoeff_nonneg.trans hcoeff)
  linarith

/-! ### Theorem 5: Worst-case tightness for `p ∈ [2/5, 3/5]` -/

/-- Theorem 5: for every `D > 0` and every `p ∈ [2 / 5, 3 / 5]`, on the
bounded domain `𝒳 = [-D, D]` with `α_t = α = D / 4` and comparator `u = -D`, there exists a
strictly positive loss sequence `v : ℕ → ℝ` (`v_t = (1 / p²)^t > 0`) such that for all `T ≥ 2`,
Algorithm 2 satisfies the explicit `Ω`-tightness bound
`(16 / 217) * B_{T, D/4, p, v}(-D) ≤ R_T(-D)`. -/
theorem exists_tight_sequence_of_pRatio_le_one
    {D p : ℝ} (hD : 0 < D) (hp_lo : 2 / 5 ≤ p) (hp_hi : p ≤ 3 / 5) :
    ∃ v : ℕ → ℝ, (∀ t : ℕ, 0 < v t) ∧
      ∀ {T : ℕ}, 2 ≤ T →
        (16 / 217 : ℝ) * regretBoundFunc T (D / 4) p v D (-D) ≤
          ftrlRegret v (ftrlUpdate p D (fun _ ↦ D / 4) v) T (-D) := by
  have hp0 : 0 < p := by linarith
  have hp_lt_one : p < 1 := by linarith
  set κ : ℝ := 1 / p ^ 2
  set v : ℕ → ℝ := fun s ↦ κ ^ s * 1
  have hp_sq_pos : 0 < p ^ 2 := sq_pos_of_pos hp0
  have hκ_gt_one : 1 < κ := by
    dsimp only [κ]
    exact (one_lt_div hp_sq_pos).mpr (pow_lt_one₀ hp0.le hp_lt_one (by norm_num))
  have hv_pos : ∀ t : ℕ, 0 < v t :=
    fun t ↦ mul_pos (pow_pos (zero_lt_one.trans hκ_gt_one) t) one_pos
  refine ⟨v, hv_pos, ?_⟩
  intro T hT
  have hT1 : 1 ≤ T := by omega
  have hnoclip : ∀ t ∈ Finset.Icc 1 T,
      -(D / 2) ≤ ftrlUpdate p D (fun _ ↦ D / 4) v t := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have heq := ftrlUpdate_geom_eq_unclipped hD hp0 hp_hi le_rfl one_pos ht1
    have habs := abs_ftrlUnclippedUpdate_geom_le_half_radius hD hp0 hp_hi le_rfl one_pos ht1
    rw [heq]
    exact (abs_le.mp habs).1
  have hreg_ge : (D / 2) * κ ^ T ≤
      ftrlRegret v (ftrlUpdate p D (fun _ ↦ D / 4) v) T (-D) := by
    rw [ftrlRegret_def]
    have hterm_ge : ∀ t ∈ Finset.Icc 1 T,
        (D / 2) * κ ^ t ≤ v t * (ftrlUpdate p D (fun _ ↦ D / 4) v t - (-D)) := by
      intro t ht
      have h1 : D / 2 ≤ ftrlUpdate p D (fun _ ↦ D / 4) v t - (-D) := by
        linarith [hnoclip t ht]
      have h2 : v t = κ ^ t := mul_one _
      rw [h2]
      nlinarith only [h1, pow_pos (zero_lt_one.trans hκ_gt_one) t]
    have hsum_ge : (D / 2) * ∑ t ∈ Finset.Icc 1 T, κ ^ t ≤
        ∑ t ∈ Finset.Icc 1 T, v t * (ftrlUpdate p D (fun _ ↦ D / 4) v t - (-D)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm_ge
    have hT_mem : T ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hT1, le_rfl⟩
    have hκT_le_sum : κ ^ T ≤ ∑ t ∈ Finset.Icc 1 T, κ ^ t :=
      Finset.single_le_sum (f := fun t ↦ κ ^ t)
        (fun s _ ↦ pow_nonneg (zero_lt_one.trans hκ_gt_one).le s) hT_mem
    nlinarith only [hD, hsum_ge, hκT_le_sum]
  have hmax_v : (Finset.range (T + 1)).sup' (nonempty_range_succ T) (fun t ↦ |v t|) = κ ^ T := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro t ht
      have htT : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hv_abs : |v t| = κ ^ t := by
        rw [abs_of_pos (hv_pos t)]
        dsimp only [v]
        exact mul_one _
      rw [hv_abs]
      exact pow_le_pow_right₀ hκ_gt_one.le htT
    · have hT_mem : T ∈ Finset.range (T + 1) := Finset.mem_range.mpr (Nat.lt_succ_self T)
      have hvT : |v T| = κ ^ T := by
        rw [abs_of_pos (hv_pos T)]
        dsimp only [v]
        exact mul_one _
      rw [← hvT]
      exact Finset.le_sup' (fun s ↦ |v s|) hT_mem
  have hr_eq : p ^ 2 * κ ^ 2 = κ := by
    dsimp only [κ]
    field_simp [hp0.ne']
  have hsum_sq : ∑ t ∈ Finset.range (T + 1), (p ^ t * v t) ^ 2 =
      (κ ^ (T + 1) - 1) / (κ - 1) := by
    have hterm : ∀ t ∈ Finset.range (T + 1), (p ^ t * v t) ^ 2 = κ ^ t := by
      intro t _
      dsimp only [v]
      rw [mul_one, mul_pow, ← pow_mul, ← pow_mul]
      calc
        p ^ (t * 2) * κ ^ (t * 2) = (p ^ 2 * κ ^ 2) ^ t := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 t]
        _ = κ ^ t := by rw [hr_eq]
    rw [Finset.sum_congr rfl hterm, geom_sum_eq hκ_gt_one.ne']
  have hsqrt_le : (1 / p ^ T) * Real.sqrt (∑ t ∈ Finset.range (T + 1), (p ^ t * v t) ^ 2) ≤
      (5 / 4) * κ ^ T := by
    rw [hsum_sq]
    have hnum_le : (κ ^ (T + 1) - 1) / (κ - 1) ≤ κ ^ (T + 1) / (κ - 1) :=
      div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hκ_gt_one).le
    have hκ_sub_ge : 16 / 9 ≤ κ - 1 := by
      dsimp only [κ]
      have hp_sq_le : p ^ 2 ≤ 9 / 25 := by nlinarith only [hp0, hp_hi]
      have h1 : 25 / 9 ≤ 1 / p ^ 2 := by
        rw [le_div_iff₀ hp_sq_pos]; linarith
      linarith
    have hκ_ratio : κ / (κ - 1) ≤ 25 / 16 := by
      have h1 : κ / (κ - 1) = 1 + 1 / (κ - 1) := by
        have hne : κ - 1 ≠ 0 := (sub_pos.mpr hκ_gt_one).ne'
        field_simp [hne]; ring
      rw [h1]
      have h2 : 1 / (κ - 1) ≤ 9 / 16 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    have hinside : ((1 / p ^ T) ^ 2) * (κ ^ (T + 1) / (κ - 1)) ≤ ((5 / 4) * κ ^ T) ^ 2 := by
      have hp_inv_sq : (1 / p ^ T) ^ 2 = κ ^ T := by
        dsimp only [κ]
        rw [one_div, inv_pow, ← pow_mul, one_div, inv_pow, ← pow_mul, mul_comm 2 T]
      rw [hp_inv_sq, pow_succ]
      have hrew : κ ^ T * (κ ^ T * κ / (κ - 1)) = (κ ^ T) ^ 2 * (κ / (κ - 1)) := by ring
      rw [hrew, mul_pow]
      have hsq_pos : 0 ≤ (κ ^ T) ^ 2 := sq_nonneg _
      nlinarith only [hκ_ratio, hsq_pos]
    have hnonneg : 0 ≤ (1 / p ^ T) * Real.sqrt ((κ ^ (T + 1) - 1) / (κ - 1)) := by positivity
    calc
      (1 / p ^ T) * Real.sqrt ((κ ^ (T + 1) - 1) / (κ - 1))
        ≤ (1 / p ^ T) * Real.sqrt (κ ^ (T + 1) / (κ - 1)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnum_le) (by positivity)
      _ = Real.sqrt ((1 / p ^ T) ^ 2) * Real.sqrt (κ ^ (T + 1) / (κ - 1)) := by
            rw [Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (((1 / p ^ T) ^ 2) * (κ ^ (T + 1) / (κ - 1))) :=
            (Real.sqrt_mul (sq_nonneg (1 / p ^ T)) (κ ^ (T + 1) / (κ - 1))).symm
      _ ≤ Real.sqrt (((5 / 4) * κ ^ T) ^ 2) := Real.sqrt_le_sqrt hinside
      _ = (5 / 4) * κ ^ T := Real.sqrt_sq (by positivity)
  have hcoeff_le : (-D) ^ 2 / (D / 4) + (D / 4) / p ≤ (37 / 8) * D := by
    have h1 : (-D) ^ 2 / (D / 4) = 4 * D := by field_simp [hD.ne']
    have h2 : (D / 4) / p ≤ (5 / 8) * D := by
      rw [div_le_iff₀ hp0]
      nlinarith only [hD, hp_lo]
    linarith
  have hB_le : regretBoundFunc T (D / 4) p v D (-D) ≤ (217 / 32) * D * κ ^ T := by
    rw [regretBoundFunc_def, hmax_v]
    have hcoeff_nonneg : 0 ≤ (-D) ^ 2 / (D / 4) + (D / 4) / p := by positivity
    have hprod : ((-D) ^ 2 / (D / 4) + (D / 4) / p) *
        ((1 / p ^ T) * Real.sqrt (∑ t ∈ Finset.range (T + 1), (p ^ t * v t) ^ 2)) ≤
        ((37 / 8) * D) * ((5 / 4) * κ ^ T) :=
      mul_le_mul hcoeff_le hsqrt_le (by positivity) (by positivity)
    linarith [show ((-D) ^ 2 / (D / 4) + (D / 4) / p) * (1 / p ^ T) *
        Real.sqrt (∑ t ∈ Finset.range (T + 1), (p ^ t * v t) ^ 2) =
        ((-D) ^ 2 / (D / 4) + (D / 4) / p) *
          ((1 / p ^ T) * Real.sqrt (∑ t ∈ Finset.range (T + 1), (p ^ t * v t) ^ 2)) by ring]
  linarith

end Papers.arxiv_2510_03478

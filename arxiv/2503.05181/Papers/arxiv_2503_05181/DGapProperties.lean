module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kangyu Lin, Toshiyuki Ohtsuka, "A Gap
   Penalty Reformulation for Mathematical Programming with Complementarity Constraints:
   Convergence Analysis", arXiv:2503.05181, https://arxiv.org/abs/2503.05181. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05181.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Properties of the D-Gap Function

Analytical properties of the D-gap penalty function for mathematical programs with
complementarity constraints (MPCC) from Kangyu Lin and Toshiyuki Ohtsuka, *"A Gap Penalty
Reformulation for Mathematical Programming with Complementarity Constraints: Convergence
Analysis"* (`arXiv:2503.05181`):

1. **Partial separability**: decomposition of `dGap a b lam eta` into the coordinate sum of scalar
   D-gap functions `scalarDGap a b (lam i) (eta i)`.
2. **Non-negativity and zero-set equivalence**: proof that `0 ≤ scalarDGap a b x y` and
   `0 ≤ dGap a b lam eta` for `0 < a < b`, with equality to `0` if and only if complementarity
   holds (`0 ≤ λ ⊥ η ≥ 0`).
3. **$LC^1$ regularity and gradients**: Fréchet differentiability and global Lipschitz continuity
   of the gradient of `scalarDGap` and `dGap`, yielding `IsLC1` and explicit coordinate partial
   derivatives.
4. **Piecewise gradient expansions and multiplier sign regions**: 4-region piecewise formulas for
   `scalarDGapGradLam` and `scalarDGapGradEta`, non-negativity of their product, and exact sign
   characterizations for the penalty multipliers `v = -μ ∂_λ δ^{ab}` and `w = -μ ∂_η δ^{ab}`.

## Main declarations

- `Papers.arxiv_2503_05181.dGap_eq_sum_scalarDGap`.
- `scalarDGap_nonneg`, `scalarDGap_eq_zero_iff`, `dGap_nonneg`,
  `dGap_eq_zero_iff_isComplementarity`.
- `hasDerivAt_half_max_zero_sq`, `lipschitzWith_max_zero`, `scalarDGapGradLam`,
  `scalarDGapGradEta`, `hasFDerivAt_scalarDGap`, `fderiv_scalarDGap_apply`,
  `exists_lipschitzWith_fderiv_scalarDGap`, `isLC1_scalarDGap`, `hasFDerivAt_dGap`,
  `fderiv_dGap_apply`, `exists_lipschitzWith_fderiv_dGap`, `isLC1_dGap`.
- `scalarDGapGradLam_mul_gradEta_nonneg`, `neg_mul_scalarDGapGrad_lt_zero_iff`,
  `neg_mul_scalarDGapGrad_pos_iff`, `neg_mul_scalarDGapGradEta_eq_zero_of_gt`,
  `neg_mul_scalarDGapGradLam_eq_zero_of_lt`.

## Source correspondence

- `root.tex`, Proposition 2 (`root.tex:200-224`, eq. `(6)`) and eqs. `(7)`–`(8)`
  (`root.tex:227-236`): Sections 1–3.
- `root.tex`, eqs. `(30)`–`(31)` (`root.tex:470-488`) and Figure 1 (`root.tex:492-497`):
  Section 4.
-/

public section

open Filter Set
open scoped Topology BigOperators NNReal

namespace Papers.arxiv_2503_05181

/-! ### 1. Partial Separability of the D-Gap Function -/

section Separability

/-- Coordinate sum decomposition of `phiElement c lam eta`. -/
theorem phiElement_eq_sum {nLam : ℕ} (c : ℝ) (lam eta : EuclideanSpace ℝ (Fin nLam)) :
    phiElement c lam eta =
      ∑ i : Fin nLam, (1 / (2 * c)) * ((eta i) ^ 2 - (max (0 : ℝ) (eta i - c * lam i)) ^ 2) := by
  rw [phiElement_def, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, ← Finset.sum_sub_distrib, Finset.mul_sum]

/-- Partial separability of `dGap`: `φ^{ab}(λ, η) = ∑ i, δ^{ab}(λ_i, η_i)` for `a, b ≠ 0`. -/
theorem dGap_eq_sum_scalarDGap {nLam : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (lam eta : EuclideanSpace ℝ (Fin nLam)) :
    dGap a b lam eta = ∑ i : Fin nLam, scalarDGap a b (lam i) (eta i) := by
  rw [dGap_def, phiElement_eq_sum a lam eta, phiElement_eq_sum b lam eta, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scalarDGap_def]
  field_simp [ha, hb]
  ring

end Separability

/-! ### 2. Non-Negativity and Zero-Set Equivalence -/

section NonnegAndZeroSet

private lemma two_ab_mul_scalarDGap_eq {a b x y : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    2 * a * b * scalarDGap a b x y =
      (b - a) * y ^ 2 - b * (max (0 : ℝ) (y - a * x)) ^ 2 +
        a * (max (0 : ℝ) (y - b * x)) ^ 2 := by
  rw [scalarDGap_def]
  field_simp [ha, hb]

/-- Non-negativity of the scalar D-gap function `δ^{ab}(x, y)` for `0 < a < b`. -/
theorem scalarDGap_nonneg {a b x y : ℝ} (ha : 0 < a) (hab : a < b) :
    0 ≤ scalarDGap a b x y := by
  have hb : 0 < b := lt_trans ha hab
  have hab_pos : 0 < b - a := sub_pos.mpr hab
  have h2ab : 0 < 2 * a * b := by positivity
  suffices h : 0 ≤ 2 * a * b * scalarDGap a b x y from nonneg_of_mul_nonneg_right h h2ab
  rw [two_ab_mul_scalarDGap_eq ha.ne' hb.ne']
  rcases le_or_gt y (a * x) with hya | hya <;> rcases le_or_gt y (b * x) with hyb | hyb
  · rw [max_eq_left (sub_nonpos.mpr hya), max_eq_left (sub_nonpos.mpr hyb)]
    nlinarith [sq_nonneg y]
  · rw [max_eq_left (sub_nonpos.mpr hya), max_eq_right (sub_nonneg.mpr hyb.le)]
    nlinarith [sq_nonneg y, sq_nonneg (y - b * x)]
  · rw [max_eq_right (sub_nonneg.mpr hya.le), max_eq_left (sub_nonpos.mpr hyb)]
    have hx_pos : 0 < x := by nlinarith
    have hy_pos : 0 < y := by nlinarith
    have hid : (b - a) * y ^ 2 - b * (y - a * x) ^ 2 + a * (0 : ℝ) ^ 2 =
        a * ((b - a) * x * y + (y - a * x) * (b * x - y)) := by ring
    rw [hid]
    nlinarith [mul_pos (mul_pos hab_pos hx_pos) hy_pos,
      mul_nonneg (sub_pos.mpr hya).le (sub_nonneg.mpr hyb)]
  · rw [max_eq_right (sub_nonneg.mpr hya.le), max_eq_right (sub_nonneg.mpr hyb.le)]
    have hid : (b - a) * y ^ 2 - b * (y - a * x) ^ 2 + a * (y - b * x) ^ 2 =
        a * b * (b - a) * x ^ 2 := by ring
    rw [hid]
    positivity

/-- Zero-set characterization of `δ^{ab}(x, y)` for `0 < a < b`:
`δ^{ab}(x, y) = 0 ↔ 0 ≤ x ∧ 0 ≤ y ∧ x * y = 0`. -/
theorem scalarDGap_eq_zero_iff {a b x y : ℝ} (ha : 0 < a) (hab : a < b) :
    scalarDGap a b x y = 0 ↔ 0 ≤ x ∧ 0 ≤ y ∧ x * y = 0 := by
  have hb : 0 < b := lt_trans ha hab
  have hab_pos : 0 < b - a := sub_pos.mpr hab
  have h2ab : 2 * a * b ≠ 0 := by positivity
  constructor
  · intro h0
    have hmul : 2 * a * b * scalarDGap a b x y = 0 := by rw [h0, mul_zero]
    rw [two_ab_mul_scalarDGap_eq ha.ne' hb.ne'] at hmul
    rcases le_or_gt y (a * x) with hya | hya <;> rcases le_or_gt y (b * x) with hyb | hyb
    · rw [max_eq_left (sub_nonpos.mpr hya), max_eq_left (sub_nonpos.mpr hyb)] at hmul
      have hy2 : y ^ 2 = 0 := by nlinarith [sq_nonneg y]
      have hy0 : y = 0 := sq_eq_zero_iff.mp hy2
      have hx0 : 0 ≤ x := by nlinarith
      exact ⟨hx0, by simp [hy0]⟩
    · rw [max_eq_left (sub_nonpos.mpr hya), max_eq_right (sub_nonneg.mpr hyb.le)] at hmul
      nlinarith [sq_nonneg y, sq_pos_of_pos (sub_pos.mpr hyb)]
    · rw [max_eq_right (sub_nonneg.mpr hya.le), max_eq_left (sub_nonpos.mpr hyb)] at hmul
      have hx_pos : 0 < x := by nlinarith
      have hy_pos : 0 < y := by nlinarith
      have hid : (b - a) * y ^ 2 - b * (y - a * x) ^ 2 + a * (0 : ℝ) ^ 2 =
          a * ((b - a) * x * y + (y - a * x) * (b * x - y)) := by ring
      rw [hid] at hmul
      nlinarith [mul_pos (mul_pos hab_pos hx_pos) hy_pos,
        mul_nonneg (sub_pos.mpr hya).le (sub_nonneg.mpr hyb)]
    · rw [max_eq_right (sub_nonneg.mpr hya.le), max_eq_right (sub_nonneg.mpr hyb.le)] at hmul
      have hid : (b - a) * y ^ 2 - b * (y - a * x) ^ 2 + a * (y - b * x) ^ 2 =
          a * b * (b - a) * x ^ 2 := by ring
      rw [hid] at hmul
      have hx2 : x ^ 2 = 0 := by nlinarith [sq_nonneg x, show 0 < a * b * (b - a) by positivity]
      have hx0 : x = 0 := sq_eq_zero_iff.mp hx2
      have hy0 : 0 ≤ y := by nlinarith
      exact ⟨by simp [hx0], hy0, by simp [hx0]⟩
  · rintro ⟨hx, hy, hxy⟩
    rcases mul_eq_zero.mp hxy with hx0 | hy0
    · rw [scalarDGap_def, hx0]
      simp only [mul_zero, sub_zero, max_eq_right hy]
      field_simp [ha.ne', hb.ne']
      ring
    · rw [scalarDGap_def, hy0]
      rw [max_eq_left (by nlinarith), max_eq_left (by nlinarith)]
      ring

/-- Non-negativity of the D-gap function `φ^{ab}(λ, η) ≥ 0` for `0 < a < b`. -/
theorem dGap_nonneg {nLam : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (lam eta : EuclideanSpace ℝ (Fin nLam)) : 0 ≤ dGap a b lam eta := by
  have hb : 0 < b := lt_trans ha hab
  rw [dGap_eq_sum_scalarDGap ha.ne' hb.ne']
  exact Finset.sum_nonneg fun i _ ↦ scalarDGap_nonneg ha hab

/-- Zero-set equivalence for `φ^{ab}(λ, η)`: `φ^{ab}(λ, η) = 0 ↔ 0 ≤ λ ⊥ η ≥ 0`. -/
theorem dGap_eq_zero_iff_isComplementarity {nLam : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (lam eta : EuclideanSpace ℝ (Fin nLam)) :
    dGap a b lam eta = 0 ↔ IsComplementarity lam eta := by
  have hb : 0 < b := lt_trans ha hab
  rw [dGap_eq_sum_scalarDGap ha.ne' hb.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ scalarDGap_nonneg ha hab),
    isComplementarity_iff]
  exact ⟨fun h i ↦ (scalarDGap_eq_zero_iff ha hab).mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ (scalarDGap_eq_zero_iff ha hab).mpr (h i)⟩

end NonnegAndZeroSet

/-! ### 3. $LC^1$ Differentiability and Gradients of the D-Gap Function -/

section Differentiability

/-- The scalar function `t ↦ (1 / 2) * (max 0 t) ^ 2` is differentiable everywhere with
derivative `max 0 t`. -/
theorem hasDerivAt_half_max_zero_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (max (0 : ℝ) s) ^ 2) (max (0 : ℝ) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ (1 / 2 : ℝ) * (max (0 : ℝ) s) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [max_eq_left hs.le]
      ring
    rw [max_eq_left ht.le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero, smul_eq_mul]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * c)] with s hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_pow]
    have hmax : |max (0 : ℝ) s| ≤ |s| := by
      rcases le_total 0 s with hs0 | hs0
      · rw [max_eq_right hs0]
      · rw [max_eq_left hs0, abs_zero]
        exact abs_nonneg s
    have hs_lt : |s| < 2 * c := by simpa [Real.dist_eq] using hs
    calc (1 / 2) * |max (0 : ℝ) s| ^ 2
        ≤ (1 / 2) * |s| ^ 2 := by nlinarith [abs_nonneg (max (0 : ℝ) s), abs_nonneg s]
      _ = ((1 / 2) * |s|) * |s| := by ring
      _ ≤ c * |s| := by nlinarith [abs_nonneg s]
  · have hev : (fun s : ℝ ↦ (1 / 2 : ℝ) * (max (0 : ℝ) s) ^ 2) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [max_eq_right hs.le]
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
    rw [max_eq_right ht.le]
    exact hd.congr_of_eventuallyEq hev

/-- `t ↦ max 0 t` is globally `1`-Lipschitz. -/
theorem lipschitzWith_max_zero : LipschitzWith 1 (fun t : ℝ ↦ max (0 : ℝ) t) :=
  LipschitzWith.id.const_max 0

/-- Partial derivative of `δ^{ab}(x, y)` with respect to `x` (`λ_i`). -/
noncomputable def scalarDGapGradLam (a b x y : ℝ) : ℝ :=
  max (0 : ℝ) (y - a * x) - max (0 : ℝ) (y - b * x)

/-- Partial derivative of `δ^{ab}(x, y)` with respect to `y` (`η_i`). -/
noncomputable def scalarDGapGradEta (a b x y : ℝ) : ℝ :=
  (1 / a - 1 / b) * y - (1 / a) * max (0 : ℝ) (y - a * x) +
    (1 / b) * max (0 : ℝ) (y - b * x)

theorem scalarDGapGradLam_def (a b x y : ℝ) :
    scalarDGapGradLam a b x y = max (0 : ℝ) (y - a * x) - max (0 : ℝ) (y - b * x) := by
  unfold scalarDGapGradLam; rfl

theorem scalarDGapGradEta_def (a b x y : ℝ) :
    scalarDGapGradEta a b x y =
      (1 / a - 1 / b) * y - (1 / a) * max (0 : ℝ) (y - a * x) +
        (1 / b) * max (0 : ℝ) (y - b * x) := by
  unfold scalarDGapGradEta; rfl

@[simp, grind =] theorem scalarDGapGradLam_apply (a b x y : ℝ) :
    scalarDGapGradLam a b x y = max (0 : ℝ) (y - a * x) - max (0 : ℝ) (y - b * x) :=
  scalarDGapGradLam_def a b x y

@[simp, grind =] theorem scalarDGapGradEta_apply (a b x y : ℝ) :
    scalarDGapGradEta a b x y =
      (1 / a - 1 / b) * y - (1 / a) * max (0 : ℝ) (y - a * x) +
        (1 / b) * max (0 : ℝ) (y - b * x) :=
  scalarDGapGradEta_def a b x y

private lemma hasFDerivAt_half_max_linear (c : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * (max (0 : ℝ) (q.2 - c * q.1)) ^ 2)
      (max (0 : ℝ) (p.2 - c * p.1) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ - c • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
  have hlin : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 - c * q.1)
      (ContinuousLinearMap.snd ℝ ℝ ℝ - c • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul c)
  exact HasDerivAt.comp_hasFDerivAt
    (h₂ := fun s : ℝ ↦ (1 / 2 : ℝ) * (max (0 : ℝ) s) ^ 2)
    p (hasDerivAt_half_max_zero_sq (p.2 - c * p.1)) hlin

/-- Fréchet derivative of `(x, y) ↦ δ^{ab}(x, y)` on `ℝ × ℝ`. -/
theorem hasFDerivAt_scalarDGap {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ scalarDGap a b q.1 q.2)
      (scalarDGapGradLam a b p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        scalarDGapGradEta a b p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hy2 : HasFDerivAt (fun q : ℝ × ℝ ↦ ((b - a) / (2 * a * b)) * q.2 ^ 2)
      (((b - a) / (2 * a * b) * (2 * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hsq : HasDerivAt (fun t : ℝ ↦ ((b - a) / (2 * a * b)) * t ^ 2)
        ((b - a) / (2 * a * b) * (2 * p.2)) p.2 := by
      simpa using (hasDerivAt_pow 2 p.2).const_mul ((b - a) / (2 * a * b))
    exact hsq.comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hma : HasFDerivAt
      (fun q : ℝ × ℝ ↦ (1 / a) * ((1 / 2 : ℝ) * (max (0 : ℝ) (q.2 - a * q.1)) ^ 2))
      ((1 / a) • (max (0 : ℝ) (p.2 - a * p.1) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ - a • ContinuousLinearMap.fst ℝ ℝ ℝ))) p :=
    (hasFDerivAt_half_max_linear a p).const_mul (1 / a)
  have hmb : HasFDerivAt
      (fun q : ℝ × ℝ ↦ (1 / b) * ((1 / 2 : ℝ) * (max (0 : ℝ) (q.2 - b * q.1)) ^ 2))
      ((1 / b) • (max (0 : ℝ) (p.2 - b * p.1) •
        (ContinuousLinearMap.snd ℝ ℝ ℝ - b • ContinuousLinearMap.fst ℝ ℝ ℝ))) p :=
    (hasFDerivAt_half_max_linear b p).const_mul (1 / b)
  have hfun : (fun q : ℝ × ℝ ↦ scalarDGap a b q.1 q.2) = fun q : ℝ × ℝ ↦
      ((b - a) / (2 * a * b)) * q.2 ^ 2 -
        (1 / a) * ((1 / 2 : ℝ) * (max (0 : ℝ) (q.2 - a * q.1)) ^ 2) +
        (1 / b) * ((1 / 2 : ℝ) * (max (0 : ℝ) (q.2 - b * q.1)) ^ 2) := by
    ext q
    rw [scalarDGap_def]
    ring
  rw [hfun]
  convert (hy2.sub hma).add hmb using 1
  apply ContinuousLinearMap.ext
  rintro ⟨dx, dy⟩
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, scalarDGapGradLam_apply, scalarDGapGradEta_apply]
  field_simp [ha, hb]
  ring

/-- Directional evaluation of `fderiv ℝ (fun q ↦ scalarDGap a b q.1 q.2) p`. -/
theorem fderiv_scalarDGap_apply {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (p d : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ scalarDGap a b q.1 q.2) p d =
      scalarDGapGradLam a b p.1 p.2 * d.1 + scalarDGapGradEta a b p.1 p.2 * d.2 := by
  rw [(hasFDerivAt_scalarDGap ha hb p).fderiv]
  simp

/-- Partial derivative `∂_x δ^{ab}(x, y) = scalarDGapGradLam a b x y`. -/
theorem fderiv_scalarDGap_fst {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (x y : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ scalarDGap a b q.1 q.2) (x, y) (1, 0) =
      scalarDGapGradLam a b x y := by
  rw [fderiv_scalarDGap_apply ha hb (x, y) (1, 0)]
  ring

/-- Partial derivative `∂_y δ^{ab}(x, y) = scalarDGapGradEta a b x y`. -/
theorem fderiv_scalarDGap_snd {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (x y : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ scalarDGap a b q.1 q.2) (x, y) (0, 1) =
      scalarDGapGradEta a b x y := by
  rw [fderiv_scalarDGap_apply ha hb (x, y) (0, 1)]
  ring

private lemma lipschitzWith_smul_const {α E : Type*} [PseudoMetricSpace α]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {K : ℝ≥0} {g : α → ℝ}
    (hg : LipschitzWith K g) (v : E) :
    LipschitzWith (‖v‖₊ * K) (fun p ↦ g p • v) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
  calc dist (g p) (g q) * ‖v‖
      ≤ (K * dist p q) * ‖v‖ := mul_le_mul_of_nonneg_right (hg.dist_le_mul p q) (norm_nonneg v)
    _ = (‖v‖ * K) * dist p q := by ring

private lemma lipschitzWith_const_smul {α : Type*} [PseudoMetricSpace α]
    {K : ℝ≥0} {g : α → ℝ} (c : ℝ) (hg : LipschitzWith K g) :
    LipschitzWith (‖c‖₊ * K) (fun p ↦ c • g p) := by
  simpa only [smul_eq_mul, mul_comm] using lipschitzWith_smul_const hg c

private lemma lipschitzWith_max_linear (c : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun p : ℝ × ℝ ↦ max (0 : ℝ) (p.2 - c * p.1)) := by
  have hfst : LipschitzWith 1 (Prod.fst : ℝ × ℝ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun p q ↦ by
      rw [Prod.dist_eq, NNReal.coe_one, one_mul]
      exact le_max_left _ _
  have hsnd : LipschitzWith 1 (Prod.snd : ℝ × ℝ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun p q ↦ by
      rw [Prod.dist_eq, NNReal.coe_one, one_mul]
      exact le_max_right _ _
  have hlin : LipschitzWith (1 + ‖c‖₊) (fun p : ℝ × ℝ ↦ p.2 - c * p.1) := by
    have h1 : LipschitzWith (‖c‖₊ * 1) (fun p : ℝ × ℝ ↦ c • p.1) :=
      lipschitzWith_const_smul c hfst
    simpa [smul_eq_mul] using hsnd.sub h1
  refine ⟨1 + ‖c‖₊, ?_⟩
  have hcomp : LipschitzWith (1 * (1 + ‖c‖₊))
      ((fun t : ℝ ↦ max (0 : ℝ) t) ∘ fun p : ℝ × ℝ ↦ p.2 - c * p.1) :=
    lipschitzWith_max_zero.comp hlin
  simpa [Function.comp_def] using hcomp

/-- The Fréchet derivative of `(x, y) ↦ δ^{ab}(x, y)` is globally Lipschitz for `a, b ≠ 0`. -/
theorem exists_lipschitzWith_fderiv_scalarDGap {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ K : ℝ≥0, LipschitzWith K (fderiv ℝ (fun q : ℝ × ℝ ↦ scalarDGap a b q.1 q.2)) := by
  have hfderiv : fderiv ℝ (fun q : ℝ × ℝ ↦ scalarDGap a b q.1 q.2) = fun p : ℝ × ℝ ↦
      scalarDGapGradLam a b p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        scalarDGapGradEta a b p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    funext fun p ↦ (hasFDerivAt_scalarDGap ha hb p).fderiv
  obtain ⟨Ka, hKa⟩ := lipschitzWith_max_linear a
  obtain ⟨Kb, hKb⟩ := lipschitzWith_max_linear b
  have hLam : LipschitzWith (Ka + Kb) (fun p : ℝ × ℝ ↦ scalarDGapGradLam a b p.1 p.2) :=
    hKa.sub hKb
  have hsnd : LipschitzWith 1 (Prod.snd : ℝ × ℝ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun p q ↦ by
      rw [Prod.dist_eq, NNReal.coe_one, one_mul]
      exact le_max_right _ _
  have hy : LipschitzWith (‖(1 / a - 1 / b : ℝ)‖₊ * 1)
      (fun p : ℝ × ℝ ↦ (1 / a - 1 / b) • p.2) :=
    lipschitzWith_const_smul (1 / a - 1 / b) hsnd
  have hma : LipschitzWith (‖(1 / a : ℝ)‖₊ * Ka)
      (fun p : ℝ × ℝ ↦ (1 / a) • max (0 : ℝ) (p.2 - a * p.1)) :=
    lipschitzWith_const_smul (1 / a) hKa
  have hmb : LipschitzWith (‖(1 / b : ℝ)‖₊ * Kb)
      (fun p : ℝ × ℝ ↦ (1 / b) • max (0 : ℝ) (p.2 - b * p.1)) :=
    lipschitzWith_const_smul (1 / b) hKb
  have hEta : LipschitzWith
      (‖(1 / a - 1 / b : ℝ)‖₊ * 1 + ‖(1 / a : ℝ)‖₊ * Ka + ‖(1 / b : ℝ)‖₊ * Kb)
      (fun p : ℝ × ℝ ↦ scalarDGapGradEta a b p.1 p.2) := by
    simpa [scalarDGapGradEta_def, smul_eq_mul] using (hy.sub hma).add hmb
  have hLip := (lipschitzWith_smul_const hLam (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (lipschitzWith_smul_const hEta (ContinuousLinearMap.snd ℝ ℝ ℝ))
  rw [← hfderiv] at hLip
  exact ⟨_, hLip⟩

/-- The scalar D-gap function `(x, y) ↦ δ^{ab}(x, y)` is `LC^1` (with globally Lipschitz
gradient). -/
theorem isLC1_scalarDGap {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsLC1 (fun q : ℝ × ℝ ↦ scalarDGap a b q.1 q.2) := by
  obtain ⟨_, hLip⟩ := exists_lipschitzWith_fderiv_scalarDGap ha hb
  exact IsLC1.of_lipschitzWith
    (fun p ↦ (hasFDerivAt_scalarDGap ha hb p).differentiableAt) hLip

/-- Continuous linear map extracting `(λ_i, η_i)` from `(λ, η)`. -/
noncomputable def coordPairCLM {nLam : ℕ} (i : Fin nLam) :
    (EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam)) →L[ℝ] ℝ × ℝ :=
  ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ _ _))

@[simp] theorem coordPairCLM_apply {nLam : ℕ} (i : Fin nLam)
    (p : EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam)) :
    coordPairCLM i p = (p.1 i, p.2 i) := by
  unfold coordPairCLM; rfl

/-- Fréchet derivative of `(λ, η) ↦ φ^{ab}(λ, η)` as the sum of coordinate derivatives. -/
theorem hasFDerivAt_dGap {nLam : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (p : EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam)) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) ↦ dGap a b q.1 q.2)
      (∑ i : Fin nLam,
        (scalarDGapGradLam a b (p.1 i) (p.2 i) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          scalarDGapGradEta a b (p.1 i) (p.2 i) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (coordPairCLM i)) p := by
  have hfun : (fun q : EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) ↦
      dGap a b q.1 q.2) = fun q ↦ ∑ i : Fin nLam, scalarDGap a b (q.1 i) (q.2 i) := by
    ext q
    exact dGap_eq_sum_scalarDGap ha hb q.1 q.2
  rw [hfun]
  exact HasFDerivAt.fun_sum fun i _ ↦
    (hasFDerivAt_scalarDGap ha hb (coordPairCLM i p)).comp p (coordPairCLM i).hasFDerivAt

/-- Directional derivative of `(λ, η) ↦ φ^{ab}(λ, η)` along `(dλ, dη)`. -/
theorem fderiv_dGap_apply {nLam : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (p d : EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam)) :
    fderiv ℝ
        (fun q : EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) ↦ dGap a b q.1 q.2)
        p d =
      ∑ i : Fin nLam,
        (scalarDGapGradLam a b (p.1 i) (p.2 i) * d.1 i +
          scalarDGapGradEta a b (p.1 i) (p.2 i) * d.2 i) := by
  rw [(hasFDerivAt_dGap ha hb p).fderiv]
  simp

/-- Coordinate partial derivative
`∂_{λ_i} φ^{ab}(λ, η) = max(0, η_i - a λ_i) - max(0, η_i - b λ_i)`. -/
theorem fderiv_dGap_single_lam {nLam : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (lam eta : EuclideanSpace ℝ (Fin nLam)) (i : Fin nLam) :
    fderiv ℝ
        (fun q : EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) ↦ dGap a b q.1 q.2)
        (lam, eta) (EuclideanSpace.single i (1 : ℝ), 0) =
      max (0 : ℝ) (eta i - a * lam i) - max (0 : ℝ) (eta i - b * lam i) := by
  rw [fderiv_dGap_apply ha hb (lam, eta) (EuclideanSpace.single i (1 : ℝ), 0)]
  simp [EuclideanSpace.single]

/-- Coordinate partial derivative
`∂_{η_i} φ^{ab}(λ, η) = (1/a - 1/b) η_i - (1/a) max(0, η_i - a λ_i) + (1/b) max(0, η_i - b λ_i)`. -/
theorem fderiv_dGap_single_eta {nLam : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (lam eta : EuclideanSpace ℝ (Fin nLam)) (i : Fin nLam) :
    fderiv ℝ
        (fun q : EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) ↦ dGap a b q.1 q.2)
        (lam, eta) (0, EuclideanSpace.single i (1 : ℝ)) =
      (1 / a - 1 / b) * eta i - (1 / a) * max (0 : ℝ) (eta i - a * lam i) +
        (1 / b) * max (0 : ℝ) (eta i - b * lam i) := by
  rw [fderiv_dGap_apply ha hb (lam, eta) (0, EuclideanSpace.single i (1 : ℝ))]
  simp [EuclideanSpace.single]

/-- The Fréchet derivative of `(λ, η) ↦ φ^{ab}(λ, η)` is globally Lipschitz for `a, b ≠ 0`. -/
theorem exists_lipschitzWith_fderiv_dGap {nLam : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) ↦
        dGap a b p.1 p.2)) := by
  have hfun : (fun p : EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) ↦
      dGap a b p.1 p.2) =
      fun p ↦ ∑ i : Fin nLam,
        (fun q : ℝ × ℝ ↦ scalarDGap a b q.1 q.2) (coordPairCLM i p) := by
    ext p
    exact dGap_eq_sum_scalarDGap ha hb p.1 p.2
  obtain ⟨K, hK⟩ := exists_lipschitzWith_fderiv_scalarDGap ha hb
  have hfderiv : fderiv ℝ
      (fun p : EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) ↦ dGap a b p.1 p.2) =
      fun p ↦ ∑ i : Fin nLam,
        (fderiv ℝ (fun q : ℝ × ℝ ↦ scalarDGap a b q.1 q.2) (coordPairCLM i p)).comp
          (coordPairCLM i) := by
    ext p : 1
    rw [hfun, fderiv_fun_sum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (fderiv_comp p
        ((hasFDerivAt_scalarDGap ha hb (coordPairCLM i p)).differentiableAt)
        (coordPairCLM i).differentiableAt).trans (by rw [(coordPairCLM i).fderiv])
    · intro i _
      exact ((hasFDerivAt_scalarDGap ha hb (coordPairCLM i p)).differentiableAt).comp p
        (coordPairCLM i).differentiableAt
  rw [hfderiv]
  have hterm : ∀ i : Fin nLam, LipschitzWith (‖coordPairCLM i‖₊ * K * ‖coordPairCLM i‖₊) (fun p ↦
      (fderiv ℝ (fun q : ℝ × ℝ ↦ scalarDGap a b q.1 q.2) (coordPairCLM i p)).comp
        (coordPairCLM i)) := by
    intro i
    refine LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_
    have hdist : dist
        ((fderiv ℝ (fun q : ℝ × ℝ ↦ scalarDGap a b q.1 q.2) (coordPairCLM i p₁)).comp
          (coordPairCLM i))
        ((fderiv ℝ (fun q : ℝ × ℝ ↦ scalarDGap a b q.1 q.2) (coordPairCLM i p₂)).comp
          (coordPairCLM i)) ≤
        dist (fderiv ℝ (fun q : ℝ × ℝ ↦ scalarDGap a b q.1 q.2) (coordPairCLM i p₁))
          (fderiv ℝ (fun q : ℝ × ℝ ↦ scalarDGap a b q.1 q.2) (coordPairCLM i p₂)) *
          ‖coordPairCLM i‖ := by
      rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.sub_comp]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    have h1 := hK.dist_le_mul (coordPairCLM i p₁) (coordPairCLM i p₂)
    have h2 := (coordPairCLM i).lipschitzWith.dist_le_mul p₁ p₂
    calc dist _ _
        ≤ dist _ _ * ‖coordPairCLM i‖ := hdist
      _ ≤ (K * dist (coordPairCLM i p₁) (coordPairCLM i p₂)) * ‖coordPairCLM i‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ (K * (‖coordPairCLM i‖₊ * dist p₁ p₂)) * ‖coordPairCLM i‖ := by
          gcongr
      _ = ↑(‖coordPairCLM i‖₊ * K * ‖coordPairCLM i‖₊) * dist p₁ p₂ := by
          push_cast
          ring
  suffices hsum : ∀ s : Finset (Fin nLam),
      ∃ L : ℝ≥0, LipschitzWith L (fun p ↦ ∑ i ∈ s,
        (fderiv ℝ (fun q : ℝ × ℝ ↦ scalarDGap a b q.1 q.2) (coordPairCLM i p)).comp
          (coordPairCLM i)) from hsum Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨L, hL⟩ := ih
    exact ⟨_, by simpa only [Finset.sum_insert ha] using (hterm a).add hL⟩

/-- The D-gap function `(λ, η) ↦ φ^{ab}(λ, η)` is `LC^1` for all `a > 0, b > 0`. -/
theorem isLC1_dGap {nLam : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsLC1 (fun p : EuclideanSpace ℝ (Fin nLam) × EuclideanSpace ℝ (Fin nLam) ↦
      dGap a b p.1 p.2) := by
  obtain ⟨_, hLip⟩ := exists_lipschitzWith_fderiv_dGap (nLam := nLam) ha.ne' hb.ne'
  exact IsLC1.of_lipschitzWith
    (fun p ↦ (hasFDerivAt_dGap ha.ne' hb.ne' p).differentiableAt) hLip

end Differentiability

/-! ### 4. Piecewise Gradient Expansions and Multiplier Sign Regions -/

section PiecewiseGradients

/-- Branch 1 of eq. `(30)`: when `y ≥ b * x` and `y ≥ a * x`, `∂_x δ^{ab}(x, y) = (b - a) * x`. -/
theorem scalarDGapGradLam_of_ge_of_ge {a b x y : ℝ} (hb : b * x ≤ y) (ha : a * x ≤ y) :
    scalarDGapGradLam a b x y = (b - a) * x := by
  rw [scalarDGapGradLam_apply, max_eq_right (sub_nonneg.mpr ha), max_eq_right (sub_nonneg.mpr hb)]
  ring

/-- Branch 1 of eq. `(31)`: when `y ≥ b * x` and `y ≥ a * x`, `∂_y δ^{ab}(x, y) = 0`. -/
theorem scalarDGapGradEta_of_ge_of_ge {a b x y : ℝ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hb : b * x ≤ y) (ha : a * x ≤ y) :
    scalarDGapGradEta a b x y = 0 := by
  rw [scalarDGapGradEta_apply, max_eq_right (sub_nonneg.mpr ha), max_eq_right (sub_nonneg.mpr hb)]
  field_simp [ha0, hb0]
  ring

/-- Branch 2 of eq. `(30)`: when `y ≤ b * x` and `y ≥ a * x`, `∂_x δ^{ab}(x, y) = y - a * x`. -/
theorem scalarDGapGradLam_of_le_of_ge {a b x y : ℝ} (hb : y ≤ b * x) (ha : a * x ≤ y) :
    scalarDGapGradLam a b x y = y - a * x := by
  rw [scalarDGapGradLam_apply, max_eq_right (sub_nonneg.mpr ha), max_eq_left (sub_nonpos.mpr hb)]
  ring

/-- Branch 2 of eq. `(31)`: when `y ≤ b * x` and `y ≥ a * x`,
`∂_y δ^{ab}(x, y) = (b * x - y) / b`. -/
theorem scalarDGapGradEta_of_le_of_ge {a b x y : ℝ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hb : y ≤ b * x) (ha : a * x ≤ y) :
    scalarDGapGradEta a b x y = (b * x - y) / b := by
  rw [scalarDGapGradEta_apply, max_eq_right (sub_nonneg.mpr ha), max_eq_left (sub_nonpos.mpr hb)]
  field_simp [ha0, hb0]
  ring

/-- Branch 3 of eq. `(30)`: when `y ≤ b * x` and `y ≤ a * x`, `∂_x δ^{ab}(x, y) = 0`. -/
theorem scalarDGapGradLam_of_le_of_le {a b x y : ℝ} (hb : y ≤ b * x) (ha : y ≤ a * x) :
    scalarDGapGradLam a b x y = 0 := by
  rw [scalarDGapGradLam_apply, max_eq_left (sub_nonpos.mpr ha), max_eq_left (sub_nonpos.mpr hb),
    sub_self]

/-- Branch 3 of eq. `(31)`: when `y ≤ b * x` and `y ≤ a * x`,
`∂_y δ^{ab}(x, y) = (1 / a - 1 / b) * y`. -/
theorem scalarDGapGradEta_of_le_of_le {a b x y : ℝ} (hb : y ≤ b * x) (ha : y ≤ a * x) :
    scalarDGapGradEta a b x y = (1 / a - 1 / b) * y := by
  rw [scalarDGapGradEta_apply, max_eq_left (sub_nonpos.mpr ha), max_eq_left (sub_nonpos.mpr hb)]
  ring

/-- Branch 4 of eq. `(30)`: when `y ≥ b * x` and `y ≤ a * x`, `∂_x δ^{ab}(x, y) = b * x - y`. -/
theorem scalarDGapGradLam_of_ge_of_le {a b x y : ℝ} (hb : b * x ≤ y) (ha : y ≤ a * x) :
    scalarDGapGradLam a b x y = b * x - y := by
  rw [scalarDGapGradLam_apply, max_eq_left (sub_nonpos.mpr ha), max_eq_right (sub_nonneg.mpr hb)]
  ring

/-- Branch 4 of eq. `(31)`: when `y ≥ b * x` and `y ≤ a * x`,
`∂_y δ^{ab}(x, y) = (y - a * x) / a`. -/
theorem scalarDGapGradEta_of_ge_of_le {a b x y : ℝ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hb : b * x ≤ y) (ha : y ≤ a * x) :
    scalarDGapGradEta a b x y = (y - a * x) / a := by
  rw [scalarDGapGradEta_apply, max_eq_left (sub_nonpos.mpr ha), max_eq_right (sub_nonneg.mpr hb)]
  field_simp [ha0, hb0]
  ring

/-- For `0 < a < b`, the partial derivatives of `δ^{ab}` always satisfy
`∂_x δ^{ab}(x, y) * ∂_y δ^{ab}(x, y) ≥ 0`. -/
theorem scalarDGapGradLam_mul_gradEta_nonneg {a b x y : ℝ} (ha : 0 < a) (hab : a < b) :
    0 ≤ scalarDGapGradLam a b x y * scalarDGapGradEta a b x y := by
  have hb : 0 < b := lt_trans ha hab
  rcases le_or_gt (b * x) y with hby | hby <;> rcases le_or_gt (a * x) y with hay | hay
  · rw [scalarDGapGradEta_of_ge_of_ge ha.ne' hb.ne' hby hay, mul_zero]
  · rw [scalarDGapGradLam_of_ge_of_le hby hay.le,
      scalarDGapGradEta_of_ge_of_le ha.ne' hb.ne' hby hay.le]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hby)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hay.le) ha.le)
  · rw [scalarDGapGradLam_of_le_of_ge hby.le hay,
      scalarDGapGradEta_of_le_of_ge ha.ne' hb.ne' hby.le hay]
    exact mul_nonneg (sub_nonneg.mpr hay) (div_nonneg (sub_nonneg.mpr hby.le) hb.le)
  · rw [scalarDGapGradLam_of_le_of_le hby.le hay.le, zero_mul]

/-- Multiplier sign characterization (Figure 1, open wedge `a x < y < b x`): for `0 < a < b`
and `μ > 0`, both `v = -μ ∂_x δ^{ab}(x, y)` and `w = -μ ∂_y δ^{ab}(x, y)` are strictly negative
if and only if `y < b * x ∧ a * x < y`. -/
theorem neg_mul_scalarDGapGrad_lt_zero_iff {a b μ x y : ℝ} (ha : 0 < a) (hab : a < b)
    (hμ : 0 < μ) :
    -μ * scalarDGapGradLam a b x y < 0 ∧ -μ * scalarDGapGradEta a b x y < 0 ↔
      y < b * x ∧ a * x < y := by
  have hb : 0 < b := lt_trans ha hab
  constructor
  · rintro ⟨hv, hw⟩
    have hlam_pos : 0 < scalarDGapGradLam a b x y := by nlinarith
    have heta_pos : 0 < scalarDGapGradEta a b x y := by nlinarith
    rcases le_or_gt (b * x) y with hby | hby <;> rcases le_or_gt (a * x) y with hay | hay
    · rw [scalarDGapGradEta_of_ge_of_ge ha.ne' hb.ne' hby hay] at heta_pos
      exact absurd heta_pos (lt_irrefl 0)
    · rw [scalarDGapGradLam_of_ge_of_le hby hay.le] at hlam_pos
      linarith
    · refine ⟨hby, lt_of_le_of_ne hay ?_⟩
      intro heq
      rw [scalarDGapGradLam_of_le_of_ge hby.le hay, heq, sub_self] at hlam_pos
      exact lt_irrefl 0 hlam_pos
    · rw [scalarDGapGradLam_of_le_of_le hby.le hay.le] at hlam_pos
      exact absurd hlam_pos (lt_irrefl 0)
  · rintro ⟨hby, hay⟩
    rw [scalarDGapGradLam_of_le_of_ge hby.le hay.le,
      scalarDGapGradEta_of_le_of_ge ha.ne' hb.ne' hby.le hay.le]
    refine ⟨by nlinarith, ?_⟩
    have hdiv : 0 < (b * x - y) / b := div_pos (sub_pos.mpr hby) hb
    nlinarith

/-- Multiplier sign characterization (Figure 1, open wedge `b x < y < a x`): for `0 < a < b`
and `μ > 0`, both `v = -μ ∂_x δ^{ab}(x, y)` and `w = -μ ∂_y δ^{ab}(x, y)` are strictly positive
if and only if `b * x < y ∧ y < a * x`. -/
theorem neg_mul_scalarDGapGrad_pos_iff {a b μ x y : ℝ} (ha : 0 < a) (hab : a < b)
    (hμ : 0 < μ) :
    0 < -μ * scalarDGapGradLam a b x y ∧ 0 < -μ * scalarDGapGradEta a b x y ↔
      b * x < y ∧ y < a * x := by
  have hb : 0 < b := lt_trans ha hab
  constructor
  · rintro ⟨hv, hw⟩
    have hlam_neg : scalarDGapGradLam a b x y < 0 := by nlinarith
    have heta_neg : scalarDGapGradEta a b x y < 0 := by nlinarith
    rcases le_or_gt (b * x) y with hby | hby <;> rcases le_or_gt (a * x) y with hay | hay
    · rw [scalarDGapGradEta_of_ge_of_ge ha.ne' hb.ne' hby hay] at heta_neg
      exact absurd heta_neg (lt_irrefl 0)
    · refine ⟨lt_of_le_of_ne hby ?_, hay⟩
      intro heq
      rw [scalarDGapGradLam_of_ge_of_le hby hay.le, heq, sub_self] at hlam_neg
      exact lt_irrefl 0 hlam_neg
    · rw [scalarDGapGradLam_of_le_of_ge hby.le hay] at hlam_neg
      linarith
    · rw [scalarDGapGradLam_of_le_of_le hby.le hay.le] at hlam_neg
      exact absurd hlam_neg (lt_irrefl 0)
  · rintro ⟨hby, hay⟩
    rw [scalarDGapGradLam_of_ge_of_le hby.le hay.le,
      scalarDGapGradEta_of_ge_of_le ha.ne' hb.ne' hby.le hay.le]
    refine ⟨by nlinarith, ?_⟩
    have hdiv : (y - a * x) / a < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hay) ha
    nlinarith

/-- In the upper region `y > b * x ∧ y > a * x`, the `η`-multiplier `w = -μ ∂_y δ^{ab}(x, y)`
vanishes identically. -/
theorem neg_mul_scalarDGapGradEta_eq_zero_of_gt {a b μ x y : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b * x < y) (hax : a * x < y) :
    -μ * scalarDGapGradEta a b x y = 0 := by
  have hb0 : b ≠ 0 := (lt_trans ha hab).ne'
  rw [scalarDGapGradEta_of_ge_of_ge ha.ne' hb0 hb.le hax.le, mul_zero]

/-- In the lower region `y < b * x ∧ y < a * x`, the `λ`-multiplier `v = -μ ∂_x δ^{ab}(x, y)`
vanishes identically. -/
theorem neg_mul_scalarDGapGradLam_eq_zero_of_lt {a b μ x y : ℝ}
    (hb : y < b * x) (ha : y < a * x) :
    -μ * scalarDGapGradLam a b x y = 0 := by
  rw [scalarDGapGradLam_of_le_of_le hb.le ha.le, mul_zero]

end PiecewiseGradients

end Papers.arxiv_2503_05181

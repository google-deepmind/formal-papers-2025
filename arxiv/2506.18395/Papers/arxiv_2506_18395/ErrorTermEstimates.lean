module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Ziwei, Zheng Zhiyong, "The second
   moment of Ramanujan sums", arXiv:2506.18395, https://arxiv.org/abs/2506.18395. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18395.TermEstimates

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Contour-Shift Estimates for Error Terms `C₄` and `R`

This module formalizes the remaining error-term bounds in Subsection 3.4 of Hong and Zheng's paper
*The second moment of Ramanujan sums* (`arXiv:2506.18395v3`): the conditional upper bounds
`O(y^{ε₀} x^{3 - ε₀})` and `O(y^{-1/2 + ε₀} x^{7/2 - ε₀})` for `termC4` and the conditional upper
bound `O(y^{3/4} x^{1 + ε₀})` for the triple-integral remainder `termR` at `c₃' = 3 / 4` under
`RiemannHypothesis`.

## Main declarations

- `Papers.arxiv_2506_18395.termC4_estimate_v3_of_rh`: conditional upper bound
  `‖termC4 W x y c₁ c₂‖ ≤ C * y^{ε₀} * x^{3 - ε₀}` under `RiemannHypothesis` for `0 < ε₀` and
  `1 < c₁, c₂ < 3 / 2 - ε₀ / 2`, matching eq. `\eqref{C4}` via the contour `c' = 3 / 2 - ε₀ / 2`.
- `Papers.arxiv_2506_18395.termC4_estimate_of_rh`: stronger conditional upper bound
  `‖termC4 W x y c₁ c₂‖ ≤ C * y^{-1/2 + ε₀} * x^{7/2 - ε₀}` under `RiemannHypothesis` for
  `0 < ε₀`, `1 < c₁, c₂ < 7 / 4 - ε₀ / 2`, and `c₁ + c₂ < 3`.
- `Papers.arxiv_2506_18395.termR_estimate_of_rh`: conditional upper bound
  `‖termR W x y c₁ c₂ (3 / 4)‖ ≤ C * y^{3/4} * x^{1 + ε₀}` under `RiemannHypothesis` for
  `0 < ε₀ ≤ 1 / 4`, `1 < c₁`, `1 < c₂`, and `c₁ + c₂ < 9 / 4`, proved by Fubini reordering to
  pull `s₃` outside and contour-shifting `(s₁, s₂)` down to `Re s₁ = Re s₂ = 1 / 2 + ε₀ / 2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.18395v3`), Subsection 3.4
(`Error terms`), eqs. `\eqref{C4}` (eq. (3.7), lines 397-400) and `\eqref{R}` (eq. (3.8),
lines 413-416).

## Scope notes

- `termC4_estimate_v3_of_rh` proves the exact compiled `arXiv:2506.18395v3` bound
  `O(y^{ε₀} x^{3 - ε₀})` (`main.tex:397-400`, eq. `\eqref{C4}`, shifting to
  `c' = 3 / 2 - ε₀ / 2`), while `termC4_estimate_of_rh` proves the strictly stronger
  `O(y^{-1/2 + ε₀} x^{7/2 - ε₀})` bound (matching `arXiv:2506.18395v2` by shifting further
  to `c' = 7 / 4 - ε₀ / 2`, justified by entireness of `mellinW W`).
-/

public section

open Complex Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2506_18395

/-! ### Elementary growth-combination helpers -/

section Helpers

private lemma rpow_one_add_abs_add_le {A : ℝ} (hA : 0 ≤ A) (a b : ℝ) :
    (1 + |a + b|) ^ A ≤ (1 + |a|) ^ A * (1 + |b|) ^ A := by
  rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 + |a|) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (one_add_abs_add_le a b) hA

private lemma rpow_one_add_abs_two_mul_add_le {A : ℝ} (hA : 0 ≤ A) (t u v : ℝ) :
    (1 + |2 * t + (u + v)|) ^ A ≤
      2 ^ A * (1 + |u|) ^ A * (1 + |v|) ^ A * (1 + |t|) ^ A := by
  have h2t : 1 + |2 * t| ≤ 2 * (1 + |t|) := by rw [abs_mul, abs_of_pos zero_lt_two]; linarith
  have h1 : 1 + |2 * t + (u + v)| ≤ (1 + |t|) * (2 * ((1 + |u|) * (1 + |v|))) :=
    (one_add_abs_add_le _ _).trans
      ((mul_le_mul h2t (one_add_abs_add_le u v) (by positivity) (by positivity)).trans_eq
        (by ring))
  have h := Real.rpow_le_rpow (by positivity) h1 hA
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)] at h
  exact h.trans_eq (by ring)

private lemma rpow_add2 {x : ℝ} (hx : 0 < x) (a b : ℝ) : x ^ a * x ^ b = x ^ (a + b) :=
  (Real.rpow_add hx a b).symm

private lemma rpow_add3 {x : ℝ} (hx : 0 < x) (a b c : ℝ) :
    x ^ a * x ^ b * x ^ c = x ^ (a + b + c) := by
  rw [Real.rpow_add hx, Real.rpow_add hx]

private lemma rpow_add4 {x : ℝ} (hx : 0 < x) (a b c d : ℝ) :
    x ^ a * x ^ b * x ^ c * x ^ d = x ^ (a + b + c + d) := by
  rw [Real.rpow_add hx, Real.rpow_add hx, Real.rpow_add hx]

private lemma rpow_add5 {x : ℝ} (hx : 0 < x) (a b c d e : ℝ) :
    x ^ a * x ^ b * x ^ c * x ^ d * x ^ e = x ^ (a + b + c + d + e) := by
  rw [Real.rpow_add hx, Real.rpow_add hx, Real.rpow_add hx, Real.rpow_add hx]

private lemma norm_cpow_ofReal_le_max {x a b σ t : ℝ} (hx : 0 < x) (hσ : σ ∈ Set.Icc a b) :
    ‖(x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ max (x ^ a) (x ^ b) := by
  have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hre]
  rcases le_or_gt 1 x with hx1 | hx1
  · exact (Real.rpow_le_rpow_of_exponent_le hx1 hσ.2).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le hσ.1).trans (le_max_left _ _)

private lemma continuous_riemannZeta_of_re_ne_one {α : Type*} [TopologicalSpace α] {f : α → ℂ}
    (hf : Continuous f) (hne : ∀ p : α, (f p).re ≠ 1) : Continuous fun p ↦ riemannZeta (f p) :=
  continuous_iff_continuousAt.mpr fun p ↦
    (differentiableAt_riemannZeta (fun h ↦ hne p (by rw [h]; simp))).continuousAt.comp
      hf.continuousAt

private lemma exists_line_decay_const {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) (c A : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, (1 + |t|) ^ A * ‖mellinW W ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M := by
  obtain ⟨M, hM, hm⟩ := exists_decay_sq_of_mellin_poly hW_diff hW_supp hW_pos (le_refl c) A
  refine ⟨M, hM, fun t ↦ ?_⟩
  have h1 := hm c ⟨le_rfl, le_rfl⟩ t
  have hden : (1 : ℝ) ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
  exact h1.trans (div_le_self hM.le hden)

end Helpers

/-! ### Subsection 3.4 (part 2): Upper bound for `termC4` -/

section TermC4Estimates

private noncomputable def termC4Kernel (W : ℝ → ℝ) (x y : ℝ) (s₁ s₂ : ℂ) : ℂ :=
  riemannZeta (3 - s₁ - s₂) * riemannZeta (2 - s₁) * riemannZeta (2 - s₂) *
    invRiemannZetaAnalytic (4 - (s₁ + s₂)) * (riemannZeta s₁)⁻¹ * (riemannZeta s₂)⁻¹ *
    (y : ℂ) ^ (3 - s₂ - s₁) * (x : ℂ) ^ (s₁ + s₂) *
    mellinW W (3 - s₁ - s₂) * mellinW W s₁ * mellinW W s₂

private lemma termC4Kernel_continuous_of_lines (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {x y σ₁ σ₂ : ℝ} (hx : 0 < x) (hy : 0 < y) (hσ₁ : 1 < σ₁) (hσ₂ : 1 < σ₂)
    (hσ_hi : σ₁ + σ₂ < 7 / 2) :
    Continuous fun p : ℝ × ℝ ↦
      termC4Kernel W x y ((σ₁ : ℂ) + (p.1 : ℂ) * Complex.I)
        ((σ₂ : ℂ) + (p.2 : ℂ) * Complex.I) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have c1 := continuous_riemannZeta_of_re_ne_one (f := fun p : ℝ × ℝ ↦
    3 - ((σ₁ : ℂ) + (p.1 : ℂ) * Complex.I) - ((σ₂ : ℂ) + (p.2 : ℂ) * Complex.I))
    (by fun_prop) (fun _ ↦ by simp; linarith)
  have c2 := continuous_riemannZeta_of_re_ne_one (f := fun p : ℝ × ℝ ↦
    2 - ((σ₁ : ℂ) + (p.1 : ℂ) * Complex.I)) (by fun_prop) (fun _ ↦ by simp; linarith)
  have c3 := continuous_riemannZeta_of_re_ne_one (f := fun p : ℝ × ℝ ↦
    2 - ((σ₂ : ℂ) + (p.2 : ℂ) * Complex.I)) (by fun_prop) (fun _ ↦ by simp; linarith)
  have c4 := continuous_invRiemannZetaAnalytic_of_rh hRH (f := fun p : ℝ × ℝ ↦
    4 - (((σ₁ : ℂ) + (p.1 : ℂ) * Complex.I) + ((σ₂ : ℂ) + (p.2 : ℂ) * Complex.I)))
    (by fun_prop) (fun _ ↦ by simp; linarith)
  have c5 := (continuous_riemannZeta_of_re_ne_one (f := fun p : ℝ × ℝ ↦
    (σ₁ : ℂ) + (p.1 : ℂ) * Complex.I) (by fun_prop) (fun _ ↦ by simp; linarith)).inv₀
    (fun _ ↦ riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ₁))
  have c6 := (continuous_riemannZeta_of_re_ne_one (f := fun p : ℝ × ℝ ↦
    (σ₂ : ℂ) + (p.2 : ℂ) * Complex.I) (by fun_prop) (fun _ ↦ by simp; linarith)).inv₀
    (fun _ ↦ riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ₂))
  have cy := Continuous.const_cpow (b := (y : ℂ)) (f := fun p : ℝ × ℝ ↦
    3 - ((σ₂ : ℂ) + (p.2 : ℂ) * Complex.I) - ((σ₁ : ℂ) + (p.1 : ℂ) * Complex.I))
    (by fun_prop) (Or.inl hy0)
  have cx := Continuous.const_cpow (b := (x : ℂ)) (f := fun p : ℝ × ℝ ↦
    ((σ₁ : ℂ) + (p.1 : ℂ) * Complex.I) + ((σ₂ : ℂ) + (p.2 : ℂ) * Complex.I))
    (by fun_prop) (Or.inl hx0)
  have cm_mid := continuous_mellinW_of hW_diff hW_supp hW_pos (f := fun p : ℝ × ℝ ↦
    3 - ((σ₁ : ℂ) + (p.1 : ℂ) * Complex.I) - ((σ₂ : ℂ) + (p.2 : ℂ) * Complex.I)) (by fun_prop)
  have cm1 := continuous_mellinW_of hW_diff hW_supp hW_pos (f := fun p : ℝ × ℝ ↦
    (σ₁ : ℂ) + (p.1 : ℂ) * Complex.I) (by fun_prop)
  have cm2 := continuous_mellinW_of hW_diff hW_supp hW_pos (f := fun p : ℝ × ℝ ↦
    (σ₂ : ℂ) + (p.2 : ℂ) * Complex.I) (by fun_prop)
  exact (((((((((c1.mul c2).mul c3).mul c4).mul c5).mul c6).mul cy).mul cx).mul cm_mid).mul
    cm1).mul cm2

private lemma termC4Kernel_strip_bound_to (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {c₁ c₂ c' : ℝ} (hc' : c' < 7 / 4) (hc₁ : 1 < c₁) (hc₁_hi : c₁ < c') (hc₂ : 1 < c₂)
    (hc₂_hi : c₂ < c') :
    ∃ K A₁ A₂ : ℝ, 0 < K ∧ 0 ≤ A₁ ∧ 0 ≤ A₂ ∧
      ∀ {x y σ₁ σ₂ : ℝ}, 0 < x → 0 < y → σ₁ ∈ Set.Icc c₁ c' → σ₂ ∈ Set.Icc c₂ c' →
        ∀ t₁ t₂ : ℝ,
          ‖termC4Kernel W x y ((σ₁ : ℂ) + (t₁ : ℂ) * Complex.I)
              ((σ₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
            K * y ^ (3 - σ₂ - σ₁) * x ^ (σ₁ + σ₂) *
              ((1 + |t₁|) ^ A₁ * ‖mellinW W ((σ₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
              ((1 + |t₂|) ^ A₂ * ‖mellinW W ((σ₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖) := by
  obtain ⟨Cz1, Az1, hCz1, hAz1, hζ1⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
    (a := 3 - 2 * c') (b := 3 - c₁ - c₂) (fun h ↦ by linarith [h.2])
  obtain ⟨Cz2, Az2, hCz2, _, hζ2⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
    (a := 2 - c') (b := 2 - c₁) (fun h ↦ by linarith [h.2])
  obtain ⟨Cz3, Az3, hCz3, _, hζ3⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
    (a := 2 - c') (b := 2 - c₂) (fun h ↦ by linarith [h.2])
  obtain ⟨Cinv0, Ainv0, hCinv0, hAinv0, hζinv0⟩ :=
    exists_norm_invRiemannZetaAnalytic_le_of_rh_ge hRH (σ₀ := 4 - 2 * c') (by linarith)
  obtain ⟨Cinv1, _, hζinv1⟩ := exists_inv_norm_riemannZeta_le_of_one_lt hc₁
  obtain ⟨Cinv2, _, hζinv2⟩ := exists_inv_norm_riemannZeta_le_of_one_lt hc₂
  obtain ⟨Cm, _, hm_mid⟩ := mellinW_vertical_decay hW_diff hW_supp hW_pos
    (a := 3 - 2 * c') (b := 3 - c₁ - c₂) (by linarith [hc₁_hi, hc₂_hi]) 0
  let K : ℝ := Cz1 * Cz2 * Cz3 * Cinv0 * Cinv1 * Cinv2 * Cm
  let A₁ : ℝ := Az1 + Az2 + Ainv0
  let A₂ : ℝ := Az1 + Az3 + Ainv0
  refine ⟨K, A₁, A₂, by positivity, by positivity, by positivity,
    fun {x y σ₁ σ₂} hx hy hσ₁ hσ₂ t₁ t₂ ↦ ?_⟩
  set s₁ : ℂ := (σ₁ : ℂ) + (t₁ : ℂ) * Complex.I; set s₂ : ℂ := (σ₂ : ℂ) + (t₂ : ℂ) * Complex.I
  have hb1 : ‖riemannZeta (3 - s₁ - s₂)‖ ≤ Cz1 * (1 + |t₁|) ^ Az1 * (1 + |t₂|) ^ Az1 := by
    have h := hζ1 (3 - s₁ - s₂) (by simp [s₁, s₂]; linarith [hσ₁.2, hσ₂.2])
      (by simp [s₁, s₂]; linarith [hσ₁.1, hσ₂.1])
    rw [show (3 - s₁ - s₂).im = -(t₁ + t₂) by simp [s₁, s₂]; ring, abs_neg] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_add_le hAz1 t₁ t₂)
      hCz1.le).trans_eq ?_)
    ring
  have hb2 : ‖riemannZeta (2 - s₁)‖ ≤ Cz2 * (1 + |t₁|) ^ Az2 := by
    simpa [s₁] using hζ2 (2 - s₁) (by simp [s₁]; linarith [hσ₁.2]) (by simp [s₁]; linarith [hσ₁.1])
  have hb3 : ‖riemannZeta (2 - s₂)‖ ≤ Cz3 * (1 + |t₂|) ^ Az3 := by
    simpa [s₂] using hζ3 (2 - s₂) (by simp [s₂]; linarith [hσ₂.2]) (by simp [s₂]; linarith [hσ₂.1])
  have hb4 : ‖invRiemannZetaAnalytic (4 - (s₁ + s₂))‖ ≤
      Cinv0 * (1 + |t₁|) ^ Ainv0 * (1 + |t₂|) ^ Ainv0 := by
    have h := hζinv0 (4 - (s₁ + s₂)) (by simp [s₁, s₂]; linarith [hσ₁.2, hσ₂.2])
    rw [show (4 - (s₁ + s₂)).im = -(t₁ + t₂) by simp [s₁, s₂], abs_neg] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_add_le hAinv0 t₁ t₂)
      hCinv0.le).trans_eq ?_)
    ring
  have hb5 : ‖(riemannZeta s₁)⁻¹‖ ≤ Cinv1 := by
    simpa [norm_inv] using hζinv1 s₁ (by simpa [s₁] using hσ₁.1)
  have hb6 : ‖(riemannZeta s₂)⁻¹‖ ≤ Cinv2 := by
    simpa [norm_inv] using hζinv2 s₂ (by simpa [s₂] using hσ₂.1)
  have hy_eq : ‖(y : ℂ) ^ (3 - s₂ - s₁)‖ = y ^ (3 - σ₂ - σ₁) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp [s₁, s₂]
  have hx_eq : ‖(x : ℂ) ^ (s₁ + s₂)‖ = x ^ (σ₁ + σ₂) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp [s₁, s₂]
  have hbm : ‖mellinW W (3 - s₁ - s₂)‖ ≤ Cm := by
    have heq : 3 - s₁ - s₂ = ((3 - σ₁ - σ₂ : ℝ) : ℂ) + ((-(t₁ + t₂) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [s₁, s₂]
      · simp [s₁, s₂]; ring
    rw [heq]
    simpa using hm_mid (3 - σ₁ - σ₂) ⟨by linarith [hσ₁.2, hσ₂.2], by linarith [hσ₁.1, hσ₂.1]⟩
      (-(t₁ + t₂))
  have p1 := rpow_add3 (by positivity : 0 < 1 + |t₁|) Az1 Az2 Ainv0
  have p2 := rpow_add3 (by positivity : 0 < 1 + |t₂|) Az1 Az3 Ainv0
  simp only [termC4Kernel, norm_mul, hy_eq, hx_eq]
  calc ‖riemannZeta (3 - s₁ - s₂)‖ * ‖riemannZeta (2 - s₁)‖ * ‖riemannZeta (2 - s₂)‖ *
        ‖invRiemannZetaAnalytic (4 - (s₁ + s₂))‖ * ‖(riemannZeta s₁)⁻¹‖ *
        ‖(riemannZeta s₂)⁻¹‖ * y ^ (3 - σ₂ - σ₁) * x ^ (σ₁ + σ₂) *
        ‖mellinW W (3 - s₁ - s₂)‖ * ‖mellinW W s₁‖ * ‖mellinW W s₂‖
      ≤ (Cz1 * (1 + |t₁|) ^ Az1 * (1 + |t₂|) ^ Az1) * (Cz2 * (1 + |t₁|) ^ Az2) *
          (Cz3 * (1 + |t₂|) ^ Az3) * (Cinv0 * (1 + |t₁|) ^ Ainv0 * (1 + |t₂|) ^ Ainv0) *
          Cinv1 * Cinv2 * y ^ (3 - σ₂ - σ₁) * x ^ (σ₁ + σ₂) * Cm *
          ‖mellinW W s₁‖ * ‖mellinW W s₂‖ := by gcongr
    _ = K * y ^ (3 - σ₂ - σ₁) * x ^ (σ₁ + σ₂) * ((1 + |t₁|) ^ A₁ * ‖mellinW W s₁‖) *
          ((1 + |t₂|) ^ A₂ * ‖mellinW W s₂‖) := by
        dsimp only [K, A₁, A₂]; rw [← p1, ← p2]; ring

private lemma termC4_estimate_to_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {c₁ c₂ c' : ℝ} (hc' : c' < 7 / 4) (hc₁ : 1 < c₁) (hc₁_hi : c₁ < c') (hc₂ : 1 < c₂)
    (hc₂_hi : c₂ < c') (hsum : c₁ + c₂ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ‖termC4 W x y c₁ c₂‖ ≤ C * y ^ (3 - 2 * c') * x ^ (2 * c') := by
  obtain ⟨K, A₁, A₂, hK, _, _, hbd⟩ := termC4Kernel_strip_bound_to hRH hW_diff hW_supp hW_pos
    hc' hc₁ hc₁_hi hc₂ hc₂_hi
  let I₁ := ∫ t₁ : ℝ, (1 + |t₁|) ^ A₁ * ‖mellinW W ((c' : ℂ) + (t₁ : ℂ) * Complex.I)‖
  let I₂ := ∫ t₂ : ℝ, (1 + |t₂|) ^ A₂ * ‖mellinW W ((c' : ℂ) + (t₂ : ℂ) * Complex.I)‖
  let C : ℝ := (2 * Real.pi)⁻¹ ^ 2 * K * I₂ * I₁ + 1
  have _hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ by positivity
  have _hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ by positivity
  refine ⟨C, by positivity, fun x y hx hy ↦ ?_⟩
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hcongr : termC4 W x y c₁ c₂ = doubleVerticalIntegral (termC4Kernel W x y) c₁ c₂ := by
    rw [termC4_def]
    refine doubleVerticalIntegral_congr_of_re fun s₁ s₂ hs₁ hs₂ ↦ ?_
    have hne : 4 - (s₁ + s₂) ≠ 1 := fun h1 ↦ by
      have := congrArg Complex.re h1; simp [hs₁, hs₂] at this; linarith
    simp only [termC4Kernel, div_eq_mul_inv, mul_inv, invRiemannZetaAnalytic_eq_inv hne]; ring
  obtain ⟨Cm2, _, hm2⟩ := exists_decay_sq_of_mellin_poly hW_diff hW_supp hW_pos
    (show c₂ ≤ c' from hc₂_hi.le) A₂
  obtain ⟨Cm1, _, hm1⟩ := exists_decay_sq_of_mellin_poly hW_diff hW_supp hW_pos
    (show c₁ ≤ c' from hc₁_hi.le) A₁
  have hshift_s2 : ∀ s₁ : ℂ, s₁.re = c₁ →
      verticalIntegral (fun s₂ ↦ termC4Kernel W x y s₁ s₂) c₂ =
        verticalIntegral (fun s₂ ↦ termC4Kernel W x y s₁ s₂) c' := by
    intro s₁ hs₁
    have hdiff : DifferentiableOn ℂ (fun s₂ ↦ termC4Kernel W x y s₁ s₂)
        (Complex.re ⁻¹' Set.Icc c₂ c') := by
      intro s₂ hs₂
      change s₂.re ∈ Set.Icc c₂ c' at hs₂
      have d1 : DifferentiableAt ℂ (fun z ↦ riemannZeta ((3 - s₁) - z)) s₂ :=
        (differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp [hs₁] at this; linarith [hs₂.1]).comp s₂
          ((differentiableAt_const _).sub differentiableAt_id)
      have d2 : DifferentiableAt ℂ (fun z ↦ riemannZeta (2 - z)) s₂ :=
        (differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith [hs₂.1]).comp s₂
          ((differentiableAt_const 2).sub differentiableAt_id)
      have d3 : DifferentiableAt ℂ (fun z ↦ invRiemannZetaAnalytic ((4 - s₁) - z)) s₂ :=
        (differentiableOn_invRiemannZetaAnalytic_of_rh hRH).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (by simp [hs₁]; linarith [hs₂.2, hc₁_hi, hc'])) |>.comp s₂
          ((differentiableAt_const _).sub differentiableAt_id)
      have d4 : DifferentiableAt ℂ (fun z ↦ (riemannZeta z)⁻¹) s₂ :=
        (differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith [hs₂.1]).inv
          (riemannZeta_ne_zero_of_one_lt_re (lt_of_lt_of_le hc₂ hs₂.1))
      have dy : DifferentiableAt ℂ (fun z ↦ (y : ℂ) ^ ((3 - s₁) - z)) s₂ :=
        ((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hy0)
      have dx : DifferentiableAt ℂ (fun z ↦ (x : ℂ) ^ (s₁ + z)) s₂ :=
        (differentiableAt_id.const_add s₁).const_cpow (Or.inl hx0)
      have dm_mid : DifferentiableAt ℂ (fun z ↦ mellinW W ((3 - s₁) - z)) s₂ :=
        (differentiable_mellinW hW_diff hW_supp hW_pos).differentiableAt.comp s₂
          ((differentiableAt_const _).sub differentiableAt_id)
      have dm2 := differentiable_mellinW hW_diff hW_supp hW_pos s₂
      have hrew : (fun z ↦ termC4Kernel W x y s₁ z) = fun z ↦
          riemannZeta ((3 - s₁) - z) * riemannZeta (2 - s₁) * riemannZeta (2 - z) *
            invRiemannZetaAnalytic ((4 - s₁) - z) * (riemannZeta s₁)⁻¹ * (riemannZeta z)⁻¹ *
            (y : ℂ) ^ ((3 - s₁) - z) * (x : ℂ) ^ (s₁ + z) *
            mellinW W ((3 - s₁) - z) * mellinW W s₁ * mellinW W z := by
        ext z; simp only [termC4Kernel, sub_add_eq_sub_sub, show 3 - z - s₁ = 3 - s₁ - z by ring]
      rw [hrew]
      exact ((((((((((d1.mul (differentiableAt_const _)).mul d2).mul d3).mul
        (differentiableAt_const _)).mul d4).mul dy).mul dx).mul dm_mid).mul
        (differentiableAt_const _)).mul dm2).differentiableWithinAt
    let B₂ : ℝ := K * max (y ^ (3 - c' - c₁)) (y ^ (3 - c₂ - c₁)) *
      max (x ^ (c₁ + c₂)) (x ^ (c₁ + c')) *
      ((1 + |s₁.im|) ^ A₁ * ‖mellinW W s₁‖) * Cm2 + 1
    refine (verticalIntegral_shift_no_pole hc₂_hi hdiff
      ⟨B₂, 0, by positivity, fun σ t hσ _ ↦ ?_⟩).2.2.symm
    have hs₁_eq : s₁ = (c₁ : ℂ) + (s₁.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hs₁]
    have h1 := hbd hx hy ⟨le_rfl, hc₁_hi.le⟩ hσ s₁.im t
    rw [← hs₁_eq] at h1
    have hy_le : y ^ (3 - σ - c₁) ≤ max (y ^ (3 - c' - c₁)) (y ^ (3 - c₂ - c₁)) := by
      have heq : y ^ (3 - σ - c₁) =
          ‖(y : ℂ) ^ (((3 - σ - c₁ : ℝ) : ℂ) + (0 : ℝ) * Complex.I)‖ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp
      rw [heq]
      exact norm_cpow_ofReal_le_max hy ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    have hx_le : x ^ (c₁ + σ) ≤ max (x ^ (c₁ + c₂)) (x ^ (c₁ + c')) := by
      have heq : x ^ (c₁ + σ) = ‖(x : ℂ) ^ (((c₁ + σ : ℝ) : ℂ) + (0 : ℝ) * Complex.I)‖ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
      rw [heq]
      exact norm_cpow_ofReal_le_max hx ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hm_le := hm2 σ hσ t
    calc ‖termC4Kernel W x y s₁ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ K * y ^ (3 - σ - c₁) * x ^ (c₁ + σ) *
            ((1 + |s₁.im|) ^ A₁ * ‖mellinW W s₁‖) *
            ((1 + |t|) ^ A₂ * ‖mellinW W ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := h1
      _ ≤ K * max (y ^ (3 - c' - c₁)) (y ^ (3 - c₂ - c₁)) *
            max (x ^ (c₁ + c₂)) (x ^ (c₁ + c')) *
            ((1 + |s₁.im|) ^ A₁ * ‖mellinW W s₁‖) * (Cm2 / (1 + t ^ 2)) := by gcongr
      _ ≤ B₂ / (1 + t ^ 2) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by dsimp only [B₂]; linarith)
            (by positivity)
  have hcont_c₁c' : Continuous fun p : ℝ × ℝ ↦
      termC4Kernel W x y ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) ((c' : ℂ) + (p.2 : ℂ) * Complex.I) :=
    termC4Kernel_continuous_of_lines hRH hW_diff hW_supp hW_pos hx hy hc₁ (hc₂.trans hc₂_hi)
      (by linarith [hc₁_hi, hc'])
  have hbd_c₁c' : ∃ M B₁ B₂ : ℝ, 0 ≤ M ∧ ∀ t₁ t₂ : ℝ,
      ‖termC4Kernel W x y ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) ((c' : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        M * ((1 + |t₁|) ^ B₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
          ((1 + |t₂|) ^ B₂ * ‖mellinW W ((c' : ℂ) + (t₂ : ℂ) * Complex.I)‖) :=
    ⟨K * y ^ (3 - c' - c₁) * x ^ (c₁ + c'), A₁, A₂, by positivity,
      fun t₁ t₂ ↦ hbd hx hy ⟨le_rfl, hc₁_hi.le⟩ ⟨hc₂_hi.le, le_rfl⟩ t₁ t₂⟩
  have hswap := doubleVerticalIntegral_swap
    (integrable_prod_of_continuous_of_mellin_bound hW_diff hW_supp hW_pos hcont_c₁c' hbd_c₁c')
  change doubleVerticalIntegral (termC4Kernel W x y) c₁ c' = _ at hswap
  have hshift_s1 : ∀ s₂ : ℂ, s₂.re = c' →
      verticalIntegral (fun s₁ ↦ termC4Kernel W x y s₁ s₂) c₁ =
        verticalIntegral (fun s₁ ↦ termC4Kernel W x y s₁ s₂) c' := by
    intro s₂ hs₂
    have hdiff : DifferentiableOn ℂ (fun s₁ ↦ termC4Kernel W x y s₁ s₂)
        (Complex.re ⁻¹' Set.Icc c₁ c') := by
      intro s₁ hs₁
      change s₁.re ∈ Set.Icc c₁ c' at hs₁
      have d1 : DifferentiableAt ℂ (fun z ↦ riemannZeta ((3 - s₂) - z)) s₁ :=
        (differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp [hs₂] at this
          linarith [hs₁.1, hc₁, hc₂, hc₂_hi]).comp s₁
          ((differentiableAt_const _).sub differentiableAt_id)
      have d2 : DifferentiableAt ℂ (fun z ↦ riemannZeta (2 - z)) s₁ :=
        (differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith [hs₁.1]).comp s₁
          ((differentiableAt_const 2).sub differentiableAt_id)
      have d3 : DifferentiableAt ℂ (fun z ↦ invRiemannZetaAnalytic ((4 - s₂) - z)) s₁ :=
        (differentiableOn_invRiemannZetaAnalytic_of_rh hRH).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (by simp [hs₂]; linarith [hs₁.2, hc'])) |>.comp s₁
          ((differentiableAt_const _).sub differentiableAt_id)
      have d4 : DifferentiableAt ℂ (fun z ↦ (riemannZeta z)⁻¹) s₁ :=
        (differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith [hs₁.1]).inv
          (riemannZeta_ne_zero_of_one_lt_re (lt_of_lt_of_le hc₁ hs₁.1))
      have dy : DifferentiableAt ℂ (fun z ↦ (y : ℂ) ^ ((3 - s₂) - z)) s₁ :=
        ((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hy0)
      have dx : DifferentiableAt ℂ (fun z ↦ (x : ℂ) ^ (z + s₂)) s₁ :=
        (differentiableAt_id.add_const s₂).const_cpow (Or.inl hx0)
      have dm_mid : DifferentiableAt ℂ (fun z ↦ mellinW W ((3 - s₂) - z)) s₁ :=
        (differentiable_mellinW hW_diff hW_supp hW_pos).differentiableAt.comp s₁
          ((differentiableAt_const _).sub differentiableAt_id)
      have dm1 := differentiable_mellinW hW_diff hW_supp hW_pos s₁
      have hrew : (fun z ↦ termC4Kernel W x y z s₂) = fun z ↦
          riemannZeta ((3 - s₂) - z) * riemannZeta (2 - z) * riemannZeta (2 - s₂) *
            invRiemannZetaAnalytic ((4 - s₂) - z) * (riemannZeta z)⁻¹ * (riemannZeta s₂)⁻¹ *
            (y : ℂ) ^ ((3 - s₂) - z) * (x : ℂ) ^ (z + s₂) *
            mellinW W ((3 - s₂) - z) * mellinW W z * mellinW W s₂ := by
        ext z; simp only [termC4Kernel, show 3 - z - s₂ = 3 - s₂ - z by ring,
          show 4 - (z + s₂) = 4 - s₂ - z by ring]
      rw [hrew]
      exact ((((((((((d1.mul d2).mul (differentiableAt_const _)).mul d3).mul d4).mul
        (differentiableAt_const _)).mul dy).mul dx).mul dm_mid).mul dm1).mul
        (differentiableAt_const _)).differentiableWithinAt
    let B₁ : ℝ := K * max (y ^ (3 - c' - c')) (y ^ (3 - c' - c₁)) *
      max (x ^ (c₁ + c')) (x ^ (c' + c')) *
      ((1 + |s₂.im|) ^ A₂ * ‖mellinW W s₂‖) * Cm1 + 1
    refine (verticalIntegral_shift_no_pole hc₁_hi hdiff
      ⟨B₁, 0, by positivity, fun σ t hσ _ ↦ ?_⟩).2.2.symm
    have hs₂_eq : s₂ = (c' : ℂ) + (s₂.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hs₂]
    have h1 := hbd hx hy hσ ⟨hc₂_hi.le, le_rfl⟩ t s₂.im
    rw [← hs₂_eq] at h1
    have hy_le : y ^ (3 - c' - σ) ≤ max (y ^ (3 - c' - c')) (y ^ (3 - c' - c₁)) := by
      have heq : y ^ (3 - c' - σ) =
          ‖(y : ℂ) ^ (((3 - c' - σ : ℝ) : ℂ) + (0 : ℝ) * Complex.I)‖ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp
      rw [heq]
      exact norm_cpow_ofReal_le_max hy ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    have hx_le : x ^ (σ + c') ≤ max (x ^ (c₁ + c')) (x ^ (c' + c')) := by
      have heq : x ^ (σ + c') = ‖(x : ℂ) ^ (((σ + c' : ℝ) : ℂ) + (0 : ℝ) * Complex.I)‖ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
      rw [heq]
      exact norm_cpow_ofReal_le_max hx ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hm_le := hm1 σ hσ t
    calc ‖termC4Kernel W x y ((σ : ℂ) + (t : ℂ) * Complex.I) s₂‖
        ≤ K * y ^ (3 - c' - σ) * x ^ (σ + c') *
            ((1 + |t|) ^ A₁ * ‖mellinW W ((σ : ℂ) + (t : ℂ) * Complex.I)‖) *
            ((1 + |s₂.im|) ^ A₂ * ‖mellinW W s₂‖) := h1
      _ ≤ K * max (y ^ (3 - c' - c')) (y ^ (3 - c' - c₁)) *
            max (x ^ (c₁ + c')) (x ^ (c' + c')) *
            ((1 + |t|) ^ A₁ * ‖mellinW W ((σ : ℂ) + (t : ℂ) * Complex.I)‖) *
            ((1 + |s₂.im|) ^ A₂ * ‖mellinW W s₂‖) := by gcongr
      _ = K * max (y ^ (3 - c' - c')) (y ^ (3 - c' - c₁)) *
            max (x ^ (c₁ + c')) (x ^ (c' + c')) *
            ((1 + |s₂.im|) ^ A₂ * ‖mellinW W s₂‖) *
            ((1 + |t|) ^ A₁ * ‖mellinW W ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by ring
      _ ≤ K * max (y ^ (3 - c' - c')) (y ^ (3 - c' - c₁)) *
            max (x ^ (c₁ + c')) (x ^ (c' + c')) *
            ((1 + |s₂.im|) ^ A₂ * ‖mellinW W s₂‖) * (Cm1 / (1 + t ^ 2)) := by gcongr
      _ ≤ B₁ / (1 + t ^ 2) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by dsimp only [B₁]; linarith)
            (by positivity)
  rw [hcongr, doubleVerticalIntegral_def, verticalIntegral_congr_of_re hshift_s2,
    ← doubleVerticalIntegral_def, hswap, doubleVerticalIntegral_def,
    verticalIntegral_congr_of_re hshift_s1, ← doubleVerticalIntegral_def]
  have hfinal : ∀ t₂ t₁ : ℝ,
      ‖termC4Kernel W x y ((c' : ℂ) + (t₁ : ℂ) * Complex.I) ((c' : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        (K * y ^ (3 - 2 * c') * x ^ (2 * c')) *
          ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c' : ℂ) + (t₂ : ℂ) * Complex.I)‖) *
          ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c' : ℂ) + (t₁ : ℂ) * Complex.I)‖) := by
    intro t₂ t₁
    have h1 := hbd hx hy ⟨hc₁_hi.le, le_rfl⟩ ⟨hc₂_hi.le, le_rfl⟩ t₁ t₂
    rw [show 3 - c' - c' = 3 - 2 * c' by ring, show c' + c' = 2 * c' by ring] at h1
    exact h1.trans_eq (by ring)
  have hnb := norm_doubleVerticalIntegral_le_of_mellin_bound hW_diff hW_supp hW_pos
    (G := fun s₂ s₁ ↦ termC4Kernel W x y s₁ s₂) (c₁ := c') (c₂ := c')
    (M := K * y ^ (3 - 2 * c') * x ^ (2 * c')) hfinal
  refine hnb.trans ?_
  have hyx_nn : 0 ≤ y ^ (3 - 2 * c') * x ^ (2 * c') :=
    mul_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg hx.le _)
  calc (2 * Real.pi)⁻¹ ^ 2 * (K * y ^ (3 - 2 * c') * x ^ (2 * c')) * I₂ * I₁
      = ((2 * Real.pi)⁻¹ ^ 2 * K * I₂ * I₁) * (y ^ (3 - 2 * c') * x ^ (2 * c')) := by
          dsimp only [I₁, I₂]; ring
    _ ≤ C * (y ^ (3 - 2 * c') * x ^ (2 * c')) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hyx_nn
    _ = C * y ^ (3 - 2 * c') * x ^ (2 * c') := by ring

/-- **Upper bound for `termC4`** (stronger contour `7 / 4 - ε₀ / 2`): assuming `RiemannHypothesis`,
for `0 < ε₀`, `1 < c₁ < 7 / 4 - ε₀ / 2`, `1 < c₂ < 7 / 4 - ε₀ / 2`, and `c₁ + c₂ < 3`, shifting
both `s₂` and `s₁` up to `7 / 4 - ε₀ / 2` yields
`‖termC4 W x y c₁ c₂‖ ≤ C * y^{-1/2 + ε₀} * x^{7/2 - ε₀}`. -/
theorem termC4_estimate_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {ε₀ c₁ c₂ : ℝ} (hε₀ : 0 < ε₀) (hc₁ : 1 < c₁) (hc₁_hi : c₁ < 7 / 4 - ε₀ / 2)
    (hc₂ : 1 < c₂) (hc₂_hi : c₂ < 7 / 4 - ε₀ / 2) (hsum : c₁ + c₂ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ‖termC4 W x y c₁ c₂‖ ≤ C * y ^ (-1 / 2 + ε₀) * x ^ (7 / 2 - ε₀) := by
  have h := termC4_estimate_to_of_rh hRH hW_diff hW_supp hW_pos
    (c' := 7 / 4 - ε₀ / 2) (by linarith) hc₁ hc₁_hi hc₂ hc₂_hi hsum
  rw [show 3 - 2 * (7 / 4 - ε₀ / 2) = -1 / 2 + ε₀ by ring,
    show 2 * (7 / 4 - ε₀ / 2) = 7 / 2 - ε₀ by ring] at h
  exact h

/-- **Upper bound for `termC4`** (contour `3 / 2 - ε₀ / 2`): assuming `RiemannHypothesis`, for
`0 < ε₀`, `1 < c₁ < 3 / 2 - ε₀ / 2`, and `1 < c₂ < 3 / 2 - ε₀ / 2`, shifting both `s₂` and `s₁`
to `3 / 2 - ε₀ / 2` yields `‖termC4 W x y c₁ c₂‖ ≤ C * y^{ε₀} * x^{3 - ε₀}`. -/
theorem termC4_estimate_v3_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {ε₀ c₁ c₂ : ℝ} (hε₀ : 0 < ε₀) (hc₁ : 1 < c₁)
    (hc₁_hi : c₁ < 3 / 2 - ε₀ / 2) (hc₂ : 1 < c₂) (hc₂_hi : c₂ < 3 / 2 - ε₀ / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ‖termC4 W x y c₁ c₂‖ ≤ C * y ^ ε₀ * x ^ (3 - ε₀) := by
  have h := termC4_estimate_to_of_rh hRH hW_diff hW_supp hW_pos
    (c' := 3 / 2 - ε₀ / 2) (by linarith) hc₁ hc₁_hi hc₂ hc₂_hi (by linarith)
  rw [show 3 - 2 * (3 / 2 - ε₀ / 2) = ε₀ by ring,
    show 2 * (3 / 2 - ε₀ / 2) = 3 - ε₀ by ring] at h
  exact h

end TermC4Estimates

/-! ### Subsection 3.4 (part 3): Upper bound for `termR` -/

section TermREstimates

private noncomputable def termRKernel (W : ℝ → ℝ) (x y : ℝ) (s₁ s₂ s₃ : ℂ) : ℂ :=
  riemannZeta s₃ * riemannZeta (s₃ + s₁ - 1) * riemannZeta (s₃ + s₂ - 1) *
    riemannZeta (s₃ + s₁ + s₂ - 2) * invRiemannZetaAnalytic (2 * s₃ + s₁ + s₂ - 2) *
    invRiemannZetaAnalytic s₁ * invRiemannZetaAnalytic s₂ *
    (y : ℂ) ^ s₃ * (x : ℂ) ^ (s₁ + s₂) * mellinW W s₃ * mellinW W s₁ * mellinW W s₂

private lemma termRKernel_continuous_of (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {α : Type*} [TopologicalSpace α]
    {f₁ f₂ f₃ : α → ℂ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃)
    (h1_lo : ∀ p : α, 1 / 2 < (f₁ p).re) (h1_hi : ∀ p : α, (f₁ p).re < 5 / 4)
    (h2_lo : ∀ p : α, 1 / 2 < (f₂ p).re) (h2_hi : ∀ p : α, (f₂ p).re < 5 / 4)
    (h3_re : ∀ p : α, (f₃ p).re = 3 / 4) (h12 : ∀ p : α, (f₁ p).re + (f₂ p).re < 9 / 4) :
    Continuous fun p : α ↦ termRKernel W x y (f₁ p) (f₂ p) (f₃ p) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have c1 := continuous_riemannZeta_of_re_ne_one hf₃ (fun p ↦ by rw [h3_re p]; norm_num)
  have c2 := continuous_riemannZeta_of_re_ne_one
    (by fun_prop : Continuous fun p ↦ f₃ p + f₁ p - 1)
    (fun p ↦ by
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re, h3_re p]; linarith [h1_hi p])
  have c3 := continuous_riemannZeta_of_re_ne_one
    (by fun_prop : Continuous fun p ↦ f₃ p + f₂ p - 1)
    (fun p ↦ by
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re, h3_re p]; linarith [h2_hi p])
  have c4 := continuous_riemannZeta_of_re_ne_one
    (by fun_prop : Continuous fun p ↦ f₃ p + f₁ p + f₂ p - 2)
    (fun p ↦ by
      simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, h3_re p]; linarith [h12 p])
  have c5 := continuous_invRiemannZetaAnalytic_of_rh hRH
    (by fun_prop : Continuous fun p ↦ 2 * f₃ p + f₁ p + f₂ p - 2)
    (fun p ↦ by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero, h3_re p]
      linarith [h1_lo p, h2_lo p])
  have c6 := continuous_invRiemannZetaAnalytic_of_rh hRH hf₁ h1_lo
  have c7 := continuous_invRiemannZetaAnalytic_of_rh hRH hf₂ h2_lo
  have cy := Continuous.const_cpow (b := (y : ℂ)) hf₃ (Or.inl hy0)
  have cx := Continuous.const_cpow (b := (x : ℂ)) (hf₁.add hf₂) (Or.inl hx0)
  have cm3 := continuous_mellinW_of hW_diff hW_supp hW_pos hf₃
  have cm1 := continuous_mellinW_of hW_diff hW_supp hW_pos hf₁
  have cm2 := continuous_mellinW_of hW_diff hW_supp hW_pos hf₂
  exact ((((((((((c1.mul c2).mul c3).mul c4).mul c5).mul c6).mul c7).mul cy).mul cx).mul
    cm3).mul cm1).mul cm2

private lemma termRKernel_strip_bound (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    {ε₀ c₁ c₂ : ℝ} (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 4) (hc₁ : 1 < c₁) (hc₂ : 1 < c₂)
    (hsum : c₁ + c₂ < 9 / 4) :
    let c' : ℝ := 1 / 2 + ε₀ / 2
    ∃ K A₁ A₂ A₃ : ℝ, 0 < K ∧ 0 ≤ A₁ ∧ 0 ≤ A₂ ∧ 0 ≤ A₃ ∧
      ∀ {x y σ₁ σ₂ : ℝ}, 0 < x → 0 < y → σ₁ ∈ Set.Icc c' c₁ → σ₂ ∈ Set.Icc c' c₂ →
        ∀ t₁ t₂ t₃ : ℝ,
          ‖termRKernel W x y ((σ₁ : ℂ) + (t₁ : ℂ) * Complex.I)
              ((σ₂ : ℂ) + (t₂ : ℂ) * Complex.I) (((3 / 4 : ℝ) : ℂ) + (t₃ : ℂ) * Complex.I)‖ ≤
            K * y ^ (3 / 4 : ℝ) * x ^ (σ₁ + σ₂) *
              ((1 + |t₁|) ^ A₁ * ‖mellinW W ((σ₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
              ((1 + |t₂|) ^ A₂ * ‖mellinW W ((σ₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖) *
              ((1 + |t₃|) ^ A₃ * ‖mellinW W (((3 / 4 : ℝ) : ℂ) + (t₃ : ℂ) * Complex.I)‖) := by
  intro c'
  have _hc'1 : c' < 1 := by dsimp only [c']; linarith
  have hc₁_hi : c₁ < 5 / 4 := by linarith
  have hc₂_hi : c₂ < 5 / 4 := by linarith
  obtain ⟨Cz0, Az0, hCz0, _, hζ0⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
    (a := 3 / 4) (b := 3 / 4) (fun h ↦ by linarith [h.2])
  obtain ⟨Cz1, Az1, hCz1, hAz1, hζ1⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
    (a := 3 / 4 + c' - 1) (b := 3 / 4 + c₁ - 1) (fun h ↦ by linarith [h.2, hc₁_hi])
  obtain ⟨Cz2, Az2, hCz2, hAz2, hζ2⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
    (a := 3 / 4 + c' - 1) (b := 3 / 4 + c₂ - 1) (fun h ↦ by linarith [h.2, hc₂_hi])
  obtain ⟨Cz3, Az3, hCz3, hAz3, hζ3⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
    (a := 3 / 4 + 2 * c' - 2) (b := 3 / 4 + c₁ + c₂ - 2) (fun h ↦ by linarith [h.2, hsum])
  obtain ⟨Cinv0, Ainv0, hCinv0, hAinv0, hζinv0⟩ :=
    exists_norm_invRiemannZetaAnalytic_le_of_rh_ge hRH (σ₀ := 3 / 2 + 2 * c' - 2)
      (by dsimp only [c']; linarith)
  obtain ⟨Cinv1, Ainv1, hCinv1, _, hζinv1⟩ :=
    exists_norm_invRiemannZetaAnalytic_le_of_rh_ge hRH (σ₀ := c') (by dsimp only [c']; linarith)
  obtain ⟨Cinv2, Ainv2, hCinv2, _, hζinv2⟩ :=
    exists_norm_invRiemannZetaAnalytic_le_of_rh_ge hRH (σ₀ := c') (by dsimp only [c']; linarith)
  let K : ℝ := Cz0 * Cz1 * Cz2 * Cz3 * (Cinv0 * 2 ^ Ainv0) * Cinv1 * Cinv2
  let A₁ : ℝ := Az1 + Az3 + Ainv0 + Ainv1
  let A₂ : ℝ := Az2 + Az3 + Ainv0 + Ainv2
  let A₃ : ℝ := Az0 + Az1 + Az2 + Az3 + Ainv0
  refine ⟨K, A₁, A₂, A₃, by positivity, by positivity, by positivity, by positivity,
    fun {x y σ₁ σ₂} hx hy hσ₁ hσ₂ t₁ t₂ t₃ ↦ ?_⟩
  set s₁ : ℂ := (σ₁ : ℂ) + (t₁ : ℂ) * Complex.I
  set s₂ : ℂ := (σ₂ : ℂ) + (t₂ : ℂ) * Complex.I
  set s₃ : ℂ := ((3 / 4 : ℝ) : ℂ) + (t₃ : ℂ) * Complex.I
  have hb0 : ‖riemannZeta s₃‖ ≤ Cz0 * (1 + |t₃|) ^ Az0 := by
    simpa [s₃] using hζ0 s₃ (by simp [s₃]) (by simp [s₃])
  have hb1 : ‖riemannZeta (s₃ + s₁ - 1)‖ ≤ Cz1 * (1 + |t₁|) ^ Az1 * (1 + |t₃|) ^ Az1 := by
    have h := hζ1 (s₃ + s₁ - 1) (by simp [s₃, s₁]; linarith [hσ₁.1])
      (by simp [s₃, s₁]; linarith [hσ₁.2])
    rw [show (s₃ + s₁ - 1).im = t₁ + t₃ by simp [s₃, s₁]; ring] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_add_le hAz1 t₁ t₃)
      hCz1.le).trans_eq (by ring))
  have hb2 : ‖riemannZeta (s₃ + s₂ - 1)‖ ≤ Cz2 * (1 + |t₂|) ^ Az2 * (1 + |t₃|) ^ Az2 := by
    have h := hζ2 (s₃ + s₂ - 1) (by simp [s₃, s₂]; linarith [hσ₂.1])
      (by simp [s₃, s₂]; linarith [hσ₂.2])
    rw [show (s₃ + s₂ - 1).im = t₂ + t₃ by simp [s₃, s₂]; ring] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_add_le hAz2 t₂ t₃)
      hCz2.le).trans_eq (by ring))
  have hb3 : ‖riemannZeta (s₃ + s₁ + s₂ - 2)‖ ≤
      Cz3 * (1 + |t₁|) ^ Az3 * (1 + |t₂|) ^ Az3 * (1 + |t₃|) ^ Az3 := by
    have h := hζ3 (s₃ + s₁ + s₂ - 2) (by simp [s₃, s₁, s₂]; linarith [hσ₁.1, hσ₂.1])
      (by simp [s₃, s₁, s₂]; linarith [hσ₁.2, hσ₂.2])
    have hsub := (rpow_one_add_abs_add_le hAz3 (t₁ + t₂) t₃).trans
      (mul_le_mul_of_nonneg_right (rpow_one_add_abs_add_le hAz3 t₁ t₂) (by positivity))
    rw [show (s₃ + s₁ + s₂ - 2).im = (t₁ + t₂) + t₃ by simp [s₃, s₁, s₂]; ring] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hsub hCz3.le).trans_eq (by ring))
  have hb4 : ‖invRiemannZetaAnalytic (2 * s₃ + s₁ + s₂ - 2)‖ ≤
      (Cinv0 * 2 ^ Ainv0) * (1 + |t₁|) ^ Ainv0 * (1 + |t₂|) ^ Ainv0 * (1 + |t₃|) ^ Ainv0 := by
    have h := hζinv0 (2 * s₃ + s₁ + s₂ - 2) (by
      simp only [s₃, s₁, s₂, add_re, sub_re, mul_re, ofReal_re, I_re, mul_zero,
        sub_zero, add_zero, ofReal_im, I_im, mul_one, re_ofNat, im_ofNat, zero_mul]
      linarith [hσ₁.1, hσ₂.1])
    rw [show (2 * s₃ + s₁ + s₂ - 2).im = 2 * t₃ + (t₁ + t₂) by simp [s₃, s₁, s₂]; ring] at h
    exact h.trans ((mul_le_mul_of_nonneg_left
      (rpow_one_add_abs_two_mul_add_le hAinv0 t₃ t₁ t₂) hCinv0.le).trans_eq (by ring))
  have hb5 : ‖invRiemannZetaAnalytic s₁‖ ≤ Cinv1 * (1 + |t₁|) ^ Ainv1 := by
    simpa [s₁] using hζinv1 s₁ (by simp [s₁, hσ₁.1])
  have hb6 : ‖invRiemannZetaAnalytic s₂‖ ≤ Cinv2 * (1 + |t₂|) ^ Ainv2 := by
    simpa [s₂] using hζinv2 s₂ (by simp [s₂, hσ₂.1])
  have hy_eq : ‖(y : ℂ) ^ s₃‖ = y ^ (3 / 4 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp [s₃]
  have hx_eq : ‖(x : ℂ) ^ (s₁ + s₂)‖ = x ^ (σ₁ + σ₂) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp [s₁, s₂]
  have p1 := rpow_add4 (by positivity : 0 < 1 + |t₁|) Az1 Az3 Ainv0 Ainv1
  have p2 := rpow_add4 (by positivity : 0 < 1 + |t₂|) Az2 Az3 Ainv0 Ainv2
  have p3 := rpow_add5 (by positivity : 0 < 1 + |t₃|) Az0 Az1 Az2 Az3 Ainv0
  simp only [termRKernel, norm_mul, hy_eq, hx_eq]
  calc ‖riemannZeta s₃‖ * ‖riemannZeta (s₃ + s₁ - 1)‖ * ‖riemannZeta (s₃ + s₂ - 1)‖ *
        ‖riemannZeta (s₃ + s₁ + s₂ - 2)‖ *
        ‖invRiemannZetaAnalytic (2 * s₃ + s₁ + s₂ - 2)‖ *
        ‖invRiemannZetaAnalytic s₁‖ * ‖invRiemannZetaAnalytic s₂‖ *
        y ^ (3 / 4 : ℝ) * x ^ (σ₁ + σ₂) * ‖mellinW W s₃‖ * ‖mellinW W s₁‖ * ‖mellinW W s₂‖
      ≤ (Cz0 * (1 + |t₃|) ^ Az0) * (Cz1 * (1 + |t₁|) ^ Az1 * (1 + |t₃|) ^ Az1) *
          (Cz2 * (1 + |t₂|) ^ Az2 * (1 + |t₃|) ^ Az2) *
          (Cz3 * (1 + |t₁|) ^ Az3 * (1 + |t₂|) ^ Az3 * (1 + |t₃|) ^ Az3) *
          ((Cinv0 * 2 ^ Ainv0) * (1 + |t₁|) ^ Ainv0 * (1 + |t₂|) ^ Ainv0 * (1 + |t₃|) ^ Ainv0) *
          (Cinv1 * (1 + |t₁|) ^ Ainv1) * (Cinv2 * (1 + |t₂|) ^ Ainv2) *
          y ^ (3 / 4 : ℝ) * x ^ (σ₁ + σ₂) *
          ‖mellinW W s₃‖ * ‖mellinW W s₁‖ * ‖mellinW W s₂‖ := by gcongr
    _ = K * y ^ (3 / 4 : ℝ) * x ^ (σ₁ + σ₂) *
          ((1 + |t₁|) ^ A₁ * ‖mellinW W s₁‖) * ((1 + |t₂|) ^ A₂ * ‖mellinW W s₂‖) *
          ((1 + |t₃|) ^ A₃ * ‖mellinW W s₃‖) := by
        dsimp only [K, A₁, A₂, A₃]; rw [← p1, ← p2, ← p3]; ring

private lemma termR_eq_tripleIntegral {W : ℝ → ℝ} {x y c₁ c₂ : ℝ}
    (hc₁ : 1 < c₁) (hc₂ : 1 < c₂) :
    termR W x y c₁ c₂ (3 / 4) =
      doubleVerticalIntegral (fun s₁ s₂ ↦ verticalIntegral (termRKernel W x y s₁ s₂) (3 / 4))
        c₁ c₂ := by
  rw [termR_def]
  refine doubleVerticalIntegral_congr_of_re fun s₁ s₂ hs₁ hs₂ ↦ ?_
  refine verticalIntegral_congr_of_re fun s₃ hs₃ ↦ ?_
  have hs₁_ne : s₁ ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [hs₁] at this; linarith
  have hs₂_ne : s₂ ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [hs₂] at this; linarith
  have hw_ne : 2 * s₃ + s₁ + s₂ - 2 ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp [hs₁, hs₂, hs₃] at this; linarith
  simp only [termRKernel, div_eq_mul_inv, mul_inv,
    invRiemannZetaAnalytic_eq_inv hs₁_ne, invRiemannZetaAnalytic_eq_inv hs₂_ne,
    invRiemannZetaAnalytic_eq_inv hw_ne]
  ring

private lemma termR_swap23_and_13 (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {x y ε₀ c₁ c₂ K A₁ A₂ A₃ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (_hε₀ : 0 < ε₀) (_hε₀_le : ε₀ ≤ 1 / 4) (hc₁ : 1 < c₁) (hc₂ : 1 < c₂) (hsum : c₁ + c₂ < 9 / 4)
    (_hK : 0 < K)
    (hbd : ∀ {σ₁ σ₂ : ℝ},
      σ₁ ∈ Set.Icc (1 / 2 + ε₀ / 2) c₁ → σ₂ ∈ Set.Icc (1 / 2 + ε₀ / 2) c₂ →
      ∀ t₁ t₂ t₃ : ℝ,
        ‖termRKernel W x y ((σ₁ : ℂ) + (t₁ : ℂ) * Complex.I)
            ((σ₂ : ℂ) + (t₂ : ℂ) * Complex.I) (((3 / 4 : ℝ) : ℂ) + (t₃ : ℂ) * Complex.I)‖ ≤
          K * y ^ (3 / 4 : ℝ) * x ^ (σ₁ + σ₂) *
            ((1 + |t₁|) ^ A₁ * ‖mellinW W ((σ₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
            ((1 + |t₂|) ^ A₂ * ‖mellinW W ((σ₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖) *
            ((1 + |t₃|) ^ A₃ * ‖mellinW W (((3 / 4 : ℝ) : ℂ) + (t₃ : ℂ) * Complex.I)‖)) :
    doubleVerticalIntegral (fun s₁ s₂ ↦ verticalIntegral (termRKernel W x y s₁ s₂) (3 / 4))
        c₁ c₂ =
      verticalIntegral (fun s₃ ↦
        doubleVerticalIntegral (fun s₁ s₂ ↦ termRKernel W x y s₁ s₂ s₃) c₁ c₂) (3 / 4) := by
  let c' : ℝ := 1 / 2 + ε₀ / 2
  have hc'1 : c' < 1 := by dsimp only [c']; linarith
  have hc'c₁ : c' ≤ c₁ := (hc'1.trans hc₁).le
  have hc'c₂ : c' ≤ c₂ := (hc'1.trans hc₂).le
  have hc₁_lo : (1 / 2 : ℝ) < c₁ := by linarith
  have hc₁_hi : c₁ < 5 / 4 := by linarith
  have hc₂_lo : (1 / 2 : ℝ) < c₂ := by linarith
  have hc₂_hi : c₂ < 5 / 4 := by linarith
  obtain ⟨Cm1_c₁, _, hm1_c₁⟩ := exists_line_decay_const hW_diff hW_supp hW_pos c₁ A₁
  obtain ⟨Cm3, _, hm3⟩ := exists_line_decay_const hW_diff hW_supp hW_pos (3 / 4) A₃
  have hswap23 : ∀ s₁ : ℂ, s₁.re = c₁ →
      verticalIntegral (fun s₂ ↦ verticalIntegral (termRKernel W x y s₁ s₂) (3 / 4)) c₂ =
        verticalIntegral (fun s₃ ↦ verticalIntegral (fun s₂ ↦ termRKernel W x y s₁ s₂ s₃) c₂)
          (3 / 4) := by
    intro s₁ hs₁
    have hs₁_eq : s₁ = (c₁ : ℂ) + (s₁.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hs₁]
    have hcont23 : Continuous fun p : ℝ × ℝ ↦
        termRKernel W x y s₁ ((c₂ : ℂ) + (p.1 : ℂ) * Complex.I)
          (((3 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) :=
      termRKernel_continuous_of hRH hW_diff hW_supp hW_pos hx hy
        continuous_const (by fun_prop) (by fun_prop)
        (fun _ ↦ by rw [hs₁]; exact hc₁_lo) (fun _ ↦ by rw [hs₁]; exact hc₁_hi)
        (fun _ ↦ by simpa using hc₂_lo) (fun _ ↦ by simpa using hc₂_hi)
        (fun _ ↦ by simp) (fun _ ↦ by simpa [hs₁] using hsum)
    have hbd23 : ∃ M B₂ B₃ : ℝ, 0 ≤ M ∧ ∀ t₂ t₃ : ℝ,
        ‖termRKernel W x y s₁ ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)
            (((3 / 4 : ℝ) : ℂ) + (t₃ : ℂ) * Complex.I)‖ ≤
          M * ((1 + |t₂|) ^ B₂ * ‖mellinW W ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖) *
            ((1 + |t₃|) ^ B₃ * ‖mellinW W (((3 / 4 : ℝ) : ℂ) + (t₃ : ℂ) * Complex.I)‖) := by
      refine ⟨K * y ^ (3 / 4 : ℝ) * x ^ (c₁ + c₂) * ((1 + |s₁.im|) ^ A₁ * ‖mellinW W s₁‖),
        A₂, A₃, by positivity, fun t₂ t₃ ↦ ?_⟩
      have h1 := hbd ⟨hc'c₁, le_rfl⟩ ⟨hc'c₂, le_rfl⟩ s₁.im t₂ t₃
      rw [← hs₁_eq] at h1
      exact h1.trans_eq (by ring)
    rw [← doubleVerticalIntegral_def (F := fun s₂ s₃ ↦ termRKernel W x y s₁ s₂ s₃),
      ← doubleVerticalIntegral_def (F := fun s₃ s₂ ↦ termRKernel W x y s₁ s₂ s₃)]
    exact doubleVerticalIntegral_swap (F := fun s₂ s₃ ↦ termRKernel W x y s₁ s₂ s₃)
      (integrable_prod_of_continuous_of_mellin_bound hW_diff hW_supp hW_pos
        (G := fun s₂ s₃ ↦ termRKernel W x y s₁ s₂ s₃) hcont23 hbd23)
  have hcont_outer13 : Continuous fun p : ℝ × ℝ ↦
      verticalIntegral (fun s₂ ↦ termRKernel W x y ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) s₂
        (((3 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)) c₂ := by
    simp_rw [verticalIntegral_def]
    refine continuous_const.mul ?_
    let K_dom : ℝ := K * y ^ (3 / 4 : ℝ) * x ^ (c₁ + c₂) * Cm1_c₁ * Cm3
    have hmeas : ∀ p : ℝ × ℝ, AEStronglyMeasurable (fun t₂ : ℝ ↦
        termRKernel W x y ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I)
          ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I) (((3 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)) volume :=
      fun p ↦ (termRKernel_continuous_of hRH hW_diff hW_supp hW_pos hx hy
        continuous_const (by fun_prop) continuous_const
        (fun _ ↦ by simpa using hc₁_lo) (fun _ ↦ by simpa using hc₁_hi)
        (fun _ ↦ by simpa using hc₂_lo) (fun _ ↦ by simpa using hc₂_hi)
        (fun _ ↦ by simp) (fun _ ↦ by simpa using hsum)).aestronglyMeasurable
    have hbound : ∀ p : ℝ × ℝ, ∀ᵐ t₂ : ℝ,
        ‖termRKernel W x y ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I)
            ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I) (((3 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)‖ ≤
          K_dom * ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖) := by
      intro p
      refine Eventually.of_forall fun t₂ ↦ ?_
      have h1 := hbd ⟨hc'c₁, le_rfl⟩ ⟨hc'c₂, le_rfl⟩ p.1 t₂ p.2
      have hm1 := hm1_c₁ p.1
      have hm3' := hm3 p.2
      calc ‖termRKernel W x y ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I)
              ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I) (((3 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)‖
          ≤ K * y ^ (3 / 4 : ℝ) * x ^ (c₁ + c₂) *
              ((1 + |p.1|) ^ A₁ * ‖mellinW W ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I)‖) *
              ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖) *
              ((1 + |p.2|) ^ A₃ * ‖mellinW W (((3 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)‖) := h1
        _ ≤ K * y ^ (3 / 4 : ℝ) * x ^ (c₁ + c₂) * Cm1_c₁ *
              ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖) * Cm3 := by
            gcongr
        _ = K_dom * ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖) := by
            dsimp only [K_dom]; ring
    have hbd_int := (integrable_one_add_abs_rpow_mul_norm_mellinW hW_diff hW_supp hW_pos
      c₂ A₂).const_mul K_dom
    have hcont_pt : ∀ᵐ t₂ : ℝ, Continuous fun p : ℝ × ℝ ↦
        termRKernel W x y ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I)
          ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I) (((3 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) :=
      Eventually.of_forall fun t₂ ↦ termRKernel_continuous_of hRH hW_diff hW_supp hW_pos hx hy
        (by fun_prop) continuous_const (by fun_prop)
        (fun _ ↦ by simpa using hc₁_lo) (fun _ ↦ by simpa using hc₁_hi)
        (fun _ ↦ by simpa using hc₂_lo) (fun _ ↦ by simpa using hc₂_hi)
        (fun _ ↦ by simp) (fun _ ↦ by simpa using hsum)
    exact MeasureTheory.continuous_of_dominated hmeas hbound hbd_int hcont_pt
  have hbd_outer13 : ∃ M B₁ B₃ : ℝ, 0 ≤ M ∧ ∀ t₁ t₃ : ℝ,
      ‖verticalIntegral (fun s₂ ↦ termRKernel W x y ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) s₂
          (((3 / 4 : ℝ) : ℂ) + (t₃ : ℂ) * Complex.I)) c₂‖ ≤
        M * ((1 + |t₁|) ^ B₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
          ((1 + |t₃|) ^ B₃ * ‖mellinW W (((3 / 4 : ℝ) : ℂ) + (t₃ : ℂ) * Complex.I)‖) := by
    let I₂_c₂ := ∫ t₂ : ℝ, (1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖
    refine ⟨(2 * Real.pi)⁻¹ * K * y ^ (3 / 4 : ℝ) * x ^ (c₁ + c₂) * I₂_c₂, A₁, A₃,
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity), fun t₁ t₃ ↦ ?_⟩
    have hn := norm_verticalIntegral_le_of_mellin_bound hW_diff hW_supp hW_pos (c := c₂)
      (G := fun s₂ ↦ termRKernel W x y ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) s₂
        (((3 / 4 : ℝ) : ℂ) + (t₃ : ℂ) * Complex.I))
      (M := K * y ^ (3 / 4 : ℝ) * x ^ (c₁ + c₂) *
        ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
        ((1 + |t₃|) ^ A₃ * ‖mellinW W (((3 / 4 : ℝ) : ℂ) + (t₃ : ℂ) * Complex.I)‖))
      (A := A₂) fun t₂ ↦ (hbd ⟨hc'c₁, le_rfl⟩ ⟨hc'c₂, le_rfl⟩ t₁ t₂ t₃).trans_eq (by ring)
    exact hn.trans_eq (by dsimp only [I₂_c₂]; ring)
  have hswap13 := doubleVerticalIntegral_swap
    (F := fun s₁ s₃ ↦ verticalIntegral (fun s₂ ↦ termRKernel W x y s₁ s₂ s₃) c₂)
    (integrable_prod_of_continuous_of_mellin_bound hW_diff hW_supp hW_pos
      (G := fun s₁ s₃ ↦ verticalIntegral (fun s₂ ↦ termRKernel W x y s₁ s₂ s₃) c₂)
      hcont_outer13 hbd_outer13)
  change doubleVerticalIntegral (fun s₁ s₃ ↦
      verticalIntegral (fun s₂ ↦ termRKernel W x y s₁ s₂ s₃) c₂) c₁ (3 / 4) =
    doubleVerticalIntegral (fun s₃ s₁ ↦
      verticalIntegral (fun s₂ ↦ termRKernel W x y s₁ s₂ s₃) c₂) (3 / 4) c₁ at hswap13
  have hL : doubleVerticalIntegral
        (fun s₁ s₂ ↦ verticalIntegral (termRKernel W x y s₁ s₂) (3 / 4)) c₁ c₂ =
      doubleVerticalIntegral (fun s₁ s₃ ↦
        verticalIntegral (fun s₂ ↦ termRKernel W x y s₁ s₂ s₃) c₂) c₁ (3 / 4) := by
    rw [doubleVerticalIntegral_def, verticalIntegral_congr_of_re hswap23,
      ← doubleVerticalIntegral_def]
  rw [hL, hswap13, doubleVerticalIntegral_def]
  refine verticalIntegral_congr_of_re fun s₃ _ ↦ ?_
  rw [← doubleVerticalIntegral_def]

private lemma termR_inner_shift_s2 (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {x y ε₀ c₁ c₂ K A₁ A₂ A₃ Cm2_strip : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 4) (hc₁ : 1 < c₁) (hc₂ : 1 < c₂) (hsum : c₁ + c₂ < 9 / 4)
    (hbd : ∀ {σ₁ σ₂ : ℝ},
      σ₁ ∈ Set.Icc (1 / 2 + ε₀ / 2) c₁ → σ₂ ∈ Set.Icc (1 / 2 + ε₀ / 2) c₂ →
      ∀ t₁ t₂ t₃ : ℝ,
        ‖termRKernel W x y ((σ₁ : ℂ) + (t₁ : ℂ) * Complex.I)
            ((σ₂ : ℂ) + (t₂ : ℂ) * Complex.I) (((3 / 4 : ℝ) : ℂ) + (t₃ : ℂ) * Complex.I)‖ ≤
          K * y ^ (3 / 4 : ℝ) * x ^ (σ₁ + σ₂) *
            ((1 + |t₁|) ^ A₁ * ‖mellinW W ((σ₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
            ((1 + |t₂|) ^ A₂ * ‖mellinW W ((σ₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖) *
            ((1 + |t₃|) ^ A₃ * ‖mellinW W (((3 / 4 : ℝ) : ℂ) + (t₃ : ℂ) * Complex.I)‖))
    (hm2_strip : ∀ σ ∈ Set.Icc (1 / 2 + ε₀ / 2) c₂, ∀ t : ℝ,
      (1 + |t|) ^ A₂ * ‖mellinW W ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Cm2_strip / (1 + t ^ 2))
    (hK : 0 < K) (hCm2 : 0 < Cm2_strip) {s₁ s₃ : ℂ} (hs₁ : s₁.re = c₁) (hs₃ : s₃.re = 3 / 4) :
    verticalIntegral (fun s₂ ↦ termRKernel W x y s₁ s₂ s₃) c₂ =
      verticalIntegral (fun s₂ ↦ termRKernel W x y s₁ s₂ s₃) (1 / 2 + ε₀ / 2) := by
  let c' : ℝ := 1 / 2 + ε₀ / 2
  have hc'_lo : 1 / 2 < c' := by dsimp only [c']; linarith
  have hc'1 : c' < 1 := by dsimp only [c']; linarith
  have hc'c₁ : c' < c₁ := hc'1.trans hc₁
  have hc'c₂ : c' < c₂ := hc'1.trans hc₂
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hs₃_eq : s₃ = ((3 / 4 : ℝ) : ℂ) + (s₃.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hs₃]
  have hs₁_eq : s₁ = (c₁ : ℂ) + (s₁.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hs₁]
  have hdiff : DifferentiableOn ℂ (fun s₂ ↦ termRKernel W x y s₁ s₂ s₃)
      (Complex.re ⁻¹' Set.Icc c' c₂) := by
    intro s₂ hs₂
    change s₂.re ∈ Set.Icc c' c₂ at hs₂
    have d2 : DifferentiableAt ℂ (fun z ↦ riemannZeta (z + (s₃ - 1))) s₂ :=
      (differentiableAt_riemannZeta fun h ↦ by
        have := congrArg Complex.re h; simp [hs₃] at this; linarith [hs₂.2]).comp s₂
        (differentiableAt_id.add_const _)
    have d3 : DifferentiableAt ℂ (fun z ↦ riemannZeta (z + (s₃ + s₁ - 2))) s₂ :=
      (differentiableAt_riemannZeta fun h ↦ by
        have := congrArg Complex.re h; simp [hs₃, hs₁] at this; linarith [hs₂.2]).comp s₂
        (differentiableAt_id.add_const _)
    have d4 : DifferentiableAt ℂ (fun z ↦ invRiemannZetaAnalytic (z + (2 * s₃ + s₁ - 2))) s₂ :=
      (differentiableOn_invRiemannZetaAnalytic_of_rh hRH).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by simp [hs₃, hs₁]; dsimp only [c'] at hs₂ ⊢; linarith [hs₂.1])) |>.comp s₂
        (differentiableAt_id.add_const _)
    have d5 : DifferentiableAt ℂ invRiemannZetaAnalytic s₂ :=
      (differentiableOn_invRiemannZetaAnalytic_of_rh hRH).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (lt_of_lt_of_le hc'_lo hs₂.1))
    have dx : DifferentiableAt ℂ (fun z ↦ (x : ℂ) ^ (s₁ + z)) s₂ :=
      (differentiableAt_id.const_add s₁).const_cpow (Or.inl hx0)
    have dm2 := differentiable_mellinW hW_diff hW_supp hW_pos s₂
    have hrew : (fun z ↦ termRKernel W x y s₁ z s₃) = fun z ↦
        riemannZeta s₃ * riemannZeta (s₃ + s₁ - 1) * riemannZeta (z + (s₃ - 1)) *
          riemannZeta (z + (s₃ + s₁ - 2)) * invRiemannZetaAnalytic (z + (2 * s₃ + s₁ - 2)) *
          invRiemannZetaAnalytic s₁ * invRiemannZetaAnalytic z *
          (y : ℂ) ^ s₃ * (x : ℂ) ^ (s₁ + z) *
          mellinW W s₃ * mellinW W s₁ * mellinW W z := by
      ext z; simp only [termRKernel, show z + (s₃ - 1) = s₃ + z - 1 by ring,
        show z + (s₃ + s₁ - 2) = s₃ + s₁ + z - 2 by ring,
        show z + (2 * s₃ + s₁ - 2) = 2 * s₃ + s₁ + z - 2 by ring]
    rw [hrew]
    refine DifferentiableAt.differentiableWithinAt ?_
    exact (((((((((((differentiableAt_const _).mul (differentiableAt_const _)).mul
      d2).mul d3).mul d4).mul (differentiableAt_const _)).mul d5).mul
      (differentiableAt_const _)).mul dx).mul (differentiableAt_const _)).mul
      (differentiableAt_const _)).mul dm2
  let B₂ : ℝ := K * y ^ (3 / 4 : ℝ) * max (x ^ (c₁ + c')) (x ^ (c₁ + c₂)) *
    ((1 + |s₁.im|) ^ A₁ * ‖mellinW W s₁‖) *
    ((1 + |s₃.im|) ^ A₃ * ‖mellinW W s₃‖) * Cm2_strip + 1
  refine (verticalIntegral_shift_no_pole hc'c₂ hdiff
    ⟨B₂, 0, by positivity, fun σ t hσ _ ↦ ?_⟩).2.2
  have h1 := hbd ⟨hc'c₁.le, le_rfl⟩ hσ s₁.im t s₃.im
  rw [← hs₁_eq, ← hs₃_eq] at h1
  have hx_le : x ^ (c₁ + σ) ≤ max (x ^ (c₁ + c')) (x ^ (c₁ + c₂)) := by
    have heq : x ^ (c₁ + σ) = ‖(x : ℂ) ^ (((c₁ + σ : ℝ) : ℂ) + (0 : ℝ) * Complex.I)‖ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
    rw [heq]
    exact norm_cpow_ofReal_le_max hx ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hm_le := hm2_strip σ hσ t
  calc ‖termRKernel W x y s₁ ((σ : ℂ) + (t : ℂ) * Complex.I) s₃‖
      ≤ K * y ^ (3 / 4 : ℝ) * x ^ (c₁ + σ) *
          ((1 + |s₁.im|) ^ A₁ * ‖mellinW W s₁‖) *
          ((1 + |t|) ^ A₂ * ‖mellinW W ((σ : ℂ) + (t : ℂ) * Complex.I)‖) *
          ((1 + |s₃.im|) ^ A₃ * ‖mellinW W s₃‖) := h1
    _ ≤ K * y ^ (3 / 4 : ℝ) * max (x ^ (c₁ + c')) (x ^ (c₁ + c₂)) *
          ((1 + |s₁.im|) ^ A₁ * ‖mellinW W s₁‖) * (Cm2_strip / (1 + t ^ 2)) *
          ((1 + |s₃.im|) ^ A₃ * ‖mellinW W s₃‖) := by gcongr
    _ = (K * y ^ (3 / 4 : ℝ) * max (x ^ (c₁ + c')) (x ^ (c₁ + c₂)) *
          ((1 + |s₁.im|) ^ A₁ * ‖mellinW W s₁‖) *
          ((1 + |s₃.im|) ^ A₃ * ‖mellinW W s₃‖) * Cm2_strip) / (1 + t ^ 2) := by ring
    _ ≤ B₂ / (1 + t ^ 2) :=
        div_le_div_of_nonneg_right (by dsimp only [B₂]; linarith) (by positivity)

private lemma termR_inner_shift_s1 (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {x y ε₀ c₁ c₂ K A₁ A₂ A₃ Cm1_strip : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 4) (hc₁ : 1 < c₁) (hc₂ : 1 < c₂) (hsum : c₁ + c₂ < 9 / 4)
    (hbd : ∀ {σ₁ σ₂ : ℝ},
      σ₁ ∈ Set.Icc (1 / 2 + ε₀ / 2) c₁ → σ₂ ∈ Set.Icc (1 / 2 + ε₀ / 2) c₂ →
      ∀ t₁ t₂ t₃ : ℝ,
        ‖termRKernel W x y ((σ₁ : ℂ) + (t₁ : ℂ) * Complex.I)
            ((σ₂ : ℂ) + (t₂ : ℂ) * Complex.I) (((3 / 4 : ℝ) : ℂ) + (t₃ : ℂ) * Complex.I)‖ ≤
          K * y ^ (3 / 4 : ℝ) * x ^ (σ₁ + σ₂) *
            ((1 + |t₁|) ^ A₁ * ‖mellinW W ((σ₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
            ((1 + |t₂|) ^ A₂ * ‖mellinW W ((σ₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖) *
            ((1 + |t₃|) ^ A₃ * ‖mellinW W (((3 / 4 : ℝ) : ℂ) + (t₃ : ℂ) * Complex.I)‖))
    (hm1_strip : ∀ σ ∈ Set.Icc (1 / 2 + ε₀ / 2) c₁, ∀ t : ℝ,
      (1 + |t|) ^ A₁ * ‖mellinW W ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Cm1_strip / (1 + t ^ 2))
    (hK : 0 < K) (hCm1 : 0 < Cm1_strip) {s₂ s₃ : ℂ}
    (hs₂ : s₂.re = 1 / 2 + ε₀ / 2) (hs₃ : s₃.re = 3 / 4) :
    verticalIntegral (fun s₁ ↦ termRKernel W x y s₁ s₂ s₃) c₁ =
      verticalIntegral (fun s₁ ↦ termRKernel W x y s₁ s₂ s₃) (1 / 2 + ε₀ / 2) := by
  let c' : ℝ := 1 / 2 + ε₀ / 2
  have hc'_lo : 1 / 2 < c' := by dsimp only [c']; linarith
  have hc'1 : c' < 1 := by dsimp only [c']; linarith
  have hc'c₁ : c' < c₁ := hc'1.trans hc₁
  have hc'c₂ : c' < c₂ := hc'1.trans hc₂
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hs₃_eq : s₃ = ((3 / 4 : ℝ) : ℂ) + (s₃.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hs₃]
  have hs₂_eq : s₂ = (c' : ℂ) + (s₂.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hs₂, c']
  have hdiff : DifferentiableOn ℂ (fun s₁ ↦ termRKernel W x y s₁ s₂ s₃)
      (Complex.re ⁻¹' Set.Icc c' c₁) := by
    intro s₁ hs₁
    change s₁.re ∈ Set.Icc c' c₁ at hs₁
    have d1 : DifferentiableAt ℂ (fun z ↦ riemannZeta (z + (s₃ - 1))) s₁ :=
      (differentiableAt_riemannZeta fun h ↦ by
        have := congrArg Complex.re h; simp [hs₃] at this; linarith [hs₁.2]).comp s₁
        (differentiableAt_id.add_const _)
    have d3 : DifferentiableAt ℂ (fun z ↦ riemannZeta (z + (s₃ + s₂ - 2))) s₁ :=
      (differentiableAt_riemannZeta fun h ↦ by
        have := congrArg Complex.re h; simp [hs₃, hs₂] at this
        dsimp only [c'] at hs₁; linarith [hs₁.2, hc'c₂]).comp s₁ (differentiableAt_id.add_const _)
    have d4 : DifferentiableAt ℂ (fun z ↦ invRiemannZetaAnalytic (z + (2 * s₃ + s₂ - 2))) s₁ :=
      (differentiableOn_invRiemannZetaAnalytic_of_rh hRH).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by simp [hs₃, hs₂]; dsimp only [c'] at hs₁ ⊢; linarith [hs₁.1])) |>.comp s₁
        (differentiableAt_id.add_const _)
    have d5 : DifferentiableAt ℂ invRiemannZetaAnalytic s₁ :=
      (differentiableOn_invRiemannZetaAnalytic_of_rh hRH).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (lt_of_lt_of_le hc'_lo hs₁.1))
    have dx : DifferentiableAt ℂ (fun z ↦ (x : ℂ) ^ (z + s₂)) s₁ :=
      (differentiableAt_id.add_const s₂).const_cpow (Or.inl hx0)
    have dm1 := differentiable_mellinW hW_diff hW_supp hW_pos s₁
    have hrew : (fun z ↦ termRKernel W x y z s₂ s₃) = fun z ↦
        riemannZeta s₃ * riemannZeta (z + (s₃ - 1)) * riemannZeta (s₃ + s₂ - 1) *
          riemannZeta (z + (s₃ + s₂ - 2)) * invRiemannZetaAnalytic (z + (2 * s₃ + s₂ - 2)) *
          invRiemannZetaAnalytic z * invRiemannZetaAnalytic s₂ *
          (y : ℂ) ^ s₃ * (x : ℂ) ^ (z + s₂) *
          mellinW W s₃ * mellinW W z * mellinW W s₂ := by
      ext z; simp only [termRKernel, show z + (s₃ - 1) = s₃ + z - 1 by ring,
        show z + (s₃ + s₂ - 2) = s₃ + z + s₂ - 2 by ring,
        show z + (2 * s₃ + s₂ - 2) = 2 * s₃ + z + s₂ - 2 by ring]
    rw [hrew]
    refine DifferentiableAt.differentiableWithinAt ?_
    exact (((((((((((differentiableAt_const _).mul d1).mul (differentiableAt_const _)).mul
      d3).mul d4).mul d5).mul (differentiableAt_const _)).mul
      (differentiableAt_const _)).mul dx).mul (differentiableAt_const _)).mul dm1).mul
      (differentiableAt_const _)
  let B₁ : ℝ := K * y ^ (3 / 4 : ℝ) * max (x ^ (c' + c')) (x ^ (c₁ + c')) *
    ((1 + |s₂.im|) ^ A₂ * ‖mellinW W s₂‖) *
    ((1 + |s₃.im|) ^ A₃ * ‖mellinW W s₃‖) * Cm1_strip + 1
  refine (verticalIntegral_shift_no_pole hc'c₁ hdiff
    ⟨B₁, 0, by positivity, fun σ t hσ _ ↦ ?_⟩).2.2
  have h1 := hbd hσ ⟨le_rfl, hc'c₂.le⟩ t s₂.im s₃.im
  rw [← hs₂_eq, ← hs₃_eq] at h1
  have hx_le : x ^ (σ + c') ≤ max (x ^ (c' + c')) (x ^ (c₁ + c')) := by
    have heq : x ^ (σ + c') = ‖(x : ℂ) ^ (((σ + c' : ℝ) : ℂ) + (0 : ℝ) * Complex.I)‖ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
    rw [heq]
    exact norm_cpow_ofReal_le_max hx ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hm_le := hm1_strip σ hσ t
  calc ‖termRKernel W x y ((σ : ℂ) + (t : ℂ) * Complex.I) s₂ s₃‖
      ≤ K * y ^ (3 / 4 : ℝ) * x ^ (σ + c') *
          ((1 + |t|) ^ A₁ * ‖mellinW W ((σ : ℂ) + (t : ℂ) * Complex.I)‖) *
          ((1 + |s₂.im|) ^ A₂ * ‖mellinW W s₂‖) *
          ((1 + |s₃.im|) ^ A₃ * ‖mellinW W s₃‖) := h1
    _ ≤ K * y ^ (3 / 4 : ℝ) * max (x ^ (c' + c')) (x ^ (c₁ + c')) *
          (Cm1_strip / (1 + t ^ 2)) *
          ((1 + |s₂.im|) ^ A₂ * ‖mellinW W s₂‖) *
          ((1 + |s₃.im|) ^ A₃ * ‖mellinW W s₃‖) := by gcongr
    _ = (K * y ^ (3 / 4 : ℝ) * max (x ^ (c' + c')) (x ^ (c₁ + c')) *
          ((1 + |s₂.im|) ^ A₂ * ‖mellinW W s₂‖) *
          ((1 + |s₃.im|) ^ A₃ * ‖mellinW W s₃‖) * Cm1_strip) / (1 + t ^ 2) := by ring
    _ ≤ B₁ / (1 + t ^ 2) :=
        div_le_div_of_nonneg_right (by dsimp only [B₁]; linarith) (by positivity)

private lemma termR_inner_shift_bound (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {x y ε₀ c₁ c₂ K A₁ A₂ A₃ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 4) (hc₁ : 1 < c₁) (hc₂ : 1 < c₂) (hsum : c₁ + c₂ < 9 / 4)
    (hK : 0 < K)
    (hbd : ∀ {σ₁ σ₂ : ℝ},
      σ₁ ∈ Set.Icc (1 / 2 + ε₀ / 2) c₁ → σ₂ ∈ Set.Icc (1 / 2 + ε₀ / 2) c₂ →
      ∀ t₁ t₂ t₃ : ℝ,
        ‖termRKernel W x y ((σ₁ : ℂ) + (t₁ : ℂ) * Complex.I)
            ((σ₂ : ℂ) + (t₂ : ℂ) * Complex.I) (((3 / 4 : ℝ) : ℂ) + (t₃ : ℂ) * Complex.I)‖ ≤
          K * y ^ (3 / 4 : ℝ) * x ^ (σ₁ + σ₂) *
            ((1 + |t₁|) ^ A₁ * ‖mellinW W ((σ₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
            ((1 + |t₂|) ^ A₂ * ‖mellinW W ((σ₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖) *
            ((1 + |t₃|) ^ A₃ * ‖mellinW W (((3 / 4 : ℝ) : ℂ) + (t₃ : ℂ) * Complex.I)‖))
    {s₃ : ℂ} (hs₃ : s₃.re = 3 / 4) :
    let c' : ℝ := 1 / 2 + ε₀ / 2
    let I₁ := ∫ t₁ : ℝ, (1 + |t₁|) ^ A₁ * ‖mellinW W ((c' : ℂ) + (t₁ : ℂ) * Complex.I)‖
    let I₂ := ∫ t₂ : ℝ, (1 + |t₂|) ^ A₂ * ‖mellinW W ((c' : ℂ) + (t₂ : ℂ) * Complex.I)‖
    ‖doubleVerticalIntegral (fun s₁ s₂ ↦ termRKernel W x y s₁ s₂ s₃) c₁ c₂‖ ≤
      ((2 * Real.pi)⁻¹ ^ 2 * K * y ^ (3 / 4 : ℝ) * x ^ (1 + ε₀) * I₂ * I₁) *
        ((1 + |s₃.im|) ^ A₃ * ‖mellinW W s₃‖) := by
  intro c' I₁ I₂
  have hc'_lo : 1 / 2 < c' := by dsimp only [c']; linarith
  have hc'1 : c' < 1 := by dsimp only [c']; linarith
  have hc'c₁ : c' < c₁ := hc'1.trans hc₁
  have hc'c₂ : c' < c₂ := hc'1.trans hc₂
  have hs₃_eq : s₃ = ((3 / 4 : ℝ) : ℂ) + (s₃.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hs₃]
  obtain ⟨Cm2_strip, hCm2, hm2_strip⟩ := exists_decay_sq_of_mellin_poly hW_diff hW_supp hW_pos
    hc'c₂.le A₂
  obtain ⟨Cm1_strip, hCm1, hm1_strip⟩ := exists_decay_sq_of_mellin_poly hW_diff hW_supp hW_pos
    hc'c₁.le A₁
  have hshift_s2 : ∀ s₁ : ℂ, s₁.re = c₁ →
      verticalIntegral (fun s₂ ↦ termRKernel W x y s₁ s₂ s₃) c₂ =
        verticalIntegral (fun s₂ ↦ termRKernel W x y s₁ s₂ s₃) c' :=
    fun s₁ hs₁ ↦ termR_inner_shift_s2 hRH hW_diff hW_supp hW_pos hx hy hε₀ hε₀_le hc₁ hc₂ hsum
      hbd hm2_strip hK hCm2 hs₁ hs₃
  have hcont_c₁c' : Continuous fun p : ℝ × ℝ ↦
      termRKernel W x y ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I)
        ((c' : ℂ) + (p.2 : ℂ) * Complex.I) s₃ :=
    termRKernel_continuous_of hRH hW_diff hW_supp hW_pos hx hy (by fun_prop) (by fun_prop)
      continuous_const (fun _ ↦ by simpa using by linarith) (fun _ ↦ by simpa using by linarith)
      (fun _ ↦ by simpa using hc'_lo) (fun _ ↦ by simpa using hc'1.trans (by norm_num))
      (fun _ ↦ hs₃) (fun _ ↦ by simpa using by dsimp only [c']; linarith)
  have hbd_c₁c' : ∃ M B₁ B₂ : ℝ, 0 ≤ M ∧ ∀ t₁ t₂ : ℝ,
      ‖termRKernel W x y ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)
          ((c' : ℂ) + (t₂ : ℂ) * Complex.I) s₃‖ ≤
        M * ((1 + |t₁|) ^ B₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
          ((1 + |t₂|) ^ B₂ * ‖mellinW W ((c' : ℂ) + (t₂ : ℂ) * Complex.I)‖) := by
    refine ⟨K * y ^ (3 / 4 : ℝ) * x ^ (c₁ + c') * ((1 + |s₃.im|) ^ A₃ * ‖mellinW W s₃‖),
      A₁, A₂, by positivity, fun t₁ t₂ ↦ ?_⟩
    have h1 := hbd ⟨hc'c₁.le, le_rfl⟩ ⟨le_rfl, hc'c₂.le⟩ t₁ t₂ s₃.im
    rw [← hs₃_eq] at h1
    exact h1.trans_eq (by ring)
  have hswap12 := doubleVerticalIntegral_swap
    (F := fun s₁ s₂ ↦ termRKernel W x y s₁ s₂ s₃)
    (integrable_prod_of_continuous_of_mellin_bound hW_diff hW_supp hW_pos
      (G := fun s₁ s₂ ↦ termRKernel W x y s₁ s₂ s₃) hcont_c₁c' hbd_c₁c')
  change doubleVerticalIntegral (fun s₁ s₂ ↦ termRKernel W x y s₁ s₂ s₃) c₁ c' = _ at hswap12
  have hshift_s1 : ∀ s₂ : ℂ, s₂.re = c' →
      verticalIntegral (fun s₁ ↦ termRKernel W x y s₁ s₂ s₃) c₁ =
        verticalIntegral (fun s₁ ↦ termRKernel W x y s₁ s₂ s₃) c' :=
    fun s₂ hs₂ ↦ termR_inner_shift_s1 hRH hW_diff hW_supp hW_pos hx hy hε₀ hε₀_le hc₁ hc₂ hsum
      hbd hm1_strip hK hCm1 hs₂ hs₃
  rw [doubleVerticalIntegral_def, verticalIntegral_congr_of_re hshift_s2,
    ← doubleVerticalIntegral_def, hswap12, doubleVerticalIntegral_def,
    verticalIntegral_congr_of_re hshift_s1, ← doubleVerticalIntegral_def]
  have hfinal : ∀ t₂ t₁ : ℝ,
      ‖termRKernel W x y ((c' : ℂ) + (t₁ : ℂ) * Complex.I)
          ((c' : ℂ) + (t₂ : ℂ) * Complex.I) s₃‖ ≤
        (K * y ^ (3 / 4 : ℝ) * x ^ (1 + ε₀) * ((1 + |s₃.im|) ^ A₃ * ‖mellinW W s₃‖)) *
          ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c' : ℂ) + (t₂ : ℂ) * Complex.I)‖) *
          ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c' : ℂ) + (t₁ : ℂ) * Complex.I)‖) := by
    intro t₂ t₁
    have h1 := hbd ⟨le_rfl, hc'c₁.le⟩ ⟨le_rfl, hc'c₂.le⟩ t₁ t₂ s₃.im
    rw [← hs₃_eq, show c' + c' = 1 + ε₀ by dsimp only [c']; ring] at h1
    exact h1.trans_eq (by ring)
  exact (norm_doubleVerticalIntegral_le_of_mellin_bound hW_diff hW_supp hW_pos
    (G := fun s₂ s₁ ↦ termRKernel W x y s₁ s₂ s₃) (c₁ := c') (c₂ := c') hfinal).trans_eq
    (by dsimp only [I₁, I₂]; ring)

/-- **Upper bound for `termR`**: assuming `RiemannHypothesis`, for `0 < ε₀ ≤ 1 / 4`,
`1 < c₁`, `1 < c₂`, and `c₁ + c₂ < 9 / 4`, swapping `s₃` outside and shifting `(s₁, s₂)` down to
`1 / 2 + ε₀ / 2` yields `‖termR W x y c₁ c₂ (3 / 4)‖ ≤ C * y^{3/4} * x^{1 + ε₀}`. -/
theorem termR_estimate_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {ε₀ c₁ c₂ : ℝ} (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 4) (hc₁ : 1 < c₁) (hc₂ : 1 < c₂)
    (hsum : c₁ + c₂ < 9 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ‖termR W x y c₁ c₂ (3 / 4)‖ ≤ C * y ^ (3 / 4 : ℝ) * x ^ (1 + ε₀) := by
  let c' : ℝ := 1 / 2 + ε₀ / 2
  obtain ⟨K, A₁, A₂, A₃, hK, _, _, _, hbd⟩ :=
    termRKernel_strip_bound (W := W) hRH hε₀ hε₀_le hc₁ hc₂ hsum
  let I₁ := ∫ t₁ : ℝ, (1 + |t₁|) ^ A₁ * ‖mellinW W ((c' : ℂ) + (t₁ : ℂ) * Complex.I)‖
  let I₂ := ∫ t₂ : ℝ, (1 + |t₂|) ^ A₂ * ‖mellinW W ((c' : ℂ) + (t₂ : ℂ) * Complex.I)‖
  let I₃ := ∫ t₃ : ℝ, (1 + |t₃|) ^ A₃ * ‖mellinW W (((3 / 4 : ℝ) : ℂ) + (t₃ : ℂ) * Complex.I)‖
  let C : ℝ := (2 * Real.pi)⁻¹ ^ 3 * K * I₂ * I₁ * I₃ + 1
  have _hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ by positivity
  have _hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ by positivity
  have _hI₃_nn : 0 ≤ I₃ := integral_nonneg fun _ ↦ by positivity
  refine ⟨C, by positivity, fun x y hx hy ↦ ?_⟩
  rw [termR_eq_tripleIntegral hc₁ hc₂,
    termR_swap23_and_13 hRH hW_diff hW_supp hW_pos hx hy hε₀ hε₀_le hc₁ hc₂ hsum hK
      (fun h₁ h₂ t₁ t₂ t₃ ↦ hbd hx hy h₁ h₂ t₁ t₂ t₃)]
  have houter := norm_verticalIntegral_le_of_mellin_bound hW_diff hW_supp hW_pos (c := 3 / 4)
    (G := fun s₃ ↦ doubleVerticalIntegral (fun s₁ s₂ ↦ termRKernel W x y s₁ s₂ s₃) c₁ c₂)
    (M := (2 * Real.pi)⁻¹ ^ 2 * K * y ^ (3 / 4 : ℝ) * x ^ (1 + ε₀) * I₂ * I₁) (A := A₃)
    fun t₃ ↦ by
      have him : (((3 / 4 : ℝ) : ℂ) + (t₃ : ℂ) * Complex.I).im = t₃ := by simp
      have hre : (((3 / 4 : ℝ) : ℂ) + (t₃ : ℂ) * Complex.I).re = 3 / 4 := by simp
      have hinner := termR_inner_shift_bound hRH hW_diff hW_supp hW_pos hx hy hε₀ hε₀_le hc₁ hc₂
        hsum hK (fun h₁ h₂ t₁ t₂ t₃ ↦ hbd hx hy h₁ h₂ t₁ t₂ t₃) hre
      rw [him] at hinner
      exact hinner
  refine houter.trans ?_
  have hyx_nn : 0 ≤ y ^ (3 / 4 : ℝ) * x ^ (1 + ε₀) :=
    mul_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg hx.le _)
  calc (2 * Real.pi)⁻¹ *
        ((2 * Real.pi)⁻¹ ^ 2 * K * y ^ (3 / 4 : ℝ) * x ^ (1 + ε₀) * I₂ * I₁) * I₃
      = ((2 * Real.pi)⁻¹ ^ 3 * K * I₂ * I₁ * I₃) * (y ^ (3 / 4 : ℝ) * x ^ (1 + ε₀)) := by
          dsimp only [I₁, I₂, I₃]; ring
    _ ≤ C * (y ^ (3 / 4 : ℝ) * x ^ (1 + ε₀)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hyx_nn
    _ = C * y ^ (3 / 4 : ℝ) * x ^ (1 + ε₀) := by ring

end TermREstimates

end Papers.arxiv_2506_18395

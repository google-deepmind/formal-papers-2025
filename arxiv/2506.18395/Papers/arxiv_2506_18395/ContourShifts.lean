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

public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2506_18395.IntegralRepresentation
public import Papers.arxiv_2506_18395.ZetaEstimates

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ContourShift
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Contour Shifts, Fubini Swaps, and Section 3.1 Moment Decomposition

This module provides reusable vertical contour-shift wrappers (across a simple pole and on
holomorphic strips), vertical-line Fubini exchange and product-integrability helpers, conditional
polynomial strip bounds and continuity for the auxiliary integral `ramanujanH`, the four-pole
`s₃` contour shift for `ramanujanH`, and the resulting Section 3.1 decomposition of
`smoothedSecondMoment W x y` into `C₁ + C₂ + C₃ + C₄ + R`.

## Main declarations

- `Papers.arxiv_2506_18395.one_add_abs_add_le`,
  `Papers.arxiv_2506_18395.one_add_abs_sub_le`: submultiplicative bounds for `1 + |a ± b|`.
- `Papers.arxiv_2506_18395.verticalIntegral_shift_simple_pole`,
  `Papers.arxiv_2506_18395.verticalIntegral_shift_no_pole`: single-pole and pole-free vertical
  contour-shift theorems for `verticalIntegral`.
- `Papers.arxiv_2506_18395.doubleVerticalIntegral_swap`,
  `Papers.arxiv_2506_18395.integrable_prod_of_continuous_of_mellin_bound`,
  `Papers.arxiv_2506_18395.verticalIntegrable_inner_of_continuous_of_mellin_bound`,
  `Papers.arxiv_2506_18395.verticalIntegrable_outer_of_continuous_of_mellin_bound`: Fubini swap
  and vertical integrability helpers under Mellin-weighted polynomial bounds.
- `Papers.arxiv_2506_18395.exists_norm_ramanujanH_le_of_rh`,
  `Papers.arxiv_2506_18395.exists_norm_ramanujanH_le_on_lines_of_rh`,
  `Papers.arxiv_2506_18395.continuousOn_ramanujanH_of_rh`,
  `Papers.arxiv_2506_18395.continuous_ramanujanH_vertical_of_rh`: conditional strip growth
  bounds and continuity for `ramanujanH` on the shifted `s₃`-line.
- `Papers.arxiv_2506_18395.ramanujanH_shift_of_rh`: Section 3.1 contour shift of `ramanujanH` from
  `Re s₃ = c₃ > 1` to `Re s₃ = c₃'` across the four simple poles `1`, `2 - s₂`, `2 - s₁`, and
  `3 - s₁ - s₂`.
- `Papers.arxiv_2506_18395.smoothedSecondMoment_eq_sum_terms_of_rh`: Section 3.1 decomposition
  `smoothedSecondMoment W x y = termC1 + termC2 + termC3 + termC4 + termR` under
  `RiemannHypothesis`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.18395v3`), Section 3.1
(`Expression for C(x, y)`), including eq. `(3.1)`.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2506_18395

/-! ### Elementary bounds, contour-shift wrappers, and Fubini helpers -/

section ContourShiftAndFubiniHelpers

/-- Submultiplicative bound `1 + |a + b| ≤ (1 + |a|) * (1 + |b|)`. -/
theorem one_add_abs_add_le (a b : ℝ) : 1 + |a + b| ≤ (1 + |a|) * (1 + |b|) := by
  nlinarith [abs_add_le a b, abs_nonneg a, abs_nonneg b]

/-- Submultiplicative bound `1 + |a - b| ≤ (1 + |a|) * (1 + |b|)`. -/
theorem one_add_abs_sub_le (a b : ℝ) : 1 + |a - b| ≤ (1 + |a|) * (1 + |b|) := by
  simpa only [sub_eq_add_neg, abs_neg] using one_add_abs_add_le a (-b)

private lemma rpow_one_add_abs_add_le {A : ℝ} (hA : 0 ≤ A) (a b : ℝ) :
    (1 + |a + b|) ^ A ≤ (1 + |a|) ^ A * (1 + |b|) ^ A := by
  rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 + |a|) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (one_add_abs_add_le a b) hA

private lemma rpow_one_add_abs_sub_le {A : ℝ} (hA : 0 ≤ A) (a b : ℝ) :
    (1 + |a - b|) ^ A ≤ (1 + |a|) ^ A * (1 + |b|) ^ A := by
  rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 + |a|) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (one_add_abs_sub_le a b) hA

private lemma rpow_one_add_abs_two_mul_add_le {A : ℝ} (hA : 0 ≤ A) (t u v : ℝ) :
    (1 + |2 * t + (u + v)|) ^ A ≤ 2 ^ A * (1 + |u|) ^ A * (1 + |v|) ^ A * (1 + |t|) ^ A := by
  have h2t : 1 + |2 * t| ≤ 2 * (1 + |t|) := by rw [abs_mul, abs_of_pos zero_lt_two]; linarith
  have h1 : 1 + |2 * t + (u + v)| ≤ (1 + |t|) * (2 * ((1 + |u|) * (1 + |v|))) :=
    (one_add_abs_add_le _ _).trans
      ((mul_le_mul h2t (one_add_abs_add_le u v) (by positivity) (by positivity)).trans_eq
        (by ring))
  have h := Real.rpow_le_rpow (by positivity) h1 hA
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)] at h
  exact h.trans_eq (by ring)

/-- Wrapper around `TauCeti.LFunctions.vertical_contour_shift_simple_pole` expressed in terms of
`verticalIntegral`. -/
theorem verticalIntegral_shift_simple_pole {Φ Ψ : ℂ → ℂ} {a b : ℝ} {s₀ R : ℂ}
    (hab : a < b) (hs₀_lo : a < s₀.re) (hs₀_hi : s₀.re < b) (ha2 : -2 < a)
    (hΨ_diff : DifferentiableOn ℂ Ψ (Complex.re ⁻¹' Set.Icc a b))
    (hΨ_eq : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s ≠ s₀ →
      Ψ s = Φ s - R * ((s - s₀)⁻¹ - (s + 2)⁻¹))
    (hdecay : ∃ B T₀ : ℝ, 0 < B ∧ |s₀.im| + 1 ≤ T₀ ∧
      ∀ σ t : ℝ, σ ∈ Set.Icc a b → T₀ ≤ |t| →
        ‖Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B / (1 + t ^ 2)) :
    Integrable (fun t : ℝ ↦ Φ ((b : ℂ) + (t : ℂ) * Complex.I)) ∧
    Integrable (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * Complex.I)) ∧
    verticalIntegral Φ b = R + verticalIntegral Φ a := by
  obtain ⟨hb, ha, heq⟩ := TauCeti.LFunctions.vertical_contour_shift_simple_pole
    hab hs₀_lo hs₀_hi ha2 hΨ_diff hΨ_eq hdecay
  refine ⟨hb, ha, ?_⟩
  rw [verticalIntegral_def, verticalIntegral_def]
  have hpi : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by push_cast; simp [one_div]
  rwa [← hpi]

/-- Pole-free vertical contour shift for `verticalIntegral` across any strip `a < b` (without
requiring `-2 < a`). -/
theorem verticalIntegral_shift_no_pole {Φ : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (hΦ_diff : DifferentiableOn ℂ Φ (Complex.re ⁻¹' Set.Icc a b))
    (hdecay : ∃ B T₀ : ℝ, 0 < B ∧
      ∀ σ t : ℝ, σ ∈ Set.Icc a b → T₀ ≤ |t| →
        ‖Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B / (1 + t ^ 2)) :
    Integrable (fun t : ℝ ↦ Φ ((b : ℂ) + (t : ℂ) * Complex.I)) ∧
    Integrable (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * Complex.I)) ∧
    verticalIntegral Φ b = verticalIntegral Φ a := by
  obtain ⟨B, T₀, hB, hdec⟩ := hdecay
  let δ : ℝ := a - 1; let b' : ℝ := 1 + (b - a); let s₀' : ℂ := ((1 + (b - a) / 2 : ℝ) : ℂ)
  let Φ' : ℂ → ℂ := fun w ↦ Φ (w + (δ : ℂ))
  have ha'b' : (1 : ℝ) < b' := by dsimp only [b']; linarith
  have hs₀'_lo : (1 : ℝ) < s₀'.re := by simp only [s₀', Complex.ofReal_re]; linarith
  have hs₀'_hi : s₀'.re < b' := by simp only [b', s₀', Complex.ofReal_re]; linarith
  have hΦ'_diff : DifferentiableOn ℂ Φ' (Complex.re ⁻¹' Set.Icc 1 b') := by
    refine hΦ_diff.comp (differentiable_id.add_const (δ : ℂ)).differentiableOn fun w hw ↦ ?_
    change w.re ∈ Set.Icc 1 b' at hw; change (w + (δ : ℂ)).re ∈ Set.Icc a b
    simp only [Complex.add_re, Complex.ofReal_re, δ]; dsimp only [b'] at hw
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hΦ'_dec : ∃ B' T₀' : ℝ, 0 < B' ∧ |s₀'.im| + 1 ≤ T₀' ∧
      ∀ σ t : ℝ, σ ∈ Set.Icc 1 b' → T₀' ≤ |t| →
        ‖Φ' ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B' / (1 + t ^ 2) := by
    refine ⟨B, max T₀ 1, hB, by simp [s₀'], fun σ t hσ ht ↦ ?_⟩
    have hσ_mem : σ + δ ∈ Set.Icc a b := by
      dsimp only [b', δ] at hσ ⊢; exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    rw [show Φ' ((σ : ℂ) + (t : ℂ) * Complex.I) = Φ (((σ + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) by
      dsimp only [Φ']; push_cast; ring_nf]
    exact hdec (σ + δ) t hσ_mem ((le_max_left T₀ 1).trans ht)
  obtain ⟨hb', ha', heq⟩ := verticalIntegral_shift_simple_pole (Φ := Φ') (Ψ := Φ') (R := 0)
    ha'b' hs₀'_lo hs₀'_hi (by norm_num) hΦ'_diff (fun _ _ _ _ ↦ by simp) hΦ'_dec
  have hcb : ∀ t : ℝ, Φ' ((b' : ℂ) + (t : ℂ) * Complex.I) = Φ ((b : ℂ) + (t : ℂ) * Complex.I) :=
    fun t ↦ by dsimp only [Φ', b', δ]; congr 1; push_cast; ring
  have hca : ∀ t : ℝ, Φ' (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      Φ ((a : ℂ) + (t : ℂ) * Complex.I) := fun t ↦ by
    dsimp only [Φ', δ]; congr 1; push_cast; ring
  have hv_b : verticalIntegral Φ' b' = verticalIntegral Φ b := by
    rw [verticalIntegral_def, verticalIntegral_def]; congr 1
    exact integral_congr_ae (.of_forall hcb)
  have hv_a : verticalIntegral Φ' 1 = verticalIntegral Φ a := by
    rw [verticalIntegral_def, verticalIntegral_def]; congr 1
    exact integral_congr_ae (.of_forall hca)
  refine ⟨hb'.congr (.of_forall hcb), ha'.congr (.of_forall hca), ?_⟩
  rw [zero_add, hv_b, hv_a] at heq; exact heq

/-- Fubini swap for `doubleVerticalIntegral` under joint product integrability. -/
theorem doubleVerticalIntegral_swap {F : ℂ → ℂ → ℂ} {c₁ c₂ : ℝ}
    (hF : Integrable (Function.uncurry fun t₁ t₂ : ℝ ↦
        F ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I))
      (MeasureTheory.volume.prod MeasureTheory.volume)) :
    doubleVerticalIntegral F c₁ c₂ = doubleVerticalIntegral (fun s₂ s₁ ↦ F s₁ s₂) c₂ c₁ := by
  rw [doubleVerticalIntegral_def, doubleVerticalIntegral_def, verticalIntegral_def,
    verticalIntegral_def]
  simp_rw [verticalIntegral_def, integral_const_mul, ← mul_assoc]
  rw [MeasureTheory.integral_integral_swap hF]

/-- Product integrability on `ℝ × ℝ` from continuity and a product bound in terms of
`mellinW`. -/
theorem integrable_prod_of_continuous_of_mellin_bound {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {c₁ c₂ : ℝ} {G : ℂ → ℂ → ℂ}
    (hcont : Continuous fun p : ℝ × ℝ ↦
      G ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I))
    (hbd : ∃ C A₁ A₂ : ℝ, 0 ≤ C ∧ ∀ t₁ t₂ : ℝ,
      ‖G ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        C * ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
          ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖)) :
    Integrable (Function.uncurry fun t₁ t₂ : ℝ ↦
        G ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
  obtain ⟨C, A₁, A₂, _, hle⟩ := hbd
  have hm₁ := integrable_one_add_abs_rpow_mul_norm_mellinW hW_diff hW_supp hW_pos c₁ A₁
  have hm₂ := integrable_one_add_abs_rpow_mul_norm_mellinW hW_diff hW_supp hW_pos c₂ A₂
  have hprod : Integrable (fun p : ℝ × ℝ ↦
      C * (((1 + |p.1|) ^ A₁ * ‖mellinW W ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I)‖) *
        ((1 + |p.2|) ^ A₂ * ‖mellinW W ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I)‖)))
      (MeasureTheory.volume.prod MeasureTheory.volume) := (hm₁.mul_prod hm₂).const_mul C
  refine hprod.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Function.uncurry_apply_pair, ← mul_assoc]; exact hle p.1 p.2

/-- Inner vertical integrability from joint continuity and a Mellin-weighted product bound. -/
theorem verticalIntegrable_inner_of_continuous_of_mellin_bound {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {c₁ c₂ : ℝ} {G : ℂ → ℂ → ℂ}
    (hcont : Continuous fun p : ℝ × ℝ ↦
      G ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I))
    (hbd : ∃ C A₁ A₂ : ℝ, 0 ≤ C ∧ ∀ t₁ t₂ : ℝ,
      ‖G ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        C * ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
          ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖)) :
    ∀ t₁ : ℝ, Complex.VerticalIntegrable
      (fun s₂ ↦ G ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) s₂) c₂ := by
  obtain ⟨C, A₁, A₂, _, hle⟩ := hbd
  have hm₂ := integrable_one_add_abs_rpow_mul_norm_mellinW hW_diff hW_supp hW_pos c₂ A₂
  intro t₁
  have hcont₁ : Continuous fun t₂ : ℝ ↦
      G ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I) :=
    hcont.comp ((continuous_const (y := t₁)).prodMk continuous_id)
  refine (hm₂.const_mul
    (C * ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖))).mono'
    hcont₁.aestronglyMeasurable (Eventually.of_forall fun t₂ ↦ hle t₁ t₂)

/-- Outer vertical integrability of `s₁ ↦ verticalIntegral (fun s₂ ↦ G s₁ s₂) c₂` from joint
continuity and a Mellin-weighted product bound. -/
theorem verticalIntegrable_outer_of_continuous_of_mellin_bound {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {c₁ c₂ : ℝ} {G : ℂ → ℂ → ℂ}
    (hcont : Continuous fun p : ℝ × ℝ ↦
      G ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I))
    (hbd : ∃ C A₁ A₂ : ℝ, 0 ≤ C ∧ ∀ t₁ t₂ : ℝ,
      ‖G ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        C * ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
          ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖)) :
    Complex.VerticalIntegrable (fun s₁ ↦ verticalIntegral (fun s₂ ↦ G s₁ s₂) c₂) c₁ := by
  have hout := (integrable_prod_of_continuous_of_mellin_bound hW_diff hW_supp hW_pos hcont
    hbd).integral_prod_left.const_mul (2 * Real.pi : ℂ)⁻¹
  change Complex.VerticalIntegrable
    (fun s₁ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ t₂ : ℝ, G s₁ ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)) c₁ at hout
  simpa only [← verticalIntegral_def] using hout

private lemma norm_inv_sub_add_two_le {a b : ℝ} (ha : -2 < a) (s₀ : ℂ) :
    ∃ B : ℝ, 0 < B ∧ ∀ σ t : ℝ, σ ∈ Set.Icc a b → 2 * |s₀.im| + 2 ≤ |t| →
      ‖((σ : ℂ) + (t : ℂ) * Complex.I - s₀)⁻¹ -
        ((σ : ℂ) + (t : ℂ) * Complex.I + 2)⁻¹‖ ≤ B / (1 + t ^ 2) := by
  refine ⟨4 * ‖(2 : ℂ) + s₀‖ + 1, by positivity, fun σ t hσ ht ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs₀_ne : s - s₀ ≠ 0 := fun h ↦ by
    have him : t = s₀.im := sub_eq_zero.mp (by simpa [s] using congrArg Complex.im h)
    linarith [abs_nonneg s₀.im, congrArg abs him]
  have hs2_ne : s + 2 ≠ 0 := fun h ↦ by
    have hre : σ + 2 = 0 := by simpa [s] using congrArg Complex.re h
    linarith [hσ.1]
  have heq : (s - s₀)⁻¹ - (s + 2)⁻¹ = (2 + s₀) / ((s - s₀) * (s + 2)) := by
    rw [inv_sub_inv hs₀_ne hs2_ne]; congr 1; ring
  have ht2 : 2 ≤ |t| := by linarith [abs_nonneg s₀.im]
  have hnorm1 : |t| / 2 ≤ ‖s - s₀‖ :=
    (by linarith [abs_sub_abs_le_abs_sub t s₀.im] : |t| / 2 ≤ |t - s₀.im|).trans
      (by simpa [s] using Complex.abs_im_le_norm (s - s₀))
  have hnorm2 : |t| ≤ ‖s + 2‖ := by simpa [s] using Complex.abs_im_le_norm (s + 2)
  have h1t2 : 1 + t ^ 2 ≤ 2 * |t| ^ 2 := by rw [sq_abs]; nlinarith [sq_abs t]
  have hden_ge : (1 + t ^ 2) / 4 ≤ ‖s - s₀‖ * ‖s + 2‖ := by
    have hmul := mul_le_mul hnorm1 hnorm2 (by linarith) (norm_nonneg _); linarith
  have hden_pos : 0 < ‖s - s₀‖ * ‖s + 2‖ := by positivity
  rw [heq, norm_div, norm_mul, div_le_div_iff₀ hden_pos (by positivity)]
  calc ‖(2 : ℂ) + s₀‖ * (1 + t ^ 2) = (4 * ‖(2 : ℂ) + s₀‖) * ((1 + t ^ 2) / 4) := by ring
    _ ≤ (4 * ‖(2 : ℂ) + s₀‖ + 1) * ((1 + t ^ 2) / 4) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (4 * ‖(2 : ℂ) + s₀‖ + 1) * (‖s - s₀‖ * ‖s + 2‖) := by gcongr

private lemma verticalIntegral_inv_sub_add_two {a b : ℝ} (ha : -2 < a) {s₀ : ℂ}
    (hs₀_lo : a < s₀.re) (hs₀_hi : s₀.re < b) :
    Integrable (fun t : ℝ ↦
        (((b : ℂ) + (t : ℂ) * Complex.I - s₀)⁻¹ -
          ((b : ℂ) + (t : ℂ) * Complex.I + 2)⁻¹)) ∧
      Integrable (fun t : ℝ ↦
        (((a : ℂ) + (t : ℂ) * Complex.I - s₀)⁻¹ -
          ((a : ℂ) + (t : ℂ) * Complex.I + 2)⁻¹)) ∧
      verticalIntegral (fun s : ℂ ↦ (s - s₀)⁻¹ - (s + 2)⁻¹) b =
        1 + verticalIntegral (fun s : ℂ ↦ (s - s₀)⁻¹ - (s + 2)⁻¹) a := by
  obtain ⟨B, hB, hdec⟩ := norm_inv_sub_add_two_le (b := b) ha s₀
  exact verticalIntegral_shift_simple_pole
    (Φ := fun s : ℂ ↦ (s - s₀)⁻¹ - (s + 2)⁻¹) (Ψ := fun _ ↦ (0 : ℂ)) (R := 1)
    (hs₀_lo.trans hs₀_hi) hs₀_lo hs₀_hi ha (differentiableOn_const (0 : ℂ))
    (fun _ _ _ _ ↦ by simp) ⟨B, 2 * |s₀.im| + 2, hB, by linarith [abs_nonneg s₀.im], hdec⟩

end ContourShiftAndFubiniHelpers

/-! ### Holomorphic continuation, strip growth bounds, and continuity of `ramanujanH` -/

section RamanujanHStripBounds

private noncomputable def ramanujanHIntegrand (W : ℝ → ℝ) (s₁ s₂ s₃ : ℂ) (y : ℝ) : ℂ :=
  riemannZeta s₃ * riemannZeta (s₃ + s₁ - 1) * riemannZeta (s₃ + s₂ - 1) *
    riemannZeta (s₃ + s₁ + s₂ - 2) * invRiemannZetaAnalytic (2 * s₃ + s₁ + s₂ - 2) *
    mellinW W s₃ * (y : ℂ) ^ s₃

private lemma ramanujanH_eq_verticalIntegral_invAnalytic (W : ℝ → ℝ) (s₁ s₂ : ℂ) (y c₃ : ℝ) :
    ramanujanH W s₁ s₂ y c₃ =
      verticalIntegral (fun s₃ ↦ ramanujanHIntegrand W s₁ s₂ s₃ y) c₃ := by
  rw [ramanujanH_def, verticalIntegral_def, verticalIntegral_def]
  congr 1
  refine integral_congr_ae ?_
  have hne : ∀ᵐ t : ℝ, t ≠ -(s₁.im + s₂.im) / 2 := ae_iff.2 (by simp)
  filter_upwards [hne] with t ht
  set s₃ : ℂ := (c₃ : ℂ) + (t : ℂ) * Complex.I
  have hw_ne : 2 * s₃ + s₁ + s₂ - 2 ≠ 1 := fun hw ↦ by
    have him := congrArg Complex.im hw
    simp only [s₃, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.ofReal_im, Complex.I_im, Complex.ofReal_re, Complex.I_re,
      mul_zero, add_zero, zero_mul, mul_one, zero_add, Complex.one_im] at him
    apply ht; linarith
  simp only [ramanujanHIntegrand]
  rw [invRiemannZetaAnalytic_eq_inv hw_ne]
  ring

private lemma norm_cpow_ofReal_le_max {y a b σ t : ℝ} (hy : 0 < y) (hσ : σ ∈ Set.Icc a b) :
    ‖(y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ max (y ^ a) (y ^ b) := by
  have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, hre]
  rcases le_or_gt 1 y with hy1 | hy1
  · exact (Real.rpow_le_rpow_of_exponent_le hy1 hσ.2).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hy hy1.le hσ.1).trans (le_max_left _ _)

private lemma norm_invZeta_two_add_le (hRH : RiemannHypothesis) {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    ∃ C₄ A₄ : ℝ, 0 < C₄ ∧ 0 ≤ A₄ ∧ ∀ (s₁ s₂ : ℂ) (σ t : ℝ),
      σ₀ ≤ 2 * σ + s₁.re + s₂.re - 2 →
      ‖invRiemannZetaAnalytic (2 * ((σ : ℂ) + (t : ℂ) * Complex.I) + s₁ + s₂ - 2)‖ ≤
        C₄ * 2 ^ A₄ * (1 + |s₁.im|) ^ A₄ * (1 + |s₂.im|) ^ A₄ * (1 + |t|) ^ A₄ := by
  obtain ⟨C₄, A₄, hC₄, hA₄, hζ₄⟩ := exists_norm_invRiemannZetaAnalytic_le_of_rh_ge hRH hσ₀
  refine ⟨C₄, A₄, hC₄, hA₄, fun s₁ s₂ σ t hre ↦ ?_⟩
  set s₃ : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hre' : σ₀ ≤ (2 * s₃ + s₁ + s₂ - 2).re := by
    simp only [s₃, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, mul_zero, zero_mul, sub_zero, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_one, add_zero]
    exact hre
  have hbd := hζ₄ (2 * s₃ + s₁ + s₂ - 2) hre'
  rw [show (2 * s₃ + s₁ + s₂ - 2).im = 2 * t + (s₁.im + s₂.im) by simp [s₃]; ring] at hbd
  exact hbd.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_two_mul_add_le hA₄ t s₁.im s₂.im)
    hC₄.le).trans_eq (by ring))

private lemma rpow_add3 {x : ℝ} (hx : 0 < x) (a₀ a₁ a₂ : ℝ) :
    x ^ a₀ * x ^ a₁ * x ^ a₂ = x ^ (a₀ + a₁ + a₂) := by
  rw [Real.rpow_add hx, Real.rpow_add hx]

private lemma rpow_add5 {x : ℝ} (hx : 0 < x) (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    x ^ a₀ * x ^ a₁ * x ^ a₂ * x ^ a₃ * x ^ a₄ = x ^ (a₀ + a₁ + a₂ + a₃ + a₄) := by
  rw [Real.rpow_add hx, Real.rpow_add hx, Real.rpow_add hx, Real.rpow_add hx]

private lemma exists_norm_ramanujanHIntegrand_decay_on_strip (hRH : RiemannHypothesis)
    {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {s₁ s₂ : ℂ} {y a b : ℝ} (hy : 0 < y) (hab : a ≤ b)
    (hσ₀ : 1 / 2 < 2 * a + s₁.re + s₂.re - 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ σ t : ℝ, σ ∈ Set.Icc a b → |s₁.im| + |s₂.im| + 2 ≤ |t| →
      ‖ramanujanHIntegrand W s₁ s₂ ((σ : ℂ) + (t : ℂ) * Complex.I) y‖ ≤ B / (1 + t ^ 2) := by
  obtain ⟨C₀, A₀, hC₀, _, hζ₀⟩ := exists_norm_riemannZeta_le_on_strip_one_le_im a b
  obtain ⟨C₁, A₁, hC₁, hA₁, hζ₁⟩ :=
    exists_norm_riemannZeta_le_on_strip_one_le_im (a + s₁.re - 1) (b + s₁.re - 1)
  obtain ⟨C₂, A₂, hC₂, hA₂, hζ₂⟩ :=
    exists_norm_riemannZeta_le_on_strip_one_le_im (a + s₂.re - 1) (b + s₂.re - 1)
  obtain ⟨C₃, A₃, hC₃, hA₃, hζ₃⟩ :=
    exists_norm_riemannZeta_le_on_strip_one_le_im (a + s₁.re + s₂.re - 2) (b + s₁.re + s₂.re - 2)
  obtain ⟨C₄, A₄, hC₄, _, hζ₄⟩ := norm_invZeta_two_add_le hRH hσ₀
  let A : ℝ := A₀ + A₁ + A₂ + A₃ + A₄; let E : ℕ := ⌈A⌉₊ + 2
  obtain ⟨C₅, hC₅, hmW⟩ := mellinW_vertical_decay hW_diff hW_supp hW_pos hab E
  let M : ℝ := C₀ * (C₁ * (1 + |s₁.im|) ^ A₁) * (C₂ * (1 + |s₂.im|) ^ A₂) *
    (C₃ * (1 + |s₁.im|) ^ A₃ * (1 + |s₂.im|) ^ A₃) *
    (C₄ * 2 ^ A₄ * (1 + |s₁.im|) ^ A₄ * (1 + |s₂.im|) ^ A₄) * C₅ * max (y ^ a) (y ^ b)
  refine ⟨M, by positivity, fun σ t hσ ht ↦ ?_⟩
  set s₃ : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have him0 : 1 ≤ |s₃.im| := by
    rw [show s₃.im = t by simp [s₃]]; linarith [abs_nonneg s₁.im, abs_nonneg s₂.im]
  have him1 : 1 ≤ |(s₃ + s₁ - 1).im| := by
    have htri := abs_sub_abs_le_abs_sub t (-s₁.im); rw [sub_neg_eq_add, abs_neg] at htri
    rw [show (s₃ + s₁ - 1).im = t + s₁.im by simp [s₃]]; linarith [abs_nonneg s₂.im]
  have him2 : 1 ≤ |(s₃ + s₂ - 1).im| := by
    have htri := abs_sub_abs_le_abs_sub t (-s₂.im); rw [sub_neg_eq_add, abs_neg] at htri
    rw [show (s₃ + s₂ - 1).im = t + s₂.im by simp [s₃]]; linarith [abs_nonneg s₁.im]
  have him3 : 1 ≤ |(s₃ + s₁ + s₂ - 2).im| := by
    have htri := abs_sub_abs_le_abs_sub t (-(s₁.im + s₂.im)); have hadd := abs_add_le s₁.im s₂.im
    rw [sub_neg_eq_add, abs_neg, ← add_assoc] at htri
    rw [show (s₃ + s₁ + s₂ - 2).im = t + s₁.im + s₂.im by simp [s₃]]; linarith
  have b0 : ‖riemannZeta s₃‖ ≤ C₀ * (1 + |t|) ^ A₀ := by
    simpa [show s₃.im = t by simp [s₃]] using hζ₀ s₃ (by simp [s₃, hσ.1]) (by simp [s₃, hσ.2]) him0
  have hb1 : ‖riemannZeta (s₃ + s₁ - 1)‖ ≤ C₁ * (1 + |s₁.im|) ^ A₁ * (1 + |t|) ^ A₁ := by
    have hbd := hζ₁ (s₃ + s₁ - 1) (by simp [s₃]; linarith [hσ.1]) (by simp [s₃]; linarith [hσ.2])
      him1
    rw [show (s₃ + s₁ - 1).im = t + s₁.im by simp [s₃]] at hbd
    exact hbd.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_add_le hA₁ t s₁.im)
      hC₁.le).trans_eq (by ring))
  have hb2 : ‖riemannZeta (s₃ + s₂ - 1)‖ ≤ C₂ * (1 + |s₂.im|) ^ A₂ * (1 + |t|) ^ A₂ := by
    have hbd := hζ₂ (s₃ + s₂ - 1) (by simp [s₃]; linarith [hσ.1]) (by simp [s₃]; linarith [hσ.2])
      him2
    rw [show (s₃ + s₂ - 1).im = t + s₂.im by simp [s₃]] at hbd
    exact hbd.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_add_le hA₂ t s₂.im)
      hC₂.le).trans_eq (by ring))
  have hb3 : ‖riemannZeta (s₃ + s₁ + s₂ - 2)‖ ≤
      C₃ * (1 + |s₁.im|) ^ A₃ * (1 + |s₂.im|) ^ A₃ * (1 + |t|) ^ A₃ := by
    have hbd := hζ₃ (s₃ + s₁ + s₂ - 2) (by simp [s₃]; linarith [hσ.1])
      (by simp [s₃]; linarith [hσ.2]) him3
    have hsub := (rpow_one_add_abs_add_le hA₃ t (s₁.im + s₂.im)).trans
      (mul_le_mul_of_nonneg_left (rpow_one_add_abs_add_le hA₃ s₁.im s₂.im) (by positivity))
    rw [show (s₃ + s₁ + s₂ - 2).im = t + (s₁.im + s₂.im) by simp [s₃]; ring] at hbd
    exact hbd.trans ((mul_le_mul_of_nonneg_left hsub hC₃.le).trans_eq (by ring))
  have hb4 := hζ₄ s₁ s₂ σ t (by linarith [hσ.1])
  have hb5 : (1 + |t|) ^ A * ‖mellinW W s₃‖ ≤ C₅ * (1 + t ^ 2)⁻¹ := by
    have hAE : A + 2 ≤ (E : ℝ) := by have := Nat.le_ceil A; dsimp only [E]; push_cast; linarith
    have hpow : (1 + |t|) ^ A * (1 + t ^ 2) ≤ (1 + |t|) ^ E := by
      have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
        rw [← sq_abs t, add_sq, one_pow, mul_one]; nlinarith [abs_nonneg t]
      calc (1 + |t|) ^ A * (1 + t ^ 2) ≤ (1 + |t|) ^ A * (1 + |t|) ^ 2 := by gcongr
        _ = (1 + |t|) ^ (A + (2 : ℕ)) := by
            rw [← Real.rpow_natCast (1 + |t|) 2, ← Real.rpow_add (by positivity)]
        _ ≤ (1 + |t|) ^ E := by
            rw [← Real.rpow_natCast (1 + |t|) E]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t])
              (by norm_num; exact hAE)
    have hmul : (1 + |t|) ^ A * (1 + t ^ 2) * ‖mellinW W s₃‖ ≤ C₅ :=
      (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (hmW σ hσ t)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)]; linarith [hmul]
  have hby : ‖(y : ℂ) ^ s₃‖ ≤ max (y ^ a) (y ^ b) := norm_cpow_ofReal_le_max hy hσ
  have hApow := rpow_add5 (by positivity : 0 < 1 + |t|) A₀ A₁ A₂ A₃ A₄
  simp only [ramanujanHIntegrand, norm_mul]
  calc ‖riemannZeta s₃‖ * ‖riemannZeta (s₃ + s₁ - 1)‖ * ‖riemannZeta (s₃ + s₂ - 1)‖ *
        ‖riemannZeta (s₃ + s₁ + s₂ - 2)‖ *
        ‖invRiemannZetaAnalytic (2 * s₃ + s₁ + s₂ - 2)‖ * ‖mellinW W s₃‖ * ‖(y : ℂ) ^ s₃‖
      ≤ (C₀ * (1 + |t|) ^ A₀) * (C₁ * (1 + |s₁.im|) ^ A₁ * (1 + |t|) ^ A₁) *
          (C₂ * (1 + |s₂.im|) ^ A₂ * (1 + |t|) ^ A₂) *
          (C₃ * (1 + |s₁.im|) ^ A₃ * (1 + |s₂.im|) ^ A₃ * (1 + |t|) ^ A₃) *
          (C₄ * 2 ^ A₄ * (1 + |s₁.im|) ^ A₄ * (1 + |s₂.im|) ^ A₄ * (1 + |t|) ^ A₄) *
          ‖mellinW W s₃‖ * max (y ^ a) (y ^ b) := by gcongr
    _ = C₀ * (C₁ * (1 + |s₁.im|) ^ A₁) * (C₂ * (1 + |s₂.im|) ^ A₂) *
          (C₃ * (1 + |s₁.im|) ^ A₃ * (1 + |s₂.im|) ^ A₃) *
          (C₄ * 2 ^ A₄ * (1 + |s₁.im|) ^ A₄ * (1 + |s₂.im|) ^ A₄) *
          ((1 + |t|) ^ A * ‖mellinW W s₃‖) * max (y ^ a) (y ^ b) := by
        dsimp only [A]; rw [← hApow]; ring
    _ ≤ C₀ * (C₁ * (1 + |s₁.im|) ^ A₁) * (C₂ * (1 + |s₂.im|) ^ A₂) *
          (C₃ * (1 + |s₁.im|) ^ A₃ * (1 + |s₂.im|) ^ A₃) *
          (C₄ * 2 ^ A₄ * (1 + |s₁.im|) ^ A₄ * (1 + |s₂.im|) ^ A₄) *
          (C₅ * (1 + t ^ 2)⁻¹) * max (y ^ a) (y ^ b) := by gcongr
    _ = M / (1 + t ^ 2) := by dsimp only [M]; rw [div_eq_mul_inv]; ring

private lemma exists_norm_ramanujanHIntegrand_le_of_rh (hRH : RiemannHypothesis)
    {y c₃' a₁ b₁ a₂ b₂ : ℝ} (hy : 0 < y) (hc₃'_1 : c₃' < 1) (hc₃'_b₁ : c₃' < 2 - b₁)
    (hc₃'_b₂ : c₃' < 2 - b₂) (hc₃'_b₁₂ : c₃' < 3 - (b₁ + b₂))
    (hσ₀ : 1 / 2 < 2 * c₃' + a₁ + a₂ - 2) :
    ∃ C P₁ P₂ A : ℝ, 0 < C ∧ 0 ≤ P₁ ∧ 0 ≤ P₂ ∧ 0 ≤ A ∧
      ∀ (W : ℝ → ℝ) (s₁ s₂ : ℂ), s₁.re ∈ Set.Icc a₁ b₁ → s₂.re ∈ Set.Icc a₂ b₂ → ∀ t : ℝ,
        ‖ramanujanHIntegrand W s₁ s₂ ((c₃' : ℂ) + (t : ℂ) * Complex.I) y‖ ≤
          C * y ^ c₃' * (1 + |s₁.im|) ^ P₁ * (1 + |s₂.im|) ^ P₂ *
            ((1 + |t|) ^ A * ‖mellinW W ((c₃' : ℂ) + (t : ℂ) * Complex.I)‖) := by
  obtain ⟨C₀, A₀, hC₀, _, hζ₀⟩ :=
    exists_norm_riemannZeta_le_on_strip_ne_one (a := c₃') (b := c₃') (fun h ↦ by linarith [h.2])
  obtain ⟨C₁, A₁, hC₁, hA₁, hζ₁⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
    (a := c₃' + a₁ - 1) (b := c₃' + b₁ - 1) (fun h ↦ by linarith [h.2])
  obtain ⟨C₂, A₂, hC₂, hA₂, hζ₂⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
    (a := c₃' + a₂ - 1) (b := c₃' + b₂ - 1) (fun h ↦ by linarith [h.2])
  obtain ⟨C₃, A₃, hC₃, hA₃, hζ₃⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
    (a := c₃' + a₁ + a₂ - 2) (b := c₃' + b₁ + b₂ - 2) (fun h ↦ by linarith [h.2])
  obtain ⟨C₄, A₄, hC₄, _, hζ₄⟩ := norm_invZeta_two_add_le hRH hσ₀
  let P₁ : ℝ := A₁ + A₃ + A₄
  let P₂ : ℝ := A₂ + A₃ + A₄
  let A : ℝ := A₀ + A₁ + A₂ + A₃ + A₄
  let C : ℝ := C₀ * C₁ * C₂ * C₃ * C₄ * 2 ^ A₄
  refine ⟨C, P₁, P₂, A, by positivity, by positivity, by positivity, by positivity,
    fun W s₁ s₂ hs₁ hs₂ t ↦ ?_⟩
  set s₃ : ℂ := (c₃' : ℂ) + (t : ℂ) * Complex.I
  have hb0 : ‖riemannZeta s₃‖ ≤ C₀ * (1 + |t|) ^ A₀ := by
    simpa [s₃] using hζ₀ s₃ (by simp [s₃]) (by simp [s₃])
  have hb1 : ‖riemannZeta (s₃ + s₁ - 1)‖ ≤ C₁ * (1 + |s₁.im|) ^ A₁ * (1 + |t|) ^ A₁ := by
    have hbd := hζ₁ (s₃ + s₁ - 1) (by simp [s₃]; linarith [hs₁.1]) (by simp [s₃]; linarith [hs₁.2])
    rw [show (s₃ + s₁ - 1).im = t + s₁.im by simp [s₃]] at hbd
    exact hbd.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_add_le hA₁ t s₁.im)
      hC₁.le).trans_eq (by ring))
  have hb2 : ‖riemannZeta (s₃ + s₂ - 1)‖ ≤ C₂ * (1 + |s₂.im|) ^ A₂ * (1 + |t|) ^ A₂ := by
    have hbd := hζ₂ (s₃ + s₂ - 1) (by simp [s₃]; linarith [hs₂.1]) (by simp [s₃]; linarith [hs₂.2])
    rw [show (s₃ + s₂ - 1).im = t + s₂.im by simp [s₃]] at hbd
    exact hbd.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_add_le hA₂ t s₂.im)
      hC₂.le).trans_eq (by ring))
  have hb3 : ‖riemannZeta (s₃ + s₁ + s₂ - 2)‖ ≤
      C₃ * (1 + |s₁.im|) ^ A₃ * (1 + |s₂.im|) ^ A₃ * (1 + |t|) ^ A₃ := by
    have hbd := hζ₃ (s₃ + s₁ + s₂ - 2) (by simp [s₃]; linarith [hs₁.1, hs₂.1])
      (by simp [s₃]; linarith [hs₁.2, hs₂.2])
    have hsub := (rpow_one_add_abs_add_le hA₃ t (s₁.im + s₂.im)).trans
      (mul_le_mul_of_nonneg_left (rpow_one_add_abs_add_le hA₃ s₁.im s₂.im) (by positivity))
    rw [show (s₃ + s₁ + s₂ - 2).im = t + (s₁.im + s₂.im) by simp [s₃]; ring] at hbd
    exact hbd.trans ((mul_le_mul_of_nonneg_left hsub hC₃.le).trans_eq (by ring))
  have hb4 := hζ₄ s₁ s₂ c₃' t (by linarith [hs₁.1, hs₂.1])
  have hy_eq : ‖(y : ℂ) ^ s₃‖ = y ^ c₃' := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp [s₃]
  have hp1 := rpow_add3 (by positivity : 0 < 1 + |s₁.im|) A₁ A₃ A₄
  have hp2 := rpow_add3 (by positivity : 0 < 1 + |s₂.im|) A₂ A₃ A₄
  have hAt := rpow_add5 (by positivity : 0 < 1 + |t|) A₀ A₁ A₂ A₃ A₄
  simp only [ramanujanHIntegrand, norm_mul, hy_eq]
  calc ‖riemannZeta s₃‖ * ‖riemannZeta (s₃ + s₁ - 1)‖ * ‖riemannZeta (s₃ + s₂ - 1)‖ *
        ‖riemannZeta (s₃ + s₁ + s₂ - 2)‖ *
        ‖invRiemannZetaAnalytic (2 * s₃ + s₁ + s₂ - 2)‖ * ‖mellinW W s₃‖ * y ^ c₃'
      ≤ (C₀ * (1 + |t|) ^ A₀) * (C₁ * (1 + |s₁.im|) ^ A₁ * (1 + |t|) ^ A₁) *
          (C₂ * (1 + |s₂.im|) ^ A₂ * (1 + |t|) ^ A₂) *
          (C₃ * (1 + |s₁.im|) ^ A₃ * (1 + |s₂.im|) ^ A₃ * (1 + |t|) ^ A₃) *
          (C₄ * 2 ^ A₄ * (1 + |s₁.im|) ^ A₄ * (1 + |s₂.im|) ^ A₄ * (1 + |t|) ^ A₄) *
          ‖mellinW W s₃‖ * y ^ c₃' := by gcongr
    _ = C * y ^ c₃' * (1 + |s₁.im|) ^ P₁ * (1 + |s₂.im|) ^ P₂ *
          ((1 + |t|) ^ A * ‖mellinW W s₃‖) := by
        dsimp only [C, P₁, P₂, A]; rw [← hp1, ← hp2, ← hAt]; ring

private lemma continuousAt_riemannZeta_of_re_ne_one {α : Type*} [TopologicalSpace α]
    {f : α → ℂ} {q : α} (hf : Continuous f) (hne : (f q).re ≠ 1) :
    ContinuousAt (fun p ↦ riemannZeta (f p)) q :=
  (differentiableAt_riemannZeta (fun h ↦ hne (by rw [h]; simp))).continuousAt.comp hf.continuousAt

private lemma continuousOn_ramanujanHIntegrand_of_rh (hRH : RiemannHypothesis)
    {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {y c₃' a₁ b₁ a₂ b₂ : ℝ} (hy : 0 < y)
    (hc₃'_1 : c₃' < 1) (hc₃'_b₁ : c₃' < 2 - b₁) (hc₃'_b₂ : c₃' < 2 - b₂)
    (hc₃'_b₁₂ : c₃' < 3 - (b₁ + b₂)) (hσ₀ : 1 / 2 < 2 * c₃' + a₁ + a₂ - 2) :
    ContinuousOn (fun q : (ℂ × ℂ) × ℝ ↦
        ramanujanHIntegrand W q.1.1 q.1.2 ((c₃' : ℂ) + (q.2 : ℂ) * Complex.I) y)
      (((Complex.re ⁻¹' Set.Icc a₁ b₁) ×ˢ (Complex.re ⁻¹' Set.Icc a₂ b₂)) ×ˢ Set.univ) := by
  intro q ⟨⟨hs₁, hs₂⟩, _⟩
  change q.1.1.re ∈ Set.Icc a₁ b₁ at hs₁; change q.1.2.re ∈ Set.Icc a₂ b₂ at hs₂
  have hζ₀ := continuousAt_riemannZeta_of_re_ne_one (q := q)
    (f := fun p : (ℂ × ℂ) × ℝ ↦ (c₃' : ℂ) + (p.2 : ℂ) * Complex.I) (by fun_prop) (by simp; linarith)
  have hζ₁ := continuousAt_riemannZeta_of_re_ne_one (q := q)
    (f := fun p : (ℂ × ℂ) × ℝ ↦ ((c₃' : ℂ) + (p.2 : ℂ) * Complex.I) + p.1.1 - 1)
    (by fun_prop) (by simp; linarith [hs₁.2])
  have hζ₂ := continuousAt_riemannZeta_of_re_ne_one (q := q)
    (f := fun p : (ℂ × ℂ) × ℝ ↦ ((c₃' : ℂ) + (p.2 : ℂ) * Complex.I) + p.1.2 - 1)
    (by fun_prop) (by simp; linarith [hs₂.2])
  have hζ₃ := continuousAt_riemannZeta_of_re_ne_one (q := q)
    (f := fun p : (ℂ × ℂ) × ℝ ↦ ((c₃' : ℂ) + (p.2 : ℂ) * Complex.I) + p.1.1 + p.1.2 - 2)
    (by fun_prop) (by simp; linarith [hs₁.2, hs₂.2])
  have hinv : ContinuousAt (fun p : (ℂ × ℂ) × ℝ ↦
      invRiemannZetaAnalytic (2 * ((c₃' : ℂ) + (p.2 : ℂ) * Complex.I) + p.1.1 + p.1.2 - 2)) q := by
    have hw_re : 1 / 2 < (2 * ((c₃' : ℂ) + (q.2 : ℂ) * Complex.I) + q.1.1 + q.1.2 - 2).re := by
      simp; linarith [hs₁.1, hs₂.1]
    exact ((differentiableOn_invRiemannZetaAnalytic_of_rh hRH).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw_re)).continuousAt.comp
      (f := fun p : (ℂ × ℂ) × ℝ ↦ 2 * ((c₃' : ℂ) + (p.2 : ℂ) * Complex.I) + p.1.1 + p.1.2 - 2)
      (by fun_prop)
  have hmW : ContinuousAt (fun p : (ℂ × ℂ) × ℝ ↦
      mellinW W ((c₃' : ℂ) + (p.2 : ℂ) * Complex.I)) q :=
    (differentiable_mellinW hW_diff hW_supp hW_pos).continuous.continuousAt.comp
      (f := fun p : (ℂ × ℂ) × ℝ ↦ (c₃' : ℂ) + (p.2 : ℂ) * Complex.I) (by fun_prop)
  have hy_cp : ContinuousAt (fun p : (ℂ × ℂ) × ℝ ↦
      (y : ℂ) ^ ((c₃' : ℂ) + (p.2 : ℂ) * Complex.I)) q :=
    (Continuous.const_cpow (b := (y : ℂ)) (by fun_prop)
      (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).continuousAt
  exact ((((((hζ₀.mul hζ₁).mul hζ₂).mul hζ₃).mul hinv).mul hmW).mul hy_cp).continuousWithinAt

private lemma integrable_ramanujanHIntegrand_of_rh (hRH : RiemannHypothesis)
    {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {y c₃' a₁ b₁ a₂ b₂ : ℝ} (hy : 0 < y)
    (hc₃'_1 : c₃' < 1) (hc₃'_b₁ : c₃' < 2 - b₁) (hc₃'_b₂ : c₃' < 2 - b₂)
    (hc₃'_b₁₂ : c₃' < 3 - (b₁ + b₂)) (hσ₀ : 1 / 2 < 2 * c₃' + a₁ + a₂ - 2)
    {s₁ s₂ : ℂ} (hs₁ : s₁.re ∈ Set.Icc a₁ b₁) (hs₂ : s₂.re ∈ Set.Icc a₂ b₂) :
    Integrable (fun t : ℝ ↦
      ramanujanHIntegrand W s₁ s₂ ((c₃' : ℂ) + (t : ℂ) * Complex.I) y) volume := by
  obtain ⟨C, P₁, P₂, A, _, _, _, _, hle⟩ :=
    exists_norm_ramanujanHIntegrand_le_of_rh hRH hy hc₃'_1 hc₃'_b₁ hc₃'_b₂ hc₃'_b₁₂ hσ₀
  have hm := integrable_one_add_abs_rpow_mul_norm_mellinW hW_diff hW_supp hW_pos c₃' A
  have hcont_all := continuousOn_ramanujanHIntegrand_of_rh hRH hW_diff hW_supp hW_pos hy
    hc₃'_1 hc₃'_b₁ hc₃'_b₂ hc₃'_b₁₂ hσ₀
  have hcont : Continuous fun t : ℝ ↦
      ramanujanHIntegrand W s₁ s₂ ((c₃' : ℂ) + (t : ℂ) * Complex.I) y := by
    rw [continuous_iff_continuousAt]; intro t
    have hc := hcont_all ((s₁, s₂), t) ⟨⟨hs₁, hs₂⟩, trivial⟩
    have hmap : Set.MapsTo (fun u : ℝ ↦ ((s₁, s₂), u)) Set.univ
        (((Complex.re ⁻¹' Set.Icc a₁ b₁) ×ˢ (Complex.re ⁻¹' Set.Icc a₂ b₂)) ×ˢ Set.univ) :=
      fun u _ ↦ ⟨⟨hs₁, hs₂⟩, trivial⟩
    exact (hc.comp (continuous_const.prodMk continuous_id).continuousWithinAt hmap).continuousAt
      Filter.univ_mem
  refine (hm.const_mul (C * y ^ c₃' * (1 + |s₁.im|) ^ P₁ * (1 + |s₂.im|) ^ P₂)).mono'
    hcont.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ (hle W s₁ s₂ hs₁ hs₂ t).trans_eq (by ring))

/-- Conditional polynomial vertical strip bound for `ramanujanH W s₁ s₂ y c₃'` assuming
`RiemannHypothesis`. -/
theorem exists_norm_ramanujanH_le_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {y c₃' a₁ b₁ a₂ b₂ : ℝ} (hy : 0 < y)
    (hc₃'_1 : c₃' < 1) (hc₃'_b₁ : c₃' < 2 - b₁) (hc₃'_b₂ : c₃' < 2 - b₂)
    (hc₃'_b₁₂ : c₃' < 3 - (b₁ + b₂)) (hσ₀ : 1 / 2 < 2 * c₃' + a₁ + a₂ - 2) :
    ∃ C P₁ P₂ : ℝ, 0 < C ∧ 0 ≤ P₁ ∧ 0 ≤ P₂ ∧
      ∀ s₁ s₂ : ℂ, s₁.re ∈ Set.Icc a₁ b₁ → s₂.re ∈ Set.Icc a₂ b₂ →
        ‖ramanujanH W s₁ s₂ y c₃'‖ ≤
          C * y ^ c₃' * (1 + |s₁.im|) ^ P₁ * (1 + |s₂.im|) ^ P₂ := by
  obtain ⟨C₀, P₁, P₂, A, hC₀, hP₁, hP₂, _, hle⟩ :=
    exists_norm_ramanujanHIntegrand_le_of_rh hRH hy hc₃'_1 hc₃'_b₁ hc₃'_b₂ hc₃'_b₁₂ hσ₀
  let I₀ : ℝ := ∫ t : ℝ, (1 + |t|) ^ A * ‖mellinW W ((c₃' : ℂ) + (t : ℂ) * Complex.I)‖
  let C : ℝ := (2 * Real.pi)⁻¹ * C₀ * I₀ + 1
  have _hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ by positivity
  refine ⟨C, P₁, P₂, by positivity, hP₁, hP₂, fun s₁ s₂ hs₁ hs₂ ↦ ?_⟩
  rw [ramanujanH_eq_verticalIntegral_invAnalytic]
  have hint_f := integrable_ramanujanHIntegrand_of_rh hRH hW_diff hW_supp hW_pos hy
    hc₃'_1 hc₃'_b₁ hc₃'_b₂ hc₃'_b₁₂ hσ₀ hs₁ hs₂
  have hm := integrable_one_add_abs_rpow_mul_norm_mellinW hW_diff hW_supp hW_pos c₃' A
  let K : ℝ := C₀ * y ^ c₃' * (1 + |s₁.im|) ^ P₁ * (1 + |s₂.im|) ^ P₂
  have hi := integral_mono hint_f.norm (hm.const_mul K) (fun t ↦ hle W s₁ s₂ hs₁ hs₂ t)
  rw [integral_const_mul] at hi
  have hbd1 : ‖verticalIntegral (fun s₃ ↦ ramanujanHIntegrand W s₁ s₂ s₃ y) c₃'‖ ≤
      ((2 * Real.pi)⁻¹ * C₀ * I₀) * y ^ c₃' * (1 + |s₁.im|) ^ P₁ * (1 + |s₂.im|) ^ P₂ :=
    ((norm_verticalIntegral_le _ c₃').trans
      (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr Real.two_pi_pos.le))).trans_eq
      (by dsimp only [K, I₀]; ring)
  have hle_C : (2 * Real.pi)⁻¹ * C₀ * I₀ ≤ C := by dsimp only [C]; linarith
  have hy_nn : 0 ≤ y ^ c₃' := Real.rpow_nonneg hy.le c₃'
  exact hbd1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle_C hy_nn) (by positivity)) (by positivity))

/-- Specialization of `exists_norm_ramanujanH_le_of_rh` to fixed vertical lines `Re s₁ = c₁` and
`Re s₂ = c₂`. -/
theorem exists_norm_ramanujanH_le_on_lines_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {y c₁ c₂ c₃' : ℝ} (hy : 0 < y)
    (hc₃'_1 : c₃' < 1) (hc₃'_c₁ : c₃' < 2 - c₁) (hc₃'_c₂ : c₃' < 2 - c₂)
    (hc₃'_c₁₂ : c₃' < 3 - (c₁ + c₂)) (hσ₀ : 1 / 2 < 2 * c₃' + c₁ + c₂ - 2) :
    ∃ C P₁ P₂ : ℝ, 0 < C ∧ 0 ≤ P₁ ∧ 0 ≤ P₂ ∧
      ∀ s₁ s₂ : ℂ, s₁.re = c₁ → s₂.re = c₂ →
        ‖ramanujanH W s₁ s₂ y c₃'‖ ≤
          C * y ^ c₃' * (1 + |s₁.im|) ^ P₁ * (1 + |s₂.im|) ^ P₂ := by
  obtain ⟨C, P₁, P₂, hC, hP₁, hP₂, hbd⟩ := exists_norm_ramanujanH_le_of_rh hRH hW_diff hW_supp
    hW_pos (a₁ := c₁) (b₁ := c₁) (a₂ := c₂) (b₂ := c₂) hy hc₃'_1 hc₃'_c₁ hc₃'_c₂ hc₃'_c₁₂ hσ₀
  exact ⟨C, P₁, P₂, hC, hP₁, hP₂, fun s₁ s₂ hs₁ hs₂ ↦ hbd s₁ s₂ (by simp [hs₁]) (by simp [hs₂])⟩

/-- Continuity of `(s₁, s₂) ↦ ramanujanH W s₁ s₂ y c₃'` on vertical strips under
`RiemannHypothesis`. -/
theorem continuousOn_ramanujanH_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {y c₃' a₁ b₁ a₂ b₂ : ℝ} (hy : 0 < y)
    (hc₃'_1 : c₃' < 1) (hc₃'_b₁ : c₃' < 2 - b₁) (hc₃'_b₂ : c₃' < 2 - b₂)
    (hc₃'_b₁₂ : c₃' < 3 - (b₁ + b₂)) (hσ₀ : 1 / 2 < 2 * c₃' + a₁ + a₂ - 2) :
    ContinuousOn (fun p : ℂ × ℂ ↦ ramanujanH W p.1 p.2 y c₃')
      ((Complex.re ⁻¹' Set.Icc a₁ b₁) ×ˢ (Complex.re ⁻¹' Set.Icc a₂ b₂)) := by
  let S : Set (ℂ × ℂ) := (Complex.re ⁻¹' Set.Icc a₁ b₁) ×ˢ (Complex.re ⁻¹' Set.Icc a₂ b₂)
  have heq : EqOn (fun p : ℂ × ℂ ↦ ramanujanH W p.1 p.2 y c₃')
      (fun p : ℂ × ℂ ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ t : ℝ, ramanujanHIntegrand W p.1 p.2 ((c₃' : ℂ) + (t : ℂ) * Complex.I) y) S :=
    fun _ _ ↦ by dsimp only; rw [ramanujanH_eq_verticalIntegral_invAnalytic, verticalIntegral_def]
  rw [continuousOn_congr heq]
  refine continuousOn_const.mul ?_
  obtain ⟨C, P₁, P₂, A, hC, hP₁, hP₂, _, hle⟩ :=
    exists_norm_ramanujanHIntegrand_le_of_rh hRH hy hc₃'_1 hc₃'_b₁ hc₃'_b₂ hc₃'_b₁₂ hσ₀
  have hcont_all := continuousOn_ramanujanHIntegrand_of_rh hRH hW_diff hW_supp hW_pos hy
    hc₃'_1 hc₃'_b₁ hc₃'_b₂ hc₃'_b₁₂ hσ₀
  have hm := integrable_one_add_abs_rpow_mul_norm_mellinW hW_diff hW_supp hW_pos c₃' A
  intro p₀ hp₀
  let K : ℝ := C * y ^ c₃' * (1 + (|p₀.1.im| + 1)) ^ P₁ * (1 + (|p₀.2.im| + 1)) ^ P₂
  let bound : ℝ → ℝ := fun t ↦ K * ((1 + |t|) ^ A *
    ‖mellinW W ((c₃' : ℂ) + (t : ℂ) * Complex.I)‖)
  have hN_open : IsOpen {p : ℂ × ℂ | |p.1.im - p₀.1.im| < 1 ∧ |p.2.im - p₀.2.im| < 1} :=
    (isOpen_lt ((Complex.continuous_im.comp continuous_fst).sub continuous_const).abs
      continuous_const).inter
      (isOpen_lt ((Complex.continuous_im.comp continuous_snd).sub continuous_const).abs
        continuous_const)
  have hmeas : ∀ᶠ p in 𝓝[S] p₀, AEStronglyMeasurable
      (fun t : ℝ ↦ ramanujanHIntegrand W p.1 p.2 ((c₃' : ℂ) + (t : ℂ) * Complex.I) y) volume := by
    filter_upwards [eventually_mem_nhdsWithin] with p hp
    exact (integrable_ramanujanHIntegrand_of_rh hRH hW_diff hW_supp hW_pos hy
      hc₃'_1 hc₃'_b₁ hc₃'_b₂ hc₃'_b₁₂ hσ₀ hp.1 hp.2).aestronglyMeasurable
  have hbd : ∀ᶠ p in 𝓝[S] p₀, ∀ᵐ t : ℝ,
      ‖ramanujanHIntegrand W p.1 p.2 ((c₃' : ℂ) + (t : ℂ) * Complex.I) y‖ ≤ bound t := by
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (hN_open.mem_nhds (by simp))] with p hp hpn
    refine Eventually.of_forall fun t ↦ ?_
    have him1 : 1 + |p.1.im| ≤ 1 + (|p₀.1.im| + 1) := by
      have := abs_sub_abs_le_abs_sub p.1.im p₀.1.im; linarith [hpn.1]
    have him2 : 1 + |p.2.im| ≤ 1 + (|p₀.2.im| + 1) := by
      have := abs_sub_abs_le_abs_sub p.2.im p₀.2.im; linarith [hpn.2]
    have hK_le : C * y ^ c₃' * (1 + |p.1.im|) ^ P₁ * (1 + |p.2.im|) ^ P₂ ≤ K := by
      have hp1 := Real.rpow_le_rpow (by positivity) him1 hP₁
      have hp2 := Real.rpow_le_rpow (by positivity) him2 hP₂
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hp1 (mul_nonneg hC.le (Real.rpow_nonneg hy.le c₃')))
        hp2 (by positivity) (by positivity)
    exact (hle W p.1 p.2 hp.1 hp.2 t).trans (mul_le_mul_of_nonneg_right hK_le (by positivity))
  have hcont_pt : ∀ᵐ t : ℝ, ContinuousWithinAt
      (fun p : ℂ × ℂ ↦ ramanujanHIntegrand W p.1 p.2 ((c₃' : ℂ) + (t : ℂ) * Complex.I) y) S p₀ :=
    Eventually.of_forall fun t ↦
      (hcont_all (p₀, t) ⟨hp₀, trivial⟩).comp (f := fun p : ℂ × ℂ ↦ (p, t))
        (continuous_id.prodMk continuous_const).continuousWithinAt (fun _ hp ↦ ⟨hp, trivial⟩)
  exact MeasureTheory.continuousWithinAt_of_dominated hmeas hbd (hm.const_mul K) hcont_pt

/-- Joint continuity of `(t₁, t₂) ↦ ramanujanH W (c₁ + t₁ * I) (c₂ + t₂ * I) y c₃'` along
vertical lines under `RiemannHypothesis`. -/
theorem continuous_ramanujanH_vertical_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {y c₁ c₂ c₃' : ℝ} (hy : 0 < y)
    (hc₃'_1 : c₃' < 1) (hc₃'_c₁ : c₃' < 2 - c₁) (hc₃'_c₂ : c₃' < 2 - c₂)
    (hc₃'_c₁₂ : c₃' < 3 - (c₁ + c₂)) (hσ₀ : 1 / 2 < 2 * c₃' + c₁ + c₂ - 2) :
    Continuous fun p : ℝ × ℝ ↦
      ramanujanH W ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I)
        ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I) y c₃' := by
  have hco : ContinuousOn (fun p : ℂ × ℂ ↦ ramanujanH W p.1 p.2 y c₃')
      ((Complex.re ⁻¹' Set.Icc c₁ c₁) ×ˢ (Complex.re ⁻¹' Set.Icc c₂ c₂)) :=
    continuousOn_ramanujanH_of_rh hRH hW_diff hW_supp hW_pos hy hc₃'_1 hc₃'_c₁ hc₃'_c₂
      hc₃'_c₁₂ hσ₀
  have hmap : Continuous fun p : ℝ × ℝ ↦
      ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I, (c₂ : ℂ) + (p.2 : ℂ) * Complex.I) :=
    (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
      continuous_const)).prodMk
      (continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul
        continuous_const))
  have hcomp := ContinuousOn.comp_continuous hco hmap fun p ↦ ⟨by simp, by simp⟩
  have hrew : ((fun p : ℂ × ℂ ↦ ramanujanH W p.1 p.2 y c₃') ∘ fun p : ℝ × ℝ ↦
      ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I, (c₂ : ℂ) + (p.2 : ℂ) * Complex.I)) =
      fun p : ℝ × ℝ ↦ ramanujanH W ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I)
        ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I) y c₃' := by
    ext p; exact congr_arg₂ (fun u v ↦ ramanujanH W u v y c₃') rfl rfl
  rwa [← hrew]

end RamanujanHStripBounds

/-! ### Section 3.1 four-pole contour shift of `ramanujanH` -/

section RamanujanHContourShift

private lemma differentiableAt_remSing {U : Set ℂ} {p : ℂ} {A B D rest Ψ : ℂ → ℂ}
    (hU : IsOpen U) (hp : p ∈ U) (hB : DifferentiableOn ℂ B U)
    (hD : DifferentiableAt ℂ D p) (hrest : DifferentiableAt ℂ rest p)
    (hA : ∀ z ∈ U, z ≠ p → A z = (z - p)⁻¹ + D z)
    (hΨp : Ψ p = dslope B p p + D p * B p + rest p)
    (hΨne : ∀ z ∈ U, z ≠ p → Ψ z = A z * B z - B p * (z - p)⁻¹ + rest z) :
    DifferentiableAt ℂ Ψ p := by
  have hdsl : DifferentiableAt ℂ (dslope B p) p :=
    ((Complex.differentiableOn_dslope (hU.mem_nhds hp)).mpr hB).differentiableAt (hU.mem_nhds hp)
  have hBp : DifferentiableAt ℂ B p := hB.differentiableAt (hU.mem_nhds hp)
  have hL : DifferentiableAt ℂ (fun z ↦ dslope B p z + D z * B z + rest z) p :=
    (hdsl.add (hD.mul hBp)).add hrest
  refine hL.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hp] with z hz
  rcases eq_or_ne z p with rfl | hne
  · exact hΨp
  · rw [hΨne z hz hne, hA z hz hne, dslope_of_ne _ hne, slope_def_field]
    have hzp : z - p ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hzp]; ring

private lemma shift_four_zeta_poles {a : Fin 4 → ℂ} {h : ℂ → ℂ} {c₃' c₃ : ℝ}
    (hc₃'_lo : -2 < c₃') (hc₃'c₃ : c₃' < c₃)
    (hp_lo : ∀ j : Fin 4, c₃' < (1 - a j).re)
    (hp_hi : ∀ j : Fin 4, (1 - a j).re < c₃)
    (hp_inj : Function.Injective (fun j : Fin 4 ↦ 1 - a j))
    (hh_diff : DifferentiableOn ℂ h {s : ℂ | c₃' ≤ s.re})
    (hdecay : ∃ B T₀ : ℝ, 0 < B ∧ ∀ σ t : ℝ, σ ∈ Set.Icc c₃' c₃ → T₀ ≤ |t| →
      ‖(∏ j : Fin 4, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I + a j)) *
          h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B / (1 + t ^ 2)) :
    verticalIntegral (fun s ↦ (∏ j : Fin 4, riemannZeta (s + a j)) * h s) c₃ =
      (∑ j : Fin 4, (∏ k ∈ Finset.univ.erase j, riemannZeta ((1 - a j) + a k)) * h (1 - a j)) +
        verticalIntegral (fun s ↦ (∏ j : Fin 4, riemannZeta (s + a j)) * h s) c₃' := by
  classical
  let p : Fin 4 → ℂ := fun j ↦ 1 - a j
  let B : Fin 4 → ℂ → ℂ := fun j s ↦ (∏ k ∈ Finset.univ.erase j, riemannZeta (s + a k)) * h s
  let R : Fin 4 → ℂ := fun j ↦ B j (p j)
  let g : Fin 4 → ℂ → ℂ := fun j s ↦ (s - p j)⁻¹ - (s + 2)⁻¹
  let Φ : ℂ → ℂ := fun s ↦ (∏ j : Fin 4, riemannZeta (s + a j)) * h s
  let Ψ : ℂ → ℂ := fun s ↦
    if hs : ∃ j : Fin 4, s = p j then
      let j := hs.choose
      dslope (B j) (p j) s + dslope riemannZeta₁ 1 (s + a j) * B j s +
        R j * (s + 2)⁻¹ - ∑ k ∈ Finset.univ.erase j, R k * g k s
    else Φ s - ∑ j : Fin 4, R j * g j s
  have hU_strip : Complex.re ⁻¹' Set.Icc c₃' c₃ ⊆ {s : ℂ | c₃' ≤ s.re} := fun _ hs ↦ hs.1
  have hdiff_zeta : ∀ (j : Fin 4) (z : ℂ), z ≠ p j →
      DifferentiableAt ℂ (fun s ↦ riemannZeta (s + a j)) z := fun j z hz ↦
    (differentiableAt_riemannZeta (fun h1 ↦ hz (by linear_combination h1))).comp z
      (differentiableAt_id.add_const (a j))
  have hdiff_g : ∀ (j : Fin 4) (z : ℂ), z ≠ p j → z ≠ -2 → DifferentiableAt ℂ (g j) z :=
    fun j z hzp hz2 ↦
      ((differentiableAt_id.sub_const (p j)).inv (sub_ne_zero.mpr hzp)).sub
        ((differentiableAt_id.add_const 2).inv (fun h1 ↦ hz2 (by linear_combination h1)))
  have hΨ_diff : DifferentiableOn ℂ Ψ (Complex.re ⁻¹' Set.Icc c₃' c₃) := by
    intro s hs
    change s.re ∈ Set.Icc c₃' c₃ at hs
    have hs2 : s ≠ -2 := fun h2 ↦ by
      have := congrArg Complex.re h2; simp at this; linarith [hs.1]
    by_cases hex : ∃ j : Fin 4, s = p j
    · obtain ⟨j, rfl⟩ := hex
      let V : Set ℂ :=
        {z : ℂ | c₃' < z.re} \ (((Finset.univ.erase j).image p : Finset ℂ) : Set ℂ)
      have hV_open : IsOpen V :=
        (isOpen_lt continuous_const Complex.continuous_re).sdiff (Finset.finite_toSet _).isClosed
      have hpjV : p j ∈ V := ⟨hp_lo j, fun hmem ↦ by
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_erase] at hmem
        obtain ⟨k, hkj, hpk⟩ := hmem
        exact hkj.1 (hp_inj hpk)⟩
      have hV_sub : V ⊆ {z : ℂ | c₃' ≤ z.re} := fun z hz ↦ (show c₃' < z.re from hz.1).le
      have hBj_diff : DifferentiableOn ℂ (B j) V := fun z hz ↦ by
        have hprod :
            DifferentiableAt ℂ (fun w ↦ ∏ k ∈ Finset.univ.erase j, riemannZeta (w + a k)) z :=
          DifferentiableAt.fun_finsetProd fun k hk ↦ hdiff_zeta k z fun hpk ↦ hz.2 <| by
            simp only [Finset.mem_coe, Finset.mem_image]; exact ⟨k, hk, hpk.symm⟩
        exact hprod.differentiableWithinAt.mul ((hh_diff z (hV_sub hz)).mono hV_sub)
      have hDj : DifferentiableAt ℂ (fun z ↦ dslope riemannZeta₁ 1 (z + a j)) (p j) :=
        (differentiable_dslope_riemannZeta₁.comp (differentiable_id.add_const (a j))) (p j)
      have hrest : DifferentiableAt ℂ
          (fun z ↦ R j * (z + 2)⁻¹ - ∑ k ∈ Finset.univ.erase j, R k * g k z) (p j) := by
        have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ (z + 2)⁻¹) (p j) :=
          (differentiableAt_id.add_const 2).inv (fun h1 ↦ hs2 (by linear_combination h1))
        exact (h2.const_mul (R j)).sub <| DifferentiableAt.fun_sum fun k hk ↦
          (hdiff_g k (p j) (fun hpk ↦ (Finset.mem_erase.mp hk).1 (hp_inj hpk).symm)
            hs2).const_mul (R k)
      refine (differentiableAt_remSing (A := fun z ↦ riemannZeta (z + a j))
        hV_open hpjV hBj_diff hDj hrest ?_ ?_ ?_).differentiableWithinAt
      · intro z _ hzp
        have hza : z + a j ≠ 1 := fun h1 ↦ hzp (by linear_combination h1)
        rw [riemannZeta_eq_inv_sub_add_dslope hza]; simp only [p]; congr 1; ring
      · have hex' : ∃ i : Fin 4, p j = p i := ⟨j, rfl⟩
        have hch : hex'.choose = j := hp_inj hex'.choose_spec.symm
        simp only [Ψ, dite_eq_left hex', hch]; ring
      · intro z hz hzp
        have hnex : ¬ ∃ k : Fin 4, z = p k := by
          rintro ⟨k, rfl⟩
          rcases eq_or_ne k j with rfl | hkj
          · exact hzp rfl
          · exact hz.2 (by
              simp only [Finset.mem_coe, Finset.mem_image]
              exact ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ _⟩, rfl⟩)
        have hΦ_fac : Φ z = riemannZeta (z + a j) * B j z := by
          dsimp only [Φ, B]
          rw [← mul_assoc, Finset.mul_prod_erase Finset.univ (fun k ↦ riemannZeta (z + a k))
            (Finset.mem_univ j)]
        have hsum_fac : ∑ k : Fin 4, R k * g k z =
            R j * g j z + ∑ k ∈ Finset.univ.erase j, R k * g k z :=
          (Finset.add_sum_erase Finset.univ (fun k ↦ R k * g k z) (Finset.mem_univ j)).symm
        simp only [Ψ, dite_eq_right hnex, hΦ_fac, hsum_fac, g, R]; ring
    · have hs_diff_prod : DifferentiableAt ℂ (fun z ↦ ∏ j : Fin 4, riemannZeta (z + a j)) s := by
        simp_rw [Fin.prod_univ_four]
        exact (((hdiff_zeta 0 s fun h1 ↦ hex ⟨0, h1⟩).mul
          (hdiff_zeta 1 s fun h1 ↦ hex ⟨1, h1⟩)).mul
          (hdiff_zeta 2 s fun h1 ↦ hex ⟨2, h1⟩)).mul (hdiff_zeta 3 s fun h1 ↦ hex ⟨3, h1⟩)
      have hs_diff_sum : DifferentiableAt ℂ (fun z ↦ ∑ j : Fin 4, R j * g j z) s := by
        simp_rw [Fin.sum_univ_four]
        exact ((((hdiff_g 0 s (fun h1 ↦ hex ⟨0, h1⟩) hs2).const_mul (R 0)).add
          ((hdiff_g 1 s (fun h1 ↦ hex ⟨1, h1⟩) hs2).const_mul (R 1))).add
          ((hdiff_g 2 s (fun h1 ↦ hex ⟨2, h1⟩) hs2).const_mul (R 2))).add
          ((hdiff_g 3 s (fun h1 ↦ hex ⟨3, h1⟩) hs2).const_mul (R 3))
      have hs_diff_all : DifferentiableWithinAt ℂ
          (fun z ↦ Φ z - ∑ j : Fin 4, R j * g j z) (Complex.re ⁻¹' Set.Icc c₃' c₃) s :=
        ((hs_diff_prod.differentiableWithinAt.mul ((hh_diff s hs.1).mono hU_strip)).sub
          hs_diff_sum.differentiableWithinAt)
      refine hs_diff_all.congr_of_eventuallyEq ?_ (by simp [Ψ, hex])
      have hV_open : IsOpen ((Finset.univ.image p : Finset ℂ) : Set ℂ)ᶜ :=
        (Finset.finite_toSet _).isClosed.isOpen_compl
      have hsV : s ∈ ((Finset.univ.image p : Finset ℂ) : Set ℂ)ᶜ := by
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
        exact fun ⟨j, hj⟩ ↦ hex ⟨j, hj.symm⟩
      filter_upwards [nhdsWithin_le_nhds (hV_open.mem_nhds hsV)] with z hz
      have hnex : ¬ ∃ j : Fin 4, z = p j := by
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
          true_and] at hz
        exact fun ⟨j, hj⟩ ↦ hz ⟨j, hj.symm⟩
      simp [Ψ, hnex]
  obtain ⟨B₀, T₀, hB₀, hΦ_dec⟩ := hdecay
  have hg_dec : ∀ j : Fin 4, ∃ Bj : ℝ, 0 < Bj ∧ ∀ σ t : ℝ, σ ∈ Set.Icc c₃' c₃ →
      2 * |(p j).im| + 2 ≤ |t| → ‖g j ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Bj / (1 + t ^ 2) :=
    fun j ↦ norm_inv_sub_add_two_le (b := c₃) hc₃'_lo (p j)
  choose Bg hBg_pos hBg_dec using hg_dec
  let T_tot : ℝ := max T₀ (2 * (∑ j : Fin 4, |(p j).im|) + 2)
  let B_tot : ℝ := B₀ + ∑ j : Fin 4, ‖R j‖ * Bg j
  have hB_tot : 0 < B_tot := add_pos_of_pos_of_nonneg hB₀
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (hBg_pos j).le)
  have hΨ_dec : ∀ σ t : ℝ, σ ∈ Set.Icc c₃' c₃ → T_tot ≤ |t| →
      ‖Ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B_tot / (1 + t ^ 2) := by
    intro σ t hσ ht
    set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have him_j : ∀ j : Fin 4, 2 * |(p j).im| + 2 ≤ |t| := fun j ↦ by
      have hle := Finset.single_le_sum (fun k _ ↦ abs_nonneg (p k).im) (Finset.mem_univ j)
      have h1 : 2 * (∑ k : Fin 4, |(p k).im|) + 2 ≤ |t| := (le_max_right _ _).trans ht
      linarith
    have hnex : ¬ ∃ j : Fin 4, s = p j := by
      rintro ⟨j, hj⟩; have him := congrArg Complex.im hj
      have hs_im : s.im = t := by simp [s]
      have hj_le := him_j j; rw [← hs_im, him] at hj_le; linarith [abs_nonneg (p j).im]
    rw [show Ψ s = Φ s - ∑ j : Fin 4, R j * g j s by simp [Ψ, hnex]]
    have hsum_bd : ‖∑ j : Fin 4, R j * g j s‖ ≤ (∑ j : Fin 4, ‖R j‖ * Bg j) / (1 + t ^ 2) :=
      (norm_sum_le _ _).trans <| by
        simp only [norm_mul, Finset.sum_div, mul_div_assoc]
        exact Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hBg_dec j σ t hσ (him_j j)) (norm_nonneg _)
    calc ‖Φ s - ∑ j : Fin 4, R j * g j s‖ ≤ ‖Φ s‖ + ‖∑ j : Fin 4, R j * g j s‖ := norm_sub_le _ _
      _ ≤ B₀ / (1 + t ^ 2) + (∑ j : Fin 4, ‖R j‖ * Bg j) / (1 + t ^ 2) :=
          add_le_add (hΦ_dec σ t hσ ((le_max_left _ _).trans ht)) hsum_bd
      _ = B_tot / (1 + t ^ 2) := by dsimp only [B_tot]; ring
  obtain ⟨hΨ_b, hΨ_a, hΨ_eq⟩ := verticalIntegral_shift_no_pole hc₃'c₃ hΨ_diff
    ⟨B_tot, T_tot, hB_tot, hΨ_dec⟩
  have hg_shift := fun j : Fin 4 ↦ verticalIntegral_inv_sub_add_two hc₃'_lo (hp_lo j) (hp_hi j)
  have hΦ_line : ∀ {σ : ℝ}, (∀ j : Fin 4, σ ≠ (p j).re) →
      ∀ s : ℂ, s.re = σ → Φ s = Ψ s + ∑ j : Fin 4, R j * g j s := fun hne s hs ↦ by
    have hnex : ¬ ∃ j : Fin 4, s = p j := by rintro ⟨j, rfl⟩; exact hne j hs.symm
    have hΨs : Ψ s = Φ s - ∑ j : Fin 4, R j * g j s := by simp [Ψ, hnex]
    linear_combination -hΨs
  have hv_b : verticalIntegral Φ c₃ =
      verticalIntegral Ψ c₃ + ∑ j : Fin 4, R j * verticalIntegral (g j) c₃ := by
    rw [verticalIntegral_congr_of_re (hΦ_line fun j ↦ (hp_hi j).ne')]
    have hRg : ∀ j ∈ Finset.univ, Complex.VerticalIntegrable (fun s ↦ R j * g j s) c₃ :=
      fun j _ ↦ (hg_shift j).1.const_mul (R j)
    have hsum_vi : Complex.VerticalIntegrable (fun s ↦ ∑ j : Fin 4, R j * g j s) c₃ :=
      integrable_finsetSum Finset.univ hRg
    rw [verticalIntegral_add hΨ_b hsum_vi, verticalIntegral_finset_sum Finset.univ hRg]
    simp_rw [verticalIntegral_const_mul]
  have hv_a : verticalIntegral Φ c₃' =
      verticalIntegral Ψ c₃' + ∑ j : Fin 4, R j * verticalIntegral (g j) c₃' := by
    rw [verticalIntegral_congr_of_re (hΦ_line fun j ↦ (hp_lo j).ne)]
    have hRg : ∀ j ∈ Finset.univ, Complex.VerticalIntegrable (fun s ↦ R j * g j s) c₃' :=
      fun j _ ↦ (hg_shift j).2.1.const_mul (R j)
    have hsum_vi : Complex.VerticalIntegrable (fun s ↦ ∑ j : Fin 4, R j * g j s) c₃' :=
      integrable_finsetSum Finset.univ hRg
    rw [verticalIntegral_add hΨ_a hsum_vi, verticalIntegral_finset_sum Finset.univ hRg]
    simp_rw [verticalIntegral_const_mul]
  rw [hv_b, hv_a, hΨ_eq]
  have hsum_shift : ∑ j : Fin 4, R j * verticalIntegral (g j) c₃ =
      (∑ j : Fin 4, R j) + ∑ j : Fin 4, R j * verticalIntegral (g j) c₃' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [(hg_shift j).2.2, mul_add, mul_one, add_comm]
  rw [hsum_shift]
  change verticalIntegral Ψ c₃' +
      ((∑ j : Fin 4, R j) + ∑ j : Fin 4, R j * verticalIntegral (g j) c₃') =
    (∑ j : Fin 4, R j) + (verticalIntegral Ψ c₃' + ∑ j : Fin 4, R j * verticalIntegral (g j) c₃')
  ring

/-- **Contour shift of `ramanujanH`**: assuming `RiemannHypothesis`, shifting the
`s₃`-contour from `Re s₃ = c₃ > 1` to `Re s₃ = c₃'` across the four simple poles `1`, `2 - s₂`,
`2 - s₁`, and `3 - s₁ - s₂` expresses `ramanujanH W s₁ s₂ y c₃` as the sum of the four residues
plus `ramanujanH W s₁ s₂ y c₃'`. -/
theorem ramanujanH_shift_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {s₁ s₂ : ℂ} {y c₃ c₃' : ℝ}
    (hy : 0 < y) (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) (hne : s₁.re ≠ s₂.re)
    (hsum : s₁.re + s₂.re < 3) (hdiff : |s₁.re - s₂.re| < 1)
    (hc₃ : 1 < c₃) (hc₃'_lo : -2 < c₃') (hc₃'_1 : c₃' < 2 - s₁.re)
    (hc₃'_2 : c₃' < 2 - s₂.re) (hc₃'_12 : c₃' < 3 - (s₁.re + s₂.re))
    (hσ₀ : 1 / 2 < 2 * c₃' + s₁.re + s₂.re - 2) :
    ramanujanH W s₁ s₂ y c₃ =
      riemannZeta s₁ * riemannZeta s₂ * riemannZeta (s₁ + s₂ - 1) / riemannZeta (s₁ + s₂) *
          (y : ℂ) * mellinW W 1 +
        riemannZeta (2 - s₂) * riemannZeta (1 - s₂ + s₁) * riemannZeta s₁ /
            riemannZeta (2 + s₁ - s₂) *
          (y : ℂ) ^ (2 - s₂) * mellinW W (2 - s₂) +
        riemannZeta (2 - s₁) * riemannZeta (1 - s₁ + s₂) * riemannZeta s₂ /
            riemannZeta (2 + s₂ - s₁) *
          (y : ℂ) ^ (2 - s₁) * mellinW W (2 - s₁) +
        riemannZeta (3 - s₁ - s₂) * riemannZeta (2 - s₁) * riemannZeta (2 - s₂) /
            riemannZeta (4 - (s₁ + s₂)) *
          (y : ℂ) ^ (3 - s₁ - s₂) * mellinW W (3 - s₁ - s₂) +
        ramanujanH W s₁ s₂ y c₃' := by
  let a : Fin 4 → ℂ := fun j ↦ match j with
    | 0 => 0 | 1 => s₂ - 1 | 2 => s₁ - 1 | 3 => s₁ + s₂ - 2
  let h : ℂ → ℂ := fun s ↦
    invRiemannZetaAnalytic (2 * s + s₁ + s₂ - 2) * mellinW W s * (y : ℂ) ^ s
  have hc₃'_1' : c₃' < 1 := by linarith
  have hc₃'c₃ : c₃' < c₃ := hc₃'_1'.trans hc₃
  have hp_lo : ∀ j : Fin 4, c₃' < (1 - a j).re := fun j ↦ by fin_cases j <;> simp [a] <;> linarith
  have hp_hi : ∀ j : Fin 4, (1 - a j).re < c₃ := fun j ↦ by fin_cases j <;> simp [a] <;> linarith
  have hp_inj : Function.Injective (fun j : Fin 4 ↦ 1 - a j) := by
    intro i j hij; have hre := congrArg Complex.re hij
    fin_cases i <;> fin_cases j <;>
      simp only [a, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.re_ofNat,
        sub_zero] at hre <;>
      first | rfl | exact absurd (by linarith) hne
  have hh_diff : DifferentiableOn ℂ h {s : ℂ | c₃' ≤ s.re} := by
    intro s hs
    have hre : 1 / 2 < (2 * s + s₁ + s₂ - 2).re := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, sub_zero]
      linarith [show c₃' ≤ s.re from hs]
    have hd_inv : DifferentiableAt ℂ invRiemannZetaAnalytic (2 * s + s₁ + s₂ - 2) :=
      (differentiableOn_invRiemannZetaAnalytic_of_rh hRH).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)
    have hd_m := differentiable_mellinW hW_diff hW_supp hW_pos s
    have hd_y : DifferentiableAt ℂ (fun z : ℂ ↦ (y : ℂ) ^ z) s :=
      differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
    exact (((hd_inv.comp s
      (((differentiableAt_id.const_mul 2).add_const s₁).add_const s₂ |>.sub_const 2)).mul
        hd_m).mul hd_y).differentiableWithinAt
  obtain ⟨B₀, hB₀, hΦ_dec⟩ := exists_norm_ramanujanHIntegrand_decay_on_strip hRH hW_diff hW_supp
    hW_pos hy hc₃'c₃.le hσ₀ (s₁ := s₁) (s₂ := s₂) (W := W)
  have hprod_eq : ∀ s : ℂ, (∏ j : Fin 4, riemannZeta (s + a j)) * h s =
      ramanujanHIntegrand W s₁ s₂ s y := fun s ↦ by
    rw [Fin.prod_univ_four]; dsimp only [a, ramanujanHIntegrand, h]
    rw [add_zero, show s + (s₂ - 1) = s + s₂ - 1 by ring,
      show s + (s₁ - 1) = s + s₁ - 1 by ring, show s + (s₁ + s₂ - 2) = s + s₁ + s₂ - 2 by ring]
    ring
  have hdec : ∃ B T₀ : ℝ, 0 < B ∧ ∀ σ t : ℝ, σ ∈ Set.Icc c₃' c₃ → T₀ ≤ |t| →
      ‖(∏ j : Fin 4, riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I + a j)) *
          h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B / (1 + t ^ 2) :=
    ⟨B₀, |s₁.im| + |s₂.im| + 2, hB₀, fun σ t hσ ht ↦ by
      rw [hprod_eq ((σ : ℂ) + (t : ℂ) * Complex.I)]; exact hΦ_dec σ t hσ ht⟩
  have hsh := shift_four_zeta_poles hc₃'_lo hc₃'c₃ hp_lo hp_hi hp_inj hh_diff hdec
  have hcongr_int : ∀ c : ℝ,
      verticalIntegral (fun s ↦ (∏ j : Fin 4, riemannZeta (s + a j)) * h s) c =
        verticalIntegral (fun s ↦ ramanujanHIntegrand W s₁ s₂ s y) c := fun c ↦
    verticalIntegral_congr fun t ↦ hprod_eq _
  rw [ramanujanH_eq_verticalIntegral_invAnalytic,
    ramanujanH_eq_verticalIntegral_invAnalytic W s₁ s₂ y c₃',
    ← hcongr_int c₃, ← hcongr_int c₃', hsh, Fin.sum_univ_four]
  have hr0 : (∏ k ∈ Finset.univ.erase (0 : Fin 4), riemannZeta ((1 - a 0) + a k)) * h (1 - a 0) =
      riemannZeta s₁ * riemannZeta s₂ * riemannZeta (s₁ + s₂ - 1) / riemannZeta (s₁ + s₂) *
        (y : ℂ) * mellinW W 1 := by
    have hne1 : s₁ + s₂ ≠ 1 := fun h1 ↦ by have := congrArg Complex.re h1; simp at this; linarith
    rw [show Finset.univ.erase (0 : Fin 4) = {1, 2, 3} by decide]; simp only [Finset.prod_insert,
      Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.prod_singleton]; dsimp only [a, h]
    rw [sub_zero, show (1 : ℂ) + (s₂ - 1) = s₂ by ring, show (1 : ℂ) + (s₁ - 1) = s₁ by ring,
      show (1 : ℂ) + (s₁ + s₂ - 2) = s₁ + s₂ - 1 by ring,
      show 2 * (1 : ℂ) + s₁ + s₂ - 2 = s₁ + s₂ by ring,
      invRiemannZetaAnalytic_eq_inv hne1, Complex.cpow_one, div_eq_mul_inv]; ring
  have hr1 : (∏ k ∈ Finset.univ.erase (1 : Fin 4), riemannZeta ((1 - a 1) + a k)) * h (1 - a 1) =
      riemannZeta (2 - s₂) * riemannZeta (1 - s₂ + s₁) * riemannZeta s₁ /
        riemannZeta (2 + s₁ - s₂) * (y : ℂ) ^ (2 - s₂) * mellinW W (2 - s₂) := by
    have hne1 : 2 + s₁ - s₂ ≠ 1 := fun h1 ↦ by
      have hre := congrArg Complex.re h1; have _h2 := (abs_lt.mp hdiff).2; simp at hre; linarith
    rw [show Finset.univ.erase (1 : Fin 4) = {0, 2, 3} by decide]; simp only [Finset.prod_insert,
      Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.prod_singleton]; dsimp only [a, h]
    rw [show 1 - (s₂ - 1) = 2 - s₂ by ring, add_zero,
      show 2 - s₂ + (s₁ - 1) = 1 - s₂ + s₁ by ring, show 2 - s₂ + (s₁ + s₂ - 2) = s₁ by ring,
      show 2 * (2 - s₂) + s₁ + s₂ - 2 = 2 + s₁ - s₂ by ring,
      invRiemannZetaAnalytic_eq_inv hne1, div_eq_mul_inv]; ring
  have hr2 : (∏ k ∈ Finset.univ.erase (2 : Fin 4), riemannZeta ((1 - a 2) + a k)) * h (1 - a 2) =
      riemannZeta (2 - s₁) * riemannZeta (1 - s₁ + s₂) * riemannZeta s₂ /
        riemannZeta (2 + s₂ - s₁) * (y : ℂ) ^ (2 - s₁) * mellinW W (2 - s₁) := by
    have hne1 : 2 + s₂ - s₁ ≠ 1 := fun h1 ↦ by
      have hre := congrArg Complex.re h1; have _h1' := (abs_lt.mp hdiff).1; simp at hre; linarith
    rw [show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide]; simp only [Finset.prod_insert,
      Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.prod_singleton]; dsimp only [a, h]
    rw [show 1 - (s₁ - 1) = 2 - s₁ by ring, add_zero,
      show 2 - s₁ + (s₂ - 1) = 1 - s₁ + s₂ by ring, show 2 - s₁ + (s₁ + s₂ - 2) = s₂ by ring,
      show 2 * (2 - s₁) + s₁ + s₂ - 2 = 2 + s₂ - s₁ by ring,
      invRiemannZetaAnalytic_eq_inv hne1, div_eq_mul_inv]; ring
  have hr3 : (∏ k ∈ Finset.univ.erase (3 : Fin 4), riemannZeta ((1 - a 3) + a k)) * h (1 - a 3) =
      riemannZeta (3 - s₁ - s₂) * riemannZeta (2 - s₁) * riemannZeta (2 - s₂) /
        riemannZeta (4 - (s₁ + s₂)) * (y : ℂ) ^ (3 - s₁ - s₂) * mellinW W (3 - s₁ - s₂) := by
    have hne1 : 4 - (s₁ + s₂) ≠ 1 := fun h1 ↦ by
      have hre := congrArg Complex.re h1; simp at hre; linarith
    rw [show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide]; simp only [Finset.prod_insert,
      Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.prod_singleton]; dsimp only [a, h]
    rw [show 1 - (s₁ + s₂ - 2) = 3 - s₁ - s₂ by ring, add_zero,
      show 3 - s₁ - s₂ + (s₂ - 1) = 2 - s₁ by ring, show 3 - s₁ - s₂ + (s₁ - 1) = 2 - s₂ by ring,
      show 2 * (3 - s₁ - s₂) + s₁ + s₂ - 2 = 4 - (s₁ + s₂) by ring,
      invRiemannZetaAnalytic_eq_inv hne1, div_eq_mul_inv]; ring
  rw [hr0, hr1, hr2, hr3]

end RamanujanHContourShift

/-! ### Section 3.1 decomposition of `smoothedSecondMoment W x y` -/

section Section31Decomposition

private lemma continuous_riemannZeta_of_re_ne_one {f : ℝ × ℝ → ℂ} (hf : Continuous f)
    (hne : ∀ p : ℝ × ℝ, (f p).re ≠ 1) : Continuous fun p ↦ riemannZeta (f p) :=
  continuous_iff_continuousAt.mpr fun p ↦ continuousAt_riemannZeta_of_re_ne_one hf (hne p)

private lemma continuous_inv_riemannZeta_of_one_lt_re {f : ℝ × ℝ → ℂ} (hf : Continuous f)
    (hre : ∀ p : ℝ × ℝ, 1 < (f p).re) : Continuous fun p ↦ (riemannZeta (f p))⁻¹ :=
  (continuous_riemannZeta_of_re_ne_one hf fun p ↦ (hre p).ne').inv₀
    fun p ↦ riemannZeta_ne_zero_of_one_lt_re (hre p)

private lemma continuous_mellinW_comp {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) {f : ℝ × ℝ → ℂ}
    (hf : Continuous f) : Continuous fun p ↦ mellinW W (f p) :=
  (differentiable_mellinW hW_diff hW_supp hW_pos).continuous.comp hf

private lemma continuous_mellinW_line_fst {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) (c : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ mellinW W ((c : ℂ) + (p.1 : ℂ) * Complex.I) :=
  continuous_mellinW_comp hW_diff hW_supp hW_pos (by fun_prop)

private lemma continuous_mellinW_line_snd {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) (c : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ mellinW W ((c : ℂ) + (p.2 : ℂ) * Complex.I) :=
  (continuous_mellinW_line_fst hW_diff hW_supp hW_pos c).comp continuous_swap

private lemma continuous_cpow_sum_lines {x : ℝ} (hx : 0 < x) (c₁ c₂ : ℝ) :
    Continuous fun p : ℝ × ℝ ↦
      (x : ℂ) ^ (((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) + ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I)) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))

private lemma continuous_inv_zeta_line_fst (c : ℝ) (hc : 1 < c) :
    Continuous fun p : ℝ × ℝ ↦ (riemannZeta ((c : ℂ) + (p.1 : ℂ) * Complex.I))⁻¹ :=
  continuous_inv_riemannZeta_of_one_lt_re (by fun_prop) (fun _ ↦ by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    exact hc)

private lemma continuous_inv_zeta_line_snd (c : ℝ) (hc : 1 < c) :
    Continuous fun p : ℝ × ℝ ↦ (riemannZeta ((c : ℂ) + (p.2 : ℂ) * Complex.I))⁻¹ :=
  (continuous_inv_zeta_line_fst c hc).comp continuous_swap

private lemma in_out_of_mellin_bound {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) {c₁ c₂ : ℝ}
    {G : ℂ → ℂ → ℂ}
    (hcont : Continuous fun p : ℝ × ℝ ↦
      G ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I))
    (hbd : ∃ C A₁ A₂ : ℝ, 0 ≤ C ∧ ∀ t₁ t₂ : ℝ,
      ‖G ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        C * ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
          ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖)) :
    (∀ t₁ : ℝ, Complex.VerticalIntegrable
      (fun s₂ ↦ G ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) s₂) c₂) ∧
    Complex.VerticalIntegrable (fun s₁ ↦ verticalIntegral (fun s₂ ↦ G s₁ s₂) c₂) c₁ :=
  ⟨verticalIntegrable_inner_of_continuous_of_mellin_bound hW_diff hW_supp hW_pos hcont hbd,
    verticalIntegrable_outer_of_continuous_of_mellin_bound hW_diff hW_supp hW_pos hcont hbd⟩

private lemma norm_mellinW_line_le {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) (c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖mellinW W ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C := by
  obtain ⟨C, hC, hbd⟩ := mellinW_vertical_decay hW_diff hW_supp hW_pos (le_refl c) 0
  exact ⟨C, hC, fun t ↦ by simpa using hbd c ⟨le_rfl, le_rfl⟩ t⟩

private lemma inv_norm_riemannZeta_line_bound {c : ℝ} (hc : 1 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, ‖(riemannZeta ((c : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤ K := by
  obtain ⟨K, hK, hbd⟩ := exists_inv_norm_riemannZeta_le_of_one_lt hc
  exact ⟨K, hK, fun t ↦ by simpa [norm_inv] using hbd ((c : ℂ) + (t : ℂ) * Complex.I) (by simp)⟩

private lemma termC1_in_out {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {x y c₁ c₂ : ℝ} (hx : 0 < x) (hy : 0 < y) (hc₁ : 1 < c₁) (hc₂ : 1 < c₂) :
    let F₁ : ℂ → ℂ → ℂ := fun s₁ s₂ ↦
      riemannZeta (s₁ + s₂ - 1) / riemannZeta (s₁ + s₂) * (y : ℂ) * mellinW W 1 *
        (x : ℂ) ^ (s₁ + s₂) * mellinW W s₁ * mellinW W s₂
    (∀ t₁ : ℝ, Complex.VerticalIntegrable
      (fun s₂ ↦ F₁ ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) s₂) c₂) ∧
    Complex.VerticalIntegrable (fun s₁ ↦ verticalIntegral (fun s₂ ↦ F₁ s₁ s₂) c₂) c₁ := by
  intro F₁
  have hcont : Continuous fun p : ℝ × ℝ ↦
      F₁ ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I) := by
    have hc_num := continuous_riemannZeta_of_re_ne_one (f := fun p : ℝ × ℝ ↦
      ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) + ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I) - 1)
      (by fun_prop) (fun _ ↦ by simp; linarith)
    have hc_den := continuous_inv_riemannZeta_of_one_lt_re (f := fun p : ℝ × ℝ ↦
      ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) + ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I))
      (by fun_prop) (fun _ ↦ by simp; linarith)
    simp only [F₁, div_eq_mul_inv]
    exact (((((hc_num.mul hc_den).mul continuous_const).mul continuous_const).mul
      (continuous_cpow_sum_lines hx c₁ c₂)).mul
      (continuous_mellinW_line_fst hW_diff hW_supp hW_pos c₁)).mul
      (continuous_mellinW_line_snd hW_diff hW_supp hW_pos c₂)
  have hbd : ∃ C A₁ A₂ : ℝ, 0 ≤ C ∧ ∀ t₁ t₂ : ℝ,
      ‖F₁ ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        C * ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
          ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖) := by
    obtain ⟨Cnum, _, hnum⟩ := exists_norm_riemannZeta_le_of_one_lt (c := c₁ + c₂ - 1) (by linarith)
    obtain ⟨Cden, _, hden⟩ := exists_inv_norm_riemannZeta_le_of_one_lt (c := c₁ + c₂) (by linarith)
    refine ⟨Cnum * Cden * y * ‖mellinW W 1‖ * x ^ (c₁ + c₂), 0, 0, by positivity, fun t₁ t₂ ↦ ?_⟩
    set s₁ : ℂ := (c₁ : ℂ) + (t₁ : ℂ) * Complex.I; set s₂ : ℂ := (c₂ : ℂ) + (t₂ : ℂ) * Complex.I
    have hn1 := hnum (s₁ + s₂ - 1) (by simp [s₁, s₂])
    have hn2 : ‖(riemannZeta (s₁ + s₂))⁻¹‖ ≤ Cden := by
      simpa [norm_inv] using hden (s₁ + s₂) (by simp [s₁, s₂])
    have hx_eq : ‖(x : ℂ) ^ (s₁ + s₂)‖ = x ^ (c₁ + c₂) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp [s₁, s₂]
    have hy_eq : ‖(y : ℂ)‖ = y := by rw [Complex.norm_real, Real.norm_of_nonneg hy.le]
    simp only [F₁, Real.rpow_zero, one_mul, norm_mul, div_eq_mul_inv, hx_eq, hy_eq]
    calc ‖riemannZeta (s₁ + s₂ - 1)‖ * ‖(riemannZeta (s₁ + s₂))⁻¹‖ * y * ‖mellinW W 1‖ *
          x ^ (c₁ + c₂) * ‖mellinW W s₁‖ * ‖mellinW W s₂‖
        ≤ Cnum * Cden * y * ‖mellinW W 1‖ * x ^ (c₁ + c₂) * ‖mellinW W s₁‖ * ‖mellinW W s₂‖ := by
          gcongr
      _ = (Cnum * Cden * y * ‖mellinW W 1‖ * x ^ (c₁ + c₂)) * ‖mellinW W s₁‖ * ‖mellinW W s₂‖ := by
          ring
  exact in_out_of_mellin_bound hW_diff hW_supp hW_pos hcont hbd

private lemma termC2_cont_and_bound {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {x y c₁ c₂ : ℝ} (hx : 0 < x) (hy : 0 < y) (hc₂ : 1 < c₂) (hne : c₁ ≠ c₂)
    (hdiff : |c₁ - c₂| < 1) :
    let F₂ : ℂ → ℂ → ℂ := fun s₁ s₂ ↦
      riemannZeta (2 - s₂) * riemannZeta (1 - s₂ + s₁) /
          (riemannZeta (2 + s₁ - s₂) * riemannZeta s₂) *
        (y : ℂ) ^ (2 - s₂) * mellinW W (2 - s₂) * (x : ℂ) ^ (s₁ + s₂) *
        mellinW W s₁ * mellinW W s₂
    Continuous (fun p : ℝ × ℝ ↦
      F₂ ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I)) ∧
    ∃ C A₁ A₂ : ℝ, 0 ≤ C ∧ ∀ t₁ t₂ : ℝ,
      ‖F₂ ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        C * ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
          ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖) := by
  intro F₂
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  refine ⟨?_, ?_⟩
  · have hc1 := continuous_riemannZeta_of_re_ne_one (f := fun p : ℝ × ℝ ↦
      2 - ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I)) (by fun_prop) (fun _ ↦ by simp; linarith)
    have hc2 := continuous_riemannZeta_of_re_ne_one (f := fun p : ℝ × ℝ ↦
      1 - ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I) + ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I))
      (by fun_prop) (fun _ ↦ by
        simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
          sub_self, add_zero, ne_eq]
        intro h; apply hne; linarith)
    have hc3 := continuous_inv_riemannZeta_of_one_lt_re (f := fun p : ℝ × ℝ ↦
      2 + ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) - ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I))
      (by fun_prop) (fun _ ↦ by have := (abs_lt.mp hdiff).1; simp; linarith)
    have hcy := Continuous.const_cpow (b := (y : ℂ)) (f := fun p : ℝ × ℝ ↦
      2 - ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I)) (by fun_prop) (Or.inl hy0)
    have hm2c := continuous_mellinW_comp hW_diff hW_supp hW_pos (by fun_prop :
      Continuous fun p : ℝ × ℝ ↦ 2 - ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I))
    simp only [F₂, div_eq_mul_inv, mul_inv]
    exact (((((((hc1.mul hc2).mul (hc3.mul (continuous_inv_zeta_line_snd c₂ hc₂))).mul
      hcy).mul hm2c).mul (continuous_cpow_sum_lines hx c₁ c₂)).mul
      (continuous_mellinW_line_fst hW_diff hW_supp hW_pos c₁)).mul
      (continuous_mellinW_line_snd hW_diff hW_supp hW_pos c₂))
  · obtain ⟨C1, A1, hC1, _, hζ1⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
      (a := 2 - c₂) (b := 2 - c₂) (fun h ↦ by linarith [h.2])
    obtain ⟨C2, A2, hC2, hA2, hζ2⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
      (a := 1 - c₂ + c₁) (b := 1 - c₂ + c₁) (fun h ↦ hne (by linarith [h.1, h.2]))
    obtain ⟨C3, _, hζ3⟩ := exists_inv_norm_riemannZeta_le_of_one_lt (c := 2 + c₁ - c₂)
      (by have := (abs_lt.mp hdiff).1; linarith)
    obtain ⟨C4, _, hζ4⟩ := inv_norm_riemannZeta_line_bound hc₂
    obtain ⟨Cm, _, hm2c⟩ := norm_mellinW_line_le hW_diff hW_supp hW_pos (2 - c₂)
    let C : ℝ := C1 * C2 * C3 * C4 * y ^ (2 - c₂) * Cm * x ^ (c₁ + c₂)
    refine ⟨C, A2, A1 + A2, by positivity, fun t₁ t₂ ↦ ?_⟩
    set s₁ : ℂ := (c₁ : ℂ) + (t₁ : ℂ) * Complex.I; set s₂ : ℂ := (c₂ : ℂ) + (t₂ : ℂ) * Complex.I
    have hb1 : ‖riemannZeta (2 - s₂)‖ ≤ C1 * (1 + |t₂|) ^ A1 := by
      simpa [s₂] using hζ1 (2 - s₂) (by simp [s₂]) (by simp [s₂])
    have hb2 : ‖riemannZeta (1 - s₂ + s₁)‖ ≤ C2 * (1 + |t₁|) ^ A2 * (1 + |t₂|) ^ A2 := by
      have h := hζ2 (1 - s₂ + s₁) (by simp [s₁, s₂]) (by simp [s₁, s₂])
      rw [show |(1 - s₂ + s₁).im| = |t₁ - t₂| by simp [s₁, s₂, sub_eq_add_neg]; ring_nf] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_sub_le hA2 t₁ t₂) hC2.le).trans_eq
        (by ring))
    have hb3 : ‖(riemannZeta (2 + s₁ - s₂))⁻¹‖ ≤ C3 := by
      simpa [norm_inv] using hζ3 (2 + s₁ - s₂) (by simp [s₁, s₂])
    have hm_bd : ‖mellinW W (2 - s₂)‖ ≤ Cm := by
      rw [show 2 - s₂ = ((2 - c₂ : ℝ) : ℂ) + ((-t₂ : ℝ) : ℂ) * Complex.I by simp [s₂]; ring]
      exact hm2c (-t₂)
    have hy_eq : ‖(y : ℂ) ^ (2 - s₂)‖ = y ^ (2 - c₂) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp [s₂]
    have hx_eq : ‖(x : ℂ) ^ (s₁ + s₂)‖ = x ^ (c₁ + c₂) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp [s₁, s₂]
    have ht2_pow : (1 + |t₂|) ^ A1 * (1 + |t₂|) ^ A2 = (1 + |t₂|) ^ (A1 + A2) :=
      (Real.rpow_add (by positivity) A1 A2).symm
    simp only [F₂, norm_mul, div_eq_mul_inv, mul_inv, hy_eq, hx_eq]
    calc ‖riemannZeta (2 - s₂)‖ * ‖riemannZeta (1 - s₂ + s₁)‖ *
          (‖(riemannZeta (2 + s₁ - s₂))⁻¹‖ * ‖(riemannZeta s₂)⁻¹‖) *
          y ^ (2 - c₂) * ‖mellinW W (2 - s₂)‖ * x ^ (c₁ + c₂) * ‖mellinW W s₁‖ * ‖mellinW W s₂‖
        ≤ (C1 * (1 + |t₂|) ^ A1) * (C2 * (1 + |t₁|) ^ A2 * (1 + |t₂|) ^ A2) *
            (C3 * C4) * y ^ (2 - c₂) * Cm * x ^ (c₁ + c₂) * ‖mellinW W s₁‖ * ‖mellinW W s₂‖ := by
          have := hζ4 t₂; gcongr
      _ = C * ((1 + |t₁|) ^ A2 * ‖mellinW W s₁‖) * ((1 + |t₂|) ^ (A1 + A2) * ‖mellinW W s₂‖) := by
          rw [← ht2_pow]; dsimp only [C]; ring

private lemma termC4_in_out {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {x y c₁ c₂ : ℝ} (hx : 0 < x) (hy : 0 < y) (hc₁ : 1 < c₁) (hc₂ : 1 < c₂)
    (hsum : c₁ + c₂ < 3) :
    let F₄ : ℂ → ℂ → ℂ := fun s₁ s₂ ↦
      riemannZeta (3 - s₁ - s₂) * riemannZeta (2 - s₁) * riemannZeta (2 - s₂) /
          (riemannZeta (4 - (s₁ + s₂)) * riemannZeta s₁ * riemannZeta s₂) *
        (y : ℂ) ^ (3 - s₂ - s₁) * (x : ℂ) ^ (s₁ + s₂) *
        mellinW W (3 - s₁ - s₂) * mellinW W s₁ * mellinW W s₂
    (∀ t₁ : ℝ, Complex.VerticalIntegrable
      (fun s₂ ↦ F₄ ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) s₂) c₂) ∧
    Complex.VerticalIntegrable (fun s₁ ↦ verticalIntegral (fun s₂ ↦ F₄ s₁ s₂) c₂) c₁ := by
  intro F₄
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hcont : Continuous fun p : ℝ × ℝ ↦
      F₄ ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I) := by
    have hc1 := continuous_riemannZeta_of_re_ne_one (f := fun p : ℝ × ℝ ↦
      3 - ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) - ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I))
      (by fun_prop) (fun _ ↦ by simp; linarith)
    have hc2 := continuous_riemannZeta_of_re_ne_one (f := fun p : ℝ × ℝ ↦
      2 - ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I)) (by fun_prop) (fun _ ↦ by simp; linarith)
    have hc3 := continuous_riemannZeta_of_re_ne_one (f := fun p : ℝ × ℝ ↦
      2 - ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I)) (by fun_prop) (fun _ ↦ by simp; linarith)
    have hc4 := continuous_inv_riemannZeta_of_one_lt_re (f := fun p : ℝ × ℝ ↦
      4 - (((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) + ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I)))
      (by fun_prop) (fun _ ↦ by simp; linarith)
    have hcy := Continuous.const_cpow (b := (y : ℂ)) (f := fun p : ℝ × ℝ ↦
      3 - ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I) - ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I))
      (by fun_prop) (Or.inl hy0)
    have hm_mid := continuous_mellinW_comp hW_diff hW_supp hW_pos (by fun_prop :
      Continuous fun p : ℝ × ℝ ↦
        3 - ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) - ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I))
    simp only [F₄, div_eq_mul_inv, mul_inv]
    exact (((((((((hc1.mul hc2).mul hc3).mul ((hc4.mul (continuous_inv_zeta_line_fst c₁ hc₁)).mul
      (continuous_inv_zeta_line_snd c₂ hc₂))).mul hcy).mul
      (continuous_cpow_sum_lines hx c₁ c₂)).mul hm_mid).mul
      (continuous_mellinW_line_fst hW_diff hW_supp hW_pos c₁)).mul
      (continuous_mellinW_line_snd hW_diff hW_supp hW_pos c₂)))
  have hbd : ∃ C A₁ A₂ : ℝ, 0 ≤ C ∧ ∀ t₁ t₂ : ℝ,
      ‖F₄ ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        C * ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
          ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖) := by
    obtain ⟨C1, A1, hC1, hA1, hζ1⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
      (a := 3 - c₁ - c₂) (b := 3 - c₁ - c₂) (fun h ↦ by linarith [h.2])
    obtain ⟨C2, A2, hC2, _, hζ2⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
      (a := 2 - c₁) (b := 2 - c₁) (fun h ↦ by linarith [h.2])
    obtain ⟨C3, A3, hC3, _, hζ3⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
      (a := 2 - c₂) (b := 2 - c₂) (fun h ↦ by linarith [h.2])
    obtain ⟨C4, _, hζ4⟩ :=
      exists_inv_norm_riemannZeta_le_of_one_lt (c := 4 - (c₁ + c₂)) (by linarith)
    obtain ⟨C5, _, hζ5⟩ := inv_norm_riemannZeta_line_bound hc₁
    obtain ⟨C6, _, hζ6⟩ := inv_norm_riemannZeta_line_bound hc₂
    obtain ⟨Cm, _, hm_mid⟩ := norm_mellinW_line_le hW_diff hW_supp hW_pos (3 - c₁ - c₂)
    let C : ℝ := C1 * C2 * C3 * C4 * C5 * C6 * y ^ (3 - c₂ - c₁) * x ^ (c₁ + c₂) * Cm
    refine ⟨C, A1 + A2, A1 + A3, by positivity, fun t₁ t₂ ↦ ?_⟩
    set s₁ : ℂ := (c₁ : ℂ) + (t₁ : ℂ) * Complex.I; set s₂ : ℂ := (c₂ : ℂ) + (t₂ : ℂ) * Complex.I
    have hb1 : ‖riemannZeta (3 - s₁ - s₂)‖ ≤ C1 * (1 + |t₁|) ^ A1 * (1 + |t₂|) ^ A1 := by
      have h := hζ1 (3 - s₁ - s₂) (by simp [s₁, s₂]) (by simp [s₁, s₂])
      have him : |(3 - s₁ - s₂).im| = |t₁ + t₂| := by
        simp only [s₁, s₂, Complex.sub_im, Complex.im_ofNat, Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
          add_zero, zero_add, zero_sub]
        rw [show -t₁ - t₂ = -(t₁ + t₂) by ring, abs_neg]
      rw [him] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_add_le hA1 t₁ t₂) hC1.le).trans_eq
        (by ring))
    have hb2 : ‖riemannZeta (2 - s₁)‖ ≤ C2 * (1 + |t₁|) ^ A2 := by
      simpa [s₁] using hζ2 (2 - s₁) (by simp [s₁]) (by simp [s₁])
    have hb3 : ‖riemannZeta (2 - s₂)‖ ≤ C3 * (1 + |t₂|) ^ A3 := by
      simpa [s₂] using hζ3 (2 - s₂) (by simp [s₂]) (by simp [s₂])
    have hb4 : ‖(riemannZeta (4 - (s₁ + s₂)))⁻¹‖ ≤ C4 := by
      simpa [norm_inv] using hζ4 (4 - (s₁ + s₂)) (by simp [s₁, s₂])
    have hm_bd : ‖mellinW W (3 - s₁ - s₂)‖ ≤ Cm := by
      rw [show 3 - s₁ - s₂ = ((3 - c₁ - c₂ : ℝ) : ℂ) + ((-(t₁ + t₂) : ℝ) : ℂ) * Complex.I by
        simp [s₁, s₂]; ring]
      exact hm_mid (-(t₁ + t₂))
    have hy_eq : ‖(y : ℂ) ^ (3 - s₂ - s₁)‖ = y ^ (3 - c₂ - c₁) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp [s₁, s₂]
    have hx_eq : ‖(x : ℂ) ^ (s₁ + s₂)‖ = x ^ (c₁ + c₂) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp [s₁, s₂]
    have ht1_pow : (1 + |t₁|) ^ A1 * (1 + |t₁|) ^ A2 = (1 + |t₁|) ^ (A1 + A2) :=
      (Real.rpow_add (by positivity) A1 A2).symm
    have ht2_pow : (1 + |t₂|) ^ A1 * (1 + |t₂|) ^ A3 = (1 + |t₂|) ^ (A1 + A3) :=
      (Real.rpow_add (by positivity) A1 A3).symm
    simp only [F₄, norm_mul, div_eq_mul_inv, mul_inv, hy_eq, hx_eq]
    calc ‖riemannZeta (3 - s₁ - s₂)‖ * ‖riemannZeta (2 - s₁)‖ * ‖riemannZeta (2 - s₂)‖ *
          (‖(riemannZeta (4 - (s₁ + s₂)))⁻¹‖ * ‖(riemannZeta s₁)⁻¹‖ * ‖(riemannZeta s₂)⁻¹‖) *
          y ^ (3 - c₂ - c₁) * x ^ (c₁ + c₂) * ‖mellinW W (3 - s₁ - s₂)‖ *
          ‖mellinW W s₁‖ * ‖mellinW W s₂‖
        ≤ (C1 * (1 + |t₁|) ^ A1 * (1 + |t₂|) ^ A1) * (C2 * (1 + |t₁|) ^ A2) *
            (C3 * (1 + |t₂|) ^ A3) * (C4 * C5 * C6) *
            y ^ (3 - c₂ - c₁) * x ^ (c₁ + c₂) * Cm * ‖mellinW W s₁‖ * ‖mellinW W s₂‖ := by
          have := hζ5 t₁; have := hζ6 t₂; gcongr
      _ = C * ((1 + |t₁|) ^ (A1 + A2) * ‖mellinW W s₁‖) *
            ((1 + |t₂|) ^ (A1 + A3) * ‖mellinW W s₂‖) := by
          rw [← ht1_pow, ← ht2_pow]; dsimp only [C]; ring
  exact in_out_of_mellin_bound hW_diff hW_supp hW_pos hcont hbd

private lemma termR_in_out (hRH : RiemannHypothesis) {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {x y c₁ c₂ c₃' : ℝ} (hx : 0 < x) (hy : 0 < y) (hc₁ : 1 < c₁) (hc₂ : 1 < c₂)
    (hc₃'_1 : c₃' < 2 - c₁) (hc₃'_2 : c₃' < 2 - c₂) (hc₃'_12 : c₃' < 3 - (c₁ + c₂))
    (hσ₀ : 1 / 2 < 2 * c₃' + c₁ + c₂ - 2) :
    let F₅ : ℂ → ℂ → ℂ := fun s₁ s₂ ↦
      ramanujanH W s₁ s₂ y c₃' / (riemannZeta s₁ * riemannZeta s₂) *
        (x : ℂ) ^ (s₁ + s₂) * mellinW W s₁ * mellinW W s₂
    (∀ t₁ : ℝ, Complex.VerticalIntegrable
      (fun s₂ ↦ F₅ ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) s₂) c₂) ∧
    Complex.VerticalIntegrable (fun s₁ ↦ verticalIntegral (fun s₂ ↦ F₅ s₁ s₂) c₂) c₁ := by
  intro F₅
  have hc₃'_1' : c₃' < 1 := by linarith
  have hcont : Continuous fun p : ℝ × ℝ ↦
      F₅ ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I) := by
    have hH := continuous_ramanujanH_vertical_of_rh hRH hW_diff hW_supp hW_pos hy
      hc₃'_1' hc₃'_1 hc₃'_2 hc₃'_12 hσ₀
    simp only [F₅, div_eq_mul_inv, mul_inv]
    exact (((hH.mul ((continuous_inv_zeta_line_fst c₁ hc₁).mul
      (continuous_inv_zeta_line_snd c₂ hc₂))).mul (continuous_cpow_sum_lines hx c₁ c₂)).mul
      (continuous_mellinW_line_fst hW_diff hW_supp hW_pos c₁)).mul
      (continuous_mellinW_line_snd hW_diff hW_supp hW_pos c₂)
  have hbd : ∃ C A₁ A₂ : ℝ, 0 ≤ C ∧ ∀ t₁ t₂ : ℝ,
      ‖F₅ ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        C * ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
          ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖) := by
    obtain ⟨CH, P₁, P₂, _, _, _, hH⟩ := exists_norm_ramanujanH_le_on_lines_of_rh
      hRH hW_diff hW_supp hW_pos hy hc₃'_1' hc₃'_1 hc₃'_2 hc₃'_12 hσ₀
    obtain ⟨C1, _, hζ1⟩ := inv_norm_riemannZeta_line_bound hc₁
    obtain ⟨C2, _, hζ2⟩ := inv_norm_riemannZeta_line_bound hc₂
    let C : ℝ := CH * y ^ c₃' * C1 * C2 * x ^ (c₁ + c₂)
    refine ⟨C, P₁, P₂, by positivity, fun t₁ t₂ ↦ ?_⟩
    set s₁ : ℂ := (c₁ : ℂ) + (t₁ : ℂ) * Complex.I; set s₂ : ℂ := (c₂ : ℂ) + (t₂ : ℂ) * Complex.I
    have hbH := hH s₁ s₂ (by simp [s₁]) (by simp [s₂])
    have hx_eq : ‖(x : ℂ) ^ (s₁ + s₂)‖ = x ^ (c₁ + c₂) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp [s₁, s₂]
    simp only [F₅, norm_mul, div_eq_mul_inv, mul_inv, hx_eq]
    calc ‖ramanujanH W s₁ s₂ y c₃'‖ * (‖(riemannZeta s₁)⁻¹‖ * ‖(riemannZeta s₂)⁻¹‖) *
          x ^ (c₁ + c₂) * ‖mellinW W s₁‖ * ‖mellinW W s₂‖
        ≤ (CH * y ^ c₃' * (1 + |t₁|) ^ P₁ * (1 + |t₂|) ^ P₂) * (C1 * C2) * x ^ (c₁ + c₂) *
            ‖mellinW W s₁‖ * ‖mellinW W s₂‖ := by
          have := hζ1 t₁; have := hζ2 t₂
          rw [show s₁.im = t₁ by simp [s₁], show s₂.im = t₂ by simp [s₂]] at hbH; gcongr
      _ = C * ((1 + |t₁|) ^ P₁ * ‖mellinW W s₁‖) * ((1 + |t₂|) ^ P₂ * ‖mellinW W s₂‖) := by
          dsimp only [C]; ring
  exact in_out_of_mellin_bound hW_diff hW_supp hW_pos hcont hbd

/-- **Five-term contour decomposition**: assuming `RiemannHypothesis`, for `0 < x`, `0 < y`,
`1 < c₁, c₂` with `c₁ ≠ c₂`, `c₁ + c₂ < 3`, `|c₁ - c₂| < 1`, and `c₃'` satisfying the strip
conditions, `smoothedSecondMoment W x y = termC1 + termC2 + termC3 + termC4 + termR`. -/
theorem smoothedSecondMoment_eq_sum_terms_of_rh (hRH : RiemannHypothesis) {x y c₁ c₂ c₃' : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hc₁ : 1 < c₁) (hc₂ : 1 < c₂) (hne : c₁ ≠ c₂)
    (hsum : c₁ + c₂ < 3) (hdiff : |c₁ - c₂| < 1) (hc₃'_lo : -2 < c₃')
    (hc₃'_1 : c₃' < 2 - c₁) (hc₃'_2 : c₃' < 2 - c₂) (hc₃'_12 : c₃' < 3 - (c₁ + c₂))
    (hσ₀ : 1 / 2 < 2 * c₃' + c₁ + c₂ - 2) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) :
    smoothedSecondMoment W x y =
      termC1 W x y c₁ c₂ + termC2 W x y c₁ c₂ + termC3 W x y c₁ c₂ +
        termC4 W x y c₁ c₂ + termR W x y c₁ c₂ c₃' := by
  rw [smoothedSecondMoment_eq_doubleVerticalIntegral hx hy hc₁ hc₂ (by norm_num : (1 : ℝ) < 2)
    hW_diff hW_supp hW_pos]
  let F₂_fn : ℂ → ℂ → ℂ := fun s₁ s₂ ↦
    riemannZeta (2 - s₂) * riemannZeta (1 - s₂ + s₁) /
        (riemannZeta (2 + s₁ - s₂) * riemannZeta s₂) *
      (y : ℂ) ^ (2 - s₂) * mellinW W (2 - s₂) * (x : ℂ) ^ (s₁ + s₂) *
      mellinW W s₁ * mellinW W s₂
  let F : Fin 5 → ℂ → ℂ → ℂ := fun i ↦ match i with
    | 0 => fun s₁ s₂ ↦ riemannZeta (s₁ + s₂ - 1) / riemannZeta (s₁ + s₂) * (y : ℂ) * mellinW W 1 *
        (x : ℂ) ^ (s₁ + s₂) * mellinW W s₁ * mellinW W s₂
    | 1 => F₂_fn
    | 2 => fun s₁ s₂ ↦ riemannZeta (2 - s₁) * riemannZeta (1 - s₁ + s₂) /
          (riemannZeta (2 + s₂ - s₁) * riemannZeta s₁) *
        (y : ℂ) ^ (2 - s₁) * mellinW W (2 - s₁) * (x : ℂ) ^ (s₁ + s₂) *
        mellinW W s₁ * mellinW W s₂
    | 3 => fun s₁ s₂ ↦ riemannZeta (3 - s₁ - s₂) * riemannZeta (2 - s₁) * riemannZeta (2 - s₂) /
          (riemannZeta (4 - (s₁ + s₂)) * riemannZeta s₁ * riemannZeta s₂) *
        (y : ℂ) ^ (3 - s₂ - s₁) * (x : ℂ) ^ (s₁ + s₂) *
        mellinW W (3 - s₁ - s₂) * mellinW W s₁ * mellinW W s₂
    | 4 => fun s₁ s₂ ↦ ramanujanH W s₁ s₂ y c₃' / (riemannZeta s₁ * riemannZeta s₂) *
        (x : ℂ) ^ (s₁ + s₂) * mellinW W s₁ * mellinW W s₂
  have hcongr : doubleVerticalIntegral
      (fun s₁ s₂ ↦ ramanujanH W s₁ s₂ y 2 / (riemannZeta s₁ * riemannZeta s₂) *
        (x : ℂ) ^ (s₁ + s₂) * mellinW W s₁ * mellinW W s₂) c₁ c₂ =
      doubleVerticalIntegral (fun s₁ s₂ ↦ ∑ i : Fin 5, F i s₁ s₂) c₁ c₂ := by
    refine doubleVerticalIntegral_congr_of_re fun s₁ s₂ hs₁ hs₂ ↦ ?_
    have hshift := ramanujanH_shift_of_rh hRH hW_diff hW_supp hW_pos (s₁ := s₁) (s₂ := s₂)
      (c₃ := 2) (c₃' := c₃') hy (by linarith) (by linarith) (by rw [hs₁, hs₂]; exact hne)
      (by linarith) (by rw [hs₁, hs₂]; exact hdiff) (by norm_num : (1 : ℝ) < 2) hc₃'_lo
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hz₁ : riemannZeta s₁ ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
    have hz₂ : riemannZeta s₂ ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
    rw [hshift, Fin.sum_univ_five]
    have hy_eq : (y : ℂ) ^ (3 - s₁ - s₂) = (y : ℂ) ^ (3 - s₂ - s₁) := by ring_nf
    dsimp only [F, F₂_fn]; rw [hy_eq]; field_simp [hz₁, hz₂]
  have h1 := termC1_in_out hW_diff hW_supp hW_pos hx hy hc₁ hc₂
  have h2 := termC2_cont_and_bound hW_diff hW_supp hW_pos hx hy hc₂ hne hdiff
  have h2_io := in_out_of_mellin_bound hW_diff hW_supp hW_pos (G := F₂_fn) h2.1 h2.2
  have h3_swap := termC2_cont_and_bound hW_diff hW_supp hW_pos hx hy hc₁ hne.symm
    (by simpa only [abs_sub_comm] using hdiff)
  have h3_eq : ∀ t₁ t₂ : ℝ,
      F 2 ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I) =
        F₂_fn ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I) ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) := by
    intro t₁ t₂; dsimp only [F, F₂_fn]; rw [add_comm ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)]; ring_nf
  have h3_cont : Continuous fun p : ℝ × ℝ ↦
      F 2 ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I) := by
    rw [show (fun p : ℝ × ℝ ↦
        F 2 ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) ((c₂ : ℂ) + (p.2 : ℂ) * Complex.I)) =
        (fun p : ℝ × ℝ ↦ F₂_fn ((c₂ : ℂ) + (p.1 : ℂ) * Complex.I)
          ((c₁ : ℂ) + (p.2 : ℂ) * Complex.I)) ∘ Prod.swap from funext fun p ↦ h3_eq p.1 p.2]
    exact h3_swap.1.comp continuous_swap
  have h3_bd : ∃ C A₁ A₂ : ℝ, 0 ≤ C ∧ ∀ t₁ t₂ : ℝ,
      ‖F 2 ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        C * ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
          ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖) := by
    obtain ⟨C, A₁, A₂, hC, hle⟩ := h3_swap.2
    exact ⟨C, A₂, A₁, hC, fun t₁ t₂ ↦ by rw [h3_eq t₁ t₂]; exact (hle t₂ t₁).trans_eq (by ring)⟩
  have h3_io := in_out_of_mellin_bound hW_diff hW_supp hW_pos (G := F 2) h3_cont h3_bd
  have h4 := termC4_in_out hW_diff hW_supp hW_pos hx hy hc₁ hc₂ hsum
  have h5 := termR_in_out hRH hW_diff hW_supp hW_pos hx hy hc₁ hc₂ hc₃'_1 hc₃'_2 hc₃'_12 hσ₀
  have h_in : ∀ i ∈ Finset.univ, ∀ t₁ : ℝ,
      Complex.VerticalIntegrable (fun s₂ ↦ F i ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) s₂) c₂ := by
    intro i _ t₁; fin_cases i
    · exact h1.1 t₁
    · exact h2_io.1 t₁
    · exact h3_io.1 t₁
    · exact h4.1 t₁
    · exact h5.1 t₁
  have h_out : ∀ i ∈ Finset.univ,
      Complex.VerticalIntegrable (fun s₁ ↦ verticalIntegral (fun s₂ ↦ F i s₁ s₂) c₂) c₁ := by
    intro i _; fin_cases i
    · exact h1.2
    · exact h2_io.2
    · exact h3_io.2
    · exact h4.2
    · exact h5.2
  rw [hcongr, doubleVerticalIntegral_finset_sum Finset.univ h_in h_out, Fin.sum_univ_five]
  dsimp only [F, F₂_fn]
  rw [← termC1_def, ← termC2_def, ← termC3_def, ← termC4_def,
    ← termR_eq_doubleVerticalIntegral_ramanujanH]

end Section31Decomposition

end Papers.arxiv_2506_18395

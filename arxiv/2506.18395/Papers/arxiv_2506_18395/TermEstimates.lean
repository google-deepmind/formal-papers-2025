module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Ziwei, Zheng Zhiyong, "The second
   moment of Ramanujan sums", arXiv:2506.18395v3, https://arxiv.org/abs/2506.18395. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18395.ContourShifts
public import Papers.arxiv_2506_18395.ZetaEstimates

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Contour-Shift Estimates for `C₁` and `C₂`

This module formalizes Subsection 3.2 and the `C₂` estimate in Subsection 3.4 of Hong and Zheng's
paper *The second moment of Ramanujan sums* (`arXiv:2506.18395v3`), establishing the asymptotic main
term and remainder bound for `termC1`, the `termC2` upper bound, and the direct refutation of
Eq. (3.2) on the critical line, together with reusable Mellin-decay and pole-shift helpers.

## Main declarations

- `Papers.arxiv_2506_18395.exists_decay_sq_of_mellin_poly`,
  `Papers.arxiv_2506_18395.norm_verticalIntegral_le_of_mellin_bound`,
  `Papers.arxiv_2506_18395.norm_doubleVerticalIntegral_le_of_mellin_bound`,
  `Papers.arxiv_2506_18395.verticalIntegral_shift_zeta_pole`,
  `Papers.arxiv_2506_18395.norm_mellinW_line_le`,
  `Papers.arxiv_2506_18395.differentiableOn_invRiemannZetaAnalytic_add_of_rh`,
  `Papers.arxiv_2506_18395.differentiableOn_invRiemannZetaAnalytic_sub_of_rh`,
  `Papers.arxiv_2506_18395.continuous_invRiemannZetaAnalytic_of_rh`,
  `Papers.arxiv_2506_18395.continuous_mellinW_of`: reusable Mellin-weighted integral bounds,
  single-pole zeta contour shifts, and holomorphicity/continuity helpers.
- `Papers.arxiv_2506_18395.verticalIntegral_mellinW_two_sub_mul_mellinW_eq`: invariance of
  `(2πi)⁻¹ ∫_{(c)} Ŵ(2 - s) Ŵ(s) ds` with respect to the vertical line abscissa `c : ℝ`.
- `Papers.arxiv_2506_18395.termC1_estimate_of_rh`,
  `Papers.arxiv_2506_18395.not_functional_eq_bound_at_half`: Subsection 3.2 main-term
  extraction and remainder bound `O(y x^{1/2 + ε₀})` for `termC1` under `RiemannHypothesis`, plus
  the refutation of Eq. (3.2) at `σ = 1 / 2`.
- `Papers.arxiv_2506_18395.termC2_estimate_of_rh`: Subsection 3.4 upper bound
  `O(y^{1/2 + ε₀/2} x^{3/2 + ε₀/2})` for `termC2` under `RiemannHypothesis`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2506.18395v3`):
- Section 3.2 (`The first main term in C(x, y)`), Eq. (3.3) and Eq. (3.2) (lines 295–299).
- Section 3.4 (`Error terms`), Eq. (3.6).

## Formalization notes

- In Subsection 3.2, eq. (3.2) (lines 295–299) claims
  `|\zeta(σ + it)| \ll (|t| / 2\pi)^{1/2 - σ}(1 + 1/|t|) |\zeta(1 - σ)|` for `-1 \le σ \le 1/2`.
  `not_functional_eq_bound_at_half` refutes this bound at `σ = 1/2` unconditionally; the `termC1`
  bound uses polynomial strip bounds on `ζ` and `1/ζ` together with the rapid vertical decay of
  `Ŵ` (the functional-equation bound itself holds on `-1 ≤ a ≤ σ ≤ b < 0`).
-/

public section

open Complex Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2506_18395

/-! ### Reusable Mellin-decay, contour-shift, and norm-bound helpers -/

section EstimateHelpers

private lemma rpow_one_add_abs_add_le {A : ℝ} (hA : 0 ≤ A) (a b : ℝ) :
    (1 + |a + b|) ^ A ≤ (1 + |a|) ^ A * (1 + |b|) ^ A := by
  rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 + |a|) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (one_add_abs_add_le a b) hA

private lemma rpow_one_add_abs_sub_le {A : ℝ} (hA : 0 ≤ A) (a b : ℝ) :
    (1 + |a - b|) ^ A ≤ (1 + |a|) ^ A * (1 + |b|) ^ A := by
  rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 + |a|) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (one_add_abs_sub_le a b) hA

private lemma rpow_add2 {x : ℝ} (hx : 0 < x) (a b : ℝ) : x ^ a * x ^ b = x ^ (a + b) :=
  (Real.rpow_add hx a b).symm

private lemma rpow_add3 {x : ℝ} (hx : 0 < x) (a b c : ℝ) :
    x ^ a * x ^ b * x ^ c = x ^ (a + b + c) := by
  rw [Real.rpow_add hx, Real.rpow_add hx]

/-- Uniform vertical line bound on `‖mellinW W (c + i t)‖`. -/
theorem norm_mellinW_line_le {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) (c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖mellinW W ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C := by
  obtain ⟨C, hC, hbd⟩ := mellinW_vertical_decay hW_diff hW_supp hW_pos le_rfl 0
  exact ⟨C, hC, fun t ↦ by simpa using hbd c ⟨le_rfl, le_rfl⟩ t⟩

/-- Rapid polynomial-times-quadratic vertical decay `(1 + |t|)^A * ‖Ŵ(σ + it)‖ ≤ C / (1 + t²)`
uniformly on `[a, b]`. -/
theorem exists_decay_sq_of_mellin_poly {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {a b : ℝ} (hab : a ≤ b) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc a b, ∀ t : ℝ,
      (1 + |t|) ^ A * ‖mellinW W ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + t ^ 2) := by
  let E : ℕ := ⌈max A 0⌉₊ + 2
  obtain ⟨C, hC, hm⟩ := mellinW_vertical_decay hW_diff hW_supp hW_pos hab E
  refine ⟨C, hC, fun σ hσ t ↦ ?_⟩
  have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have ht_pos : 0 < 1 + |t| := by positivity
  have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
    rw [← sq_abs t, add_sq, one_pow, mul_one]
    nlinarith [abs_nonneg t]
  have hAE : A + 2 ≤ (E : ℝ) := by
    have := Nat.le_ceil (max A 0)
    dsimp only [E]; push_cast
    linarith [le_max_left A 0]
  have hpow : (1 + |t|) ^ A * (1 + t ^ 2) ≤ (1 + |t|) ^ E := by
    calc (1 + |t|) ^ A * (1 + t ^ 2) ≤ (1 + |t|) ^ A * (1 + |t|) ^ 2 := by gcongr
      _ = (1 + |t|) ^ (A + (2 : ℕ)) := by
          rw [← Real.rpow_natCast (1 + |t|) 2, ← Real.rpow_add ht_pos]
      _ ≤ (1 + |t|) ^ E := by
          rw [← Real.rpow_natCast (1 + |t|) E]
          exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num; exact hAE)
  have hmul : (1 + |t|) ^ A * (1 + t ^ 2) *
      ‖mellinW W ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C :=
    (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (hm σ hσ t)
  rw [le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)]
  linarith [hmul]

/-- Norm bound on a `verticalIntegral` from a pointwise bound by
`M * (1 + |t|)^A * ‖mellinW W (c + it)‖`. -/
theorem norm_verticalIntegral_le_of_mellin_bound {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {c : ℝ} {G : ℂ → ℂ} {M A : ℝ}
    (hle : ∀ t : ℝ, ‖G ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      M * ((1 + |t|) ^ A * ‖mellinW W ((c : ℂ) + (t : ℂ) * Complex.I)‖)) :
    ‖verticalIntegral G c‖ ≤
      (2 * Real.pi)⁻¹ * M *
        ∫ t : ℝ, (1 + |t|) ^ A * ‖mellinW W ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
  have hm := integrable_one_add_abs_rpow_mul_norm_mellinW hW_diff hW_supp hW_pos c A
  have hi : ∫ t : ℝ, ‖G ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      M * ∫ t : ℝ, (1 + |t|) ^ A * ‖mellinW W ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hm.const_mul M) (Eventually.of_forall hle)
  exact (norm_verticalIntegral_le G c).trans
    ((mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq (by ring))

/-- Norm bound on a `doubleVerticalIntegral` from a Mellin-weighted product bound. -/
theorem norm_doubleVerticalIntegral_le_of_mellin_bound {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {c₁ c₂ : ℝ} {G : ℂ → ℂ → ℂ} {M A₁ A₂ : ℝ}
    (hle : ∀ t₁ t₂ : ℝ,
      ‖G ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        M * ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
          ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖)) :
    ‖doubleVerticalIntegral G c₁ c₂‖ ≤
      (2 * Real.pi)⁻¹ ^ 2 * M *
        (∫ t₁ : ℝ, (1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
        (∫ t₂ : ℝ, (1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖) := by
  let I₂ : ℝ := ∫ t₂ : ℝ, (1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖
  rw [doubleVerticalIntegral_def]
  have hout : ∀ t₁ : ℝ,
      ‖verticalIntegral (fun s₂ ↦ G ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) s₂) c₂‖ ≤
        ((2 * Real.pi)⁻¹ * M * I₂) *
          ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) := by
    intro t₁
    have hpt : ∀ t₂ : ℝ,
        ‖G ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
          (M * ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖)) *
            ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂ : ℂ) + (t₂ : ℂ) * Complex.I)‖) :=
      fun t₂ ↦ (hle t₁ t₂).trans_eq (by ring)
    exact (norm_verticalIntegral_le_of_mellin_bound hW_diff hW_supp hW_pos
      hpt).trans_eq (by dsimp only [I₂]; ring)
  exact (norm_verticalIntegral_le_of_mellin_bound hW_diff hW_supp hW_pos
    hout).trans_eq (by dsimp only [I₂]; ring)

/-- Vertical contour shift across the simple pole of `riemannZeta (s + δ)` at `s = 1 - δ`. -/
theorem verticalIntegral_shift_zeta_pole {δ : ℂ} {h : ℂ → ℂ} {a b α : ℝ}
    (haα : α < a) (hab : a < b) (ha2 : -2 < a)
    (hs₀_lo : a < (1 - δ).re) (hs₀_hi : (1 - δ).re < b)
    (hh_diff : DifferentiableOn ℂ h {s : ℂ | α < s.re})
    (hdecay : ∃ B T₀ : ℝ, 0 < B ∧ |(-δ).im| + 1 ≤ T₀ ∧
      ∀ σ t : ℝ, σ ∈ Set.Icc a b → T₀ ≤ |t| →
        ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I + δ) *
          h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B / (1 + t ^ 2)) :
    Integrable (fun t : ℝ ↦
        riemannZeta ((b : ℂ) + (t : ℂ) * Complex.I + δ) * h ((b : ℂ) + (t : ℂ) * Complex.I)) ∧
    Integrable (fun t : ℝ ↦
        riemannZeta ((a : ℂ) + (t : ℂ) * Complex.I + δ) * h ((a : ℂ) + (t : ℂ) * Complex.I)) ∧
    verticalIntegral (fun s ↦ riemannZeta (s + δ) * h s) b =
      h (1 - δ) + verticalIntegral (fun s ↦ riemannZeta (s + δ) * h s) a := by
  classical
  let s₀ : ℂ := 1 - δ
  let R : ℂ := h s₀
  let Φ : ℂ → ℂ := fun s ↦ riemannZeta (s + δ) * h s
  let Ψ : ℂ → ℂ := fun s ↦
    if s = s₀ then dslope h s₀ s₀ + dslope riemannZeta₁ 1 1 * R + R * (s₀ + 2)⁻¹
    else Φ s - R * ((s - s₀)⁻¹ - (s + 2)⁻¹)
  have hs₀_im : |s₀.im| = |(-δ).im| := by simp [s₀, sub_eq_add_neg]
  have hΨ_diff : DifferentiableOn ℂ Ψ (Complex.re ⁻¹' Set.Icc a b) := by
    intro s hs
    change s.re ∈ Set.Icc a b at hs
    have hs2 : s ≠ -2 := fun h2 ↦ by
      have := congrArg Complex.re h2; simp at this; linarith [hs.1]
    by_cases heq : s = s₀
    · subst heq
      let V : Set ℂ := {z : ℂ | α < z.re}
      have hV_open : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
      have hs₀V : s₀ ∈ V := haα.trans hs₀_lo
      have hdsl_h : DifferentiableAt ℂ (dslope h s₀) s₀ :=
        ((Complex.differentiableOn_dslope (hV_open.mem_nhds hs₀V)).mpr hh_diff).differentiableAt
          (hV_open.mem_nhds hs₀V)
      have hhs₀ : DifferentiableAt ℂ h s₀ := hh_diff.differentiableAt (hV_open.mem_nhds hs₀V)
      have hDr : DifferentiableAt ℂ (fun z ↦ dslope riemannZeta₁ 1 (z + δ)) s₀ :=
        differentiable_dslope_riemannZeta₁.differentiableAt.comp s₀
          (differentiableAt_id.add_const δ)
      have hs₀2 : s₀ + 2 ≠ 0 := fun h2 ↦ hs2 (by linear_combination h2)
      have h2_diff : DifferentiableAt ℂ (fun z : ℂ ↦ R * (z + 2)⁻¹) s₀ :=
        ((differentiableAt_id.add_const (2 : ℂ)).inv hs₀2).const_mul R
      have hL : DifferentiableAt ℂ
          (fun z ↦ dslope h s₀ z + dslope riemannZeta₁ 1 (z + δ) * h z + R * (z + 2)⁻¹) s₀ :=
        (hdsl_h.add (hDr.mul hhs₀)).add h2_diff
      refine (hL.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hV_open.mem_nhds hs₀V] with z _
      rcases eq_or_ne z s₀ with rfl | hne
      · simp [Ψ, s₀, R]
      · have hzd : z + δ ≠ 1 := fun h1 ↦ hne (by linear_combination h1)
        have hzs : z - s₀ ≠ 0 := sub_ne_zero.mpr hne
        simp only [Ψ, hne, ↓reduceIte, Φ]
        rw [dslope_of_ne _ hne, slope_def_field, riemannZeta_eq_inv_sub_add_dslope hzd]
        have heq1 : z + δ - 1 = z - s₀ := by dsimp only [s₀]; ring
        rw [heq1]; field_simp [hzs]; ring
    · have hzd : s + δ ≠ 1 := fun h1 ↦ heq (by linear_combination h1)
      have hsV : s ∈ {z : ℂ | α < z.re} := haα.trans_le hs.1
      have hV_open : IsOpen ({z : ℂ | α < z.re} \ {s₀}) :=
        (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
      have hd_h : DifferentiableAt ℂ h s :=
        hh_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hsV)
      have hd_z : DifferentiableAt ℂ (fun z ↦ riemannZeta (z + δ)) s :=
        (differentiableAt_riemannZeta hzd).comp s (differentiableAt_id.add_const δ)
      have hs2' : s + 2 ≠ 0 := fun h2 ↦ hs2 (by linear_combination h2)
      have hd_g : DifferentiableAt ℂ (fun z ↦ R * ((z - s₀)⁻¹ - (z + 2)⁻¹)) s :=
        (((differentiableAt_id.sub_const s₀).inv (sub_ne_zero.mpr heq)).sub
          ((differentiableAt_id.add_const (2 : ℂ)).inv hs2')).const_mul R
      have hd_pt : DifferentiableAt ℂ (fun z ↦ Φ z - R * ((z - s₀)⁻¹ - (z + 2)⁻¹)) s :=
        (hd_z.mul hd_h).sub hd_g
      refine hd_pt.differentiableWithinAt.congr_of_eventuallyEq ?_
        (by simp only [Ψ, heq, ↓reduceIte])
      filter_upwards [nhdsWithin_le_nhds (hV_open.mem_nhds ⟨hsV, heq⟩)] with z hz
      dsimp only [Ψ]; split_ifs with hc
      · exact absurd hc hz.2
      · rfl
  obtain ⟨B, T₀, hB, hT₀, hdec⟩ := hdecay
  rw [← hs₀_im] at hT₀
  exact verticalIntegral_shift_simple_pole (Φ := Φ) (Ψ := Ψ) (R := R)
    hab hs₀_lo hs₀_hi ha2 hΨ_diff (fun s _ _ hne ↦ by
      dsimp only [Ψ]; split_ifs with hc
      · exact absurd hc hne
      · rfl)
    ⟨B, T₀, hB, hT₀, hdec⟩

/-- Holomorphicity of `s ↦ invRiemannZetaAnalytic (s + δ)` on `1 / 2 - Re δ < Re s`. -/
theorem differentiableOn_invRiemannZetaAnalytic_add_of_rh (hRH : RiemannHypothesis) (δ : ℂ) :
    DifferentiableOn ℂ (fun s ↦ invRiemannZetaAnalytic (s + δ))
      {s : ℂ | 1 / 2 - δ.re < s.re} := by
  intro s hs
  have hre : 1 / 2 < (s + δ).re := by simp; linarith [show 1 / 2 - δ.re < s.re from hs]
  exact ((differentiableOn_invRiemannZetaAnalytic_of_rh hRH).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)).comp s
      (differentiableAt_id.add_const δ) |>.differentiableWithinAt

/-- Holomorphicity of `s ↦ invRiemannZetaAnalytic (c - s)` on `Re s < Re c - 1 / 2`. -/
theorem differentiableOn_invRiemannZetaAnalytic_sub_of_rh (hRH : RiemannHypothesis) (c : ℂ) :
    DifferentiableOn ℂ (fun s ↦ invRiemannZetaAnalytic (c - s))
      {s : ℂ | s.re < c.re - 1 / 2} := by
  intro s hs
  have hre : 1 / 2 < (c - s).re := by simp; linarith [show s.re < c.re - 1 / 2 from hs]
  exact ((differentiableOn_invRiemannZetaAnalytic_of_rh hRH).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)).comp s
      ((differentiableAt_const c).sub differentiableAt_id) |>.differentiableWithinAt

private lemma continuous_riemannZeta_of_re_ne_one {α : Type*} [TopologicalSpace α] {f : α → ℂ}
    (hf : Continuous f) (hne : ∀ p : α, (f p).re ≠ 1) : Continuous fun p ↦ riemannZeta (f p) :=
  continuous_iff_continuousAt.mpr fun p ↦
    (differentiableAt_riemannZeta (fun h ↦ hne p (by rw [h]; simp))).continuousAt.comp
      hf.continuousAt

/-- Continuity of `p ↦ invRiemannZetaAnalytic (f p)` assuming `RiemannHypothesis` and
`1 / 2 < (f p).re`. -/
theorem continuous_invRiemannZetaAnalytic_of_rh (hRH : RiemannHypothesis)
    {α : Type*} [TopologicalSpace α] {f : α → ℂ} (hf : Continuous f)
    (hre : ∀ p : α, 1 / 2 < (f p).re) : Continuous fun p ↦ invRiemannZetaAnalytic (f p) :=
  continuous_iff_continuousAt.mpr fun p ↦
    ((differentiableOn_invRiemannZetaAnalytic_of_rh hRH).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (hre p))).continuousAt.comp
      hf.continuousAt

/-- Continuity of `p ↦ mellinW W (f p)` for smooth compactly supported weights `W` in `(0, ∞)`. -/
theorem continuous_mellinW_of {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0) {α : Type*}
    [TopologicalSpace α] {f : α → ℂ} (hf : Continuous f) : Continuous fun p ↦ mellinW W (f p) :=
  (differentiable_mellinW hW_diff hW_supp hW_pos).continuous.comp hf

private lemma norm_cpow_ofReal_le_max {x a b σ t : ℝ} (hx : 0 < x) (hσ : σ ∈ Set.Icc a b) :
    ‖(x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ max (x ^ a) (x ^ b) := by
  have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hre]
  rcases le_or_gt 1 x with hx1 | hx1
  · exact (Real.rpow_le_rpow_of_exponent_le hx1 hσ.2).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le hσ.1).trans (le_max_left _ _)

end EstimateHelpers

/-! ### Subsection 3.2: Main-term extraction and bound for `termC1`, and eq. (3.2) refutation -/

section TermC1Estimates

/-- Invariance of `(2πi)⁻¹ ∫_{(c)} Ŵ(2 - s) Ŵ(s) ds` with respect to the contour abscissa `c`,
by entireness and rapid vertical decay of `Ŵ`. -/
theorem verticalIntegral_mellinW_two_sub_mul_mellinW_eq {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) (c₁ c₂ : ℝ) :
    verticalIntegral (fun s ↦ mellinW W (2 - s) * mellinW W s) c₁ =
      verticalIntegral (fun s ↦ mellinW W (2 - s) * mellinW W s) c₂ := by
  let Φ : ℂ → ℂ := fun s ↦ mellinW W (2 - s) * mellinW W s
  have hΦ_diff : ∀ {a b : ℝ}, DifferentiableOn ℂ Φ (Complex.re ⁻¹' Set.Icc a b) := fun {a b} ↦ by
    have hm := differentiable_mellinW hW_diff hW_supp hW_pos
    exact ((hm.comp ((differentiable_const 2).sub differentiable_id)).mul hm).differentiableOn
  have hshift : ∀ {a b : ℝ}, a < b → verticalIntegral Φ b = verticalIntegral Φ a := by
    intro a b hab
    obtain ⟨C₁, hC₁, hm₁⟩ := exists_decay_sq_of_mellin_poly hW_diff hW_supp hW_pos hab.le 0
    obtain ⟨C₂, hC₂, hm₂⟩ := exists_decay_sq_of_mellin_poly hW_diff hW_supp hW_pos
      (show 2 - b ≤ 2 - a by linarith) 0
    have hdec : ∃ B T₀ : ℝ, 0 < B ∧ ∀ σ t : ℝ, σ ∈ Set.Icc a b → T₀ ≤ |t| →
        ‖Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B / (1 + t ^ 2) := by
      refine ⟨C₁ * C₂, 0, mul_pos hC₁ hC₂, fun σ t hσ _ ↦ ?_⟩
      have b1 := hm₁ σ hσ t
      rw [Real.rpow_zero, one_mul] at b1
      have b2 := hm₂ (2 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ (-t)
      rw [Real.rpow_zero, one_mul, neg_sq] at b2
      have h2eq : 2 - ((σ : ℂ) + (t : ℂ) * Complex.I) =
          ((2 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hden : (1 : ℝ) ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
      calc ‖Φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          = ‖mellinW W (((2 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ *
              ‖mellinW W ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by simp only [Φ, norm_mul, h2eq]
        _ ≤ (C₂ / (1 + t ^ 2)) * (C₁ / (1 + t ^ 2)) :=
            mul_le_mul b2 b1 (norm_nonneg _) (by positivity)
        _ = (C₁ * C₂) / ((1 + t ^ 2) * (1 + t ^ 2)) := by rw [div_mul_div_comm, mul_comm C₂ C₁]
        _ ≤ (C₁ * C₂) / ((1 + t ^ 2) * 1) := by gcongr
        _ = (C₁ * C₂) / (1 + t ^ 2) := by rw [mul_one]
    exact (verticalIntegral_shift_no_pole hab hΦ_diff hdec).2.2
  rcases lt_trichotomy c₁ c₂ with h | rfl | h
  · exact (hshift h).symm
  · rfl
  · exact hshift h

private lemma termC1_shift_s2 (hRH : RiemannHypothesis) {W : ℝ → ℝ}
    (hW_diff : ContDiff ℝ ∞ W) (hW_supp : HasCompactSupport W)
    (hW_pos : tsupport W ⊆ Set.Ioi 0) {x y c₁ c₂ c₂' : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hc₁ : 1 < c₁) (hc₂' : 0 < c₂')
    (hc₂'_lo : 1 / 2 < c₁ + c₂') (hc₂'_hi : c₂' < 2 - c₁) (hc₁₂ : 2 - c₁ < c₂) :
    termC1 W x y c₁ c₂ =
      ((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
          verticalIntegral (fun s₁ ↦ mellinW W (2 - s₁) * mellinW W s₁) c₁ +
        doubleVerticalIntegral
          (fun s₁ s₂ ↦
            riemannZeta (s₁ + s₂ - 1) * invRiemannZetaAnalytic (s₁ + s₂) * (y : ℂ) *
              mellinW W 1 * (x : ℂ) ^ (s₁ + s₂) * mellinW W s₁ * mellinW W s₂)
          c₁ c₂' := by
  let G : ℂ → ℂ → ℂ := fun s₁ s₂ ↦
    riemannZeta (s₁ + s₂ - 1) * invRiemannZetaAnalytic (s₁ + s₂) * (y : ℂ) *
      mellinW W 1 * (x : ℂ) ^ (s₁ + s₂) * mellinW W s₁ * mellinW W s₂
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hcongr_c₂ : termC1 W x y c₁ c₂ = doubleVerticalIntegral G c₁ c₂ := by
    rw [termC1_def]
    refine doubleVerticalIntegral_congr_of_re fun s₁ s₂ hs₁ hs₂ ↦ ?_
    have hne : s₁ + s₂ ≠ 1 := fun h1 ↦ by
      have := congrArg Complex.re h1; simp at this; linarith [hc₂'_hi, hc₁₂]
    simp only [G, div_eq_mul_inv, invRiemannZetaAnalytic_eq_inv hne]
  have hshift_s₁ : ∀ s₁ : ℂ, s₁.re = c₁ →
      verticalIntegral (fun s₂ ↦ G s₁ s₂) c₂ =
        (y : ℂ) * (x : ℂ) ^ 2 / riemannZeta 2 * mellinW W 1 *
            (mellinW W (2 - s₁) * mellinW W s₁) +
          verticalIntegral (fun s₂ ↦ G s₁ s₂) c₂' := by
    intro s₁ hs₁
    let h : ℂ → ℂ := fun s₂ ↦
      invRiemannZetaAnalytic (s₁ + s₂) * (y : ℂ) * mellinW W 1 * (x : ℂ) ^ (s₁ + s₂) *
        mellinW W s₁ * mellinW W s₂
    have hh_diff : DifferentiableOn ℂ h {s₂ : ℂ | 1 / 2 - s₁.re < s₂.re} := by
      intro s₂ hs₂
      have hre : 1 / 2 < (s₁ + s₂).re := by simp; linarith [show 1 / 2 - s₁.re < s₂.re from hs₂]
      have hd1 : DifferentiableAt ℂ (fun z ↦ invRiemannZetaAnalytic (s₁ + z)) s₂ :=
        ((differentiableOn_invRiemannZetaAnalytic_of_rh hRH).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)).comp s₂
          (differentiableAt_id.const_add s₁)
      have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (s₁ + z)) s₂ :=
        (differentiableAt_id.const_add s₁).const_cpow (Or.inl hx0)
      have hd3 := differentiable_mellinW hW_diff hW_supp hW_pos s₂
      have dc1 : DifferentiableAt ℂ (fun _ : ℂ ↦ (y : ℂ)) s₂ := differentiableAt_const _
      have dc2 : DifferentiableAt ℂ (fun _ : ℂ ↦ mellinW W 1) s₂ := differentiableAt_const _
      have dc3 : DifferentiableAt ℂ (fun _ : ℂ ↦ mellinW W s₁) s₂ := differentiableAt_const _
      exact (((((hd1.mul dc1).mul dc2).mul hd2).mul dc3).mul hd3).differentiableWithinAt
    obtain ⟨Cnum, Anum, hCnum, hAnum, hζnum⟩ :=
      exists_norm_riemannZeta_le_on_strip_one_le_im (c₁ + c₂' - 1) (c₁ + c₂ - 1)
    obtain ⟨Cden, Aden, hCden, hAden, hζden⟩ :=
      exists_norm_invRiemannZetaAnalytic_le_of_rh_ge hRH (σ₀ := c₁ + c₂') hc₂'_lo
    obtain ⟨Cm, hCm, hm⟩ := exists_decay_sq_of_mellin_poly hW_diff hW_supp hW_pos
      (hc₂'_hi.trans hc₁₂).le (Anum + Aden)
    have hdec : ∃ B T₀ : ℝ, 0 < B ∧ |(-(s₁ - 1)).im| + 1 ≤ T₀ ∧
        ∀ σ t : ℝ, σ ∈ Set.Icc c₂' c₂ → T₀ ≤ |t| →
          ‖riemannZeta (((σ : ℂ) + (t : ℂ) * Complex.I) + (s₁ - 1)) *
            h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B / (1 + t ^ 2) := by
      let K : ℝ := (Cnum * (1 + |s₁.im|) ^ Anum) * (Cden * (1 + |s₁.im|) ^ Aden) *
        y * ‖mellinW W 1‖ * max (x ^ (c₁ + c₂')) (x ^ (c₁ + c₂)) * ‖mellinW W s₁‖ * Cm + 1
      refine ⟨K, |(-(s₁ - 1)).im| + 1, by positivity, le_rfl, fun σ t hσ ht ↦ ?_⟩
      set s₂ : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
      have him1 : 1 ≤ |(s₂ + (s₁ - 1)).im| := by
        have htri := abs_sub_abs_le_abs_sub t (-s₁.im)
        rw [sub_neg_eq_add, abs_neg] at htri
        rw [show (s₂ + (s₁ - 1)).im = t + s₁.im by simp [s₂]]
        have ht' : |s₁.im| + 1 ≤ |t| := by simpa using ht
        linarith
      have hn1 : ‖riemannZeta (s₂ + (s₁ - 1))‖ ≤
          Cnum * (1 + |s₁.im|) ^ Anum * (1 + |t|) ^ Anum := by
        have hbd := hζnum (s₂ + (s₁ - 1)) (by simp [s₂, hs₁]; linarith [hσ.1])
          (by simp [s₂, hs₁]; linarith [hσ.2]) him1
        rw [show (s₂ + (s₁ - 1)).im = t + s₁.im by simp [s₂]] at hbd
        exact hbd.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_add_le hAnum t s₁.im)
          hCnum.le).trans_eq (by ring))
      have hn2 : ‖invRiemannZetaAnalytic (s₁ + s₂)‖ ≤
          Cden * (1 + |s₁.im|) ^ Aden * (1 + |t|) ^ Aden := by
        have hbd := hζden (s₁ + s₂) (by simp [s₂, hs₁]; linarith [hσ.1])
        rw [show (s₁ + s₂).im = t + s₁.im by simp [s₂]; ring] at hbd
        exact hbd.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_add_le hAden t s₁.im)
          hCden.le).trans_eq (by ring))
      have hmx : ‖(x : ℂ) ^ (s₁ + s₂)‖ ≤ max (x ^ (c₁ + c₂')) (x ^ (c₁ + c₂)) := by
        have hsum_eq : s₁ + s₂ = ((c₁ + σ : ℝ) : ℂ) + ((s₁.im + t : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [s₂, hs₁]
        rw [hsum_eq]
        exact norm_cpow_ofReal_le_max hx ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      have hm_bd := hm σ hσ t
      have hpow : (1 + |t|) ^ Anum * (1 + |t|) ^ Aden = (1 + |t|) ^ (Anum + Aden) :=
        rpow_add2 (by positivity) Anum Aden
      have hy_eq : ‖(y : ℂ)‖ = y := by rw [Complex.norm_real, Real.norm_of_nonneg hy.le]
      simp only [h, norm_mul, hy_eq]
      calc ‖riemannZeta (s₂ + (s₁ - 1))‖ *
            (‖invRiemannZetaAnalytic (s₁ + s₂)‖ * y * ‖mellinW W 1‖ * ‖(x : ℂ) ^ (s₁ + s₂)‖ *
              ‖mellinW W s₁‖ * ‖mellinW W s₂‖)
          ≤ (Cnum * (1 + |s₁.im|) ^ Anum * (1 + |t|) ^ Anum) *
              ((Cden * (1 + |s₁.im|) ^ Aden * (1 + |t|) ^ Aden) * y * ‖mellinW W 1‖ *
                max (x ^ (c₁ + c₂')) (x ^ (c₁ + c₂)) * ‖mellinW W s₁‖ * ‖mellinW W s₂‖) := by
            gcongr
        _ = (Cnum * (1 + |s₁.im|) ^ Anum) * (Cden * (1 + |s₁.im|) ^ Aden) *
              y * ‖mellinW W 1‖ * max (x ^ (c₁ + c₂')) (x ^ (c₁ + c₂)) * ‖mellinW W s₁‖ *
              ((1 + |t|) ^ (Anum + Aden) * ‖mellinW W s₂‖) := by rw [← hpow]; ring
        _ ≤ (Cnum * (1 + |s₁.im|) ^ Anum) * (Cden * (1 + |s₁.im|) ^ Aden) *
              y * ‖mellinW W 1‖ * max (x ^ (c₁ + c₂')) (x ^ (c₁ + c₂)) * ‖mellinW W s₁‖ *
              (Cm / (1 + t ^ 2)) := by gcongr
        _ ≤ K / (1 + t ^ 2) := by
            rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by dsimp only [K]; linarith)
              (by positivity)
    have hsh := (verticalIntegral_shift_zeta_pole (δ := s₁ - 1) (h := h)
      (haα := by rw [hs₁]; linarith) (hab := hc₂'_hi.trans hc₁₂) (ha2 := by linarith)
      (hs₀_lo := by simp [hs₁]; linarith) (hs₀_hi := by simp [hs₁]; linarith)
      hh_diff hdec).2.2
    have hcongr1 : ∀ c : ℝ,
        verticalIntegral (fun s₂ ↦ G s₁ s₂) c =
          verticalIntegral (fun s₂ ↦ riemannZeta (s₂ + (s₁ - 1)) * h s₂) c := fun c ↦
      verticalIntegral_congr fun t ↦ by
        simp only [G, h, show ((c : ℂ) + (t : ℂ) * Complex.I) + (s₁ - 1) =
          s₁ + ((c : ℂ) + (t : ℂ) * Complex.I) - 1 by ring]
        ring
    rw [hcongr1 c₂, hcongr1 c₂', hsh]
    have hres : h (1 - (s₁ - 1)) =
        (y : ℂ) * (x : ℂ) ^ 2 / riemannZeta 2 * mellinW W 1 *
          (mellinW W (2 - s₁) * mellinW W s₁) := by
      have h12 : (2 : ℂ) ≠ 1 := by norm_num
      simp only [h, show 1 - (s₁ - 1) = 2 - s₁ by ring, show s₁ + (2 - s₁) = 2 by ring,
        invRiemannZetaAnalytic_eq_inv h12, div_eq_mul_inv]
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by rfl, Complex.cpow_natCast]
      ring
    rw [hres]
  have hint1 : Complex.VerticalIntegrable
      (fun s₁ ↦ (y : ℂ) * (x : ℂ) ^ 2 / riemannZeta 2 * mellinW W 1 *
        (mellinW W (2 - s₁) * mellinW W s₁)) c₁ := by
    obtain ⟨Cm2, _, hm2⟩ := norm_mellinW_line_le hW_diff hW_supp hW_pos (2 - c₁)
    let K : ℝ := ‖(y : ℂ) * (x : ℂ) ^ 2 / riemannZeta 2 * mellinW W 1‖ * Cm2
    have hcont : Continuous fun t : ℝ ↦
        (y : ℂ) * (x : ℂ) ^ 2 / riemannZeta 2 * mellinW W 1 *
          (mellinW W (2 - ((c₁ : ℂ) + (t : ℂ) * Complex.I)) *
            mellinW W ((c₁ : ℂ) + (t : ℂ) * Complex.I)) :=
      continuous_const.mul ((continuous_mellinW_of hW_diff hW_supp hW_pos (by fun_prop)).mul
        (continuous_mellinW_of hW_diff hW_supp hW_pos (by fun_prop)))
    refine ((verticalIntegrable_mellinW hW_diff hW_supp hW_pos c₁).norm.const_mul K).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    have h2 : 2 - ((c₁ : ℂ) + (t : ℂ) * Complex.I) =
        ((2 - c₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, norm_mul (mellinW W _), h2]
    have hb := hm2 (-t)
    calc ‖(y : ℂ) * (x : ℂ) ^ 2 / riemannZeta 2 * mellinW W 1‖ *
          (‖mellinW W (((2 - c₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ *
            ‖mellinW W ((c₁ : ℂ) + (t : ℂ) * Complex.I)‖)
        ≤ ‖(y : ℂ) * (x : ℂ) ^ 2 / riemannZeta 2 * mellinW W 1‖ *
            (Cm2 * ‖mellinW W ((c₁ : ℂ) + (t : ℂ) * Complex.I)‖) := by gcongr
      _ = K * ‖mellinW W ((c₁ : ℂ) + (t : ℂ) * Complex.I)‖ := by dsimp only [K]; ring
  have hint2 : Complex.VerticalIntegrable
      (fun s₁ ↦ verticalIntegral (fun s₂ ↦ G s₁ s₂) c₂') c₁ := by
    have hcG : Continuous fun p : ℝ × ℝ ↦
        G ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) ((c₂' : ℂ) + (p.2 : ℂ) * Complex.I) := by
      have c1 := continuous_riemannZeta_of_re_ne_one (f := fun p : ℝ × ℝ ↦
        ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) + ((c₂' : ℂ) + (p.2 : ℂ) * Complex.I) - 1)
        (by fun_prop) (fun _ ↦ by simp; linarith)
      have c2 := continuous_invRiemannZetaAnalytic_of_rh hRH (f := fun p : ℝ × ℝ ↦
        ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) + ((c₂' : ℂ) + (p.2 : ℂ) * Complex.I))
        (by fun_prop) (fun _ ↦ by simpa using hc₂'_lo)
      have c3 := Continuous.const_cpow (b := (x : ℂ)) (f := fun p : ℝ × ℝ ↦
        ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) + ((c₂' : ℂ) + (p.2 : ℂ) * Complex.I))
        (by fun_prop) (Or.inl hx0)
      have c4 := continuous_mellinW_of hW_diff hW_supp hW_pos (f := fun p : ℝ × ℝ ↦
        (c₁ : ℂ) + (p.1 : ℂ) * Complex.I) (by fun_prop)
      have c5 := continuous_mellinW_of hW_diff hW_supp hW_pos (f := fun p : ℝ × ℝ ↦
        (c₂' : ℂ) + (p.2 : ℂ) * Complex.I) (by fun_prop)
      exact (((((c1.mul c2).mul continuous_const).mul continuous_const).mul c3).mul c4).mul c5
    obtain ⟨Cnum, Anum, hCnum, hAnum, hζnum⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
      (a := c₁ + c₂' - 1) (b := c₁ + c₂' - 1) (fun h ↦ by linarith [h.2])
    obtain ⟨Cden, Aden, hCden, hAden, hζden⟩ :=
      exists_norm_invRiemannZetaAnalytic_le_of_rh_ge hRH (σ₀ := c₁ + c₂') hc₂'_lo
    refine verticalIntegrable_outer_of_continuous_of_mellin_bound hW_diff hW_supp hW_pos hcG
      ⟨Cnum * Cden * y * ‖mellinW W 1‖ * x ^ (c₁ + c₂'), Anum + Aden, Anum + Aden,
        by positivity, fun t₁ t₂ ↦ ?_⟩
    set s₁ : ℂ := (c₁ : ℂ) + (t₁ : ℂ) * Complex.I
    set s₂ : ℂ := (c₂' : ℂ) + (t₂ : ℂ) * Complex.I
    have h1 : ‖riemannZeta (s₁ + s₂ - 1)‖ ≤ Cnum * (1 + |t₁|) ^ Anum * (1 + |t₂|) ^ Anum := by
      have hbd := hζnum (s₁ + s₂ - 1) (by simp [s₁, s₂]) (by simp [s₁, s₂])
      rw [show (s₁ + s₂ - 1).im = t₁ + t₂ by simp [s₁, s₂]] at hbd
      exact hbd.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_add_le hAnum t₁ t₂)
        hCnum.le).trans_eq (by ring))
    have h2 : ‖invRiemannZetaAnalytic (s₁ + s₂)‖ ≤
        Cden * (1 + |t₁|) ^ Aden * (1 + |t₂|) ^ Aden := by
      have hbd := hζden (s₁ + s₂) (by simp [s₁, s₂])
      rw [show (s₁ + s₂).im = t₁ + t₂ by simp [s₁, s₂]] at hbd
      exact hbd.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_add_le hAden t₁ t₂)
        hCden.le).trans_eq (by ring))
    have hx_eq : ‖(x : ℂ) ^ (s₁ + s₂)‖ = x ^ (c₁ + c₂') := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp [s₁, s₂]
    have hy_eq : ‖(y : ℂ)‖ = y := by rw [Complex.norm_real, Real.norm_of_nonneg hy.le]
    have p1 := rpow_add2 (by positivity : 0 < 1 + |t₁|) Anum Aden
    have p2 := rpow_add2 (by positivity : 0 < 1 + |t₂|) Anum Aden
    simp only [G, norm_mul, hx_eq, hy_eq]
    calc ‖riemannZeta (s₁ + s₂ - 1)‖ * ‖invRiemannZetaAnalytic (s₁ + s₂)‖ * y *
          ‖mellinW W 1‖ * x ^ (c₁ + c₂') * ‖mellinW W s₁‖ * ‖mellinW W s₂‖
        ≤ (Cnum * (1 + |t₁|) ^ Anum * (1 + |t₂|) ^ Anum) *
            (Cden * (1 + |t₁|) ^ Aden * (1 + |t₂|) ^ Aden) * y * ‖mellinW W 1‖ * x ^ (c₁ + c₂') *
            ‖mellinW W s₁‖ * ‖mellinW W s₂‖ := by gcongr
      _ = (Cnum * Cden * y * ‖mellinW W 1‖ * x ^ (c₁ + c₂')) *
            ((1 + |t₁|) ^ (Anum + Aden) * ‖mellinW W s₁‖) *
            ((1 + |t₂|) ^ (Anum + Aden) * ‖mellinW W s₂‖) := by rw [← p1, ← p2]; ring
  rw [hcongr_c₂, doubleVerticalIntegral_def, verticalIntegral_congr_of_re hshift_s₁,
    verticalIntegral_add hint1 hint2, verticalIntegral_const_mul, ← doubleVerticalIntegral_def]
  have hyx : ((y * x ^ 2 : ℝ) : ℂ) = (y : ℂ) * (x : ℂ) ^ 2 := by push_cast; ring
  rw [hyx]

/-- **Main-term extraction and bound for `termC1`**: assuming `RiemannHypothesis`, for any
`ε₀ ∈ (0, 1 / 4]` and contour lines `1 < c₁ < 3 / 2` with `2 - c₁ < c₂`, extracting the simple pole
at `s₂ = 2 - s₁` and shifting the remaining double integral to `Re s₁ = Re s₂ = 1 / 4 + ε₀ / 2`
yields the main term `(y x² / ζ(2)) Ŵ(1) (2πi)⁻¹ ∫_{(c₂_main)} Ŵ(2 - s) Ŵ(s) ds` plus an error
`O(y x^{1/2 + ε₀})` for `x ≥ 1, y > 0`. -/
theorem termC1_estimate_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {ε₀ c₁ c₂ : ℝ} (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 4) (hc₁ : 1 < c₁) (hc₁_hi : c₁ < 3 / 2)
    (hc₁₂ : 2 - c₁ < c₂) (c₂_main : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ x → 0 < y →
      ‖termC1 W x y c₁ c₂ - ((y * x ^ 2 : ℝ) : ℂ) / riemannZeta 2 * mellinW W 1 *
          verticalIntegral (fun s ↦ mellinW W (2 - s) * mellinW W s) c₂_main‖ ≤
        C * y * x ^ (1 / 2 + ε₀) := by
  let c' : ℝ := 1 / 4 + ε₀ / 2
  have hc'_pos : 0 < c' := by dsimp only [c']; positivity
  have hc'_lt : c' < 2 - c₁ := by dsimp only [c']; linarith
  have hc'_c₁ : c' < c₁ := by dsimp only [c']; linarith
  have hsum_lo : 1 / 2 < c₁ + c' := by dsimp only [c']; linarith
  have hsum_lo' : 1 / 2 < c' + c' := by dsimp only [c']; linarith
  obtain ⟨Cnum, Anum, hCnum, hAnum, hζnum⟩ :=
    exists_norm_riemannZeta_le_on_strip_ne_one (a := c' + c' - 1) (b := c₁ + c' - 1)
      (fun hmem ↦ by linarith [hmem.2, hc'_lt])
  obtain ⟨Cden, Aden, hCden, hAden, hζden⟩ :=
    exists_norm_invRiemannZetaAnalytic_le_of_rh_ge hRH (σ₀ := c' + c') hsum_lo'
  let I₁ := ∫ t₁ : ℝ, (1 + |t₁|) ^ (Anum + Aden) * ‖mellinW W ((c' : ℂ) + (t₁ : ℂ) * Complex.I)‖
  let I₂ := ∫ t₂ : ℝ, (1 + |t₂|) ^ (Anum + Aden) * ‖mellinW W ((c' : ℂ) + (t₂ : ℂ) * Complex.I)‖
  let C : ℝ := (2 * Real.pi)⁻¹ ^ 2 * (Cnum * Cden * ‖mellinW W 1‖) * I₂ * I₁ + 1
  have _hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ by positivity
  have _hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ by positivity
  refine ⟨C, by positivity, fun x y hx hy ↦ ?_⟩
  have hshift2 := termC1_shift_s2 hRH hW_diff hW_supp hW_pos
    (lt_of_lt_of_le zero_lt_one hx) hy hc₁ hc'_pos hsum_lo hc'_lt hc₁₂
  rw [verticalIntegral_mellinW_two_sub_mul_mellinW_eq hW_diff hW_supp hW_pos c₁ c₂_main] at hshift2
  rw [hshift2, add_sub_cancel_left]
  let G : ℂ → ℂ → ℂ := fun s₁ s₂ ↦
    riemannZeta (s₁ + s₂ - 1) * invRiemannZetaAnalytic (s₁ + s₂) * (y : ℂ) *
      mellinW W 1 * (x : ℂ) ^ (s₁ + s₂) * mellinW W s₁ * mellinW W s₂
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hG_cont : Continuous fun p : ℝ × ℝ ↦
      G ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) ((c' : ℂ) + (p.2 : ℂ) * Complex.I) := by
    have g1 := continuous_riemannZeta_of_re_ne_one (f := fun p : ℝ × ℝ ↦
      ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) + ((c' : ℂ) + (p.2 : ℂ) * Complex.I) - 1)
      (by fun_prop) (fun _ ↦ by simp; linarith)
    have g2 := continuous_invRiemannZetaAnalytic_of_rh hRH (f := fun p : ℝ × ℝ ↦
      ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) + ((c' : ℂ) + (p.2 : ℂ) * Complex.I))
      (by fun_prop) (fun _ ↦ by simpa using hsum_lo)
    have g3 := Continuous.const_cpow (b := (x : ℂ)) (f := fun p : ℝ × ℝ ↦
      ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) + ((c' : ℂ) + (p.2 : ℂ) * Complex.I))
      (by fun_prop) (Or.inl hx0)
    exact (((((g1.mul g2).mul continuous_const).mul continuous_const).mul g3).mul
      (continuous_mellinW_of hW_diff hW_supp hW_pos (by fun_prop))).mul
      (continuous_mellinW_of hW_diff hW_supp hW_pos (by fun_prop))
  have hG_bd : ∃ M A₁ A₂ : ℝ, 0 ≤ M ∧ ∀ t₁ t₂ : ℝ,
      ‖G ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) ((c' : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        M * ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
          ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c' : ℂ) + (t₂ : ℂ) * Complex.I)‖) := by
    refine ⟨Cnum * Cden * y * ‖mellinW W 1‖ * x ^ (c₁ + c'), Anum + Aden, Anum + Aden,
      by positivity, fun t₁ t₂ ↦ ?_⟩
    set s₁ : ℂ := (c₁ : ℂ) + (t₁ : ℂ) * Complex.I; set s₂ : ℂ := (c' : ℂ) + (t₂ : ℂ) * Complex.I
    have hb1 : ‖riemannZeta (s₁ + s₂ - 1)‖ ≤ Cnum * (1 + |t₁|) ^ Anum * (1 + |t₂|) ^ Anum := by
      have h := hζnum (s₁ + s₂ - 1) (by simp [s₁, s₂]; linarith) (by simp [s₁, s₂])
      rw [show (s₁ + s₂ - 1).im = t₁ + t₂ by simp [s₁, s₂]] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_add_le hAnum t₁ t₂)
        hCnum.le).trans_eq (by ring))
    have hb2 : ‖invRiemannZetaAnalytic (s₁ + s₂)‖ ≤
        Cden * (1 + |t₁|) ^ Aden * (1 + |t₂|) ^ Aden := by
      have h := hζden (s₁ + s₂) (by simp [s₁, s₂]; linarith)
      rw [show (s₁ + s₂).im = t₁ + t₂ by simp [s₁, s₂]] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_add_le hAden t₁ t₂)
        hCden.le).trans_eq (by ring))
    have hx_eq : ‖(x : ℂ) ^ (s₁ + s₂)‖ = x ^ (c₁ + c') := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le zero_lt_one hx)]; simp [s₁, s₂]
    have hy_eq : ‖(y : ℂ)‖ = y := by rw [Complex.norm_real, Real.norm_of_nonneg hy.le]
    have p1 := rpow_add2 (by positivity : 0 < 1 + |t₁|) Anum Aden
    have p2 := rpow_add2 (by positivity : 0 < 1 + |t₂|) Anum Aden
    simp only [G, norm_mul, hx_eq, hy_eq]
    calc ‖riemannZeta (s₁ + s₂ - 1)‖ * ‖invRiemannZetaAnalytic (s₁ + s₂)‖ * y *
          ‖mellinW W 1‖ * x ^ (c₁ + c') * ‖mellinW W s₁‖ * ‖mellinW W s₂‖
        ≤ (Cnum * (1 + |t₁|) ^ Anum * (1 + |t₂|) ^ Anum) *
            (Cden * (1 + |t₁|) ^ Aden * (1 + |t₂|) ^ Aden) * y * ‖mellinW W 1‖ * x ^ (c₁ + c') *
            ‖mellinW W s₁‖ * ‖mellinW W s₂‖ := by gcongr
      _ = (Cnum * Cden * y * ‖mellinW W 1‖ * x ^ (c₁ + c')) *
            ((1 + |t₁|) ^ (Anum + Aden) * ‖mellinW W s₁‖) *
            ((1 + |t₂|) ^ (Anum + Aden) * ‖mellinW W s₂‖) := by rw [← p1, ← p2]; ring
  have hswap := doubleVerticalIntegral_swap
    (integrable_prod_of_continuous_of_mellin_bound hW_diff hW_supp hW_pos hG_cont hG_bd)
  change doubleVerticalIntegral G c₁ c' = _ at hswap
  have hshift1 : ∀ s₂ : ℂ, s₂.re = c' →
      verticalIntegral (fun s₁ ↦ G s₁ s₂) c₁ = verticalIntegral (fun s₁ ↦ G s₁ s₂) c' := by
    intro s₂ hs₂
    have hdiff1 : DifferentiableOn ℂ (fun s₁ ↦ G s₁ s₂) (Complex.re ⁻¹' Set.Icc c' c₁) := by
      intro s₁ hs₁
      change s₁.re ∈ Set.Icc c' c₁ at hs₁
      have d1 : DifferentiableAt ℂ (fun z ↦ riemannZeta (z + (s₂ - 1))) s₁ :=
        (differentiableAt_riemannZeta fun h1 ↦ by
          have := congrArg Complex.re h1; simp [hs₂] at this; linarith [hs₁.2, hc'_lt]).comp
          s₁ (differentiableAt_id.add_const _)
      have d2 : DifferentiableAt ℂ (fun z ↦ invRiemannZetaAnalytic (z + s₂)) s₁ :=
        differentiableOn_invRiemannZetaAnalytic_add_of_rh hRH s₂ s₁
          (by simp [hs₂]; linarith [hs₁.1, hsum_lo']) |>.differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (by simp [hs₂]; linarith [hs₁.1, hsum_lo']))
      have d3 : DifferentiableAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (z + s₂)) s₁ :=
        (differentiableAt_id.add_const s₂).const_cpow (Or.inl hx0)
      have d4 := differentiable_mellinW hW_diff hW_supp hW_pos s₁
      have hrew : (fun z ↦ G z s₂) = fun z ↦ riemannZeta (z + (s₂ - 1)) *
          invRiemannZetaAnalytic (z + s₂) * (y : ℂ) * mellinW W 1 *
          (x : ℂ) ^ (z + s₂) * mellinW W z * mellinW W s₂ := by
        ext z; simp only [G, show z + (s₂ - 1) = z + s₂ - 1 by ring]
      rw [hrew]
      have dc1 : DifferentiableAt ℂ (fun _ : ℂ ↦ (y : ℂ)) s₁ := differentiableAt_const _
      have dc2 : DifferentiableAt ℂ (fun _ : ℂ ↦ mellinW W 1) s₁ := differentiableAt_const _
      have dc3 : DifferentiableAt ℂ (fun _ : ℂ ↦ mellinW W s₂) s₁ := differentiableAt_const _
      exact ((((((d1.mul d2).mul dc1).mul dc2).mul d3).mul d4).mul dc3).differentiableWithinAt
    obtain ⟨Cm, hCm, hm⟩ := exists_decay_sq_of_mellin_poly hW_diff hW_supp hW_pos hc'_c₁.le
      (Anum + Aden)
    let K : ℝ := (Cnum * (1 + |s₂.im|) ^ Anum) * (Cden * (1 + |s₂.im|) ^ Aden) *
      y * ‖mellinW W 1‖ * max (x ^ (c' + c')) (x ^ (c₁ + c')) * ‖mellinW W s₂‖ * Cm + 1
    refine (verticalIntegral_shift_no_pole hc'_c₁ hdiff1
      ⟨K, 0, by positivity, fun σ t hσ _ ↦ ?_⟩).2.2
    set s₁ : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hn1 : ‖riemannZeta (s₁ + s₂ - 1)‖ ≤ Cnum * (1 + |s₂.im|) ^ Anum * (1 + |t|) ^ Anum := by
      have h := hζnum (s₁ + s₂ - 1) (by simp [s₁, hs₂]; linarith [hσ.1])
        (by simp [s₁, hs₂]; linarith [hσ.2])
      rw [show (s₁ + s₂ - 1).im = t + s₂.im by simp [s₁]] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_add_le hAnum t s₂.im)
        hCnum.le).trans_eq (by ring))
    have hn2 : ‖invRiemannZetaAnalytic (s₁ + s₂)‖ ≤
        Cden * (1 + |s₂.im|) ^ Aden * (1 + |t|) ^ Aden := by
      have h := hζden (s₁ + s₂) (by simp [s₁, hs₂]; linarith [hσ.1])
      rw [show (s₁ + s₂).im = t + s₂.im by simp [s₁]] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_add_le hAden t s₂.im)
        hCden.le).trans_eq (by ring))
    have hmx : ‖(x : ℂ) ^ (s₁ + s₂)‖ ≤ max (x ^ (c' + c')) (x ^ (c₁ + c')) := by
      have hsum_eq : s₁ + s₂ = ((σ + c' : ℝ) : ℂ) + ((t + s₂.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [s₁, hs₂]
      rw [hsum_eq]
      exact norm_cpow_ofReal_le_max (lt_of_lt_of_le zero_lt_one hx)
        ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hm_bd := hm σ hσ t
    have hpow := rpow_add2 (by positivity : 0 < 1 + |t|) Anum Aden
    have hy_eq : ‖(y : ℂ)‖ = y := by rw [Complex.norm_real, Real.norm_of_nonneg hy.le]
    simp only [G, norm_mul, hy_eq]
    calc ‖riemannZeta (s₁ + s₂ - 1)‖ * ‖invRiemannZetaAnalytic (s₁ + s₂)‖ * y * ‖mellinW W 1‖ *
          ‖(x : ℂ) ^ (s₁ + s₂)‖ * ‖mellinW W s₁‖ * ‖mellinW W s₂‖
        ≤ (Cnum * (1 + |s₂.im|) ^ Anum * (1 + |t|) ^ Anum) *
            (Cden * (1 + |s₂.im|) ^ Aden * (1 + |t|) ^ Aden) * y * ‖mellinW W 1‖ *
            max (x ^ (c' + c')) (x ^ (c₁ + c')) * ‖mellinW W s₁‖ * ‖mellinW W s₂‖ := by gcongr
      _ = (Cnum * (1 + |s₂.im|) ^ Anum) * (Cden * (1 + |s₂.im|) ^ Aden) * y * ‖mellinW W 1‖ *
            max (x ^ (c' + c')) (x ^ (c₁ + c')) * ‖mellinW W s₂‖ *
            ((1 + |t|) ^ (Anum + Aden) * ‖mellinW W s₁‖) := by rw [← hpow]; ring
      _ ≤ (Cnum * (1 + |s₂.im|) ^ Anum) * (Cden * (1 + |s₂.im|) ^ Aden) * y * ‖mellinW W 1‖ *
            max (x ^ (c' + c')) (x ^ (c₁ + c')) * ‖mellinW W s₂‖ * (Cm / (1 + t ^ 2)) := by gcongr
      _ ≤ K / (1 + t ^ 2) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by dsimp only [K]; linarith)
            (by positivity)
  have hshift1' : doubleVerticalIntegral (fun s₂ s₁ ↦ G s₁ s₂) c' c₁ =
      doubleVerticalIntegral (fun s₂ s₁ ↦ G s₁ s₂) c' c' :=
    verticalIntegral_congr_of_re hshift1
  rw [show doubleVerticalIntegral (fun s₁ s₂ ↦ G s₁ s₂) c₁ c' = _ from hswap, hshift1']
  have hfinal : ∀ t₂ t₁ : ℝ,
      ‖G ((c' : ℂ) + (t₁ : ℂ) * Complex.I) ((c' : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        (Cnum * Cden * ‖mellinW W 1‖ * y * x ^ (1 / 2 + ε₀)) *
          ((1 + |t₂|) ^ (Anum + Aden) * ‖mellinW W ((c' : ℂ) + (t₂ : ℂ) * Complex.I)‖) *
          ((1 + |t₁|) ^ (Anum + Aden) * ‖mellinW W ((c' : ℂ) + (t₁ : ℂ) * Complex.I)‖) := by
    intro t₂ t₁
    set s₁ : ℂ := (c' : ℂ) + (t₁ : ℂ) * Complex.I; set s₂ : ℂ := (c' : ℂ) + (t₂ : ℂ) * Complex.I
    have h1 : ‖riemannZeta (s₁ + s₂ - 1)‖ ≤ Cnum * (1 + |t₂|) ^ Anum * (1 + |t₁|) ^ Anum := by
      have h := hζnum (s₁ + s₂ - 1) (by simp [s₁, s₂]) (by simp [s₁, s₂]; linarith)
      rw [show (s₁ + s₂ - 1).im = t₂ + t₁ by simp [s₁, s₂]; ring] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_add_le hAnum t₂ t₁)
        hCnum.le).trans_eq (by ring))
    have h2 : ‖invRiemannZetaAnalytic (s₁ + s₂)‖ ≤
        Cden * (1 + |t₂|) ^ Aden * (1 + |t₁|) ^ Aden := by
      have h := hζden (s₁ + s₂) (by simp [s₁, s₂])
      rw [show (s₁ + s₂).im = t₂ + t₁ by simp [s₁, s₂]; ring] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_add_le hAden t₂ t₁)
        hCden.le).trans_eq (by ring))
    have hx_eq : ‖(x : ℂ) ^ (s₁ + s₂)‖ = x ^ (1 / 2 + ε₀) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le zero_lt_one hx)]
      simp [s₁, s₂, c']; ring_nf
    have hy_eq : ‖(y : ℂ)‖ = y := by rw [Complex.norm_real, Real.norm_of_nonneg hy.le]
    have p1 := rpow_add2 (by positivity : 0 < 1 + |t₁|) Anum Aden
    have p2 := rpow_add2 (by positivity : 0 < 1 + |t₂|) Anum Aden
    simp only [G, norm_mul, hx_eq, hy_eq]
    calc ‖riemannZeta (s₁ + s₂ - 1)‖ * ‖invRiemannZetaAnalytic (s₁ + s₂)‖ * y *
          ‖mellinW W 1‖ * x ^ (1 / 2 + ε₀) * ‖mellinW W s₁‖ * ‖mellinW W s₂‖
        ≤ (Cnum * (1 + |t₂|) ^ Anum * (1 + |t₁|) ^ Anum) *
            (Cden * (1 + |t₂|) ^ Aden * (1 + |t₁|) ^ Aden) * y * ‖mellinW W 1‖ *
            x ^ (1 / 2 + ε₀) * ‖mellinW W s₁‖ * ‖mellinW W s₂‖ := by gcongr
      _ = (Cnum * Cden * ‖mellinW W 1‖ * y * x ^ (1 / 2 + ε₀)) *
            ((1 + |t₂|) ^ (Anum + Aden) * ‖mellinW W s₂‖) *
            ((1 + |t₁|) ^ (Anum + Aden) * ‖mellinW W s₁‖) := by rw [← p1, ← p2]; ring
  have hnb := norm_doubleVerticalIntegral_le_of_mellin_bound hW_diff hW_supp hW_pos
    (G := fun s₂ s₁ ↦ G s₁ s₂) (c₁ := c') (c₂ := c')
    (M := Cnum * Cden * ‖mellinW W 1‖ * y * x ^ (1 / 2 + ε₀)) hfinal
  have hle_C : (2 * Real.pi)⁻¹ ^ 2 * (Cnum * Cden * ‖mellinW W 1‖ * y * x ^ (1 / 2 + ε₀)) *
      I₂ * I₁ = ((2 * Real.pi)⁻¹ ^ 2 * (Cnum * Cden * ‖mellinW W 1‖) * I₂ * I₁) *
        (y * x ^ (1 / 2 + ε₀)) := by
    dsimp only [I₁, I₂]; ring
  refine hnb.trans ?_
  rw [hle_C]
  have hyx_nn : 0 ≤ y * x ^ (1 / 2 + ε₀) := mul_nonneg hy.le (Real.rpow_nonneg (by linarith) _)
  calc ((2 * Real.pi)⁻¹ ^ 2 * (Cnum * Cden * ‖mellinW W 1‖) * I₂ * I₁) * (y * x ^ (1 / 2 + ε₀))
      ≤ C * (y * x ^ (1 / 2 + ε₀)) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hyx_nn
    _ = C * y * x ^ (1 / 2 + ε₀) := by ring

/-- Unconditional critical-line functional-equation bound refutation at `σ = 1 / 2`:
`‖ζ(1 / 2 + i t)‖` is not bounded by a constant multiple of
`(|t| / (2π)) ^ (1 / 2 - 1 / 2) * (1 + 1 / |t|) * ‖ζ(1 - 1 / 2)‖` for `1 ≤ |t|`. -/
theorem not_functional_eq_bound_at_half :
    ¬ ∃ C : ℝ, ∀ t : ℝ, 1 ≤ |t| →
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * (|t| / (2 * Real.pi)) ^ ((1 / 2 : ℝ) - 1 / 2) * (1 + 1 / |t|) *
          ‖riemannZeta (1 - (1 / 2 : ℂ))‖ := by
  rintro ⟨C, hC⟩
  refine not_bounded_riemannZeta_half ⟨max C 0 * 2 * ‖riemannZeta (1 - (1 / 2 : ℂ))‖, fun t ht ↦ ?_⟩
  have h1 := hC t ht
  rw [sub_self, Real.rpow_zero, mul_one] at h1
  have ht1 : 1 + 1 / |t| ≤ 2 := by
    have : 1 / |t| ≤ 1 := div_le_one_of_le₀ ht (abs_nonneg t)
    linarith
  have hnon : 0 ≤ 1 + 1 / |t| := by positivity
  calc ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ C * (1 + 1 / |t|) * ‖riemannZeta (1 - (1 / 2 : ℂ))‖ := h1
    _ ≤ max C 0 * 2 * ‖riemannZeta (1 - (1 / 2 : ℂ))‖ := by
        have hC_le : C * (1 + 1 / |t|) ≤ max C 0 * 2 := by
          have : C * (1 + 1 / |t|) ≤ max C 0 * (1 + 1 / |t|) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hnon
          linarith [mul_le_mul_of_nonneg_left ht1 (le_max_right C 0)]
        exact mul_le_mul_of_nonneg_right hC_le (norm_nonneg _)

end TermC1Estimates

/-! ### Subsection 3.4 (part 1): Upper bound for `termC2` -/

section TermC2Estimates

/-- **Upper bound for `termC2`**: assuming `RiemannHypothesis`, for `0 < ε₀` and
`1 < c₁ < c₂ < 3 / 2 - ε₀ / 2`, shifting `s₂` up to `3 / 2 - ε₀ / 2` and `s₁` down to `ε₀` yields
`‖termC2 W x y c₁ c₂‖ ≤ C * y^{1/2 + ε₀/2} * x^{3/2 + ε₀/2}`. -/
theorem termC2_estimate_of_rh (hRH : RiemannHypothesis) {W : ℝ → ℝ} (hW_diff : ContDiff ℝ ∞ W)
    (hW_supp : HasCompactSupport W) (hW_pos : tsupport W ⊆ Set.Ioi 0)
    {ε₀ c₁ c₂ : ℝ} (hε₀ : 0 < ε₀) (hc₁ : 1 < c₁) (hc₁₂ : c₁ < c₂)
    (hc₂_hi : c₂ < 3 / 2 - ε₀ / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → 0 < y →
      ‖termC2 W x y c₁ c₂‖ ≤ C * y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2) := by
  let c₂' : ℝ := 3 / 2 - ε₀ / 2
  let c₁' : ℝ := ε₀
  have hc₂_lt : c₂ < c₂' := hc₂_hi
  have hc₁_lt : c₁ < c₂' := hc₁₂.trans hc₂_hi
  have hc₁'_lt : c₁' < c₁ := by dsimp only [c₁']; linarith
  obtain ⟨Cz1, Az1, hCz1, _, hζ1⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
    (a := 2 - c₂') (b := 2 - c₂) (fun h ↦ by dsimp only [c₂'] at h; linarith [h.2, hc₁, hc₁₂])
  obtain ⟨Cz2, Az2, hCz2, hAz2, hζ2⟩ := exists_norm_riemannZeta_le_on_strip_ne_one
    (a := 1 - c₂' + c₁') (b := 1 - c₂ + c₁) (fun h ↦ by linarith [h.2, hc₁₂])
  obtain ⟨Cinv1, Ainv1, hCinv1, hAinv1, hζinv1⟩ :=
    exists_norm_invRiemannZetaAnalytic_le_of_rh_ge hRH (σ₀ := 2 + c₁' - c₂')
      (by dsimp only [c₁', c₂']; linarith)
  obtain ⟨Cinv2, _, hζinv2⟩ := exists_inv_norm_riemannZeta_le_of_one_lt (hc₁.trans hc₁₂)
  obtain ⟨Cm, hCm, hm2⟩ := norm_mellinW_line_le hW_diff hW_supp hW_pos (2 - c₂')
  let A₁ : ℝ := Az2 + Ainv1
  let A₂ : ℝ := Az1 + Az2 + Ainv1
  let I₁ := ∫ t₁ : ℝ, (1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁' : ℂ) + (t₁ : ℂ) * Complex.I)‖
  let I₂ := ∫ t₂ : ℝ, (1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂' : ℂ) + (t₂ : ℂ) * Complex.I)‖
  let C : ℝ := (2 * Real.pi)⁻¹ ^ 2 * (Cz1 * Cz2 * Cinv1 * Cinv2 * Cm) * I₂ * I₁ + 1
  have _hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ by positivity
  have _hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ by positivity
  refine ⟨C, by positivity, fun x y hx hy ↦ ?_⟩
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  let G : ℂ → ℂ → ℂ := fun s₁ s₂ ↦
    riemannZeta (2 - s₂) * riemannZeta (1 - s₂ + s₁) *
      invRiemannZetaAnalytic (2 + s₁ - s₂) * (riemannZeta s₂)⁻¹ *
      (y : ℂ) ^ (2 - s₂) * mellinW W (2 - s₂) * (x : ℂ) ^ (s₁ + s₂) *
      mellinW W s₁ * mellinW W s₂
  have hcongr : termC2 W x y c₁ c₂ = doubleVerticalIntegral G c₁ c₂ := by
    rw [termC2_def]
    refine doubleVerticalIntegral_congr_of_re fun s₁ s₂ hs₁ hs₂ ↦ ?_
    have hne : 2 + s₁ - s₂ ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp [hs₁, hs₂] at this; linarith
    simp only [G, div_eq_mul_inv, mul_inv, invRiemannZetaAnalytic_eq_inv hne]
    ring
  have hshift_s2 : ∀ s₁ : ℂ, s₁.re = c₁ →
      verticalIntegral (fun s₂ ↦ G s₁ s₂) c₂ = verticalIntegral (fun s₂ ↦ G s₁ s₂) c₂' := by
    intro s₁ hs₁
    have hdiff : DifferentiableOn ℂ (fun s₂ ↦ G s₁ s₂) (Complex.re ⁻¹' Set.Icc c₂ c₂') := by
      intro s₂ hs₂
      change s₂.re ∈ Set.Icc c₂ c₂' at hs₂
      have d1 : DifferentiableAt ℂ (fun z ↦ riemannZeta (2 - z)) s₂ :=
        (differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith [hs₂.1, hc₁, hc₁₂]).comp
          s₂ ((differentiableAt_const 2).sub differentiableAt_id)
      have d2 : DifferentiableAt ℂ (fun z ↦ riemannZeta (1 + s₁ - z)) s₂ :=
        (differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp [hs₁] at this; linarith [hs₂.1, hc₁₂]).comp
          s₂ ((differentiableAt_const _).sub differentiableAt_id)
      have d3 : DifferentiableAt ℂ (fun z ↦ invRiemannZetaAnalytic ((2 + s₁) - z)) s₂ :=
        (differentiableOn_invRiemannZetaAnalytic_of_rh hRH).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (by simp [hs₁]; dsimp only [c₂'] at hs₂; linarith [hs₂.2, hc₁])) |>.comp
          s₂ ((differentiableAt_const _).sub differentiableAt_id)
      have d4 : DifferentiableAt ℂ (fun z ↦ (riemannZeta z)⁻¹) s₂ :=
        (differentiableAt_riemannZeta fun h ↦ by simp [h] at hs₂; linarith [hs₂.1, hc₁, hc₁₂]).inv
          (riemannZeta_ne_zero_of_one_lt_re (by linarith [hs₂.1, hc₁, hc₁₂]))
      have d5 : DifferentiableAt ℂ (fun z : ℂ ↦ (y : ℂ) ^ (2 - z)) s₂ :=
        ((differentiableAt_const 2).sub differentiableAt_id).const_cpow (Or.inl hy0)
      have d6 : DifferentiableAt ℂ (fun z ↦ mellinW W (2 - z)) s₂ :=
        (differentiable_mellinW hW_diff hW_supp hW_pos (2 - s₂)).comp s₂
          ((differentiableAt_const 2).sub differentiableAt_id)
      have d7 : DifferentiableAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (s₁ + z)) s₂ :=
        (differentiableAt_id.const_add s₁).const_cpow (Or.inl hx0)
      have d8 := differentiable_mellinW hW_diff hW_supp hW_pos s₂
      have hrew : (fun z ↦ G s₁ z) = fun z ↦ riemannZeta (2 - z) * riemannZeta (1 + s₁ - z) *
          invRiemannZetaAnalytic ((2 + s₁) - z) * (riemannZeta z)⁻¹ *
          (y : ℂ) ^ (2 - z) * mellinW W (2 - z) * (x : ℂ) ^ (s₁ + z) *
          mellinW W s₁ * mellinW W z := by
        ext z; simp only [G, show 1 - z + s₁ = 1 + s₁ - z by ring]
      rw [hrew]
      have dc7 : DifferentiableAt ℂ (fun _ : ℂ ↦ mellinW W s₁) s₂ := differentiableAt_const _
      exact ((((((((d1.mul d2).mul d3).mul d4).mul d5).mul d6).mul d7).mul
        dc7).mul d8).differentiableWithinAt
    obtain ⟨Cm_hi, hCm_hi, hm_hi⟩ := exists_decay_sq_of_mellin_poly hW_diff hW_supp hW_pos
      hc₂_lt.le (Az1 + Az2 + Ainv1)
    obtain ⟨Csm, _, hsm⟩ := mellinW_vertical_decay hW_diff hW_supp hW_pos
      (show 2 - c₂' ≤ 2 - c₂ by linarith [hc₂_lt]) 0
    let K : ℝ := Cz1 * (Cz2 * (1 + |s₁.im|) ^ Az2) * (Cinv1 * (1 + |s₁.im|) ^ Ainv1) * Cinv2 *
      max (y ^ (2 - c₂')) (y ^ (2 - c₂)) * Csm * max (x ^ (c₁ + c₂)) (x ^ (c₁ + c₂')) *
      ‖mellinW W s₁‖ * Cm_hi + 1
    refine (verticalIntegral_shift_no_pole hc₂_lt hdiff
      ⟨K, 0, by positivity, fun σ t hσ _ ↦ ?_⟩).2.2.symm
    set s₂ : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hσ2 : σ ≤ c₂' := hσ.2
    have hb1 : ‖riemannZeta (2 - s₂)‖ ≤ Cz1 * (1 + |t|) ^ Az1 := by
      simpa [s₂] using hζ1 (2 - s₂) (by simp [s₂]; linarith [hσ2]) (by simp [s₂]; linarith [hσ.1])
    have hb2 : ‖riemannZeta (1 - s₂ + s₁)‖ ≤ Cz2 * (1 + |s₁.im|) ^ Az2 * (1 + |t|) ^ Az2 := by
      have h := hζ2 (1 - s₂ + s₁) (by simp [s₂, hs₁]; linarith [hσ2, hc₁'_lt])
        (by simp [s₂, hs₁]; linarith [hσ.1])
      rw [show |(1 - s₂ + s₁).im| = |s₁.im - t| by simp [s₂]; ring_nf] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_sub_le hAz2 s₁.im t)
        hCz2.le).trans_eq (by ring))
    have hb3 : ‖invRiemannZetaAnalytic (2 + s₁ - s₂)‖ ≤
        Cinv1 * (1 + |s₁.im|) ^ Ainv1 * (1 + |t|) ^ Ainv1 := by
      have h := hζinv1 (2 + s₁ - s₂) (by simp [s₂, hs₁]; linarith [hσ2, hc₁'_lt])
      rw [show |(2 + s₁ - s₂).im| = |s₁.im - t| by simp [s₂]] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_sub_le hAinv1 s₁.im t)
        hCinv1.le).trans_eq (by ring))
    have hb4 : ‖(riemannZeta s₂)⁻¹‖ ≤ Cinv2 := by
      have hs₂_re : s₂.re = σ := by simp [s₂]
      simpa [norm_inv] using hζinv2 s₂ (hs₂_re ▸ hσ.1)
    have hby : ‖(y : ℂ) ^ (2 - s₂)‖ ≤ max (y ^ (2 - c₂')) (y ^ (2 - c₂)) := by
      have heq : 2 - s₂ = ((2 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [s₂]
      rw [heq]
      exact norm_cpow_ofReal_le_max hy ⟨by linarith [hσ2], by linarith [hσ.1]⟩
    have hbm2 : ‖mellinW W (2 - s₂)‖ ≤ Csm := by
      have heq : 2 - s₂ = ((2 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [s₂]
      simpa [heq] using hsm (2 - σ) ⟨by linarith [hσ2], by linarith [hσ.1]⟩ (-t)
    have hbx : ‖(x : ℂ) ^ (s₁ + s₂)‖ ≤ max (x ^ (c₁ + c₂)) (x ^ (c₁ + c₂')) := by
      have heq : s₁ + s₂ = ((c₁ + σ : ℝ) : ℂ) + ((s₁.im + t : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [s₂, hs₁]
      rw [heq]
      exact norm_cpow_ofReal_le_max hx ⟨by linarith [hσ.1], by linarith [hσ2]⟩
    have hpt : (1 + |t|) ^ Az1 * (1 + |t|) ^ Az2 * (1 + |t|) ^ Ainv1 =
        (1 + |t|) ^ (Az1 + Az2 + Ainv1) := rpow_add3 (by positivity) Az1 Az2 Ainv1
    have hms2 := hm_hi σ hσ t
    simp only [G, norm_mul]
    calc ‖riemannZeta (2 - s₂)‖ * ‖riemannZeta (1 - s₂ + s₁)‖ *
          ‖invRiemannZetaAnalytic (2 + s₁ - s₂)‖ * ‖(riemannZeta s₂)⁻¹‖ *
          ‖(y : ℂ) ^ (2 - s₂)‖ * ‖mellinW W (2 - s₂)‖ * ‖(x : ℂ) ^ (s₁ + s₂)‖ *
          ‖mellinW W s₁‖ * ‖mellinW W s₂‖
        ≤ (Cz1 * (1 + |t|) ^ Az1) * (Cz2 * (1 + |s₁.im|) ^ Az2 * (1 + |t|) ^ Az2) *
            (Cinv1 * (1 + |s₁.im|) ^ Ainv1 * (1 + |t|) ^ Ainv1) * Cinv2 *
            max (y ^ (2 - c₂')) (y ^ (2 - c₂)) * Csm *
            max (x ^ (c₁ + c₂)) (x ^ (c₁ + c₂')) * ‖mellinW W s₁‖ * ‖mellinW W s₂‖ := by gcongr
      _ = Cz1 * (Cz2 * (1 + |s₁.im|) ^ Az2) * (Cinv1 * (1 + |s₁.im|) ^ Ainv1) * Cinv2 *
            max (y ^ (2 - c₂')) (y ^ (2 - c₂)) * Csm *
            max (x ^ (c₁ + c₂)) (x ^ (c₁ + c₂')) * ‖mellinW W s₁‖ *
            ((1 + |t|) ^ (Az1 + Az2 + Ainv1) * ‖mellinW W s₂‖) := by rw [← hpt]; ring
      _ ≤ Cz1 * (Cz2 * (1 + |s₁.im|) ^ Az2) * (Cinv1 * (1 + |s₁.im|) ^ Ainv1) * Cinv2 *
            max (y ^ (2 - c₂')) (y ^ (2 - c₂)) * Csm *
            max (x ^ (c₁ + c₂)) (x ^ (c₁ + c₂')) * ‖mellinW W s₁‖ * (Cm_hi / (1 + t ^ 2)) := by
          gcongr
      _ ≤ K / (1 + t ^ 2) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by dsimp only [K]; linarith)
            (by positivity)
  have hG_cont : Continuous fun p : ℝ × ℝ ↦
      G ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) ((c₂' : ℂ) + (p.2 : ℂ) * Complex.I) := by
    have c1 := continuous_riemannZeta_of_re_ne_one (f := fun p : ℝ × ℝ ↦
      2 - ((c₂' : ℂ) + (p.2 : ℂ) * Complex.I)) (by fun_prop) (fun _ ↦ by
      simp [c₂']; linarith)
    have c2 := continuous_riemannZeta_of_re_ne_one (f := fun p : ℝ × ℝ ↦
      1 - ((c₂' : ℂ) + (p.2 : ℂ) * Complex.I) + ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I))
      (by fun_prop) (fun _ ↦ by simp [c₂']; linarith)
    have c3 := continuous_invRiemannZetaAnalytic_of_rh hRH (f := fun p : ℝ × ℝ ↦
      2 + ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) - ((c₂' : ℂ) + (p.2 : ℂ) * Complex.I))
      (by fun_prop) (fun _ ↦ by simp [c₂']; linarith)
    have c4 := (continuous_riemannZeta_of_re_ne_one (f := fun p : ℝ × ℝ ↦
      (c₂' : ℂ) + (p.2 : ℂ) * Complex.I) (by fun_prop) (fun _ ↦ by simp [c₂']; linarith)).inv₀
      (fun _ ↦ riemannZeta_ne_zero_of_one_lt_re (by simp [c₂']; linarith))
    have cy := Continuous.const_cpow (b := (y : ℂ)) (f := fun p : ℝ × ℝ ↦
      2 - ((c₂' : ℂ) + (p.2 : ℂ) * Complex.I)) (by fun_prop) (Or.inl hy0)
    have cx := Continuous.const_cpow (b := (x : ℂ)) (f := fun p : ℝ × ℝ ↦
      ((c₁ : ℂ) + (p.1 : ℂ) * Complex.I) + ((c₂' : ℂ) + (p.2 : ℂ) * Complex.I))
      (by fun_prop) (Or.inl hx0)
    exact ((((((((c1.mul c2).mul c3).mul c4).mul cy).mul
      (continuous_mellinW_of hW_diff hW_supp hW_pos (by fun_prop))).mul cx).mul
      (continuous_mellinW_of hW_diff hW_supp hW_pos (by fun_prop))).mul
      (continuous_mellinW_of hW_diff hW_supp hW_pos (by fun_prop)))
  have hG_bd : ∃ M B₁ B₂ : ℝ, 0 ≤ M ∧ ∀ t₁ t₂ : ℝ,
      ‖G ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂' : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        M * ((1 + |t₁|) ^ B₁ * ‖mellinW W ((c₁ : ℂ) + (t₁ : ℂ) * Complex.I)‖) *
          ((1 + |t₂|) ^ B₂ * ‖mellinW W ((c₂' : ℂ) + (t₂ : ℂ) * Complex.I)‖) := by
    refine ⟨Cz1 * Cz2 * Cinv1 * Cinv2 * y ^ (2 - c₂') * Cm * x ^ (c₁ + c₂'), A₁, A₂,
      by positivity, fun t₁ t₂ ↦ ?_⟩
    set s₁ : ℂ := (c₁ : ℂ) + (t₁ : ℂ) * Complex.I; set s₂ : ℂ := (c₂' : ℂ) + (t₂ : ℂ) * Complex.I
    have hb1 : ‖riemannZeta (2 - s₂)‖ ≤ Cz1 * (1 + |t₂|) ^ Az1 := by
      simpa [s₂] using hζ1 (2 - s₂) (by simp [s₂]) (by simp [s₂]; linarith [hc₂_lt])
    have hb2 : ‖riemannZeta (1 - s₂ + s₁)‖ ≤ Cz2 * (1 + |t₁|) ^ Az2 * (1 + |t₂|) ^ Az2 := by
      have hre : (1 - s₂ + s₁).re = 1 - c₂' + c₁ := by simp [s₁, s₂]
      have h := hζ2 (1 - s₂ + s₁) (by rw [hre]; linarith [hc₁'_lt]) (by rw [hre]; linarith [hc₂_lt])
      rw [show |(1 - s₂ + s₁).im| = |t₁ - t₂| by simp [s₁, s₂]; ring_nf] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_sub_le hAz2 t₁ t₂)
        hCz2.le).trans_eq (by ring))
    have hb3 : ‖invRiemannZetaAnalytic (2 + s₁ - s₂)‖ ≤
        Cinv1 * (1 + |t₁|) ^ Ainv1 * (1 + |t₂|) ^ Ainv1 := by
      have hre : (2 + s₁ - s₂).re = 2 + c₁ - c₂' := by simp [s₁, s₂]
      have h := hζinv1 (2 + s₁ - s₂) (by rw [hre]; linarith [hc₁'_lt])
      rw [show |(2 + s₁ - s₂).im| = |t₁ - t₂| by simp [s₁, s₂]] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_sub_le hAinv1 t₁ t₂)
        hCinv1.le).trans_eq (by ring))
    have hb4 : ‖(riemannZeta s₂)⁻¹‖ ≤ Cinv2 := by
      have hs₂_re : s₂.re = c₂' := by simp [s₂]
      simpa [norm_inv] using hζinv2 s₂ (hs₂_re ▸ hc₂_lt.le)
    have hbm : ‖mellinW W (2 - s₂)‖ ≤ Cm := by
      have heq : 2 - s₂ = ((2 - c₂' : ℝ) : ℂ) + ((-t₂ : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [s₂]
      simpa [heq] using hm2 (-t₂)
    have hy_eq : ‖(y : ℂ) ^ (2 - s₂)‖ = y ^ (2 - c₂') := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp [s₂]
    have hx_eq : ‖(x : ℂ) ^ (s₁ + s₂)‖ = x ^ (c₁ + c₂') := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp [s₁, s₂]
    have p1 := rpow_add2 (by positivity : 0 < 1 + |t₁|) Az2 Ainv1
    have p2 := rpow_add3 (by positivity : 0 < 1 + |t₂|) Az1 Az2 Ainv1
    simp only [G, norm_mul, hy_eq, hx_eq]
    calc ‖riemannZeta (2 - s₂)‖ * ‖riemannZeta (1 - s₂ + s₁)‖ *
          ‖invRiemannZetaAnalytic (2 + s₁ - s₂)‖ * ‖(riemannZeta s₂)⁻¹‖ *
          y ^ (2 - c₂') * ‖mellinW W (2 - s₂)‖ * x ^ (c₁ + c₂') *
          ‖mellinW W s₁‖ * ‖mellinW W s₂‖
        ≤ (Cz1 * (1 + |t₂|) ^ Az1) * (Cz2 * (1 + |t₁|) ^ Az2 * (1 + |t₂|) ^ Az2) *
            (Cinv1 * (1 + |t₁|) ^ Ainv1 * (1 + |t₂|) ^ Ainv1) * Cinv2 *
            y ^ (2 - c₂') * Cm * x ^ (c₁ + c₂') * ‖mellinW W s₁‖ * ‖mellinW W s₂‖ := by gcongr
      _ = (Cz1 * Cz2 * Cinv1 * Cinv2 * y ^ (2 - c₂') * Cm * x ^ (c₁ + c₂')) *
            ((1 + |t₁|) ^ A₁ * ‖mellinW W s₁‖) * ((1 + |t₂|) ^ A₂ * ‖mellinW W s₂‖) := by
          dsimp only [A₁, A₂]; rw [← p1, ← p2]; ring
  have hswap := doubleVerticalIntegral_swap
    (integrable_prod_of_continuous_of_mellin_bound hW_diff hW_supp hW_pos hG_cont hG_bd)
  change doubleVerticalIntegral G c₁ c₂' = _ at hswap
  have hshift_s1 : ∀ s₂ : ℂ, s₂.re = c₂' →
      verticalIntegral (fun s₁ ↦ G s₁ s₂) c₁ = verticalIntegral (fun s₁ ↦ G s₁ s₂) c₁' := by
    intro s₂ hs₂
    have hdiff1 : DifferentiableOn ℂ (fun s₁ ↦ G s₁ s₂) (Complex.re ⁻¹' Set.Icc c₁' c₁) := by
      intro s₁ hs₁
      change s₁.re ∈ Set.Icc c₁' c₁ at hs₁
      have d1 : DifferentiableAt ℂ (fun z ↦ riemannZeta (z + (1 - s₂))) s₁ :=
        (differentiableAt_riemannZeta fun h ↦ by
          have := congrArg Complex.re h; simp [hs₂] at this; linarith [hs₁.2, hc₁_lt]).comp
          s₁ (differentiableAt_id.add_const _)
      have d2 : DifferentiableAt ℂ (fun z ↦ invRiemannZetaAnalytic (z + (2 - s₂))) s₁ :=
        (differentiableOn_invRiemannZetaAnalytic_of_rh hRH).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (by simp [hs₂]; dsimp only [c₁', c₂'] at hs₁ ⊢; linarith [hs₁.1])) |>.comp
          s₁ (differentiableAt_id.add_const _)
      have d3 : DifferentiableAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (z + s₂)) s₁ :=
        (differentiableAt_id.add_const s₂).const_cpow (Or.inl hx0)
      have d4 := differentiable_mellinW hW_diff hW_supp hW_pos s₁
      have hrew : (fun z ↦ G z s₂) = fun z ↦ riemannZeta (2 - s₂) *
          riemannZeta (z + (1 - s₂)) * invRiemannZetaAnalytic (z + (2 - s₂)) *
          (riemannZeta s₂)⁻¹ * (y : ℂ) ^ (2 - s₂) * mellinW W (2 - s₂) *
          (x : ℂ) ^ (z + s₂) * mellinW W z * mellinW W s₂ := by
        ext z; simp only [G, show z + (1 - s₂) = 1 - s₂ + z by ring,
          show z + (2 - s₂) = 2 + z - s₂ by ring]
      rw [hrew]
      have dc0 : DifferentiableAt ℂ (fun _ : ℂ ↦ riemannZeta (2 - s₂)) s₁ :=
        differentiableAt_const _
      have dc1 : DifferentiableAt ℂ (fun _ : ℂ ↦ (riemannZeta s₂)⁻¹) s₁ := differentiableAt_const _
      have dc2 : DifferentiableAt ℂ (fun _ : ℂ ↦ (y : ℂ) ^ (2 - s₂)) s₁ := differentiableAt_const _
      have dc3 : DifferentiableAt ℂ (fun _ : ℂ ↦ mellinW W (2 - s₂)) s₁ := differentiableAt_const _
      have dc4 : DifferentiableAt ℂ (fun _ : ℂ ↦ mellinW W s₂) s₁ := differentiableAt_const _
      exact ((((((((dc0.mul d1).mul d2).mul dc1).mul dc2).mul dc3).mul d3).mul d4).mul
        dc4).differentiableWithinAt
    obtain ⟨Cm_lo, hCm_lo, hm_lo⟩ := exists_decay_sq_of_mellin_poly hW_diff hW_supp hW_pos
      hc₁'_lt.le A₁
    have hb1 : ‖riemannZeta (2 - s₂)‖ ≤ Cz1 * (1 + |s₂.im|) ^ Az1 := by
      simpa [hs₂] using hζ1 (2 - s₂) (by simp [hs₂]) (by simp [hs₂]; linarith [hc₂_lt])
    have hb4 : ‖(riemannZeta s₂)⁻¹‖ ≤ Cinv2 := by
      simpa [norm_inv] using hζinv2 s₂ (hs₂ ▸ hc₂_lt.le)
    have hbm2 : ‖mellinW W (2 - s₂)‖ ≤ Cm := by
      have heq : 2 - s₂ = ((2 - c₂' : ℝ) : ℂ) + ((-s₂.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hs₂]
      simpa [heq] using hm2 (-s₂.im)
    have hy_eq : ‖(y : ℂ) ^ (2 - s₂)‖ = y ^ (2 - c₂') := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, show (2 - s₂).re = 2 - c₂' by simp [hs₂]]
    let K : ℝ := (Cz1 * (1 + |s₂.im|) ^ Az1) * (Cz2 * (1 + |s₂.im|) ^ Az2) *
      (Cinv1 * (1 + |s₂.im|) ^ Ainv1) * Cinv2 * y ^ (2 - c₂') * Cm *
      max (x ^ (c₁' + c₂')) (x ^ (c₁ + c₂')) * ‖mellinW W s₂‖ * Cm_lo + 1
    refine (verticalIntegral_shift_no_pole hc₁'_lt hdiff1
      ⟨K, 0, by positivity, fun σ t hσ _ ↦ ?_⟩).2.2
    set s₁ : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hb2 : ‖riemannZeta (1 - s₂ + s₁)‖ ≤ Cz2 * (1 + |s₂.im|) ^ Az2 * (1 + |t|) ^ Az2 := by
      have h := hζ2 (1 - s₂ + s₁) (by simp [s₁, hs₂]; linarith [hσ.1])
        (by simp [s₁, hs₂]; linarith [hσ.2, hc₂_lt])
      rw [show |(1 - s₂ + s₁).im| = |t - s₂.im| by simp [s₁]; ring_nf] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_sub_le hAz2 t s₂.im)
        hCz2.le).trans_eq (by ring))
    have hb3 : ‖invRiemannZetaAnalytic (2 + s₁ - s₂)‖ ≤
        Cinv1 * (1 + |s₂.im|) ^ Ainv1 * (1 + |t|) ^ Ainv1 := by
      have h := hζinv1 (2 + s₁ - s₂) (by simp [s₁, hs₂]; linarith [hσ.1])
      rw [show |(2 + s₁ - s₂).im| = |t - s₂.im| by simp [s₁]] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_sub_le hAinv1 t s₂.im)
        hCinv1.le).trans_eq (by ring))
    have hbx : ‖(x : ℂ) ^ (s₁ + s₂)‖ ≤ max (x ^ (c₁' + c₂')) (x ^ (c₁ + c₂')) := by
      have heq : s₁ + s₂ = ((σ + c₂' : ℝ) : ℂ) + ((t + s₂.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [s₁, hs₂]
      rw [heq]
      exact norm_cpow_ofReal_le_max hx ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hm1 := hm_lo σ hσ t
    have hpt := rpow_add2 (by positivity : 0 < 1 + |t|) Az2 Ainv1
    simp only [G, norm_mul, hy_eq]
    calc ‖riemannZeta (2 - s₂)‖ * ‖riemannZeta (1 - s₂ + s₁)‖ *
          ‖invRiemannZetaAnalytic (2 + s₁ - s₂)‖ * ‖(riemannZeta s₂)⁻¹‖ *
          y ^ (2 - c₂') * ‖mellinW W (2 - s₂)‖ * ‖(x : ℂ) ^ (s₁ + s₂)‖ *
          ‖mellinW W s₁‖ * ‖mellinW W s₂‖
        ≤ (Cz1 * (1 + |s₂.im|) ^ Az1) * (Cz2 * (1 + |s₂.im|) ^ Az2 * (1 + |t|) ^ Az2) *
            (Cinv1 * (1 + |s₂.im|) ^ Ainv1 * (1 + |t|) ^ Ainv1) * Cinv2 * y ^ (2 - c₂') * Cm *
            max (x ^ (c₁' + c₂')) (x ^ (c₁ + c₂')) * ‖mellinW W s₁‖ * ‖mellinW W s₂‖ := by gcongr
      _ = (Cz1 * (1 + |s₂.im|) ^ Az1) * (Cz2 * (1 + |s₂.im|) ^ Az2) *
            (Cinv1 * (1 + |s₂.im|) ^ Ainv1) * Cinv2 * y ^ (2 - c₂') * Cm *
            max (x ^ (c₁' + c₂')) (x ^ (c₁ + c₂')) * ‖mellinW W s₂‖ *
            ((1 + |t|) ^ A₁ * ‖mellinW W s₁‖) := by dsimp only [A₁]; rw [← hpt]; ring
      _ ≤ (Cz1 * (1 + |s₂.im|) ^ Az1) * (Cz2 * (1 + |s₂.im|) ^ Az2) *
            (Cinv1 * (1 + |s₂.im|) ^ Ainv1) * Cinv2 * y ^ (2 - c₂') * Cm *
            max (x ^ (c₁' + c₂')) (x ^ (c₁ + c₂')) * ‖mellinW W s₂‖ *
            (Cm_lo / (1 + t ^ 2)) := by gcongr
      _ ≤ K / (1 + t ^ 2) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by dsimp only [K]; linarith)
            (by positivity)
  rw [hcongr, doubleVerticalIntegral_def, verticalIntegral_congr_of_re hshift_s2,
    ← doubleVerticalIntegral_def, hswap, doubleVerticalIntegral_def,
    verticalIntegral_congr_of_re hshift_s1, ← doubleVerticalIntegral_def]
  have hfinal : ∀ t₂ t₁ : ℝ,
      ‖G ((c₁' : ℂ) + (t₁ : ℂ) * Complex.I) ((c₂' : ℂ) + (t₂ : ℂ) * Complex.I)‖ ≤
        (Cz1 * Cz2 * Cinv1 * Cinv2 * Cm * y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2)) *
          ((1 + |t₂|) ^ A₂ * ‖mellinW W ((c₂' : ℂ) + (t₂ : ℂ) * Complex.I)‖) *
          ((1 + |t₁|) ^ A₁ * ‖mellinW W ((c₁' : ℂ) + (t₁ : ℂ) * Complex.I)‖) := by
    intro t₂ t₁
    set s₁ : ℂ := (c₁' : ℂ) + (t₁ : ℂ) * Complex.I; set s₂ : ℂ := (c₂' : ℂ) + (t₂ : ℂ) * Complex.I
    have hb1 : ‖riemannZeta (2 - s₂)‖ ≤ Cz1 * (1 + |t₂|) ^ Az1 := by
      simpa [s₂] using hζ1 (2 - s₂) (by simp [s₂]) (by simp [s₂]; linarith)
    have hb2 : ‖riemannZeta (1 - s₂ + s₁)‖ ≤ Cz2 * (1 + |t₂|) ^ Az2 * (1 + |t₁|) ^ Az2 := by
      have h := hζ2 (1 - s₂ + s₁) (by simp [s₁, s₂]) (by simp [s₁, s₂]; linarith)
      have him : (1 - s₂ + s₁).im = t₁ - t₂ := by simp [s₁, s₂]; ring
      rw [him, abs_sub_comm] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_sub_le hAz2 t₂ t₁)
        hCz2.le).trans_eq (by ring))
    have hb3 : ‖invRiemannZetaAnalytic (2 + s₁ - s₂)‖ ≤
        Cinv1 * (1 + |t₂|) ^ Ainv1 * (1 + |t₁|) ^ Ainv1 := by
      have h := hζinv1 (2 + s₁ - s₂) (by simp [s₁, s₂])
      have him : (2 + s₁ - s₂).im = t₁ - t₂ := by simp [s₁, s₂]
      rw [him, abs_sub_comm] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_abs_sub_le hAinv1 t₂ t₁)
        hCinv1.le).trans_eq (by ring))
    have hb4 : ‖(riemannZeta s₂)⁻¹‖ ≤ Cinv2 := by
      have hs₂_re : s₂.re = c₂' := by simp [s₂]
      simpa [norm_inv] using hζinv2 s₂ (hs₂_re ▸ hc₂_hi.le)
    have hbm : ‖mellinW W (2 - s₂)‖ ≤ Cm := by
      have heq : 2 - s₂ = ((2 - c₂' : ℝ) : ℂ) + ((-t₂ : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [s₂]
      simpa [heq] using hm2 (-t₂)
    have hy_eq : ‖(y : ℂ) ^ (2 - s₂)‖ = y ^ (1 / 2 + ε₀ / 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp [s₂, c₂']; ring_nf
    have hx_eq : ‖(x : ℂ) ^ (s₁ + s₂)‖ = x ^ (3 / 2 + ε₀ / 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp [s₁, s₂, c₁', c₂']; ring_nf
    have p1 := rpow_add2 (by positivity : 0 < 1 + |t₁|) Az2 Ainv1
    have p2 := rpow_add3 (by positivity : 0 < 1 + |t₂|) Az1 Az2 Ainv1
    simp only [G, norm_mul, hy_eq, hx_eq]
    calc ‖riemannZeta (2 - s₂)‖ * ‖riemannZeta (1 - s₂ + s₁)‖ *
          ‖invRiemannZetaAnalytic (2 + s₁ - s₂)‖ * ‖(riemannZeta s₂)⁻¹‖ *
          y ^ (1 / 2 + ε₀ / 2) * ‖mellinW W (2 - s₂)‖ * x ^ (3 / 2 + ε₀ / 2) *
          ‖mellinW W s₁‖ * ‖mellinW W s₂‖
        ≤ (Cz1 * (1 + |t₂|) ^ Az1) * (Cz2 * (1 + |t₂|) ^ Az2 * (1 + |t₁|) ^ Az2) *
            (Cinv1 * (1 + |t₂|) ^ Ainv1 * (1 + |t₁|) ^ Ainv1) * Cinv2 *
            y ^ (1 / 2 + ε₀ / 2) * Cm * x ^ (3 / 2 + ε₀ / 2) *
            ‖mellinW W s₁‖ * ‖mellinW W s₂‖ := by gcongr
      _ = (Cz1 * Cz2 * Cinv1 * Cinv2 * Cm * y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2)) *
            ((1 + |t₂|) ^ A₂ * ‖mellinW W s₂‖) * ((1 + |t₁|) ^ A₁ * ‖mellinW W s₁‖) := by
          dsimp only [A₁, A₂]; rw [← p1, ← p2]; ring
  have hnb := norm_doubleVerticalIntegral_le_of_mellin_bound hW_diff hW_supp hW_pos
    (G := fun s₂ s₁ ↦ G s₁ s₂) (c₁ := c₂') (c₂ := c₁')
    (M := Cz1 * Cz2 * Cinv1 * Cinv2 * Cm * y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2)) hfinal
  refine hnb.trans ?_
  have heq : (2 * Real.pi)⁻¹ ^ 2 *
      (Cz1 * Cz2 * Cinv1 * Cinv2 * Cm * y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2)) *
      I₂ * I₁ =
      ((2 * Real.pi)⁻¹ ^ 2 * (Cz1 * Cz2 * Cinv1 * Cinv2 * Cm) * I₂ * I₁) *
        (y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2)) := by
    dsimp only [I₁, I₂]; ring
  rw [heq]
  have hyx_nn : 0 ≤ y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2) :=
    mul_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg hx.le _)
  calc ((2 * Real.pi)⁻¹ ^ 2 * (Cz1 * Cz2 * Cinv1 * Cinv2 * Cm) * I₂ * I₁) *
        (y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2))
      ≤ C * (y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hyx_nn
    _ = C * y ^ (1 / 2 + ε₀ / 2) * x ^ (3 / 2 + ε₀ / 2) := by ring

end TermC2Estimates

end Papers.arxiv_2506_18395

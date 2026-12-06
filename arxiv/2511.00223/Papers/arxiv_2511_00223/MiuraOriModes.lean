module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hussein Nassar and Andrew Weber, "How periodic surfaces bend without stretching",
arXiv:2511.00223 (v1), https://arxiv.org/abs/2511.00223v1 (DOI: 10.3929/ethz-b-000728788;
Proceedings of the IASS 2024 Symposium). Copyright (c) 2024 by Hussein NASSAR and Andrew WEBER;
published in the Proceedings of the IASS Annual Symposium 2024 with permission; licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_00223.MiuraOri
public import Papers.arxiv_2511_00223.PiecewiseDuality

/-!
# Piecewise-$C^2$ Miura-ori Surface, Twisting Flexure Mode, and Theorem 1 Duality

Realizes the four-parallelogram-panel Miura-ori origami tessellation as a continuous,
piecewise-$C^2$ doubly periodic graph surface `miuraOriSurf` over the curvilinear periodic tiling
`miuraOriTiling` (`PeriodicTiling`), constructs:

1. An explicit continuous, piecewise-$C^2$ infinitesimal twisting flexure mode
   `miuraOriTwistingDisp` with effective curvatures `(χ₁₁, χ₂₂, χ₁₂) = (0, 0, 1)`;
2. The continuous, piecewise-$C^2$ rigid-folding membrane mode `miuraOriMembraneDisp` whose
   effective strains equal `MiuraOri.rigidStrain11`, `MiuraOri.rigidStrain22`, and
   `MiuraOri.rigidStrain12`.

Applying the piecewise-$C^2$ Theorem 1 (`piecewise_strainCurvatureForm_eq_zero_of_isometric`)
to `(miuraOriSurf, miuraOriMembraneDisp, miuraOriTwistingDisp)` yields Miura-ori shearlessness
(`MiuraOri.rigidStrain12_eq_zero_of_theorem1`), and pairing `miuraOriMembraneDisp` with any
piecewise-$C^2$ flexure mode yields anticlastic bending and out-of-plane Poisson's ratio duality
(`MiuraOri.miuraOri_anticlastic_curvature_of_theorem1`) directly from Theorem 1 without assuming
the duality equation as a hypothesis.

## Main declarations

- `Papers.arxiv_2511_00223.MiuraOri.miuraOriTiling`,
  `Papers.arxiv_2511_00223.MiuraOri.miuraOriSurf`,
  `Papers.arxiv_2511_00223.MiuraOri.isPiecewiseC2Surface_miuraOri`.
- `Papers.arxiv_2511_00223.MiuraOri.miuraOriTwistingDisp`,
  `Papers.arxiv_2511_00223.MiuraOri.isPiecewiseC2FlexureMode_miuraOriTwistingDisp`.
- `Papers.arxiv_2511_00223.MiuraOri.miuraOriMembraneDisp`,
  `Papers.arxiv_2511_00223.MiuraOri.isPiecewiseC2Isometric_miuraOriMembraneDisp`.
- `Papers.arxiv_2511_00223.MiuraOri.rigidStrain12_eq_zero_of_theorem1`,
  `Papers.arxiv_2511_00223.MiuraOri.miuraOri_anticlastic_curvature_of_theorem1`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2511.00223v1`), Section 1 (lines 94 and 141–149, piecewise-linear
origami Theorem 1), Section 2 (line 164, Poisson's ratios), and Section 3, Example 4 (lines
202–204, Miura-ori twisting flexure mode implying shearlessness `E₁₂ = 0`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_00223.MiuraOri

open Papers.arxiv_2511_00223 MinimalSurface Matrix
open scoped ContDiff InnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Periodic Triangle and Quadratic Wave Helpers -/

/-- Unit-period triangle wave `1 / 2 - |fract t - 1 / 2|` with period `1`, slope `+1` on
`[0, 1 / 2]`, and slope `-1` on `[1 / 2, 1]`. -/
@[nolint defsWithUnderscore] def saw01 (t : ℝ) : ℝ := 1 / 2 - |Int.fract t - 1 / 2|

/-- Unit-period piecewise-quadratic wave `saw01 t * (1 / 2 - Int.fract t)` vanishing at
half-integers and integers. -/
@[nolint defsWithUnderscore] def quad01 (t : ℝ) : ℝ := saw01 t * (1 / 2 - Int.fract t)

private lemma saw01_add_one (t : ℝ) : saw01 (t + 1) = saw01 t := by
  simp [saw01, Int.fract_add_one]

private lemma quad01_add_one (t : ℝ) : quad01 (t + 1) = quad01 t := by
  simp [quad01, saw01, Int.fract_add_one]

private lemma saw01_eq_first_half {t : ℝ} {n : ℤ}
    (h1 : (n : ℝ) ≤ t) (h2 : t ≤ (n : ℝ) + 1 / 2) :
    saw01 t = t - (n : ℝ) := by
  have hlt : t < (n : ℝ) + 1 := by linarith
  have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨h1, hlt⟩
  have hfr : Int.fract t = t - (n : ℝ) := by rw [Int.fract, hfl]
  rw [saw01, hfr, abs_of_nonpos (by linarith)]; ring

private lemma saw01_eq_second_half {t : ℝ} {n : ℤ}
    (h1 : (n : ℝ) + 1 / 2 ≤ t) (h2 : t ≤ (n : ℝ) + 1) :
    saw01 t = (n : ℝ) + 1 - t := by
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · have hfr : Int.fract ((n : ℝ) + 1) = 0 := by
      rw [show (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) by push_cast; ring, Int.fract_intCast]
    rw [saw01, hfr]; norm_num
  · have hge : (n : ℝ) ≤ t := by linarith
    have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨hge, hlt⟩
    have hfr : Int.fract t = t - (n : ℝ) := by rw [Int.fract, hfl]
    rw [saw01, hfr, abs_of_nonneg (by linarith)]; ring

private lemma quad01_eq_first_half {t : ℝ} {n : ℤ}
    (h1 : (n : ℝ) ≤ t) (h2 : t ≤ (n : ℝ) + 1 / 2) :
    quad01 t = (t - (n : ℝ)) * (1 / 2 - (t - (n : ℝ))) := by
  have hlt : t < (n : ℝ) + 1 := by linarith
  have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨h1, hlt⟩
  have hfr : Int.fract t = t - (n : ℝ) := by rw [Int.fract, hfl]
  rw [quad01, saw01_eq_first_half h1 h2, hfr]

private lemma quad01_eq_second_half {t : ℝ} {n : ℤ}
    (h1 : (n : ℝ) + 1 / 2 ≤ t) (h2 : t ≤ (n : ℝ) + 1) :
    quad01 t = ((n : ℝ) + 1 - t) * (1 / 2 - (t - (n : ℝ))) := by
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · rw [quad01, saw01_eq_second_half h1 le_rfl]; ring
  · have hge : (n : ℝ) ≤ t := by linarith
    have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨hge, hlt⟩
    have hfr : Int.fract t = t - (n : ℝ) := by rw [Int.fract, hfl]
    rw [quad01, saw01_eq_second_half h1 h2, hfr]

private lemma saw01_eq_abs_sub_int {t : ℝ} {n : ℤ} (ht : |t - (n : ℝ)| < 1 / 2) :
    saw01 t = |t - (n : ℝ)| := by
  rw [abs_lt] at ht
  rcases le_or_gt (n : ℝ) t with hle | hlt
  · rw [saw01_eq_first_half hle (by linarith), abs_of_nonneg (sub_nonneg.mpr hle)]
  · have h1 : ((n - 1 : ℤ) : ℝ) + 1 / 2 ≤ t := by push_cast; linarith
    have h2 : t ≤ ((n - 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
    rw [saw01_eq_second_half h1 h2, abs_of_neg (sub_neg.mpr hlt)]
    push_cast; ring

private lemma continuous_saw01 : Continuous saw01 := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases hint : ∃ n : ℤ, t₀ = (n : ℝ)
  · rcases hint with ⟨n, rfl⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (1 / 2) ε, lt_min (by norm_num) hε, fun {t} ht ↦ ?_⟩
    rw [Real.dist_eq] at ht ⊢
    have hlt : |t - (n : ℝ)| < 1 / 2 := lt_of_lt_of_le ht (min_le_left _ _)
    have h0 : saw01 (n : ℝ) = 0 := by simp [saw01, Int.fract_intCast]
    rw [h0, sub_zero, saw01_eq_abs_sub_int hlt, abs_abs]
    exact lt_of_lt_of_le ht (min_le_right _ _)
  · let m : ℤ := ⌊t₀⌋
    have hm_lt : (m : ℝ) < t₀ := lt_of_le_of_ne (Int.floor_le t₀) fun h ↦ hint ⟨m, h.symm⟩
    have hm_gt : t₀ < (m : ℝ) + 1 := Int.lt_floor_add_one t₀
    have hev : ∀ᶠ t in 𝓝 t₀, saw01 t = 1 / 2 - |t - (m : ℝ) - 1 / 2| := by
      filter_upwards [(isOpen_Ioo.mem_nhds ⟨hm_lt, hm_gt⟩)] with t ht
      have hfl : ⌊t⌋ = m := Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩
      rw [saw01, Int.fract, hfl, sub_sub]
    have hc : ContinuousAt (fun t : ℝ ↦ 1 / 2 - |t - (m : ℝ) - 1 / 2|) t₀ :=
      continuousAt_const.sub (((continuousAt_id.sub continuousAt_const).sub
        continuousAt_const).abs)
    exact hc.congr (Filter.EventuallyEq.symm hev)

private lemma continuous_quad01 : Continuous quad01 := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases hint : ∃ n : ℤ, t₀ = (n : ℝ)
  · rcases hint with ⟨n, rfl⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (1 / 2) ε, lt_min (by norm_num) hε, fun {t} ht ↦ ?_⟩
    rw [Real.dist_eq] at ht ⊢
    have hlt : |t - (n : ℝ)| < 1 / 2 := lt_of_lt_of_le ht (min_le_left _ _)
    have h0 : quad01 (n : ℝ) = 0 := by simp [quad01, saw01, Int.fract_intCast]
    rw [h0, sub_zero, quad01, saw01_eq_abs_sub_int hlt, abs_mul, abs_abs]
    have hfr_le : |1 / 2 - Int.fract t| ≤ 1 / 2 := by
      rw [abs_le]
      exact ⟨by linarith [Int.fract_lt_one t], by linarith [Int.fract_nonneg t]⟩
    have hmul : |t - (n : ℝ)| * |1 / 2 - Int.fract t| ≤ |t - (n : ℝ)| * (1 / 2) :=
      mul_le_mul_of_nonneg_left hfr_le (abs_nonneg _)
    linarith [lt_of_lt_of_le ht (min_le_right _ _)]
  · let m : ℤ := ⌊t₀⌋
    have hm_lt : (m : ℝ) < t₀ := lt_of_le_of_ne (Int.floor_le t₀) fun h ↦ hint ⟨m, h.symm⟩
    have hm_gt : t₀ < (m : ℝ) + 1 := Int.lt_floor_add_one t₀
    have hev : ∀ᶠ t in 𝓝 t₀, quad01 t = saw01 t * (1 / 2 - (t - (m : ℝ))) := by
      filter_upwards [(isOpen_Ioo.mem_nhds ⟨hm_lt, hm_gt⟩)] with t ht
      have hfl : ⌊t⌋ = m := Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩
      rw [quad01, Int.fract, hfl]
    have hc : ContinuousAt (fun t : ℝ ↦ saw01 t * (1 / 2 - (t - (m : ℝ)))) t₀ :=
      continuous_saw01.continuousAt.mul (continuousAt_const.sub
        (continuousAt_id.sub continuousAt_const))
    exact hc.congr (Filter.EventuallyEq.symm hev)

private lemma saw01_nonneg (t : ℝ) : 0 ≤ saw01 t := by
  have h1 : 0 ≤ Int.fract t := Int.fract_nonneg t
  have h2 : Int.fract t < 1 := Int.fract_lt_one t
  rw [saw01, sub_nonneg, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma saw01_le_half (t : ℝ) : saw01 t ≤ 1 / 2 := by
  rw [saw01]; linarith [abs_nonneg (Int.fract t - 1 / 2)]

/-! ### 2. Miura-ori Periodic Tiling and Graph Surface -/

/-- Horizontal half-period `a * cos φ` of a Miura-ori unit cell. -/
@[nolint defsWithUnderscore] def miuraHx (a φ : ℝ) : ℝ := a * Real.cos φ

/-- Vertical half-period `b * sin ψ` of a Miura-ori unit cell. -/
@[nolint defsWithUnderscore] def miuraHy (b ψ : ℝ) : ℝ := b * Real.sin ψ

/-- Horizontal period `L₁ = 2 * a * cos φ` of a Miura-ori unit cell. -/
@[nolint defsWithUnderscore] def miuraL1 (a φ : ℝ) : ℝ := 2 * miuraHx a φ

/-- Vertical period `L₂ = 2 * b * sin ψ` of a Miura-ori unit cell. -/
@[nolint defsWithUnderscore] def miuraL2 (b ψ : ℝ) : ℝ := 2 * miuraHy b ψ

/-- Zigzag crease horizontal slope `k = cos ψ / sin ψ` (`cot ψ`) of a Miura-ori unit cell. -/
@[nolint defsWithUnderscore] def miuraK (ψ : ℝ) : ℝ := Real.cos ψ / Real.sin ψ

/-- Panel ridge/valley slope `s = tan φ` of a Miura-ori unit cell. -/
@[nolint defsWithUnderscore] def miuraS (φ : ℝ) : ℝ := Real.tan φ

/-- Periodic zigzag crease horizontal shift `ζ(y)` of period `L₂`. -/
@[nolint defsWithUnderscore] def miuraZigzag (b ψ y : ℝ) : ℝ :=
  miuraK ψ * miuraL2 b ψ * saw01 (y / miuraL2 b ψ)

/-- Periodic piecewise-quadratic vertical correction `w̃(y)` canceling quadratic terms along the
zigzag creases under pure twisting `w_b = x * y + w̃(y)`. -/
@[nolint defsWithUnderscore] def miuraQuadCorr (b ψ y : ℝ) : ℝ :=
  miuraK ψ * (miuraL2 b ψ) ^ 2 * quad01 (y / miuraL2 b ψ)

/-- Curvilinear four-panel periodic tiling of a Miura-ori unit cell `[0, L₁] × [0, L₂]` with
two horizontal rows `[0, h_y], [h_y, L₂]` and two parallelogram panel columns per row. -/
@[nolint defsWithUnderscore] def miuraOriTiling (a b φ ψ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2) :
    PeriodicTiling (miuraL1 a φ) (miuraL2 b ψ) where
  hL₁ := mul_pos two_pos (mul_pos ha (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₁⟩))
  hL₂ := mul_pos two_pos (mul_pos hb (Real.sin_pos_of_pos_of_lt_pi hψ₀ (by linarith [Real.pi_pos])))
  rows := 2
  hrows := Nat.two_pos
  y := fun j ↦ (j : ℝ) * miuraHy b ψ
  hy₀ := by simp
  hyR := by simp [miuraL2]
  hy_strict := fun a₁ a₂ h ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h)
    (mul_pos hb (Real.sin_pos_of_pos_of_lt_pi hψ₀ (by linarith [Real.pi_pos])))
  cols := fun _ ↦ 2
  hcols := fun _ ↦ Nat.two_pos
  η := fun j i t ↦
    if j.1 = 0 then miuraK ψ * t + (i : ℝ) * miuraHx a φ
    else miuraK ψ * (miuraL2 b ψ - t) + (i : ℝ) * miuraHx a φ
  hη_diff := fun j i t _ ↦ by
    split_ifs
    · exact ((differentiableAt_const _).mul differentiableAt_id).add (differentiableAt_const _)
    · exact ((differentiableAt_const _).mul
        ((differentiableAt_const _).sub differentiableAt_id)).add (differentiableAt_const _)
  hη'_cont := fun j i ↦ by
    split_ifs
    · have hfn : (fun t : ℝ ↦ miuraK ψ * t + (i : ℝ) * miuraHx a φ) =
          fun t ↦ miuraK ψ * t + (i : ℝ) * miuraHx a φ := rfl
      have hd : deriv (fun t : ℝ ↦ miuraK ψ * t + (i : ℝ) * miuraHx a φ) = fun _ ↦ miuraK ψ := by
        funext t
        exact (((hasDerivAt_id' t).const_mul (miuraK ψ)).add_const _).deriv.trans (by ring)
      rw [hd]; exact continuousOn_const
    · have hd : deriv (fun t : ℝ ↦ miuraK ψ * (miuraL2 b ψ - t) + (i : ℝ) * miuraHx a φ) =
          fun _ ↦ -miuraK ψ := by
        funext t
        exact ((((hasDerivAt_const t (miuraL2 b ψ)).sub (hasDerivAt_id' t)).const_mul
          (miuraK ψ)).add_const _).deriv.trans (by ring)
      rw [hd]; exact continuousOn_const
  hη_period := fun j t ↦ by
    split_ifs <;> simp [miuraL1]
  hη_le := fun j i t _ ↦ by
    have hhx : 0 < miuraHx a φ :=
      mul_pos ha (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₁⟩)
    fin_cases i <;> split_ifs <;> norm_num <;> linarith
  hη_lt := fun j i t _ ↦ by
    have hhx : 0 < miuraHx a φ :=
      mul_pos ha (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₁⟩)
    fin_cases i <;> split_ifs <;> norm_num <;> linarith

/-- Global continuous, doubly periodic piecewise-linear graph height function `f : ℝ² → ℝ`
of the four-panel Miura-ori tessellation. -/
@[nolint defsWithUnderscore] def miuraOriSurf (a b φ ψ : ℝ) (p : ℝ²) : ℝ :=
  miuraS φ * miuraL1 a φ * saw01 ((p 0 - miuraZigzag b ψ (p 1)) / miuraL1 a φ)

/-- Local `C^∞` affine facet formula for `miuraOriSurf` on tile `(j, i, n₁, n₂)`. -/
def miuraSurfLoc (a b φ ψ : ℝ) (j i : Fin 2) (n₁ n₂ : ℤ) (p : ℝ²) : ℝ :=
  let hx := miuraHx a φ
  let L₁ := miuraL1 a φ
  let L₂ := miuraL2 b ψ
  let s := miuraS φ
  let k := miuraK ψ
  let u := (p 0 - (n₁ : ℝ) * L₁) -
    if j.1 = 0 then k * (p 1 - (n₂ : ℝ) * L₂) else k * (L₂ - (p 1 - (n₂ : ℝ) * L₂))
  if i.1 = 0 then s * u else s * (2 * hx - u)

private lemma continuous_miuraZigzag (b ψ : ℝ) : Continuous (miuraZigzag b ψ) :=
  continuous_const.mul (continuous_saw01.comp (continuous_id.div_const _))

private lemma continuous_miuraQuadCorr (b ψ : ℝ) : Continuous (miuraQuadCorr b ψ) :=
  continuous_const.mul (continuous_quad01.comp (continuous_id.div_const _))

/-- `miuraOriSurf` is continuous everywhere on `ℝ²`. -/
theorem continuous_miuraOriSurf (a b φ ψ : ℝ) : Continuous (miuraOriSurf a b φ ψ) := by
  have h0 : Continuous (fun p : ℝ² ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous (fun p : ℝ² ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  refine continuous_const.mul (continuous_saw01.comp ?_)
  exact (h0.sub ((continuous_miuraZigzag b ψ).comp h1)).div_const _

private lemma miuraZigzag_add_L2 {b ψ : ℝ} (hL₂ : miuraL2 b ψ ≠ 0) (y : ℝ) :
    miuraZigzag b ψ (y + miuraL2 b ψ) = miuraZigzag b ψ y := by
  simp only [miuraZigzag, add_div, div_self hL₂, saw01_add_one]

private lemma miuraQuadCorr_add_L2 {b ψ : ℝ} (hL₂ : miuraL2 b ψ ≠ 0) (y : ℝ) :
    miuraQuadCorr b ψ (y + miuraL2 b ψ) = miuraQuadCorr b ψ y := by
  simp only [miuraQuadCorr, add_div, div_self hL₂, quad01_add_one]

/-- `miuraOriSurf` is doubly periodic with periods `(miuraL1 a φ, miuraL2 b ψ)`. -/
theorem isDoublyPeriodic_miuraOriSurf {a b φ ψ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2) :
    IsDoublyPeriodic (miuraL1 a φ) (miuraL2 b ψ) (miuraOriSurf a b φ ψ) := by
  have hL₁ : miuraL1 a φ ≠ 0 := (mul_pos two_pos (mul_pos ha
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₁⟩))).ne'
  have hL₂ : miuraL2 b ψ ≠ 0 := (mul_pos two_pos (mul_pos hb
    (Real.sin_pos_of_pos_of_lt_pi hψ₀ (by linarith [Real.pi_pos])))).ne'
  rw [isDoublyPeriodic_iff]
  refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
  · simp only [miuraOriSurf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      e0_apply_zero, e0_apply_one, mul_one, mul_zero, add_zero]
    rw [show (p 0 + miuraL1 a φ - miuraZigzag b ψ (p 1)) / miuraL1 a φ =
        (p 0 - miuraZigzag b ψ (p 1)) / miuraL1 a φ + 1 by field_simp [hL₁]; ring]
    rw [saw01_add_one]
  · simp only [miuraOriSurf, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      e1_apply_zero, e1_apply_one, mul_zero, mul_one, add_zero]
    rw [miuraZigzag_add_L2 hL₂]

private lemma miuraZigzag_eq_row0 {b ψ : ℝ} (hb : 0 < b)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2) {y : ℝ} {n₂ : ℤ}
    (h1 : (n₂ : ℝ) * miuraL2 b ψ ≤ y) (h2 : y ≤ (n₂ : ℝ) * miuraL2 b ψ + miuraHy b ψ) :
    miuraZigzag b ψ y = miuraK ψ * (y - (n₂ : ℝ) * miuraL2 b ψ) := by
  have hL₂ : 0 < miuraL2 b ψ :=
    mul_pos two_pos (mul_pos hb (Real.sin_pos_of_pos_of_lt_pi hψ₀ (by linarith [Real.pi_pos])))
  have hdiv1 : (n₂ : ℝ) ≤ y / miuraL2 b ψ := (le_div_iff₀ hL₂).mpr h1
  have hdiv2 : y / miuraL2 b ψ ≤ (n₂ : ℝ) + 1 / 2 := by
    rw [div_le_iff₀ hL₂]; linarith [show miuraL2 b ψ = 2 * miuraHy b ψ from rfl]
  rw [miuraZigzag, saw01_eq_first_half hdiv1 hdiv2]
  field_simp [hL₂.ne']

private lemma miuraZigzag_eq_row1 {b ψ : ℝ} (hb : 0 < b)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2) {y : ℝ} {n₂ : ℤ}
    (h1 : (n₂ : ℝ) * miuraL2 b ψ + miuraHy b ψ ≤ y)
    (h2 : y ≤ (n₂ : ℝ) * miuraL2 b ψ + miuraL2 b ψ) :
    miuraZigzag b ψ y = miuraK ψ * (miuraL2 b ψ - (y - (n₂ : ℝ) * miuraL2 b ψ)) := by
  have hL₂ : 0 < miuraL2 b ψ :=
    mul_pos two_pos (mul_pos hb (Real.sin_pos_of_pos_of_lt_pi hψ₀ (by linarith [Real.pi_pos])))
  have hdiv1 : (n₂ : ℝ) + 1 / 2 ≤ y / miuraL2 b ψ := by
    rw [le_div_iff₀ hL₂]; linarith [show miuraL2 b ψ = 2 * miuraHy b ψ from rfl]
  have hdiv2 : y / miuraL2 b ψ ≤ (n₂ : ℝ) + 1 := by
    rw [div_le_iff₀ hL₂]; linarith
  rw [miuraZigzag, saw01_eq_second_half hdiv1 hdiv2]
  field_simp [hL₂.ne']
  ring

private lemma miuraZigzag_eq_of_Icc {b ψ : ℝ} (hb : 0 < b)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2) {j : Fin 2} {n₂ : ℤ} {y : ℝ}
    (hy : y - (n₂ : ℝ) * miuraL2 b ψ ∈
      Set.Icc ((j : ℝ) * miuraHy b ψ) (((j : ℕ) + 1 : ℝ) * miuraHy b ψ)) :
    miuraZigzag b ψ y =
      if j.1 = 0 then miuraK ψ * (y - (n₂ : ℝ) * miuraL2 b ψ)
      else miuraK ψ * (miuraL2 b ψ - (y - (n₂ : ℝ) * miuraL2 b ψ)) := by
  fin_cases j
  · simp only [Nat.cast_zero, zero_mul, zero_add, one_mul, Set.mem_Icc, ↓reduceIte] at hy ⊢
    exact miuraZigzag_eq_row0 hb hψ₀ hψ₁ (by linarith [hy.1]) (by linarith [hy.2])
  · simp only [Nat.cast_one, one_mul, Set.mem_Icc, one_ne_zero, ↓reduceIte] at hy ⊢
    have hL2 : miuraL2 b ψ = 2 * miuraHy b ψ := rfl
    exact miuraZigzag_eq_row1 hb hψ₀ hψ₁ (by linarith [hy.1]) (by linarith [hy.2, hL2])

private lemma miuraQuadCorr_eq_row0 {b ψ : ℝ} (hb : 0 < b)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2) {y : ℝ} {n₂ : ℤ}
    (h1 : (n₂ : ℝ) * miuraL2 b ψ ≤ y) (h2 : y ≤ (n₂ : ℝ) * miuraL2 b ψ + miuraHy b ψ) :
    miuraQuadCorr b ψ y =
      miuraK ψ * (y - (n₂ : ℝ) * miuraL2 b ψ) * (miuraHy b ψ - (y - (n₂ : ℝ) * miuraL2 b ψ)) := by
  have hhy_ne : miuraHy b ψ ≠ 0 :=
    (mul_pos hb (Real.sin_pos_of_pos_of_lt_pi hψ₀ (by linarith [Real.pi_pos]))).ne'
  have hL₂ : 0 < miuraL2 b ψ := mul_pos two_pos
    (mul_pos hb (Real.sin_pos_of_pos_of_lt_pi hψ₀ (by linarith [Real.pi_pos])))
  have hdiv1 : (n₂ : ℝ) ≤ y / miuraL2 b ψ := (le_div_iff₀ hL₂).mpr h1
  have hdiv2 : y / miuraL2 b ψ ≤ (n₂ : ℝ) + 1 / 2 := by
    rw [div_le_iff₀ hL₂]; linarith [show miuraL2 b ψ = 2 * miuraHy b ψ from rfl]
  rw [miuraQuadCorr, quad01_eq_first_half hdiv1 hdiv2, show miuraL2 b ψ = 2 * miuraHy b ψ from rfl]
  field_simp [hhy_ne]

private lemma miuraQuadCorr_eq_row1 {b ψ : ℝ} (hb : 0 < b)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2) {y : ℝ} {n₂ : ℤ}
    (h1 : (n₂ : ℝ) * miuraL2 b ψ + miuraHy b ψ ≤ y)
    (h2 : y ≤ (n₂ : ℝ) * miuraL2 b ψ + miuraL2 b ψ) :
    miuraQuadCorr b ψ y =
      miuraK ψ * (miuraL2 b ψ - (y - (n₂ : ℝ) * miuraL2 b ψ)) *
        (miuraHy b ψ - (y - (n₂ : ℝ) * miuraL2 b ψ)) := by
  have hhy_ne : miuraHy b ψ ≠ 0 :=
    (mul_pos hb (Real.sin_pos_of_pos_of_lt_pi hψ₀ (by linarith [Real.pi_pos]))).ne'
  have hL₂ : 0 < miuraL2 b ψ := mul_pos two_pos
    (mul_pos hb (Real.sin_pos_of_pos_of_lt_pi hψ₀ (by linarith [Real.pi_pos])))
  have hdiv1 : (n₂ : ℝ) + 1 / 2 ≤ y / miuraL2 b ψ := by
    rw [le_div_iff₀ hL₂]; linarith [show miuraL2 b ψ = 2 * miuraHy b ψ from rfl]
  have hdiv2 : y / miuraL2 b ψ ≤ (n₂ : ℝ) + 1 := by
    rw [div_le_iff₀ hL₂]; linarith
  rw [miuraQuadCorr, quad01_eq_second_half hdiv1 hdiv2, show miuraL2 b ψ = 2 * miuraHy b ψ from rfl]
  field_simp [hhy_ne]
  ring

private lemma mem_miuraOriTiling_iff {a b φ ψ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2)
    (j i : Fin 2) (n₁ n₂ : ℤ) (p : ℝ²) :
    ((miuraOriTiling a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁).shiftedStrip j i n₁ n₂).mem p ↔
      (p 1 - (n₂ : ℝ) * miuraL2 b ψ ∈
          Set.Icc ((j : ℝ) * miuraHy b ψ) (((j : ℕ) + 1 : ℝ) * miuraHy b ψ)) ∧
        (p 0 - (n₁ : ℝ) * miuraL1 a φ - miuraZigzag b ψ (p 1) ∈
          Set.Icc ((i : ℝ) * miuraHx a φ) (((i : ℕ) + 1 : ℝ) * miuraHx a φ)) := by
  let T := miuraOriTiling a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁
  let j' : Fin T.rows := j; let i' : Fin (T.cols j') := i
  have hsh : (T.shiftedStrip j' i' n₁ n₂).mem p ↔
      (p 1 - (n₂ : ℝ) * miuraL2 b ψ ∈ Set.Icc (T.y j'.castSucc) (T.y j'.succ)) ∧
        (p 0 - (n₁ : ℝ) * miuraL1 a φ ∈
          Set.Icc (T.η j' i'.castSucc (p 1 - (n₂ : ℝ) * miuraL2 b ψ))
            (T.η j' i'.succ (p 1 - (n₂ : ℝ) * miuraL2 b ψ))) := by
    rw [T.shiftedStrip_def, CurvedHStrip.mem_translate, CurvedHStrip.mem_iff, pt_apply_zero,
      pt_apply_one, (T.strip_def j' i').1, (T.strip_def j' i').2.1,
      (T.strip_def j' i').2.2.1, (T.strip_def j' i').2.2.2]
  have hy_val : ∀ k : Fin (T.rows + 1), T.y k = (k : ℝ) * miuraHy b ψ := fun _ ↦ rfl
  have hη_val : ∀ (a0 : Fin T.rows) (b0 : Fin (T.cols a0 + 1)) (t : ℝ), T.η a0 b0 t =
      if a0.1 = 0 then miuraK ψ * t + (b0 : ℝ) * miuraHx a φ
      else miuraK ψ * (miuraL2 b ψ - t) + (b0 : ℝ) * miuraHx a φ := fun _ _ _ ↦ rfl
  have hcast : ∀ {m : ℕ} (k : Fin m), ((k.castSucc : Fin (m + 1)) : ℝ) = (k : ℝ) :=
    fun _ ↦ rfl
  have hsucc : ∀ {m : ℕ} (k : Fin m), ((k.succ : Fin (m + 1)) : ℝ) = (k : ℝ) + 1 :=
    fun k ↦ by simp [Fin.val_succ]
  change (T.shiftedStrip j' i' n₁ n₂).mem p ↔ _
  rw [hsh, hy_val, hy_val, hη_val, hη_val, hcast, hsucc, hcast, hsucc]
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    simp only [j', i', Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      zero_add, zero_mul, one_mul, one_add_one_eq_two, ↓reduceIte, one_ne_zero, Set.mem_Icc] <;>
    refine and_congr_right fun hy ↦ ?_
  · have hz := miuraZigzag_eq_row0 hb hψ₀ hψ₁ (y := p 1) (n₂ := n₂)
      (by linarith [hy.1]) (by linarith [hy.2])
    simp only [hz]; constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have hz := miuraZigzag_eq_row0 hb hψ₀ hψ₁ (y := p 1) (n₂ := n₂)
      (by linarith [hy.1]) (by linarith [hy.2])
    simp only [hz]; constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have hz := miuraZigzag_eq_row1 hb hψ₀ hψ₁ (y := p 1) (n₂ := n₂) (by linarith [hy.1])
      (by linarith [hy.2, show miuraL2 b ψ = 2 * miuraHy b ψ from rfl])
    simp only [hz]; constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have hz := miuraZigzag_eq_row1 hb hψ₀ hψ₁ (y := p 1) (n₂ := n₂) (by linarith [hy.1])
      (by linarith [hy.2, show miuraL2 b ψ = 2 * miuraHy b ψ from rfl])
    simp only [hz]; constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma miuraOriSurf_eq_loc {a b φ ψ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2)
    (j i : Fin 2) (n₁ n₂ : ℤ) {p : ℝ²}
    (hp : ((miuraOriTiling a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁).shiftedStrip j i n₁ n₂).mem p) :
    miuraOriSurf a b φ ψ p = miuraSurfLoc a b φ ψ j i n₁ n₂ p := by
  have hhx_ne : miuraHx a φ ≠ 0 :=
    (mul_pos ha (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₁⟩)).ne'
  have hL₁ : 0 < miuraL1 a φ := mul_pos two_pos
    (mul_pos ha (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₁⟩))
  have hmem := (mem_miuraOriTiling_iff ha hb hφ₀ hφ₁ hψ₀ hψ₁ j i n₁ n₂ p).mp hp
  have hx := hmem.2
  have hz := miuraZigzag_eq_of_Icc hb hψ₀ hψ₁ hmem.1
  rw [miuraOriSurf, miuraSurfLoc]
  fin_cases i
  · simp only [Nat.cast_zero, zero_mul, zero_add, one_mul, Set.mem_Icc, ↓reduceIte] at hx ⊢
    have hdiv1 : (n₁ : ℝ) ≤ (p 0 - miuraZigzag b ψ (p 1)) / miuraL1 a φ := by
      rw [le_div_iff₀ hL₁]; linarith [hx.1]
    have hdiv2 : (p 0 - miuraZigzag b ψ (p 1)) / miuraL1 a φ ≤ (n₁ : ℝ) + 1 / 2 := by
      rw [div_le_iff₀ hL₁]; linarith [hx.2, show miuraL1 a φ = 2 * miuraHx a φ from rfl]
    rw [saw01_eq_first_half hdiv1 hdiv2, hz]
    field_simp [hL₁.ne']
    ring
  · simp only [Nat.cast_one, one_mul, Set.mem_Icc, one_ne_zero, ↓reduceIte] at hx ⊢
    have hdiv1 : (n₁ : ℝ) + 1 / 2 ≤ (p 0 - miuraZigzag b ψ (p 1)) / miuraL1 a φ := by
      rw [le_div_iff₀ hL₁]; linarith [hx.1, show miuraL1 a φ = 2 * miuraHx a φ from rfl]
    have hdiv2 : (p 0 - miuraZigzag b ψ (p 1)) / miuraL1 a φ ≤ (n₁ : ℝ) + 1 := by
      rw [div_le_iff₀ hL₁]; linarith [hx.2, show miuraL1 a φ = 2 * miuraHx a φ from rfl]
    rw [saw01_eq_second_half hdiv1 hdiv2, hz, show miuraL1 a φ = 2 * miuraHx a φ from rfl]
    field_simp [hhx_ne]
    ring

private lemma contDiff_miuraSurfLoc (a b φ ψ : ℝ) (j i : Fin 2) (n₁ n₂ : ℤ) :
    ContDiff ℝ 2 (miuraSurfLoc a b φ ψ j i n₁ n₂) := by
  have h0 : ContDiff ℝ 2 (fun p : ℝ² ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ 2 (fun p : ℝ² ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hu : ContDiff ℝ 2 (fun p : ℝ² ↦ (p 0 - (n₁ : ℝ) * miuraL1 a φ) -
      if j.1 = 0 then miuraK ψ * (p 1 - (n₂ : ℝ) * miuraL2 b ψ)
      else miuraK ψ * (miuraL2 b ψ - (p 1 - (n₂ : ℝ) * miuraL2 b ψ))) := by
    by_cases hj : j.1 = 0 <;> simp only [hj, ↓reduceIte]
    · exact (h0.sub contDiff_const).sub (contDiff_const.mul (h1.sub contDiff_const))
    · exact (h0.sub contDiff_const).sub
        (contDiff_const.mul (contDiff_const.sub (h1.sub contDiff_const)))
  by_cases hi : i.1 = 0
  · rw [show miuraSurfLoc a b φ ψ j i n₁ n₂ = fun p : ℝ² ↦ miuraS φ *
        ((p 0 - (n₁ : ℝ) * miuraL1 a φ) - if j.1 = 0 then miuraK ψ * (p 1 - (n₂ : ℝ) * miuraL2 b ψ)
          else miuraK ψ * (miuraL2 b ψ - (p 1 - (n₂ : ℝ) * miuraL2 b ψ))) from
      funext fun p ↦ by simp [miuraSurfLoc, hi]]
    exact contDiff_const.mul hu
  · rw [show miuraSurfLoc a b φ ψ j i n₁ n₂ = fun p : ℝ² ↦ miuraS φ * (2 * miuraHx a φ -
        ((p 0 - (n₁ : ℝ) * miuraL1 a φ) - if j.1 = 0 then miuraK ψ * (p 1 - (n₂ : ℝ) * miuraL2 b ψ)
          else miuraK ψ * (miuraL2 b ψ - (p 1 - (n₂ : ℝ) * miuraL2 b ψ)))) from
      funext fun p ↦ by simp [miuraSurfLoc, hi]]
    exact contDiff_const.mul (contDiff_const.sub hu)

/-- `miuraOriSurf` is a continuous, piecewise-`C²` doubly periodic surface over `miuraOriTiling`. -/
theorem isPiecewiseC2Surface_miuraOri {a b φ ψ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2) :
    IsPiecewiseC2Surface (miuraOriTiling a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁)
      (miuraOriSurf a b φ ψ) := by
  rw [isPiecewiseC2Surface_iff]
  exact ⟨continuous_miuraOriSurf a b φ ψ,
    isDoublyPeriodic_miuraOriSurf ha hb hφ₀ hφ₁ hψ₀ hψ₁, fun j i n₁ n₂ ↦
    ⟨Set.univ, miuraSurfLoc a b φ ψ j i n₁ n₂, isOpen_univ, Set.subset_univ _,
      (contDiff_miuraSurfLoc a b φ ψ j i n₁ n₂).contDiffOn,
      fun _ hp ↦ miuraOriSurf_eq_loc ha hb hφ₀ hφ₁ hψ₀ hψ₁ j i n₁ n₂ hp⟩⟩

/-! ### 3. Explicit Piecewise-`C²` Twisting Flexure Mode (`χ₁₂ = 1`) -/

private def miuraAlpha (φ : ℝ) (i : Fin 2) : ℝ := if i.1 = 0 then miuraS φ else -miuraS φ

private def miuraBeta (φ ψ : ℝ) (j i : Fin 2) : ℝ :=
  if j.1 = 0 then (if i.1 = 0 then -miuraS φ * miuraK ψ else miuraS φ * miuraK ψ)
  else (if i.1 = 0 then miuraS φ * miuraK ψ else -miuraS φ * miuraK ψ)

private def miuraTwistC (a b φ ψ : ℝ) (j i : Fin 2) (n₁ n₂ : ℤ) : ℝ :=
  miuraAlpha φ i * ((n₁ : ℝ) * miuraL1 a φ + miuraHx a φ) -
    miuraBeta φ ψ j i * ((n₂ : ℝ) * miuraL2 b ψ + miuraHy b ψ)

private def miuraTwistA (b φ ψ : ℝ) (j i : Fin 2) (n₂ : ℤ) : ℝ :=
  if j.1 = 0 then miuraBeta φ ψ j i * ((n₂ : ℝ) * miuraL2 b ψ + miuraHy b ψ) *
      ((n₂ : ℝ) * miuraL2 b ψ)
  else miuraBeta φ ψ j i * ((n₂ : ℝ) * miuraL2 b ψ + miuraHy b ψ) *
      (((n₂ : ℝ) + 1) * miuraL2 b ψ)

private def miuraTwistB (a b φ ψ : ℝ) (i : Fin 2) (n₁ : ℤ) : ℝ :=
  let hx := miuraHx a φ; let hy := miuraHy b ψ; let L₁ := miuraL1 a φ
  let s := miuraS φ; let k := miuraK ψ
  if i.1 = 0 then
    s * ((n₁ : ℝ) ^ 2 * L₁ ^ 2 + (n₁ : ℝ) * L₁ * (hx + k * hy) + 2 * hx * (hx + k * hy))
  else
    -s * ((n₁ : ℝ) * ((n₁ : ℝ) + 1) * L₁ ^ 2 + (n₁ : ℝ) * L₁ * (hx + k * hy))

/-- Local `C^∞` twisting-mode vertical correction on row `(j, n₂)`. -/
@[nolint defsWithUnderscore] def miuraTwistWCorrLoc (b ψ : ℝ) (j : Fin 2) (n₂ : ℤ) (p : ℝ²) : ℝ :=
  let L₂ := miuraL2 b ψ; let hy := miuraHy b ψ; let k := miuraK ψ
  if j.1 = 0 then k * (p 1 - (n₂ : ℝ) * L₂) * (hy - (p 1 - (n₂ : ℝ) * L₂))
  else k * (L₂ - (p 1 - (n₂ : ℝ) * L₂)) * (hy - (p 1 - (n₂ : ℝ) * L₂))

/-- Local `C^∞` twisting displacement field `(uLoc, vLoc, p 0 * p 1 + w̃Loc)` on tile
`(j, i, n₁, n₂)`. -/
def miuraTwistLoc (a b φ ψ : ℝ) (j i : Fin 2) (n₁ n₂ : ℤ) (p : ℝ²) : ℝ³ :=
  let w := p 0 * p 1 + miuraTwistWCorrLoc b ψ j n₂ p
  let α := miuraAlpha φ i; let β := miuraBeta φ ψ j i
  let c := miuraTwistC a b φ ψ j i n₁ n₂
  let a₀ := miuraTwistA b φ ψ j i n₂; let b₀ := miuraTwistB a b φ ψ i n₁
  WithLp.toLp 2 ![-α * w + c * p 1 + a₀, -β * w - c * p 0 + b₀, w]

private lemma toLp3_0 (a b c : ℝ) : (WithLp.toLp 2 ![a, b, c] : ℝ³) 0 = a := rfl
private lemma toLp3_1 (a b c : ℝ) : (WithLp.toLp 2 ![a, b, c] : ℝ³) 1 = b := rfl
private lemma vec3_0 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private lemma vec3_1 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private lemma vec3_2 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl
private lemma ofLp_toLp3_0 (a b c : ℝ) : (WithLp.toLp 2 ![a, b, c] : ℝ³).ofLp 0 = a := rfl
private lemma ofLp_toLp3_1 (a b c : ℝ) : (WithLp.toLp 2 ![a, b, c] : ℝ³).ofLp 1 = b := rfl
private lemma ofLp_toLp3_2 (a b c : ℝ) : (WithLp.toLp 2 ![a, b, c] : ℝ³).ofLp 2 = c := rfl

private lemma miuraTwistLoc_eq_row_step {a b φ ψ : ℝ} (i : Fin 2) (n₁ n₂ : ℤ) (p : ℝ²)
    (hp1 : p 1 = (n₂ : ℝ) * miuraL2 b ψ + miuraHy b ψ) :
    miuraTwistLoc a b φ ψ 0 i n₁ n₂ p = miuraTwistLoc a b φ ψ 1 i n₁ n₂ p := by
  have hL₂ : miuraL2 b ψ = 2 * miuraHy b ψ := rfl
  ext k; rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simp only [miuraTwistLoc, miuraTwistWCorrLoc, miuraAlpha, miuraBeta, miuraTwistC,
      miuraTwistA, ofLp_toLp3_0, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, hp1, hL₂]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] <;> ring
  · simp only [miuraTwistLoc, miuraTwistWCorrLoc, miuraBeta, miuraTwistC,
      miuraTwistB, ofLp_toLp3_1, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, hp1, hL₂]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] <;> ring
  · simp only [miuraTwistLoc, miuraTwistWCorrLoc, ofLp_toLp3_2, Fin.val_zero, Fin.val_one,
      ↓reduceIte, one_ne_zero, hp1, hL₂]; ring

private lemma miuraTwistLoc_eq_row_wrap {a b φ ψ : ℝ} (i : Fin 2) (n₁ n₂ : ℤ) (p : ℝ²)
    (hp1 : p 1 = (n₂ : ℝ) * miuraL2 b ψ) :
    miuraTwistLoc a b φ ψ 0 i n₁ n₂ p = miuraTwistLoc a b φ ψ 1 i n₁ (n₂ - 1) p := by
  have hL₂ : miuraL2 b ψ = 2 * miuraHy b ψ := rfl
  ext k; rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simp only [miuraTwistLoc, miuraTwistWCorrLoc, miuraAlpha, miuraBeta, miuraTwistC,
      miuraTwistA, ofLp_toLp3_0, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, hp1, hL₂]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] <;> push_cast <;> ring
  · simp only [miuraTwistLoc, miuraTwistWCorrLoc, miuraBeta, miuraTwistC,
      miuraTwistB, ofLp_toLp3_1, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, hp1, hL₂]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] <;> push_cast <;> ring
  · simp only [miuraTwistLoc, miuraTwistWCorrLoc, ofLp_toLp3_2, Fin.val_zero, Fin.val_one,
      ↓reduceIte, one_ne_zero, hp1, hL₂]; push_cast; ring

private lemma miuraTwistLoc_eq_col_step {a b φ ψ : ℝ} (j : Fin 2) (n₁ n₂ : ℤ) (p : ℝ²)
    (hp0 : p 0 = (n₁ : ℝ) * miuraL1 a φ + miuraHx a φ +
      if j.1 = 0 then miuraK ψ * (p 1 - (n₂ : ℝ) * miuraL2 b ψ)
      else miuraK ψ * (miuraL2 b ψ - (p 1 - (n₂ : ℝ) * miuraL2 b ψ))) :
    miuraTwistLoc a b φ ψ j 0 n₁ n₂ p = miuraTwistLoc a b φ ψ j 1 n₁ n₂ p := by
  have hL₁ : miuraL1 a φ = 2 * miuraHx a φ := rfl
  have hL₂ : miuraL2 b ψ = 2 * miuraHy b ψ := rfl
  ext k; rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simp only [miuraTwistLoc, miuraTwistWCorrLoc, miuraAlpha, miuraBeta, miuraTwistC,
      miuraTwistA, ofLp_toLp3_0, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] at hp0 ⊢ <;>
      rw [hp0, hL₁, hL₂] <;> ring
  · simp only [miuraTwistLoc, miuraTwistWCorrLoc, miuraAlpha, miuraBeta, miuraTwistC,
      miuraTwistB, ofLp_toLp3_1, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] at hp0 ⊢ <;>
      rw [hp0, hL₁, hL₂] <;> ring
  · rfl

private lemma miuraTwistLoc_eq_col_wrap {a b φ ψ : ℝ} (j : Fin 2) (n₁ n₂ : ℤ) (p : ℝ²)
    (hp0 : p 0 = (n₁ : ℝ) * miuraL1 a φ +
      if j.1 = 0 then miuraK ψ * (p 1 - (n₂ : ℝ) * miuraL2 b ψ)
      else miuraK ψ * (miuraL2 b ψ - (p 1 - (n₂ : ℝ) * miuraL2 b ψ))) :
    miuraTwistLoc a b φ ψ j 0 n₁ n₂ p = miuraTwistLoc a b φ ψ j 1 (n₁ - 1) n₂ p := by
  have hL₁ : miuraL1 a φ = 2 * miuraHx a φ := rfl
  have hL₂ : miuraL2 b ψ = 2 * miuraHy b ψ := rfl
  ext k; rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simp only [miuraTwistLoc, miuraTwistWCorrLoc, miuraAlpha, miuraBeta, miuraTwistC,
      miuraTwistA, ofLp_toLp3_0, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] at hp0 ⊢ <;>
      rw [hp0, hL₁, hL₂] <;> push_cast <;> ring
  · simp only [miuraTwistLoc, miuraTwistWCorrLoc, miuraAlpha, miuraBeta, miuraTwistC,
      miuraTwistB, ofLp_toLp3_1, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] at hp0 ⊢ <;>
      rw [hp0, hL₁, hL₂] <;> push_cast <;> ring
  · rfl

private lemma miuraTwistLoc_overlap {a b φ ψ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2)
    {j₁ i₁ j₂ i₂ : Fin 2} {n₁₁ n₂₁ n₁₂ n₂₂ : ℤ} {p : ℝ²}
    (h1 : ((miuraOriTiling a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁).shiftedStrip j₁ i₁ n₁₁ n₂₁).mem p)
    (h2 : ((miuraOriTiling a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁).shiftedStrip j₂ i₂ n₁₂ n₂₂).mem p) :
    miuraTwistLoc a b φ ψ j₁ i₁ n₁₁ n₂₁ p = miuraTwistLoc a b φ ψ j₂ i₂ n₁₂ n₂₂ p := by
  have hhx : 0 < miuraHx a φ :=
    mul_pos ha (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₁⟩)
  have hhy : 0 < miuraHy b ψ :=
    mul_pos hb (Real.sin_pos_of_pos_of_lt_pi hψ₀ (by linarith [Real.pi_pos]))
  have hL1 : miuraL1 a φ = 2 * miuraHx a φ := rfl
  have hL2 : miuraL2 b ψ = 2 * miuraHy b ψ := rfl
  have hm1 := (mem_miuraOriTiling_iff ha hb hφ₀ hφ₁ hψ₀ hψ₁ j₁ i₁ n₁₁ n₂₁ p).mp h1
  have hm2 := (mem_miuraOriTiling_iff ha hb hφ₀ hφ₁ hψ₀ hψ₁ j₂ i₂ n₁₂ n₂₂ p).mp h2
  have hrow : ∀ (ia : Fin 2) (na : ℤ),
      miuraTwistLoc a b φ ψ j₁ ia na n₂₁ p = miuraTwistLoc a b φ ψ j₂ ia na n₂₂ p := by
    intro ia na
    have hy1 := hm1.1; have hy2 := hm2.1
    let idx1 : ℤ := 2 * n₂₁ + (j₁.1 : ℤ)
    let idx2 : ℤ := 2 * n₂₂ + (j₂.1 : ℤ)
    have hidx1_lo : (idx1 : ℝ) * miuraHy b ψ ≤ p 1 := by
      simp only [idx1]; push_cast; rw [hL2] at hy1; fin_cases j₁ <;> linarith [hy1.1]
    have hidx1_hi : p 1 ≤ ((idx1 : ℝ) + 1) * miuraHy b ψ := by
      simp only [idx1]; push_cast; rw [hL2] at hy1; fin_cases j₁ <;> linarith [hy1.2]
    have hidx2_lo : (idx2 : ℝ) * miuraHy b ψ ≤ p 1 := by
      simp only [idx2]; push_cast; rw [hL2] at hy2; fin_cases j₂ <;> linarith [hy2.1]
    have hidx2_hi : p 1 ≤ ((idx2 : ℝ) + 1) * miuraHy b ψ := by
      simp only [idx2]; push_cast; rw [hL2] at hy2; fin_cases j₂ <;> linarith [hy2.2]
    have hle1 : idx1 ≤ idx2 + 1 := by
      exact_mod_cast le_of_mul_le_mul_right (le_trans hidx1_lo hidx2_hi) hhy
    have hle2 : idx2 ≤ idx1 + 1 := by
      exact_mod_cast le_of_mul_le_mul_right (le_trans hidx2_lo hidx1_hi) hhy
    have hcases : idx1 = idx2 ∨ idx2 = idx1 + 1 ∨ idx1 = idx2 + 1 := by omega
    rcases hcases with heq | heq | heq
    · have hj : j₁ = j₂ := by
        ext
        have : (j₁.1 : ℤ) % 2 = (j₂.1 : ℤ) % 2 := by
          have := congrArg (· % 2) heq; dsimp [idx1, idx2] at this; omega
        fin_cases j₁ <;> fin_cases j₂ <;> simp_all
      have hn : n₂₁ = n₂₂ := by dsimp [idx1, idx2] at heq; rw [hj] at heq; omega
      rw [hj, hn]
    · have hce : (idx2 : ℝ) = (idx1 : ℝ) + 1 := by exact_mod_cast heq
      have hp1_eq : p 1 = ((idx1 : ℝ) + 1) * miuraHy b ψ :=
        le_antisymm hidx1_hi (by rw [hce] at hidx2_lo; exact hidx2_lo)
      fin_cases j₁ <;> fin_cases j₂
      · exfalso; dsimp [idx1, idx2] at heq; omega
      · have hn : n₂₂ = n₂₁ := by dsimp [idx1, idx2] at heq; omega
        rw [hn]
        exact miuraTwistLoc_eq_row_step ia na n₂₁ p (by
          dsimp [idx1] at hp1_eq; rw [hL2]; push_cast at hp1_eq ⊢; linarith [hp1_eq])
      · have hn : n₂₂ = n₂₁ + 1 := by dsimp [idx1, idx2] at heq; omega
        rw [hn]
        simpa [show (n₂₁ + 1 : ℤ) - 1 = n₂₁ by ring] using
          (miuraTwistLoc_eq_row_wrap ia na (n₂₁ + 1) p (by
            dsimp [idx1] at hp1_eq; rw [hL2]; push_cast at hp1_eq ⊢; linarith [hp1_eq])).symm
      · exfalso; dsimp [idx1, idx2] at heq; omega
    · have hce : (idx1 : ℝ) = (idx2 : ℝ) + 1 := by exact_mod_cast heq
      have hp1_eq : p 1 = ((idx2 : ℝ) + 1) * miuraHy b ψ :=
        le_antisymm hidx2_hi (by rw [hce] at hidx1_lo; exact hidx1_lo)
      fin_cases j₁ <;> fin_cases j₂
      · exfalso; dsimp [idx1, idx2] at heq; omega
      · have hn : n₂₁ = n₂₂ + 1 := by dsimp [idx1, idx2] at heq; omega
        rw [hn]
        simpa [show (n₂₂ + 1 : ℤ) - 1 = n₂₂ by ring] using
          miuraTwistLoc_eq_row_wrap ia na (n₂₂ + 1) p (by
            dsimp [idx2] at hp1_eq; rw [hL2]; push_cast at hp1_eq ⊢; linarith [hp1_eq])
      · have hn : n₂₁ = n₂₂ := by dsimp [idx1, idx2] at heq; omega
        rw [hn]
        exact (miuraTwistLoc_eq_row_step ia na n₂₂ p (by
          dsimp [idx2] at hp1_eq; rw [hL2]; push_cast at hp1_eq ⊢; linarith [hp1_eq])).symm
      · exfalso; dsimp [idx1, idx2] at heq; omega
  have hcol : ∀ (ja : Fin 2) (na : ℤ),
      (p 1 - (na : ℝ) * miuraL2 b ψ ∈
        Set.Icc ((ja : ℝ) * miuraHy b ψ) (((ja : ℕ) + 1 : ℝ) * miuraHy b ψ)) →
      miuraTwistLoc a b φ ψ ja i₁ n₁₁ na p = miuraTwistLoc a b φ ψ ja i₂ n₁₂ na p := by
    intro ja na hy_ja
    have hz_ja := miuraZigzag_eq_of_Icc hb hψ₀ hψ₁ hy_ja
    have hx1 := hm1.2; have hx2 := hm2.2
    let k1 : ℤ := 2 * n₁₁ + (i₁.1 : ℤ)
    let k2 : ℤ := 2 * n₁₂ + (i₂.1 : ℤ)
    let xrel := p 0 - miuraZigzag b ψ (p 1)
    have hk1_lo : (k1 : ℝ) * miuraHx a φ ≤ xrel := by
      simp only [k1, xrel]; push_cast; rw [hL1] at hx1; fin_cases i₁ <;> linarith [hx1.1]
    have hk1_hi : xrel ≤ ((k1 : ℝ) + 1) * miuraHx a φ := by
      simp only [k1, xrel]; push_cast; rw [hL1] at hx1; fin_cases i₁ <;> linarith [hx1.2]
    have hk2_lo : (k2 : ℝ) * miuraHx a φ ≤ xrel := by
      simp only [k2, xrel]; push_cast; rw [hL1] at hx2; fin_cases i₂ <;> linarith [hx2.1]
    have hk2_hi : xrel ≤ ((k2 : ℝ) + 1) * miuraHx a φ := by
      simp only [k2, xrel]; push_cast; rw [hL1] at hx2; fin_cases i₂ <;> linarith [hx2.2]
    have hd1 : k1 ≤ k2 + 1 := by
      exact_mod_cast le_of_mul_le_mul_right (le_trans hk1_lo hk2_hi) hhx
    have hd2 : k2 ≤ k1 + 1 := by
      exact_mod_cast le_of_mul_le_mul_right (le_trans hk2_lo hk1_hi) hhx
    have hcases : k1 = k2 ∨ k2 = k1 + 1 ∨ k1 = k2 + 1 := by omega
    rcases hcases with heq | heq | heq
    · have hi : i₁ = i₂ := by
        ext
        have : (i₁.1 : ℤ) % 2 = (i₂.1 : ℤ) % 2 := by
          have := congrArg (· % 2) heq; dsimp [k1, k2] at this; omega
        fin_cases i₁ <;> fin_cases i₂ <;> simp_all
      have hn : n₁₁ = n₁₂ := by dsimp [k1, k2] at heq; rw [hi] at heq; omega
      rw [hi, hn]
    · have hce : (k2 : ℝ) = (k1 : ℝ) + 1 := by exact_mod_cast heq
      have hxr : xrel = ((k1 : ℝ) + 1) * miuraHx a φ :=
        le_antisymm hk1_hi (by rw [hce] at hk2_lo; exact hk2_lo)
      fin_cases i₁ <;> fin_cases i₂
      · exfalso; dsimp [k1, k2] at heq; omega
      · have hn : n₁₂ = n₁₁ := by dsimp [k1, k2] at heq; omega
        rw [hn]
        exact miuraTwistLoc_eq_col_step ja n₁₁ na p (by
          dsimp [k1, xrel] at hxr; rw [← hz_ja, hL1]; push_cast at hxr ⊢; linarith [hxr])
      · have hn : n₁₂ = n₁₁ + 1 := by dsimp [k1, k2] at heq; omega
        rw [hn]
        simpa [show (n₁₁ + 1 : ℤ) - 1 = n₁₁ by ring] using
          (miuraTwistLoc_eq_col_wrap ja (n₁₁ + 1) na p (by
            dsimp [k1, xrel] at hxr; rw [← hz_ja, hL1]; push_cast at hxr ⊢; linarith [hxr])).symm
      · exfalso; dsimp [k1, k2] at heq; omega
    · have hce : (k1 : ℝ) = (k2 : ℝ) + 1 := by exact_mod_cast heq
      have hxr : xrel = ((k2 : ℝ) + 1) * miuraHx a φ :=
        le_antisymm hk2_hi (by rw [hce] at hk1_lo; exact hk1_lo)
      fin_cases i₁ <;> fin_cases i₂
      · exfalso; dsimp [k1, k2] at heq; omega
      · have hn : n₁₁ = n₁₂ + 1 := by dsimp [k1, k2] at heq; omega
        rw [hn]
        simpa [show (n₁₂ + 1 : ℤ) - 1 = n₁₂ by ring] using
          miuraTwistLoc_eq_col_wrap ja (n₁₂ + 1) na p (by
            dsimp [k2, xrel] at hxr; rw [← hz_ja, hL1]; push_cast at hxr ⊢; linarith [hxr])
      · have hn : n₁₁ = n₁₂ := by dsimp [k1, k2] at heq; omega
        rw [hn]
        exact (miuraTwistLoc_eq_col_step ja n₁₂ na p (by
          dsimp [k2, xrel] at hxr; rw [← hz_ja, hL1]; push_cast at hxr ⊢; linarith [hxr])).symm
      · exfalso; dsimp [k1, k2] at heq; omega
  exact (hrow i₁ n₁₁).trans (hcol j₂ n₂₂ hm2.1)

private def miuraTwistCover (a b φ ψ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2) (p : ℝ²) :
    { q : Fin 2 × Fin 2 × ℤ × ℤ //
      ((miuraOriTiling a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁).shiftedStrip q.1 q.2.1 q.2.2.1
        q.2.2.2).mem p } :=
  let hcov := (miuraOriTiling a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁).covers p
  let h1 := Classical.choose_spec hcov
  let h2 := Classical.choose_spec h1
  let h3 := Classical.choose_spec h2
  ⟨(⟨(Classical.choose hcov).1, (Classical.choose hcov).2⟩,
    ⟨(Classical.choose h1).1, (Classical.choose h1).2⟩,
    Classical.choose h2, Classical.choose h3), Classical.choose_spec h3⟩

/-- Explicit global continuous, piecewise-`C²` twisting flexure displacement field `dx_b`
for the four-panel Miura-ori tessellation `miuraOriSurf a b φ ψ`, realizing effective
twisting curvature `(χ₁₁, χ₂₂, χ₁₂) = (0, 0, 1)`. -/
def miuraOriTwistingDisp (a b φ ψ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2) (p : ℝ²) : ℝ³ :=
  let c := miuraTwistCover a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁ p
  miuraTwistLoc a b φ ψ c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2 p

private lemma miuraOriTwistingDisp_eq_loc {a b φ ψ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2)
    (j i : Fin 2) (n₁ n₂ : ℤ) {p : ℝ²}
    (hp : ((miuraOriTiling a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁).shiftedStrip j i n₁ n₂).mem p) :
    miuraOriTwistingDisp a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁ p =
      miuraTwistLoc a b φ ψ j i n₁ n₂ p := by
  let c := miuraTwistCover a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁ p
  exact miuraTwistLoc_overlap ha hb hφ₀ hφ₁ hψ₀ hψ₁ c.2 hp

private lemma contDiff_miuraTwistLoc (a b φ ψ : ℝ) (j i : Fin 2) (n₁ n₂ : ℤ) :
    ContDiff ℝ 2 (miuraTwistLoc a b φ ψ j i n₁ n₂) := by
  have h0 : ContDiff ℝ 2 (fun p : ℝ² ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ 2 (fun p : ℝ² ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hwcorr : ContDiff ℝ 2 (miuraTwistWCorrLoc b ψ j n₂) := by
    by_cases hj : j.1 = 0
    · rw [show miuraTwistWCorrLoc b ψ j n₂ = fun p : ℝ² ↦
          miuraK ψ * (p 1 - (n₂ : ℝ) * miuraL2 b ψ) *
            (miuraHy b ψ - (p 1 - (n₂ : ℝ) * miuraL2 b ψ)) from funext fun p ↦ by
          simp [miuraTwistWCorrLoc, hj]]
      exact (contDiff_const.mul (h1.sub contDiff_const)).mul
        (contDiff_const.sub (h1.sub contDiff_const))
    · rw [show miuraTwistWCorrLoc b ψ j n₂ = fun p : ℝ² ↦
          miuraK ψ * (miuraL2 b ψ - (p 1 - (n₂ : ℝ) * miuraL2 b ψ)) *
            (miuraHy b ψ - (p 1 - (n₂ : ℝ) * miuraL2 b ψ)) from funext fun p ↦ by
          simp [miuraTwistWCorrLoc, hj]]
      exact (contDiff_const.mul (contDiff_const.sub (h1.sub contDiff_const))).mul
        (contDiff_const.sub (h1.sub contDiff_const))
  have hw : ContDiff ℝ 2 (fun p : ℝ² ↦ p 0 * p 1 + miuraTwistWCorrLoc b ψ j n₂ p) :=
    (h0.mul h1).add hwcorr
  have hu : ContDiff ℝ 2 (fun p : ℝ² ↦ -miuraAlpha φ i *
      (p 0 * p 1 + miuraTwistWCorrLoc b ψ j n₂ p) +
      miuraTwistC a b φ ψ j i n₁ n₂ * p 1 + miuraTwistA b φ ψ j i n₂) :=
    ((contDiff_const.mul hw).add (contDiff_const.mul h1)).add contDiff_const
  have hv : ContDiff ℝ 2 (fun p : ℝ² ↦ -miuraBeta φ ψ j i *
      (p 0 * p 1 + miuraTwistWCorrLoc b ψ j n₂ p) -
      miuraTwistC a b φ ψ j i n₁ n₂ * p 0 + miuraTwistB a b φ ψ i n₁) :=
    ((contDiff_const.mul hw).sub (contDiff_const.mul h0)).add contDiff_const
  have heq : miuraTwistLoc a b φ ψ j i n₁ n₂ = mkDisp _ _ _ :=
    funext fun p ↦ by rw [mkDisp_def]; rfl
  rw [heq]
  exact contDiff_mkDisp hu hv hw

private lemma isClosed_miuraTile {a b φ ψ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2) (j i : Fin 2) (n₁ n₂ : ℤ) :
    IsClosed { p : ℝ² |
      ((miuraOriTiling a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁).shiftedStrip j i n₁ n₂).mem p } := by
  have h0 : Continuous (fun p : ℝ² ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous (fun p : ℝ² ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hz : Continuous (fun p : ℝ² ↦ miuraZigzag b ψ (p 1)) :=
    (continuous_miuraZigzag b ψ).comp h1
  have heq : { p : ℝ² |
      ((miuraOriTiling a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁).shiftedStrip j i n₁ n₂).mem p } =
      { p : ℝ² | (j : ℝ) * miuraHy b ψ ≤ p 1 - (n₂ : ℝ) * miuraL2 b ψ } ∩
      { p : ℝ² | p 1 - (n₂ : ℝ) * miuraL2 b ψ ≤ ((j : ℕ) + 1 : ℝ) * miuraHy b ψ } ∩
      { p : ℝ² | (i : ℝ) * miuraHx a φ ≤ p 0 - (n₁ : ℝ) * miuraL1 a φ - miuraZigzag b ψ (p 1) } ∩
      { p : ℝ² | p 0 - (n₁ : ℝ) * miuraL1 a φ - miuraZigzag b ψ (p 1) ≤
        ((i : ℕ) + 1 : ℝ) * miuraHx a φ } := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff,
      mem_miuraOriTiling_iff ha hb hφ₀ hφ₁ hψ₀ hψ₁ j i n₁ n₂ p, Set.mem_Icc]
    tauto
  rw [heq]
  exact (((isClosed_le continuous_const (h1.sub continuous_const)).inter
    (isClosed_le (h1.sub continuous_const) continuous_const)).inter
    (isClosed_le continuous_const ((h0.sub continuous_const).sub hz))).inter
    (isClosed_le ((h0.sub continuous_const).sub hz) continuous_const)

/-- `miuraOriTwistingDisp` is continuous everywhere on `ℝ²`. -/
theorem continuous_miuraOriTwistingDisp {a b φ ψ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2) :
    Continuous (miuraOriTwistingDisp a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁) := by
  let T := miuraOriTiling a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁
  let dx := miuraOriTwistingDisp a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁
  have hL₁ : 0 < miuraL1 a φ := T.hL₁
  have hL₂ : 0 < miuraL2 b ψ := T.hL₂
  have hk : 0 < miuraK ψ := div_pos
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hψ₁⟩)
    (Real.sin_pos_of_pos_of_lt_pi hψ₀ (by linarith [Real.pi_pos]))
  rw [continuous_iff_continuousAt]
  intro p₀
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((|p₀ 1| + 1) / miuraL2 b ψ + 2)
  have hz_bnd : ∀ y : ℝ, |miuraZigzag b ψ y| ≤ miuraK ψ * miuraHy b ψ := fun y ↦ by
    rw [miuraZigzag, abs_mul, abs_mul, abs_of_nonneg hk.le, abs_of_nonneg hL₂.le]
    have hs0 := saw01_nonneg (y / miuraL2 b ψ)
    have hs1 := saw01_le_half (y / miuraL2 b ψ)
    rw [abs_of_nonneg hs0]
    have := mul_le_mul_of_nonneg_left hs1 (mul_pos hk hL₂).le
    rwa [show miuraK ψ * miuraL2 b ψ * (1 / 2) = miuraK ψ * miuraHy b ψ from by
      rw [show miuraL2 b ψ = 2 * miuraHy b ψ from rfl]; ring] at this
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((|p₀ 0| + 1 + miuraK ψ * miuraHy b ψ) / miuraL1 a φ + 2)
  let S : Finset (Fin 2 × Fin 2 × ℤ × ℤ) := Finset.univ ×ˢ Finset.univ ×ˢ
    (Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ)) ×ˢ (Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ))
  let K : (Fin 2 × Fin 2 × ℤ × ℤ) → Set ℝ² := fun q ↦
    { p : ℝ² | (T.shiftedStrip q.1 q.2.1 q.2.2.1 q.2.2.2).mem p }
  have hS_ne : S.Nonempty := ⟨(0, 0, 0, 0), by
    simp only [S, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
    exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩⟩
  have hcov_ball : ∀ p ∈ Metric.ball p₀ 1, ∃ q ∈ S, p ∈ K q := by
    intro p hp
    have hdist : dist p p₀ < 1 := Metric.mem_ball.mp hp
    have hp0_bnd : |p 0| < |p₀ 0| + 1 := by
      have h0 : |p 0 - p₀ 0| ≤ dist p p₀ := by
        rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - p₀) 0
      linarith [abs_sub_abs_le_abs_sub (p 0) (p₀ 0)]
    have hp1_bnd : |p 1| < |p₀ 1| + 1 := by
      have h1 : |p 1 - p₀ 1| ≤ dist p p₀ := by
        rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - p₀) 1
      linarith [abs_sub_abs_le_abs_sub (p 1) (p₀ 1)]
    obtain ⟨j, i, n₁, n₂, hmem⟩ := T.covers p
    have hm := (mem_miuraOriTiling_iff ha hb hφ₀ hφ₁ hψ₀ hψ₁ ⟨j.1, j.2⟩ ⟨i.1, i.2⟩ n₁ n₂ p).mp
      hmem
    have hL1' : miuraL1 a φ = 2 * miuraHx a φ := rfl
    have hL2' : miuraL2 b ψ = 2 * miuraHy b ψ := rfl
    have hhx : 0 < miuraHx a φ :=
      mul_pos ha (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₁⟩)
    have hhy : 0 < miuraHy b ψ :=
      mul_pos hb (Real.sin_pos_of_pos_of_lt_pi hψ₀ (by linarith [Real.pi_pos]))
    have hn₂_lo : -(N₂ : ℝ) ≤ (n₂ : ℝ) := by
      have h2 : p 1 ≤ ((n₂ : ℝ) + 1) * miuraL2 b ψ := by
        have := hm.1.2; fin_cases j <;> simp at this <;> linarith [hhy, hL2']
      have hneg : -((|p₀ 1| + 1) / miuraL2 b ψ + 1) < (n₂ : ℝ) := by
        rw [show -((|p₀ 1| + 1) / miuraL2 b ψ + 1) =
            -(|p₀ 1| + 1 + miuraL2 b ψ) / miuraL2 b ψ from by field_simp [hL₂.ne']]
        exact (div_lt_iff₀ hL₂).mpr (by linarith [neg_lt_of_abs_lt hp1_bnd])
      linarith
    have hn₂_hi : (n₂ : ℝ) ≤ (N₂ : ℝ) := by
      have h1 : (n₂ : ℝ) * miuraL2 b ψ ≤ p 1 := by
        have := hm.1.1; fin_cases j <;> simp at this <;> linarith [hhy]
      have : (n₂ : ℝ) < (|p₀ 1| + 1) / miuraL2 b ψ := by
        rw [lt_div_iff₀ hL₂]; linarith [lt_of_abs_lt hp1_bnd]
      linarith
    have hn₁_lo : -(N₁ : ℝ) ≤ (n₁ : ℝ) := by
      have h2 : p 0 - miuraZigzag b ψ (p 1) ≤ ((n₁ : ℝ) + 1) * miuraL1 a φ := by
        have := hm.2.2; fin_cases i <;> simp at this <;> linarith [hhx, hL1']
      have hneg : -((|p₀ 0| + 1 + miuraK ψ * miuraHy b ψ) / miuraL1 a φ + 1) < (n₁ : ℝ) := by
        rw [show -((|p₀ 0| + 1 + miuraK ψ * miuraHy b ψ) / miuraL1 a φ + 1) =
            -(|p₀ 0| + 1 + miuraK ψ * miuraHy b ψ + miuraL1 a φ) / miuraL1 a φ from by
          field_simp [hL₁.ne']]
        have := neg_lt_of_abs_lt hp0_bnd
        have := (abs_le.mp (hz_bnd (p 1))).2
        exact (div_lt_iff₀ hL₁).mpr (by linarith)
      linarith
    have hn₁_hi : (n₁ : ℝ) ≤ (N₁ : ℝ) := by
      have h1 : (n₁ : ℝ) * miuraL1 a φ ≤ p 0 - miuraZigzag b ψ (p 1) := by
        have := hm.2.1; fin_cases i <;> simp at this <;> linarith [hhx]
      have : (n₁ : ℝ) < (|p₀ 0| + 1 + miuraK ψ * miuraHy b ψ) / miuraL1 a φ := by
        rw [lt_div_iff₀ hL₁]
        have := lt_of_abs_lt hp0_bnd
        linarith [abs_le.mp (hz_bnd (p 1))]
      linarith
    refine ⟨(⟨j.1, j.2⟩, ⟨i.1, i.2⟩, n₁, n₂), ?_, hmem⟩
    simp only [S, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
    exact ⟨⟨by exact_mod_cast hn₁_lo, by exact_mod_cast hn₁_hi⟩,
      by exact_mod_cast hn₂_lo, by exact_mod_cast hn₂_hi⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hδ_q : ∀ q ∈ S, ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ Metric.ball p₀ δ, p ∈ K q → dist (dx p) (dx p₀) < ε := by
    intro q _
    by_cases hmem : p₀ ∈ K q
    · have hc := (contDiff_miuraTwistLoc a b φ ψ q.1 q.2.1 q.2.2.1 q.2.2.2).continuous.continuousAt
        (x := p₀)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hc ε hε
      refine ⟨δ, hδ_pos, fun p hp hpk ↦ ?_⟩
      have hp_eq := miuraOriTwistingDisp_eq_loc ha hb hφ₀ hφ₁ hψ₀ hψ₁ q.1 q.2.1 q.2.2.1 q.2.2.2
        hpk
      have hp₀_eq := miuraOriTwistingDisp_eq_loc ha hb hφ₀ hφ₁ hψ₀ hψ₁ q.1 q.2.1 q.2.2.1
        q.2.2.2 hmem
      rw [show dx p = _ from hp_eq, show dx p₀ = _ from hp₀_eq]
      exact hδ hp
    · have hclosed := isClosed_miuraTile ha hb hφ₀ hφ₁ hψ₀ hψ₁ q.1 q.2.1 q.2.2.1 q.2.2.2
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl p₀ hmem
      exact ⟨δ, hδ_pos, fun p hp hpk ↦ absurd hpk (hδ hp)⟩
  choose δf hδf using hδ_q
  let δ : ℝ := min 1 (S.inf' hS_ne fun q ↦ if hq : q ∈ S then δf q hq else 1)
  have hδ_pos : 0 < δ := by
    refine lt_min zero_lt_one ?_
    rw [Finset.lt_inf'_iff]; intro q hq; simp only [hq, ↓reduceDIte]; exact (hδf q hq).1
  refine ⟨δ, hδ_pos, fun {p} hp ↦ ?_⟩
  obtain ⟨q, hqS, hpKq⟩ := hcov_ball p (Metric.ball_subset_ball (min_le_left _ _) hp)
  have hδq : δ ≤ δf q hqS := by
    have hle := Finset.inf'_le (fun r ↦ if hr : r ∈ S then δf r hr else 1) hqS
    simp only [hqS, ↓reduceDIte] at hle; exact le_trans (min_le_right _ _) hle
  exact (hδf q hqS).2 p (Metric.ball_subset_ball hδq hp) hpKq

private lemma hasDerivAt_slice_x {g : ℝ² → ℝ} {p : ℝ²} (hg : DifferentiableAt ℝ g p) :
    HasDerivAt (fun t : ℝ ↦ g (pt t (p 1))) (partialX g p) (p 0) := by
  have h := slice_pt_x_hasDerivAt_at (by rwa [pt_eta] : DifferentiableAt ℝ g (pt (p 0) (p 1)))
  rwa [pt_eta] at h

private lemma hasDerivAt_slice_y {g : ℝ² → ℝ} {p : ℝ²} (hg : DifferentiableAt ℝ g p) :
    HasDerivAt (fun t : ℝ ↦ g (pt (p 0) t)) (partialY g p) (p 1) := by
  have h := slice_pt_y_hasDerivAt_at (by rwa [pt_eta] : DifferentiableAt ℝ g (pt (p 0) (p 1)))
  rwa [pt_eta] at h

private lemma partialX_of_slice {g : ℝ² → ℝ} {p : ℝ²} {d : ℝ} (hg : DifferentiableAt ℝ g p)
    (hd : HasDerivAt (fun t : ℝ ↦ g (pt t (p 1))) d (p 0)) : partialX g p = d :=
  (hasDerivAt_slice_x hg).unique hd

private lemma partialY_of_slice {g : ℝ² → ℝ} {p : ℝ²} {d : ℝ} (hg : DifferentiableAt ℝ g p)
    (hd : HasDerivAt (fun t : ℝ ↦ g (pt (p 0) t)) d (p 1)) : partialY g p = d :=
  (hasDerivAt_slice_y hg).unique hd

private lemma infStrain_miuraTwistLoc {a b φ ψ : ℝ}
    (j i : Fin 2) (n₁ n₂ : ℤ) (p : ℝ²) :
    infStrain11 (miuraSurfLoc a b φ ψ j i n₁ n₂) (miuraTwistLoc a b φ ψ j i n₁ n₂) p = 0 ∧
      infStrain22 (miuraSurfLoc a b φ ψ j i n₁ n₂) (miuraTwistLoc a b φ ψ j i n₁ n₂) p = 0 ∧
      infStrain12 (miuraSurfLoc a b φ ψ j i n₁ n₂) (miuraTwistLoc a b φ ψ j i n₁ n₂) p = 0 := by
  let fLoc := miuraSurfLoc a b φ ψ j i n₁ n₂
  let dxLoc := miuraTwistLoc a b φ ψ j i n₁ n₂
  have hf_diff : DifferentiableAt ℝ fLoc p :=
    ((contDiff_miuraSurfLoc a b φ ψ j i n₁ n₂).differentiable two_ne_zero p)
  have hdx_diff : DifferentiableAt ℝ dxLoc p :=
    ((contDiff_miuraTwistLoc a b φ ψ j i n₁ n₂).differentiable two_ne_zero p)
  have hw_diff := differentiableAt_dispW hdx_diff
  have hu_diff := differentiableAt_dispU hdx_diff
  have hv_diff := differentiableAt_dispV hdx_diff
  let α := miuraAlpha φ i
  let β := miuraBeta φ ψ j i
  let c := miuraTwistC a b φ ψ j i n₁ n₂
  have hfx : partialX fLoc p = α := by
    refine partialX_of_slice hf_diff ?_
    have hfn : (fun t : ℝ ↦ fLoc (pt t (p 1))) = fun t ↦ α * t + (fLoc (pt 0 (p 1))) := by
      funext t; fin_cases j <;> fin_cases i <;> simp [fLoc, miuraSurfLoc, α, miuraAlpha] <;> ring
    rw [hfn]
    simpa using ((hasDerivAt_id' (p 0)).const_mul α).add_const (fLoc (pt 0 (p 1)))
  have hfy : partialY fLoc p = β := by
    refine partialY_of_slice hf_diff ?_
    have hfn : (fun t : ℝ ↦ fLoc (pt (p 0) t)) = fun t ↦ β * t + (fLoc (pt (p 0) 0)) := by
      funext t; fin_cases j <;> fin_cases i <;> simp [fLoc, miuraSurfLoc, β, miuraBeta] <;> ring
    rw [hfn]
    simpa using ((hasDerivAt_id' (p 1)).const_mul β).add_const (fLoc (pt (p 0) 0))
  have hux : partialX (dispU dxLoc) p = -α * partialX (dispW dxLoc) p := by
    have hfn : dispU dxLoc = fun q ↦ -α * dispW dxLoc q + c * q 1 + miuraTwistA b φ ψ j i n₂ := by
      funext q; simp [dxLoc, miuraTwistLoc, dispU_def, dispW_def, α, c]
    refine partialX_of_slice hu_diff ?_; rw [hfn]
    simpa using (((hasDerivAt_slice_x hw_diff).const_mul (-α)).add_const (c * p 1)).add_const
      (miuraTwistA b φ ψ j i n₂)
  have huy : partialY (dispU dxLoc) p = -α * partialY (dispW dxLoc) p + c := by
    have hfn : dispU dxLoc = fun q ↦ -α * dispW dxLoc q + c * q 1 + miuraTwistA b φ ψ j i n₂ := by
      funext q; simp [dxLoc, miuraTwistLoc, dispU_def, dispW_def, α, c]
    refine partialY_of_slice hu_diff ?_; rw [hfn]
    have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c (p 1) := by
      simpa using (hasDerivAt_id' (p 1)).const_mul c
    simpa using (((hasDerivAt_slice_y hw_diff).const_mul (-α)).add hlin).add_const
      (miuraTwistA b φ ψ j i n₂)
  have hvx : partialX (dispV dxLoc) p = -β * partialX (dispW dxLoc) p - c := by
    have hfn : dispV dxLoc = fun q ↦ -β * dispW dxLoc q - c * q 0 + miuraTwistB a b φ ψ i n₁ := by
      funext q; simp [dxLoc, miuraTwistLoc, dispV_def, dispW_def, β, c]
    refine partialX_of_slice hv_diff ?_; rw [hfn]
    have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c (p 0) := by
      simpa using (hasDerivAt_id' (p 0)).const_mul c
    simpa using (((hasDerivAt_slice_x hw_diff).const_mul (-β)).sub hlin).add_const
      (miuraTwistB a b φ ψ i n₁)
  have hvy : partialY (dispV dxLoc) p = -β * partialY (dispW dxLoc) p := by
    have hfn : dispV dxLoc = fun q ↦ -β * dispW dxLoc q - c * q 0 + miuraTwistB a b φ ψ i n₁ := by
      funext q; simp [dxLoc, miuraTwistLoc, dispV_def, dispW_def, β, c]
    refine partialY_of_slice hv_diff ?_; rw [hfn]
    simpa using (((hasDerivAt_slice_y hw_diff).const_mul (-β)).sub_const (c * p 0)).add_const
      (miuraTwistB a b φ ψ i n₁)
  rw [infStrain11_eq_partials hf_diff hdx_diff, infStrain22_eq_partials hf_diff hdx_diff,
    infStrain12_eq_partials hf_diff hdx_diff, hfx, hfy, hux, huy, hvx, hvy]
  exact ⟨by ring, by ring, by ring⟩

/-- `miuraOriTwistingDisp` is a piecewise-`C²` effective flexure mode of `miuraOriSurf` with
curvatures `(χ₁₁, χ₂₂, χ₁₂) = (0, 0, 1)`. -/
theorem isPiecewiseC2FlexureMode_miuraOriTwistingDisp {a b φ ψ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2) :
    IsPiecewiseC2FlexureMode (miuraOriTiling a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁)
      (miuraOriSurf a b φ ψ)
      (miuraOriTwistingDisp a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁) 0 0 1 := by
  let T := miuraOriTiling a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁
  let f := miuraOriSurf a b φ ψ
  let dx_b := miuraOriTwistingDisp a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁
  have hiso : IsPiecewiseC2Isometric T f dx_b := by
    rw [isPiecewiseC2Isometric_iff]
    refine ⟨continuous_miuraOriTwistingDisp ha hb hφ₀ hφ₁ hψ₀ hψ₁, fun j i n₁ n₂ ↦ ?_⟩
    refine ⟨Set.univ, miuraSurfLoc a b φ ψ j i n₁ n₂, miuraTwistLoc a b φ ψ j i n₁ n₂,
      isOpen_univ, Set.subset_univ _,
      (contDiff_miuraSurfLoc a b φ ψ j i n₁ n₂).contDiffOn,
      (contDiff_miuraTwistLoc a b φ ψ j i n₁ n₂).contDiffOn,
      fun p hp ↦ ⟨miuraOriSurf_eq_loc ha hb hφ₀ hφ₁ hψ₀ hψ₁ j i n₁ n₂ hp,
        miuraOriTwistingDisp_eq_loc ha hb hφ₀ hφ₁ hψ₀ hψ₁ j i n₁ n₂ hp⟩,
      fun p _ ↦ infStrain_miuraTwistLoc j i n₁ n₂ p⟩
  have hcurv : HasEffectiveCurvature (miuraL1 a φ) (miuraL2 b ψ) dx_b 0 0 1 := by
    rw [hasEffectiveCurvature_iff]
    have hw_eq : ∀ p : ℝ²,
        dispW dx_b p - quadraticDisplacement 0 0 1 p = miuraQuadCorr b ψ (p 1) := by
      intro p
      let c := miuraTwistCover a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁ p
      have hc := (mem_miuraOriTiling_iff ha hb hφ₀ hφ₁ hψ₀ hψ₁
        c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2 p).mp c.2
      have hw : dispW dx_b p = p 0 * p 1 + miuraTwistWCorrLoc b ψ c.1.1 c.1.2.2.2 p := by
        rw [dispW_def]; rfl
      have hq : quadraticDisplacement 0 0 1 p = p 0 * p 1 := by rw [quadraticDisplacement_def]; ring
      have hcorr : miuraTwistWCorrLoc b ψ c.1.1 c.1.2.2.2 p = miuraQuadCorr b ψ (p 1) := by
        have hy := hc.1
        generalize hj : c.1.1 = j at hy ⊢
        fin_cases j
        · simp only [Nat.cast_zero, zero_mul, zero_add, one_mul, Set.mem_Icc] at hy
          simp only [miuraTwistWCorrLoc, ↓reduceIte]
          exact (miuraQuadCorr_eq_row0 hb hψ₀ hψ₁ (by linarith [hy.1]) (by linarith [hy.2])).symm
        · simp only [Nat.cast_one, one_mul, Set.mem_Icc] at hy
          have hL2 : miuraL2 b ψ = 2 * miuraHy b ψ := rfl
          simp only [miuraTwistWCorrLoc, one_ne_zero, ↓reduceIte]
          exact (miuraQuadCorr_eq_row1 hb hψ₀ hψ₁ (by linarith [hy.1])
            (by linarith [hy.2, hL2])).symm
      rw [hw, hq, hcorr]; ring
    simp_rw [hw_eq]
    have hL₂_ne : miuraL2 b ψ ≠ 0 := T.hL₂.ne'
    rw [isDoublyPeriodic_iff]
    refine ⟨fun p ↦ by simp, fun p ↦ by simp [miuraQuadCorr_add_L2 hL₂_ne]⟩
  rw [isPiecewiseC2FlexureMode_iff]
  exact ⟨hiso, hcurv, Or.inr (Or.inr one_ne_zero)⟩

/-! ### 4. Rigid-Folding Membrane Mode and Theorem 1 Application -/

/-- Explicit continuous, piecewise-`C²` rigid-folding membrane deflection `dx_m` of `miuraOriSurf`
corresponding to angular rates `(φ', ψ')`. -/
@[nolint defsWithUnderscore] def miuraOriMembraneDisp (a b φ ψ φ' ψ' : ℝ) (p : ℝ²) : ℝ³ :=
  WithLp.toLp 2
    ![-miuraS φ * φ' * p 0 + 2 * miuraS φ * φ' * miuraZigzag b ψ (p 1),
      miuraK ψ * ψ' * p 1,
      (φ' / miuraS φ) * miuraOriSurf a b φ ψ p]

/-- Local `C^∞` affine formula for `miuraOriMembraneDisp` on tile `(j, i, n₁, n₂)`. -/
def miuraMemLoc (a b φ ψ φ' ψ' : ℝ) (j i : Fin 2) (n₁ n₂ : ℤ) (p : ℝ²) : ℝ³ :=
  let L₂ := miuraL2 b ψ
  let s := miuraS φ
  let k := miuraK ψ
  let ζ := if j.1 = 0 then k * (p 1 - (n₂ : ℝ) * L₂) else k * (L₂ - (p 1 - (n₂ : ℝ) * L₂))
  WithLp.toLp 2
    ![-s * φ' * p 0 + 2 * s * φ' * ζ,
      k * ψ' * p 1,
      (φ' / s) * miuraSurfLoc a b φ ψ j i n₁ n₂ p]

/-- `miuraOriMembraneDisp` is continuous everywhere on `ℝ²`. -/
theorem continuous_miuraOriMembraneDisp (a b φ ψ φ' ψ' : ℝ) :
    Continuous (miuraOriMembraneDisp a b φ ψ φ' ψ') := by
  let u : ℝ² → ℝ := fun p ↦ -miuraS φ * φ' * p 0 + 2 * miuraS φ * φ' * miuraZigzag b ψ (p 1)
  let v : ℝ² → ℝ := fun p ↦ miuraK ψ * ψ' * p 1
  let w : ℝ² → ℝ := fun p ↦ (φ' / miuraS φ) * miuraOriSurf a b φ ψ p
  have h0 : Continuous (fun p : ℝ² ↦ p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous (fun p : ℝ² ↦ p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hu : Continuous u :=
    (continuous_const.mul h0).add (continuous_const.mul ((continuous_miuraZigzag b ψ).comp h1))
  have hv : Continuous v := continuous_const.mul h1
  have hw : Continuous w := continuous_const.mul (continuous_miuraOriSurf a b φ ψ)
  have hsum : Continuous (fun p : ℝ² ↦
      u p • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      v p • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      w p • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) :=
    ((hu.smul continuous_const).add (hv.smul continuous_const)).add (hw.smul continuous_const)
  have heq : miuraOriMembraneDisp a b φ ψ φ' ψ' = fun p : ℝ² ↦
      u p • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      v p • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      w p • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    funext p; ext k; fin_cases k <;> simp [miuraOriMembraneDisp, u, v, w]
  rwa [heq]

private lemma miuraOriMembraneDisp_eq_loc {a b φ ψ φ' ψ' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2)
    (j i : Fin 2) (n₁ n₂ : ℤ) {p : ℝ²}
    (hp : ((miuraOriTiling a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁).shiftedStrip j i n₁ n₂).mem p) :
    miuraOriMembraneDisp a b φ ψ φ' ψ' p = miuraMemLoc a b φ ψ φ' ψ' j i n₁ n₂ p := by
  have hm := (mem_miuraOriTiling_iff ha hb hφ₀ hφ₁ hψ₀ hψ₁ j i n₁ n₂ p).mp hp
  have hz := miuraZigzag_eq_of_Icc hb hψ₀ hψ₁ hm.1
  have hf := miuraOriSurf_eq_loc ha hb hφ₀ hφ₁ hψ₀ hψ₁ j i n₁ n₂ hp
  simp only [miuraOriMembraneDisp, miuraMemLoc, hz, hf]

private lemma contDiff_miuraMemLoc (a b φ ψ φ' ψ' : ℝ) (j i : Fin 2) (n₁ n₂ : ℤ) :
    ContDiff ℝ 2 (miuraMemLoc a b φ ψ φ' ψ' j i n₁ n₂) := by
  have h0 : ContDiff ℝ 2 (fun p : ℝ² ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ 2 (fun p : ℝ² ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hζ : ContDiff ℝ 2 (fun p : ℝ² ↦
      if j.1 = 0 then miuraK ψ * (p 1 - (n₂ : ℝ) * miuraL2 b ψ)
      else miuraK ψ * (miuraL2 b ψ - (p 1 - (n₂ : ℝ) * miuraL2 b ψ))) := by
    by_cases hj : j.1 = 0 <;> simp only [hj, ↓reduceIte]
    · exact contDiff_const.mul (h1.sub contDiff_const)
    · exact contDiff_const.mul (contDiff_const.sub (h1.sub contDiff_const))
  have hu : ContDiff ℝ 2 (fun p : ℝ² ↦ -miuraS φ * φ' * p 0 + 2 * miuraS φ * φ' *
      if j.1 = 0 then miuraK ψ * (p 1 - (n₂ : ℝ) * miuraL2 b ψ)
      else miuraK ψ * (miuraL2 b ψ - (p 1 - (n₂ : ℝ) * miuraL2 b ψ))) :=
    (contDiff_const.mul h0).add (contDiff_const.mul hζ)
  have hv : ContDiff ℝ 2 (fun p : ℝ² ↦ miuraK ψ * ψ' * p 1) := contDiff_const.mul h1
  have hw : ContDiff ℝ 2 (fun p : ℝ² ↦ (φ' / miuraS φ) * miuraSurfLoc a b φ ψ j i n₁ n₂ p) :=
    contDiff_const.mul (contDiff_miuraSurfLoc a b φ ψ j i n₁ n₂)
  have heq : miuraMemLoc a b φ ψ φ' ψ' j i n₁ n₂ = mkDisp _ _ _ :=
    funext fun p ↦ by rw [mkDisp_def]; rfl
  rw [heq]
  exact contDiff_mkDisp hu hv hw

private lemma infStrain_miuraMemLoc {a b φ ψ φ' ψ' : ℝ}
    (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2)
    (hrel : -Real.sin φ * Real.cos ψ * φ' - Real.cos φ * Real.sin ψ * ψ' = 0)
    (j i : Fin 2) (n₁ n₂ : ℤ) (p : ℝ²) :
    infStrain11 (miuraSurfLoc a b φ ψ j i n₁ n₂) (miuraMemLoc a b φ ψ φ' ψ' j i n₁ n₂) p = 0 ∧
      infStrain22 (miuraSurfLoc a b φ ψ j i n₁ n₂)
        (miuraMemLoc a b φ ψ φ' ψ' j i n₁ n₂) p = 0 ∧
      infStrain12 (miuraSurfLoc a b φ ψ j i n₁ n₂)
        (miuraMemLoc a b φ ψ φ' ψ' j i n₁ n₂) p = 0 := by
  have hcφ : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₁⟩).ne'
  have hsφ : Real.sin φ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])).ne'
  have hsψ : Real.sin ψ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hψ₀ (by linarith [Real.pi_pos])).ne'
  have hs_ne : miuraS φ ≠ 0 := by rw [miuraS, Real.tan_eq_sin_div_cos]; exact div_ne_zero hsφ hcφ
  have hψ'_rel : ψ' = -miuraS φ * miuraK ψ * φ' := by
    rw [miuraS, miuraK, Real.tan_eq_sin_div_cos]
    have h1 : Real.cos φ * Real.sin ψ * ψ' = -Real.sin φ * Real.cos ψ * φ' := by linarith
    field_simp [hcφ, hsψ]; linarith
  let fLoc := miuraSurfLoc a b φ ψ j i n₁ n₂
  let dxLoc := miuraMemLoc a b φ ψ φ' ψ' j i n₁ n₂
  have hf_diff : DifferentiableAt ℝ fLoc p :=
    ((contDiff_miuraSurfLoc a b φ ψ j i n₁ n₂).differentiable two_ne_zero p)
  have hdx_diff : DifferentiableAt ℝ dxLoc p :=
    ((contDiff_miuraMemLoc a b φ ψ φ' ψ' j i n₁ n₂).differentiable two_ne_zero p)
  have hu_diff := differentiableAt_dispU hdx_diff
  have hv_diff := differentiableAt_dispV hdx_diff
  have hw_diff := differentiableAt_dispW hdx_diff
  let α := miuraAlpha φ i
  let β := miuraBeta φ ψ j i
  have hfx : partialX fLoc p = α := by
    refine partialX_of_slice hf_diff ?_
    have hfn : (fun t : ℝ ↦ fLoc (pt t (p 1))) = fun t ↦ α * t + (fLoc (pt 0 (p 1))) := by
      funext t; fin_cases j <;> fin_cases i <;> simp [fLoc, miuraSurfLoc, α, miuraAlpha] <;> ring
    rw [hfn]
    simpa using ((hasDerivAt_id' (p 0)).const_mul α).add_const (fLoc (pt 0 (p 1)))
  have hfy : partialY fLoc p = β := by
    refine partialY_of_slice hf_diff ?_
    have hfn : (fun t : ℝ ↦ fLoc (pt (p 0) t)) = fun t ↦ β * t + (fLoc (pt (p 0) 0)) := by
      funext t; fin_cases j <;> fin_cases i <;> simp [fLoc, miuraSurfLoc, β, miuraBeta] <;> ring
    rw [hfn]
    simpa using ((hasDerivAt_id' (p 1)).const_mul β).add_const (fLoc (pt (p 0) 0))
  have hwx : partialX (dispW dxLoc) p = (φ' / miuraS φ) * α := by
    refine partialX_of_slice hw_diff ?_
    rw [show (fun t : ℝ ↦ dispW dxLoc (pt t (p 1))) =
        fun t ↦ (φ' / miuraS φ) * (fLoc (pt t (p 1))) from
      funext fun t ↦ by simp [dxLoc, miuraMemLoc, dispW_def, fLoc]]
    have hfx' := hasDerivAt_slice_x hf_diff; rw [hfx] at hfx'
    exact hfx'.const_mul (φ' / miuraS φ)
  have hwy : partialY (dispW dxLoc) p = (φ' / miuraS φ) * β := by
    refine partialY_of_slice hw_diff ?_
    rw [show (fun t : ℝ ↦ dispW dxLoc (pt (p 0) t)) =
        fun t ↦ (φ' / miuraS φ) * (fLoc (pt (p 0) t)) from
      funext fun t ↦ by simp [dxLoc, miuraMemLoc, dispW_def, fLoc]]
    have hfy' := hasDerivAt_slice_y hf_diff; rw [hfy] at hfy'
    exact hfy'.const_mul (φ' / miuraS φ)
  have hux : partialX (dispU dxLoc) p = -miuraS φ * φ' := by
    refine partialX_of_slice hu_diff ?_
    rw [show (fun t : ℝ ↦ dispU dxLoc (pt t (p 1))) =
        fun t ↦ (-miuraS φ * φ') * t + (dispU dxLoc (pt 0 (p 1))) from
      funext fun t ↦ by simp [dxLoc, miuraMemLoc, dispU_def]]
    simpa using ((hasDerivAt_id' (p 0)).const_mul (-miuraS φ * φ')).add_const
      (dispU dxLoc (pt 0 (p 1)))
  have huy : partialY (dispU dxLoc) p =
      if j.1 = 0 then 2 * miuraS φ * miuraK ψ * φ' else -2 * miuraS φ * miuraK ψ * φ' := by
    refine partialY_of_slice hu_diff ?_
    fin_cases j
    · rw [show (fun t : ℝ ↦ dispU dxLoc (pt (p 0) t)) =
          fun t ↦ (2 * miuraS φ * miuraK ψ * φ') * t + (dispU dxLoc (pt (p 0) 0)) from
        funext fun t ↦ by simp [dxLoc, miuraMemLoc, dispU_def]; ring]
      simpa using ((hasDerivAt_id' (p 1)).const_mul (2 * miuraS φ * miuraK ψ * φ')).add_const
        (dispU dxLoc (pt (p 0) 0))
    · rw [show (fun t : ℝ ↦ dispU dxLoc (pt (p 0) t)) =
          fun t ↦ (-2 * miuraS φ * miuraK ψ * φ') * t + (dispU dxLoc (pt (p 0) 0)) from
        funext fun t ↦ by simp [dxLoc, miuraMemLoc, dispU_def]; ring]
      simpa using ((hasDerivAt_id' (p 1)).const_mul (-2 * miuraS φ * miuraK ψ * φ')).add_const
        (dispU dxLoc (pt (p 0) 0))
  have hvx : partialX (dispV dxLoc) p = 0 := by
    refine partialX_of_slice hv_diff ?_
    rw [show (fun t : ℝ ↦ dispV dxLoc (pt t (p 1))) = fun _ ↦ miuraK ψ * ψ' * p 1 from
      funext fun t ↦ by simp [dxLoc, miuraMemLoc, dispV_def]]
    exact hasDerivAt_const (p 0) _
  have hvy : partialY (dispV dxLoc) p = miuraK ψ * ψ' := by
    refine partialY_of_slice hv_diff ?_
    rw [show (fun t : ℝ ↦ dispV dxLoc (pt (p 0) t)) = fun t ↦ (miuraK ψ * ψ') * t from
      funext fun t ↦ by simp [dxLoc, miuraMemLoc, dispV_def]]
    simpa using (hasDerivAt_id' (p 1)).const_mul (miuraK ψ * ψ')
  rw [infStrain11_eq_partials hf_diff hdx_diff, infStrain22_eq_partials hf_diff hdx_diff,
    infStrain12_eq_partials hf_diff hdx_diff, hfx, hfy, hux, huy, hvx, hvy, hwx, hwy, hψ'_rel]
  fin_cases j <;> fin_cases i <;>
    simp only [α, β, miuraAlpha, miuraBeta, ↓reduceIte, one_ne_zero] <;>
    refine ⟨?_, ?_, ?_⟩ <;> field_simp [hs_ne] <;> ring

/-- Under the rigid-folding derivative constraint `-sin φ * cos ψ * φ' - cos φ * sin ψ * ψ' = 0`,
`miuraOriMembraneDisp` is a piecewise-`C²` infinitesimal isometric deflection of `miuraOriSurf`
with doubly periodic vertical component `dispW`. -/
theorem isPiecewiseC2Isometric_miuraOriMembraneDisp {a b φ ψ φ' ψ' : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2)
    (hrel : -Real.sin φ * Real.cos ψ * φ' - Real.cos φ * Real.sin ψ * ψ' = 0) :
    IsPiecewiseC2Isometric (miuraOriTiling a b φ ψ ha hb hφ₀ hφ₁ hψ₀ hψ₁)
        (miuraOriSurf a b φ ψ) (miuraOriMembraneDisp a b φ ψ φ' ψ') ∧
      IsDoublyPeriodic (miuraL1 a φ) (miuraL2 b ψ)
        (dispW (miuraOriMembraneDisp a b φ ψ φ' ψ')) := by
  rw [isPiecewiseC2Isometric_iff]
  refine ⟨⟨continuous_miuraOriMembraneDisp a b φ ψ φ' ψ', fun j i n₁ n₂ ↦ ?_⟩, ?_⟩
  · refine ⟨Set.univ, miuraSurfLoc a b φ ψ j i n₁ n₂, miuraMemLoc a b φ ψ φ' ψ' j i n₁ n₂,
      isOpen_univ, Set.subset_univ _,
      (contDiff_miuraSurfLoc a b φ ψ j i n₁ n₂).contDiffOn,
      (contDiff_miuraMemLoc a b φ ψ φ' ψ' j i n₁ n₂).contDiffOn,
      fun p hp ↦ ⟨miuraOriSurf_eq_loc ha hb hφ₀ hφ₁ hψ₀ hψ₁ j i n₁ n₂ hp,
        miuraOriMembraneDisp_eq_loc ha hb hφ₀ hφ₁ hψ₀ hψ₁ j i n₁ n₂ hp⟩,
      fun p _ ↦ infStrain_miuraMemLoc hφ₀ hφ₁ hψ₀ hψ₁ hrel j i n₁ n₂ p⟩
  · have hper := isDoublyPeriodic_miuraOriSurf ha hb hφ₀ hφ₁ hψ₀ hψ₁
    rw [isDoublyPeriodic_iff]
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩ <;>
      simp [dispW_def, miuraOriMembraneDisp, hper.shift_x p, hper.shift_y p]

/-- Effective strains of `miuraOriMembraneDisp` match `rigidStrain11`, `rigidStrain22`, and
`rigidStrain12` along any differentiable folding trajectory. -/
theorem miuraOriMembraneDisp_effectiveStrains {a b : ℝ} {φ ψ : ℝ → ℝ}
    {φ' ψ' t₀ : ℝ} {p₁' p₂' : ℝ³}
    (ha : 0 < a) (hb : 0 < b)
    (hφ₀ : 0 < φ t₀) (hφ₁ : φ t₀ < Real.pi / 2)
    (hψ₀ : 0 < ψ t₀) (hψ₁ : ψ t₀ < Real.pi / 2)
    (hφ : HasDerivAt φ φ' t₀) (hψ : HasDerivAt ψ ψ' t₀)
    (hp₁' : HasDerivAt (fun t ↦ periodVec1 a (φ t)) p₁' t₀)
    (hp₂' : HasDerivAt (fun t ↦ periodVec2 b (ψ t)) p₂' t₀) :
    let f := miuraOriSurf a b (φ t₀) (ψ t₀)
    let dx_m := miuraOriMembraneDisp a b (φ t₀) (ψ t₀) φ' ψ'
    let L₁ := miuraL1 a (φ t₀)
    let L₂ := miuraL2 b (ψ t₀)
    let p₁ := periodVec1 a (φ t₀)
    let p₂ := periodVec2 b (ψ t₀)
    effectiveStrain11 f dx_m L₁ = rigidStrain11 p₁ p₁' ∧
      effectiveStrain22 f dx_m L₂ = rigidStrain22 p₂ p₂' ∧
      effectiveStrain12 f dx_m L₁ L₂ = rigidStrain12 p₁ p₂ p₁' p₂' := by
  have hper := isDoublyPeriodic_miuraOriSurf ha hb hφ₀ hφ₁ hψ₀ hψ₁
  have hcφ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₁⟩
  have hsψ := Real.sin_pos_of_pos_of_lt_pi hψ₀ (by linarith [Real.pi_pos])
  have hL₁_pos : 0 < miuraL1 a (φ t₀) := mul_pos two_pos (mul_pos ha hcφ)
  have hL₂_pos : 0 < miuraL2 b (ψ t₀) := mul_pos two_pos (mul_pos hb hsψ)
  have hp₁'_eq : p₁' = WithLp.toLp 2 ![-2 * a * Real.sin (φ t₀) * φ', 0, 0] :=
    hp₁'.unique (hasDerivAt_periodVec1 a hφ)
  have hp₂'_eq : p₂' = WithLp.toLp 2 ![0, 2 * b * Real.cos (ψ t₀) * ψ', 0] :=
    hp₂'.unique (hasDerivAt_periodVec2 b hψ)
  have h11 : effectiveStrain11 (miuraOriSurf a b (φ t₀) (ψ t₀))
      (miuraOriMembraneDisp a b (φ t₀) (ψ t₀) φ' ψ') (miuraL1 a (φ t₀)) =
      rigidStrain11 (periodVec1 a (φ t₀)) p₁' := by
    rw [effectiveStrain11_eq hper hL₁_pos, rigidStrain11_def,
      norm_periodVec1 ha hφ₀ hφ₁, hp₁'_eq, periodVec1_eq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [dispU_def, miuraOriMembraneDisp, pt_apply_zero, pt_apply_one, PiLp.zero_apply,
      miuraZigzag, miuraL1, miuraHx, miuraS, Real.tan_eq_sin_div_cos, RCLike.inner_apply,
      conj_trivial, toLp3_0, vec3_0, vec3_1, vec3_2, zero_div, saw01, Int.fract_zero]
    norm_num; field_simp [ha.ne', hcφ.ne']
  have h22 : effectiveStrain22 (miuraOriSurf a b (φ t₀) (ψ t₀))
      (miuraOriMembraneDisp a b (φ t₀) (ψ t₀) φ' ψ') (miuraL2 b (ψ t₀)) =
      rigidStrain22 (periodVec2 b (ψ t₀)) p₂' := by
    rw [effectiveStrain22_eq hper hL₂_pos, rigidStrain22_def,
      norm_periodVec2 hb hψ₀ hψ₁, hp₂'_eq, periodVec2_eq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [dispV_def, miuraOriMembraneDisp, pt_apply_zero, pt_apply_one, PiLp.zero_apply,
      miuraL2, miuraHy, miuraK, RCLike.inner_apply, conj_trivial, toLp3_1, vec3_0, vec3_1, vec3_2]
    field_simp [hb.ne', hsψ.ne']; ring
  have h12 : effectiveStrain12 (miuraOriSurf a b (φ t₀) (ψ t₀))
      (miuraOriMembraneDisp a b (φ t₀) (ψ t₀) φ' ψ') (miuraL1 a (φ t₀)) (miuraL2 b (ψ t₀)) =
      rigidStrain12 (periodVec1 a (φ t₀)) (periodVec2 b (ψ t₀)) p₁' p₂' := by
    have hsaw1 : saw01 (miuraL2 b (ψ t₀) / miuraL2 b (ψ t₀)) = 0 := by
      rw [div_self hL₂_pos.ne']; simp [saw01, Int.fract_one]
    rw [effectiveStrain12_eq hper hL₁_pos hL₂_pos, rigidStrain12_def, hp₁'_eq, hp₂'_eq,
      norm_periodVec1 ha hφ₀ hφ₁, norm_periodVec2 hb hψ₀ hψ₁, periodVec1_eq, periodVec2_eq,
      PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [dispU_def, dispV_def, miuraOriMembraneDisp, pt_apply_zero, pt_apply_one,
      PiLp.zero_apply, miuraZigzag, RCLike.inner_apply, conj_trivial,
      toLp3_0, toLp3_1, vec3_0, vec3_1, vec3_2, zero_div]
    rw [hsaw1, show saw01 0 = 0 by simp [saw01, Int.fract_zero]]
    ring
  exact ⟨h11, h22, h12⟩

/-- **Example 4 (Miura-ori shearlessness via Theorem 1)**: for any nondegenerate rigid folding
of a Miura-ori unit cell (`0 < a, b` and `φ t₀, ψ t₀ ∈ (0, π / 2)`), applying the piecewise-`C²`
Theorem 1 (`piecewise_strainCurvatureForm_eq_zero_of_isometric`) to the Miura-ori surface
`miuraOriSurf`, its rigid-folding membrane mode `miuraOriMembraneDisp`, and its explicit
twisting flexure mode `miuraOriTwistingDisp` (`χ₁₁ = 0, χ₂₂ = 0, χ₁₂ = 1`) yields
`rigidStrain12 = 0`. -/
theorem rigidStrain12_eq_zero_of_theorem1 {a b γ : ℝ} {φ ψ : ℝ → ℝ} {φ' ψ' t₀ : ℝ}
    {p₁' p₂' : ℝ³}
    (ha : 0 < a) (hb : 0 < b)
    (hφ₀ : 0 < φ t₀) (hφ₁ : φ t₀ < Real.pi / 2)
    (hψ₀ : 0 < ψ t₀) (hψ₁ : ψ t₀ < Real.pi / 2)
    (hφ : HasDerivAt φ φ' t₀) (hψ : HasDerivAt ψ ψ' t₀)
    (hfold : ∀ᶠ t in 𝓝 t₀, Real.cos (φ t) * Real.cos (ψ t) = Real.cos γ)
    (hp₁' : HasDerivAt (fun t ↦ periodVec1 a (φ t)) p₁' t₀)
    (hp₂' : HasDerivAt (fun t ↦ periodVec2 b (ψ t)) p₂' t₀) :
    rigidStrain12 (periodVec1 a (φ t₀)) (periodVec2 b (ψ t₀)) p₁' p₂' = 0 := by
  let T := miuraOriTiling a b (φ t₀) (ψ t₀) ha hb hφ₀ hφ₁ hψ₀ hψ₁
  let f := miuraOriSurf a b (φ t₀) (ψ t₀)
  let dx_m := miuraOriMembraneDisp a b (φ t₀) (ψ t₀) φ' ψ'
  let dx_b := miuraOriTwistingDisp a b (φ t₀) (ψ t₀) ha hb hφ₀ hφ₁ hψ₀ hψ₁
  have hrel := rigidFold_deriv_relation hφ hψ hfold
  have hf := isPiecewiseC2Surface_miuraOri ha hb hφ₀ hφ₁ hψ₀ hψ₁
  have hper_f := isDoublyPeriodic_miuraOriSurf ha hb hφ₀ hφ₁ hψ₀ hψ₁
  obtain ⟨hiso_m, hper_wm⟩ :=
    isPiecewiseC2Isometric_miuraOriMembraneDisp ha hb hφ₀ hφ₁ hψ₀ hψ₁ hrel
  obtain ⟨hiso_b, hcurv_b, _⟩ := (isPiecewiseC2FlexureMode_iff _ _ _ _ _ _).mp
    (isPiecewiseC2FlexureMode_miuraOriTwistingDisp ha hb hφ₀ hφ₁ hψ₀ hψ₁)
  have hthm := piecewise_strainCurvatureForm_eq_zero_of_isometric T hf hper_f
    hiso_m hper_wm hiso_b hcurv_b
  have hE12 := (miuraOriMembraneDisp_effectiveStrains ha hb hφ₀ hφ₁ hψ₀ hψ₁ hφ hψ hp₁' hp₂').2.2
  linarith

/-- **Example 4 / Section 2 (Miura-ori anticlastic curvature derived from Theorem 1)**: along any
nontrivial (`φ' ≠ 0`) rigid folding of a Miura-ori unit cell (`0 < a, b`, `φ t₀, ψ t₀ ∈ (0, π/2)`),
every piecewise-`C²` isometric flexure mode `dx_b` of the Miura-ori surface `miuraOriSurf` with
curvatures `(χ₁₁, χ₂₂, χ₁₂)` automatically satisfies the strain-curvature duality equation via
`piecewise_strainCurvatureForm_eq_zero_of_isometric` (Theorem 1), hence has strictly negative
curvature determinant `(curvatureMatrix χ₁₁ χ₂₂ χ₁₂).det < 0` and out-of-plane Poisson's ratio
`1 / tan (ψ t₀) ^ 2` when `χ₁₁ ≠ 0`. -/
theorem miuraOri_anticlastic_curvature_of_theorem1 {a b γ : ℝ} {φ ψ : ℝ → ℝ} {φ' ψ' t₀ : ℝ}
    {p₁' p₂' : ℝ³}
    (ha : 0 < a) (hb : 0 < b)
    (hφ₀ : 0 < φ t₀) (hφ₁ : φ t₀ < Real.pi / 2)
    (hψ₀ : 0 < ψ t₀) (hψ₁ : ψ t₀ < Real.pi / 2)
    (hφ : HasDerivAt φ φ' t₀) (hψ : HasDerivAt ψ ψ' t₀) (hφ' : φ' ≠ 0)
    (hfold : ∀ᶠ t in 𝓝 t₀, Real.cos (φ t) * Real.cos (ψ t) = Real.cos γ)
    (hp₁' : HasDerivAt (fun t ↦ periodVec1 a (φ t)) p₁' t₀)
    (hp₂' : HasDerivAt (fun t ↦ periodVec2 b (ψ t)) p₂' t₀)
    {dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hflex : IsPiecewiseC2FlexureMode
      (miuraOriTiling a b (φ t₀) (ψ t₀) ha hb hφ₀ hφ₁ hψ₀ hψ₁)
      (miuraOriSurf a b (φ t₀) (ψ t₀)) dx_b χ₁₁ χ₂₂ χ₁₂) :
    let χ := curvatureMatrix χ₁₁ χ₂₂ χ₁₂
    χ.det < 0 ∧
      (χ₁₁ ≠ 0 → outOfPlanePoissonRatio χ₁₁ χ₂₂ = 1 / Real.tan (ψ t₀) ^ 2) := by
  let T := miuraOriTiling a b (φ t₀) (ψ t₀) ha hb hφ₀ hφ₁ hψ₀ hψ₁
  let f := miuraOriSurf a b (φ t₀) (ψ t₀)
  let dx_m := miuraOriMembraneDisp a b (φ t₀) (ψ t₀) φ' ψ'
  have hrel := rigidFold_deriv_relation hφ hψ hfold
  have hf := isPiecewiseC2Surface_miuraOri ha hb hφ₀ hφ₁ hψ₀ hψ₁
  have hper_f := isDoublyPeriodic_miuraOriSurf ha hb hφ₀ hφ₁ hψ₀ hψ₁
  obtain ⟨hiso_m, hper_wm⟩ :=
    isPiecewiseC2Isometric_miuraOriMembraneDisp ha hb hφ₀ hφ₁ hψ₀ hψ₁ hrel
  rw [isPiecewiseC2FlexureMode_iff] at hflex
  obtain ⟨hiso_b, hcurv_b, hχ_ne⟩ := hflex
  have hthm := piecewise_strainCurvatureForm_eq_zero_of_isometric T hf hper_f
    hiso_m hper_wm hiso_b hcurv_b
  have hE := miuraOriMembraneDisp_effectiveStrains ha hb hφ₀ hφ₁ hψ₀ hψ₁ hφ hψ hp₁' hp₂'
  have hR11 := rigidStrain11_eq ha hφ₀ hφ₁ hφ hp₁'
  have hR22 := rigidStrain22_eq hb hφ₀ hφ₁ hψ₀ hψ₁ hφ hψ hfold hp₂'
  have hR12 := rigidStrain12_eq_zero_of_theorem1 ha hb hφ₀ hφ₁ hψ₀ hψ₁ hφ hψ hfold hp₁' hp₂'
  have htφ : 0 < Real.tan (φ t₀) := Real.tan_pos_of_pos_of_lt_pi_div_two hφ₀ hφ₁
  have htψ : 0 < Real.tan (ψ t₀) := Real.tan_pos_of_pos_of_lt_pi_div_two hψ₀ hψ₁
  have hE11_val := hE.1.trans hR11
  have hE22_val := hE.2.1.trans hR22
  have hE12_val := hE.2.2.trans hR12
  have hE11_ne : effectiveStrain11 f dx_m (miuraL1 a (φ t₀)) ≠ 0 := by
    rw [hE11_val]; exact mul_ne_zero (neg_ne_zero.mpr htφ.ne') hφ'
  have hdual_mat : strainCurvatureForm
      (effectiveStrainMatrix f dx_m (miuraL1 a (φ t₀)) (miuraL2 b (ψ t₀)))
      (curvatureMatrix χ₁₁ χ₂₂ χ₁₂) = 0 := by
    rw [effectiveStrainMatrix_def, curvatureMatrix_def, strainCurvatureForm_symm2x2]; exact hthm
  have hdetE_pos :
      0 < (effectiveStrainMatrix f dx_m (miuraL1 a (φ t₀)) (miuraL2 b (ψ t₀))).det := by
    rw [effectiveStrainMatrix_def, symm2x2_det, hE11_val, hE22_val, hE12_val]
    have hpow : 0 < φ' ^ 2 := sq_pos_of_ne_zero hφ'
    rw [show (-Real.tan (φ t₀) * φ') * (-(Real.tan (φ t₀) / Real.tan (ψ t₀) ^ 2) * φ') - 0 ^ 2 =
        Real.tan (φ t₀) ^ 2 / Real.tan (ψ t₀) ^ 2 * φ' ^ 2 by ring]
    positivity
  have hχ_mat_ne : curvatureMatrix χ₁₁ χ₂₂ χ₁₂ ≠ 0 := by
    intro hz; rcases hχ_ne with h | h | h
    · exact h (by simpa [curvatureMatrix_def] using congrArg (fun M ↦ M 0 0) hz)
    · exact h (by simpa [curvatureMatrix_def] using congrArg (fun M ↦ M 1 1) hz)
    · exact h (by simpa [curvatureMatrix_def] using congrArg (fun M ↦ M 0 1) hz)
  refine ⟨auxetic_det_curvature_neg (effectiveStrainMatrix_isSymm _ _ _ _)
    (curvatureMatrix_isSymm _ _ _) hdual_mat hdetE_pos hχ_mat_ne, fun hχ11 ↦ ?_⟩
  have hp := poissonRatio_duality_of_shearless hthm hE12_val hE11_ne hχ11
  have h_in : Papers.arxiv_2511_00223.inPlanePoissonRatio
      (effectiveStrain11 f dx_m (miuraL1 a (φ t₀)))
      (effectiveStrain22 f dx_m (miuraL2 b (ψ t₀))) = -(1 / Real.tan (ψ t₀) ^ 2) := by
    rw [Papers.arxiv_2511_00223.inPlanePoissonRatio_def, hE11_val, hE22_val]
    field_simp [htφ.ne', htψ.ne', hφ']
  linarith [hp.2, h_in]

attribute [nolint defsWithUnderscore]
  miuraSurfLoc miuraTwistLoc miuraMemLoc miuraOriTwistingDisp
end
end Papers.arxiv_2511_00223.MiuraOri

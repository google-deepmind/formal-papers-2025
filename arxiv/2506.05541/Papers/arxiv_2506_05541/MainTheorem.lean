module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Danilo Antonio Caprio, "The coordinate functions of the Heighway dragon curve", arXiv:2506.05541
(2025-06-24), https://arxiv.org/abs/2506.05541. Original paper copyright (c) 2025 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.MeshCovering
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2506_05541.MeshBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Box-Counting Dimensions and Covering Limits for Dragon Curve Coordinate Graphs

This module proves the main theorem and Remark 1 covering-number limits
from Sections 2, 4, and 5 of Danilo Antonio Caprio, *The coordinate functions of the Heighway dragon
curve* (`arXiv:2506.05541`). For every angle $\theta \in (\pi / 3, 5\pi / 3)$ with
$\alpha = (\pi - \theta) / 2$, both planar graphs $X_\theta$ and $Y_\theta$ in
`EuclideanSpace ℝ (Fin 2)` satisfy
$$\underline{\dim}_{\mathrm{B}}(X_\theta) = \overline{\dim}_{\mathrm{B}}(X_\theta) =
  \underline{\dim}_{\mathrm{B}}(Y_\theta) = \overline{\dim}_{\mathrm{B}}(Y_\theta) =
  1 - \frac{\log(\cos\alpha)}{\log 2},$$
together with convergence of the logarithmic dyadic mesh, continuous-scale mesh, and internal
covering-number quotients, exact evaluations at the classical right-angle curve $\theta = \pi / 2$
($3 / 2$) and degenerate segment $\theta = \pi$ ($1$, matching Hausdorff dimension), and the general
Hausdorff dimension upper bound (Section 5, Problem 1). It also records formal counterexamples on
genuine dragon-curve objects showing why two statements in `arXiv:2506.05541v2` require the
repaired formulations used here.

## Main declarations

- **Logarithmic cover/non-cover asymptotics**:
  `Papers.arxiv_2506_05541.tendsto_log_dragonCoverCount`,
  `Papers.arxiv_2506_05541.tendsto_log_dragonNonCoverCount`.
- **Main theorem**: `Papers.arxiv_2506_05541.lowerBoxDim_dragonGraphX`,
  `Papers.arxiv_2506_05541.upperBoxDim_dragonGraphX`,
  `Papers.arxiv_2506_05541.lowerBoxDim_dragonGraphY`,
  `Papers.arxiv_2506_05541.upperBoxDim_dragonGraphY`.
- **Remark 1 covering-number limits**:
  `Papers.arxiv_2506_05541.tendsto_log_meshCoveringNumber_dyadic_dragonGraphX`,
  `Papers.arxiv_2506_05541.tendsto_log_meshCoveringNumber_dyadic_dragonGraphY`,
  `Papers.arxiv_2506_05541.tendsto_log_coveringNumber_dragonGraphX`,
  `Papers.arxiv_2506_05541.tendsto_log_coveringNumber_dragonGraphY`,
  `Papers.arxiv_2506_05541.tendsto_log_meshCoveringNumber_dragonGraphX`,
  `Papers.arxiv_2506_05541.tendsto_log_meshCoveringNumber_dragonGraphY`,
  `Papers.arxiv_2506_05541.tendsto_log_meshIntersectingCount_dragonGraphX`,
  `Papers.arxiv_2506_05541.tendsto_log_meshIntersectingCount_dragonGraphY`.
- **Classical benchmarks and Hausdorff dimension bounds**:
  `Papers.arxiv_2506_05541.lowerBoxDim_dragonGraphX_pi_div_two`,
  `Papers.arxiv_2506_05541.upperBoxDim_dragonGraphX_pi_div_two`,
  `Papers.arxiv_2506_05541.lowerBoxDim_dragonGraphY_pi_div_two`,
  `Papers.arxiv_2506_05541.upperBoxDim_dragonGraphY_pi_div_two`,
  `Papers.arxiv_2506_05541.lowerBoxDim_dragonGraphX_pi`,
  `Papers.arxiv_2506_05541.upperBoxDim_dragonGraphX_pi`,
  `Papers.arxiv_2506_05541.lowerBoxDim_dragonGraphY_pi`,
  `Papers.arxiv_2506_05541.upperBoxDim_dragonGraphY_pi`,
  `Papers.arxiv_2506_05541.dimH_dragonGraphX_pi`,
  `Papers.arxiv_2506_05541.dimH_dragonGraphY_pi`,
  `Papers.arxiv_2506_05541.dimH_dragonGraphX_le`,
  `Papers.arxiv_2506_05541.dimH_dragonGraphY_le`.
- **Source discrepancy counterexamples**:
  `Papers.arxiv_2506_05541.erratum_angle_alphabet_nonneg_false`,
  `Papers.arxiv_2506_05541.erratum_irrational_lower_transfer_false`,
  `Papers.arxiv_2506_05541.erratum_irrational_upper_transfer_false`.

## Source correspondence

- Section 2, Theorem `\label{dimcrorolary}` (lines 349–354, `dragoncurve.tex`):
  `lowerBoxDim_dragonGraphX`, `upperBoxDim_dragonGraphX`, `lowerBoxDim_dragonGraphY`,
  `upperBoxDim_dragonGraphY`.
- Section 2, Remark 1 (lines 364–404): `tendsto_log_meshCoveringNumber_dyadic_dragonGraphX`,
  `tendsto_log_meshCoveringNumber_dyadic_dragonGraphY`, `tendsto_log_coveringNumber_dragonGraphX`,
  `tendsto_log_coveringNumber_dragonGraphY`, `tendsto_log_meshCoveringNumber_dragonGraphX`,
  `tendsto_log_meshCoveringNumber_dragonGraphY`,
  `tendsto_log_meshIntersectingCount_dragonGraphX`,
  `tendsto_log_meshIntersectingCount_dragonGraphY`, and the $\theta = \pi / 2$ box-dimension
  evaluation $3 / 2$.
- Section 2, degenerate case $\theta = \pi$ (line 107) and Section 5, Problem 1 (lines 783–785):
  `lowerBoxDim_dragonGraphX_pi`, `upperBoxDim_dragonGraphX_pi`, `lowerBoxDim_dragonGraphY_pi`,
  `upperBoxDim_dragonGraphY_pi`, `dimH_dragonGraphX_pi`, `dimH_dragonGraphY_pi`,
  `dimH_dragonGraphX_le`, `dimH_dragonGraphY_le`.

## Formalization Notes

- Section 2 (line 151, `dragoncurve.tex`, `arXiv:2506.05541v2`):
  `erratum_angle_alphabet_nonneg_false` witnesses that
  `dragonAngle (dragonAlpha (π / 2)) 1 1 = -π / 4 ∉ {nα : n ∈ ℕ}`, repaired by signed integer
  multiples (`mem_dragonAngles_int_mul`).
- Section 4 (lines 716–771, `dragoncurve.tex`, `arXiv:2506.05541v2`):
  `erratum_irrational_lower_transfer_false` and `erratum_irrational_upper_transfer_false` witness at
  $\theta_0 = 6 - \pi$ that a fixed-$m$ uniform approximation $\|x_{\theta_m} - x_\theta\|_\infty <
  2^{-(m+1)}$ does not yield the claimed $k \ge m$ $2^{-k}$-mesh covering or dimension comparison
  with $\alpha_m$; Theorem `\label{dimcrorolary}` holds directly for all
  $\theta \in (\pi / 3, 5\pi / 3)$ via `hasMeshCover_dragonGraphX/Y` and
  `not_hasMeshCover_dragonGraphX/Y`.
-/

@[expose] public section

namespace Papers.arxiv_2506_05541

open Filter Set
open scoped ENNReal NNReal Topology

/-! ### Logarithmic Asymptotics for Cover and Non-Cover Counts -/

section LogarithmicAsymptotics

private lemma tendsto_log_div_of_sandwiched_pow {u : ℕ → ℕ} {c₁ c₂ b : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hb : 1 < b)
    (hlo : ∀ᶠ k : ℕ in atTop, c₁ * b ^ k ≤ (u k : ℝ))
    (hhi : ∀ᶠ k : ℕ in atTop, (u k : ℝ) ≤ c₂ * b ^ k) :
    Tendsto (fun k : ℕ ↦ Real.log (u k : ℝ) / ((k : ℝ) * Real.log 2)) atTop
      (𝓝 (Real.log b / Real.log 2)) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.log 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hlog2
  have htend_lo :
      Tendsto (fun k : ℕ ↦ Real.log c₁ / ((k : ℝ) * Real.log 2) + Real.log b / Real.log 2)
        atTop (𝓝 (Real.log b / Real.log 2)) := by
    simpa only [zero_add] using
      (tendsto_const_nhds (x := Real.log c₁) |>.div_atTop hden).add tendsto_const_nhds
  have htend_hi :
      Tendsto (fun k : ℕ ↦ Real.log c₂ / ((k : ℝ) * Real.log 2) + Real.log b / Real.log 2)
        atTop (𝓝 (Real.log b / Real.log 2)) := by
    simpa only [zero_add] using
      (tendsto_const_nhds (x := Real.log c₂) |>.div_atTop hden).add tendsto_const_nhds
  have hev_lo :
      ∀ᶠ k : ℕ in atTop,
        Real.log c₁ / ((k : ℝ) * Real.log 2) + Real.log b / Real.log 2 ≤
          Real.log (u k : ℝ) / ((k : ℝ) * Real.log 2) := by
    filter_upwards [hlo, eventually_ge_atTop 1] with k hk_lo hk1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hpow_pos : 0 < c₁ * b ^ k := mul_pos hc₁ (pow_pos hb_pos k)
    have hlog_le : Real.log c₁ + (k : ℝ) * Real.log b ≤ Real.log (u k : ℝ) := by
      calc
        Real.log c₁ + (k : ℝ) * Real.log b = Real.log (c₁ * b ^ k) := by
          rw [Real.log_mul hc₁.ne' (pow_pos hb_pos k).ne', Real.log_pow]
        _ ≤ Real.log (u k : ℝ) := Real.log_le_log hpow_pos hk_lo
    have hdiv :
        (Real.log c₁ + (k : ℝ) * Real.log b) / ((k : ℝ) * Real.log 2) =
          Real.log c₁ / ((k : ℝ) * Real.log 2) + Real.log b / Real.log 2 := by
      field_simp [hk_pos.ne', hlog2.ne']
    rw [← hdiv]
    exact div_le_div_of_nonneg_right hlog_le (mul_pos hk_pos hlog2).le
  have hev_hi :
      ∀ᶠ k : ℕ in atTop,
        Real.log (u k : ℝ) / ((k : ℝ) * Real.log 2) ≤
          Real.log c₂ / ((k : ℝ) * Real.log 2) + Real.log b / Real.log 2 := by
    filter_upwards [hlo, hhi, eventually_ge_atTop 1] with k hk_lo hk_hi hk1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hu_pos : (0 : ℝ) < (u k : ℝ) := lt_of_lt_of_le (mul_pos hc₁ (pow_pos hb_pos k)) hk_lo
    have hlog_le : Real.log (u k : ℝ) ≤ Real.log c₂ + (k : ℝ) * Real.log b := by
      calc
        Real.log (u k : ℝ) ≤ Real.log (c₂ * b ^ k) := Real.log_le_log hu_pos hk_hi
        _ = Real.log c₂ + (k : ℝ) * Real.log b := by
          rw [Real.log_mul hc₂.ne' (pow_pos hb_pos k).ne', Real.log_pow]
    have hdiv :
        (Real.log c₂ + (k : ℝ) * Real.log b) / ((k : ℝ) * Real.log 2) =
          Real.log c₂ / ((k : ℝ) * Real.log 2) + Real.log b / Real.log 2 := by
      field_simp [hk_pos.ne', hlog2.ne']
    rw [← hdiv]
    exact div_le_div_of_nonneg_right hlog_le (mul_pos hk_pos hlog2).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo htend_hi hev_lo hev_hi

private lemma log_two_div_cos_div_log_two {c : ℝ} (hc : 0 < c) :
    Real.log (2 / c) / Real.log 2 = 1 - Real.log c / Real.log 2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [Real.log_div two_ne_zero hc.ne', sub_div, div_self hlog2]

private lemma one_lt_two_div_cos_dragonAlpha {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    1 < 2 / Real.cos (dragonAlpha θ) := by
  have hc_pos : 0 < Real.cos (dragonAlpha θ) := cos_dragonAlpha_pos hθ
  have hc_le : Real.cos (dragonAlpha θ) ≤ 1 := cos_dragonAlpha_le_one θ
  exact (one_lt_div hc_pos).mpr (by linarith)

/-- Logarithmic asymptotic for the upper $2^{-k}$-mesh cover count
`Papers.arxiv_2506_05541.dragonCoverCount`
for every $\theta \in (\pi / 3, 5\pi / 3)$:
$$\lim_{k \to \infty} \frac{\log(\mathrm{dragonCoverCount}\ \theta\ k)}{k \log 2} =
1 - \frac{\log(\cos\alpha)}{\log 2}.$$ -/
theorem tendsto_log_dragonCoverCount {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    Tendsto (fun k : ℕ ↦ Real.log (dragonCoverCount θ k : ℝ) / ((k : ℝ) * Real.log 2)) atTop
      (𝓝 (1 - Real.log (Real.cos (dragonAlpha θ)) / Real.log 2)) := by
  let c : ℝ := Real.cos (dragonAlpha θ)
  have hc_pos : 0 < c := cos_dragonAlpha_pos hθ
  have h2c_gt : 1 < 2 * c := one_lt_two_mul_cos_dragonAlpha hθ
  have hc_le : c ≤ 1 := cos_dragonAlpha_le_one θ
  let c₁ : ℝ := 4 * c / (2 * c - 1)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let b : ℝ := 2 / c
  have hb_gt : 1 < b := one_lt_two_div_cos_dragonAlpha hθ
  let R : ℕ → ℝ := fun k ↦
    (2 : ℝ) ^ (k + 1) / (|2 * c| ^ (k - 1) * (|2 * c| - 1))
  have hR_eq : ∀ {k : ℕ}, 1 ≤ k → (2 : ℝ) ^ k * R k = c₁ * b ^ k := fun {k} hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
    dsimp [R, c₁, b]
    rw [abs_of_pos (by linarith : 0 < 2 * c)]
    simp only [mul_pow, div_pow, pow_succ]
    have h2c_sub : 2 * c - 1 ≠ 0 := by linarith
    have hcm : c ^ m ≠ 0 := pow_ne_zero m hc_pos.ne'
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hc_pos.ne', h2c_sub, hcm, h2m]
    ring
  have hcast_eq : ∀ k : ℕ,
      (dragonCoverCount θ k : ℝ) = (2 : ℝ) ^ k * (Nat.floor (R k) : ℝ) + (2 : ℝ) ^ k :=
    fun k ↦ by rw [dragonCoverCount_def]; push_cast; rfl
  have hlo : ∀ᶠ k : ℕ in atTop, c₁ * b ^ k ≤ (dragonCoverCount θ k : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [hcast_eq k, ← hR_eq hk]
    have hfl := Nat.lt_floor_add_one (R k)
    have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    nlinarith
  have hhi : ∀ᶠ k : ℕ in atTop, (dragonCoverCount θ k : ℝ) ≤ (c₁ + 1) * b ^ k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [hcast_eq k]
    have hR_nonneg : 0 ≤ R k := by
      dsimp [R]
      rw [abs_of_pos (by linarith : 0 < 2 * c)]
      positivity
    have hfl_le : (Nat.floor (R k) : ℝ) ≤ R k := Nat.floor_le hR_nonneg
    have h2_le_b : (2 : ℝ) ^ k ≤ b ^ k := by
      refine pow_le_pow_left₀ zero_le_two ?_ k
      exact (le_div_iff₀ hc_pos).mpr (by nlinarith)
    have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    have h1 : (2 : ℝ) ^ k * (Nat.floor (R k) : ℝ) ≤ (2 : ℝ) ^ k * R k :=
      mul_le_mul_of_nonneg_left hfl_le hpow_nonneg
    rw [hR_eq hk] at h1
    linarith
  rw [← log_two_div_cos_div_log_two hc_pos]
  exact tendsto_log_div_of_sandwiched_pow hc₁_pos (by positivity) hb_gt hlo hhi

/-- Logarithmic asymptotic for the lower $2^{-k}$-mesh non-cover count
`Papers.arxiv_2506_05541.dragonNonCoverCount` for every non-degenerate angle
$\theta \in (\pi / 3, 5\pi / 3) \setminus \{\pi\}$ and threshold parameter $c > 0$:
$$\lim_{k \to \infty} \frac{\log(\mathrm{dragonNonCoverCount}\ \theta\ c\ k)}{k \log 2} =
1 - \frac{\log(\cos\alpha)}{\log 2}.$$ -/
theorem tendsto_log_dragonNonCoverCount {θ c : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) (hne : θ ≠ Real.pi) (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ Real.log (dragonNonCoverCount θ c k : ℝ) / ((k : ℝ) * Real.log 2)) atTop
      (𝓝 (1 - Real.log (Real.cos (dragonAlpha θ)) / Real.log 2)) := by
  let r : ℝ := Real.cos (dragonAlpha θ)
  have hr_pos : 0 < r := cos_dragonAlpha_pos hθ
  have hr_lt : r < 1 := cos_dragonAlpha_lt_one hθ hne
  let b : ℝ := 2 / r
  have hb_gt : 1 < b := one_lt_two_div_cos_dragonAlpha hθ
  have htend_r : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt
  have hev_ge2 : ∀ᶠ k : ℕ in atTop, 2 ≤ c / (2 * r ^ k) := by
    filter_upwards [htend_r.eventually (gt_mem_nhds (by positivity : 0 < c / 4))] with k hk
    have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hcast_eq : ∀ k : ℕ,
      (dragonNonCoverCount θ c k : ℝ) =
        (2 : ℝ) ^ (k - 1) * (Nat.floor (c / (2 * r ^ k)) : ℝ) :=
    fun k ↦ by rw [dragonNonCoverCount_def]; push_cast; rfl
  have hpow_half : ∀ {k : ℕ}, 1 ≤ k → (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k / 2 := fun {k} hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.add_sub_cancel, pow_succ]
    ring
  have hlo : ∀ᶠ k : ℕ in atTop, (c / 8) * b ^ k ≤ (dragonNonCoverCount θ c k : ℝ) := by
    filter_upwards [hev_ge2, eventually_ge_atTop 1] with k hk_ge2 hk1
    rw [hcast_eq k, hpow_half hk1]
    let x : ℝ := c / (2 * r ^ k)
    have hhalf_x : x / 2 ≤ (Nat.floor x : ℝ) := by
      linarith [Nat.lt_floor_add_one x, hk_ge2]
    have hx_eq : ((2 : ℝ) ^ k / 2) * (x / 2) = (c / 8) * b ^ k := by
      dsimp [x, b]
      rw [div_pow]
      have hrk_ne : r ^ k ≠ 0 := (pow_pos hr_pos k).ne'
      field_simp [hrk_ne]
      ring
    rw [← hx_eq]
    exact mul_le_mul_of_nonneg_left hhalf_x (by positivity)
  have hhi : ∀ᶠ k : ℕ in atTop, (dragonNonCoverCount θ c k : ℝ) ≤ (c / 4) * b ^ k := by
    filter_upwards [eventually_ge_atTop 1] with k hk1
    rw [hcast_eq k, hpow_half hk1]
    have hx_nonneg : 0 ≤ c / (2 * r ^ k) := by positivity
    have hfl_le : (Nat.floor (c / (2 * r ^ k)) : ℝ) ≤ c / (2 * r ^ k) := Nat.floor_le hx_nonneg
    have hx_eq : ((2 : ℝ) ^ k / 2) * (c / (2 * r ^ k)) = (c / 4) * b ^ k := by
      dsimp [b]
      rw [div_pow]
      have hrk_ne : r ^ k ≠ 0 := (pow_pos hr_pos k).ne'
      field_simp [hrk_ne]
      ring
    rw [← hx_eq]
    exact mul_le_mul_of_nonneg_left hfl_le (by positivity)
  rw [← log_two_div_cos_div_log_two hr_pos]
  exact tendsto_log_div_of_sandwiched_pow (by positivity) (by positivity) hb_gt hlo hhi

end LogarithmicAsymptotics

/-! ### Main Theorem and Covering-Number Limits -/

section MainTheorem

private lemma one_le_dimFormula {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    1 ≤ 1 - Real.log (Real.cos (dragonAlpha θ)) / Real.log 2 := by
  have hc_pos : 0 < Real.cos (dragonAlpha θ) := cos_dragonAlpha_pos hθ
  have hc_le : Real.cos (dragonAlpha θ) ≤ 1 := cos_dragonAlpha_le_one θ
  have hlog_nonpos : Real.log (Real.cos (dragonAlpha θ)) ≤ 0 := Real.log_nonpos hc_pos.le hc_le
  have hdiv_nonpos : Real.log (Real.cos (dragonAlpha θ)) / Real.log 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hlog_nonpos (Real.log_nonneg one_le_two)
  linarith

private lemma dragonGraphY_pi_eq_horizontalUnitSegment :
    dragonGraphY Real.pi = Metric.horizontalUnitSegment := by
  ext p
  rw [mem_dragonGraphY_iff, Metric.mem_horizontalUnitSegment_iff]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t.2, ?_⟩
    simp [dragonY_pi]
  · rintro ⟨hp0, hp1⟩
    refine ⟨⟨p 0, hp0⟩, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp [dragonY_pi, hp1]

private lemma dragonGraphX_pi_eq_image_horizontalUnitSegment :
    dragonGraphX Real.pi =
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![p 0, p 0]) ''
        Metric.horizontalUnitSegment := by
  ext p
  rw [mem_dragonGraphX_iff]
  simp only [Set.mem_image, Metric.mem_horizontalUnitSegment_iff]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨WithLp.toLp 2 ![(t : ℝ), 0], ⟨t.2, by simp⟩, ?_⟩
    ext i
    fin_cases i <;> simp [dragonX_pi]
  · rintro ⟨q, ⟨hq0, _⟩, rfl⟩
    refine ⟨⟨q 0, hq0⟩, ?_⟩
    ext i
    fin_cases i <;> simp [dragonX_pi]

private lemma biLipschitzOnWith_diag_horizontalUnitSegment :
    BiLipschitzOnWith 1 2
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![p 0, p 0])
      Metric.horizontalUnitSegment := by
  rw [biLipschitzOnWith_iff, antilipschitzOnWith_iff_le_mul_dist,
    lipschitzOnWith_iff_dist_le_mul]
  have hdist_eq :
      ∀ p ∈ Metric.horizontalUnitSegment, ∀ q ∈ Metric.horizontalUnitSegment,
        dist p q = |p 0 - q 0| ∧
          dist (WithLp.toLp 2 ![p 0, p 0]) (WithLp.toLp 2 ![q 0, q 0]) =
            Real.sqrt 2 * |p 0 - q 0| := by
    intro p hp q hq
    have hp1 : p 1 = 0 := (Metric.mem_horizontalUnitSegment_iff.mp hp).2
    have hq1 : q 1 = 0 := (Metric.mem_horizontalUnitSegment_iff.mp hq).2
    constructor
    · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hp1, hq1, dist_self, zero_pow two_ne_zero,
        add_zero, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs]
    · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
      rw [← two_mul, Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs, abs_abs]
  have h1_le_sqrt2 : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt one_le_two
  have hsqrt2_le_2 : Real.sqrt 2 ≤ 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq zero_le_two)
  refine ⟨fun p hp q hq ↦ ?_, fun p hp q hq ↦ ?_⟩
  · obtain ⟨hdpq, hdimg⟩ := hdist_eq p hp q hq
    rw [hdpq, hdimg, NNReal.coe_one, one_mul]
    nlinarith [abs_nonneg (p 0 - q 0)]
  · obtain ⟨hdpq, hdimg⟩ := hdist_eq p hp q hq
    rw [hdpq, hdimg, NNReal.coe_ofNat]
    nlinarith [abs_nonneg (p 0 - q 0)]

private lemma lowerBoxDim_dragonGraphX_of_ne_pi {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) (hne : θ ≠ Real.pi) :
    ENNReal.ofReal (1 - Real.log (Real.cos (dragonAlpha θ)) / Real.log 2) ≤
      Metric.lowerBoxDim (dragonGraphX θ) := by
  have hL : ∀ᶠ k : ℕ in atTop,
      ¬ Metric.HasMeshCover ((2 : ℝ)⁻¹ ^ k) (dragonGraphX θ)
          (dragonNonCoverCount θ (|Real.sin (2 * dragonAlpha θ)| / 2) k) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact not_hasMeshCover_dragonGraphX hθ hne hk
  have hsin : Real.sin (2 * dragonAlpha θ) ≠ 0 := sin_two_mul_dragonAlpha_ne_zero hθ hne
  exact Metric.ofReal_le_lowerBoxDim_of_not_hasMeshCover_dyadic_tendsto (by norm_num : 1 ≤ 2) hL
    (tendsto_log_dragonNonCoverCount hθ hne (half_pos (abs_pos.mpr hsin)))

private lemma upperBoxDim_dragonGraphX_le {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    Metric.upperBoxDim (dragonGraphX θ) ≤
      ENNReal.ofReal (1 - Real.log (Real.cos (dragonAlpha θ)) / Real.log 2) := by
  have hL : ∀ᶠ k : ℕ in atTop,
      Metric.HasMeshCover ((2 : ℝ)⁻¹ ^ k) (dragonGraphX θ) (dragonCoverCount θ k) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact hasMeshCover_dragonGraphX hθ hk
  exact Metric.upperBoxDim_le_ofReal_of_hasMeshCover_dyadic_tendsto (by norm_num : 1 ≤ 2)
    (isBounded_dragonGraphX θ) hL (tendsto_log_dragonCoverCount hθ)

private lemma lowerBoxDim_dragonGraphY_of_ne_pi {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) (hne : θ ≠ Real.pi) :
    ENNReal.ofReal (1 - Real.log (Real.cos (dragonAlpha θ)) / Real.log 2) ≤
      Metric.lowerBoxDim (dragonGraphY θ) := by
  have hL : ∀ᶠ k : ℕ in atTop,
      ¬ Metric.HasMeshCover ((2 : ℝ)⁻¹ ^ k) (dragonGraphY θ)
          (dragonNonCoverCount θ (|Real.sin (2 * dragonAlpha θ)| / 2) k) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact not_hasMeshCover_dragonGraphY hθ hne hk
  have hsin : Real.sin (2 * dragonAlpha θ) ≠ 0 := sin_two_mul_dragonAlpha_ne_zero hθ hne
  exact Metric.ofReal_le_lowerBoxDim_of_not_hasMeshCover_dyadic_tendsto (by norm_num : 1 ≤ 2) hL
    (tendsto_log_dragonNonCoverCount hθ hne (half_pos (abs_pos.mpr hsin)))

private lemma upperBoxDim_dragonGraphY_le {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    Metric.upperBoxDim (dragonGraphY θ) ≤
      ENNReal.ofReal (1 - Real.log (Real.cos (dragonAlpha θ)) / Real.log 2) := by
  have hL : ∀ᶠ k : ℕ in atTop,
      Metric.HasMeshCover ((2 : ℝ)⁻¹ ^ k) (dragonGraphY θ) (dragonCoverCount θ k) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact hasMeshCover_dragonGraphY hθ hk
  exact Metric.upperBoxDim_le_ofReal_of_hasMeshCover_dyadic_tendsto (by norm_num : 1 ≤ 2)
    (isBounded_dragonGraphY θ) hL (tendsto_log_dragonCoverCount hθ)

/-- **Main Theorem** — lower box-counting dimension of $X_\theta$:
for every $\theta \in (\pi / 3, 5\pi / 3)$ with $\alpha = (\pi - \theta) / 2$,
$$\underline{\dim}_{\mathrm{B}}(X_\theta) = 1 - \frac{\log(\cos\alpha)}{\log 2}.$$ -/
theorem lowerBoxDim_dragonGraphX {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    Metric.lowerBoxDim (dragonGraphX θ) =
      ENNReal.ofReal (1 - Real.log (Real.cos (dragonAlpha θ)) / Real.log 2) := by
  by_cases hpi : θ = Real.pi
  · subst hpi
    rw [dragonGraphX_pi_eq_image_horizontalUnitSegment,
      biLipschitzOnWith_diag_horizontalUnitSegment.lowerBoxDim_image,
      Metric.lowerBoxDim_horizontalUnitSegment]
    simp
  · exact le_antisymm
      ((Metric.lowerBoxDim_le_upperBoxDim _).trans (upperBoxDim_dragonGraphX_le hθ))
      (lowerBoxDim_dragonGraphX_of_ne_pi hθ hpi)

/-- **Main Theorem** — upper box-counting dimension of $X_\theta$:
for every $\theta \in (\pi / 3, 5\pi / 3)$ with $\alpha = (\pi - \theta) / 2$,
$$\overline{\dim}_{\mathrm{B}}(X_\theta) = 1 - \frac{\log(\cos\alpha)}{\log 2}.$$ -/
theorem upperBoxDim_dragonGraphX {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    Metric.upperBoxDim (dragonGraphX θ) =
      ENNReal.ofReal (1 - Real.log (Real.cos (dragonAlpha θ)) / Real.log 2) :=
  le_antisymm (upperBoxDim_dragonGraphX_le hθ)
    ((lowerBoxDim_dragonGraphX hθ).symm.trans_le (Metric.lowerBoxDim_le_upperBoxDim _))

/-- **Main Theorem** — lower box-counting dimension of $Y_\theta$:
for every $\theta \in (\pi / 3, 5\pi / 3)$ with $\alpha = (\pi - \theta) / 2$,
$$\underline{\dim}_{\mathrm{B}}(Y_\theta) = 1 - \frac{\log(\cos\alpha)}{\log 2}.$$ -/
theorem lowerBoxDim_dragonGraphY {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    Metric.lowerBoxDim (dragonGraphY θ) =
      ENNReal.ofReal (1 - Real.log (Real.cos (dragonAlpha θ)) / Real.log 2) := by
  by_cases hpi : θ = Real.pi
  · subst hpi
    rw [dragonGraphY_pi_eq_horizontalUnitSegment, Metric.lowerBoxDim_horizontalUnitSegment]
    simp
  · exact le_antisymm
      ((Metric.lowerBoxDim_le_upperBoxDim _).trans (upperBoxDim_dragonGraphY_le hθ))
      (lowerBoxDim_dragonGraphY_of_ne_pi hθ hpi)

/-- **Main Theorem** — upper box-counting dimension of $Y_\theta$:
for every $\theta \in (\pi / 3, 5\pi / 3)$ with $\alpha = (\pi - \theta) / 2$,
$$\overline{\dim}_{\mathrm{B}}(Y_\theta) = 1 - \frac{\log(\cos\alpha)}{\log 2}.$$ -/
theorem upperBoxDim_dragonGraphY {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    Metric.upperBoxDim (dragonGraphY θ) =
      ENNReal.ofReal (1 - Real.log (Real.cos (dragonAlpha θ)) / Real.log 2) :=
  le_antisymm (upperBoxDim_dragonGraphY_le hθ)
    ((lowerBoxDim_dragonGraphY hθ).symm.trans_le (Metric.lowerBoxDim_le_upperBoxDim _))

private lemma toNat_pos_of_pos_ne_top {x : ℕ∞} (h0 : 0 < x) (htop : x ≠ ⊤) : 0 < x.toNat := by
  by_contra! h
  have hx0 : x.toNat = 0 := Nat.eq_zero_of_le_zero h
  have hcast : (x.toNat : ℕ∞) = x := ENat.natCast_toNat htop
  rw [hx0, Nat.cast_zero] at hcast
  exact h0.ne' hcast.symm

private lemma coveringNumber_ne_top_fin_two {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : Bornology.IsBounded A) {r : ℝ} (hr : 0 < r) :
    Metric.coveringNumber (Real.toNNReal r) A ≠ ⊤ := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hδ : 0 < r / Real.sqrt 2 := div_pos hr hsqrt
  have hle :
      Metric.coveringNumber (Real.toNNReal r) A ≤
        Metric.meshCoveringNumber (r / Real.sqrt 2) A := by
    simpa only [Nat.cast_ofNat, mul_div_cancel₀ r hsqrt.ne'] using
      Metric.coveringNumber_le_meshCoveringNumber (d := 2) hδ.le A
  exact ne_top_of_le_ne_top (Metric.meshCoveringNumber_ne_top_of_isBounded hA hδ) hle

private lemma tendsto_log_meshCoveringNumber_dyadic_of_boxDim {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : Bornology.IsBounded A) (hne : A.Nonempty) {s : ℝ} (hs : 0 ≤ s)
    (hlo : Metric.lowerBoxDim A = ENNReal.ofReal s)
    (hhi : Metric.upperBoxDim A = ENNReal.ofReal s) :
    Tendsto
      (fun k : ℕ ↦
        Real.log ((Metric.meshCoveringNumber ((2 : ℝ)⁻¹ ^ k) A).toNat : ℝ) /
          ((k : ℝ) * Real.log 2))
      atTop (𝓝 s) := by
  let g : ℕ → ℝ := fun k ↦
    Real.log ((Metric.meshCoveringNumber ((2 : ℝ)⁻¹ ^ k) A).toNat : ℝ) / ((k : ℝ) * Real.log 2)
  have hinf : liminf (fun k ↦ ENNReal.ofReal (g k)) atTop = ENNReal.ofReal s := by
    rw [← Metric.lowerBoxDim_eq_liminf_meshCoveringNumber_dyadic (by norm_num : 1 ≤ 2) hA, hlo]
  have hsup : limsup (fun k ↦ ENNReal.ofReal (g k)) atTop = ENNReal.ofReal s := by
    rw [← Metric.upperBoxDim_eq_limsup_meshCoveringNumber_dyadic (by norm_num : 1 ≤ 2) hA, hhi]
  have htoReal :
      Tendsto (fun k ↦ (ENNReal.ofReal (g k)).toReal) atTop (𝓝 (ENNReal.ofReal s).toReal) :=
    (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (tendsto_of_liminf_eq_limsup hinf hsup)
  rw [ENNReal.toReal_ofReal hs] at htoReal
  refine htoReal.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hδ : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  have hcov_pos : 0 < Metric.coveringNumber (Real.toNNReal (Real.sqrt 2 * (2 : ℝ)⁻¹ ^ k)) A :=
    Metric.coveringNumber_pos_iff.mpr hne
  have hmesh_pos : 0 < Metric.meshCoveringNumber ((2 : ℝ)⁻¹ ^ k) A :=
    lt_of_lt_of_le hcov_pos (by simpa using Metric.coveringNumber_le_meshCoveringNumber hδ.le A)
  have hmesh_ne_top : Metric.meshCoveringNumber ((2 : ℝ)⁻¹ ^ k) A ≠ ⊤ :=
    Metric.meshCoveringNumber_ne_top_of_isBounded hA hδ
  have hnat_pos : 0 < (Metric.meshCoveringNumber ((2 : ℝ)⁻¹ ^ k) A).toNat :=
    toNat_pos_of_pos_ne_top hmesh_pos hmesh_ne_top
  have hg_nonneg : 0 ≤ g k := div_nonneg (Real.log_nonneg (by exact_mod_cast hnat_pos))
    (mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg one_le_two))
  exact ENNReal.toReal_ofReal hg_nonneg

private lemma tendsto_log_coveringNumber_of_boxDim {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : Bornology.IsBounded A) (hne : A.Nonempty) {s : ℝ} (hs : 0 ≤ s)
    (hlo : Metric.lowerBoxDim A = ENNReal.ofReal s)
    (hhi : Metric.upperBoxDim A = ENNReal.ofReal s) :
    Tendsto
      (fun δ : ℝ ↦
        Real.log ((Metric.coveringNumber (Real.toNNReal δ) A).toNat : ℝ) / (-Real.log δ))
      (𝓝[>] 0) (𝓝 s) := by
  let N : ℝ → ℕ := fun r ↦ (Metric.coveringNumber (Real.toNNReal r) A).toNat
  let g : ℝ → ℝ := fun r ↦ Real.log (N r : ℝ) / (-Real.log r)
  have hN_lo : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      Metric.coveringNumber (Real.toNNReal (1 * ρ)) A ≤ N ρ := by
    intro ρ hρ
    rw [one_mul, ENat.natCast_toNat (coveringNumber_ne_top_fin_two hA hρ.1)]
  have hN_hi : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      (N ρ : ℕ∞) ≤ Metric.packingNumber (Real.toNNReal (1 * ρ)) A := by
    intro ρ hρ
    rw [one_mul, ENat.natCast_toNat (coveringNumber_ne_top_fin_two hA hρ.1)]
    exact Metric.coveringNumber_le_packingNumber _ A
  have hinf : liminf (fun ρ ↦ ENNReal.ofReal (g ρ)) (𝓝[>] 0) = ENNReal.ofReal s := by
    rw [← Metric.lowerBoxDim_eq_liminf_log_div_neg_log hA one_pos one_pos one_pos hN_lo hN_hi, hlo]
  have hsup : limsup (fun ρ ↦ ENNReal.ofReal (g ρ)) (𝓝[>] 0) = ENNReal.ofReal s := by
    rw [← Metric.upperBoxDim_eq_limsup_log_div_neg_log hA one_pos one_pos one_pos hN_lo hN_hi, hhi]
  have htoReal :
      Tendsto (fun ρ ↦ (ENNReal.ofReal (g ρ)).toReal) (𝓝[>] 0) (𝓝 (ENNReal.ofReal s).toReal) :=
    (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (tendsto_of_liminf_eq_limsup hinf hsup)
  rw [ENNReal.toReal_ofReal hs] at htoReal
  refine htoReal.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
  have hpos : 0 < Metric.coveringNumber (Real.toNNReal ρ) A :=
    Metric.coveringNumber_pos_iff.mpr hne
  have hnat_pos : 0 < N ρ :=
    toNat_pos_of_pos_ne_top hpos (coveringNumber_ne_top_fin_two hA hρ.1)
  have hg_nonneg : 0 ≤ g ρ :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hnat_pos))
      (neg_nonneg.mpr (Real.log_neg hρ.1 hρ.2).le)
  exact ENNReal.toReal_ofReal hg_nonneg

private lemma tendsto_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun δ : ℝ ↦ c * δ) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa only [id_eq, mul_zero] using
      ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul c).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ hδ ↦ mul_pos hc hδ)

private lemma tendsto_neg_log_div_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun δ : ℝ ↦ (-Real.log (c * δ)) / (-Real.log δ)) (𝓝[>] 0) (𝓝 1) := by
  have hneg_log : Tendsto (fun δ : ℝ ↦ -Real.log δ) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have htend :
      Tendsto (fun δ : ℝ ↦ (-Real.log c) / (-Real.log δ) + 1) (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_add] using
      (tendsto_const_nhds (x := -Real.log c) |>.div_atTop hneg_log).add tendsto_const_nhds
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
  have hlogδ_ne : -Real.log δ ≠ 0 := (neg_pos.mpr (Real.log_neg hδ.1 hδ.2)).ne'
  rw [Real.log_mul hc.ne' hδ.1.ne', neg_add, add_div, div_self hlogδ_ne]

private lemma tendsto_log_meshCoveringNumber_of_boxDim {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : Bornology.IsBounded A) (hne : A.Nonempty) {s : ℝ} (hs : 0 ≤ s)
    (hlo : Metric.lowerBoxDim A = ENNReal.ofReal s)
    (hhi : Metric.upperBoxDim A = ENNReal.ofReal s) :
    Tendsto
      (fun δ : ℝ ↦ Real.log ((Metric.meshCoveringNumber δ A).toNat : ℝ) / (-Real.log δ))
      (𝓝[>] 0) (𝓝 s) := by
  let g : ℝ → ℝ :=
    fun r ↦ Real.log ((Metric.coveringNumber (Real.toNNReal r) A).toNat : ℝ) / (-Real.log r)
  have hg : Tendsto g (𝓝[>] 0) (𝓝 s) :=
    tendsto_log_coveringNumber_of_boxDim hA hne hs hlo hhi
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlo_lim :
      Tendsto (fun δ : ℝ ↦ ((-Real.log (Real.sqrt 2 * δ)) / (-Real.log δ)) * g (Real.sqrt 2 * δ))
        (𝓝[>] 0) (𝓝 s) := by
    simpa only [Function.comp_def, one_mul] using
      (tendsto_neg_log_div_nhdsGT_zero hsqrt_pos).mul
        (hg.comp (tendsto_mul_nhdsGT_zero hsqrt_pos))
  have hneg_log : Tendsto (fun δ : ℝ ↦ -Real.log δ) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hhalf_tend : Tendsto (fun δ : ℝ ↦ δ / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [div_eq_inv_mul] using tendsto_mul_nhdsGT_zero (by norm_num : (0 : ℝ) < 2⁻¹)
  have hhalf_div :
      Tendsto (fun δ : ℝ ↦ (-Real.log (δ / 2)) / (-Real.log δ)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [div_eq_inv_mul] using tendsto_neg_log_div_nhdsGT_zero (by norm_num : (0 : ℝ) < 2⁻¹)
  have hhi_lim :
      Tendsto
        (fun δ : ℝ ↦
          Real.log 4 / (-Real.log δ) + ((-Real.log (δ / 2)) / (-Real.log δ)) * g (δ / 2))
        (𝓝[>] 0) (𝓝 s) := by
    simpa only [Function.comp_def, zero_add, one_mul] using
      (tendsto_const_nhds (x := Real.log 4) |>.div_atTop hneg_log).add
        (hhalf_div.mul (hg.comp hhalf_tend))
  have hev_lo :
      ∀ᶠ δ : ℝ in 𝓝[>] 0,
        ((-Real.log (Real.sqrt 2 * δ)) / (-Real.log δ)) * g (Real.sqrt 2 * δ) ≤
          Real.log ((Metric.meshCoveringNumber δ A).toNat : ℝ) / (-Real.log δ) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
    have hδ1 : δ < 1 := hδ.2.trans (by norm_num)
    have hneg_logδ : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg hδ.1 hδ1)
    have hr1_pos : 0 < Real.sqrt 2 * δ := mul_pos hsqrt_pos hδ.1
    have hr1_lt : Real.sqrt 2 * δ < 1 := by nlinarith [hδ.2]
    have hneg_log_r1 : 0 < -Real.log (Real.sqrt 2 * δ) := neg_pos.mpr (Real.log_neg hr1_pos hr1_lt)
    have hcov_le :
        Metric.coveringNumber (Real.toNNReal (Real.sqrt 2 * δ)) A ≤
          Metric.meshCoveringNumber δ A := by
      simpa only [Nat.cast_ofNat] using
        Metric.coveringNumber_le_meshCoveringNumber (d := 2) hδ.1.le A
    have hmesh_ne_top : Metric.meshCoveringNumber δ A ≠ ⊤ :=
      Metric.meshCoveringNumber_ne_top_of_isBounded hA hδ.1
    have htoNat_le :
        (Metric.coveringNumber (Real.toNNReal (Real.sqrt 2 * δ)) A).toNat ≤
          (Metric.meshCoveringNumber δ A).toNat := ENat.toNat_le_toNat hcov_le hmesh_ne_top
    have hcov_pos : 0 < Metric.coveringNumber (Real.toNNReal (Real.sqrt 2 * δ)) A :=
      Metric.coveringNumber_pos_iff.mpr hne
    have hnat_pos : 0 < (Metric.coveringNumber (Real.toNNReal (Real.sqrt 2 * δ)) A).toNat :=
      toNat_pos_of_pos_ne_top hcov_pos (coveringNumber_ne_top_fin_two hA hr1_pos)
    have hlog_le :
        Real.log ((Metric.coveringNumber (Real.toNNReal (Real.sqrt 2 * δ)) A).toNat : ℝ) ≤
          Real.log ((Metric.meshCoveringNumber δ A).toNat : ℝ) :=
      Real.log_le_log (by exact_mod_cast hnat_pos) (by exact_mod_cast htoNat_le)
    have hprod_eq :
        ((-Real.log (Real.sqrt 2 * δ)) / (-Real.log δ)) * g (Real.sqrt 2 * δ) =
          Real.log ((Metric.coveringNumber (Real.toNNReal (Real.sqrt 2 * δ)) A).toNat : ℝ) /
            (-Real.log δ) := by
      dsimp [g]
      rw [mul_comm, div_mul_div_cancel₀ hneg_log_r1.ne']
    rw [hprod_eq]
    exact div_le_div_of_nonneg_right hlog_le hneg_logδ.le
  have hev_hi :
      ∀ᶠ δ : ℝ in 𝓝[>] 0,
        Real.log ((Metric.meshCoveringNumber δ A).toNat : ℝ) / (-Real.log δ) ≤
          Real.log 4 / (-Real.log δ) + ((-Real.log (δ / 2)) / (-Real.log δ)) * g (δ / 2) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
    have hδ1 : δ < 1 := hδ.2.trans (by norm_num)
    have hneg_logδ : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg hδ.1 hδ1)
    have hr2_pos : 0 < δ / 2 := half_pos hδ.1
    have hr2_lt : δ / 2 < 1 := by linarith [hδ.2]
    have hneg_log_r2 : 0 < -Real.log (δ / 2) := neg_pos.mpr (Real.log_neg hr2_pos hr2_lt)
    have hmesh_le :
        Metric.meshCoveringNumber δ A ≤ 4 * Metric.coveringNumber (Real.toNNReal (δ / 2)) A := by
      simpa using Metric.meshCoveringNumber_le_two_pow_mul_coveringNumber (d := 2) hδ.1 A
    have hcov2_ne_top : Metric.coveringNumber (Real.toNNReal (δ / 2)) A ≠ ⊤ :=
      coveringNumber_ne_top_fin_two hA hr2_pos
    have hcov2_pos : 0 < Metric.coveringNumber (Real.toNNReal (δ / 2)) A :=
      Metric.coveringNumber_pos_iff.mpr hne
    have hnat2_pos : 0 < (Metric.coveringNumber (Real.toNNReal (δ / 2)) A).toNat :=
      toNat_pos_of_pos_ne_top hcov2_pos hcov2_ne_top
    have hcov1_pos : 0 < Metric.coveringNumber (Real.toNNReal (Real.sqrt 2 * δ)) A :=
      Metric.coveringNumber_pos_iff.mpr hne
    have hmesh_pos : 0 < Metric.meshCoveringNumber δ A :=
      lt_of_lt_of_le hcov1_pos
        (by simpa using Metric.coveringNumber_le_meshCoveringNumber hδ.1.le A)
    have hmesh_ne_top : Metric.meshCoveringNumber δ A ≠ ⊤ :=
      Metric.meshCoveringNumber_ne_top_of_isBounded hA hδ.1
    have hmesh_nat_pos : 0 < (Metric.meshCoveringNumber δ A).toNat :=
      toNat_pos_of_pos_ne_top hmesh_pos hmesh_ne_top
    have h4_ne_top : (4 : ℕ∞) * Metric.coveringNumber (Real.toNNReal (δ / 2)) A ≠ ⊤ :=
      WithTop.mul_ne_top (ENat.natCast_ne_top 4) hcov2_ne_top
    have htoNat_le :
        (Metric.meshCoveringNumber δ A).toNat ≤
          4 * (Metric.coveringNumber (Real.toNNReal (δ / 2)) A).toNat := by
      simpa using ENat.toNat_le_toNat hmesh_le h4_ne_top
    have hlog_le :
        Real.log ((Metric.meshCoveringNumber δ A).toNat : ℝ) ≤
          Real.log 4 + Real.log ((Metric.coveringNumber (Real.toNNReal (δ / 2)) A).toNat : ℝ) := by
      calc
        Real.log ((Metric.meshCoveringNumber δ A).toNat : ℝ)
            ≤ Real.log (4 * ((Metric.coveringNumber (Real.toNNReal (δ / 2)) A).toNat : ℝ)) := by
              refine Real.log_le_log (by exact_mod_cast hmesh_nat_pos) ?_
              exact_mod_cast htoNat_le
        _ = Real.log 4 + Real.log ((Metric.coveringNumber (Real.toNNReal (δ / 2)) A).toNat : ℝ) :=
            Real.log_mul (by norm_num) (by positivity)
    have hprod_eq :
        Real.log 4 / (-Real.log δ) + ((-Real.log (δ / 2)) / (-Real.log δ)) * g (δ / 2) =
          (Real.log 4 + Real.log ((Metric.coveringNumber (Real.toNNReal (δ / 2)) A).toNat : ℝ)) /
            (-Real.log δ) := by
      dsimp [g]
      rw [mul_comm ((-Real.log (δ / 2)) / (-Real.log δ)),
        div_mul_div_cancel₀ hneg_log_r2.ne', add_div]
    rw [hprod_eq]
    exact div_le_div_of_nonneg_right hlog_le hneg_logδ.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim hev_lo hev_hi

/-- Remark 1 dyadic mesh-covering limit for $X_\theta$:
$$\lim_{k \to \infty} \frac{\log N^{\mathrm{mesh}}_{2^{-k}}(X_\theta)}{k \log 2} =
1 - \frac{\log(\cos\alpha)}{\log 2}$$
for every $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem tendsto_log_meshCoveringNumber_dyadic_dragonGraphX {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    Tendsto
      (fun k : ℕ ↦
        Real.log ((Metric.meshCoveringNumber ((2 : ℝ)⁻¹ ^ k) (dragonGraphX θ)).toNat : ℝ) /
          ((k : ℝ) * Real.log 2))
      atTop (𝓝 (1 - Real.log (Real.cos (dragonAlpha θ)) / Real.log 2)) :=
  tendsto_log_meshCoveringNumber_dyadic_of_boxDim (isBounded_dragonGraphX θ)
    (dragonGraphX_nonempty θ) ((zero_le_one).trans (one_le_dimFormula hθ))
    (lowerBoxDim_dragonGraphX hθ) (upperBoxDim_dragonGraphX hθ)

/-- Remark 1 dyadic mesh-covering limit for $Y_\theta$:
$$\lim_{k \to \infty} \frac{\log N^{\mathrm{mesh}}_{2^{-k}}(Y_\theta)}{k \log 2} =
1 - \frac{\log(\cos\alpha)}{\log 2}$$
for every $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem tendsto_log_meshCoveringNumber_dyadic_dragonGraphY {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    Tendsto
      (fun k : ℕ ↦
        Real.log ((Metric.meshCoveringNumber ((2 : ℝ)⁻¹ ^ k) (dragonGraphY θ)).toNat : ℝ) /
          ((k : ℝ) * Real.log 2))
      atTop (𝓝 (1 - Real.log (Real.cos (dragonAlpha θ)) / Real.log 2)) :=
  tendsto_log_meshCoveringNumber_dyadic_of_boxDim (isBounded_dragonGraphY θ)
    (dragonGraphY_nonempty θ) ((zero_le_one).trans (one_le_dimFormula hθ))
    (lowerBoxDim_dragonGraphY hθ) (upperBoxDim_dragonGraphY hθ)

/-- Remark 1 continuous-scale internal covering limit for $X_\theta$:
$$\lim_{\delta \to 0^+} \frac{\log N_\delta(X_\theta)}{-\log \delta} =
1 - \frac{\log(\cos\alpha)}{\log 2}$$
for every $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem tendsto_log_coveringNumber_dragonGraphX {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    Tendsto
      (fun δ : ℝ ↦
        Real.log ((Metric.coveringNumber (Real.toNNReal δ) (dragonGraphX θ)).toNat : ℝ) /
          (-Real.log δ))
      (𝓝[>] 0) (𝓝 (1 - Real.log (Real.cos (dragonAlpha θ)) / Real.log 2)) :=
  tendsto_log_coveringNumber_of_boxDim (isBounded_dragonGraphX θ) (dragonGraphX_nonempty θ)
    ((zero_le_one).trans (one_le_dimFormula hθ)) (lowerBoxDim_dragonGraphX hθ)
    (upperBoxDim_dragonGraphX hθ)

/-- Remark 1 continuous-scale internal covering limit for $Y_\theta$:
$$\lim_{\delta \to 0^+} \frac{\log N_\delta(Y_\theta)}{-\log \delta} =
1 - \frac{\log(\cos\alpha)}{\log 2}$$
for every $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem tendsto_log_coveringNumber_dragonGraphY {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    Tendsto
      (fun δ : ℝ ↦
        Real.log ((Metric.coveringNumber (Real.toNNReal δ) (dragonGraphY θ)).toNat : ℝ) /
          (-Real.log δ))
      (𝓝[>] 0) (𝓝 (1 - Real.log (Real.cos (dragonAlpha θ)) / Real.log 2)) :=
  tendsto_log_coveringNumber_of_boxDim (isBounded_dragonGraphY θ) (dragonGraphY_nonempty θ)
    ((zero_le_one).trans (one_le_dimFormula hθ)) (lowerBoxDim_dragonGraphY hθ)
    (upperBoxDim_dragonGraphY hθ)

/-- Remark 1 continuous-scale mesh-covering limit for $X_\theta$:
$$\lim_{\delta \to 0^+} \frac{\log N^{\mathrm{mesh}}_\delta(X_\theta)}{-\log \delta} =
1 - \frac{\log(\cos\alpha)}{\log 2}$$
for every $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem tendsto_log_meshCoveringNumber_dragonGraphX {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    Tendsto
      (fun δ : ℝ ↦
        Real.log ((Metric.meshCoveringNumber δ (dragonGraphX θ)).toNat : ℝ) / (-Real.log δ))
      (𝓝[>] 0) (𝓝 (1 - Real.log (Real.cos (dragonAlpha θ)) / Real.log 2)) :=
  tendsto_log_meshCoveringNumber_of_boxDim (isBounded_dragonGraphX θ) (dragonGraphX_nonempty θ)
    ((zero_le_one).trans (one_le_dimFormula hθ)) (lowerBoxDim_dragonGraphX hθ)
    (upperBoxDim_dragonGraphX hθ)

/-- Remark 1 continuous-scale mesh-covering limit for $Y_\theta$:
$$\lim_{\delta \to 0^+} \frac{\log N^{\mathrm{mesh}}_\delta(Y_\theta)}{-\log \delta} =
1 - \frac{\log(\cos\alpha)}{\log 2}$$
for every $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem tendsto_log_meshCoveringNumber_dragonGraphY {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    Tendsto
      (fun δ : ℝ ↦
        Real.log ((Metric.meshCoveringNumber δ (dragonGraphY θ)).toNat : ℝ) / (-Real.log δ))
      (𝓝[>] 0) (𝓝 (1 - Real.log (Real.cos (dragonAlpha θ)) / Real.log 2)) :=
  tendsto_log_meshCoveringNumber_of_boxDim (isBounded_dragonGraphY θ) (dragonGraphY_nonempty θ)
    ((zero_le_one).trans (one_le_dimFormula hθ)) (lowerBoxDim_dragonGraphY hθ)
    (upperBoxDim_dragonGraphY hθ)

private lemma tendsto_log_meshIntersectingCount_of_boxDim {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : Bornology.IsBounded A) (hne : A.Nonempty) {s : ℝ} (hs : 0 ≤ s)
    (hlo : Metric.lowerBoxDim A = ENNReal.ofReal s)
    (hhi : Metric.upperBoxDim A = ENNReal.ofReal s) :
    Tendsto
      (fun δ : ℝ ↦ Real.log ((meshIntersectingCount δ A).toNat : ℝ) / (-Real.log δ))
      (𝓝[>] 0) (𝓝 s) := by
  let g : ℝ → ℝ :=
    fun δ ↦ Real.log ((Metric.meshCoveringNumber δ A).toNat : ℝ) / (-Real.log δ)
  have hg : Tendsto g (𝓝[>] 0) (𝓝 s) :=
    tendsto_log_meshCoveringNumber_of_boxDim hA hne hs hlo hhi
  have hneg_log : Tendsto (fun δ : ℝ ↦ -Real.log δ) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hhi_lim :
      Tendsto (fun δ : ℝ ↦ Real.log 9 / (-Real.log δ) + g δ) (𝓝[>] 0) (𝓝 s) := by
    simpa only [zero_add] using
      (tendsto_const_nhds (x := Real.log 9) |>.div_atTop hneg_log).add hg
  have hev_lo :
      ∀ᶠ δ : ℝ in 𝓝[>] 0,
        g δ ≤ Real.log ((meshIntersectingCount δ A).toNat : ℝ) / (-Real.log δ) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    have hneg_logδ : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg hδ.1 hδ.2)
    have hcov_pos : 0 < Metric.coveringNumber (Real.toNNReal (Real.sqrt 2 * δ)) A :=
      Metric.coveringNumber_pos_iff.mpr hne
    have hmesh_pos : 0 < Metric.meshCoveringNumber δ A :=
      lt_of_lt_of_le hcov_pos
        (by simpa using Metric.coveringNumber_le_meshCoveringNumber hδ.1.le A)
    have hmesh_ne_top : Metric.meshCoveringNumber δ A ≠ ⊤ :=
      Metric.meshCoveringNumber_ne_top_of_isBounded hA hδ.1
    have hmesh_nat_pos : 0 < (Metric.meshCoveringNumber δ A).toNat :=
      toNat_pos_of_pos_ne_top hmesh_pos hmesh_ne_top
    have hint_ne_top : meshIntersectingCount δ A ≠ ⊤ :=
      meshIntersectingCount_ne_top_of_isBounded hδ.1 hA
    have htoNat_le :
        (Metric.meshCoveringNumber δ A).toNat ≤ (meshIntersectingCount δ A).toNat :=
      ENat.toNat_le_toNat (meshCoveringNumber_le_meshIntersectingCount hδ.1 hA) hint_ne_top
    have hlog_le :
        Real.log ((Metric.meshCoveringNumber δ A).toNat : ℝ) ≤
          Real.log ((meshIntersectingCount δ A).toNat : ℝ) :=
      Real.log_le_log (by exact_mod_cast hmesh_nat_pos) (by exact_mod_cast htoNat_le)
    exact div_le_div_of_nonneg_right hlog_le hneg_logδ.le
  have hev_hi :
      ∀ᶠ δ : ℝ in 𝓝[>] 0,
        Real.log ((meshIntersectingCount δ A).toNat : ℝ) / (-Real.log δ) ≤
          Real.log 9 / (-Real.log δ) + g δ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    have hneg_logδ : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg hδ.1 hδ.2)
    have hcov_pos : 0 < Metric.coveringNumber (Real.toNNReal (Real.sqrt 2 * δ)) A :=
      Metric.coveringNumber_pos_iff.mpr hne
    have hmesh_pos : 0 < Metric.meshCoveringNumber δ A :=
      lt_of_lt_of_le hcov_pos
        (by simpa using Metric.coveringNumber_le_meshCoveringNumber hδ.1.le A)
    have hmesh_ne_top : Metric.meshCoveringNumber δ A ≠ ⊤ :=
      Metric.meshCoveringNumber_ne_top_of_isBounded hA hδ.1
    have hmesh_nat_pos : 0 < (Metric.meshCoveringNumber δ A).toNat :=
      toNat_pos_of_pos_ne_top hmesh_pos hmesh_ne_top
    have hint_pos : 0 < meshIntersectingCount δ A :=
      lt_of_lt_of_le hmesh_pos (meshCoveringNumber_le_meshIntersectingCount hδ.1 hA)
    have hint_ne_top : meshIntersectingCount δ A ≠ ⊤ :=
      meshIntersectingCount_ne_top_of_isBounded hδ.1 hA
    have hint_nat_pos : 0 < (meshIntersectingCount δ A).toNat :=
      toNat_pos_of_pos_ne_top hint_pos hint_ne_top
    have h9_ne_top : (9 : ℕ∞) * Metric.meshCoveringNumber δ A ≠ ⊤ :=
      WithTop.mul_ne_top (ENat.natCast_ne_top 9) hmesh_ne_top
    have htoNat_le :
        (meshIntersectingCount δ A).toNat ≤ 9 * (Metric.meshCoveringNumber δ A).toNat := by
      simpa using
        ENat.toNat_le_toNat (meshIntersectingCount_le_nine_mul_meshCoveringNumber hδ.1 A) h9_ne_top
    have hlog_le :
        Real.log ((meshIntersectingCount δ A).toNat : ℝ) ≤
          Real.log 9 + Real.log ((Metric.meshCoveringNumber δ A).toNat : ℝ) := by
      calc
        Real.log ((meshIntersectingCount δ A).toNat : ℝ)
            ≤ Real.log (9 * ((Metric.meshCoveringNumber δ A).toNat : ℝ)) := by
              refine Real.log_le_log (by exact_mod_cast hint_nat_pos) ?_
              exact_mod_cast htoNat_le
        _ = Real.log 9 + Real.log ((Metric.meshCoveringNumber δ A).toNat : ℝ) :=
            Real.log_mul (by norm_num) (by positivity)
    dsimp [g]
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog_le hneg_logδ.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hhi_lim hev_lo hev_hi

/-- Literal Remark 1 intersecting-mesh-cube limit for $X_\theta$:
$$\lim_{\delta \to 0^+} \frac{\log N^{\mathrm{int}}_\delta(X_\theta)}{-\log \delta} =
1 - \frac{\log(\cos\alpha)}{\log 2}$$
for every $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem tendsto_log_meshIntersectingCount_dragonGraphX {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    Tendsto
      (fun δ : ℝ ↦ Real.log ((meshIntersectingCount δ (dragonGraphX θ)).toNat : ℝ) / (-Real.log δ))
      (𝓝[>] 0) (𝓝 (1 - Real.log (Real.cos (dragonAlpha θ)) / Real.log 2)) :=
  tendsto_log_meshIntersectingCount_of_boxDim (isBounded_dragonGraphX θ)
    (dragonGraphX_nonempty θ) ((zero_le_one).trans (one_le_dimFormula hθ))
    (lowerBoxDim_dragonGraphX hθ) (upperBoxDim_dragonGraphX hθ)

/-- Literal Remark 1 intersecting-mesh-cube limit for $Y_\theta$:
$$\lim_{\delta \to 0^+} \frac{\log N^{\mathrm{int}}_\delta(Y_\theta)}{-\log \delta} =
1 - \frac{\log(\cos\alpha)}{\log 2}$$
for every $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem tendsto_log_meshIntersectingCount_dragonGraphY {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    Tendsto
      (fun δ : ℝ ↦ Real.log ((meshIntersectingCount δ (dragonGraphY θ)).toNat : ℝ) / (-Real.log δ))
      (𝓝[>] 0) (𝓝 (1 - Real.log (Real.cos (dragonAlpha θ)) / Real.log 2)) :=
  tendsto_log_meshIntersectingCount_of_boxDim (isBounded_dragonGraphY θ)
    (dragonGraphY_nonempty θ) ((zero_le_one).trans (one_le_dimFormula hθ))
    (lowerBoxDim_dragonGraphY hθ) (upperBoxDim_dragonGraphY hθ)

end MainTheorem

/-! ### Classical Benchmarks and Hausdorff Dimension Bounds -/

section BenchmarksAndHausdorff

private lemma pi_div_two_mem_Ioo : Real.pi / 2 ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) :=
  ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma pi_mem_Ioo : Real.pi ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) :=
  ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma dimFormula_pi_div_two_eq :
    ENNReal.ofReal (1 - Real.log (Real.cos (dragonAlpha (Real.pi / 2))) / Real.log 2) =
      (3 : ℝ≥0∞) / 2 := by
  rw [dragonAlpha_pi_div_two, Real.cos_pi_div_four,
    Real.log_div (Real.sqrt_ne_zero'.mpr zero_lt_two) two_ne_zero, Real.log_sqrt zero_le_two]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hcalc : 1 - (Real.log 2 / 2 - Real.log 2) / Real.log 2 = (3 : ℝ) / 2 := by
    field_simp [hlog2]
    ring
  rw [hcalc, show (3 : ℝ) / 2 = ((3 / 2 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
  norm_num

/-- At the classical right-angle curve $\theta = \pi / 2$,
$\underline{\dim}_{\mathrm{B}}(X_{\pi/2}) = 3 / 2$. -/
theorem lowerBoxDim_dragonGraphX_pi_div_two :
    Metric.lowerBoxDim (dragonGraphX (Real.pi / 2)) = (3 : ℝ≥0∞) / 2 :=
  (lowerBoxDim_dragonGraphX pi_div_two_mem_Ioo).trans dimFormula_pi_div_two_eq

/-- At the classical right-angle curve $\theta = \pi / 2$,
$\overline{\dim}_{\mathrm{B}}(X_{\pi/2}) = 3 / 2$. -/
theorem upperBoxDim_dragonGraphX_pi_div_two :
    Metric.upperBoxDim (dragonGraphX (Real.pi / 2)) = (3 : ℝ≥0∞) / 2 :=
  (upperBoxDim_dragonGraphX pi_div_two_mem_Ioo).trans dimFormula_pi_div_two_eq

/-- At the classical right-angle curve $\theta = \pi / 2$,
$\underline{\dim}_{\mathrm{B}}(Y_{\pi/2}) = 3 / 2$. -/
theorem lowerBoxDim_dragonGraphY_pi_div_two :
    Metric.lowerBoxDim (dragonGraphY (Real.pi / 2)) = (3 : ℝ≥0∞) / 2 :=
  (lowerBoxDim_dragonGraphY pi_div_two_mem_Ioo).trans dimFormula_pi_div_two_eq

/-- At the classical right-angle curve $\theta = \pi / 2$,
$\overline{\dim}_{\mathrm{B}}(Y_{\pi/2}) = 3 / 2$. -/
theorem upperBoxDim_dragonGraphY_pi_div_two :
    Metric.upperBoxDim (dragonGraphY (Real.pi / 2)) = (3 : ℝ≥0∞) / 2 :=
  (upperBoxDim_dragonGraphY pi_div_two_mem_Ioo).trans dimFormula_pi_div_two_eq

/-- At the degenerate angle $\theta = \pi$, $\underline{\dim}_{\mathrm{B}}(X_\pi) = 1$. -/
theorem lowerBoxDim_dragonGraphX_pi : Metric.lowerBoxDim (dragonGraphX Real.pi) = 1 := by
  simpa using lowerBoxDim_dragonGraphX pi_mem_Ioo

/-- At the degenerate angle $\theta = \pi$, $\overline{\dim}_{\mathrm{B}}(X_\pi) = 1$. -/
theorem upperBoxDim_dragonGraphX_pi : Metric.upperBoxDim (dragonGraphX Real.pi) = 1 := by
  simpa using upperBoxDim_dragonGraphX pi_mem_Ioo

/-- At the degenerate angle $\theta = \pi$, $\underline{\dim}_{\mathrm{B}}(Y_\pi) = 1$. -/
theorem lowerBoxDim_dragonGraphY_pi : Metric.lowerBoxDim (dragonGraphY Real.pi) = 1 := by
  simpa using lowerBoxDim_dragonGraphY pi_mem_Ioo

/-- At the degenerate angle $\theta = \pi$, $\overline{\dim}_{\mathrm{B}}(Y_\pi) = 1$. -/
theorem upperBoxDim_dragonGraphY_pi : Metric.upperBoxDim (dragonGraphY Real.pi) = 1 := by
  simpa using upperBoxDim_dragonGraphY pi_mem_Ioo

private lemma dragonGraphX_pi_eq_segment :
    dragonGraphX Real.pi = segment ℝ (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![1, 1]) := by
  ext p
  rw [mem_dragonGraphX_iff, segment_eq_image']
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(t : ℝ), t.2, ?_⟩
    ext i
    fin_cases i <;> simp [dragonX_pi]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, ht⟩, ?_⟩
    ext i
    fin_cases i <;> simp [dragonX_pi]

private lemma dragonGraphY_pi_eq_segment :
    dragonGraphY Real.pi = segment ℝ (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![1, 0]) := by
  ext p
  rw [mem_dragonGraphY_iff, segment_eq_image']
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(t : ℝ), t.2, ?_⟩
    ext i
    fin_cases i <;> simp [dragonY_pi]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, ht⟩, ?_⟩
    ext i
    fin_cases i <;> simp [dragonY_pi]

/-- At the degenerate angle $\theta = \pi$, the Hausdorff dimension of $X_\pi$ equals $1$. -/
theorem dimH_dragonGraphX_pi : dimH (dragonGraphX Real.pi) = 1 := by
  rw [dragonGraphX_pi_eq_segment]
  refine Real.dimH_segment ?_
  intro h
  have h0 : (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) 0 =
      (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) 0 := congrFun (congrArg WithLp.ofLp h) 0
  norm_num at h0

/-- At the degenerate angle $\theta = \pi$, the Hausdorff dimension of $Y_\pi$ equals $1$. -/
theorem dimH_dragonGraphY_pi : dimH (dragonGraphY Real.pi) = 1 := by
  rw [dragonGraphY_pi_eq_segment]
  refine Real.dimH_segment ?_
  intro h
  have h0 : (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) 0 =
      (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) 0 := congrFun (congrArg WithLp.ofLp h) 0
  norm_num at h0

/-- General Hausdorff dimension upper bound for $X_\theta$ (Section 5, Problem 1):
$\dim_{\mathrm{H}}(X_\theta) \le 1 - \log(\cos\alpha) / \log 2$ for all
$\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem dimH_dragonGraphX_le {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    dimH (dragonGraphX θ) ≤
      ENNReal.ofReal (1 - Real.log (Real.cos (dragonAlpha θ)) / Real.log 2) :=
  (Metric.dimH_le_lowerBoxDim _).trans_eq (lowerBoxDim_dragonGraphX hθ)

/-- General Hausdorff dimension upper bound for $Y_\theta$ (Section 5, Problem 1):
$\dim_{\mathrm{H}}(Y_\theta) \le 1 - \log(\cos\alpha) / \log 2$ for all
$\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem dimH_dragonGraphY_le {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    dimH (dragonGraphY θ) ≤
      ENNReal.ofReal (1 - Real.log (Real.cos (dragonAlpha θ)) / Real.log 2) :=
  (Metric.dimH_le_lowerBoxDim _).trans_eq (lowerBoxDim_dragonGraphY hθ)

end BenchmarksAndHausdorff

/-! ### Source Discrepancy Counterexamples -/

section SourceErrataCounterexamples

/-- Counterexample for Section 2 (line 151, `dragoncurve.tex`, `arXiv:2506.05541v2`):
at $\theta = \pi / 2$ ($\alpha = \pi / 4$), the second angle of $b_1$ is
$b_{1,1} = -\pi / 4 \notin \{n\alpha : n \in \mathbb{N}\}$ (repaired by signed integer multiples in
`mem_dragonAngles_int_mul`). -/
theorem erratum_angle_alphabet_nonneg_false :
    dragonAngle (dragonAlpha (Real.pi / 2)) 1 ⟨1, by decide⟩ = -(Real.pi / 4) ∧
      dragonAngle (dragonAlpha (Real.pi / 2)) 1 ⟨1, by decide⟩ ∉
        Set.range (fun n : ℕ ↦ (n : ℝ) * dragonAlpha (Real.pi / 2)) := by
  have hval : dragonAngle (dragonAlpha (Real.pi / 2)) 1 ⟨1, by decide⟩ = -(Real.pi / 4) := by
    have hstep := dragonAngle_two_mul_add_one (dragonAlpha (Real.pi / 2)) 0 ⟨0, by decide⟩
    simp only [Nat.zero_add, mul_zero, Even.zero, ↓reduceIte, dragonAngle_zero,
      dragonAlpha_pi_div_two, zero_sub] at hstep
    rw [dragonAlpha_pi_div_two]
    exact hstep
  refine ⟨hval, ?_⟩
  rintro ⟨n, hn⟩
  rw [hval, dragonAlpha_pi_div_two] at hn
  have hnonneg : 0 ≤ (n : ℝ) * (Real.pi / 4) := by positivity
  linarith [Real.pi_pos]

private lemma theta_zero_properties :
    let θ₀ : ℝ := 6 - Real.pi
    θ₀ ∈ Set.Ioo (Real.pi / 3) Real.pi ∧
      Irrational θ₀ ∧
      Irrational (dragonAlpha θ₀) ∧
      Irrational (dragonAlpha θ₀ / (2 * Real.pi)) := by
  dsimp only
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hmem : 6 - Real.pi ∈ Set.Ioo (Real.pi / 3) Real.pi := ⟨by linarith, by linarith⟩
  have hirr_θ : Irrational (6 - Real.pi) := by
    simpa using irrational_pi.natCast_sub 6
  have hα_eq : dragonAlpha (6 - Real.pi) = Real.pi - 3 := by
    rw [dragonAlpha_def]; ring
  have hirr_α : Irrational (dragonAlpha (6 - Real.pi)) := by
    rw [hα_eq]
    simpa using irrational_pi.sub_natCast 3
  have hirr_ratio : Irrational (dragonAlpha (6 - Real.pi) / (2 * Real.pi)) := by
    have hdiv : dragonAlpha (6 - Real.pi) / (2 * Real.pi) =
        ((1 / 2 : ℚ) : ℝ) + ((-3 / 2 : ℚ) : ℝ) / Real.pi := by
      rw [hα_eq]
      push_cast
      field_simp [Real.pi_ne_zero]
      ring
    rw [hdiv]
    exact (irrational_pi.ratCast_div (by norm_num : (-3 / 2 : ℚ) ≠ 0)).ratCast_add (1 / 2)
  exact ⟨hmem, hirr_θ, hirr_α, hirr_ratio⟩

private lemma exists_coprime_rat_in_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 6) :
    ∃ p q : ℕ, 0 < p ∧ 6 * p < q ∧ p.Coprime q ∧ (p : ℝ) / q ∈ Set.Ioo a b := by
  obtain ⟨r, hrar, hrb⟩ := exists_rat_btwn hab
  have hr_pos : 0 < r := by
    rw [← Rat.cast_pos (K := ℝ)]
    exact ha.trans_lt hrar
  have hr_lt : r < 1 / 6 := by
    rw [← Rat.cast_lt (K := ℝ)]
    push_cast
    exact hrb.trans_le hb
  have hnum : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hr_pos).le
  refine ⟨r.num.natAbs, r.den, Int.natAbs_pos.mpr (Rat.num_pos.mpr hr_pos).ne', ?_, r.reduced, ?_⟩
  · have hq_eq : (r : ℚ) = ((r.num.natAbs : ℕ) : ℚ) / (r.den : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den r, ← hnum, Int.cast_natCast]
    have hq_pos : (0 : ℚ) < r.den := Nat.cast_pos.mpr r.pos
    rw [hq_eq, div_lt_div_iff₀ hq_pos (by norm_num)] at hr_lt
    exact_mod_cast (by linarith : (6 : ℚ) * (r.num.natAbs : ℕ) < r.den)
  · have hr_eq : (r : ℝ) = (r.num.natAbs : ℝ) / (r.den : ℝ) := by
      conv_lhs => rw [Rat.cast_def, ← hnum, Int.cast_natCast]
    rw [← hr_eq]
    exact ⟨hrar, hrb⟩

private lemma dimFormula_strictAnti_on_Ioo {α₁ α₂ : ℝ}
    (h1 : 0 ≤ α₁) (h12 : α₁ < α₂) (h2 : α₂ < Real.pi / 3) :
    1 - Real.log (Real.cos α₁) / Real.log 2 < 1 - Real.log (Real.cos α₂) / Real.log 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_pos : 0 < Real.cos α₂ := by
    have hlt : Real.cos (Real.pi / 3) < Real.cos α₂ :=
      Real.strictAntiOn_cos ⟨h1.trans h12.le, by linarith⟩ ⟨by linarith, by linarith⟩ h2
    rw [Real.cos_pi_div_three] at hlt
    linarith
  have hcos_lt : Real.cos α₂ < Real.cos α₁ :=
    Real.strictAntiOn_cos ⟨h1, by linarith⟩ ⟨h1.trans h12.le, by linarith⟩ h12
  have hlog_lt : Real.log (Real.cos α₂) < Real.log (Real.cos α₁) :=
    Real.log_lt_log hcos_pos hcos_lt
  have hdiv_lt :
      Real.log (Real.cos α₂) / Real.log 2 < Real.log (Real.cos α₁) / Real.log 2 :=
    div_lt_div_of_pos_right hlog_lt (Real.log_pos one_lt_two)
  linarith

private lemma eventually_le_of_tendsto_log_div_lt {u v : ℕ → ℕ} {L₁ L₂ : ℝ} (hL : L₁ < L₂)
    (hu : Tendsto (fun k : ℕ ↦ Real.log (u k : ℝ) / ((k : ℝ) * Real.log 2)) atTop (𝓝 L₁))
    (hv : Tendsto (fun k : ℕ ↦ Real.log (v k : ℝ) / ((k : ℝ) * Real.log 2)) atTop (𝓝 L₂)) :
    ∀ᶠ k : ℕ in atTop, u k ≤ v k := by
  let mid : ℝ := (L₁ + L₂) / 2
  have hu_ev : ∀ᶠ k : ℕ in atTop,
      Real.log (u k : ℝ) / ((k : ℝ) * Real.log 2) < mid :=
    hu.eventually (gt_mem_nhds (by dsimp [mid]; linarith))
  have hv_ev : ∀ᶠ k : ℕ in atTop,
      mid < Real.log (v k : ℝ) / ((k : ℝ) * Real.log 2) :=
    hv.eventually (lt_mem_nhds (by dsimp [mid]; linarith))
  filter_upwards [hu_ev, hv_ev, eventually_ge_atTop 1] with k hku hkv hk1
  have hk_pos : 0 < (k : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hk1) (Real.log_pos one_lt_two)
  have hlog_lt : Real.log (u k : ℝ) < Real.log (v k : ℝ) :=
    (div_lt_div_iff_of_pos_right hk_pos).mp (hku.trans hkv)
  rcases Nat.eq_zero_or_pos (u k) with huk0 | huk_pos
  · omega
  · have hlog_u_nonneg : 0 ≤ Real.log (u k : ℝ) := Real.log_nonneg (by exact_mod_cast huk_pos)
    have hlog_v_pos : 0 < Real.log (v k : ℝ) := hlog_u_nonneg.trans_lt hlog_lt
    have hv_ne : v k ≠ 0 := by
      intro hv0
      simp [hv0] at hlog_v_pos
    have huv_real : (u k : ℝ) < (v k : ℝ) :=
      (Real.log_lt_log_iff (Nat.cast_pos.mpr huk_pos)
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv_ne))).mp hlog_lt
    exact (by exact_mod_cast huv_real.le : u k ≤ v k)

/-- Counterexample for Section 4 (lines 716–747, `dragoncurve.tex`, `arXiv:2506.05541v2`):
at the irrational angle $\theta_0 = 6 - \pi \in (\pi / 3, \pi)$ (with $\alpha_0 = \pi - 3$ and
$\alpha_0 / (2\pi)$ both irrational), for every $m \in \mathbb{N}$ there exist coprime $p, q$ with
$0 < 6p < q$ whose rational angle $\theta_1 = \pi - 2\alpha_1$ ($\alpha_1 = 2\pi p / q$) satisfies
$\|x_{\theta_1} - x_{\theta_0}\|_\infty < 2^{-(m+1)}$, yet
$\overline{\dim}_{\mathrm{B}}(X_{\theta_0}) < 1 - \log(\cos\alpha_1) / \log 2$ and for every
$c > 0$, $X_{\theta_0}$ IS covered by $2^{k-1}(\lfloor c / (2\cos^k \alpha_1) \rfloor - 1)$
$2^{-k}$-mesh cubes for all sufficiently large $k$. -/
theorem erratum_irrational_lower_transfer_false (m : ℕ) :
    let θ₀ : ℝ := 6 - Real.pi
    θ₀ ∈ Set.Ioo (Real.pi / 3) Real.pi ∧
      Irrational θ₀ ∧
      Irrational (dragonAlpha θ₀) ∧
      Irrational (dragonAlpha θ₀ / (2 * Real.pi)) ∧
      ∃ p q : ℕ, 0 < p ∧ 6 * p < q ∧ p.Coprime q ∧
        let α₁ : ℝ := (p : ℝ) / q * (2 * Real.pi)
        let θ₁ : ℝ := Real.pi - 2 * α₁
        θ₁ ∈ Set.Ioo (Real.pi / 3) Real.pi ∧
          dist (dragonX θ₁) (dragonX θ₀) < (2 : ℝ)⁻¹ ^ (m + 1) ∧
          Metric.upperBoxDim (dragonGraphX θ₀) <
            ENNReal.ofReal (1 - Real.log (Real.cos α₁) / Real.log 2) ∧
          ∀ c : ℝ, 0 < c → ∀ᶠ k : ℕ in atTop,
            Metric.HasMeshCover ((2 : ℝ)⁻¹ ^ k) (dragonGraphX θ₀)
              (2 ^ (k - 1) * (Nat.floor (c / (2 * Real.cos α₁ ^ k)) - 1)) := by
  dsimp only
  obtain ⟨hθ₀_mem, hirr_θ, hirr_α, hirr_ratio⟩ := theta_zero_properties
  have hθ₀_Ioo : 6 - Real.pi ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) :=
    ⟨hθ₀_mem.1, hθ₀_mem.2.trans (by linarith [Real.pi_pos])⟩
  have hcont : ContinuousAt dragonX (6 - Real.pi) :=
    continuousOn_dragonX.continuousAt (isOpen_Ioo.mem_nhds hθ₀_Ioo)
  rcases Metric.continuousAt_iff.mp hcont ((2 : ℝ)⁻¹ ^ (m + 1)) (by positivity) with
    ⟨δ, hδ_pos, hball⟩
  let α₀ : ℝ := dragonAlpha (6 - Real.pi)
  have hα₀_pos : 0 < α₀ := by dsimp [α₀]; rw [dragonAlpha_def]; linarith [hθ₀_mem.2]
  have hα₀_lt : α₀ < Real.pi / 3 := by dsimp [α₀]; rw [dragonAlpha_def]; linarith [hθ₀_mem.1]
  let η : ℝ := min (δ / 2) ((Real.pi / 3 - α₀) / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hα₀_lt))
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have ha_nonneg : 0 ≤ α₀ / (2 * Real.pi) := (div_pos hα₀_pos h2pi_pos).le
  have hab : α₀ / (2 * Real.pi) < (α₀ + η) / (2 * Real.pi) :=
    div_lt_div_of_pos_right (by linarith) h2pi_pos
  have hb_le : (α₀ + η) / (2 * Real.pi) ≤ 1 / 6 := by
    have hη_le : α₀ + η ≤ Real.pi / 3 := by
      linarith [min_le_right (δ / 2) ((Real.pi / 3 - α₀) / 2)]
    rw [div_le_iff₀ h2pi_pos]
    linarith
  obtain ⟨p, q, hp, hpq, hcop, hrat⟩ := exists_coprime_rat_in_Ioo ha_nonneg hab hb_le
  let α₁ : ℝ := (p : ℝ) / q * (2 * Real.pi)
  let θ₁ : ℝ := Real.pi - 2 * α₁
  have hα₁_lo : α₀ < α₁ := by
    have := (div_lt_iff₀ h2pi_pos).mp hrat.1
    dsimp [α₁]
    linarith
  have hα₁_hi : α₁ < α₀ + η := by
    have := (lt_div_iff₀ h2pi_pos).mp hrat.2
    dsimp [α₁]
    linarith
  have hα₁_lt : α₁ < Real.pi / 3 := by
    have hη_le : α₀ + η < Real.pi / 3 := by
      linarith [min_le_right (δ / 2) ((Real.pi / 3 - α₀) / 2)]
    linarith
  have hθ₁_mem : θ₁ ∈ Set.Ioo (Real.pi / 3) Real.pi := by
    dsimp [θ₁]
    exact ⟨by linarith, by linarith⟩
  have hdist_θ : dist θ₁ (6 - Real.pi) < δ := by
    rw [Real.dist_eq]
    have hdiff : θ₁ - (6 - Real.pi) = -(2 * (α₁ - α₀)) := by
      dsimp [θ₁, α₀]; rw [dragonAlpha_def]; ring
    rw [hdiff, abs_neg, abs_of_pos (by linarith)]
    have hη_δ : η ≤ δ / 2 := min_le_left _ _
    linarith
  have hdist_X : dist (dragonX θ₁) (dragonX (6 - Real.pi)) < (2 : ℝ)⁻¹ ^ (m + 1) :=
    hball hdist_θ
  have hdim_lt :
      1 - Real.log (Real.cos α₀) / Real.log 2 < 1 - Real.log (Real.cos α₁) / Real.log 2 :=
    dimFormula_strictAnti_on_Ioo hα₀_pos.le hα₁_lo hα₁_lt
  have hbox_lt :
      Metric.upperBoxDim (dragonGraphX (6 - Real.pi)) <
        ENNReal.ofReal (1 - Real.log (Real.cos α₁) / Real.log 2) := by
    rw [upperBoxDim_dragonGraphX hθ₀_Ioo]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [one_le_dimFormula hθ₀_Ioo])).mpr hdim_lt
  refine ⟨hθ₀_mem, hirr_θ, hirr_α, hirr_ratio, p, q, hp, hpq, hcop,
    hθ₁_mem, hdist_X, hbox_lt, fun c hc_pos ↦ ?_⟩
  let u : ℕ → ℕ := dragonCoverCount (6 - Real.pi)
  let v : ℕ → ℕ := fun k ↦ 2 ^ (k - 1) * (Nat.floor (c / (2 * Real.cos α₁ ^ k)) - 1)
  have hθ₁_Ioo : θ₁ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) :=
    ⟨hθ₁_mem.1, hθ₁_mem.2.trans (by linarith [Real.pi_pos])⟩
  have hα₁_eq : dragonAlpha θ₁ = α₁ := dragonAlpha_pi_sub α₁
  have hr_pos : 0 < Real.cos α₁ := by simpa [hα₁_eq] using cos_dragonAlpha_pos hθ₁_Ioo
  have hr_lt : Real.cos α₁ < 1 := by
    simpa [hα₁_eq] using cos_dragonAlpha_lt_one hθ₁_Ioo hθ₁_mem.2.ne
  have htend_r : Tendsto (fun k : ℕ ↦ Real.cos α₁ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt
  have hev_ge4 : ∀ᶠ k : ℕ in atTop, 4 ≤ c / (2 * Real.cos α₁ ^ k) := by
    filter_upwards [htend_r.eventually (gt_mem_nhds (by positivity : 0 < c / 8))] with k hk
    have hrk_pos : 0 < Real.cos α₁ ^ k := pow_pos hr_pos k
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hpow_half : ∀ {k : ℕ}, 1 ≤ k → (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k / 2 := fun {k} hk ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.add_sub_cancel, pow_succ]
    ring
  let b : ℝ := 2 / Real.cos α₁
  have hb_gt : 1 < b := by
    simpa [b, hα₁_eq] using one_lt_two_div_cos_dragonAlpha hθ₁_Ioo
  have hv_lo : ∀ᶠ k : ℕ in atTop, (c / 8) * b ^ k ≤ (v k : ℝ) := by
    filter_upwards [hev_ge4, eventually_ge_atTop 1] with k hk4 hk1
    let x : ℝ := c / (2 * Real.cos α₁ ^ k)
    have h3_le : 3 ≤ Nat.floor x := Nat.le_floor (by dsimp [x]; linarith)
    have hfl_cast : ((Nat.floor x - 1 : ℕ) : ℝ) = (Nat.floor x : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hhalf_x : x / 2 ≤ ((Nat.floor x - 1 : ℕ) : ℝ) := by
      linarith [Nat.lt_floor_add_one x, hfl_cast, hk4]
    have hv_eq : (v k : ℝ) = ((2 : ℝ) ^ k / 2) * ((Nat.floor x - 1 : ℕ) : ℝ) := by
      dsimp [v, x]
      push_cast
      rw [hpow_half hk1]
    have hx_eq : ((2 : ℝ) ^ k / 2) * (x / 2) = (c / 8) * b ^ k := by
      dsimp [x, b]
      rw [div_pow]
      have hrk_ne : Real.cos α₁ ^ k ≠ 0 := (pow_pos hr_pos k).ne'
      field_simp [hrk_ne]
      ring
    rw [hv_eq, ← hx_eq]
    exact mul_le_mul_of_nonneg_left hhalf_x (by positivity)
  have hv_hi : ∀ᶠ k : ℕ in atTop, (v k : ℝ) ≤ (c / 4) * b ^ k := by
    filter_upwards [eventually_ge_atTop 1] with k hk1
    let x : ℝ := c / (2 * Real.cos α₁ ^ k)
    have hfl_le : ((Nat.floor x - 1 : ℕ) : ℝ) ≤ x := by
      have hsub : ((Nat.floor x - 1 : ℕ) : ℝ) ≤ (Nat.floor x : ℝ) := by
        exact_mod_cast Nat.sub_le (Nat.floor x) 1
      exact hsub.trans (Nat.floor_le (by dsimp [x]; positivity))
    have hv_eq : (v k : ℝ) = ((2 : ℝ) ^ k / 2) * ((Nat.floor x - 1 : ℕ) : ℝ) := by
      dsimp [v, x]
      push_cast
      rw [hpow_half hk1]
    have hx_eq : ((2 : ℝ) ^ k / 2) * x = (c / 4) * b ^ k := by
      dsimp [x, b]
      rw [div_pow]
      have hrk_ne : Real.cos α₁ ^ k ≠ 0 := (pow_pos hr_pos k).ne'
      field_simp [hrk_ne]
      ring
    rw [hv_eq, ← hx_eq]
    exact mul_le_mul_of_nonneg_left hfl_le (by positivity)
  have hv_tend :
      Tendsto (fun k : ℕ ↦ Real.log (v k : ℝ) / ((k : ℝ) * Real.log 2)) atTop
        (𝓝 (1 - Real.log (Real.cos α₁) / Real.log 2)) := by
    rw [← log_two_div_cos_div_log_two hr_pos]
    exact tendsto_log_div_of_sandwiched_pow (by positivity) (by positivity) hb_gt hv_lo hv_hi
  have huv : ∀ᶠ k : ℕ in atTop, u k ≤ v k :=
    eventually_le_of_tendsto_log_div_lt hdim_lt (tendsto_log_dragonCoverCount hθ₀_Ioo) hv_tend
  filter_upwards [huv, eventually_ge_atTop 1] with k hk_uv hk1
  exact (hasMeshCover_dragonGraphX hθ₀_Ioo hk1).mono_count hk_uv

/-- Counterexample for Section 4 (lines 749–771, `dragoncurve.tex`, `arXiv:2506.05541v2`):
at the irrational angle $\theta_0 = 6 - \pi \in (\pi / 3, \pi)$, for every $m \in \mathbb{N}$ there
exist coprime $p, q$ with $0 < 6p < q$ whose rational angle $\theta_2 = \pi - 2\alpha_2$
($\alpha_2 = 2\pi p / q$) satisfies $\|x_{\theta_2} - x_{\theta_0}\|_\infty < 2^{-(m+1)}$, yet
$1 - \log(\cos\alpha_2) / \log 2 < \underline{\dim}_{\mathrm{B}}(X_{\theta_0})$ and
$X_{\theta_0}$ CANNOT be covered by `dragonCoverCount θ₂ k + 2^k` $2^{-k}$-mesh cubes for all
sufficiently large $k$. -/
theorem erratum_irrational_upper_transfer_false (m : ℕ) :
    let θ₀ : ℝ := 6 - Real.pi
    θ₀ ∈ Set.Ioo (Real.pi / 3) Real.pi ∧
      Irrational θ₀ ∧
      Irrational (dragonAlpha θ₀) ∧
      Irrational (dragonAlpha θ₀ / (2 * Real.pi)) ∧
      ∃ p q : ℕ, 0 < p ∧ 6 * p < q ∧ p.Coprime q ∧
        let α₂ : ℝ := (p : ℝ) / q * (2 * Real.pi)
        let θ₂ : ℝ := Real.pi - 2 * α₂
        θ₂ ∈ Set.Ioo (Real.pi / 3) Real.pi ∧
          dist (dragonX θ₂) (dragonX θ₀) < (2 : ℝ)⁻¹ ^ (m + 1) ∧
          ENNReal.ofReal (1 - Real.log (Real.cos α₂) / Real.log 2) <
            Metric.lowerBoxDim (dragonGraphX θ₀) ∧
          ∀ᶠ k : ℕ in atTop,
            ¬ Metric.HasMeshCover ((2 : ℝ)⁻¹ ^ k) (dragonGraphX θ₀)
                (dragonCoverCount θ₂ k + 2 ^ k) := by
  dsimp only
  obtain ⟨hθ₀_mem, hirr_θ, hirr_α, hirr_ratio⟩ := theta_zero_properties
  have hθ₀_Ioo : 6 - Real.pi ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) :=
    ⟨hθ₀_mem.1, hθ₀_mem.2.trans (by linarith [Real.pi_pos])⟩
  have hcont : ContinuousAt dragonX (6 - Real.pi) :=
    continuousOn_dragonX.continuousAt (isOpen_Ioo.mem_nhds hθ₀_Ioo)
  rcases Metric.continuousAt_iff.mp hcont ((2 : ℝ)⁻¹ ^ (m + 1)) (by positivity) with
    ⟨δ, hδ_pos, hball⟩
  let α₀ : ℝ := dragonAlpha (6 - Real.pi)
  have hα₀_pos : 0 < α₀ := by dsimp [α₀]; rw [dragonAlpha_def]; linarith [hθ₀_mem.2]
  have hα₀_lt : α₀ < Real.pi / 3 := by dsimp [α₀]; rw [dragonAlpha_def]; linarith [hθ₀_mem.1]
  let η : ℝ := min (δ / 2) (α₀ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (half_pos hα₀_pos)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have ha_nonneg : 0 ≤ (α₀ - η) / (2 * Real.pi) := by
    have hη_le : η ≤ α₀ / 2 := min_le_right _ _
    exact (div_pos (by linarith) h2pi_pos).le
  have hab : (α₀ - η) / (2 * Real.pi) < α₀ / (2 * Real.pi) :=
    div_lt_div_of_pos_right (by linarith) h2pi_pos
  have hb_le : α₀ / (2 * Real.pi) ≤ 1 / 6 := by
    rw [div_le_iff₀ h2pi_pos]
    linarith [hα₀_lt]
  obtain ⟨p, q, hp, hpq, hcop, hrat⟩ := exists_coprime_rat_in_Ioo ha_nonneg hab hb_le
  let α₂ : ℝ := (p : ℝ) / q * (2 * Real.pi)
  let θ₂ : ℝ := Real.pi - 2 * α₂
  have hα₂_lo : α₀ - η < α₂ := by
    have := (div_lt_iff₀ h2pi_pos).mp hrat.1
    dsimp [α₂]
    linarith
  have hα₂_hi : α₂ < α₀ := by
    have := (lt_div_iff₀ h2pi_pos).mp hrat.2
    dsimp [α₂]
    linarith
  have hα₂_pos : 0 < α₂ := by
    have hη_le : η ≤ α₀ / 2 := min_le_right _ _
    linarith
  have hα₂_lt : α₂ < Real.pi / 3 := hα₂_hi.trans hα₀_lt
  have hθ₂_mem : θ₂ ∈ Set.Ioo (Real.pi / 3) Real.pi := by
    dsimp [θ₂]
    exact ⟨by linarith, by linarith⟩
  have hdist_θ : dist θ₂ (6 - Real.pi) < δ := by
    rw [Real.dist_eq]
    have hdiff : θ₂ - (6 - Real.pi) = 2 * (α₀ - α₂) := by
      dsimp [θ₂, α₀]; rw [dragonAlpha_def]; ring
    rw [hdiff, abs_of_pos (by linarith)]
    have hη_δ : η ≤ δ / 2 := min_le_left _ _
    linarith
  have hdist_X : dist (dragonX θ₂) (dragonX (6 - Real.pi)) < (2 : ℝ)⁻¹ ^ (m + 1) :=
    hball hdist_θ
  have hdim_lt :
      1 - Real.log (Real.cos α₂) / Real.log 2 < 1 - Real.log (Real.cos α₀) / Real.log 2 :=
    dimFormula_strictAnti_on_Ioo hα₂_pos.le hα₂_hi hα₀_lt
  have hbox_lt :
      ENNReal.ofReal (1 - Real.log (Real.cos α₂) / Real.log 2) <
        Metric.lowerBoxDim (dragonGraphX (6 - Real.pi)) := by
    rw [lowerBoxDim_dragonGraphX hθ₀_Ioo]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [one_le_dimFormula hθ₀_Ioo])).mpr hdim_lt
  refine ⟨hθ₀_mem, hirr_θ, hirr_α, hirr_ratio, p, q, hp, hpq, hcop,
    hθ₂_mem, hdist_X, hbox_lt, ?_⟩
  have hθ₂_Ioo : θ₂ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) :=
    ⟨hθ₂_mem.1, hθ₂_mem.2.trans (by linarith [Real.pi_pos])⟩
  let u : ℕ → ℕ := fun k ↦ dragonCoverCount θ₂ k + 2 ^ k
  let w : ℕ → ℕ := dragonNonCoverCount (6 - Real.pi) (|Real.sin (2 * α₀)| / 2)
  have hu_tend :
      Tendsto (fun k : ℕ ↦ Real.log (u k : ℝ) / ((k : ℝ) * Real.log 2)) atTop
        (𝓝 (1 - Real.log (Real.cos α₂) / Real.log 2)) := by
    have hcov_tend :
        Tendsto (fun k : ℕ ↦ Real.log (dragonCoverCount θ₂ k : ℝ) / ((k : ℝ) * Real.log 2)) atTop
          (𝓝 (1 - Real.log (Real.cos α₂) / Real.log 2)) := by
      have hα₂_eq : dragonAlpha θ₂ = α₂ := dragonAlpha_pi_sub α₂
      simpa only [hα₂_eq] using tendsto_log_dragonCoverCount hθ₂_Ioo
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.log 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hlog2
    have hhi_tend :
        Tendsto
          (fun k : ℕ ↦
            Real.log 2 / ((k : ℝ) * Real.log 2) +
              Real.log (dragonCoverCount θ₂ k : ℝ) / ((k : ℝ) * Real.log 2))
          atTop (𝓝 (1 - Real.log (Real.cos α₂) / Real.log 2)) := by
      simpa only [zero_add] using
        (tendsto_const_nhds (x := Real.log 2) |>.div_atTop hden).add hcov_tend
    have hev_lo :
        ∀ᶠ k : ℕ in atTop,
          Real.log (dragonCoverCount θ₂ k : ℝ) / ((k : ℝ) * Real.log 2) ≤
            Real.log (u k : ℝ) / ((k : ℝ) * Real.log 2) := by
      filter_upwards [eventually_ge_atTop 1] with k hk1
      have hcov_pos : 0 < dragonCoverCount θ₂ k := by
        rw [dragonCoverCount_def]
        exact Nat.add_pos_right _ (pow_pos two_pos k)
      have hle : (dragonCoverCount θ₂ k : ℝ) ≤ (u k : ℝ) := by
        dsimp [u]; exact_mod_cast Nat.le_add_right _ (2 ^ k)
      exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hcov_pos) hle)
        (mul_nonneg (Nat.cast_nonneg k) hlog2.le)
    have hev_hi :
        ∀ᶠ k : ℕ in atTop,
          Real.log (u k : ℝ) / ((k : ℝ) * Real.log 2) ≤
            Real.log 2 / ((k : ℝ) * Real.log 2) +
              Real.log (dragonCoverCount θ₂ k : ℝ) / ((k : ℝ) * Real.log 2) := by
      filter_upwards [eventually_ge_atTop 1] with k hk1
      have h2k_le : 2 ^ k ≤ dragonCoverCount θ₂ k := by
        rw [dragonCoverCount_def]; exact Nat.le_add_left _ _
      have hu_pos : 0 < (u k : ℝ) := by
        dsimp [u]; positivity
      have hu_le : (u k : ℝ) ≤ 2 * (dragonCoverCount θ₂ k : ℝ) := by
        have hcast : (2 : ℝ) ^ k ≤ (dragonCoverCount θ₂ k : ℝ) := by exact_mod_cast h2k_le
        dsimp [u]
        push_cast
        linarith
      have hcov_pos : (0 : ℝ) < dragonCoverCount θ₂ k := by
        have : 0 < dragonCoverCount θ₂ k := by
          rw [dragonCoverCount_def]; exact Nat.add_pos_right _ (pow_pos two_pos k)
        exact_mod_cast this
      have hlog_le : Real.log (u k : ℝ) ≤ Real.log 2 + Real.log (dragonCoverCount θ₂ k : ℝ) :=
        (Real.log_le_log hu_pos hu_le).trans_eq (Real.log_mul two_ne_zero hcov_pos.ne')
      have hk_pos : 0 < (k : ℝ) * Real.log 2 := mul_pos (Nat.cast_pos.mpr hk1) hlog2
      rw [← add_div]
      exact div_le_div_of_nonneg_right hlog_le hk_pos.le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hcov_tend hhi_tend hev_lo hev_hi
  have hsin : Real.sin (2 * α₀) ≠ 0 := sin_two_mul_dragonAlpha_ne_zero hθ₀_Ioo hθ₀_mem.2.ne
  have hw_tend :
      Tendsto (fun k : ℕ ↦ Real.log (w k : ℝ) / ((k : ℝ) * Real.log 2)) atTop
        (𝓝 (1 - Real.log (Real.cos α₀) / Real.log 2)) :=
    tendsto_log_dragonNonCoverCount hθ₀_Ioo hθ₀_mem.2.ne (half_pos (abs_pos.mpr hsin))
  have huw : ∀ᶠ k : ℕ in atTop, u k ≤ w k :=
    eventually_le_of_tendsto_log_div_lt hdim_lt hu_tend hw_tend
  filter_upwards [huw, eventually_ge_atTop 1] with k hk_uw hk1 hcov
  exact not_hasMeshCover_dragonGraphX hθ₀_Ioo hθ₀_mem.2.ne hk1 (hcov.mono_count hk_uw)

end SourceErrataCounterexamples

end Papers.arxiv_2506_05541

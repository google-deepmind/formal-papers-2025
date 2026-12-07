module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Zhang, Tao Xiao, Weizong Wang, Bijiao
   He, "Numerical Error Analysis of the Poisson Equation under RHS Inaccuracies in
   Particle-in-Cell Simulations", arXiv:2510.17580 (v2), https://arxiv.org/abs/2510.17580, DOI:
   https://doi.org/10.3390/computation14010013. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17580.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# One-Dimensional Taylor Truncation Error Expansions

Quantitative Lagrange remainder bounds and `=O[𝓝[≠] 0]` asymptotic Taylor truncation expansions for
interior and near-boundary nodes in Section 3.1 of `arXiv:2510.17580v2` (*Numerical Error Analysis
of the Poisson Equation under RHS Inaccuracies in Particle-in-Cell Simulations*, Kai Zhang, Tao
Xiao, Weizong Wang, and Bijiao He), both with accurate RHS values and under uniform-ratio PIC RHS
inaccuracies `δ̄(θ)`.

## Main declarations

- `Papers.arxiv_2510_17580.interiorTruncationError1D_bound` and
  `Papers.arxiv_2510_17580.interiorTruncationError1D_isBigO`: fourth-order remainder bound and
  `τ_i = -(Δx² / 12) φ⁽⁴⁾(x) + O(Δx⁴)` interior expansion (`\label{eqn:tau1_linear}` context,
  Eq. (10a)).
- `Papers.arxiv_2510_17580.linearBoundaryLeftTruncationError_bound`,
  `Papers.arxiv_2510_17580.linearBoundaryLeftTruncationError_isBigO`, and
  `Papers.arxiv_2510_17580.linearBoundaryRightTruncationError_isBigO`: zeroth-order
  `((1 - θ) / 2) φ'' + O(Δx)` boundary truncation errors for the linear scheme without RHS
  inaccuracies.
- `Papers.arxiv_2510_17580.linearBoundaryLeftRhsTruncationError_isBigO` and
  `Papers.arxiv_2510_17580.linearBoundaryRightRhsTruncationError_isBigO`: reduced zeroth-order
  `((θ - θ²) / 2) φ'' + O(Δx)` boundary truncation errors for the linear scheme with PIC RHS
  inaccuracies.
- `Papers.arxiv_2510_17580.quadraticBoundaryLeftTruncationError_bound`,
  `Papers.arxiv_2510_17580.quadraticBoundaryLeftTruncationError_isBigO`, and
  `Papers.arxiv_2510_17580.quadraticBoundaryRightTruncationError_isBigO`: first-order
  `±((1 - θ) / 3) φ''' Δx + O(Δx²)` boundary truncation errors for the quadratic scheme without RHS
  inaccuracies.
- `Papers.arxiv_2510_17580.quadraticBoundaryLeftRhsTruncationError_isBigO` and
  `Papers.arxiv_2510_17580.quadraticBoundaryRightRhsTruncationError_isBigO`: zeroth-order
  degradation `(-1/2 θ² + θ - 1/2) φ'' + O(Δx)` of the quadratic scheme under PIC RHS
  inaccuracies (Section 3.1.2, lines 402–406).

## Source correspondence

- `KaiZhang_MainTEXT.tex`, Section 3.1.1 (lines 315–343): interior and linear near-boundary
  truncation expansions.
- `KaiZhang_MainTEXT.tex`, Section 3.1.2 (lines 390–408): quadratic near-boundary truncation
  expansions with and without RHS inaccuracies.

## Formalization Notes

None (minor sign conventions in Section 3.1 prose for `x_L - x_1` vs `x_1 - x_L` are purely
notational; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2510_17580

open scoped Asymptotics Topology
open Filter Set

/-! ### 1. Quantitative Lagrange Remainder Bounds for 1D Stencils -/

private lemma taylorWithinEval_eq_sum {f : ℝ → ℝ} {a x : ℝ} (n : ℕ) (hx : a ≠ x)
    (hf : ContDiffAt ℝ (n + 1) f a) :
    taylorWithinEval f n (Set.uIcc a x) a x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f a * (x - a) ^ k / (Nat.factorial k : ℝ) := by
  have hu : UniqueDiffOn ℝ (Set.uIcc a x) := uniqueDiffOn_uIcc hx
  have hmem : a ∈ Set.uIcc a x := Set.left_mem_uIcc
  have hid : ∀ k ≤ n, iteratedDerivWithin k f (Set.uIcc a x) a = iteratedDeriv k f a := by
    intro k hk
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hu
        (hf.of_le (by exact_mod_cast Nat.le_succ_of_le hk)) hmem]
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [hid k (Nat.lt_succ_iff.mp hk), smul_eq_mul]; ring

private lemma taylor_lagrange_bound_Icc {f : ℝ → ℝ} {a b x₀ y M : ℝ} (n : ℕ)
    (hx₀ : x₀ ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (hf : ContDiffOn ℝ (n + 1) f (Set.Icc a b)) (hfx₀ : ContDiffAt ℝ (n + 1) f x₀)
    (hM : ∀ t ∈ Set.Icc a b, |iteratedDeriv (n + 1) f t| ≤ M) :
    |f y - ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f x₀ * (y - x₀) ^ k / (Nat.factorial k : ℝ)| ≤
      M * |y - x₀| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  by_cases hyx₀ : y = x₀
  · subst hyx₀
    rw [Finset.sum_range_succ']
    simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, mul_zero, zero_div, Finset.sum_const_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, div_one, iteratedDeriv_zero, zero_add, abs_zero]
    positivity
  · have huIcc : Set.uIcc x₀ y ⊆ Set.Icc a b :=
      (convex_Icc a b).ordConnected.uIcc_subset hx₀ hy
    obtain ⟨ξ, hξ_mem, hξ⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (n := n) (Ne.symm hyx₀) (hf.mono huIcc)
    rw [taylorWithinEval_eq_sum n (Ne.symm hyx₀) hfx₀] at hξ
    have hξM : |iteratedDeriv (n + 1) f ξ| ≤ M :=
      hM ξ (huIcc ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩)
    rw [hξ, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    gcongr

private lemma exists_taylor_bound_nhds {f : ℝ → ℝ} {x₀ : ℝ} (n : ℕ)
    (hf : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f x₀) :
    ∃ C > 0, ∀ᶠ y in 𝓝 x₀,
      |f y - ∑ k ∈ Finset.range (n + 1),
          iteratedDeriv k f x₀ * (y - x₀) ^ k / (Nat.factorial k : ℝ)| ≤
        C * |y - x₀| ^ (n + 1) := by
  obtain ⟨u, hu_open, hx₀_u, hfu_raw⟩ := hf.contDiffOn' le_rfl (by simp)
  have hfu : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f u := by simpa using hfu_raw
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hu_open.mem_nhds hx₀_u)
  let δ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  let I := Set.Icc (x₀ - δ) (x₀ + δ)
  have hI_ball : I ⊆ Metric.ball x₀ r := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [I, δ] at ht
    constructor <;> linarith [ht.1, ht.2]
  have hfI : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f I := hfu.mono (hI_ball.trans hr_sub)
  have hcont : ContinuousOn (iteratedDeriv (n + 1) f) I := by
    have huI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
    refine (hfI.continuousOn_iteratedDerivWithin le_rfl huI).congr fun t ht ↦ ?_
    have hft : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f t :=
      hfu.contDiffAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (hI_ball ht)) hr_sub)
    exact (iteratedDerivWithin_eq_iteratedDeriv huI hft ht).symm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let C := max M 0 / (Nat.factorial (n + 1) : ℝ) + 1
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [Icc_mem_nhds (by linarith : x₀ - δ < x₀) (by linarith : x₀ < x₀ + δ)] with y hy
  have hb := taylor_lagrange_bound_Icc (M := max M 0) n
    ⟨by linarith, by linarith⟩ hy hfI hf fun t ht ↦ le_trans (hM t ht) (le_max_left M 0)
  have hnonneg : 0 ≤ |y - x₀| ^ (n + 1) := by positivity
  calc |f y - ∑ k ∈ Finset.range (n + 1),
          iteratedDeriv k f x₀ * (y - x₀) ^ k / (Nat.factorial k : ℝ)|
      ≤ max M 0 * |y - x₀| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := hb
    _ = (max M 0 / (Nat.factorial (n + 1) : ℝ)) * |y - x₀| ^ (n + 1) := by rw [mul_div_right_comm]
    _ ≤ C * |y - x₀| ^ (n + 1) := by dsimp only [C]; nlinarith

private lemma abs_weighted_sum_div_sq_le {a b r₁ r₂ B₁ B₂ d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hr₁ : |r₁| ≤ B₁) (hr₂ : |r₂| ≤ B₂) :
    |a * r₁ + b * r₂| / d ^ 2 ≤ (a * B₁ + b * B₂) / d ^ 2 := by
  gcongr
  calc |a * r₁ + b * r₂| ≤ |a * r₁| + |b * r₂| := abs_add_le _ _
    _ = a * |r₁| + b * |r₂| := by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
    _ ≤ a * B₁ + b * B₂ := by gcongr

private lemma interior_deg6_rem_id {φ : ℝ → ℝ} {x h : ℝ} (hh : h ≠ 0) :
    let Pp := ∑ k ∈ Finset.range 6, iteratedDeriv k φ x * h ^ k / (Nat.factorial k : ℝ)
    let Pm := ∑ k ∈ Finset.range 6, iteratedDeriv k φ x * (-h) ^ k / (Nat.factorial k : ℝ)
    iteratedDeriv 2 φ x - (φ (x - h) - 2 * φ x + φ (x + h)) / h ^ 2 -
        (-(h ^ 2 / 12) * iteratedDeriv 4 φ x) =
      -((φ (x + h) - Pp) + (φ (x - h) - Pm)) / h ^ 2 := by
  intro Pp Pm
  have hpoly :
      Pp + Pm - 2 * φ x =
        iteratedDeriv 2 φ x * h ^ 2 + (1 / 12 : ℝ) * iteratedDeriv 4 φ x * h ^ 4 := by
    dsimp only [Pp, Pm]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, iteratedDeriv_zero]
    norm_num [Nat.factorial]; ring
  have h1 :
      φ (x - h) - 2 * φ x + φ (x + h) =
        (φ (x + h) - Pp) + (φ (x - h) - Pm) + (Pp + Pm - 2 * φ x) := by ring
  rw [h1, hpoly]; field_simp; ring

private lemma linear_left_deg3_rem_id {φ : ℝ → ℝ} {x1 Δx θL : ℝ}
    (hΔx : Δx ≠ 0) (hθL : θL ≠ 0) :
    let PL := ∑ k ∈ Finset.range 3,
      iteratedDeriv k φ x1 * ((-θL) * Δx) ^ k / (Nat.factorial k : ℝ)
    let PR := ∑ k ∈ Finset.range 3, iteratedDeriv k φ x1 * Δx ^ k / (Nat.factorial k : ℝ)
    iteratedDeriv 2 φ x1 -
        (linearGhost θL (φ (x1 - θL * Δx)) (φ x1) - 2 * φ x1 + φ (x1 + Δx)) / Δx ^ 2 -
        (1 / 2 : ℝ) * (1 - θL) * iteratedDeriv 2 φ x1 =
      -(θL⁻¹ * (φ (x1 - θL * Δx) - PL) + 1 * (φ (x1 + Δx) - PR)) / Δx ^ 2 := by
  intro PL PR
  have hpoly :
      linearGhost θL PL (φ x1) - 2 * φ x1 + PR =
        ((θL + 1) / 2) * iteratedDeriv 2 φ x1 * Δx ^ 2 := by
    dsimp only [PL, PR]
    rw [linearGhost_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, iteratedDeriv_zero]
    norm_num [Nat.factorial]; field_simp; ring
  have h1 :
      linearGhost θL (φ (x1 - θL * Δx)) (φ x1) - 2 * φ x1 + φ (x1 + Δx) =
        θL⁻¹ * (φ (x1 - θL * Δx) - PL) + 1 * (φ (x1 + Δx) - PR) +
          (linearGhost θL PL (φ x1) - 2 * φ x1 + PR) := by
    simp only [linearGhost_apply]; field_simp; ring
  rw [h1, hpoly]; field_simp; ring

private lemma quadratic_left_deg4_rem_id {φ : ℝ → ℝ} {x1 Δx θL : ℝ}
    (hΔx : Δx ≠ 0) (hθL : θL ≠ 0) (hθL1 : 1 + θL ≠ 0) :
    let PL := ∑ k ∈ Finset.range 4,
      iteratedDeriv k φ x1 * ((-θL) * Δx) ^ k / (Nat.factorial k : ℝ)
    let PR := ∑ k ∈ Finset.range 4, iteratedDeriv k φ x1 * Δx ^ k / (Nat.factorial k : ℝ)
    iteratedDeriv 2 φ x1 -
        (quadraticGhost θL (φ (x1 - θL * Δx)) (φ x1) (φ (x1 + Δx)) -
          2 * φ x1 + φ (x1 + Δx)) / Δx ^ 2 -
        (-(1 - θL) / 3 * iteratedDeriv 3 φ x1 * Δx) =
      -(2 / (θL ^ 2 + θL) * (φ (x1 - θL * Δx) - PL) +
          2 / (1 + θL) * (φ (x1 + Δx) - PR)) / Δx ^ 2 := by
  intro PL PR
  have hfac : θL ^ 2 + θL = θL * (1 + θL) := by ring
  have hpoly :
      quadraticGhost θL PL (φ x1) PR - 2 * φ x1 + PR =
        iteratedDeriv 2 φ x1 * Δx ^ 2 +
          ((1 - θL) / 3) * iteratedDeriv 3 φ x1 * Δx ^ 3 := by
    dsimp only [PL, PR]
    rw [quadraticGhost_apply, hfac]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, iteratedDeriv_zero]
    norm_num [Nat.factorial]; field_simp; ring
  have h1 :
      quadraticGhost θL (φ (x1 - θL * Δx)) (φ x1) (φ (x1 + Δx)) -
          2 * φ x1 + φ (x1 + Δx) =
        2 / (θL ^ 2 + θL) * (φ (x1 - θL * Δx) - PL) +
          2 / (1 + θL) * (φ (x1 + Δx) - PR) +
          (quadraticGhost θL PL (φ x1) PR - 2 * φ x1 + PR) := by
    simp only [quadraticGhost_apply]; field_simp; ring
  rw [h1, hpoly]; field_simp; ring

/-- Quantitative fourth-order interior truncation remainder bound on `[x - h, x + h]`
(`KaiZhang_MainTEXT.tex`, Eq. (10a), line 317): if `φ` is `C⁶` on `[x - h, x + h]` with
`|φ⁽⁶⁾| ≤ M₆`, then
`|φ''(x) - (φ(x - h) - 2 φ(x) + φ(x + h)) / h² - (-(h² / 12) φ⁽⁴⁾(x))| ≤ (M₆ / 360) h⁴`. -/
theorem interiorTruncationError1D_bound {φ : ℝ → ℝ} {x h M₆ : ℝ}
    (hh : 0 < h) (hφ : ContDiffOn ℝ 6 φ (Set.Icc (x - h) (x + h)))
    (hM : ∀ t ∈ Set.Icc (x - h) (x + h), |iteratedDeriv 6 φ t| ≤ M₆) :
    |iteratedDeriv 2 φ x - (φ (x - h) - 2 * φ x + φ (x + h)) / h ^ 2 -
        (-(h ^ 2 / 12) * iteratedDeriv 4 φ x)| ≤
      (M₆ / 360) * h ^ 4 := by
  have hx : x ∈ Set.Icc (x - h) (x + h) := ⟨by linarith, by linarith⟩
  have hfx : ContDiffAt ℝ 6 φ x := hφ.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have hbp := taylor_lagrange_bound_Icc 5 hx ⟨by linarith, le_rfl⟩ hφ hfx hM
  have hbm := taylor_lagrange_bound_Icc 5 hx ⟨le_rfl, by linarith⟩ hφ hfx hM
  have hsub_p : x + h - x = h := by ring
  have hsub_m : x - h - x = -h := by ring
  have hfac6 : (Nat.factorial (5 + 1) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hsub_p, hfac6, abs_of_pos hh] at hbp
  rw [hsub_m, hfac6, abs_neg, abs_of_pos hh] at hbm
  rw [interior_deg6_rem_id hh.ne', abs_div, abs_neg, abs_pow, abs_of_pos hh]
  calc |(φ (x + h) - _) + (φ (x - h) - _)| / h ^ 2
      ≤ (|φ (x + h) - _| + |φ (x - h) - _|) / h ^ 2 := by gcongr; exact abs_add_le _ _
    _ ≤ (M₆ * h ^ 6 / 720 + M₆ * h ^ 6 / 720) / h ^ 2 := by gcongr
    _ = (M₆ / 360) * h ^ 4 := by have := hh.ne'; field_simp; ring

/-- Quantitative first-order truncation remainder bound at the left near-boundary node `x₁`
for the linear embedded scheme without RHS inaccuracies (`KaiZhang_MainTEXT.tex`, line 321). -/
theorem linearBoundaryLeftTruncationError_bound {φ : ℝ → ℝ} {x1 Δx θL M₃ : ℝ}
    (hΔx : 0 < Δx) (hθL : 0 < θL)
    (hφ : ContDiffOn ℝ 3 φ (Set.Icc (x1 - θL * Δx) (x1 + Δx)))
    (hM : ∀ t ∈ Set.Icc (x1 - θL * Δx) (x1 + Δx), |iteratedDeriv 3 φ t| ≤ M₃) :
    |iteratedDeriv 2 φ x1 -
        (linearGhost θL (φ (x1 - θL * Δx)) (φ x1) - 2 * φ x1 + φ (x1 + Δx)) / Δx ^ 2 -
        (1 / 2 : ℝ) * (1 - θL) * iteratedDeriv 2 φ x1| ≤
      (M₃ / 6) * (θL ^ 2 + 1) * Δx := by
  have hx1 : x1 ∈ Set.Icc (x1 - θL * Δx) (x1 + Δx) := ⟨by nlinarith, by linarith⟩
  have hfx1 : ContDiffAt ℝ 3 φ x1 := hφ.contDiffAt (Icc_mem_nhds (by nlinarith) (by linarith))
  have hbL := taylor_lagrange_bound_Icc 2 hx1 ⟨le_rfl, by nlinarith⟩ hφ hfx1 hM
  have hbR := taylor_lagrange_bound_Icc 2 hx1 ⟨by nlinarith, le_rfl⟩ hφ hfx1 hM
  have hsubL : x1 - θL * Δx - x1 = (-θL) * Δx := by ring
  have hsubR : x1 + Δx - x1 = Δx := by ring
  have hfac3 : (Nat.factorial (2 + 1) : ℝ) = 6 := by norm_num [Nat.factorial]
  have habsL : |(-θL) * Δx| = θL * Δx := by
    rw [abs_mul, abs_neg, abs_of_pos hθL, abs_of_pos hΔx]
  rw [hsubL, hfac3, habsL] at hbL
  rw [hsubR, hfac3, abs_of_pos hΔx] at hbR
  rw [linear_left_deg3_rem_id hΔx.ne' hθL.ne', abs_div, abs_neg, abs_pow, abs_of_pos hΔx]
  have hΔx_ne : Δx ≠ 0 := hΔx.ne'
  have hθL_ne : θL ≠ 0 := hθL.ne'
  calc |θL⁻¹ * (φ (x1 - θL * Δx) - _) + 1 * (φ (x1 + Δx) - _)| / Δx ^ 2
      ≤ (θL⁻¹ * (M₃ * (θL * Δx) ^ 3 / 6) + 1 * (M₃ * Δx ^ 3 / 6)) / Δx ^ 2 :=
        abs_weighted_sum_div_sq_le (inv_pos.mpr hθL) zero_lt_one hΔx hbL hbR
    _ = (M₃ / 6) * (θL ^ 2 + 1) * Δx := by field_simp

/-- Quantitative second-order truncation remainder bound at the left near-boundary node `x₁`
for the quadratic embedded scheme without RHS inaccuracies (`KaiZhang_MainTEXT.tex`, line 392). -/
theorem quadraticBoundaryLeftTruncationError_bound {φ : ℝ → ℝ} {x1 Δx θL M₄ : ℝ}
    (hΔx : 0 < Δx) (hθL : 0 < θL)
    (hφ : ContDiffOn ℝ 4 φ (Set.Icc (x1 - θL * Δx) (x1 + Δx)))
    (hM : ∀ t ∈ Set.Icc (x1 - θL * Δx) (x1 + Δx), |iteratedDeriv 4 φ t| ≤ M₄) :
    |iteratedDeriv 2 φ x1 -
        (quadraticGhost θL (φ (x1 - θL * Δx)) (φ x1) (φ (x1 + Δx)) -
          2 * φ x1 + φ (x1 + Δx)) / Δx ^ 2 -
        (-(1 - θL) / 3 * iteratedDeriv 3 φ x1 * Δx)| ≤
      (M₄ / 12) * (θL ^ 3 / (1 + θL) + 1 / (1 + θL)) * Δx ^ 2 := by
  have hx1 : x1 ∈ Set.Icc (x1 - θL * Δx) (x1 + Δx) := ⟨by nlinarith, by linarith⟩
  have hfx1 : ContDiffAt ℝ 4 φ x1 := hφ.contDiffAt (Icc_mem_nhds (by nlinarith) (by linarith))
  have hbL := taylor_lagrange_bound_Icc 3 hx1 ⟨le_rfl, by nlinarith⟩ hφ hfx1 hM
  have hbR := taylor_lagrange_bound_Icc 3 hx1 ⟨by nlinarith, le_rfl⟩ hφ hfx1 hM
  have hsubL : x1 - θL * Δx - x1 = (-θL) * Δx := by ring
  have hsubR : x1 + Δx - x1 = Δx := by ring
  have hfac4 : (Nat.factorial (3 + 1) : ℝ) = 24 := by norm_num [Nat.factorial]
  have habsL : |(-θL) * Δx| = θL * Δx := by
    rw [abs_mul, abs_neg, abs_of_pos hθL, abs_of_pos hΔx]
  rw [hsubL, hfac4, habsL] at hbL
  rw [hsubR, hfac4, abs_of_pos hΔx] at hbR
  have hθL1_ne : 1 + θL ≠ 0 := by linarith
  rw [quadratic_left_deg4_rem_id hΔx.ne' hθL.ne' hθL1_ne, abs_div, abs_neg, abs_pow, abs_of_pos hΔx]
  have hΔx_ne : Δx ≠ 0 := hΔx.ne'
  have hθL_ne : θL ≠ 0 := hθL.ne'
  calc |2 / (θL ^ 2 + θL) * (φ (x1 - θL * Δx) - _) +
          2 / (1 + θL) * (φ (x1 + Δx) - _)| / Δx ^ 2
      ≤ (2 / (θL ^ 2 + θL) * (M₄ * (θL * Δx) ^ 4 / 24) +
          2 / (1 + θL) * (M₄ * Δx ^ 4 / 24)) / Δx ^ 2 :=
        abs_weighted_sum_div_sq_le (by positivity) (by positivity) hΔx hbL hbR
    _ = (M₄ / 12) * (θL ^ 3 / (1 + θL) + 1 / (1 + θL)) * Δx ^ 2 := by field_simp; ring

/-! ### 2. Asymptotic `=O[𝓝[≠] 0]` 1D Truncation Error Expansions -/

private lemma eventually_taylor_shift {φ : ℝ → ℝ} {x₀ c : ℝ} (n : ℕ)
    (hf : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) φ x₀) :
    ∃ C > 0, ∀ᶠ Δx in 𝓝[≠] (0 : ℝ),
      |φ (x₀ + c * Δx) -
          ∑ k ∈ Finset.range (n + 1),
            iteratedDeriv k φ x₀ * (c * Δx) ^ k / (Nat.factorial k : ℝ)| ≤
        C * |Δx| ^ (n + 1) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_taylor_bound_nhds n hf
  have htend : Tendsto (fun Δx : ℝ ↦ x₀ + c * Δx) (𝓝[≠] 0) (𝓝 x₀) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have h0 : x₀ + c * (0 : ℝ) = x₀ := by ring
    conv_rhs => rw [← h0]
    exact tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_id : Tendsto (fun Δx : ℝ ↦ Δx) (𝓝 0) (𝓝 0)))
  refine ⟨C₀ * |c| ^ (n + 1) + 1, by positivity, ?_⟩
  filter_upwards [htend hC₀] with Δx hΔx
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hΔx
  have hsub : x₀ + c * Δx - x₀ = c * Δx := by ring
  rw [hsub, abs_mul, mul_pow] at hΔx
  have hnonneg : 0 ≤ |Δx| ^ (n + 1) := by positivity
  calc |φ (x₀ + c * Δx) -
          ∑ k ∈ Finset.range (n + 1),
            iteratedDeriv k φ x₀ * (c * Δx) ^ k / (Nat.factorial k : ℝ)|
      ≤ C₀ * (|c| ^ (n + 1) * |Δx| ^ (n + 1)) := hΔx
    _ ≤ (C₀ * |c| ^ (n + 1) + 1) * |Δx| ^ (n + 1) := by nlinarith

private lemma tendsto_neg_nhdsWithin_zero :
    Tendsto (fun Δx : ℝ ↦ -Δx) (𝓝[≠] (0 : ℝ)) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using ((tendsto_id : Tendsto (fun x : ℝ ↦ x) (𝓝 0) (𝓝 0)).neg.mono_left
        nhdsWithin_le_nhds),
      eventually_nhdsWithin_of_forall fun _ hΔx ↦ neg_ne_zero.mpr hΔx⟩

/-- **Interior 1D truncation error expansion (`KaiZhang_MainTEXT.tex`, Eq. (10a), line 317)**:
for a `C⁶` solution `φ` at an interior node `x`,
`τ_i = φ''(x) - (φ(x - Δx) - 2 φ(x) + φ(x + Δx)) / Δx² = -(Δx² / 12) φ⁽⁴⁾(x) + O(Δx⁴)`. -/
theorem interiorTruncationError1D_isBigO {φ : ℝ → ℝ} {x : ℝ} (hφ : ContDiffAt ℝ 6 φ x) :
    (fun Δx : ℝ ↦
        iteratedDeriv 2 φ x - (φ (x - Δx) - 2 * φ x + φ (x + Δx)) / Δx ^ 2 -
          (-(Δx ^ 2 / 12) * iteratedDeriv 4 φ x)) =O[𝓝[≠] 0]
      (fun Δx : ℝ ↦ Δx ^ 4) := by
  obtain ⟨Cp, _, hCp⟩ := eventually_taylor_shift (c := 1) 5 hφ
  obtain ⟨Cm, _, hCm⟩ := eventually_taylor_shift (c := -1) 5 hφ
  rw [Asymptotics.isBigO_iff]
  refine ⟨Cp + Cm, ?_⟩
  filter_upwards [hCp, hCm, eventually_nhdsWithin_of_forall fun _ h ↦ h] with Δx h1 h2 hΔx
  have hxp : x + 1 * Δx = x + Δx := by ring
  have hxm : x + (-1) * Δx = x - Δx := by ring
  rw [hxp] at h1; rw [hxm] at h2
  simp only [one_mul, neg_one_mul] at h1 h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, interior_deg6_rem_id hΔx, abs_div, abs_neg, abs_pow,
    abs_pow]
  have hΔx_pos : 0 < |Δx| := abs_pos.mpr hΔx
  calc |(φ (x + Δx) - _) + (φ (x - Δx) - _)| / |Δx| ^ 2
      ≤ (|φ (x + Δx) - _| + |φ (x - Δx) - _|) / |Δx| ^ 2 := by gcongr; exact abs_add_le _ _
    _ ≤ (Cp * |Δx| ^ 6 + Cm * |Δx| ^ 6) / |Δx| ^ 2 := by gcongr
    _ = (Cp + Cm) * |Δx| ^ 4 := by field_simp

/-- Second-order `O(Δx²)` interior consistency corollary (`ContDiffAt ℝ 4 φ x`). -/
theorem interiorTruncationError1D_secondOrder_isBigO {φ : ℝ → ℝ} {x : ℝ}
    (hφ : ContDiffAt ℝ 4 φ x) :
    (fun Δx : ℝ ↦
        iteratedDeriv 2 φ x - (φ (x - Δx) - 2 * φ x + φ (x + Δx)) / Δx ^ 2) =O[𝓝[≠] 0]
      (fun Δx : ℝ ↦ Δx ^ 2) := by
  obtain ⟨Cp, _, hCp⟩ := eventually_taylor_shift (c := 1) 3 hφ
  obtain ⟨Cm, _, hCm⟩ := eventually_taylor_shift (c := -1) 3 hφ
  rw [Asymptotics.isBigO_iff]
  refine ⟨Cp + Cm, ?_⟩
  filter_upwards [hCp, hCm, eventually_nhdsWithin_of_forall fun _ h ↦ h] with Δx h1 h2 hΔx
  have hxp : x + 1 * Δx = x + Δx := by ring
  have hxm : x + (-1) * Δx = x - Δx := by ring
  rw [hxp] at h1; rw [hxm] at h2
  simp only [one_mul, neg_one_mul] at h1 h2
  let Pp := ∑ k ∈ Finset.range 4, iteratedDeriv k φ x * Δx ^ k / (Nat.factorial k : ℝ)
  let Pm := ∑ k ∈ Finset.range 4, iteratedDeriv k φ x * (-Δx) ^ k / (Nat.factorial k : ℝ)
  have hpoly : Pp + Pm - 2 * φ x = iteratedDeriv 2 φ x * Δx ^ 2 := by
    dsimp only [Pp, Pm]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, iteratedDeriv_zero]
    norm_num [Nat.factorial]; ring
  have hΔx_ne : Δx ≠ 0 := hΔx
  have hrem_id :
      iteratedDeriv 2 φ x - (φ (x - Δx) - 2 * φ x + φ (x + Δx)) / Δx ^ 2 =
        -((φ (x + Δx) - Pp) + (φ (x - Δx) - Pm)) / Δx ^ 2 := by
    have ha :
        φ (x - Δx) - 2 * φ x + φ (x + Δx) =
          (φ (x + Δx) - Pp) + (φ (x - Δx) - Pm) + (Pp + Pm - 2 * φ x) := by ring
    rw [ha, hpoly]; field_simp; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hrem_id, abs_div, abs_neg, abs_pow]
  have hΔx_pos : 0 < |Δx| := abs_pos.mpr hΔx
  calc |(φ (x + Δx) - Pp) + (φ (x - Δx) - Pm)| / |Δx| ^ 2
      ≤ (|φ (x + Δx) - Pp| + |φ (x - Δx) - Pm|) / |Δx| ^ 2 := by gcongr; exact abs_add_le _ _
    _ ≤ (Cp * |Δx| ^ 4 + Cm * |Δx| ^ 4) / |Δx| ^ 2 := by gcongr
    _ = (Cp + Cm) * |Δx| ^ 2 := by field_simp

/-- **Left near-boundary truncation error expansion for the linear scheme WITHOUT RHS
inaccuracies (`KaiZhang_MainTEXT.tex`, line 321)**:
`τ_1 = (1/2)(1 - θ_L) φ''(x_1) + O(Δx)`. -/
theorem linearBoundaryLeftTruncationError_isBigO {φ : ℝ → ℝ} {x1 θL : ℝ}
    (hθL : 0 < θL) (hφ : ContDiffAt ℝ 3 φ x1) :
    (fun Δx : ℝ ↦
        iteratedDeriv 2 φ x1 -
          (linearGhost θL (φ (x1 - θL * Δx)) (φ x1) - 2 * φ x1 + φ (x1 + Δx)) / Δx ^ 2 -
          (1 / 2 : ℝ) * (1 - θL) * iteratedDeriv 2 φ x1) =O[𝓝[≠] 0]
      (fun Δx : ℝ ↦ Δx) := by
  obtain ⟨CL, _, hCL⟩ := eventually_taylor_shift (c := -θL) 2 hφ
  obtain ⟨CR, _, hCR⟩ := eventually_taylor_shift (c := 1) 2 hφ
  rw [Asymptotics.isBigO_iff]
  refine ⟨θL⁻¹ * CL + 1 * CR, ?_⟩
  filter_upwards [hCL, hCR, eventually_nhdsWithin_of_forall fun _ h ↦ h] with Δx h1 h2 hΔx
  have hxL : x1 + (-θL) * Δx = x1 - θL * Δx := by ring
  have hxR : x1 + 1 * Δx = x1 + Δx := by ring
  rw [hxL] at h1
  rw [hxR, one_mul] at h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, linear_left_deg3_rem_id hΔx hθL.ne', abs_div,
    abs_neg, abs_pow]
  have hΔx_pos : 0 < |Δx| := abs_pos.mpr hΔx
  calc |θL⁻¹ * (φ (x1 - θL * Δx) - _) + 1 * (φ (x1 + Δx) - _)| / |Δx| ^ 2
      ≤ (θL⁻¹ * (CL * |Δx| ^ 3) + 1 * (CR * |Δx| ^ 3)) / |Δx| ^ 2 :=
        abs_weighted_sum_div_sq_le (inv_pos.mpr hθL) zero_lt_one hΔx_pos h1 h2
    _ = (θL⁻¹ * CL + 1 * CR) * |Δx| := by field_simp

/-- **Right near-boundary truncation error expansion for the linear scheme WITHOUT RHS
inaccuracies (`KaiZhang_MainTEXT.tex`, line 325)**:
`τ_{N-1} = (1/2)(1 - θ_R) φ''(x_{N-1}) + O(Δx)`. -/
theorem linearBoundaryRightTruncationError_isBigO {φ : ℝ → ℝ} {xNm1 θR : ℝ}
    (hθR : 0 < θR) (hφ : ContDiffAt ℝ 3 φ xNm1) :
    (fun Δx : ℝ ↦
        iteratedDeriv 2 φ xNm1 -
          (φ (xNm1 - Δx) - 2 * φ xNm1 +
            linearGhost θR (φ (xNm1 + θR * Δx)) (φ xNm1)) / Δx ^ 2 -
          (1 / 2 : ℝ) * (1 - θR) * iteratedDeriv 2 φ xNm1) =O[𝓝[≠] 0]
      (fun Δx : ℝ ↦ Δx) := by
  have hneg : (fun Δx : ℝ ↦ -Δx) =O[𝓝[≠] 0] (fun Δx : ℝ ↦ Δx) := by
    rw [Asymptotics.isBigO_iff]
    exact ⟨1, Eventually.of_forall fun Δx ↦ by simp⟩
  have hleft :=
    (linearBoundaryLeftTruncationError_isBigO (x1 := xNm1) hθR hφ).comp_tendsto
      tendsto_neg_nhdsWithin_zero
  refine (hleft.trans hneg).congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun Δx ↦ ?_
  dsimp only [Function.comp_def]
  have hx1 : xNm1 - θR * -Δx = xNm1 + θR * Δx := by ring
  have hx2 : xNm1 + -Δx = xNm1 - Δx := by ring
  rw [hx1, hx2]; ring

/-- **Left near-boundary truncation error expansion for the linear scheme WITH uniform-ratio
RHS inaccuracies (`\label{eqn:tau1_linear}`, line 337)**:
`τ_1 = ((θ_L - θ_L²) / 2) φ''(x_1) + O(Δx)`. -/
theorem linearBoundaryLeftRhsTruncationError_isBigO {φ : ℝ → ℝ} {x1 θL : ℝ}
    (hθL : 0 < θL) (hφ : ContDiffAt ℝ 3 φ x1) :
    (fun Δx : ℝ ↦
        uniformRhsRatio1D θL * iteratedDeriv 2 φ x1 -
          (linearGhost θL (φ (x1 - θL * Δx)) (φ x1) - 2 * φ x1 + φ (x1 + Δx)) / Δx ^ 2 -
          ((θL - θL ^ 2) / 2) * iteratedDeriv 2 φ x1) =O[𝓝[≠] 0]
      (fun Δx : ℝ ↦ Δx) := by
  have hbase := linearBoundaryLeftTruncationError_isBigO (x1 := x1) hθL hφ
  refine hbase.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun Δx ↦ ?_
  rw [uniformRhsRatio1D_apply]; ring

/-- **Right near-boundary truncation error expansion for the linear scheme WITH uniform-ratio
RHS inaccuracies (`\label{tau_n-1_linear}`, line 342)**:
`τ_{N-1} = ((θ_R - θ_R²) / 2) φ''(x_{N-1}) + O(Δx)`. -/
theorem linearBoundaryRightRhsTruncationError_isBigO {φ : ℝ → ℝ} {xNm1 θR : ℝ}
    (hθR : 0 < θR) (hφ : ContDiffAt ℝ 3 φ xNm1) :
    (fun Δx : ℝ ↦
        uniformRhsRatio1D θR * iteratedDeriv 2 φ xNm1 -
          (φ (xNm1 - Δx) - 2 * φ xNm1 +
            linearGhost θR (φ (xNm1 + θR * Δx)) (φ xNm1)) / Δx ^ 2 -
          ((θR - θR ^ 2) / 2) * iteratedDeriv 2 φ xNm1) =O[𝓝[≠] 0]
      (fun Δx : ℝ ↦ Δx) := by
  have hbase := linearBoundaryRightTruncationError_isBigO (xNm1 := xNm1) hθR hφ
  refine hbase.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun Δx ↦ ?_
  rw [uniformRhsRatio1D_apply]; ring

/-- **Left near-boundary truncation error expansion for the quadratic scheme WITHOUT RHS
inaccuracies (`KaiZhang_MainTEXT.tex`, line 392)**:
`τ_1 = -((1 - θ_L) / 3) φ'''(x_1) Δx + O(Δx²)`. -/
theorem quadraticBoundaryLeftTruncationError_isBigO {φ : ℝ → ℝ} {x1 θL : ℝ}
    (hθL : 0 < θL) (hφ : ContDiffAt ℝ 4 φ x1) :
    (fun Δx : ℝ ↦
        iteratedDeriv 2 φ x1 -
          (quadraticGhost θL (φ (x1 - θL * Δx)) (φ x1) (φ (x1 + Δx)) -
            2 * φ x1 + φ (x1 + Δx)) / Δx ^ 2 -
          (-(1 - θL) / 3 * iteratedDeriv 3 φ x1 * Δx)) =O[𝓝[≠] 0]
      (fun Δx : ℝ ↦ Δx ^ 2) := by
  obtain ⟨CL, _, hCL⟩ := eventually_taylor_shift (c := -θL) 3 hφ
  obtain ⟨CR, _, hCR⟩ := eventually_taylor_shift (c := 1) 3 hφ
  have hθL1_ne : 1 + θL ≠ 0 := by linarith
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 / (θL ^ 2 + θL) * CL + 2 / (1 + θL) * CR, ?_⟩
  filter_upwards [hCL, hCR, eventually_nhdsWithin_of_forall fun _ h ↦ h] with Δx h1 h2 hΔx
  have hxL : x1 + (-θL) * Δx = x1 - θL * Δx := by ring
  have hxR : x1 + 1 * Δx = x1 + Δx := by ring
  rw [hxL] at h1
  rw [hxR, one_mul] at h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, quadratic_left_deg4_rem_id hΔx hθL.ne' hθL1_ne,
    abs_div, abs_neg, abs_pow]
  have hΔx_pos : 0 < |Δx| := abs_pos.mpr hΔx
  calc |2 / (θL ^ 2 + θL) * (φ (x1 - θL * Δx) - _) +
          2 / (1 + θL) * (φ (x1 + Δx) - _)| / |Δx| ^ 2
      ≤ (2 / (θL ^ 2 + θL) * (CL * |Δx| ^ 4) +
          2 / (1 + θL) * (CR * |Δx| ^ 4)) / |Δx| ^ 2 :=
        abs_weighted_sum_div_sq_le (by positivity) (by positivity) hΔx_pos h1 h2
    _ = (2 / (θL ^ 2 + θL) * CL + 2 / (1 + θL) * CR) * |Δx| ^ 2 := by field_simp

/-- **Right near-boundary truncation error expansion for the quadratic scheme WITHOUT RHS
inaccuracies (`KaiZhang_MainTEXT.tex`, line 396)**:
`τ_{N-1} = ((1 - θ_R) / 3) φ'''(x_{N-1}) Δx + O(Δx²)`. -/
theorem quadraticBoundaryRightTruncationError_isBigO {φ : ℝ → ℝ} {xNm1 θR : ℝ}
    (hθR : 0 < θR) (hφ : ContDiffAt ℝ 4 φ xNm1) :
    (fun Δx : ℝ ↦
        iteratedDeriv 2 φ xNm1 -
          (φ (xNm1 - Δx) - 2 * φ xNm1 +
            quadraticGhost θR (φ (xNm1 + θR * Δx)) (φ xNm1) (φ (xNm1 - Δx))) / Δx ^ 2 -
          ((1 - θR) / 3 * iteratedDeriv 3 φ xNm1 * Δx)) =O[𝓝[≠] 0]
      (fun Δx : ℝ ↦ Δx ^ 2) := by
  have hneg_sq : (fun Δx : ℝ ↦ (-Δx) ^ 2) =O[𝓝[≠] 0] (fun Δx : ℝ ↦ Δx ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    exact ⟨1, Eventually.of_forall fun Δx ↦ by simp⟩
  have hleft :=
    (quadraticBoundaryLeftTruncationError_isBigO (x1 := xNm1) hθR hφ).comp_tendsto
      tendsto_neg_nhdsWithin_zero
  refine (hleft.trans hneg_sq).congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun Δx ↦ ?_
  dsimp only [Function.comp_def]
  have hx1 : xNm1 - θR * -Δx = xNm1 + θR * Δx := by ring
  have hx2 : xNm1 + -Δx = xNm1 - Δx := by ring
  rw [hx1, hx2]; ring

/-- **Left near-boundary truncation error expansion for the quadratic scheme WITH uniform-ratio
RHS inaccuracies (`KaiZhang_MainTEXT.tex`, Eq. on line 402)**:
`τ_1 = (-1/2 θ_L² + θ_L - 1/2) φ''(x_1) - ((1 - θ_L) / 3) φ'''(x_1) Δx + O(Δx²)`,
demonstrating zeroth-order degradation under RHS inaccuracies. -/
theorem quadraticBoundaryLeftRhsTruncationError_isBigO {φ : ℝ → ℝ} {x1 θL : ℝ}
    (hθL : 0 < θL) (hφ : ContDiffAt ℝ 4 φ x1) :
    (fun Δx : ℝ ↦
        uniformRhsRatio1D θL * iteratedDeriv 2 φ x1 -
          (quadraticGhost θL (φ (x1 - θL * Δx)) (φ x1) (φ (x1 + Δx)) -
            2 * φ x1 + φ (x1 + Δx)) / Δx ^ 2 -
          ((-(1 / 2 : ℝ) * θL ^ 2 + θL - 1 / 2) * iteratedDeriv 2 φ x1 -
            (1 - θL) / 3 * iteratedDeriv 3 φ x1 * Δx)) =O[𝓝[≠] 0]
      (fun Δx : ℝ ↦ Δx ^ 2) := by
  have hbase := quadraticBoundaryLeftTruncationError_isBigO (x1 := x1) hθL hφ
  refine hbase.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun Δx ↦ ?_
  rw [uniformRhsRatio1D_apply]; ring

/-- Sharp `O(Δx²)` right near-boundary truncation error expansion for the quadratic scheme WITH
uniform-ratio RHS inaccuracies. -/
theorem quadraticBoundaryRightRhsTruncationError_sharp_isBigO {φ : ℝ → ℝ} {xNm1 θR : ℝ}
    (hθR : 0 < θR) (hφ : ContDiffAt ℝ 4 φ xNm1) :
    (fun Δx : ℝ ↦
        uniformRhsRatio1D θR * iteratedDeriv 2 φ xNm1 -
          (φ (xNm1 - Δx) - 2 * φ xNm1 +
            quadraticGhost θR (φ (xNm1 + θR * Δx)) (φ xNm1) (φ (xNm1 - Δx))) / Δx ^ 2 -
          ((-(1 / 2 : ℝ) * θR ^ 2 + θR - 1 / 2) * iteratedDeriv 2 φ xNm1 +
            (1 - θR) / 3 * iteratedDeriv 3 φ xNm1 * Δx)) =O[𝓝[≠] 0]
      (fun Δx : ℝ ↦ Δx ^ 2) := by
  have hbase := quadraticBoundaryRightTruncationError_isBigO (xNm1 := xNm1) hθR hφ
  refine hbase.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun Δx ↦ ?_
  rw [uniformRhsRatio1D_apply]; ring

/-- **Right near-boundary truncation error expansion for the quadratic scheme WITH uniform-ratio
RHS inaccuracies (`KaiZhang_MainTEXT.tex`, Eq. on line 406)**:
`τ_{N-1} = (-1/2 θ_R² + θ_R - 1/2) φ''(x_{N-1}) + O(Δx)`. -/
theorem quadraticBoundaryRightRhsTruncationError_isBigO {φ : ℝ → ℝ} {xNm1 θR : ℝ}
    (hθR : 0 < θR) (hφ : ContDiffAt ℝ 4 φ xNm1) :
    (fun Δx : ℝ ↦
        uniformRhsRatio1D θR * iteratedDeriv 2 φ xNm1 -
          (φ (xNm1 - Δx) - 2 * φ xNm1 +
            quadraticGhost θR (φ (xNm1 + θR * Δx)) (φ xNm1) (φ (xNm1 - Δx))) / Δx ^ 2 -
          (-(1 / 2 : ℝ) * θR ^ 2 + θR - 1 / 2) * iteratedDeriv 2 φ xNm1) =O[𝓝[≠] 0]
      (fun Δx : ℝ ↦ Δx) := by
  have hsharp := quadraticBoundaryRightRhsTruncationError_sharp_isBigO (xNm1 := xNm1) hθR hφ
  have hlin_term :
      (fun Δx : ℝ ↦ (1 - θR) / 3 * iteratedDeriv 3 φ xNm1 * Δx) =O[𝓝[≠] 0]
        (fun Δx : ℝ ↦ Δx) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨|(1 - θR) / 3 * iteratedDeriv 3 φ xNm1|, Eventually.of_forall fun Δx ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have hquad_to_lin : (fun Δx : ℝ ↦ Δx ^ 2) =O[𝓝[≠] 0] (fun Δx : ℝ ↦ Δx) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)
    filter_upwards [hball] with Δx hΔx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hΔx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq]
    nlinarith [abs_nonneg Δx]
  have hsum := (hsharp.trans hquad_to_lin).add hlin_term
  refine hsum.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun Δx ↦ ?_
  dsimp only; ring

end Papers.arxiv_2510_17580

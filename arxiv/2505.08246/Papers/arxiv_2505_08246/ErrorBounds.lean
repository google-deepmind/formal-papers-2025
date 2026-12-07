module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Brokman, Itay Gershon, Amit
   Giloni, Omer Hofman, Roman Vainshtein, Hisashi Kojima, Guy Gilboa, "Identifying Memorization
   of Diffusion Models through $p$-Laplace Analysis: Estimators, Bounds and Applications",
   arXiv:2505.08246, https://arxiv.org/abs/2505.08246v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jonathan Brokman, Itay Gershon, Amit Giloni,
Omer Hofman, Roman Vainshtein, Hisashi Kojima, Guy Gilboa, "Identifying Memorization of Diffusion
Models through p-Laplace Analysis: Estimators, Bounds and Applications", arXiv:2505.08246 (v2),
https://arxiv.org/abs/2505.08246v2. Original paper copyright (c) 2025-2026 the author(s), licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, Disclaimer
of Warranties and Limitation of Liability, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2505_08246.PLaplaceEstimators

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Error Bounds for Boundary `p`-Laplace Estimators (Proposition 1 and Appendix A)

This module formalizes Section 3.5 (Proposition 1) and Appendix A (Proof of Proposition 1) of
Brokman et al., *Identifying Memorization of Diffusion Models through `p`-Laplace Analysis:
Estimators, Bounds and Applications* (`arXiv:2505.08246v2`):

1. **Appendix A directional flux function `F(x) = ‖x‖^k ⟪x, n⟫`, exact gradient, annulus bounds,
   and Mean Value Theorem** (Appendix A lines 675–727):
   * `directionalPLaplaceFlux`, `hasFDerivAt_directionalPLaplaceFlux`,
     `hasGradientAt_directionalPLaplaceFlux`, `gradient_directionalPLaplaceFlux`.
   * `norm_gradient_directionalPLaplaceFlux_le`: `‖∇F(x)‖ ≤ ‖x‖^k (1 + |k|)` when `‖n‖ = 1`.
   * `norm_gradient_directionalPLaplaceFlux_le_of_nonneg` (Case 1: `k ≥ 0`) and
     `norm_gradient_directionalPLaplaceFlux_le_of_neg` (Case 2: `k < 0`).
   * `exists_mem_Ioo_directionalPLaplaceFlux_sub_eq`,
     `exists_mem_Ioo_abs_directionalPLaplaceFlux_sub_le`, and
     `erratum_appendixA_mvt_equality_false` (disproving the printed equality on Appendix A line 686
     while establishing the repaired MVT + Cauchy–Schwarz inequality).
2. **Error bound constants and Proposition 1** (Section 3.5 lines 416–436 and Appendix A lines
   644–738):
   * `pointwisePLaplaceErrorBound` (Appendix A Eq. (17)) and `pLaplaceErrorBound`
     (Section 3.5 Eq. (13)).
   * **Proposition 1** proved with 1-to-1 hypotheses `(a)`, `(b)`, `(c)` for:
     - the pointwise sphere integrand (`abs_inner_pLaplaceVec_sub_le_pointwisePLaplaceErrorBound`),
     - the combined sphere integral (`abs_inv_ballVolume_mul_integral_sub_le_pLaplaceErrorBound`),
     - measurable, `ContinuousOn`, and continuous score fields
       (`abs_avgBoundaryPLaplace_sub_le_pLaplaceErrorBound_of_aestronglyMeasurable`,
        `abs_avgBoundaryPLaplace_sub_le_pLaplaceErrorBound_of_continuousOn`,
        `abs_avgBoundaryPLaplace_sub_le_pLaplaceErrorBound`),
     - the volume-averaged estimator via Gauss–Green
       (`abs_avgVolumePLaplace_sub_le_pLaplaceErrorBound`),
     - the discrete Monte Carlo boundary estimator Eq. (11)
       (`abs_mcBoundaryPLaplace_sub_le_pLaplaceErrorBound`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2505_08246`:

* `directionalPLaplaceFlux`, `hasFDerivAt_directionalPLaplaceFlux`,
  `hasGradientAt_directionalPLaplaceFlux`, `gradient_directionalPLaplaceFlux`,
  `norm_gradient_directionalPLaplaceFlux_le`,
  `norm_gradient_directionalPLaplaceFlux_le_of_nonneg`,
  `norm_gradient_directionalPLaplaceFlux_le_of_neg`,
  `exists_mem_Ioo_directionalPLaplaceFlux_sub_eq`,
  `exists_mem_Ioo_abs_directionalPLaplaceFlux_sub_le`, `erratum_appendixA_mvt_equality_false`
* `pointwisePLaplaceErrorBound`, `pLaplaceErrorBound`,
  `pLaplaceErrorBound_eq_mul_pointwisePLaplaceErrorBound`,
  `pLaplaceErrorBound_eq_dim_div_radius_mul`
* `abs_inner_pLaplaceVec_sub_le_of_segment_annulus`,
  `abs_inner_pLaplaceVec_sub_le_pointwisePLaplaceErrorBound`,
  `abs_inv_ballVolume_mul_integral_sub_le_pLaplaceErrorBound`,
  `abs_avgBoundaryPLaplace_sub_le_pLaplaceErrorBound_of_aestronglyMeasurable`,
  `abs_avgBoundaryPLaplace_sub_le_pLaplaceErrorBound_of_continuousOn`,
  `abs_avgBoundaryPLaplace_sub_le_pLaplaceErrorBound`,
  `abs_avgVolumePLaplace_sub_le_pLaplaceErrorBound`,
  `abs_mcBoundaryPLaplace_sub_le_pLaplaceErrorBound`

## Source correspondence

* `jmiv_submission.tex`, Section 3.5 Proposition 1
  (lines 416–436) and Appendix A Proof of Proposition 1
  (lines 642–738).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti.PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace Topology

namespace Papers.arxiv_2505_08246

/-! ### Appendix A: Directional `p`-Laplace flux function `F(x) = ‖x‖^k ⟪x, n⟫` and its gradient -/

section DirectionalFlux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The directional flux function `F(x) = ‖x‖^k ⟪x, n⟫` from Appendix A (lines 680–683),
where `k = p - 2` and `n` is a fixed direction vector. -/
def directionalPLaplaceFlux (k : ℝ) (n x : E) : ℝ :=
  ‖x‖ ^ k * ⟪x, n⟫_ℝ

/-- Definitional unfolding of `directionalPLaplaceFlux`. -/
theorem directionalPLaplaceFlux_def (k : ℝ) (n x : E) :
    directionalPLaplaceFlux k n x = ‖x‖ ^ k * ⟪x, n⟫_ℝ := by rfl

/-- For `k = p - 2`, `directionalPLaplaceFlux (p - 2) n x` equals the `p`-Laplace directional flux
`⟪pLaplaceVec p x, n⟫` (Appendix A lines 676–677). -/
theorem directionalPLaplaceFlux_sub_two_eq_inner_pLaplaceVec (p : ℝ) (n x : E) :
    directionalPLaplaceFlux (p - 2) n x = ⟪pLaplaceVec p x, n⟫_ℝ := by
  rw [directionalPLaplaceFlux_def, pLaplaceVec_def, real_inner_smul_left]

/-- Exact Fréchet derivative of `x ↦ ‖x‖^k` at `x ≠ 0`:
`D(‖·‖^k)(x) = (k ‖x‖^{k - 2}) • innerSL ℝ x`. -/
theorem hasFDerivAt_norm_rpow (k : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖ ^ k) ((k * ‖x‖ ^ (k - 2)) • innerSL ℝ x) x := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx_sq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx_pos
  have heq : (fun y : E ↦ ‖y‖ ^ k) = fun y : E ↦ (‖y‖ ^ 2) ^ (k / 2) := by
    ext y
    rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y),
      show (2 : ℕ) * (k / 2) = k by push_cast; ring]
  have hcomp : HasFDerivAt (fun y : E ↦ (‖y‖ ^ 2) ^ (k / 2))
      ((k / 2 * (‖x‖ ^ 2) ^ (k / 2 - 1)) • (2 • innerSL ℝ x)) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (x := ‖x‖ ^ 2) (p := k / 2)
        (Or.inl hx_sq_pos.ne')).comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [heq]
  refine hcomp.congr_fderiv ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul, ← Real.rpow_natCast ‖x‖ 2,
    ← Real.rpow_mul hx_pos.le]
  congr 1
  have hexp : (2 : ℕ) * (k / 2 - 1) = k - 2 := by push_cast; ring
  rw [hexp]
  push_cast; ring

/-- Exact Fréchet derivative of `directionalPLaplaceFlux k n` away from the origin
(Appendix A line 692). -/
theorem hasFDerivAt_directionalPLaplaceFlux (k : ℝ) (n : E) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (directionalPLaplaceFlux k n)
      ((k * ‖x‖ ^ (k - 2) * ⟪x, n⟫_ℝ) • innerSL ℝ x + ‖x‖ ^ k • innerSL ℝ n) x := by
  have hinner : HasFDerivAt (fun y : E ↦ ⟪y, n⟫_ℝ) (innerSL ℝ n) x := by
    have heq : (fun y : E ↦ ⟪y, n⟫_ℝ) = innerSL ℝ n := by
      ext y; exact real_inner_comm n y
    rw [heq]
    exact (innerSL ℝ n).hasFDerivAt
  have hmul := (hasFDerivAt_norm_rpow k hx).mul hinner
  refine hmul.congr_fderiv ?_
  rw [add_comm, smul_smul]
  congr 2; ring

/-- `HasGradientAt` characterization of `directionalPLaplaceFlux k n` away from `0`
(Appendix A line 692): `∇F(x) = k ‖x‖^{k - 2} ⟪x, n⟫ x + ‖x‖^k n`. -/
theorem hasGradientAt_directionalPLaplaceFlux [CompleteSpace E] (k : ℝ) (n : E)
    {x : E} (hx : x ≠ 0) :
    HasGradientAt (directionalPLaplaceFlux k n)
      ((k * ‖x‖ ^ (k - 2) * ⟪x, n⟫_ℝ) • x + ‖x‖ ^ k • n) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul]
  exact hasFDerivAt_directionalPLaplaceFlux k n hx

/-- Exact gradient formula for `directionalPLaplaceFlux k n` away from `0`
(Appendix A line 692): `∇F(x) = k ‖x‖^{k - 2} ⟪x, n⟫ x + ‖x‖^k n`. -/
theorem gradient_directionalPLaplaceFlux [CompleteSpace E] (k : ℝ) (n : E)
    {x : E} (hx : x ≠ 0) :
    ∇ (directionalPLaplaceFlux k n) x =
      (k * ‖x‖ ^ (k - 2) * ⟪x, n⟫_ℝ) • x + ‖x‖ ^ k • n :=
  (hasGradientAt_directionalPLaplaceFlux k n hx).gradient

/-- Explicit vector bound corresponding to Appendix A lines 694–700:
for `x ≠ 0` and any unit vector `n` (`‖n‖ = 1`),
`‖(k ‖x‖^{k - 2} ⟪x, n⟫) • x + ‖x‖^k • n‖ ≤ ‖x‖^k (1 + |k|)`. -/
theorem norm_directionalPLaplaceFlux_gradVec_le (k : ℝ) {n x : E} (hn : ‖n‖ = 1) (hx : x ≠ 0) :
    ‖(k * ‖x‖ ^ (k - 2) * ⟪x, n⟫_ℝ) • x + ‖x‖ ^ k • n‖ ≤ ‖x‖ ^ k * (1 + |k|) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hrpow_pos : 0 < ‖x‖ ^ (k - 2) := Real.rpow_pos_of_pos hx_pos _
  have hrpow_k_pos : 0 < ‖x‖ ^ k := Real.rpow_pos_of_pos hx_pos _
  have hpow_combine : (‖x‖ ^ (k - 2) * ‖x‖) * ‖x‖ = ‖x‖ ^ k := by
    rw [← Real.rpow_add_one hx_pos.ne' (k - 2), ← Real.rpow_add_one hx_pos.ne' (k - 2 + 1)]
    congr 1; ring
  calc
    ‖(k * ‖x‖ ^ (k - 2) * ⟪x, n⟫_ℝ) • x + ‖x‖ ^ k • n‖
      ≤ ‖(k * ‖x‖ ^ (k - 2) * ⟪x, n⟫_ℝ) • x‖ + ‖‖x‖ ^ k • n‖ :=
        norm_add_le _ _
    _ = |k| * ‖x‖ ^ (k - 2) * |⟪x, n⟫_ℝ| * ‖x‖ + ‖x‖ ^ k * ‖n‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_mul, abs_mul, abs_of_pos hrpow_pos, abs_of_pos hrpow_k_pos]
    _ ≤ |k| * ‖x‖ ^ (k - 2) * (‖x‖ * ‖n‖) * ‖x‖ + ‖x‖ ^ k * ‖n‖ := by
        gcongr
        exact abs_real_inner_le_norm x n
    _ = |k| * ‖x‖ ^ k + ‖x‖ ^ k := by
        rw [hn, mul_one, mul_assoc (|k|), mul_assoc (|k|), hpow_combine, mul_one]
    _ = ‖x‖ ^ k * (1 + |k|) := by ring

/-- Pointwise gradient norm bound for `directionalPLaplaceFlux k n`
(Appendix A `\label{ineq:st1}`, lines 694–700):
for `x ≠ 0` and `‖n‖ = 1`, `‖∇F(x)‖ ≤ ‖x‖^k (1 + |k|)`. -/
theorem norm_gradient_directionalPLaplaceFlux_le [CompleteSpace E] (k : ℝ) {n x : E}
    (hn : ‖n‖ = 1) (hx : x ≠ 0) :
    ‖∇ (directionalPLaplaceFlux k n) x‖ ≤ ‖x‖ ^ k * (1 + |k|) := by
  rw [gradient_directionalPLaplaceFlux k n hx]
  exact norm_directionalPLaplaceFlux_gradVec_le k hn hx

/-- **Appendix A Case 1 (`k ≥ 0`, line 710)**:
on the annulus `D = {x | m ≤ ‖x‖ ≤ M}` with `0 < m` and `‖n‖ = 1`, if `0 ≤ k`, then
`‖∇F(x)‖ ≤ M^k (1 + k)`. -/
theorem norm_gradient_directionalPLaplaceFlux_le_of_nonneg [CompleteSpace E] {k m M : ℝ}
    (hk : 0 ≤ k) (hm : 0 < m) {n x : E} (hn : ‖n‖ = 1) (hmx : m ≤ ‖x‖) (hxM : ‖x‖ ≤ M) :
    ‖∇ (directionalPLaplaceFlux k n) x‖ ≤ M ^ k * (1 + k) := by
  have hx : x ≠ 0 := norm_pos_iff.mp (hm.trans_le hmx)
  calc
    ‖∇ (directionalPLaplaceFlux k n) x‖
      ≤ ‖x‖ ^ k * (1 + |k|) := norm_gradient_directionalPLaplaceFlux_le k hn hx
    _ = ‖x‖ ^ k * (1 + k) := by rw [abs_of_nonneg hk]
    _ ≤ M ^ k * (1 + k) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg x) hxM hk) (by linarith)

/-- **Appendix A Case 2 (`k < 0`, line 714)**:
on the annulus `D = {x | m ≤ ‖x‖ ≤ M}` with `0 < m` and `‖n‖ = 1`, if `k < 0`, then
`‖∇F(x)‖ ≤ m^k (1 - k)`. -/
theorem norm_gradient_directionalPLaplaceFlux_le_of_neg [CompleteSpace E] {k m : ℝ}
    (hk : k < 0) (hm : 0 < m) {n x : E} (hn : ‖n‖ = 1) (hmx : m ≤ ‖x‖) :
    ‖∇ (directionalPLaplaceFlux k n) x‖ ≤ m ^ k * (1 - k) := by
  have hx : x ≠ 0 := norm_pos_iff.mp (hm.trans_le hmx)
  calc
    ‖∇ (directionalPLaplaceFlux k n) x‖
      ≤ ‖x‖ ^ k * (1 + |k|) := norm_gradient_directionalPLaplaceFlux_le k hn hx
    _ = ‖x‖ ^ k * (1 - k) := by rw [abs_of_neg hk]; ring
    _ ≤ m ^ k * (1 - k) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hm hmx hk.le) (by linarith)

/-- **Mean Value Theorem along the line segment `[u, v]` for `directionalPLaplaceFlux`**
(Appendix A lines 685–687):
if every point `c(t) = t • v + (1 - t) • u` (`t ∈ [0, 1]`) has `‖c(t)‖ ≥ m > 0`, then there
exists `t ∈ (0, 1)` such that
`F(v) - F(u) = ⟪∇F(t • v + (1 - t) • u), v - u⟫`. -/
theorem exists_mem_Ioo_directionalPLaplaceFlux_sub_eq [CompleteSpace E] (k : ℝ) (n v u : E)
    {m : ℝ} (hm : 0 < m) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, m ≤ ‖t • v + (1 - t) • u‖) :
    ∃ t ∈ Ioo (0 : ℝ) 1,
      directionalPLaplaceFlux k n v - directionalPLaplaceFlux k n u =
        ⟪∇ (directionalPLaplaceFlux k n) (t • v + (1 - t) • u), v - u⟫_ℝ := by
  let γ : ℝ → E := fun t ↦ t • v + (1 - t) • u
  let φ : ℝ → ℝ := fun t ↦ directionalPLaplaceFlux k n (γ t)
  let φ' : ℝ → ℝ := fun t ↦ ⟪∇ (directionalPLaplaceFlux k n) (γ t), v - u⟫_ℝ
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (v - u) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) t := (hasDerivAt_id t).smul_const v
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) • u) (((0 : ℝ) - 1) • u) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const u
    refine (h1.add h2).congr_deriv ?_
    simp [sub_eq_add_neg]
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hγ_ne : γ t ≠ 0 := norm_pos_iff.mp (hm.trans_le (hseg t ht))
    have hfderiv : HasFDerivAt (directionalPLaplaceFlux k n)
        (toDual ℝ E (∇ (directionalPLaplaceFlux k n) (γ t))) (γ t) :=
      (hasFDerivAt_directionalPLaplaceFlux k n hγ_ne).differentiableAt.hasGradientAt.hasFDerivAt
    simpa [φ, φ', Function.comp_def] using hfderiv.comp_hasDerivAt t (hγ_deriv t)
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one hφ_cont
    fun t ht ↦ hφ_deriv t ⟨ht.1.le, ht.2.le⟩
  refine ⟨t, ht, ?_⟩
  have hγ1 : γ 1 = v := by simp [γ]
  have hγ0 : γ 0 = u := by simp [γ]
  have hφ1 : φ 1 = directionalPLaplaceFlux k n v := by simp [φ, hγ1]
  have hφ0 : φ 0 = directionalPLaplaceFlux k n u := by simp [φ, hγ0]
  rw [sub_zero, div_one, hφ1, hφ0] at hslope
  exact hslope.symm

/-- **Repaired Appendix A line 686 MVT inequality**: under the segment lower bound `‖c(t)‖ ≥ m > 0`,
there exists `t ∈ (0, 1)` such that
`|F(v) - F(u)| ≤ ‖∇F(t • v + (1 - t) • u)‖ · ‖v - u‖`. -/
theorem exists_mem_Ioo_abs_directionalPLaplaceFlux_sub_le [CompleteSpace E] (k : ℝ) (n v u : E)
    {m : ℝ} (hm : 0 < m) (hseg : ∀ t ∈ Icc (0 : ℝ) 1, m ≤ ‖t • v + (1 - t) • u‖) :
    ∃ t ∈ Ioo (0 : ℝ) 1,
      |directionalPLaplaceFlux k n v - directionalPLaplaceFlux k n u| ≤
        ‖∇ (directionalPLaplaceFlux k n) (t • v + (1 - t) • u)‖ * ‖v - u‖ := by
  obtain ⟨t, ht, hEq⟩ := exists_mem_Ioo_directionalPLaplaceFlux_sub_eq k n v u hm hseg
  exact ⟨t, ht, by rw [hEq]; exact abs_real_inner_le_norm _ _⟩

/-- **Counterexample to the printed equality in Appendix A line 686**:
on `ℝ²` with `p = 2` (`k = 0`), unit normal `n = e₀`, `u = e₀ + e₁`, and `v = e₀ - e₁` (both
lying in the annulus `1/2 < ‖u‖ = ‖v‖ ≤ 2` with segment norm `≥ 1 > 1/2`), we have
`|F(u) - F(v)| = 0` whereas `‖∇F(c)‖ · ‖u - v‖ = 2 ≠ 0` for every point `c` on the segment
`[u, v]`, refuting the printed equality `|F(u) - F(v)| = ‖∇F(c)‖ · ‖u - v‖` on line 686. -/
theorem erratum_appendixA_mvt_equality_false :
    let n : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1
    ‖n‖ = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ ‖t • u + (1 - t) • v‖) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        |directionalPLaplaceFlux 0 n u - directionalPLaplaceFlux 0 n v| ≠
          ‖∇ (directionalPLaplaceFlux 0 n) (t • u + (1 - t) • v)‖ * ‖u - v‖ := by
  intro n u v
  have hn : ‖n‖ = 1 := by simp [n]
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ ‖t • u + (1 - t) • v‖ := by
    intro t _
    have hcoord0 : (t • u + (1 - t) • v) 0 = 1 := by
      simp [u, v]
    have hnorm_ge : 1 ≤ ‖t • u + (1 - t) • v‖ := by
      have h1 := PiLp.norm_apply_le (t • u + (1 - t) • v) 0
      simpa [hcoord0] using h1
    linarith
  have hdiff_zero : |directionalPLaplaceFlux 0 n u - directionalPLaplaceFlux 0 n v| = 0 := by
    have hu : ⟪u, n⟫_ℝ = 1 := by
      simp [u, n, inner_add_left, EuclideanSpace.inner_single_right]
    have hv : ⟪v, n⟫_ℝ = 1 := by
      simp [v, n, inner_sub_left, EuclideanSpace.inner_single_right]
    simp [directionalPLaplaceFlux_def, hu, hv]
  have huv_norm : ‖u - v‖ = 2 := by
    have hsub : u - v = (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext i; fin_cases i <;> simp [u, v]; ring
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    simp
  refine ⟨hn, hseg, fun t ht ↦ ?_⟩
  have hc_ne : t • u + (1 - t) • v ≠ 0 := norm_pos_iff.mp (by linarith [hseg t ht])
  have hgrad : ∇ (directionalPLaplaceFlux 0 n) (t • u + (1 - t) • v) = n := by
    rw [gradient_directionalPLaplaceFlux 0 n hc_ne]
    simp
  rw [hdiff_zero, hgrad, hn, huv_norm]
  norm_num

end DirectionalFlux

/-! ### Section 3.5 & Appendix A: Error bound constants `C_p` and Proposition 1 -/

/-- The Appendix A Eq. (17) pointwise directional flux error bound constant on `∂B_R(x_0)`
(lines 656–660): `δ M^{p - 2} (p - 1)` when `p ≥ 2`, and `δ m^{p - 2} (3 - p)` when `p < 2`. -/
def pointwisePLaplaceErrorBound (p δ m M : ℝ) : ℝ :=
  if 2 ≤ p then δ * M ^ (p - 2) * (p - 1) else δ * m ^ (p - 2) * (3 - p)

/-- Definitional unfolding of `pointwisePLaplaceErrorBound`. -/
theorem pointwisePLaplaceErrorBound_def (p δ m M : ℝ) :
    pointwisePLaplaceErrorBound p δ m M =
      if 2 ≤ p then δ * M ^ (p - 2) * (p - 1) else δ * m ^ (p - 2) * (3 - p) := by rfl

/-- Evaluation of `pointwisePLaplaceErrorBound` in the superquadratic regime `2 ≤ p`. -/
theorem pointwisePLaplaceErrorBound_of_two_le {p : ℝ} (hp : 2 ≤ p) (δ m M : ℝ) :
    pointwisePLaplaceErrorBound p δ m M = δ * M ^ (p - 2) * (p - 1) := by
  simp [pointwisePLaplaceErrorBound_def, hp]

/-- Evaluation of `pointwisePLaplaceErrorBound` in the subquadratic regime `p < 2`. -/
theorem pointwisePLaplaceErrorBound_of_lt_two {p : ℝ} (hp : p < 2) (δ m M : ℝ) :
    pointwisePLaplaceErrorBound p δ m M = δ * m ^ (p - 2) * (3 - p) := by
  have hnot : ¬ (2 ≤ p) := not_le.mpr hp
  simp [pointwisePLaplaceErrorBound_def, hnot]

/-- At `p = 2`, `pointwisePLaplaceErrorBound 2 δ m M = δ`. -/
@[simp] theorem pointwisePLaplaceErrorBound_two (δ m M : ℝ) :
    pointwisePLaplaceErrorBound 2 δ m M = δ := by
  rw [pointwisePLaplaceErrorBound_of_two_le le_rfl]
  norm_num

/-- Non-negativity of `pointwisePLaplaceErrorBound p δ m M` for `1 ≤ p`, `0 ≤ δ`, and
`0 < m ≤ M`. -/
theorem pointwisePLaplaceErrorBound_nonneg {p δ m M : ℝ} (hp : 1 ≤ p) (hδ : 0 ≤ δ)
    (hm : 0 < m) (hmM : m ≤ M) :
    0 ≤ pointwisePLaplaceErrorBound p δ m M := by
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp
  rw [pointwisePLaplaceErrorBound_def]
  split_ifs with hp2
  · have hM : 0 < M := hm.trans_le hmM
    exact mul_nonneg (mul_nonneg hδ (Real.rpow_nonneg hM.le _)) hp1
  · exact mul_nonneg (mul_nonneg hδ (Real.rpow_nonneg hm.le _)) (by linarith)

/-- The Section 3.5 Proposition 1 boundary-averaged `p`-Laplace error bound constant `C_p`
(lines 429–433):
`(|∂B_R(x_0)| / |B_R(x_0)|) · δ M^{p - 2} (p - 1)` when `p ≥ 2`, and
`(|∂B_R(x_0)| / |B_R(x_0)|) · δ m^{p - 2} (3 - p)` when `p < 2`. -/
def pLaplaceErrorBound {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (R p δ m M : ℝ) : ℝ :=
  if 2 ≤ p then
    (sphereSurfaceArea x₀ R / ballVolume x₀ R) * (δ * M ^ (p - 2) * (p - 1))
  else
    (sphereSurfaceArea x₀ R / ballVolume x₀ R) * (δ * m ^ (p - 2) * (3 - p))

/-- Definitional unfolding of `pLaplaceErrorBound`. -/
theorem pLaplaceErrorBound_def {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (R p δ m M : ℝ) :
    pLaplaceErrorBound x₀ R p δ m M =
      if 2 ≤ p then
        (sphereSurfaceArea x₀ R / ballVolume x₀ R) * (δ * M ^ (p - 2) * (p - 1))
      else
        (sphereSurfaceArea x₀ R / ballVolume x₀ R) * (δ * m ^ (p - 2) * (3 - p)) := by rfl

/-- Factorization of Section 3.5 `pLaplaceErrorBound` as the surface-to-volume ratio
`|∂B_R(x_0)| / |B_R(x_0)|` times Appendix A `pointwisePLaplaceErrorBound`. -/
theorem pLaplaceErrorBound_eq_mul_pointwisePLaplaceErrorBound {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (R p δ m M : ℝ) :
    pLaplaceErrorBound x₀ R p δ m M =
      (sphereSurfaceArea x₀ R / ballVolume x₀ R) * pointwisePLaplaceErrorBound p δ m M := by
  rw [pLaplaceErrorBound_def, pointwisePLaplaceErrorBound_def]
  split_ifs <;> rfl

/-- Evaluation of `pLaplaceErrorBound` in the superquadratic regime `2 ≤ p` (line 431). -/
theorem pLaplaceErrorBound_of_two_le {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    {p : ℝ} (hp : 2 ≤ p) (δ m M : ℝ) :
    pLaplaceErrorBound x₀ R p δ m M =
      (sphereSurfaceArea x₀ R / ballVolume x₀ R) * (δ * M ^ (p - 2) * (p - 1)) := by
  simp [pLaplaceErrorBound_def, hp]

/-- Evaluation of `pLaplaceErrorBound` in the subquadratic regime `p < 2` (line 432). -/
theorem pLaplaceErrorBound_of_lt_two {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    {p : ℝ} (hp : p < 2) (δ m M : ℝ) :
    pLaplaceErrorBound x₀ R p δ m M =
      (sphereSurfaceArea x₀ R / ballVolume x₀ R) * (δ * m ^ (p - 2) * (3 - p)) := by
  have hnot : ¬ (2 ≤ p) := not_le.mpr hp
  simp [pLaplaceErrorBound_def, hnot]

/-- Explicit `(d / R)` formula for `pLaplaceErrorBound` when `d ≥ 1` and `R > 0`. -/
theorem pLaplaceErrorBound_eq_dim_div_radius_mul {d : ℕ} [NeZero d]
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (p δ m M : ℝ) :
    pLaplaceErrorBound x₀ R p δ m M =
      ((d : ℝ) / R) * pointwisePLaplaceErrorBound p δ m M := by
  rw [pLaplaceErrorBound_eq_mul_pointwisePLaplaceErrorBound,
    sphereSurfaceArea_div_ballVolume x₀ hR]

/-- Non-negativity of `pLaplaceErrorBound x₀ R p δ m M` for `1 ≤ p`, `0 < R`, `0 ≤ δ`, and
`0 < m ≤ M`. -/
theorem pLaplaceErrorBound_nonneg {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {R p δ m M : ℝ} (hp : 1 ≤ p) (hR : 0 < R) (hδ : 0 ≤ δ) (hm : 0 < m) (hmM : m ≤ M) :
    0 ≤ pLaplaceErrorBound x₀ R p δ m M := by
  have hsph_nonneg : 0 ≤ sphereSurfaceArea x₀ R := by
    rw [sphereSurfaceArea_def]; exact ENNReal.toReal_nonneg
  rw [pLaplaceErrorBound_eq_mul_pointwisePLaplaceErrorBound]
  exact mul_nonneg
    (div_nonneg hsph_nonneg (ballVolume_pos x₀ hR).le)
    (pointwisePLaplaceErrorBound_nonneg hp hδ hm hmM)

/-- **Appendix A Segment-Annulus Flux Inequality (lines 719–727)**:
in any real Hilbert space `E`, if `1 ≤ p`, `0 < δ`, `0 < m ≤ M`, `‖n‖ = 1`, `‖v - u‖ ≤ δ`,
`‖v‖ ≤ M`, `‖u‖ ≤ M`, and every point on the segment `t • v + (1 - t) • u` (`t ∈ [0, 1]`) has
norm at least `m`, then
`|⟪pLaplaceVec p v, n⟫ - ⟪pLaplaceVec p u, n⟫| ≤ pointwisePLaplaceErrorBound p δ m M`. -/
theorem abs_inner_pLaplaceVec_sub_le_of_segment_annulus {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {p δ m M : ℝ}
    (hp : 1 ≤ p) (hδ : 0 < δ) (hm : 0 < m) (hmM : m ≤ M)
    {n v u : E} (hn : ‖n‖ = 1) (ha : ‖v - u‖ ≤ δ) (hvM : ‖v‖ ≤ M) (huM : ‖u‖ ≤ M)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, m ≤ ‖t • v + (1 - t) • u‖) :
    |⟪pLaplaceVec p v, n⟫_ℝ - ⟪pLaplaceVec p u, n⟫_ℝ| ≤
      pointwisePLaplaceErrorBound p δ m M := by
  rcases eq_or_ne v u with rfl | _
  · simp only [sub_self, abs_zero]
    exact pointwisePLaplaceErrorBound_nonneg hp hδ.le hm hmM
  rw [← directionalPLaplaceFlux_sub_two_eq_inner_pLaplaceVec,
    ← directionalPLaplaceFlux_sub_two_eq_inner_pLaplaceVec]
  obtain ⟨t, ht, hle⟩ :=
    exists_mem_Ioo_abs_directionalPLaplaceFlux_sub_le (p - 2) n v u hm hc
  set c := t • v + (1 - t) • u
  have hmc : m ≤ ‖c‖ := hc t ⟨ht.1.le, ht.2.le⟩
  have ht0 : 0 ≤ t := ht.1.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  have hcM : ‖c‖ ≤ M := by
    calc
      ‖t • v + (1 - t) • u‖
        ≤ ‖t • v‖ + ‖(1 - t) • u‖ := norm_add_le _ _
      _ = t * ‖v‖ + (1 - t) * ‖u‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0, Real.norm_of_nonneg ht1]
      _ ≤ t * M + (1 - t) * M := add_le_add (mul_le_mul_of_nonneg_left hvM ht0)
          (mul_le_mul_of_nonneg_left huM ht1)
      _ = M := by ring
  have hcs : |directionalPLaplaceFlux (p - 2) n v - directionalPLaplaceFlux (p - 2) n u| ≤
      ‖∇ (directionalPLaplaceFlux (p - 2) n) c‖ * δ :=
    hle.trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
  rw [pointwisePLaplaceErrorBound_def]
  split_ifs with hp2
  · have hgrad :=
      norm_gradient_directionalPLaplaceFlux_le_of_nonneg (sub_nonneg.mpr hp2) hm hn hmc hcM
    rw [show 1 + (p - 2) = p - 1 by ring] at hgrad
    calc
      |directionalPLaplaceFlux (p - 2) n v - directionalPLaplaceFlux (p - 2) n u|
        ≤ ‖∇ (directionalPLaplaceFlux (p - 2) n) c‖ * δ := hcs
      _ ≤ (M ^ (p - 2) * (p - 1)) * δ := mul_le_mul_of_nonneg_right hgrad hδ.le
      _ = δ * M ^ (p - 2) * (p - 1) := by ring
  · have hgrad :=
      norm_gradient_directionalPLaplaceFlux_le_of_neg (sub_neg.mpr (not_le.mp hp2)) hm hn hmc
    rw [show 1 - (p - 2) = 3 - p by ring] at hgrad
    calc
      |directionalPLaplaceFlux (p - 2) n v - directionalPLaplaceFlux (p - 2) n u|
        ≤ ‖∇ (directionalPLaplaceFlux (p - 2) n) c‖ * δ := hcs
      _ ≤ (m ^ (p - 2) * (3 - p)) * δ := mul_le_mul_of_nonneg_right hgrad hδ.le
      _ = δ * m ^ (p - 2) * (3 - p) := by ring

/-- **Proposition 1 (Pointwise Sphere Integrand Form, Appendix A lines 726–730)**:
under assumptions `(a)`, `(b)`, `(c)` of Proposition 1 on `∂B_R(x_0)`, for every `y ∈ ∂B_R(x_0)`,
`|⟪pLaplaceVec p (s y), n(y)⟫ - ⟪pLaplaceVec p (sHat y), n(y)⟫| ≤
pointwisePLaplaceErrorBound p δ m M`. -/
theorem abs_inner_pLaplaceVec_sub_le_pointwisePLaplaceErrorBound {d : ℕ}
    {p R δ m M : ℝ} (hp : 1 ≤ p) (hR : 0 < R) (hδ : 0 < δ) (hm : 0 < m) (hmM : m ≤ M)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (s sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : ∀ y ∈ sphere x₀ R, ‖s y - sHat y‖ < δ)
    (hb : ∀ y ∈ sphere x₀ R, m < ‖s y‖ ∧ ‖s y‖ ≤ M ∧ m < ‖sHat y‖ ∧ ‖sHat y‖ ≤ M)
    (hc : ∀ y ∈ sphere x₀ R, ∀ t ∈ Icc (0 : ℝ) 1, m ≤ ‖t • s y + (1 - t) • sHat y‖)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ sphere x₀ R) :
    |⟪pLaplaceVec p (s y), outwardUnitNormal x₀ y⟫_ℝ -
        ⟪pLaplaceVec p (sHat y), outwardUnitNormal x₀ y⟫_ℝ| ≤
      pointwisePLaplaceErrorBound p δ m M :=
  abs_inner_pLaplaceVec_sub_le_of_segment_annulus hp hδ hm hmM
    (norm_outwardUnitNormal_of_mem_sphere x₀ hR hy)
    (ha y hy).le (hb y hy).2.1 (hb y hy).2.2.2 (hc y hy)

private lemma euclideanHausdorffMeasure_sphere_lt_top {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    μHE[d - 1] (sphere x₀ R) < ⊤ := by
  rcases d.eq_zero_or_pos with rfl | hd
  · have hsph : sphere x₀ R = ∅ := by
      ext y; simp [Subsingleton.elim y x₀, hR.ne]
    simp [hsph]
  · let Ed := EuclideanSpace ℝ (Fin d)
    have hfin : d - 1 = finrank ℝ Ed - 1 := by rw [finrank_euclideanSpace_fin]
    rw [hfin, TauCeti.euclideanHausdorffMeasure_sphere x₀ hR, finrank_euclideanSpace_fin]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) measure_ball_lt_top)
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)

/-- **Proposition 1 (Combined Sphere Integral Form, Appendix A lines 668–670 & 733–736)**:
under assumptions `(a)`, `(b)`, `(c)` of Proposition 1 on `∂B_R(x_0)`,
`|(1 / |B_R(x_0)|) ∫_{∂B_R(x_0)} (⟪pLaplaceVec p (s y), n(y)⟫ - ⟪pLaplaceVec p (sHat y), n(y)⟫)
dℋ^{d - 1}(y)| ≤ C_p`. -/
theorem abs_inv_ballVolume_mul_integral_sub_le_pLaplaceErrorBound {d : ℕ}
    {p R δ m M : ℝ} (hp : 1 ≤ p) (hR : 0 < R) (hδ : 0 < δ) (hm : 0 < m) (hmM : m ≤ M)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (s sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : ∀ y ∈ sphere x₀ R, ‖s y - sHat y‖ < δ)
    (hb : ∀ y ∈ sphere x₀ R, m < ‖s y‖ ∧ ‖s y‖ ≤ M ∧ m < ‖sHat y‖ ∧ ‖sHat y‖ ≤ M)
    (hc : ∀ y ∈ sphere x₀ R, ∀ t ∈ Icc (0 : ℝ) 1, m ≤ ‖t • s y + (1 - t) • sHat y‖) :
    |(ballVolume x₀ R)⁻¹ *
        ∫ y in sphere x₀ R,
          (⟪pLaplaceVec p (s y), outwardUnitNormal x₀ y⟫_ℝ -
            ⟪pLaplaceVec p (sHat y), outwardUnitNormal x₀ y⟫_ℝ) ∂μHE[d - 1]| ≤
      pLaplaceErrorBound x₀ R p δ m M := by
  have hvol_pos : 0 < ballVolume x₀ R := ballVolume_pos x₀ hR
  have hint_le :
      ‖∫ y in sphere x₀ R,
          (⟪pLaplaceVec p (s y), outwardUnitNormal x₀ y⟫_ℝ -
            ⟪pLaplaceVec p (sHat y), outwardUnitNormal x₀ y⟫_ℝ) ∂μHE[d - 1]‖ ≤
        pointwisePLaplaceErrorBound p δ m M * (μHE[d - 1]).real (sphere x₀ R) :=
    norm_setIntegral_le_of_norm_le_const (euclideanHausdorffMeasure_sphere_lt_top x₀ hR)
      fun y hy ↦ by
        rw [Real.norm_eq_abs]
        exact abs_inner_pLaplaceVec_sub_le_pointwisePLaplaceErrorBound
          hp hR hδ hm hmM x₀ s sHat ha hb hc hy
  rw [Real.norm_eq_abs, measureReal_def, ← sphereSurfaceArea_def] at hint_le
  rw [abs_mul, abs_of_pos (inv_pos.mpr hvol_pos),
    pLaplaceErrorBound_eq_mul_pointwisePLaplaceErrorBound]
  calc
    (ballVolume x₀ R)⁻¹ *
        |∫ y in sphere x₀ R,
          (⟪pLaplaceVec p (s y), outwardUnitNormal x₀ y⟫_ℝ -
            ⟪pLaplaceVec p (sHat y), outwardUnitNormal x₀ y⟫_ℝ) ∂μHE[d - 1]|
      ≤ (ballVolume x₀ R)⁻¹ *
          (pointwisePLaplaceErrorBound p δ m M * sphereSurfaceArea x₀ R) :=
        mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hvol_pos).le
    _ = (sphereSurfaceArea x₀ R / ballVolume x₀ R) *
          pointwisePLaplaceErrorBound p δ m M := by ring

private lemma integrableOn_inner_pLaplaceVec_outwardUnitNormal_of_aestronglyMeasurable {d : ℕ}
    {p R m M : ℝ} (hp : 1 ≤ p) (hR : 0 < R) (hm : 0 < m)
    (x₀ : EuclideanSpace ℝ (Fin d))
    {s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs_meas : AEStronglyMeasurable s (μHE[d - 1].restrict (sphere x₀ R)))
    (hs_bounds : ∀ y ∈ sphere x₀ R, m < ‖s y‖ ∧ ‖s y‖ ≤ M) :
    IntegrableOn (fun y ↦ ⟪pLaplaceVec p (s y), outwardUnitNormal x₀ y⟫_ℝ)
      (sphere x₀ R) μHE[d - 1] := by
  have : Fact (μHE[d - 1] (sphere x₀ R) < ⊤) := ⟨euclideanHausdorffMeasure_sphere_lt_top x₀ hR⟩
  have hJp_meas : AEStronglyMeasurable (fun y ↦ pLaplaceVec p (s y))
      (μHE[d - 1].restrict (sphere x₀ R)) := by
    simp_rw [pLaplaceVec_def]
    exact (hs_meas.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable.smul hs_meas
  have hnorm_meas : AEStronglyMeasurable (outwardUnitNormal x₀)
      (μHE[d - 1].restrict (sphere x₀ R)) := by
    rw [funext (outwardUnitNormal_def x₀)]
    exact ((continuous_id.sub continuous_const).norm.measurable.inv.smul
      (continuous_id.sub continuous_const).measurable).aestronglyMeasurable
  refine Integrable.mono' (integrable_const (M ^ (p - 1)))
    ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable (hJp_meas.prodMk hnorm_meas)) ?_
  filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with y hy
  obtain ⟨hlow, hup⟩ := hs_bounds y hy
  have hsy_pos : 0 < ‖s y‖ := hm.trans hlow
  calc
    ‖⟪pLaplaceVec p (s y), outwardUnitNormal x₀ y⟫_ℝ‖
      ≤ ‖pLaplaceVec p (s y)‖ * ‖outwardUnitNormal x₀ y‖ := norm_inner_le_norm _ _
    _ = ‖pLaplaceVec p (s y)‖ := by rw [norm_outwardUnitNormal_of_mem_sphere x₀ hR hy, mul_one]
    _ = ‖s y‖ ^ (p - 1) := by
        rw [pLaplaceVec_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hsy_pos.le _),
          ← Real.rpow_add_one hsy_pos.ne']; congr 1; ring
    _ ≤ M ^ (p - 1) := Real.rpow_le_rpow hsy_pos.le hup (sub_nonneg.mpr hp)

/-- **Proposition 1 (Measurable Score Field Form, Section 3.5 lines 420–435)**:
for score fields `s, sHat : ℝ^d → ℝ^d` measurable on `∂B_R(x_0)` satisfying assumptions
`(a)`, `(b)`, `(c)` of Proposition 1,
`|overline{Δ_p s}(x_0) - overline{Δ_p sHat}(x_0)| ≤ C_p`. -/
theorem abs_avgBoundaryPLaplace_sub_le_pLaplaceErrorBound_of_aestronglyMeasurable {d : ℕ}
    {p R δ m M : ℝ} (hp : 1 ≤ p) (hR : 0 < R) (hδ : 0 < δ) (hm : 0 < m) (hmM : m ≤ M)
    (x₀ : EuclideanSpace ℝ (Fin d))
    {s sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs_meas : AEStronglyMeasurable s (μHE[d - 1].restrict (sphere x₀ R)))
    (hsHat_meas : AEStronglyMeasurable sHat (μHE[d - 1].restrict (sphere x₀ R)))
    (ha : ∀ y ∈ sphere x₀ R, ‖s y - sHat y‖ < δ)
    (hb : ∀ y ∈ sphere x₀ R, m < ‖s y‖ ∧ ‖s y‖ ≤ M ∧ m < ‖sHat y‖ ∧ ‖sHat y‖ ≤ M)
    (hc : ∀ y ∈ sphere x₀ R, ∀ t ∈ Icc (0 : ℝ) 1, m ≤ ‖t • s y + (1 - t) • sHat y‖) :
    |avgBoundaryPLaplace p s x₀ R - avgBoundaryPLaplace p sHat x₀ R| ≤
      pLaplaceErrorBound x₀ R p δ m M := by
  have hint_s := integrableOn_inner_pLaplaceVec_outwardUnitNormal_of_aestronglyMeasurable
    hp hR hm x₀ hs_meas fun y hy ↦ ⟨(hb y hy).1, (hb y hy).2.1⟩
  have hint_sHat := integrableOn_inner_pLaplaceVec_outwardUnitNormal_of_aestronglyMeasurable
    hp hR hm x₀ hsHat_meas fun y hy ↦ ⟨(hb y hy).2.2.1, (hb y hy).2.2.2⟩
  rw [avgBoundaryPLaplace_def, avgBoundaryPLaplace_def, ← mul_sub, ← integral_sub hint_s hint_sHat]
  exact abs_inv_ballVolume_mul_integral_sub_le_pLaplaceErrorBound
    hp hR hδ hm hmM x₀ s sHat ha hb hc

/-- **Proposition 1 (ContinuousOn Score Field Form, Section 3.5 lines 420–435)**:
for score fields `s, sHat : ℝ^d → ℝ^d` continuous on `∂B_R(x_0)` satisfying assumptions
`(a)`, `(b)`, `(c)` of Proposition 1,
`|overline{Δ_p s}(x_0) - overline{Δ_p sHat}(x_0)| ≤ C_p`. -/
theorem abs_avgBoundaryPLaplace_sub_le_pLaplaceErrorBound_of_continuousOn {d : ℕ}
    {p R δ m M : ℝ} (hp : 1 ≤ p) (hR : 0 < R) (hδ : 0 < δ) (hm : 0 < m) (hmM : m ≤ M)
    (x₀ : EuclideanSpace ℝ (Fin d))
    {s sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs_cont : ContinuousOn s (sphere x₀ R))
    (hsHat_cont : ContinuousOn sHat (sphere x₀ R))
    (ha : ∀ y ∈ sphere x₀ R, ‖s y - sHat y‖ < δ)
    (hb : ∀ y ∈ sphere x₀ R, m < ‖s y‖ ∧ ‖s y‖ ≤ M ∧ m < ‖sHat y‖ ∧ ‖sHat y‖ ≤ M)
    (hc : ∀ y ∈ sphere x₀ R, ∀ t ∈ Icc (0 : ℝ) 1, m ≤ ‖t • s y + (1 - t) • sHat y‖) :
    |avgBoundaryPLaplace p s x₀ R - avgBoundaryPLaplace p sHat x₀ R| ≤
      pLaplaceErrorBound x₀ R p δ m M :=
  abs_avgBoundaryPLaplace_sub_le_pLaplaceErrorBound_of_aestronglyMeasurable hp hR hδ hm hmM x₀
    (hs_cont.aestronglyMeasurable isClosed_sphere.measurableSet)
    (hsHat_cont.aestronglyMeasurable isClosed_sphere.measurableSet) ha hb hc

/-- **Proposition 1 (Continuous Score Fields, Section 3.5 lines 420–435 & Appendix A)**:
for continuous score fields `s, sHat : C(ℝ^d, ℝ^d)` satisfying assumptions `(a)`, `(b)`, `(c)`
on `∂B_R(x_0)`, `|overline{Δ_p s}(x_0) - overline{Δ_p sHat}(x_0)| ≤ C_p`. -/
theorem abs_avgBoundaryPLaplace_sub_le_pLaplaceErrorBound {d : ℕ}
    {p R δ m M : ℝ} (hp : 1 ≤ p) (hR : 0 < R) (hδ : 0 < δ) (hm : 0 < m) (hmM : m ≤ M)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (s sHat : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)))
    (ha : ∀ y ∈ sphere x₀ R, ‖s y - sHat y‖ < δ)
    (hb : ∀ y ∈ sphere x₀ R, m < ‖s y‖ ∧ ‖s y‖ ≤ M ∧ m < ‖sHat y‖ ∧ ‖sHat y‖ ≤ M)
    (hc : ∀ y ∈ sphere x₀ R, ∀ t ∈ Icc (0 : ℝ) 1, m ≤ ‖t • s y + (1 - t) • sHat y‖) :
    |avgBoundaryPLaplace p s x₀ R - avgBoundaryPLaplace p sHat x₀ R| ≤
      pLaplaceErrorBound x₀ R p δ m M :=
  abs_avgBoundaryPLaplace_sub_le_pLaplaceErrorBound_of_continuousOn
    hp hR hδ hm hmM x₀ s.continuous.continuousOn sHat.continuous.continuousOn ha hb hc

/-- **Proposition 1 (Volume-Averaged Form via Ball Gauss–Green, Section 3.4 & Section 3.5)**:
when the flux fields of `s` and `sHat` are `C^1` on `B_R(x_0)` and continuous on `closedBall x₀ R`
with integrable divergence, Proposition 1 equally bounds the volume-averaged `p`-Laplace error
`|avgVolumePLaplace p s x₀ R - avgVolumePLaplace p sHat x₀ R| ≤ C_p`. -/
theorem abs_avgVolumePLaplace_sub_le_pLaplaceErrorBound {d : ℕ} [NeZero d]
    {p R δ m M : ℝ} (hp : 1 ≤ p) (hR : 0 < R) (hδ : 0 < δ) (hm : 0 < m) (hmM : m ≤ M)
    (x₀ : EuclideanSpace ℝ (Fin d))
    {s sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hs_cont : ContinuousOn s (sphere x₀ R))
    (hsHat_cont : ContinuousOn sHat (sphere x₀ R))
    (hs_flux_cont : ContinuousOn (fun y ↦ pLaplaceVec p (s y)) (closedBall x₀ R))
    (hs_flux_diff : ContDiffOn ℝ 1 (fun y ↦ pLaplaceVec p (s y)) (ball x₀ R))
    (hs_div_int : IntegrableOn (pLaplaceField p s) (ball x₀ R) volume)
    (hsHat_flux_cont : ContinuousOn (fun y ↦ pLaplaceVec p (sHat y)) (closedBall x₀ R))
    (hsHat_flux_diff : ContDiffOn ℝ 1 (fun y ↦ pLaplaceVec p (sHat y)) (ball x₀ R))
    (hsHat_div_int : IntegrableOn (pLaplaceField p sHat) (ball x₀ R) volume)
    (ha : ∀ y ∈ sphere x₀ R, ‖s y - sHat y‖ < δ)
    (hb : ∀ y ∈ sphere x₀ R, m < ‖s y‖ ∧ ‖s y‖ ≤ M ∧ m < ‖sHat y‖ ∧ ‖sHat y‖ ≤ M)
    (hc : ∀ y ∈ sphere x₀ R, ∀ t ∈ Icc (0 : ℝ) 1, m ≤ ‖t • s y + (1 - t) • sHat y‖) :
    |avgVolumePLaplace p s x₀ R - avgVolumePLaplace p sHat x₀ R| ≤
      pLaplaceErrorBound x₀ R p δ m M := by
  rw [avgVolumePLaplace_eq_avgBoundaryPLaplace p x₀ hR hs_flux_cont hs_flux_diff hs_div_int,
    avgVolumePLaplace_eq_avgBoundaryPLaplace p x₀ hR hsHat_flux_cont hsHat_flux_diff hsHat_div_int]
  exact abs_avgBoundaryPLaplace_sub_le_pLaplaceErrorBound_of_continuousOn
    hp hR hδ hm hmM x₀ hs_cont hsHat_cont ha hb hc

/-- **Proposition 1 for the Discrete Monte Carlo Boundary Estimator (Section 3.4 Eq. (11) &
Section 3.5 Proposition 1)**:
for any sample points `pts : Fin N → ∂B_R(x_0)` on `∂B_R(x_0)` and score fields `s, sHat`
satisfying assumptions `(a)`, `(b)`, `(c)` on `∂B_R(x_0)`,
`|mcBoundaryPLaplace p s x₀ R pts - mcBoundaryPLaplace p sHat x₀ R pts| ≤ C_p`. -/
theorem abs_mcBoundaryPLaplace_sub_le_pLaplaceErrorBound {d N : ℕ}
    {p R δ m M : ℝ} (hp : 1 ≤ p) (hR : 0 < R) (hδ : 0 < δ) (hm : 0 < m) (hmM : m ≤ M)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (s sHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (hpts : ∀ i : Fin N, pts i ∈ sphere x₀ R)
    (ha : ∀ y ∈ sphere x₀ R, ‖s y - sHat y‖ < δ)
    (hb : ∀ y ∈ sphere x₀ R, m < ‖s y‖ ∧ ‖s y‖ ≤ M ∧ m < ‖sHat y‖ ∧ ‖sHat y‖ ≤ M)
    (hc : ∀ y ∈ sphere x₀ R, ∀ t ∈ Icc (0 : ℝ) 1, m ≤ ‖t • s y + (1 - t) • sHat y‖) :
    |mcBoundaryPLaplace p s x₀ R pts - mcBoundaryPLaplace p sHat x₀ R pts| ≤
      pLaplaceErrorBound x₀ R p δ m M := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp only [mcBoundaryPLaplace_def, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
      sub_self, abs_zero]
    exact pLaplaceErrorBound_nonneg x₀ hp hR hδ.le hm hmM
  · have hsph_nonneg : 0 ≤ sphereSurfaceArea x₀ R := by
      rw [sphereSurfaceArea_def]; exact ENNReal.toReal_nonneg
    have hratio_nonneg : 0 ≤ sphereSurfaceArea x₀ R / ballVolume x₀ R :=
      div_nonneg hsph_nonneg (ballVolume_pos x₀ hR).le
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsum_le :
        |∑ i : Fin N,
            (⟪pLaplaceVec p (s (pts i)), outwardUnitNormal x₀ (pts i)⟫_ℝ -
              ⟪pLaplaceVec p (sHat (pts i)), outwardUnitNormal x₀ (pts i)⟫_ℝ)| ≤
          (N : ℝ) * pointwisePLaplaceErrorBound p δ m M := by
      calc
        |∑ i : Fin N,
            (⟪pLaplaceVec p (s (pts i)), outwardUnitNormal x₀ (pts i)⟫_ℝ -
              ⟪pLaplaceVec p (sHat (pts i)), outwardUnitNormal x₀ (pts i)⟫_ℝ)|
          ≤ ∑ i : Fin N,
              |⟪pLaplaceVec p (s (pts i)), outwardUnitNormal x₀ (pts i)⟫_ℝ -
                ⟪pLaplaceVec p (sHat (pts i)), outwardUnitNormal x₀ (pts i)⟫_ℝ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin N, pointwisePLaplaceErrorBound p δ m M :=
            Finset.sum_le_sum fun i _ ↦
              abs_inner_pLaplaceVec_sub_le_pointwisePLaplaceErrorBound
                hp hR hδ hm hmM x₀ s sHat ha hb hc (hpts i)
        _ = (N : ℝ) * pointwisePLaplaceErrorBound p δ m M := by simp
    rw [mcBoundaryPLaplace_def, mcBoundaryPLaplace_def, ← mul_sub, ← mul_sub,
      ← Finset.sum_sub_distrib, abs_mul, abs_mul, abs_of_nonneg hratio_nonneg,
      abs_of_pos (inv_pos.mpr hN_pos), pLaplaceErrorBound_eq_mul_pointwisePLaplaceErrorBound]
    refine mul_le_mul_of_nonneg_left ?_ hratio_nonneg
    calc
      (N : ℝ)⁻¹ *
          |∑ i : Fin N,
            (⟪pLaplaceVec p (s (pts i)), outwardUnitNormal x₀ (pts i)⟫_ℝ -
              ⟪pLaplaceVec p (sHat (pts i)), outwardUnitNormal x₀ (pts i)⟫_ℝ)|
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * pointwisePLaplaceErrorBound p δ m M) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hN_pos).le
      _ = pointwisePLaplaceErrorBound p δ m M := inv_mul_cancel_left₀ hN_pos.ne' _

end Papers.arxiv_2505_08246

end

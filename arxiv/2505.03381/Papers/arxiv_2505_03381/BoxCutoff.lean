/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariia O. Savchenko, Igor I. Skrypnik,
   Yevgeniia A. Yevgenieva, "On the continuity of solutions to the anisotropic N-Laplacian with
   $L^1$ lower order term", arXiv:2505.03381v1, https://arxiv.org/abs/2505.03381v1, DOI:
   https://doi.org/10.1007/s10231-026-01742-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03381.Rescaling

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Explicit $C^1_c(\mathrm{openBox})$ Cutoffs

This module constructs the explicit $C^1_c$ cutoff functions on axis-aligned boxes and intrinsic
anisotropic boxes used in Sections 3.2 and 3.4 of Savchenko--Skrypnik--Yevgenieva
(`arXiv:2505.03381`).

1. **1D cubic Hermite cutoff (`hermiteCutoff1D`)**:
   A $C^1(\mathbb{R})$ function with range `[0, 1]`, equal to `1` on `[-1/2, 1/2]`, equal to `0`
   outside `(-15/16, 15/16)`, and derivative bounded by `24 / 7 ≤ 4`.
2. **Product box cutoff (`boxCutoffFun`)**:
   The product cutoff on `openBox y.ofLp r` with `ContDiff ℝ 1`, compact support inside
   `openBox y.ofLp r`, plateau `1` on `openBox y.ofLp (fun i ↦ r i / 2)`, range `[0, 1]`, and
   coordinate partial-derivative bounds `|∂_i ζ| ≤ (24 / 7) / r i ≤ 4 / r i`.
3. **Anisotropic box specialization (`anisotropicBoxCutoffFun`)**:
   Specialization to `anisotropicBox hN p d y r`, equal to `1` on `anisotropicBox hN p d y (r / 2)`
   with explicit gradient bounds `2 ^ (pMax hN p / p i + 1) * d ^ ((pMax hN p - p i) / p i) /
   r ^ (pMax hN p / p i)`.

## Main declarations

* `hermiteCutoff1D`, `contDiff_hermiteCutoff1D`, `abs_deriv_hermiteCutoff1D_le`.
* `boxCutoffFun`, `contDiff_boxCutoffFun`, `hasCompactSupport_boxCutoffFun`,
  `tsupport_boxCutoffFun_subset`, `boxCutoffFun_eq_one_of_mem_openBox`,
  `abs_fderiv_boxCutoffFun_single_le`, `norm_gradient_boxCutoffFun_le`.
* `anisotropicBoxCutoffFun`, `contDiff_anisotropicBoxCutoffFun`,
  `hasCompactSupport_anisotropicBoxCutoffFun`, `tsupport_anisotropicBoxCutoffFun_subset`,
  `anisotropicBoxCutoffFun_eq_one_of_mem`, `abs_fderiv_anisotropicBoxCutoffFun_single_le`,
  `abs_gradient_anisotropicBoxCutoffFun_apply_le`, `norm_gradient_anisotropicBoxCutoffFun_le`.

## Source correspondence

* `main.tex`:
  * Sections 3.2 and 3.4 ($C^1_0(B^{(d)}_r(y))$ cutoffs): `boxCutoffFun`,
    `anisotropicBoxCutoffFun`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2505_03381

open TauCeti Sobolev

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-! ### 1D Cubic Hermite Cutoff -/

section HermiteCutoff

private def hermiteStep (u : ℝ) : ℝ :=
  (1 - max 0 (min u 1)) ^ 2 * (1 + 2 * max 0 (min u 1))

private def hermiteStepDeriv (u : ℝ) : ℝ :=
  -6 * max 0 (min u 1) * (1 - max 0 (min u 1))

private lemma hermiteStep_of_nonpos {u : ℝ} (hu : u ≤ 0) : hermiteStep u = 1 := by
  simp [hermiteStep, max_eq_left (min_le_of_left_le hu)]

private lemma hermiteStep_of_one_le {u : ℝ} (hu : 1 ≤ u) : hermiteStep u = 0 := by
  simp [hermiteStep, min_eq_right hu]

private lemma hermiteStep_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    hermiteStep u = (1 - u) ^ 2 * (1 + 2 * u) := by
  simp [hermiteStep, min_eq_left hu1, max_eq_right hu0]

private lemma hermiteStep_nonneg (u : ℝ) : 0 ≤ hermiteStep u :=
  mul_nonneg (sq_nonneg _) (by linarith [le_max_left (0 : ℝ) (min u 1)])

private lemma hermiteStep_le_one (u : ℝ) : hermiteStep u ≤ 1 := by
  set t : ℝ := max 0 (min u 1)
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : t ≤ 1 := max_le zero_le_one (min_le_right _ _)
  have hdiff : 1 - (1 - t) ^ 2 * (1 + 2 * t) = t ^ 2 * (3 - 2 * t) := by ring
  have hnn : 0 ≤ t ^ 2 * (3 - 2 * t) := mul_nonneg (sq_nonneg _) (by linarith)
  dsimp only [hermiteStep]; linarith

private lemma abs_hermiteStepDeriv_le (u : ℝ) : |hermiteStepDeriv u| ≤ 3 / 2 := by
  set t : ℝ := max 0 (min u 1)
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : t ≤ 1 := max_le zero_le_one (min_le_right _ _)
  have hquad : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * t - 1)]
  rw [hermiteStepDeriv, show -6 * t * (1 - t) = -(6 * (t * (1 - t))) by ring, abs_neg,
    abs_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg ht0 (sub_nonneg.2 ht1)))]
  linarith

private lemma hasDerivAt_hermiteStep_poly (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ (1 - v) ^ 2 * (1 + 2 * v)) (-6 * u * (1 - u)) u := by
  have h1 := ((hasDerivAt_id u).const_sub (1 : ℝ)).pow 2
  have h2 := ((hasDerivAt_id u).const_mul (2 : ℝ)).const_add (1 : ℝ)
  exact (h1.mul h2).congr_deriv (by simp only [Pi.pow_apply, id_eq]; ring)

private lemma hasDerivAt_hermiteStep (u : ℝ) :
    HasDerivAt hermiteStep (hermiteStepDeriv u) u := by
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · rw [show hermiteStepDeriv u = 0 by
      simp [hermiteStepDeriv, max_eq_left (min_le_of_left_le hu0.le)]]
    exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds hu0) fun v hv ↦ hermiteStep_of_nonpos hv.le)
  · rw [show hermiteStepDeriv 0 = 0 by simp [hermiteStepDeriv]]
    have hleft : HasDerivWithinAt hermiteStep 0 (Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun _ hv ↦ hermiteStep_of_nonpos hv)
        (hermiteStep_of_nonpos le_rfl)
    have hpoly0 : HasDerivAt (fun v : ℝ ↦ (1 - v) ^ 2 * (1 + 2 * v)) 0 0 := by
      simpa using hasDerivAt_hermiteStep_poly 0
    have hright : HasDerivWithinAt hermiteStep 0 (Ici 0) 0 :=
      hpoly0.hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.mem_of_superset (Ico_mem_nhdsGE zero_lt_one) fun v hv ↦
          hermiteStep_of_mem_Icc hv.1 hv.2.le)
        (hermiteStep_of_mem_Icc le_rfl zero_le_one)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · rw [show hermiteStepDeriv u = -6 * u * (1 - u) by
        simp [hermiteStepDeriv, min_eq_left hu1.le, max_eq_right hu0.le]]
      exact (hasDerivAt_hermiteStep_poly u).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioo_mem_nhds hu0 hu1) fun v hv ↦
          hermiteStep_of_mem_Icc hv.1.le hv.2.le)
    · rw [show hermiteStepDeriv 1 = 0 by simp [hermiteStepDeriv]]
      have hpoly1 : HasDerivAt (fun v : ℝ ↦ (1 - v) ^ 2 * (1 + 2 * v)) 0 1 := by
        simpa using hasDerivAt_hermiteStep_poly 1
      have hleft : HasDerivWithinAt hermiteStep 0 (Iic 1) 1 :=
        hpoly1.hasDerivWithinAt.congr_of_eventuallyEq
          (Filter.mem_of_superset (Ioc_mem_nhdsLE zero_lt_one) fun v hv ↦
            hermiteStep_of_mem_Icc hv.1.le hv.2)
          (hermiteStep_of_mem_Icc zero_le_one le_rfl)
      have hright : HasDerivWithinAt hermiteStep 0 (Ici 1) 1 :=
        (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun _ hv ↦ hermiteStep_of_one_le hv)
          (hermiteStep_of_one_le le_rfl)
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
    · rw [show hermiteStepDeriv u = 0 by simp [hermiteStepDeriv, min_eq_right hu1.le]]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioi_mem_nhds hu1) fun v hv ↦ hermiteStep_of_one_le hv.le)

private lemma contDiff_hermiteStep : ContDiff ℝ 1 hermiteStep := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_hermiteStep u).differentiableAt, ?_⟩
  rw [show deriv hermiteStep = hermiteStepDeriv from
    funext fun u ↦ (hasDerivAt_hermiteStep u).deriv]
  unfold hermiteStepDeriv; fun_prop

/-- 1D $C^1$ cubic Hermite cutoff equal to `1` on `[-1/2, 1/2]` and `0` outside
`(-15/16, 15/16)`, with range `[0, 1]` and derivative bounded by `24 / 7 ≤ 4`. -/
def hermiteCutoff1D (t : ℝ) : ℝ :=
  hermiteStep ((t - 1 / 2) * (16 / 7)) * hermiteStep ((-t - 1 / 2) * (16 / 7))

/-- `hermiteCutoff1D` is `C¹` on `ℝ`. -/
theorem contDiff_hermiteCutoff1D : ContDiff ℝ 1 hermiteCutoff1D :=
  (contDiff_hermiteStep.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)).mul
    (contDiff_hermiteStep.comp ((contDiff_id.neg.sub contDiff_const).mul contDiff_const))

/-- Nonnegativity `0 ≤ hermiteCutoff1D t`. -/
theorem hermiteCutoff1D_nonneg (t : ℝ) : 0 ≤ hermiteCutoff1D t :=
  mul_nonneg (hermiteStep_nonneg _) (hermiteStep_nonneg _)

/-- Upper bound `hermiteCutoff1D t ≤ 1`. -/
theorem hermiteCutoff1D_le_one (t : ℝ) : hermiteCutoff1D t ≤ 1 :=
  (mul_le_mul_of_nonneg_right (hermiteStep_le_one _) (hermiteStep_nonneg _)).trans
    (by simpa using hermiteStep_le_one _)

/-- `hermiteCutoff1D t = 1` for `|t| ≤ 1 / 2`. -/
theorem hermiteCutoff1D_eq_one {t : ℝ} (ht : |t| ≤ 1 / 2) : hermiteCutoff1D t = 1 := by
  rw [hermiteCutoff1D, hermiteStep_of_nonpos (by linarith [(abs_le.1 ht).2]),
    hermiteStep_of_nonpos (by linarith [(abs_le.1 ht).1]), mul_one]

/-- `hermiteCutoff1D t = 0` for `15 / 16 ≤ |t|`. -/
theorem hermiteCutoff1D_eq_zero {t : ℝ} (ht : 15 / 16 ≤ |t|) : hermiteCutoff1D t = 0 := by
  rw [hermiteCutoff1D]
  rcases le_abs.1 ht with hpos | hneg
  · rw [hermiteStep_of_one_le (u := (t - 1 / 2) * (16 / 7)) (by linarith), zero_mul]
  · rw [hermiteStep_of_one_le (u := (-t - 1 / 2) * (16 / 7)) (by linarith), mul_zero]

/-- Derivative bound `|deriv hermiteCutoff1D t| ≤ 24 / 7`. -/
theorem abs_deriv_hermiteCutoff1D_le (t : ℝ) : |deriv hermiteCutoff1D t| ≤ 24 / 7 := by
  rcases le_total 0 t with ht | ht
  · have hev : hermiteCutoff1D =ᶠ[𝓝 t] fun u ↦ hermiteStep ((u - 1 / 2) * (16 / 7)) := by
      refine Filter.mem_of_superset (Ioi_mem_nhds (by linarith : (-1 / 2 : ℝ) < t)) fun u hu ↦ ?_
      change hermiteStep ((u - 1 / 2) * (16 / 7)) * hermiteStep ((-u - 1 / 2) * (16 / 7)) =
        hermiteStep ((u - 1 / 2) * (16 / 7))
      rw [hermiteStep_of_nonpos (u := (-u - 1 / 2) * (16 / 7))
        (by linarith [Set.mem_Ioi.1 hu]), mul_one]
    have hs1 : HasDerivAt (fun u : ℝ ↦ (u - 1 / 2) * (16 / 7)) (16 / 7) t := by
      simpa using ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).mul_const (16 / 7 : ℝ)
    have hcomp : HasDerivAt (fun u : ℝ ↦ hermiteStep ((u - 1 / 2) * (16 / 7)))
        (hermiteStepDeriv ((t - 1 / 2) * (16 / 7)) * (16 / 7)) t := by
      simpa [Function.comp_def] using (hasDerivAt_hermiteStep _).comp t hs1
    rw [hev.deriv_eq, hcomp.deriv, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 7)]
    linarith [abs_hermiteStepDeriv_le ((t - 1 / 2) * (16 / 7))]
  · have hev : hermiteCutoff1D =ᶠ[𝓝 t] fun u ↦ hermiteStep ((-u - 1 / 2) * (16 / 7)) := by
      refine Filter.mem_of_superset (Iio_mem_nhds (by linarith : t < (1 / 2 : ℝ))) fun u hu ↦ ?_
      change hermiteStep ((u - 1 / 2) * (16 / 7)) * hermiteStep ((-u - 1 / 2) * (16 / 7)) =
        hermiteStep ((-u - 1 / 2) * (16 / 7))
      rw [hermiteStep_of_nonpos (u := (u - 1 / 2) * (16 / 7))
        (by linarith [Set.mem_Iio.1 hu]), one_mul]
    have hs2 : HasDerivAt (fun u : ℝ ↦ (-u - 1 / 2) * (16 / 7)) (-(16 / 7)) t := by
      simpa using (((hasDerivAt_id t).neg).sub_const (1 / 2 : ℝ)).mul_const (16 / 7 : ℝ)
    have hcomp : HasDerivAt (fun u : ℝ ↦ hermiteStep ((-u - 1 / 2) * (16 / 7)))
        (hermiteStepDeriv ((-t - 1 / 2) * (16 / 7)) * (-(16 / 7))) t := by
      simpa [Function.comp_def] using (hasDerivAt_hermiteStep _).comp t hs2
    rw [hev.deriv_eq, hcomp.deriv, abs_mul, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 7)]
    linarith [abs_hermiteStepDeriv_le ((-t - 1 / 2) * (16 / 7))]

end HermiteCutoff

/-! ### Explicit $C^1_c(\mathrm{openBox})$ and Anisotropic Box Cutoffs -/

section BoxCutoff

/-- Explicit $C^1_c(\mathrm{openBox})$ cutoff function
`∏ i : Fin N, hermiteCutoff1D ((x.ofLp i - y.ofLp i) / r i)` supported inside `openBox y.ofLp r`,
equal to `1` on `openBox y.ofLp (fun i ↦ r i / 2)`, with range `[0, 1]` and coordinate partial
derivatives bounded by `(24 / 7) / r i ≤ 4 / r i`. -/
@[expose] def boxCutoffFun (y : E) (r : Fin N → ℝ) (x : E) : ℝ :=
  ∏ i : Fin N, hermiteCutoff1D ((x.ofLp i - y.ofLp i) / r i)

/-- Definitional unfolding of `boxCutoffFun`. -/
theorem boxCutoffFun_def (y : E) (r : Fin N → ℝ) (x : E) :
    boxCutoffFun y r x = ∏ i : Fin N, hermiteCutoff1D ((x.ofLp i - y.ofLp i) / r i) := rfl

private lemma contDiff_coord (i : Fin N) : ContDiff ℝ 1 (fun x : E ↦ x.ofLp i) := by
  have h : ContDiff ℝ 1 ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i : E →L[ℝ] ℝ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i : E →L[ℝ] ℝ).contDiff
  have hfun : ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i : E →L[ℝ] ℝ) =
      fun x : E ↦ x.ofLp i :=
    funext fun x ↦ by simp only [EuclideanSpace.proj, PiLp.proj_apply]
  exact hfun ▸ h

/-- `boxCutoffFun y r` is `C¹` on `EuclideanSpace ℝ (Fin N)`. -/
theorem contDiff_boxCutoffFun (y : E) (r : Fin N → ℝ) : ContDiff ℝ 1 (boxCutoffFun y r) := by
  have hcoord : ∀ i : Fin N,
      ContDiff ℝ 1 fun x : E ↦ hermiteCutoff1D ((x.ofLp i - y.ofLp i) / r i) := fun i ↦
    contDiff_hermiteCutoff1D.fun_comp
      (((contDiff_coord i).sub contDiff_const).div_const (r i))
  rw [show boxCutoffFun y r = fun x ↦
      ∏ i ∈ (Finset.univ : Finset (Fin N)), hermiteCutoff1D ((x.ofLp i - y.ofLp i) / r i)
    from funext fun x ↦ boxCutoffFun_def y r x]
  exact contDiff_prod fun i _ ↦ hcoord i

/-- Nonnegativity `0 ≤ boxCutoffFun y r x`. -/
theorem boxCutoffFun_nonneg (y : E) (r : Fin N → ℝ) (x : E) : 0 ≤ boxCutoffFun y r x :=
  Finset.prod_nonneg fun _ _ ↦ hermiteCutoff1D_nonneg _

/-- Upper bound `boxCutoffFun y r x ≤ 1`. -/
theorem boxCutoffFun_le_one (y : E) (r : Fin N → ℝ) (x : E) : boxCutoffFun y r x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ hermiteCutoff1D_nonneg _) fun _ _ ↦ hermiteCutoff1D_le_one _

/-- Absolute-value bound `|boxCutoffFun y r x| ≤ 1`. -/
theorem abs_boxCutoffFun_le_one (y : E) (r : Fin N → ℝ) (x : E) : |boxCutoffFun y r x| ≤ 1 :=
  abs_le.2 ⟨by linarith [boxCutoffFun_nonneg y r x], boxCutoffFun_le_one y r x⟩

/-- `boxCutoffFun y r x = 1` on the closed half-box `∀ i, |x.ofLp i - y.ofLp i| ≤ r i / 2`. -/
theorem boxCutoffFun_eq_one_of_forall_abs_le (y : E) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    {x : E} (hx : ∀ i, |x.ofLp i - y.ofLp i| ≤ r i / 2) : boxCutoffFun y r x = 1 := by
  rw [boxCutoffFun_def]
  refine Finset.prod_eq_one fun i _ ↦ hermiteCutoff1D_eq_one ?_
  rw [abs_div, abs_of_pos (hr i), div_le_iff₀ (hr i)]; linarith [hx i]

/-- `boxCutoffFun y r x = 1` on `openBox y.ofLp (fun i ↦ r i / 2)`. -/
theorem boxCutoffFun_eq_one_of_mem_openBox (y : E) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    {x : E} (hx : x ∈ (openBox y.ofLp (fun i ↦ r i / 2) : Set E)) :
    boxCutoffFun y r x = 1 := by
  rw [SetLike.mem_coe, mem_openBox_iff] at hx
  exact boxCutoffFun_eq_one_of_forall_abs_le y hr fun i ↦ (hx i).le

/-- Vanishing of `boxCutoffFun y r` outside `{x | ∀ i, |xᵢ - yᵢ| ≤ 15/16 rᵢ}`. -/
theorem boxCutoffFun_eq_zero_of_exists_abs_ge (y : E) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    {x : E} (hx : ∃ i, (15 / 16 : ℝ) * r i ≤ |x.ofLp i - y.ofLp i|) :
    boxCutoffFun y r x = 0 := by
  obtain ⟨i, hi⟩ := hx; rw [boxCutoffFun_def]
  refine Finset.prod_eq_zero (Finset.mem_univ i) (hermiteCutoff1D_eq_zero ?_)
  rw [abs_div, abs_of_pos (hr i), le_div_iff₀ (hr i)]; exact hi

private lemma closedScaledBox_props (y : E) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i) :
    IsCompact {x : E | ∀ i : Fin N, |x.ofLp i - y.ofLp i| ≤ (15 / 16 : ℝ) * r i} ∧
      {x : E | ∀ i : Fin N, |x.ofLp i - y.ofLp i| ≤ (15 / 16 : ℝ) * r i} ⊆
        (openBox y.ofLp r : Set E) ∧
      Function.support (boxCutoffFun y r) ⊆
        {x : E | ∀ i : Fin N, |x.ofLp i - y.ofLp i| ≤ (15 / 16 : ℝ) * r i} := by
  set K : Set E := {x : E | ∀ i : Fin N, |x.ofLp i - y.ofLp i| ≤ (15 / 16 : ℝ) * r i}
  have hK_closed : IsClosed K := by
    rw [show K = ⋂ i : Fin N, (fun x : E ↦ |x.ofLp i - y.ofLp i|) ⁻¹' Set.Iic ((15 / 16) * r i)
      by ext x; simp [K]]
    exact isClosed_iInter fun i ↦ isClosed_Iic.preimage
      ((EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.sub continuous_const).abs
  have hK_sub : K ⊆ (openBox y.ofLp r : Set E) := fun x hx ↦ by
    rw [SetLike.mem_coe, mem_openBox_iff]; intro i; linarith [hx i, hr i]
  have hsupp : Function.support (boxCutoffFun y r) ⊆ K := fun x hx ↦ by
    by_contra hnot
    change ¬ ∀ i : Fin N, |x.ofLp i - y.ofLp i| ≤ (15 / 16 : ℝ) * r i at hnot
    push Not at hnot
    exact hx (boxCutoffFun_eq_zero_of_exists_abs_ge y hr (let ⟨i, hi⟩ := hnot; ⟨i, hi.le⟩))
  exact ⟨Metric.isCompact_iff_isClosed_bounded.2
    ⟨hK_closed, (isBounded_openBox y.ofLp r).subset hK_sub⟩, hK_sub, hsupp⟩

/-- Compact support of `boxCutoffFun y r` when `∀ i, 0 < r i`. -/
theorem hasCompactSupport_boxCutoffFun (y : E) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i) :
    HasCompactSupport (boxCutoffFun y r) :=
  let ⟨hK_cpt, _, hsupp⟩ := closedScaledBox_props y hr
  HasCompactSupport.of_support_subset_isCompact hK_cpt hsupp

/-- Topological support inclusion `tsupport (boxCutoffFun y r) ⊆ openBox y.ofLp r`. -/
theorem tsupport_boxCutoffFun_subset (y : E) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i) :
    tsupport (boxCutoffFun y r) ⊆ (openBox y.ofLp r : Set E) :=
  let ⟨hK_cpt, hK_sub, hsupp⟩ := closedScaledBox_props y hr
  (closure_minimal hsupp hK_cpt.isClosed).trans hK_sub

private lemma fderiv_boxCutoffFun_single (y : E) {r : Fin N → ℝ} (x : E) (i : Fin N) :
    fderiv ℝ (boxCutoffFun y r) x (EuclideanSpace.single i 1) =
      (∏ k ∈ Finset.univ.erase i, hermiteCutoff1D ((x.ofLp k - y.ofLp k) / r k)) *
        (deriv hermiteCutoff1D ((x.ofLp i - y.ofLp i) / r i) / r i) := by
  classical
  let g : Fin N → E → ℝ := fun j z ↦ hermiteCutoff1D ((z.ofLp j - y.ofLp j) / r j)
  have hg_diff : ∀ j ∈ (Finset.univ : Finset (Fin N)), DifferentiableAt ℝ (g j) x := fun j _ ↦ by
    have hproj : DifferentiableAt ℝ (fun z : E ↦ z.ofLp j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j : E →L[ℝ] ℝ).differentiableAt
    have hlin : DifferentiableAt ℝ (fun z : E ↦ (z.ofLp j - y.ofLp j) / r j) x := by
      simpa only [div_eq_mul_inv] using (hproj.sub_const (y.ofLp j)).mul_const (r j)⁻¹
    exact ((contDiff_hermiteCutoff1D.differentiable one_ne_zero).differentiableAt).comp x hlin
  have hbox : boxCutoffFun y r = (∏ j ∈ (Finset.univ : Finset (Fin N)), g j ·) :=
    funext fun z ↦ boxCutoffFun_def y r z
  rw [hbox, fderiv_finsetProd hg_diff]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  have hterm : ∀ j : Fin N, fderiv ℝ (g j) x (EuclideanSpace.single i 1) =
      if j = i then deriv hermiteCutoff1D ((x.ofLp i - y.ofLp i) / r i) / r i else 0 := fun j ↦ by
    have hlin : HasFDerivAt (fun z : E ↦ (z.ofLp j - y.ofLp j) / r j)
        ((r j)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j) x := by
      have hsub : HasFDerivAt (fun z : E ↦ z.ofLp j - y.ofLp j)
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).hasFDerivAt.sub_const (y.ofLp j)
      simpa only [div_eq_inv_mul] using hsub.const_mul (r j)⁻¹
    have hd_herm : HasDerivAt hermiteCutoff1D
        (deriv hermiteCutoff1D ((x.ofLp j - y.ofLp j) / r j)) ((x.ofLp j - y.ofLp j) / r j) :=
      ((contDiff_hermiteCutoff1D.differentiable one_ne_zero).differentiableAt).hasDerivAt
    have hcomp : HasFDerivAt (g j)
        (deriv hermiteCutoff1D ((x.ofLp j - y.ofLp j) / r j) •
          ((r j)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j)) x := by
      simpa [Function.comp_def, g] using hd_herm.comp_hasFDerivAt x hlin
    rw [hcomp.fderiv]
    simp only [smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply,
      EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
    split_ifs with hji
    · subst hji; ring
    · simp
  simp_rw [hterm]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp [g]

/-- Sharp partial-derivative bound `|∂_i (boxCutoffFun y r) x| ≤ (24 / 7) / r i`. -/
theorem abs_fderiv_boxCutoffFun_single_le_exact (y : E) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    (x : E) (i : Fin N) :
    |fderiv ℝ (boxCutoffFun y r) x (EuclideanSpace.single i 1)| ≤ (24 / 7 : ℝ) / r i := by
  rw [fderiv_boxCutoffFun_single, abs_mul, abs_div, abs_of_pos (hr i)]
  have hprod_le :
      |∏ k ∈ Finset.univ.erase i, hermiteCutoff1D ((x.ofLp k - y.ofLp k) / r k)| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ hermiteCutoff1D_nonneg _)]
    exact Finset.prod_le_one₀ (fun _ _ ↦ hermiteCutoff1D_nonneg _)
      fun _ _ ↦ hermiteCutoff1D_le_one _
  calc _ ≤ 1 * ((24 / 7 : ℝ) / r i) :=
        mul_le_mul hprod_le (div_le_div_of_nonneg_right (abs_deriv_hermiteCutoff1D_le _)
          (hr i).le) (div_nonneg (abs_nonneg _) (hr i).le) zero_le_one
    _ = (24 / 7 : ℝ) / r i := one_mul _

/-- Partial-derivative bound `|∂_i (boxCutoffFun y r) x| ≤ 4 / r i`. -/
theorem abs_fderiv_boxCutoffFun_single_le (y : E) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    (x : E) (i : Fin N) :
    |fderiv ℝ (boxCutoffFun y r) x (EuclideanSpace.single i 1)| ≤ 4 / r i :=
  (abs_fderiv_boxCutoffFun_single_le_exact y hr x i).trans
    (div_le_div_of_nonneg_right (by norm_num) (hr i).le)

/-- Coordinate value of `∇ (boxCutoffFun y r) x` equals the `i`-th partial derivative. -/
theorem gradient_boxCutoffFun_apply (y : E) (r : Fin N → ℝ) (x : E) (i : Fin N) :
    ∇ (boxCutoffFun y r) x i = fderiv ℝ (boxCutoffFun y r) x (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left (f := boxCutoffFun y r) (x := x),
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, EuclideanSpace.single]

/-- Gradient coordinate bound `|∇ (boxCutoffFun y r) x i| ≤ 4 / r i`. -/
theorem abs_gradient_boxCutoffFun_apply_le (y : E) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i)
    (x : E) (i : Fin N) : |∇ (boxCutoffFun y r) x i| ≤ 4 / r i := by
  rw [gradient_boxCutoffFun_apply]; exact abs_fderiv_boxCutoffFun_single_le y hr x i

/-- Norm bound `‖∇ (boxCutoffFun y r) x‖ ≤ ∑ i : Fin N, 4 / r i`. -/
theorem norm_gradient_boxCutoffFun_le (y : E) {r : Fin N → ℝ} (hr : ∀ i, 0 < r i) (x : E) :
    ‖∇ (boxCutoffFun y r) x‖ ≤ ∑ i : Fin N, 4 / r i := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ ↦ div_nonneg (by norm_num) (hr i).le, ?_⟩
  have hsq : ∑ i : Fin N, ‖∇ (boxCutoffFun y r) x i‖ ^ 2 ≤ ∑ i : Fin N, (4 / r i) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_gradient_boxCutoffFun_apply_le y hr x i) 2
  exact hsq.trans (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ div_nonneg (by norm_num) (hr i).le)

/-- Explicit $C^1_c(B^{(d)}_r(y))$ cutoff function specializing `boxCutoffFun` to
`anisotropicBox hN p d y r`. -/
@[expose] def anisotropicBoxCutoffFun (hN : 1 ≤ N) (p : Fin N → ℝ) (d : ℝ) (y : E) (r : ℝ) :
    E → ℝ :=
  boxCutoffFun y (anisotropicBoxHalfSide hN p d r)

/-- Definitional unfolding of `anisotropicBoxCutoffFun`. -/
theorem anisotropicBoxCutoffFun_def (hN : 1 ≤ N) (p : Fin N → ℝ) (d : ℝ) (y : E) (r : ℝ) :
    anisotropicBoxCutoffFun hN p d y r = boxCutoffFun y (anisotropicBoxHalfSide hN p d r) := rfl

/-- `anisotropicBoxCutoffFun` is `C¹` on `EuclideanSpace ℝ (Fin N)`. -/
theorem contDiff_anisotropicBoxCutoffFun (hN : 1 ≤ N) (p : Fin N → ℝ) (d : ℝ) (y : E) (r : ℝ) :
    ContDiff ℝ 1 (anisotropicBoxCutoffFun hN p d y r) :=
  contDiff_boxCutoffFun y _

/-- Nonnegativity `0 ≤ anisotropicBoxCutoffFun hN p d y r x`. -/
theorem anisotropicBoxCutoffFun_nonneg (hN : 1 ≤ N) (p : Fin N → ℝ) (d : ℝ) (y : E) (r : ℝ)
    (x : E) : 0 ≤ anisotropicBoxCutoffFun hN p d y r x :=
  boxCutoffFun_nonneg y _ x

/-- Upper bound `anisotropicBoxCutoffFun hN p d y r x ≤ 1`. -/
theorem anisotropicBoxCutoffFun_le_one (hN : 1 ≤ N) (p : Fin N → ℝ) (d : ℝ) (y : E) (r : ℝ)
    (x : E) : anisotropicBoxCutoffFun hN p d y r x ≤ 1 :=
  boxCutoffFun_le_one y _ x

/-- Absolute-value bound `|anisotropicBoxCutoffFun hN p d y r x| ≤ 1`. -/
theorem abs_anisotropicBoxCutoffFun_le_one (hN : 1 ≤ N) (p : Fin N → ℝ) (d : ℝ) (y : E) (r : ℝ)
    (x : E) : |anisotropicBoxCutoffFun hN p d y r x| ≤ 1 :=
  abs_boxCutoffFun_le_one y _ x

/-- Compact support of `anisotropicBoxCutoffFun` for `0 < d`, `0 < r`. -/
theorem hasCompactSupport_anisotropicBoxCutoffFun (hN : 1 ≤ N) (p : Fin N → ℝ) {d : ℝ}
    (hd : 0 < d) (y : E) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (anisotropicBoxCutoffFun hN p d y r) :=
  hasCompactSupport_boxCutoffFun y (anisotropicBoxHalfSide_pos hN p hd hr)

/-- Support inclusion `tsupport (anisotropicBoxCutoffFun hN p d y r) ⊆ anisotropicBox hN p d y r`.
-/
theorem tsupport_anisotropicBoxCutoffFun_subset (hN : 1 ≤ N) (p : Fin N → ℝ) {d : ℝ} (hd : 0 < d)
    (y : E) {r : ℝ} (hr : 0 < r) :
    tsupport (anisotropicBoxCutoffFun hN p d y r) ⊆ (anisotropicBox hN p d y r : Set E) := by
  rw [anisotropicBox_eq_openBox_halfSide]
  exact tsupport_boxCutoffFun_subset y (anisotropicBoxHalfSide_pos hN p hd hr)

/-- `anisotropicBoxCutoffFun hN p d y r x = 1` on `anisotropicBox hN p d y (r / 2)` whenever
`IsAnisotropicExponents p`, `0 < d`, and `0 < r`. -/
theorem anisotropicBoxCutoffFun_eq_one_of_mem {hN : 1 ≤ N} {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {d : ℝ} (hd : 0 < d) (y : E) {r : ℝ} (hr : 0 < r) {x : E}
    (hx : x ∈ (anisotropicBox hN p d y (r / 2) : Set E)) :
    anisotropicBoxCutoffFun hN p d y r x = 1 := by
  rw [anisotropicBox_eq_openBox_halfSide, SetLike.mem_coe, mem_openBox_iff] at hx
  refine boxCutoffFun_eq_one_of_forall_abs_le y (anisotropicBoxHalfSide_pos hN p hd hr) fun i ↦ ?_
  have hle : 1 ≤ pMax hN p / p i := (one_le_div (hp.pos i)).2 (le_pMax hN hp.monotone i)
  have hpow : (r / 2) ^ (pMax hN p / p i) ≤ (1 / 2 : ℝ) * r ^ (pMax hN p / p i) := by
    rw [show r / 2 = (1 / 2 : ℝ) * r by ring, Real.mul_rpow (by norm_num) hr.le]
    have htwo := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hle
    rw [Real.rpow_one] at htwo
    exact mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hr.le _)
  have hhalf : anisotropicBoxHalfSide hN p d (r / 2) i ≤ anisotropicBoxHalfSide hN p d r i / 2 := by
    rw [anisotropicBoxHalfSide_def, anisotropicBoxHalfSide_def, div_div, mul_comm _ 2]
    calc _ ≤ ((1 / 2 : ℝ) * r ^ (pMax hN p / p i)) / d ^ ((pMax hN p - p i) / p i) :=
          div_le_div_of_nonneg_right hpow (Real.rpow_nonneg hd.le _)
      _ = r ^ (pMax hN p / p i) / (2 * d ^ ((pMax hN p - p i) / p i)) := by ring
  exact (hx i).le.trans hhalf

/-- Coordinate partial-derivative bound for `anisotropicBoxCutoffFun`. -/
theorem abs_fderiv_anisotropicBoxCutoffFun_single_le {hN : 1 ≤ N} {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {d : ℝ} (hd : 0 < d) (y : E) {r : ℝ} (hr : 0 < r) (x : E)
    (i : Fin N) :
    |fderiv ℝ (anisotropicBoxCutoffFun hN p d y r) x (EuclideanSpace.single i 1)| ≤
      2 ^ (pMax hN p / p i + 1) * d ^ ((pMax hN p - p i) / p i) / r ^ (pMax hN p / p i) := by
  have hle : (2 : ℝ) ≤ pMax hN p / p i + 1 := by
    linarith [(one_le_div (hp.pos i)).2 (le_pMax hN hp.monotone i)]
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (pMax hN p / p i + 1) := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (pMax hN p / p i + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
  have hbound := abs_fderiv_boxCutoffFun_single_le y (anisotropicBoxHalfSide_pos hN p hd hr) x i
  rw [anisotropicBoxHalfSide_def, div_div_eq_mul_div] at hbound
  exact hbound.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hd.le _)) (Real.rpow_nonneg hr.le _))

/-- Gradient coordinate bound for `anisotropicBoxCutoffFun`. -/
theorem abs_gradient_anisotropicBoxCutoffFun_apply_le {hN : 1 ≤ N} {p : Fin N → ℝ}
    (hp : IsAnisotropicExponents p) {d : ℝ} (hd : 0 < d) (y : E) {r : ℝ} (hr : 0 < r) (x : E)
    (i : Fin N) :
    |∇ (anisotropicBoxCutoffFun hN p d y r) x i| ≤
      2 ^ (pMax hN p / p i + 1) * d ^ ((pMax hN p - p i) / p i) / r ^ (pMax hN p / p i) := by
  rw [anisotropicBoxCutoffFun_def, gradient_boxCutoffFun_apply]
  exact abs_fderiv_anisotropicBoxCutoffFun_single_le hp hd y hr x i

/-- Norm bound `‖∇ (anisotropicBoxCutoffFun hN p d y r) x‖` for `W1p.contDiffOneSMul`. -/
theorem norm_gradient_anisotropicBoxCutoffFun_le (hN : 1 ≤ N) (p : Fin N → ℝ) {d : ℝ} (hd : 0 < d)
    (y : E) {r : ℝ} (hr : 0 < r) (x : E) :
    ‖∇ (anisotropicBoxCutoffFun hN p d y r) x‖ ≤
      ∑ i : Fin N, 4 / anisotropicBoxHalfSide hN p d r i :=
  norm_gradient_boxCutoffFun_le y (anisotropicBoxHalfSide_pos hN p hd hr) x

end BoxCutoff

end Papers.arxiv_2505_03381

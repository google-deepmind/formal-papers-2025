module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fadil Santosa, Tong Shi, "Analysis and
   Simulation of Plasmons in Graphene with Time- and Space-dependent Drude Weight",
   arXiv:2506.11390 (v1), https://arxiv.org/abs/2506.11390v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11390.FiniteDifferenceScheme
public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Local Truncation Error, Taylor Consistency, and Spatial Replacement Bounds

This module defines the local truncation error $\mathcal{E}(x_l, t_k)$ for the Section 4.3
finite-difference scheme of Fadil Santosa and Tong Shi, *Analysis and Simulation of Plasmons in
Graphene with Time- and Space-dependent Drude Weight*, `arXiv:2506.11390v1`, decomposes it into
temporal difference and light-cone quadrature residuals, establishes $O(\Delta t^2)$ and
$O(\Delta x^2)$ Taylor consistency bounds, bounds the spatial second-derivative replacement error
on the discrete light cone, and derives the $O(n^{-3/2})$ semicircle composite trapezoidal bound.

## Main declarations

* `Papers.arxiv_2506_11390.truncationError`: local truncation error $\mathcal{E}(x_l, t_k)$.
* `Papers.arxiv_2506_11390.truncationError_eq_sum_errors`: decomposition into temporal second
  difference, temporal first difference, and light-cone quadrature errors.
* `Papers.arxiv_2506_11390.exists_centralDiffTT_taylor_bound`,
  `Papers.arxiv_2506_11390.exists_centralDiffT_taylor_bound`,
  `Papers.arxiv_2506_11390.exists_centralDiffXX_taylor_bound`: $O(\Delta t^2)$ and
  $O(\Delta x^2)$ Taylor consistency bounds.
* `Papers.arxiv_2506_11390.abs_fdIntegralApproxFromVxx_sub_fdIntegralApprox_le_on_cone`,
  `Papers.arxiv_2506_11390.abs_fdIntegralApproxFromVxx_sub_fdIntegralApprox_le`: spatial
  second-derivative replacement error bounds.

## Source correspondence

* Section 4.3 (`\label{consis error}`, lines 945–984): truncation error definition, Taylor
  expansions for $\partial_t^2 v$, $\partial_t v$, and $\partial_x^2 v$, and spatial replacement
  bound in the light-cone quadrature sum.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff Interval

namespace Papers.arxiv_2506_11390

/-! ### 1. Local Truncation Error & Taylor/Spatial Consistency Bounds -/

/-- Local truncation error $\mathcal{E}(x_l, t_k)$ comparing the continuous nondimensional
integro-differential operator at $(x_l, t_k) = (l \Delta x, k \Delta t)$ against its central
temporal difference and light-cone quadrature approximation. -/
def truncationError (τ : ℝ≥0∞) (D v : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k : ℕ) : ℝ :=
  let x_l := (l : ℝ) * Δx
  let t_k := (k : ℝ) * Δt
  deriv (fun s ↦ deriv (fun u ↦ v x_l u) s) t_k +
    (dampingRate τ + (1 / 2) * D x_l t_k) * deriv (fun u ↦ v x_l u) t_k -
    (1 / (2 * Real.pi)) * D x_l t_k * nondimLightConeOpReal v x_l t_k -
    centralDiffTT v Δt x_l t_k -
    fdCoeffA τ D Δx Δt l k * centralDiffT v Δt x_l t_k -
    fdCoeffB D Δx Δt l k * fdIntegralApprox v Δx Δt l k

/-- Definitional unfolding of `truncationError`. -/
theorem truncationError_def (τ : ℝ≥0∞) (D v : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k : ℕ) :
    truncationError τ D v Δx Δt l k =
      deriv (fun s ↦ deriv (fun u ↦ v ((l : ℝ) * Δx) u) s) ((k : ℝ) * Δt) +
        (dampingRate τ + (1 / 2) * D ((l : ℝ) * Δx) ((k : ℝ) * Δt)) *
          deriv (fun u ↦ v ((l : ℝ) * Δx) u) ((k : ℝ) * Δt) -
        (1 / (2 * Real.pi)) * D ((l : ℝ) * Δx) ((k : ℝ) * Δt) *
          nondimLightConeOpReal v ((l : ℝ) * Δx) ((k : ℝ) * Δt) -
        centralDiffTT v Δt ((l : ℝ) * Δx) ((k : ℝ) * Δt) -
        fdCoeffA τ D Δx Δt l k * centralDiffT v Δt ((l : ℝ) * Δx) ((k : ℝ) * Δt) -
        fdCoeffB D Δx Δt l k * fdIntegralApprox v Δx Δt l k := rfl

/-- Exact error-splitting identity for `truncationError` into second-derivative, first-derivative,
and light-cone operator approximation errors. -/
theorem truncationError_eq_sum_errors (τ : ℝ≥0∞) (D v : ℝ → ℝ → ℝ) (Δx Δt : ℝ) (l : ℤ) (k : ℕ) :
    truncationError τ D v Δx Δt l k =
      (deriv (fun s ↦ deriv (fun u ↦ v ((l : ℝ) * Δx) u) s) ((k : ℝ) * Δt) -
          centralDiffTT v Δt ((l : ℝ) * Δx) ((k : ℝ) * Δt)) +
        fdCoeffA τ D Δx Δt l k *
          (deriv (fun u ↦ v ((l : ℝ) * Δx) u) ((k : ℝ) * Δt) -
            centralDiffT v Δt ((l : ℝ) * Δx) ((k : ℝ) * Δt)) -
        (1 / (2 * Real.pi)) * D ((l : ℝ) * Δx) ((k : ℝ) * Δt) *
          (nondimLightConeOpReal v ((l : ℝ) * Δx) ((k : ℝ) * Δt) -
            fdIntegralApprox v Δx Δt l k) := by
  rw [truncationError_def, fdCoeffA_def, fdCoeffB_def]
  ring

private def pderivX (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun u ↦ f u t) x

private def pderivT (f : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun u ↦ f x u) t

private lemma contDiff_uncurry_pderivT {f : ℝ → ℝ → ℝ} {m n : ℕ}
    (hf : ContDiff ℝ (m : ℕ∞ω) (Function.uncurry f)) (hnm : n + 1 ≤ m) :
    ContDiff ℝ (n : ℕ∞ω) (Function.uncurry (pderivT f)) := by
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p u ↦ f p.1 u
  have hF : ContDiff ℝ (m : ℕ∞ω) (Function.uncurry F) :=
    hf.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have h1 : ContDiff ℝ (n : ℕ∞ω) (fun p : ℝ × ℝ ↦
      fderiv ℝ (fun u ↦ f p.1 u) p.2 (1 : ℝ)) :=
    hF.fderiv_apply contDiff_snd (contDiff_const (c := (1 : ℝ)))
      (by exact_mod_cast hnm)
  have heq : (fun p : ℝ × ℝ ↦ fderiv ℝ (fun u ↦ f p.1 u) p.2 (1 : ℝ)) =
      Function.uncurry (pderivT f) := by
    ext p
    dsimp [Function.uncurry, pderivT]
    rw [fderiv_apply_one_eq_deriv]
  rwa [← heq]

private lemma contDiff_uncurry_pderivX {f : ℝ → ℝ → ℝ} {m n : ℕ}
    (hf : ContDiff ℝ (m : ℕ∞ω) (Function.uncurry f)) (hnm : n + 1 ≤ m) :
    ContDiff ℝ (n : ℕ∞ω) (Function.uncurry (pderivX f)) := by
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p u ↦ f u p.2
  have hF : ContDiff ℝ (m : ℕ∞ω) (Function.uncurry F) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst.snd)
  have h1 : ContDiff ℝ (n : ℕ∞ω) (fun p : ℝ × ℝ ↦
      fderiv ℝ (fun u ↦ f u p.2) p.1 (1 : ℝ)) :=
    hF.fderiv_apply contDiff_fst (contDiff_const (c := (1 : ℝ)))
      (by exact_mod_cast hnm)
  have heq : (fun p : ℝ × ℝ ↦ fderiv ℝ (fun u ↦ f u p.2) p.1 (1 : ℝ)) =
      Function.uncurry (pderivX f) := by
    ext p
    dsimp [Function.uncurry, pderivX]
    rw [fderiv_apply_one_eq_deriv]
  rwa [← heq]

private lemma abs_centralDiff1_sub_deriv_le {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {t h M₃ : ℝ}
    (hh : 0 < h) (hM₃ : ∀ u ∈ Icc (t - h) (t + h), |deriv (deriv (deriv f)) u| ≤ M₃) :
    |(f (t + h) - f (t - h)) / (2 * h) - deriv f t| ≤ (M₃ / 2) * h ^ 2 := by
  have hf1 : ContDiff ℝ 2 (deriv f) := by simpa using hf.iterate_deriv' 2 1
  have hf2 : ContDiff ℝ 1 (deriv (deriv f)) := by simpa using hf1.iterate_deriv' 1 1
  have hf3_cont : Continuous (deriv (deriv (deriv f))) := hf2.continuous_deriv le_rfl
  have hM₃_nn : 0 ≤ M₃ :=
    (abs_nonneg _).trans (hM₃ t ⟨by linarith, by linarith⟩)
  let g0 : ℝ → ℝ := fun s ↦ f (t + s) - f (t - s) - 2 * s * deriv f t
  let g1 : ℝ → ℝ := fun s ↦ deriv f (t + s) + deriv f (t - s) - 2 * deriv f t
  let g2 : ℝ → ℝ := fun s ↦ deriv (deriv f) (t + s) - deriv (deriv f) (t - s)
  let g3 : ℝ → ℝ := fun s ↦
    deriv (deriv (deriv f)) (t + s) + deriv (deriv (deriv f)) (t - s)
  let P : ℝ → ℝ := fun s ↦ g0 s + (h - s) * g1 s + ((h - s) ^ 2 / 2) * g2 s
  have hP_deriv : ∀ s ∈ uIcc 0 h, HasDerivAt P (((h - s) ^ 2 / 2) * g3 s) s := by
    intro s _
    have hd_add : HasDerivAt (fun u ↦ t + u) 1 s := (hasDerivAt_id s).const_add t
    have hd_sub : HasDerivAt (fun u ↦ t - u) (-1) s := (hasDerivAt_id s).const_sub t
    have hd_hs : HasDerivAt (fun u ↦ h - u) (-1) s := (hasDerivAt_id s).const_sub h
    have hd_g0 : HasDerivAt g0 (g1 s) s := by
      have h1 := ((hf.differentiable (by norm_num) (t + s)).hasDerivAt.scomp s hd_add)
      have h2 := ((hf.differentiable (by norm_num) (t - s)).hasDerivAt.scomp s hd_sub)
      have h3 : HasDerivAt (fun u ↦ 2 * u * deriv f t) (2 * deriv f t) s := by
        simpa [mul_assoc, one_mul] using ((hasDerivAt_id s).const_mul 2).mul_const (deriv f t)
      refine ((h1.sub h2).sub h3).congr_deriv ?_
      dsimp [g1]; ring
    have hd_g1 : HasDerivAt g1 (g2 s) s := by
      have h1 := ((hf1.differentiable (by norm_num) (t + s)).hasDerivAt.scomp s hd_add)
      have h2 := ((hf1.differentiable (by norm_num) (t - s)).hasDerivAt.scomp s hd_sub)
      refine ((h1.add h2).sub_const (2 * deriv f t)).congr_deriv ?_
      dsimp [g2]; ring
    have hd_g2 : HasDerivAt g2 (g3 s) s := by
      have h1 := ((hf2.differentiable one_ne_zero (t + s)).hasDerivAt.scomp s hd_add)
      have h2 := ((hf2.differentiable one_ne_zero (t - s)).hasDerivAt.scomp s hd_sub)
      refine (h1.sub h2).congr_deriv ?_
      dsimp [g3]; ring
    have hd_sq : HasDerivAt (fun u ↦ (h - u) ^ 2 / 2) (-(h - s)) s := by
      convert ((hd_hs.pow 2).div_const 2) using 1
      ring
    refine ((hd_g0.add (hd_hs.mul hd_g1)).add (hd_sq.mul hd_g2)).congr_deriv ?_
    ring
  have hP_int : IntervalIntegrable (fun s ↦ ((h - s) ^ 2 / 2) * g3 s) volume 0 h :=
    (by fun_prop : Continuous _).intervalIntegrable 0 h
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv hP_int
  have hP0 : P 0 = 0 := by
    dsimp only [P, g0, g1, g2]
    simp only [add_zero, sub_zero, mul_zero, zero_mul]
    ring
  have hPh : P h = g0 h := by simp [P]
  rw [hPh, hP0, sub_zero] at hftc
  have hg0_le : |g0 h| ≤ M₃ * h ^ 3 := by
    rw [← hftc, ← Real.norm_eq_abs]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := M₃ * h ^ 2) (f := fun s ↦ ((h - s) ^ 2 / 2) * g3 s) (a := 0) (b := h)
      fun s hs ↦ by
        rw [uIoc_of_le hh.le] at hs
        have h1 : |deriv (deriv (deriv f)) (t + s)| ≤ M₃ :=
          hM₃ (t + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have h2 : |deriv (deriv (deriv f)) (t - s)| ≤ M₃ :=
          hM₃ (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hg3 : |g3 s| ≤ 2 * M₃ :=
          (abs_add_le _ _).trans (by linarith)
        have hker : 0 ≤ (h - s) ^ 2 / 2 ∧ (h - s) ^ 2 / 2 ≤ h ^ 2 / 2 :=
          ⟨by positivity, by nlinarith [hs.1, hs.2]⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hker.1]
        calc ((h - s) ^ 2 / 2) * |g3 s|
            ≤ (h ^ 2 / 2) * (2 * M₃) := mul_le_mul hker.2 hg3 (abs_nonneg _) (by positivity)
          _ = M₃ * h ^ 2 := by ring
    simpa [sub_zero, abs_of_pos hh, pow_succ, mul_assoc] using hb
  have hdiv : (f (t + h) - f (t - h)) / (2 * h) - deriv f t = g0 h / (2 * h) := by
    dsimp [g0]
    field_simp [hh.ne']
  rw [hdiv, abs_div, abs_of_pos (by positivity : 0 < 2 * h)]
  calc |g0 h| / (2 * h)
      ≤ (M₃ * h ^ 3) / (2 * h) := div_le_div_of_nonneg_right hg0_le (by positivity)
    _ = (M₃ / 2) * h ^ 2 := by field_simp [hh.ne']

private lemma abs_centralDiff2_sub_deriv2_le {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {t h M₄ : ℝ}
    (hh : 0 < h)
    (hM₄ : ∀ u ∈ Icc (t - h) (t + h), |deriv (deriv (deriv (deriv f))) u| ≤ M₄) :
    |(f (t + h) + f (t - h) - 2 * f t) / h ^ 2 - deriv (deriv f) t| ≤ (M₄ / 3) * h ^ 2 := by
  have hf1 : ContDiff ℝ 3 (deriv f) := by simpa using hf.iterate_deriv' 3 1
  have hf2 : ContDiff ℝ 2 (deriv (deriv f)) := by simpa using hf1.iterate_deriv' 2 1
  have hf3 : ContDiff ℝ 1 (deriv (deriv (deriv f))) := by simpa using hf2.iterate_deriv' 1 1
  have hf4_cont : Continuous (deriv (deriv (deriv (deriv f)))) := hf3.continuous_deriv le_rfl
  have hM₄_nn : 0 ≤ M₄ :=
    (abs_nonneg _).trans (hM₄ t ⟨by linarith, by linarith⟩)
  let q0 : ℝ → ℝ := fun s ↦ f (t + s) + f (t - s) - 2 * f t - s ^ 2 * deriv (deriv f) t
  let q1 : ℝ → ℝ := fun s ↦ deriv f (t + s) - deriv f (t - s) - 2 * s * deriv (deriv f) t
  let q2 : ℝ → ℝ := fun s ↦
    deriv (deriv f) (t + s) + deriv (deriv f) (t - s) - 2 * deriv (deriv f) t
  let q3 : ℝ → ℝ := fun s ↦
    deriv (deriv (deriv f)) (t + s) - deriv (deriv (deriv f)) (t - s)
  let q4 : ℝ → ℝ := fun s ↦
    deriv (deriv (deriv (deriv f))) (t + s) + deriv (deriv (deriv (deriv f))) (t - s)
  let Q : ℝ → ℝ := fun s ↦
    q0 s + (h - s) * q1 s + ((h - s) ^ 2 / 2) * q2 s + ((h - s) ^ 3 / 6) * q3 s
  have hQ_deriv : ∀ s ∈ uIcc 0 h, HasDerivAt Q (((h - s) ^ 3 / 6) * q4 s) s := by
    intro s _
    have hd_add : HasDerivAt (fun u ↦ t + u) 1 s := (hasDerivAt_id s).const_add t
    have hd_sub : HasDerivAt (fun u ↦ t - u) (-1) s := (hasDerivAt_id s).const_sub t
    have hd_hs : HasDerivAt (fun u ↦ h - u) (-1) s := (hasDerivAt_id s).const_sub h
    have hd_q0 : HasDerivAt q0 (q1 s) s := by
      have h1 := ((hf.differentiable (by norm_num) (t + s)).hasDerivAt.scomp s hd_add)
      have h2 := ((hf.differentiable (by norm_num) (t - s)).hasDerivAt.scomp s hd_sub)
      have h3 : HasDerivAt (fun u ↦ u ^ 2 * deriv (deriv f) t)
          (2 * s * deriv (deriv f) t) s := by
        convert ((hasDerivAt_pow 2 s).mul_const (deriv (deriv f) t)) using 1; ring
      refine (((h1.add h2).sub_const (2 * f t)).sub h3).congr_deriv ?_
      dsimp [q1]; ring
    have hd_q1 : HasDerivAt q1 (q2 s) s := by
      have h1 := ((hf1.differentiable (by norm_num) (t + s)).hasDerivAt.scomp s hd_add)
      have h2 := ((hf1.differentiable (by norm_num) (t - s)).hasDerivAt.scomp s hd_sub)
      have h3 : HasDerivAt (fun u ↦ 2 * u * deriv (deriv f) t)
          (2 * deriv (deriv f) t) s := by
        simpa [mul_assoc, one_mul] using
          ((hasDerivAt_id s).const_mul 2).mul_const (deriv (deriv f) t)
      refine ((h1.sub h2).sub h3).congr_deriv ?_
      dsimp [q2]; ring
    have hd_q2 : HasDerivAt q2 (q3 s) s := by
      have h1 := ((hf2.differentiable (by norm_num) (t + s)).hasDerivAt.scomp s hd_add)
      have h2 := ((hf2.differentiable (by norm_num) (t - s)).hasDerivAt.scomp s hd_sub)
      refine ((h1.add h2).sub_const (2 * deriv (deriv f) t)).congr_deriv ?_
      dsimp [q3]; ring
    have hd_q3 : HasDerivAt q3 (q4 s) s := by
      have h1 := ((hf3.differentiable one_ne_zero (t + s)).hasDerivAt.scomp s hd_add)
      have h2 := ((hf3.differentiable one_ne_zero (t - s)).hasDerivAt.scomp s hd_sub)
      refine (h1.sub h2).congr_deriv ?_
      dsimp [q4]; ring
    have hd_sq : HasDerivAt (fun u ↦ (h - u) ^ 2 / 2) (-(h - s)) s := by
      convert ((hd_hs.pow 2).div_const 2) using 1; ring
    have hd_cu : HasDerivAt (fun u ↦ (h - u) ^ 3 / 6) (-((h - s) ^ 2 / 2)) s := by
      convert ((hd_hs.pow 3).div_const 6) using 1; ring
    refine (((hd_q0.add (hd_hs.mul hd_q1)).add (hd_sq.mul hd_q2)).add
      (hd_cu.mul hd_q3)).congr_deriv ?_
    ring
  have hQ_int : IntervalIntegrable (fun s ↦ ((h - s) ^ 3 / 6) * q4 s) volume 0 h :=
    (by fun_prop : Continuous _).intervalIntegrable 0 h
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hQ_deriv hQ_int
  have hQ0 : Q 0 = 0 := by simp [Q, q0, q1, q2, q3]; ring
  have hQh : Q h = q0 h := by simp [Q]
  rw [hQh, hQ0, sub_zero] at hftc
  have hq0_le : |q0 h| ≤ (M₄ / 3) * h ^ 4 := by
    rw [← hftc, ← Real.norm_eq_abs]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (M₄ / 3) * h ^ 3) (f := fun s ↦ ((h - s) ^ 3 / 6) * q4 s) (a := 0) (b := h)
      fun s hs ↦ by
        rw [uIoc_of_le hh.le] at hs
        have h1 : |deriv (deriv (deriv (deriv f))) (t + s)| ≤ M₄ :=
          hM₄ (t + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have h2 : |deriv (deriv (deriv (deriv f))) (t - s)| ≤ M₄ :=
          hM₄ (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hq4 : |q4 s| ≤ 2 * M₄ :=
          (abs_add_le _ _).trans (by linarith)
        have hker : 0 ≤ (h - s) ^ 3 / 6 ∧ (h - s) ^ 3 / 6 ≤ h ^ 3 / 6 := by
          have hhs0 : 0 ≤ h - s := by linarith [hs.2]
          refine ⟨div_nonneg (pow_nonneg hhs0 3) (by norm_num), ?_⟩
          have hle3 : (h - s) ^ 3 ≤ h ^ 3 := pow_le_pow_left₀ hhs0 (by linarith [hs.1]) 3
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hker.1]
        calc ((h - s) ^ 3 / 6) * |q4 s|
            ≤ (h ^ 3 / 6) * (2 * M₄) := mul_le_mul hker.2 hq4 (abs_nonneg _) (by positivity)
          _ = (M₄ / 3) * h ^ 3 := by ring
    simpa [sub_zero, abs_of_pos hh, pow_succ, mul_assoc] using hb
  have hdiv : (f (t + h) + f (t - h) - 2 * f t) / h ^ 2 - deriv (deriv f) t = q0 h / h ^ 2 := by
    dsimp [q0]
    field_simp [hh.ne']
  rw [hdiv, abs_div, abs_of_pos (sq_pos_of_pos hh)]
  calc |q0 h| / h ^ 2
      ≤ ((M₄ / 3) * h ^ 4) / h ^ 2 := div_le_div_of_nonneg_right hq0_le (sq_nonneg h)
    _ = (M₄ / 3) * h ^ 2 := by field_simp [hh.ne']

/-- Second-order Taylor consistency bound for `centralDiffTT` on any compact space-time box:
for $C^4$ smooth $v$, $|(d_t^+ d_t^-) v(x, t) - \partial_{tt} v(x, t)| \le C \Delta t^2$. -/
theorem exists_centralDiffTT_taylor_bound {v : ℝ → ℝ → ℝ}
    (hv : ContDiff ℝ 4 (Function.uncurry v)) {A T : ℝ} (_hA : 0 ≤ A) (hT : 0 < T) :
    ∃ C ≥ 0, ∀ {x t Δt : ℝ}, |x| ≤ A → 0 ≤ t → t ≤ T → 0 < Δt → Δt ≤ T →
      |centralDiffTT v Δt x t - deriv (fun s ↦ deriv (fun u ↦ v x u) s) t| ≤ C * Δt ^ 2 := by
  have hv4 : ContDiff ℝ (0 : ℕ∞ω) (Function.uncurry (pderivT (pderivT (pderivT (pderivT v))))) := by
    have h1 := contDiff_uncurry_pderivT (m := 4) (n := 3) hv (by norm_num)
    have h2 := contDiff_uncurry_pderivT (m := 3) (n := 2) h1 (by norm_num)
    have h3 := contDiff_uncurry_pderivT (m := 2) (n := 1) h2 (by norm_num)
    exact contDiff_uncurry_pderivT (m := 1) (n := 0) h3 (by norm_num)
  let K : Set (ℝ × ℝ) := Icc (-A) A ×ˢ Icc (-T) (2 * T)
  have hK_ne : K.Nonempty :=
    ⟨(0, 0), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne
    hv4.continuous.continuousOn.norm
  let M₄ : ℝ := ‖Function.uncurry (pderivT (pderivT (pderivT (pderivT v)))) p₀‖
  refine ⟨M₄ / 3, by positivity, fun {x t Δt} hx ht0 htT hΔt hΔtT ↦ ?_⟩
  have hf : ContDiff ℝ 4 (fun u ↦ v x u) :=
    hv.comp (contDiff_const.prodMk contDiff_id)
  rw [centralDiffTT_def]
  exact abs_centralDiff2_sub_deriv2_le hf hΔt fun u hu ↦ by
    rw [abs_le] at hx
    have hmem : (x, u) ∈ K :=
      ⟨⟨hx.1, hx.2⟩, ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
    have hbound := hp₀ hmem
    have hlhs : |deriv (deriv (deriv (deriv fun u' ↦ v x u'))) u| =
        ‖Function.uncurry (pderivT (pderivT (pderivT (pderivT v)))) (x, u)‖ := by
      rw [Real.norm_eq_abs]; rfl
    rw [hlhs]
    exact hbound

/-- Second-order Taylor consistency bound for `centralDiffT` on any compact space-time box:
for $C^4$ smooth $v$, $|d_t^0 v(x, t) - \partial_t v(x, t)| \le C \Delta t^2$. -/
theorem exists_centralDiffT_taylor_bound {v : ℝ → ℝ → ℝ}
    (hv : ContDiff ℝ 4 (Function.uncurry v)) {A T : ℝ} (_hA : 0 ≤ A) (hT : 0 < T) :
    ∃ C ≥ 0, ∀ {x t Δt : ℝ}, |x| ≤ A → 0 ≤ t → t ≤ T → 0 < Δt → Δt ≤ T →
      |centralDiffT v Δt x t - deriv (fun u ↦ v x u) t| ≤ C * Δt ^ 2 := by
  have hv3 : ContDiff ℝ (1 : ℕ∞ω) (Function.uncurry (pderivT (pderivT (pderivT v)))) := by
    have h1 := contDiff_uncurry_pderivT (m := 4) (n := 3) hv (by norm_num)
    have h2 := contDiff_uncurry_pderivT (m := 3) (n := 2) h1 (by norm_num)
    exact contDiff_uncurry_pderivT (m := 2) (n := 1) h2 (by norm_num)
  let K : Set (ℝ × ℝ) := Icc (-A) A ×ˢ Icc (-T) (2 * T)
  have hK_ne : K.Nonempty :=
    ⟨(0, 0), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne
    hv3.continuous.continuousOn.norm
  let M₃ : ℝ := ‖Function.uncurry (pderivT (pderivT (pderivT v))) p₀‖
  refine ⟨M₃ / 2, by positivity, fun {x t Δt} hx ht0 htT hΔt hΔtT ↦ ?_⟩
  have hf : ContDiff ℝ 3 (fun u ↦ v x u) :=
    (hv.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  rw [centralDiffT_def]
  exact abs_centralDiff1_sub_deriv_le hf hΔt fun u hu ↦ by
    rw [abs_le] at hx
    have hmem : (x, u) ∈ K :=
      ⟨⟨hx.1, hx.2⟩, ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
    have hbound := hp₀ hmem
    have hlhs : |deriv (deriv (deriv fun u' ↦ v x u')) u| =
        ‖Function.uncurry (pderivT (pderivT (pderivT v))) (x, u)‖ := by
      rw [Real.norm_eq_abs]; rfl
    rw [hlhs]
    exact hbound

/-- Second-order Taylor consistency bound for `centralDiffXX` on any compact space-time box:
for $C^4$ smooth $v$, $|(d_x^+ d_x^-) v(x, t) - v_{xx}(x, t)| \le C \Delta x^2$. -/
theorem exists_centralDiffXX_taylor_bound {v : ℝ → ℝ → ℝ}
    (hv : ContDiff ℝ 4 (Function.uncurry v)) {B T : ℝ} (_hB : 0 ≤ B) (hT : 0 < T) :
    ∃ C ≥ 0, ∀ {x t Δx : ℝ}, |x| ≤ B → 0 ≤ t → t ≤ T → 0 < Δx → Δx ≤ T →
      |centralDiffXX v Δx x t - spatialSecondDerivReal v x t| ≤ C * Δx ^ 2 := by
  have hv4 : ContDiff ℝ (0 : ℕ∞ω) (Function.uncurry (pderivX (pderivX (pderivX (pderivX v))))) := by
    have h1 := contDiff_uncurry_pderivX (m := 4) (n := 3) hv (by norm_num)
    have h2 := contDiff_uncurry_pderivX (m := 3) (n := 2) h1 (by norm_num)
    have h3 := contDiff_uncurry_pderivX (m := 2) (n := 1) h2 (by norm_num)
    exact contDiff_uncurry_pderivX (m := 1) (n := 0) h3 (by norm_num)
  let K : Set (ℝ × ℝ) := Icc (-B - T) (B + T) ×ˢ Icc 0 T
  have hK_ne : K.Nonempty :=
    ⟨(0, 0), ⟨by linarith, by linarith⟩, ⟨le_rfl, hT.le⟩⟩
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne
    hv4.continuous.continuousOn.norm
  let M₄ : ℝ := ‖Function.uncurry (pderivX (pderivX (pderivX (pderivX v)))) p₀‖
  refine ⟨M₄ / 3, by positivity, fun {x t Δx} hx ht0 htT hΔx hΔxT ↦ ?_⟩
  have hf : ContDiff ℝ 4 (fun u ↦ v u t) :=
    hv.comp (contDiff_id.prodMk contDiff_const)
  rw [centralDiffXX_def, spatialSecondDerivReal_def]
  exact abs_centralDiff2_sub_deriv2_le hf hΔx fun u hu ↦ by
    rw [abs_le] at hx
    have hmem : (u, t) ∈ K :=
      ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ⟨ht0, htT⟩⟩
    have hbound := hp₀ hmem
    have hlhs : |deriv (deriv (deriv (deriv fun u' ↦ v u' t))) u| =
        ‖Function.uncurry (pderivX (pderivX (pderivX (pderivX v)))) (u, t)‖ := by
      rw [Real.norm_eq_abs]; rfl
    rw [hlhs]
    exact hbound

/-- Spatial finite-difference replacement bound in $F_{l, k}$: if `centralDiffXX v Δx`
approximates `spatialSecondDerivReal v` within $M \Delta x^2$ on the backwards light cone of
$(l \Delta x, k \Delta t)$, $\Delta x > 0$, $\Delta t = \Delta x$, and $k \Delta t \le T$, then
replacing exact $v_{xx}$ by `centralDiffXX v Δx` changes $F_{l, k}$ by at most
$\left(\frac{\pi \Delta t}{4} + 2 T\right) M \Delta x^2$. -/
theorem abs_fdIntegralApproxFromVxx_sub_fdIntegralApprox_le_on_cone {v : ℝ → ℝ → ℝ}
    {Δx Δt T M : ℝ} {l : ℤ} {k : ℕ}
    (hΔx : 0 < Δx) (hstep : Δt = Δx) (ht : (k : ℝ) * Δt ≤ T)
    (hM_tip : |centralDiffXX v Δx ((l : ℝ) * Δx) ((k : ℝ) * Δt) -
        spatialSecondDerivReal v ((l : ℝ) * Δx) ((k : ℝ) * Δt)| ≤ M * Δx ^ 2)
    (hM_cone : ∀ k' ∈ Finset.Icc (1 : ℕ) (k - 1),
      ∀ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
        |centralDiffXX v Δx ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt) -
          spatialSecondDerivReal v ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt)| ≤ M * Δx ^ 2) :
    |fdIntegralApproxFromVxx (spatialSecondDerivReal v) Δx Δt l k -
        fdIntegralApprox v Δx Δt l k| ≤
      ((Real.pi * Δt / 4) + 2 * T) * M * Δx ^ 2 := by
  have hM_nn : 0 ≤ M := by
    have hsq_pos : 0 < Δx ^ 2 := sq_pos_of_pos hΔx
    have h0 : 0 ≤ M * Δx ^ 2 := (abs_nonneg _).trans hM_tip
    exact nonneg_of_mul_nonneg_left h0 hsq_pos
  have hΔt_pos : 0 < Δt := hstep ▸ hΔx
  rw [fdIntegralApprox_def, fdIntegralApproxFromVxx_def, fdIntegralApproxFromVxx_def]
  have hdiff :
      ((Real.pi * Δt / 4) * spatialSecondDerivReal v ((l : ℝ) * Δx) ((k : ℝ) * Δt) +
          Δx * ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1), (1 / (k' : ℝ) ^ 2) *
            ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
              Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
                spatialSecondDerivReal v ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt)) -
        ((Real.pi * Δt / 4) * centralDiffXX v Δx ((l : ℝ) * Δx) ((k : ℝ) * Δt) +
          Δx * ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1), (1 / (k' : ℝ) ^ 2) *
            ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
              Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
                centralDiffXX v Δx ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt)) =
      (Real.pi * Δt / 4) *
          (spatialSecondDerivReal v ((l : ℝ) * Δx) ((k : ℝ) * Δt) -
            centralDiffXX v Δx ((l : ℝ) * Δx) ((k : ℝ) * Δt)) +
        Δx * ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1), (1 / (k' : ℝ) ^ 2) *
          ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
            Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
              (spatialSecondDerivReal v ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt) -
                centralDiffXX v Δx ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt)) := by
    have h1 :
        (∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1), (1 / (k' : ℝ) ^ 2) *
            ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
              Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
                spatialSecondDerivReal v ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt)) -
          (∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1), (1 / (k' : ℝ) ^ 2) *
            ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
              Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
                centralDiffXX v Δx ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt)) =
          ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1), (1 / (k' : ℝ) ^ 2) *
            ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
              Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
                (spatialSecondDerivReal v ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt) -
                  centralDiffXX v Δx ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      ring
    rw [show (Real.pi * Δt / 4 * spatialSecondDerivReal v ((l : ℝ) * Δx) ((k : ℝ) * Δt) +
          Δx * ∑ k' ∈ Finset.Icc 1 (k - 1), _) -
        (Real.pi * Δt / 4 * centralDiffXX v Δx ((l : ℝ) * Δx) ((k : ℝ) * Δt) +
          Δx * ∑ k' ∈ Finset.Icc 1 (k - 1), _) =
      Real.pi * Δt / 4 *
          (spatialSecondDerivReal v ((l : ℝ) * Δx) ((k : ℝ) * Δt) -
            centralDiffXX v Δx ((l : ℝ) * Δx) ((k : ℝ) * Δt)) +
        Δx * ((∑ k' ∈ Finset.Icc 1 (k - 1), (1 / (k' : ℝ) ^ 2) *
            ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
              Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
                spatialSecondDerivReal v ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt)) -
          (∑ k' ∈ Finset.Icc 1 (k - 1), (1 / (k' : ℝ) ^ 2) *
            ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
              Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
                centralDiffXX v Δx ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt))) from by ring, h1]
  rw [hdiff]
  have htip :
      |(Real.pi * Δt / 4) *
          (spatialSecondDerivReal v ((l : ℝ) * Δx) ((k : ℝ) * Δt) -
            centralDiffXX v Δx ((l : ℝ) * Δx) ((k : ℝ) * Δt))| ≤
        (Real.pi * Δt / 4) * (M * Δx ^ 2) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi * Δt / 4), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hM_tip (by positivity)
  have hsum_le :
      |Δx * ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1), (1 / (k' : ℝ) ^ 2) *
          ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
            Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
              (spatialSecondDerivReal v ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt) -
                centralDiffXX v Δx ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt))| ≤
        2 * T * M * Δx ^ 2 := by
    rw [abs_mul, abs_of_pos hΔx]
    have hslice : ∀ k' ∈ Finset.Icc (1 : ℕ) (k - 1),
        |(1 / (k' : ℝ) ^ 2) * ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
            Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
              (spatialSecondDerivReal v ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt) -
                centralDiffXX v Δx ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt))| ≤
          2 * M * Δx ^ 2 := by
      intro k' hk'
      have hk'_pos : 0 < (k' : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk').1
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (k' : ℝ) ^ 2)]
      have hl_sum :
          |∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
              Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) *
                (spatialSecondDerivReal v ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt) -
                  centralDiffXX v Δx ((l - l' : ℤ) * Δx) ((k - k' : ℤ) * Δt))| ≤
            ∑ _l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1), (k' : ℝ) * (M * Δx ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l' hl' ↦ ?_)
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_sub_comm]
        have hrt : Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) ≤ (k' : ℝ) := by
          have hsub : (k' : ℝ) ^ 2 - (l' : ℝ) ^ 2 ≤ (k' : ℝ) ^ 2 := sub_le_self _ (sq_nonneg _)
          exact (Real.sqrt_le_sqrt hsub).trans_eq (Real.sqrt_sq hk'_pos.le)
        exact mul_le_mul hrt (hM_cone k' hk' l' hl') (abs_nonneg _) hk'_pos.le
      have hcard : ((Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1)).card : ℝ) ≤ 2 * (k' : ℝ) := by
        have hc : (Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1)).card ≤ 2 * k' := by
          rw [Int.card_Icc]
          omega
        exact_mod_cast hc
      calc (1 / (k' : ℝ) ^ 2) * |∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1), _|
          ≤ (1 / (k' : ℝ) ^ 2) *
              (((Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1)).card : ℝ) *
                ((k' : ℝ) * (M * Δx ^ 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simpa [Finset.sum_const, nsmul_eq_mul] using hl_sum
        _ ≤ (1 / (k' : ℝ) ^ 2) * ((2 * (k' : ℝ)) * ((k' : ℝ) * (M * Δx ^ 2))) := by
            gcongr
        _ = 2 * M * Δx ^ 2 := by
            field_simp [hk'_pos.ne']
    have hcard_k : ((Finset.Icc (1 : ℕ) (k - 1)).card : ℝ) ≤ (k : ℝ) := by
      have hc : (Finset.Icc (1 : ℕ) (k - 1)).card ≤ k := by
        rw [Nat.card_Icc]
        omega
      exact_mod_cast hc
    calc Δx * |∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1), _|
        ≤ Δx * ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1), |(1 / (k' : ℝ) ^ 2) * _| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hΔx.le
      _ ≤ Δx * ∑ _k' ∈ Finset.Icc (1 : ℕ) (k - 1), (2 * M * Δx ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hslice) hΔx.le
      _ = Δx * (((Finset.Icc (1 : ℕ) (k - 1)).card : ℝ) * (2 * M * Δx ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Δt * ((k : ℝ) * (2 * M * Δx ^ 2)) := by
          rw [hstep]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcard_k (by positivity)) hΔx.le
      _ = 2 * ((k : ℝ) * Δt) * M * Δx ^ 2 := by ring
      _ ≤ 2 * T * M * Δx ^ 2 := by
          have hMx : 0 ≤ 2 * M * Δx ^ 2 := by positivity
          calc 2 * ((k : ℝ) * Δt) * M * Δx ^ 2
              = ((k : ℝ) * Δt) * (2 * M * Δx ^ 2) := by ring
            _ ≤ T * (2 * M * Δx ^ 2) := mul_le_mul_of_nonneg_right ht hMx
            _ = 2 * T * M * Δx ^ 2 := by ring
  calc |(Real.pi * Δt / 4) * _ + Δx * _|
      ≤ |(Real.pi * Δt / 4) * _| + |Δx * _| := abs_add_le _ _
    _ ≤ (Real.pi * Δt / 4) * (M * Δx ^ 2) + 2 * T * M * Δx ^ 2 := add_le_add htip hsum_le
    _ = ((Real.pi * Δt / 4) + 2 * T) * M * Δx ^ 2 := by ring

/-- Global-bound specialization of the spatial finite-difference replacement estimate in
$F_{l, k}$. -/
theorem abs_fdIntegralApproxFromVxx_sub_fdIntegralApprox_le {v : ℝ → ℝ → ℝ}
    {Δx Δt T M : ℝ} {l : ℤ} {k : ℕ}
    (hΔx : 0 < Δx) (hstep : Δt = Δx) (ht : (k : ℝ) * Δt ≤ T)
    (hM : ∀ x t, |centralDiffXX v Δx x t - spatialSecondDerivReal v x t| ≤ M * Δx ^ 2) :
    |fdIntegralApproxFromVxx (spatialSecondDerivReal v) Δx Δt l k -
        fdIntegralApprox v Δx Δt l k| ≤
      ((Real.pi * Δt / 4) + 2 * T) * M * Δx ^ 2 :=
  abs_fdIntegralApproxFromVxx_sub_fdIntegralApprox_le_on_cone hΔx hstep ht
    (hM _ _) (fun _ _ _ _ ↦ hM _ _)

private lemma inv_sqrt_sub_inv_sqrt_succ_ge {j : ℕ} (hj : 1 ≤ j) :
    1 / ((j + 1 : ℝ) * Real.sqrt (j + 1 : ℝ)) ≤
      2 * (1 / Real.sqrt (j : ℝ) - 1 / Real.sqrt (j + 1 : ℝ)) := by
  have hj_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hj1_pos : 0 < (j + 1 : ℝ) := by linarith
  have hsj : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr hj_pos
  have hsj1 : 0 < Real.sqrt (j + 1 : ℝ) := Real.sqrt_pos.mpr hj1_pos
  have hid : (Real.sqrt (j + 1 : ℝ) - Real.sqrt (j : ℝ)) *
      (Real.sqrt (j + 1 : ℝ) + Real.sqrt (j : ℝ)) = 1 := by
    nlinarith [Real.sq_sqrt hj_pos.le, Real.sq_sqrt hj1_pos.le]
  have hdiff_eq : 1 / Real.sqrt (j : ℝ) - 1 / Real.sqrt (j + 1 : ℝ) =
      1 / (Real.sqrt (j : ℝ) * Real.sqrt (j + 1 : ℝ) *
        (Real.sqrt (j + 1 : ℝ) + Real.sqrt (j : ℝ))) := by
    have hmul : (Real.sqrt (j + 1 : ℝ) - Real.sqrt (j : ℝ)) =
        1 / (Real.sqrt (j + 1 : ℝ) + Real.sqrt (j : ℝ)) := by
      have hne : Real.sqrt (j + 1 : ℝ) + Real.sqrt (j : ℝ) ≠ 0 := by positivity
      field_simp [hne]
      linarith [hid]
    calc 1 / Real.sqrt (j : ℝ) - 1 / Real.sqrt (j + 1 : ℝ)
        = (Real.sqrt (j + 1 : ℝ) - Real.sqrt (j : ℝ)) /
            (Real.sqrt (j : ℝ) * Real.sqrt (j + 1 : ℝ)) := by
          field_simp [hsj.ne', hsj1.ne']
      _ = (1 / (Real.sqrt (j + 1 : ℝ) + Real.sqrt (j : ℝ))) /
            (Real.sqrt (j : ℝ) * Real.sqrt (j + 1 : ℝ)) := by rw [hmul]
      _ = 1 / (Real.sqrt (j : ℝ) * Real.sqrt (j + 1 : ℝ) *
            (Real.sqrt (j + 1 : ℝ) + Real.sqrt (j : ℝ))) := by
          field_simp [hsj.ne', hsj1.ne']
  rw [hdiff_eq]
  have hden : Real.sqrt (j : ℝ) * Real.sqrt (j + 1 : ℝ) *
      (Real.sqrt (j + 1 : ℝ) + Real.sqrt (j : ℝ)) ≤
      2 * ((j + 1 : ℝ) * Real.sqrt (j + 1 : ℝ)) := by
    have h1 : Real.sqrt (j : ℝ) ≤ Real.sqrt (j + 1 : ℝ) :=
      Real.sqrt_le_sqrt (by linarith)
    calc Real.sqrt (j : ℝ) * Real.sqrt (j + 1 : ℝ) * (Real.sqrt (j + 1 : ℝ) + Real.sqrt (j : ℝ))
        ≤ Real.sqrt (j + 1 : ℝ) * Real.sqrt (j + 1 : ℝ) * (2 * Real.sqrt (j + 1 : ℝ)) := by
          gcongr; linarith
      _ = 2 * ((Real.sqrt (j + 1 : ℝ)) ^ 2 * Real.sqrt (j + 1 : ℝ)) := by ring
      _ = 2 * ((j + 1 : ℝ) * Real.sqrt (j + 1 : ℝ)) := by rw [Real.sq_sqrt hj1_pos.le]
  have hden_pos : 0 < Real.sqrt (j : ℝ) * Real.sqrt (j + 1 : ℝ) *
      (Real.sqrt (j + 1 : ℝ) + Real.sqrt (j : ℝ)) := by positivity
  calc 1 / ((j + 1 : ℝ) * Real.sqrt (j + 1 : ℝ))
      = 2 * (1 / (2 * ((j + 1 : ℝ) * Real.sqrt (j + 1 : ℝ)))) := by
        field_simp [hj1_pos.ne', hsj1.ne']
    _ ≤ 2 * (1 / (Real.sqrt (j : ℝ) * Real.sqrt (j + 1 : ℝ) *
          (Real.sqrt (j + 1 : ℝ) + Real.sqrt (j : ℝ)))) := by
        gcongr

lemma sum_Icc_inv_pow_three_halves_le (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, 1 / ((j : ℝ) * Real.sqrt (j : ℝ)) ≤ 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hsplit : ∑ j ∈ Finset.Icc 1 n, 1 / ((j : ℝ) * Real.sqrt (j : ℝ)) =
      1 + ∑ j ∈ Finset.Ico 1 n, 1 / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) := by
    have h1 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
    rw [h1, Finset.sum_insert hnot]
    simp only [Nat.cast_one, Real.sqrt_one, mul_one, div_one]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_Ico]; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
  rw [hsplit]
  have hbd : ∑ j ∈ Finset.Ico 1 n, 1 / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) ≤ 2 := by
    calc ∑ j ∈ Finset.Ico 1 n, 1 / (((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ))
        ≤ ∑ j ∈ Finset.Ico 1 n, (2 * (1 / Real.sqrt (j : ℝ) - 1 / Real.sqrt (j + 1 : ℝ))) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          push_cast
          exact inv_sqrt_sub_inv_sqrt_succ_ge (Finset.mem_Ico.mp hj).1
      _ = 2 * ∑ j ∈ Finset.Ico 1 n, (1 / Real.sqrt (j : ℝ) - 1 / Real.sqrt ((j + 1 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
          congr 2; ext j; push_cast; rfl
      _ = 2 * (1 / Real.sqrt ((1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
          have htel :
              ∑ j ∈ Finset.Ico 1 n, (1 / Real.sqrt (j : ℝ) - 1 / Real.sqrt ((j + 1 : ℕ) : ℝ)) =
                1 / Real.sqrt ((1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ) := by
            have hneg := Finset.sum_Ico_sub (fun j : ℕ ↦ 1 / Real.sqrt (j : ℝ)) hn
            have hrw :
                ∑ j ∈ Finset.Ico 1 n, (1 / Real.sqrt (j : ℝ) - 1 / Real.sqrt ((j + 1 : ℕ) : ℝ)) =
                  -(∑ j ∈ Finset.Ico 1 n,
                    (1 / Real.sqrt ((j + 1 : ℕ) : ℝ) - 1 / Real.sqrt (j : ℝ))) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hrw, hneg]
            ring
          rw [htel]
      _ ≤ 2 * 1 := by
          gcongr
          simp only [Nat.cast_one, Real.sqrt_one, div_one]
          linarith [show 0 ≤ 1 / Real.sqrt (n : ℝ) by positivity]
      _ = 2 := by ring
  linarith

private lemma semicircle_half_trapezoidal_error_le {n : ℕ} (hn : 0 < n) :
    |(∫ s in (0 : ℝ)..1, Real.sqrt (1 - s ^ 2)) -
        intervalIntegral.compositeTrapezoidal (fun s ↦ Real.sqrt (1 - s ^ 2)) 0 1 n| ≤
      2 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let w : ℝ → ℝ := fun s ↦ Real.sqrt (1 - s ^ 2)
  have hw_cont : Continuous w := by fun_prop
  have hsplit : ∫ s in (0 : ℝ)..1, w s =
      ∑ m ∈ Finset.range n,
        ∫ s in intervalIntegral.trapezoidalNode 0 1 n m..
            intervalIntegral.trapezoidalNode 0 1 n (m + 1), w s := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := intervalIntegral.trapezoidalNode 0 1 n) (n := n) (f := w) (μ := volume)
      fun m _ ↦ hw_cont.intervalIntegrable _ _
    rw [intervalIntegral.trapezoidalNode_zero,
      intervalIntegral.trapezoidalNode_self 0 1 hn.ne'] at h
    exact h.symm
  rw [hsplit, intervalIntegral.compositeTrapezoidal_def, ← Finset.sum_sub_distrib]
  have hrange_split :
      Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
  have hnot : n - 1 ∉ Finset.range (n - 1) := Finset.notMem_range_self
  have hlast_panel :
      |(∫ s in intervalIntegral.trapezoidalNode 0 1 n (n - 1)..
            intervalIntegral.trapezoidalNode 0 1 n ((n - 1) + 1), w s) -
          intervalIntegral.trapezoidalRule w
            (intervalIntegral.trapezoidalNode 0 1 n (n - 1))
            (intervalIntegral.trapezoidalNode 0 1 n ((n - 1) + 1))| ≤
        Real.sqrt 2 / (2 * ((n : ℝ) * Real.sqrt (n : ℝ))) := by
    rw [Nat.sub_add_cancel hn]
    let a := intervalIntegral.trapezoidalNode 0 1 n (n - 1)
    have ha_eq : a = 1 - 1 / (n : ℝ) := by
      simp only [a, intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def,
        sub_zero, zero_add]
      rw [Nat.cast_sub hn, Nat.cast_one]
      field_simp [hn_pos.ne']
    have hb_eq : intervalIntegral.trapezoidalNode 0 1 n n = 1 :=
      intervalIntegral.trapezoidalNode_self 0 1 hn.ne'
    rw [hb_eq]
    have ha_le_one : a ≤ 1 := by rw [ha_eq]; linarith [show 0 < 1 / (n : ℝ) by positivity]
    have hwa : w a ≤ Real.sqrt (2 / (n : ℝ)) := by
      dsimp [w]
      rw [ha_eq]
      refine Real.sqrt_le_sqrt ?_
      have hsq : 1 - (1 - 1 / (n : ℝ)) ^ 2 = 2 / (n : ℝ) - 1 / (n : ℝ) ^ 2 := by ring
      linarith [show 0 ≤ 1 / (n : ℝ) ^ 2 by positivity]
    have hw1 : w 1 = 0 := by simp [w]
    have hw_int : IntervalIntegrable w volume a 1 := hw_cont.intervalIntegrable a 1
    have hlo : 0 ≤ ∫ s in a..1, w s :=
      intervalIntegral.integral_nonneg ha_le_one fun s _ ↦ Real.sqrt_nonneg _
    have hhi : ∫ s in a..1, w s ≤ (1 - a) * w a := by
      have hc := intervalIntegral.integral_mono_on (a := a) (b := 1) (f := w) (g := fun _ ↦ w a)
        ha_le_one hw_int intervalIntegrable_const fun s hs ↦ by
          have ha0 : 0 ≤ a := by
            rw [ha_eq, sub_nonneg, div_le_one hn_pos]
            exact_mod_cast hn
          refine Real.sqrt_le_sqrt ?_
          nlinarith [hs.1, ha0]
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hc
    have htrap_val : intervalIntegral.trapezoidalRule w a 1 = (1 - a) * (w a / 2) := by
      rw [intervalIntegral.trapezoidalRule_def, hw1, add_zero]
      ring
    rw [htrap_val]
    have h1a : 1 - a = 1 / (n : ℝ) := by rw [ha_eq]; ring
    have hbound : |(∫ s in a..1, w s) - (1 - a) * (w a / 2)| ≤ (1 - a) * (w a / 2) := by
      rw [abs_le]
      constructor
      · have h0 : 0 ≤ (1 - a) * (w a / 2) :=
          mul_nonneg (sub_nonneg.mpr ha_le_one) (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
        linarith
      · linarith
    calc |(∫ s in a..1, w s) - (1 - a) * (w a / 2)|
        ≤ (1 - a) * (w a / 2) := hbound
      _ ≤ (1 / (n : ℝ)) * (Real.sqrt (2 / (n : ℝ)) / 2) := by
          rw [h1a]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hwa (by norm_num))
            (by positivity)
      _ = Real.sqrt 2 / (2 * ((n : ℝ) * Real.sqrt (n : ℝ))) := by
          rw [Real.sqrt_div (by norm_num)]
          ring
  have hinterior_panel : ∀ m ∈ Finset.range (n - 1),
      |(∫ s in intervalIntegral.trapezoidalNode 0 1 n m..
            intervalIntegral.trapezoidalNode 0 1 n (m + 1), w s) -
          intervalIntegral.trapezoidalRule w
            (intervalIntegral.trapezoidalNode 0 1 n m)
            (intervalIntegral.trapezoidalNode 0 1 n (m + 1))| ≤
        (1 / (12 * ((n : ℝ) * Real.sqrt (n : ℝ)))) *
          (1 / (((n - 1 - m : ℕ) : ℝ) * Real.sqrt ((n - 1 - m : ℕ) : ℝ))) := by
    intro m hm
    have hm_lt : m < n - 1 := Finset.mem_range.mp hm
    let a := intervalIntegral.trapezoidalNode 0 1 n m
    let b := intervalIntegral.trapezoidalNode 0 1 n (m + 1)
    have hab : a ≤ b := intervalIntegral.trapezoidalNode_mono (by norm_num) n (Nat.le_succ m)
    have ha0 : 0 ≤ a :=
      (intervalIntegral.trapezoidalNode_mem_Icc (by norm_num : (0 : ℝ) ≤ 1) hn.ne'
        (by omega : m ≤ n)).1
    have hb_eq : b = ((m + 1 : ℕ) : ℝ) / (n : ℝ) := by
      simp only [b, intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def,
        sub_zero, zero_add]
      ring
    have hb_lt_one : b < 1 := by
      rw [hb_eq, div_lt_one hn_pos]
      exact_mod_cast (by omega : m + 1 < n)
    have hsub : Icc a b ⊆ Ioo (-1 : ℝ) 1 := fun s hs ↦
      ⟨by linarith [hs.1, ha0], by linarith [hs.2, hb_lt_one]⟩
    let w' : ℝ → ℝ := fun s ↦ -s / Real.sqrt (1 - s ^ 2)
    let w'' : ℝ → ℝ := fun s ↦ -((1 - s ^ 2) * Real.sqrt (1 - s ^ 2))⁻¹
    have hw_deriv1 : ∀ s ∈ Icc a b, HasDerivAt w (w' s) s := fun s hs ↦ by
      have hs1 := hsub hs
      have hpos : 0 < 1 - s ^ 2 := by nlinarith [hs1.1, hs1.2]
      have hsq : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * s) s := by
        have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by
          simpa using hasDerivAt_pow 2 s
        exact ((hasDerivAt_const s (1 : ℝ)).sub hp).congr_deriv (by ring)
      refine (hsq.sqrt hpos.ne').congr_deriv ?_
      dsimp [w']; ring
    have hw_deriv2 : ∀ s ∈ Icc a b, HasDerivAt w' (w'' s) s := fun s hs ↦ by
      have hs1 := hsub hs
      have hpos : 0 < 1 - s ^ 2 := by nlinarith [hs1.1, hs1.2]
      have hsq : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * s) s := by
        have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by
          simpa using hasDerivAt_pow 2 s
        exact ((hasDerivAt_const s (1 : ℝ)).sub hp).congr_deriv (by ring)
      have hrt := hsq.sqrt hpos.ne'
      have hquot := (hasDerivAt_id s).neg.div hrt (Real.sqrt_ne_zero'.mpr hpos)
      refine hquot.congr_deriv ?_
      dsimp [w', w'']
      have hsqrt_ne : Real.sqrt (1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hsqrt_ne]
      rw [Real.sq_sqrt hpos.le]
      ring
    have hw''_cont : IntervalIntegrable w'' volume a b := by
      have hc : ContinuousOn w'' (Icc a b) := fun s hs ↦ by
        have hpos : 0 < 1 - s ^ 2 := by nlinarith [(hsub hs).1, (hsub hs).2]
        have hd : ContinuousAt (fun y : ℝ ↦ -((1 - y ^ 2) * Real.sqrt (1 - y ^ 2))⁻¹) s :=
          (ContinuousAt.inv₀
            ((continuousAt_const.sub (continuousAt_id.pow 2)).mul
              ((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt))
            (mul_ne_zero hpos.ne' (Real.sqrt_pos.mpr hpos).ne')).neg
        exact hd.continuousWithinAt
      exact hc.intervalIntegrable_of_Icc hab
    let j : ℕ := n - 1 - m
    have hj_pos : 0 < j := by omega
    have hj_real : (j : ℝ) = (n : ℝ) - ((m + 1 : ℕ) : ℝ) := by
      have hm_le : 1 ≤ n := by omega
      have hm_le' : m + 1 ≤ n := by omega
      have hj_eq : j = n - (m + 1) := by dsimp [j]; omega
      rw [hj_eq, Nat.cast_sub hm_le']
    have h1_sub_b : 1 - b = (j : ℝ) / (n : ℝ) := by
      rw [hb_eq, hj_real]
      field_simp [hn_pos.ne']
    have hM_bound : ∀ s ∈ Icc a b,
        |w'' s| ≤ ((n : ℝ) * Real.sqrt (n : ℝ)) / ((j : ℝ) * Real.sqrt (j : ℝ)) := by
      intro s hs
      have hs1 := hsub hs
      have hs_nn : 0 ≤ s := le_trans ha0 hs.1
      have h_ge : (j : ℝ) / (n : ℝ) ≤ 1 - s ^ 2 := by
        have h1ms : 1 - b ≤ 1 - s := sub_le_sub_left hs.2 1
        have h1ps : 1 ≤ 1 + s := by linarith
        calc (j : ℝ) / (n : ℝ) = 1 - b := h1_sub_b.symm
          _ ≤ 1 - s := h1ms
          _ ≤ (1 - s) * (1 + s) := le_mul_of_one_le_right (by linarith [hs1.2]) h1ps
          _ = 1 - s ^ 2 := by ring
      have hj_pos_r : 0 < (j : ℝ) := Nat.cast_pos.mpr hj_pos
      have hden_ge : ((j : ℝ) / (n : ℝ)) * Real.sqrt ((j : ℝ) / (n : ℝ)) ≤
          (1 - s ^ 2) * Real.sqrt (1 - s ^ 2) :=
        mul_le_mul h_ge (Real.sqrt_le_sqrt h_ge) (Real.sqrt_nonneg _)
          (by nlinarith [hs1.1, hs1.2])
      have hden_pos : 0 < ((j : ℝ) / (n : ℝ)) * Real.sqrt ((j : ℝ) / (n : ℝ)) := by positivity
      have hpos_s : 0 < 1 - s ^ 2 := by nlinarith [hs1.1, hs1.2]
      have hpos_den : 0 < (1 - s ^ 2) * Real.sqrt (1 - s ^ 2) := by positivity
      dsimp [w'']
      rw [abs_neg, abs_inv, abs_of_pos hpos_den]
      have hinv := inv_anti₀ hden_pos hden_ge
      refine hinv.trans_eq ?_
      rw [Real.sqrt_div hj_pos_r.le]
      field_simp [hn_pos.ne', hj_pos_r.ne', (Real.sqrt_pos.mpr hn_pos).ne',
        (Real.sqrt_pos.mpr hj_pos_r).ne']
    have hpeano := intervalIntegral.abs_integral_sub_trapezoidalRule_le hab
      (fun s hs ↦ hw_deriv1 s hs) (fun s hs ↦ hw_deriv2 s hs) hw''_cont hM_bound
    have hba : b - a = 1 / (n : ℝ) := by
      have h := intervalIntegral.trapezoidalNode_succ_sub 0 1 n m
      rw [intervalIntegral.trapezoidalStep_def, sub_zero] at h
      exact h
    rw [hba] at hpeano
    refine hpeano.trans_eq ?_
    have hj_ne : (j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj_pos).ne'
    have hsj_ne : Real.sqrt (j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hj_pos)).ne'
    have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    dsimp [j]
    have hnsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    calc ((n : ℝ) * Real.sqrt (n : ℝ)) / (((n - 1 - m : ℕ) : ℝ) *
            Real.sqrt ((n - 1 - m : ℕ) : ℝ)) * (1 / (n : ℝ)) ^ 3 / 12
        = ((n : ℝ) * Real.sqrt (n : ℝ) / (((n - 1 - m : ℕ) : ℝ) *
            Real.sqrt ((n - 1 - m : ℕ) : ℝ))) * (1 / (n : ℝ) ^ 3) / 12 := by ring
      _ = (1 / (12 * ((n : ℝ) * Real.sqrt (n : ℝ)))) *
            (1 / (((n - 1 - m : ℕ) : ℝ) * Real.sqrt ((n - 1 - m : ℕ) : ℝ))) := by
          field_simp [hn_pos.ne', hsn_ne, hsj_ne, hj_ne]
          rw [hnsq]
  have hsum_interior :
      ∑ m ∈ Finset.range (n - 1),
          (1 / (12 * ((n : ℝ) * Real.sqrt (n : ℝ)))) *
            (1 / (((n - 1 - m : ℕ) : ℝ) * Real.sqrt ((n - 1 - m : ℕ) : ℝ))) ≤
        1 / (4 * ((n : ℝ) * Real.sqrt (n : ℝ))) := by
    rw [← Finset.mul_sum]
    have hbij :
        ∑ m ∈ Finset.range (n - 1),
            (1 / (((n - 1 - m : ℕ) : ℝ) * Real.sqrt ((n - 1 - m : ℕ) : ℝ))) =
          ∑ j ∈ Finset.Icc 1 (n - 1), 1 / ((j : ℝ) * Real.sqrt (j : ℝ)) := by
      refine Finset.sum_bij (fun m _ ↦ n - 1 - m) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
      · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_range] at hm₁ hm₂; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij]
    have h3 := sum_Icc_inv_pow_three_halves_le (n - 1)
    calc (1 / (12 * ((n : ℝ) * Real.sqrt (n : ℝ)))) *
            ∑ j ∈ Finset.Icc 1 (n - 1), 1 / ((j : ℝ) * Real.sqrt (j : ℝ))
        ≤ (1 / (12 * ((n : ℝ) * Real.sqrt (n : ℝ)))) * 3 := by gcongr
      _ = 1 / (4 * ((n : ℝ) * Real.sqrt (n : ℝ))) := by ring
  calc
    |∑ m ∈ Finset.range n,
        ((∫ s in intervalIntegral.trapezoidalNode 0 1 n m..
            intervalIntegral.trapezoidalNode 0 1 n (m + 1), w s) -
          intervalIntegral.trapezoidalRule w
            (intervalIntegral.trapezoidalNode 0 1 n m)
            (intervalIntegral.trapezoidalNode 0 1 n (m + 1)))|
        ≤ ∑ m ∈ Finset.range n,
            |(∫ s in intervalIntegral.trapezoidalNode 0 1 n m..
                intervalIntegral.trapezoidalNode 0 1 n (m + 1), w s) -
              intervalIntegral.trapezoidalRule w
                (intervalIntegral.trapezoidalNode 0 1 n m)
                (intervalIntegral.trapezoidalNode 0 1 n (m + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = |(∫ s in intervalIntegral.trapezoidalNode 0 1 n (n - 1)..
            intervalIntegral.trapezoidalNode 0 1 n ((n - 1) + 1), w s) -
          intervalIntegral.trapezoidalRule w
            (intervalIntegral.trapezoidalNode 0 1 n (n - 1))
            (intervalIntegral.trapezoidalNode 0 1 n ((n - 1) + 1))| +
          ∑ m ∈ Finset.range (n - 1),
            |(∫ s in intervalIntegral.trapezoidalNode 0 1 n m..
                intervalIntegral.trapezoidalNode 0 1 n (m + 1), w s) -
              intervalIntegral.trapezoidalRule w
                (intervalIntegral.trapezoidalNode 0 1 n m)
                (intervalIntegral.trapezoidalNode 0 1 n (m + 1))| := by
          rw [hrange_split, Finset.sum_insert hnot]
    _ ≤ Real.sqrt 2 / (2 * ((n : ℝ) * Real.sqrt (n : ℝ))) +
          1 / (4 * ((n : ℝ) * Real.sqrt (n : ℝ))) :=
        add_le_add hlast_panel ((Finset.sum_le_sum hinterior_panel).trans hsum_interior)
    _ ≤ 2 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        have hden : 0 < (n : ℝ) * Real.sqrt (n : ℝ) := by positivity
        calc Real.sqrt 2 / (2 * ((n : ℝ) * Real.sqrt (n : ℝ))) +
              1 / (4 * ((n : ℝ) * Real.sqrt (n : ℝ)))
            = (Real.sqrt 2 / 2 + 1 / 4) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
          _ ≤ (2 / 2 + 1 / 4) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by gcongr
          _ ≤ 2 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by gcongr; norm_num

lemma semicircle_full_trapezoidal_error_le {n : ℕ} (hn : 0 < n) :
    ∑ m ∈ Finset.range (2 * n),
      |(∫ s in intervalIntegral.trapezoidalNode (-1) 1 (2 * n) m..
            intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (m + 1),
            Real.sqrt (1 - s ^ 2)) -
          intervalIntegral.trapezoidalRule (fun s ↦ Real.sqrt (1 - s ^ 2))
            (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) m)
            (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (m + 1))| ≤
      4 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
  let w : ℝ → ℝ := fun s ↦ Real.sqrt (1 - s ^ 2)
  have hconcave_err : ∀ m ∈ Finset.range (2 * n),
      intervalIntegral.trapezoidalRule w
          (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) m)
          (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (m + 1)) ≤
        ∫ s in intervalIntegral.trapezoidalNode (-1) 1 (2 * n) m..
          intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (m + 1), w s := by
    intro m hm
    have hm_lt : m < 2 * n := Finset.mem_range.mp hm
    let a := intervalIntegral.trapezoidalNode (-1) 1 (2 * n) m
    let b := intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (m + 1)
    have hab : a ≤ b := intervalIntegral.trapezoidalNode_mono (by norm_num) (2 * n) (Nat.le_succ m)
    have hba_pos : 0 < b - a := by
      have h := intervalIntegral.trapezoidalNode_succ_sub (-1) 1 (2 * n) m
      rw [intervalIntegral.trapezoidalStep_def] at h
      have hpos : 0 < (1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ) := by positivity
      linarith
    have ha_mem : a ∈ Icc (-1 : ℝ) 1 := by
      have hstep : 0 ≤ (1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ) := by positivity
      have ha_eq : a = -1 + (m : ℝ) * ((1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ)) := rfl
      have hm_le : (m : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hm_lt.le
      refine ⟨by nlinarith, ?_⟩
      have h1 : (m : ℝ) * ((1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ)) ≤ 2 := by
        calc (m : ℝ) * ((1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ))
            ≤ ((2 * n : ℕ) : ℝ) * ((1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ)) := by gcongr
          _ = 2 := by field_simp [(by positivity : 0 < ((2 * n : ℕ) : ℝ)).ne']; ring
      linarith
    have hb_mem : b ∈ Icc (-1 : ℝ) 1 := by
      have hb_eq : b = -1 + ((m + 1 : ℕ) : ℝ) * ((1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ)) := rfl
      have hstep : 0 ≤ (1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ) := by positivity
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
        exact_mod_cast hm_lt
      refine ⟨by nlinarith, ?_⟩
      have h2 : ((m + 1 : ℕ) : ℝ) * ((1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ)) ≤ 2 := by
        calc ((m + 1 : ℕ) : ℝ) * ((1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ))
            ≤ ((2 * n : ℕ) : ℝ) * ((1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ)) := by gcongr
          _ = 2 := by field_simp [(by positivity : 0 < ((2 * n : ℕ) : ℝ)).ne']; ring
      linarith
    have hw_int : IntervalIntegrable w volume a b :=
      (by fun_prop : Continuous w).intervalIntegrable a b
    have hconc : ConcaveOn ℝ (Icc (-1 : ℝ) 1) w := by
      refine ⟨convex_Icc (-1) 1, ?_⟩
      intro x hx y hy a₀ b₀ ha₀ hb₀ hab1
      refine Real.le_sqrt_of_sq_le ?_
      have hwx2 : w x ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
      have hwy2 : w y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith [hy.1, hy.2])
      have hkey : 1 - (a₀ * x + b₀ * y) ^ 2 - (a₀ * w x + b₀ * w y) ^ 2 =
          a₀ * b₀ * ((x - y) ^ 2 + (w x - w y) ^ 2) := by
        calc 1 - (a₀ * x + b₀ * y) ^ 2 - (a₀ * w x + b₀ * w y) ^ 2
            = (a₀ + b₀) ^ 2 - (a₀ * x + b₀ * y) ^ 2 - (a₀ * w x + b₀ * w y) ^ 2 := by
              rw [hab1, one_pow]
          _ = a₀ * b₀ * ((1 - x ^ 2 - w x ^ 2) + (1 - y ^ 2 - w y ^ 2) +
                (x - y) ^ 2 + (w x - w y) ^ 2) +
              (a₀ ^ 2 * (1 - x ^ 2 - w x ^ 2) + b₀ ^ 2 * (1 - y ^ 2 - w y ^ 2)) := by
              ring
          _ = a₀ * b₀ * ((x - y) ^ 2 + (w x - w y) ^ 2) := by
              rw [hwx2, hwy2]; ring
      have hnn : 0 ≤ a₀ * b₀ * ((x - y) ^ 2 + (w x - w y) ^ 2) := by positivity
      change (a₀ * w x + b₀ * w y) ^ 2 ≤ 1 - (a₀ * x + b₀ * y) ^ 2
      linarith
    have hline : ∀ s ∈ Icc a b,
        (b - s) / (b - a) * w a + (s - a) / (b - a) * w b ≤ w s := by
      intro s hs
      have hc := hconc.2 ha_mem hb_mem (div_nonneg (sub_nonneg.mpr hs.2) hba_pos.le)
        (div_nonneg (sub_nonneg.mpr hs.1) hba_pos.le) (by field_simp [hba_pos.ne']; ring)
      have hs_eq : (b - s) / (b - a) * a + (s - a) / (b - a) * b = s := by
        field_simp [hba_pos.ne']; ring
      change (b - s) / (b - a) * w a + (s - a) / (b - a) * w b ≤ w s
      simpa only [smul_eq_mul, hs_eq] using hc
    have hint_lin :
        ∫ s in a..b, ((b - s) / (b - a) * w a + (s - a) / (b - a) * w b) =
          intervalIntegral.trapezoidalRule w a b := by
      have hc : Continuous (fun s ↦ (b - s) / (b - a) * w a + (s - a) / (b - a) * w b) := by
        fun_prop
      have hba_ne : b - a ≠ 0 := hba_pos.ne'
      let F : ℝ → ℝ := fun s ↦ -((b - s) ^ 2 / (2 * (b - a))) * w a +
        ((s - a) ^ 2 / (2 * (b - a))) * w b
      have hF : ∀ s ∈ uIcc a b, HasDerivAt F
          ((b - s) / (b - a) * w a + (s - a) / (b - a) * w b) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun u ↦ -((b - u) ^ 2 / (2 * (b - a))) * w a)
            ((b - s) / (b - a) * w a) s := by
          have ha_d : HasDerivAt (fun u : ℝ ↦ b - u) (-1) s := by
            simpa using (hasDerivAt_id s).const_sub b
          have hp_d : HasDerivAt (fun u : ℝ ↦ (b - u) ^ 2) (2 * (b - s) * (-1)) s :=
            (ha_d.pow 2).congr_deriv (by ring)
          refine ((hp_d.div_const (2 * (b - a))).neg.mul_const (w a)).congr_deriv ?_
          field_simp [hba_ne]
        have h2 : HasDerivAt (fun u ↦ ((u - a) ^ 2 / (2 * (b - a))) * w b)
            ((s - a) / (b - a) * w b) s := by
          have ha_d : HasDerivAt (fun u : ℝ ↦ u - a) 1 s := by
            simpa using (hasDerivAt_id s).sub_const a
          have hp_d : HasDerivAt (fun u : ℝ ↦ (u - a) ^ 2) (2 * (s - a) * 1) s :=
            (ha_d.pow 2).congr_deriv (by ring)
          refine ((hp_d.div_const (2 * (b - a))).mul_const (w b)).congr_deriv ?_
          field_simp [hba_ne]
        exact h1.add h2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable a b)
      rw [hftc, intervalIntegral.trapezoidalRule_def]
      dsimp [F]
      field_simp [hba_ne]
      ring
    have hc_lin : Continuous (fun s ↦ (b - s) / (b - a) * w a + (s - a) / (b - a) * w b) := by
      fun_prop
    have hmono := intervalIntegral.integral_mono_on hab
      (hc_lin.intervalIntegrable a b) hw_int hline
    simpa [hint_lin] using hmono
  have hsum_abs_eq :
      ∑ m ∈ Finset.range (2 * n),
          |(∫ s in intervalIntegral.trapezoidalNode (-1) 1 (2 * n) m..
                intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (m + 1), w s) -
              intervalIntegral.trapezoidalRule w
                (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) m)
                (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (m + 1))| =
        (∫ s in (-1 : ℝ)..1, w s) -
          intervalIntegral.compositeTrapezoidal w (-1) 1 (2 * n) := by
    have hpos : ∀ m ∈ Finset.range (2 * n),
        |(∫ s in intervalIntegral.trapezoidalNode (-1) 1 (2 * n) m..
              intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (m + 1), w s) -
            intervalIntegral.trapezoidalRule w
              (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) m)
              (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (m + 1))| =
          (∫ s in intervalIntegral.trapezoidalNode (-1) 1 (2 * n) m..
              intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (m + 1), w s) -
            intervalIntegral.trapezoidalRule w
              (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) m)
              (intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (m + 1)) := fun m hm ↦
      abs_of_nonneg (sub_nonneg.mpr (hconcave_err m hm))
    rw [Finset.sum_congr rfl hpos, Finset.sum_sub_distrib]
    have hsplit : ∫ s in (-1 : ℝ)..1, w s =
        ∑ m ∈ Finset.range (2 * n),
          ∫ s in intervalIntegral.trapezoidalNode (-1) 1 (2 * n) m..
            intervalIntegral.trapezoidalNode (-1) 1 (2 * n) (m + 1), w s := by
      have h := intervalIntegral.sum_integral_adjacent_intervals
        (a := intervalIntegral.trapezoidalNode (-1) 1 (2 * n)) (n := 2 * n) (f := w) (μ := volume)
        fun m _ ↦ (by fun_prop : Continuous w).intervalIntegrable _ _
      rw [intervalIntegral.trapezoidalNode_zero,
        intervalIntegral.trapezoidalNode_self (-1) 1 (by omega)] at h
      exact h.symm
    rw [← hsplit, ← intervalIntegral.compositeTrapezoidal_def]
  rw [hsum_abs_eq]
  have hcomp_symm :
      intervalIntegral.compositeTrapezoidal w (-1) 1 (2 * n) =
        2 * intervalIntegral.compositeTrapezoidal w 0 1 n := by
    rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico w (-1) 1 (by omega),
      intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico w 0 1 hn.ne']
    simp only [intervalIntegral.trapezoidalStep_def, intervalIntegral.trapezoidalNode_def,
      sub_zero, zero_add]
    have hw_neg1 : w (-1) = 0 := by simp [w]
    have hw_one : w 1 = 0 := by simp [w]
    have hw_zero : w 0 = 1 := by simp [w]
    rw [hw_neg1, hw_one, hw_zero]
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hstep1 : (1 - -1 : ℝ) / ((2 * n : ℕ) : ℝ) = 1 / (n : ℝ) := by
      push_cast; field_simp [hn_pos.ne']; ring
    rw [hstep1]
    have hsplit_sum :
        ∑ m ∈ Finset.Ico 1 (2 * n), w (-1 + (m : ℝ) * (1 / (n : ℝ))) =
          1 + 2 * ∑ m ∈ Finset.Ico 1 n, w ((m : ℝ) * (1 / (n : ℝ))) := by
      have hcon :
          ∑ m ∈ Finset.Ico 1 (2 * n), w (-1 + (m : ℝ) * (1 / (n : ℝ))) =
            (∑ m ∈ Finset.Ico 1 n, w (-1 + (m : ℝ) * (1 / (n : ℝ)))) +
              (w (-1 + (n : ℝ) * (1 / (n : ℝ))) +
                ∑ m ∈ Finset.Ico (n + 1) (2 * n), w (-1 + (m : ℝ) * (1 / (n : ℝ)))) := by
        rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ n) (by omega : n ≤ 2 * n),
          Finset.sum_eq_sum_Ico_succ_bot (by omega : n < 2 * n)]
      have hw_mid : w (-1 + (n : ℝ) * (1 / (n : ℝ))) = 1 := by
        rw [mul_one_div_cancel hn_pos.ne', neg_add_cancel]
        exact hw_zero
      have hleft_eq :
          ∑ m ∈ Finset.Ico 1 n, w (-1 + (m : ℝ) * (1 / (n : ℝ))) =
            ∑ m ∈ Finset.Ico 1 n, w ((m : ℝ) * (1 / (n : ℝ))) := by
        refine Finset.sum_bij (fun m _ ↦ n - m) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
        · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Ico] at hm₁ hm₂; omega
        · intro k hk
          rw [Finset.mem_Ico] at hk
          exact ⟨n - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm
          rw [Finset.mem_Ico] at hm
          have heq : -1 + (m : ℝ) * (1 / (n : ℝ)) = -(((n - m : ℕ) : ℝ) * (1 / (n : ℝ))) := by
            rw [Nat.cast_sub hm.2.le]; field_simp [hn_pos.ne']; ring
          rw [heq]
          dsimp [w]; rw [neg_sq]
      have hright_eq :
          ∑ m ∈ Finset.Ico (n + 1) (2 * n), w (-1 + (m : ℝ) * (1 / (n : ℝ))) =
            ∑ m ∈ Finset.Ico 1 n, w ((m : ℝ) * (1 / (n : ℝ))) := by
        refine Finset.sum_bij (fun m _ ↦ m - n) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
        · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Ico] at hm₁ hm₂; omega
        · intro k hk
          rw [Finset.mem_Ico] at hk
          exact ⟨k + n, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm
          rw [Finset.mem_Ico] at hm
          congr 1
          rw [Nat.cast_sub (by omega : n ≤ m)]; field_simp [hn_pos.ne']; ring
      rw [hcon, hw_mid, hleft_eq, hright_eq]
      ring
    rw [hsplit_sum]
    ring
  have hint_symm :
      (∫ s in (-1 : ℝ)..1, w s) = 2 * ∫ s in (0 : ℝ)..1, w s := by
    have heven : ∫ s in (-1 : ℝ)..0, w s = ∫ s in (0 : ℝ)..1, w s := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) w
      simpa [w, neg_sq] using h.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous w).intervalIntegrable (-1) 0)
      ((by fun_prop : Continuous w).intervalIntegrable 0 1), heven]
    ring
  rw [hint_symm, hcomp_symm, ← mul_sub]
  calc 2 * ((∫ s in (0 : ℝ)..1, w s) - intervalIntegral.compositeTrapezoidal w 0 1 n)
      ≤ 2 * |(∫ s in (0 : ℝ)..1, w s) - intervalIntegral.compositeTrapezoidal w 0 1 n| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
    _ ≤ 2 * (2 / ((n : ℝ) * Real.sqrt (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (semicircle_half_trapezoidal_error_le hn) (by norm_num)
    _ = 4 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring

end Papers.arxiv_2506_11390

end

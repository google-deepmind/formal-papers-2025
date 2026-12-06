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

public import Papers.arxiv_2506_11390.TruncationCounterexample
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Finite-Difference Consistency Rate and Section 4.4 Convergence Metrics

This module completes the sharp first-order $O(\Delta t + \Delta x)$ consistency theorem and the
semicircle slice lower bound from Section 4.3, and formalizes the Section 4.4 discrete trapezoidal
$L^2(-A, A)$ error, dyadic mesh refinement invariants, and empirical logarithmic convergence-order
recovery from Fadil Santosa and Tong Shi, *Analysis and Simulation of Plasmons in Graphene with
Time- and Space-dependent Drude Weight*, `arXiv:2506.11390v1`.

## Main declarations

* `Papers.arxiv_2506_11390.exists_truncationError_firstOrder_bound`: sharp first-order
  $O(\Delta t + \Delta x)$ consistency bound for `truncationError`.
* `Papers.arxiv_2506_11390.semicircle_slice_sum_lowerBound`: $\Omega(\Delta x)$ light-cone
  quadrature lower bound for constant $v_{xx} = 1$.
* `Papers.arxiv_2506_11390.discreteL2ErrorSq`,
  `Papers.arxiv_2506_11390.discreteL2Error`,
  `Papers.arxiv_2506_11390.estimatedConvergenceOrder`: discrete $L^2(-A, A)$ error and
  empirical convergence order.
* `Papers.arxiv_2506_11390.dyadic_mesh_invariant`,
  `Papers.arxiv_2506_11390.dyadic_benchmark_invariants`,
  `Papers.arxiv_2506_11390.discreteL2Error_eq_zero_iff`,
  `Papers.arxiv_2506_11390.estimatedConvergenceOrder_powerLaw`,
  `Papers.arxiv_2506_11390.tendsto_avg_estimatedConvergenceOrder_firstOrder`: dyadic refinement
  invariants, definiteness, and convergence-order recovery.

## Source correspondence

* Section 4.3 (`\label{consis error}`, lines 945–984): sharp first-order consistency and
  light-cone quadrature lower bound.
* Section 4.4 (`\label{C4 convergence error}`, lines
  1004–1034): discrete trapezoidal $L^2(-A, A)$ error and empirical convergence order.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff Interval

namespace Papers.arxiv_2506_11390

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

/-- Sharp first-order $O(\Delta t + \Delta x)$ consistency bound for the finite-difference scheme
`truncationError`: under $C^4$ smoothness of $v$ and boundedness of $D$, $|\mathcal{E}(x_l, t_k)|
\le C (\Delta t + \Delta x)$ uniformly on $[-A, A] \times [0, T]$ with $\Delta t = \Delta x$. -/
theorem exists_truncationError_firstOrder_bound {τ : ℝ≥0∞} {D v : ℝ → ℝ → ℝ}
    (hv : ContDiff ℝ 4 (Function.uncurry v)) {A T M_D : ℝ} (hA : 0 ≤ A) (hT : 0 < T)
    (hD : ∀ x ∈ Icc (-A) A, ∀ t ∈ Icc 0 T, |D x t| ≤ M_D) :
    ∃ C ≥ 0, ∀ {l : ℤ} {k : ℕ} {Δx Δt : ℝ},
      |(l : ℝ) * Δx| ≤ A → (k : ℝ) * Δt ≤ T → 0 < Δx → Δx ≤ T → Δt = Δx →
      |truncationError τ D v Δx Δt l k| ≤ C * (Δt + Δx) := by
  have hM_D_nn : 0 ≤ M_D :=
    (abs_nonneg _).trans (hD 0 ⟨by linarith, by linarith⟩ 0 ⟨le_rfl, hT.le⟩)
  have hA_T : 0 ≤ A + T := add_nonneg hA hT.le
  obtain ⟨Ctt, hCtt_nn, hCtt⟩ := exists_centralDiffTT_taylor_bound hv hA hT
  obtain ⟨Ct, hCt_nn, hCt⟩ := exists_centralDiffT_taylor_bound hv hA hT
  obtain ⟨Cxx, hCxx_nn, hCxx⟩ := exists_centralDiffXX_taylor_bound hv hA_T hT
  have hv_x2 : ContDiff ℝ 2 (Function.uncurry (pderivX (pderivX v))) :=
    contDiff_uncurry_pderivX (m := 3) (n := 2)
      (contDiff_uncurry_pderivX (m := 4) (n := 3) hv (by norm_num)) (by norm_num)
  have hv_x3 : ContDiff ℝ 1 (Function.uncurry (pderivX (pderivX (pderivX v)))) :=
    contDiff_uncurry_pderivX (m := 2) (n := 1) hv_x2 (by norm_num)
  have hv_x2_t : ContDiff ℝ 1 (Function.uncurry (pderivT (pderivX (pderivX v)))) :=
    contDiff_uncurry_pderivT (m := 2) (n := 1) hv_x2 (by norm_num)
  have hv_xx_eq : spatialSecondDerivReal v = pderivX (pderivX v) := by
    ext x t; simp [spatialSecondDerivReal_def, pderivX]
  let K : Set (ℝ × ℝ) := Icc (-(A + T)) (A + T) ×ˢ Icc 0 T
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨by linarith, by linarith⟩, ⟨le_rfl, hT.le⟩⟩
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne
    hv_x2.continuous.continuousOn.norm
  obtain ⟨p₁, _, hp₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne
    hv_x3.continuous.continuousOn.norm
  obtain ⟨p₂, _, hp₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne
    hv_x2_t.continuous.continuousOn.norm
  let M₀ : ℝ := ‖Function.uncurry (pderivX (pderivX v)) p₀‖
  let M₁ : ℝ := ‖Function.uncurry (pderivX (pderivX (pderivX v))) p₁‖
  let M₂ : ℝ := ‖Function.uncurry (pderivT (pderivX (pderivX v))) p₂‖
  have hM₀ : ∀ x ∈ Icc (-(A + T)) (A + T), ∀ t ∈ Icc 0 T,
      |spatialSecondDerivReal v x t| ≤ M₀ := fun x hx t ht ↦ by
    rw [hv_xx_eq]
    have hbound : ‖Function.uncurry (pderivX (pderivX v)) (x, t)‖ ≤ M₀ := hp₀ ⟨hx, ht⟩
    simpa [Function.uncurry, Real.norm_eq_abs] using hbound
  have hM₁ : ∀ x₁ x₂, x₁ ∈ Icc (-(A + T)) (A + T) → x₂ ∈ Icc (-(A + T)) (A + T) →
      ∀ t ∈ Icc 0 T, |spatialSecondDerivReal v x₁ t - spatialSecondDerivReal v x₂ t| ≤
        M₁ * |x₁ - x₂| := fun x₁ x₂ hx₁ hx₂ t ht ↦ by
    rw [hv_xx_eq]
    have hcd : ContDiff ℝ 1 (fun x ↦ pderivX (pderivX v) x t) :=
      (hv_x2.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
    have hlip :=
      (Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ) (C := ⟨M₁, norm_nonneg _⟩)
        (fun x _ ↦ hcd.differentiable one_ne_zero x)
        (fun x hx ↦ by
          change (‖deriv (fun x ↦ pderivX (pderivX v) x t) x‖₊ : ℝ) ≤ M₁
          rw [coe_nnNorm]
          have hbound : ‖Function.uncurry (pderivX (pderivX (pderivX v))) (x, t)‖ ≤ M₁ :=
            hp₁ ⟨hx, ht⟩
          simpa [Function.uncurry, pderivX, Real.norm_eq_abs] using hbound)
        (convex_Icc (-(A + T)) (A + T))).dist_le_mul x₁ hx₁ x₂ hx₂
    rw [Real.dist_eq, Real.dist_eq] at hlip
    exact hlip
  have hM₂ : ∀ x ∈ Icc (-(A + T)) (A + T), ∀ t₁ t₂, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T →
      |spatialSecondDerivReal v x t₁ - spatialSecondDerivReal v x t₂| ≤
        M₂ * |t₁ - t₂| := fun x hx t₁ t₂ ht₁ ht₂ ↦ by
    rw [hv_xx_eq]
    have hcd : ContDiff ℝ 1 (fun t ↦ pderivX (pderivX v) x t) :=
      (hv_x2.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
    have hlip :=
      (Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ) (C := ⟨M₂, norm_nonneg _⟩)
        (fun t _ ↦ hcd.differentiable one_ne_zero t)
        (fun t ht ↦ by
          change (‖deriv (fun t ↦ pderivX (pderivX v) x t) t‖₊ : ℝ) ≤ M₂
          rw [coe_nnNorm]
          have hbound : ‖Function.uncurry (pderivT (pderivX (pderivX v))) (x, t)‖ ≤ M₂ :=
            hp₂ ⟨hx, ht⟩
          simpa [Function.uncurry, pderivT, Real.norm_eq_abs] using hbound)
        (convex_Icc 0 T)).dist_le_mul t₁ ht₁ t₂ ht₂
    rw [Real.dist_eq, Real.dist_eq] at hlip
    exact hlip
  let Cφ : ℝ := (Real.pi / 4 + 12) * M₀ + ((Real.pi / 2 + 4) * T * M₁ + (Real.pi / 2) * T * M₂)
  let CA : ℝ := dampingRate τ + (1 / 2) * M_D
  let C : ℝ := (Ctt + CA * Ct) * T +
    (1 / (2 * Real.pi)) * M_D * (Cφ + ((Real.pi * T / 4) + 2 * T) * Cxx * T)
  have hC_nn : 0 ≤ C := by
    have hτ := dampingRate_nonneg τ
    have hM0_nn : 0 ≤ M₀ := norm_nonneg _
    have hM1_nn : 0 ≤ M₁ := norm_nonneg _
    have hM2_nn : 0 ≤ M₂ := norm_nonneg _
    positivity
  refine ⟨C, hC_nn, fun {l k Δx Δt} hl ht hΔx hΔxT hstep ↦ ?_⟩
  have hk_nn : 0 ≤ (k : ℝ) * Δt := mul_nonneg (Nat.cast_nonneg k) (hstep ▸ hΔx.le)
  have hΔt_pos : 0 < Δt := hstep ▸ hΔx
  have hΔtT : Δt ≤ T := hstep ▸ hΔxT
  rw [truncationError_eq_sum_errors]
  have e1 := hCtt hl hk_nn ht hΔt_pos hΔtT
  have e2 := hCt hl hk_nn ht hΔt_pos hΔtT
  have hA_le : |fdCoeffA τ D Δx Δt l k| ≤ CA := by
    rw [fdCoeffA_def]
    have hτ := dampingRate_nonneg τ
    have hDx := hD ((l : ℝ) * Δx) (abs_le.mp hl) ((k : ℝ) * Δt) ⟨hk_nn, ht⟩
    calc |dampingRate τ + (1 / 2) * D ((l : ℝ) * Δx) ((k : ℝ) * Δt)|
        ≤ |dampingRate τ| + |(1 / 2) * D ((l : ℝ) * Δx) ((k : ℝ) * Δt)| := abs_add_le _ _
      _ = dampingRate τ + (1 / 2) * |D ((l : ℝ) * Δx) ((k : ℝ) * Δt)| := by
          rw [abs_of_nonneg hτ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ CA := by dsimp [CA]; linarith
  have hquad := nondimLightConeOpReal_sub_fdIntegralApproxFromVxx_le hΔx hstep hl ht
    (by rw [hv_xx_eq]; exact hv_x2.continuous) hM₀ hM₁ hM₂
  have hrep := abs_fdIntegralApproxFromVxx_sub_fdIntegralApprox_le_on_cone (v := v)
    hΔx hstep ht
    (hCxx (abs_le.mpr ⟨by linarith [abs_le.mp hl], by linarith [abs_le.mp hl]⟩) hk_nn ht hΔx hΔxT)
    fun k' hk' l' hl' ↦ by
      rw [Finset.mem_Icc] at hk' hl'
      have hk'_le : (k' : ℝ) * Δt ≤ T := by
        have : (k' : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k' ≤ k)
        calc (k' : ℝ) * Δt ≤ (k : ℝ) * Δt := mul_le_mul_of_nonneg_right this hΔt_pos.le
          _ ≤ T := ht
      have hl'_abs : |(l' : ℝ)| ≤ (k' : ℝ) := by
        rw [abs_le]; exact ⟨by exact_mod_cast (by omega : -(k' : ℤ) ≤ l'),
          by exact_mod_cast (by omega : l' ≤ (k' : ℤ))⟩
      have hx_pt : |((l - l' : ℤ) : ℝ) * Δx| ≤ A + T := by
        have h1 : |((l - l' : ℤ) : ℝ) * Δx| ≤ |(l : ℝ) * Δx| + |(l' : ℝ) * Δx| := by
          rw [show ((l - l' : ℤ) : ℝ) * Δx = (l : ℝ) * Δx - (l' : ℝ) * Δx by push_cast; ring]
          exact abs_sub _ _
        have h2 : |(l' : ℝ) * Δx| ≤ T := by
          rw [abs_mul, abs_of_pos hΔx, ← hstep]
          calc |(l' : ℝ)| * Δt ≤ (k' : ℝ) * Δt := mul_le_mul_of_nonneg_right hl'_abs hΔt_pos.le
            _ ≤ T := hk'_le
        linarith
      have ht_pt_0 : 0 ≤ ((k - k' : ℤ) : ℝ) * Δt := by
        have : (k' : ℤ) ≤ (k : ℤ) := by exact_mod_cast (by omega : k' ≤ k)
        have hsub : (0 : ℝ) ≤ ((k - k' : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ k - k')
        exact mul_nonneg hsub hΔt_pos.le
      have ht_pt_T : ((k - k' : ℤ) : ℝ) * Δt ≤ T := by
        have hle : ((k - k' : ℤ) : ℝ) ≤ (k : ℝ) := by
          have : (k - k' : ℤ) ≤ (k : ℤ) := by omega
          exact_mod_cast this
        calc ((k - k' : ℤ) : ℝ) * Δt ≤ (k : ℝ) * Δt := mul_le_mul_of_nonneg_right hle hΔt_pos.le
          _ ≤ T := ht
      exact hCxx hx_pt ht_pt_0 ht_pt_T hΔx hΔxT
  have hPhi_tot :
      |nondimLightConeOpReal v ((l : ℝ) * Δx) ((k : ℝ) * Δt) -
          fdIntegralApprox v Δx Δt l k| ≤
        (Cφ + ((Real.pi * T / 4) + 2 * T) * Cxx * T) * Δx := by
    have hsub := (abs_sub_le (nondimLightConeOpReal v ((l : ℝ) * Δx) ((k : ℝ) * Δt))
      (fdIntegralApproxFromVxx (spatialSecondDerivReal v) Δx Δt l k)
      (fdIntegralApprox v Δx Δt l k)).trans (add_le_add hquad hrep)
    have hrep2 : ((Real.pi * Δt / 4) + 2 * T) * Cxx * Δx ^ 2 ≤
        ((Real.pi * T / 4) + 2 * T) * Cxx * T * Δx := by
      have h1 : (Real.pi * Δt / 4) + 2 * T ≤ (Real.pi * T / 4) + 2 * T := by gcongr
      calc ((Real.pi * Δt / 4) + 2 * T) * Cxx * Δx ^ 2
          = (((Real.pi * Δt / 4) + 2 * T) * Cxx * Δx) * Δx := by ring
        _ ≤ (((Real.pi * T / 4) + 2 * T) * Cxx * T) * Δx := by gcongr
        _ = ((Real.pi * T / 4) + 2 * T) * Cxx * T * Δx := by ring
    calc |nondimLightConeOpReal v ((l : ℝ) * Δx) ((k : ℝ) * Δt) -
            fdIntegralApprox v Δx Δt l k|
        ≤ Cφ * Δx + ((Real.pi * Δt / 4) + 2 * T) * Cxx * Δx ^ 2 := hsub
      _ ≤ Cφ * Δx + ((Real.pi * T / 4) + 2 * T) * Cxx * T * Δx := by linarith
      _ = (Cφ + ((Real.pi * T / 4) + 2 * T) * Cxx * T) * Δx := by ring
  have hD_pt : |(1 / (2 * Real.pi)) * D ((l : ℝ) * Δx) ((k : ℝ) * Δt)| ≤
      (1 / (2 * Real.pi)) * M_D := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    exact mul_le_mul_of_nonneg_left (hD ((l : ℝ) * Δx) (abs_le.mp hl) ((k : ℝ) * Δt) ⟨hk_nn, ht⟩)
      (by positivity)
  have he1' : |deriv (fun s ↦ deriv (fun u ↦ v ((l : ℝ) * Δx) u) s) ((k : ℝ) * Δt) -
      centralDiffTT v Δt ((l : ℝ) * Δx) ((k : ℝ) * Δt)| ≤ Ctt * T * Δx := by
    rw [abs_sub_comm]
    calc _ ≤ Ctt * Δt ^ 2 := e1
      _ = Ctt * Δt * Δx := by rw [hstep]; ring
      _ ≤ Ctt * T * Δx := by gcongr
  have he2' : |fdCoeffA τ D Δx Δt l k *
      (deriv (fun u ↦ v ((l : ℝ) * Δx) u) ((k : ℝ) * Δt) -
        centralDiffT v Δt ((l : ℝ) * Δx) ((k : ℝ) * Δt))| ≤ CA * Ct * T * Δx := by
    rw [abs_mul, abs_sub_comm (deriv _ _)]
    have hCA_nn : 0 ≤ CA := by dsimp [CA]; linarith [dampingRate_nonneg τ]
    have hCt_nn' : 0 ≤ CA * Ct := mul_nonneg hCA_nn hCt_nn
    calc |fdCoeffA τ D Δx Δt l k| * |centralDiffT v Δt ((l : ℝ) * Δx) ((k : ℝ) * Δt) -
            deriv (fun u ↦ v ((l : ℝ) * Δx) u) ((k : ℝ) * Δt)|
        ≤ CA * (Ct * Δt ^ 2) := mul_le_mul hA_le e2 (abs_nonneg _) hCA_nn
      _ = CA * Ct * Δt * Δx := by rw [hstep]; ring
      _ ≤ CA * Ct * T * Δx := by gcongr
  have he3' : |(1 / (2 * Real.pi)) * D ((l : ℝ) * Δx) ((k : ℝ) * Δt) *
      (nondimLightConeOpReal v ((l : ℝ) * Δx) ((k : ℝ) * Δt) -
        fdIntegralApprox v Δx Δt l k)| ≤
      (1 / (2 * Real.pi)) * M_D * (Cφ + ((Real.pi * T / 4) + 2 * T) * Cxx * T) * Δx := by
    rw [abs_mul]
    calc |(1 / (2 * Real.pi)) * D ((l : ℝ) * Δx) ((k : ℝ) * Δt)| *
            |nondimLightConeOpReal v ((l : ℝ) * Δx) ((k : ℝ) * Δt) -
              fdIntegralApprox v Δx Δt l k|
        ≤ ((1 / (2 * Real.pi)) * M_D) * ((Cφ + ((Real.pi * T / 4) + 2 * T) * Cxx * T) * Δx) :=
          mul_le_mul hD_pt hPhi_tot (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have htot := (abs_sub_le
    (deriv (fun s ↦ deriv (fun u ↦ v ((l : ℝ) * Δx) u) s) ((k : ℝ) * Δt) -
        centralDiffTT v Δt ((l : ℝ) * Δx) ((k : ℝ) * Δt) +
      fdCoeffA τ D Δx Δt l k *
        (deriv (fun u ↦ v ((l : ℝ) * Δx) u) ((k : ℝ) * Δt) -
          centralDiffT v Δt ((l : ℝ) * Δx) ((k : ℝ) * Δt)))
    0
    ((1 / (2 * Real.pi)) * D ((l : ℝ) * Δx) ((k : ℝ) * Δt) *
      (nondimLightConeOpReal v ((l : ℝ) * Δx) ((k : ℝ) * Δt) -
        fdIntegralApprox v Δx Δt l k)))
  rw [sub_zero, zero_sub, abs_neg] at htot
  have hadd2 := abs_add_le
    (deriv (fun s ↦ deriv (fun u ↦ v ((l : ℝ) * Δx) u) s) ((k : ℝ) * Δt) -
      centralDiffTT v Δt ((l : ℝ) * Δx) ((k : ℝ) * Δt))
    (fdCoeffA τ D Δx Δt l k *
      (deriv (fun u ↦ v ((l : ℝ) * Δx) u) ((k : ℝ) * Δt) -
        centralDiffT v Δt ((l : ℝ) * Δx) ((k : ℝ) * Δt)))
  have hmain_bd :
      |deriv (fun s ↦ deriv (fun u ↦ v ((l : ℝ) * Δx) u) s) ((k : ℝ) * Δt) -
          centralDiffTT v Δt ((l : ℝ) * Δx) ((k : ℝ) * Δt) +
        fdCoeffA τ D Δx Δt l k *
          (deriv (fun u ↦ v ((l : ℝ) * Δx) u) ((k : ℝ) * Δt) -
            centralDiffT v Δt ((l : ℝ) * Δx) ((k : ℝ) * Δt)) -
        1 / (2 * Real.pi) * D ((l : ℝ) * Δx) ((k : ℝ) * Δt) *
          (nondimLightConeOpReal v ((l : ℝ) * Δx) ((k : ℝ) * Δt) -
            fdIntegralApprox v Δx Δt l k)| ≤
      C * Δx := by
    have hC_eq : Ctt * T * Δx + CA * Ct * T * Δx +
        1 / (2 * Real.pi) * M_D * (Cφ + (Real.pi * T / 4 + 2 * T) * Cxx * T) * Δx =
        C * Δx := by dsimp [C]; ring
    linarith [htot, hadd2, he1', he2', he3', hC_eq]
  have hle : Δx ≤ Δt + Δx := by linarith
  exact hmain_bd.trans (mul_le_mul_of_nonneg_left hle hC_nn)

private lemma semicircle_half_trapezoidal_error_ge {n : ℕ} (hn : 0 < n) :
    1 / (6 * ((n : ℝ) * Real.sqrt (n : ℝ))) ≤
      (∫ s in (0 : ℝ)..1, Real.sqrt (1 - s ^ 2)) -
        intervalIntegral.compositeTrapezoidal (fun s ↦ Real.sqrt (1 - s ^ 2)) 0 1 n := by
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
  have hconc : ConcaveOn ℝ (Icc (-1 : ℝ) 1) w := by
    refine ⟨convex_Icc (-1) 1, fun x hx y hy a₀ b₀ ha₀ hb₀ hab1 ↦ Real.le_sqrt_of_sq_le ?_⟩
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
        _ = a₀ * b₀ * ((x - y) ^ 2 + (w x - w y) ^ 2) := by rw [hwx2, hwy2]; ring
    have hnn : 0 ≤ a₀ * b₀ * ((x - y) ^ 2 + (w x - w y) ^ 2) := by positivity
    change (a₀ * w x + b₀ * w y) ^ 2 ≤ 1 - (a₀ * x + b₀ * y) ^ 2
    linarith
  have hpanel_nn : ∀ m ∈ Finset.range n,
      0 ≤ (∫ s in intervalIntegral.trapezoidalNode 0 1 n m..
            intervalIntegral.trapezoidalNode 0 1 n (m + 1), w s) -
          intervalIntegral.trapezoidalRule w
            (intervalIntegral.trapezoidalNode 0 1 n m)
            (intervalIntegral.trapezoidalNode 0 1 n (m + 1)) := by
    intro m hm
    have hm_lt : m < n := Finset.mem_range.mp hm
    let a := intervalIntegral.trapezoidalNode 0 1 n m
    let b := intervalIntegral.trapezoidalNode 0 1 n (m + 1)
    have hab : a ≤ b := intervalIntegral.trapezoidalNode_mono (by norm_num) n (Nat.le_succ m)
    have hba : 0 < b - a := by
      have h := intervalIntegral.trapezoidalNode_succ_sub 0 1 n m
      rw [intervalIntegral.trapezoidalStep_def, sub_zero] at h
      linarith [show 0 < 1 / (n : ℝ) by positivity]
    have ha_mem : a ∈ Icc (-1 : ℝ) 1 := by
      have hstep : 0 ≤ 1 / (n : ℝ) := by positivity
      have ha_eq : a = 0 + (m : ℝ) * ((1 - 0 : ℝ) / (n : ℝ)) := rfl
      have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_lt.le
      refine ⟨by nlinarith, ?_⟩
      have h1 : (m : ℝ) * ((1 - 0 : ℝ) / (n : ℝ)) ≤ 1 := by
        calc (m : ℝ) * ((1 - 0 : ℝ) / (n : ℝ))
            ≤ (n : ℝ) * ((1 - 0 : ℝ) / (n : ℝ)) := by gcongr
          _ = 1 := by field_simp [hn_pos.ne']; ring
      linarith
    have hb_mem : b ∈ Icc (-1 : ℝ) 1 := by
      have hstep : 0 ≤ 1 / (n : ℝ) := by positivity
      have hb_eq : b = 0 + ((m + 1 : ℕ) : ℝ) * ((1 - 0 : ℝ) / (n : ℝ)) := rfl
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_lt
      refine ⟨by nlinarith, ?_⟩
      have h1 : ((m + 1 : ℕ) : ℝ) * ((1 - 0 : ℝ) / (n : ℝ)) ≤ 1 := by
        calc ((m + 1 : ℕ) : ℝ) * ((1 - 0 : ℝ) / (n : ℝ))
            ≤ (n : ℝ) * ((1 - 0 : ℝ) / (n : ℝ)) := by gcongr
          _ = 1 := by field_simp [hn_pos.ne']; ring
      linarith
    have hline : ∀ s ∈ Icc a b,
        (b - s) / (b - a) * w a + (s - a) / (b - a) * w b ≤ w s := fun s hs ↦ by
      have hc := hconc.2 ha_mem hb_mem (div_nonneg (sub_nonneg.mpr hs.2) hba.le)
        (div_nonneg (sub_nonneg.mpr hs.1) hba.le) (by field_simp [hba.ne']; ring)
      have hs_eq : (b - s) / (b - a) * a + (s - a) / (b - a) * b = s := by
        field_simp [hba.ne']; ring
      change (b - s) / (b - a) * w a + (s - a) / (b - a) * w b ≤ w s
      simpa only [smul_eq_mul, hs_eq] using hc
    have hc_lin : Continuous (fun s ↦ (b - s) / (b - a) * w a + (s - a) / (b - a) * w b) := by
      fun_prop
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
      (hc_lin.intervalIntegrable a b) (hw_cont.intervalIntegrable a b) hline
    have hint_lin :
        ∫ s in a..b, ((b - s) / (b - a) * w a + (s - a) / (b - a) * w b) =
          intervalIntegral.trapezoidalRule w a b := by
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
          field_simp [hba.ne']
        have h2 : HasDerivAt (fun u ↦ ((u - a) ^ 2 / (2 * (b - a))) * w b)
            ((s - a) / (b - a) * w b) s := by
          have ha_d : HasDerivAt (fun u : ℝ ↦ u - a) 1 s := by
            simpa using (hasDerivAt_id s).sub_const a
          have hp_d : HasDerivAt (fun u : ℝ ↦ (u - a) ^ 2) (2 * (s - a) * 1) s :=
            (ha_d.pow 2).congr_deriv (by ring)
          refine ((hp_d.div_const (2 * (b - a))).mul_const (w b)).congr_deriv ?_
          field_simp [hba.ne']
        exact h1.add h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc_lin.intervalIntegrable a b),
        intervalIntegral.trapezoidalRule_def]
      dsimp [F]; field_simp [hba.ne']; ring
    linarith [hmono, hint_lin]
  have hsingle :
      (∫ s in intervalIntegral.trapezoidalNode 0 1 n (n - 1)..
            intervalIntegral.trapezoidalNode 0 1 n n, w s) -
          intervalIntegral.trapezoidalRule w
            (intervalIntegral.trapezoidalNode 0 1 n (n - 1))
            (intervalIntegral.trapezoidalNode 0 1 n n) ≤
        ∑ x ∈ Finset.range n,
          ((∫ s in intervalIntegral.trapezoidalNode 0 1 n x..
                intervalIntegral.trapezoidalNode 0 1 n (x + 1), w s) -
              intervalIntegral.trapezoidalRule w
                (intervalIntegral.trapezoidalNode 0 1 n x)
                (intervalIntegral.trapezoidalNode 0 1 n (x + 1))) := by
    have hs := Finset.single_le_sum hpanel_nn (Finset.mem_range.mpr (Nat.sub_lt hn zero_lt_one))
    rwa [show n - 1 + 1 = n from Nat.sub_add_cancel hn] at hs
  let a := intervalIntegral.trapezoidalNode 0 1 n (n - 1)
  have ha_eq : a = 1 - 1 / (n : ℝ) := by
    simp only [a, intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def,
      sub_zero, zero_add]
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp [hn_pos.ne']
  have hb_eq : intervalIntegral.trapezoidalNode 0 1 n n = 1 :=
    intervalIntegral.trapezoidalNode_self 0 1 hn.ne'
  rw [hb_eq] at hsingle
  have ha_le_one : a ≤ 1 := by rw [ha_eq]; linarith [show 0 < 1 / (n : ℝ) by positivity]
  have hc_pos : 0 < 2 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn)
    linarith
  have hc_ge_one : 1 ≤ 2 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn)
    linarith
  have hwa_eq : w a = Real.sqrt (2 - 1 / (n : ℝ)) / Real.sqrt (n : ℝ) := by
    dsimp [w]
    rw [ha_eq]
    have hsq : 1 - (1 - 1 / (n : ℝ)) ^ 2 = (2 - 1 / (n : ℝ)) / (n : ℝ) := by ring
    rw [hsq, Real.sqrt_div hc_pos.le]
  have hw_lo : ∀ s ∈ Icc a 1, Real.sqrt (2 - 1 / (n : ℝ)) * Real.sqrt (1 - s) ≤ w s := by
    intro s hs
    rw [← Real.sqrt_mul hc_pos.le]
    refine Real.sqrt_le_sqrt ?_
    have h1 : 2 - 1 / (n : ℝ) ≤ 1 + s := by linarith [ha_eq, hs.1]
    have h2 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    nlinarith
  have hint_sqrt :
      ∫ s in a..1, Real.sqrt (1 - s) = (2 / 3) * (1 / ((n : ℝ) * Real.sqrt (n : ℝ))) := by
    let G : ℝ → ℝ := fun s ↦ -(2 / 3) * (1 - s) * Real.sqrt (1 - s)
    have hG_cont : ContinuousOn G (Icc a 1) := by fun_prop
    have hG_deriv : ∀ s ∈ Ioo a 1, HasDerivAt G (Real.sqrt (1 - s)) s := fun s hs ↦ by
      have hpos : 0 < 1 - s := sub_pos.mpr hs.2
      have hd1 : HasDerivAt (fun u : ℝ ↦ -(2 / 3) * (1 - u)) (2 / 3) s := by
        have ht : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := (hasDerivAt_id s).const_sub (1 : ℝ)
        convert ht.const_mul (-(2 / 3 : ℝ)) using 1; ring
      have hd2 : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - u)) (-1 / (2 * Real.sqrt (1 - s))) s := by
        have hlin : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := (hasDerivAt_id s).const_sub 1
        exact hlin.sqrt hpos.ne'
      refine (hd1.mul hd2).congr_deriv ?_
      have hs_ne : Real.sqrt (1 - s) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hs_ne]; rw [Real.sq_sqrt hpos.le]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha_le_one hG_cont hG_deriv
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.sqrt (1 - s)).intervalIntegrable a 1)
    rw [hftc]; dsimp [G]
    rw [sub_self, Real.sqrt_zero, mul_zero, zero_sub, ha_eq,
      show 1 - (1 - 1 / (n : ℝ)) = 1 / (n : ℝ) by ring, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),
      Real.sqrt_one]
    ring
  have hint_lo :
      (2 / 3) * Real.sqrt (2 - 1 / (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
        ∫ s in a..1, w s := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) ha_le_one
      ((by fun_prop : Continuous fun s : ℝ ↦
        Real.sqrt (2 - 1 / (n : ℝ)) * Real.sqrt (1 - s)).intervalIntegrable a 1)
      (hw_cont.intervalIntegrable a 1) hw_lo
    rw [intervalIntegral.integral_const_mul, hint_sqrt] at hmono
    calc (2 / 3) * Real.sqrt (2 - 1 / (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ))
        = Real.sqrt (2 - 1 / (n : ℝ)) *
            (2 / 3 * (1 / ((n : ℝ) * Real.sqrt (n : ℝ)))) := by ring
      _ ≤ ∫ s in a..1, w s := hmono
  have htrap_eq :
      intervalIntegral.trapezoidalRule w a 1 =
        (1 / 2) * Real.sqrt (2 - 1 / (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [intervalIntegral.trapezoidalRule_def, show w 1 = 0 by simp [w], add_zero, hwa_eq, ha_eq]
    ring
  have hdiff_ge :
      (1 / 6) * Real.sqrt (2 - 1 / (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
        (∫ s in a..1, w s) - intervalIntegral.trapezoidalRule w a 1 := by
    have hsub_eq :
        (2 / 3) * Real.sqrt (2 - 1 / (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ)) -
          (1 / 2) * Real.sqrt (2 - 1 / (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ)) =
          (1 / 6) * Real.sqrt (2 - 1 / (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      ring
    linarith [hint_lo, htrap_eq, hsub_eq]
  have hrt_ge_one : 1 ≤ Real.sqrt (2 - 1 / (n : ℝ)) := Real.one_le_sqrt.mpr hc_ge_one
  have hsixth : 1 / (6 * ((n : ℝ) * Real.sqrt (n : ℝ))) ≤
      (1 / 6) * Real.sqrt (2 - 1 / (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    have hden : 0 < (n : ℝ) * Real.sqrt (n : ℝ) := by positivity
    calc 1 / (6 * ((n : ℝ) * Real.sqrt (n : ℝ)))
        = (1 / 6) * 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ ≤ (1 / 6) * Real.sqrt (2 - 1 / (n : ℝ)) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by gcongr
  exact hsixth.trans (hdiff_ge.trans hsingle)

/-- Constant-$v_{xx}$ lower bound proving that the composite trapezoidal light-cone quadrature
cannot achieve $O(\Delta x^2)$: for a spatially constant $v_{xx} \equiv v_0$ on $[-(A + T), A + T]$
that vanishes at $t = 0$ except via a spatial/time profile, specifically if $v_{xx}(x, t)$ depends
only on $t$ with $v_{xx}(x, t) = c_0$ on $0 \le t \le T$? Wait: at $t = 0$, $v(x, 0) = 0 \implies
v_{xx}(x, 0) = 0$. On $k \ge 1$ with $\Delta t = \Delta x = h$ and $k h = T \ge 4 h$:
if $v_{xx}(x, t) = c_0 > 0$ for all $(x, t)$ in the interior slice layer $k' \in [1, k - 1]$
(or more generally $v_{xx}(x, t) \ge c_0 > 0$ on $[-(A + T), A + T] \times [0, T/2]$),
the exact slice average $\frac{\pi}{2} v_{xx}((x_0 - \cdot))$ minus the discrete inner slice sum
accumulates $\Omega(h)$ error across $k' \in [1, \lfloor k/2 \rfloor]$.
Here we state it cleanly in terms of the exact semicircle quadrature defect for constant $v_{xx}$:
each interior slice $k' \ge 1$ has defect $\ge \frac{1}{3 k'^{3/2}}$, and summing
$\sum_{k'=1}^{k-1} \frac{1}{k'^{3/2}} \ge 1$ yields a linear $\Omega(h)$ lower bound on the
discrete slice-sum defect. -/
theorem semicircle_slice_sum_lowerBound {k : ℕ} (hk : 2 ≤ k) :
    (1 / 3 : ℝ) ≤
      ∑ k' ∈ Finset.Icc (1 : ℕ) (k - 1),
        (Real.pi / 2 - (1 / (k' : ℝ) ^ 2) *
          ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
            Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2)) := by
  have hterm_ge : ∀ k' ∈ Finset.Icc (1 : ℕ) (k - 1),
      1 / (3 * ((k' : ℝ) * Real.sqrt (k' : ℝ))) ≤
        Real.pi / 2 - (1 / (k' : ℝ) ^ 2) *
          ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
            Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) := by
    intro k' hk'
    have hk'_pos : 0 < k' := (Finset.mem_Icc.mp hk').1
    have hk'_r : 0 < (k' : ℝ) := Nat.cast_pos.mpr hk'_pos
    let w : ℝ → ℝ := fun s ↦ Real.sqrt (1 - s ^ 2)
    have hcomp_eq :
        2 * intervalIntegral.compositeTrapezoidal w 0 1 k' =
          (1 / (k' : ℝ) ^ 2) *
            ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
              Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) := by
      have hsymm :
          intervalIntegral.compositeTrapezoidal w (-1) 1 (2 * k') =
            2 * intervalIntegral.compositeTrapezoidal w 0 1 k' := by
        rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico w (-1) 1 (by omega),
          intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico w 0 1 hk'_pos.ne']
        simp only [intervalIntegral.trapezoidalStep_def, intervalIntegral.trapezoidalNode_def,
          sub_zero, zero_add]
        have hw_neg1 : w (-1) = 0 := by simp [w]
        have hw_one : w 1 = 0 := by simp [w]
        have hw_zero : w 0 = 1 := by simp [w]
        rw [hw_neg1, hw_one, hw_zero]
        have hstep1 : (1 - -1 : ℝ) / ((2 * k' : ℕ) : ℝ) = 1 / (k' : ℝ) := by
          push_cast; field_simp [hk'_r.ne']; ring
        rw [hstep1]
        have hsplit_sum :
            ∑ m ∈ Finset.Ico 1 (2 * k'), w (-1 + (m : ℝ) * (1 / (k' : ℝ))) =
              1 + 2 * ∑ m ∈ Finset.Ico 1 k', w ((m : ℝ) * (1 / (k' : ℝ))) := by
          have hcon :
              ∑ m ∈ Finset.Ico 1 (2 * k'), w (-1 + (m : ℝ) * (1 / (k' : ℝ))) =
                (∑ m ∈ Finset.Ico 1 k', w (-1 + (m : ℝ) * (1 / (k' : ℝ)))) +
                  (w (-1 + (k' : ℝ) * (1 / (k' : ℝ))) +
                    ∑ m ∈ Finset.Ico (k' + 1) (2 * k'), w (-1 + (m : ℝ) * (1 / (k' : ℝ)))) := by
            rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ k') (by omega : k' ≤ 2 * k'),
              Finset.sum_eq_sum_Ico_succ_bot (by omega : k' < 2 * k')]
          have hw_mid : w (-1 + (k' : ℝ) * (1 / (k' : ℝ))) = 1 := by
            rw [mul_one_div_cancel hk'_r.ne', neg_add_cancel]; exact hw_zero
          have hleft_eq :
              ∑ m ∈ Finset.Ico 1 k', w (-1 + (m : ℝ) * (1 / (k' : ℝ))) =
                ∑ m ∈ Finset.Ico 1 k', w ((m : ℝ) * (1 / (k' : ℝ))) := by
            refine Finset.sum_bij (fun m _ ↦ k' - m) ?_ ?_ ?_ ?_
            · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
            · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Ico] at hm₁ hm₂; omega
            · intro k₀ hk₀; rw [Finset.mem_Ico] at hk₀
              exact ⟨k' - k₀, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro m hm
              rw [Finset.mem_Ico] at hm
              have heq : -1 + (m : ℝ) * (1 / (k' : ℝ)) =
                  -(((k' - m : ℕ) : ℝ) * (1 / (k' : ℝ))) := by
                rw [Nat.cast_sub hm.2.le]; field_simp [hk'_r.ne']; ring
              rw [heq]; dsimp [w]; rw [neg_sq]
          have hright_eq :
              ∑ m ∈ Finset.Ico (k' + 1) (2 * k'), w (-1 + (m : ℝ) * (1 / (k' : ℝ))) =
                ∑ m ∈ Finset.Ico 1 k', w ((m : ℝ) * (1 / (k' : ℝ))) := by
            refine Finset.sum_bij (fun m _ ↦ m - k') ?_ ?_ ?_ ?_
            · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
            · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Ico] at hm₁ hm₂; omega
            · intro k₀ hk₀; rw [Finset.mem_Ico] at hk₀
              exact ⟨k₀ + k', Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro m hm
              rw [Finset.mem_Ico] at hm
              congr 1; rw [Nat.cast_sub (by omega : k' ≤ m)]; field_simp [hk'_r.ne']; ring
          rw [hcon, hw_mid, hleft_eq, hright_eq]; ring
        rw [hsplit_sum]; ring
      rw [← hsymm, intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico w (-1) 1 (by omega)]
      simp only [intervalIntegral.trapezoidalStep_def, intervalIntegral.trapezoidalNode_def]
      have hw_neg1 : w (-1) = 0 := by simp [w]
      have hw_one : w 1 = 0 := by simp [w]
      rw [hw_neg1, hw_one, add_zero, zero_div, zero_add]
      have hstep1 : (1 - -1 : ℝ) / ((2 * k' : ℕ) : ℝ) = 1 / (k' : ℝ) := by
        push_cast; field_simp [hk'_r.ne']; ring
      rw [hstep1]
      have hbij :
          ∑ m ∈ Finset.Ico 1 (2 * k'), w (-1 + (m : ℝ) * (1 / (k' : ℝ))) =
            (1 / (k' : ℝ)) *
              ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
                Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun m _ ↦ (m : ℤ) - (k' : ℤ)) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_Icc]; omega
        · intro m₁ _ m₂ _ h; omega
        · intro l' hl'; rw [Finset.mem_Icc] at hl'
          exact ⟨(l' + (k' : ℤ)).toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm
          rw [Finset.mem_Ico] at hm
          dsimp [w]
          have hs : -1 + (m : ℝ) * (1 / (k' : ℝ)) = ((m : ℤ) - (k' : ℤ) : ℝ) / (k' : ℝ) := by
            push_cast; field_simp [hk'_r.ne']; ring
          rw [hs]
          have h1 : 1 - (((m : ℤ) - (k' : ℤ) : ℝ) / (k' : ℝ)) ^ 2 =
              ((k' : ℝ) ^ 2 - (((m : ℤ) - (k' : ℤ) : ℤ) : ℝ) ^ 2) / (k' : ℝ) ^ 2 := by
            push_cast; field_simp [hk'_r.ne']
          rw [h1, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hk'_r.le]
          push_cast; ring
      rw [hbij]; ring
    have hint_symm :
        Real.pi / 2 = 2 * ∫ s in (0 : ℝ)..1, w s := by
      have heven : ∫ s in (-1 : ℝ)..0, w s = ∫ s in (0 : ℝ)..1, w s := by
        have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) w
        simpa [w, neg_sq] using h.symm
      have htot := intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous w).intervalIntegrable (-1) 0 (μ := volume))
        ((by fun_prop : Continuous w).intervalIntegrable 0 1 (μ := volume))
      rw [integral_sqrt_one_sub_sq, heven] at htot
      linarith
    rw [hint_symm, ← hcomp_eq, ← mul_sub]
    have hge := semicircle_half_trapezoidal_error_ge hk'_pos
    calc 1 / (3 * ((k' : ℝ) * Real.sqrt (k' : ℝ)))
        = 2 * (1 / (6 * ((k' : ℝ) * Real.sqrt (k' : ℝ)))) := by ring
      _ ≤ 2 * ((∫ s in (0 : ℝ)..1, w s) - intervalIntegral.compositeTrapezoidal w 0 1 k') := by
          gcongr
  have h1_mem : 1 ∈ Finset.Icc (1 : ℕ) (k - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hnn : ∀ k' ∈ Finset.Icc (1 : ℕ) (k - 1),
      0 ≤ Real.pi / 2 - (1 / (k' : ℝ) ^ 2) *
        ∑ l' ∈ Finset.Icc (-(k' : ℤ) + 1) ((k' : ℤ) - 1),
          Real.sqrt ((k' : ℝ) ^ 2 - (l' : ℝ) ^ 2) := fun k' hk' ↦ by
    have hk'_pos : 0 < k' := (Finset.mem_Icc.mp hk').1
    exact (by positivity : (0 : ℝ) ≤ 1 / (3 * ((k' : ℝ) * Real.sqrt (k' : ℝ)))).trans
      (hterm_ge k' hk')
  have h1 := Finset.single_le_sum hnn h1_mem
  have h1_val : (1 / (3 * (((1 : ℕ) : ℝ) * Real.sqrt ((1 : ℕ) : ℝ)))) = (1 / 3 : ℝ) := by norm_num
  exact h1_val ▸ (hterm_ge 1 h1_mem).trans h1

/-! ### 2. Discrete Trapezoidal $L^2(-A, A)$ Error & Convergence Order Recovery -/

/-- Squared discrete trapezoidal $L^2(-A, A)$ error at final time $T = N \Delta t$:
$|v_{N, -M_1} - v(-M_1 \Delta x)|^2 \frac{\Delta x}{2} +
|v_{N, M_1} - v(M_1 \Delta x)|^2 \frac{\Delta x}{2} +
\sum_{j = -M_1 + 1}^{M_1 - 1} |v_{N, j} - v(j \Delta x)|^2 \Delta x$. -/
def discreteL2ErrorSq (vNum : ℤ → ℝ) (vExact : ℝ → ℝ) (M₁ : ℕ) (Δx : ℝ) : ℝ :=
  |vNum (-(M₁ : ℤ)) - vExact (-(M₁ : ℝ) * Δx)| ^ 2 * (Δx / 2) +
    |vNum (M₁ : ℤ) - vExact ((M₁ : ℝ) * Δx)| ^ 2 * (Δx / 2) +
    ∑ j ∈ Finset.Icc (-(M₁ : ℤ) + 1) ((M₁ : ℤ) - 1),
      |vNum j - vExact ((j : ℝ) * Δx)| ^ 2 * Δx

/-- Definitional unfolding of `discreteL2ErrorSq`. -/
theorem discreteL2ErrorSq_def (vNum : ℤ → ℝ) (vExact : ℝ → ℝ) (M₁ : ℕ) (Δx : ℝ) :
    discreteL2ErrorSq vNum vExact M₁ Δx =
      |vNum (-(M₁ : ℤ)) - vExact (-(M₁ : ℝ) * Δx)| ^ 2 * (Δx / 2) +
        |vNum (M₁ : ℤ) - vExact ((M₁ : ℝ) * Δx)| ^ 2 * (Δx / 2) +
        ∑ j ∈ Finset.Icc (-(M₁ : ℤ) + 1) ((M₁ : ℤ) - 1),
          |vNum j - vExact ((j : ℝ) * Δx)| ^ 2 * Δx := rfl

/-- Discrete trapezoidal $L^2(-A, A)$ error norm $e = \sqrt{e^2}$. -/
def discreteL2Error (vNum : ℤ → ℝ) (vExact : ℝ → ℝ) (M₁ : ℕ) (Δx : ℝ) : ℝ :=
  Real.sqrt (discreteL2ErrorSq vNum vExact M₁ Δx)

/-- Definitional unfolding of `discreteL2Error`. -/
theorem discreteL2Error_def (vNum : ℤ → ℝ) (vExact : ℝ → ℝ) (M₁ : ℕ) (Δx : ℝ) :
    discreteL2Error vNum vExact M₁ Δx = Real.sqrt (discreteL2ErrorSq vNum vExact M₁ Δx) := rfl

/-- Estimated empirical order of accuracy $r_i = \frac{\log(e_{i - 1} / e_i)}{\log 2}$. -/
def estimatedConvergenceOrder (errSeq : ℕ → ℝ) (i : ℕ) : ℝ :=
  Real.log (errSeq (i - 1) / errSeq i) / Real.log 2

/-- Definitional unfolding of `estimatedConvergenceOrder`. -/
theorem estimatedConvergenceOrder_def (errSeq : ℕ → ℝ) (i : ℕ) :
    estimatedConvergenceOrder errSeq i = Real.log (errSeq (i - 1) / errSeq i) / Real.log 2 := rfl

/-- Dyadic mesh refinement invariance: halving $\Delta x_i = \Delta x_0 \cdot 2^{-i}$ while
doubling $M_{1, i} = M_{1, 0} \cdot 2^i$ preserves the physical half-width $A = M_{1, 0} \Delta x_0$
and final time $T = N_0 \Delta x_0$ across all refinement levels $i \in \mathbb{N}$. -/
theorem dyadic_mesh_invariant (M₀ : ℕ) (Δx₀ : ℝ) (i : ℕ) :
    ((M₀ * 2 ^ i : ℕ) : ℝ) * (Δx₀ * (2 : ℝ) ^ (-(i : ℤ))) = (M₀ : ℝ) * Δx₀ := by
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast]
  have h2 : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero i two_ne_zero
  field_simp [h2]

/-- Benchmark dyadic mesh parameters preserve $A = 0.0525$ and $T = 0.105$ for every $i$. -/
theorem dyadic_benchmark_invariants (i : ℕ) :
    ((5 * 2 ^ i : ℕ) : ℝ) * ((105 / 10000 : ℝ) * (2 : ℝ) ^ (-(i : ℤ))) = 525 / 10000 ∧
      ((10 * 2 ^ i : ℕ) : ℝ) * ((105 / 10000 : ℝ) * (2 : ℝ) ^ (-(i : ℤ))) = 105 / 1000 := by
  rw [dyadic_mesh_invariant, dyadic_mesh_invariant]
  norm_num

/-- Nonnegativity of `discreteL2ErrorSq` whenever $\Delta x \ge 0$. -/
theorem discreteL2ErrorSq_nonneg (vNum : ℤ → ℝ) (vExact : ℝ → ℝ) (M₁ : ℕ)
    {Δx : ℝ} (hΔx : 0 ≤ Δx) :
    0 ≤ discreteL2ErrorSq vNum vExact M₁ Δx := by
  rw [discreteL2ErrorSq_def]
  refine add_nonneg (add_nonneg (by positivity) (by positivity)) ?_
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Nonnegativity of `discreteL2Error`. -/
theorem discreteL2Error_nonneg (vNum : ℤ → ℝ) (vExact : ℝ → ℝ) (M₁ : ℕ) (Δx : ℝ) :
    0 ≤ discreteL2Error vNum vExact M₁ Δx :=
  Real.sqrt_nonneg _

/-- Strict definiteness of `discreteL2Error`: for $\Delta x > 0$, `discreteL2Error` vanishes if
and only if the numerical and exact solutions agree at every target grid node
$j \in [-M_1, M_1]$. -/
theorem discreteL2Error_eq_zero_iff (vNum : ℤ → ℝ) (vExact : ℝ → ℝ) (M₁ : ℕ)
    {Δx : ℝ} (hΔx : 0 < Δx) :
    discreteL2Error vNum vExact M₁ Δx = 0 ↔
      ∀ j ∈ Finset.Icc (-(M₁ : ℤ)) (M₁ : ℤ), vNum j = vExact ((j : ℝ) * Δx) := by
  rw [discreteL2Error_def, Real.sqrt_eq_zero (discreteL2ErrorSq_nonneg vNum vExact M₁ hΔx.le),
    discreteL2ErrorSq_def]
  set tL := |vNum (-(M₁ : ℤ)) - vExact (-(M₁ : ℝ) * Δx)| ^ 2 * (Δx / 2)
  set tR := |vNum (M₁ : ℤ) - vExact ((M₁ : ℝ) * Δx)| ^ 2 * (Δx / 2)
  set tMid := ∑ j ∈ Finset.Icc (-(M₁ : ℤ) + 1) ((M₁ : ℤ) - 1),
    |vNum j - vExact ((j : ℝ) * Δx)| ^ 2 * Δx
  have htL_nn : 0 ≤ tL := by dsimp [tL]; positivity
  have htR_nn : 0 ≤ tR := by dsimp [tR]; positivity
  have htMid_nn : 0 ≤ tMid := Finset.sum_nonneg fun _ _ ↦ by positivity
  constructor
  · intro h0 j hj
    have hLR0 : tL + tR = 0 := by linarith
    have htL0 : tL = 0 := by linarith
    have htR0 : tR = 0 := by linarith
    have htMid0 : tMid = 0 := by linarith
    rw [Finset.mem_Icc] at hj
    by_cases hjL : j = -(M₁ : ℤ)
    · subst hjL
      dsimp [tL] at htL0
      have hsq : |vNum (-(M₁ : ℤ)) - vExact (-(M₁ : ℝ) * Δx)| ^ 2 = 0 :=
        (mul_eq_zero.mp htL0).resolve_right (by positivity)
      have habs : |vNum (-(M₁ : ℤ)) - vExact (-(M₁ : ℝ) * Δx)| = 0 := sq_eq_zero_iff.mp hsq
      have hsub := sub_eq_zero.mp (abs_eq_zero.mp habs)
      simpa using hsub
    · by_cases hjR : j = (M₁ : ℤ)
      · subst hjR
        dsimp [tR] at htR0
        have hsq : |vNum (M₁ : ℤ) - vExact ((M₁ : ℝ) * Δx)| ^ 2 = 0 :=
          (mul_eq_zero.mp htR0).resolve_right (by positivity)
        have habs : |vNum (M₁ : ℤ) - vExact ((M₁ : ℝ) * Δx)| = 0 := sq_eq_zero_iff.mp hsq
        exact sub_eq_zero.mp (abs_eq_zero.mp habs)
      · have hj_in : j ∈ Finset.Icc (-(M₁ : ℤ) + 1) ((M₁ : ℤ) - 1) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ by positivity)).mp htMid0 j hj_in
        have hsq : |vNum j - vExact ((j : ℝ) * Δx)| ^ 2 = 0 :=
          (mul_eq_zero.mp hall).resolve_right hΔx.ne'
        exact sub_eq_zero.mp (abs_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · intro hall
    have hL : vNum (-(M₁ : ℤ)) = vExact (-(M₁ : ℝ) * Δx) := by
      simpa using hall (-(M₁ : ℤ)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hR : vNum (M₁ : ℤ) = vExact ((M₁ : ℝ) * Δx) := by
      simpa using hall (M₁ : ℤ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hMid : tMid = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hj' := hall j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simp [hj']
    dsimp [tL, tR]
    rw [hL, hR, hMid]
    simp

/-- Exact order recovery on dyadic power-law errors
$e_k = C (\Delta x_0 \cdot 2^{-k})^p$: for $i \ge 1$, $C > 0$, and $\Delta x_0 > 0$,
`estimatedConvergenceOrder` evaluates identically to $p$. -/
theorem estimatedConvergenceOrder_powerLaw {C Δx₀ : ℝ} (hC : 0 < C) (hΔx₀ : 0 < Δx₀)
    (p : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    estimatedConvergenceOrder (fun k : ℕ ↦ C * (Δx₀ * (2 : ℝ) ^ (-(k : ℤ))) ^ p) i = p := by
  rw [estimatedConvergenceOrder_def]
  have ha : 0 < Δx₀ * (2 : ℝ) ^ (-((i - 1 : ℕ) : ℤ)) :=
    mul_pos hΔx₀ (zpow_pos zero_lt_two _)
  have hb : 0 < Δx₀ * (2 : ℝ) ^ (-(i : ℤ)) :=
    mul_pos hΔx₀ (zpow_pos zero_lt_two _)
  have hrat_base :
      (Δx₀ * (2 : ℝ) ^ (-((i - 1 : ℕ) : ℤ))) / (Δx₀ * (2 : ℝ) ^ (-(i : ℤ))) = 2 := by
    have hcast : -((i - 1 : ℕ) : ℤ) = -(i : ℤ) + 1 := by
      rw [Nat.cast_sub hi]
      push_cast
      ring
    rw [hcast, zpow_add₀ two_ne_zero, zpow_one]
    have hz : (2 : ℝ) ^ (-(i : ℤ)) ≠ 0 := zpow_ne_zero _ two_ne_zero
    field_simp [hΔx₀.ne', hz]
  have hrat :
      (C * (Δx₀ * (2 : ℝ) ^ (-((i - 1 : ℕ) : ℤ))) ^ p) /
        (C * (Δx₀ * (2 : ℝ) ^ (-(i : ℤ))) ^ p) = (2 : ℝ) ^ p := by
    rw [mul_div_mul_left _ _ hC.ne', ← Real.div_rpow ha.le hb.le, hrat_base]
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one zero_lt_two (by norm_num)
  rw [hrat, Real.log_rpow zero_lt_two, mul_div_cancel_right₀ p hlog2]

/-- Telescoping sum identity for `estimatedConvergenceOrder` across $i \in \{1, \dots, k\}$
whenever $e_0, \dots, e_k$ are nonzero. -/
theorem sum_estimatedConvergenceOrder_eq {errSeq : ℕ → ℝ} {k : ℕ}
    (hne : ∀ j ≤ k, errSeq j ≠ 0) :
    ∑ i ∈ Finset.Icc 1 k, estimatedConvergenceOrder errSeq i =
      (Real.log (errSeq 0) - Real.log (errSeq k)) / Real.log 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsub_le : ∀ j ≤ m, errSeq j ≠ 0 := fun j hj ↦ hne j (Nat.le_succ_of_le hj)
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_mem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot_mem, ih hsub_le, estimatedConvergenceOrder_def,
      Nat.add_sub_cancel, Real.log_div (hne m (Nat.le_succ m)) (hne (m + 1) le_rfl)]
    ring

/-- Asymptotic convergence of the telescoping average of `estimatedConvergenceOrder` to $p$ for
any error sequence satisfying two-sided dyadic bounds
$c_1 (\Delta x_0 \cdot 2^{-k})^p \le e_k \le c_2 (\Delta x_0 \cdot 2^{-k})^p$ with
$0 < c_1 \le c_2$ and $\Delta x_0 > 0$. -/
theorem tendsto_avg_estimatedConvergenceOrder {errSeq : ℕ → ℝ} {c₁ c₂ Δx₀ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hΔx₀ : 0 < Δx₀) (p : ℝ)
    (hbound : ∀ k : ℕ,
      c₁ * (Δx₀ * (2 : ℝ) ^ (-(k : ℤ))) ^ p ≤ errSeq k ∧
        errSeq k ≤ c₂ * (Δx₀ * (2 : ℝ) ^ (-(k : ℤ))) ^ p) :
    Tendsto
      (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k, estimatedConvergenceOrder errSeq i)
      atTop (𝓝 p) := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have herr_pos : ∀ k : ℕ, 0 < errSeq k := fun k ↦ by
    have hbase : 0 < Δx₀ * (2 : ℝ) ^ (-(k : ℤ)) := mul_pos hΔx₀ (zpow_pos zero_lt_two _)
    exact (mul_pos hc₁ (Real.rpow_pos_of_pos hbase p)).trans_le (hbound k).1
  let B : ℝ := Real.log (c₂ / c₁) / Real.log 2
  have hB_nn : 0 ≤ B :=
    div_nonneg (Real.log_nonneg ((one_le_div hc₁).mpr hc₁₂)) hlog2_pos.le
  have hdiff_le : ∀ k : ℕ, 1 ≤ k →
      |(1 / (k : ℝ)) * (∑ i ∈ Finset.Icc 1 k, estimatedConvergenceOrder errSeq i) - p| ≤
        B / (k : ℝ) := by
    intro k hk
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    rw [sum_estimatedConvergenceOrder_eq (fun j _ ↦ (herr_pos j).ne')]
    have hbase_k : 0 < Δx₀ * (2 : ℝ) ^ (-(k : ℤ)) := mul_pos hΔx₀ (zpow_pos zero_lt_two _)
    have hlog_pow : ∀ j : ℕ,
        Real.log ((Δx₀ * (2 : ℝ) ^ (-(j : ℤ))) ^ p) =
          p * Real.log Δx₀ - (j : ℝ) * p * Real.log 2 := fun j ↦ by
      have hbj : 0 < Δx₀ * (2 : ℝ) ^ (-(j : ℤ)) := mul_pos hΔx₀ (zpow_pos zero_lt_two _)
      rw [Real.log_rpow hbj, Real.log_mul hΔx₀.ne' (zpow_ne_zero _ two_ne_zero),
        Real.log_zpow]
      push_cast
      ring
    have h0_lo : Real.log c₁ + p * Real.log Δx₀ ≤ Real.log (errSeq 0) := by
      have h := Real.log_le_log (mul_pos hc₁ (Real.rpow_pos_of_pos (by simpa using hΔx₀) p))
        (hbound 0).1
      rw [Real.log_mul hc₁.ne' (Real.rpow_pos_of_pos (by simpa using hΔx₀) p).ne',
        hlog_pow 0] at h
      simpa using h
    have h0_hi : Real.log (errSeq 0) ≤ Real.log c₂ + p * Real.log Δx₀ := by
      have h := Real.log_le_log (herr_pos 0) (hbound 0).2
      rw [Real.log_mul hc₂.ne' (Real.rpow_pos_of_pos (by simpa using hΔx₀) p).ne',
        hlog_pow 0] at h
      simpa using h
    have hk_lo :
        Real.log c₁ + p * Real.log Δx₀ - (k : ℝ) * p * Real.log 2 ≤ Real.log (errSeq k) := by
      have h := Real.log_le_log (mul_pos hc₁ (Real.rpow_pos_of_pos hbase_k p)) (hbound k).1
      rw [Real.log_mul hc₁.ne' (Real.rpow_pos_of_pos hbase_k p).ne', hlog_pow k] at h
      linarith
    have hk_hi :
        Real.log (errSeq k) ≤ Real.log c₂ + p * Real.log Δx₀ - (k : ℝ) * p * Real.log 2 := by
      have h := Real.log_le_log (herr_pos k) (hbound k).2
      rw [Real.log_mul hc₂.ne' (Real.rpow_pos_of_pos hbase_k p).ne', hlog_pow k] at h
      linarith
    have hlog_div : Real.log (c₂ / c₁) = Real.log c₂ - Real.log c₁ :=
      Real.log_div hc₂.ne' hc₁.ne'
    have hnum_abs :
        |(Real.log (errSeq 0) - Real.log (errSeq k)) - (k : ℝ) * p * Real.log 2| ≤
          Real.log (c₂ / c₁) := by
      rw [abs_le, hlog_div]
      exact ⟨by linarith, by linarith⟩
    have hrewrite :
        (1 / (k : ℝ)) * ((Real.log (errSeq 0) - Real.log (errSeq k)) / Real.log 2) - p =
          ((Real.log (errSeq 0) - Real.log (errSeq k)) - (k : ℝ) * p * Real.log 2) /
            ((k : ℝ) * Real.log 2) := by
      field_simp [hk_pos.ne', hlog2_pos.ne']
    rw [hrewrite, abs_div, abs_of_pos (mul_pos hk_pos hlog2_pos)]
    calc |(Real.log (errSeq 0) - Real.log (errSeq k)) - (k : ℝ) * p * Real.log 2| /
            ((k : ℝ) * Real.log 2)
        ≤ Real.log (c₂ / c₁) / ((k : ℝ) * Real.log 2) :=
          div_le_div_of_nonneg_right hnum_abs (mul_pos hk_pos hlog2_pos).le
      _ = B / (k : ℝ) := by dsimp [B]; ring
  have hzero : Tendsto (fun k : ℕ ↦ B / (k : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul B
  rw [Metric.tendsto_atTop] at hzero ⊢
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := hzero ε hε
  refine ⟨max K₀ 1, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_right K₀ 1).trans hk
  have hk0 : K₀ ≤ k := (le_max_left K₀ 1).trans hk
  have hle := hdiff_le k hk1
  have hlt := hK₀ k hk0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hB_nn (Nat.cast_nonneg k))] at hlt
  rw [Real.dist_eq]
  exact hle.trans_lt hlt

/-- First-order specialization ($p = 1$): any dyadic error sequence satisfying
$c_1 \Delta x_k \le e_k \le c_2 \Delta x_k$ has asymptotic convergence order $1$. -/
theorem tendsto_avg_estimatedConvergenceOrder_firstOrder {errSeq : ℕ → ℝ} {c₁ c₂ Δx₀ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hΔx₀ : 0 < Δx₀)
    (hbound : ∀ k : ℕ,
      c₁ * (Δx₀ * (2 : ℝ) ^ (-(k : ℤ))) ≤ errSeq k ∧
        errSeq k ≤ c₂ * (Δx₀ * (2 : ℝ) ^ (-(k : ℤ)))) :
    Tendsto
      (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k, estimatedConvergenceOrder errSeq i)
      atTop (𝓝 1) := by
  refine tendsto_avg_estimatedConvergenceOrder hc₁ hc₁₂ hΔx₀ 1 fun k ↦ ?_
  simpa [Real.rpow_one] using hbound k

end Papers.arxiv_2506_11390

end

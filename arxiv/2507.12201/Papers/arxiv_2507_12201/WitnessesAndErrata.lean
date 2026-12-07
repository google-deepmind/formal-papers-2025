module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiqi Tian, Pengfei Jin, Mingze Yuan, Na Li,
   Bo Zeng, Quanzheng Li, "RODS: Robust Optimization Inspired Diffusion Sampling for Detecting
   and Reducing Hallucination in Generative Models", arXiv:2507.12201 (v2),
   https://arxiv.org/abs/2507.12201v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2507_12201.CurvatureDetection
public import Papers.arxiv_2507_12201.DiffusionFoundations
public import Papers.arxiv_2507_12201.ProximalContinuation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Hessian

/-!
# Intended-Domain Non-Vacuity Witnesses and Source Discrepancy Analysis

This module provides concrete intended-domain non-vacuity witnesses on nontrivial Euclidean
spaces together with compiling counterexamples and sharp repaired theorems for three mathematical
discrepancies in `ArXiv_2.tex` (`arXiv:2507.12201v2`) in Lean with
standard axioms.

## Main declarations

- **2D Bimodal Gaussian Mixture Witness**:
  `exists_bimodal_2d_gaussianMixture_witness` constructs a symmetric bimodal Gaussian mixture on
  `EuclideanSpace ℝ (Fin 2)` and jointly establishes strict density positivity, the exact
  log-density/continuation bridge, non-unimodality (`f₀(μ₁) < f₀(0)`), large-time strict convexity
  and unique global optimality at `0` for `T = 1`, and non-degenerate gradient and Tweedie MMSE
  denoiser off the symmetry axis.
- **Discrepancy 1 (`thm:euler-prox` unguarded converse on nonconvex potentials)**:
  `exists_gaussianMixture_prox_stationarity_not_min` constructs a 1D bimodal Gaussian mixture
  where `yStar = 0` satisfies the Euler fixed-point equation `yStar = x - η • ∇ f₀(yStar)` at
  `x = 0, η = 1` yet fails to minimize `proxSubproblem f₀ η x` (since
  `proxSubproblem f₀ 1 0 e₀ < proxSubproblem f₀ 1 0 0` via `1 < Real.log (Real.cosh 2)`).
  `convexOn_proxSubproblem_continuationObj` and `isMinOn_proxSubproblem_continuationObj_iff`
  provide the sharp step-size repair `η ≤ (σ₀ ^ 2 + t ^ 2) ^ 2 / R ^ 2` (or `R = 0`).
- **Discrepancy 2 (Appendix A.1 Theorem 1 Proof Case 1 finite-`T` identity and normalization)**:
  `exists_finite_time_mixture_ne_single_gaussian` shows on a 1D bimodal mixture at `T = 1` that
  `p_T(0) ≠ N(0 | μBar, σ₀ ^ 2 + T ^ 2)` and `f_T(0) ≠ -log p_T(0)` (differing by
  `(1 / 2) * Real.log 2`). `continuationObj_exact_bridge_and_asymptotic_repair` packages the
  exact log-variance shift (`neg_log_gaussianMixtureDensity_eq_continuationObj_add`) and the
  `T → ∞` rescaled quadratic limit (`tendsto_rescaled_continuationObj_sub_atTop`).
- **Discrepancy 3 (Appendix A.2 `sec:H_index`, Eq. 706 operator norm vs maximum eigenvalue)**:
  `exists_score_hessian_opNorm_gt_max_eigenvalue` constructs a smooth vector field on
  `EuclideanSpace ℝ (Fin 2)` whose score-norm Hessian at `0` is symmetric with eigenvalues `2`
  and `-4`, so `‖H‖ = 4` while every eigenvalue satisfies `λᵢ ≤ 2 < ‖H‖`.
  `symmetric_opNorm_spectral_repair` and `scoreNormHessian_opNorm_spectral_repair` provide the
  exact spectral-norm repairs via `opNorm_eq_iSup_abs_eigenvalues` and
  `opNorm_eq_largest_eigenvalue_of_isPositive`.

## Source correspondence and source discrepancies

- Section 3, Section 4.1, Appendix A.1, and Appendix A.2
  ( Eq. 706) of `ArXiv_2.tex`
  (`arXiv:2507.12201v2`).
-/

@[expose] public section

namespace Papers.arxiv_2507_12201

open Filter Metric Real Set
open scoped Gradient InnerProductSpace Topology

/-! ### Private Helpers -/

private lemma hasGradientAt_const_mul' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g' x : E}
    (hf : HasGradientAt f g' x) (c : ℝ) :
    HasGradientAt (fun y ↦ c * f y) (c • g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  simpa only [map_smul] using hf.const_mul c

private lemma hasGradientAt_sub' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y - g y) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  rw [map_sub]
  exact (hf.sub hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma sum_posteriorWeight_smul_eq_zero_of_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : Fin 2 → E) (hμ : μ 1 = -μ 0) (v : ℝ) :
    ∑ i : Fin 2, posteriorWeight (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) μ v 0 i • μ i = 0 := by
  have hnorm : ‖(0 : E) - μ 0‖ = ‖(0 : E) - μ 1‖ := by
    rw [hμ, zero_sub, zero_sub]
    exact (norm_neg (-μ 0)).symm
  have hiso : isoGaussianDensity E (μ 0) v 0 = isoGaussianDensity E (μ 1) v 0 := by
    rw [isoGaussianDensity_apply, isoGaussianDensity_apply, hnorm]
  have hwt : posteriorWeight (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) μ v 0 0 =
      posteriorWeight (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) μ v 0 1 := by
    rw [posteriorWeight_apply, posteriorWeight_apply, hiso]
  rw [Fin.sum_univ_two, ← hwt, hμ, smul_neg, add_neg_cancel]

private lemma exp_sub_div_exp_add_ne_half {a₀ a₁ r : ℝ} (ha₁ : 0 < a₁)
    (hratio : a₀ = a₁ * Real.exp r) (hre : Real.exp (-r) ≠ 3) :
    (a₁ - a₀) / (a₀ + a₁) ≠ 1 / 2 := by
  intro heq
  have hpos : 0 < a₀ + a₁ := by
    rw [hratio]
    exact add_pos (mul_pos ha₁ (Real.exp_pos r)) ha₁
  have h1 : 2 * (a₁ - a₀) = a₀ + a₁ := by
    rw [div_eq_div_iff hpos.ne' (by norm_num)] at heq
    linarith
  have h2 : a₁ * 1 = a₁ * (3 * Real.exp r) := by
    rw [hratio] at h1
    linarith
  have h3 : (1 : ℝ) = 3 * Real.exp r := mul_left_cancel₀ ha₁.ne' h2
  have h4 : Real.exp (-r) = 3 := by
    rw [Real.exp_neg]
    have hexp_ne : Real.exp r ≠ 0 := Real.exp_ne_zero r
    field_simp
    linarith
  exact hre h4

private lemma euclidean2_eq_iff (u w : EuclideanSpace ℝ (Fin 2)) :
    u = w ↔ u 0 = w 0 ∧ u 1 = w 1 := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma euclidean2_inner_eq (u w : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, w⟫_ℝ = u 0 * w 0 + u 1 * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma euclidean2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, euclidean2_inner_eq]
  ring

private lemma euclidean2_sub_norm_sq (u w : EuclideanSpace ℝ (Fin 2)) :
    ‖u - w‖ ^ 2 = (u 0 - w 0) ^ 2 + (u 1 - w 1) ^ 2 := by
  rw [euclidean2_norm_sq_eq]
  rfl

private lemma euclidean1_norm_sq_eq (u : EuclideanSpace ℝ (Fin 1)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]
  simp [sq]

private lemma euclidean1_sub_norm_sq (u w : EuclideanSpace ℝ (Fin 1)) :
    ‖u - w‖ ^ 2 = (u 0 - w 0) ^ 2 := by
  rw [euclidean1_norm_sq_eq]
  rfl

/-! ### 1. Intended-Domain Non-Vacuity Witness on a Genuine 2D Bimodal Gaussian Mixture -/

/-- Intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: for the symmetric bimodal
Gaussian mixture with equal weights `w = (1 / 2, 1 / 2)`, component means `μ 0 = (-1, 0)` and
`μ 1 = (1, 0)`, and initial scale `σ₀ = 1 / 2`:
1. `0 < gaussianMixtureDensity w μ (σ₀ ^ 2) x` for all `x`,
2. Exact continuation bridge
   `-Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2) x) =`
   `continuationObj w μ σ₀ t x - Real.log (σ₀ ^ 2 / (σ₀ ^ 2 + t ^ 2))` for all `t, x`,
3. Non-unimodality at `t = 0`: `continuationObj w μ σ₀ 0 (μ 1) < continuationObj w μ σ₀ 0 0`,
4. Large-time strict convexity `StrictConvexOn ℝ Set.univ (continuationObj w μ σ₀ 1)` and global
   optimality `IsMinOn (continuationObj w μ σ₀ 1) Set.univ 0` at `T = 1`,
5. Non-degenerate gradient at `t = 0` and non-trivial Tweedie MMSE denoiser at `t = 1` off the
   symmetry axis at `x₁ = (1 / 2, 0)`. -/
theorem exists_bimodal_2d_gaussianMixture_witness :
    ∃ (w : Fin 2 → ℝ) (μ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (σ₀ : ℝ),
      (∀ i, 0 ≤ w i) ∧
      (∑ i, w i = 1) ∧
      μ 0 ≠ μ 1 ∧
      (∀ i, ‖μ i - 0‖ = 1) ∧
      0 < σ₀ ∧
      (∀ x, 0 < gaussianMixtureDensity w μ (σ₀ ^ 2) x) ∧
      (∀ t x, -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2) x) =
        continuationObj w μ σ₀ t x - Real.log (σ₀ ^ 2 / (σ₀ ^ 2 + t ^ 2))) ∧
      continuationObj w μ σ₀ 0 (μ 1) < continuationObj w μ σ₀ 0 0 ∧
      StrictConvexOn ℝ Set.univ (continuationObj w μ σ₀ 1) ∧
      IsMinOn (continuationObj w μ σ₀ 1) Set.univ 0 ∧
      (∃ x₁ : EuclideanSpace ℝ (Fin 2),
        gradient (continuationObj w μ σ₀ 0) x₁ ≠ 0 ∧
        mmseDenoiser w μ σ₀ 1 x₁ ≠ x₁) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := EuclideanSpace.single 0 1
  let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let μ : Fin 2 → E := fun i ↦ if i = 0 then -e₀ else e₀
  let σ₀ : ℝ := 1 / 2
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  have he₀1 : e₀ 1 = 0 := by simp [e₀]
  have hw0 : w 0 = 1 / 2 := rfl
  have hw_nonneg : ∀ i, 0 ≤ w i := fun _ ↦ by norm_num [w]
  have hw_sum : ∑ i : Fin 2, w i = 1 := by simp [w]
  have hμ_neg : μ 1 = -μ 0 := by simp [μ]
  have hμ0_0 : (μ 0) 0 = -1 := by
    change -(e₀ 0) = -1
    rw [he₀0]
  have hμ0_1 : (μ 0) 1 = 0 := by
    change -(e₀ 1) = 0
    rw [he₀1, neg_zero]
  have hμ1_0 : (μ 1) 0 = 1 := he₀0
  have hμ1_1 : (μ 1) 1 = 0 := he₀1
  have hμ_ne : μ 0 ≠ μ 1 := by
    intro h
    have h0 := congr_arg (fun z : E ↦ z 0) h
    rw [hμ0_0, hμ1_0] at h0
    norm_num at h0
  have hμ_norm : ∀ i : Fin 2, ‖μ i - 0‖ = 1 := by
    intro i
    rw [sub_zero, ← Real.sqrt_sq (norm_nonneg (μ i)), euclidean2_norm_sq_eq]
    fin_cases i
    · dsimp
      rw [hμ0_0, hμ0_1]
      norm_num
    · dsimp
      rw [hμ1_0, hμ1_1]
      norm_num
  have hσ₀ : 0 < σ₀ := by norm_num [σ₀]
  have hpos : ∀ x : E, 0 < gaussianMixtureDensity w μ (σ₀ ^ 2) x := fun x ↦
    gaussianMixtureDensity_pos w μ (σ₀ ^ 2) x hw_nonneg hw_sum (sq_pos_of_pos hσ₀)
  have hbridge : ∀ (t : ℝ) (x : E),
      -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2) x) =
        continuationObj w μ σ₀ t x - Real.log (σ₀ ^ 2 / (σ₀ ^ 2 + t ^ 2)) := by
    intro t x
    have h := neg_log_gaussianMixtureDensity_eq_continuationObj_add w μ hσ₀ hw_nonneg hw_sum t x
    have hdim : (Module.finrank ℝ E : ℝ) = 2 := by simp [E]
    rw [h, hdim]
    ring
  have hbarrier : continuationObj w μ σ₀ 0 (μ 1) < continuationObj w μ σ₀ 0 0 := by
    rw [continuationObj_zero w μ hσ₀ hw_nonneg hw_sum (μ 1),
      continuationObj_zero w μ hσ₀ hw_nonneg hw_sum 0, neg_lt_neg_iff]
    refine Real.log_lt_log (hpos 0) ?_
    let c : ℝ := (2 * Real.pi * σ₀ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)
    have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
    have hn00 : ‖(0 : E) - μ 0‖ ^ 2 = 1 := by
      rw [euclidean2_sub_norm_sq]
      change (0 - (μ 0) 0) ^ 2 + (0 - (μ 0) 1) ^ 2 = 1
      rw [hμ0_0, hμ0_1]
      norm_num
    have hn01 : ‖(0 : E) - μ 1‖ ^ 2 = 1 := by
      rw [euclidean2_sub_norm_sq]
      change (0 - (μ 1) 0) ^ 2 + (0 - (μ 1) 1) ^ 2 = 1
      rw [hμ1_0, hμ1_1]
      norm_num
    have hn10 : ‖μ 1 - μ 0‖ ^ 2 = 4 := by
      rw [euclidean2_sub_norm_sq, hμ1_0, hμ0_0, hμ1_1, hμ0_1]
      norm_num
    have hn11 : ‖μ 1 - μ 1‖ ^ 2 = 0 := by simp
    have hσ_val : σ₀ ^ 2 = 1 / 4 := by norm_num [σ₀]
    have hd0 : gaussianMixtureDensity w μ (σ₀ ^ 2) 0 = c * Real.exp (-2) := by
      rw [gaussianMixtureDensity_apply, Fin.sum_univ_two, isoGaussianDensity_apply,
        isoGaussianDensity_apply, hn00, hn01, hw0]
      change (1 / 2 : ℝ) * (c * Real.exp (-1 / (2 * σ₀ ^ 2))) +
        (1 / 2 : ℝ) * (c * Real.exp (-1 / (2 * σ₀ ^ 2))) = c * Real.exp (-2)
      rw [hσ_val]
      norm_num
      ring
    have hd1 : gaussianMixtureDensity w μ (σ₀ ^ 2) (μ 1) =
        c * ((1 / 2 : ℝ) * Real.exp (-8) + 1 / 2) := by
      rw [gaussianMixtureDensity_apply, Fin.sum_univ_two, isoGaussianDensity_apply,
        isoGaussianDensity_apply, hn10, hn11, hw0]
      change (1 / 2 : ℝ) * (c * Real.exp (-4 / (2 * σ₀ ^ 2))) +
        (1 / 2 : ℝ) * (c * Real.exp (-0 / (2 * σ₀ ^ 2))) =
        c * ((1 / 2 : ℝ) * Real.exp (-8) + 1 / 2)
      rw [hσ_val]
      norm_num
      ring
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      rw [h2]
      nlinarith
    have hexp_neg2 : Real.exp (-2) < 1 / 4 := by
      rw [Real.exp_neg, inv_lt_comm₀ (by positivity) (by norm_num)]
      linarith
    have hexp_neg8 : 0 < Real.exp (-8) := Real.exp_pos _
    rw [hd0, hd1]
    exact mul_lt_mul_of_pos_left (by linarith) hc
  have hmean0 : ∑ j : Fin 2, w j • μ j = 0 := by
    rw [Fin.sum_univ_two, hμ_neg, smul_neg, add_neg_cancel]
  have hR : ∀ i : Fin 2, ‖μ i - ∑ j : Fin 2, w j • μ j‖ ≤ (1 : ℝ) := by
    intro i
    rw [hmean0, hμ_norm i]
  have hT : (1 : ℝ) ^ 2 < σ₀ ^ 2 + (1 : ℝ) ^ 2 := by norm_num [σ₀]
  have hsconv : StrictConvexOn ℝ Set.univ (continuationObj w μ σ₀ 1) :=
    strictConvexOn_continuationObj_of_large_time w μ hσ₀ hw_nonneg hw_sum hR hT
  have hmin0 : IsMinOn (continuationObj w μ σ₀ 1) Set.univ 0 := by
    have hgrad0 := hasGradientAt_continuationObj w μ hσ₀ hw_nonneg hw_sum 1 0
    have hsum_post : ∑ i : Fin 2, posteriorWeight w μ (σ₀ ^ 2 + 1 ^ 2) 0 i • μ i = 0 :=
      sum_posteriorWeight_smul_eq_zero_of_neg μ hμ_neg (σ₀ ^ 2 + 1 ^ 2)
    rw [hsum_post, sub_zero, smul_zero] at hgrad0
    intro y _
    change continuationObj w μ σ₀ 1 0 ≤ continuationObj w μ σ₀ 1 y
    have hineq := hsconv.convexOn.inner_gradient_sub_le hgrad0.differentiableAt y
    rw [hgrad0.gradient, inner_zero_left] at hineq
    linarith
  refine ⟨w, μ, σ₀, hw_nonneg, hw_sum, hμ_ne, hμ_norm, hσ₀, hpos, hbridge, hbarrier,
    hsconv, hmin0, EuclideanSpace.single 0 (1 / 2), ?_⟩
  let x₁ : E := EuclideanSpace.single 0 (1 / 2)
  have hx₁0 : x₁ 0 = 1 / 2 := by simp [x₁]
  have hx₁1 : x₁ 1 = 0 := by simp [x₁]
  have hn_x0 : ‖x₁ - μ 0‖ ^ 2 = 9 / 4 := by
    rw [euclidean2_sub_norm_sq, hx₁0, hx₁1, hμ0_0, hμ0_1]
    norm_num
  have hn_x1 : ‖x₁ - μ 1‖ ^ 2 = 1 / 4 := by
    rw [euclidean2_sub_norm_sq, hx₁0, hx₁1, hμ1_0, hμ1_1]
    norm_num
  have hpost_coord : ∀ {v : ℝ}, 0 < v →
      Real.exp (1 / v) ≠ 3 →
      (∑ i : Fin 2, posteriorWeight w μ v x₁ i • μ i) 0 ≠ 1 / 2 := by
    intro v hv hre
    let c : ℝ := (2 * Real.pi * v) ^ (-(Module.finrank ℝ E : ℝ) / 2)
    have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
    let a₀ : ℝ := Real.exp (-(9 / 4) / (2 * v))
    let a₁ : ℝ := Real.exp (-(1 / 4) / (2 * v))
    have ha₁ : 0 < a₁ := Real.exp_pos _
    have hratio : a₀ = a₁ * Real.exp (-1 / v) := by
      simp only [a₀, a₁, ← Real.exp_add]
      congr 1
      field_simp
      ring
    have hiso0 : isoGaussianDensity E (μ 0) v x₁ = c * a₀ := by
      rw [isoGaussianDensity_apply, hn_x0]
    have hiso1 : isoGaussianDensity E (μ 1) v x₁ = c * a₁ := by
      rw [isoGaussianDensity_apply, hn_x1]
    have hden_pos : 0 < (1 / 2 : ℝ) * c * (a₀ + a₁) := by positivity
    have hden_eq : gaussianMixtureDensity w μ v x₁ = (1 / 2 : ℝ) * c * (a₀ + a₁) := by
      rw [gaussianMixtureDensity_apply, Fin.sum_univ_two, hiso0, hiso1, hw0]
      ring
    have hp0 : posteriorWeight w μ v x₁ 0 = a₀ / (a₀ + a₁) := by
      rw [posteriorWeight_apply, hiso0, hden_eq, hw0]
      field_simp [hc.ne']
    have hp1 : posteriorWeight w μ v x₁ 1 = a₁ / (a₀ + a₁) := by
      rw [posteriorWeight_apply, hiso1, hden_eq, hw0]
      field_simp [hc.ne']
    have hcoord_eq : (∑ i : Fin 2, posteriorWeight w μ v x₁ i • μ i) 0 =
        (a₁ - a₀) / (a₀ + a₁) := by
      rw [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
        smul_eq_mul, hp0, hp1, hμ0_0, hμ1_0]
      ring
    rw [hcoord_eq]
    refine exp_sub_div_exp_add_ne_half ha₁ hratio ?_
    simpa [neg_div, neg_neg] using hre
  refine ⟨?_, ?_⟩
  · have hre0 : Real.exp (1 / (σ₀ ^ 2 + (0 : ℝ) ^ 2)) ≠ 3 := by
      have harg : (1 : ℝ) / (σ₀ ^ 2 + (0 : ℝ) ^ 2) = 4 := by norm_num [σ₀]
      rw [harg]
      have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have hexp2 : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
      have hexp4_pow : (16 : ℝ) < (Real.exp 1) ^ 4 := by nlinarith
      have hexp4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hgt : (3 : ℝ) < Real.exp 4 := by linarith
      exact hgt.ne'
    have hc_ne := hpost_coord (by positivity : 0 < σ₀ ^ 2 + (0 : ℝ) ^ 2) hre0
    intro hgrad_zero
    rw [gradient_continuationObj_eq w μ hσ₀ hw_nonneg hw_sum 0 x₁] at hgrad_zero
    have h0 := congr_arg (fun z : E ↦ z 0) hgrad_zero
    change (1 / (σ₀ ^ 2 + (0 : ℝ) ^ 2)) *
        (x₁ 0 - (∑ i : Fin 2, posteriorWeight w μ (σ₀ ^ 2 + (0 : ℝ) ^ 2) x₁ i • μ i) 0) = 0 at h0
    rw [hx₁0] at h0
    have hfac_ne : (1 : ℝ) / (σ₀ ^ 2 + (0 : ℝ) ^ 2) ≠ 0 := by positivity
    rcases mul_eq_zero.mp h0 with hzero | hsub
    · exact hfac_ne hzero
    · exact hc_ne (sub_eq_zero.mp hsub).symm
  · have hre1 : Real.exp (1 / (σ₀ ^ 2 + (1 : ℝ) ^ 2)) ≠ 3 := by
      have harg : (1 : ℝ) / (σ₀ ^ 2 + (1 : ℝ) ^ 2) = 4 / 5 := by norm_num [σ₀]
      rw [harg]
      have hlt : Real.exp (4 / 5) < 3 := calc
        Real.exp (4 / 5) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
        _ < 2.7182818286 := Real.exp_one_lt_d9
        _ < 3 := by norm_num
      exact hlt.ne
    have hc_ne := hpost_coord (by positivity : 0 < σ₀ ^ 2 + (1 : ℝ) ^ 2) hre1
    intro hmmse
    have h0 := congr_arg (fun z : E ↦ z 0) hmmse
    change (mmseDenoiser w μ σ₀ 1 x₁) 0 = x₁ 0 at h0
    rw [mmseDenoiser_apply, Fin.sum_univ_two] at h0
    set γ₀ := posteriorWeight w μ (σ₀ ^ 2 + (1 : ℝ) ^ 2) x₁ 0
    set γ₁ := posteriorWeight w μ (σ₀ ^ 2 + (1 : ℝ) ^ 2) x₁ 1
    change γ₀ * ((σ₀ ^ 2 / (σ₀ ^ 2 + (1 : ℝ) ^ 2)) * x₁ 0 +
          ((1 : ℝ) ^ 2 / (σ₀ ^ 2 + (1 : ℝ) ^ 2)) * (μ 0) 0) +
        γ₁ * ((σ₀ ^ 2 / (σ₀ ^ 2 + (1 : ℝ) ^ 2)) * x₁ 0 +
          ((1 : ℝ) ^ 2 / (σ₀ ^ 2 + (1 : ℝ) ^ 2)) * (μ 1) 0) = x₁ 0 at h0
    have hsum_γ : γ₀ + γ₁ = 1 := by
      have h := sum_posteriorWeight_eq_one w μ (σ₀ ^ 2 + (1 : ℝ) ^ 2) x₁ hw_nonneg hw_sum
        (by positivity)
      rw [Fin.sum_univ_two] at h
      exact h
    have hsum_coord : (∑ i : Fin 2, posteriorWeight w μ (σ₀ ^ 2 + (1 : ℝ) ^ 2) x₁ i • μ i) 0 =
        γ₁ - γ₀ := by
      rw [Fin.sum_univ_two]
      change γ₀ * (μ 0) 0 + γ₁ * (μ 1) 0 = γ₁ - γ₀
      rw [hμ0_0, hμ1_0]
      ring
    have hσ_val : σ₀ ^ 2 / (σ₀ ^ 2 + (1 : ℝ) ^ 2) = 1 / 5 := by norm_num [σ₀]
    have ht_val : (1 : ℝ) ^ 2 / (σ₀ ^ 2 + (1 : ℝ) ^ 2) = 4 / 5 := by norm_num [σ₀]
    rw [hx₁0, hμ0_0, hμ1_0, hσ_val, ht_val] at h0
    have hval : γ₀ * ((1 / 5 : ℝ) * (1 / 2) + (4 / 5 : ℝ) * -1) +
          γ₁ * ((1 / 5 : ℝ) * (1 / 2) + (4 / 5 : ℝ) * 1) =
        (1 / 5 : ℝ) * (1 / 2) + (4 / 5 : ℝ) * (γ₁ - γ₀) := by
      calc γ₀ * ((1 / 5 : ℝ) * (1 / 2) + (4 / 5 : ℝ) * -1) +
            γ₁ * ((1 / 5 : ℝ) * (1 / 2) + (4 / 5 : ℝ) * 1)
          = (γ₀ + γ₁) * ((1 / 5 : ℝ) * (1 / 2)) + (4 / 5 : ℝ) * (γ₁ - γ₀) := by ring
        _ = (1 / 5 : ℝ) * (1 / 2) + (4 / 5 : ℝ) * (γ₁ - γ₀) := by rw [hsum_γ, one_mul]
    rw [hval] at h0
    have hhalf : γ₁ - γ₀ = 1 / 2 := by linarith
    exact hc_ne (hsum_coord.trans hhalf)

/-! ### 2. Discrepancy 1 Counterexample & Sharp Repair (`thm:euler-prox`) -/

/-- Counterexample to the unguarded converse of the proximal-Euler equivalence on a nonconvex
1D Gaussian-mixture potential: for equal weights `w = (1 / 2, 1 / 2)`, component means
`μ 0 = -2`, `μ 1 = 2`, initial scale `σ₀ = 1`, base point `x = 0`, step size `η = 1`, and
candidate `yStar = 0`:
1. `yStar` satisfies the Euler stationarity equation
   `yStar = x - η • gradient (continuationObj w μ σ₀ 0) yStar`,
2. `proxSubproblem (continuationObj w μ σ₀ 0) η x (EuclideanSpace.single 0 1) <`
   `proxSubproblem (continuationObj w μ σ₀ 0) η x yStar`,
3. Hence `yStar` is not a global minimizer of `proxSubproblem (continuationObj w μ σ₀ 0) η x`. -/
theorem exists_gaussianMixture_prox_stationarity_not_min :
    ∃ (w : Fin 2 → ℝ) (μ : Fin 2 → EuclideanSpace ℝ (Fin 1)) (σ₀ : ℝ)
      (x yStar : EuclideanSpace ℝ (Fin 1)) (η : ℝ),
      (∀ i, 0 ≤ w i) ∧
      (∑ i, w i = 1) ∧
      0 < σ₀ ∧
      0 < η ∧
      yStar = x - η • gradient (continuationObj w μ σ₀ 0) yStar ∧
      proxSubproblem (continuationObj w μ σ₀ 0) η x (EuclideanSpace.single 0 1) <
        proxSubproblem (continuationObj w μ σ₀ 0) η x yStar ∧
      ¬ IsMinOn (proxSubproblem (continuationObj w μ σ₀ 0) η x) Set.univ yStar := by
  let E := EuclideanSpace ℝ (Fin 1)
  let e₀ : E := EuclideanSpace.single 0 1
  let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let μ : Fin 2 → E := fun i ↦ if i = 0 then (-2 : ℝ) • e₀ else (2 : ℝ) • e₀
  let σ₀ : ℝ := 1
  let x : E := 0
  let yStar : E := 0
  let η : ℝ := 1
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  have hw0 : w 0 = 1 / 2 := rfl
  have hw_nonneg : ∀ i, 0 ≤ w i := fun _ ↦ by norm_num [w]
  have hw_sum : ∑ i : Fin 2, w i = 1 := by simp [w]
  have hσ₀ : 0 < σ₀ := by norm_num [σ₀]
  have hη : 0 < η := by norm_num [η]
  have hμ_neg : μ 1 = -μ 0 := by simp [μ]
  have hμ0_0 : (μ 0) 0 = -2 := by
    change (-2 : ℝ) * e₀ 0 = -2
    rw [he₀0]
    ring
  have hμ1_0 : (μ 1) 0 = 2 := by
    change (2 : ℝ) * e₀ 0 = 2
    rw [he₀0]
    ring
  have hstat : yStar = x - η • gradient (continuationObj w μ σ₀ 0) yStar := by
    have hgrad : gradient (continuationObj w μ σ₀ 0) 0 = 0 := by
      rw [gradient_continuationObj_eq w μ hσ₀ hw_nonneg hw_sum 0 0,
        sum_posteriorWeight_smul_eq_zero_of_neg μ hμ_neg (σ₀ ^ 2 + 0 ^ 2), sub_zero, smul_zero]
    simp [x, yStar, η, hgrad]
  have hlt : proxSubproblem (continuationObj w μ σ₀ 0) η x (EuclideanSpace.single 0 1) <
      proxSubproblem (continuationObj w μ σ₀ 0) η x yStar := by
    let y₁ : E := EuclideanSpace.single 0 1
    have hy₁0 : y₁ 0 = 1 := by simp [y₁]
    rw [proxSubproblem_apply, proxSubproblem_apply,
      continuationObj_zero w μ hσ₀ hw_nonneg hw_sum y₁,
      continuationObj_zero w μ hσ₀ hw_nonneg hw_sum yStar]
    have hyStar_norm : ‖yStar - x‖ ^ 2 = 0 := by simp [yStar, x]
    have hy₁_norm : ‖y₁ - x‖ ^ 2 = 1 := by
      rw [sub_zero, euclidean1_norm_sq_eq, hy₁0]
      norm_num
    have hn00 : ‖(0 : E) - μ 0‖ ^ 2 = 4 := by
      rw [euclidean1_sub_norm_sq]
      change (0 - (μ 0) 0) ^ 2 = 4
      rw [hμ0_0]
      norm_num
    have hn01 : ‖(0 : E) - μ 1‖ ^ 2 = 4 := by
      rw [euclidean1_sub_norm_sq]
      change (0 - (μ 1) 0) ^ 2 = 4
      rw [hμ1_0]
      norm_num
    have hn10 : ‖y₁ - μ 0‖ ^ 2 = 9 := by
      rw [euclidean1_sub_norm_sq, hy₁0, hμ0_0]
      norm_num
    have hn11 : ‖y₁ - μ 1‖ ^ 2 = 1 := by
      rw [euclidean1_sub_norm_sq, hy₁0, hμ1_0]
      norm_num
    let c : ℝ := (2 * Real.pi * σ₀ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2)
    have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
    have hc_eq : c = (2 * Real.pi * 1) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
      simp [c, σ₀]
    have hbase_pos : 0 < c * Real.exp (-5 / 2) := mul_pos hc (Real.exp_pos _)
    have hd0 : gaussianMixtureDensity w μ (σ₀ ^ 2) yStar =
        (c * Real.exp (-5 / 2)) * Real.exp (1 / 2) := by
      change gaussianMixtureDensity w μ (σ₀ ^ 2) 0 = _
      rw [gaussianMixtureDensity_apply, Fin.sum_univ_two, isoGaussianDensity_apply,
        isoGaussianDensity_apply, hn00, hn01, hw0]
      have hexp : Real.exp (-2) = Real.exp (-5 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]
        norm_num
      have hσ1 : σ₀ ^ 2 = 1 := by simp [σ₀]
      rw [hσ1, ← hc_eq]
      calc (1 / 2 : ℝ) * (c * Real.exp (-4 / (2 * 1))) +
            (1 / 2 : ℝ) * (c * Real.exp (-4 / (2 * 1)))
          = c * Real.exp (-2) := by norm_num; ring
        _ = (c * Real.exp (-5 / 2)) * Real.exp (1 / 2) := by rw [hexp]; ring
    have hd1 : gaussianMixtureDensity w μ (σ₀ ^ 2) y₁ =
        (c * Real.exp (-5 / 2)) * Real.cosh 2 := by
      rw [gaussianMixtureDensity_apply, Fin.sum_univ_two, isoGaussianDensity_apply,
        isoGaussianDensity_apply, hn10, hn11, hw0]
      have hσ1 : σ₀ ^ 2 = 1 := by simp [σ₀]
      rw [hσ1, ← hc_eq, Real.cosh_eq]
      have hexp1 : Real.exp (-5 / 2) * Real.exp 2 = Real.exp (-1 / 2) := by
        rw [← Real.exp_add]
        norm_num
      have hexp2 : Real.exp (-5 / 2) * Real.exp (-2) = Real.exp (-9 / 2) := by
        rw [← Real.exp_add]
        norm_num
      calc (1 / 2 : ℝ) * (c * Real.exp (-9 / (2 * 1))) +
            (1 / 2 : ℝ) * (c * Real.exp (-1 / (2 * 1)))
          = c * ((1 / 2 : ℝ) * Real.exp (-1 / 2) + (1 / 2 : ℝ) * Real.exp (-9 / 2)) := by
            norm_num; ring
        _ = (c * Real.exp (-5 / 2)) * ((Real.exp 2 + Real.exp (-2)) / 2) := by
            rw [← hexp1, ← hexp2]; ring
    have hcosh : Real.exp 1 < Real.cosh 2 := by
      have hsum : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (Nat.factorial i : ℝ) ≤ Real.exp 1 :=
        Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
      have hsum_val :
          ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (Nat.factorial i : ℝ) = 8 / 3 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      have hexp_ge : (8 / 3 : ℝ) ≤ Real.exp 1 := hsum_val ▸ hsum
      have hexp2_ge : (64 / 9 : ℝ) ≤ Real.exp 2 := by
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]
          norm_num
        rw [h2]
        nlinarith
      have hexp1_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-2)]
    have hlog_cosh : 1 < Real.log (Real.cosh 2) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hcosh
    rw [hyStar_norm, hy₁_norm, hd0, hd1,
      Real.log_mul hbase_pos.ne' (Real.exp_pos _).ne',
      Real.log_mul hbase_pos.ne' (Real.cosh_pos 2).ne',
      Real.log_exp]
    have hη1 : η = 1 := rfl
    rw [hη1]
    linarith
  refine ⟨w, μ, σ₀, x, yStar, η, hw_nonneg, hw_sum, hσ₀, hη, hstat, hlt, fun hmin ↦ ?_⟩
  exact absurd (hmin (Set.mem_univ (EuclideanSpace.single 0 1))) (not_le_of_gt hlt)

/-- Convexity of the proximal subproblem `proxSubproblem (continuationObj w μ σ₀ t) η x` when
all component means lie in a ball of radius `R` around `m`, `0 < η`, and either `R = 0` or
`η ≤ (σ₀ ^ 2 + t ^ 2) ^ 2 / R ^ 2`. -/
theorem convexOn_proxSubproblem_continuationObj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ} (w : Fin K → ℝ)
    (μ : Fin K → E) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) {m : E} {R : ℝ} (hR : ∀ i, ‖μ i - m‖ ≤ R)
    (t : ℝ) {η : ℝ} (hη : 0 < η)
    (hη_le : R = 0 ∨ η ≤ (σ₀ ^ 2 + t ^ 2) ^ 2 / R ^ 2) (x : E) :
    ConvexOn ℝ Set.univ (proxSubproblem (continuationObj w μ σ₀ t) η x) := by
  set v : ℝ := σ₀ ^ 2 + t ^ 2
  have hv : 0 < v := by positivity
  have hRη : R ^ 2 * η ≤ v ^ 2 := by
    rcases hη_le with rfl | hle
    · rw [zero_pow two_ne_zero, zero_mul]
      positivity
    · by_cases hR0 : R = 0
      · subst hR0
        rw [zero_pow two_ne_zero, zero_mul]
        positivity
      · have hR2 : 0 < R ^ 2 := sq_pos_of_ne_zero hR0
        have hmul := (le_div_iff₀ hR2).mp hle
        linarith
  let f : E → ℝ := continuationObj w μ σ₀ t
  let g : E → ℝ := proxSubproblem f η x
  let H : E → E →L[ℝ] E := fun y ↦
    ((1 / v) • ContinuousLinearMap.id ℝ E - (1 / v ^ 2) • posteriorCovCLM w μ v y) +
      (1 / η) • ContinuousLinearMap.id ℝ E
  have hg_grad : ∀ y : E, HasGradientAt g (gradient f y + (1 / η) • (y - x)) y := by
    intro y
    have hf' := hasGradientAt_continuationObj w μ hσ₀ hw_nonneg hw_sum t y
    have hq := hasGradientAt_proxSubproblem (x := x) hf' hη.ne'
    rwa [← hf'.gradient] at hq
  have hg_diff : ∀ y ∈ (Set.univ : Set E), DifferentiableAt ℝ g y := fun y _ ↦
    (hg_grad y).differentiableAt
  have hg_hess : ∀ y ∈ (Set.univ : Set E), HasFDerivAt (gradient g) (H y) y := by
    intro y _
    have hgrad_eq : gradient g = fun z ↦ gradient f z + (1 / η) • (z - x) :=
      funext fun z ↦ (hg_grad z).gradient
    rw [hgrad_eq]
    have hf_hess := hasFDerivAt_gradient_continuationObj w μ hσ₀ hw_nonneg hw_sum t y
    have hquad_hess : HasFDerivAt (fun z : E ↦ (1 / η) • (z - x))
        ((1 / η) • ContinuousLinearMap.id ℝ E) y :=
      ((hasFDerivAt_id y).sub_const x).const_smul (1 / η)
    exact hf_hess.add hquad_hess
  have hg_pos : ∀ y ∈ (Set.univ : Set E), ∀ u : E, 0 ≤ ⟪H y u, u⟫_ℝ := by
    intro y _ u
    rw [real_inner_comm]
    simp only [H, add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hcov := inner_posteriorCovCLM_le w μ hv hw_nonneg hw_sum hR y u
    have hcov_scaled : (1 / v ^ 2) * ⟪u, posteriorCovCLM w μ v y u⟫_ℝ ≤
        (1 / v ^ 2) * (R ^ 2 * ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcov (by positivity)
    have hcoeff_eq : 1 / v - R ^ 2 / v ^ 2 + 1 / η =
        (v * η + (v ^ 2 - R ^ 2 * η)) / (v ^ 2 * η) := by
      field_simp
      ring
    have hdiff_nonneg : 0 ≤ v ^ 2 - R ^ 2 * η := sub_nonneg.mpr hRη
    have hcoeff_nonneg : 0 ≤ (1 / v - R ^ 2 / v ^ 2 + 1 / η) * ‖u‖ ^ 2 := by
      rw [hcoeff_eq]
      positivity
    have hexpand : (1 / v - R ^ 2 / v ^ 2 + 1 / η) * ‖u‖ ^ 2 =
        (1 / v) * ‖u‖ ^ 2 - (1 / v ^ 2) * (R ^ 2 * ‖u‖ ^ 2) + (1 / η) * ‖u‖ ^ 2 := by
      ring
    linarith
  exact TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ hg_diff hg_hess hg_pos

/-- Sharp repair for the proximal-Euler equivalence on Gaussian-mixture continuation objectives:
when all component means lie in a ball of radius `R` around `m`, `0 < η`, and either `R = 0` or
`η ≤ (σ₀ ^ 2 + t ^ 2) ^ 2 / R ^ 2`, global optimality in `proxSubproblem` is equivalent to the
Euler stationarity equation `yStar = x - η • gradient (continuationObj w μ σ₀ t) yStar`. -/
theorem isMinOn_proxSubproblem_continuationObj_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ} (w : Fin K → ℝ)
    (μ : Fin K → E) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) {m : E} {R : ℝ} (hR : ∀ i, ‖μ i - m‖ ≤ R)
    (t : ℝ) {η : ℝ} (hη : 0 < η)
    (hη_le : R = 0 ∨ η ≤ (σ₀ ^ 2 + t ^ 2) ^ 2 / R ^ 2) (x yStar : E) :
    IsMinOn (proxSubproblem (continuationObj w μ σ₀ t) η x) Set.univ yStar ↔
      yStar = x - η • gradient (continuationObj w μ σ₀ t) yStar :=
  isMinOn_proxSubproblem_iff_of_convexOn
    (convexOn_proxSubproblem_continuationObj w μ hσ₀ hw_nonneg hw_sum hR t hη hη_le x)
    (hasGradientAt_continuationObj w μ hσ₀ hw_nonneg hw_sum t yStar).differentiableAt hη.ne'

/-! ### 3. Discrepancy 2 Counterexample & Sharp Repair (Appendix A.1 Theorem 1 Proof) -/

/-- Counterexample showing that at finite noise time `T = 1` on a bimodal 1D Gaussian mixture:
1. The convolved mixture density `gaussianMixtureDensity w μ (σ₀ ^ 2 + T ^ 2) 0` is strictly
   different from the single isotropic Gaussian `isoGaussianDensity E μBar (σ₀ ^ 2 + T ^ 2) 0`
   at the mixture mean `μBar`,
2. `continuationObj w μ σ₀ T 0 ≠ -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + T ^ 2) 0)`,
   differing by the additive log-variance constant `(1 / 2) * Real.log 2 ≠ 0`. -/
theorem exists_finite_time_mixture_ne_single_gaussian :
    ∃ (w : Fin 2 → ℝ) (μ : Fin 2 → EuclideanSpace ℝ (Fin 1)) (σ₀ T : ℝ),
      (∀ i, 0 ≤ w i) ∧
      (∑ i, w i = 1) ∧
      0 < σ₀ ∧
      0 < T ∧
      let μBar : EuclideanSpace ℝ (Fin 1) := ∑ i, w i • μ i
      gaussianMixtureDensity w μ (σ₀ ^ 2 + T ^ 2) 0 ≠
        isoGaussianDensity (EuclideanSpace ℝ (Fin 1)) μBar (σ₀ ^ 2 + T ^ 2) 0 ∧
      continuationObj w μ σ₀ T 0 ≠
        -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + T ^ 2) 0) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let e₀ : E := EuclideanSpace.single 0 1
  let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let μ : Fin 2 → E := fun i ↦ if i = 0 then -e₀ else e₀
  let σ₀ : ℝ := 1
  let T : ℝ := 1
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  have hw0 : w 0 = 1 / 2 := rfl
  have hw_nonneg : ∀ i, 0 ≤ w i := fun _ ↦ by norm_num [w]
  have hw_sum : ∑ i : Fin 2, w i = 1 := by simp [w]
  have hσ₀ : 0 < σ₀ := by norm_num [σ₀]
  have hT : 0 < T := by norm_num [T]
  have hμ0_0 : (μ 0) 0 = -1 := by
    change -(e₀ 0) = -1
    rw [he₀0]
  have hμ1_0 : (μ 1) 0 = 1 := he₀0
  refine ⟨w, μ, σ₀, T, hw_nonneg, hw_sum, hσ₀, hT, ?_⟩
  dsimp only
  have hμBar : (∑ i : Fin 2, w i • μ i) = 0 := by
    rw [Fin.sum_univ_two, hw0]
    simp [μ]
  have hne_density : gaussianMixtureDensity w μ (σ₀ ^ 2 + T ^ 2) 0 ≠
      isoGaussianDensity E (∑ i : Fin 2, w i • μ i) (σ₀ ^ 2 + T ^ 2) 0 := by
    rw [hμBar]
    let c : ℝ := (2 * Real.pi * (σ₀ ^ 2 + T ^ 2)) ^ (-(Module.finrank ℝ E : ℝ) / 2)
    have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
    have hvar : σ₀ ^ 2 + T ^ 2 = 2 := by norm_num [σ₀, T]
    have hc_eq : c = (2 * Real.pi * 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
      dsimp [c]
      rw [hvar]
    have hn0 : ‖(0 : E) - μ 0‖ ^ 2 = 1 := by
      rw [euclidean1_sub_norm_sq]
      change (0 - (μ 0) 0) ^ 2 = 1
      rw [hμ0_0]
      norm_num
    have hn1 : ‖(0 : E) - μ 1‖ ^ 2 = 1 := by
      rw [euclidean1_sub_norm_sq]
      change (0 - (μ 1) 0) ^ 2 = 1
      rw [hμ1_0]
      norm_num
    have hmix : gaussianMixtureDensity w μ (σ₀ ^ 2 + T ^ 2) 0 = c * Real.exp (-1 / 4) := by
      rw [gaussianMixtureDensity_apply, Fin.sum_univ_two, isoGaussianDensity_apply,
        isoGaussianDensity_apply, hn0, hn1, hw0, hvar, ← hc_eq]
      norm_num
      ring
    have hiso : isoGaussianDensity E 0 (σ₀ ^ 2 + T ^ 2) 0 = c := by
      rw [isoGaussianDensity_apply]
      simp [c]
    have hexp_lt : Real.exp (-1 / 4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hlt : gaussianMixtureDensity w μ (σ₀ ^ 2 + T ^ 2) 0 <
        isoGaussianDensity E 0 (σ₀ ^ 2 + T ^ 2) 0 := by
      rw [hmix, hiso]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hexp_lt hc
    exact hlt.ne
  have hne_obj : continuationObj w μ σ₀ T 0 ≠
      -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + T ^ 2) 0) := by
    have hbridge := neg_log_gaussianMixtureDensity_eq_continuationObj_add
      w μ hσ₀ hw_nonneg hw_sum T (0 : E)
    have hdim : (Module.finrank ℝ E : ℝ) = 1 := by simp [E]
    have hratio : σ₀ ^ 2 / (σ₀ ^ 2 + T ^ 2) = 2⁻¹ := by norm_num [σ₀, T]
    rw [hdim, hratio, Real.log_inv] at hbridge
    have hsub : (1 : ℝ) / 2 * -Real.log 2 = -(1 / 2 * Real.log 2) := by ring
    rw [hsub, sub_neg_eq_add] at hbridge
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hne_half : (1 / 2 : ℝ) * Real.log 2 ≠ 0 := mul_ne_zero (by norm_num) hlog2.ne'
    intro heq
    rw [heq] at hbridge
    have hzero : (1 / 2 : ℝ) * Real.log 2 = 0 := by linarith
    exact hne_half hzero
  exact ⟨hne_density, hne_obj⟩

/-- Sharp repair for the finite-time bridge and large-`T` asymptotics of Gaussian-mixture
continuation: for all `t` and `x`, `-Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2) x)`
equals `continuationObj w μ σ₀ t x` minus the `x`-independent dimension-scaled log-variance
constant, while `(σ₀ ^ 2 + T ^ 2) * (continuationObj w μ σ₀ T x - continuationObj w μ σ₀ T μBar)`
converges to `(1 / 2) * ‖x - μBar‖ ^ 2` as `T → ∞`. -/
theorem continuationObj_exact_bridge_and_asymptotic_repair {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ} (w : Fin K → ℝ)
    (μ : Fin K → E) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) :
    (∀ t x, -Real.log (gaussianMixtureDensity w μ (σ₀ ^ 2 + t ^ 2) x) =
      continuationObj w μ σ₀ t x -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (σ₀ ^ 2 / (σ₀ ^ 2 + t ^ 2))) ∧
    (∀ x, Tendsto (fun T : ℝ ↦
      (σ₀ ^ 2 + T ^ 2) * (continuationObj w μ σ₀ T x -
        continuationObj w μ σ₀ T (∑ i : Fin K, w i • μ i)))
      atTop (𝓝 ((1 / 2 : ℝ) * ‖x - ∑ i : Fin K, w i • μ i‖ ^ 2))) :=
  ⟨fun t x ↦ neg_log_gaussianMixtureDensity_eq_continuationObj_add w μ hσ₀ hw_nonneg hw_sum t x,
   fun x ↦ tendsto_rescaled_continuationObj_sub_atTop w μ hσ₀ hw_nonneg hw_sum x⟩

/-! ### 4. Discrepancy 3 Counterexample & Sharp Repair (Appendix A.2 Spectral Norm) -/

/-- Counterexample showing that for an indefinite symmetric Hessian `H = scoreNormHessian v 0`,
the operator norm `‖H‖` can strictly exceed the maximum eigenvalue of `H`: for
`v x = (1 + x₀ ^ 2 - 2 x₁ ^ 2) • e₀` on `EuclideanSpace ℝ (Fin 2)`, `H` is symmetric with
eigenvectors `e₀` (eigenvalue `2`) and `e₁` (eigenvalue `-4`), so `‖H‖ = 4` whereas every
eigenvalue `hH.eigenvalues rfl i` satisfies `hH.eigenvalues rfl i ≤ 2 < ‖H‖`. -/
theorem exists_score_hessian_opNorm_gt_max_eigenvalue :
    ∃ (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (hH : (scoreNormHessian v 0 :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric),
      scoreNormHessian v 0 (EuclideanSpace.single 0 1) =
        (2 : ℝ) • EuclideanSpace.single 0 1 ∧
      scoreNormHessian v 0 (EuclideanSpace.single 1 1) =
        (-4 : ℝ) • EuclideanSpace.single 1 1 ∧
      ‖scoreNormHessian v 0‖ = 4 ∧
      ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))),
        hH.eigenvalues rfl i ≤ 2 ∧ hH.eigenvalues rfl i < ‖scoreNormHessian v 0‖ := by
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  have he₀1 : e₀ 1 = 0 := by simp [e₀]
  have he₁0 : e₁ 0 = 0 := by simp [e₁]
  have he₁1 : e₁ 1 = 1 := by simp [e₁]
  let v : E → E := fun x ↦ (1 + (x 0) ^ 2 - 2 * (x 1) ^ 2) • e₀
  let H₀Lin : E →ₗ[ℝ] E :=
    { toFun := fun x ↦ (2 * x 0) • e₀ + (-4 * x 1) • e₁
      map_add' := fun x y ↦ by
        rw [euclidean2_eq_iff]
        change 2 * (x 0 + y 0) * e₀ 0 + -4 * (x 1 + y 1) * e₁ 0 =
            2 * x 0 * e₀ 0 + -4 * x 1 * e₁ 0 + (2 * y 0 * e₀ 0 + -4 * y 1 * e₁ 0) ∧
          2 * (x 0 + y 0) * e₀ 1 + -4 * (x 1 + y 1) * e₁ 1 =
            2 * x 0 * e₀ 1 + -4 * x 1 * e₁ 1 + (2 * y 0 * e₀ 1 + -4 * y 1 * e₁ 1)
        rw [he₀0, he₀1, he₁0, he₁1]
        constructor <;> ring
      map_smul' := fun r x ↦ by
        rw [euclidean2_eq_iff]
        change 2 * (r * x 0) * e₀ 0 + -4 * (r * x 1) * e₁ 0 =
            r * (2 * x 0 * e₀ 0 + -4 * x 1 * e₁ 0) ∧
          2 * (r * x 0) * e₀ 1 + -4 * (r * x 1) * e₁ 1 =
            r * (2 * x 0 * e₀ 1 + -4 * x 1 * e₁ 1)
        rw [he₀0, he₀1, he₁0, he₁1]
        constructor <;> ring }
  let H₀ : E →L[ℝ] E := H₀Lin.toContinuousLinearMap
  have hH₀_apply : ∀ x : E, H₀ x = (2 * x 0) • e₀ + (-4 * x 1) • e₁ := fun _ ↦ rfl
  have hH₀_0 : ∀ x : E, (H₀ x) 0 = 2 * x 0 := fun x ↦ by
    rw [hH₀_apply]
    change 2 * x 0 * e₀ 0 + -4 * x 1 * e₁ 0 = 2 * x 0
    rw [he₀0, he₁0]
    ring
  have hH₀_1 : ∀ x : E, (H₀ x) 1 = -4 * x 1 := fun x ↦ by
    rw [hH₀_apply]
    change 2 * x 0 * e₀ 1 + -4 * x 1 * e₁ 1 = -4 * x 1
    rw [he₀1, he₁1]
    ring
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg e₀), euclidean2_norm_sq_eq, he₀0, he₀1]
    norm_num
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg e₁), euclidean2_norm_sq_eq, he₁0, he₁1]
    norm_num
  let q : E → ℝ := fun x ↦ 1 + (x 0) ^ 2 - 2 * (x 1) ^ 2
  have h_eq : scoreNorm v =ᶠ[𝓝 (0 : E)] q := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with x hx
    rw [mem_ball_zero_iff] at hx
    have hx1_abs : |x 1| < 1 / 2 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x 1).trans_lt hx
    have hx1_sq : (x 1) ^ 2 < 1 / 4 := by
      have hsq : |x 1| ^ 2 < (1 / 2 : ℝ) ^ 2 :=
        sq_lt_sq' (by linarith [abs_nonneg (x 1)]) hx1_abs
      rw [sq_abs] at hsq
      linarith
    have hpos : 0 < 1 + (x 0) ^ 2 - 2 * (x 1) ^ 2 := by
      nlinarith [sq_nonneg (x 0)]
    rw [scoreNorm_apply]
    simp only [v, norm_smul, Real.norm_of_nonneg hpos.le, he₀_norm, mul_one, q]
  have hcoord_grad : ∀ (j : Fin 2) (x : E),
      HasGradientAt (fun y : E ↦ y j) (EuclideanSpace.single j (1 : ℝ)) x := by
    intro j x
    have hfun : (fun y : E ↦ y j) = fun y : E ↦ ⟪EuclideanSpace.single j (1 : ℝ), y⟫_ℝ := by
      ext y
      fin_cases j <;> (rw [euclidean2_inner_eq]; simp)
    rw [hfun, hasGradientAt_iff_hasFDerivAt]
    exact (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt
  have hq_grad : ∀ x : E, HasGradientAt q (H₀ x) x := by
    intro x
    have h0 : HasGradientAt (fun y : E ↦ (y 0) ^ 2) ((2 * x 0) • e₀) x := by
      have hd : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * x 0) (x 0) := by
        simpa using hasDerivAt_pow 2 (x 0)
      exact HasDerivAt.comp_hasGradientAt (g := fun y : E ↦ y 0) hd (hcoord_grad 0 x)
    have h1 : HasGradientAt (fun y : E ↦ (y 1) ^ 2) ((2 * x 1) • e₁) x := by
      have hd : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * x 1) (x 1) := by
        simpa using hasDerivAt_pow 2 (x 1)
      exact HasDerivAt.comp_hasGradientAt (g := fun y : E ↦ y 1) hd (hcoord_grad 1 x)
    have hadd : HasGradientAt (fun y : E ↦ 1 + (y 0) ^ 2) ((2 * x 0) • e₀) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hf := (hasFDerivAt_const (1 : ℝ) x).add h0.hasFDerivAt
      rw [zero_add] at hf
      exact hf
    have hcomb := hasGradientAt_sub' hadd (hasGradientAt_const_mul' h1 2)
    have hval : (2 * x 0) • e₀ - (2 : ℝ) • ((2 * x 1) • e₁) = H₀ x := by
      rw [euclidean2_eq_iff, hH₀_0, hH₀_1]
      change 2 * x 0 * e₀ 0 - 2 * (2 * x 1 * e₁ 0) = 2 * x 0 ∧
        2 * x 0 * e₀ 1 - 2 * (2 * x 1 * e₁ 1) = -4 * x 1
      rw [he₀0, he₀1, he₁0, he₁1]
      constructor <;> ring
    rw [hval] at hcomb
    exact hcomb
  have hgrad_q : gradient q = H₀ := funext fun x ↦ (hq_grad x).gradient
  have hgrad_v : HasFDerivAt (gradient (scoreNorm v)) H₀ 0 := by
    have hgrad_eq : gradient (scoreNorm v) =ᶠ[𝓝 (0 : E)] gradient q := h_eq.gradient
    rw [hgrad_q] at hgrad_eq
    exact H₀.hasFDerivAt.congr_of_eventuallyEq hgrad_eq
  have hH_eq : scoreNormHessian v 0 = H₀ := by
    rw [scoreNormHessian_def]
    exact Optimization.gradHessian_eq_of_hasFDerivAt hgrad_v
  have hH_sym : (scoreNormHessian v 0 : E →ₗ[ℝ] E).IsSymmetric := by
    rw [hH_eq]
    intro u w
    change ⟪H₀ u, w⟫_ℝ = ⟪u, H₀ w⟫_ℝ
    rw [euclidean2_inner_eq, euclidean2_inner_eq, hH₀_0, hH₀_1, hH₀_0, hH₀_1]
    ring
  have he₀_apply : scoreNormHessian v 0 e₀ = (2 : ℝ) • e₀ := by
    rw [hH_eq, euclidean2_eq_iff, hH₀_0, hH₀_1]
    change 2 * e₀ 0 = 2 * e₀ 0 ∧ -4 * e₀ 1 = 2 * e₀ 1
    rw [he₀0, he₀1]
    norm_num
  have he₁_apply : scoreNormHessian v 0 e₁ = (-4 : ℝ) • e₁ := by
    rw [hH_eq, euclidean2_eq_iff, hH₀_0, hH₀_1]
    change 2 * e₁ 0 = -4 * e₁ 0 ∧ -4 * e₁ 1 = -4 * e₁ 1
    rw [he₁0, he₁1]
    norm_num
  have hnorm : ‖scoreNormHessian v 0‖ = 4 := by
    rw [hH_eq]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound H₀ (by norm_num) fun x ↦ ?_
      have hsq : ‖H₀ x‖ ^ 2 ≤ (4 * ‖x‖) ^ 2 := by
        rw [euclidean2_norm_sq_eq, mul_pow, euclidean2_norm_sq_eq, hH₀_0, hH₀_1]
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact le_of_sq_le_sq hsq (by positivity)
    · calc (4 : ℝ)
          = ‖(-4 : ℝ) • e₁‖ := by
              rw [norm_smul, Real.norm_of_nonpos (by norm_num), he₁_norm]
              norm_num
        _ = ‖H₀ e₁‖ := by rw [← hH_eq, he₁_apply]
        _ ≤ ‖H₀‖ * ‖e₁‖ := H₀.le_opNorm e₁
        _ = ‖H₀‖ := by rw [he₁_norm, mul_one]
  refine ⟨v, hH_sym, he₀_apply, he₁_apply, hnorm, fun i ↦ ?_⟩
  let u : E := (hH_sym.eigenvectorBasis rfl) i
  have hu_norm : ‖u‖ = 1 := (hH_sym.eigenvectorBasis rfl).norm_eq_one i
  have hHu : scoreNormHessian v 0 u = hH_sym.eigenvalues rfl i • u :=
    hH_sym.apply_eigenvectorBasis rfl i
  have heig_eq : ⟪scoreNormHessian v 0 u, u⟫_ℝ = hH_sym.eigenvalues rfl i := by
    rw [hHu, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]
    ring
  have hray : ⟪scoreNormHessian v 0 u, u⟫_ℝ ≤ 2 * ‖u‖ ^ 2 := by
    rw [hH_eq, euclidean2_inner_eq, euclidean2_norm_sq_eq, hH₀_0, hH₀_1]
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hu_sq : ‖u‖ ^ 2 = 1 := by
    rw [hu_norm]
    norm_num
  have hle2 : hH_sym.eigenvalues rfl i ≤ 2 := by linarith
  exact ⟨hle2, by linarith⟩

/-- Sharp spectral-norm repair for symmetric operators on finite-dimensional nontrivial real inner
product spaces: `‖H‖` equals `⨆ i, |hH.eigenvalues rfl i|` in general, and equals the largest
eigenvalue `hH.eigenvalues rfl ⟨0, Module.finrank_pos⟩` when `H` is positive semidefinite. -/
theorem symmetric_opNorm_spectral_repair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) :
    (‖H‖ = ⨆ i : Fin (Module.finrank ℝ E), |hH.eigenvalues rfl i|) ∧
      ((H : E →ₗ[ℝ] E).IsPositive →
        ‖H‖ = hH.eigenvalues rfl ⟨0, Module.finrank_pos⟩) :=
  ⟨opNorm_eq_iSup_abs_eigenvalues hH, fun hpos ↦ opNorm_eq_largest_eigenvalue_of_isPositive hpos⟩

/-- Specialization of `symmetric_opNorm_spectral_repair` to `scoreNormHessian v x` when `v` is
differentiable near `x` and `v x ≠ 0`. -/
theorem scoreNormHessian_opNorm_spectral_repair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {v : E → E} {x : E} (hv : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y) (hvx : v x ≠ 0) :
    let hH := isSymmetric_scoreNormHessian_of_eventually hv hvx
    (‖scoreNormHessian v x‖ = ⨆ i : Fin (Module.finrank ℝ E), |hH.eigenvalues rfl i|) ∧
      (((scoreNormHessian v x : E →ₗ[ℝ] E).IsPositive) →
        ‖scoreNormHessian v x‖ = hH.eigenvalues rfl ⟨0, Module.finrank_pos⟩) :=
  symmetric_opNorm_spectral_repair (isSymmetric_scoreNormHessian_of_eventually hv hvx)

end Papers.arxiv_2507_12201

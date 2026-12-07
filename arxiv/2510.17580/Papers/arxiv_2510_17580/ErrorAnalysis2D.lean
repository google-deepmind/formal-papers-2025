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

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 2D Near-Boundary Truncation Error Analysis and Analytical Test Cases

Formalizes Section 3.2 and the analytical test-case identities of Section 4 of
`arXiv:2510.17580v2` (*Numerical Error Analysis of the Poisson Equation under RHS Inaccuracies in
Particle-in-Cell Simulations*, Kai Zhang, Tao Xiao, Weizong Wang, and Bijiao He), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_17580.embeddedLaplacian2D_interior_eq`: reduction of the 2D embedded
  discretization at `θx = θy = 1` to the standard five-point Laplacian for both boundary schemes.
- `Papers.arxiv_2510_17580.truncationError2D_interior_asymptotic`: second-order interior 2D
  truncation error expansion `-(1/12)(φ_xxxx + φ_yyyy) Δ² + O(Δ⁴)` (Eq. (25)).
- `Papers.arxiv_2510_17580.truncationError2D_linear_asymptotic` and
  `Papers.arxiv_2510_17580.truncationError2D_quadratic_asymptotic`: near-boundary 2D truncation
  error asymptotics without RHS inaccuracies.
- `Papers.arxiv_2510_17580.truncationError2D_linear_rhs_asymptotic` and
  `Papers.arxiv_2510_17580.truncationError2D_quadratic_rhs_asymptotic`: near-boundary 2D
  truncation error asymptotics under inaccurate RHS ratio `δ`.
- `Papers.arxiv_2510_17580.one_sub_planarLineRhsRatio2D_gt_quarter`,
  `Papers.arxiv_2510_17580.linear2DRhs_dominates_quadratic2DRhs_x`,
  `Papers.arxiv_2510_17580.linear2DRhs_dominates_quadratic2DRhs_y`, and
  `Papers.arxiv_2510_17580.linear2DRhs_dominates_quadratic2DRhs_sum`: strict lower bound
  `1 - δ̄(θx, θy) > (1 - θx) / 4` and uniform dominance of the RHS-affected linear scheme over
  the RHS-affected quadratic scheme across `(0, 1)²` (Figure 8).
- `Papers.arxiv_2510_17580.linear2DRhs_improves_sum_on_Ioc` and
  `Papers.arxiv_2510_17580.linear2DRhs_degrades_near_one`: improvement of the RHS-affected
  linear scheme away from `(1, 1)` and existence of the narrow degradation band near `(1, 1)`
  (Figure 7).
- `Papers.arxiv_2510_17580.testSolution1D_poisson_eq`,
  `Papers.arxiv_2510_17580.testSolution2D_poisson_eq`,
  `Papers.arxiv_2510_17580.testSolution3D_poisson_eq`, and
  `Papers.arxiv_2510_17580.embeddedLaplacian2D_quadratic_exact_on_sq`: exact Laplacian
  identities for the 1D, 2D, and 3D analytical benchmarks and zero truncation error of the
  quadratic scheme on `φ(x, y) = x² + y²` (Section 4).

## Source correspondence

- `KaiZhang_MainTEXT.tex`, Section 3.2 (Eqs. (24)–(29), `\label{eqn:tau_linear}` through
  `\label{eqn:tau_quad_RHS}`, Figure 7 `\label{fig:linear_2D_tau_comparison}`, and Figure 8
  `\label{fig:LvsQ_2D_tau_comparison}`).
- `KaiZhang_MainTEXT.tex`, Section 4 (`\label{sec:test case}`, items 1–3, and Section 4.2.2,
  Table 3 `\label{tab:2D rhs effect uniform}`).
-/

public section

namespace Papers.arxiv_2510_17580

open MeasureTheory Set Filter Asymptotics
open scoped Topology

/-! ### Section 3.2: 2D Embedded Stencil Reduction and Truncation Error Asymptotics -/

section TruncationError2D

private lemma slice_x_contDiff {n : ℕ} {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ n φ) (y0 : ℝ) :
    ContDiff ℝ n (fun x ↦ φ (x, y0)) :=
  hφ.comp (contDiff_id.prodMk contDiff_const)

private lemma slice_y_contDiff {n : ℕ} {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ n φ) (x0 : ℝ) :
    ContDiff ℝ n (fun y ↦ φ (x0, y)) :=
  hφ.comp (contDiff_const.prodMk contDiff_id)

private lemma isBigO_pow_of_le {m k : ℕ} (hmk : m ≤ k) :
    (fun Δ : ℝ ↦ Δ ^ k) =O[𝓝[≠] 0] (fun Δ : ℝ ↦ Δ ^ m) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  have hmem : Metric.ball (0 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)
  filter_upwards [hmem] with Δ hΔ
  rw [Metric.mem_ball, dist_zero_right] at hΔ
  simp only [Real.norm_eq_abs, abs_pow, one_mul]
  exact pow_le_pow_of_le_one (abs_nonneg Δ) hΔ.le hmk

private lemma taylor_step_lt_isBigO {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f) (x0 c : ℝ) :
    (fun (Δ : ℝ) ↦
      f (x0 + c * Δ) -
        ∑ k ∈ Finset.range n,
          ((Nat.factorial k : ℝ)⁻¹ * (c * Δ) ^ k) * iteratedDeriv k f x0) =O[𝓝[≠] 0]
      (fun Δ ↦ Δ ^ n) := by
  have htend : Tendsto (fun (Δ : ℝ) ↦ x0 + c * Δ) (𝓝[≠] 0) (𝓝 x0) := by
    have hcont : Continuous (fun (Δ : ℝ) ↦ x0 + c * Δ) := by fun_prop
    have h0 : x0 + c * (0 : ℝ) = x0 := by ring
    conv_rhs => rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlittle :
      (fun (Δ : ℝ) ↦ f (x0 + c * Δ) - taylorWithinEval f n univ x0 (x0 + c * Δ)) =o[𝓝[≠] 0]
        (fun Δ ↦ ((x0 + c * Δ) - x0) ^ n) :=
    (taylor_isLittleO_univ hf).comp_tendsto htend
  have hrew :
      (fun (Δ : ℝ) ↦ f (x0 + c * Δ) - taylorWithinEval f n univ x0 (x0 + c * Δ)) =
        (fun (Δ : ℝ) ↦
          f (x0 + c * Δ) -
            ∑ k ∈ Finset.range (n + 1),
              ((Nat.factorial k : ℝ)⁻¹ * (c * Δ) ^ k) * iteratedDeriv k f x0) := by
    ext Δ
    simp [taylor_within_apply, iteratedDerivWithin_univ]
  rw [hrew] at hlittle
  have hpow : (fun (Δ : ℝ) ↦ ((x0 + c * Δ) - x0) ^ n) =O[𝓝[≠] 0] (fun Δ ↦ Δ ^ n) := by
    have hsimp : (fun (Δ : ℝ) ↦ ((x0 + c * Δ) - x0) ^ n) = (fun (Δ : ℝ) ↦ c ^ n * Δ ^ n) := by
      ext Δ
      ring
    rw [hsimp]
    exact (isBigO_refl (fun (Δ : ℝ) ↦ Δ ^ n) (𝓝[≠] 0)).const_mul_left (c ^ n)
  have hfull :
      (fun (Δ : ℝ) ↦
        f (x0 + c * Δ) -
          ∑ k ∈ Finset.range (n + 1),
            ((Nat.factorial k : ℝ)⁻¹ * (c * Δ) ^ k) * iteratedDeriv k f x0) =O[𝓝[≠] 0]
        (fun Δ ↦ Δ ^ n) :=
    (hlittle.trans_isBigO hpow).isBigO
  have htop :
      (fun (Δ : ℝ) ↦
        ((Nat.factorial n : ℝ)⁻¹ * (c * Δ) ^ n) * iteratedDeriv n f x0) =O[𝓝[≠] 0]
        (fun Δ ↦ Δ ^ n) := by
    have hsimp :
        (fun (Δ : ℝ) ↦ ((Nat.factorial n : ℝ)⁻¹ * (c * Δ) ^ n) * iteratedDeriv n f x0) =
          (fun (Δ : ℝ) ↦ ((Nat.factorial n : ℝ)⁻¹ * c ^ n * iteratedDeriv n f x0) * Δ ^ n) := by
      ext Δ
      ring
    rw [hsimp]
    exact (isBigO_refl (fun (Δ : ℝ) ↦ Δ ^ n) (𝓝[≠] 0)).const_mul_left _
  have hsum := hfull.add htop
  have hsplit :
      (fun (Δ : ℝ) ↦
        f (x0 + c * Δ) -
          ∑ k ∈ Finset.range n,
            ((Nat.factorial k : ℝ)⁻¹ * (c * Δ) ^ k) * iteratedDeriv k f x0) =
        (fun (Δ : ℝ) ↦
          (f (x0 + c * Δ) -
              ∑ k ∈ Finset.range (n + 1),
                ((Nat.factorial k : ℝ)⁻¹ * (c * Δ) ^ k) * iteratedDeriv k f x0) +
            ((Nat.factorial n : ℝ)⁻¹ * (c * Δ) ^ n) * iteratedDeriv n f x0) := by
    ext Δ
    rw [Finset.sum_range_succ]
    ring
  rw [hsplit]
  exact hsum

private lemma div_sq_isBigO_of_isBigO {g : ℝ → ℝ} {k : ℕ}
    (hg : g =O[𝓝[≠] 0] (fun Δ ↦ Δ ^ (k + 2))) :
    (fun (Δ : ℝ) ↦ g Δ / Δ ^ 2) =O[𝓝[≠] 0] (fun Δ ↦ Δ ^ k) := by
  have hmul :
      (fun (Δ : ℝ) ↦ g Δ * (Δ ^ 2)⁻¹) =O[𝓝[≠] 0] (fun Δ ↦ Δ ^ (k + 2) * (Δ ^ 2)⁻¹) :=
    hg.mul (isBigO_refl (fun (Δ : ℝ) ↦ (Δ ^ 2)⁻¹) (𝓝[≠] 0))
  have hcongr :
      (fun (Δ : ℝ) ↦ Δ ^ (k + 2) * (Δ ^ 2)⁻¹) =ᶠ[𝓝[≠] 0] (fun (Δ : ℝ) ↦ Δ ^ k) := by
    filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : Δ ≠ 0)
    have hΔ2 : Δ ^ 2 ≠ 0 := pow_ne_zero 2 hΔ
    rw [pow_add, mul_assoc, mul_inv_cancel₀ hΔ2, mul_one]
  simpa [div_eq_mul_inv] using hmul.congr' EventuallyEq.rfl hcongr

private lemma interior_1d_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) (x0 : ℝ) :
    (fun (Δ : ℝ) ↦
      ((f (x0 - Δ) - 2 * f x0 + f (x0 + Δ)) / Δ ^ 2) -
        iteratedDeriv 2 f x0 - (1 / 12 : ℝ) * iteratedDeriv 4 f x0 * Δ ^ 2) =O[𝓝[≠] 0]
      (fun Δ ↦ Δ ^ 4) := by
  have hp := taylor_step_lt_isBigO hf x0 1
  have hm := taylor_step_lt_isBigO hf x0 (-1)
  have hcomb := hp.add hm
  have hnum :
      (fun (Δ : ℝ) ↦
        (f (x0 - Δ) - 2 * f x0 + f (x0 + Δ)) -
          (iteratedDeriv 2 f x0 * Δ ^ 2 + (1 / 12 : ℝ) * iteratedDeriv 4 f x0 * Δ ^ 4)) =
        (fun (Δ : ℝ) ↦
          (f (x0 + 1 * Δ) -
              ∑ k ∈ Finset.range 6,
                ((Nat.factorial k : ℝ)⁻¹ * (1 * Δ) ^ k) * iteratedDeriv k f x0) +
            (f (x0 + (-1) * Δ) -
              ∑ k ∈ Finset.range 6,
                ((Nat.factorial k : ℝ)⁻¹ * ((-1) * Δ) ^ k) * iteratedDeriv k f x0)) := by
    ext Δ
    have harg : x0 - Δ = x0 + (-1) * Δ := by ring
    rw [harg]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
    ring
  have hnumO :
      (fun (Δ : ℝ) ↦
        (f (x0 - Δ) - 2 * f x0 + f (x0 + Δ)) -
          (iteratedDeriv 2 f x0 * Δ ^ 2 + (1 / 12 : ℝ) * iteratedDeriv 4 f x0 * Δ ^ 4)) =O[𝓝[≠] 0]
        (fun Δ ↦ Δ ^ (4 + 2)) := by
    rw [hnum]
    exact hcomb
  have hdiv := div_sq_isBigO_of_isBigO hnumO
  refine hdiv.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : Δ ≠ 0)
  have hΔ2 : Δ ^ 2 ≠ 0 := pow_ne_zero 2 hΔ
  field_simp [hΔ2]
  ring

private lemma linear_1d_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x0 θ : ℝ) (hθ : θ ≠ 0) :
    (fun (Δ : ℝ) ↦
      iteratedDeriv 2 f x0 -
        (f (x0 - Δ) - 2 * f x0 + linearGhost θ (f (x0 + θ * Δ)) (f x0)) / Δ ^ 2 -
        linear2DLeadingCoeff θ * iteratedDeriv 2 f x0) =O[𝓝[≠] 0]
      (fun Δ ↦ Δ) := by
  have hp := (taylor_step_lt_isBigO hf x0 θ).const_mul_left (1 / θ)
  have hm := taylor_step_lt_isBigO hf x0 (-1)
  have hcomb := hm.add hp
  have hnum :
      (fun (Δ : ℝ) ↦
        ((1 - linear2DLeadingCoeff θ) * iteratedDeriv 2 f x0 * Δ ^ 2 -
          (f (x0 - Δ) - 2 * f x0 + linearGhost θ (f (x0 + θ * Δ)) (f x0)))) =
        (fun (Δ : ℝ) ↦
          -((f (x0 + (-1) * Δ) -
                ∑ k ∈ Finset.range 3,
                  ((Nat.factorial k : ℝ)⁻¹ * ((-1) * Δ) ^ k) * iteratedDeriv k f x0) +
              (1 / θ) *
                (f (x0 + θ * Δ) -
                  ∑ k ∈ Finset.range 3,
                    ((Nat.factorial k : ℝ)⁻¹ * (θ * Δ) ^ k) * iteratedDeriv k f x0))) := by
    ext Δ
    have harg : x0 - Δ = x0 + (-1) * Δ := by ring
    rw [harg]
    simp only [linearGhost_apply, linear2DLeadingCoeff_apply, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
    field_simp [hθ]
    ring
  have hnumO :
      (fun (Δ : ℝ) ↦
        ((1 - linear2DLeadingCoeff θ) * iteratedDeriv 2 f x0 * Δ ^ 2 -
          (f (x0 - Δ) - 2 * f x0 + linearGhost θ (f (x0 + θ * Δ)) (f x0)))) =O[𝓝[≠] 0]
        (fun Δ ↦ Δ ^ (1 + 2)) := by
    rw [hnum]
    exact hcomb.neg_left
  have hdiv := div_sq_isBigO_of_isBigO hnumO
  refine hdiv.congr' ?_ (EventuallyEq.of_eq (funext fun Δ ↦ pow_one Δ))
  filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : Δ ≠ 0)
  have hΔ2 : Δ ^ 2 ≠ 0 := pow_ne_zero 2 hΔ
  field_simp [hΔ2]
  ring

private lemma quadratic_1d_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (x0 θ : ℝ)
    (hθ : θ ≠ 0) (hθ1 : 1 + θ ≠ 0) :
    (fun (Δ : ℝ) ↦
      iteratedDeriv 2 f x0 -
        (f (x0 - Δ) - 2 * f x0 +
          quadraticGhost θ (f (x0 + θ * Δ)) (f x0) (f (x0 - Δ))) / Δ ^ 2 -
        (1 - θ) / 3 * iteratedDeriv 3 f x0 * Δ) =O[𝓝[≠] 0]
      (fun Δ ↦ Δ ^ 2) := by
  have hp := (taylor_step_lt_isBigO hf x0 θ).const_mul_left (2 / (θ ^ 2 + θ))
  have hm := (taylor_step_lt_isBigO hf x0 (-1)).const_mul_left (2 / (1 + θ))
  have hcomb := hm.add hp
  have hθsq_eq : θ ^ 2 + θ = θ * (1 + θ) := by ring
  have hnum :
      (fun (Δ : ℝ) ↦
        (iteratedDeriv 2 f x0 * Δ ^ 2 -
          (f (x0 - Δ) - 2 * f x0 +
            quadraticGhost θ (f (x0 + θ * Δ)) (f x0) (f (x0 - Δ))) -
          (1 - θ) / 3 * iteratedDeriv 3 f x0 * Δ ^ 3)) =
        (fun (Δ : ℝ) ↦
          -((2 / (1 + θ)) *
                (f (x0 + (-1) * Δ) -
                  ∑ k ∈ Finset.range 4,
                    ((Nat.factorial k : ℝ)⁻¹ * ((-1) * Δ) ^ k) * iteratedDeriv k f x0) +
              (2 / (θ ^ 2 + θ)) *
                (f (x0 + θ * Δ) -
                  ∑ k ∈ Finset.range 4,
                    ((Nat.factorial k : ℝ)⁻¹ * (θ * Δ) ^ k) * iteratedDeriv k f x0))) := by
    ext Δ
    have harg : x0 - Δ = x0 + (-1) * Δ := by ring
    rw [harg]
    simp only [quadraticGhost_apply, hθsq_eq, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.factorial]
    norm_num
    field_simp [hθ, hθ1]
    ring
  have hnumO :
      (fun (Δ : ℝ) ↦
        (iteratedDeriv 2 f x0 * Δ ^ 2 -
          (f (x0 - Δ) - 2 * f x0 +
            quadraticGhost θ (f (x0 + θ * Δ)) (f x0) (f (x0 - Δ))) -
          (1 - θ) / 3 * iteratedDeriv 3 f x0 * Δ ^ 3)) =O[𝓝[≠] 0]
        (fun Δ ↦ Δ ^ (2 + 2)) := by
    rw [hnum]
    exact hcomb.neg_left
  have hdiv := div_sq_isBigO_of_isBigO hnumO
  refine hdiv.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : Δ ≠ 0)
  have hΔ2 : Δ ^ 2 ≠ 0 := pow_ne_zero 2 hΔ
  field_simp [hΔ2]

/-- At an interior node (`θx = 1`, `θy = 1`), the embedded 2D discrete Laplacian reduces to the
standard five-point Laplacian for both the linear and quadratic ghost-node schemes. -/
theorem embeddedLaplacian2D_interior_eq (s : BoundaryScheme) (Δ x0 y0 : ℝ) (φ : ℝ × ℝ → ℝ) :
    embeddedLaplacian2D s Δ 1 1 x0 y0 φ =
      ((φ (x0 - Δ, y0) - 2 * φ (x0, y0) + φ (x0 + Δ, y0)) / Δ ^ 2) +
        ((φ (x0, y0 - Δ) - 2 * φ (x0, y0) + φ (x0, y0 + Δ)) / Δ ^ 2) := by
  cases s <;>
    simp only [embeddedLaplacian2D_def, schemeGhost_linear, schemeGhost_quadratic,
      linearGhost_apply, quadraticGhost_apply, one_mul] <;>
    ring

/-- Interior 2D truncation error expansion (`θx = θy = 1`, Eq. (25)):
`τ_{i,j} = -(1/12) (∂⁴φ/∂x⁴ + ∂⁴φ/∂y⁴) Δ² + O(Δ⁴)` for both boundary schemes. -/
theorem truncationError2D_interior_asymptotic (s : BoundaryScheme) (x0 y0 : ℝ)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 6 φ) :
    (fun (Δ : ℝ) ↦
      (iteratedDeriv 2 (fun x ↦ φ (x, y0)) x0 + iteratedDeriv 2 (fun y ↦ φ (x0, y)) y0) -
        embeddedLaplacian2D s Δ 1 1 x0 y0 φ -
        (-(1 / 12 : ℝ) *
          (iteratedDeriv 4 (fun x ↦ φ (x, y0)) x0 + iteratedDeriv 4 (fun y ↦ φ (x0, y)) y0) *
          Δ ^ 2)) =O[𝓝[≠] 0]
      (fun Δ ↦ Δ ^ 4) := by
  have hx := (interior_1d_isBigO (slice_x_contDiff hφ y0) x0).neg_left
  have hy := (interior_1d_isBigO (slice_y_contDiff hφ x0) y0).neg_left
  convert hx.add hy using 1
  ext Δ
  rw [embeddedLaplacian2D_interior_eq]
  ring

/-- Near-boundary 2D linear-scheme truncation error without RHS inaccuracies
(`\label{eqn:tau_linear}`, Eq. (26)):
`τ_{linear} = ((1 - θx)/2) ∂²φ/∂x² + ((1 - θy)/2) ∂²φ/∂y² + O(Δ)`. -/
theorem truncationError2D_linear_asymptotic {θx θy : ℝ} (hθx : 0 < θx) (hθy : 0 < θy)
    (x0 y0 : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) :
    (fun (Δ : ℝ) ↦
      (iteratedDeriv 2 (fun x ↦ φ (x, y0)) x0 + iteratedDeriv 2 (fun y ↦ φ (x0, y)) y0) -
        embeddedLaplacian2D .linear Δ θx θy x0 y0 φ -
        (linear2DLeadingCoeff θx * iteratedDeriv 2 (fun x ↦ φ (x, y0)) x0 +
          linear2DLeadingCoeff θy * iteratedDeriv 2 (fun y ↦ φ (x0, y)) y0)) =O[𝓝[≠] 0]
      (fun Δ ↦ Δ) := by
  have hx := linear_1d_isBigO (slice_x_contDiff hφ y0) x0 θx hθx.ne'
  have hy := linear_1d_isBigO (slice_y_contDiff hφ x0) y0 θy hθy.ne'
  convert hx.add hy using 1
  ext Δ
  simp only [embeddedLaplacian2D_def, schemeGhost_linear]
  ring

/-- Near-boundary 2D quadratic-scheme truncation error without RHS inaccuracies
(`\label{eqn:tau_quad}`, Eq. (27)):
`τ_{quad} = (((1 - θx)/3) ∂³φ/∂x³ + ((1 - θy)/3) ∂³φ/∂y³) Δ + O(Δ²)`. -/
theorem truncationError2D_quadratic_asymptotic {θx θy : ℝ} (hθx : 0 < θx) (hθx1 : 1 + θx ≠ 0)
    (hθy : 0 < θy) (hθy1 : 1 + θy ≠ 0) (x0 y0 : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 4 φ) :
    (fun (Δ : ℝ) ↦
      (iteratedDeriv 2 (fun x ↦ φ (x, y0)) x0 + iteratedDeriv 2 (fun y ↦ φ (x0, y)) y0) -
        embeddedLaplacian2D .quadratic Δ θx θy x0 y0 φ -
        (((1 - θx) / 3 * iteratedDeriv 3 (fun x ↦ φ (x, y0)) x0 +
            (1 - θy) / 3 * iteratedDeriv 3 (fun y ↦ φ (x0, y)) y0) * Δ)) =O[𝓝[≠] 0]
      (fun Δ ↦ Δ ^ 2) := by
  have hx := quadratic_1d_isBigO (slice_x_contDiff hφ y0) x0 θx hθx.ne' hθx1
  have hy := quadratic_1d_isBigO (slice_y_contDiff hφ x0) y0 θy hθy.ne' hθy1
  convert hx.add hy using 1
  ext Δ
  simp only [embeddedLaplacian2D_def, schemeGhost_quadratic]
  ring

/-- Near-boundary 2D linear-scheme truncation error under RHS inaccuracy ratio `δ`
(`\label{eqn:tau_linear_RHS}`, Eq. (28)):
`τ_{linear}^{RHS} = ((1 - θx)/2 + δ - 1) ∂²φ/∂x² + ((1 - θy)/2 + δ - 1) ∂²φ/∂y² + O(Δ)`. -/
theorem truncationError2D_linear_rhs_asymptotic {θx θy : ℝ} (hθx : 0 < θx) (hθy : 0 < θy)
    (δ x0 y0 : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 3 φ) :
    (fun (Δ : ℝ) ↦
      δ * (iteratedDeriv 2 (fun x ↦ φ (x, y0)) x0 + iteratedDeriv 2 (fun y ↦ φ (x0, y)) y0) -
        embeddedLaplacian2D .linear Δ θx θy x0 y0 φ -
        (linear2DRhsLeadingCoeff θx δ * iteratedDeriv 2 (fun x ↦ φ (x, y0)) x0 +
          linear2DRhsLeadingCoeff θy δ * iteratedDeriv 2 (fun y ↦ φ (x0, y)) y0)) =O[𝓝[≠] 0]
      (fun Δ ↦ Δ) := by
  convert truncationError2D_linear_asymptotic hθx hθy x0 y0 hφ using 1
  ext Δ
  simp only [linear2DRhsLeadingCoeff_apply, linear2DLeadingCoeff_apply]
  ring

/-- Near-boundary 2D quadratic-scheme truncation error under RHS inaccuracy ratio `δ`
(`\label{eqn:tau_quad_RHS}`, Eq. (29)):
`τ_{quad}^{RHS} = (δ - 1) (∂²φ/∂x² + ∂²φ/∂y²) + O(Δ)`, degrading from `O(Δ)` to zeroth order
whenever `δ ≠ 1` and `∂²φ/∂x² + ∂²φ/∂y² ≠ 0`. -/
theorem truncationError2D_quadratic_rhs_asymptotic {θx θy : ℝ} (hθx : 0 < θx) (hθx1 : 1 + θx ≠ 0)
    (hθy : 0 < θy) (hθy1 : 1 + θy ≠ 0) (δ x0 y0 : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 4 φ) :
    (fun (Δ : ℝ) ↦
      δ * (iteratedDeriv 2 (fun x ↦ φ (x, y0)) x0 + iteratedDeriv 2 (fun y ↦ φ (x0, y)) y0) -
        embeddedLaplacian2D .quadratic Δ θx θy x0 y0 φ -
        quadratic2DRhsLeadingCoeff δ *
          (iteratedDeriv 2 (fun x ↦ φ (x, y0)) x0 +
            iteratedDeriv 2 (fun y ↦ φ (x0, y)) y0)) =O[𝓝[≠] 0]
      (fun Δ ↦ Δ) := by
  have hbase := truncationError2D_quadratic_asymptotic hθx hθx1 hθy hθy1 x0 y0 hφ
  have hrem :
      (fun (Δ : ℝ) ↦
        ((1 - θx) / 3 * iteratedDeriv 3 (fun x ↦ φ (x, y0)) x0 +
            (1 - θy) / 3 * iteratedDeriv 3 (fun y ↦ φ (x0, y)) y0) * Δ) =O[𝓝[≠] 0]
        (fun Δ ↦ Δ ^ 1) := by
    simpa only [pow_one] using (isBigO_refl (fun (Δ : ℝ) ↦ Δ) (𝓝[≠] 0)).const_mul_left _
  have hsum := (hbase.trans (isBigO_pow_of_le (by omega : 1 ≤ 2))).add hrem
  convert (by simpa only [pow_one] using hsum) using 1
  ext Δ
  simp only [quadratic2DRhsLeadingCoeff_apply]
  ring

/-- Whenever `δ ≠ 1` and the Laplacian `b = ∂²φ/∂x² + ∂²φ/∂y²` is nonzero, the zeroth-order
leading term `(δ - 1) b` in `τ_{quad}^{RHS}` is strictly nonzero. -/
theorem quadratic2DRhsLeadingCoeff_mul_ne_zero {δ b : ℝ} (hδ : δ ≠ 1) (hb : b ≠ 0) :
    quadratic2DRhsLeadingCoeff δ * b ≠ 0 := by
  simp only [quadratic2DRhsLeadingCoeff_apply]
  exact mul_ne_zero (sub_ne_zero.mpr hδ) hb

end TruncationError2D

/-! ### Section 3.2: Exact Analysis of `planarLineRhsRatio2D` and Coefficient Comparisons -/

section PlanarLineRhsRatio2D

private noncomputable def tentWeight2D (p : ℝ × ℝ) : ℝ :=
  (1 - |p.1|) * (1 - |p.2|)

private def unitBox2D : Set (ℝ × ℝ) :=
  Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

private def planarInSet (θx θy : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ unitBox2D | p.1 / θx + p.2 / θy ≤ 1}

private def planarOutSet (θx θy : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ unitBox2D | 1 < p.1 / θx + p.2 / θy}

private lemma measurableSet_unitBox2D : MeasurableSet unitBox2D :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma measurableSet_planarInSet (θx θy : ℝ) : MeasurableSet (planarInSet θx θy) := by
  change MeasurableSet (unitBox2D ∩ {p : ℝ × ℝ | p.1 / θx + p.2 / θy ≤ 1})
  exact measurableSet_unitBox2D.inter (measurableSet_le (by fun_prop) measurable_const)

private lemma measurableSet_planarOutSet (θx θy : ℝ) : MeasurableSet (planarOutSet θx θy) := by
  change MeasurableSet (unitBox2D ∩ {p : ℝ × ℝ | 1 < p.1 / θx + p.2 / θy})
  exact measurableSet_unitBox2D.inter (measurableSet_lt measurable_const (by fun_prop))

private lemma continuous_tentWeight2D : Continuous tentWeight2D := by
  unfold tentWeight2D
  fun_prop

private lemma integrableOn_tentWeight2D_unitBox2D : IntegrableOn tentWeight2D unitBox2D :=
  continuous_tentWeight2D.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private lemma tentWeight2D_nonneg {p : ℝ × ℝ} (hp : p ∈ unitBox2D) : 0 ≤ tentWeight2D p := by
  rcases hp with ⟨hx, hy⟩
  have h1 : 0 ≤ 1 - |p.1| := by linarith [abs_le.mpr hx]
  have h2 : 0 ≤ 1 - |p.2| := by linarith [abs_le.mpr hy]
  exact mul_nonneg h1 h2

private lemma measurableSet_rect (a b c d : ℝ) : MeasurableSet (Icc a b ×ˢ Icc c d) :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma rect_subset_unitBox2D {a b c d : ℝ}
    (ha : -1 ≤ a) (hb : b ≤ 1) (hc : -1 ≤ c) (hd : d ≤ 1) :
    Icc a b ×ˢ Icc c d ⊆ unitBox2D := fun _ ⟨hx, hy⟩ ↦
  ⟨⟨ha.trans hx.1, hx.2.trans hb⟩, ⟨hc.trans hy.1, hy.2.trans hd⟩⟩

private lemma setIntegral_tent_mono {s t : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) (htU : t ⊆ unitBox2D) :
    (∫ p in s, tentWeight2D p) ≤ ∫ p in t, tentWeight2D p := by
  have hs_inter : unitBox2D ∩ s = s := inter_eq_right.mpr (hst.trans htU)
  have ht_inter : unitBox2D ∩ t = t := inter_eq_right.mpr htU
  rw [← hs_inter, ← MeasureTheory.setIntegral_indicator hs,
    ← ht_inter, ← MeasureTheory.setIntegral_indicator ht]
  refine MeasureTheory.setIntegral_mono_on (integrableOn_tentWeight2D_unitBox2D.indicator hs)
    (integrableOn_tentWeight2D_unitBox2D.indicator ht) measurableSet_unitBox2D fun p hp ↦ ?_
  by_cases hps : p ∈ s
  · simp [hps, hst hps]
  · by_cases hpt : p ∈ t
    · simp [hps, hpt, tentWeight2D_nonneg hp]
    · simp [hps, hpt]

private lemma setIntegral_tent_union_le {s t : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hsU : s ⊆ unitBox2D) (htU : t ⊆ unitBox2D) :
    (∫ p in s ∪ t, tentWeight2D p) ≤
      (∫ p in s, tentWeight2D p) + ∫ p in t, tentWeight2D p := by
  conv_lhs =>
    rw [← inter_eq_right.mpr (union_subset hsU htU),
      ← MeasureTheory.setIntegral_indicator (hs.union ht)]
  conv_rhs =>
    rw [← inter_eq_right.mpr hsU, ← MeasureTheory.setIntegral_indicator hs,
      ← inter_eq_right.mpr htU, ← MeasureTheory.setIntegral_indicator ht,
      ← MeasureTheory.integral_add (integrableOn_tentWeight2D_unitBox2D.indicator hs)
        (integrableOn_tentWeight2D_unitBox2D.indicator ht)]
  refine MeasureTheory.setIntegral_mono_on
    (integrableOn_tentWeight2D_unitBox2D.indicator (hs.union ht))
    ((integrableOn_tentWeight2D_unitBox2D.indicator hs).add
      (integrableOn_tentWeight2D_unitBox2D.indicator ht))
    measurableSet_unitBox2D fun p hp ↦ ?_
  by_cases hps : p ∈ s <;> by_cases hpt : p ∈ t <;> simp [hps, hpt]
  linarith [tentWeight2D_nonneg hp]

private lemma hasDerivAt_pow_nat (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ n) ((n : ℝ) * x ^ (n - 1)) x :=
  hasDerivAt_pow n x

private lemma integral_Icc_eq_intervalIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Icc a b, f x) = ∫ x in a..b, f x := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

private lemma intervalIntegral_one_sub_abs_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, (1 - |x|)) = (b - b ^ 2 / 2) - (a - a ^ 2 / 2) := by
  have hcongr : ∀ x ∈ uIcc a b, (1 - |x|) = (1 - x) := fun x hx ↦ by
    rw [uIcc_of_le hab] at hx
    rw [abs_of_nonneg (ha.trans hx.1)]
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - x) x := fun x _ ↦ by
    simpa using (hasDerivAt_id x).fun_sub ((hasDerivAt_pow_nat 2 x).div_const 2)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.sub continuous_id).intervalIntegrable a b)

private lemma intervalIntegral_one_sub_abs_nonpos {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) :
    (∫ x in a..b, (1 - |x|)) = (b + b ^ 2 / 2) - (a + a ^ 2 / 2) := by
  have hcongr : ∀ x ∈ uIcc a b, (1 - |x|) = (1 + x) := fun x hx ↦ by
    rw [uIcc_of_le hab] at hx
    rw [abs_of_nonpos (hx.2.trans hb)]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ t + t ^ 2 / 2) (1 + x) x := fun x _ ↦ by
    simpa using (hasDerivAt_id x).fun_add ((hasDerivAt_pow_nat 2 x).div_const 2)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.add continuous_id).intervalIntegrable a b)

private lemma integral_Icc_tent1D_nonneg_half : (∫ x in Icc (0 : ℝ) 1, (1 - |x|)) = 1 / 2 := by
  rw [integral_Icc_eq_intervalIntegral zero_le_one,
    intervalIntegral_one_sub_abs_nonneg le_rfl zero_le_one]
  norm_num

private lemma integral_Icc_tent1D_nonpos_half : (∫ x in Icc (-1 : ℝ) 0, (1 - |x|)) = 1 / 2 := by
  rw [integral_Icc_eq_intervalIntegral (by norm_num),
    intervalIntegral_one_sub_abs_nonpos (by norm_num) le_rfl]
  norm_num

private lemma integral_Icc_tent1D_full : (∫ x in Icc (-1 : ℝ) 1, (1 - |x|)) = 1 := by
  have hcont : Continuous (fun x : ℝ ↦ 1 - |x|) := by fun_prop
  rw [integral_Icc_eq_intervalIntegral (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1),
    intervalIntegral_one_sub_abs_nonpos (by norm_num) le_rfl,
    intervalIntegral_one_sub_abs_nonneg le_rfl zero_le_one]
  norm_num

private lemma integral_rect_tentWeight2D (a b c d : ℝ) :
    (∫ p in Icc a b ×ˢ Icc c d, tentWeight2D p) =
      (∫ x in Icc a b, (1 - |x|)) * (∫ y in Icc c d, (1 - |y|)) := by
  unfold tentWeight2D
  rw [MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul (fun x : ℝ ↦ 1 - |x|) (fun y : ℝ ↦ 1 - |y|)]

/-- Total mass of the 2D cloud-in-cell tent density `(1 - |x|)(1 - |y|)` over `[-1, 1]²`
equals `1`. -/
theorem integral_tentWeight2D_unitBox :
    (∫ p : ℝ × ℝ in Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (1 - |p.1|) * (1 - |p.2|)) = 1 := by
  change (∫ p in Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, tentWeight2D p) = 1
  rw [integral_rect_tentWeight2D, integral_Icc_tent1D_full, mul_one]

private lemma one_sub_planarLineRhsRatio2D_eq (θx θy : ℝ) :
    1 - planarLineRhsRatio2D θx θy = ∫ p in planarOutSet θx θy, tentWeight2D p := by
  have hunion : planarInSet θx θy ∪ planarOutSet θx θy = unitBox2D := by
    ext p
    simp only [planarInSet, planarOutSet, mem_union, mem_ofPred_eq]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      by_cases h : p.1 / θx + p.2 / θy ≤ 1
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, lt_of_not_ge h⟩
  have hdisj : Disjoint (planarInSet θx θy) (planarOutSet θx θy) := by
    rw [disjoint_left]
    intro p h1 h2
    exact not_lt_of_ge h1.2 h2.2
  have hsum :
      (∫ p in unitBox2D, tentWeight2D p) =
        (∫ p in planarInSet θx θy, tentWeight2D p) +
          ∫ p in planarOutSet θx θy, tentWeight2D p := by
    rw [← hunion]
    exact MeasureTheory.setIntegral_union hdisj (measurableSet_planarOutSet θx θy)
      (integrableOn_tentWeight2D_unitBox2D.mono_set (fun _ h ↦ h.1))
      (integrableOn_tentWeight2D_unitBox2D.mono_set (fun _ h ↦ h.1))
  have hbox : (∫ p in unitBox2D, tentWeight2D p) = 1 := integral_tentWeight2D_unitBox
  rw [planarLineRhsRatio2D_def]
  change 1 - ∫ p in planarInSet θx θy, tentWeight2D p = ∫ p in planarOutSet θx θy, tentWeight2D p
  linarith

/-- Symmetry of the continuum 2D straight-line RHS ratio under exchanging `θx` and `θy`. -/
theorem planarLineRhsRatio2D_comm (θx θy : ℝ) :
    planarLineRhsRatio2D θx θy = planarLineRhsRatio2D θy θx := by
  rw [planarLineRhsRatio2D_def, planarLineRhsRatio2D_def]
  have hpre :
      (Prod.swap ⁻¹' {p : ℝ × ℝ | p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∧
        p.1 / θy + p.2 / θx ≤ 1}) =
        {p : ℝ × ℝ | p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∧ p.1 / θx + p.2 / θy ≤ 1} := by
    ext p
    simp only [mem_preimage, Prod.fst_swap, Prod.snd_swap, mem_ofPred_eq, mem_prod]
    exact ⟨fun ⟨⟨hy, hx⟩, hle⟩ ↦ ⟨⟨hx, hy⟩, by linarith⟩,
      fun ⟨⟨hx, hy⟩, hle⟩ ↦ ⟨⟨hy, hx⟩, by linarith⟩⟩
  have hmp : MeasureTheory.MeasurePreserving Prod.swap
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
    simpa [MeasureTheory.Measure.volume_eq_prod] using
      (MeasureTheory.Measure.measurePreserving_swap
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
  have hemb : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).measurableEmbedding
  have hswap := hmp.setIntegral_preimage_emb hemb
    (fun p : ℝ × ℝ ↦ (1 - |p.1|) * (1 - |p.2|))
    {p : ℝ × ℝ | p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∧ p.1 / θy + p.2 / θx ≤ 1}
  have hcomm :
      (fun p : ℝ × ℝ ↦ (1 - |(Prod.swap p).1|) * (1 - |(Prod.swap p).2|)) =
        fun p : ℝ × ℝ ↦ (1 - |p.1|) * (1 - |p.2|) := by
    ext p; simp [mul_comm]
  rw [← hswap, hpre, hcomm]

private lemma setIntegral_sub_y_le {a b c d : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ} (hgMeas : Measurable g) (hgBound : ∀ x ∈ Icc a b, g x ∈ Icc c d) :
    (∫ p in {p ∈ Icc a b ×ˢ Icc c d | p.2 ≤ g p.1}, tentWeight2D p) =
      ∫ x in a..b, (1 - |x|) * (∫ y in c..(g x), (1 - |y|)) := by
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ g p.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd (hgMeas.comp measurable_fst)
  have hset : {p ∈ Icc a b ×ˢ Icc c d | p.2 ≤ g p.1} = (Icc a b ×ˢ Icc c d) ∩ S := by
    ext p; simp [S]
  have hintBox : IntegrableOn tentWeight2D (Icc a b ×ˢ Icc c d) :=
    continuous_tentWeight2D.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [hset, ← MeasureTheory.setIntegral_indicator hS,
    MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod _ (by
      rw [← MeasureTheory.Measure.volume_eq_prod]
      exact hintBox.indicator hS),
    integral_Icc_eq_intervalIntegral hab]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hab] at hx
  have hg_x := hgBound x hx
  have hslice :
      (fun y : ℝ ↦ S.indicator tentWeight2D (x, y)) =
        (Iic (g x)).indicator (fun y : ℝ ↦ (1 - |x|) * (1 - |y|)) := by
    ext y; simp [S, indicator, tentWeight2D]
  have hinter_y : Iic (g x) ∩ Icc c d = Icc c (g x) := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨hy, hc, _⟩ ↦ ⟨hc, hy⟩, fun ⟨hc, hy⟩ ↦ ⟨hy, hc, hy.trans hg_x.2⟩⟩
  rw [hslice, MeasureTheory.integral_indicator measurableSet_Iic,
    MeasureTheory.Measure.restrict_restrict measurableSet_Iic, hinter_y,
    MeasureTheory.integral_const_mul, integral_Icc_eq_intervalIntegral hg_x.1]

private lemma setIntegral_sub_x_gt {a b c d : ℝ} (hcd : c ≤ d)
    {g : ℝ → ℝ} (hgMeas : Measurable g) (hgBound : ∀ y ∈ Icc c d, g y ∈ Icc a b) :
    (∫ p in {p ∈ Icc a b ×ˢ Icc c d | g p.2 < p.1}, tentWeight2D p) =
      ∫ y in c..d, (1 - |y|) * (∫ x in (g y)..b, (1 - |x|)) := by
  let S : Set (ℝ × ℝ) := {p | g p.2 < p.1}
  have hS : MeasurableSet S := measurableSet_lt (hgMeas.comp measurable_snd) measurable_fst
  have hset : {p ∈ Icc a b ×ˢ Icc c d | g p.2 < p.1} = (Icc a b ×ˢ Icc c d) ∩ S := by
    ext p; simp [S]
  have hintBox : IntegrableOn tentWeight2D (Icc a b ×ˢ Icc c d) :=
    continuous_tentWeight2D.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hmp : MeasureTheory.MeasurePreserving Prod.swap
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
    simpa [MeasureTheory.Measure.volume_eq_prod] using
      (MeasureTheory.Measure.measurePreserving_swap
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
  have hemb : MeasurableEmbedding (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).measurableEmbedding
  have hpre : Prod.swap ⁻¹' (Icc a b ×ˢ Icc c d) = Icc c d ×ˢ Icc a b := by ext p; simp
  have h1 := hmp.setIntegral_preimage_emb hemb (S.indicator tentWeight2D) (Icc a b ×ˢ Icc c d)
  rw [hpre] at h1
  have hintSwap : IntegrableOn (fun q : ℝ × ℝ ↦ S.indicator tentWeight2D q.swap)
      (Icc c d ×ˢ Icc a b) (volume.prod volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod, ← hpre]
    exact (hmp.integrableOn_comp_preimage hemb).mpr (hintBox.indicator hS)
  rw [hset, ← MeasureTheory.setIntegral_indicator hS, ← h1,
    MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod _ hintSwap,
    integral_Icc_eq_intervalIntegral hcd]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hcd] at hy
  have hg_y := hgBound y hy
  have hslice :
      (fun x : ℝ ↦ S.indicator tentWeight2D (y, x).swap) =
        (Ioi (g y)).indicator (fun x : ℝ ↦ (1 - |y|) * (1 - |x|)) := by
    ext x
    simp only [S, indicator, mem_ofPred_eq, mem_Ioi, tentWeight2D, Prod.swap_prod_mk]
    split_ifs <;> ring
  have hinter_x : Ioi (g y) ∩ Icc a b = Ioc (g y) b := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    exact ⟨fun ⟨hx, _, hb⟩ ↦ ⟨hx, hb⟩, fun ⟨hx, hb⟩ ↦ ⟨hx, hg_y.1.trans hx.le, hb⟩⟩
  rw [hslice, MeasureTheory.integral_indicator measurableSet_Ioi,
    MeasureTheory.Measure.restrict_restrict measurableSet_Ioi, hinter_x,
    MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le hg_y.2]

private lemma integral_quad1_line_le {θx θy : ℝ}
    (hθx : θx ∈ Ioc (0 : ℝ) 1) (hθy : θy ∈ Ioc (0 : ℝ) 1) :
    (∫ p in planarInSet θx θy ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), tentWeight2D p) =
      θx * θy * (1 / 2 - (θx + θy) / 6 + θx * θy / 24) := by
  have hset :
      planarInSet θx θy ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =
        {p ∈ Icc (0 : ℝ) θx ×ˢ Icc (0 : ℝ) 1 | p.2 ≤ θy * (1 - p.1 / θx)} := by
    ext p
    simp only [planarInSet, unitBox2D, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Icc]
    constructor
    · rintro ⟨⟨_, hline⟩, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      have hx_le : p.1 ≤ θx := by
        have h1 : p.1 / θx ≤ 1 := by
          have : 0 ≤ p.2 / θy := div_nonneg hy0 hθy.1.le
          linarith
        exact (div_le_one hθx.1).mp h1
      have hy_le : p.2 ≤ θy * (1 - p.1 / θx) := by
        have hmul := mul_le_mul_of_nonneg_left hline hθy.1.le
        have hcancel : θy * (p.1 / θx + p.2 / θy) = θy * (p.1 / θx) + p.2 := by
          field_simp [hθy.1.ne']
        linarith
      exact ⟨⟨⟨hx0, hx_le⟩, ⟨hy0, hy1⟩⟩, hy_le⟩
    · rintro ⟨⟨⟨hx0, hx_le⟩, ⟨hy0, hy1⟩⟩, hy_le⟩
      have hline : p.1 / θx + p.2 / θy ≤ 1 := by
        have hdiv : p.2 / θy ≤ 1 - p.1 / θx := (div_le_iff₀' hθy.1).mpr hy_le
        linarith
      refine ⟨⟨⟨⟨by linarith, hx_le.trans hθx.2⟩, ⟨by linarith, hy1⟩⟩, hline⟩,
        ⟨hx0, hx_le.trans hθx.2⟩, ⟨hy0, hy1⟩⟩
  rw [hset]
  have hgMeas : Measurable (fun x : ℝ ↦ θy * (1 - x / θx)) := by fun_prop
  have hgBound : ∀ x ∈ Icc (0 : ℝ) θx, θy * (1 - x / θx) ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    have h1 : 0 ≤ 1 - x / θx := sub_nonneg.mpr ((div_le_one hθx.1).mpr hx.2)
    have h2 : 1 - x / θx ≤ 1 := by
      have : 0 ≤ x / θx := div_nonneg hx.1 hθx.1.le
      linarith
    exact ⟨mul_nonneg hθy.1.le h1, (mul_le_of_le_one_right hθy.1.le h2).trans hθy.2⟩
  rw [setIntegral_sub_y_le hθx.1.le hgMeas hgBound]
  have hcongr :
      ∀ x ∈ uIcc (0 : ℝ) θx,
        (1 - |x|) * (∫ y in (0 : ℝ)..(θy * (1 - x / θx)), (1 - |y|)) =
          (1 - x) * (θy * (1 - x / θx) - (θy * (1 - x / θx)) ^ 2 / 2) := by
    intro x hx
    rw [uIcc_of_le hθx.1.le] at hx
    rw [abs_of_nonneg hx.1, intervalIntegral_one_sub_abs_nonneg le_rfl (hgBound x hx).1]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  let F : ℝ → ℝ := fun x ↦
    θy * (x - (1 + 1 / θx) * x ^ 2 / 2 + x ^ 3 / (3 * θx)) -
      θy ^ 2 / 2 * (x - (1 + 2 / θx) * x ^ 2 / 2 + (2 / θx + 1 / θx ^ 2) * x ^ 3 / 3 -
        x ^ 4 / (4 * θx ^ 2))
  have hderiv :
      ∀ x ∈ uIcc (0 : ℝ) θx,
        HasDerivAt F ((1 - x) * (θy * (1 - x / θx) - (θy * (1 - x / θx)) ^ 2 / 2)) x := by
    intro x _
    have hx1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
    have hx2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow_nat 2 x
    have hx3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow_nat 3 x
    have hx4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by
      simpa using hasDerivAt_pow_nat 4 x
    have hA :
        HasDerivAt (fun t : ℝ ↦ t - (1 + 1 / θx) * t ^ 2 / 2 + t ^ 3 / (3 * θx))
          (1 - (1 + 1 / θx) * (2 * x) / 2 + (3 * x ^ 2) / (3 * θx)) x :=
      (hx1.fun_sub ((hx2.const_mul (1 + 1 / θx)).div_const 2)).fun_add (hx3.div_const (3 * θx))
    have hB :
        HasDerivAt
          (fun t : ℝ ↦
            t - (1 + 2 / θx) * t ^ 2 / 2 + (2 / θx + 1 / θx ^ 2) * t ^ 3 / 3 -
              t ^ 4 / (4 * θx ^ 2))
          (1 - (1 + 2 / θx) * (2 * x) / 2 + (2 / θx + 1 / θx ^ 2) * (3 * x ^ 2) / 3 -
            (4 * x ^ 3) / (4 * θx ^ 2)) x :=
      ((hx1.fun_sub ((hx2.const_mul (1 + 2 / θx)).div_const 2)).fun_add
        ((hx3.const_mul (2 / θx + 1 / θx ^ 2)).div_const 3)).fun_sub (hx4.div_const (4 * θx ^ 2))
    convert (hA.const_mul θy).fun_sub (hB.const_mul (θy ^ 2 / 2)) using 1
    field_simp [hθx.1.ne']
    ring
  have hintCont :
      IntervalIntegrable
        (fun x ↦ (1 - x) * (θy * (1 - x / θx) - (θy * (1 - x / θx)) ^ 2 / 2)) volume 0 θx :=
    (by fun_prop : Continuous _).intervalIntegrable 0 θx
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintCont]
  dsimp only [F]
  field_simp [hθx.1.ne']
  ring

private lemma integral_quad1_line_gt {θx θy : ℝ}
    (hθx : θx ∈ Ioc (0 : ℝ) 1) (hθy : θy ∈ Ioc (0 : ℝ) 1) :
    (∫ p in planarOutSet θx θy ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), tentWeight2D p) =
      1 / 4 - θx * θy * (1 / 2 - (θx + θy) / 6 + θx * θy / 24) := by
  let Q1 : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hunion : (planarInSet θx θy ∩ Q1) ∪ (planarOutSet θx θy ∩ Q1) = Q1 := by
    ext p
    simp only [planarInSet, planarOutSet, unitBox2D, Q1, mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_prod, mem_Icc]
    constructor
    · rintro (⟨_, hp⟩ | ⟨_, hp⟩) <;> exact hp
    · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      have hpU : ((-1 : ℝ) ≤ p.1 ∧ p.1 ≤ 1) ∧ ((-1 : ℝ) ≤ p.2 ∧ p.2 ≤ 1) :=
        ⟨⟨by linarith, hx1⟩, ⟨by linarith, hy1⟩⟩
      by_cases h : p.1 / θx + p.2 / θy ≤ 1
      · exact Or.inl ⟨⟨hpU, h⟩, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      · exact Or.inr ⟨⟨hpU, lt_of_not_ge h⟩, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  have hdisj : Disjoint (planarInSet θx θy ∩ Q1) (planarOutSet θx θy ∩ Q1) := by
    rw [disjoint_left]
    intro p h1 h2
    exact not_lt_of_ge h1.1.2 h2.1.2
  have hQ1 : (∫ p in Q1, tentWeight2D p) = 1 / 4 := by
    dsimp only [Q1]
    rw [integral_rect_tentWeight2D, integral_Icc_tent1D_nonneg_half]
    norm_num
  have hsum :
      (∫ p in Q1, tentWeight2D p) =
        (∫ p in planarInSet θx θy ∩ Q1, tentWeight2D p) +
          ∫ p in planarOutSet θx θy ∩ Q1, tentWeight2D p := by
    conv_lhs => rw [← hunion]
    exact MeasureTheory.setIntegral_union hdisj
      ((measurableSet_planarOutSet θx θy).inter (measurableSet_rect 0 1 0 1))
      (integrableOn_tentWeight2D_unitBox2D.mono_set (fun _ h ↦ h.1.1))
      (integrableOn_tentWeight2D_unitBox2D.mono_set (fun _ h ↦ h.1.1))
  rw [integral_quad1_line_le hθx hθy] at hsum
  linarith

/-- Universal upper bound `δ̄(θx, θy) ≤ 23 / 24` across `(0, 1] × (0, 1]`. -/
theorem planarLineRhsRatio2D_le_23_div_24 {θx θy : ℝ}
    (hθx : θx ∈ Ioc (0 : ℝ) 1) (hθy : θy ∈ Ioc (0 : ℝ) 1) :
    planarLineRhsRatio2D θx θy ≤ 23 / 24 := by
  let Q1 : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let Q2 : Set (ℝ × ℝ) := Icc (-1 : ℝ) 0 ×ˢ Icc (0 : ℝ) 1
  let Q3 : Set (ℝ × ℝ) := Icc (-1 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 0
  let Q4 : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0
  let T1 : Set (ℝ × ℝ) := planarInSet 1 1 ∩ Q1
  have hsub : planarInSet θx θy ⊆ T1 ∪ (Q2 ∪ (Q3 ∪ Q4)) := by
    intro p ⟨⟨hx, hy⟩, hline⟩
    by_cases hx0 : 0 ≤ p.1
    · by_cases hy0 : 0 ≤ p.2
      · left
        have h1x : p.1 ≤ p.1 / θx := le_div_self hx0 hθx.1 hθx.2
        have h1y : p.2 ≤ p.2 / θy := le_div_self hy0 hθy.1 hθy.2
        exact ⟨⟨⟨hx, hy⟩, by linarith⟩, ⟨hx0, hx.2⟩, ⟨hy0, hy.2⟩⟩
      · right; right; right; exact ⟨⟨hx0, hx.2⟩, ⟨hy.1, le_of_not_ge hy0⟩⟩
    · by_cases hy0 : 0 ≤ p.2
      · right; left; exact ⟨⟨hx.1, le_of_not_ge hx0⟩, ⟨hy0, hy.2⟩⟩
      · right; right; left; exact ⟨⟨hx.1, le_of_not_ge hx0⟩, ⟨hy.1, le_of_not_ge hy0⟩⟩
  have hQ2 : (∫ p in Q2, tentWeight2D p) = 1 / 4 := by
    dsimp only [Q2]
    rw [integral_rect_tentWeight2D, integral_Icc_tent1D_nonpos_half,
      integral_Icc_tent1D_nonneg_half]; norm_num
  have hQ3 : (∫ p in Q3, tentWeight2D p) = 1 / 4 := by
    dsimp only [Q3]; rw [integral_rect_tentWeight2D, integral_Icc_tent1D_nonpos_half]; norm_num
  have hQ4 : (∫ p in Q4, tentWeight2D p) = 1 / 4 := by
    dsimp only [Q4]
    rw [integral_rect_tentWeight2D, integral_Icc_tent1D_nonneg_half,
      integral_Icc_tent1D_nonpos_half]; norm_num
  have hT1 : (∫ p in T1, tentWeight2D p) = 5 / 24 := by
    dsimp only [T1, Q1]
    rw [integral_quad1_line_le ⟨zero_lt_one, le_rfl⟩ ⟨zero_lt_one, le_rfl⟩]
    ring
  have hT1m : MeasurableSet T1 := (measurableSet_planarInSet 1 1).inter (measurableSet_rect 0 1 0 1)
  have hQ2U : Q2 ⊆ unitBox2D := rect_subset_unitBox2D le_rfl zero_le_one (by norm_num) le_rfl
  have hQ3U : Q3 ⊆ unitBox2D := rect_subset_unitBox2D le_rfl zero_le_one le_rfl zero_le_one
  have hQ4U : Q4 ⊆ unitBox2D := rect_subset_unitBox2D (by norm_num) le_rfl le_rfl zero_le_one
  have hT1U : T1 ⊆ unitBox2D := fun _ h ↦ h.1.1
  have hmono := setIntegral_tent_mono (measurableSet_planarInSet θx θy)
    (hT1m.union ((measurableSet_rect (-1) 0 0 1).union
      ((measurableSet_rect (-1) 0 (-1) 0).union (measurableSet_rect 0 1 (-1) 0))))
    hsub (union_subset hT1U (union_subset hQ2U (union_subset hQ3U hQ4U)))
  have hu1 := setIntegral_tent_union_le hT1m
    ((measurableSet_rect (-1) 0 0 1).union
      ((measurableSet_rect (-1) 0 (-1) 0).union (measurableSet_rect 0 1 (-1) 0)))
    hT1U (union_subset hQ2U (union_subset hQ3U hQ4U))
  have hu2 := setIntegral_tent_union_le (measurableSet_rect (-1) 0 0 1)
    ((measurableSet_rect (-1) 0 (-1) 0).union (measurableSet_rect 0 1 (-1) 0))
    hQ2U (union_subset hQ3U hQ4U)
  have hu3 := setIntegral_tent_union_le
    (measurableSet_rect (-1) 0 (-1) 0) (measurableSet_rect 0 1 (-1) 0) hQ3U hQ4U
  rw [planarLineRhsRatio2D_def]
  change (∫ p in planarInSet θx θy, tentWeight2D p) ≤ 23 / 24
  linarith

/-- Figure 7c, narrow degradation band: whenever both `θx` and `θy`
lie in `(23 / 24, 1)` (so `(θx + θy) / 2 > 23 / 24 ≥ δ̄(θx, θy)`), the RHS-affected linear scheme
has strictly larger combined leading error coefficient than the exact-RHS linear scheme. -/
theorem linear2DRhs_degrades_near_one {θx θy : ℝ}
    (hθx : θx ∈ Ioo (23 / 24 : ℝ) 1) (hθy : θy ∈ Ioo (23 / 24 : ℝ) 1) :
    |linear2DLeadingCoeff θx + linear2DLeadingCoeff θy| <
      |linear2DRhsLeadingCoeff θx (planarLineRhsRatio2D θx θy) +
        linear2DRhsLeadingCoeff θy (planarLineRhsRatio2D θx θy)| := by
  have hδ : planarLineRhsRatio2D θx θy ≤ 23 / 24 :=
    planarLineRhsRatio2D_le_23_div_24
      ⟨by linarith [hθx.1], hθx.2.le⟩ ⟨by linarith [hθy.1], hθy.2.le⟩
  simp only [linear2DLeadingCoeff_apply, linear2DRhsLeadingCoeff_apply]
  have hpos : 0 < (1 - θx) / 2 + (1 - θy) / 2 := by linarith [hθx.2, hθy.2]
  have hneg :
      (1 - θx) / 2 + planarLineRhsRatio2D θx θy - 1 +
        ((1 - θy) / 2 + planarLineRhsRatio2D θx θy - 1) < 0 := by
    linarith [hθx.1, hθy.1]
  rw [abs_of_pos hpos, abs_of_neg hneg]
  linarith [hθx.1, hθy.1]

/-- Concrete witness in the narrow degradation band of Figure 7c: at `θx = θy = 99 / 100`, RHS
inaccuracies increase the combined linear leading truncation coefficient. -/
theorem linear2DRhs_degrades_at_99_div_100 :
    |linear2DLeadingCoeff (99 / 100) + linear2DLeadingCoeff (99 / 100)| <
      |linear2DRhsLeadingCoeff (99 / 100) (planarLineRhsRatio2D (99 / 100) (99 / 100)) +
        linear2DRhsLeadingCoeff (99 / 100) (planarLineRhsRatio2D (99 / 100) (99 / 100))| :=
  linear2DRhs_degrades_near_one ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-- Figure 7c, bulk improvement region: for all
`θx, θy ∈ (0, 9 / 10]`, PIC RHS inaccuracies strictly reduce the combined leading truncation
error coefficient of the 2D linear scheme. -/
theorem linear2DRhs_improves_sum_on_Ioc {θx θy : ℝ}
    (hθx : θx ∈ Ioc (0 : ℝ) (9 / 10)) (hθy : θy ∈ Ioc (0 : ℝ) (9 / 10)) :
    |linear2DRhsLeadingCoeff θx (planarLineRhsRatio2D θx θy) +
        linear2DRhsLeadingCoeff θy (planarLineRhsRatio2D θx θy)| <
      |linear2DLeadingCoeff θx + linear2DLeadingCoeff θy| := by
  have hθx1 : θx ∈ Ioc (0 : ℝ) 1 := ⟨hθx.1, by linarith [hθx.2]⟩
  have hθy1 : θy ∈ Ioc (0 : ℝ) 1 := ⟨hθy.1, by linarith [hθy.2]⟩
  have hδ_le : planarLineRhsRatio2D θx θy ≤ 23 / 24 :=
    planarLineRhsRatio2D_le_23_div_24 hθx1 hθy1
  let Q1 : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let R2 : Set (ℝ × ℝ) := Icc (-1 : ℝ) 0 ×ˢ Icc θy 1
  let R4 : Set (ℝ × ℝ) := Icc θx 1 ×ˢ Icc (-1 : ℝ) 0
  have hsub : planarOutSet θx θy ⊆ (planarOutSet θx θy ∩ Q1) ∪ (R2 ∪ R4) := by
    intro p hp
    rcases hp with ⟨⟨hx, hy⟩, hline⟩
    by_cases hx0 : 0 ≤ p.1
    · by_cases hy0 : 0 ≤ p.2
      · left
        exact ⟨⟨⟨hx, hy⟩, hline⟩, ⟨hx0, hx.2⟩, ⟨hy0, hy.2⟩⟩
      · right; right
        have hp2_le : p.2 / θy ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hy0) hθy.1.le
        have hx_gt : θx < p.1 := (one_lt_div hθx.1).mp (by linarith)
        exact ⟨⟨hx_gt.le, hx.2⟩, ⟨hy.1, le_of_not_ge hy0⟩⟩
    · by_cases hy0 : 0 ≤ p.2
      · right; left
        have hp1_le : p.1 / θx ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx0) hθx.1.le
        have hy_gt : θy < p.2 := (one_lt_div hθy.1).mp (by linarith)
        exact ⟨⟨hx.1, le_of_not_ge hx0⟩, ⟨hy_gt.le, hy.2⟩⟩
      · exfalso
        have hp1_le : p.1 / θx ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx0) hθx.1.le
        have hp2_le : p.2 / θy ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hy0) hθy.1.le
        linarith
  have hR2 : (∫ p in R2, tentWeight2D p) = (1 - θy) ^ 2 / 4 := by
    dsimp only [R2]
    rw [integral_rect_tentWeight2D, integral_Icc_tent1D_nonpos_half,
      integral_Icc_eq_intervalIntegral hθy1.2,
      intervalIntegral_one_sub_abs_nonneg hθy1.1.le hθy1.2]
    ring
  have hR4 : (∫ p in R4, tentWeight2D p) = (1 - θx) ^ 2 / 4 := by
    dsimp only [R4]
    rw [integral_rect_tentWeight2D, integral_Icc_eq_intervalIntegral hθx1.2,
      intervalIntegral_one_sub_abs_nonneg hθx1.1.le hθx1.2,
      integral_Icc_tent1D_nonpos_half]
    ring
  have hE1 :
      (∫ p in planarOutSet θx θy ∩ Q1, tentWeight2D p) =
        1 / 4 - θx * θy * (1 / 2 - (θx + θy) / 6 + θx * θy / 24) :=
    integral_quad1_line_gt hθx1 hθy1
  have hE1m : MeasurableSet (planarOutSet θx θy ∩ Q1) :=
    (measurableSet_planarOutSet θx θy).inter (measurableSet_rect 0 1 0 1)
  have hE1U : planarOutSet θx θy ∩ Q1 ⊆ unitBox2D := fun _ h ↦ h.1.1
  have hR2U : R2 ⊆ unitBox2D :=
    rect_subset_unitBox2D le_rfl zero_le_one (by linarith [hθy1.1]) le_rfl
  have hR4U : R4 ⊆ unitBox2D :=
    rect_subset_unitBox2D (by linarith [hθx1.1]) le_rfl le_rfl zero_le_one
  have hmono := setIntegral_tent_mono (measurableSet_planarOutSet θx θy)
    (hE1m.union ((measurableSet_rect (-1) 0 θy 1).union (measurableSet_rect θx 1 (-1) 0)))
    hsub (union_subset hE1U (union_subset hR2U hR4U))
  have hu1 := setIntegral_tent_union_le hE1m
    ((measurableSet_rect (-1) 0 θy 1).union (measurableSet_rect θx 1 (-1) 0))
    hE1U (union_subset hR2U hR4U)
  have hu2 := setIntegral_tent_union_le
    (measurableSet_rect (-1) 0 θy 1) (measurableSet_rect θx 1 (-1) 0) hR2U hR4U
  have hout_eq := one_sub_planarLineRhsRatio2D_eq θx θy
  have hpoly :
      0 < 6 - 6 * (θx + θy) ^ 2 + θx * θy * (24 - 4 * (θx + θy)) + θx ^ 2 * θy ^ 2 := by
    have hx0 := hθx.1
    have hy0 := hθy.1
    have hx9 := hθx.2
    have hy9 := hθy.2
    have hp0 : 0 < θx * θy := mul_pos hx0 hy0
    by_cases hs : θx + θy ≤ 9 / 10
    · nlinarith [sq_nonneg (θx * θy)]
    · push Not at hs
      have hcorner : 0 ≤ (9 / 10 - θx) * (9 / 10 - θy) :=
        mul_nonneg (sub_nonneg.mpr hx9) (sub_nonneg.mpr hy9)
      have hp_lb : 9 / 10 * (θx + θy) - 81 / 100 ≤ θx * θy := by linarith
      have hs_band : 0 ≤ (θx + θy - 9 / 10) * (9 / 5 - (θx + θy)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [sq_nonneg (θx * θy - (9 / 10 * (θx + θy) - 81 / 100))]
  have hlt_A :
      1 - planarLineRhsRatio2D θx θy < (1 - θx) / 2 + (1 - θy) / 2 := by
    linarith
  simp only [linear2DLeadingCoeff_apply, linear2DRhsLeadingCoeff_apply]
  have hA_pos : 0 < (1 - θx) / 2 + (1 - θy) / 2 := by linarith [hθx.2, hθy.2]
  rw [abs_of_pos hA_pos, abs_lt]
  constructor <;> linarith

private lemma integral_quad4_sub_2y_on {c θx : ℝ} (hc0 : c ≤ 0)
    (hgBound : ∀ y ∈ Icc c 0, θx * (1 - 2 * y) ∈ Icc (0 : ℝ) 1) :
    (∫ p in {p ∈ Icc (0 : ℝ) 1 ×ˢ Icc c 0 | θx * (1 - 2 * p.2) < p.1}, tentWeight2D p) =
      -(((1 - θx) ^ 2 / 2) * (c + c ^ 2 / 2) +
        (2 * θx * (1 - θx)) * (c ^ 2 / 2 + c ^ 3 / 3) +
        (2 * θx ^ 2) * (c ^ 3 / 3 + c ^ 4 / 4)) := by
  have hgMeas : Measurable (fun y : ℝ ↦ θx * (1 - 2 * y)) := by fun_prop
  rw [setIntegral_sub_x_gt hc0 hgMeas hgBound]
  have hcongr :
      ∀ y ∈ uIcc c 0,
        (1 - |y|) * (∫ x in (θx * (1 - 2 * y))..1, (1 - |x|)) =
          (1 + y) * ((1 - θx * (1 - 2 * y)) ^ 2 / 2) := by
    intro y hy
    rw [uIcc_of_le hc0] at hy
    rw [abs_of_nonpos hy.2,
      intervalIntegral_one_sub_abs_nonneg (hgBound y hy).1 (hgBound y hy).2]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  let F : ℝ → ℝ := fun y ↦
    ((1 - θx) ^ 2 / 2) * (y + y ^ 2 / 2) +
      (2 * θx * (1 - θx)) * (y ^ 2 / 2 + y ^ 3 / 3) +
      (2 * θx ^ 2) * (y ^ 3 / 3 + y ^ 4 / 4)
  have hderiv :
      ∀ y ∈ uIcc c 0, HasDerivAt F ((1 + y) * ((1 - θx * (1 - 2 * y)) ^ 2 / 2)) y := by
    intro y _
    have hy1 : HasDerivAt (fun t : ℝ ↦ t) 1 y := hasDerivAt_id y
    have hy2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow_nat 2 y
    have hy3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * y ^ 2) y := by
      simpa using hasDerivAt_pow_nat 3 y
    have hy4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * y ^ 3) y := by
      simpa using hasDerivAt_pow_nat 4 y
    have h1 := (hy1.fun_add (hy2.div_const 2)).const_mul ((1 - θx) ^ 2 / 2)
    have h2 := ((hy2.div_const 2).fun_add (hy3.div_const 3)).const_mul (2 * θx * (1 - θx))
    have h3 := ((hy3.div_const 3).fun_add (hy4.div_const 4)).const_mul (2 * θx ^ 2)
    convert (h1.fun_add h2).fun_add h3 using 1
    ring
  have hintCont :
      IntervalIntegrable (fun y ↦ (1 + y) * ((1 - θx * (1 - 2 * y)) ^ 2 / 2)) volume c 0 :=
    (by fun_prop : Continuous _).intervalIntegrable c 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintCont]
  dsimp only [F]
  ring

private lemma integral_quad4_sub_2y_ge_third {θx : ℝ} (hθx3 : 1 / 3 ≤ θx) (hθx1 : θx < 1) :
    (∫ p in {p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0 | θx * (1 - 2 * p.2) < p.1}, tentWeight2D p) ≥
      (1 - θx) ^ 3 * (9 * θx - 1) / (96 * θx ^ 2) := by
  have hθx0 : 0 < θx := by linarith
  let c : ℝ := -(1 - θx) / (2 * θx)
  have hc_ge : -1 ≤ c := by
    dsimp only [c]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hc_le : c ≤ 0 := by
    dsimp only [c]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  let Esub : Set (ℝ × ℝ) := {p ∈ Icc (0 : ℝ) 1 ×ˢ Icc c 0 | θx * (1 - 2 * p.2) < p.1}
  let Efull : Set (ℝ × ℝ) := {p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0 | θx * (1 - 2 * p.2) < p.1}
  have hsub : Esub ⊆ Efull := fun p ⟨⟨hx, hy⟩, hgt⟩ ↦ ⟨⟨hx, ⟨hc_ge.trans hy.1, hy.2⟩⟩, hgt⟩
  have hEsub_m : MeasurableSet Esub :=
    (measurableSet_rect 0 1 c 0).inter (measurableSet_lt (by fun_prop) measurable_fst)
  have hEfull_m : MeasurableSet Efull :=
    (measurableSet_rect 0 1 (-1) 0).inter (measurableSet_lt (by fun_prop) measurable_fst)
  have hEfull_U : Efull ⊆ unitBox2D := fun _ ⟨h, _⟩ ↦
    rect_subset_unitBox2D (by norm_num) le_rfl le_rfl zero_le_one h
  have hmono := setIntegral_tent_mono hEsub_m hEfull_m hsub hEfull_U
  have hgBound : ∀ y ∈ Icc c 0, θx * (1 - 2 * y) ∈ Icc (0 : ℝ) 1 := by
    intro y hy
    have h1 : 0 ≤ θx * (1 - 2 * y) := by nlinarith [hy.2]
    have h2 : θx * (1 - 2 * y) ≤ 1 := by
      have hy' : -(1 - θx) ≤ 2 * θx * y := by
        have := (div_le_iff₀ (by positivity : 0 < 2 * θx)).mp hy.1
        linarith
      linarith
    exact ⟨h1, h2⟩
  have heval : (∫ p in Esub, tentWeight2D p) = (1 - θx) ^ 3 * (9 * θx - 1) / (96 * θx ^ 2) := by
    rw [integral_quad4_sub_2y_on hc_le hgBound]
    dsimp only [c]
    field_simp [hθx0.ne']
    ring
  linarith

private lemma integral_quad4_sub_2y_lt_third {θx : ℝ} (hθx0 : 0 < θx) (hθx3 : θx < 1 / 3) :
    (∫ p in {p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0 | θx * (1 - 2 * p.2) < p.1}, tentWeight2D p) =
      1 / 4 - 5 * θx / 6 + 3 * θx ^ 2 / 4 := by
  have hgBound : ∀ y ∈ Icc (-1 : ℝ) 0, θx * (1 - 2 * y) ∈ Icc (0 : ℝ) 1 := by
    intro y hy
    exact ⟨by nlinarith [hy.2], by nlinarith [hy.1]⟩
  rw [integral_quad4_sub_2y_on (by norm_num) hgBound]
  ring

/-- Strict lower bound `1 - δ̄(θx, θy) > (1 - θx) / 4` for all `θx ∈ (0, 1)` and `θy ∈ (0, 1]`. -/
theorem one_sub_planarLineRhsRatio2D_gt_quarter {θx θy : ℝ}
    (hθx : θx ∈ Ioo (0 : ℝ) 1) (hθy : θy ∈ Ioc (0 : ℝ) 1) :
    (1 - θx) / 4 < 1 - planarLineRhsRatio2D θx θy := by
  rw [one_sub_planarLineRhsRatio2D_eq]
  have hθx1 : θx ∈ Ioc (0 : ℝ) 1 := ⟨hθx.1, hθx.2.le⟩
  let Q1 : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  by_cases hhalf : θy ≤ 1 / 2
  · have hE1 := integral_quad1_line_gt hθx1 hθy
    have hmono := setIntegral_tent_mono
      ((measurableSet_planarOutSet θx θy).inter (measurableSet_rect 0 1 0 1))
      (measurableSet_planarOutSet θx θy) inter_subset_left (fun _ h ↦ h.1)
    have hprod_lt : θx * θy * (1 / 2 - (θx + θy) / 6 + θx * θy / 24) < θx / 4 := by
      have h1 : 1 / 2 - (θx + θy) / 6 + θx * θy / 24 < 1 / 2 := by
        nlinarith [hθx.1, hθx.2, hθy.1]
      have h2 : θx * θy * (1 / 2 - (θx + θy) / 6 + θx * θy / 24) < θx * θy * (1 / 2) :=
        mul_lt_mul_of_pos_left h1 (mul_pos hθx.1 hθy.1)
      nlinarith [hθx.1]
    linarith
  · push Not at hhalf
    let E1 : Set (ℝ × ℝ) := planarOutSet θx 1 ∩ Q1
    let E1' : Set (ℝ × ℝ) := {p ∈ Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 | 1 < p.1 / θx + p.2}
    let Z0 : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 0
    let E4 : Set (ℝ × ℝ) :=
      {p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0 | θx * (1 - 2 * p.2) < p.1}
    have hE1_sub : E1 ⊆ E1' ∪ Z0 := by
      intro p ⟨⟨_, hline⟩, ⟨hx, hy⟩⟩
      by_cases hy0 : p.2 = 0
      · right
        exact ⟨hx, ⟨le_of_eq hy0.symm, le_of_eq hy0⟩⟩
      · left
        have hy_pos : 0 < p.2 := lt_of_le_of_ne hy.1 (Ne.symm hy0)
        refine ⟨⟨hx, ⟨hy_pos, hy.2⟩⟩, ?_⟩
        simpa using hline
    have hZ0 : (∫ p in Z0, tentWeight2D p) = 0 := by
      dsimp only [Z0]
      rw [integral_rect_tentWeight2D, integral_Icc_eq_intervalIntegral le_rfl,
        intervalIntegral.integral_same, mul_zero]
    have hE1m : MeasurableSet E1 :=
      (measurableSet_planarOutSet θx 1).inter (measurableSet_rect 0 1 0 1)
    have hE1'm : MeasurableSet E1' :=
      (measurableSet_Icc.prod measurableSet_Ioc).inter
        (measurableSet_lt measurable_const ((measurable_fst.div_const θx).add measurable_snd))
    have hE4m : MeasurableSet E4 :=
      (measurableSet_rect 0 1 (-1) 0).inter (measurableSet_lt (by fun_prop) measurable_fst)
    have hE1'U : E1' ⊆ unitBox2D := fun _ ⟨⟨hx, hy⟩, _⟩ ↦
      ⟨⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx.1, hx.2⟩,
        ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hy.1.le, hy.2⟩⟩
    have hZ0U : Z0 ⊆ unitBox2D :=
      rect_subset_unitBox2D (by norm_num) le_rfl (by norm_num) zero_le_one
    have hE4U : E4 ⊆ unitBox2D := fun _ ⟨h, _⟩ ↦
      rect_subset_unitBox2D (by norm_num) le_rfl le_rfl zero_le_one h
    have hE1_le : (∫ p in E1, tentWeight2D p) ≤ ∫ p in E1', tentWeight2D p := by
      have hm := setIntegral_tent_mono hE1m
        (hE1'm.union (measurableSet_rect 0 1 0 0)) hE1_sub (union_subset hE1'U hZ0U)
      have hu := setIntegral_tent_union_le hE1'm (measurableSet_rect 0 1 0 0) hE1'U hZ0U
      linarith
    have hE1'_sub_out : E1' ⊆ planarOutSet θx θy := by
      intro p ⟨⟨hx, hy⟩, hline⟩
      have hy_le : p.2 ≤ p.2 / θy := le_div_self hy.1.le hθy.1 hθy.2
      exact ⟨hE1'U ⟨⟨hx, hy⟩, hline⟩, by linarith⟩
    have hE4_sub_out : E4 ⊆ planarOutSet θx θy := by
      intro p ⟨⟨hx, hy⟩, hgt⟩
      have h1 : 1 < p.1 / θx + 2 * p.2 := by
        have hdiv : 1 - 2 * p.2 < p.1 / θx := (lt_div_iff₀' hθx.1).mpr hgt
        linarith
      have h2 : 2 * p.2 ≤ p.2 / θy := by
        rw [le_div_iff₀ hθy.1]
        nlinarith [hy.2]
      exact ⟨hE4U ⟨⟨hx, hy⟩, hgt⟩, by linarith⟩
    have hdisj : Disjoint E1' E4 := by
      rw [disjoint_left]
      intro p h1 h4
      exact not_lt_of_ge h4.1.2.2 h1.1.2.1
    have hunion_int :
        (∫ p in E1' ∪ E4, tentWeight2D p) =
          (∫ p in E1', tentWeight2D p) + ∫ p in E4, tentWeight2D p :=
      MeasureTheory.setIntegral_union hdisj hE4m
        (integrableOn_tentWeight2D_unitBox2D.mono_set hE1'U)
        (integrableOn_tentWeight2D_unitBox2D.mono_set hE4U)
    have hmono_out := setIntegral_tent_mono (hE1'm.union hE4m)
      (measurableSet_planarOutSet θx θy) (union_subset hE1'_sub_out hE4_sub_out) (fun _ h ↦ h.1)
    have hE1_val : (∫ p in E1, tentWeight2D p) = 1 / 4 - (θx / 3 - θx ^ 2 / 8) := by
      rw [integral_quad1_line_gt hθx1 ⟨zero_lt_one, le_rfl⟩]
      ring
    by_cases hthird : 1 / 3 ≤ θx
    · have hE4_ge := integral_quad4_sub_2y_ge_third hthird hθx.2
      have hpos_num : 0 < 3 * θx ^ 4 + 20 * θx ^ 3 - 30 * θx ^ 2 + 12 * θx - 1 := by
        let u : ℝ := 3 * θx - 1
        have hu : 0 ≤ u := by dsimp only [u]; linarith
        have hid :
            27 * (3 * θx ^ 4 + 20 * θx ^ 3 - 30 * θx ^ 2 + 12 * θx - 1) =
              u ^ 4 + 24 * u * (u - 3 / 4) ^ 2 + 12 * (u - 43 / 48) ^ 2 + 455 / 192 := by
          dsimp only [u]
          ring
        nlinarith [sq_nonneg u, sq_nonneg (u ^ 2), sq_nonneg (u - 3 / 4), sq_nonneg (u - 43 / 48)]
      have hpos_frac :
          0 < (3 * θx ^ 4 + 20 * θx ^ 3 - 30 * θx ^ 2 + 12 * θx - 1) / (96 * θx ^ 2) :=
        div_pos hpos_num (by positivity)
      have hid_alg :
          1 / 4 - (θx / 3 - θx ^ 2 / 8) + (1 - θx) ^ 3 * (9 * θx - 1) / (96 * θx ^ 2) -
            (1 - θx) / 4 =
            (3 * θx ^ 4 + 20 * θx ^ 3 - 30 * θx ^ 2 + 12 * θx - 1) / (96 * θx ^ 2) := by
        field_simp [hθx.1.ne']
        ring
      linarith
    · push Not at hthird
      have hE4_val := integral_quad4_sub_2y_lt_third hθx.1 hthird
      have hpos_quad : 0 < 7 / 8 * θx ^ 2 - 11 / 12 * θx + 1 / 4 := by
        nlinarith [sq_nonneg (θx - 11 / 21)]
      linarith

private lemma abs_sub_lt_of_half_lt {a u : ℝ} (ha : 0 < a) (hu : a / 2 < u) :
    |a - u| < u := by
  rw [abs_lt]
  constructor <;> linarith

/-- Figure 8a: across `(0, 1) × (0, 1)`, the `∂²φ/∂x²` leading error
coefficient of the RHS-affected linear scheme is strictly smaller in magnitude than that of the
RHS-affected quadratic scheme. -/
theorem linear2DRhs_dominates_quadratic2DRhs_x {θx θy : ℝ}
    (hθx : θx ∈ Ioo (0 : ℝ) 1) (hθy : θy ∈ Ioo (0 : ℝ) 1) :
    |linear2DRhsLeadingCoeff θx (planarLineRhsRatio2D θx θy)| <
      |quadratic2DRhsLeadingCoeff (planarLineRhsRatio2D θx θy)| := by
  have hgt := one_sub_planarLineRhsRatio2D_gt_quarter hθx ⟨hθy.1, hθy.2.le⟩
  have ha : 0 < (1 - θx) / 2 := by linarith [hθx.2]
  have hu : 0 < 1 - planarLineRhsRatio2D θx θy := by linarith
  simp only [linear2DRhsLeadingCoeff_apply, quadratic2DRhsLeadingCoeff_apply]
  have habs_q : |planarLineRhsRatio2D θx θy - 1| = 1 - planarLineRhsRatio2D θx θy := by
    rw [abs_of_neg (by linarith)]
    ring
  rw [habs_q]
  have hmain := abs_sub_lt_of_half_lt ha
    (by linarith : ((1 - θx) / 2) / 2 < 1 - planarLineRhsRatio2D θx θy)
  convert hmain using 2
  ring

/-- Figure 8b: across `(0, 1) × (0, 1)`, the `∂²φ/∂y²` leading error
coefficient of the RHS-affected linear scheme is strictly smaller in magnitude than that of the
RHS-affected quadratic scheme. -/
theorem linear2DRhs_dominates_quadratic2DRhs_y {θx θy : ℝ}
    (hθx : θx ∈ Ioo (0 : ℝ) 1) (hθy : θy ∈ Ioo (0 : ℝ) 1) :
    |linear2DRhsLeadingCoeff θy (planarLineRhsRatio2D θx θy)| <
      |quadratic2DRhsLeadingCoeff (planarLineRhsRatio2D θx θy)| := by
  rw [planarLineRhsRatio2D_comm θx θy]
  exact linear2DRhs_dominates_quadratic2DRhs_x hθy hθx

/-- Figure 8c: across `(0, 1) × (0, 1)`, under `∂²φ/∂x² ≈ ∂²φ/∂y²`,
the combined leading boundary truncation coefficient of the RHS-affected linear scheme is strictly
smaller in magnitude than that of the RHS-affected quadratic scheme. -/
theorem linear2DRhs_dominates_quadratic2DRhs_sum {θx θy : ℝ}
    (hθx : θx ∈ Ioo (0 : ℝ) 1) (hθy : θy ∈ Ioo (0 : ℝ) 1) :
    |linear2DRhsLeadingCoeff θx (planarLineRhsRatio2D θx θy) +
        linear2DRhsLeadingCoeff θy (planarLineRhsRatio2D θx θy)| <
      |2 * quadratic2DRhsLeadingCoeff (planarLineRhsRatio2D θx θy)| := by
  have hgx := one_sub_planarLineRhsRatio2D_gt_quarter hθx ⟨hθy.1, hθy.2.le⟩
  have hgy : (1 - θy) / 4 < 1 - planarLineRhsRatio2D θx θy := by
    rw [planarLineRhsRatio2D_comm θx θy]
    exact one_sub_planarLineRhsRatio2D_gt_quarter hθy ⟨hθx.1, hθx.2.le⟩
  have ha : 0 < (1 - θx) / 2 + (1 - θy) / 2 := by linarith [hθx.2, hθy.2]
  have hu : 0 < 2 * (1 - planarLineRhsRatio2D θx θy) := by linarith
  simp only [linear2DRhsLeadingCoeff_apply, quadratic2DRhsLeadingCoeff_apply]
  have habs_q :
      |2 * (planarLineRhsRatio2D θx θy - 1)| = 2 * (1 - planarLineRhsRatio2D θx θy) := by
    rw [abs_of_neg (by linarith)]
    ring
  rw [habs_q]
  have hmain := abs_sub_lt_of_half_lt ha
    (by linarith : ((1 - θx) / 2 + (1 - θy) / 2) / 2 < 2 * (1 - planarLineRhsRatio2D θx θy))
  convert hmain using 2
  ring

end PlanarLineRhsRatio2D

/-! ### Section 4: Analytical Benchmark Solutions and Quadratic Exactness -/

section BenchmarkSolutions

private lemma iteratedDeriv_two_eq_deriv_deriv (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 f x = deriv (deriv f) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- Section 4, Test Case 1: `φ(x) = 4 x² sin(2π x)` satisfies `d²φ/dx² = b(x)` identically
on `ℝ`. -/
theorem testSolution1D_poisson_eq (x : ℝ) :
    iteratedDeriv 2 testSolution1D x = testRhs1D x := by
  have h1 :
      deriv testSolution1D =
        fun t : ℝ ↦
          8 * t * Real.sin (2 * Real.pi * t) +
            8 * Real.pi * t ^ 2 * Real.cos (2 * Real.pi * t) := by
    ext t
    have hd1 : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 2) (8 * t) t := by
      convert (hasDerivAt_pow_nat 2 t).const_mul 4 using 1
      ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
        (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (2 * Real.pi)).sin
    have hd :
        HasDerivAt (fun s : ℝ ↦ 4 * s ^ 2 * Real.sin (2 * Real.pi * s))
          (8 * t * Real.sin (2 * Real.pi * t) +
            8 * Real.pi * t ^ 2 * Real.cos (2 * Real.pi * t)) t := by
      convert hd1.fun_mul hd2 using 1
      ring
    have hsol : testSolution1D = fun s : ℝ ↦ 4 * s ^ 2 * Real.sin (2 * Real.pi * s) :=
      funext testSolution1D_apply
    rw [hsol]
    exact hd.deriv
  rw [iteratedDeriv_two_eq_deriv_deriv, h1]
  have ha :
      HasDerivAt (fun t : ℝ ↦ 8 * t * Real.sin (2 * Real.pi * t))
        (8 * Real.sin (2 * Real.pi * x) + 16 * Real.pi * x * Real.cos (2 * Real.pi * x)) x := by
    have h1a : HasDerivAt (fun s : ℝ ↦ 8 * s) 8 x := by
      simpa using (hasDerivAt_id x).const_mul 8
    have h2a : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
        (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (2 * Real.pi)).sin
    convert h1a.fun_mul h2a using 1
    ring
  have hb :
      HasDerivAt (fun t : ℝ ↦ 8 * Real.pi * t ^ 2 * Real.cos (2 * Real.pi * t))
        (16 * Real.pi * x * Real.cos (2 * Real.pi * x) -
          16 * Real.pi ^ 2 * x ^ 2 * Real.sin (2 * Real.pi * x)) x := by
    have h1b : HasDerivAt (fun s : ℝ ↦ 8 * Real.pi * s ^ 2) (16 * Real.pi * x) x := by
      convert (hasDerivAt_pow_nat 2 x).const_mul (8 * Real.pi) using 1
      ring
    have h2b : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s))
        (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (2 * Real.pi)).cos
    convert h1b.fun_mul h2b using 1
    ring
  rw [(ha.fun_add hb).deriv, testRhs1D_apply]
  ring

/-- The denominator `(x + 2)² + (y - 2)²` of the 2D starfish-domain benchmark solution is strictly
positive on the computational square `[-1, 1] × [-1, 1]`. -/
theorem testSolution2D_denom_pos {p : ℝ × ℝ}
    (hp : p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    0 < (p.1 + 2) ^ 2 + (p.2 - 2) ^ 2 := by
  rcases hp with ⟨⟨hx1, _⟩, ⟨_, hy2⟩⟩
  nlinarith

private lemma second_deriv_shift_sq_inv (a c x0 : ℝ) (h0 : (x0 + a) ^ 2 + c ^ 2 ≠ 0) :
    iteratedDeriv 2 (fun t : ℝ ↦ ((t + a) ^ 2 + c ^ 2)⁻¹) x0 =
      (6 * (x0 + a) ^ 2 - 2 * c ^ 2) / ((x0 + a) ^ 2 + c ^ 2) ^ 3 := by
  have hcont : Continuous (fun t : ℝ ↦ (t + a) ^ 2 + c ^ 2) := by fun_prop
  have hev_ne : ∀ᶠ t in 𝓝 x0, (t + a) ^ 2 + c ^ 2 ≠ 0 :=
    hcont.continuousAt.eventually_ne h0
  have hev_deriv :
      deriv (fun t : ℝ ↦ ((t + a) ^ 2 + c ^ 2)⁻¹) =ᶠ[𝓝 x0]
        fun t : ℝ ↦ (-2 * (t + a)) / ((t + a) ^ 2 + c ^ 2) ^ 2 := by
    filter_upwards [hev_ne] with t ht
    have hbase : HasDerivAt (fun s : ℝ ↦ (s + a) ^ 2 + c ^ 2) (2 * (t + a)) t := by
      convert (((hasDerivAt_id t).add_const a).fun_pow 2).add_const (c ^ 2) using 1
      · ext s; simp
      · simp
    have hinv : HasDerivAt (fun s : ℝ ↦ ((s + a) ^ 2 + c ^ 2)⁻¹)
        (-(2 * (t + a)) / ((t + a) ^ 2 + c ^ 2) ^ 2) t := hbase.inv ht
    rw [hinv.deriv]
    field_simp [ht]
  rw [iteratedDeriv_two_eq_deriv_deriv, hev_deriv.deriv_eq]
  have hnum : HasDerivAt (fun t : ℝ ↦ -2 * (t + a)) (-2) x0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t + a) 1 x0 := (hasDerivAt_id x0).add_const a
    simpa using h1.const_mul (-2)
  have hden :
      HasDerivAt (fun t : ℝ ↦ ((t + a) ^ 2 + c ^ 2) ^ 2)
        (2 * ((x0 + a) ^ 2 + c ^ 2) * (2 * (x0 + a))) x0 := by
    have hbase : HasDerivAt (fun s : ℝ ↦ (s + a) ^ 2 + c ^ 2) (2 * (x0 + a)) x0 := by
      convert (((hasDerivAt_id x0).add_const a).fun_pow 2).add_const (c ^ 2) using 1
      · ext s; simp
      · simp
    convert hbase.fun_pow 2 using 1
    simp
  have hden_ne : ((x0 + a) ^ 2 + c ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h0
  rw [(hnum.fun_div hden hden_ne).deriv]
  field_simp [h0]
  ring

/-- Section 4, Test Case 2: on `ℝ² \ {(-2, 2)}`, `φ(x, y) = ((x + 2)² + (y - 2)²)⁻¹` satisfies
`∂²φ/∂x² + ∂²φ/∂y² = 4 / (8 + 4x + x² - 4y + y²)²`. -/
theorem testSolution2D_poisson_eq {p : ℝ × ℝ} (hp : (p.1 + 2) ^ 2 + (p.2 - 2) ^ 2 ≠ 0) :
    iteratedDeriv 2 (fun x ↦ testSolution2D (x, p.2)) p.1 +
      iteratedDeriv 2 (fun y ↦ testSolution2D (p.1, y)) p.2 =
      testRhs2D p := by
  have hx :
      (fun x ↦ testSolution2D (x, p.2)) =
        fun x ↦ ((x + 2) ^ 2 + (p.2 - 2) ^ 2)⁻¹ := by
    ext x
    simp [testSolution2D_apply]
  have hy :
      (fun y ↦ testSolution2D (p.1, y)) =
        fun y ↦ ((y + (-2)) ^ 2 + (p.1 + 2) ^ 2)⁻¹ := by
    ext y
    simp only [testSolution2D_apply]
    ring_nf
  have hp' : (p.2 + (-2)) ^ 2 + (p.1 + 2) ^ 2 ≠ 0 := by
    convert hp using 1
    ring
  rw [hx, hy, second_deriv_shift_sq_inv 2 (p.2 - 2) p.1 hp,
    second_deriv_shift_sq_inv (-2) (p.1 + 2) p.2 hp', testRhs2D_apply]
  have hden : 8 + 4 * p.1 + p.1 ^ 2 - 4 * p.2 + p.2 ^ 2 = (p.1 + 2) ^ 2 + (p.2 - 2) ^ 2 := by
    ring
  have hden2 : (p.2 + (-2)) ^ 2 + (p.1 + 2) ^ 2 = (p.1 + 2) ^ 2 + (p.2 - 2) ^ 2 := by
    ring
  rw [hden, hden2]
  field_simp [hp]
  ring

private lemma second_deriv_exp_neg_sq_sub (c t0 : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ Real.exp (-t ^ 2 - c)) t0 =
      (4 * t0 ^ 2 - 2) * Real.exp (-t0 ^ 2 - c) := by
  have h1 :
      deriv (fun t : ℝ ↦ Real.exp (-t ^ 2 - c)) =
        fun t : ℝ ↦ (-2 * t) * Real.exp (-t ^ 2 - c) := by
    ext t
    have hexp : HasDerivAt (fun s : ℝ ↦ -s ^ 2 - c) (-2 * t) t := by
      convert (((hasDerivAt_id t).fun_pow 2).neg.sub_const c) using 1
      · ext s; simp
      · simp
    rw [hexp.exp.deriv]
    ring
  rw [iteratedDeriv_two_eq_deriv_deriv, h1]
  have hd1 : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) t0 := by
    simpa using (hasDerivAt_id t0).const_mul (-2)
  have hd2 :
      HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 - c))
        (Real.exp (-t0 ^ 2 - c) * (-2 * t0)) t0 := by
    convert (((hasDerivAt_id t0).fun_pow 2).neg.sub_const c).exp using 1
    · ext s; simp
    · simp
  rw [(hd1.fun_mul hd2).deriv]
  ring

private lemma testSolution3D_term (x : Fin 3 → ℝ) (d : Fin 3) :
    iteratedDeriv 2 (fun t ↦ testSolution3D (Function.update x d t)) (x d) =
      (4 * (x d) ^ 2 - 2) * Real.exp (-(x 0) ^ 2 - (x 1) ^ 2 - (x 2) ^ 2) := by
  fin_cases d <;> dsimp only
  · have h : (fun t ↦ testSolution3D (Function.update x ⟨0, by omega⟩ t)) =
        fun t ↦ Real.exp (-t ^ 2 - ((x 1) ^ 2 + (x 2) ^ 2)) := by
      ext t; simp [testSolution3D_apply]; ring
    have hi : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
    rw [h, second_deriv_exp_neg_sq_sub, hi]; congr 2; ring
  · have h : (fun t ↦ testSolution3D (Function.update x ⟨1, by omega⟩ t)) =
        fun t ↦ Real.exp (-t ^ 2 - ((x 0) ^ 2 + (x 2) ^ 2)) := by
      ext t; simp [testSolution3D_apply]; ring
    have hi : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
    rw [h, second_deriv_exp_neg_sq_sub, hi]; congr 2; ring
  · have h : (fun t ↦ testSolution3D (Function.update x ⟨2, by omega⟩ t)) =
        fun t ↦ Real.exp (-t ^ 2 - ((x 0) ^ 2 + (x 1) ^ 2)) := by
      ext t; simp [testSolution3D_apply]; ring
    have hi : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
    rw [h, second_deriv_exp_neg_sq_sub, hi]; congr 2; ring

/-- Section 4, Test Case 3: `φ(x, y, z) = exp(-x² - y² - z²)` satisfies
`∂²φ/∂x² + ∂²φ/∂y² + ∂²φ/∂z² = exp(-x² - y² - z²)(4x² + 4y² + 4z² - 6)` identically on `ℝ³`. -/
theorem testSolution3D_poisson_eq (x : Fin 3 → ℝ) :
    ∑ d : Fin 3,
      iteratedDeriv 2 (fun t ↦ testSolution3D (Function.update x d t)) (x d) =
      testRhs3D x := by
  simp only [testSolution3D_term, Fin.sum_univ_three, testRhs3D_apply]
  ring

/-- Section 4.2.2 (Table 3): on the quadratic polynomial `φ(x, y) = x² + y²` (`∇²φ = 4`), the
quadratic embedded 2D Laplacian is exact (`L φ = 4`, zero truncation error) at every interior and
near-boundary node. -/
theorem embeddedLaplacian2D_quadratic_exact_on_sq {Δ θx θy : ℝ} (hΔ : Δ ≠ 0)
    (hθx : θx ≠ 0) (hθx1 : 1 + θx ≠ 0) (hθy : θy ≠ 0) (hθy1 : 1 + θy ≠ 0) (x0 y0 : ℝ) :
    embeddedLaplacian2D .quadratic Δ θx θy x0 y0 (fun p ↦ p.1 ^ 2 + p.2 ^ 2) = 4 := by
  have hΔ2 : Δ ^ 2 ≠ 0 := pow_ne_zero 2 hΔ
  have hθxsq : θx ^ 2 + θx = θx * (1 + θx) := by ring
  have hθysq : θy ^ 2 + θy = θy * (1 + θy) := by ring
  simp only [embeddedLaplacian2D_def, schemeGhost_quadratic, quadraticGhost_apply, hθxsq, hθysq]
  field_simp [hΔ2, hθx, hθx1, hθy, hθy1]
  ring

/-- Section 4.2.2 (Table 3): on `φ(x, y) = x² + y²` (`∇²φ = 4`), the linear embedded 2D Laplacian
incurs the exact zeroth-order boundary truncation error `(1 - θx) + (1 - θy)`. -/
theorem embeddedLaplacian2D_linear_error_on_sq {Δ θx θy : ℝ} (hΔ : Δ ≠ 0)
    (hθx : θx ≠ 0) (hθy : θy ≠ 0) (x0 y0 : ℝ) :
    4 - embeddedLaplacian2D .linear Δ θx θy x0 y0 (fun p ↦ p.1 ^ 2 + p.2 ^ 2) =
      (1 - θx) + (1 - θy) := by
  have hΔ2 : Δ ^ 2 ≠ 0 := pow_ne_zero 2 hΔ
  simp only [embeddedLaplacian2D_def, schemeGhost_linear, linearGhost_apply]
  field_simp [hΔ2, hθx, hθy]
  ring

end BenchmarkSolutions

end Papers.arxiv_2510_17580

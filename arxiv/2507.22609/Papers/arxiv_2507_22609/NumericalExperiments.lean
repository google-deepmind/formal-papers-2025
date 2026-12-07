module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Pezzella, "A Structure-Preserving
   Rational Integrator for the Replicator Dynamics on the Probability Simplex",
   arXiv:2507.22609, https://arxiv.org/abs/2507.22609, DOI:
   https://doi.org/10.1016/j.cnsns.2025.109425. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2507_22609.AdaptiveController
public import Papers.arxiv_2507_22609.DiscreteQuotientRule

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Benchmark Models, Residual Functionals, and Errata Verification

Formalization of the Section 5 benchmark models, numerical error/residual indicators, sharp
structural bounds, and verified errata counterexamples for `arXiv:2507.22609v1`:

1. **Test 1 (Rock–Paper–Scissors, `eq:Test 1`)**:
   the `3 × 3` skew-symmetric payoff matrix `Papers.arxiv_2507_22609.rpsMatrix`, linear fitness
   `Papers.arxiv_2507_22609.rpsFitness`, `C^∞` regularity, vanishing mean fitness, unique
   internal equilibrium `Papers.arxiv_2507_22609.rpsEquilibrium`, continuous coordinate-product
   conservation law, global quadratic/linear convergence of `rationalIterate`/`auxIterate`, and the
   Section 5 mean `l²` error `Papers.arxiv_2507_22609.meanL2Error` and
   `Papers.arxiv_2507_22609.experimentalOrder`.
2. **Compiled-proof errata counterexamples and sharp repairs**:
   - **Erratum 1 (`main.tex` line 410, `eq_tmp_1`)**: proves the sharp third-order bound on the
     normalization denominator (`Papers.arxiv_2507_22609.abs_rationalStep_denom_sub_one_le`,
     `C¹`) and unnormalized half-stage numerator
     (`Papers.arxiv_2507_22609.abs_unnormalized_halfStage_sub_sol_le`, `C²`), and proves by an
     explicit interior RPS counterexample (`rpsErrataPoint`) that evaluating at `x(t_n)` instead of
     `η(x(t_n))` leaves an `O(h²)` discrepancy `(5/144) h²`.
   - **Erratum 2 (`main.tex` line 505)**: proves by the same interior RPS counterexample that
     `auxStep` has unit step weight `1` rather than `1 / 2` in its `O(h)` Taylor term (paired
     with the corrected `O(h²)` expansion `Papers.arxiv_2507_22609.norm_auxStep_sub_taylor1_le`).
3. **Test 2 (Nonlinear multi-equilibrium benchmark, `eq:Test 2`)**:
   defines `Papers.arxiv_2507_22609.test2Fitness`, proves continuity on
   `ODE.massSimplex (Fin 3) 1` and smoothness on the open positive simplex, verifies both internal
   equilibria `Papers.arxiv_2507_22609.test2Equilibrium1` (`f* = 3`) and
   `Papers.arxiv_2507_22609.test2Equilibrium2` (`f* = 0`), and proves zero equilibrium distance
   `Papers.arxiv_2507_22609.equilibriumL1Distance` along `rationalIterate`.
4. **Test 3 (Six-species discrete quotient rule, `eq:Test 3` & `eq:residual average`)**:
   defines `Papers.arxiv_2507_22609.test3Fitness`, raw rational initial data `test3RawInit`
   (within `< 10⁻¹⁵` of unit sum) and its normalized counterpart
   `test3Init ∈ ODE.massSimplex (Fin 6) 1`, `quotientResidualMatrix`, `quotientResidualAvg`, and
   `globalQuotientResidual`, and proves the uniform `O(h²)` global residual bound
   `Papers.arxiv_2507_22609.globalQuotientResidual_le_sq`.
5. **Test 4 (Five-species oscillatory adaptive control, `eq:test5_details`)**:
   defines the parameterized fitness `Papers.arxiv_2507_22609.test4Fitness θ` and
   `test4Init ∈ Δ⁴`, proves `C^∞` regularity, simplex/positivity invariance, `O(h²)` convergence on
   `[0, 10]`, discrete quotient rule, and `O(h²)` adaptive error-estimator scaling.

## Main declarations

- `Papers.arxiv_2507_22609.rpsMatrix`, `Papers.arxiv_2507_22609.rpsFitness`,
  `Papers.arxiv_2507_22609.rpsEquilibrium`,
  `Papers.arxiv_2507_22609.rps_continuous_product_invariant`,
  `Papers.arxiv_2507_22609.meanL2Error`, `Papers.arxiv_2507_22609.experimentalOrder`: Test 1
  RPS system, conservation law, and convergence diagnostics.
- `Papers.arxiv_2507_22609.abs_rationalStep_denom_sub_one_le`,
  `Papers.arxiv_2507_22609.abs_unnormalized_halfStage_sub_sol_le`,
  `Papers.arxiv_2507_22609.erratum1_counterexample`,
  `Papers.arxiv_2507_22609.erratum2_counterexample`: verified errata disproofs and sharp repairs.
- `Papers.arxiv_2507_22609.test2Fitness`, `Papers.arxiv_2507_22609.test2Equilibrium1`,
  `Papers.arxiv_2507_22609.test2Equilibrium2`, `Papers.arxiv_2507_22609.equilibriumL1Distance`:
  Test 2 nonlinear fitness and exact fixed-point preservation.
- `Papers.arxiv_2507_22609.test3Fitness`, `Papers.arxiv_2507_22609.test3RawInit`,
  `Papers.arxiv_2507_22609.test3Init`, `Papers.arxiv_2507_22609.quotientResidualMatrix`,
  `Papers.arxiv_2507_22609.globalQuotientResidual`,
  `Papers.arxiv_2507_22609.globalQuotientResidual_le_sq`: Test 3 quotient-rule residual and
  quadratic decay bound.
- `Papers.arxiv_2507_22609.test4Fitness`, `Papers.arxiv_2507_22609.test4Init`,
  `Papers.arxiv_2507_22609.test4_rationalIterate_convergence`,
  `Papers.arxiv_2507_22609.test4_adaptive_errorEstimate_bound`: Test 4 parameterized oscillatory
  system.

## Source correspondence

- Paper: `arXiv:2507.22609v1` (Section 4 line 410, Section 4.2 line 505, and Section 5 Tests 1–4).
- Test 1 `\label{eq:Test 1}`: `Papers.arxiv_2507_22609.rpsMatrix`,
  `Papers.arxiv_2507_22609.rpsFitness`, `Papers.arxiv_2507_22609.rpsEquilibrium`,
  `Papers.arxiv_2507_22609.meanL2Error`, `Papers.arxiv_2507_22609.experimentalOrder`.
- Test 2 `\label{eq:Test 2}`: `Papers.arxiv_2507_22609.test2Fitness`,
  `Papers.arxiv_2507_22609.test2Equilibrium1`, `Papers.arxiv_2507_22609.test2Equilibrium2`,
  `Papers.arxiv_2507_22609.equilibriumL1Distance`.
- Test 3 `\label{eq:Test 3}` and `\label{eq:residual average}`:
  `Papers.arxiv_2507_22609.test3Fitness`, `Papers.arxiv_2507_22609.test3RawInit`,
  `Papers.arxiv_2507_22609.test3Init`, `Papers.arxiv_2507_22609.quotientResidualMatrix`,
  `Papers.arxiv_2507_22609.quotientResidualAvg`,
  `Papers.arxiv_2507_22609.globalQuotientResidual`,
  `Papers.arxiv_2507_22609.globalQuotientResidual_le_sq`.
- Test 4 `\label{eq:test5_details}`: `Papers.arxiv_2507_22609.test4Fitness`,
  `Papers.arxiv_2507_22609.test4Init`,
  `Papers.arxiv_2507_22609.test4_rationalIterate_convergence`,
  `Papers.arxiv_2507_22609.test4_adaptive_errorEstimate_bound`.

## Formalization Notes

Both compiled-proof statement discrepancies from `arXiv:2507.22609v1` are explicitly disproved by
strictly positive `C^∞` RPS counterexamples (`Papers.arxiv_2507_22609.erratum1_counterexample`
for `main.tex` line 410; `Papers.arxiv_2507_22609.erratum2_counterexample`
for `main.tex` line 505) and accompanied by sharp repaired estimates.
-/

@[expose] public section

namespace Papers.arxiv_2507_22609

open Asymptotics Filter Matrix Metric Set Topology
open scoped BigOperators ContDiff NNReal RealInnerProductSpace Topology

private lemma continuousOn_euclideanSpace_fun {N : ℕ} {s : Set (EuclideanSpace ℝ (Fin N))}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : ∀ i : Fin N, ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦ g x i) s) :
    ContinuousOn g s := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm
  have he : ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦ fun i : Fin N ↦ g x i) s :=
    continuousOn_pi.mpr hg
  have hcomp : ContinuousOn (fun x ↦ e (fun i ↦ g x i)) s :=
    e.continuous.comp_continuousOn he
  have hfun : (fun x ↦ e (fun i ↦ g x i)) = g := by
    funext x; ext i
    rw [PiLp.coe_symm_continuousLinearEquiv]
  rwa [hfun] at hcomp

private lemma contDiff_euclideanSpace_fun {N : ℕ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : ∀ i : Fin N, ContDiff ℝ ⊤ fun x : EuclideanSpace ℝ (Fin N) ↦ g x i) :
    ContDiff ℝ ⊤ g := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm
  have he : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin N) ↦ fun i : Fin N ↦ g x i) :=
    contDiff_pi.mpr hg
  have hcomp : ContDiff ℝ ⊤ (fun x ↦ e (fun i ↦ g x i)) := e.contDiff.comp he
  have hfun : (fun x ↦ e (fun i ↦ g x i)) = g := by
    funext x; ext i
    rw [PiLp.coe_symm_continuousLinearEquiv]
  rwa [hfun] at hcomp

private lemma contDiffAt_euclideanSpace_fun {N : ℕ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x₀ : EuclideanSpace ℝ (Fin N)}
    (hg : ∀ i : Fin N, ContDiffAt ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin N) ↦ g x i) x₀) :
    ContDiffAt ℝ ⊤ g x₀ := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm
  have he : ContDiffAt ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin N) ↦ fun i : Fin N ↦ g x i) x₀ :=
    contDiffAt_pi.mpr hg
  have hcomp : ContDiffAt ℝ ⊤ (fun x ↦ e (fun i ↦ g x i)) x₀ :=
    e.contDiff.contDiffAt.comp x₀ he
  have hfun : (fun x ↦ e (fun i ↦ g x i)) = g := by
    funext x; ext i
    rw [PiLp.coe_symm_continuousLinearEquiv]
  rwa [hfun] at hcomp

private lemma contDiff_coord {N : ℕ} (i : Fin N) :
    ContDiff ℝ ⊤ fun x : EuclideanSpace ℝ (Fin N) ↦ x i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-! ## 1. Test 1: Zero-Sum Rock–Paper–Scissors Benchmark and Convergence Diagnostics -/

section Test1RockPaperScissors

/-- Skew-symmetric payoff matrix `A` for the Test 1 rock–paper–scissors game `(eq:Test 1)`. -/
def rpsMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![0, -1, 1],
      ![1, 0, -1],
      ![-1, 1, 0]]

/-- Skew-symmetry `rpsMatrixᵀ = -rpsMatrix`. -/
theorem rpsMatrix_transpose : rpsMatrixᵀ = -rpsMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rpsMatrix]

/-- Linear payoff vector `f(x) = rpsMatrix *ᵥ x` for Test 1 `(eq:Test 1)`. -/
def rpsFitness (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (rpsMatrix.mulVec x.ofLp)

/-- Defining equality for `Papers.arxiv_2507_22609.rpsFitness`. -/
theorem rpsFitness_def (x : EuclideanSpace ℝ (Fin 3)) :
    rpsFitness x = WithLp.toLp 2 (rpsMatrix.mulVec x.ofLp) := rfl

/-- Explicit coordinate formulas for `Papers.arxiv_2507_22609.rpsFitness`. -/
@[simp, grind =]
theorem rpsFitness_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    rpsFitness x i = match i with
      | 0 => x 2 - x 1
      | 1 => x 0 - x 2
      | 2 => x 1 - x 0 := by
  fin_cases i <;>
    simp [rpsFitness, rpsMatrix, dotProduct, Fin.sum_univ_three] <;> ring

/-- Vanishing expected payoff `⟪rpsFitness x, x⟫ = 0` for all `x : EuclideanSpace ℝ (Fin 3)`. -/
theorem rpsFitness_inner_eq_zero (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪rpsFitness x, x⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, rpsFitness_apply]
  ring

/-- Excess fitness coincides with `Papers.arxiv_2507_22609.rpsFitness` everywhere on
`EuclideanSpace ℝ (Fin 3)`. -/
@[simp]
theorem replicatorExcess_rpsFitness (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    replicatorExcess rpsFitness x i = rpsFitness x i := by
  rw [replicatorExcess_eq_sub_inner, rpsFitness_inner_eq_zero, sub_zero]

/-- Smoothness `ContDiff ℝ ⊤ rpsFitness` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_rpsFitness : ContDiff ℝ ⊤ rpsFitness := by
  refine contDiff_euclideanSpace_fun fun i ↦ ?_
  fin_cases i
  · simpa [rpsFitness_apply] using (contDiff_coord (N := 3) 2).sub (contDiff_coord 1)
  · simpa [rpsFitness_apply] using (contDiff_coord (N := 3) 0).sub (contDiff_coord 2)
  · simpa [rpsFitness_apply] using (contDiff_coord (N := 3) 1).sub (contDiff_coord 0)

/-- Unique interior equilibrium `[1/3, 1/3, 1/3]ᵀ` of the rock–paper–scissors game. -/
noncomputable def rpsEquilibrium : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 / 3, 1 / 3, 1 / 3]

/-- Defining equality for `Papers.arxiv_2507_22609.rpsEquilibrium`. -/
theorem rpsEquilibrium_def :
    rpsEquilibrium = WithLp.toLp 2 ![1 / 3, 1 / 3, 1 / 3] := rfl

/-- Coordinatewise value `rpsEquilibrium i = 1 / 3`. -/
@[simp, grind =]
theorem rpsEquilibrium_apply (i : Fin 3) : rpsEquilibrium i = 1 / 3 := by
  fin_cases i <;> rfl

/-- Membership of `Papers.arxiv_2507_22609.rpsEquilibrium` in `ODE.massSimplex (Fin 3) 1`. -/
theorem rpsEquilibrium_mem_massSimplex : rpsEquilibrium ∈ ODE.massSimplex (Fin 3) 1 := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp
  · rw [Fin.sum_univ_three]; simp; norm_num

/-- `Papers.arxiv_2507_22609.rpsEquilibrium` is an internal equilibrium of `rpsFitness`. -/
theorem isInternalEquilibrium_rpsEquilibrium :
    IsInternalEquilibrium rpsFitness rpsEquilibrium := by
  refine ⟨rpsEquilibrium_mem_massSimplex, 0, fun i ↦ ?_⟩
  fin_cases i <;> simp

/-- Uniqueness of `Papers.arxiv_2507_22609.rpsEquilibrium` among internal equilibria of
`rpsFitness`. -/
theorem eq_rpsEquilibrium_of_isInternalEquilibrium {xStar : EuclideanSpace ℝ (Fin 3)}
    (hx : IsInternalEquilibrium rpsFitness xStar) : xStar = rpsEquilibrium := by
  rcases hx with ⟨hmem, fStar, hfStar⟩
  have h0 := hfStar 0
  have h1 := hfStar 1
  have h2 := hfStar 2
  simp only [rpsFitness_apply] at h0 h1 h2
  have hsum : xStar 0 + xStar 1 + xStar 2 = 1 := by simpa [Fin.sum_univ_three] using hmem.2
  ext i
  fin_cases i <;> simp <;> linarith

/-- Exact discrete preservation of `Papers.arxiv_2507_22609.rpsEquilibrium` under
`rationalIterate`. -/
theorem rationalIterate_rpsEquilibrium (hSeq : ℕ → ℝ) (n : ℕ) :
    rationalIterate rpsFitness hSeq rpsEquilibrium n = rpsEquilibrium :=
  rationalIterate_eq_self_of_isInternalEquilibrium isInternalEquilibrium_rpsEquilibrium hSeq n

/-- Continuous conservation law `x_0(t) * x_1(t) * x_2(t) = x_0(0) * x_1(0) * x_2(0)` along any
solution of the rock–paper–scissors replicator ODE on `[0, T]`. -/
theorem rps_continuous_product_invariant {x : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt x (replicatorField rpsFitness (x t)) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t 0 * x t 1 * x t 2 = x 0 0 * x 0 1 * x 0 2 := by
  let P : ℝ → ℝ := fun s ↦ x s 0 * x s 1 * x s 2
  have hP_cont : ContinuousOn P (Icc 0 T) := by
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn hx_cont
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp_continuousOn hx_cont
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn hx_cont
    exact (h0.mul h1).mul h2
  have hP_deriv : ∀ u ∈ interior (Icc 0 T), HasDerivWithinAt P 0 (interior (Icc 0 T)) u := by
    intro u hu
    rw [interior_Icc] at hu
    have hxu := hx_deriv u hu
    have hc : ∀ i : Fin 3, HasDerivAt (fun s ↦ x s i) (replicatorField rpsFitness (x u) i) u :=
      fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt u hxu
    have hmul := ((hc 0).fun_mul (hc 1)).fun_mul (hc 2)
    refine (hmul.congr_deriv ?_).hasDerivWithinAt
    simp only [replicatorField_apply, replicatorExcess_rpsFitness, rpsFitness_apply]
    ring
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hP_cont hP_deriv
    (fun _ _ ↦ le_rfl)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hP_cont hP_deriv
    (fun _ _ ↦ le_rfl)
  exact le_antisymm (hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)
    (hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)

/-- Mean discrete `l²` approximation error `(1 / M) * ∑_{n=0}^M ‖xRef n - xNum n‖` from
Section 5 Test 1. -/
noncomputable def meanL2Error {N : ℕ} (M : ℕ) (xRef xNum : ℕ → EuclideanSpace ℝ (Fin N)) : ℝ :=
  (M : ℝ)⁻¹ * ∑ n ∈ Finset.range (M + 1), ‖xRef n - xNum n‖

/-- Defining equality for `Papers.arxiv_2507_22609.meanL2Error`. -/
theorem meanL2Error_def {N : ℕ} (M : ℕ) (xRef xNum : ℕ → EuclideanSpace ℝ (Fin N)) :
    meanL2Error M xRef xNum = (M : ℝ)⁻¹ * ∑ n ∈ Finset.range (M + 1), ‖xRef n - xNum n‖ := rfl

/-- Nonnegativity of `Papers.arxiv_2507_22609.meanL2Error`. -/
theorem meanL2Error_nonneg {N : ℕ} (M : ℕ) (xRef xNum : ℕ → EuclideanSpace ℝ (Fin N)) :
    0 ≤ meanL2Error M xRef xNum :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Experimental convergence rate `log₂(errH / errHalfH)` from Section 5 Test 1. -/
noncomputable def experimentalOrder (errH errHalfH : ℝ) : ℝ :=
  Real.logb 2 (errH / errHalfH)

/-- Defining equality for `Papers.arxiv_2507_22609.experimentalOrder`. -/
theorem experimentalOrder_def (errH errHalfH : ℝ) :
    experimentalOrder errH errHalfH = Real.logb 2 (errH / errHalfH) := rfl

/-- Exact order recovery: if `errH / errHalfH = 2 ^ p`, then `experimentalOrder = p`. -/
theorem experimentalOrder_eq_of_ratio_rpow {errH errHalfH p : ℝ}
    (hr : errH / errHalfH = (2 : ℝ) ^ p) :
    experimentalOrder errH errHalfH = p := by
  rw [experimentalOrder_def, hr, Real.logb_rpow (by norm_num) (by norm_num)]

/-- Second-order `meanL2Error` bound for the rational integrator on `rpsFitness` over `[0, T]`. -/
theorem rps_rationalIterate_meanL2Error_le (T : ℝ) :
    ∃ C > 0, ∀ (M : ℕ) (h : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
      (x : ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < M → 0 < h → (M : ℝ) * h ≤ T → x₀ ∈ ODE.massSimplex (Fin 3) 1 →
      ContinuousOn x (Icc 0 T) → x 0 = x₀ →
      (∀ t ∈ Ioo 0 T, HasDerivAt x (replicatorField rpsFitness (x t)) t) →
      meanL2Error M (fun n ↦ x (n * h)) (rationalIterate rpsFitness (fun _ ↦ h) x₀) ≤
        C * h ^ 2 := by
  obtain ⟨C₀, hC₀, hconv⟩ :=
    norm_sol_sub_rationalIterate_le (f := rpsFitness)
      (fun _ _ ↦ contDiff_rpsFitness.contDiffAt.of_le le_top) T
  refine ⟨2 * C₀, by positivity, fun M h x₀ x hM hh hMT hx₀ hx_cont hx0 hx_deriv ↦ ?_⟩
  have hgrid : ∀ n : ℕ, timeGrid (fun _ ↦ h) n = (n : ℝ) * h := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [timeGrid_succ, ih]; push_cast; ring
  have hT_grid : timeGrid (fun _ ↦ h) M ≤ T := by simpa [hgrid M] using hMT
  have hmax : maxStepsize (fun _ ↦ h) M = h := by
    refine le_antisymm ?_ (by simpa using le_maxStepsize (hSeq := fun _ ↦ h) hM)
    rw [maxStepsize_def]
    split_ifs
    exact Finset.sup'_le _ _ fun _ _ ↦ le_rfl
  have hpt : ∀ n ∈ Finset.range (M + 1),
      ‖x (n * h) - rationalIterate rpsFitness (fun _ ↦ h) x₀ n‖ ≤ C₀ * h ^ 2 := fun n hn ↦ by
    have hn_le : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hstep := hconv M (fun _ ↦ h) x₀ x (fun _ _ ↦ hh) hT_grid hx₀ hx_cont hx0 hx_deriv n hn_le
    simpa [hgrid n, hmax] using hstep
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM1_le : (M + 1 : ℝ) / M ≤ 2 := by
    rw [div_le_iff₀ hM_pos]
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  rw [meanL2Error_def]
  calc (M : ℝ)⁻¹ * ∑ n ∈ Finset.range (M + 1),
        ‖x (n * h) - rationalIterate rpsFitness (fun _ ↦ h) x₀ n‖
      ≤ (M : ℝ)⁻¹ * ∑ _ ∈ Finset.range (M + 1), (C₀ * h ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (inv_nonneg.mpr hM_pos.le)
    _ = ((M + 1 : ℝ) / M) * (C₀ * h ^ 2) := by
        simp [Finset.card_range, div_eq_mul_inv]; ring
    _ ≤ 2 * (C₀ * h ^ 2) := mul_le_mul_of_nonneg_right hM1_le (by positivity)
    _ = (2 * C₀) * h ^ 2 := by ring

/-- First-order convergence bound for `auxIterate` on `rpsFitness` over `[0, T]`. -/
theorem rps_auxIterate_convergence (T : ℝ) :
    ∃ C > 0, ∀ (M : ℕ) (hSeq : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
      (x : ℝ → EuclideanSpace ℝ (Fin 3)),
      (∀ n < M, 0 < hSeq n) → timeGrid hSeq M ≤ T →
      x₀ ∈ ODE.massSimplex (Fin 3) 1 → ContinuousOn x (Icc 0 T) → x 0 = x₀ →
      (∀ t ∈ Ioo 0 T, HasDerivAt x (replicatorField rpsFitness (x t)) t) →
      ∀ n ≤ M, ‖x (timeGrid hSeq n) - auxIterate rpsFitness hSeq x₀ n‖ ≤ C * maxStepsize hSeq M :=
  norm_sol_sub_auxIterate_le (fun _ _ ↦ contDiff_rpsFitness.contDiffAt.of_le le_top) T

end Test1RockPaperScissors

/-! ## 2. Compiled-Proof Errata: Disproofs and Sharp General Repairs -/

section ErrataCounterexamplesAndRepairs

/-- **Sharp denominator third-order estimate (Erratum 1 repair, `C¹` form)**:
for `f` of class `C¹` on `ODE.massSimplex (Fin N) 1` and `T : ℝ`, the normalization denominator
`∑ j, ξ_j * pade22 (h * F_j(η))` with `η = rationalHalfStage f h ξ` deviates from `1` by
`O(h³)` uniformly for `h ∈ [0, T]` and `ξ ∈ ODE.massSimplex (Fin N) 1`. -/
theorem abs_rationalStep_denom_sub_one_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ) (T : ℝ) :
    ∃ C ≥ 0, ∀ h ∈ Icc 0 T, ∀ ξ ∈ ODE.massSimplex (Fin N) 1,
      |(∑ j : Fin N,
          ξ j * pade22 (h * replicatorExcess f (rationalHalfStage f h ξ) j)) - 1| ≤
        C * h ^ 3 := by
  have hf_cont : ContinuousOn f (ODE.massSimplex (Fin N) 1) := fun ξ hξ ↦
    (hf ξ hξ).continuousAt.continuousWithinAt
  obtain ⟨M, hM, hG⟩ := exists_bound_replicatorExcess_on_massSimplex hf_cont
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_contDiffAt_massSimplex
    fun ξ hξ ↦ contDiffAt_replicatorExcess (hf ξ hξ)
  obtain ⟨Cη₁, hCη₁, hη_sub⟩ := rationalHalfStage_sub_self_norm_le hf_cont
  obtain ⟨Cη₂, hCη₂, hη_tay⟩ := norm_rationalHalfStage_sub_taylor1_le hf_cont T
  let R : ℝ := max T 0 * M
  let Cp : ℝ := (4 + R) / 6
  let Ctot : ℝ := (N : ℝ) * (Cp * M ^ 3 + M * (L : ℝ) * Cη₁ / 2 + M * Cη₂)
  refine ⟨Ctot, by positivity, fun h hh ξ hξ ↦ ?_⟩
  let η := rationalHalfStage f h ξ
  have hη_mem : η ∈ ODE.massSimplex (Fin N) 1 := mem_massSimplex_rationalHalfStage f h hξ
  let z : Fin N → ℝ := fun j ↦ h * replicatorExcess f η j
  let r₃ : Fin N → ℝ := fun j ↦ pade22 (z j) - (1 + z j + z j ^ 2 / 2)
  have hz_le : ∀ j : Fin N, |z j| ≤ R := fun j ↦ by
    dsimp [z, R]
    rw [abs_mul, abs_of_nonneg hh.1]
    exact mul_le_mul (hh.2.trans (le_max_left _ _)) (hG η hη_mem j) (abs_nonneg _)
      (le_max_right _ _)
  have hξ_le : ∀ j : Fin N, |ξ j| ≤ 1 := fun j ↦ by
    rw [abs_of_nonneg (hξ.1 j)]
    calc ξ j ≤ ∑ k : Fin N, ξ k := Finset.single_le_sum (fun k _ ↦ hξ.1 k) (Finset.mem_univ j)
      _ = 1 := hξ.2
  have hηF0 : ∑ j : Fin N, η j * replicatorExcess f η j = 0 :=
    sum_mul_replicatorExcess_eq_zero f hη_mem.2
  let r₁ : EuclideanSpace ℝ (Fin N) := η - (ξ + (h / 2) • replicatorField f ξ)
  have hr₁_bd : ‖r₁‖ ≤ Cη₂ * h ^ 2 := hη_tay h hh ξ hξ
  have hη_F_diff : ∀ j : Fin N,
      |replicatorExcess f η j - replicatorExcess f ξ j| ≤ (L : ℝ) * Cη₁ * h := fun j ↦ by
    have hdist := hL.dist_le_mul η hη_mem ξ hξ
    rw [dist_eq_norm, dist_eq_norm] at hdist
    have hj : |replicatorExcess f η j - replicatorExcess f ξ j| ≤ (L : ℝ) * ‖η - ξ‖ :=
      (norm_le_pi_norm (replicatorExcess f η - replicatorExcess f ξ) j).trans hdist
    have hηn : ‖η - ξ‖ ≤ Cη₁ * h := by simpa [abs_of_nonneg hh.1] using hη_sub h ξ hξ
    calc |replicatorExcess f η j - replicatorExcess f ξ j|
        ≤ (L : ℝ) * (Cη₁ * h) := hj.trans (mul_le_mul_of_nonneg_left hηn (NNReal.coe_nonneg L))
      _ = (L : ℝ) * Cη₁ * h := by ring
  have hr₃_bd : ∀ j : Fin N, |r₃ j| ≤ Cp * M ^ 3 * h ^ 3 := fun j ↦ by
    have h1 := abs_pade22_sub_taylor2_le (hz_le j)
    have hzj : |z j| ≤ M * h := by
      dsimp [z]; rw [abs_mul, abs_of_nonneg hh.1, mul_comm]
      exact mul_le_mul_of_nonneg_right (hG η hη_mem j) hh.1
    have hpow : |z j| ^ 3 ≤ (M * h) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hzj 3
    have hCp : 0 ≤ (4 + R) / 6 := by dsimp [R]; positivity
    calc |r₃ j| ≤ (4 + R) / 6 * |z j| ^ 3 := h1
      _ ≤ (4 + R) / 6 * (M * h) ^ 3 := mul_le_mul_of_nonneg_left hpow hCp
      _ = Cp * M ^ 3 * h ^ 3 := by dsimp [Cp]; ring
  have hid :
      (∑ j : Fin N, ξ j * pade22 (z j)) - 1 =
        (∑ j : Fin N, ξ j * r₃ j) +
          ((h ^ 2 / 2) * ∑ j : Fin N,
              ξ j * replicatorExcess f η j * (replicatorExcess f η j - replicatorExcess f ξ j) -
            h * ∑ j : Fin N, r₁ j * replicatorExcess f η j) := by
    have hr₁_coord : ∀ j : Fin N, ξ j - η j = -(h / 2 * replicatorField f ξ j) - r₁ j := fun j ↦ by
      have hid_j : r₁ j = η j - (ξ j + h / 2 * replicatorField f ξ j) := rfl
      linarith
    have hdecomp :
        (∑ j : Fin N, ξ j * pade22 (z j)) - 1 =
          (∑ j : Fin N, ξ j * r₃ j) +
            (h * ∑ j : Fin N, (ξ j - η j) * replicatorExcess f η j +
              (h ^ 2 / 2) * ∑ j : Fin N, ξ j * replicatorExcess f η j ^ 2) := by
      have hp : ∀ j : Fin N, ξ j * pade22 (z j) =
          ξ j + ξ j * z j + ξ j * (z j ^ 2 / 2) + ξ j * r₃ j := fun j ↦ by
        dsimp [r₃]; ring
      simp_rw [hp, Finset.sum_add_distrib, hξ.2]
      have hz1 :
          ∑ j : Fin N, ξ j * z j = h * ∑ j : Fin N, (ξ j - η j) * replicatorExcess f η j := by
        calc ∑ j : Fin N, ξ j * z j
            = h * ∑ j : Fin N, ξ j * replicatorExcess f η j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [z]; ring
          _ = h * (∑ j : Fin N, ξ j * replicatorExcess f η j -
                ∑ j : Fin N, η j * replicatorExcess f η j) := by rw [hηF0, sub_zero]
          _ = h * ∑ j : Fin N, (ξ j - η j) * replicatorExcess f η j := by
                rw [← Finset.sum_sub_distrib]; congr 1
                refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hz2 : ∑ j : Fin N, ξ j * (z j ^ 2 / 2) =
          (h ^ 2 / 2) * ∑ j : Fin N, ξ j * replicatorExcess f η j ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [z]; ring
      rw [hz1, hz2]; ring
    rw [hdecomp]
    congr 1
    have hmid : ∑ j : Fin N, (ξ j - η j) * replicatorExcess f η j =
        -(h / 2) * ∑ j : Fin N, ξ j * replicatorExcess f ξ j * replicatorExcess f η j -
          ∑ j : Fin N, r₁ j * replicatorExcess f η j := by
      have hterm : ∀ j : Fin N, (ξ j - η j) * replicatorExcess f η j =
          (-(h / 2)) * (ξ j * replicatorExcess f ξ j * replicatorExcess f η j) -
            r₁ j * replicatorExcess f η j := fun j ↦ by
        rw [hr₁_coord j, replicatorField_apply]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hmid, mul_sub, show h * (-(h / 2) *
        ∑ j : Fin N, ξ j * replicatorExcess f ξ j * replicatorExcess f η j) =
        -(h ^ 2 / 2 * ∑ j : Fin N, ξ j * replicatorExcess f ξ j * replicatorExcess f η j) by ring]
    have hdiff :
        (h ^ 2 / 2) * ∑ j : Fin N, ξ j * replicatorExcess f η j ^ 2 -
          (h ^ 2 / 2) * ∑ j : Fin N, ξ j * replicatorExcess f ξ j * replicatorExcess f η j =
        (h ^ 2 / 2) * ∑ j : Fin N,
          ξ j * replicatorExcess f η j * (replicatorExcess f η j - replicatorExcess f ξ j) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hb1 : |∑ j : Fin N, ξ j * r₃ j| ≤ (N : ℝ) * (Cp * M ^ 3) * h ^ 3 := by
    calc |∑ j : Fin N, ξ j * r₃ j|
        ≤ ∑ j : Fin N, |ξ j * r₃ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, Cp * M ^ 3 * h ^ 3 := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            simpa only [one_mul] using mul_le_mul (hξ_le j) (hr₃_bd j) (abs_nonneg _) zero_le_one
      _ = (N : ℝ) * (Cp * M ^ 3) * h ^ 3 := by simp; ring
  have hb2 :
      |(h ^ 2 / 2) * ∑ j : Fin N,
          ξ j * replicatorExcess f η j * (replicatorExcess f η j - replicatorExcess f ξ j)| ≤
        (N : ℝ) * (M * (L : ℝ) * Cη₁ / 2) * h ^ 3 := by
    rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg h), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum_bd :
        |∑ j : Fin N,
            ξ j * replicatorExcess f η j * (replicatorExcess f η j - replicatorExcess f ξ j)| ≤
          (N : ℝ) * (M * ((L : ℝ) * Cη₁ * h)) := by
      calc _ ≤ ∑ j : Fin N,
              |ξ j * replicatorExcess f η j * (replicatorExcess f η j - replicatorExcess f ξ j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin N, (M * ((L : ℝ) * Cη₁ * h)) := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_mul]
              have h12 : |ξ j| * |replicatorExcess f η j| ≤ 1 * M :=
                mul_le_mul (hξ_le j) (hG η hη_mem j) (abs_nonneg _) zero_le_one
              simpa only [one_mul] using
                mul_le_mul h12 (hη_F_diff j) (abs_nonneg _) (by positivity)
        _ = (N : ℝ) * (M * ((L : ℝ) * Cη₁ * h)) := by simp
    calc h ^ 2 / 2 * _ ≤ h ^ 2 / 2 * ((N : ℝ) * (M * ((L : ℝ) * Cη₁ * h))) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = (N : ℝ) * (M * (L : ℝ) * Cη₁ / 2) * h ^ 3 := by ring
  have hb3 : |h * ∑ j : Fin N, r₁ j * replicatorExcess f η j| ≤ (N : ℝ) * (M * Cη₂) * h ^ 3 := by
    rw [abs_mul, abs_of_nonneg hh.1]
    have hsum_bd : |∑ j : Fin N, r₁ j * replicatorExcess f η j| ≤ (N : ℝ) * (Cη₂ * h ^ 2 * M) := by
      calc _ ≤ ∑ j : Fin N, |r₁ j * replicatorExcess f η j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin N, (Cη₂ * h ^ 2 * M) := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]
              have hr₁j_n : |r₁ j| ≤ ‖r₁‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le r₁ j
              exact mul_le_mul (hr₁j_n.trans hr₁_bd) (hG η hη_mem j) (abs_nonneg _) (by positivity)
        _ = (N : ℝ) * (Cη₂ * h ^ 2 * M) := by simp
    calc h * _ ≤ h * ((N : ℝ) * (Cη₂ * h ^ 2 * M)) := mul_le_mul_of_nonneg_left hsum_bd hh.1
      _ = (N : ℝ) * (M * Cη₂) * h ^ 3 := by ring
  rw [hid]
  calc |(∑ j : Fin N, ξ j * r₃ j) +
          ((h ^ 2 / 2) * ∑ j : Fin N,
              ξ j * replicatorExcess f η j * (replicatorExcess f η j - replicatorExcess f ξ j) -
            h * ∑ j : Fin N, r₁ j * replicatorExcess f η j)|
      ≤ |∑ j : Fin N, ξ j * r₃ j| +
          (|(h ^ 2 / 2) * ∑ j : Fin N,
              ξ j * replicatorExcess f η j * (replicatorExcess f η j - replicatorExcess f ξ j)| +
            |h * ∑ j : Fin N, r₁ j * replicatorExcess f η j|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
    _ ≤ (N : ℝ) * (Cp * M ^ 3) * h ^ 3 +
          ((N : ℝ) * (M * (L : ℝ) * Cη₁ / 2) * h ^ 3 + (N : ℝ) * (M * Cη₂) * h ^ 3) :=
          add_le_add hb1 (add_le_add hb2 hb3)
    _ = Ctot * h ^ 3 := by dsimp [Ctot]; ring

/-- **Sharp unnormalized third-order stage accuracy (Erratum 1 repair, `C²` form)**:
evaluating excess fitness at the half-stage predictor `η = rationalHalfStage f h (x t)` makes
the unnormalized Padé product `x_i(t) * pade22 (h * F_i(η))` agree with `x_i(t + h)` to `O(h³)`. -/
theorem abs_unnormalized_halfStage_sub_sol_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 2 f ξ) (T : ℝ) :
    ∃ C > 0, ∀ t ≥ 0, ∀ h ∈ Icc 0 T, ∀ x : ℝ → EuclideanSpace ℝ (Fin N),
      (∀ s ∈ Ici (0 : ℝ),
        x s ∈ ODE.massSimplex (Fin N) 1 ∧ HasDerivAt x (replicatorField f (x s)) s) →
      ∀ i : Fin N,
        |x t i * pade22 (h * replicatorExcess f (rationalHalfStage f h (x t)) i) -
            x (t + h) i| ≤
          C * h ^ 3 := by
  have hf1 : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ := fun ξ hξ ↦
    (hf ξ hξ).of_le (by norm_num)
  obtain ⟨C₁, hC₁, hden⟩ := abs_rationalStep_denom_sub_one_le hf1 T
  obtain ⟨C₂, hC₂, hloc⟩ := localTruncError_uniform_bound hf T
  refine ⟨max 1 (C₁ + C₂), by positivity, fun t ht h hh x hx i ↦ ?_⟩
  let η := rationalHalfStage f h (x t)
  let D : ℝ := ∑ j : Fin N, x t j * pade22 (h * replicatorExcess f η j)
  have hxt_mem : x t ∈ ODE.massSimplex (Fin N) 1 := (hx t ht).1
  have hD_pos : 0 < D := sum_mul_pade22_pos hxt_mem _
  have hstep_mem : rationalStep f h (x t) ∈ ODE.massSimplex (Fin N) 1 :=
    mem_massSimplex_rationalStep f h hxt_mem
  have hstep_le : |rationalStep f h (x t) i| ≤ 1 := by
    rw [abs_of_nonneg (hstep_mem.1 i)]
    calc rationalStep f h (x t) i ≤ ∑ j : Fin N, rationalStep f h (x t) j :=
          Finset.single_le_sum (fun j _ ↦ hstep_mem.1 j) (Finset.mem_univ i)
      _ = 1 := hstep_mem.2
  have hmul : x t i * pade22 (h * replicatorExcess f η i) = rationalStep f h (x t) i * D := by
    rw [rationalStep_apply]
    change _ = x t i * pade22 (h * replicatorExcess f η i) / D * D
    rw [div_mul_cancel₀ _ hD_pos.ne']
  have hid :
      x t i * pade22 (h * replicatorExcess f η i) - x (t + h) i =
        rationalStep f h (x t) i * (D - 1) - localTruncError f x t h i := by
    rw [hmul, localTruncError_apply]; ring
  have hloc_n : |localTruncError f x t h i| ≤ ‖localTruncError f x t h‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (localTruncError f x t h) i
  have hloc_i : |localTruncError f x t h i| ≤ C₂ * h ^ 3 :=
    hloc_n.trans (hloc t ht h hh x hx)
  rw [hid]
  calc |rationalStep f h (x t) i * (D - 1) - localTruncError f x t h i|
      ≤ |rationalStep f h (x t) i * (D - 1)| + |localTruncError f x t h i| := abs_sub _ _
    _ = |rationalStep f h (x t) i| * |D - 1| + |localTruncError f x t h i| := by rw [abs_mul]
    _ ≤ 1 * (C₁ * h ^ 3) + C₂ * h ^ 3 :=
        add_le_add (mul_le_mul hstep_le (hden h hh (x t) hxt_mem) (abs_nonneg _) zero_le_one) hloc_i
    _ = (C₁ + C₂) * h ^ 3 := by ring
    _ ≤ max 1 (C₁ + C₂) * h ^ 3 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hh.1 3)

/-- Interior strictly positive point `[1/2, 1/3, 1/6]ᵀ ∈ Δ²` used to witness both
compiled-proof errata on `Papers.arxiv_2507_22609.rpsFitness`. -/
noncomputable def rpsErrataPoint : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 / 2, 1 / 3, 1 / 6]

/-- Membership of `Papers.arxiv_2507_22609.rpsErrataPoint` in `ODE.massSimplex (Fin 3) 1`. -/
theorem rpsErrataPoint_mem_massSimplex :
    rpsErrataPoint ∈ ODE.massSimplex (Fin 3) 1 := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [rpsErrataPoint]
  · simp [rpsErrataPoint, Fin.sum_univ_three]; norm_num

/-- Strict positivity of every coordinate of `Papers.arxiv_2507_22609.rpsErrataPoint`. -/
theorem rpsErrataPoint_pos (i : Fin 3) : 0 < rpsErrataPoint i := by
  fin_cases i <;> simp [rpsErrataPoint]

private lemma rpsFitness_secondDeriv_at_errataPoint :
    replicatorSecondDeriv rpsFitness rpsErrataPoint 0 = -1 / 18 := by
  rw [replicatorSecondDeriv_apply (contDiff_rpsFitness.contDiffAt.of_le le_top) 0]
  have hlin :
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ replicatorExcess rpsFitness y 0) =
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) - EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := by
    ext y; simp [rpsFitness_apply]
  have hfderiv :
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ replicatorExcess rpsFitness y 0)
          rpsErrataPoint =
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) - EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) := by
    rw [hlin]
    exact ContinuousLinearMap.fderiv _
  rw [hfderiv]
  simp [rpsErrataPoint, replicatorField_apply, rpsFitness_apply]
  norm_num

private lemma not_isBigO_pos_coeff_mul_pow {c : ℝ} (hc : 0 < c) {k m : ℕ} (hkm : k < m) :
    ¬ (fun h : ℝ ↦ c * h ^ k) =O[𝓝[>] 0] (fun h : ℝ ↦ h ^ m) := by
  intro hbig
  rw [Asymptotics.isBigO_iff] at hbig
  obtain ⟨C, hC⟩ := hbig
  have hδ : 0 < min (1 : ℝ) (c / (2 * max C 1)) := by positivity
  have hmem : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioo 0 (min (1 : ℝ) (c / (2 * max C 1))) :=
    Ioo_mem_nhdsGT hδ
  obtain ⟨h, hh_gt, hh_bound⟩ := (hmem.and hC).exists
  have hh0 : 0 < h := hh_gt.1
  have hh_lt : h < min 1 (c / (2 * max C 1)) := hh_gt.2
  have hh1 : h < 1 := hh_lt.trans_le (min_le_left _ _)
  have hhc : h < c / (2 * max C 1) := hh_lt.trans_le (min_le_right _ _)
  have hCpos : 0 < max C 1 := by positivity
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hc, abs_of_pos hh0] at hh_bound
  have hpow : h ^ m ≤ h ^ (k + 1) := pow_le_pow_of_le_one hh0.le hh1.le hkm
  have hCm : C * h ^ m ≤ max C 1 * h ^ (k + 1) :=
    mul_le_mul (le_max_left _ _) hpow (pow_nonneg hh0.le m) hCpos.le
  have h1 : c * h ^ k ≤ max C 1 * h * h ^ k := by
    calc c * h ^ k ≤ C * h ^ m := hh_bound
      _ ≤ max C 1 * h ^ (k + 1) := hCm
      _ = max C 1 * h * h ^ k := by rw [pow_succ]; ring
  have h2 : c ≤ max C 1 * h := le_of_mul_le_mul_right h1 (pow_pos hh0 k)
  have h3 : max C 1 * h < c / 2 := by
    calc max C 1 * h < max C 1 * (c / (2 * max C 1)) := mul_lt_mul_of_pos_left hhc hCpos
      _ = c / 2 := by field_simp [hCpos.ne']
  linarith

/-- **Erratum 1 counterexample (`main.tex` line 410, `eq_tmp_1`)**:
on the `C^∞` rock–paper–scissors system starting at `x₀ = [1/2, 1/3, 1/6]ᵀ ∈ Δ²` (`∀ i, 0 < x₀ i`),
evaluating excess fitness at `x 0` instead of `η(x 0)` violates `x_i(0) * pade22 (h * F_i(x 0))`
`= x_i(h) + O(h³)` at `i = 0` with leading discrepancy `(5 / 144) * h²`. -/
theorem erratum1_counterexample :
    ∃ (N : ℕ) (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (x₀ : EuclideanSpace ℝ (Fin N)) (x : ℝ → EuclideanSpace ℝ (Fin N)) (i : Fin N),
      ContDiff ℝ ⊤ f ∧ x₀ ∈ ODE.massSimplex (Fin N) 1 ∧ (∀ j : Fin N, 0 < x₀ j) ∧
      x 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        x t ∈ ODE.massSimplex (Fin N) 1 ∧ HasDerivAt x (replicatorField f (x t)) t) ∧
      ¬ ((fun h : ℝ ↦ x 0 i * pade22 (h * replicatorExcess f (x 0) i) - x h i) =O[𝓝[>] 0]
          (fun h : ℝ ↦ h ^ 3)) := by
  obtain ⟨x, hx0, hx_sol, _⟩ := existsUnique_replicatorSol_on_Ici
    (f := rpsFitness) (fun _ _ ↦ contDiff_rpsFitness.contDiffAt.of_le le_top)
    rpsErrataPoint_mem_massSimplex
  refine ⟨3, rpsFitness, rpsErrataPoint, x, 0, contDiff_rpsFitness,
    rpsErrataPoint_mem_massSimplex, rpsErrataPoint_pos, hx0, hx_sol, ?_⟩
  intro hbig
  obtain ⟨Cx, _, hCx⟩ := replicatorSol_taylor_order2 (f := rpsFitness)
    (fun _ _ ↦ contDiff_rpsFitness.contDiffAt.of_le le_top)
  have hsol_O3 :
      (fun h : ℝ ↦ x h 0 - (1 / 2 - 1 / 12 * h - 1 / 36 * h ^ 2)) =O[𝓝[>] 0]
        (fun h : ℝ ↦ h ^ 3) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨Cx, Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun h hh ↦ ?_⟩
    have hh0 : (0 : ℝ) < h := hh.1
    have hbd := hCx 0 le_rfl h hh0.le x hx_sol
    let rem : EuclideanSpace ℝ (Fin 3) :=
      x h - (x 0 + h • replicatorField rpsFitness (x 0) +
        (h ^ 2 / 2) • replicatorSecondDeriv rpsFitness (x 0))
    have hi : |rem 0| ≤ ‖rem‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le rem 0
    have h0 : x 0 0 = 1 / 2 := by rw [hx0]; rfl
    have hex0 : replicatorExcess rpsFitness (x 0) 0 = -1 / 6 := by
      rw [hx0, replicatorExcess_rpsFitness, rpsFitness_apply]
      simp [rpsErrataPoint]
      norm_num
    have hsd0 : replicatorSecondDeriv rpsFitness (x 0) 0 = -1 / 18 := by
      rw [hx0, rpsFitness_secondDeriv_at_errataPoint]
    have heq : rem 0 = x h 0 - (1 / 2 - 1 / 12 * h - 1 / 36 * h ^ 2) := by
      dsimp [rem]
      rw [h0, hex0, hsd0]
      ring
    have hbd' : ‖rem‖ ≤ Cx * h ^ 3 := by
      dsimp [rem]
      simpa only [zero_add] using hbd
    rw [heq] at hi
    simpa only [Real.norm_eq_abs, abs_pow, abs_of_pos hh0] using hi.trans hbd'
  have hpade_O3 :
      (fun h : ℝ ↦ x 0 0 * pade22 (h * replicatorExcess rpsFitness (x 0) 0) -
          (1 / 2 - 1 / 12 * h + 1 / 144 * h ^ 2)) =O[𝓝[>] 0] (fun h : ℝ ↦ h ^ 3) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(4 + 1 : ℝ) / 6 * (1 / 6 ^ 3) / 2,
      Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun h hh ↦ ?_⟩
    have hval : x 0 0 * pade22 (h * replicatorExcess rpsFitness (x 0) 0) -
        (1 / 2 - 1 / 12 * h + 1 / 144 * h ^ 2) =
        1 / 2 * (pade22 (-h / 6) - (1 + (-h / 6) + (-h / 6) ^ 2 / 2)) := by
      rw [hx0]
      simp only [replicatorExcess_rpsFitness, rpsFitness_apply, rpsErrataPoint]
      norm_num
      ring_nf
    have hzh : |-h / 6| ≤ 1 := by
      rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos hh.1]
      linarith [hh.2]
    have hp := abs_pade22_sub_taylor2_le hzh
    rw [hval, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hh.1,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hpow : |-h / 6| ^ 3 = (1 / 6 ^ 3) * h ^ 3 := by
      rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos hh.1]
      ring
    rw [hpow] at hp
    calc 1 / 2 * |pade22 (-h / 6) - (1 + -h / 6 + (-h / 6) ^ 2 / 2)|
        ≤ 1 / 2 * ((4 + 1) / 6 * (1 / 6 ^ 3 * h ^ 3)) :=
          mul_le_mul_of_nonneg_left hp (by norm_num)
      _ = (4 + 1) / 6 * (1 / 6 ^ 3) / 2 * h ^ 3 := by ring
  have hquad : (fun h : ℝ ↦ (5 / 144 : ℝ) * h ^ 2) =O[𝓝[>] 0] (fun h : ℝ ↦ h ^ 3) := by
    have hfun : (fun h : ℝ ↦ (5 / 144 : ℝ) * h ^ 2) =
        fun h : ℝ ↦
          (x 0 0 * pade22 (h * replicatorExcess rpsFitness (x 0) 0) - x h 0) -
            ((x 0 0 * pade22 (h * replicatorExcess rpsFitness (x 0) 0) -
                (1 / 2 - 1 / 12 * h + 1 / 144 * h ^ 2)) -
              (x h 0 - (1 / 2 - 1 / 12 * h - 1 / 36 * h ^ 2))) := by
      funext h; ring
    rw [hfun]
    exact hbig.sub (hpade_O3.sub hsol_O3)
  exact not_isBigO_pos_coeff_mul_pow (by norm_num : (0 : ℝ) < 5 / 144) (by norm_num) hquad

/-- **Erratum 2 counterexample (`main.tex` line 505)**:
at `x₀ = [1/2, 1/3, 1/6]ᵀ ∈ Δ²`, `auxStep` has Taylor expansion `x₀ + h • v(x₀) + O(h²)`,
disproving the factor `1 / 2` in `χ(x(t_n)) = x(t_n) + (h_n / 2) x'(t_n) + O(h_n²)`. -/
theorem erratum2_counterexample :
    ∃ (N : ℕ) (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (x₀ : EuclideanSpace ℝ (Fin N)) (x : ℝ → EuclideanSpace ℝ (Fin N)),
      ContDiff ℝ ⊤ f ∧ x₀ ∈ ODE.massSimplex (Fin N) 1 ∧ (∀ j : Fin N, 0 < x₀ j) ∧
      x 0 = x₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        x t ∈ ODE.massSimplex (Fin N) 1 ∧ HasDerivAt x (replicatorField f (x t)) t) ∧
      ¬ ((fun h : ℝ ↦ auxStep f h (x 0) - (x 0 + (h / 2) • replicatorField f (x 0))) =O[𝓝[>] 0]
          (fun h : ℝ ↦ h ^ 2)) := by
  obtain ⟨x, hx0, hx_sol, _⟩ := existsUnique_replicatorSol_on_Ici
    (f := rpsFitness) (fun _ _ ↦ contDiff_rpsFitness.contDiffAt.of_le le_top)
    rpsErrataPoint_mem_massSimplex
  refine ⟨3, rpsFitness, rpsErrataPoint, x, contDiff_rpsFitness,
    rpsErrataPoint_mem_massSimplex, rpsErrataPoint_pos, hx0, hx_sol, ?_⟩
  intro hbig
  have hcoord : (fun h : ℝ ↦ auxStep rpsFitness h (x 0) 0 -
      (x 0 + (h / 2) • replicatorField rpsFitness (x 0)) 0) =O[𝓝[>] 0] (fun h : ℝ ↦ h ^ 2) := by
    have hproj : (fun h : ℝ ↦ (auxStep rpsFitness h (x 0) -
          (x 0 + (h / 2) • replicatorField rpsFitness (x 0))) 0) =O[𝓝[>] 0]
        (fun h : ℝ ↦ auxStep rpsFitness h (x 0) -
          (x 0 + (h / 2) • replicatorField rpsFitness (x 0))) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, Eventually.of_forall fun h ↦ ?_⟩
      let v : EuclideanSpace ℝ (Fin 3) :=
        auxStep rpsFitness h (x 0) - (x 0 + (h / 2) • replicatorField rpsFitness (x 0))
      rw [one_mul]
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
    simpa only [PiLp.sub_apply] using hproj.trans hbig
  obtain ⟨C, _, haux⟩ := norm_auxStep_sub_taylor1_le
    (f := rpsFitness) contDiff_rpsFitness.continuous.continuousOn 1
  have haux_O2 :
      (fun h : ℝ ↦ auxStep rpsFitness h (x 0) 0 -
          (x 0 + h • replicatorField rpsFitness (x 0)) 0) =O[𝓝[>] 0] (fun h : ℝ ↦ h ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun h hh ↦ ?_⟩
    have hbd := haux h ⟨hh.1.le, hh.2.le⟩ (x 0) (hx0 ▸ rpsErrataPoint_mem_massSimplex)
    let v : EuclideanSpace ℝ (Fin 3) :=
      auxStep rpsFitness h (x 0) - (x 0 + h • replicatorField rpsFitness (x 0))
    have hi : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
    simpa [v, Real.norm_eq_abs, abs_pow, abs_of_pos hh.1, PiLp.sub_apply] using hi.trans hbd
  have hlin : (fun h : ℝ ↦ (1 / 24 : ℝ) * h) =O[𝓝[>] 0] (fun h : ℝ ↦ h ^ 2) := by
    have hfun : (fun h : ℝ ↦ (1 / 24 : ℝ) * h) =
        fun h : ℝ ↦
          (auxStep rpsFitness h (x 0) 0 - (x 0 + h • replicatorField rpsFitness (x 0)) 0) -
            (auxStep rpsFitness h (x 0) 0 -
              (x 0 + (h / 2) • replicatorField rpsFitness (x 0)) 0) := by
      funext h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx0]
      simp [rpsErrataPoint, replicatorField_apply, rpsFitness_apply]
      ring
    rw [hfun]
    exact haux_O2.sub hcoord
  have hlin' : (fun h : ℝ ↦ (1 / 24 : ℝ) * h ^ 1) =O[𝓝[>] 0] (fun h : ℝ ↦ h ^ 2) := by
    simpa using hlin
  exact not_isBigO_pos_coeff_mul_pow (by norm_num : (0 : ℝ) < 1 / 24) (by norm_num) hlin'

end ErrataCounterexamplesAndRepairs

/-! ## 3. Test 2: Nonlinear Benchmark with Multiple Internal Equilibria -/

section Test2Equilibria

/-- Nonlinear fitness function `f : ℝ³ → ℝ³` for Test 2 `(eq:Test 2)`. -/
noncomputable def test2Fitness (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(10 * x 2 - 2) ^ 2 *
        ((Real.exp (10 * x 0 - 1)) ^ ((1 : ℝ) / 10) + Real.sin (5 * Real.pi / 8 * x 1) +
          Real.cosh (x 2 ^ 2 - 1 / 100)),
      Real.log ((4 * x 0 + 1) / 3) * ((2 + x 0 + x 1 + x 2) / (Real.log 7 - Real.log 15)),
      3 * Real.sin (3 / 10 - x 1) * (Real.sin (-1 / 2))⁻¹ * Real.sqrt (125 * x 0 * x 1 * x 2)]

/-- First internal equilibrium `x* = [1/10, 8/10, 1/10]ᵀ` of Test 2. -/
noncomputable def test2Equilibrium1 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 / 10, 8 / 10, 1 / 10]

/-- Second internal equilibrium `x** = [5/10, 3/10, 2/10]ᵀ` of Test 2. -/
noncomputable def test2Equilibrium2 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![5 / 10, 3 / 10, 2 / 10]

/-- Coordinatewise `l¹` distance `D*(x*, x) = ∑ i, |x*_i - x_i|` from Section 5 Test 2. -/
def equilibriumL1Distance {N : ℕ} (xStar x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin N, |xStar i - x i|

/-- Defining equality for `Papers.arxiv_2507_22609.equilibriumL1Distance`. -/
theorem equilibriumL1Distance_def {N : ℕ} (xStar x : EuclideanSpace ℝ (Fin N)) :
    equilibriumL1Distance xStar x = ∑ i : Fin N, |xStar i - x i| := rfl

/-- Characterization `equilibriumL1Distance xStar x = 0 ↔ x = xStar`. -/
theorem equilibriumL1Distance_eq_zero_iff {N : ℕ} (xStar x : EuclideanSpace ℝ (Fin N)) :
    equilibriumL1Distance xStar x = 0 ↔ x = xStar := by
  rw [equilibriumL1Distance_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  constructor
  · intro h
    ext i
    have hi := abs_eq_zero.mp (h i (Finset.mem_univ i))
    linarith
  · rintro rfl i _
    simp

/-- Continuity of `Papers.arxiv_2507_22609.test2Fitness` on `ODE.massSimplex (Fin 3) 1`. -/
theorem continuousOn_test2Fitness :
    ContinuousOn test2Fitness (ODE.massSimplex (Fin 3) 1) := by
  refine continuousOn_euclideanSpace_fun fun i ↦ ?_
  fin_cases i
  · change ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (10 * x 2 - 2) ^ 2 *
          ((Real.exp (10 * x 0 - 1)) ^ ((1 : ℝ) / 10) + Real.sin (5 * Real.pi / 8 * x 1) +
            Real.cosh (x 2 ^ 2 - 1 / 100))) (ODE.massSimplex (Fin 3) 1)
    refine Continuous.continuousOn ?_
    refine Continuous.mul (by fun_prop) (Continuous.add (Continuous.add ?_ (by fun_prop)) ?_)
    · exact Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (Real.exp_pos _).ne'
    · exact Real.continuous_cosh.comp (by fun_prop)
  · change ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
        Real.log ((4 * x 0 + 1) / 3) *
          ((2 + x 0 + x 1 + x 2) / (Real.log 7 - Real.log 15))) (ODE.massSimplex (Fin 3) 1)
    refine ContinuousOn.mul (ContinuousOn.log (by fun_prop) fun x hx ↦ ?_) (by fun_prop)
    have hx0 : 0 ≤ x 0 := hx.1 0
    linarith
  · change ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦
        3 * Real.sin (3 / 10 - x 1) * (Real.sin (-1 / 2))⁻¹ *
          Real.sqrt (125 * x 0 * x 1 * x 2)) (ODE.massSimplex (Fin 3) 1)
    exact (Continuous.mul (by fun_prop) (Real.continuous_sqrt.comp (by fun_prop))).continuousOn

/-- Smoothness `ContDiffAt ℝ ⊤ test2Fitness x` at every strictly positive state `∀ i, 0 < x i`. -/
theorem contDiffAt_test2Fitness_of_pos {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ i : Fin 3, 0 < x i) :
    ContDiffAt ℝ ⊤ test2Fitness x := by
  refine contDiffAt_euclideanSpace_fun fun i ↦ ?_
  fin_cases i
  · change ContDiffAt ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (10 * y 2 - 2) ^ 2 *
          ((Real.exp (10 * y 0 - 1)) ^ ((1 : ℝ) / 10) + Real.sin (5 * Real.pi / 8 * y 1) +
            Real.cosh (y 2 ^ 2 - 1 / 100))) x
    have hrpow : ∀ y : EuclideanSpace ℝ (Fin 3),
        (Real.exp (10 * y 0 - 1)) ^ ((1 : ℝ) / 10) =
          Real.exp ((10 * y 0 - 1) * ((1 : ℝ) / 10)) := fun y ↦ (Real.exp_mul _ _).symm
    simp_rw [hrpow]
    have hpoly : ContDiff ℝ ⊤ fun y : EuclideanSpace ℝ (Fin 3) ↦ (10 * y 2 - 2) ^ 2 :=
      ((contDiff_const.mul (contDiff_coord (N := 3) 2)).sub contDiff_const).pow 2
    have hexp : ContDiff ℝ ⊤ fun y : EuclideanSpace ℝ (Fin 3) ↦
        Real.exp ((10 * y 0 - 1) * ((1 : ℝ) / 10)) :=
      Real.contDiff_exp.comp
        (((contDiff_const.mul (contDiff_coord (N := 3) 0)).sub contDiff_const).mul contDiff_const)
    have hsin : ContDiff ℝ ⊤ fun y : EuclideanSpace ℝ (Fin 3) ↦
        Real.sin (5 * Real.pi / 8 * y 1) :=
      Real.contDiff_sin.comp (contDiff_const.mul (contDiff_coord (N := 3) 1))
    have hc_cosh : ContDiff ℝ ⊤ fun y : EuclideanSpace ℝ (Fin 3) ↦
        Real.cosh (y 2 ^ 2 - 1 / 100) :=
      Real.contDiff_cosh.comp (((contDiff_coord (N := 3) 2).pow 2).sub contDiff_const)
    exact (hpoly.mul ((hexp.add hsin).add hc_cosh)).contDiffAt
  · change ContDiffAt ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        Real.log ((4 * y 0 + 1) / 3) *
          ((2 + y 0 + y 1 + y 2) / (Real.log 7 - Real.log 15))) x
    have hpos : (4 * x 0 + 1) / 3 ≠ 0 := by linarith [hx 0]
    have hlin1 : ContDiffAt ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦ (4 * y 0 + 1) / 3) x :=
      (((contDiff_const.mul (contDiff_coord (N := 3) 0)).add contDiff_const).div_const 3).contDiffAt
    have hlog := (Real.contDiffAt_log.mpr hpos).comp x hlin1
    have hlin2 : ContDiffAt ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (2 + y 0 + y 1 + y 2) / (Real.log 7 - Real.log 15)) x := by
      refine (ContDiff.div_const ?_ (Real.log 7 - Real.log 15)).contDiffAt
      exact ((contDiff_const.add (contDiff_coord (N := 3) 0)).add
        (contDiff_coord (N := 3) 1)).add (contDiff_coord (N := 3) 2)
    exact hlog.mul hlin2
  · change ContDiffAt ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        3 * Real.sin (3 / 10 - y 1) * (Real.sin (-1 / 2))⁻¹ *
          Real.sqrt (125 * y 0 * y 1 * y 2)) x
    have hsin : ContDiffAt ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        3 * Real.sin (3 / 10 - y 1) * (Real.sin (-1 / 2))⁻¹) x :=
      ((ContDiff.mul contDiff_const (Real.contDiff_sin.comp
        (contDiff_const.sub (contDiff_coord (N := 3) 1)))).mul contDiff_const).contDiffAt
    have hprod_ne : 125 * x 0 * x 1 * x 2 ≠ 0 :=
      (mul_pos (mul_pos (mul_pos (by norm_num) (hx 0)) (hx 1)) (hx 2)).ne'
    have hprod_cd : ContDiffAt ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        125 * y 0 * y 1 * y 2) x :=
      (((contDiff_const.mul (contDiff_coord (N := 3) 0)).mul
        (contDiff_coord (N := 3) 1)).mul (contDiff_coord (N := 3) 2)).contDiffAt
    exact hsin.mul (hprod_cd.sqrt hprod_ne)

/-- Membership of `test2Equilibrium1` in `ODE.massSimplex (Fin 3) 1` with strictly positive
coordinates. -/
theorem test2Equilibrium1_mem_massSimplex :
    test2Equilibrium1 ∈ ODE.massSimplex (Fin 3) 1 ∧ ∀ i : Fin 3, 0 < test2Equilibrium1 i := by
  refine ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩
  · fin_cases i <;> norm_num [test2Equilibrium1]
  · simp [test2Equilibrium1, Fin.sum_univ_three]; norm_num
  · fin_cases i <;> norm_num [test2Equilibrium1]

/-- Membership of `test2Equilibrium2` in `ODE.massSimplex (Fin 3) 1` with strictly positive
coordinates. -/
theorem test2Equilibrium2_mem_massSimplex :
    test2Equilibrium2 ∈ ODE.massSimplex (Fin 3) 1 ∧ ∀ i : Fin 3, 0 < test2Equilibrium2 i := by
  refine ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩
  · fin_cases i <;> norm_num [test2Equilibrium2]
  · simp [test2Equilibrium2, Fin.sum_univ_three]; norm_num
  · fin_cases i <;> norm_num [test2Equilibrium2]

/-- Verification that `test2Equilibrium1 = [0.1, 0.8, 0.1]ᵀ` is an internal equilibrium of
`test2Fitness` with constant fitness `f* = 3`. -/
theorem isInternalEquilibrium_test2Equilibrium1 :
    IsInternalEquilibrium test2Fitness test2Equilibrium1 := by
  refine ⟨test2Equilibrium1_mem_massSimplex.1, 3, fun i ↦ ?_⟩
  have hc0 : test2Equilibrium1 0 = 1 / 10 := rfl
  have hc1 : test2Equilibrium1 1 = 8 / 10 := rfl
  have hc2 : test2Equilibrium1 2 = 1 / 10 := rfl
  have hlog_ne : Real.log 7 - Real.log 15 ≠ 0 :=
    sub_ne_zero.mpr (Real.log_lt_log (by norm_num) (by norm_num)).ne
  have hsin_ne : Real.sin (-1 / 2) ≠ 0 := by
    have hpi : (1 : ℝ) / 2 < Real.pi := by linarith [Real.pi_gt_three]
    have hpos : 0 < Real.sin (1 / 2) := Real.sin_pos_of_pos_of_lt_pi (by norm_num) hpi
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.sin_neg]
    linarith
  fin_cases i
  · change (10 * test2Equilibrium1 2 - 2) ^ 2 *
        ((Real.exp (10 * test2Equilibrium1 0 - 1)) ^ ((1 : ℝ) / 10) +
          Real.sin (5 * Real.pi / 8 * test2Equilibrium1 1) +
          Real.cosh (test2Equilibrium1 2 ^ 2 - 1 / 100)) = 3
    rw [hc0, hc1, hc2]
    have he0 : 10 * (1 / 10 : ℝ) - 1 = 0 := by norm_num
    have hs0 : (5 * Real.pi / 8) * (8 / 10 : ℝ) = Real.pi / 2 := by ring
    have hq0 : (1 / 10 : ℝ) ^ 2 - 1 / 100 = 0 := by norm_num
    have hp0 : (10 * (1 / 10 : ℝ) - 2) ^ 2 = 1 := by norm_num
    rw [hp0, one_mul, he0, Real.exp_zero, Real.one_rpow, hs0, Real.sin_pi_div_two, hq0,
      Real.cosh_zero]
    norm_num
  · change Real.log ((4 * test2Equilibrium1 0 + 1) / 3) *
        ((2 + test2Equilibrium1 0 + test2Equilibrium1 1 + test2Equilibrium1 2) /
          (Real.log 7 - Real.log 15)) = 3
    rw [hc0, hc1, hc2]
    rw [show (4 * (1 / 10 : ℝ) + 1) / 3 = 7 / 15 by norm_num,
      Real.log_div (by norm_num) (by norm_num),
      show (2 + (1 / 10 : ℝ) + 8 / 10 + 1 / 10) = 3 by norm_num]
    field_simp [hlog_ne]
  · change 3 * Real.sin (3 / 10 - test2Equilibrium1 1) * (Real.sin (-1 / 2))⁻¹ *
        Real.sqrt (125 * test2Equilibrium1 0 * test2Equilibrium1 1 * test2Equilibrium1 2) = 3
    rw [hc0, hc1, hc2, show (3 / 10 : ℝ) - 8 / 10 = -1 / 2 by norm_num,
      show 125 * (1 / 10 : ℝ) * (8 / 10) * (1 / 10) = 1 by norm_num,
      Real.sqrt_one, mul_one, mul_assoc, mul_inv_cancel₀ hsin_ne, mul_one]

/-- Verification that `test2Equilibrium2 = [0.5, 0.3, 0.2]ᵀ` is an internal equilibrium of
`test2Fitness` with constant fitness `f** = 0`. -/
theorem isInternalEquilibrium_test2Equilibrium2 :
    IsInternalEquilibrium test2Fitness test2Equilibrium2 := by
  refine ⟨test2Equilibrium2_mem_massSimplex.1, 0, fun i ↦ ?_⟩
  have hc0 : test2Equilibrium2 0 = 5 / 10 := rfl
  have hc1 : test2Equilibrium2 1 = 3 / 10 := rfl
  have hc2 : test2Equilibrium2 2 = 2 / 10 := rfl
  fin_cases i
  · change (10 * test2Equilibrium2 2 - 2) ^ 2 *
        ((Real.exp (10 * test2Equilibrium2 0 - 1)) ^ ((1 : ℝ) / 10) +
          Real.sin (5 * Real.pi / 8 * test2Equilibrium2 1) +
          Real.cosh (test2Equilibrium2 2 ^ 2 - 1 / 100)) = 0
    rw [hc2, show 10 * (2 / 10 : ℝ) - 2 = 0 by norm_num, zero_pow two_ne_zero, zero_mul]
  · change Real.log ((4 * test2Equilibrium2 0 + 1) / 3) *
        ((2 + test2Equilibrium2 0 + test2Equilibrium2 1 + test2Equilibrium2 2) /
          (Real.log 7 - Real.log 15)) = 0
    rw [hc0, show (4 * (5 / 10 : ℝ) + 1) / 3 = 1 by norm_num, Real.log_one, zero_mul]
  · change 3 * Real.sin (3 / 10 - test2Equilibrium2 1) * (Real.sin (-1 / 2))⁻¹ *
        Real.sqrt (125 * test2Equilibrium2 0 * test2Equilibrium2 1 * test2Equilibrium2 2) = 0
    rw [hc1, show (3 / 10 : ℝ) - 3 / 10 = 0 by norm_num, Real.sin_zero, mul_zero, zero_mul,
      zero_mul]

/-- Exact equilibrium distance `D*(t_n) = 0` for `rationalIterate` on Test 2 starting at
`test2Equilibrium1` for any stepsize sequence `hSeq`. -/
theorem equilibriumL1Distance_test2_eq_zero (hSeq : ℕ → ℝ) (n : ℕ) :
    equilibriumL1Distance test2Equilibrium1
      (rationalIterate test2Fitness hSeq test2Equilibrium1 n) = 0 := by
  rw [equilibriumL1Distance_eq_zero_iff,
    rationalIterate_eq_self_of_isInternalEquilibrium isInternalEquilibrium_test2Equilibrium1 hSeq n]

end Test2Equilibria

/-! ## 4. Test 3: Six-Species Discrete Quotient Rule and Global Residual Decay -/

section Test3DiscreteQuotient

/-- Cosine coupling index map from Section 5 Test 3 `(eq:Test 3)`:
`i ↦ 0` for `i ∈ {0, 5}`, and `i ↦ i + 1` for `i ∈ {1, 2, 3, 4}`. -/
def test3CosIndex (i : Fin 6) : Fin 6 :=
  if i = 0 ∨ i = 5 then 0 else i + 1

/-- Nonlinear periodic fitness `f : ℝ⁶ → ℝ⁶` from Section 5 Test 3 `(eq:Test 3)`. -/
noncomputable def test3Fitness (x : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 fun i ↦
    4 * Real.sin (6 * Real.pi * x i) + Real.cos (5 * Real.pi * x (test3CosIndex i))

/-- Smoothness `ContDiff ℝ ⊤ test3Fitness` on `EuclideanSpace ℝ (Fin 6)`. -/
theorem contDiff_test3Fitness : ContDiff ℝ ⊤ test3Fitness := by
  refine contDiff_euclideanSpace_fun fun i ↦ ?_
  change ContDiff ℝ ⊤ fun x : EuclideanSpace ℝ (Fin 6) ↦
    4 * Real.sin (6 * Real.pi * x i) + Real.cos (5 * Real.pi * x (test3CosIndex i))
  have h1 : ContDiff ℝ ⊤ fun x : EuclideanSpace ℝ (Fin 6) ↦ 4 * Real.sin (6 * Real.pi * x i) :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_coord i)))
  have h2 : ContDiff ℝ ⊤ fun x : EuclideanSpace ℝ (Fin 6) ↦
      Real.cos (5 * Real.pi * x (test3CosIndex i)) :=
    Real.contDiff_cos.comp (contDiff_const.mul (contDiff_coord (test3CosIndex i)))
  exact h1.add h2

/-- Raw rational initial vector `x⁰` printed in Section 5 Test 3. -/
noncomputable def test3RawInit : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2
    ![2774471 / 231910617,
      98983369 / 1352447194,
      97928969 / 287827985,
      12404831 / 894275012,
      14625008 / 87442077,
      38055861 / 96713983]

/-- Strictly positive simplex-normalized initial vector `test3Init := simplexNormalize test3RawInit`
lying in `ODE.massSimplex (Fin 6) 1`. -/
noncomputable def test3Init : EuclideanSpace ℝ (Fin 6) :=
  simplexNormalize test3RawInit

/-- Strict coordinate positivity of `Papers.arxiv_2507_22609.test3RawInit`. -/
theorem test3RawInit_pos (i : Fin 6) : 0 < test3RawInit i := by
  fin_cases i <;> simp [test3RawInit]

/-- Total mass of `Papers.arxiv_2507_22609.test3RawInit` is strictly positive and within `10⁻¹⁵`
of `1`. -/
theorem abs_sum_test3RawInit_sub_one_lt :
    |∑ i : Fin 6, test3RawInit i - 1| < 1 / 10 ^ 15 := by
  simp only [Fin.sum_univ_six, test3RawInit]
  norm_num

/-- Simplex membership and strict positivity of `Papers.arxiv_2507_22609.test3Init`. -/
theorem test3Init_mem_massSimplex :
    test3Init ∈ ODE.massSimplex (Fin 6) 1 ∧ ∀ i : Fin 6, 0 < test3Init i := by
  have hsum : 0 < ∑ i : Fin 6, test3RawInit i :=
    Finset.sum_pos (fun i _ ↦ test3RawInit_pos i) Finset.univ_nonempty
  refine ⟨simplexNormalize_mem_massSimplex (fun i ↦ (test3RawInit_pos i).le) hsum.ne',
    fun i ↦ simplexNormalize_pos (test3RawInit_pos i) hsum⟩

/-- Even starting directly from `test3RawInit`, the first rational step lands in
`ODE.massSimplex (Fin 6) 1`. -/
theorem rationalStep_test3RawInit_mem_massSimplex (h : ℝ) :
    rationalStep test3Fitness h test3RawInit ∈ ODE.massSimplex (Fin 6) 1 := by
  have hsum : 0 < ∑ i : Fin 6, test3RawInit i :=
    Finset.sum_pos (fun i _ ↦ test3RawInit_pos i) Finset.univ_nonempty
  exact mem_massSimplex_rationalStep_of_nonneg test3Fitness h
    (fun i ↦ (test3RawInit_pos i).le) hsum

/-- Quotient-rule residual matrix `Q^n_{i,j} = x^{n+1}_i / x^{n+1}_j - (x^n_i / x^n_j) *`
`exp (h_n * (f_i(x^n) - f_j(x^n)))` from Section 5 Test 3. -/
noncomputable def quotientResidualMatrix {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) (n : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    x (n + 1) i / x (n + 1) j - (x n i / x n j) * Real.exp (hSeq n * fitnessDiff f (x n) i j)

/-- Defining equality for `Papers.arxiv_2507_22609.quotientResidualMatrix`. -/
theorem quotientResidualMatrix_apply {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) (n : ℕ) (i j : Fin N) :
    quotientResidualMatrix f hSeq x n i j =
      x (n + 1) i / x (n + 1) j - (x n i / x n j) * Real.exp (hSeq n * fitnessDiff f (x n) i j) :=
  rfl

/-- Instantaneous residual average `R^n = N⁻² * ∑ i, ∑ j, |Q^n_{i,j}|` from Section 5 Test 3. -/
noncomputable def quotientResidualAvg {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (N ^ 2 : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, |Q i j|

/-- Defining equality for `Papers.arxiv_2507_22609.quotientResidualAvg`. -/
theorem quotientResidualAvg_def {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    quotientResidualAvg Q = (N ^ 2 : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, |Q i j| := rfl

/-- Global-in-time quotient residual `R_Q(h) = h * ∑_{n=0}^M R^n` from `(eq:residual average)`. -/
noncomputable def globalQuotientResidual {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ) (M : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) : ℝ :=
  h * ∑ n ∈ Finset.range (M + 1), quotientResidualAvg (quotientResidualMatrix f (fun _ ↦ h) x n)

/-- Defining equality for `Papers.arxiv_2507_22609.globalQuotientResidual`. -/
theorem globalQuotientResidual_def {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ) (M : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin N)) :
    globalQuotientResidual f h M x =
      h * ∑ n ∈ Finset.range (M + 1),
        quotientResidualAvg (quotientResidualMatrix f (fun _ ↦ h) x n) := rfl

/-- Uniform quadratic decay
`globalQuotientResidual f h M (rationalIterate f (fun _ ↦ h) x₀) ≤ C * h²` for fixed stepsizes
`h ∈ (0, T]` with `M * h ≤ T`, under `C¹` fitness regularity on `ODE.massSimplex (Fin N) 1`. -/
theorem globalQuotientResidual_le_sq {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin N) 1)
    (hx₀_pos : ∀ i : Fin N, 0 < x₀ i) {T : ℝ} (hT : 0 < T) :
    ∃ C > 0, ∀ (M : ℕ) (h : ℝ), h ∈ Ioc 0 T → (M : ℝ) * h ≤ T →
      globalQuotientResidual f h M (rationalIterate f (fun _ ↦ h) x₀) ≤ C * h ^ 2 := by
  have hf_cont : ContinuousOn f (ODE.massSimplex (Fin N) 1) := fun ξ hξ ↦
    (hf ξ hξ).continuousAt.continuousWithinAt
  obtain ⟨K, hK, hratio⟩ := exists_ratio_upper_bound_rationalIterate hf_cont T
  obtain ⟨Cdqr, hCdqr, hdqr⟩ := discrete_quotient_rule_step_of_contDiffAt_one hf T
  have hN : 0 < N := pos_of_mem_massSimplex hx₀
  let R₀ : ℝ := (Finset.univ : Finset (Fin N × Fin N)).sup'
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ (fun p ↦ x₀ p.1 / x₀ p.2)
  have hR₀_pos : 0 < R₀ := by
    have h0 : 0 < x₀ ⟨0, hN⟩ / x₀ ⟨0, hN⟩ := div_pos (hx₀_pos _) (hx₀_pos _)
    have hle : x₀ ⟨0, hN⟩ / x₀ ⟨0, hN⟩ ≤ R₀ := by
      dsimp [R₀]
      exact Finset.le_sup' (fun p : Fin N × Fin N ↦ x₀ p.1 / x₀ p.2)
        (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩))
    exact h0.trans_le hle
  refine ⟨2 * T * (R₀ * Real.exp (K * max T 0) * Cdqr), by positivity,
    fun M h hh hMT ↦ ?_⟩
  have hgrid : ∀ n : ℕ, timeGrid (fun _ ↦ h) n = (n : ℝ) * h := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [timeGrid_succ, ih]; push_cast; ring
  have hT_grid : timeGrid (fun _ ↦ h) M ≤ T := by simpa [hgrid M] using hMT
  have hR_le : ∀ n ∈ Finset.range (M + 1),
      quotientResidualAvg (quotientResidualMatrix f (fun _ ↦ h)
        (rationalIterate f (fun _ ↦ h) x₀) n) ≤ R₀ * Real.exp (K * max T 0) * Cdqr * h ^ 2 :=
    fun n hn ↦ by
      have hn_le : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hxn_mem : rationalIterate f (fun _ ↦ h) x₀ n ∈ ODE.massSimplex (Fin N) 1 :=
        mem_massSimplex_rationalIterate f (fun _ ↦ h) hx₀ n
      have hQ_le : ∀ i j : Fin N,
          |quotientResidualMatrix f (fun _ ↦ h) (rationalIterate f (fun _ ↦ h) x₀) n i j| ≤
            R₀ * Real.exp (K * max T 0) * Cdqr * h ^ 2 := fun i j ↦ by
        have hxj_pos : 0 < rationalIterate f (fun _ ↦ h) x₀ n j :=
          rationalIterate_pos f (fun _ ↦ h) hx₀ (hx₀_pos j) n
        obtain ⟨_, err, herr_bd, herr_eq⟩ :=
          hdqr h ⟨hh.1.le, hh.2⟩ (rationalIterate f (fun _ ↦ h) x₀ n) hxn_mem i j hxj_pos
        rw [quotientResidualMatrix_apply, rationalIterate_succ, herr_eq]
        have hid :
            (rationalIterate f (fun _ ↦ h) x₀ n i / rationalIterate f (fun _ ↦ h) x₀ n j) *
                (Real.exp (h * fitnessDiff f (rationalIterate f (fun _ ↦ h) x₀ n) i j) + err) -
              (rationalIterate f (fun _ ↦ h) x₀ n i / rationalIterate f (fun _ ↦ h) x₀ n j) *
                Real.exp (h * fitnessDiff f (rationalIterate f (fun _ ↦ h) x₀ n) i j) =
              (rationalIterate f (fun _ ↦ h) x₀ n i / rationalIterate f (fun _ ↦ h) x₀ n j) *
                err := by ring
        rw [hid, abs_mul]
        have hr_bd := (hratio M (fun _ ↦ h) x₀ (fun _ _ ↦ hh.1.le) hT_grid hx₀ i j (hx₀_pos j)
          n hn_le).2
        have hq_nn : 0 ≤ rationalIterate f (fun _ ↦ h) x₀ n i /
            rationalIterate f (fun _ ↦ h) x₀ n j :=
          div_nonneg (hxn_mem.1 i) hxj_pos.le
        have hq_bd :
            |rationalIterate f (fun _ ↦ h) x₀ n i / rationalIterate f (fun _ ↦ h) x₀ n j| ≤
              R₀ * Real.exp (K * max T 0) := by
          rw [abs_of_nonneg hq_nn]
          refine hr_bd.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
          exact Finset.le_sup' (fun p : Fin N × Fin N ↦ x₀ p.1 / x₀ p.2) (Finset.mem_univ (i, j))
        calc |rationalIterate f (fun _ ↦ h) x₀ n i / rationalIterate f (fun _ ↦ h) x₀ n j| * |err|
            ≤ (R₀ * Real.exp (K * max T 0)) * (Cdqr * h ^ 2) :=
              mul_le_mul hq_bd herr_bd (abs_nonneg _) (by positivity)
          _ = R₀ * Real.exp (K * max T 0) * Cdqr * h ^ 2 := by ring
      have hN_pos : (0 : ℝ) < (N ^ 2 : ℝ) := by positivity
      rw [quotientResidualAvg_def]
      calc (N ^ 2 : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
            |quotientResidualMatrix f (fun _ ↦ h) (rationalIterate f (fun _ ↦ h) x₀) n i j|
          ≤ (N ^ 2 : ℝ)⁻¹ * ∑ _ : Fin N, ∑ _ : Fin N,
              (R₀ * Real.exp (K * max T 0) * Cdqr * h ^ 2) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hQ_le i j)
              (inv_nonneg.mpr hN_pos.le)
        _ = R₀ * Real.exp (K * max T 0) * Cdqr * h ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hN_pos.ne']
  have hM1_le : (M + 1 : ℝ) * h ≤ 2 * T := by linarith [hh.2]
  rw [globalQuotientResidual_def]
  calc h * ∑ n ∈ Finset.range (M + 1),
        quotientResidualAvg (quotientResidualMatrix f (fun _ ↦ h)
          (rationalIterate f (fun _ ↦ h) x₀) n)
      ≤ h * ∑ _ ∈ Finset.range (M + 1), (R₀ * Real.exp (K * max T 0) * Cdqr * h ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hR_le) hh.1.le
    _ = ((M + 1 : ℝ) * h) * (R₀ * Real.exp (K * max T 0) * Cdqr * h ^ 2) := by
        simp [Finset.card_range]; ring
    _ ≤ (2 * T) * (R₀ * Real.exp (K * max T 0) * Cdqr * h ^ 2) :=
        mul_le_mul_of_nonneg_right hM1_le (by positivity)
    _ = 2 * T * (R₀ * Real.exp (K * max T 0) * Cdqr) * h ^ 2 := by ring

/-- Quadratic decay of `globalQuotientResidual` on Test 3 over `[0, 5]` from `test3Init`. -/
theorem test3_globalQuotientResidual_le :
    ∃ C > 0, ∀ (M : ℕ) (h : ℝ), h ∈ Ioc 0 5 → (M : ℝ) * h ≤ 5 →
      globalQuotientResidual test3Fitness h M (rationalIterate test3Fitness (fun _ ↦ h) test3Init) ≤
        C * h ^ 2 :=
  globalQuotientResidual_le_sq (fun _ _ ↦ contDiff_test3Fitness.contDiffAt.of_le le_top)
    test3Init_mem_massSimplex.1 test3Init_mem_massSimplex.2 (by norm_num)

end Test3DiscreteQuotient

/-! ## 5. Test 4: Five-Species Oscillatory Benchmark and Adaptive Error Control -/

section Test4AdaptiveOscillatory

/-- Parameterized five-dimensional oscillatory fitness `f^θ : ℝ⁵ → ℝ⁵` from Section 5 Test 4
`(eq:test5_details)`. -/
noncomputable def test4Fitness (θ : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2
    ![θ * (4 * (x 1 - x 4) + 8 * Real.tanh (3 * x 3 - 9 / 10)),
      θ * (4 * (x 2 - x 0) + 6 * Real.tanh (2 * x 4 - 2 / 5)),
      θ * (4 * (x 3 - x 1) + 7 * Real.tanh (4 * x 0 - 1)),
      θ * (4 * (x 4 - x 2) + 6 * Real.tanh (3 * x 1 - 6 / 5)),
      θ * (4 * (x 0 - x 3) + 5 * Real.tanh (5 * x 2 - 7 / 4))]

/-- Initial distribution `x⁰ = [0.22, 0.19, 0.21, 0.18, 0.20]ᵀ ∈ Δ⁴` from Section 5 Test 4
`(eq:test5_details)`. -/
noncomputable def test4Init : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![22 / 100, 19 / 100, 21 / 100, 18 / 100, 20 / 100]

/-- Simplex membership and strict positivity of `Papers.arxiv_2507_22609.test4Init`. -/
theorem test4Init_mem_massSimplex :
    test4Init ∈ ODE.massSimplex (Fin 5) 1 ∧ ∀ i : Fin 5, 0 < test4Init i := by
  refine ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩
  · fin_cases i <;> simp [test4Init] <;> norm_num
  · simp [test4Init, Fin.sum_univ_five]; norm_num
  · fin_cases i <;> simp [test4Init]

private lemma contDiff_real_tanh : ContDiff ℝ ⊤ Real.tanh := by
  have heq : Real.tanh = fun x : ℝ ↦ (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) :=
    funext Real.tanh_eq
  rw [heq]
  exact ContDiff.div
    ((Real.contDiff_exp).sub (Real.contDiff_exp.comp contDiff_neg))
    ((Real.contDiff_exp).add (Real.contDiff_exp.comp contDiff_neg))
    fun x ↦ (add_pos (Real.exp_pos x) (Real.exp_pos (-x))).ne'

private lemma contDiff_test4Coord (θ c₁ c₂ c₃ : ℝ) (i j k : Fin 5) :
    ContDiff ℝ ⊤ fun x : EuclideanSpace ℝ (Fin 5) ↦
      θ * (4 * (x i - x j) + c₁ * Real.tanh (c₂ * x k - c₃)) :=
  contDiff_const.mul ((contDiff_const.mul ((contDiff_coord i).sub (contDiff_coord j))).add
    (contDiff_const.mul (contDiff_real_tanh.comp
      ((contDiff_const.mul (contDiff_coord k)).sub contDiff_const))))

/-- Smoothness `ContDiff ℝ ⊤ (test4Fitness θ)` for every parameter `θ : ℝ`. -/
theorem contDiff_test4Fitness (θ : ℝ) : ContDiff ℝ ⊤ (test4Fitness θ) := by
  refine contDiff_euclideanSpace_fun fun i ↦ ?_
  fin_cases i
  · exact contDiff_test4Coord θ 8 3 (9 / 10) 1 4 3
  · exact contDiff_test4Coord θ 6 2 (2 / 5) 2 0 4
  · exact contDiff_test4Coord θ 7 4 1 3 1 0
  · exact contDiff_test4Coord θ 6 3 (6 / 5) 4 2 1
  · exact contDiff_test4Coord θ 5 5 (7 / 4) 0 3 2

/-- Unconditional simplex invariance and strict positivity along `rationalIterate` for Test 4. -/
theorem test4_rationalIterate_invariance (θ : ℝ) (hSeq : ℕ → ℝ) (n : ℕ) :
    rationalIterate (test4Fitness θ) hSeq test4Init n ∈ ODE.massSimplex (Fin 5) 1 ∧
      ∀ i : Fin 5, 0 < rationalIterate (test4Fitness θ) hSeq test4Init n i :=
  ⟨mem_massSimplex_rationalIterate _ hSeq test4Init_mem_massSimplex.1 n, fun i ↦
    rationalIterate_pos _ hSeq test4Init_mem_massSimplex.1 (test4Init_mem_massSimplex.2 i) n⟩

/-- Global second-order convergence on `[0, 10]` for Test 4 `(eq:test5_details)` at any `θ : ℝ`. -/
theorem test4_rationalIterate_convergence (θ : ℝ) :
    ∃ C > 0, ∀ (M : ℕ) (hSeq : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 5))
      (x : ℝ → EuclideanSpace ℝ (Fin 5)),
      (∀ n < M, 0 < hSeq n) → timeGrid hSeq M ≤ 10 →
      x₀ ∈ ODE.massSimplex (Fin 5) 1 → ContinuousOn x (Icc 0 10) → x 0 = x₀ →
      (∀ t ∈ Ioo 0 10, HasDerivAt x (replicatorField (test4Fitness θ) (x t)) t) →
      ∀ n ≤ M,
        ‖x (timeGrid hSeq n) - rationalIterate (test4Fitness θ) hSeq x₀ n‖ ≤
          C * maxStepsize hSeq M ^ 2 :=
  norm_sol_sub_rationalIterate_le
    (fun _ _ ↦ (contDiff_test4Fitness θ).contDiffAt.of_le le_top) 10

/-- Discrete quotient rule for Test 4 `(eq:test5_details)` on `[0, 10]` at any `θ : ℝ`. -/
theorem test4_discrete_quotient_rule (θ : ℝ) :
    ∃ C > 0, ∀ (hSeq : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 5)),
      (∀ n : ℕ, hSeq n ∈ Icc 0 10) → x₀ ∈ ODE.massSimplex (Fin 5) 1 →
      ∀ i j : Fin 5, 0 < x₀ j → ∀ n : ℕ,
        0 < rationalIterate (test4Fitness θ) hSeq x₀ n j ∧
          0 < rationalIterate (test4Fitness θ) hSeq x₀ (n + 1) j ∧
          ∃ err : ℝ, |err| ≤ C * hSeq n ^ 2 ∧
            rationalIterate (test4Fitness θ) hSeq x₀ (n + 1) i /
                rationalIterate (test4Fitness θ) hSeq x₀ (n + 1) j =
              (rationalIterate (test4Fitness θ) hSeq x₀ n i /
                  rationalIterate (test4Fitness θ) hSeq x₀ n j) *
                (Real.exp (hSeq n * fitnessDiff (test4Fitness θ)
                    (rationalIterate (test4Fitness θ) hSeq x₀ n) i j) + err) :=
  discrete_quotient_rule (fun _ _ ↦ (contDiff_test4Fitness θ).contDiffAt.of_le le_top) 10

/-- Uniform `O(h²)` scaling of the adaptive embedded error estimate on Test 4 for uniform positive
tolerances `τ_i^{abs} = τ_i^{rel} = τ` (`τ > 0`) on `[0, 10]`. -/
theorem test4_adaptive_errorEstimate_bound (θ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ C > 0, ∀ h ∈ Icc (0 : ℝ) 10, ∀ ξ ∈ ODE.massSimplex (Fin 5) 1,
      let τVec : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 fun _ ↦ τ
      let xNext := rationalStep (test4Fitness θ) h ξ
      let χNext := auxStep (test4Fitness θ) h ξ
      normalizedErrorEstimate xNext χNext (adaptiveThreshold τVec τVec xNext χNext) ≤
        C * h ^ 2 :=
  adaptive_errorEstimate_uniform_bound (by norm_num : 0 < 5)
    (fun _ _ ↦ (contDiff_test4Fitness θ).contDiffAt.of_le le_top)
    (τAbs := WithLp.toLp 2 fun _ ↦ τ) (τRel := WithLp.toLp 2 fun _ ↦ τ)
    (fun _ ↦ hτ) (fun _ ↦ hτ.le) 10

end Test4AdaptiveOscillatory

end Papers.arxiv_2507_22609

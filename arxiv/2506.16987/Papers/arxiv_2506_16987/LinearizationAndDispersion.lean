module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Holroyd, Radu Cimpeanu, Susana N.
   Gomes, "Non-linear estimators for the observation and stabilisation of falling liquid films",
   arXiv:2506.16987 (v1), https://arxiv.org/abs/2506.16987v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2506_16987.ThinFilmPDEs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Nusselt Linearization, Fourier Dispersion, and Unstable Mode Count

This module formalizes Section 3.2 (`sub:control_with_full_information`, equations `(3.8)`–`(3.10)`)
and Section 4.2 (`sub:estimation_and_control`, `fig:flux-comparision` and equation `(4.11)`) of
Oscar Holroyd, Radu Cimpeanu, and Susana N. Gomes, *Non-linear estimators for the observation and
stabilisation of falling liquid films* (`arXiv:2506.16987v1`), in Lean with standard Lean axioms.

## Main declarations

- `linBenneyRHS`, `linWRHeightRHS`, `linWRFluxRHS`: linearized Benney (`eqn:lin_benney`) and
  coupled weighted-residual (`eqn:lin_wr1`, `eqn:lin_wr2`) PDE operators around `(1, 2/3, 0)`.
- `hasDerivAt_benneyRHS_nusselt`, `hasDerivAt_weightedResidual_nusselt`: exact Gateaux/Fréchet
  linearization of the nonlinear Benney and weighted-residual equations at the Nusselt state.
- `leadingOrderFlux`, `leadingOrderFlux_nusselt_expansion`, `printedLeadingOrderFlux`,
  `printedLeadingOrderFlux_nusselt_deviation`, `abs_printedLeadingOrderFlux_sub_lt`,
  `printedLeadingOrderFlux_discrepancy_witness`: leading-order lubrication flux closure
  `q_0(h) = (2/3) h^3` vs. the literal printed linear approximation `q = 2h/3`
  (`article-arxiv.tex:391,395`, `fig:flux-comparision`) and its underestimation of deviations from
  `q_N = 2/3`.
- `benneyGrowthRate`, `criticalReynolds`, `benneyGrowthRate_re_pos_iff`,
  `wrDispersionPoly`, `wrDispersionPoly_roots_re_lt_zero_iff`: spatial Fourier dispersion
  analysis proving that both Benney and weighted-residual models share the exact neutral
  stability curve `k^2 = Ca ((8/5) Re - 2 cot θ)` and critical Reynolds number
  `Re_c = (5/4) cot θ`.
- `unstableModeCount`, `unstableModeCount_eq_card`, `unstableModeCount_benchmark_re50`:
  exact linearly unstable Fourier mode count `(4.11)` and the `Re = 50, Ca = 0.01` benchmark
  (`n_u = 9`).

## Source correspondence (`article-arxiv.tex`, Sections 3.2 & 4.2, lines 266–275 & 391–420)

- `sub:control_with_full_information` (equations `(3.8)`–`(3.10)`): `linBenneyRHS`,
  `linWRHeightRHS`, `linWRFluxRHS`, `hasDerivAt_benneyRHS_nusselt`,
  `hasDerivAt_weightedResidual_nusselt`.
- `sub:estimation_and_control` (`fig:flux-comparision`, lines 391–398): `printedLeadingOrderFlux`,
  `printedLeadingOrderFlux_nusselt_deviation`, `abs_printedLeadingOrderFlux_sub_lt`,
  `printedLeadingOrderFlux_discrepancy_witness`, `leadingOrderFlux`,
  `leadingOrderFlux_nusselt_expansion`.
- `sub:estimation_and_control` (equation `(4.11)`, lines 415–420): `benneyGrowthRate`,
  `criticalReynolds`, `wrDispersionPoly`, `wrDispersionPoly_roots_re_lt_zero_iff`,
  `unstableModeCount`, `unstableModeCount_eq_card`, `unstableModeCount_benchmark_re50`.

## Formalization Notes

In Section 4.2 (`article-arxiv.tex:391,395`, `fig:flux-comparision`), the text and caption print
the linear leading-order approximation `q = 2h/3` (`printedLeadingOrderFlux`), whereas the `O(1)`
lubrication closure from `(2.14)`–`(2.15)` is `q_0(h) = (2/3) h^3` (`leadingOrderFlux`). Both
agree at the Nusselt equilibrium `h = 1` (`2/3`), while `printedLeadingOrderFlux` strictly
underestimates `|q - 2/3|` relative to `leadingOrderFlux` at every non-Nusselt positive film
height (`abs_printedLeadingOrderFlux_sub_lt`).
-/

public section

noncomputable section

open Polynomial

namespace Papers.arxiv_2506_16987

/-! ### 1. Linearized Benney and Weighted-Residual PDE Operators (`eqn:lin_benney`, `eqn:lin_wr1`,
`eqn:lin_wr2`) -/

/-- Linearized Benney PDE right-hand side around the Nusselt flat film `(h₀ = 1, f₀ = 0)`
(`eqn:lin_benney`):
`[-2 ∂_x + ((2 cot θ)/3 - 8 Re / 15) ∂_{xx} - (1/(3 Ca)) ∂_{xxxx}] ĥ + [1 + (2 Re / 3) ∂_x] f̂`. -/
def linBenneyRHS (P : ThinFilmParams) (hHat fHat : ℝ → ℝ) (x : ℝ) : ℝ :=
  -2 * deriv hHat x + ((2 * Real.cot P.θ) / 3 - 8 * P.Re / 15) * iteratedDeriv 2 hHat x -
    (1 / (3 * P.Ca)) * iteratedDeriv 4 hHat x + fHat x + (2 * P.Re / 3) * deriv fHat x

theorem linBenneyRHS_def (P : ThinFilmParams) (hHat fHat : ℝ → ℝ) (x : ℝ) :
    linBenneyRHS P hHat fHat x =
      -2 * deriv hHat x + ((2 * Real.cot P.θ) / 3 - 8 * P.Re / 15) * iteratedDeriv 2 hHat x -
        (1 / (3 * P.Ca)) * iteratedDeriv 4 hHat x + fHat x + (2 * P.Re / 3) * deriv fHat x :=
  by rfl

@[simp, grind =]
theorem linBenneyRHS_apply (P : ThinFilmParams) (hHat fHat : ℝ → ℝ) (x : ℝ) :
    linBenneyRHS P hHat fHat x =
      -2 * deriv hHat x + ((2 * Real.cot P.θ) / 3 - 8 * P.Re / 15) * iteratedDeriv 2 hHat x -
        (1 / (3 * P.Ca)) * iteratedDeriv 4 hHat x + fHat x + (2 * P.Re / 3) * deriv fHat x :=
  by rfl

/-- Linearized weighted-residual height equation (`eqn:lin_wr1`): `ĥ_t = -q̂_x + f̂`. -/
def linWRHeightRHS (qHat fHat : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv qHat x + fHat x

theorem linWRHeightRHS_def (qHat fHat : ℝ → ℝ) (x : ℝ) :
    linWRHeightRHS qHat fHat x = -deriv qHat x + fHat x :=
  by rfl

@[simp, grind =]
theorem linWRHeightRHS_apply (qHat fHat : ℝ → ℝ) (x : ℝ) :
    linWRHeightRHS qHat fHat x = -deriv qHat x + fHat x :=
  by rfl

/-- Linearized weighted-residual flux equation (`eqn:lin_wr2`):
`q̂_t = [5 / Re + (4/7 - (5 cot θ)/(3 Re)) ∂_x + (5 / (6 Re Ca)) ∂_{xxx}] ĥ -
[5 / (2 Re) + (34/21) ∂_x] q̂ + (1/3) f̂`. -/
def linWRFluxRHS (P : ThinFilmParams) (hHat qHat fHat : ℝ → ℝ) (x : ℝ) : ℝ :=
  (5 / P.Re) * hHat x + (4 / 7 - 5 * Real.cot P.θ / (3 * P.Re)) * deriv hHat x +
    (5 / (6 * P.Re * P.Ca)) * iteratedDeriv 3 hHat x -
    (5 / (2 * P.Re)) * qHat x - (34 / 21) * deriv qHat x + (1 / 3) * fHat x

theorem linWRFluxRHS_def (P : ThinFilmParams) (hHat qHat fHat : ℝ → ℝ) (x : ℝ) :
    linWRFluxRHS P hHat qHat fHat x =
      (5 / P.Re) * hHat x + (4 / 7 - 5 * Real.cot P.θ / (3 * P.Re)) * deriv hHat x +
        (5 / (6 * P.Re * P.Ca)) * iteratedDeriv 3 hHat x -
        (5 / (2 * P.Re)) * qHat x - (34 / 21) * deriv qHat x + (1 / 3) * fHat x :=
  by rfl

@[simp, grind =]
theorem linWRFluxRHS_apply (P : ThinFilmParams) (hHat qHat fHat : ℝ → ℝ) (x : ℝ) :
    linWRFluxRHS P hHat qHat fHat x =
      (5 / P.Re) * hHat x + (4 / 7 - 5 * Real.cot P.θ / (3 * P.Re)) * deriv hHat x +
        (5 / (6 * P.Re * P.Ca)) * iteratedDeriv 3 hHat x -
        (5 / (2 * P.Re)) * qHat x - (34 / 21) * deriv qHat x + (1 / 3) * fHat x :=
  by rfl

/-- Exact spatial derivatives of `ξ ↦ 1 + ε * hHat ξ` for smooth `hHat`. -/
private lemma deriv_one_add_smul {hHat : ℝ → ℝ} (hh : ContDiff ℝ 5 hHat) (ε x : ℝ) :
    deriv (fun ξ ↦ 1 + ε * hHat ξ) x = ε * deriv hHat x ∧
      iteratedDeriv 2 (fun ξ ↦ 1 + ε * hHat ξ) x = ε * iteratedDeriv 2 hHat x ∧
      iteratedDeriv 3 (fun ξ ↦ 1 + ε * hHat ξ) x = ε * iteratedDeriv 3 hHat x ∧
      iteratedDeriv 4 (fun ξ ↦ 1 + ε * hHat ξ) x = ε * iteratedDeriv 4 hHat x := by
  have hd1 : deriv (fun ξ ↦ 1 + ε * hHat ξ) = fun ξ ↦ ε * deriv hHat ξ := by
    ext ξ
    have hdiff : DifferentiableAt ℝ hHat ξ := (hh.differentiable (by norm_num)) ξ
    have hd := (hasDerivAt_const ξ (1 : ℝ)).fun_add (hdiff.hasDerivAt.const_mul ε)
    rw [zero_add] at hd
    exact hd.deriv
  have hd2 : iteratedDeriv 2 (fun ξ ↦ 1 + ε * hHat ξ) = fun ξ ↦ ε * iteratedDeriv 2 hHat ξ := by
    ext ξ
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hd1]
    have hdiff : DifferentiableAt ℝ (deriv hHat) ξ := by
      rw [← iteratedDeriv_one]
      exact (hh.differentiable_iteratedDeriv 1 (by norm_num)) ξ
    have hd := hdiff.hasDerivAt.const_mul ε
    rw [hd.deriv, iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  have hd3 : iteratedDeriv 3 (fun ξ ↦ 1 + ε * hHat ξ) = fun ξ ↦ ε * iteratedDeriv 3 hHat ξ := by
    ext ξ
    rw [iteratedDeriv_succ (n := 2), hd2]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv 2 hHat) ξ :=
      (hh.differentiable_iteratedDeriv 2 (by norm_num)) ξ
    have hd := hdiff.hasDerivAt.const_mul ε
    rw [hd.deriv, iteratedDeriv_succ (n := 2)]
  have hd4 : iteratedDeriv 4 (fun ξ ↦ 1 + ε * hHat ξ) = fun ξ ↦ ε * iteratedDeriv 4 hHat ξ := by
    ext ξ
    rw [iteratedDeriv_succ (n := 3), hd3]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv 3 hHat) ξ :=
      (hh.differentiable_iteratedDeriv 3 (by norm_num)) ξ
    have hd := hdiff.hasDerivAt.const_mul ε
    rw [hd.deriv, iteratedDeriv_succ (n := 3)]
  exact ⟨congrFun hd1 x, congrFun hd2 x, congrFun hd3 x, congrFun hd4 x⟩

private lemma deriv_const_add_smul {gHat : ℝ → ℝ} (hg : ContDiff ℝ 2 gHat) (c ε x : ℝ) :
    deriv (fun ξ ↦ c + ε * gHat ξ) x = ε * deriv gHat x := by
  have hdiff : DifferentiableAt ℝ gHat x := (hg.differentiable (by norm_num)) x
  have hd := (hasDerivAt_const x c).fun_add (hdiff.hasDerivAt.const_mul ε)
  rw [zero_add] at hd
  exact hd.deriv

/-- **Gateaux/Fréchet linearization of the forced Benney PDE (`eqn:lin_benney`).** Differentiating
`benneyRHS P (1 + ε • hHat) (ε • fHat) x` with respect to `ε` at `ε = 0` recovers
`linBenneyRHS P hHat fHat x` identically. -/
theorem hasDerivAt_benneyRHS_nusselt (P : ThinFilmParams) {hHat fHat : ℝ → ℝ}
    (hh : ContDiff ℝ 5 hHat) (hf : ContDiff ℝ 2 fHat) (x : ℝ) :
    HasDerivAt (fun ε ↦ benneyRHS P (fun ξ ↦ 1 + ε * hHat ξ) (fun ξ ↦ ε * fHat ξ) x)
      (linBenneyRHS P hHat fHat x) 0 := by
  have hflux_eq : ∀ ε : ℝ,
      benneyFlux P (fun ξ ↦ 1 + ε * hHat ξ) (fun ξ ↦ ε * fHat ξ) =
        fun ξ ↦
          ((1 + ε * hHat ξ) ^ 3 / 3) *
              (2 - 2 * (ε * deriv hHat ξ) * Real.cot P.θ +
                (ε * iteratedDeriv 3 hHat ξ) / P.Ca) +
            P.Re * (8 * (1 + ε * hHat ξ) ^ 6 * (ε * deriv hHat ξ) / 15 -
              2 * (1 + ε * hHat ξ) ^ 4 * (ε * fHat ξ) / 3) := by
    intro ε
    ext ξ
    obtain ⟨hd1, _, hd3, _⟩ := deriv_one_add_smul hh ε ξ
    simp only [benneyFlux_apply, benneyHydrostaticFlux_apply, hd1, hd3]
  have hderiv_flux : ∀ ε : ℝ,
      deriv (benneyFlux P (fun ξ ↦ 1 + ε * hHat ξ) (fun ξ ↦ ε * fHat ξ)) x =
        ((1 + ε * hHat x) ^ 2 * (ε * deriv hHat x)) *
            (2 - 2 * (ε * deriv hHat x) * Real.cot P.θ +
              (ε * iteratedDeriv 3 hHat x) / P.Ca) +
          ((1 + ε * hHat x) ^ 3 / 3) *
            (-2 * (ε * iteratedDeriv 2 hHat x) * Real.cot P.θ +
              (ε * iteratedDeriv 4 hHat x) / P.Ca) +
          P.Re * (8 * (6 * (1 + ε * hHat x) ^ 5 * (ε * deriv hHat x) * (ε * deriv hHat x) +
              (1 + ε * hHat x) ^ 6 * (ε * iteratedDeriv 2 hHat x)) / 15 -
            2 * (4 * (1 + ε * hHat x) ^ 3 * (ε * deriv hHat x) * (ε * fHat x) +
              (1 + ε * hHat x) ^ 4 * (ε * deriv fHat x)) / 3) := by
    intro ε
    rw [hflux_eq ε]
    have h1 : HasDerivAt (fun ξ ↦ 1 + ε * hHat ξ) (ε * deriv hHat x) x := by
      have hd := (hasDerivAt_const x (1 : ℝ)).add
        (((hh.differentiable (by norm_num)) x).hasDerivAt.const_mul ε)
      simpa [Pi.add_def] using hd
    have h2 : HasDerivAt (fun ξ ↦ deriv hHat ξ) (iteratedDeriv 2 hHat x) x := by
      have hd := ((hh.differentiable_iteratedDeriv 1 (by norm_num)) x).hasDerivAt
      rw [iteratedDeriv_one] at hd
      simpa only [iteratedDeriv_succ (n := 1), iteratedDeriv_one] using hd
    have h3 : HasDerivAt (fun ξ ↦ iteratedDeriv 3 hHat ξ) (iteratedDeriv 4 hHat x) x := by
      have hd := ((hh.differentiable_iteratedDeriv 3 (by norm_num)) x).hasDerivAt
      simpa only [iteratedDeriv_succ (n := 3)] using hd
    have hf1 : HasDerivAt (fun ξ ↦ fHat ξ) (deriv fHat x) x :=
      ((hf.differentiable (by norm_num)) x).hasDerivAt
    have h_a : HasDerivAt (fun ξ ↦ (1 + ε * hHat ξ) ^ 3 / 3)
        ((1 + ε * hHat x) ^ 2 * (ε * deriv hHat x)) x := by
      convert ((h1.pow 3).div_const (3 : ℝ)) using 1
      ring
    have h_b : HasDerivAt (fun ξ ↦ 2 - 2 * (ε * deriv hHat ξ) * Real.cot P.θ +
        (ε * iteratedDeriv 3 hHat ξ) / P.Ca)
        (-2 * (ε * iteratedDeriv 2 hHat x) * Real.cot P.θ +
          (ε * iteratedDeriv 4 hHat x) / P.Ca) x := by
      have hb1 := ((h2.const_mul ε).const_mul (2 : ℝ)).mul_const (Real.cot P.θ)
      have hb2 := (h3.const_mul ε).div_const P.Ca
      convert ((hasDerivAt_const x (2 : ℝ)).sub hb1).add hb2 using 1
      ring
    have h_c : HasDerivAt (fun ξ ↦ 8 * (1 + ε * hHat ξ) ^ 6 * (ε * deriv hHat ξ) / 15)
        (8 * (6 * (1 + ε * hHat x) ^ 5 * (ε * deriv hHat x) * (ε * deriv hHat x) +
          (1 + ε * hHat x) ^ 6 * (ε * iteratedDeriv 2 hHat x)) / 15) x := by
      have hc := (((h1.pow 6).const_mul (8 : ℝ)).fun_mul (h2.const_mul ε)).div_const (15 : ℝ)
      exact hc.congr_deriv (by dsimp; norm_num; ring)
    have h_d : HasDerivAt (fun ξ ↦ 2 * (1 + ε * hHat ξ) ^ 4 * (ε * fHat ξ) / 3)
        (2 * (4 * (1 + ε * hHat x) ^ 3 * (ε * deriv hHat x) * (ε * fHat x) +
          (1 + ε * hHat x) ^ 4 * (ε * deriv fHat x)) / 3) x := by
      have hd := (((h1.pow 4).const_mul (2 : ℝ)).fun_mul (hf1.const_mul ε)).div_const (3 : ℝ)
      exact hd.congr_deriv (by dsimp; norm_num; ring)
    have h_tot := (h_a.mul h_b).add ((h_c.sub h_d).const_mul P.Re)
    exact h_tot.deriv
  have hrhs_poly :
      (fun ε : ℝ ↦ benneyRHS P (fun ξ ↦ 1 + ε * hHat ξ) (fun ξ ↦ ε * fHat ξ) x) =
        fun ε : ℝ ↦
          -(((1 + ε * hHat x) ^ 2 * (ε * deriv hHat x)) *
              (2 - 2 * (ε * deriv hHat x) * Real.cot P.θ +
                (ε * iteratedDeriv 3 hHat x) / P.Ca) +
            ((1 + ε * hHat x) ^ 3 / 3) *
              (-2 * (ε * iteratedDeriv 2 hHat x) * Real.cot P.θ +
                (ε * iteratedDeriv 4 hHat x) / P.Ca) +
            P.Re * (8 * (6 * (1 + ε * hHat x) ^ 5 * (ε * deriv hHat x) * (ε * deriv hHat x) +
                (1 + ε * hHat x) ^ 6 * (ε * iteratedDeriv 2 hHat x)) / 15 -
              2 * (4 * (1 + ε * hHat x) ^ 3 * (ε * deriv hHat x) * (ε * fHat x) +
                (1 + ε * hHat x) ^ 4 * (ε * deriv fHat x)) / 3)) + ε * fHat x := by
    ext ε
    simp only [benneyRHS_apply, hderiv_flux ε]
  rw [hrhs_poly]
  have hid := hasDerivAt_id (0 : ℝ)
  have h1 : HasDerivAt (fun ε : ℝ ↦ 1 + ε * hHat x) (hHat x) 0 := by
    simpa [Pi.add_def] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hid.mul_const (hHat x))
  have h_a : HasDerivAt (fun ε : ℝ ↦ (1 + ε * hHat x) ^ 2 * (ε * deriv hHat x))
      (deriv hHat x) 0 := by
    have ha := (h1.pow 2).mul (hid.mul_const (deriv hHat x))
    refine ha.congr_deriv ?_
    simp
  have h_b : HasDerivAt (fun ε : ℝ ↦ 2 - 2 * (ε * deriv hHat x) * Real.cot P.θ +
      (ε * iteratedDeriv 3 hHat x) / P.Ca)
      (-2 * deriv hHat x * Real.cot P.θ + iteratedDeriv 3 hHat x / P.Ca) 0 := by
    have hb1 := ((hid.mul_const (deriv hHat x)).const_mul (2 : ℝ)).mul_const (Real.cot P.θ)
    have hb2 := (hid.mul_const (iteratedDeriv 3 hHat x)).div_const P.Ca
    have hb := ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub hb1).add hb2
    exact hb.congr_deriv (by ring)
  have h_c : HasDerivAt (fun ε : ℝ ↦ (1 + ε * hHat x) ^ 3 / 3) (hHat x) 0 := by
    convert ((h1.pow 3).div_const (3 : ℝ)) using 1
    simp
  have h_d : HasDerivAt (fun ε : ℝ ↦ -2 * (ε * iteratedDeriv 2 hHat x) * Real.cot P.θ +
      (ε * iteratedDeriv 4 hHat x) / P.Ca)
      (-2 * iteratedDeriv 2 hHat x * Real.cot P.θ + iteratedDeriv 4 hHat x / P.Ca) 0 := by
    have hd1 := ((hid.mul_const (iteratedDeriv 2 hHat x)).const_mul (-2 : ℝ)).mul_const
      (Real.cot P.θ)
    have hd2 := (hid.mul_const (iteratedDeriv 4 hHat x)).div_const P.Ca
    have hd := hd1.add hd2
    exact hd.congr_deriv (by ring)
  have h_e : HasDerivAt (fun ε : ℝ ↦ 8 * (6 * (1 + ε * hHat x) ^ 5 *
      (ε * deriv hHat x) * (ε * deriv hHat x) +
      (1 + ε * hHat x) ^ 6 * (ε * iteratedDeriv 2 hHat x)) / 15)
      (8 * iteratedDeriv 2 hHat x / 15) 0 := by
    have he1 := (((h1.pow 5).const_mul (6 : ℝ)).mul (hid.mul_const (deriv hHat x))).mul
      (hid.mul_const (deriv hHat x))
    have he2 := (h1.pow 6).mul (hid.mul_const (iteratedDeriv 2 hHat x))
    have he := ((he1.add he2).const_mul (8 : ℝ)).div_const (15 : ℝ)
    exact he.congr_deriv (by simp)
  have h_f : HasDerivAt (fun ε : ℝ ↦ 2 * (4 * (1 + ε * hHat x) ^ 3 *
      (ε * deriv hHat x) * (ε * fHat x) +
      (1 + ε * hHat x) ^ 4 * (ε * deriv fHat x)) / 3)
      (2 * deriv fHat x / 3) 0 := by
    have hf1 := (((h1.pow 3).const_mul (4 : ℝ)).mul (hid.mul_const (deriv hHat x))).mul
      (hid.mul_const (fHat x))
    have hf2 := (h1.pow 4).mul (hid.mul_const (deriv fHat x))
    have hf' := ((hf1.add hf2).const_mul (2 : ℝ)).div_const (3 : ℝ)
    exact hf'.congr_deriv (by simp)
  have h_all := (((h_a.mul h_b).add (h_c.mul h_d)).add
    ((h_e.sub h_f).const_mul P.Re)).neg.add (hid.mul_const (fHat x))
  refine h_all.congr_deriv ?_
  rw [linBenneyRHS_apply]
  ring

/-- Nonlinear weighted-residual flux evolution rate
`q_t = (weightedResidualRHS P h q f x - q x) / ((2 * P.Re / 5) * h x ^ 2)`. -/
def wrFluxRate (P : ThinFilmParams) (h q f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (weightedResidualRHS P h q f x - q x) / ((2 * P.Re / 5) * h x ^ 2)

theorem wrFluxRate_def (P : ThinFilmParams) (h q f : ℝ → ℝ) (x : ℝ) :
    wrFluxRate P h q f x =
      (weightedResidualRHS P h q f x - q x) / ((2 * P.Re / 5) * h x ^ 2) :=
  by rfl

@[simp, grind =]
theorem wrFluxRate_apply (P : ThinFilmParams) (h q f : ℝ → ℝ) (x : ℝ) :
    wrFluxRate P h q f x =
      (weightedResidualRHS P h q f x - q x) / ((2 * P.Re / 5) * h x ^ 2) :=
  by rfl

/-- **Gateaux/Fréchet linearization of the coupled weighted-residual system (`eqn:lin_wr1`,
`eqn:lin_wr2`).** Differentiating both the height equation `-∂_x(2/3 + ε qHat) + ε fHat` and
the flux rate `wrFluxRate P (1 + ε hHat) (2/3 + ε qHat) (ε fHat) x` with respect to `ε` at
`ε = 0` recovers `linWRHeightRHS qHat fHat x` and `linWRFluxRHS P hHat qHat fHat x`. -/
theorem hasDerivAt_weightedResidual_nusselt (P : ThinFilmParams) {hHat qHat fHat : ℝ → ℝ}
    (hh : ContDiff ℝ 5 hHat) (hq : ContDiff ℝ 2 qHat) (x : ℝ) :
    HasDerivAt (fun ε ↦ -deriv (fun ξ ↦ 2 / 3 + ε * qHat ξ) x + ε * fHat x)
        (linWRHeightRHS qHat fHat x) 0 ∧
      HasDerivAt (fun ε ↦
          wrFluxRate P (fun ξ ↦ 1 + ε * hHat ξ) (fun ξ ↦ 2 / 3 + ε * qHat ξ)
            (fun ξ ↦ ε * fHat ξ) x)
        (linWRFluxRHS P hHat qHat fHat x) 0 := by
  refine ⟨?_, ?_⟩
  · have h_eq : (fun ε : ℝ ↦ -deriv (fun ξ ↦ 2 / 3 + ε * qHat ξ) x + ε * fHat x) =
        fun ε : ℝ ↦ ε * (-deriv qHat x + fHat x) := by
      ext ε
      rw [deriv_const_add_smul hq (2 / 3) ε x]
      ring
    rw [h_eq, linWRHeightRHS_apply]
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (-deriv qHat x + fHat x)
  · have h_num_eq :
        (fun ε : ℝ ↦
          weightedResidualRHS P (fun ξ ↦ 1 + ε * hHat ξ) (fun ξ ↦ 2 / 3 + ε * qHat ξ)
            (fun ξ ↦ ε * fHat ξ) x - (2 / 3 + ε * qHat x)) =
          fun ε : ℝ ↦
            ((1 + ε * hHat x) ^ 3 / 3) *
                (2 - 2 * (ε * deriv hHat x) * Real.cot P.θ +
                  (ε * iteratedDeriv 3 hHat x) / P.Ca) +
              P.Re * (18 * (2 / 3 + ε * qHat x) ^ 2 * (ε * deriv hHat x) / 35 -
                34 * (1 + ε * hHat x) * (2 / 3 + ε * qHat x) * (ε * deriv qHat x) / 35 +
                (1 + ε * hHat x) * (2 / 3 + ε * qHat x) * (ε * fHat x) / 5) -
              (2 / 3 + ε * qHat x) := by
      ext ε
      obtain ⟨hd1, _, hd3, _⟩ := deriv_one_add_smul hh ε x
      have hqd := deriv_const_add_smul hq (2 / 3) ε x
      simp only [weightedResidualRHS_apply, benneyHydrostaticFlux_apply, hd1, hd3, hqd]
    have hid := hasDerivAt_id (0 : ℝ)
    have h1 : HasDerivAt (fun ε : ℝ ↦ 1 + ε * hHat x) (hHat x) 0 := by
      simpa [Pi.add_def] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hid.mul_const (hHat x))
    have hq0 : HasDerivAt (fun ε : ℝ ↦ 2 / 3 + ε * qHat x) (qHat x) 0 := by
      simpa [Pi.add_def] using
        (hasDerivAt_const (0 : ℝ) (2 / 3 : ℝ)).add (hid.mul_const (qHat x))
    have h_a : HasDerivAt (fun ε : ℝ ↦ (1 + ε * hHat x) ^ 3 / 3) (hHat x) 0 := by
      convert ((h1.pow 3).div_const (3 : ℝ)) using 1
      simp
    have h_b : HasDerivAt (fun ε : ℝ ↦ 2 - 2 * (ε * deriv hHat x) * Real.cot P.θ +
        (ε * iteratedDeriv 3 hHat x) / P.Ca)
        (-2 * deriv hHat x * Real.cot P.θ + iteratedDeriv 3 hHat x / P.Ca) 0 := by
      have hb1 := ((hid.mul_const (deriv hHat x)).const_mul (2 : ℝ)).mul_const (Real.cot P.θ)
      have hb2 := (hid.mul_const (iteratedDeriv 3 hHat x)).div_const P.Ca
      have hb := ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub hb1).add hb2
      exact hb.congr_deriv (by ring)
    have h_c : HasDerivAt (fun ε : ℝ ↦ 18 * (2 / 3 + ε * qHat x) ^ 2 * (ε * deriv hHat x) / 35)
        (8 * deriv hHat x / 35) 0 := by
      have hc := (((hq0.pow 2).const_mul (18 : ℝ)).fun_mul
        (hid.mul_const (deriv hHat x))).div_const (35 : ℝ)
      exact hc.congr_deriv (by dsimp; norm_num)
    have h_d : HasDerivAt (fun ε : ℝ ↦
        34 * (1 + ε * hHat x) * (2 / 3 + ε * qHat x) * (ε * deriv qHat x) / 35)
        (68 * deriv qHat x / 105) 0 := by
      have hd := ((((h1.const_mul (34 : ℝ)).fun_mul hq0).fun_mul
        (hid.mul_const (deriv qHat x))).div_const (35 : ℝ))
      exact hd.congr_deriv (by dsimp; norm_num; ring)
    have h_e : HasDerivAt (fun ε : ℝ ↦
        (1 + ε * hHat x) * (2 / 3 + ε * qHat x) * (ε * fHat x) / 5)
        (2 * fHat x / 15) 0 := by
      have he := (((h1.fun_mul hq0).fun_mul (hid.mul_const (fHat x))).div_const (5 : ℝ))
      exact he.congr_deriv (by dsimp; norm_num; ring)
    have h_num : HasDerivAt
        (fun ε : ℝ ↦
          weightedResidualRHS P (fun ξ ↦ 1 + ε * hHat ξ) (fun ξ ↦ 2 / 3 + ε * qHat ξ)
            (fun ξ ↦ ε * fHat ξ) x - (2 / 3 + ε * qHat x))
        (2 * hHat x - (2 * Real.cot P.θ / 3) * deriv hHat x +
          iteratedDeriv 3 hHat x / (3 * P.Ca) +
          P.Re * (8 * deriv hHat x / 35 - 68 * deriv qHat x / 105 + 2 * fHat x / 15) - qHat x)
        0 := by
      rw [h_num_eq]
      have htot := ((h_a.mul h_b).add (((h_c.sub h_d).add h_e).const_mul P.Re)).sub hq0
      exact htot.congr_deriv (by ring)
    have h_den : HasDerivAt (fun ε : ℝ ↦ (2 * P.Re / 5) * (1 + ε * hHat x) ^ 2)
        ((2 * P.Re / 5) * (2 * hHat x)) 0 := by
      convert ((h1.pow 2).const_mul (2 * P.Re / 5)) using 1
      simp
    have h_den0 : (2 * P.Re / 5) * (1 + (0 : ℝ) * hHat x) ^ 2 ≠ 0 := by
      have hre : P.Re ≠ 0 := P.re_pos.ne'
      simp [hre]
    have h_quot := h_num.div h_den h_den0
    have h_num0 :
        weightedResidualRHS P (fun ξ ↦ 1 + (0 : ℝ) * hHat ξ) (fun ξ ↦ 2 / 3 + (0 : ℝ) * qHat ξ)
          (fun ξ ↦ (0 : ℝ) * fHat ξ) x - (2 / 3 + (0 : ℝ) * qHat x) = 0 := by
      simp only [zero_mul, add_zero]
      have hnw := nusselt_weightedResidual P x
      linarith
    have h_quot' : HasDerivAt (fun ε ↦ wrFluxRate P (fun ξ ↦ 1 + ε * hHat ξ)
        (fun ξ ↦ 2 / 3 + ε * qHat ξ) (fun ξ ↦ ε * fHat ξ) x)
        (linWRFluxRHS P hHat qHat fHat x) 0 := by
      refine h_quot.congr_deriv ?_
      rw [h_num0]
      have hre : P.Re ≠ 0 := P.re_pos.ne'
      have hca : P.Ca ≠ 0 := P.ca_pos.ne'
      simp only [linWRFluxRHS_apply, zero_mul, add_zero, one_pow, mul_one]
      field_simp [hre, hca]
      ring
    exact h_quot'

/-! ### 2. Leading-Order Flux Comparison (`fig:flux-comparision`) -/

/-- Nonlinear `O(1)` lubrication flux closure `q_0(h) = (2/3) h^3` from `(2.14)`–`(2.15)`
(`eqn:benney`, `eqn:wr` at leading order in `ε` and `Re`). Note that Section 4.2
(`article-arxiv.tex:391,395`, `fig:flux-comparision`) instead prints the linear approximation
`q = 2h/3` (`printedLeadingOrderFlux`). -/
def leadingOrderFlux (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2 / 3 : ℝ) * h x ^ 3

theorem leadingOrderFlux_def (h : ℝ → ℝ) (x : ℝ) :
    leadingOrderFlux h x = (2 / 3 : ℝ) * h x ^ 3 := by
  rfl

@[simp, grind =]
theorem leadingOrderFlux_apply (h : ℝ → ℝ) (x : ℝ) :
    leadingOrderFlux h x = (2 / 3 : ℝ) * h x ^ 3 := by
  rfl

/-- Exact perturbation expansion `q_0(1 + ĥ) - 2/3 = 2 ĥ + 2 ĥ^2 + (2/3) ĥ^3` of the
lubrication closure `(2/3) h^3` around the Nusselt flux `q_N = 2/3`. -/
theorem leadingOrderFlux_nusselt_expansion (hHat : ℝ) :
    leadingOrderFlux (fun _ ↦ 1 + hHat) 0 - 2 / 3 =
      2 * hHat + 2 * hHat ^ 2 + (2 / 3) * hHat ^ 3 := by
  simp only [leadingOrderFlux_apply]
  ring

/-- Literal printed leading-order flux approximation `q = 2h/3` in Section 4.2
(`article-arxiv.tex:391,395`, `fig:flux-comparision`). -/
def printedLeadingOrderFlux (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2 / 3 : ℝ) * h x

theorem printedLeadingOrderFlux_def (h : ℝ → ℝ) (x : ℝ) :
    printedLeadingOrderFlux h x = (2 / 3 : ℝ) * h x := by
  rfl

@[simp, grind =]
theorem printedLeadingOrderFlux_apply (h : ℝ → ℝ) (x : ℝ) :
    printedLeadingOrderFlux h x = (2 / 3 : ℝ) * h x := by
  rfl

/-- Exact deviation `(2/3)(1 + ĥ) - 2/3 = (2/3) ĥ` of `printedLeadingOrderFlux` from the
Nusselt flux `q_N = 2/3` (`article-arxiv.tex:391,395,398`). -/
theorem printedLeadingOrderFlux_nusselt_deviation (hHat : ℝ) :
    printedLeadingOrderFlux (fun _ ↦ 1 + hHat) 0 - 2 / 3 = (2 / 3 : ℝ) * hHat := by
  simp only [printedLeadingOrderFlux_apply]
  ring

/-- **Deviation underestimation (`article-arxiv.tex:398`).** At every non-Nusselt positive film
height `0 < h x` (`h x ≠ 1`), the printed linear approximation `q = 2h/3` strictly underestimates
the magnitude of the deviation from the Nusselt flux `q_N = 2/3` relative to the lubrication flux
`(2/3) h^3`. -/
theorem abs_printedLeadingOrderFlux_sub_lt {h : ℝ → ℝ} {x : ℝ} (hh_pos : 0 < h x)
    (hh_ne : h x ≠ 1) :
    |printedLeadingOrderFlux h x - 2 / 3| < |leadingOrderFlux h x - 2 / 3| := by
  simp only [printedLeadingOrderFlux_apply, leadingOrderFlux_apply]
  have h1 : (2 / 3 : ℝ) * h x - 2 / 3 = (2 / 3 : ℝ) * (h x - 1) := by ring
  have h3 : (2 / 3 : ℝ) * h x ^ 3 - 2 / 3 =
      ((2 / 3 : ℝ) * (h x - 1)) * (h x ^ 2 + h x + 1) := by ring
  rw [h1, h3, abs_mul ((2 / 3 : ℝ) * (h x - 1)) (h x ^ 2 + h x + 1)]
  have hpos_diff : 0 < |(2 / 3 : ℝ) * (h x - 1)| := by
    rw [abs_pos]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hh_ne)
  have hgt1 : 1 < |h x ^ 2 + h x + 1| := by
    have hpos_quad : 0 < h x ^ 2 + h x + 1 := by positivity
    rw [abs_of_pos hpos_quad]
    nlinarith
  exact lt_mul_of_one_lt_right hpos_diff hgt1

/-- Smooth positive `L`-periodic witness `h(x) = 1 + (1/4) sin(2π x / L)` showing that at
`x = L / 4`, `printedLeadingOrderFlux` (`5/6`) strictly differs from `leadingOrderFlux`
(`125/96`) and strictly underestimates `|q - 2/3|`. -/
theorem printedLeadingOrderFlux_discrepancy_witness (P : ThinFilmParams) :
    let h : ℝ → ℝ := fun x ↦ 1 + (1 / 4 : ℝ) * Real.sin (2 * Real.pi * x / P.L)
    (∀ x, 0 < h x) ∧
      Function.Periodic h P.L ∧
      ContDiff ℝ ⊤ h ∧
      printedLeadingOrderFlux h (P.L / 4) ≠ leadingOrderFlux h (P.L / 4) ∧
      |printedLeadingOrderFlux h (P.L / 4) - 2 / 3| <
        |leadingOrderFlux h (P.L / 4) - 2 / 3| := by
  dsimp only
  have hpos : ∀ x : ℝ, 0 < 1 + (1 / 4 : ℝ) * Real.sin (2 * Real.pi * x / P.L) := fun x ↦ by
    have hsin := Real.neg_one_le_sin (2 * Real.pi * x / P.L)
    linarith
  have hval : 1 + (1 / 4 : ℝ) * Real.sin (2 * Real.pi * (P.L / 4) / P.L) = 5 / 4 := by
    have harg : 2 * Real.pi * (P.L / 4) / P.L = Real.pi / 2 := by
      field_simp [P.L_pos.ne']
      ring
    rw [harg, Real.sin_pi_div_two]
    norm_num
  refine ⟨hpos, fun x ↦ ?_, ?_, ?_, ?_⟩
  · have harg : 2 * Real.pi * (x + P.L) / P.L = 2 * Real.pi * x / P.L + 2 * Real.pi := by
      field_simp [P.L_pos.ne']
    simp [harg, Real.sin_add_two_pi]
  · exact contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
      ((contDiff_const.mul contDiff_id).div_const P.L)))
  · simp only [printedLeadingOrderFlux_apply, leadingOrderFlux_apply, hval]
    norm_num
  · exact abs_printedLeadingOrderFlux_sub_lt (hpos (P.L / 4)) (by rw [hval]; norm_num)

/-! ### 3. Spatial Fourier Modal Dispersion, Critical Reynolds Number & Mode Count `(4.11)` -/

/-- Complex temporal growth rate `σ(k)` of Fourier mode `exp(i k x)` under the linearized
Benney equation (`eqn:lin_benney`) with `f̂ = 0`. -/
def benneyGrowthRate (P : ThinFilmParams) (k : ℝ) : ℂ :=
  -2 * Complex.I * (k : ℂ) -
    (((2 * Real.cot P.θ) / 3 - 8 * P.Re / 15 : ℝ) : ℂ) * (k : ℂ) ^ 2 -
    ((1 / (3 * P.Ca) : ℝ) : ℂ) * (k : ℂ) ^ 4

theorem benneyGrowthRate_def (P : ThinFilmParams) (k : ℝ) :
    benneyGrowthRate P k =
      -2 * Complex.I * (k : ℂ) -
        (((2 * Real.cot P.θ) / 3 - 8 * P.Re / 15 : ℝ) : ℂ) * (k : ℂ) ^ 2 -
        ((1 / (3 * P.Ca) : ℝ) : ℂ) * (k : ℂ) ^ 4 :=
  by rfl

/-- Critical Reynolds number `Re_c = (5/4) cot θ` above which long-wave modes become unstable. -/
def criticalReynolds (P : ThinFilmParams) : ℝ :=
  (5 / 4 : ℝ) * Real.cot P.θ

theorem criticalReynolds_def (P : ThinFilmParams) :
    criticalReynolds P = (5 / 4 : ℝ) * Real.cot P.θ :=
  by rfl

/-- Real part of the Benney Fourier growth rate `Re σ(k)`. -/
theorem benneyGrowthRate_re (P : ThinFilmParams) (k : ℝ) :
    (benneyGrowthRate P k).re =
      ((8 * P.Re / 15 - (2 * Real.cot P.θ) / 3) - k ^ 2 / (3 * P.Ca)) * k ^ 2 := by
  rw [benneyGrowthRate_def]
  have hk2 : ((k : ℂ) ^ 2).re = k ^ 2 ∧ ((k : ℂ) ^ 2).im = 0 := by
    simp [sq]
  have hk4 : ((k : ℂ) ^ 4).re = k ^ 4 := by
    have : (k : ℂ) ^ 4 = ((k ^ 4 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  have hm2 : (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by norm_num
  rw [hm2]
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, hk2.1, hk2.2, hk4]
  ring

/-- Linear instability criterion for Benney Fourier mode `k`:
`Re σ(k) > 0` if and only if `0 < k^2 < Ca ((8/5) Re - 2 cot θ)`. -/
theorem benneyGrowthRate_re_pos_iff (P : ThinFilmParams) (k : ℝ) :
    0 < (benneyGrowthRate P k).re ↔
      0 < k ^ 2 ∧ k ^ 2 < P.Ca * ((8 / 5) * P.Re - 2 * Real.cot P.θ) := by
  rw [benneyGrowthRate_re]
  have hca : 0 < 3 * P.Ca := by positivity [P.ca_pos]
  constructor
  · intro hpos
    have hk2 : 0 < k ^ 2 := by
      by_contra hle
      have hk0 : k ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg k)
      rw [hk0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hfac : 0 < (8 * P.Re / 15 - (2 * Real.cot P.θ) / 3) - k ^ 2 / (3 * P.Ca) :=
      pos_of_mul_pos_left hpos hk2.le
    refine ⟨hk2, ?_⟩
    rw [sub_pos, div_lt_iff₀ hca] at hfac
    linarith
  · rintro ⟨hk2, hk_lt⟩
    refine mul_pos ?_ hk2
    rw [sub_pos, div_lt_iff₀ hca]
    linarith

/-- Below or at the critical Reynolds number `Re ≤ (5/4) cot θ`, all Benney Fourier modes are
linearly stable (`Re σ(k) ≤ 0`). -/
theorem benneyGrowthRate_re_nonpos_of_le_criticalReynolds {P : ThinFilmParams}
    (hre : P.Re ≤ criticalReynolds P) (k : ℝ) :
    (benneyGrowthRate P k).re ≤ 0 := by
  by_contra hpos
  obtain ⟨hk2, hk_lt⟩ := (benneyGrowthRate_re_pos_iff P k).mp (not_le.mp hpos)
  have hcrit : (8 / 5) * P.Re - 2 * Real.cot P.θ ≤ 0 := by
    rw [criticalReynolds_def] at hre
    linarith
  have hnonpos : P.Ca * ((8 / 5) * P.Re - 2 * Real.cot P.θ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos P.ca_pos.le hcrit
  linarith

/-- Complex quadratic dispersion polynomial `σ^2 + a_1(k) σ + a_0(k)` for Fourier mode
`exp(i k x + σ t)` of the linearized weighted-residual system (`eqn:lin_wr1`–`eqn:lin_wr2`). -/
def wrDispersionPoly (P : ThinFilmParams) (k : ℝ) : ℂ[X] :=
  let a1 : ℂ := ((5 / (2 * P.Re) : ℝ) : ℂ) + ((34 / 21 : ℝ) : ℂ) * Complex.I * (k : ℂ)
  let a0 : ℂ := ((5 / P.Re : ℝ) : ℂ) * Complex.I * (k : ℂ) -
    ((4 / 7 - 5 * Real.cot P.θ / (3 * P.Re) : ℝ) : ℂ) * (k : ℂ) ^ 2 +
    ((5 / (6 * P.Re * P.Ca) : ℝ) : ℂ) * (k : ℂ) ^ 4
  X ^ 2 + C a1 * X + C a0

/-- **Complex 2×2 Routh–Hurwitz criterion** for `p(X) = X^2 + a_1 X + a_0` with `a_1.re > 0`:
every complex root of `p` has strictly negative real part if and only if
`a_1.re ^ 2 * a_0.re + a_1.re * a_1.im * a_0.im - a_0.im ^ 2 > 0`. -/
private lemma quadratic_roots_re_lt_zero_iff (a1 a0 : ℂ) (ha1 : 0 < a1.re) :
    (∀ σ : ℂ, (X ^ 2 + C a1 * X + C a0).IsRoot σ → σ.re < 0) ↔
      0 < a1.re ^ 2 * a0.re + a1.re * a1.im * a0.im - a0.im ^ 2 := by
  have hroot_eq : ∀ σ : ℂ, (X ^ 2 + C a1 * X + C a0).IsRoot σ ↔
      (2 * σ + a1) ^ 2 = a1 ^ 2 - 4 * a0 := fun σ ↦ by
    simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    constructor
    · intro h
      calc (2 * σ + a1) ^ 2
          = 4 * (σ ^ 2 + a1 * σ + a0) + (a1 ^ 2 - 4 * a0) := by ring
        _ = a1 ^ 2 - 4 * a0 := by rw [h]; ring
    · intro h
      have h4 : 4 * (σ ^ 2 + a1 * σ + a0) = 0 := by
        calc 4 * (σ ^ 2 + a1 * σ + a0)
            = (2 * σ + a1) ^ 2 - (a1 ^ 2 - 4 * a0) := by ring
          _ = 0 := by rw [h, sub_self]
      exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
  have hsq_re : ∀ w z : ℂ, w ^ 2 = z → z = a1 ^ 2 - 4 * a0 →
      (w.re - a1.re < 0 ∧ -w.re - a1.re < 0 ↔
        0 < a1.re ^ 2 * a0.re + a1.re * a1.im * a0.im - a0.im ^ 2) := by
    intro w z hw hz
    subst hz
    have hw_re : w.re ^ 2 - w.im ^ 2 = (a1 ^ 2 - 4 * a0).re := by
      have h := congrArg Complex.re hw
      simpa [sq, Complex.mul_re] using h
    have hw_im : 2 * w.re * w.im = (a1 ^ 2 - 4 * a0).im := by
      have h := congrArg Complex.im hw
      have h' : w.re * w.im + w.im * w.re = (a1 ^ 2 - 4 * a0).im := by
        simpa [sq, Complex.mul_im] using h
      linarith
    have habs : w.re - a1.re < 0 ∧ -w.re - a1.re < 0 ↔ w.re ^ 2 < a1.re ^ 2 := by
      constructor
      · rintro ⟨h1, h2⟩
        nlinarith
      · intro hlt
        refine ⟨?_, ?_⟩ <;> nlinarith
    rw [habs]
    have hz_re : (a1 ^ 2 - 4 * a0).re = a1.re ^ 2 - a1.im ^ 2 - 4 * a0.re := by
      simp [sq, Complex.mul_re]
    have hz_im : (a1 ^ 2 - 4 * a0).im = 2 * a1.re * a1.im - 4 * a0.im := by
      simp [sq, Complex.mul_im]
      ring
    have hpoly :
        (a1.re ^ 2 - w.re ^ 2) * (a1.re ^ 2 + w.re ^ 2 - (a1 ^ 2 - 4 * a0).re) =
          4 * (a1.re ^ 2 * a0.re + a1.re * a1.im * a0.im - a0.im ^ 2) := by
      have h1 : 4 * w.re ^ 2 * w.im ^ 2 = (a1 ^ 2 - 4 * a0).im ^ 2 := by
        linear_combination (norm := ring) (2 * w.re * w.im + (a1 ^ 2 - 4 * a0).im) * hw_im
      have h2 : w.im ^ 2 = w.re ^ 2 - (a1 ^ 2 - 4 * a0).re := by linarith
      rw [h2] at h1
      calc
        (a1.re ^ 2 - w.re ^ 2) * (a1.re ^ 2 + w.re ^ 2 - (a1 ^ 2 - 4 * a0).re)
            = a1.re ^ 4 - a1.re ^ 2 * (a1 ^ 2 - 4 * a0).re -
                (w.re ^ 4 - w.re ^ 2 * (a1 ^ 2 - 4 * a0).re) := by ring
        _ = a1.re ^ 4 - a1.re ^ 2 * (a1.re ^ 2 - a1.im ^ 2 - 4 * a0.re) -
              (2 * a1.re * a1.im - 4 * a0.im) ^ 2 / 4 := by
            rw [← hz_re, ← hz_im]
            linarith
        _ = 4 * (a1.re ^ 2 * a0.re + a1.re * a1.im * a0.im - a0.im ^ 2) := by ring
    have hsum_pos : 0 < a1.re ^ 2 + w.re ^ 2 - (a1 ^ 2 - 4 * a0).re := by
      have : a1.re ^ 2 + w.re ^ 2 - (a1 ^ 2 - 4 * a0).re = a1.re ^ 2 + w.im ^ 2 := by linarith
      rw [this]
      positivity [sq_nonneg w.im]
    constructor
    · intro hlt
      have hprod : 0 < (a1.re ^ 2 - w.re ^ 2) *
          (a1.re ^ 2 + w.re ^ 2 - (a1 ^ 2 - 4 * a0).re) :=
        mul_pos (sub_pos.mpr hlt) hsum_pos
      linarith
    · intro hrh
      have hprod : 0 < (a1.re ^ 2 - w.re ^ 2) *
          (a1.re ^ 2 + w.re ^ 2 - (a1 ^ 2 - 4 * a0).re) := by linarith
      exact sub_pos.mp (pos_of_mul_pos_left hprod hsum_pos.le)
  have hp_deg : 0 < (X ^ 2 - C (a1 ^ 2 - 4 * a0) : ℂ[X]).degree := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num)]
    decide
  obtain ⟨w, hw⟩ := Complex.exists_root hp_deg
  have hw_sq : w ^ 2 = a1 ^ 2 - 4 * a0 := by
    simp only [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] at hw
    exact sub_eq_zero.mp hw
  have hroots : ∀ σ : ℂ, (X ^ 2 + C a1 * X + C a0).IsRoot σ ↔
      σ = (w - a1) / 2 ∨ σ = (-w - a1) / 2 := fun σ ↦ by
    rw [hroot_eq, ← hw_sq]
    constructor
    · intro h2
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with hpos | hneg
      · left
        have : 2 * σ = w - a1 := eq_sub_of_add_eq hpos
        exact eq_div_of_mul_eq (by norm_num) (by rw [mul_comm, this])
      · right
        have : 2 * σ = -w - a1 := eq_sub_of_add_eq hneg
        exact eq_div_of_mul_eq (by norm_num) (by rw [mul_comm, this])
    · rintro (rfl | rfl) <;> ring
  have hre1 : ((w - a1) / 2).re < 0 ↔ w.re - a1.re < 0 := by
    simp only [Complex.div_ofNat, Complex.sub_re]
    constructor <;> intro h <;> linarith
  have hre2 : ((-w - a1) / 2).re < 0 ↔ -w.re - a1.re < 0 := by
    simp only [Complex.div_ofNat, Complex.sub_re, Complex.neg_re]
    constructor <;> intro h <;> linarith
  rw [← hsq_re w (a1 ^ 2 - 4 * a0) hw_sq rfl]
  constructor
  · intro hall
    exact ⟨hre1.mp (hall _ ((hroots _).mpr (Or.inl rfl))),
      hre2.mp (hall _ ((hroots _).mpr (Or.inr rfl)))⟩
  · rintro ⟨h1, h2⟩ σ hσ
    rcases (hroots σ).mp hσ with rfl | rfl
    · exact hre1.mpr h1
    · exact hre2.mpr h2

/-- **Equivalence of Benney and weighted-residual neutral stability curves.** Every root `σ` of
the weighted-residual dispersion polynomial `wrDispersionPoly P k` satisfies `σ.re < 0` if and
only if `0 < k^2` and `Ca ((8/5) Re - 2 cot θ) < k^2`, matching the exact linear stability
boundary of the Benney equation (`benneyGrowthRate_re_pos_iff` and equation `(4.11)`). -/
theorem wrDispersionPoly_roots_re_lt_zero_iff (P : ThinFilmParams) (k : ℝ) :
    (∀ σ : ℂ, (wrDispersionPoly P k).IsRoot σ → σ.re < 0) ↔
      0 < k ^ 2 ∧ P.Ca * ((8 / 5) * P.Re - 2 * Real.cot P.θ) < k ^ 2 := by
  let a1 : ℂ := ((5 / (2 * P.Re) : ℝ) : ℂ) + ((34 / 21 : ℝ) : ℂ) * Complex.I * (k : ℂ)
  let a0 : ℂ := ((5 / P.Re : ℝ) : ℂ) * Complex.I * (k : ℂ) -
    ((4 / 7 - 5 * Real.cot P.θ / (3 * P.Re) : ℝ) : ℂ) * (k : ℂ) ^ 2 +
    ((5 / (6 * P.Re * P.Ca) : ℝ) : ℂ) * (k : ℂ) ^ 4
  have ha1_re : a1.re = 5 / (2 * P.Re) := by
    simp only [a1, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have ha1_im : a1.im = 34 * k / 21 := by
    simp only [a1, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have ha0_re : a0.re =
      -(4 / 7 - 5 * Real.cot P.θ / (3 * P.Re)) * k ^ 2 +
        (5 / (6 * P.Re * P.Ca)) * k ^ 4 := by
    have hk2 : ((k : ℂ) ^ 2).re = k ^ 2 := by simp [sq]
    have hk4 : ((k : ℂ) ^ 4).re = k ^ 4 := by
      have : (k : ℂ) ^ 4 = ((k ^ 4 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    simp only [a0, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, hk2, hk4]
    ring
  have ha0_im : a0.im = 5 * k / P.Re := by
    have hk2 : ((k : ℂ) ^ 2).im = 0 := by simp [sq]
    have hk4 : ((k : ℂ) ^ 4).im = 0 := by
      have : (k : ℂ) ^ 4 = ((k ^ 4 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_im]
    simp only [a0, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, hk2, hk4]
    ring
  have ha1_pos : 0 < a1.re := by
    rw [ha1_re]
    positivity [P.re_pos]
  change (∀ σ : ℂ, (X ^ 2 + C a1 * X + C a0).IsRoot σ → σ.re < 0) ↔ _
  rw [quadratic_roots_re_lt_zero_iff a1 a0 ha1_pos]
  have hre_ne : P.Re ≠ 0 := P.re_pos.ne'
  have hca_ne : P.Ca ≠ 0 := P.ca_pos.ne'
  have hrh_id :
      a1.re ^ 2 * a0.re + a1.re * a1.im * a0.im - a0.im ^ 2 =
        (125 / (24 * P.Re ^ 3 * P.Ca)) * k ^ 2 *
          (k ^ 2 - P.Ca * ((8 / 5) * P.Re - 2 * Real.cot P.θ)) := by
    rw [ha1_re, ha1_im, ha0_re, ha0_im]
    field_simp [hre_ne, hca_ne]
    ring
  rw [hrh_id]
  have hpref_pos : 0 < 125 / (24 * P.Re ^ 3 * P.Ca) := by positivity [P.re_pos, P.ca_pos]
  constructor
  · intro hpos
    have hk2 : 0 < k ^ 2 := by
      by_contra hle
      have hk0 : k ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg k)
      rw [hk0, mul_zero, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    have hfac : 0 < k ^ 2 - P.Ca * ((8 / 5) * P.Re - 2 * Real.cot P.θ) :=
      pos_of_mul_pos_right hpos (mul_nonneg hpref_pos.le hk2.le)
    exact ⟨hk2, sub_pos.mp hfac⟩
  · rintro ⟨hk2, hgt⟩
    exact mul_pos (mul_pos hpref_pos hk2) (sub_pos.mpr hgt)

/-- Number of linearly unstable Fourier modes (equation `(4.11)`, line 417):
`n_u = 1 + 2 * ⌊(L / (2π)) * √(Ca * ((8/5) * Re - 2 * cot θ))⌋`. -/
def unstableModeCount (P : ThinFilmParams) : ℕ :=
  1 + 2 * Nat.floor ((P.L / (2 * Real.pi)) * Real.sqrt (P.Ca * ((8 / 5) * P.Re - 2 * Real.cot P.θ)))

theorem unstableModeCount_def (P : ThinFilmParams) :
    unstableModeCount P =
      1 + 2 * Nat.floor ((P.L / (2 * Real.pi)) *
        Real.sqrt (P.Ca * ((8 / 5) * P.Re - 2 * Real.cot P.θ))) :=
  by rfl

/-- **Exact cardinality characterization of `unstableModeCount` (equation `(4.11)`).** When
`Re > (5/4) cot θ` (`criticalReynolds P < P.Re`), `unstableModeCount P` equals the exact number
of integer Fourier wavenumbers `m : ℤ` with `(2π m / L)^2 ≤ Ca ((8/5) Re - 2 cot θ)` (the
`m = 0` marginal mode together with all `m ≠ 0` unstable modes). -/
theorem unstableModeCount_eq_card (P : ThinFilmParams)
    (hcrit : criticalReynolds P < P.Re) :
    let K : ℕ := Nat.floor ((P.L / (2 * Real.pi)) *
      Real.sqrt (P.Ca * ((8 / 5) * P.Re - 2 * Real.cot P.θ)))
    (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = unstableModeCount P ∧
      ∀ m : ℤ, ((2 * Real.pi * (m : ℝ) / P.L) ^ 2 ≤
        P.Ca * ((8 / 5) * P.Re - 2 * Real.cot P.θ) ↔ m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ)) := by
  intro K
  have hband_pos : 0 < P.Ca * ((8 / 5) * P.Re - 2 * Real.cot P.θ) := by
    rw [criticalReynolds_def] at hcrit
    exact mul_pos P.ca_pos (by linarith)
  set R : ℝ := (P.L / (2 * Real.pi)) * Real.sqrt (P.Ca * ((8 / 5) * P.Re - 2 * Real.cot P.θ))
  have hR_nn : 0 ≤ R := by positivity [P.L_pos, Real.pi_pos]
  refine ⟨?_, ?_⟩
  · rw [Int.card_Icc, unstableModeCount_def]
    have hK_eq : K = Nat.floor R := rfl
    rw [← hK_eq]
    omega
  · intro m
    have hcoeff : 0 < 2 * Real.pi / P.L := by positivity [Real.pi_pos, P.L_pos]
    have hk_eq : 2 * Real.pi * (m : ℝ) / P.L = (2 * Real.pi / P.L) * (m : ℝ) := by ring
    have h_abs_le : (2 * Real.pi * (m : ℝ) / P.L) ^ 2 ≤
        P.Ca * ((8 / 5) * P.Re - 2 * Real.cot P.θ) ↔ |(m : ℝ)| ≤ R := by
      have hsq_iff : ((2 * Real.pi / P.L) * |(m : ℝ)|) ^ 2 ≤
          P.Ca * ((8 / 5) * P.Re - 2 * Real.cot P.θ) ↔
          (2 * Real.pi / P.L) * |(m : ℝ)| ≤
            Real.sqrt (P.Ca * ((8 / 5) * P.Re - 2 * Real.cot P.θ)) :=
        (Real.le_sqrt (mul_nonneg hcoeff.le (abs_nonneg (m : ℝ))) hband_pos.le).symm
      have hsq_eq : (2 * Real.pi * (m : ℝ) / P.L) ^ 2 = ((2 * Real.pi / P.L) * |(m : ℝ)|) ^ 2 := by
        rw [hk_eq, mul_pow, mul_pow, sq_abs]
      rw [hsq_eq, hsq_iff]
      have hpi_l : 0 < P.L / (2 * Real.pi) := by positivity [P.L_pos, Real.pi_pos]
      constructor
      · intro h
        calc |(m : ℝ)| = (P.L / (2 * Real.pi)) * ((2 * Real.pi / P.L) * |(m : ℝ)|) := by
              field_simp [P.L_pos.ne', Real.pi_ne_zero]
          _ ≤ (P.L / (2 * Real.pi)) * Real.sqrt (P.Ca * ((8 / 5) * P.Re - 2 * Real.cot P.θ)) :=
              mul_le_mul_of_nonneg_left h hpi_l.le
      · intro h
        calc (2 * Real.pi / P.L) * |(m : ℝ)|
            ≤ (2 * Real.pi / P.L) * R := mul_le_mul_of_nonneg_left h hcoeff.le
          _ = Real.sqrt (P.Ca * ((8 / 5) * P.Re - 2 * Real.cot P.θ)) := by
              dsimp [R]
              field_simp [P.L_pos.ne', Real.pi_ne_zero]
    rw [h_abs_le, Finset.mem_Icc]
    have hnat : |(m : ℝ)| ≤ R ↔ m.natAbs ≤ K := by
      have hm_abs : |(m : ℝ)| = (m.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hm_abs, ← Nat.le_floor_iff hR_nn]
    rw [hnat]
    omega

/-- **Benchmark verification at `Re = 50`, `Ca = 0.01`, `θ = π / 4`, `L = 30`**
(`article-arxiv.tex`, line 419): `n_u = 1 + 2 * ⌊(30 / (2π)) √(0.01 * (80 - 2))⌋ = 9`. -/
theorem unstableModeCount_benchmark_re50 :
    let P : ThinFilmParams :=
      { θ := Real.pi / 4
        L := 30
        Re := 50
        Ca := 1 / 100
        θ_pos := by positivity [Real.pi_pos]
        θ_lt_pi_div_two := by linarith [Real.pi_pos]
        L_pos := by norm_num
        re_pos := by norm_num
        ca_pos := by norm_num }
    unstableModeCount P = 9 := by
  intro P
  rw [unstableModeCount_def]
  have hcot : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four, div_self]
    positivity
  have harg : P.Ca * ((8 / 5) * P.Re - 2 * Real.cot P.θ) = 78 / 100 := by
    dsimp [P]
    rw [hcot]
    norm_num
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d2
    linarith
  have hpi_hi : Real.pi < (315 / 100 : ℝ) := by
    have h := Real.pi_lt_d2
    linarith
  have hsqrt_lo : (88 / 100 : ℝ) < Real.sqrt (78 / 100) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 88 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_hi : Real.sqrt (78 / 100) < (89 / 100 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 89 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hfloor : Nat.floor ((P.L / (2 * Real.pi)) * Real.sqrt (78 / 100)) = 4 := by
    rw [Nat.floor_eq_iff (by positivity)]
    have hL : P.L = 30 := rfl
    rw [hL]
    refine ⟨?_, ?_⟩
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
  simp only [harg, hfloor]

end Papers.arxiv_2506_16987

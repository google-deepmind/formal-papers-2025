module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Narimatsu, Tomoki Yamagami, "A
   study of the Antlion Random Walk", arXiv:2503.12775v3, https://arxiv.org/abs/2503.12775v3, DOI:
   https://doi.org/10.1088/1742-5468/ae0560. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Standard Normal Tail, Mills Ratio, and Quartic-Truncation Helpers (`arXiv:2503.12775`)

Explicit rational Mills-ratio upper bounds for the standard normal distribution `gaussianReal 0 1`,
squared-tail integral bounds, left-of-half central lower bounds, and monotonicity properties of the
quartic-truncation error factor used in the unconditional Section 4 Cramér–von Mises lower bound
for `00_paper_antlion.tex`.

## Main declarations

- `ProbabilityTheory.millsU`, `ProbabilityTheory.millsU_def`,
  `ProbabilityTheory.millsU_nonneg`
- `ProbabilityTheory.millsWStar`, `ProbabilityTheory.millsWStar_def`,
  `ProbabilityTheory.millsWStar_nonneg`
- `ProbabilityTheory.quarticErrFactor`, `ProbabilityTheory.quarticErrFactor_def`,
  `ProbabilityTheory.quarticErrFactor_nonneg`
- `ProbabilityTheory.tendsto_mul_exp_neg_half_sq_of_poly`
- `ProbabilityTheory.cdf_gaussianReal_neg_le_mul_millsU`
- `ProbabilityTheory.millsWStar_antitoneOn`
- `ProbabilityTheory.millsWStar_le_two_div_three_cube`
- `ProbabilityTheory.two_mul_integral_cdf_gaussianReal_sq_le`
- `ProbabilityTheory.gaussianPDFReal_mul_quarticErrFactor_antitoneOn`
- `ProbabilityTheory.quarticErrFactor_le_two_mul`
- `ProbabilityTheory.cdf_gaussianReal_zero_one_sub_half_ge`

## Source correspondence

Specification file: `00_paper_antlion.tex`:
- Section 4 (`\label{discussions}`, lines 762–765): auxiliary standard-normal tail, central CDF,
  and quartic-truncation density estimates used to establish the Cramér–von Mises lower bound.

-/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2503_12775

namespace ProbabilityTheory

/-! ### 1. Rational Tail Factors and API -/

section TailFactors

/-- Rational upper-tail Mills bound `(u ^ 3 + 5 * u) / (u ^ 4 + 6 * u ^ 2 + 1)` for `Φ(-u)` on
`[1, ∞)`. -/
noncomputable def millsU (u : ℝ) : ℝ :=
  (u ^ 3 + 5 * u) / (u ^ 4 + 6 * u ^ 2 + 1)

/-- Equational definition of `ProbabilityTheory.millsU`. -/
theorem millsU_def (u : ℝ) :
    millsU u = (u ^ 3 + 5 * u) / (u ^ 4 + 6 * u ^ 2 + 1) := rfl

/-- Nonnegativity of `ProbabilityTheory.millsU` for `u ≥ 0`. -/
theorem millsU_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ millsU u := by
  unfold millsU
  positivity

/-- Rational tail multiplier `(2 * u ^ 2 + 7) / (4 * u ^ 5 + 27 * u ^ 3 + 27 * u)` bounding the
squared Gaussian CDF tail integral `2 * ∫_{-∞}^{-u} Φ(s)^2 ds`. -/
noncomputable def millsWStar (u : ℝ) : ℝ :=
  (2 * u ^ 2 + 7) / (4 * u ^ 5 + 27 * u ^ 3 + 27 * u)

/-- Equational definition of `ProbabilityTheory.millsWStar`. -/
theorem millsWStar_def (u : ℝ) :
    millsWStar u = (2 * u ^ 2 + 7) / (4 * u ^ 5 + 27 * u ^ 3 + 27 * u) := rfl

/-- Nonnegativity of `ProbabilityTheory.millsWStar` for `u ≥ 0`. -/
theorem millsWStar_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ millsWStar u := by
  unfold millsWStar
  positivity

/-- Rational error factor `(6 * u ^ 5 + 68 * u ^ 3 + 90 * u) / (5 * (u ^ 4 + 6 * u ^ 2 + 1))`
arising from the truncated-quartic tail estimate on `[u, ∞)`. -/
noncomputable def quarticErrFactor (u : ℝ) : ℝ :=
  (6 * u ^ 5 + 68 * u ^ 3 + 90 * u) / (5 * (u ^ 4 + 6 * u ^ 2 + 1))

/-- Equational definition of `ProbabilityTheory.quarticErrFactor`. -/
theorem quarticErrFactor_def (u : ℝ) :
    quarticErrFactor u = (6 * u ^ 5 + 68 * u ^ 3 + 90 * u) / (5 * (u ^ 4 + 6 * u ^ 2 + 1)) := rfl

/-- Nonnegativity of `ProbabilityTheory.quarticErrFactor` for `u ≥ 0`. -/
theorem quarticErrFactor_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ quarticErrFactor u := by
  unfold quarticErrFactor
  positivity

end TailFactors

/-! ### 2. Gaussian Tail Estimates and Monotonicity -/

section TailEstimates

private theorem continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  have heq : gaussianPDFReal 0 1 =
      fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
    ext x
    exact TauCeti.Probability.gaussianPDFReal_zero_one x
  rw [heq]
  fun_prop

private theorem hasDerivAt_millsU (u : ℝ) :
    HasDerivAt millsU
      (((3 * u ^ 2 + 5) * (u ^ 4 + 6 * u ^ 2 + 1) -
          (u ^ 3 + 5 * u) * (4 * u ^ 3 + 12 * u)) /
        (u ^ 4 + 6 * u ^ 2 + 1) ^ 2) u := by
  unfold millsU
  have hd_ne : u ^ 4 + 6 * u ^ 2 + 1 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 3 + 5 * x) (3 * u ^ 2 + 5) u := by
    refine ((hasDerivAt_pow 3 u).add ((hasDerivAt_id' u).const_mul 5)).congr_deriv ?_
    ring
  have hden : HasDerivAt (fun x : ℝ ↦ x ^ 4 + 6 * x ^ 2 + 1) (4 * u ^ 3 + 12 * u) u := by
    refine (((hasDerivAt_pow 4 u).add ((hasDerivAt_pow 2 u).const_mul 6)).add_const 1).congr_deriv
      ?_
    ring
  exact hnum.div hden hd_ne

/-- Polynomial decay against the standard normal density:
`(a * u ^ 3 + b * u) * gaussianPDFReal 0 1 u → 0` as `u → ∞`. -/
theorem tendsto_mul_exp_neg_half_sq_of_poly {a b : ℝ} :
    Tendsto (fun u : ℝ ↦ (a * u ^ 3 + b * u) * gaussianPDFReal 0 1 u) atTop (𝓝 0) := by
  have hdom : ∀ᶠ u : ℝ in atTop,
      ‖(a * u ^ 3 + b * u) * gaussianPDFReal 0 1 u‖ ≤
        (|a| + |b|) * 8 * (Real.sqrt (2 * Real.pi))⁻¹ / u := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu_pos : 0 < u := by positivity
    have hpow : (u ^ 2 / 2) ^ 2 / (Nat.factorial 2 : ℝ) ≤ Real.exp (u ^ 2 / 2) :=
      Real.pow_div_factorial_le_exp (x := u ^ 2 / 2) (by positivity) 2
    have hexp_le : Real.exp (-(u ^ 2 / 2)) ≤ 8 / u ^ 4 := by
      have hpos_pow : 0 < u ^ 4 / 8 := by positivity
      have h1 : u ^ 4 / 8 ≤ Real.exp (u ^ 2 / 2) := by
        calc
          u ^ 4 / 8 = (u ^ 2 / 2) ^ 2 / (Nat.factorial 2 : ℝ) := by
            norm_num [Nat.factorial]; ring
          _ ≤ Real.exp (u ^ 2 / 2) := hpow
      rw [Real.exp_neg]
      calc
        (Real.exp (u ^ 2 / 2))⁻¹ ≤ (u ^ 4 / 8)⁻¹ := inv_anti₀ hpos_pow h1
        _ = 8 / u ^ 4 := by field_simp
    have hpoly : |a * u ^ 3 + b * u| ≤ (|a| + |b|) * u ^ 3 := by
      have hu3 : u ≤ u ^ 3 := by nlinarith
      calc
        |a * u ^ 3 + b * u| ≤ |a * u ^ 3| + |b * u| := abs_add_le _ _
        _ = |a| * u ^ 3 + |b| * u := by
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu_pos.le 3), abs_of_nonneg hu_pos.le]
        _ ≤ |a| * u ^ 3 + |b| * u ^ 3 := by gcongr
        _ = (|a| + |b|) * u ^ 3 := by ring
    rw [Real.norm_eq_abs, abs_mul, TauCeti.Probability.gaussianPDFReal_zero_one,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _))]
    calc
      |a * u ^ 3 + b * u| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)))
          ≤ ((|a| + |b|) * u ^ 3) * ((Real.sqrt (2 * Real.pi))⁻¹ * (8 / u ^ 4)) := by
            gcongr
      _ = (|a| + |b|) * 8 * (Real.sqrt (2 * Real.pi))⁻¹ / u := by
            field_simp [hu_pos.ne']
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom ?_
  exact tendsto_const_nhds.div_atTop tendsto_id

/-- Continued-fraction Mills upper bound for `1 ≤ u`:
`cdf (gaussianReal 0 1) (-u) ≤ gaussianPDFReal 0 1 u * millsU u`. -/
theorem cdf_gaussianReal_neg_le_mul_millsU {u : ℝ} (hu : 1 ≤ u) :
    cdf (gaussianReal 0 1) (-u) ≤ gaussianPDFReal 0 1 u * millsU u := by
  let G : ℝ → ℝ := fun x ↦ cdf (gaussianReal 0 1) (-x) - gaussianPDFReal 0 1 x * millsU x
  let G' : ℝ → ℝ := fun x ↦
    gaussianPDFReal 0 1 x * ((-6 + 20 * x ^ 2 + 2 * x ^ 4) / (x ^ 4 + 6 * x ^ 2 + 1) ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt G (G' x) x := by
    intro x
    have hcdf : HasDerivAt (fun y : ℝ ↦ cdf (gaussianReal 0 1) (-y))
        (-gaussianPDFReal 0 1 x) x := by
      have h1 := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (-x)).comp x
        (hasDerivAt_neg x)
      refine h1.congr_deriv ?_
      rw [TauCeti.Probability.gaussianPDFReal_zero_neg 1 x]
      ring
    have hφ : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
      simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
    have hprod := hφ.mul (hasDerivAt_millsU x)
    refine (hcdf.sub hprod).congr_deriv ?_
    simp only [G', millsU]
    have hd_ne : x ^ 4 + 6 * x ^ 2 + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hcont : ContinuousOn G (Set.Ici 1) :=
    fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Ici (1 : ℝ)), 0 ≤ G' x := by
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hφ : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
    have hsq : 1 ≤ x ^ 2 := by nlinarith
    have hnum : 0 ≤ -6 + 20 * x ^ 2 + 2 * x ^ 4 := by nlinarith [sq_nonneg x]
    exact mul_nonneg hφ (div_nonneg hnum (sq_nonneg _))
  have hmono : MonotoneOn G (Set.Ici 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) hcont
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) hnonneg
  have hlim_cdf : Tendsto (fun x : ℝ ↦ cdf (gaussianReal 0 1) (-x)) atTop (𝓝 0) :=
    (tendsto_cdf_atBot (gaussianReal 0 1)).comp tendsto_neg_atTop_atBot
  have hlim_prod : Tendsto (fun x : ℝ ↦ gaussianPDFReal 0 1 x * millsU x) atTop (𝓝 0) := by
    have hdom : ∀ᶠ x : ℝ in atTop,
        ‖gaussianPDFReal 0 1 x * millsU x‖ ≤ (0 * x ^ 3 + 2 * x) * gaussianPDFReal 0 1 x := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hφ : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
      have hmU : 0 ≤ millsU x := millsU_nonneg (by positivity)
      have hmU_le : millsU x ≤ 2 * x := by
        rw [millsU, div_le_iff₀ (by positivity)]
        have hx2 : 1 ≤ x ^ 2 := by nlinarith
        have hx3 : x ≤ x ^ 3 := by nlinarith
        have hx5 : x ^ 3 ≤ x ^ 5 := by nlinarith
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hφ hmU), zero_mul, zero_add]
      nlinarith
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom ?_
    exact tendsto_mul_exp_neg_half_sq_of_poly (a := 0) (b := 2)
  have hlimG : Tendsto G atTop (𝓝 0) := by
    simpa using hlim_cdf.sub hlim_prod
  have hle0 : G u ≤ 0 :=
    ge_of_tendsto hlimG ((eventually_ge_atTop u).mono fun y hy ↦ hmono hu (hu.trans hy) hy)
  dsimp only [G] at hle0
  linarith

private theorem hasDerivAt_millsWStar {u : ℝ} (hu : 0 < u) :
    HasDerivAt millsWStar
      (-(24 * u ^ 6 + 194 * u ^ 4 + 513 * u ^ 2 + 189) /
        (4 * u ^ 5 + 27 * u ^ 3 + 27 * u) ^ 2) u := by
  unfold millsWStar
  have hd_ne : 4 * u ^ 5 + 27 * u ^ 3 + 27 * u ≠ 0 := by positivity
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2 + 7) (4 * u) u := by
    refine (((hasDerivAt_pow 2 u).const_mul 2).add_const 7).congr_deriv ?_
    ring
  have hden : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 5 + 27 * x ^ 3 + 27 * x)
      (20 * u ^ 4 + 81 * u ^ 2 + 27) u := by
    refine ((((hasDerivAt_pow 5 u).const_mul 4).add
      ((hasDerivAt_pow 3 u).const_mul 27)).add ((hasDerivAt_id' u).const_mul 27)).congr_deriv ?_
    ring
  refine (hnum.div hden hd_ne).congr_deriv ?_
  field_simp
  ring

/-- `ProbabilityTheory.millsWStar` is antitone on `(0, ∞)`. -/
theorem millsWStar_antitoneOn : AntitoneOn millsWStar (Set.Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun u hu ↦ (hasDerivAt_millsWStar (Set.mem_Ioi.mp hu)).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hasDerivAt_millsWStar (by simpa [interior_Ioi] using hu)).hasDerivWithinAt)
    (fun u hu ↦ ?_)
  rw [interior_Ioi, Set.mem_Ioi] at hu
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

/-- Algebraic upper bound `millsWStar u ≤ 2 / (3 * u ^ 3)` for every `u > 0`. -/
theorem millsWStar_le_two_div_three_cube {u : ℝ} (hu : 0 < u) :
    millsWStar u ≤ 2 / (3 * u ^ 3) := by
  unfold millsWStar
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ 2 * u ^ 5 + 33 * u ^ 3 + 54 * u := by positivity
  linarith

/-- Squared standard normal CDF tail integral bound for `1 ≤ S`:
`2 * ∫ u in Set.Iic (-S), cdf (gaussianReal 0 1) u ^ 2 ≤`
`(1 / Real.pi) * Real.exp (-S ^ 2) * millsWStar S`. -/
theorem two_mul_integral_cdf_gaussianReal_sq_le {S : ℝ} (hS : 1 ≤ S) :
    2 * ∫ u in Set.Iic (-S), cdf (gaussianReal 0 1) u ^ 2 ≤
      (1 / Real.pi) * Real.exp (-S ^ 2) * millsWStar S := by
  let H : ℝ → ℝ := fun u ↦ -((1 / Real.pi) * (Real.exp (-u ^ 2) * millsWStar u))
  let H' : ℝ → ℝ := fun u ↦
    (1 / Real.pi) * Real.exp (-u ^ 2) *
      (2 * u * millsWStar u +
        (24 * u ^ 6 + 194 * u ^ 4 + 513 * u ^ 2 + 189) /
          (4 * u ^ 5 + 27 * u ^ 3 + 27 * u) ^ 2)
  have hderiv : ∀ u ∈ Set.Ici S, HasDerivAt H (H' u) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (hS.trans (Set.mem_Ici.mp hu))
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2)) (-2 * u * Real.exp (-u ^ 2)) u := by
      have harg : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-2 * u) u :=
        (hasDerivAt_pow 2 u).neg.congr_deriv (by ring)
      exact harg.exp.congr_deriv (by ring)
    refine (((hexp.mul (hasDerivAt_millsWStar hu_pos)).const_mul
      (1 / Real.pi)).neg).congr_deriv ?_
    simp only [H']
    ring
  have hdom : ∀ u : ℝ, 1 ≤ u →
      (1 / Real.pi) * Real.exp (-u ^ 2) * millsU u ^ 2 ≤ H' u := by
    intro u hu
    have hu_pos : 0 < u := by positivity
    have hdU : u ^ 4 + 6 * u ^ 2 + 1 ≠ 0 := by positivity
    have hdW : 4 * u ^ 5 + 27 * u ^ 3 + 27 * u ≠ 0 := by positivity
    have hdiff :
        0 ≤ (2 * u * millsWStar u +
          (24 * u ^ 6 + 194 * u ^ 4 + 513 * u ^ 2 + 189) /
            (4 * u ^ 5 + 27 * u ^ 3 + 27 * u) ^ 2) - millsU u ^ 2 := by
      have hid :
          (2 * u * millsWStar u +
              (24 * u ^ 6 + 194 * u ^ 4 + 513 * u ^ 2 + 189) /
                (4 * u ^ 5 + 27 * u ^ 3 + 27 * u) ^ 2) - millsU u ^ 2 =
            (189 + 3159 * u ^ 2 + 329 * u ^ 4 + 734 * u ^ 6 + 59 * u ^ 8 + 79 * u ^ 10 +
                39 * u ^ 12 + 4 * u ^ 14) /
              ((4 * u ^ 5 + 27 * u ^ 3 + 27 * u) ^ 2 * (u ^ 4 + 6 * u ^ 2 + 1) ^ 2) := by
        simp only [millsWStar, millsU]
        field_simp
        ring
      rw [hid]
      positivity
    dsimp only [H']
    have hcoef : 0 ≤ (1 / Real.pi) * Real.exp (-u ^ 2) :=
      mul_nonneg (one_div_nonneg.mpr Real.pi_pos.le) (Real.exp_nonneg _)
    nlinarith
  have hH'_nonneg : ∀ u ∈ Set.Ioi S, 0 ≤ H' u := fun u hu ↦ by
    exact le_trans (by positivity) (hdom u (hS.trans (Set.mem_Ioi.mp hu).le))
  have hlimH : Tendsto H atTop (𝓝 0) := by
    have hdom_H : ∀ᶠ u : ℝ in atTop, ‖H u‖ ≤ (1 / Real.pi) * Real.exp (-u) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hw1 : millsWStar u ≤ 1 := by
        unfold millsWStar
        rw [div_le_one (by positivity)]
        have hu2 : 1 ≤ u ^ 2 := by nlinarith
        have hu3 : u ^ 2 ≤ u ^ 3 := by nlinarith
        have hu5 : u ^ 3 ≤ u ^ 5 := by nlinarith
        linarith
      have hw0 : 0 ≤ millsWStar u := millsWStar_nonneg (by positivity)
      have hexp : Real.exp (-u ^ 2) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by nlinarith)
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      calc
        (1 / Real.pi) * (Real.exp (-u ^ 2) * millsWStar u)
            ≤ (1 / Real.pi) * (Real.exp (-u ^ 2) * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw1 (Real.exp_nonneg _))
                (one_div_nonneg.mpr Real.pi_pos.le)
        _ ≤ (1 / Real.pi) * Real.exp (-u) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left hexp (one_div_nonneg.mpr Real.pi_pos.le)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom_H ?_
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (1 / Real.pi)
  have hH'_int : IntegrableOn H' (Set.Ioi S) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hH'_nonneg hlimH
  have hH'_eq : ∫ u in Set.Ioi S, H' u = (1 / Real.pi) * Real.exp (-S ^ 2) * millsWStar S := by
    simpa [H, mul_assoc] using integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hH'_nonneg hlimH
  have hpt : ∀ u : ℝ, 1 ≤ u → 2 * cdf (gaussianReal 0 1) (-u) ^ 2 ≤ H' u := fun u hu1 ↦ by
    have hU := cdf_gaussianReal_neg_le_mul_millsU hu1
    have hsq : cdf (gaussianReal 0 1) (-u) ^ 2 ≤ (gaussianPDFReal 0 1 u * millsU u) ^ 2 :=
      pow_le_pow_left₀ (cdf_nonneg _ _) hU 2
    have hφsq : 2 * (gaussianPDFReal 0 1 u * millsU u) ^ 2 =
        (1 / Real.pi) * Real.exp (-u ^ 2) * millsU u ^ 2 := by
      rw [mul_pow, TauCeti.Probability.gaussianPDFReal_zero_one, mul_pow, inv_pow,
        Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      ring_nf
    exact (mul_le_mul_of_nonneg_left hsq zero_le_two).trans (hφsq ▸ hdom u hu1)
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hpre : Neg.neg ⁻¹' Set.Iic (-S) = Set.Ici S := by ext u; simp
  have hneg :
      ∫ u in Set.Iic (-S), cdf (gaussianReal 0 1) u ^ 2 =
        ∫ u in Set.Ioi S, cdf (gaussianReal 0 1) (-u) ^ 2 := by
    have h0 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      hemb (fun u ↦ cdf (gaussianReal 0 1) u ^ 2) (Set.Iic (-S))
    rw [hpre, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm] at h0
    exact h0.symm
  have hcdf_sq_int : IntegrableOn (fun u ↦ cdf (gaussianReal 0 1) (-u) ^ 2) (Set.Ioi S) := by
    refine hH'_int.mono' ?_ ?_
    · exact ((monotone_cdf (gaussianReal 0 1)).measurable.comp measurable_neg).pow_const
        2 |>.aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have h2 := hpt u (hS.trans (Set.mem_Ioi.mp hu).le)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      linarith [sq_nonneg (cdf (gaussianReal 0 1) (-u))]
  rw [hneg, ← integral_const_mul]
  refine (setIntegral_mono_on (hcdf_sq_int.const_mul 2) hH'_int measurableSet_Ioi
    fun u hu ↦ hpt u (hS.trans (Set.mem_Ioi.mp hu).le)).trans_eq hH'_eq

/-- The product `gaussianPDFReal 0 1 u * quarticErrFactor u` is antitone on `[1, ∞)`. -/
theorem gaussianPDFReal_mul_quarticErrFactor_antitoneOn :
    AntitoneOn (fun u : ℝ ↦ gaussianPDFReal 0 1 u * quarticErrFactor u) (Set.Ici 1) := by
  let f : ℝ → ℝ := fun u ↦ gaussianPDFReal 0 1 u * quarticErrFactor u
  let f' : ℝ → ℝ := fun u ↦
    gaussianPDFReal 0 1 u *
      ((90 - 426 * u ^ 2 - 440 * u ^ 4 - 464 * u ^ 6 - 98 * u ^ 8 - 6 * u ^ 10) /
        (5 * (u ^ 4 + 6 * u ^ 2 + 1) ^ 2))
  have hderiv : ∀ u : ℝ, HasDerivAt f (f' u) u := fun u ↦ by
    have hd_ne : 5 * (u ^ 4 + 6 * u ^ 2 + 1) ≠ 0 := by positivity
    have hnum : HasDerivAt (fun x : ℝ ↦ 6 * x ^ 5 + 68 * x ^ 3 + 90 * x)
        (30 * u ^ 4 + 204 * u ^ 2 + 90) u := by
      refine ((((hasDerivAt_pow 5 u).const_mul 6).add
        ((hasDerivAt_pow 3 u).const_mul 68)).add ((hasDerivAt_id' u).const_mul 90)).congr_deriv ?_
      ring
    have hden : HasDerivAt (fun x : ℝ ↦ 5 * (x ^ 4 + 6 * x ^ 2 + 1))
        (20 * u ^ 3 + 60 * u) u := by
      refine ((((hasDerivAt_pow 4 u).add
        ((hasDerivAt_pow 2 u).const_mul 6)).add_const 1).const_mul 5).congr_deriv ?_
      ring
    have hq : HasDerivAt quarticErrFactor
        (((30 * u ^ 4 + 204 * u ^ 2 + 90) * (5 * (u ^ 4 + 6 * u ^ 2 + 1)) -
            (6 * u ^ 5 + 68 * u ^ 3 + 90 * u) * (20 * u ^ 3 + 60 * u)) /
          (5 * (u ^ 4 + 6 * u ^ 2 + 1)) ^ 2) u := hnum.div hden hd_ne
    have hφ : HasDerivAt (gaussianPDFReal 0 1) (-u * gaussianPDFReal 0 1 u) u := by
      simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 u
    refine (hφ.mul hq).congr_deriv ?_
    simp only [f', quarticErrFactor]
    have hd1_ne : u ^ 4 + 6 * u ^ 2 + 1 ≠ 0 := by positivity
    field_simp
    ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
    (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hderiv u).hasDerivWithinAt) (fun u hu ↦ ?_)
  rw [interior_Ici, Set.mem_Ioi] at hu
  have hu2 : 1 ≤ u ^ 2 := by nlinarith
  have hnum : 90 - 426 * u ^ 2 - 440 * u ^ 4 - 464 * u ^ 6 - 98 * u ^ 8 - 6 * u ^ 10 ≤ 0 := by
    have h0 : 0 ≤ 440 * u ^ 4 + 464 * u ^ 6 + 98 * u ^ 8 + 6 * u ^ 10 := by positivity
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos (gaussianPDFReal_nonneg 0 1 u)
    (div_nonpos_of_nonpos_of_nonneg hnum (by positivity))

/-- Linear upper bound `quarticErrFactor u ≤ 2 * u` whenever `u ≥ 0` and `6 ≤ u ^ 2`. -/
theorem quarticErrFactor_le_two_mul {u : ℝ} (hu : 6 ≤ u ^ 2) (hu0 : 0 ≤ u) :
    quarticErrFactor u ≤ 2 * u := by
  unfold quarticErrFactor
  rw [div_le_iff₀ (by positivity)]
  have hfactor : 0 ≤ 4 * u * ((u ^ 2 - 1) ^ 2 - 21) := by
    have h1 : 21 ≤ (u ^ 2 - 1) ^ 2 := by nlinarith
    exact mul_nonneg (by positivity) (by linarith)
  linarith

/-- Lower bound for `cdf (gaussianReal 0 1) u - 1 / 2` when `u ≥ 0`:
`(Real.sqrt (2 * Real.pi))⁻¹ * (u - u ^ 3 / 6) ≤ cdf (gaussianReal 0 1) u - 1 / 2`. -/
theorem cdf_gaussianReal_zero_one_sub_half_ge {u : ℝ} (hu₀ : 0 ≤ u) :
    (Real.sqrt (2 * Real.pi))⁻¹ * (u - u ^ 3 / 6) ≤ cdf (gaussianReal 0 1) u - 1 / 2 := by
  have hΦ :
      cdf (gaussianReal 0 1) u - 1 / 2 = ∫ s in (0 : ℝ)..u, gaussianPDFReal 0 1 s := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero s)
      (continuous_gaussianPDFReal_zero_one.intervalIntegrable 0 u)
    rw [h1, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  have hlin :
      ∫ s in (0 : ℝ)..u, (Real.sqrt (2 * Real.pi))⁻¹ * (1 - s ^ 2 / 2) =
        (Real.sqrt (2 * Real.pi))⁻¹ * (u - u ^ 3 / 6) := by
    rw [intervalIntegral.integral_const_mul]
    have hderiv : ∀ s ∈ Set.uIcc 0 u, HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 6) (1 - s ^ 2 / 2) s :=
      fun s _ ↦ ((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6)).congr_deriv (by ring)
    have hpoly := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun s : ℝ ↦ 1 - s ^ 2 / 2).intervalIntegrable 0 u)
    rw [hpoly]
    ring
  rw [hΦ, ← hlin]
  refine intervalIntegral.integral_mono_on hu₀
    ((by fun_prop : Continuous fun s : ℝ ↦
      (Real.sqrt (2 * Real.pi))⁻¹ * (1 - s ^ 2 / 2)).intervalIntegrable 0 u)
    (continuous_gaussianPDFReal_zero_one.intervalIntegrable 0 u) fun s _ ↦ ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(s ^ 2 / 2))

end TailEstimates

end ProbabilityTheory

end Papers.arxiv_2503_12775

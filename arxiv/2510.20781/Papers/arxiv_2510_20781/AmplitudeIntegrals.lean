module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley J. M. Ridgway, Mohit P. Dalwadi,
   Philip Pearce, S. Jonathan Chapman, "A Weakly Nonlinear Theory for Pattern Formation in
   Structured Models with Localized Solutions", arXiv:2510.20781,
   https://arxiv.org/abs/2510.20781. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20781.AdjointOperator
public import Papers.arxiv_2510_20781.LaplaceFamilies
public import Papers.arxiv_2510_20781.SecondOrderMeanMode
public import Papers.arxiv_2510_20781.SecondOrderHarmonic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Cubic Amplitude-Equation State-Space Integrals and Laplace Asymptotics

This module formalizes under standard Lean axioms the six state-space integrals $I_0, \dots, I_5$
governing the cubic Stuart–Landau amplitude equation, their leading-order asymptotic expressions,
strict positivity of $I_0$ and $I_0 + 1$ for $\mathcal{D}_{0*}' \le 0$, and rigorous
$\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansions on the localized Gaussian steady-state
and WKBJ carriers from Ridgway, Dalwadi, Pearce, and Chapman (`arXiv:2510.20781v1`).

## Main declarations

- `Papers.arxiv_2510_20781.ampInt0`..`Papers.arxiv_2510_20781.ampInt5`:
  exact state-space integrals $I_0, \dots, I_5$ over $(0, \infty)$.
- `Papers.arxiv_2510_20781.ampInt0Lead`..`Papers.arxiv_2510_20781.ampInt5Lead`,
  `Papers.arxiv_2510_20781.ampInt1LeadGen`, `Papers.arxiv_2510_20781.ampInt0Lead_pos`,
  `Papers.arxiv_2510_20781.ampInt0Lead_add_one_pos`: leading-order formulas and positivity.
- `Papers.arxiv_2510_20781.ampInt0_family_isBigO`..`Papers.arxiv_2510_20781.ampInt5_family_isBigO`,
  `Papers.arxiv_2510_20781.ampInt1_gen_family_isBigO`,
  `Papers.arxiv_2510_20781.ampInt0_isBigO`..`Papers.arxiv_2510_20781.ampInt5_isBigO`,
  `Papers.arxiv_2510_20781.ampInt1_gen_isBigO`: rigorous $\mathcal{O}(\varepsilon)$ asymptotics.

## Source correspondence

- Section 4.3 (`main.tex`, lines 593–622):
  Eq. (4.43), Eq. (4.45).

## Formalization Notes

None.
-/

public section
noncomputable section

open Real Set MeasureTheory Filter Asymptotics
open scoped Topology Nat

namespace Papers.arxiv_2510_20781

/-! ### Part 1: Exact State-Space Integral Definitions -/

/-- State-space overlap integral $I_0 = \int_0^\infty \eta(u) W(u)\,\mathrm{d}u$. -/
def ampInt0 (η W : ℝ → ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), η u * W u
theorem ampInt0_def (η W : ℝ → ℝ) : ampInt0 η W = ∫ u in Ioi (0 : ℝ), η u * W u := by rfl
@[simp, grind =] theorem ampInt0_apply (η W : ℝ → ℝ) :
    ampInt0 η W = ∫ u in Ioi (0 : ℝ), η u * W u := by rfl

/-- Diffusivity-perturbation integral $I_1 = \int_0^\infty d(u) \eta(u) W(u)\,\mathrm{d}u$. -/
def ampInt1 (d η W : ℝ → ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), d u * η u * W u
theorem ampInt1_def (d η W : ℝ → ℝ) : ampInt1 d η W = ∫ u in Ioi (0 : ℝ), d u * η u * W u := by rfl
@[simp, grind =] theorem ampInt1_apply (d η W : ℝ → ℝ) :
    ampInt1 d η W = ∫ u in Ioi (0 : ℝ), d u * η u * W u := by rfl

/-- Steady-density gradient integral $I_2 = \int_0^\infty (n^*)'(u) W(u)\,\mathrm{d}u$. -/
def ampInt2 (nStar W : ℝ → ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), deriv nStar u * W u
theorem ampInt2_def (nStar W : ℝ → ℝ) :
    ampInt2 nStar W = ∫ u in Ioi (0 : ℝ), deriv nStar u * W u := by rfl
@[simp, grind =] theorem ampInt2_apply (nStar W : ℝ → ℝ) :
    ampInt2 nStar W = ∫ u in Ioi (0 : ℝ), deriv nStar u * W u := by rfl

/-- First-order density gradient integral $I_3 = \int_0^\infty \eta'(u) W(u)\,\mathrm{d}u$. -/
def ampInt3 (η W : ℝ → ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), deriv η u * W u
theorem ampInt3_def (η W : ℝ → ℝ) : ampInt3 η W = ∫ u in Ioi (0 : ℝ), deriv η u * W u := by rfl
@[simp, grind =] theorem ampInt3_apply (η W : ℝ → ℝ) :
    ampInt3 η W = ∫ u in Ioi (0 : ℝ), deriv η u * W u := by rfl

/-- Second-order mean-mode gradient integral
$I_4 = \int_0^\infty \eta_{20}'(u) W(u)\,\mathrm{d}u$. -/
def ampInt4 (η20 W : ℝ → ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), deriv η20 u * W u
theorem ampInt4_def (η20 W : ℝ → ℝ) :
    ampInt4 η20 W = ∫ u in Ioi (0 : ℝ), deriv η20 u * W u := by rfl
@[simp, grind =] theorem ampInt4_apply (η20 W : ℝ → ℝ) :
    ampInt4 η20 W = ∫ u in Ioi (0 : ℝ), deriv η20 u * W u := by rfl

/-- Second-harmonic gradient integral $I_5 = \int_0^\infty \eta_{22}'(u) W(u)\,\mathrm{d}u$. -/
def ampInt5 (η22 W : ℝ → ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), deriv η22 u * W u
theorem ampInt5_def (η22 W : ℝ → ℝ) :
    ampInt5 η22 W = ∫ u in Ioi (0 : ℝ), deriv η22 u * W u := by rfl
@[simp, grind =] theorem ampInt5_apply (η22 W : ℝ → ℝ) :
    ampInt5 η22 W = ∫ u in Ioi (0 : ℝ), deriv η22 u * W u := by rfl

/-! ### Part 2: Leading-Order Asymptotic Expressions and Positivity -/

/-- Leading-order Laplace asymptotic value of $I_0$ as $\varepsilon \to 0^+$. -/
def ampInt0Lead (D0Star D0Star' k lam alpha0 rhoStar uStar gp : ℝ) : ℝ :=
  alpha0 * rhoStar * gp * (D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star))
    / ((D0Star * k ^ 2 + lam) ^ 2 * (D0Star * k ^ 2))
theorem ampInt0Lead_def (D0Star D0Star' k lam alpha0 rhoStar uStar gp : ℝ) :
    ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp = alpha0 * rhoStar * gp *
      (D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star)) /
      ((D0Star * k ^ 2 + lam) ^ 2 * (D0Star * k ^ 2)) := by rfl
@[simp, grind =] theorem ampInt0Lead_apply (D0Star D0Star' k lam alpha0 rhoStar uStar gp : ℝ) :
    ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp = alpha0 * rhoStar * gp *
      (D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star)) /
      ((D0Star * k ^ 2 + lam) ^ 2 * (D0Star * k ^ 2)) := by rfl

/-- Leading-order Laplace asymptotic value of $I_1$ when $d(u^*) = 0$ and $d'(u^*) = d_*'$. -/
def ampInt1Lead (D0Star k lam alpha0 rhoStar uStar gp dStar' : ℝ) : ℝ :=
  alpha0 * rhoStar * uStar * gp * dStar' / (D0Star * k ^ 2 * (D0Star * k ^ 2 + lam))
theorem ampInt1Lead_def (D0Star k lam alpha0 rhoStar uStar gp dStar' : ℝ) :
    ampInt1Lead D0Star k lam alpha0 rhoStar uStar gp dStar' =
      alpha0 * rhoStar * uStar * gp * dStar' / (D0Star * k ^ 2 * (D0Star * k ^ 2 + lam)) := by rfl
@[simp, grind =] theorem ampInt1Lead_apply (D0Star k lam alpha0 rhoStar uStar gp dStar' : ℝ) :
    ampInt1Lead D0Star k lam alpha0 rhoStar uStar gp dStar' =
      alpha0 * rhoStar * uStar * gp * dStar' / (D0Star * k ^ 2 * (D0Star * k ^ 2 + lam)) := by rfl

/-- General leading-order Laplace asymptotic value of $I_1$ allowing $d(u^*) = d_* \neq 0$. -/
def ampInt1LeadGen (D0Star D0Star' k lam alpha0 rhoStar uStar gp dStar dStar' : ℝ) : ℝ :=
  ampInt1Lead D0Star k lam alpha0 rhoStar uStar gp dStar' +
    dStar * ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp
theorem ampInt1LeadGen_def (D0Star D0Star' k lam alpha0 rhoStar uStar gp dStar dStar' : ℝ) :
    ampInt1LeadGen D0Star D0Star' k lam alpha0 rhoStar uStar gp dStar dStar' =
      ampInt1Lead D0Star k lam alpha0 rhoStar uStar gp dStar' +
        dStar * ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp := by rfl
@[simp, grind =] theorem ampInt1LeadGen_zero
    (D0Star D0Star' k lam alpha0 rhoStar uStar gp dStar' : ℝ) :
    ampInt1LeadGen D0Star D0Star' k lam alpha0 rhoStar uStar gp 0 dStar' =
      ampInt1Lead D0Star k lam alpha0 rhoStar uStar gp dStar' := by
  rw [ampInt1LeadGen_def, zero_mul, add_zero]

/-- Leading-order Laplace asymptotic value of $I_2$ as $\varepsilon \to 0^+$. -/
def ampInt2Lead (D0Star D0Star' k lam alpha0 rhoStar uStar : ℝ) : ℝ :=
  alpha0 * rhoStar * (uStar * (D0Star' / D0Star) - 1) / (D0Star * k ^ 2 + lam)
theorem ampInt2Lead_def (D0Star D0Star' k lam alpha0 rhoStar uStar : ℝ) :
    ampInt2Lead D0Star D0Star' k lam alpha0 rhoStar uStar =
      alpha0 * rhoStar * (uStar * (D0Star' / D0Star) - 1) / (D0Star * k ^ 2 + lam) := by rfl
@[simp, grind =] theorem ampInt2Lead_apply (D0Star D0Star' k lam alpha0 rhoStar uStar : ℝ) :
    ampInt2Lead D0Star D0Star' k lam alpha0 rhoStar uStar =
      alpha0 * rhoStar * (uStar * (D0Star' / D0Star) - 1) / (D0Star * k ^ 2 + lam) := by rfl

/-- Leading-order Laplace asymptotic value of $I_3$ expressed in terms of `qCoeff` and `wCoeff`. -/
def ampInt3Lead (D0Jet : ℕ → ℝ) (k lam alpha0 uStar rhoStar gp : ℝ) : ℝ :=
  -Real.sqrt (2 * Real.pi / lam) *
    ((qCoeff D0Jet k lam rhoStar gp 1 0 + qCoeff D0Jet k lam rhoStar gp 0 2 / lam) *
      wCoeff D0Jet k lam alpha0 uStar 0 1 +
      (2 / lam) * qCoeff D0Jet k lam rhoStar gp 0 1 * wCoeff D0Jet k lam alpha0 uStar 0 2)
theorem ampInt3Lead_def (D0Jet : ℕ → ℝ) (k lam alpha0 uStar rhoStar gp : ℝ) :
    ampInt3Lead D0Jet k lam alpha0 uStar rhoStar gp = -Real.sqrt (2 * Real.pi / lam) *
      ((qCoeff D0Jet k lam rhoStar gp 1 0 + qCoeff D0Jet k lam rhoStar gp 0 2 / lam) *
        wCoeff D0Jet k lam alpha0 uStar 0 1 + (2 / lam) * qCoeff D0Jet k lam rhoStar gp 0 1 *
          wCoeff D0Jet k lam alpha0 uStar 0 2) := by rfl
@[simp, grind =] theorem ampInt3Lead_apply (D0Jet : ℕ → ℝ) (k lam alpha0 uStar rhoStar gp : ℝ) :
    ampInt3Lead D0Jet k lam alpha0 uStar rhoStar gp = -Real.sqrt (2 * Real.pi / lam) *
      ((qCoeff D0Jet k lam rhoStar gp 1 0 + qCoeff D0Jet k lam rhoStar gp 0 2 / lam) *
        wCoeff D0Jet k lam alpha0 uStar 0 1 + (2 / lam) * qCoeff D0Jet k lam rhoStar gp 0 1 *
          wCoeff D0Jet k lam alpha0 uStar 0 2) := by rfl

/-- Leading-order Laplace asymptotic value of $I_4$ in terms of `qCoeff`, `wCoeff`, and $c_{20}$. -/
def ampInt4Lead (D0Jet : ℕ → ℝ) (k lam alpha0 uStar rhoStar gp gpp c20 : ℝ) : ℝ :=
  -Real.sqrt (2 * Real.pi / lam ^ 5) * gp *
    ((qCoeff D0Jet k lam rhoStar gp 0 2 + lam * qCoeff D0Jet k lam rhoStar gp 1 0) *
      wCoeff D0Jet k lam alpha0 uStar 0 2 +
      (3 / 2 : ℝ) * qCoeff D0Jet k lam rhoStar gp 0 1 * wCoeff D0Jet k lam alpha0 uStar 0 3) -
    (rhoStar / lam) * (2 * c20 * gp + gpp / 2) * wCoeff D0Jet k lam alpha0 uStar 0 2
theorem ampInt4Lead_def (D0Jet : ℕ → ℝ) (k lam alpha0 uStar rhoStar gp gpp c20 : ℝ) :
    ampInt4Lead D0Jet k lam alpha0 uStar rhoStar gp gpp c20 =
      -Real.sqrt (2 * Real.pi / lam ^ 5) * gp *
        ((qCoeff D0Jet k lam rhoStar gp 0 2 + lam * qCoeff D0Jet k lam rhoStar gp 1 0) *
          wCoeff D0Jet k lam alpha0 uStar 0 2 + (3 / 2 : ℝ) * qCoeff D0Jet k lam rhoStar gp 0 1 *
            wCoeff D0Jet k lam alpha0 uStar 0 3) -
        (rhoStar / lam) * (2 * c20 * gp + gpp / 2) * wCoeff D0Jet k lam alpha0 uStar 0 2 := by rfl
@[simp, grind =] theorem ampInt4Lead_apply
    (D0Jet : ℕ → ℝ) (k lam alpha0 uStar rhoStar gp gpp c20 : ℝ) :
    ampInt4Lead D0Jet k lam alpha0 uStar rhoStar gp gpp c20 =
      -Real.sqrt (2 * Real.pi / lam ^ 5) * gp *
        ((qCoeff D0Jet k lam rhoStar gp 0 2 + lam * qCoeff D0Jet k lam rhoStar gp 1 0) *
          wCoeff D0Jet k lam alpha0 uStar 0 2 + (3 / 2 : ℝ) * qCoeff D0Jet k lam rhoStar gp 0 1 *
            wCoeff D0Jet k lam alpha0 uStar 0 3) -
        (rhoStar / lam) * (2 * c20 * gp + gpp / 2) * wCoeff D0Jet k lam alpha0 uStar 0 2 := by rfl

/-- Leading-order Laplace asymptotic value of $I_5$ expressed in terms of `sCoeff` and `wCoeff`. -/
def ampInt5Lead (D0Jet : ℕ → ℝ) (k lam alpha0 uStar rhoStar gp gpp c22 : ℝ) : ℝ :=
  -Real.sqrt (2 * Real.pi / lam) *
    ((sCoeff D0Jet k lam rhoStar gp gpp c22 2 0 + sCoeff D0Jet k lam rhoStar gp gpp c22 1 2 / lam +
        3 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 4 / lam ^ 2) *
      wCoeff D0Jet k lam alpha0 uStar 0 1 + (2 / lam) *
      (sCoeff D0Jet k lam rhoStar gp gpp c22 1 1 +
        3 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 3 / lam) *
      wCoeff D0Jet k lam alpha0 uStar 0 2 + (3 / lam) *
      (sCoeff D0Jet k lam rhoStar gp gpp c22 1 0 +
        3 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 2 / lam) * wCoeff D0Jet k lam alpha0 uStar 0 3)
theorem ampInt5Lead_def (D0Jet : ℕ → ℝ) (k lam alpha0 uStar rhoStar gp gpp c22 : ℝ) :
    ampInt5Lead D0Jet k lam alpha0 uStar rhoStar gp gpp c22 = -Real.sqrt (2 * Real.pi / lam) *
      ((sCoeff D0Jet k lam rhoStar gp gpp c22 2 0 +
        sCoeff D0Jet k lam rhoStar gp gpp c22 1 2 / lam +
        3 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 4 / lam ^ 2) *
      wCoeff D0Jet k lam alpha0 uStar 0 1 + (2 / lam) * (sCoeff D0Jet k lam rhoStar gp gpp c22 1 1 +
        3 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 3 / lam) * wCoeff D0Jet k lam alpha0 uStar 0 2 +
      (3 / lam) * (sCoeff D0Jet k lam rhoStar gp gpp c22 1 0 +
        3 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 2 / lam) *
      wCoeff D0Jet k lam alpha0 uStar 0 3) := by rfl
@[simp, grind =] theorem ampInt5Lead_apply
    (D0Jet : ℕ → ℝ) (k lam alpha0 uStar rhoStar gp gpp c22 : ℝ) :
    ampInt5Lead D0Jet k lam alpha0 uStar rhoStar gp gpp c22 = -Real.sqrt (2 * Real.pi / lam) *
      ((sCoeff D0Jet k lam rhoStar gp gpp c22 2 0 +
        sCoeff D0Jet k lam rhoStar gp gpp c22 1 2 / lam +
        3 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 4 / lam ^ 2) *
      wCoeff D0Jet k lam alpha0 uStar 0 1 + (2 / lam) * (sCoeff D0Jet k lam rhoStar gp gpp c22 1 1 +
        3 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 3 / lam) * wCoeff D0Jet k lam alpha0 uStar 0 2 +
      (3 / lam) * (sCoeff D0Jet k lam rhoStar gp gpp c22 1 0 +
        3 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 2 / lam) *
      wCoeff D0Jet k lam alpha0 uStar 0 3) := by rfl

/-- Strict positivity of `ampInt0Lead` when $\mathcal{D}_{0*} > 0$, $\mathcal{D}_{0*}' \le 0$,
$k \neq 0$, and $\lambda, \alpha_0, \rho^*, u^*, g'_c > 0$. -/
theorem ampInt0Lead_pos {D0Star D0Star' k lam alpha0 rhoStar uStar gp : ℝ}
    (hD0 : 0 < D0Star) (hD0' : D0Star' ≤ 0) (hk : k ≠ 0) (hlam : 0 < lam)
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (huStar : 0 < uStar) (hgp : 0 < gp) :
    0 < ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hsub : (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (div_nonpos_of_nonpos_of_nonneg hD0' hD0.le)
  have hbr : 0 < D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star) := by
    linarith [mul_pos hD0 hk2]
  rw [ampInt0Lead_def]; exact div_pos (by positivity) (by positivity)

/-- Strict positivity of `ampInt0Lead` under strict motility suppression $\mathcal{D}_{0*}' < 0$. -/
theorem ampInt0Lead_pos_of_neg {D0Star D0Star' k lam alpha0 rhoStar uStar gp : ℝ}
    (hD0 : 0 < D0Star) (hD0' : D0Star' < 0) (hk : k ≠ 0) (hlam : 0 < lam)
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (huStar : 0 < uStar) (hgp : 0 < gp) :
    0 < ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp :=
  ampInt0Lead_pos hD0 hD0'.le hk hlam halpha0 hrho huStar hgp

/-- Strict positivity of $I_{0,\mathrm{lead}} + 1$ in the Stuart–Landau amplitude ODE. -/
theorem ampInt0Lead_add_one_pos {D0Star D0Star' k lam alpha0 rhoStar uStar gp : ℝ}
    (hD0 : 0 < D0Star) (hD0' : D0Star' ≤ 0) (hk : k ≠ 0) (hlam : 0 < lam)
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (huStar : 0 < uStar) (hgp : 0 < gp) :
    0 < ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp + 1 := by
  linarith [ampInt0Lead_pos hD0 hD0' hk hlam halpha0 hrho huStar hgp]

/-- Algebraic simplification of the linear Stuart–Landau growth-rate coefficient
$-(I_{1,\mathrm{lead}} / (I_{0,\mathrm{lead}} + 1)) k^2$. -/
theorem neg_ampInt1Lead_div_add_one_mul_sq {D0Star D0Star' k lam alpha0 rhoStar uStar gp dStar' : ℝ}
    (hD0 : 0 < D0Star) (hD0' : D0Star' ≤ 0) (hk : k ≠ 0) (hlam : 0 < lam)
    (halpha0 : 0 < alpha0) (hrho : 0 < rhoStar) (huStar : 0 < uStar) (hgp : 0 < gp) :
    -(ampInt1Lead D0Star k lam alpha0 rhoStar uStar gp dStar' /
        (ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp + 1)) * k ^ 2 =
      -alpha0 * rhoStar * gp * uStar * (D0Star * k ^ 2 + lam) * dStar' * k ^ 2 /
        (D0Star * k ^ 2 * (D0Star * k ^ 2 + lam) ^ 2 + alpha0 * rhoStar * gp *
          (D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star))) := by
  have hDk : 0 < D0Star * k ^ 2 := mul_pos hD0 (sq_pos_of_ne_zero hk)
  have hDklam : 0 < D0Star * k ^ 2 + lam := by positivity
  have hden := ampInt0Lead_add_one_pos hD0 hD0' hk hlam halpha0 hrho huStar hgp
  have hbig : 0 < D0Star * k ^ 2 * (D0Star * k ^ 2 + lam) ^ 2 + alpha0 * rhoStar * gp *
      (D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star)) := by
    rw [show D0Star * k ^ 2 * (D0Star * k ^ 2 + lam) ^ 2 + alpha0 * rhoStar * gp *
        (D0Star * k ^ 2 - (2 * D0Star * k ^ 2 + lam) * uStar * (D0Star' / D0Star)) =
      (ampInt0Lead D0Star D0Star' k lam alpha0 rhoStar uStar gp + 1) *
        ((D0Star * k ^ 2 + lam) ^ 2 * (D0Star * k ^ 2)) by
      rw [ampInt0Lead_def]; field_simp [hDk.ne', hDklam.ne']; ring]; positivity
  rw [ampInt1Lead_def, ampInt0Lead_def]; field_simp [hDk.ne', hDklam.ne', hbig.ne']; ring

/-! ### Part 3: Private Square-Root, Calculus, IBP, and Remainder Helpers -/

private lemma sqrt_two_pi_div_lam_eq' {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt (2 * Real.pi / lam) = Real.sqrt (2 * Real.pi / lam ^ 3) * lam := by
  rw [show 2 * Real.pi / lam = (2 * Real.pi / lam ^ 3) * lam ^ 2 by field_simp [hlam.ne'],
    Real.sqrt_mul (by positivity), Real.sqrt_sq hlam.le]
private lemma sqrt_two_pi_div_lam_three_eq {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt (2 * Real.pi / lam ^ 3) = Real.sqrt (2 * Real.pi / lam ^ 5) * lam := by
  rw [show 2 * Real.pi / lam ^ 3 = (2 * Real.pi / lam ^ 5) * lam ^ 2 by field_simp [hlam.ne'],
    Real.sqrt_mul (by positivity), Real.sqrt_sq hlam.le]
private lemma sqrt_two_pi_div_lam_mul_inv' {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt (2 * Real.pi / lam ^ 3) * Real.sqrt (lam ^ 3 / (2 * Real.pi)) = 1 := by
  rw [← Real.sqrt_mul (by positivity), show (2 * Real.pi / lam ^ 3) * (lam ^ 3 / (2 * Real.pi)) = 1
    by field_simp [hlam.ne', Real.pi_pos.ne'], Real.sqrt_one]
private lemma sqrt_lam_div_two_pi_eq_inv {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt (lam / (2 * Real.pi)) = 1 / (lam ^ 2 * Real.sqrt (2 * Real.pi / lam ^ 5)) := by
  have hs : 0 < Real.sqrt (2 * Real.pi / lam ^ 5) := Real.sqrt_pos.mpr (by positivity)
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hlam.ne') hs.ne'), mul_left_comm,
    ← Real.sqrt_mul (by positivity), show (lam / (2 * Real.pi)) * (2 * Real.pi / lam ^ 5) =
      (1 / lam ^ 2) ^ 2 by field_simp [hlam.ne', Real.pi_pos.ne'], Real.sqrt_sq (by positivity)]
  field_simp [hlam.ne']
private lemma sqrt_lam_div_two_pi_eps_pow' {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (m : ℕ) :
    Real.sqrt (lam / (2 * Real.pi * ε ^ m)) =
      Real.sqrt (lam / (2 * Real.pi)) * ε ^ (-((m : ℝ) / 2)) := by
  rw [show lam / (2 * Real.pi * ε ^ m) = (lam / (2 * Real.pi)) * (ε ^ m)⁻¹ by field_simp [hε.ne'],
    Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((ε ^ m)⁻¹), ← rpow_natCast ε m,
    ← rpow_neg hε.le, ← rpow_mul hε.le]; congr 2; ring
private lemma integral_pow_zero_gaussKernel {lam uStar ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) :
    (∫ u : ℝ, (u - uStar) ^ 0 * gaussKernel lam uStar ε u) =
      Real.sqrt (2 * Real.pi / lam ^ 3) * lam * ε ^ (1 / 2 : ℝ) := by
  have h0 : (∫ u : ℝ, (u - uStar) ^ 0 * gaussKernel lam uStar ε u) =
      Real.sqrt (2 * Real.pi * ε / lam) := by
    simpa only [pow_zero, one_mul] using integral_gaussKernel hlam hε uStar
  rw [h0, show 2 * Real.pi * ε / lam = (2 * Real.pi / lam) * ε by ring,
    Real.sqrt_mul (by positivity), sqrt_two_pi_div_lam_eq' hlam, Real.sqrt_eq_rpow ε]

private lemma isBigO_rpow_zero_const (c : ℝ) :
    (fun _ : ℝ ↦ c) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (0 : ℝ)) :=
  IsBigO.of_bound |c| (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
private lemma c1_add_mul {f0 f1 : ℝ → ℝ} (h0 : ∀ u ≥ 0, ContDiffAt ℝ 1 f0 u)
    (h1 : ∀ u ≥ 0, ContDiffAt ℝ 1 f1 u) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ≥ 0, ContDiffAt ℝ 1 (fun v ↦ f0 v + ε * f1 v) u :=
  Eventually.of_forall fun _ u hu ↦ (h0 u hu).add (contDiffAt_const.mul (h1 u hu))
private lemma meas_add_mul {f0 f1 : ℝ → ℝ}
    (h0 : AEStronglyMeasurable f0 (volume.restrict (Ioi (0 : ℝ))))
    (h1 : AEStronglyMeasurable f1 (volume.restrict (Ioi (0 : ℝ)))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun u ↦ f0 u + ε * f1 u) (volume.restrict (Ioi (0 : ℝ))) :=
  Eventually.of_forall fun ε ↦ h0.add (h1.const_mul ε)
private lemma contDiffAt_deriv_of_succ {f : ℝ → ℝ} {uStar : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ ((n + 1 : ℕ)) f uStar) : ContDiffAt ℝ (n : ℕ) (deriv f) uStar := by
  simpa only [iteratedDeriv_one] using hf.derivWithin (m := (n : ℕ)) (by norm_cast)
private lemma deriv_deriv_eq_iteratedDeriv_two (f : ℝ → ℝ) (u : ℝ) :
    deriv (deriv f) u = iteratedDeriv 2 f u := by rw [iteratedDeriv_succ, iteratedDeriv_one]
private lemma ibp_mul_gaussKernel {lam uStar ε : ℝ} {A A' W W' : ℝ → ℝ}
    (hlam : 0 < lam) (hε : 0 < ε)
    (hA : ∀ u ≥ 0, HasDerivAt A (A' u) u) (hW : ∀ u ≥ 0, HasDerivAt W (W' u) u)
    (hA_m : AEStronglyMeasurable A (volume.restrict (Ioi (0 : ℝ))))
    (hA'_m : AEStronglyMeasurable A' (volume.restrict (Ioi (0 : ℝ))))
    (hW_m : AEStronglyMeasurable W (volume.restrict (Ioi (0 : ℝ))))
    (hW'_m : AEStronglyMeasurable W' (volume.restrict (Ioi (0 : ℝ))))
    (hA_p : IsPolyBoundedOnIoi A uStar) (hA'_p : IsPolyBoundedOnIoi A' uStar)
    (hW_p : IsPolyBoundedOnIoi W uStar) (hW'_p : IsPolyBoundedOnIoi W' uStar) :
    (∫ u in Ioi (0 : ℝ), deriv (fun v ↦ A v * gaussKernel lam uStar ε v) u * W u) =
      -(A 0 * gaussKernel lam uStar ε 0) * W 0 -
        ∫ u in Ioi (0 : ℝ), (A u * gaussKernel lam uStar ε u) * W' u := by
  let F : ℝ → ℝ := fun v ↦ A v * gaussKernel lam uStar ε v
  have hF : ∀ u ≥ 0, HasDerivAt F
      ((A' u - (lam / ε) * (u - uStar) * A u) * gaussKernel lam uStar ε u) u :=
    fun u hu ↦ ((hA u hu).fun_mul (hasDerivAt_gaussKernel lam uStar ε u)).congr_deriv (by ring)
  have hsub_m : AEStronglyMeasurable (fun u ↦ u - uStar) (volume.restrict (Ioi (0 : ℝ))) :=
    (continuous_id.sub continuous_const).aestronglyMeasurable
  have hsub_p : IsPolyBoundedOnIoi (fun u ↦ u - uStar) uStar := by
    simpa only [pow_one] using IsPolyBoundedOnIoi.sub_pow 1 uStar
  have hint1 : IntegrableOn (fun u ↦ deriv F u * W u) (Ioi (0 : ℝ)) :=
    (integrableOn_mul_gaussKernel_Ioi hlam hε
      ((hA'_m.sub ((hsub_m.const_mul (lam / ε)).mul hA_m)).mul hW_m)
      ((hA'_p.sub ((hsub_p.const_mul (lam / ε)).mul hA_p)).mul hW_p)).congr_fun
      (fun u hu ↦ by dsimp only [Pi.mul_apply, Pi.sub_apply]; rw [(hF u hu.le).deriv]; ring)
      measurableSet_Ioi
  have hint2 : IntegrableOn (fun u ↦ F u * W' u) (Ioi (0 : ℝ)) :=
    (integrableOn_mul_gaussKernel_Ioi hlam hε (hA_m.mul hW'_m) (hA_p.mul hW'_p)).congr_fun
      (fun u _ ↦ by dsimp only [F, Pi.mul_apply]; ring) measurableSet_Ioi
  have htop : Tendsto (fun u ↦ F u * W u) atTop (𝓝 0) :=
    (tendsto_gaussKernel_mul_atTop hlam hε (hA_p.mul hW_p)).congr'
      (Eventually.of_forall fun u ↦ by dsimp only [F]; ring)
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto
    ((hF 0 le_rfl).differentiableAt.continuousAt.continuousWithinAt.mul
      (hW 0 le_rfl).differentiableAt.continuousAt.continuousWithinAt)
    (fun u hu ↦ ((hF u hu.le).differentiableAt.hasDerivAt).fun_mul (hW u hu.le))
    (hint1.fun_add hint2) htop
  rw [integral_add hint1 hint2, Pi.mul_apply] at hFTC; linarith

private lemma laplace_wkbjEta_mul_family {q G : ℝ → ℝ → ℝ} {q0 q1 G0 G1 : ℝ → ℝ} {lam uStar : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar)
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hG0_cd : ContDiffAt ℝ 4 G0 uStar) (hG1_cd : ContDiffAt ℝ 2 G1 uStar)
    (hq_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (q ε) (volume.restrict (Ioi (0 : ℝ))))
    (hG_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (G ε) (volume.restrict (Ioi (0 : ℝ))))
    (hq0_m : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_m : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hG0_m : AEStronglyMeasurable G0 (volume.restrict (Ioi (0 : ℝ))))
    (hG1_m : AEStronglyMeasurable G1 (volume.restrict (Ioi (0 : ℝ))))
    (hq0_p : IsPolyBoundedOnIoi q0 uStar) (hq1_p : IsPolyBoundedOnIoi q1 uStar)
    (hG0_p : IsPolyBoundedOnIoi G0 uStar) (hG1_p : IsPolyBoundedOnIoi G1 uStar)
    (hq_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ q ε u - (q0 u + ε * q1 u)) uStar 2)
    (hG_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ G ε u - (G0 u + ε * G1 u)) uStar 2)
    (hq0_0 : q0 uStar = 0) :
    (fun ε ↦ (∫ u in Ioi (0 : ℝ), wkbjEta lam uStar ε (q ε) u * G ε u) -
      (Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 (fun u ↦ q0 u * G0 u) uStar / 2) +
        Real.sqrt (2 * Real.pi / lam) * (q1 uStar * G0 uStar))) =O[𝓝[>] (0 : ℝ)] id := by
  let ϕ : ℝ → ℝ → ℝ := fun ε u ↦ q ε u * G ε u
  let ϕ₀ : ℝ → ℝ := fun u ↦ q0 u * G0 u
  let ϕ₁ : ℝ → ℝ := fun u ↦ q1 u * G0 u + q0 u * G1 u
  have hϕ_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (ϕ ε) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [hq_m, hG_m] with ε hq hG; exact hq.mul hG
  have hϕ_rem := IsPolyBoundedOrderOnIoi.twoTerm_mul_twoTerm hq0_p hq1_p hG0_p hG1_p hq_rem hG_rem
  have hlap := laplace_Ioi_rpow_neg_three_halves_family (ϕ := ϕ) (ϕ₀ := ϕ₀) (ϕ₁ := ϕ₁) hlam huStar
    (hq0_cd.mul hG0_cd) ((hq1_cd.mul (hG0_cd.of_le (by norm_num))).add
      ((hq0_cd.of_le (by norm_num)).mul hG1_cd))
    hϕ_m (hq0_m.mul hG0_m) ((hq1_m.mul hG0_m).add (hq0_m.mul hG1_m))
    (hq0_p.mul hG0_p) ((hq1_p.mul hG0_p).add (hq0_p.mul hG1_p)) hϕ_rem
    (by dsimp only [ϕ₀]; rw [hq0_0, zero_mul])
  refine hlap.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε _
  have hint : (∫ u in Ioi (0 : ℝ), wkbjEta lam uStar ε (q ε) u * G ε u) =
      ε ^ (-(3 / 2 : ℝ)) * ∫ u in Ioi (0 : ℝ), ϕ ε u * gaussKernel lam uStar ε u := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp only [wkbjEta_apply, ϕ]; ring
  rw [← hint, show ϕ₁ uStar = q1 uStar * G0 uStar by simp [ϕ₁, hq0_0]]

/-! ### Part 4: Rigorous $\mathcal{O}(\varepsilon)$ Jet-Laplace Asymptotics for $I_0, \dots, I_5$ -/

/-- Family-level $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $I_0$ for
arbitrary $\varepsilon$-dependent families $q(\varepsilon, u)$ and $W(\varepsilon, u)$. -/
theorem ampInt0_family_isBigO {D0Jet : ℕ → ℝ} {q W : ℝ → ℝ → ℝ} {q0 q1 W0 W1 : ℝ → ℝ}
    {k lam alpha0 uStar rhoStar gp : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hD0 : 0 < D0Jet 0) (hk : k ≠ 0)
    (hq_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (q ε) (volume.restrict (Ioi (0 : ℝ))))
    (hW_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (W ε) (volume.restrict (Ioi (0 : ℝ))))
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hW0_cd : ContDiffAt ℝ 4 W0 uStar) (hW1_cd : ContDiffAt ℝ 2 W1 uStar)
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hW0_meas : AEStronglyMeasurable W0 (volume.restrict (Ioi (0 : ℝ))))
    (hW1_meas : AEStronglyMeasurable W1 (volume.restrict (Ioi (0 : ℝ))))
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hW0_poly : IsPolyBoundedOnIoi W0 uStar) (hW1_poly : IsPolyBoundedOnIoi W1 uStar)
    (hq_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ q ε u - (q0 u + ε * q1 u)) uStar 2)
    (hW_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ W ε u - (W0 u + ε * W1 u)) uStar 2)
    (hq0_0 : q0 uStar = 0) (hq0_1 : deriv q0 uStar = qCoeff D0Jet k lam rhoStar gp 0 1)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0)
    (hW0_0 : W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 0)
    (hW0_1 : deriv W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 1) :
    (fun ε ↦ ampInt0 (wkbjEta lam uStar ε (q ε)) (W ε) -
      ampInt0Lead (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar gp) =O[𝓝[>] (0 : ℝ)] id := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hden1 : 0 < D0Jet 0 * k ^ 2 + lam := by positivity
  have hden2 : 0 < D0Jet 0 * k ^ 2 + 2 * lam := by positivity
  have hbase := laplace_wkbjEta_mul_family hlam huStar hq0_cd hq1_cd hW0_cd hW1_cd
    hq_m hW_m hq0_meas hq1_meas hW0_meas hW1_meas hq0_poly hq1_poly hW0_poly hW1_poly
    hq_rem hW_rem hq0_0
  have hval : Real.sqrt (2 * Real.pi / lam ^ 3) *
        (iteratedDeriv 2 (fun u ↦ q0 u * W0 u) uStar / 2) +
      Real.sqrt (2 * Real.pi / lam) * (q1 uStar * W0 uStar) =
      ampInt0Lead (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar gp := by
    rw [iteratedDeriv_two_mul (hq0_cd.of_le (by norm_num)) (hW0_cd.of_le (by norm_num)),
      hq0_0, hq0_1, hq0_2, hq1_0, hW0_0, hW0_1, sqrt_two_pi_div_lam_eq' hlam,
      show Real.sqrt (2 * Real.pi / lam ^ 3) *
          ((2 * qCoeff D0Jet k lam rhoStar gp 0 2 * wCoeff D0Jet k lam alpha0 uStar 0 0 +
            2 * qCoeff D0Jet k lam rhoStar gp 0 1 * wCoeff D0Jet k lam alpha0 uStar 0 1 +
            0 * iteratedDeriv 2 W0 uStar) / 2) + Real.sqrt (2 * Real.pi / lam ^ 3) * lam *
            (qCoeff D0Jet k lam rhoStar gp 1 0 * wCoeff D0Jet k lam alpha0 uStar 0 0) =
        Real.sqrt (2 * Real.pi / lam ^ 3) *
          ((lam * qCoeff D0Jet k lam rhoStar gp 1 0 + qCoeff D0Jet k lam rhoStar gp 0 2) *
            wCoeff D0Jet k lam alpha0 uStar 0 0 +
            qCoeff D0Jet k lam rhoStar gp 0 1 * wCoeff D0Jet k lam alpha0 uStar 0 1) by ring,
      qCoeff_golden_identity D0Jet rhoStar gp hD0.ne' hk hden2.ne', qCoeff_zero_one,
      wCoeff_zero_zero, wCoeff_zero_one_closed D0Jet lam alpha0 uStar hD0.ne' hk, ampInt0Lead_def]
    field_simp [hD0.ne', hk, hden1.ne']
    linear_combination alpha0 * rhoStar * gp *
      (D0Jet 0 ^ 2 * k ^ 2 - (2 * D0Jet 0 * k ^ 2 + lam) * uStar * D0Jet 1) *
      sqrt_two_pi_div_lam_mul_inv' hlam
  exact hbase.congr' (Eventually.of_forall fun ε ↦ by dsimp only; rw [ampInt0_def, hval])
    EventuallyEq.rfl

/-- Rigorous $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $I_0$. -/
theorem ampInt0_isBigO {D0Jet : ℕ → ℝ} {q0 q1 W0 W1 : ℝ → ℝ} {k lam alpha0 uStar rhoStar gp : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hD0 : 0 < D0Jet 0) (hk : k ≠ 0)
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hW0_cd : ContDiffAt ℝ 4 W0 uStar) (hW1_cd : ContDiffAt ℝ 2 W1 uStar)
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hW0_meas : AEStronglyMeasurable W0 (volume.restrict (Ioi (0 : ℝ))))
    (hW1_meas : AEStronglyMeasurable W1 (volume.restrict (Ioi (0 : ℝ))))
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hW0_poly : IsPolyBoundedOnIoi W0 uStar) (hW1_poly : IsPolyBoundedOnIoi W1 uStar)
    (hq0_0 : q0 uStar = 0) (hq0_1 : deriv q0 uStar = qCoeff D0Jet k lam rhoStar gp 0 1)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0)
    (hW0_0 : W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 0)
    (hW0_1 : deriv W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 1) :
    (fun ε ↦ ampInt0 (wkbjEta lam uStar ε (fun u ↦ q0 u + ε * q1 u)) (fun u ↦ W0 u + ε * W1 u) -
      ampInt0Lead (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar gp) =O[𝓝[>] (0 : ℝ)] id :=
  ampInt0_family_isBigO (q := fun ε u ↦ q0 u + ε * q1 u) (W := fun ε u ↦ W0 u + ε * W1 u)
    hlam huStar hD0 hk (meas_add_mul hq0_meas hq1_meas) (meas_add_mul hW0_meas hW1_meas)
    hq0_cd hq1_cd hW0_cd hW1_cd hq0_meas hq1_meas hW0_meas hW1_meas
    hq0_poly hq1_poly hW0_poly hW1_poly (rem_sub_self _ uStar 2) (rem_sub_self _ uStar 2)
    hq0_0 hq0_1 hq0_2 hq1_0 hW0_0 hW0_1

/-- Family-level $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $I_1$ for
$d(u^*) = 0$ and $d'(u^*) = d_*'$. -/
theorem ampInt1_family_isBigO {D0Jet : ℕ → ℝ} {d q0 q1 W0 W1 : ℝ → ℝ} {q W : ℝ → ℝ → ℝ}
    {k lam alpha0 uStar rhoStar gp dStar' : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hd_cd : ContDiffAt ℝ 4 d uStar)
    (hq_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (q ε) (volume.restrict (Ioi (0 : ℝ))))
    (hW_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (W ε) (volume.restrict (Ioi (0 : ℝ))))
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hW0_cd : ContDiffAt ℝ 4 W0 uStar) (hW1_cd : ContDiffAt ℝ 2 W1 uStar)
    (hd_meas : AEStronglyMeasurable d (volume.restrict (Ioi (0 : ℝ))))
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hW0_meas : AEStronglyMeasurable W0 (volume.restrict (Ioi (0 : ℝ))))
    (hW1_meas : AEStronglyMeasurable W1 (volume.restrict (Ioi (0 : ℝ))))
    (hd_poly : IsPolyBoundedOnIoi d uStar) (hq0_poly : IsPolyBoundedOnIoi q0 uStar)
    (hq1_poly : IsPolyBoundedOnIoi q1 uStar) (hW0_poly : IsPolyBoundedOnIoi W0 uStar)
    (hW1_poly : IsPolyBoundedOnIoi W1 uStar)
    (hq_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ q ε u - (q0 u + ε * q1 u)) uStar 2)
    (hW_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ W ε u - (W0 u + ε * W1 u)) uStar 2)
    (hd_0 : d uStar = 0) (hd_1 : deriv d uStar = dStar')
    (hq0_0 : q0 uStar = 0) (hq0_1 : deriv q0 uStar = qCoeff D0Jet k lam rhoStar gp 0 1)
    (hW0_0 : W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 0) :
    (fun ε ↦ ampInt1 d (wkbjEta lam uStar ε (q ε)) (W ε) -
      ampInt1Lead (D0Jet 0) k lam alpha0 rhoStar uStar gp dStar') =O[𝓝[>] (0 : ℝ)] id := by
  have hG_rem : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ d u * W ε u - (d u * W0 u + ε * (d u * W1 u))) uStar 2 :=
    (hW_rem.mul_left_poly hd_poly).congr (Eventually.of_forall fun _ _ _ ↦ by ring)
  have hbase := laplace_wkbjEta_mul_family (G := fun ε u ↦ d u * W ε u)
    (G0 := fun u ↦ d u * W0 u) (G1 := fun u ↦ d u * W1 u)
    hlam huStar hq0_cd hq1_cd (hd_cd.mul hW0_cd) ((hd_cd.of_le (by norm_num)).mul hW1_cd)
    hq_m (hW_m.mono fun _ h ↦ hd_meas.mul h) hq0_meas hq1_meas (hd_meas.mul hW0_meas)
    (hd_meas.mul hW1_meas) hq0_poly hq1_poly (hd_poly.mul hW0_poly) (hd_poly.mul hW1_poly)
    hq_rem hG_rem hq0_0
  have hd_dW : deriv (fun u ↦ d u * W0 u) uStar = dStar' * wCoeff D0Jet k lam alpha0 uStar 0 0 := by
    rw [((hd_cd.differentiableAt (by norm_num)).hasDerivAt.fun_mul
      (hW0_cd.differentiableAt (by norm_num)).hasDerivAt).deriv, hd_0, hd_1, hW0_0]; ring
  have hval : Real.sqrt (2 * Real.pi / lam ^ 3) *
        (iteratedDeriv 2 (fun u ↦ q0 u * (d u * W0 u)) uStar / 2) +
      Real.sqrt (2 * Real.pi / lam) * (q1 uStar * (d uStar * W0 uStar)) =
      ampInt1Lead (D0Jet 0) k lam alpha0 rhoStar uStar gp dStar' := by
    rw [iteratedDeriv_two_mul (hq0_cd.of_le (by norm_num)) ((hd_cd.mul hW0_cd).of_le (by norm_num)),
      hq0_0, hq0_1, hd_0, hd_dW, qCoeff_zero_one, wCoeff_zero_zero, ampInt1Lead_def,
      show alpha0 * rhoStar * uStar * gp * dStar' / (D0Jet 0 * k ^ 2 * (D0Jet 0 * k ^ 2 + lam)) =
        (rhoStar * gp / (D0Jet 0 * k ^ 2 + lam)) * (alpha0 * uStar * dStar' / (D0Jet 0 * k ^ 2)) by
        rw [div_mul_div_comm]; congr 1 <;> ring]
    linear_combination (rhoStar * gp / (D0Jet 0 * k ^ 2 + lam)) *
      (alpha0 * uStar * dStar' / (D0Jet 0 * k ^ 2)) * sqrt_two_pi_div_lam_mul_inv' hlam
  refine hbase.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [ampInt1_def, hval]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring

/-- Rigorous $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $I_1$ for $d(u^*) = 0$
and $d'(u^*) = d_*'$. -/
theorem ampInt1_isBigO {D0Jet : ℕ → ℝ} {d q0 q1 W0 W1 : ℝ → ℝ}
    {k lam alpha0 uStar rhoStar gp dStar' : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hd_cd : ContDiffAt ℝ 4 d uStar)
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hW0_cd : ContDiffAt ℝ 4 W0 uStar) (hW1_cd : ContDiffAt ℝ 2 W1 uStar)
    (hd_meas : AEStronglyMeasurable d (volume.restrict (Ioi (0 : ℝ))))
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hW0_meas : AEStronglyMeasurable W0 (volume.restrict (Ioi (0 : ℝ))))
    (hW1_meas : AEStronglyMeasurable W1 (volume.restrict (Ioi (0 : ℝ))))
    (hd_poly : IsPolyBoundedOnIoi d uStar) (hq0_poly : IsPolyBoundedOnIoi q0 uStar)
    (hq1_poly : IsPolyBoundedOnIoi q1 uStar) (hW0_poly : IsPolyBoundedOnIoi W0 uStar)
    (hW1_poly : IsPolyBoundedOnIoi W1 uStar) (hd_0 : d uStar = 0) (hd_1 : deriv d uStar = dStar')
    (hq0_0 : q0 uStar = 0) (hq0_1 : deriv q0 uStar = qCoeff D0Jet k lam rhoStar gp 0 1)
    (hW0_0 : W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 0) :
    (fun ε ↦ ampInt1 d (wkbjEta lam uStar ε (fun u ↦ q0 u + ε * q1 u)) (fun u ↦ W0 u + ε * W1 u) -
      ampInt1Lead (D0Jet 0) k lam alpha0 rhoStar uStar gp dStar') =O[𝓝[>] (0 : ℝ)] id :=
  ampInt1_family_isBigO (q := fun ε u ↦ q0 u + ε * q1 u) (W := fun ε u ↦ W0 u + ε * W1 u)
    hlam huStar hd_cd (meas_add_mul hq0_meas hq1_meas) (meas_add_mul hW0_meas hW1_meas)
    hq0_cd hq1_cd hW0_cd hW1_cd hd_meas hq0_meas hq1_meas hW0_meas hW1_meas
    hd_poly hq0_poly hq1_poly hW0_poly hW1_poly (rem_sub_self _ uStar 2) (rem_sub_self _ uStar 2)
    hd_0 hd_1 hq0_0 hq0_1 hW0_0

/-- Family-level general $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $I_1$ for
arbitrary $d(u^*) = d_*$ and $d'(u^*) = d_*'$. -/
theorem ampInt1_gen_family_isBigO {D0Jet : ℕ → ℝ} {d q0 q1 W0 W1 : ℝ → ℝ} {q W : ℝ → ℝ → ℝ}
    {k lam alpha0 uStar rhoStar gp dStar dStar' : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hD0 : 0 < D0Jet 0) (hk : k ≠ 0)
    (hq_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (q ε) (volume.restrict (Ioi (0 : ℝ))))
    (hW_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (W ε) (volume.restrict (Ioi (0 : ℝ))))
    (hd_cd : ContDiffAt ℝ 4 d uStar) (hq0_cd : ContDiffAt ℝ 4 q0 uStar)
    (hq1_cd : ContDiffAt ℝ 2 q1 uStar) (hW0_cd : ContDiffAt ℝ 4 W0 uStar)
    (hW1_cd : ContDiffAt ℝ 2 W1 uStar)
    (hd_meas : AEStronglyMeasurable d (volume.restrict (Ioi (0 : ℝ))))
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hW0_meas : AEStronglyMeasurable W0 (volume.restrict (Ioi (0 : ℝ))))
    (hW1_meas : AEStronglyMeasurable W1 (volume.restrict (Ioi (0 : ℝ))))
    (hd_poly : IsPolyBoundedOnIoi d uStar) (hq0_poly : IsPolyBoundedOnIoi q0 uStar)
    (hq1_poly : IsPolyBoundedOnIoi q1 uStar) (hW0_poly : IsPolyBoundedOnIoi W0 uStar)
    (hW1_poly : IsPolyBoundedOnIoi W1 uStar)
    (hq_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ q ε u - (q0 u + ε * q1 u)) uStar 2)
    (hW_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ W ε u - (W0 u + ε * W1 u)) uStar 2)
    (hd_0 : d uStar = dStar) (hd_1 : deriv d uStar = dStar')
    (hq0_0 : q0 uStar = 0) (hq0_1 : deriv q0 uStar = qCoeff D0Jet k lam rhoStar gp 0 1)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0)
    (hW0_0 : W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 0)
    (hW0_1 : deriv W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 1) :
    (fun ε ↦ ampInt1 d (wkbjEta lam uStar ε (q ε)) (W ε) -
      ampInt1LeadGen (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar gp dStar dStar')
        =O[𝓝[>] (0 : ℝ)] id := by
  have hb1 := ampInt1_family_isBigO (d := fun u ↦ d u - dStar) hlam huStar
    (hd_cd.sub contDiffAt_const) hq_m hW_m hq0_cd hq1_cd hW0_cd hW1_cd
    (hd_meas.sub aestronglyMeasurable_const) hq0_meas hq1_meas hW0_meas hW1_meas
    (hd_poly.sub (IsPolyBoundedOnIoi.const dStar uStar)) hq0_poly hq1_poly hW0_poly hW1_poly
    hq_rem hW_rem (by simp [hd_0]) (by rw [deriv_sub_const, hd_1]) hq0_0 hq0_1 hW0_0
  have hb0 := (ampInt0_family_isBigO hlam huStar hD0 hk hq_m hW_m hq0_cd hq1_cd hW0_cd hW1_cd
    hq0_meas hq1_meas hW0_meas hW1_meas hq0_poly hq1_poly hW0_poly hW1_poly hq_rem hW_rem
    hq0_0 hq0_1 hq0_2 hq1_0 hW0_0 hW0_1).const_mul_left dStar
  have hqp_ev :=
    (hq_rem.twoTerm_order_zero (by norm_num) hq0_poly hq1_poly).eventually_isPolyBoundedOnIoi
  have hWp_ev :=
    (hW_rem.twoTerm_order_zero (by norm_num) hW0_poly hW1_poly).eventually_isPolyBoundedOnIoi
  refine (hb1.add hb0).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, hq_m, hW_m, hqp_ev, hWp_ev] with
    ε (hε : 0 < ε) hqm hWm hqp hWp
  let g0 : ℝ → ℝ := fun u ↦ ε ^ (-(3 / 2 : ℝ)) * q ε u * W ε u
  have hg0_m := (hqm.const_mul (ε ^ (-(3 / 2 : ℝ)))).mul hWm
  have hg0_p := (hqp.const_mul (ε ^ (-(3 / 2 : ℝ)))).mul hWp
  have hsplit : ampInt1 d (wkbjEta lam uStar ε (q ε)) (W ε) =
      ampInt1 (fun u ↦ d u - dStar) (wkbjEta lam uStar ε (q ε)) (W ε) +
        dStar * ampInt0 (wkbjEta lam uStar ε (q ε)) (W ε) := by
    rw [ampInt1_def, ampInt1_def, ampInt0_def,
      setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ show (d u - dStar) *
          wkbjEta lam uStar ε (q ε) u * W ε u =
          ((d u - dStar) * g0 u) * gaussKernel lam uStar ε u by
        dsimp only [g0]; rw [wkbjEta_apply]; ring),
      setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ show wkbjEta lam uStar ε (q ε) u * W ε u =
        g0 u * gaussKernel lam uStar ε u by dsimp only [g0]; rw [wkbjEta_apply]; ring),
      ← one_mul (∫ u in Ioi (0 : ℝ), ((d u - dStar) * g0 u) * gaussKernel lam uStar ε u),
      integral_gaussKernel_lin2 (fun u ↦ (d u - dStar) * g0 u) g0 1 dStar hlam hε
        ((hd_meas.sub aestronglyMeasurable_const).mul hg0_m) hg0_m
        ((hd_poly.sub (IsPolyBoundedOnIoi.const dStar uStar)).mul hg0_p) hg0_p]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      dsimp only [g0]; rw [wkbjEta_apply]; ring
  change _ + dStar * _ = ampInt1 d _ _ - _; rw [hsplit, ampInt1LeadGen_def]; ring

/-- General $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $I_1$ for arbitrary
$d(u^*) = d_*$ and $d'(u^*) = d_*'$. -/
theorem ampInt1_gen_isBigO {D0Jet : ℕ → ℝ} {d q0 q1 W0 W1 : ℝ → ℝ}
    {k lam alpha0 uStar rhoStar gp dStar dStar' : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hD0 : 0 < D0Jet 0) (hk : k ≠ 0)
    (hd_cd : ContDiffAt ℝ 4 d uStar) (hq0_cd : ContDiffAt ℝ 4 q0 uStar)
    (hq1_cd : ContDiffAt ℝ 2 q1 uStar) (hW0_cd : ContDiffAt ℝ 4 W0 uStar)
    (hW1_cd : ContDiffAt ℝ 2 W1 uStar)
    (hd_meas : AEStronglyMeasurable d (volume.restrict (Ioi (0 : ℝ))))
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hW0_meas : AEStronglyMeasurable W0 (volume.restrict (Ioi (0 : ℝ))))
    (hW1_meas : AEStronglyMeasurable W1 (volume.restrict (Ioi (0 : ℝ))))
    (hd_poly : IsPolyBoundedOnIoi d uStar) (hq0_poly : IsPolyBoundedOnIoi q0 uStar)
    (hq1_poly : IsPolyBoundedOnIoi q1 uStar) (hW0_poly : IsPolyBoundedOnIoi W0 uStar)
    (hW1_poly : IsPolyBoundedOnIoi W1 uStar)
    (hd_0 : d uStar = dStar) (hd_1 : deriv d uStar = dStar')
    (hq0_0 : q0 uStar = 0) (hq0_1 : deriv q0 uStar = qCoeff D0Jet k lam rhoStar gp 0 1)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0)
    (hW0_0 : W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 0)
    (hW0_1 : deriv W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 1) :
    (fun ε ↦ ampInt1 d (wkbjEta lam uStar ε (fun u ↦ q0 u + ε * q1 u)) (fun u ↦ W0 u + ε * W1 u) -
      ampInt1LeadGen (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar gp dStar dStar')
        =O[𝓝[>] (0 : ℝ)] id :=
  ampInt1_gen_family_isBigO (q := fun ε u ↦ q0 u + ε * q1 u) (W := fun ε u ↦ W0 u + ε * W1 u)
    hlam huStar hD0 hk (meas_add_mul hq0_meas hq1_meas) (meas_add_mul hW0_meas hW1_meas)
    hd_cd hq0_cd hq1_cd hW0_cd hW1_cd hd_meas hq0_meas hq1_meas hW0_meas hW1_meas hd_poly hq0_poly
    hq1_poly hW0_poly hW1_poly (rem_sub_self _ uStar 2) (rem_sub_self _ uStar 2)
    hd_0 hd_1 hq0_0 hq0_1 hq0_2 hq1_0 hW0_0 hW0_1

/-- Family-level $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $I_2$ for an
arbitrary $\varepsilon$-dependent adjoint family $W(\varepsilon, u)$. -/
theorem ampInt2_family_isBigO {D0Jet : ℕ → ℝ} {W : ℝ → ℝ → ℝ} {W0 W1 : ℝ → ℝ}
    {k lam alpha0 uStar rhoStar : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hD0 : D0Jet 0 ≠ 0) (hk : k ≠ 0)
    (hW_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (W ε) (volume.restrict (Ioi (0 : ℝ))))
    (hW0_cd : ContDiffAt ℝ 4 W0 uStar) (hW1_cd : ContDiffAt ℝ 2 W1 uStar)
    (hW0_meas : AEStronglyMeasurable W0 (volume.restrict (Ioi (0 : ℝ))))
    (hW1_meas : AEStronglyMeasurable W1 (volume.restrict (Ioi (0 : ℝ))))
    (hW0_poly : IsPolyBoundedOnIoi W0 uStar) (hW1_poly : IsPolyBoundedOnIoi W1 uStar)
    (hW_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ W ε u - (W0 u + ε * W1 u)) uStar 2)
    (hW0_1 : deriv W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 1) :
    (fun ε ↦ ampInt2 (steadyDensityLead rhoStar lam uStar ε) (W ε) -
      ampInt2Lead (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar) =O[𝓝[>] (0 : ℝ)] id := by
  let ϕ : ℝ → ℝ → ℝ := fun ε u ↦ (u - uStar) * W ε u
  let ϕ₀ : ℝ → ℝ := fun u ↦ (u - uStar) * W0 u; let ϕ₁ : ℝ → ℝ := fun u ↦ (u - uStar) * W1 u
  have hsub_m : AEStronglyMeasurable (fun u ↦ u - uStar) (volume.restrict (Ioi (0 : ℝ))) :=
    (continuous_id.sub continuous_const).aestronglyMeasurable
  have hsub_p : IsPolyBoundedOnIoi (fun u ↦ u - uStar) uStar := by
    simpa only [pow_one] using IsPolyBoundedOnIoi.sub_pow 1 uStar
  have hϕ_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ ϕ ε u - (ϕ₀ u + ε * ϕ₁ u)) uStar 2 :=
    (hW_rem.mul_left_poly hsub_p).congr
      (Eventually.of_forall fun _ _ _ ↦ by dsimp only [ϕ, ϕ₀, ϕ₁]; ring)
  let C : ℝ := -rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi))
  have hlap := (laplace_Ioi_rpow_neg_three_halves_family (ϕ := ϕ) (ϕ₀ := ϕ₀) (ϕ₁ := ϕ₁) hlam huStar
    ((contDiffAt_sub_const_fun uStar 4).mul hW0_cd) ((contDiffAt_sub_const_fun uStar 2).mul hW1_cd)
    (hW_m.mono fun _ h ↦ hsub_m.mul h) (hsub_m.mul hW0_meas) (hsub_m.mul hW1_meas)
    (hsub_p.mul hW0_poly) (hsub_p.mul hW1_poly) hϕ_rem (by simp [ϕ₀])).const_mul_left C
  have hval : C * (Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 ϕ₀ uStar / 2) +
      Real.sqrt (2 * Real.pi / lam) * ϕ₁ uStar) =
      ampInt2Lead (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar := by
    rw [iteratedDeriv_two_sub_mul (hW0_cd.of_le (by norm_num)), hW0_1,
      show ϕ₁ uStar = 0 by simp [ϕ₁], mul_zero, add_zero,
      wCoeff_zero_one_closed D0Jet lam alpha0 uStar hD0 hk, ampInt2Lead_def]; dsimp only [C]
    linear_combination (alpha0 * rhoStar * (uStar * (D0Jet 1 / D0Jet 0) - 1) /
      (D0Jet 0 * k ^ 2 + lam)) * sqrt_two_pi_div_lam_mul_inv' hlam
  refine hlap.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hint : ampInt2 (steadyDensityLead rhoStar lam uStar ε) (W ε) =
      C * (ε ^ (-(3 / 2 : ℝ)) * ∫ u in Ioi (0 : ℝ), ϕ ε u * gaussKernel lam uStar ε u) := by
    rw [ampInt2_def, ← integral_const_mul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [deriv_steadyDensityLead rhoStar hlam hε uStar u]; dsimp only [C, ϕ]; ring
  change C * _ = ampInt2 _ _ - _; rw [hint, ← hval]; ring

/-- Rigorous $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $I_2$. -/
theorem ampInt2_isBigO {D0Jet : ℕ → ℝ} {W0 W1 : ℝ → ℝ} {k lam alpha0 uStar rhoStar : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hD0 : D0Jet 0 ≠ 0) (hk : k ≠ 0)
    (hW0_cd : ContDiffAt ℝ 4 W0 uStar) (hW1_cd : ContDiffAt ℝ 2 W1 uStar)
    (hW0_meas : AEStronglyMeasurable W0 (volume.restrict (Ioi (0 : ℝ))))
    (hW1_meas : AEStronglyMeasurable W1 (volume.restrict (Ioi (0 : ℝ))))
    (hW0_poly : IsPolyBoundedOnIoi W0 uStar) (hW1_poly : IsPolyBoundedOnIoi W1 uStar)
    (hW0_1 : deriv W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 1) :
    (fun ε ↦ ampInt2 (steadyDensityLead rhoStar lam uStar ε) (fun u ↦ W0 u + ε * W1 u) -
      ampInt2Lead (D0Jet 0) (D0Jet 1) k lam alpha0 rhoStar uStar) =O[𝓝[>] (0 : ℝ)] id :=
  ampInt2_family_isBigO (W := fun ε u ↦ W0 u + ε * W1 u) hlam huStar hD0 hk
    (meas_add_mul hW0_meas hW1_meas) hW0_cd hW1_cd hW0_meas hW1_meas hW0_poly hW1_poly
    (rem_sub_self _ uStar 2) hW0_1

/-- Family-level $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $I_3$ via IBP for
arbitrary $\varepsilon$-dependent families $q(\varepsilon, u)$ and $W(\varepsilon, u)$. -/
theorem ampInt3_family_isBigO {D0Jet : ℕ → ℝ} {q W : ℝ → ℝ → ℝ} {q0 q1 W0 W1 : ℝ → ℝ}
    {k lam alpha0 uStar rhoStar gp : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar)
    (hq_c1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ≥ 0, ContDiffAt ℝ 1 (q ε) u)
    (hW_c1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ≥ 0, ContDiffAt ℝ 1 (W ε) u)
    (hq'_ord : IsPolyBoundedOrderOnIoi (fun ε u ↦ deriv (q ε) u) uStar 0)
    (hW0_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 W0 u) (hW1_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 W1 u)
    (hq0_meas : AEStronglyMeasurable q0 (volume.restrict (Ioi (0 : ℝ))))
    (hq1_meas : AEStronglyMeasurable q1 (volume.restrict (Ioi (0 : ℝ))))
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hW0_poly : IsPolyBoundedOnIoi W0 uStar) (hW0'_poly : IsPolyBoundedOnIoi (deriv W0) uStar)
    (hW1_poly : IsPolyBoundedOnIoi W1 uStar) (hW1'_poly : IsPolyBoundedOnIoi (deriv W1) uStar)
    (hq_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ q ε u - (q0 u + ε * q1 u)) uStar 2)
    (hW_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ W ε u - (W0 u + ε * W1 u)) uStar 0)
    (hW'_rem : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ deriv (W ε) u - (deriv W0 u + ε * deriv W1 u)) uStar 2)
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hW0_cd : ContDiffAt ℝ 5 W0 uStar) (hW1_cd : ContDiffAt ℝ 3 W1 uStar)
    (hq0_0 : q0 uStar = 0) (hq0_1 : deriv q0 uStar = qCoeff D0Jet k lam rhoStar gp 0 1)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0)
    (hW0_1 : deriv W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 1)
    (hW0_2 : iteratedDeriv 2 W0 uStar = 2 * wCoeff D0Jet k lam alpha0 uStar 0 2) :
    (fun ε ↦ ampInt3 (wkbjEta lam uStar ε (q ε)) (W ε) -
      ampInt3Lead D0Jet k lam alpha0 uStar rhoStar gp) =O[𝓝[>] (0 : ℝ)] id := by
  have hq_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (q ε) (volume.restrict (Ioi (0 : ℝ))) :=
    hq_c1.mono fun _ h ↦ (reg_of_contDiffAt_one h).2.1
  have hW'_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun u ↦ deriv (W ε) u) (volume.restrict (Ioi (0 : ℝ))) :=
    hW_c1.mono fun _ h ↦ (reg_of_contDiffAt_one h).2.2
  have hW0'_cd : ContDiffAt ℝ 4 (deriv W0) uStar := contDiffAt_deriv_of_succ hW0_cd
  have hbase := (laplace_wkbjEta_mul_family hlam huStar hq0_cd hq1_cd hW0'_cd
    (contDiffAt_deriv_of_succ hW1_cd) hq_m hW'_m hq0_meas hq1_meas
    (reg_of_contDiffAt_one hW0_c1).2.2 (reg_of_contDiffAt_one hW1_c1).2.2
    hq0_poly hq1_poly hW0'_poly hW1'_poly hq_rem hW'_rem hq0_0).neg_left
  have hq_ord := hq_rem.twoTerm_order_zero (by norm_num) hq0_poly hq1_poly
  have hW_ord := hW_rem.twoTerm_order_zero (by norm_num) hW0_poly hW1_poly
  have hbdy := (isExpSmall_mul_isBigO_rpow_left (isBigO_rpow_zero_mul (isBigO_rpow_zero_eval_c1
    hq_c1 hq_ord) (isBigO_rpow_zero_eval_c1 hW_c1 hW_ord)).neg_left
    ((isExpSmall_gaussKernel_at_zero hlam huStar).mul_rpow (-(3 / 2 : ℝ)))).isBigO_id
  have hval : -(Real.sqrt (2 * Real.pi / lam ^ 3) *
        (iteratedDeriv 2 (fun u ↦ q0 u * deriv W0 u) uStar / 2) +
      Real.sqrt (2 * Real.pi / lam) * (q1 uStar * deriv W0 uStar)) =
      ampInt3Lead D0Jet k lam alpha0 uStar rhoStar gp := by
    rw [iteratedDeriv_two_mul (hq0_cd.of_le (by norm_num)) (hW0'_cd.of_le (by norm_num)),
      deriv_deriv_eq_iteratedDeriv_two, hq0_0, hq0_1, hq0_2, hq1_0, hW0_1, hW0_2,
      ampInt3Lead_def, sqrt_two_pi_div_lam_eq' hlam]; field_simp [hlam.ne']; ring
  refine (hbdy.add hbase).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, hq_c1, hW_c1, hq_ord.eventually_isPolyBoundedOnIoi,
    hq'_ord.eventually_isPolyBoundedOnIoi, hW_ord.eventually_isPolyBoundedOnIoi,
    (hW'_rem.twoTerm_order_zero (by norm_num) hW0'_poly hW1'_poly).eventually_isPolyBoundedOnIoi]
    with ε (hε : 0 < ε) hqc hWc hqp hq'p hWp hW'p
  obtain ⟨hq_hd, hq_me, hq'_me⟩ := reg_of_contDiffAt_one hqc
  obtain ⟨hW_hd, hW_me, hW'_me⟩ := reg_of_contDiffAt_one hWc
  let p3 := -(3 / 2 : ℝ)
  have hibp := ibp_mul_gaussKernel (A := fun u ↦ ε ^ p3 * q ε u)
    (A' := fun u ↦ ε ^ p3 * deriv (q ε) u) (W := W ε) (W' := deriv (W ε)) hlam hε
    (fun u hu ↦ (hq_hd u hu).const_mul _) hW_hd (hq_me.const_mul _) (hq'_me.const_mul _)
    hW_me hW'_me (hqp.const_mul _) (hq'p.const_mul _) hWp hW'p
  have hamp3 : ampInt3 (wkbjEta lam uStar ε (q ε)) (W ε) =
      -(ε ^ p3 * q ε 0 * gaussKernel lam uStar ε 0) * W ε 0 -
        ∫ u in Ioi (0 : ℝ), wkbjEta lam uStar ε (q ε) u * deriv (W ε) u := by
    rw [ampInt3_def, show deriv (wkbjEta lam uStar ε (q ε)) =
      deriv (fun v ↦ (ε ^ p3 * q ε v) * gaussKernel lam uStar ε v) by
      rw [funext (wkbjEta_def lam uStar ε _)], hibp]; simp only [p3, wkbjEta_def]
  change -(q ε 0 * W ε 0) * (ε ^ p3 * gaussKernel lam uStar ε 0) + -_ = ampInt3 _ _ - _
  rw [hamp3, ← hval]; ring

/-- Rigorous $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $I_3$ via IBP. -/
theorem ampInt3_isBigO {D0Jet : ℕ → ℝ} {q0 q1 W0 W1 : ℝ → ℝ} {k lam alpha0 uStar rhoStar gp : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar)
    (hq0_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 q0 u) (hq1_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 q1 u)
    (hW0_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 W0 u) (hW1_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 W1 u)
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq0'_poly : IsPolyBoundedOnIoi (deriv q0) uStar)
    (hq1_poly : IsPolyBoundedOnIoi q1 uStar) (hq1'_poly : IsPolyBoundedOnIoi (deriv q1) uStar)
    (hW0_poly : IsPolyBoundedOnIoi W0 uStar) (hW0'_poly : IsPolyBoundedOnIoi (deriv W0) uStar)
    (hW1_poly : IsPolyBoundedOnIoi W1 uStar) (hW1'_poly : IsPolyBoundedOnIoi (deriv W1) uStar)
    (hq0_cd : ContDiffAt ℝ 4 q0 uStar) (hq1_cd : ContDiffAt ℝ 2 q1 uStar)
    (hW0_cd : ContDiffAt ℝ 5 W0 uStar) (hW1_cd : ContDiffAt ℝ 3 W1 uStar)
    (hq0_0 : q0 uStar = 0) (hq0_1 : deriv q0 uStar = qCoeff D0Jet k lam rhoStar gp 0 1)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0)
    (hW0_1 : deriv W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 1)
    (hW0_2 : iteratedDeriv 2 W0 uStar = 2 * wCoeff D0Jet k lam alpha0 uStar 0 2) :
    (fun ε ↦ ampInt3 (wkbjEta lam uStar ε (fun u ↦ q0 u + ε * q1 u)) (fun u ↦ W0 u + ε * W1 u) -
      ampInt3Lead D0Jet k lam alpha0 uStar rhoStar gp) =O[𝓝[>] (0 : ℝ)] id :=
  ampInt3_family_isBigO (q := fun ε u ↦ q0 u + ε * q1 u) (W := fun ε u ↦ W0 u + ε * W1 u)
    hlam huStar (c1_add_mul hq0_c1 hq1_c1) (c1_add_mul hW0_c1 hW1_c1)
    ((deriv_twoTerm_rem uStar 2 hq0_c1 hq1_c1).twoTerm_order_zero
      (by norm_num) hq0'_poly hq1'_poly)
    hW0_c1 hW1_c1 (reg_of_contDiffAt_one hq0_c1).2.1 (reg_of_contDiffAt_one hq1_c1).2.1
    hq0_poly hq1_poly hW0_poly hW0'_poly hW1_poly hW1'_poly
    (rem_sub_self _ uStar 2) (rem_sub_self _ uStar 0) (deriv_twoTerm_rem uStar 2 hW0_c1 hW1_c1)
    hq0_cd hq1_cd hW0_cd hW1_cd hq0_0 hq0_1 hq0_2 hq1_0 hW0_1 hW0_2

/-- Family-level $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $I_4$ for
`wkbjEta20` with zero-mass constant `exactRBar`, $c_{20}(\varepsilon) = c_{20,0} +
\mathcal{O}(\varepsilon)$, and arbitrary $\varepsilon$-dependent families $q(\varepsilon, u)$
and $W(\varepsilon, u)$. -/
theorem ampInt4_family_isBigO {D0Jet : ℕ → ℝ} {q W : ℝ → ℝ → ℝ} {q0 q1 W0 W1 c20 : ℝ → ℝ}
    {k lam alpha0 uStar rhoStar gp gpp c20_0 : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hc20 : (fun ε ↦ c20 ε - c20_0) =O[𝓝[>] (0 : ℝ)] id)
    (hq_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous (q ε))
    (hq0_cont : Continuous q0) (hq1_cont : Continuous q1)
    (hW_c1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ≥ 0, ContDiffAt ℝ 1 (W ε) u)
    (hW0_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 W0 u) (hW1_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 W1 u)
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hW0_poly : IsPolyBoundedOnIoi W0 uStar) (hW0'_poly : IsPolyBoundedOnIoi (deriv W0) uStar)
    (hW1_poly : IsPolyBoundedOnIoi W1 uStar) (hW1'_poly : IsPolyBoundedOnIoi (deriv W1) uStar)
    (hq_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ q ε u - (q0 u + ε * q1 u)) uStar 2)
    (hW_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ W ε u - (W0 u + ε * W1 u)) uStar 0)
    (hW'_rem : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ deriv (W ε) u - (deriv W0 u + ε * deriv W1 u)) uStar 2)
    (hq0_cd : ContDiffAt ℝ 5 q0 uStar) (hq1_cd : ContDiffAt ℝ 3 q1 uStar)
    (hW0_cd : ContDiffAt ℝ 7 W0 uStar) (hW1_cd : ContDiffAt ℝ 5 W1 uStar)
    (hq0_0 : q0 uStar = 0) (hq0_1 : deriv q0 uStar = qCoeff D0Jet k lam rhoStar gp 0 1)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0)
    (hW0_2 : iteratedDeriv 2 W0 uStar = 2 * wCoeff D0Jet k lam alpha0 uStar 0 2)
    (hW0_3 : iteratedDeriv 3 W0 uStar = 6 * wCoeff D0Jet k lam alpha0 uStar 0 3) :
    (fun ε ↦ ampInt4 (wkbjEta20 rhoStar lam uStar ε gp gpp (c20 ε)
          (exactRBar rhoStar lam uStar ε gp gpp (c20 ε) (q ε)) (q ε)) (W ε) -
      ampInt4Lead D0Jet k lam alpha0 uStar rhoStar gp gpp c20_0) =O[𝓝[>] (0 : ℝ)] id := by
  have hc20_0 := isBigO_rpow_zero_of_sub_id hc20
  let rBar : ℝ → ℝ := fun ε ↦ exactRBar rhoStar lam uStar ε gp gpp (c20 ε) (q ε)
  have hrBar_bigO := exactRBar_mul_eps_family_isBigO rhoStar gp gpp hlam huStar hc20_0 hq_cont
    hq0_cont hq1_cont hq0_poly hq1_poly (hq0_cd.of_le (by norm_num)) (hq1_cd.of_le (by norm_num))
    hq_rem
  let Z : ℝ → ℝ → ℝ := fun ε u ↦ deriv (W ε) u - (deriv W0 uStar + ε * deriv W1 uStar)
  let Z0 : ℝ → ℝ := fun u ↦ deriv W0 u - deriv W0 uStar
  let Z1 : ℝ → ℝ := fun u ↦ deriv W1 u - deriv W1 uStar
  have hZ0_cd : ContDiffAt ℝ 6 Z0 uStar := (contDiffAt_deriv_of_succ hW0_cd).sub contDiffAt_const
  have hZ1_cd : ContDiffAt ℝ 4 Z1 uStar := (contDiffAt_deriv_of_succ hW1_cd).sub contDiffAt_const
  have hZ_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (Z ε) (volume.restrict (Ioi (0 : ℝ))) :=
    hW_c1.mono fun _ h ↦ (reg_of_contDiffAt_one h).2.2.sub aestronglyMeasurable_const
  have hZ0_m : AEStronglyMeasurable Z0 (volume.restrict (Ioi (0 : ℝ))) :=
    (reg_of_contDiffAt_one hW0_c1).2.2.sub aestronglyMeasurable_const
  have hZ1_m : AEStronglyMeasurable Z1 (volume.restrict (Ioi (0 : ℝ))) :=
    (reg_of_contDiffAt_one hW1_c1).2.2.sub aestronglyMeasurable_const
  have hZ0_p : IsPolyBoundedOnIoi Z0 uStar := hW0'_poly.sub (IsPolyBoundedOnIoi.const _ uStar)
  have hZ1_p : IsPolyBoundedOnIoi Z1 uStar := hW1'_poly.sub (IsPolyBoundedOnIoi.const _ uStar)
  have hZ_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ Z ε u - (Z0 u + ε * Z1 u)) uStar 2 :=
    hW'_rem.congr (Eventually.of_forall fun _ _ _ ↦ by dsimp only [Z, Z0, Z1]; ring)
  have hZ0_1 : deriv Z0 uStar = 2 * wCoeff D0Jet k lam alpha0 uStar 0 2 := by
    rw [← iteratedDeriv_one, iteratedDeriv_succ_deriv_sub_const _ 0 (hW0_cd.of_le (by norm_num)),
      hW0_2]
  have hZ0_2 : iteratedDeriv 2 Z0 uStar = 6 * wCoeff D0Jet k lam alpha0 uStar 0 3 := by
    rw [iteratedDeriv_succ_deriv_sub_const _ 1 (hW0_cd.of_le (by norm_num)), hW0_3]
  let α : ℝ → ℝ → ℝ := fun ε u ↦ (u - uStar) * Z ε u
  let α₀ : ℝ → ℝ := fun u ↦ (u - uStar) * Z0 u; let α₁ : ℝ → ℝ := fun u ↦ (u - uStar) * Z1 u
  have hsub_m : AEStronglyMeasurable (fun u ↦ u - uStar) (volume.restrict (Ioi (0 : ℝ))) :=
    (continuous_id.sub continuous_const).aestronglyMeasurable
  have hsub_p : IsPolyBoundedOnIoi (fun u ↦ u - uStar) uStar := by
    simpa only [pow_one] using IsPolyBoundedOnIoi.sub_pow 1 uStar
  have hα_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ α ε u - (α₀ u + ε * α₁ u)) uStar 2 :=
    (hZ_rem.mul_left_poly hsub_p).congr
      (Eventually.of_forall fun _ _ _ ↦ by dsimp only [α, α₀, α₁]; ring)
  have hα₀_2 : iteratedDeriv 2 α₀ uStar = 4 * wCoeff D0Jet k lam alpha0 uStar 0 2 := by
    rw [iteratedDeriv_two_sub_mul (hZ0_cd.of_le (by norm_num)), hZ0_1]; ring
  have hcA : (fun ε ↦ (c20 ε * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi)) -
      (c20_0 * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi))) =O[𝓝[>] (0 : ℝ)] id :=
    (hc20.const_mul_left (gp * rhoStar * Real.sqrt (lam / (2 * Real.pi)))).congr'
      (Eventually.of_forall fun ε ↦ by dsimp only; ring) EventuallyEq.rfl
  have hPA := isBigO_id_mul_of_sub hcA
    (laplace_Ioi_rpow_neg_three_halves_family (ϕ := α) (ϕ₀ := α₀) (ϕ₁ := α₁) hlam huStar
      ((contDiffAt_sub_const_fun uStar 4).mul (hZ0_cd.of_le (by norm_num)))
      ((contDiffAt_sub_const_fun uStar 2).mul (hZ1_cd.of_le (by norm_num)))
      (hZ_m.mono fun _ h ↦ hsub_m.mul h) (hsub_m.mul hZ0_m) (hsub_m.mul hZ1_m)
      (hsub_p.mul hZ0_p) (hsub_p.mul hZ1_p) hα_rem (by simp [α₀]))
  let Q : ℝ → ℝ → ℝ := fun ε u ↦ antiderivFrom uStar (q ε) u
  let Q0 := antiderivFrom uStar q0; let Q1 := antiderivFrom uStar q1
  let Q_rem : ℝ → ℝ → ℝ := fun ε u ↦ ∫ t in uStar..u, (q ε t - (q0 t + ε * q1 t))
  have hQ0_cd : ContDiffAt ℝ 6 Q0 uStar := contDiffAt_antiderivFrom uStar hq0_cont hq0_cd
  have hQ1_cd : ContDiffAt ℝ 4 Q1 uStar := contDiffAt_antiderivFrom uStar hq1_cont hq1_cd
  have hQ0_m : AEStronglyMeasurable Q0 (volume.restrict (Ioi (0 : ℝ))) :=
    (continuous_antiderivFrom uStar hq0_cont).aestronglyMeasurable
  have hQ1_m : AEStronglyMeasurable Q1 (volume.restrict (Ioi (0 : ℝ))) :=
    (continuous_antiderivFrom uStar hq1_cont).aestronglyMeasurable
  have hQ0_p := isPolyBoundedOnIoi_antiderivFrom uStar hq0_cont hq0_poly
  have hQ1_p := isPolyBoundedOnIoi_antiderivFrom uStar hq1_cont hq1_poly
  have hQ0_0 : Q0 uStar = 0 := antiderivFrom_self uStar q0
  have hQ1_0 : Q1 uStar = 0 := antiderivFrom_self uStar q1
  have hQ0_1 : deriv Q0 uStar = 0 := by rw [deriv_antiderivFrom uStar hq0_cont, hq0_0]
  let β₀ : ℝ → ℝ := fun u ↦ Q0 u * Z0 u
  let β₁ : ℝ → ℝ := fun u ↦ Q1 u * Z0 u + Q0 u * Z1 u; let β₂ : ℝ → ℝ := fun u ↦ Q1 u * Z1 u
  have hβ₀_2 : iteratedDeriv 2 β₀ uStar = 0 := by
    rw [iteratedDeriv_two_mul (hQ0_cd.of_le (by norm_num)) (hZ0_cd.of_le (by norm_num)),
      hQ0_0, hQ0_1, show Z0 uStar = 0 by simp [Z0]]; ring
  have hβ₀_4 : iteratedDeriv 4 β₀ uStar =
      16 * qCoeff D0Jet k lam rhoStar gp 0 2 * wCoeff D0Jet k lam alpha0 uStar 0 2 +
        36 * qCoeff D0Jet k lam rhoStar gp 0 1 * wCoeff D0Jet k lam alpha0 uStar 0 3 := by
    rw [iteratedDeriv_four_mul (hQ0_cd.of_le (by norm_num)) (hZ0_cd.of_le (by norm_num)), hQ0_0,
      hQ0_1, show iteratedDeriv 2 Q0 uStar = _ by
        rw [iteratedDeriv_succ_antiderivFrom uStar hq0_cont 1 uStar, iteratedDeriv_one, hq0_1],
      show iteratedDeriv 3 Q0 uStar = _ by
        rw [iteratedDeriv_succ_antiderivFrom uStar hq0_cont 2 uStar, hq0_2],
      show Z0 uStar = 0 by simp [Z0], hZ0_1, hZ0_2]; ring
  have hβ₁_2 : iteratedDeriv 2 β₁ uStar =
      4 * qCoeff D0Jet k lam rhoStar gp 1 0 * wCoeff D0Jet k lam alpha0 uStar 0 2 := by
    change iteratedDeriv 2 (fun u ↦ Q1 u * Z0 u + Q0 u * Z1 u) uStar = _
    rw [iteratedDeriv_fun_add ((hQ1_cd.of_le (by norm_num)).mul (hZ0_cd.of_le (by norm_num)))
        ((hQ0_cd.of_le (by norm_num)).mul (hZ1_cd.of_le (by norm_num))),
      iteratedDeriv_two_mul (hQ1_cd.of_le (by norm_num)) (hZ0_cd.of_le (by norm_num)),
      iteratedDeriv_two_mul (hQ0_cd.of_le (by norm_num)) (hZ1_cd.of_le (by norm_num)),
      hQ1_0, show deriv Q1 uStar = _ by rw [deriv_antiderivFrom uStar hq1_cont, hq1_0],
      hQ0_0, hQ0_1, show Z0 uStar = 0 by simp [Z0], show Z1 uStar = 0 by simp [Z1], hZ0_1]; ring
  have hPB0 := laplace_Ioi_rpow_neg_five_halves (ϕ₀ := β₀) (ϕ₁ := β₁) (ϕ₂ := β₂) hlam huStar
    (hQ0_cd.mul hZ0_cd) ((hQ1_cd.mul (hZ0_cd.of_le (by norm_num))).add
      ((hQ0_cd.of_le (by norm_num)).mul hZ1_cd))
    ((hQ1_cd.of_le (by norm_num)).mul (hZ1_cd.of_le (by norm_num)))
    (hQ0_m.mul hZ0_m) ((hQ1_m.mul hZ0_m).add (hQ0_m.mul hZ1_m)) (hQ1_m.mul hZ1_m)
    (hQ0_p.mul hZ0_p) ((hQ1_p.mul hZ0_p).add (hQ0_p.mul hZ1_p)) (hQ1_p.mul hZ1_p)
    (by simp [β₀, hQ0_0]) hβ₀_2 (by simp [β₁, hQ0_0, hQ1_0])
  have hq_rem_cont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous (fun u ↦ q ε u - (q0 u + ε * q1 u)) :=
    hq_cont.mono fun ε hq ↦ hq.sub (hq0_cont.add (continuous_const.mul hq1_cont))
  have hQ_rem_ord := isPolyBoundedOrderOnIoi_intervalIntegral huStar hq_rem_cont hq_rem
  have hQ_rem_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (Q_rem ε) (volume.restrict (Ioi (0 : ℝ))) :=
    hq_rem_cont.mono fun ε h ↦ by
      have hm : AEStronglyMeasurable (antiderivFrom uStar (fun u ↦ q ε u - (q0 u + ε * q1 u)))
          (volume.restrict (Ioi (0 : ℝ))) := (continuous_antiderivFrom uStar h).aestronglyMeasurable
      rwa [funext (antiderivFrom_def uStar _)] at hm
  have hPB_rem1 := isBigO_five_halves_sq_prod (p := 2) (q := 0) (a := 1) (b := 1) hlam rfl rfl
    (hQ_rem_m.mono fun _ h ↦ h.mul hZ0_m) (by
      obtain ⟨C, hC, N, hN⟩ := intervalIntegral_abs_le_sub_mul huStar hq_rem_cont hq_rem
      exact ⟨C, hC, N, hN.mono fun _ h u hu ↦ by
        simpa only [rpow_two, pow_one] using h u hu⟩) (by
      obtain ⟨C, hC, N, hN⟩ := isPolyBoundedOnIoi_sub_mul_of_vanish
        (hZ0_cd.of_le (by norm_num)) hZ0_p (by simp [Z0])
      exact ⟨C, hC, N, Eventually.of_forall fun _ u hu ↦ by
        simpa only [pow_zero, pow_one, mul_one] using hN u hu⟩)
  have hPB_rem2 := isBigO_five_halves_sq_prod (p := 0) (q := 2) (a := 2) (b := 0) hlam rfl rfl
    (hZ_m.mono fun ε h ↦ show AEStronglyMeasurable
      (fun u ↦ Q0 u * (Z ε u - (Z0 u + ε * Z1 u))) (volume.restrict (Ioi (0 : ℝ))) from
      hQ0_m.mul (h.sub (hZ0_m.add (hZ1_m.const_mul _)))) (by
      obtain ⟨C, hC, N, hN⟩ := isPolyBoundedOnIoi_sq_sub_mul_of_vanish
        (hQ0_cd.of_le (by norm_num)) hQ0_p hQ0_0 hQ0_1
      exact ⟨C, hC, N, Eventually.of_forall fun _ u hu ↦ by
        simpa only [pow_zero, mul_one] using hN u hu⟩) (by
      rw [isPolyBoundedOrderOnIoi_iff] at hZ_rem
      obtain ⟨C, hC, N, hN⟩ := hZ_rem
      exact ⟨C, hC, N, hN.mono fun _ h u hu ↦ by
        simpa only [rpow_two, pow_zero, mul_one] using h u hu⟩)
  have hZ1_eps : IsPolyBoundedOrderOnIoi (fun ε u ↦ ε * Z1 u) uStar 1 := by
    simpa only [zero_add] using (IsPolyBoundedOrderOnIoi.of_poly hZ1_p).eps_mul
  have hZ1_rem_ord : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ ε * Z1 u + (Z ε u - (Z0 u + ε * Z1 u))) uStar 1 :=
    hZ1_eps.add (hZ_rem.of_le (by norm_num))
  have h3_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun u ↦ Q_rem ε u * (ε * Z1 u + (Z ε u - (Z0 u + ε * Z1 u))))
      (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [hQ_rem_m, hZ_m] with ε hQm hZm
    exact hQm.mul ((hZ1_m.const_mul ε).add (hZm.sub (hZ0_m.add (hZ1_m.const_mul ε))))
  have h3_p : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ Q_rem ε u * (ε * Z1 u + (Z ε u - (Z0 u + ε * Z1 u)))) uStar 3 := by
    simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using hQ_rem_ord.mul hZ1_rem_ord
  have hPB_rem3 : (fun ε ↦ ε ^ (-(5 / 2 : ℝ)) *
      ∫ u in Ioi (0 : ℝ), (Q_rem ε u * (ε * Z1 u + (Z ε u - (Z0 u + ε * Z1 u)))) *
        gaussKernel lam uStar ε u) =O[𝓝[>] (0 : ℝ)] id :=
    (IsPolyBoundedOrderOnIoi.isBigO_rpow_mul_integral_gaussKernel (p := 3) hlam
      h3_m h3_p).congr'
      (Eventually.of_forall fun ε ↦ by rw [show (1 / 2 : ℝ) - 3 = -(5 / 2 : ℝ) by norm_num])
      EventuallyEq.rfl
  have h4_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun u ↦ ε * Q1 u * (Z ε u - (Z0 u + ε * Z1 u))) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [hZ_m] with ε hZm
    exact (hQ1_m.const_mul ε).mul (hZm.sub (hZ0_m.add (hZ1_m.const_mul ε)))
  have h4_p : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ ε * Q1 u * (Z ε u - (Z0 u + ε * Z1 u))) uStar 3 := by
    simpa only [zero_add, show (1 : ℝ) + 2 = 3 by norm_num] using
      (IsPolyBoundedOrderOnIoi.of_poly hQ1_p).eps_mul.mul hZ_rem
  have hPB_rem4 : (fun ε ↦ ε ^ (-(5 / 2 : ℝ)) *
      ∫ u in Ioi (0 : ℝ), (ε * Q1 u * (Z ε u - (Z0 u + ε * Z1 u))) *
        gaussKernel lam uStar ε u) =O[𝓝[>] (0 : ℝ)] id :=
    (IsPolyBoundedOrderOnIoi.isBigO_rpow_mul_integral_gaussKernel (p := 3) hlam
      h4_m h4_p).congr'
      (Eventually.of_forall fun ε ↦ by rw [show (1 / 2 : ℝ) - 3 = -(5 / 2 : ℝ) by norm_num])
      EventuallyEq.rfl
  have hPB : (fun ε ↦ (gp / 2) * (ε ^ (-(5 / 2 : ℝ)) *
        ∫ u in Ioi (0 : ℝ), (Q ε u * Z ε u) * gaussKernel lam uStar ε u) -
      (gp / 2) * (Real.sqrt (2 * Real.pi / lam ^ 5) * (iteratedDeriv 4 β₀ uStar / 8) +
        Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 β₁ uStar / 2) +
        Real.sqrt (2 * Real.pi / lam) * β₂ uStar)) =O[𝓝[>] (0 : ℝ)] id := by
    refine ((((hPB0.add hPB_rem1).add hPB_rem2).add hPB_rem3).add hPB_rem4).const_mul_left
      (gp / 2) |>.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin, hq_cont, hQ_rem_m, hZ_m,
      hQ_rem_ord.eventually_isPolyBoundedOnIoi, hZ1_rem_ord.eventually_isPolyBoundedOnIoi,
      hZ_rem.eventually_isPolyBoundedOnIoi] with ε (hε : 0 < ε) hqε hQrm hZm hQrp hZ1rp hZrp
    have hZrm : AEStronglyMeasurable (fun u ↦ Z ε u - (Z0 u + ε * Z1 u))
        (volume.restrict (Ioi (0 : ℝ))) := hZm.sub (hZ0_m.add (hZ1_m.const_mul ε))
    have hi0 : IntegrableOn
        (fun u ↦ (β₀ u + ε * β₁ u + ε ^ 2 * β₂ u) * gaussKernel lam uStar ε u)
        (Ioi (0 : ℝ)) :=
      integrableOn_mul_gaussKernel_Ioi hlam hε
        ((hQ0_m.mul hZ0_m |>.add ((hQ1_m.mul hZ0_m |>.add (hQ0_m.mul hZ1_m)).const_mul ε)).add
          ((hQ1_m.mul hZ1_m).const_mul (ε ^ 2)))
        ((hQ0_p.mul hZ0_p |>.add ((hQ1_p.mul hZ0_p |>.add (hQ0_p.mul hZ1_p)).const_mul ε)).add
          ((hQ1_p.mul hZ1_p).const_mul (ε ^ 2)))
    have hi1 : IntegrableOn (fun u ↦ (Q_rem ε u * Z0 u) * gaussKernel lam uStar ε u)
        (Ioi (0 : ℝ)) := integrableOn_mul_gaussKernel_Ioi hlam hε (hQrm.mul hZ0_m) (hQrp.mul hZ0_p)
    have hi2 : IntegrableOn
        (fun u ↦ (Q0 u * (Z ε u - (Z0 u + ε * Z1 u))) * gaussKernel lam uStar ε u)
        (Ioi (0 : ℝ)) := integrableOn_mul_gaussKernel_Ioi hlam hε (hQ0_m.mul hZrm) (hQ0_p.mul hZrp)
    have hi3 : IntegrableOn
        (fun u ↦ (Q_rem ε u * (ε * Z1 u + (Z ε u - (Z0 u + ε * Z1 u)))) *
          gaussKernel lam uStar ε u) (Ioi (0 : ℝ)) :=
      integrableOn_mul_gaussKernel_Ioi hlam hε (hQrm.mul ((hZ1_m.const_mul ε).add hZrm))
        (hQrp.mul hZ1rp)
    have hi4 : IntegrableOn
        (fun u ↦ (ε * Q1 u * (Z ε u - (Z0 u + ε * Z1 u))) * gaussKernel lam uStar ε u)
        (Ioi (0 : ℝ)) :=
      integrableOn_mul_gaussKernel_Ioi hlam hε ((hQ1_m.const_mul ε).mul hZrm)
        ((hQ1_p.const_mul ε).mul hZrp)
    have hsum_int : (∫ u in Ioi (0 : ℝ), (Q ε u * Z ε u) * gaussKernel lam uStar ε u) =
        (∫ u in Ioi (0 : ℝ), (β₀ u + ε * β₁ u + ε ^ 2 * β₂ u) * gaussKernel lam uStar ε u) +
        (∫ u in Ioi (0 : ℝ), (Q_rem ε u * Z0 u) * gaussKernel lam uStar ε u) +
        (∫ u in Ioi (0 : ℝ), (Q0 u * (Z ε u - (Z0 u + ε * Z1 u))) * gaussKernel lam uStar ε u) +
        (∫ u in Ioi (0 : ℝ), (Q_rem ε u * (ε * Z1 u + (Z ε u - (Z0 u + ε * Z1 u)))) *
          gaussKernel lam uStar ε u) +
        (∫ u in Ioi (0 : ℝ), (ε * Q1 u * (Z ε u - (Z0 u + ε * Z1 u))) *
          gaussKernel lam uStar ε u) := by
      have hsub_eq : ∀ u, (Q ε u * Z ε u) * gaussKernel lam uStar ε u =
          (((((β₀ u + ε * β₁ u + ε ^ 2 * β₂ u) * gaussKernel lam uStar ε u) +
              (Q_rem ε u * Z0 u) * gaussKernel lam uStar ε u) +
            (Q0 u * (Z ε u - (Z0 u + ε * Z1 u))) * gaussKernel lam uStar ε u) +
          (Q_rem ε u * (ε * Z1 u + (Z ε u - (Z0 u + ε * Z1 u)))) *
            gaussKernel lam uStar ε u) +
          (ε * Q1 u * (Z ε u - (Z0 u + ε * Z1 u))) * gaussKernel lam uStar ε u := fun u ↦ by
        have hQ_dec : Q ε u = Q0 u + ε * Q1 u + Q_rem ε u := by
          dsimp only [Q, Q0, Q1, Q_rem]
          rw [antiderivFrom_def, antiderivFrom_def, antiderivFrom_def]
          have hiq : IntervalIntegrable (q ε) volume uStar u := hqε.intervalIntegrable uStar u
          have hiq0 : IntervalIntegrable q0 volume uStar u := hq0_cont.intervalIntegrable uStar u
          have hiq1 : IntervalIntegrable q1 volume uStar u := hq1_cont.intervalIntegrable uStar u
          rw [intervalIntegral.integral_sub hiq (hiq0.add (hiq1.const_mul ε)),
            intervalIntegral.integral_add hiq0 (hiq1.const_mul ε),
            intervalIntegral.integral_const_mul]; ring
        rw [hQ_dec, show Z ε u = Z0 u + ε * Z1 u + (Z ε u - (Z0 u + ε * Z1 u)) by ring]
        dsimp only [β₀, β₁, β₂]; ring
      have ha4 := integral_add (((hi0.add hi1).add hi2).add hi3) hi4
      have ha3 := integral_add ((hi0.add hi1).add hi2) hi3
      have ha2 := integral_add (hi0.add hi1) hi2
      have ha1 := integral_add hi0 hi1
      dsimp only [Pi.add_apply] at ha4 ha3 ha2 ha1
      exact (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hsub_eq u).trans
        (by rw [ha4, ha3, ha2, ha1])
    rw [hsum_int]; ring
  have hPC := (isBigO_id_mul_of_sub hrBar_bigO
    (laplace_Ioi_rpow_neg_three_halves_family (ϕ := Z) (ϕ₀ := Z0) (ϕ₁ := Z1) hlam huStar
      (hZ0_cd.of_le (by norm_num)) (hZ1_cd.of_le (by norm_num)) hZ_m hZ0_m hZ1_m
      hZ0_p hZ1_p hZ_rem (by simp [Z0]))).const_mul_left (Real.sqrt (lam / (2 * Real.pi)))
  have hrBar_rpow : rBar =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (-1 : ℝ)) :=
    (isBigO_rpow_zero_mul (isBigO_refl (fun ε : ℝ ↦ ε ^ (-1 : ℝ)) _)
      (isBigO_rpow_zero_of_sub_id hrBar_bigO)).congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          rw [rpow_neg_one, inv_mul_cancel_left₀ hε.ne']) EventuallyEq.rfl
  have hq_ord := hq_rem.twoTerm_order_zero (by norm_num) hq0_poly hq1_poly
  have hW_ord := hW_rem.twoTerm_order_zero (by norm_num) hW0_poly hW1_poly
  have hQ_ord : IsPolyBoundedOrderOnIoi Q uStar 0 :=
    (isPolyBoundedOrderOnIoi_intervalIntegral huStar hq_cont hq_ord).congr
      (Eventually.of_forall fun ε u _ ↦ (antiderivFrom_def uStar (q ε) u).symm)
  have hbdy : (fun ε ↦ -wkbjEta20 rhoStar lam uStar ε gp gpp (c20 ε) (rBar ε) (q ε) 0 *
      W ε 0) =O[𝓝[>] (0 : ℝ)] id := by
    have hW_0 := isBigO_rpow_zero_eval_c1 hW_c1 hW_ord
    have hQ_0 : (fun ε ↦ Q ε 0) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ (0 : ℝ)) :=
      isBigO_rpow_eval_zero_of_cont (uStar := uStar)
        (hq_cont.mono fun _ h ↦ (continuous_antiderivFrom uStar h).continuousAt.continuousWithinAt)
        hQ_ord
    have hK0 := isExpSmall_gaussKernel_at_zero hlam huStar
    have ht1 := isExpSmall_mul_isBigO_rpow_left
      ((isBigO_rpow_zero_mul ((hc20_0.const_mul_left gp).add (isBigO_rpow_zero_const (gpp / 4)))
        hW_0).const_mul_left (-(rhoStar * Real.sqrt (lam / (2 * Real.pi)) * (0 - uStar))))
      (hK0.mul_rpow (-(3 / 2 : ℝ)))
    have ht2 := isExpSmall_mul_isBigO_rpow_left
      ((isBigO_rpow_zero_mul hQ_0 hW_0).const_mul_left (-(gp / 2))) (hK0.mul_rpow (-(5 / 2 : ℝ)))
    have ht3 := isExpSmall_mul_isBigO_rpow_left
      ((isBigO_rpow_zero_mul hrBar_rpow hW_0).const_mul_left (-Real.sqrt (lam / (2 * Real.pi))))
      (hK0.mul_rpow (-(1 / 2 : ℝ)))
    refine ((ht1.add ht2).add ht3).isBigO_id.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hs3 := sqrt_lam_div_two_pi_eps_pow' hlam hε 3
    have hs1 := sqrt_lam_div_two_pi_eps_pow' hlam hε 1
    simp only [Nat.cast_ofNat, pow_one, Nat.cast_one] at hs3 hs1
    dsimp only [Q]; rw [wkbjEta20_def, eta20Amp_def, hs3, hs1]; ring
  have hval : -(((c20_0 * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi)) *
        (Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 α₀ uStar / 2) +
          Real.sqrt (2 * Real.pi / lam) * α₁ uStar)) +
      (gp / 2) * (Real.sqrt (2 * Real.pi / lam ^ 5) * (iteratedDeriv 4 β₀ uStar / 8) +
        Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 β₁ uStar / 2) +
        Real.sqrt (2 * Real.pi / lam) * β₂ uStar) +
      Real.sqrt (lam / (2 * Real.pi)) *
        ((-(gp / 4) * deriv q0 uStar * Real.sqrt (2 * Real.pi / lam ^ 3)) *
          (Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 Z0 uStar / 2) +
            Real.sqrt (2 * Real.pi / lam) * Z1 uStar))) =
      ampInt4Lead D0Jet k lam alpha0 uStar rhoStar gp gpp c20_0 := by
    have hs5 : 0 < Real.sqrt (2 * Real.pi / lam ^ 5) := Real.sqrt_pos.mpr (by positivity)
    rw [hα₀_2, show α₁ uStar = 0 by simp [α₁], hβ₀_4, hβ₁_2,
      show β₂ uStar = 0 by simp [β₂, hQ1_0], hq0_1, hZ0_2, show Z1 uStar = 0 by simp [Z1],
      ampInt4Lead_def, sqrt_lam_div_two_pi_eq_inv hlam, sqrt_two_pi_div_lam_three_eq hlam]
    field_simp [hlam.ne', hs5.ne']; ring
  refine (hbdy.sub ((hPA.add hPB).add hPC)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, hq_cont, hW_c1, hq_ord.eventually_isPolyBoundedOnIoi,
    hW_ord.eventually_isPolyBoundedOnIoi,
    (hW'_rem.twoTerm_order_zero (by norm_num) hW0'_poly hW1'_poly).eventually_isPolyBoundedOnIoi]
    with ε (hε : 0 < ε) hqε_cont hWc hqε_p hWp hW'p
  obtain ⟨hW_hd, hW_me, hW'_me⟩ := reg_of_contDiffAt_one hWc
  let η20ε := wkbjEta20 rhoStar lam uStar ε gp gpp (c20 ε) (rBar ε) (q ε)
  let A20 := eta20Amp rhoStar lam uStar ε gp gpp (c20 ε) (rBar ε) (q ε)
  let cA1 := (c20 ε * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi * ε ^ 3))
  let cA2 := ε ^ (-(5 / 2 : ℝ)) * (gp / 2)
  have hA20_eq : A20 = fun u ↦ cA1 * (u - uStar) + cA2 * Q ε u +
      rBar ε * Real.sqrt (lam / (2 * Real.pi * ε)) :=
    funext (eta20Amp_def rhoStar lam uStar ε gp gpp (c20 ε) (rBar ε) (q ε))
  have hQε_p : IsPolyBoundedOnIoi (Q ε) uStar :=
    isPolyBoundedOnIoi_antiderivFrom uStar hqε_cont hqε_p
  have hQε_m : AEStronglyMeasurable (Q ε) (volume.restrict (Ioi (0 : ℝ))) :=
    (continuous_antiderivFrom uStar hqε_cont).aestronglyMeasurable
  have hZε_p : IsPolyBoundedOnIoi (Z ε) uStar := hW'p.sub (IsPolyBoundedOnIoi.const _ uStar)
  have hZε_m : AEStronglyMeasurable (Z ε) (volume.restrict (Ioi (0 : ℝ))) :=
    hW'_me.sub aestronglyMeasurable_const
  have hibp : ampInt4 η20ε (W ε) =
      -η20ε 0 * W ε 0 - ∫ u in Ioi (0 : ℝ), η20ε u * deriv (W ε) u := by
    rw [ampInt4_def, show η20ε = fun v ↦ A20 v * gaussKernel lam uStar ε v from
      funext (wkbjEta20_def rhoStar lam uStar ε gp gpp (c20 ε) (rBar ε) (q ε))]
    have hA20_d : ∀ u ≥ 0, HasDerivAt A20 (cA1 + cA2 * q ε u) u := fun u _ ↦ by
      rw [hA20_eq]
      exact ((((hasDerivAt_id' u).sub_const uStar).const_mul cA1).fun_add
        ((hasDerivAt_antiderivFrom uStar hqε_cont u).const_mul cA2)).add_const _ |>.congr_deriv
        (by ring)
    have hA20_m : AEStronglyMeasurable A20 (volume.restrict (Ioi (0 : ℝ))) := by
      rw [hA20_eq]
      exact (((continuous_const.mul (continuous_id.sub continuous_const)).add
        (continuous_const.mul (continuous_antiderivFrom uStar hqε_cont))).add
        continuous_const).aestronglyMeasurable
    have hA20'_m : AEStronglyMeasurable (fun u ↦ cA1 + cA2 * q ε u)
        (volume.restrict (Ioi (0 : ℝ))) :=
      aestronglyMeasurable_const.add (hqε_cont.aestronglyMeasurable.const_mul cA2)
    have hA20_p : IsPolyBoundedOnIoi A20 uStar := by
      rw [hA20_eq]
      exact ((hsub_p.const_mul _).add (hQε_p.const_mul _)).add (IsPolyBoundedOnIoi.const _ uStar)
    have hA20'_p : IsPolyBoundedOnIoi (fun u ↦ cA1 + cA2 * q ε u) uStar :=
      (IsPolyBoundedOnIoi.const cA1 uStar).add (hqε_p.const_mul cA2)
    refine ibp_mul_gaussKernel hlam hε hA20_d hW_hd hA20_m hA20'_m hW_me hW'_me hA20_p hA20'_p
      hWp hW'p
  have hshift : (∫ u in Ioi (0 : ℝ), η20ε u * deriv (W ε) u) =
      ∫ u in Ioi (0 : ℝ), Z ε u * η20ε u := by
    let cW := deriv W0 uStar + ε * deriv W1 uStar
    have hη20_int :=
      integrableOn_wkbjEta20_Ioi rhoStar gp gpp (c20 ε) (rBar ε) hlam hε hqε_cont hqε_p
    have hintZ := integrableOn_mul_wkbjEta20_Ioi rhoStar gp gpp (c20 ε) (rBar ε) hlam hε hZε_m hZε_p
      hqε_cont hqε_p
    rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ show
        η20ε u * deriv (W ε) u = Z ε u * η20ε u + cW * η20ε u by dsimp only [Z, cW]; ring,
      integral_add hintZ (hη20_int.const_mul cW), integral_const_mul,
      integral_wkbjEta20_exactRBar_eq_zero rhoStar gp gpp (c20 ε) hlam hε hqε_cont hqε_p,
      mul_zero, add_zero]
  have hs3 := sqrt_lam_div_two_pi_eps_pow' hlam hε 3
  have hs1 := sqrt_lam_div_two_pi_eps_pow' hlam hε 1
  simp only [Nat.cast_ofNat, pow_one, Nat.cast_one] at hs3 hs1
  have hrpow1 : ε * ε ^ (-(3 / 2 : ℝ)) = ε ^ (-(1 / 2 : ℝ)) := by
    nth_rw 1 [← rpow_one ε]; rw [← rpow_add hε]; norm_num
  let kA := (c20 ε * gp + gpp / 4) * rhoStar * Real.sqrt (lam / (2 * Real.pi)) * ε ^ (-(3 / 2 : ℝ))
  let kB := (gp / 2) * ε ^ (-(5 / 2 : ℝ))
  let kC := Real.sqrt (lam / (2 * Real.pi)) * (ε * rBar ε) * ε ^ (-(3 / 2 : ℝ))
  have hsplit3 : (∫ u in Ioi (0 : ℝ), Z ε u * η20ε u) =
      kA * (∫ u in Ioi (0 : ℝ), α ε u * gaussKernel lam uStar ε u) +
      kB * (∫ u in Ioi (0 : ℝ), (Q ε u * Z ε u) * gaussKernel lam uStar ε u) +
      kC * ∫ u in Ioi (0 : ℝ), Z ε u * gaussKernel lam uStar ε u := by
    rw [integral_gaussKernel_lin3 (α ε) (fun u ↦ Q ε u * Z ε u) (Z ε) kA kB kC hlam hε
      (hsub_m.mul hZε_m) (hQε_m.mul hZε_m) hZε_m (hsub_p.mul hZε_p) (hQε_p.mul hZε_p) hZε_p]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [η20ε, α, Q, kA, kB, kC]; rw [wkbjEta20_def, eta20Amp_def, hs3, hs1]
    linear_combination -(rBar ε * Real.sqrt (lam / (2 * Real.pi)) * Z ε u *
      gaussKernel lam uStar ε u) * hrpow1
  change (-η20ε 0 * W ε 0) - ((_ + _) + _) = ampInt4 η20ε (W ε) - _
  rw [hibp, hshift, hsplit3, ← hval]; dsimp only [kA, kB, kC, rBar]; ring

/-- Rigorous $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $I_4$ for `wkbjEta20`
with zero-mass constant `exactRBar` and
$c_{20}(\varepsilon) = c_{20,0} + \mathcal{O}(\varepsilon)$. -/
theorem ampInt4_isBigO {D0Jet : ℕ → ℝ} {q0 q1 W0 W1 c20 : ℝ → ℝ}
    {k lam alpha0 uStar rhoStar gp gpp c20_0 : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hc20 : (fun ε ↦ c20 ε - c20_0) =O[𝓝[>] (0 : ℝ)] id)
    (hq0_cont : Continuous q0) (hq1_cont : Continuous q1)
    (hW0_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 W0 u) (hW1_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 W1 u)
    (hq0_poly : IsPolyBoundedOnIoi q0 uStar) (hq1_poly : IsPolyBoundedOnIoi q1 uStar)
    (hW0_poly : IsPolyBoundedOnIoi W0 uStar) (hW0'_poly : IsPolyBoundedOnIoi (deriv W0) uStar)
    (hW1_poly : IsPolyBoundedOnIoi W1 uStar) (hW1'_poly : IsPolyBoundedOnIoi (deriv W1) uStar)
    (hq0_cd : ContDiffAt ℝ 5 q0 uStar) (hq1_cd : ContDiffAt ℝ 3 q1 uStar)
    (hW0_cd : ContDiffAt ℝ 7 W0 uStar) (hW1_cd : ContDiffAt ℝ 5 W1 uStar)
    (hq0_0 : q0 uStar = 0) (hq0_1 : deriv q0 uStar = qCoeff D0Jet k lam rhoStar gp 0 1)
    (hq0_2 : iteratedDeriv 2 q0 uStar = 2 * qCoeff D0Jet k lam rhoStar gp 0 2)
    (hq1_0 : q1 uStar = qCoeff D0Jet k lam rhoStar gp 1 0)
    (hW0_2 : iteratedDeriv 2 W0 uStar = 2 * wCoeff D0Jet k lam alpha0 uStar 0 2)
    (hW0_3 : iteratedDeriv 3 W0 uStar = 6 * wCoeff D0Jet k lam alpha0 uStar 0 3) :
    (fun ε ↦ ampInt4 (wkbjEta20 rhoStar lam uStar ε gp gpp (c20 ε)
          (exactRBar rhoStar lam uStar ε gp gpp (c20 ε) (fun u ↦ q0 u + ε * q1 u))
          (fun u ↦ q0 u + ε * q1 u)) (fun u ↦ W0 u + ε * W1 u) -
      ampInt4Lead D0Jet k lam alpha0 uStar rhoStar gp gpp c20_0) =O[𝓝[>] (0 : ℝ)] id :=
  ampInt4_family_isBigO (q := fun ε u ↦ q0 u + ε * q1 u) (W := fun ε u ↦ W0 u + ε * W1 u)
    hlam huStar hc20 (Eventually.of_forall fun ε ↦ hq0_cont.add (hq1_cont.const_mul ε))
    hq0_cont hq1_cont (c1_add_mul hW0_c1 hW1_c1) hW0_c1 hW1_c1
    hq0_poly hq1_poly hW0_poly hW0'_poly hW1_poly hW1'_poly
    (rem_sub_self _ uStar 2) (rem_sub_self _ uStar 0) (deriv_twoTerm_rem uStar 2 hW0_c1 hW1_c1)
    hq0_cd hq1_cd hW0_cd hW1_cd hq0_0 hq0_1 hq0_2 hq1_0 hW0_2 hW0_3

/-- Family-level $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $I_5$ for arbitrary
$\varepsilon$-dependent three-term WKBJ families $s(\varepsilon, u)$ and $W(\varepsilon, u)$. -/
theorem ampInt5_family_isBigO {D0Jet : ℕ → ℝ} {s W : ℝ → ℝ → ℝ} {s0 s1 s2 W0 W1 W2 : ℝ → ℝ}
    {k lam alpha0 uStar rhoStar gp gpp c22 : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hD0 : 0 < D0Jet 0) (hk : k ≠ 0)
    (hs_c1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ≥ 0, ContDiffAt ℝ 1 (s ε) u)
    (hW_c1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ≥ 0, ContDiffAt ℝ 1 (W ε) u)
    (hs'_ord : IsPolyBoundedOrderOnIoi (fun ε u ↦ deriv (s ε) u) uStar 0)
    (hW0_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 W0 u) (hW1_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 W1 u)
    (hW2_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 W2 u)
    (hs0_meas : AEStronglyMeasurable s0 (volume.restrict (Ioi (0 : ℝ))))
    (hs1_meas : AEStronglyMeasurable s1 (volume.restrict (Ioi (0 : ℝ))))
    (hs2_meas : AEStronglyMeasurable s2 (volume.restrict (Ioi (0 : ℝ))))
    (hs0_poly : IsPolyBoundedOnIoi s0 uStar) (hs1_poly : IsPolyBoundedOnIoi s1 uStar)
    (hs2_poly : IsPolyBoundedOnIoi s2 uStar)
    (hW0_poly : IsPolyBoundedOnIoi W0 uStar) (hW0'_poly : IsPolyBoundedOnIoi (deriv W0) uStar)
    (hW1_poly : IsPolyBoundedOnIoi W1 uStar) (hW1'_poly : IsPolyBoundedOnIoi (deriv W1) uStar)
    (hW2_poly : IsPolyBoundedOnIoi W2 uStar) (hW2'_poly : IsPolyBoundedOnIoi (deriv W2) uStar)
    (hs_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ s ε u - (s0 u + ε * s1 u + ε ^ 2 * s2 u))
      uStar 3)
    (hW_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ W ε u - (W0 u + ε * W1 u + ε ^ 2 * W2 u))
      uStar 0)
    (hW'_rem : IsPolyBoundedOrderOnIoi
      (fun ε u ↦ deriv (W ε) u - (deriv W0 u + ε * deriv W1 u + ε ^ 2 * deriv W2 u)) uStar 3)
    (hs0_cd : ContDiffAt ℝ 6 s0 uStar) (hs1_cd : ContDiffAt ℝ 4 s1 uStar)
    (hs2_cd : ContDiffAt ℝ 2 s2 uStar) (hW0_cd : ContDiffAt ℝ 7 W0 uStar)
    (hW1_cd : ContDiffAt ℝ 5 W1 uStar) (hW2_cd : ContDiffAt ℝ 3 W2 uStar)
    (hs0_0 : s0 uStar = 0) (hs0_1 : deriv s0 uStar = 0)
    (hs0_2 : iteratedDeriv 2 s0 uStar = 2 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 2)
    (hs0_3 : iteratedDeriv 3 s0 uStar = 6 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 3)
    (hs0_4 : iteratedDeriv 4 s0 uStar = 24 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 4)
    (hs1_0 : s1 uStar = sCoeff D0Jet k lam rhoStar gp gpp c22 1 0)
    (hs1_1 : deriv s1 uStar = sCoeff D0Jet k lam rhoStar gp gpp c22 1 1)
    (hs1_2 : iteratedDeriv 2 s1 uStar = 2 * sCoeff D0Jet k lam rhoStar gp gpp c22 1 2)
    (hs2_0 : s2 uStar = sCoeff D0Jet k lam rhoStar gp gpp c22 2 0)
    (hW0_1 : deriv W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 1)
    (hW0_2 : iteratedDeriv 2 W0 uStar = 2 * wCoeff D0Jet k lam alpha0 uStar 0 2)
    (hW0_3 : iteratedDeriv 3 W0 uStar = 6 * wCoeff D0Jet k lam alpha0 uStar 0 3) :
    (fun ε ↦ ampInt5 (wkbjEta22 lam uStar ε (s ε)) (W ε) -
      ampInt5Lead D0Jet k lam alpha0 uStar rhoStar gp gpp c22) =O[𝓝[>] (0 : ℝ)] id := by
  have hs_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (s ε) (volume.restrict (Ioi (0 : ℝ))) :=
    hs_c1.mono fun _ h ↦ (reg_of_contDiffAt_one h).2.1
  have hW'_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun u ↦ deriv (W ε) u) (volume.restrict (Ioi (0 : ℝ))) :=
    hW_c1.mono fun _ h ↦ (reg_of_contDiffAt_one h).2.2
  obtain ⟨_, _, hW0'_m⟩ := reg_of_contDiffAt_one hW0_c1
  obtain ⟨_, _, hW1'_m⟩ := reg_of_contDiffAt_one hW1_c1
  obtain ⟨_, _, hW2'_m⟩ := reg_of_contDiffAt_one hW2_c1
  have hden_s : 0 < 4 * D0Jet 0 * k ^ 2 + 2 * lam := by have := sq_pos_of_ne_zero hk; positivity
  have hW0'_cd : ContDiffAt ℝ 6 (deriv W0) uStar := contDiffAt_deriv_of_succ hW0_cd
  have hW1'_cd : ContDiffAt ℝ 4 (deriv W1) uStar := contDiffAt_deriv_of_succ hW1_cd
  have hW2'_cd : ContDiffAt ℝ 2 (deriv W2) uStar := contDiffAt_deriv_of_succ hW2_cd
  let c₀ : ℝ := sCoeff D0Jet k lam rhoStar gp gpp c22 0 2 * wCoeff D0Jet k lam alpha0 uStar 0 1
  let c₁ : ℝ := sCoeff D0Jet k lam rhoStar gp gpp c22 1 0 * wCoeff D0Jet k lam alpha0 uStar 0 1
  let ϕ : ℝ → ℝ → ℝ := fun ε u ↦ s ε u * deriv (W ε) u - (c₀ * (u - uStar) ^ 2 + ε * c₁)
  let ψ₀ : ℝ → ℝ := fun u ↦ s0 u * deriv W0 u - c₀ * (u - uStar) ^ 2
  let ψ₁ : ℝ → ℝ := fun u ↦ s1 u * deriv W0 u + s0 u * deriv W1 u - c₁
  let ϕ₂ : ℝ → ℝ := fun u ↦ s2 u * deriv W0 u + s1 u * deriv W1 u + s0 u * deriv W2 u
  have hsq_m : AEStronglyMeasurable (fun u ↦ (u - uStar) ^ 2) (volume.restrict (Ioi (0 : ℝ))) :=
    ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable
  have hsq_p := IsPolyBoundedOnIoi.sub_pow 2 uStar
  have hsq_cd : ∀ n : ℕ, ContDiffAt ℝ n (fun u : ℝ ↦ c₀ * (u - uStar) ^ 2) uStar := fun n ↦
    contDiffAt_const.mul ((contDiffAt_sub_const_fun uStar n).pow 2)
  have hϕ_m : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (ϕ ε) (volume.restrict (Ioi (0 : ℝ))) :=
    by filter_upwards [hs_m, hW'_m] with ε hsm hW'm
       exact (hsm.mul hW'm).sub ((hsq_m.const_mul c₀).add aestronglyMeasurable_const)
  have hdW0_1 : deriv (deriv W0) uStar = 2 * wCoeff D0Jet k lam alpha0 uStar 0 2 := by
    rw [deriv_deriv_eq_iteratedDeriv_two, hW0_2]
  have hdW0_2 : iteratedDeriv 2 (deriv W0) uStar = 6 * wCoeff D0Jet k lam alpha0 uStar 0 3 := by
    rw [← iteratedDeriv_succ', hW0_3]
  obtain ⟨hsq2, hsq4⟩ := iteratedDeriv_sub_sq uStar
  have hψ₀_2 : iteratedDeriv 2 ψ₀ uStar = 0 := by
    change iteratedDeriv 2 (fun u ↦ s0 u * deriv W0 u - c₀ * (u - uStar) ^ 2) uStar = 0
    rw [iteratedDeriv_fun_sub ((hs0_cd.mul hW0'_cd).of_le (by norm_num)) (hsq_cd 2),
      iteratedDeriv_two_mul (hs0_cd.of_le (by norm_num)) (hW0'_cd.of_le (by norm_num)),
      iteratedDeriv_const_mul_field c₀ (fun u ↦ (u - uStar) ^ 2), hsq2, hs0_0, hs0_1, hs0_2, hW0_1]
    dsimp only [c₀]; ring
  have hψ₀_4 : iteratedDeriv 4 ψ₀ uStar =
      24 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 4 * wCoeff D0Jet k lam alpha0 uStar 0 1 +
        48 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 3 * wCoeff D0Jet k lam alpha0 uStar 0 2 +
        72 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 2 * wCoeff D0Jet k lam alpha0 uStar 0 3 := by
    change iteratedDeriv 4 (fun u ↦ s0 u * deriv W0 u - c₀ * (u - uStar) ^ 2) uStar = _
    rw [iteratedDeriv_fun_sub ((hs0_cd.mul hW0'_cd).of_le (by norm_num)) (hsq_cd 4),
      iteratedDeriv_four_mul (hs0_cd.of_le (by norm_num)) (hW0'_cd.of_le (by norm_num)),
      iteratedDeriv_const_mul_field c₀ (fun u ↦ (u - uStar) ^ 2), hsq4,
      hs0_0, hs0_1, hs0_2, hs0_3, hs0_4, hW0_1, hdW0_1, hdW0_2]; ring
  have hψ₁_2 : iteratedDeriv 2 ψ₁ uStar =
      2 * sCoeff D0Jet k lam rhoStar gp gpp c22 1 2 * wCoeff D0Jet k lam alpha0 uStar 0 1 +
        4 * sCoeff D0Jet k lam rhoStar gp gpp c22 1 1 * wCoeff D0Jet k lam alpha0 uStar 0 2 +
        6 * sCoeff D0Jet k lam rhoStar gp gpp c22 1 0 * wCoeff D0Jet k lam alpha0 uStar 0 3 +
        2 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 2 * deriv W1 uStar := by
    have h1a := (hs1_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).mul
      (hW0'_cd.of_le (by norm_num))
    have h1b := (hs0_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 6)).mul
      (hW1'_cd.of_le (by norm_num))
    change iteratedDeriv 2 (fun u ↦ (s1 u * deriv W0 u + s0 u * deriv W1 u) - c₁) uStar = _
    rw [iteratedDeriv_fun_sub (h1a.add h1b) contDiffAt_const, iteratedDeriv_const,
      ite_eq_right_iff.mpr (by intro h; cases h), sub_zero, iteratedDeriv_fun_add h1a h1b,
      iteratedDeriv_two_mul (hs1_cd.of_le (by norm_num)) (hW0'_cd.of_le (by norm_num)),
      iteratedDeriv_two_mul (hs0_cd.of_le (by norm_num)) (hW1'_cd.of_le (by norm_num)),
      hs1_0, hs1_1, hs1_2, hs0_0, hs0_1, hs0_2, hW0_1, hdW0_1, hdW0_2]; ring
  have hϕ_rem : IsPolyBoundedOrderOnIoi (fun ε u ↦ ϕ ε u - (ψ₀ u + ε * ψ₁ u + ε ^ 2 * ϕ₂ u))
      uStar 3 :=
    (IsPolyBoundedOrderOnIoi.threeTerm_mul_threeTerm hs0_poly hs1_poly hs2_poly hW0'_poly hW1'_poly
      hW2'_poly hs_rem hW'_rem).congr (Eventually.of_forall fun _ _ _ ↦ by
        dsimp only [ϕ, ψ₀, ψ₁, ϕ₂]; ring)
  have hlap := (laplace_Ioi_rpow_neg_five_halves_family (ϕ := ϕ) (ϕ₀ := ψ₀) (ϕ₁ := ψ₁) (ϕ₂ := ϕ₂)
    hlam huStar ((hs0_cd.mul hW0'_cd).sub (hsq_cd 6))
    (((hs1_cd.mul (hW0'_cd.of_le (by norm_num))).add
      ((hs0_cd.of_le (by norm_num)).mul hW1'_cd)).sub contDiffAt_const)
    (((hs2_cd.mul (hW0'_cd.of_le (by norm_num))).add
      ((hs1_cd.of_le (by norm_num)).mul (hW1'_cd.of_le (by norm_num)))).add
      ((hs0_cd.of_le (by norm_num)).mul hW2'_cd))
    hϕ_m ((hs0_meas.mul hW0'_m).sub (hsq_m.const_mul c₀))
    (((hs1_meas.mul hW0'_m).add (hs0_meas.mul hW1'_m)).sub aestronglyMeasurable_const)
    (((hs2_meas.mul hW0'_m).add (hs1_meas.mul hW1'_m)).add (hs0_meas.mul hW2'_m))
    ((hs0_poly.mul hW0'_poly).sub (hsq_p.const_mul c₀))
    (((hs1_poly.mul hW0'_poly).add
      (hs0_poly.mul hW1'_poly)).sub (IsPolyBoundedOnIoi.const c₁ uStar))
    (((hs2_poly.mul hW0'_poly).add (hs1_poly.mul hW1'_poly)).add (hs0_poly.mul hW2'_poly))
    hϕ_rem (by simp [ψ₀, hs0_0]) hψ₀_2 (by simp [ψ₁, c₁, hs0_0, hs1_0, hW0_1])).neg_left
  have hs_canc := lam_mul_sCoeff_one_zero_add_zero_two (D0Jet := D0Jet) (k := k) (lam := lam)
    (rhoStar := rhoStar) (gp := gp) (gpp := gpp) (c22 := c22) hD0.ne' hk hden_s.ne'
  have hcancel_exp : IsExpSmall (fun ε ↦ -(ε ^ (-(5 / 2 : ℝ)) *
      ∫ u in Ioi (0 : ℝ), (c₀ * (u - uStar) ^ 2 + ε * c₁) * gaussKernel lam uStar ε u)) := by
    refine ((((isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel hlam huStar 2).mul_rpow
      (-(5 / 2 : ℝ))).const_mul c₀).add
      (((isExpSmall_integral_Ioi_sub_integral_sub_pow_gaussKernel hlam huStar 0).mul_rpow
      (-(3 / 2 : ℝ))).const_mul c₁)).neg.congr ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hi2 := (integrable_sub_pow_gaussKernel hlam hε uStar 2).integrableOn (s := Ioi (0 : ℝ))
    have hi0 := (integrable_sub_pow_gaussKernel hlam hε uStar 0).integrableOn (s := Ioi (0 : ℝ))
    have hsplit_c : (∫ u in Ioi (0 : ℝ),
        (c₀ * (u - uStar) ^ 2 + ε * c₁) * gaussKernel lam uStar ε u) =
        c₀ * (∫ u in Ioi (0 : ℝ), (u - uStar) ^ 2 * gaussKernel lam uStar ε u) +
          (ε * c₁) * ∫ u in Ioi (0 : ℝ), (u - uStar) ^ 0 * gaussKernel lam uStar ε u := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hi2.const_mul c₀) (hi0.const_mul (ε * c₁))]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [pow_zero]; ring
    have hrp1 : ε * ε ^ (1 / 2 : ℝ) = ε ^ (3 / 2 : ℝ) := by
      nth_rw 1 [← rpow_one ε]; rw [← rpow_add hε]; norm_num
    have hrp2 : ε ^ (-(5 / 2 : ℝ)) * ε = ε ^ (-(3 / 2 : ℝ)) := by
      nth_rw 2 [← rpow_one ε]; rw [← rpow_add hε]; norm_num
    rw [hsplit_c, integral_sub_sq_gaussKernel hlam hε uStar, integral_pow_zero_gaussKernel hlam hε]
    dsimp only [c₀, c₁]
    linear_combination c₁ * ((∫ u in Ioi (0 : ℝ), (u - uStar) ^ 0 * gaussKernel lam uStar ε u) -
        Real.sqrt (2 * Real.pi / lam ^ 3) * lam * ε ^ (1 / 2 : ℝ)) * hrp2 +
      ε ^ (-(5 / 2 : ℝ)) * c₁ * Real.sqrt (2 * Real.pi / lam ^ 3) * lam * hrp1 +
      ε ^ (-(5 / 2 : ℝ)) * Real.sqrt (2 * Real.pi / lam ^ 3) * ε ^ (3 / 2 : ℝ) *
        wCoeff D0Jet k lam alpha0 uStar 0 1 * hs_canc
  have hs_ord := hs_rem.threeTerm_order_zero (by norm_num) hs0_poly hs1_poly hs2_poly
  have hW_ord := hW_rem.threeTerm_order_zero (by norm_num) hW0_poly hW1_poly hW2_poly
  have hW'_ord := hW'_rem.threeTerm_order_zero (by norm_num) hW0'_poly hW1'_poly hW2'_poly
  have hbdy := (isExpSmall_mul_isBigO_rpow_left
    (isBigO_rpow_zero_mul (isBigO_rpow_zero_eval_c1 hs_c1 hs_ord)
      (isBigO_rpow_zero_eval_c1 hW_c1 hW_ord)).neg_left
    ((isExpSmall_gaussKernel_at_zero hlam huStar).mul_rpow (-(5 / 2 : ℝ)))).isBigO_id
  have hval : -(Real.sqrt (2 * Real.pi / lam ^ 5) * (iteratedDeriv 4 ψ₀ uStar / 8) +
      Real.sqrt (2 * Real.pi / lam ^ 3) * (iteratedDeriv 2 ψ₁ uStar / 2) +
      Real.sqrt (2 * Real.pi / lam) * ϕ₂ uStar) =
      ampInt5Lead D0Jet k lam alpha0 uStar rhoStar gp gpp c22 := by
    dsimp only [ϕ₂]; rw [hψ₀_4, hψ₁_2, hs0_0, hs1_0, hs2_0, hW0_1, ampInt5Lead_def,
      sqrt_two_pi_div_lam_eq' hlam, sqrt_two_pi_div_lam_three_eq hlam]
    field_simp [hlam.ne']; linear_combination -16 * lam * deriv W1 uStar * hs_canc
  refine (hbdy.add (hlap.add hcancel_exp.isBigO_id)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin, hs_c1, hW_c1, hs_ord.eventually_isPolyBoundedOnIoi,
    hs'_ord.eventually_isPolyBoundedOnIoi, hW_ord.eventually_isPolyBoundedOnIoi,
    hW'_ord.eventually_isPolyBoundedOnIoi] with ε (hε : 0 < ε) hsc hWc hsp hs'p hWp hW'p
  obtain ⟨hs_hd, hs_me, hs'_me⟩ := reg_of_contDiffAt_one hsc
  obtain ⟨hW_hd, hW_me, hW'_me⟩ := reg_of_contDiffAt_one hWc
  let p5 := -(5 / 2 : ℝ)
  have hibp := ibp_mul_gaussKernel (A := fun u ↦ ε ^ p5 * s ε u)
    (A' := fun u ↦ ε ^ p5 * deriv (s ε) u) (W := W ε) (W' := deriv (W ε)) hlam hε
    (fun u hu ↦ (hs_hd u hu).const_mul _) hW_hd (hs_me.const_mul _) (hs'_me.const_mul _)
    hW_me hW'_me (hsp.const_mul _) (hs'p.const_mul _) hWp hW'p
  have hsplit : (∫ u in Ioi (0 : ℝ), (ε ^ p5 * s ε u * gaussKernel lam uStar ε u) * deriv (W ε) u) =
      (ε ^ p5 * ∫ u in Ioi (0 : ℝ), ϕ ε u * gaussKernel lam uStar ε u) + (ε ^ p5 *
        ∫ u in Ioi (0 : ℝ), (c₀ * (u - uStar) ^ 2 + ε * c₁) * gaussKernel lam uStar ε u) := by
    rw [integral_gaussKernel_lin2 (ϕ ε) (fun u ↦ c₀ * (u - uStar) ^ 2 + ε * c₁) (ε ^ p5) (ε ^ p5)
      hlam hε ((hs_me.mul hW'_me).sub ((hsq_m.const_mul c₀).add aestronglyMeasurable_const))
      ((hsq_m.const_mul c₀).add aestronglyMeasurable_const)
      ((hsp.mul hW'p).sub
        ((hsq_p.const_mul c₀).add (IsPolyBoundedOnIoi.const (ε * c₁) uStar)))
      ((hsq_p.const_mul c₀).add (IsPolyBoundedOnIoi.const (ε * c₁) uStar))]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp only [ϕ]; ring
  have hamp5 : ampInt5 (wkbjEta22 lam uStar ε (s ε)) (W ε) =
      -(ε ^ p5 * s ε 0 * gaussKernel lam uStar ε 0) * W ε 0 -
        ∫ u in Ioi (0 : ℝ), (ε ^ p5 * s ε u * gaussKernel lam uStar ε u) * deriv (W ε) u := by
    rw [ampInt5_def, show deriv (wkbjEta22 lam uStar ε (s ε)) =
      deriv (fun v ↦ (ε ^ p5 * s ε v) * gaussKernel lam uStar ε v) by
      rw [funext (wkbjEta22_def lam uStar ε _)], hibp]
  change -(s ε 0 * W ε 0) * (ε ^ p5 * gaussKernel lam uStar ε 0) + (-(_ - _) + -_) =
    ampInt5 _ _ - _
  rw [hamp5, hsplit, ← hval]; dsimp only [p5]; ring

/-- Rigorous $\mathcal{O}(\varepsilon)$ Jet-Laplace asymptotic expansion of $I_5$ for the
three-term second-harmonic WKBJ ansatz `wkbjEta22`. -/
theorem ampInt5_isBigO {D0Jet : ℕ → ℝ} {s0 s1 s2 W0 W1 W2 : ℝ → ℝ}
    {k lam alpha0 uStar rhoStar gp gpp c22 : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) (hD0 : 0 < D0Jet 0) (hk : k ≠ 0)
    (hs0_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 s0 u) (hs1_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 s1 u)
    (hs2_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 s2 u) (hW0_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 W0 u)
    (hW1_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 W1 u) (hW2_c1 : ∀ u ≥ 0, ContDiffAt ℝ 1 W2 u)
    (hs0_poly : IsPolyBoundedOnIoi s0 uStar) (hs0'_poly : IsPolyBoundedOnIoi (deriv s0) uStar)
    (hs1_poly : IsPolyBoundedOnIoi s1 uStar) (hs1'_poly : IsPolyBoundedOnIoi (deriv s1) uStar)
    (hs2_poly : IsPolyBoundedOnIoi s2 uStar) (hs2'_poly : IsPolyBoundedOnIoi (deriv s2) uStar)
    (hW0_poly : IsPolyBoundedOnIoi W0 uStar) (hW0'_poly : IsPolyBoundedOnIoi (deriv W0) uStar)
    (hW1_poly : IsPolyBoundedOnIoi W1 uStar) (hW1'_poly : IsPolyBoundedOnIoi (deriv W1) uStar)
    (hW2_poly : IsPolyBoundedOnIoi W2 uStar) (hW2'_poly : IsPolyBoundedOnIoi (deriv W2) uStar)
    (hs0_cd : ContDiffAt ℝ 6 s0 uStar) (hs1_cd : ContDiffAt ℝ 4 s1 uStar)
    (hs2_cd : ContDiffAt ℝ 2 s2 uStar) (hW0_cd : ContDiffAt ℝ 7 W0 uStar)
    (hW1_cd : ContDiffAt ℝ 5 W1 uStar) (hW2_cd : ContDiffAt ℝ 3 W2 uStar)
    (hs0_0 : s0 uStar = 0) (hs0_1 : deriv s0 uStar = 0)
    (hs0_2 : iteratedDeriv 2 s0 uStar = 2 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 2)
    (hs0_3 : iteratedDeriv 3 s0 uStar = 6 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 3)
    (hs0_4 : iteratedDeriv 4 s0 uStar = 24 * sCoeff D0Jet k lam rhoStar gp gpp c22 0 4)
    (hs1_0 : s1 uStar = sCoeff D0Jet k lam rhoStar gp gpp c22 1 0)
    (hs1_1 : deriv s1 uStar = sCoeff D0Jet k lam rhoStar gp gpp c22 1 1)
    (hs1_2 : iteratedDeriv 2 s1 uStar = 2 * sCoeff D0Jet k lam rhoStar gp gpp c22 1 2)
    (hs2_0 : s2 uStar = sCoeff D0Jet k lam rhoStar gp gpp c22 2 0)
    (hW0_1 : deriv W0 uStar = wCoeff D0Jet k lam alpha0 uStar 0 1)
    (hW0_2 : iteratedDeriv 2 W0 uStar = 2 * wCoeff D0Jet k lam alpha0 uStar 0 2)
    (hW0_3 : iteratedDeriv 3 W0 uStar = 6 * wCoeff D0Jet k lam alpha0 uStar 0 3) :
    (fun ε ↦ ampInt5 (wkbjEta22 lam uStar ε (fun u ↦ s0 u + ε * s1 u + ε ^ 2 * s2 u))
        (fun u ↦ W0 u + ε * W1 u + ε ^ 2 * W2 u) -
      ampInt5Lead D0Jet k lam alpha0 uStar rhoStar gp gpp c22) =O[𝓝[>] (0 : ℝ)] id :=
  ampInt5_family_isBigO (s := fun ε u ↦ s0 u + ε * s1 u + ε ^ 2 * s2 u)
    (W := fun ε u ↦ W0 u + ε * W1 u + ε ^ 2 * W2 u) hlam huStar hD0 hk
    (Eventually.of_forall fun _ u hu ↦
      ((hs0_c1 u hu).add (contDiffAt_const.mul (hs1_c1 u hu))).add
        (contDiffAt_const.mul (hs2_c1 u hu)))
    (Eventually.of_forall fun _ u hu ↦
      ((hW0_c1 u hu).add (contDiffAt_const.mul (hW1_c1 u hu))).add
        (contDiffAt_const.mul (hW2_c1 u hu)))
    (((IsPolyBoundedOrderOnIoi.zero uStar 3).congr (Eventually.of_forall fun ε u hu ↦ by
      rw [deriv_threeTerm_eq hs0_c1 hs1_c1 hs2_c1 ε u hu, sub_self])).threeTerm_order_zero
      (by norm_num) hs0'_poly hs1'_poly hs2'_poly)
    hW0_c1 hW1_c1 hW2_c1
    (reg_of_contDiffAt_one hs0_c1).2.1 (reg_of_contDiffAt_one hs1_c1).2.1
    (reg_of_contDiffAt_one hs2_c1).2.1 hs0_poly hs1_poly hs2_poly
    hW0_poly hW0'_poly hW1_poly hW1'_poly hW2_poly hW2'_poly
    (rem_sub_self _ uStar 3) (rem_sub_self _ uStar 0)
    ((IsPolyBoundedOrderOnIoi.zero uStar 3).congr (Eventually.of_forall fun ε u hu ↦ by
      rw [deriv_threeTerm_eq hW0_c1 hW1_c1 hW2_c1 ε u hu, sub_self]))
    hs0_cd hs1_cd hs2_cd hW0_cd hW1_cd hW2_cd
    hs0_0 hs0_1 hs0_2 hs0_3 hs0_4 hs1_0 hs1_1 hs1_2 hs2_0 hW0_1 hW0_2 hW0_3

end Papers.arxiv_2510_20781

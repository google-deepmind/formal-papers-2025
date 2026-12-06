module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Tro, Ian Grooms, Keith Julien,
   "Asymptotic approximations for convection onset with Ekman pumping at low wavenumbers",
   arXiv:2501.01543 (v1), https://arxiv.org/abs/2501.01543v1, DOI:
   https://doi.org/10.1017/jfm.2024.1207. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2501_01543.Formulation

/-!
# Asymptotic Regimes Case (iii) (`k_⊥^2 ~ ε^2`) and Case (iv) (`k_⊥^2 ≲ ε^2`)

Formalizes Sections 3.3 and 3.4 of Tro, Grooms, and Julien (`arXiv:2501.01543v1`), covering the
leading-order boundary-value problems, analytical eigenmodes, critical Rayleigh numbers,
uniqueness on `[0, 1]`, high- and low-wavenumber asymptotic matching across regimes, and a
verified counterexample to the misprinted intermediate Maclaurin series in Section 3.3.

## Main declarations

* `Papers.arxiv_2501_01543.IsCase3Mode`, `Papers.arxiv_2501_01543.case3Bracket`,
  `Papers.arxiv_2501_01543.case3Bracket_pos`, `Papers.arxiv_2501_01543.case3Ra₀`,
  `Papers.arxiv_2501_01543.case3W₀`, `Papers.arxiv_2501_01543.case3Psi₀`,
  `Papers.arxiv_2501_01543.case3PsiCheck₀`, `Papers.arxiv_2501_01543.case3Theta₀`,
  `Papers.arxiv_2501_01543.case3ThetaCheck₀`: leading-order linear system, analytical
  eigenfunctions, and critical Rayleigh number for Case (iii) (`k_⊥^2 ~ ε^2`, Eqs. (3.12)–(3.15)),
  with forward verification `isCase3Mode_eigenfunction` and characterization `isCase3Mode_iff`.
* `Papers.arxiv_2501_01543.tendsto_case3Ra₀_atTop`,
  `Papers.arxiv_2501_01543.logistic_taylor_remainder_bound`,
  `Papers.arxiv_2501_01543.tendsto_case3Ra₀_div_case4Ra₀_zero`,
  `Papers.arxiv_2501_01543.errata_misprinted_logistic_series_ne`: asymptotic matching of
  Case (iii) to Case (ii) as `k_⊥ → +∞` and to Case (iv) as `k_⊥ → 0⁺`, together with the
  counterexample to the misprinted intermediate logistic expansion in Section 3.3.
* `Papers.arxiv_2501_01543.IsCase4Mode`, `Papers.arxiv_2501_01543.case4RaHat₀`,
  `Papers.arxiv_2501_01543.case4Ra₀`, `Papers.arxiv_2501_01543.case4W₀`,
  `Papers.arxiv_2501_01543.case4Psi₀`, `Papers.arxiv_2501_01543.case4PsiCheck₀`,
  `Papers.arxiv_2501_01543.case4Theta₀`, `Papers.arxiv_2501_01543.case4ThetaCheck₀`:
  leading-order linear system, polynomial eigenfunctions, and critical Rayleigh number
  `Ra₀ = 24 * √2 * ε ^ (3 / 2) / k_⊥ ^ 2` for Case (iv) (`k_⊥^2 ≲ ε^2`, Eqs. (3.16)–(3.18)), with
  forward verification `isCase4Mode_eigenfunction` and characterization `isCase4Mode_iff`.

## Source correspondence

* `main1223.tex`, Section 3.3 (lines 397–438):
  Eqs. (3.12)–(3.15).
* `main1223.tex`, Section 3.4 (lines 440–472):
  Eqs. (3.16)–(3.18).

## Formalization Notes

* `main1223.tex`, Section 3.3 (line 429): the intermediate Taylor
  expansion of `1 / (1 + exp x)` is printed as `1 / 2 + x / 2 - x ^ 3 / 48` instead of the true
  Maclaurin expansion `1 / 2 - x / 4 + x ^ 3 / 48 + O(x ^ 5)`. Formalized in
  `errata_misprinted_logistic_series_ne` and `logistic_taylor_remainder_bound`.
-/

public section

namespace Papers.arxiv_2501_01543

open Set Filter

/-! ### Case (iii): Leading-Order System, Denominator Positivity, and Eigenmodes -/

/-- Leading-order marginal-stability linear system for Case (iii) (`k_⊥^2 ~ ε^2`) under the
scalings `ψ = k_⊥ ^ (-2) * ε ^ (-1/2) * ψ_check`, `θ = k_⊥ ^ (-2) * θ_check`, and
`Ra = ε ^ (-1/2) * Ra_hat` with Ekman pumping and no-flux/Dirichlet temperature boundary conditions
(Section 3.3, Eqs. (3.12)–(3.13)). -/
@[expose, nolint defsWithUnderscore]
def IsCase3Mode (ε σ k_perp Ra₀ : ℝ) (w₀ ψ_check₀ θ_check₀ : ℝ → ℝ) : Prop :=
  (∀ Z ∈ Ioo (0 : ℝ) 1, deriv w₀ Z = 0) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1, deriv ψ_check₀ Z = ((ε ^ ((1 : ℝ) / 2) * Ra₀) / σ) * θ_check₀ Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    -w₀ Z = (1 / σ) * (ε ^ 2 * k_perp ^ (-2 : ℤ) * deriv (deriv θ_check₀) Z - θ_check₀ Z)) ∧
  w₀ 0 = -(1 / Real.sqrt 2) * ψ_check₀ 0 ∧
  w₀ 1 = (1 / Real.sqrt 2) * ψ_check₀ 1 ∧
  θ_check₀ 0 = 0 ∧
  θ_check₀ 1 = 0

lemma isCase3Mode_def (ε σ k_perp Ra₀ : ℝ) (w₀ ψ_check₀ θ_check₀ : ℝ → ℝ) :
    IsCase3Mode ε σ k_perp Ra₀ w₀ ψ_check₀ θ_check₀ ↔
      (∀ Z ∈ Ioo (0 : ℝ) 1, deriv w₀ Z = 0) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1, deriv ψ_check₀ Z = ((ε ^ ((1 : ℝ) / 2) * Ra₀) / σ) * θ_check₀ Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        -w₀ Z = (1 / σ) * (ε ^ 2 * k_perp ^ (-2 : ℤ) * deriv (deriv θ_check₀) Z - θ_check₀ Z)) ∧
      w₀ 0 = -(1 / Real.sqrt 2) * ψ_check₀ 0 ∧
      w₀ 1 = (1 / Real.sqrt 2) * ψ_check₀ 1 ∧
      θ_check₀ 0 = 0 ∧
      θ_check₀ 1 = 0 := Iff.rfl

/-- Dimensionless bracket `1 / 2 + (1 / x) * (1 / (1 + exp x)) - (1 / x) * (1 / (1 + exp (-x)))`
appearing in the Case (iii) critical Rayleigh number with `x = k_⊥ / ε` (Section 3.3,
Eq. (3.15)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case3Bracket (x : ℝ) : ℝ :=
  1 / 2 + (1 / x) * (1 / (1 + Real.exp x)) - (1 / x) * (1 / (1 + Real.exp (-x)))

@[simp]
lemma case3Bracket_apply (x : ℝ) :
    case3Bracket x =
      1 / 2 + (1 / x) * (1 / (1 + Real.exp x)) - (1 / x) * (1 / (1 + Real.exp (-x))) := rfl

/-- Hyperbolic-tangent form `case3Bracket x = 1 / 2 - (1 / x) * ((exp x - 1) / (exp x + 1))`. -/
theorem case3Bracket_eq_half_sub (x : ℝ) :
    case3Bracket x = 1 / 2 - (1 / x) * ((Real.exp x - 1) / (Real.exp x + 1)) := by
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have h1 : 1 + Real.exp x ≠ 0 := by linarith
  have h2 : Real.exp x + 1 ≠ 0 := by linarith
  have hneg : 1 / (1 + Real.exp (-x)) = Real.exp x / (Real.exp x + 1) := by
    rw [Real.exp_neg]
    field_simp [hexp_pos.ne', h2]
  rw [case3Bracket_apply, hneg]
  field_simp [h1, h2]
  ring

private lemma exp_sub_one_lt_half_mul (x : ℝ) (hx : 0 < x) :
    Real.exp x - 1 < (x / 2) * (Real.exp x + 1) := by
  let g : ℝ → ℝ := fun t ↦ (t / 2) * (Real.exp t + 1) - (Real.exp t - 1)
  let dg : ℝ → ℝ := fun t ↦ ((t - 1) / 2) * Real.exp t + 1 / 2
  have hdg_deriv : ∀ t : ℝ, HasDerivAt dg ((t / 2) * Real.exp t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (s - 1) / 2) (1 / 2) t := by
      simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).div_const (2 : ℝ)
    have h2 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    convert (h1.mul h2).add_const (1 / 2 : ℝ) using 1
    ring
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (dg t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp s + 1) (Real.exp t) t :=
      (Real.hasDerivAt_exp t).add_const (1 : ℝ)
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp s - 1) (Real.exp t) t :=
      (Real.hasDerivAt_exp t).sub_const (1 : ℝ)
    convert (h1.mul h2).sub h3 using 1
    dsimp only [dg]
    ring
  have hdg_strictMono : StrictMonoOn dg (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hdg_deriv t).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hdg_deriv t).deriv]
    exact mul_pos (half_pos ht) (Real.exp_pos t)
  have hg_strictMono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hg_deriv t).deriv]
    have h0 : dg 0 < dg t := hdg_strictMono le_rfl (le_of_lt ht) ht
    have hdg0 : dg 0 = 0 := by norm_num [dg]
    linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hgt : g 0 < g x := hg_strictMono le_rfl (le_of_lt hx) hx
  dsimp only [g] at hgt
  simp only [zero_div, Real.exp_zero] at hgt
  linarith

/-- Positivity of the Case (iii) denominator `case3Bracket x > 0` for all `x > 0`. -/
theorem case3Bracket_pos {x : ℝ} (hx : 0 < x) : 0 < case3Bracket x := by
  rw [case3Bracket_eq_half_sub]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hden_pos : 0 < Real.exp x + 1 := by linarith
  have hbound : (Real.exp x - 1) / (Real.exp x + 1) < x / 2 := by
    rw [div_lt_iff₀ hden_pos]
    exact exp_sub_one_lt_half_mul x hx
  have hdiv : (1 / x) * ((Real.exp x - 1) / (Real.exp x + 1)) < 1 / 2 := by
    calc (1 / x) * ((Real.exp x - 1) / (Real.exp x + 1))
        < (1 / x) * (x / 2) := mul_lt_mul_of_pos_left hbound (one_div_pos.mpr hx)
      _ = 1 / 2 := by field_simp [hx.ne']
  linarith

/-- Rescaled critical Rayleigh number `Ra_hat₀ = √2 / case3Bracket (k_⊥ / ε)` for Case (iii)
(Section 3.3, Eq. (3.15)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case3RaHat₀ (ε k_perp : ℝ) : ℝ :=
  Real.sqrt 2 / case3Bracket (k_perp / ε)

/-- Unscaled critical reduced Rayleigh number `Ra₀ = (√2 / ε ^ (1/2)) / case3Bracket (k_⊥ / ε)` for
Case (iii) (Section 3.3, Eq. (3.15)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case3Ra₀ (ε k_perp : ℝ) : ℝ :=
  (Real.sqrt 2 / ε ^ ((1 : ℝ) / 2)) / case3Bracket (k_perp / ε)

@[simp]
lemma case3RaHat₀_apply (ε k_perp : ℝ) :
    case3RaHat₀ ε k_perp = Real.sqrt 2 / case3Bracket (k_perp / ε) := rfl

@[simp]
lemma case3Ra₀_apply (ε k_perp : ℝ) :
    case3Ra₀ ε k_perp = (Real.sqrt 2 / ε ^ ((1 : ℝ) / 2)) / case3Bracket (k_perp / ε) := rfl

/-- Positivity of `case3Ra₀ ε k_⊥` for `ε > 0` and `k_⊥ > 0`. -/
theorem case3Ra₀_pos {ε k_perp : ℝ} (hε : 0 < ε) (hk : 0 < k_perp) :
    0 < case3Ra₀ ε k_perp := by
  rw [case3Ra₀_apply]
  exact div_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.rpow_pos_of_pos hε _))
    (case3Bracket_pos (div_pos hk hε))

/-- Equivalence of `case3Ra₀ ε k_⊥` with `Real.sqrt (2 / ε) / case3Bracket (k_⊥ / ε)`. -/
theorem case3Ra₀_eq_sqrt_div (ε k_perp : ℝ) :
    case3Ra₀ ε k_perp = Real.sqrt (2 / ε) / case3Bracket (k_perp / ε) := by
  rw [case3Ra₀_apply, Real.sqrt_div (by norm_num), Real.sqrt_eq_rpow ε]

/-- Case (iii) vertical velocity eigenfunction `w₀ Z = A` (Section 3.3, Eq. (3.14a)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case3W₀ (A : ℝ) (_Z : ℝ) : ℝ := A

/-- Case (iii) unscaled streamfunction eigenfunction `ψ₀` (Section 3.3, Eq. (3.14b)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case3Psi₀ (A ε k_perp : ℝ) (Z : ℝ) : ℝ :=
  (A * case3Ra₀ ε k_perp / k_perp ^ 2) *
    (Z - 1 / 2 - (ε / k_perp) * (Real.exp (k_perp * Z / ε) / (1 + Real.exp (k_perp / ε))) +
      (ε / k_perp) * (Real.exp (-k_perp * Z / ε) / (1 + Real.exp (-k_perp / ε))))

/-- Case (iii) rescaled streamfunction eigenfunction `ψ_check₀ = k_⊥ ^ 2 * ε ^ (1/2) * ψ₀`
(Section 3.3, Eqs. (3.12)–(3.14)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case3PsiCheck₀ (A ε k_perp : ℝ) (Z : ℝ) : ℝ :=
  A * ε ^ ((1 : ℝ) / 2) * case3Ra₀ ε k_perp *
    (Z - 1 / 2 - (ε / k_perp) * (Real.exp (k_perp * Z / ε) / (1 + Real.exp (k_perp / ε))) +
      (ε / k_perp) * (Real.exp (-k_perp * Z / ε) / (1 + Real.exp (-k_perp / ε))))

/-- Case (iii) unscaled temperature eigenfunction `θ₀` (Section 3.3, Eq. (3.14c)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case3Theta₀ (A ε σ k_perp : ℝ) (Z : ℝ) : ℝ :=
  (σ * A / k_perp ^ 2) *
    (1 - Real.exp (k_perp * Z / ε) / (1 + Real.exp (k_perp / ε)) -
      Real.exp (-k_perp * Z / ε) / (1 + Real.exp (-k_perp / ε)))

/-- Case (iii) rescaled temperature eigenfunction `θ_check₀ = k_⊥ ^ 2 * θ₀`
(Section 3.3, Eqs. (3.12)–(3.14)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case3ThetaCheck₀ (A ε σ k_perp : ℝ) (Z : ℝ) : ℝ :=
  σ * A *
    (1 - Real.exp (k_perp * Z / ε) / (1 + Real.exp (k_perp / ε)) -
      Real.exp (-k_perp * Z / ε) / (1 + Real.exp (-k_perp / ε)))

@[simp]
lemma case3W₀_apply (A Z : ℝ) : case3W₀ A Z = A := rfl

@[simp]
lemma case3Psi₀_apply (A ε k_perp Z : ℝ) :
    case3Psi₀ A ε k_perp Z =
      (A * case3Ra₀ ε k_perp / k_perp ^ 2) *
        (Z - 1 / 2 - (ε / k_perp) * (Real.exp (k_perp * Z / ε) / (1 + Real.exp (k_perp / ε))) +
          (ε / k_perp) * (Real.exp (-k_perp * Z / ε) / (1 + Real.exp (-k_perp / ε)))) := rfl

@[simp]
lemma case3PsiCheck₀_apply (A ε k_perp Z : ℝ) :
    case3PsiCheck₀ A ε k_perp Z =
      A * ε ^ ((1 : ℝ) / 2) * case3Ra₀ ε k_perp *
        (Z - 1 / 2 - (ε / k_perp) * (Real.exp (k_perp * Z / ε) / (1 + Real.exp (k_perp / ε))) +
          (ε / k_perp) * (Real.exp (-k_perp * Z / ε) / (1 + Real.exp (-k_perp / ε)))) := rfl

@[simp]
lemma case3Theta₀_apply (A ε σ k_perp Z : ℝ) :
    case3Theta₀ A ε σ k_perp Z =
      (σ * A / k_perp ^ 2) *
        (1 - Real.exp (k_perp * Z / ε) / (1 + Real.exp (k_perp / ε)) -
          Real.exp (-k_perp * Z / ε) / (1 + Real.exp (-k_perp / ε))) := rfl

@[simp]
lemma case3ThetaCheck₀_apply (A ε σ k_perp Z : ℝ) :
    case3ThetaCheck₀ A ε σ k_perp Z =
      σ * A *
        (1 - Real.exp (k_perp * Z / ε) / (1 + Real.exp (k_perp / ε)) -
          Real.exp (-k_perp * Z / ε) / (1 + Real.exp (-k_perp / ε))) := rfl

/-- Scaling relation `case3Psi₀ A ε k_⊥ Z = k_⊥ ^ (-2) * ε ^ (-1/2) * case3PsiCheck₀ A ε k_⊥ Z`
for `ε > 0` and `k_⊥ ≠ 0`. -/
theorem case3Psi₀_eq_rescaled {ε k_perp : ℝ} (hε : 0 < ε) (hk : k_perp ≠ 0) (A Z : ℝ) :
    case3Psi₀ A ε k_perp Z =
      k_perp ^ (-2 : ℤ) * ε ^ (-(1 : ℝ) / 2) * case3PsiCheck₀ A ε k_perp Z := by
  have heps_half_ne : ε ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have heps_nhalf : ε ^ (-(1 : ℝ) / 2) = (ε ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hε)]
  have hk_zpow : k_perp ^ (-2 : ℤ) = (k_perp ^ 2)⁻¹ := by norm_cast
  rw [case3Psi₀_apply, case3PsiCheck₀_apply, hk_zpow, heps_nhalf]
  field_simp [pow_ne_zero 2 hk, heps_half_ne]

/-- Scaling relation `case3Theta₀ A ε σ k_⊥ Z = k_⊥ ^ (-2) * case3ThetaCheck₀ A ε σ k_⊥ Z`
for `k_⊥ ≠ 0`. -/
theorem case3Theta₀_eq_rescaled {k_perp : ℝ} (hk : k_perp ≠ 0) (A ε σ Z : ℝ) :
    case3Theta₀ A ε σ k_perp Z = k_perp ^ (-2 : ℤ) * case3ThetaCheck₀ A ε σ k_perp Z := by
  have hk_zpow : k_perp ^ (-2 : ℤ) = (k_perp ^ 2)⁻¹ := by norm_cast
  rw [case3Theta₀_apply, case3ThetaCheck₀_apply, hk_zpow]
  field_simp [pow_ne_zero 2 hk]

private lemma hasDerivAt_exp_pos_branch (ε k_perp Z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (k_perp * t / ε) / (1 + Real.exp (k_perp / ε)))
      ((Real.exp (k_perp * Z / ε) * (k_perp / ε)) / (1 + Real.exp (k_perp / ε))) Z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ k_perp * t / ε) (k_perp / ε) Z := by
    simpa using ((hasDerivAt_id Z).const_mul k_perp).div_const ε
  exact ((Real.hasDerivAt_exp (k_perp * Z / ε)).comp Z h1).div_const _

private lemma hasDerivAt_exp_neg_branch (ε k_perp Z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-k_perp * t / ε) / (1 + Real.exp (-k_perp / ε)))
      ((Real.exp (-k_perp * Z / ε) * (-k_perp / ε)) / (1 + Real.exp (-k_perp / ε))) Z := by
  have h2 : HasDerivAt (fun t : ℝ ↦ -k_perp * t / ε) (-k_perp / ε) Z := by
    simpa using ((hasDerivAt_id Z).const_mul (-k_perp)).div_const ε
  exact ((Real.hasDerivAt_exp (-k_perp * Z / ε)).comp Z h2).div_const _

private lemma hasDerivAt_case3ThetaCheck₀ (A ε σ k_perp Z : ℝ) :
    HasDerivAt (case3ThetaCheck₀ A ε σ k_perp)
      (σ * A * (-(k_perp / ε) * (Real.exp (k_perp * Z / ε) / (1 + Real.exp (k_perp / ε))) +
        (k_perp / ε) * (Real.exp (-k_perp * Z / ε) / (1 + Real.exp (-k_perp / ε))))) Z := by
  have he1 := hasDerivAt_exp_pos_branch ε k_perp Z
  have he2 := hasDerivAt_exp_neg_branch ε k_perp Z
  have hcomb := (((hasDerivAt_const Z (1 : ℝ)).sub he1).sub he2).const_mul (σ * A)
  convert hcomb using 1
  · ext t
    simp [case3ThetaCheck₀_apply]
  · ring

private lemma deriv2_case3ThetaCheck₀ (A ε σ k_perp Z : ℝ) :
    deriv (deriv (case3ThetaCheck₀ A ε σ k_perp)) Z =
      (k_perp / ε) ^ 2 * (case3ThetaCheck₀ A ε σ k_perp Z - σ * A) := by
  have hd_eq : deriv (case3ThetaCheck₀ A ε σ k_perp) =
      fun t : ℝ ↦ σ * A *
        (-(k_perp / ε) * (Real.exp (k_perp * t / ε) / (1 + Real.exp (k_perp / ε))) +
          (k_perp / ε) * (Real.exp (-k_perp * t / ε) / (1 + Real.exp (-k_perp / ε)))) :=
    funext fun t ↦ (hasDerivAt_case3ThetaCheck₀ A ε σ k_perp t).deriv
  rw [hd_eq]
  have he1 := hasDerivAt_exp_pos_branch ε k_perp Z
  have he2 := hasDerivAt_exp_neg_branch ε k_perp Z
  have hcomb : HasDerivAt
      (fun t : ℝ ↦ σ * A *
        (-(k_perp / ε) * (Real.exp (k_perp * t / ε) / (1 + Real.exp (k_perp / ε))) +
          (k_perp / ε) * (Real.exp (-k_perp * t / ε) / (1 + Real.exp (-k_perp / ε)))))
      (σ * A *
        (-(k_perp / ε) *
            ((Real.exp (k_perp * Z / ε) * (k_perp / ε)) / (1 + Real.exp (k_perp / ε))) +
          (k_perp / ε) *
            ((Real.exp (-k_perp * Z / ε) * (-k_perp / ε)) /
              (1 + Real.exp (-k_perp / ε))))) Z :=
    ((he1.const_mul (-(k_perp / ε))).add (he2.const_mul (k_perp / ε))).const_mul (σ * A)
  rw [hcomb.deriv, case3ThetaCheck₀_apply]
  ring

private lemma hasDerivAt_case3PsiCheck₀ {ε k_perp : ℝ} (hε : 0 < ε) (hk : k_perp ≠ 0)
    (A Z : ℝ) :
    HasDerivAt (case3PsiCheck₀ A ε k_perp)
      (A * ε ^ ((1 : ℝ) / 2) * case3Ra₀ ε k_perp *
        (1 - Real.exp (k_perp * Z / ε) / (1 + Real.exp (k_perp / ε)) -
          Real.exp (-k_perp * Z / ε) / (1 + Real.exp (-k_perp / ε)))) Z := by
  have he1 := hasDerivAt_exp_pos_branch ε k_perp Z
  have he2 := hasDerivAt_exp_neg_branch ε k_perp Z
  have hlin : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 Z := (hasDerivAt_id Z).sub_const (1 / 2 : ℝ)
  have hcomb := ((hlin.sub (he1.const_mul (ε / k_perp))).add
    (he2.const_mul (ε / k_perp))).const_mul (A * ε ^ ((1 : ℝ) / 2) * case3Ra₀ ε k_perp)
  convert hcomb using 1
  · ext t
    simp [case3PsiCheck₀_apply]
  · field_simp [hε.ne', hk]
    ring

private lemma case3ThetaCheck₀_zero (A ε σ k_perp : ℝ) :
    case3ThetaCheck₀ A ε σ k_perp 0 = 0 := by
  rw [case3ThetaCheck₀_apply]
  have hpos : 0 < Real.exp (k_perp / ε) := Real.exp_pos _
  have h1 : 1 + Real.exp (k_perp / ε) ≠ 0 := by linarith
  have h2 : Real.exp (k_perp / ε) + 1 ≠ 0 := by linarith
  simp only [mul_zero, zero_div, Real.exp_zero]
  rw [show -k_perp / ε = -(k_perp / ε) by ring, Real.exp_neg]
  field_simp [hpos.ne', h1, h2]
  ring

private lemma case3ThetaCheck₀_one (A ε σ k_perp : ℝ) :
    case3ThetaCheck₀ A ε σ k_perp 1 = 0 := by
  rw [case3ThetaCheck₀_apply]
  have hpos : 0 < Real.exp (k_perp / ε) := Real.exp_pos _
  have h1 : 1 + Real.exp (k_perp / ε) ≠ 0 := by linarith
  have h2 : Real.exp (k_perp / ε) + 1 ≠ 0 := by linarith
  simp only [mul_one]
  rw [show -k_perp / ε = -(k_perp / ε) by ring, Real.exp_neg]
  field_simp [hpos.ne', h1, h2]
  ring

private lemma case3PsiCheck₀_zero {ε k_perp : ℝ} (hε : 0 < ε) (hk : 0 < k_perp) (A : ℝ) :
    case3PsiCheck₀ A ε k_perp 0 = -Real.sqrt 2 * A := by
  rw [case3PsiCheck₀_apply, case3Ra₀_apply]
  have heps_half_ne : ε ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have hbr_ne : case3Bracket (k_perp / ε) ≠ 0 := (case3Bracket_pos (div_pos hk hε)).ne'
  have hfactor :
      (0 : ℝ) - 1 / 2 -
        (ε / k_perp) * (Real.exp (k_perp * 0 / ε) / (1 + Real.exp (k_perp / ε))) +
        (ε / k_perp) * (Real.exp (-k_perp * 0 / ε) / (1 + Real.exp (-k_perp / ε))) =
      -case3Bracket (k_perp / ε) := by
    rw [case3Bracket_apply]
    simp only [mul_zero, zero_div, Real.exp_zero]
    field_simp [hε.ne', hk.ne']
    ring
  rw [hfactor]
  field_simp [heps_half_ne, hbr_ne]

private lemma case3PsiCheck₀_one {ε k_perp : ℝ} (hε : 0 < ε) (hk : 0 < k_perp) (A : ℝ) :
    case3PsiCheck₀ A ε k_perp 1 = Real.sqrt 2 * A := by
  rw [case3PsiCheck₀_apply, case3Ra₀_apply]
  have heps_half_ne : ε ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have hbr_ne : case3Bracket (k_perp / ε) ≠ 0 := (case3Bracket_pos (div_pos hk hε)).ne'
  have hexp_pos : 0 < Real.exp (k_perp / ε) := Real.exp_pos _
  have h1 : 1 + Real.exp (k_perp / ε) ≠ 0 := by linarith
  have h2 : Real.exp (k_perp / ε) + 1 ≠ 0 := by linarith
  have hfactor :
      (1 : ℝ) - 1 / 2 -
        (ε / k_perp) * (Real.exp (k_perp * 1 / ε) / (1 + Real.exp (k_perp / ε))) +
        (ε / k_perp) * (Real.exp (-k_perp * 1 / ε) / (1 + Real.exp (-k_perp / ε))) =
      case3Bracket (k_perp / ε) := by
    rw [case3Bracket_apply]
    simp only [mul_one]
    rw [show -k_perp / ε = -(k_perp / ε) by ring, Real.exp_neg]
    field_simp [hε.ne', hk.ne', hexp_pos.ne', h1, h2]
    ring
  rw [hfactor]
  field_simp [heps_half_ne, hbr_ne]

/-- Forward verification for Case (iii) (Section 3.3, Eqs. (3.12)–(3.15)): for any amplitude `A`,
`ε > 0`, `σ ≠ 0`, and `k_⊥ > 0`, `(case3W₀ A, case3PsiCheck₀ A ε k_⊥, case3ThetaCheck₀ A ε σ k_⊥)`
solves the Case (iii) boundary-value problem with `Ra₀ = case3Ra₀ ε k_⊥`. -/
theorem isCase3Mode_eigenfunction {ε σ k_perp : ℝ} (hε : 0 < ε) (hσ : σ ≠ 0) (hk : 0 < k_perp)
    (A : ℝ) :
    IsCase3Mode ε σ k_perp (case3Ra₀ ε k_perp)
      (case3W₀ A) (case3PsiCheck₀ A ε k_perp) (case3ThetaCheck₀ A ε σ k_perp) := by
  have hk_zpow : k_perp ^ (-2 : ℤ) = (k_perp ^ 2)⁻¹ := by norm_cast
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z _
    exact deriv_const Z A
  · intro Z _
    rw [(hasDerivAt_case3PsiCheck₀ hε hk.ne' A Z).deriv, case3ThetaCheck₀_apply]
    field_simp [hσ]
  · intro Z _
    rw [deriv2_case3ThetaCheck₀, case3W₀_apply, hk_zpow]
    field_simp [hσ, hε.ne', hk.ne']
    ring
  · rw [case3W₀_apply, case3PsiCheck₀_zero hε hk A]
    field_simp [hsqrt2]
  · rw [case3W₀_apply, case3PsiCheck₀_one hε hk A]
    field_simp [hsqrt2]
  · exact case3ThetaCheck₀_zero A ε σ k_perp
  · exact case3ThetaCheck₀_one A ε σ k_perp

/-- Necessity and uniqueness for Case (iii) (Section 3.3, Eqs. (3.12)–(3.15)): any nontrivial
twice-differentiable solution `(w₀, ψ_check₀, θ_check₀)` for `ε > 0`, `σ ≠ 0`, and `k_⊥ > 0` has
`Ra₀ = case3Ra₀ ε k_⊥` and agrees on `[0, 1]` with `(case3W₀ A, case3PsiCheck₀ A ε k_⊥,
case3ThetaCheck₀ A ε σ k_⊥)` for a unique nonzero amplitude `A = w₀ 0`. -/
theorem exists_amplitude_of_isCase3Mode {ε σ k_perp Ra₀ : ℝ}
    (hε : 0 < ε) (hσ : σ ≠ 0) (hk : 0 < k_perp)
    {w₀ ψ_check₀ θ_check₀ : ℝ → ℝ}
    (hw_cont : ContinuousOn w₀ (Icc 0 1))
    (hw_diff : DifferentiableOn ℝ w₀ (Ioo 0 1))
    (hψ_cont : ContinuousOn ψ_check₀ (Icc 0 1))
    (hψ_diff : DifferentiableOn ℝ ψ_check₀ (Ioo 0 1))
    (hθ1 : Differentiable ℝ θ_check₀)
    (hθ2 : Differentiable ℝ (deriv θ_check₀))
    (hmode : IsCase3Mode ε σ k_perp Ra₀ w₀ ψ_check₀ θ_check₀)
    (hnontriv : ∃ Z ∈ Icc (0 : ℝ) 1, w₀ Z ≠ 0) :
    ∃ A : ℝ, A ≠ 0 ∧
      Ra₀ = case3Ra₀ ε k_perp ∧
      (∀ Z ∈ Icc (0 : ℝ) 1, w₀ Z = case3W₀ A Z) ∧
      (∀ Z ∈ Icc (0 : ℝ) 1, ψ_check₀ Z = case3PsiCheck₀ A ε k_perp Z) ∧
      (∀ Z ∈ Icc (0 : ℝ) 1, θ_check₀ Z = case3ThetaCheck₀ A ε σ k_perp Z) := by
  obtain ⟨h1, h2, h3, hb0, hb1, ht0, ht1⟩ := hmode
  let A : ℝ := w₀ 0
  have hw_const : ∀ Z ∈ Icc (0 : ℝ) 1, w₀ Z = A :=
    fun Z hZ ↦ eq_const_of_deriv_eq_zero_on_Icc hw_cont hw_diff h1 Z hZ
  have hA_ne : A ≠ 0 := by
    intro hA0
    obtain ⟨Z, hZ, hwZ⟩ := hnontriv
    exact hwZ (by rw [hw_const Z hZ, hA0])
  let θ_ref : ℝ → ℝ := case3ThetaCheck₀ A ε σ k_perp
  let h : ℝ → ℝ := fun Z ↦ θ_check₀ Z - θ_ref Z
  have hθ_ref1 : Differentiable ℝ θ_ref :=
    fun Z ↦ (hasDerivAt_case3ThetaCheck₀ A ε σ k_perp Z).differentiableAt
  have hθ_ref2 : Differentiable ℝ (deriv θ_ref) := by
    have hd_eq : deriv θ_ref =
        fun t : ℝ ↦ σ * A *
          (-(k_perp / ε) * (Real.exp (k_perp * t / ε) / (1 + Real.exp (k_perp / ε))) +
            (k_perp / ε) * (Real.exp (-k_perp * t / ε) / (1 + Real.exp (-k_perp / ε)))) :=
      funext fun t ↦ (hasDerivAt_case3ThetaCheck₀ A ε σ k_perp t).deriv
    rw [hd_eq]
    intro Z
    have he1 := (hasDerivAt_exp_pos_branch ε k_perp Z).differentiableAt
    have he2 := (hasDerivAt_exp_neg_branch ε k_perp Z).differentiableAt
    exact ((he1.const_mul (-(k_perp / ε))).add (he2.const_mul (k_perp / ε))).const_mul (σ * A)
  have hh1 : Differentiable ℝ h := fun Z ↦ (hθ1 Z).sub (hθ_ref1 Z)
  have hdh_eq : deriv h = fun Z ↦ deriv θ_check₀ Z - deriv θ_ref Z :=
    funext fun Z ↦ deriv_sub (hθ1 Z) (hθ_ref1 Z)
  have hh2 : Differentiable ℝ (deriv h) := by
    rw [hdh_eq]
    exact fun Z ↦ (hθ2 Z).sub (hθ_ref2 Z)
  have hk_zpow : k_perp ^ (-2 : ℤ) = (k_perp ^ 2)⁻¹ := by norm_cast
  have hh_ode : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv (deriv h) Z = (k_perp / ε) ^ 2 * h Z := by
    intro Z hZ
    have hd2h : deriv (deriv h) Z = deriv (deriv θ_check₀) Z - deriv (deriv θ_ref) Z := by
      rw [hdh_eq]
      exact deriv_sub (hθ2 Z) (hθ_ref2 Z)
    have h3Z := h3 Z hZ
    rw [hw_const Z ⟨le_of_lt hZ.1, le_of_lt hZ.2⟩, hk_zpow] at h3Z
    have hd2_θ : deriv (deriv θ_check₀) Z = (k_perp / ε) ^ 2 * (θ_check₀ Z - σ * A) := by
      field_simp [hσ, hε.ne', hk.ne'] at h3Z ⊢
      linarith
    rw [hd2h, hd2_θ, deriv2_case3ThetaCheck₀]
    dsimp only [h, θ_ref]
    ring
  have hh_zero := eq_zero_of_deriv2_eq_sq_mul_on_Icc (div_ne_zero hk.ne' hε.ne') hh1 hh2 hh_ode
    (by dsimp only [h, θ_ref]; rw [ht0, case3ThetaCheck₀_zero, sub_self])
    (by dsimp only [h, θ_ref]; rw [ht1, case3ThetaCheck₀_one, sub_self])
  have hθ_eq : ∀ Z ∈ Icc (0 : ℝ) 1, θ_check₀ Z = θ_ref Z :=
    fun Z hZ ↦ sub_eq_zero.mp (hh_zero Z hZ)
  let base : ℝ → ℝ := fun Z ↦
    Z - 1 / 2 - (ε / k_perp) * (Real.exp (k_perp * Z / ε) / (1 + Real.exp (k_perp / ε))) +
      (ε / k_perp) * (Real.exp (-k_perp * Z / ε) / (1 + Real.exp (-k_perp / ε)))
  let g : ℝ → ℝ := fun Z ↦ ψ_check₀ Z - A * ε ^ ((1 : ℝ) / 2) * Ra₀ * base Z
  have hbase_deriv : ∀ Z : ℝ, HasDerivAt base
      (1 - Real.exp (k_perp * Z / ε) / (1 + Real.exp (k_perp / ε)) -
        Real.exp (-k_perp * Z / ε) / (1 + Real.exp (-k_perp / ε))) Z := by
    intro Z
    have he1 := hasDerivAt_exp_pos_branch ε k_perp Z
    have he2 := hasDerivAt_exp_neg_branch ε k_perp Z
    have hlin : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 Z := (hasDerivAt_id Z).sub_const (1 / 2 : ℝ)
    convert (hlin.sub (he1.const_mul (ε / k_perp))).add (he2.const_mul (ε / k_perp)) using 1
    field_simp [hε.ne', hk.ne']
    ring
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    hψ_cont.sub (continuousOn_const.mul
      (fun Z _ ↦ (hbase_deriv Z).continuousAt.continuousWithinAt))
  have hg_diff : DifferentiableOn ℝ g (Ioo 0 1) :=
    hψ_diff.sub ((differentiableOn_const _).mul
      (fun Z _ ↦ (hbase_deriv Z).differentiableAt.differentiableWithinAt))
  have hg_deriv : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv g Z = 0 := by
    intro Z hZ
    have hψZ : HasDerivAt ψ_check₀ (((ε ^ ((1 : ℝ) / 2) * Ra₀) / σ) * θ_check₀ Z) Z := by
      rw [← h2 Z hZ]
      exact (hψ_diff.differentiableAt (Ioo_mem_nhds hZ.1 hZ.2)).hasDerivAt
    have hd_sub := hψZ.sub ((hbase_deriv Z).const_mul (A * ε ^ ((1 : ℝ) / 2) * Ra₀))
    have hdg : deriv g Z =
        ((ε ^ ((1 : ℝ) / 2) * Ra₀) / σ) * θ_check₀ Z -
          A * ε ^ ((1 : ℝ) / 2) * Ra₀ *
            (1 - Real.exp (k_perp * Z / ε) / (1 + Real.exp (k_perp / ε)) -
              Real.exp (-k_perp * Z / ε) / (1 + Real.exp (-k_perp / ε))) :=
      hd_sub.deriv
    rw [hdg, hθ_eq Z ⟨le_of_lt hZ.1, le_of_lt hZ.2⟩]
    dsimp only [θ_ref]
    rw [case3ThetaCheck₀_apply]
    field_simp [hσ]
    ring
  have hg_const : ∀ Z ∈ Icc (0 : ℝ) 1, g Z = g 0 :=
    fun Z hZ ↦ eq_const_of_deriv_eq_zero_on_Icc hg_cont hg_diff hg_deriv Z hZ
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hψ0 : ψ_check₀ 0 = -Real.sqrt 2 * A := by
    have hb0' : A = -(1 / Real.sqrt 2) * ψ_check₀ 0 := hb0
    field_simp [hsqrt2] at hb0' ⊢
    linarith
  have hψ1 : ψ_check₀ 1 = Real.sqrt 2 * A := by
    have hb1' : A = (1 / Real.sqrt 2) * ψ_check₀ 1 := by
      rw [← hw_const 1 ⟨zero_le_one, le_rfl⟩, hb1]
    field_simp [hsqrt2] at hb1' ⊢
    linarith
  have hbase0 : base 0 = -case3Bracket (k_perp / ε) := by
    dsimp only [base]
    rw [case3Bracket_apply]
    simp only [mul_zero, zero_div, Real.exp_zero]
    field_simp [hε.ne', hk.ne']
    ring
  have hbase1 : base 1 = case3Bracket (k_perp / ε) := by
    dsimp only [base]
    rw [case3Bracket_apply]
    have hexp_pos : 0 < Real.exp (k_perp / ε) := Real.exp_pos _
    have h1e : 1 + Real.exp (k_perp / ε) ≠ 0 := by linarith
    have h2e : Real.exp (k_perp / ε) + 1 ≠ 0 := by linarith
    simp only [mul_one]
    rw [show -k_perp / ε = -(k_perp / ε) by ring, Real.exp_neg]
    field_simp [hε.ne', hk.ne', hexp_pos.ne', h1e, h2e]
    ring
  have hg1_eq := hg_const 1 ⟨zero_le_one, le_rfl⟩
  dsimp only [g] at hg1_eq
  rw [hψ1, hψ0, hbase1, hbase0] at hg1_eq
  have heps_half_ne : ε ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have hbr_ne : case3Bracket (k_perp / ε) ≠ 0 := (case3Bracket_pos (div_pos hk hε)).ne'
  have hRa_eq : Ra₀ = case3Ra₀ ε k_perp := by
    have hfac :
        2 * A * (ε ^ ((1 : ℝ) / 2) * Ra₀ * case3Bracket (k_perp / ε) - Real.sqrt 2) = 0 := by
      linarith
    have hzero : ε ^ ((1 : ℝ) / 2) * Ra₀ * case3Bracket (k_perp / ε) - Real.sqrt 2 = 0 := by
      rcases mul_eq_zero.mp hfac with h2A | hz
      · exfalso
        exact hA_ne ((mul_eq_zero.mp h2A).resolve_left (by norm_num))
      · exact hz
    rw [case3Ra₀_apply]
    field_simp [heps_half_ne, hbr_ne]
    linarith
  refine ⟨A, hA_ne, hRa_eq, hw_const, ?_, hθ_eq⟩
  intro Z hZ
  have hgZ := hg_const Z hZ
  dsimp only [g] at hgZ
  rw [hψ0, hbase0, hRa_eq] at hgZ
  rw [case3PsiCheck₀_apply, case3Ra₀_apply]
  have hcancel :
      A * ε ^ ((1 : ℝ) / 2) * ((Real.sqrt 2 / ε ^ ((1 : ℝ) / 2)) / case3Bracket (k_perp / ε)) *
        (-case3Bracket (k_perp / ε)) = -Real.sqrt 2 * A := by
    field_simp [heps_half_ne, hbr_ne]
  change ψ_check₀ Z - A * ε ^ ((1 : ℝ) / 2) *
    ((Real.sqrt 2 / ε ^ ((1 : ℝ) / 2)) / case3Bracket (k_perp / ε)) * base Z =
    -Real.sqrt 2 * A - A * ε ^ ((1 : ℝ) / 2) *
      ((Real.sqrt 2 / ε ^ ((1 : ℝ) / 2)) / case3Bracket (k_perp / ε)) *
      (-case3Bracket (k_perp / ε)) at hgZ
  rw [hcancel] at hgZ
  dsimp only [base] at hgZ
  linarith

/-- Full characterization (`↔`) of nontrivial twice-differentiable Case (iii) modes on `[0, 1]`
(Section 3.3, Eqs. (3.12)–(3.15)). -/
theorem isCase3Mode_iff {ε σ k_perp Ra₀ : ℝ}
    (hε : 0 < ε) (hσ : σ ≠ 0) (hk : 0 < k_perp)
    {w₀ ψ_check₀ θ_check₀ : ℝ → ℝ}
    (hw_cont : ContinuousOn w₀ (Icc 0 1))
    (hw_diff : DifferentiableOn ℝ w₀ (Ioo 0 1))
    (hψ_cont : ContinuousOn ψ_check₀ (Icc 0 1))
    (hψ_diff : DifferentiableOn ℝ ψ_check₀ (Ioo 0 1))
    (hθ1 : Differentiable ℝ θ_check₀)
    (hθ2 : Differentiable ℝ (deriv θ_check₀))
    (hnontriv : ∃ Z ∈ Icc (0 : ℝ) 1, w₀ Z ≠ 0) :
    IsCase3Mode ε σ k_perp Ra₀ w₀ ψ_check₀ θ_check₀ ↔
      ∃ A : ℝ, A ≠ 0 ∧
        Ra₀ = case3Ra₀ ε k_perp ∧
        (∀ Z ∈ Icc (0 : ℝ) 1, w₀ Z = case3W₀ A Z) ∧
        (∀ Z ∈ Icc (0 : ℝ) 1, ψ_check₀ Z = case3PsiCheck₀ A ε k_perp Z) ∧
        (∀ Z ∈ Icc (0 : ℝ) 1, θ_check₀ Z = case3ThetaCheck₀ A ε σ k_perp Z) := by
  refine ⟨fun hmode ↦
    exists_amplitude_of_isCase3Mode hε hσ hk hw_cont hw_diff hψ_cont hψ_diff hθ1 hθ2 hmode hnontriv,
    ?_⟩
  rintro ⟨A, _, rfl, hw_eq, hψ_eq, hθ_eq⟩
  obtain ⟨h1, h2, h3, hb0, hb1, ht0, ht1⟩ := isCase3Mode_eigenfunction hε hσ hk A
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z hZ
    have heq : w₀ =ᶠ[nhds Z] case3W₀ A := by
      filter_upwards [Ioo_mem_nhds hZ.1 hZ.2] with x hx
      exact hw_eq x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    rw [heq.deriv_eq, h1 Z hZ]
  · intro Z hZ
    have heq : ψ_check₀ =ᶠ[nhds Z] case3PsiCheck₀ A ε k_perp := by
      filter_upwards [Ioo_mem_nhds hZ.1 hZ.2] with x hx
      exact hψ_eq x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    rw [heq.deriv_eq, h2 Z hZ, hθ_eq Z ⟨le_of_lt hZ.1, le_of_lt hZ.2⟩]
  · intro Z hZ
    have heq : θ_check₀ =ᶠ[nhds Z] case3ThetaCheck₀ A ε σ k_perp := by
      filter_upwards [Ioo_mem_nhds hZ.1 hZ.2] with x hx
      exact hθ_eq x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hd_eq : deriv θ_check₀ =ᶠ[nhds Z] deriv (case3ThetaCheck₀ A ε σ k_perp) :=
      heq.deriv
    rw [hw_eq Z ⟨le_of_lt hZ.1, le_of_lt hZ.2⟩, hd_eq.deriv_eq,
      hθ_eq Z ⟨le_of_lt hZ.1, le_of_lt hZ.2⟩, h3 Z hZ]
  · rw [hw_eq 0 ⟨le_rfl, zero_le_one⟩, hψ_eq 0 ⟨le_rfl, zero_le_one⟩, hb0]
  · rw [hw_eq 1 ⟨zero_le_one, le_rfl⟩, hψ_eq 1 ⟨zero_le_one, le_rfl⟩, hb1]
  · rw [hθ_eq 0 ⟨le_rfl, zero_le_one⟩, ht0]
  · rw [hθ_eq 1 ⟨zero_le_one, le_rfl⟩, ht1]

/-! ### Case (iii) Asymptotic Matching and Maclaurin Series Erratum (Line 429) -/

/-- As `x → +∞`, `case3Bracket x → 1 / 2`. -/
theorem tendsto_case3Bracket_atTop :
    Tendsto case3Bracket atTop (nhds (1 / 2)) := by
  have hexp_top : Tendsto (fun x : ℝ ↦ 1 + Real.exp x) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 Real.tendsto_exp_atTop
  have h1 : Tendsto (fun x : ℝ ↦ 1 / (1 + Real.exp x)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hexp_top
  have hexp_neg : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h2 : Tendsto (fun x : ℝ ↦ 1 / (1 + Real.exp (-x))) atTop (nhds 1) := by
    have hden : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-x)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hexp_neg
    have hdiv : Tendsto (fun x : ℝ ↦ 1 / (1 + Real.exp (-x))) atTop (nhds (1 / (1 + 0))) :=
      tendsto_const_nhds.div hden (by norm_num)
    simpa using hdiv
  have hinv : Tendsto (fun x : ℝ ↦ 1 / x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht1 : Tendsto (fun x : ℝ ↦ (1 / x) * (1 / (1 + Real.exp x))) atTop (nhds (0 * 0)) :=
    hinv.mul h1
  have ht2 : Tendsto (fun x : ℝ ↦ (1 / x) * (1 / (1 + Real.exp (-x)))) atTop (nhds (0 * 1)) :=
    hinv.mul h2
  have hlim : Tendsto case3Bracket atTop (nhds (1 / 2 + 0 * 0 - 0 * 1)) :=
    (tendsto_const_nhds.add ht1).sub ht2
  simpa using hlim

/-- High-wavenumber asymptotic matching of Case (iii) to Case (ii) (Section 3.3, line 429,
Eqs. (3.15) and (3.11)): for fixed `ε > 0`, as `k_⊥ → +∞`,
`case3Ra₀ ε k_⊥ → 2 * √2 / ε ^ (1/2)`. -/
theorem tendsto_case3Ra₀_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ case3Ra₀ ε k) atTop (nhds (2 * Real.sqrt 2 / ε ^ ((1 : ℝ) / 2))) := by
  have hk_div : Tendsto (fun k : ℝ ↦ k / ε) atTop atTop :=
    tendsto_id.atTop_div_const hε
  have hbr : Tendsto (fun k : ℝ ↦ case3Bracket (k / ε)) atTop (nhds (1 / 2)) :=
    tendsto_case3Bracket_atTop.comp hk_div
  have hlim : Tendsto (fun k : ℝ ↦ (Real.sqrt 2 / ε ^ ((1 : ℝ) / 2)) / case3Bracket (k / ε))
      atTop (nhds ((Real.sqrt 2 / ε ^ ((1 : ℝ) / 2)) / (1 / 2))) :=
    tendsto_const_nhds.div hbr (by norm_num)
  have heq_lim : (Real.sqrt 2 / ε ^ ((1 : ℝ) / 2)) / (1 / 2) =
      2 * Real.sqrt 2 / ε ^ ((1 : ℝ) / 2) := by ring
  rwa [heq_lim] at hlim

private lemma exp_taylor4_abs_bound {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)| ≤ |x| ^ 5 / 30 := by
  have hb := Real.exp_bound hx (by norm_num : 0 < 5)
  have hsum : (∑ m ∈ Finset.range 5, x ^ m / m.factorial) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  have hx5 : 0 ≤ |x| ^ 5 := pow_nonneg (abs_nonneg x) 5
  have hconst : ((Nat.succ 5 : ℕ) : ℝ) / (((Nat.factorial 5 : ℕ) : ℝ) * ((5 : ℕ) : ℝ)) ≤
      (30 : ℝ)⁻¹ := by
    norm_num [Nat.factorial]
  rw [div_eq_mul_inv]
  exact hb.trans (mul_le_mul_of_nonneg_left hconst hx5)

/-- Maclaurin remainder bound for the logistic function `1 / (1 + exp x)` on `[-1, 1]`:
`|1 / (1 + exp x) - (1 / 2 - x / 4 + x ^ 3 / 48)| ≤ (1 / 12) * |x| ^ 5`. -/
theorem logistic_taylor_remainder_bound {x : ℝ} (hx : |x| ≤ 1) :
    |1 / (1 + Real.exp x) - (1 / 2 - x / 4 + x ^ 3 / 48)| ≤ (1 / 12) * |x| ^ 5 := by
  let q : ℝ := 1 / 2 - x / 4 + x ^ 3 / 48
  let p₄ : ℝ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24
  have hden_gt : 1 < 1 + Real.exp x := by linarith [Real.exp_pos x]
  have hden_pos : 0 < 1 + Real.exp x := by linarith
  have hdiff_id : 1 / (1 + Real.exp x) - q =
      ((p₄ - Real.exp x) * q + (1 - (1 + p₄) * q)) / (1 + Real.exp x) := by
    field_simp [hden_pos.ne']
    ring
  have hpoly_id : 1 - (1 + p₄) * q =
      x ^ 5 * (-x / 288 - x ^ 2 / 1152) := by
    dsimp only [p₄, q]
    ring
  have hx_nonneg : 0 ≤ |x| := abs_nonneg x
  have hx2 : |x| ^ 2 ≤ 1 := by nlinarith
  have hx3 : |x| ^ 3 ≤ 1 := by nlinarith
  have hq_abs : |q| ≤ 1 := by
    dsimp only [q]
    calc |1 / 2 - x / 4 + x ^ 3 / 48|
        ≤ |1 / 2 - x / 4| + |x ^ 3 / 48| := abs_add_le _ _
      _ ≤ |1 / 2| + |x / 4| + |x ^ 3 / 48| := by linarith [abs_sub (1 / 2 : ℝ) (x / 4)]
      _ = 1 / 2 + |x| / 4 + |x| ^ 3 / 48 := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 48)]
      _ ≤ 1 / 2 + 1 / 4 + 1 / 48 := by linarith
      _ ≤ 1 := by norm_num
  have htail_abs : |-x / 288 - x ^ 2 / 1152| ≤ 1 / 30 := by
    calc |-x / 288 - x ^ 2 / 1152|
        ≤ |-x / 288| + |x ^ 2 / 1152| := abs_sub _ _
      _ = |x| / 288 + |x| ^ 2 / 1152 := by
          rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 288),
            abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1152)]
      _ ≤ 1 / 288 + 1 / 1152 := by linarith
      _ ≤ 1 / 30 := by norm_num
  have hexp_abs : |p₄ - Real.exp x| ≤ |x| ^ 5 / 30 := by
    rw [abs_sub_comm]
    exact exp_taylor4_abs_bound hx
  have hnum_abs : |(p₄ - Real.exp x) * q + (1 - (1 + p₄) * q)| ≤ (1 / 12) * |x| ^ 5 := by
    calc |(p₄ - Real.exp x) * q + (1 - (1 + p₄) * q)|
        ≤ |(p₄ - Real.exp x) * q| + |1 - (1 + p₄) * q| := abs_add_le _ _
      _ = |p₄ - Real.exp x| * |q| + |x| ^ 5 * |-x / 288 - x ^ 2 / 1152| := by
          rw [abs_mul, hpoly_id, abs_mul, abs_pow]
      _ ≤ (|x| ^ 5 / 30) * 1 + |x| ^ 5 * (1 / 30) := by
          gcongr
      _ ≤ (1 / 12) * |x| ^ 5 := by
          have hx5_nonneg : 0 ≤ |x| ^ 5 := pow_nonneg hx_nonneg 5
          linarith
  rw [hdiff_id, abs_div, abs_of_pos hden_pos]
  exact (div_le_iff₀ hden_pos).mpr
    (by nlinarith [abs_nonneg ((p₄ - Real.exp x) * q + (1 - (1 + p₄) * q))])

/-- Small-`x` asymptotic `case3Bracket x / (x ^ 2 / 24) → 1` as `x → 0⁺`. -/
theorem tendsto_case3Bracket_div_sq_zero :
    Tendsto (fun x : ℝ ↦ case3Bracket x / (x ^ 2 / 24)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  refine ⟨min 1 (Real.sqrt (δ / 4)), lt_min zero_lt_one (Real.sqrt_pos.mpr (by linarith)), ?_⟩
  intro x hx_pos hx_dist
  rw [mem_Ioi] at hx_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hx_dist
  have hx_lt1 : x < 1 := lt_of_lt_of_le hx_dist (min_le_left _ _)
  have hx_lt_sqrt : x < Real.sqrt (δ / 4) := lt_of_lt_of_le hx_dist (min_le_right _ _)
  have hx_abs1 : |x| ≤ 1 := by
    rw [abs_of_pos hx_pos]
    exact le_of_lt hx_lt1
  have hneg_abs1 : |-x| ≤ 1 := by simpa [abs_neg] using hx_abs1
  have hb_pos := logistic_taylor_remainder_bound hx_abs1
  have hb_neg := logistic_taylor_remainder_bound hneg_abs1
  rw [abs_of_pos hx_pos] at hb_pos
  rw [abs_neg, abs_of_pos hx_pos] at hb_neg
  let r_pos : ℝ := 1 / (1 + Real.exp x) - (1 / 2 - x / 4 + x ^ 3 / 48)
  let r_neg : ℝ := 1 / (1 + Real.exp (-x)) - (1 / 2 - (-x) / 4 + (-x) ^ 3 / 48)
  have hbr_eq : case3Bracket x = x ^ 2 / 24 + (r_pos - r_neg) / x := by
    rw [case3Bracket_apply]
    dsimp only [r_pos, r_neg]
    field_simp [hx_pos.ne']
    ring
  have hratio_sub : case3Bracket x / (x ^ 2 / 24) - 1 = 24 * (r_pos - r_neg) / x ^ 3 := by
    rw [hbr_eq]
    field_simp [hx_pos.ne']
    ring
  have hx3_pos : 0 < x ^ 3 := pow_pos hx_pos 3
  have hrem_bound : |r_pos - r_neg| ≤ (1 / 6) * x ^ 5 := by
    calc |r_pos - r_neg|
        ≤ |r_pos| + |r_neg| := abs_sub r_pos r_neg
      _ ≤ (1 / 12) * x ^ 5 + (1 / 12) * x ^ 5 := add_le_add hb_pos hb_neg
      _ = (1 / 6) * x ^ 5 := by ring
  have hdist_bound : dist (case3Bracket x / (x ^ 2 / 24)) 1 ≤ 4 * x ^ 2 := by
    rw [Real.dist_eq, hratio_sub, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24),
      abs_of_pos hx3_pos]
    calc 24 * |r_pos - r_neg| / x ^ 3
        ≤ 24 * ((1 / 6) * x ^ 5) / x ^ 3 := by gcongr
      _ = 4 * x ^ 2 := by field_simp [hx_pos.ne']; ring
  have hsq_abs : |x| < |Real.sqrt (δ / 4)| := by
    rw [abs_of_pos hx_pos, abs_of_pos (Real.sqrt_pos.mpr (by linarith))]
    exact hx_lt_sqrt
  have hx_sq_lt := sq_lt_sq.mpr hsq_abs
  rw [Real.sq_sqrt (by linarith)] at hx_sq_lt
  linarith

/-- Low-wavenumber asymptotic matching of Case (iii) to Case (iv) (Section 3.3, line 429,
Eqs. (3.15) and (3.18)): for fixed `ε > 0`, as `k_⊥ → 0⁺`,
`case3Ra₀ ε k_⊥ / (24 * √2 * ε ^ (3/2) / k_⊥ ^ 2) → 1`. -/
theorem tendsto_case3Ra₀_div_case4Ra₀_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ case3Ra₀ ε k / (24 * Real.sqrt 2 * ε ^ ((3 : ℝ) / 2) / k ^ 2))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have hdiv : Tendsto (fun k : ℝ ↦ k / ε) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun k : ℝ ↦ k / ε) (nhdsWithin 0 (Ioi 0)) (nhds (0 / ε)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds |>.div_const ε
      simpa using h0
    · filter_upwards [self_mem_nhdsWithin] with k hk
      exact div_pos hk hε
  have hbr : Tendsto (fun k : ℝ ↦ case3Bracket (k / ε) / ((k / ε) ^ 2 / 24))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) :=
    tendsto_case3Bracket_div_sq_zero.comp hdiv
  have hinv : Tendsto (fun k : ℝ ↦ (case3Bracket (k / ε) / ((k / ε) ^ 2 / 24))⁻¹)
      (nhdsWithin 0 (Ioi 0)) (nhds 1⁻¹) :=
    hbr.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [mem_Ioi] at hk
  rw [case3Ra₀_apply]
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have heps32 : ε ^ ((3 : ℝ) / 2) = ε * ε ^ ((1 : ℝ) / 2) := by
    calc ε ^ ((3 : ℝ) / 2)
        = ε ^ ((1 : ℝ) + (1 : ℝ) / 2) := by norm_num
      _ = ε ^ (1 : ℝ) * ε ^ ((1 : ℝ) / 2) := Real.rpow_add hε 1 ((1 : ℝ) / 2)
      _ = ε * ε ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
  have heps_half_sq : (ε ^ ((1 : ℝ) / 2)) ^ 2 = ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hε)]
    norm_num
  have heps_half_ne : ε ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  rw [heps32]
  field_simp [hε.ne', hk.ne', hsqrt2, heps_half_ne]
  rw [heps_half_sq]

/-- Counterexample to the misprinted intermediate logistic expansion in Section 3.3 (line 429):
the printed polynomial `1 / 2 + x / 2 - x ^ 3 / 48` disagrees with `1 / (1 + exp x)` at `x = 1`
(since `47 / 48 > 1 / 2 > 1 / (1 + exp 1)`), and substituting it into the Case (iii) bracket gives
`3 / 2 - x ^ 2 / 24` rather than `x ^ 2 / 24 + O(x ^ 4)`. -/
theorem errata_misprinted_logistic_series_ne :
    (1 / (1 + Real.exp 1) ≠ (1 / 2 + (1 : ℝ) / 2 - (1 : ℝ) ^ 3 / 48)) ∧
    (∀ x : ℝ, x ≠ 0 →
      1 / 2 + (1 / x) * (1 / 2 + x / 2 - x ^ 3 / 48) -
        (1 / x) * (1 / 2 + (-x) / 2 - (-x) ^ 3 / 48) = 3 / 2 - x ^ 2 / 24) := by
  refine ⟨?_, ?_⟩
  · have hexp_gt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hlt_half : 1 / (1 + Real.exp 1) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  · intro x hx
    field_simp [hx]
    ring

/-! ### Case (iv): Leading-Order System, Polynomial Eigenmodes, and Uniqueness -/

/-- Leading-order marginal-stability linear system for Case (iv) (`k_⊥^2 ≲ ε^2`) under the scalings
`ψ = k_⊥ ^ (-2) * ε ^ (-1/2) * ψ_check`, `θ = ε ^ (-2) * θ_check`, and
`Ra = ε ^ (3/2) * k_⊥ ^ (-2) * Ra_hat` with Ekman pumping and homogeneous Dirichlet temperature
boundary conditions (Section 3.4, Eqs. (3.16) and (3.13)). -/
@[expose, nolint defsWithUnderscore]
def IsCase4Mode (ε σ k_perp Ra₀ : ℝ) (w₀ ψ_check₀ θ_check₀ : ℝ → ℝ) : Prop :=
  (∀ Z ∈ Ioo (0 : ℝ) 1, deriv w₀ Z = 0) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    deriv ψ_check₀ Z = ((k_perp ^ 2 / ε ^ ((3 : ℝ) / 2) * Ra₀) / σ) * θ_check₀ Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1, -w₀ Z = (1 / σ) * deriv (deriv θ_check₀) Z) ∧
  w₀ 0 = -(1 / Real.sqrt 2) * ψ_check₀ 0 ∧
  w₀ 1 = (1 / Real.sqrt 2) * ψ_check₀ 1 ∧
  θ_check₀ 0 = 0 ∧
  θ_check₀ 1 = 0

lemma isCase4Mode_def (ε σ k_perp Ra₀ : ℝ) (w₀ ψ_check₀ θ_check₀ : ℝ → ℝ) :
    IsCase4Mode ε σ k_perp Ra₀ w₀ ψ_check₀ θ_check₀ ↔
      (∀ Z ∈ Ioo (0 : ℝ) 1, deriv w₀ Z = 0) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        deriv ψ_check₀ Z = ((k_perp ^ 2 / ε ^ ((3 : ℝ) / 2) * Ra₀) / σ) * θ_check₀ Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1, -w₀ Z = (1 / σ) * deriv (deriv θ_check₀) Z) ∧
      w₀ 0 = -(1 / Real.sqrt 2) * ψ_check₀ 0 ∧
      w₀ 1 = (1 / Real.sqrt 2) * ψ_check₀ 1 ∧
      θ_check₀ 0 = 0 ∧
      θ_check₀ 1 = 0 := Iff.rfl

/-- Rescaled critical Rayleigh number `Ra_hat₀ = 24 * √2` for Case (iv)
(Section 3.4, Eq. (3.18)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case4RaHat₀ : ℝ := 24 * Real.sqrt 2

/-- Unscaled critical reduced Rayleigh number `Ra₀ = 24 * √2 * ε ^ (3/2) / k_⊥ ^ 2` for Case (iv)
(Section 3.4, Eq. (3.18)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case4Ra₀ (ε k_perp : ℝ) : ℝ :=
  24 * Real.sqrt 2 * ε ^ ((3 : ℝ) / 2) / k_perp ^ 2

@[simp]
lemma case4RaHat₀_apply : case4RaHat₀ = 24 * Real.sqrt 2 := rfl

@[simp]
lemma case4Ra₀_apply (ε k_perp : ℝ) :
    case4Ra₀ ε k_perp = 24 * Real.sqrt 2 * ε ^ ((3 : ℝ) / 2) / k_perp ^ 2 := rfl

/-- Positivity of `case4Ra₀ ε k_⊥` for `ε > 0` and `k_⊥ ≠ 0`. -/
theorem case4Ra₀_pos {ε k_perp : ℝ} (hε : 0 < ε) (hk : k_perp ≠ 0) :
    0 < case4Ra₀ ε k_perp := by
  rw [case4Ra₀_apply]
  exact div_pos
    (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) (Real.rpow_pos_of_pos hε _))
    (sq_pos_of_ne_zero hk)

/-- Case (iv) vertical velocity eigenfunction `w₀ Z = A` (Section 3.4, Eq. (3.17a)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case4W₀ (A : ℝ) (_Z : ℝ) : ℝ := A

/-- Case (iv) unscaled streamfunction eigenfunction
`ψ₀ Z = A * (Ra₀ / ε ^ 2) * (-Z ^ 3 / 6 + Z ^ 2 / 4 - 1 / 24)` (Section 3.4, Eq. (3.17b)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case4Psi₀ (A ε k_perp : ℝ) (Z : ℝ) : ℝ :=
  A * (case4Ra₀ ε k_perp / ε ^ 2) * (-Z ^ 3 / 6 + Z ^ 2 / 4 - 1 / 24)

/-- Case (iv) rescaled streamfunction eigenfunction
`ψ_check₀ Z = 24 * √2 * A * (-Z ^ 3 / 6 + Z ^ 2 / 4 - 1 / 24)`
(Section 3.4, Eqs. (3.16)–(3.18)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case4PsiCheck₀ (A : ℝ) (Z : ℝ) : ℝ :=
  24 * Real.sqrt 2 * A * (-Z ^ 3 / 6 + Z ^ 2 / 4 - 1 / 24)

/-- Case (iv) unscaled temperature eigenfunction `θ₀ Z = (σ * A / (2 * ε ^ 2)) * Z * (1 - Z)`
(Section 3.4, Eq. (3.17c)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case4Theta₀ (A ε σ : ℝ) (Z : ℝ) : ℝ :=
  (σ * A / (2 * ε ^ 2)) * Z * (1 - Z)

/-- Case (iv) rescaled temperature eigenfunction `θ_check₀ Z = (σ * A / 2) * Z * (1 - Z)`
(Section 3.4, Eqs. (3.16)–(3.18)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def case4ThetaCheck₀ (A σ : ℝ) (Z : ℝ) : ℝ :=
  (σ * A / 2) * Z * (1 - Z)

@[simp]
lemma case4W₀_apply (A Z : ℝ) : case4W₀ A Z = A := rfl

@[simp]
lemma case4Psi₀_apply (A ε k_perp Z : ℝ) :
    case4Psi₀ A ε k_perp Z =
      A * (case4Ra₀ ε k_perp / ε ^ 2) * (-Z ^ 3 / 6 + Z ^ 2 / 4 - 1 / 24) := rfl

@[simp]
lemma case4PsiCheck₀_apply (A Z : ℝ) :
    case4PsiCheck₀ A Z = 24 * Real.sqrt 2 * A * (-Z ^ 3 / 6 + Z ^ 2 / 4 - 1 / 24) := rfl

@[simp]
lemma case4Theta₀_apply (A ε σ Z : ℝ) :
    case4Theta₀ A ε σ Z = (σ * A / (2 * ε ^ 2)) * Z * (1 - Z) := rfl

@[simp]
lemma case4ThetaCheck₀_apply (A σ Z : ℝ) :
    case4ThetaCheck₀ A σ Z = (σ * A / 2) * Z * (1 - Z) := rfl

/-- Scaling relation `case4Psi₀ A ε k_⊥ Z = k_⊥ ^ (-2) * ε ^ (-1/2) * case4PsiCheck₀ A Z`
for `ε > 0` and `k_⊥ ≠ 0`. -/
theorem case4Psi₀_eq_rescaled {ε k_perp : ℝ} (hε : 0 < ε) (hk : k_perp ≠ 0) (A Z : ℝ) :
    case4Psi₀ A ε k_perp Z =
      k_perp ^ (-2 : ℤ) * ε ^ (-(1 : ℝ) / 2) * case4PsiCheck₀ A Z := by
  have heps_nhalf : ε ^ (-(1 : ℝ) / 2) = (ε ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hε)]
  have heps32 : ε ^ ((3 : ℝ) / 2) = ε * ε ^ ((1 : ℝ) / 2) := by
    calc ε ^ ((3 : ℝ) / 2)
        = ε ^ ((1 : ℝ) + (1 : ℝ) / 2) := by norm_num
      _ = ε ^ (1 : ℝ) * ε ^ ((1 : ℝ) / 2) := Real.rpow_add hε 1 ((1 : ℝ) / 2)
      _ = ε * ε ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
  have heps_half_sq : (ε ^ ((1 : ℝ) / 2)) ^ 2 = ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hε)]
    norm_num
  have hk_zpow : k_perp ^ (-2 : ℤ) = (k_perp ^ 2)⁻¹ := by norm_cast
  have heps_half_ne : ε ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  rw [case4Psi₀_apply, case4PsiCheck₀_apply, case4Ra₀_apply, hk_zpow, heps_nhalf, heps32]
  field_simp [hε.ne', hk, heps_half_ne]
  rw [heps_half_sq]

/-- Scaling relation `case4Theta₀ A ε σ Z = ε ^ (-2) * case4ThetaCheck₀ A σ Z` for `ε ≠ 0`. -/
theorem case4Theta₀_eq_rescaled {ε : ℝ} (hε : ε ≠ 0) (A σ Z : ℝ) :
    case4Theta₀ A ε σ Z = ε ^ (-2 : ℤ) * case4ThetaCheck₀ A σ Z := by
  have heps_zpow : ε ^ (-2 : ℤ) = (ε ^ 2)⁻¹ := by norm_cast
  rw [case4Theta₀_apply, case4ThetaCheck₀_apply, heps_zpow]
  field_simp [pow_ne_zero 2 hε]

private lemma hasDerivAt_case4PsiCheck₀ (A Z : ℝ) :
    HasDerivAt (case4PsiCheck₀ A) (12 * Real.sqrt 2 * A * Z * (1 - Z)) Z := by
  have hp3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * Z ^ 2) Z := hasDerivAt_pow 3 Z
  have hp2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * Z ^ 1) Z := hasDerivAt_pow 2 Z
  have hpoly := (((hp3.neg.div_const 6).add (hp2.div_const 4)).sub_const (1 / 24 : ℝ)).const_mul
    (24 * Real.sqrt 2 * A)
  convert hpoly using 1
  · ext t
    simp [case4PsiCheck₀_apply]
  · ring

private lemma deriv2_case4ThetaCheck₀ (A σ Z : ℝ) :
    deriv (deriv (case4ThetaCheck₀ A σ)) Z = -σ * A := by
  have hd1 : ∀ t : ℝ, HasDerivAt (case4ThetaCheck₀ A σ) ((σ * A / 2) * (1 - 2 * t)) t := by
    intro t
    have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub hid using 1
      ring
    convert ((hid.const_mul (σ * A / 2)).mul hsub) using 1
    · ext s
      simp [case4ThetaCheck₀_apply]
    · ring
  have hd1_eq : deriv (case4ThetaCheck₀ A σ) = fun t : ℝ ↦ (σ * A / 2) * (1 - 2 * t) :=
    funext fun t ↦ (hd1 t).deriv
  rw [hd1_eq]
  have hd2 : HasDerivAt (fun t : ℝ ↦ (σ * A / 2) * (1 - 2 * t)) ((σ * A / 2) * (-2)) Z := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) Z := by
      convert (hasDerivAt_const Z (1 : ℝ)).sub ((hasDerivAt_id Z).const_mul (2 : ℝ)) using 1
      · ext t
        simp
      · ring
    exact hlin.const_mul (σ * A / 2)
  rw [hd2.deriv]
  ring

/-- Forward verification for Case (iv) (Section 3.4, Eqs. (3.16)–(3.18)): for any amplitude `A`,
`ε > 0`, `σ ≠ 0`, and `k_⊥ ≠ 0`, `(case4W₀ A, case4PsiCheck₀ A, case4ThetaCheck₀ A σ)` solves the
Case (iv) boundary-value problem with `Ra₀ = case4Ra₀ ε k_⊥`. -/
theorem isCase4Mode_eigenfunction {ε σ k_perp : ℝ} (hε : 0 < ε) (hσ : σ ≠ 0) (hk : k_perp ≠ 0)
    (A : ℝ) :
    IsCase4Mode ε σ k_perp (case4Ra₀ ε k_perp)
      (case4W₀ A) (case4PsiCheck₀ A) (case4ThetaCheck₀ A σ) := by
  have heps32_ne : ε ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have hk2_ne : k_perp ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z _
    exact deriv_const Z A
  · intro Z _
    rw [(hasDerivAt_case4PsiCheck₀ A Z).deriv, case4ThetaCheck₀_apply, case4Ra₀_apply]
    field_simp [hσ, heps32_ne, hk2_ne]
    ring
  · intro Z _
    rw [deriv2_case4ThetaCheck₀, case4W₀_apply]
    field_simp [hσ]
  · rw [case4W₀_apply, case4PsiCheck₀_apply]
    field_simp [hsqrt2]
    ring
  · rw [case4W₀_apply, case4PsiCheck₀_apply]
    field_simp [hsqrt2]
    ring
  · simp [case4ThetaCheck₀_apply]
  · simp [case4ThetaCheck₀_apply]

/-- Necessity and uniqueness for Case (iv) (Section 3.4, Eqs. (3.16)–(3.18)): any nontrivial
twice-differentiable solution `(w₀, ψ_check₀, θ_check₀)` for `ε > 0`, `σ ≠ 0`, and `k_⊥ ≠ 0` has
`Ra₀ = case4Ra₀ ε k_⊥` and agrees on `[0, 1]` with `(case4W₀ A, case4PsiCheck₀ A,
case4ThetaCheck₀ A σ)` for a unique nonzero amplitude `A = w₀ 0`. -/
theorem exists_amplitude_of_isCase4Mode {ε σ k_perp Ra₀ : ℝ}
    (hε : 0 < ε) (hσ : σ ≠ 0) (hk : k_perp ≠ 0)
    {w₀ ψ_check₀ θ_check₀ : ℝ → ℝ}
    (hw_cont : ContinuousOn w₀ (Icc 0 1))
    (hw_diff : DifferentiableOn ℝ w₀ (Ioo 0 1))
    (hψ_cont : ContinuousOn ψ_check₀ (Icc 0 1))
    (hψ_diff : DifferentiableOn ℝ ψ_check₀ (Ioo 0 1))
    (hθ1 : Differentiable ℝ θ_check₀)
    (hθ2 : Differentiable ℝ (deriv θ_check₀))
    (hmode : IsCase4Mode ε σ k_perp Ra₀ w₀ ψ_check₀ θ_check₀)
    (hnontriv : ∃ Z ∈ Icc (0 : ℝ) 1, w₀ Z ≠ 0) :
    ∃ A : ℝ, A ≠ 0 ∧
      Ra₀ = case4Ra₀ ε k_perp ∧
      (∀ Z ∈ Icc (0 : ℝ) 1, w₀ Z = case4W₀ A Z) ∧
      (∀ Z ∈ Icc (0 : ℝ) 1, ψ_check₀ Z = case4PsiCheck₀ A Z) ∧
      (∀ Z ∈ Icc (0 : ℝ) 1, θ_check₀ Z = case4ThetaCheck₀ A σ Z) := by
  obtain ⟨h1, h2, h3, hb0, hb1, ht0, ht1⟩ := hmode
  let A : ℝ := w₀ 0
  have hw_const : ∀ Z ∈ Icc (0 : ℝ) 1, w₀ Z = A :=
    fun Z hZ ↦ eq_const_of_deriv_eq_zero_on_Icc hw_cont hw_diff h1 Z hZ
  have hA_ne : A ≠ 0 := by
    intro hA0
    obtain ⟨Z, hZ, hwZ⟩ := hnontriv
    exact hwZ (by rw [hw_const Z hZ, hA0])
  have hd2θ : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv (deriv θ_check₀) Z = -σ * A := by
    intro Z hZ
    have h3Z := h3 Z hZ
    rw [hw_const Z ⟨le_of_lt hZ.1, le_of_lt hZ.2⟩] at h3Z
    field_simp [hσ] at h3Z ⊢
    linarith
  have hdθ_aff : ∀ Z ∈ Icc (0 : ℝ) 1, deriv θ_check₀ Z = deriv θ_check₀ 0 + (-σ * A) * Z :=
    eq_affine_of_deriv_eq_const_on_Icc hθ2.continuous.continuousOn hθ2.differentiableOn hd2θ
  have hθ_quad : ∀ Z ∈ Icc (0 : ℝ) 1,
      θ_check₀ Z = θ_check₀ 0 + deriv θ_check₀ 0 * Z + (-σ * A) * Z ^ 2 / 2 :=
    eq_quadratic_of_deriv_eq_affine_on_Icc hθ1.continuous.continuousOn hθ1.differentiableOn
      (fun Z hZ ↦ hdθ_aff Z ⟨le_of_lt hZ.1, le_of_lt hZ.2⟩)
  have hdθ0 : deriv θ_check₀ 0 = σ * A / 2 := by
    have h1_eq := hθ_quad 1 ⟨zero_le_one, le_rfl⟩
    rw [ht0, ht1] at h1_eq
    linarith
  have hθ_eq : ∀ Z ∈ Icc (0 : ℝ) 1, θ_check₀ Z = case4ThetaCheck₀ A σ Z := by
    intro Z hZ
    rw [hθ_quad Z hZ, ht0, hdθ0, case4ThetaCheck₀_apply]
    ring
  let c : ℝ := (k_perp ^ 2 / ε ^ ((3 : ℝ) / 2) * Ra₀) * A / 2
  have hdψ : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv ψ_check₀ Z = c * Z * (1 - Z) := by
    intro Z hZ
    rw [h2 Z hZ, hθ_eq Z ⟨le_of_lt hZ.1, le_of_lt hZ.2⟩, case4ThetaCheck₀_apply]
    dsimp only [c]
    field_simp [hσ]
  have hψ_cub : ∀ Z ∈ Icc (0 : ℝ) 1,
      ψ_check₀ Z = ψ_check₀ 0 + c * (Z ^ 2 / 2 - Z ^ 3 / 3) :=
    eq_cubic_of_deriv_eq_quadratic_on_Icc hψ_cont hψ_diff hdψ
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hψ0 : ψ_check₀ 0 = -Real.sqrt 2 * A := by
    have hb0' : A = -(1 / Real.sqrt 2) * ψ_check₀ 0 := hb0
    field_simp [hsqrt2] at hb0' ⊢
    linarith
  have hψ1 : ψ_check₀ 1 = Real.sqrt 2 * A := by
    have hb1' : A = (1 / Real.sqrt 2) * ψ_check₀ 1 := by
      rw [← hw_const 1 ⟨zero_le_one, le_rfl⟩, hb1]
    field_simp [hsqrt2] at hb1' ⊢
    linarith
  have hc_eq : c = 12 * Real.sqrt 2 * A := by
    have h1_eq := hψ_cub 1 ⟨zero_le_one, le_rfl⟩
    rw [hψ1, hψ0] at h1_eq
    linarith
  have heps32_ne : ε ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have hk2_ne : k_perp ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hRa_eq : Ra₀ = case4Ra₀ ε k_perp := by
    dsimp only [c] at hc_eq
    have hprod : A * ((k_perp ^ 2 / ε ^ ((3 : ℝ) / 2) * Ra₀) / 2 - 12 * Real.sqrt 2) = 0 := by
      linarith
    have hzero : (k_perp ^ 2 / ε ^ ((3 : ℝ) / 2) * Ra₀) / 2 - 12 * Real.sqrt 2 = 0 :=
      (mul_eq_zero.mp hprod).resolve_left hA_ne
    rw [case4Ra₀_apply]
    field_simp [heps32_ne, hk2_ne] at hzero ⊢
    linarith
  refine ⟨A, hA_ne, hRa_eq, hw_const, ?_, hθ_eq⟩
  intro Z hZ
  rw [hψ_cub Z hZ, hψ0, hc_eq, case4PsiCheck₀_apply]
  ring

/-- Full characterization (`↔`) of nontrivial twice-differentiable Case (iv) modes on `[0, 1]`
(Section 3.4, Eqs. (3.16)–(3.18)). -/
theorem isCase4Mode_iff {ε σ k_perp Ra₀ : ℝ}
    (hε : 0 < ε) (hσ : σ ≠ 0) (hk : k_perp ≠ 0)
    {w₀ ψ_check₀ θ_check₀ : ℝ → ℝ}
    (hw_cont : ContinuousOn w₀ (Icc 0 1))
    (hw_diff : DifferentiableOn ℝ w₀ (Ioo 0 1))
    (hψ_cont : ContinuousOn ψ_check₀ (Icc 0 1))
    (hψ_diff : DifferentiableOn ℝ ψ_check₀ (Ioo 0 1))
    (hθ1 : Differentiable ℝ θ_check₀)
    (hθ2 : Differentiable ℝ (deriv θ_check₀))
    (hnontriv : ∃ Z ∈ Icc (0 : ℝ) 1, w₀ Z ≠ 0) :
    IsCase4Mode ε σ k_perp Ra₀ w₀ ψ_check₀ θ_check₀ ↔
      ∃ A : ℝ, A ≠ 0 ∧
        Ra₀ = case4Ra₀ ε k_perp ∧
        (∀ Z ∈ Icc (0 : ℝ) 1, w₀ Z = case4W₀ A Z) ∧
        (∀ Z ∈ Icc (0 : ℝ) 1, ψ_check₀ Z = case4PsiCheck₀ A Z) ∧
        (∀ Z ∈ Icc (0 : ℝ) 1, θ_check₀ Z = case4ThetaCheck₀ A σ Z) := by
  refine ⟨fun hmode ↦
    exists_amplitude_of_isCase4Mode hε hσ hk hw_cont hw_diff hψ_cont hψ_diff hθ1 hθ2 hmode hnontriv,
    ?_⟩
  rintro ⟨A, _, rfl, hw_eq, hψ_eq, hθ_eq⟩
  obtain ⟨h1, h2, h3, hb0, hb1, ht0, ht1⟩ := isCase4Mode_eigenfunction hε hσ hk A
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z hZ
    have heq : w₀ =ᶠ[nhds Z] case4W₀ A := by
      filter_upwards [Ioo_mem_nhds hZ.1 hZ.2] with x hx
      exact hw_eq x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    rw [heq.deriv_eq, h1 Z hZ]
  · intro Z hZ
    have heq : ψ_check₀ =ᶠ[nhds Z] case4PsiCheck₀ A := by
      filter_upwards [Ioo_mem_nhds hZ.1 hZ.2] with x hx
      exact hψ_eq x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    rw [heq.deriv_eq, h2 Z hZ, hθ_eq Z ⟨le_of_lt hZ.1, le_of_lt hZ.2⟩]
  · intro Z hZ
    have heq : θ_check₀ =ᶠ[nhds Z] case4ThetaCheck₀ A σ := by
      filter_upwards [Ioo_mem_nhds hZ.1 hZ.2] with x hx
      exact hθ_eq x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hd_eq : deriv θ_check₀ =ᶠ[nhds Z] deriv (case4ThetaCheck₀ A σ) :=
      heq.deriv
    rw [hw_eq Z ⟨le_of_lt hZ.1, le_of_lt hZ.2⟩, hd_eq.deriv_eq, h3 Z hZ]
  · rw [hw_eq 0 ⟨le_rfl, zero_le_one⟩, hψ_eq 0 ⟨le_rfl, zero_le_one⟩, hb0]
  · rw [hw_eq 1 ⟨zero_le_one, le_rfl⟩, hψ_eq 1 ⟨zero_le_one, le_rfl⟩, hb1]
  · rw [hθ_eq 0 ⟨le_rfl, zero_le_one⟩, ht0]
  · rw [hθ_eq 1 ⟨zero_le_one, le_rfl⟩, ht1]

end Papers.arxiv_2501_01543

end

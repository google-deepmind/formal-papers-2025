module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bayon, P. Fortuny Ayuso, P. J.
   Garcia-Nieto, J. M. Grau, M. M. Ruiz, "Optimal control of counter-terrorism tactics",
   arXiv:2501.08706, https://arxiv.org/abs/2501.08706, DOI:
   https://doi.org/10.1016/j.amc.2018.11.022. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08706.Model

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv

/-!
# Optimal Controls, Switching Point, and Section 5.1 Sign Erratum

Formalization of the interior optimal controls (`Section 6.2` L1165--1201 and `Section 5.1`
Eq. `(39)`), second-order control convexity, constrained Pontryagin Hamiltonian minimization
over `controlSet = [0, ∞) × [0, ∞)`, the fire-control switching point `x^S` (`Section 3`
L275--282 and `Section 5.1` L567--582), and the compiled-TeX exponential-sign discrepancy in
Eq. `(39)` for Bayón--Fortuny Ayuso--García-Nieto--Grau--Ruiz, *"Optimal Control of
Counter-Terrorism Tactics"* (`arXiv:2501.08706`).

## Main declarations

- `Papers.arxiv_2501_08706.optWater`, `Papers.arxiv_2501_08706.optFire`,
  `Papers.arxiv_2501_08706.optFirePos`: closed-form interior water and fire controls and the
  nonnegatively projected fire control `max 0 (optFire p t x lam)`.
- `Papers.arxiv_2501_08706.optWater_nonneg`, `Papers.arxiv_2501_08706.optWater_pos`,
  `Papers.arxiv_2501_08706.optFire_nonneg_iff`, `Papers.arxiv_2501_08706.optFire_le_zero_iff`,
  `Papers.arxiv_2501_08706.optFire_pos_iff`: positivity and switching-sign equivalences for the
  interior controls.
- `Papers.arxiv_2501_08706.hasDerivAt_linearHamiltonian_u_deriv`,
  `Papers.arxiv_2501_08706.hasDerivAt_quadHamiltonian_u_deriv`,
  `Papers.arxiv_2501_08706.hasDerivAt_linearHamiltonian_v_deriv`,
  `Papers.arxiv_2501_08706.hasDerivAt_quadHamiltonian_v_deriv`,
  `Papers.arxiv_2501_08706.deriv2_linearHamiltonian_u_ge`,
  `Papers.arxiv_2501_08706.deriv2_quadHamiltonian_u_ge`,
  `Papers.arxiv_2501_08706.deriv2_linearHamiltonian_v_ge`,
  `Papers.arxiv_2501_08706.deriv2_quadHamiltonian_v_ge`,
  `Papers.arxiv_2501_08706.strictConvexOn_linearHamiltonian_controlSet`,
  `Papers.arxiv_2501_08706.strictConvexOn_quadHamiltonian_controlSet`: second partial derivatives,
  strict positivity bounds, and strict control convexity of the linear and quadratic Hamiltonians.
- `Papers.arxiv_2501_08706.hasDerivAt_linearHamiltonian_u_eq_zero_iff`,
  `Papers.arxiv_2501_08706.hasDerivAt_linearHamiltonian_v_eq_zero_iff`,
  `Papers.arxiv_2501_08706.deriv_linearHamiltonian_u_eq_zero_iff`,
  `Papers.arxiv_2501_08706.deriv_quadHamiltonian_u_eq_zero_iff`,
  `Papers.arxiv_2501_08706.deriv_linearHamiltonian_v_eq_zero_iff`,
  `Papers.arxiv_2501_08706.deriv_quadHamiltonian_v_eq_zero_iff`: first-order stationarity
  equivalences for interior controls.
- `Papers.arxiv_2501_08706.isMinOn_linearHamiltonian_controlSet`,
  `Papers.arxiv_2501_08706.isMinOn_quadHamiltonian_controlSet`,
  `Papers.arxiv_2501_08706.linearHamiltonian_lt_of_ne`,
  `Papers.arxiv_2501_08706.quadHamiltonian_lt_of_ne`,
  `Papers.arxiv_2501_08706.minimizedHamiltonian_linearCost_eq`,
  `Papers.arxiv_2501_08706.minimizedHamiltonian_quadCost_eq`,
  `Papers.arxiv_2501_08706.bddBelow_linearHamiltonian_image`,
  `Papers.arxiv_2501_08706.bddBelow_pontryaginHamiltonian_linearCost_image`,
  `Papers.arxiv_2501_08706.bddBelow_quadHamiltonian_image`,
  `Papers.arxiv_2501_08706.bddBelow_pontryaginHamiltonian_quadCost_image`: global constrained
  minimization, strict uniqueness on `controlSet`, and exact evaluations of
  `Dynamics.minimizedHamiltonian`.
- `Papers.arxiv_2501_08706.switchingPoint`, `Papers.arxiv_2501_08706.switchingPoint_pos`,
  `Papers.arxiv_2501_08706.le_switchingPoint_iff`,
  `Papers.arxiv_2501_08706.lt_switchingPoint_iff`,
  `Papers.arxiv_2501_08706.optFirePos_eq_zero_of_le_switchingPoint`,
  `Papers.arxiv_2501_08706.optFirePos_pos_of_switchingPoint_lt`,
  `Papers.arxiv_2501_08706.baseCase_switchingPoint_eq`,
  `Papers.arxiv_2501_08706.baseCase_switching_regimes_witness`: switching point `x^S`, activation
  regimes, and Table 1 value `1 / 16`.
- `Papers.arxiv_2501_08706.paperVoptWrong`,
  `Papers.arxiv_2501_08706.erratum_eqVopt_sign_counterexample`: compiled-TeX Section 5.1 sign
  discrepancy in Eq. `(39)` and failure of optimality at `baseCase`.

## Source correspondence

- `20181002-terror-pfa-LUIS.tex` (Section 3 L275--282; Section 5.1
  Eq. `(39)` L549--555 and switching point L564--582; Section 6.2 L1156--1201).

## Formalization Notes

- Section 5.1 Eq. `(39)` (L549--555) and its rewritten form (L564--565) write `e^{-rt}`
  instead of `e^{rt}` (and L560, L564--565 omit the `1/4` factor, while L553, L565, L571, L575,
  L579 write `\nu` for `\gamma`). Because `e^{-rt}` and `e^{rt}` are both positive, the sign test
  for `v^*(t) ≤ 0` still yields the exact switching threshold `x^S = (ρ k / γ)^{1/(1-α)} = 1/16`,
  but the printed formula `paperVoptWrong` fails `H_v = 0` and fails Hamiltonian minimization
  (`erratum_eqVopt_sign_counterexample` at `baseCase`, `t = 1`, `x = 1`, `lam = 1`).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2501_08706

open Dynamics

/-! ### Optimal interior controls and sign characterizations -/

/-- Unconstrained optimal water control `u⁰(t, x, λ) = (√(2 β λ e^{rt} x^θ + 1) - 1) / 2`
solving `H_u = 0` (Section 6.2 L1185--1186). -/
@[expose] noncomputable def optWater (p : CounterTerrorParams) (t x lam : ℝ) : ℝ :=
  (Real.sqrt (2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ + 1) - 1) / 2

/-- Definitional unfolding of `optWater`. -/
lemma optWater_def (p : CounterTerrorParams) :
    optWater p = fun t x lam ↦
      (Real.sqrt (2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ + 1) - 1) / 2 :=
  rfl

/-- Pointwise evaluation of `optWater`. -/
@[simp, grind =]
lemma optWater_apply (p : CounterTerrorParams) (t x lam : ℝ) :
    optWater p t x lam =
      (Real.sqrt (2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ + 1) - 1) / 2 :=
  rfl

/-- At zero costate `lam = 0`, the optimal water control vanishes identically. -/
lemma optWater_lam_zero (p : CounterTerrorParams) (t x : ℝ) : optWater p t x 0 = 0 := by
  simp [optWater_apply]

/-- Nonnegativity of `optWater` for `p.β ≥ 0`, `x ≥ 0`, and `lam ≥ 0`. -/
theorem optWater_nonneg (p : CounterTerrorParams) (t : ℝ) {x lam : ℝ}
    (hβ : 0 ≤ p.β) (hx : 0 ≤ x) (hlam : 0 ≤ lam) :
    0 ≤ optWater p t x lam := by
  rw [optWater_apply]
  have hrad : 1 ≤ 2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ + 1 := by
    have hterm : 0 ≤ 2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ := by
      have hxθ : 0 ≤ x ^ p.θ := Real.rpow_nonneg hx p.θ
      have hexp : 0 ≤ Real.exp (p.r * t) := (Real.exp_pos _).le
      positivity
    linarith
  have hsqrt : 1 ≤ Real.sqrt (2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ + 1) :=
    Real.one_le_sqrt.mpr hrad
  linarith

/-- Strict positivity of `optWater` when `p.β > 0`, `x > 0`, and `lam > 0`. -/
theorem optWater_pos (p : CounterTerrorParams) (t : ℝ) {x lam : ℝ}
    (hβ : 0 < p.β) (hx : 0 < x) (hlam : 0 < lam) :
    0 < optWater p t x lam := by
  rw [optWater_apply]
  have hrad : 1 < 2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ + 1 := by
    have hxθ : 0 < x ^ p.θ := Real.rpow_pos_of_pos hx p.θ
    have hexp : 0 < Real.exp (p.r * t) := Real.exp_pos _
    have hterm : 0 < 2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ := by positivity
    linarith
  have hsqrt : 1 < Real.sqrt (2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ + 1) := by
    rw [Real.lt_sqrt zero_le_one]
    linarith
  linarith

/-- The optimal water control always lies strictly above `-1` when `p.β ≥ 0`, `x ≥ 0`, `lam ≥ 0`. -/
lemma neg_one_lt_optWater (p : CounterTerrorParams) (t : ℝ) {x lam : ℝ}
    (hβ : 0 ≤ p.β) (hx : 0 ≤ x) (hlam : 0 ≤ lam) :
    -1 < optWater p t x lam := by
  linarith [optWater_nonneg p t hβ hx hlam]

/-- Unconstrained interior fire control `v⁰(t, x, λ)` solving `H_v = 0` (Section 6.2 L1187--1189;
see also Section 5.1 with corrected `e^{rt}` exponent). -/
@[expose] noncomputable def optFire (p : CounterTerrorParams) (t x lam : ℝ) : ℝ :=
  (Real.sqrt ((p.k * lam * p.ρ * Real.exp (p.r * t) * x ^ p.α - 2) ^ 2 +
      8 * p.γ * lam * x * Real.exp (p.r * t)) -
    p.k * lam * p.ρ * Real.exp (p.r * t) * x ^ p.α - 2) / 4

/-- Definitional unfolding of `optFire`. -/
lemma optFire_def (p : CounterTerrorParams) :
    optFire p = fun t x lam ↦
      (Real.sqrt ((p.k * lam * p.ρ * Real.exp (p.r * t) * x ^ p.α - 2) ^ 2 +
          8 * p.γ * lam * x * Real.exp (p.r * t)) -
        p.k * lam * p.ρ * Real.exp (p.r * t) * x ^ p.α - 2) / 4 :=
  rfl

/-- Pointwise evaluation of `optFire`. -/
@[simp, grind =]
lemma optFire_apply (p : CounterTerrorParams) (t x lam : ℝ) :
    optFire p t x lam =
      (Real.sqrt ((p.k * lam * p.ρ * Real.exp (p.r * t) * x ^ p.α - 2) ^ 2 +
          8 * p.γ * lam * x * Real.exp (p.r * t)) -
        p.k * lam * p.ρ * Real.exp (p.r * t) * x ^ p.α - 2) / 4 :=
  rfl

/-- At zero costate `lam = 0`, the interior fire control vanishes identically. -/
lemma optFire_lam_zero (p : CounterTerrorParams) (t x : ℝ) : optFire p t x 0 = 0 := by
  rw [optFire_apply]
  have hsq : ((-2 : ℝ) ^ 2) = 4 := by norm_num
  have hsqrt : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [mul_zero, zero_mul, zero_sub, add_zero, hsq, hsqrt, sub_zero]
  norm_num

/-- Nonnegativity of `optFire` at zero costate `lam = 0`. -/
lemma optFire_nonneg_of_lam_zero (p : CounterTerrorParams) (t x : ℝ) :
    0 ≤ optFire p t x 0 := by
  rw [optFire_lam_zero]

/-- Under `lam > 0`, `p.γ > 0`, `x > 0`, the unconstrained fire control satisfies `-1 < optFire`. -/
theorem neg_one_lt_optFire (p : CounterTerrorParams) (t : ℝ) {x lam : ℝ}
    (hlam : 0 < lam) (hγ : 0 < p.γ) (hx : 0 < x) :
    -1 < optFire p t x lam := by
  rw [optFire_apply]
  set A : ℝ := p.k * lam * p.ρ * Real.exp (p.r * t) * x ^ p.α
  have hC : 0 < 8 * p.γ * lam * x * Real.exp (p.r * t) := by
    have hexp : 0 < Real.exp (p.r * t) := Real.exp_pos _
    positivity
  have hlt : A - 2 < Real.sqrt ((A - 2) ^ 2 + 8 * p.γ * lam * x * Real.exp (p.r * t)) := by
    have h1 : A - 2 ≤ |A - 2| := le_abs_self _
    have h2 : |A - 2| = Real.sqrt ((A - 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    have h3 : Real.sqrt ((A - 2) ^ 2) <
        Real.sqrt ((A - 2) ^ 2 + 8 * p.γ * lam * x * Real.exp (p.r * t)) :=
      Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ hC)
    linarith
  linarith

private lemma optFire_radicand_eq (p : CounterTerrorParams) (t x lam : ℝ) :
    (p.k * lam * p.ρ * Real.exp (p.r * t) * x ^ p.α - 2) ^ 2 +
        8 * p.γ * lam * x * Real.exp (p.r * t) =
      (p.k * lam * p.ρ * Real.exp (p.r * t) * x ^ p.α + 2) ^ 2 -
        8 * lam * Real.exp (p.r * t) * (p.ρ * p.k * x ^ p.α - p.γ * x) := by
  ring

private lemma optFire_A_nonneg (p : CounterTerrorParams) (t : ℝ) {x lam : ℝ}
    (hlam : 0 ≤ lam) (hx : 0 ≤ x) (hk : 0 ≤ p.k) (hρ : 0 ≤ p.ρ) :
    0 ≤ p.k * lam * p.ρ * Real.exp (p.r * t) * x ^ p.α := by
  have hxα : 0 ≤ x ^ p.α := Real.rpow_nonneg hx p.α
  have hexp : 0 ≤ Real.exp (p.r * t) := (Real.exp_pos _).le
  positivity

/-- Sign characterization of `0 ≤ optFire` for `lam > 0`: the unconstrained fire control is
nonnegative iff `ρ k x^α ≤ γ x`. -/
theorem optFire_nonneg_iff (p : CounterTerrorParams) (t : ℝ) {x lam : ℝ}
    (hlam : 0 < lam) (hx : 0 < x) (hk : 0 ≤ p.k) (hρ : 0 ≤ p.ρ) :
    0 ≤ optFire p t x lam ↔ p.ρ * p.k * x ^ p.α ≤ p.γ * x := by
  rw [optFire_apply]
  set A : ℝ := p.k * lam * p.ρ * Real.exp (p.r * t) * x ^ p.α
  set rad : ℝ := (A - 2) ^ 2 + 8 * p.γ * lam * x * Real.exp (p.r * t)
  have hA : 0 ≤ A := optFire_A_nonneg p t hlam.le hx.le hk hρ
  have hA2 : 0 < A + 2 := by linarith
  have hrad_eq : rad = (A + 2) ^ 2 -
      8 * lam * Real.exp (p.r * t) * (p.ρ * p.k * x ^ p.α - p.γ * x) :=
    optFire_radicand_eq p t x lam
  have hcoef : 0 < 8 * lam * Real.exp (p.r * t) := by
    have hexp : 0 < Real.exp (p.r * t) := Real.exp_pos _
    positivity
  have hstep1 : 0 ≤ (Real.sqrt rad - A - 2) / 4 ↔ A + 2 ≤ Real.sqrt rad := by
    constructor <;> intro h <;> linarith
  rw [hstep1, Real.le_sqrt' hA2, hrad_eq]
  constructor <;> intro h
  · have hmul : 8 * lam * Real.exp (p.r * t) * (p.ρ * p.k * x ^ p.α - p.γ * x) ≤ 0 := by linarith
    have hsub : p.ρ * p.k * x ^ p.α - p.γ * x ≤ 0 :=
      nonpos_of_mul_nonpos_right hmul hcoef
    linarith
  · have hsub : p.ρ * p.k * x ^ p.α - p.γ * x ≤ 0 := sub_nonpos.mpr h
    have hmul : 8 * lam * Real.exp (p.r * t) * (p.ρ * p.k * x ^ p.α - p.γ * x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoef.le hsub
    linarith

/-- Sign characterization of `optFire ≤ 0` for `lam > 0`: the unconstrained fire control is
nonpositive iff `γ x ≤ ρ k x^α` (`Section 5.1` L567--573). -/
theorem optFire_le_zero_iff (p : CounterTerrorParams) (t : ℝ) {x lam : ℝ}
    (hlam : 0 < lam) (hx : 0 < x) (hk : 0 ≤ p.k) (hρ : 0 ≤ p.ρ) :
    optFire p t x lam ≤ 0 ↔ p.γ * x ≤ p.ρ * p.k * x ^ p.α := by
  rw [optFire_apply]
  set A : ℝ := p.k * lam * p.ρ * Real.exp (p.r * t) * x ^ p.α
  set rad : ℝ := (A - 2) ^ 2 + 8 * p.γ * lam * x * Real.exp (p.r * t)
  have hA : 0 ≤ A := optFire_A_nonneg p t hlam.le hx.le hk hρ
  have hA2 : 0 ≤ A + 2 := by linarith
  have hrad_eq : rad = (A + 2) ^ 2 -
      8 * lam * Real.exp (p.r * t) * (p.ρ * p.k * x ^ p.α - p.γ * x) :=
    optFire_radicand_eq p t x lam
  have hcoef : 0 < 8 * lam * Real.exp (p.r * t) := by
    have hexp : 0 < Real.exp (p.r * t) := Real.exp_pos _
    positivity
  have hstep1 : (Real.sqrt rad - A - 2) / 4 ≤ 0 ↔ Real.sqrt rad ≤ A + 2 := by
    constructor <;> intro h <;> linarith
  rw [hstep1, Real.sqrt_le_left hA2, hrad_eq]
  constructor <;> intro h
  · have hmul : 0 ≤ 8 * lam * Real.exp (p.r * t) * (p.ρ * p.k * x ^ p.α - p.γ * x) := by linarith
    have hsub : 0 ≤ p.ρ * p.k * x ^ p.α - p.γ * x :=
      nonneg_of_mul_nonneg_right hmul hcoef
    linarith
  · have hsub : 0 ≤ p.ρ * p.k * x ^ p.α - p.γ * x := sub_nonneg.mpr h
    have hmul : 0 ≤ 8 * lam * Real.exp (p.r * t) * (p.ρ * p.k * x ^ p.α - p.γ * x) :=
      mul_nonneg hcoef.le hsub
    linarith

/-- Strict positivity characterization of `optFire` for `lam > 0`: `0 < optFire ↔ ρ k x^α < γ x`. -/
theorem optFire_pos_iff (p : CounterTerrorParams) (t : ℝ) {x lam : ℝ}
    (hlam : 0 < lam) (hx : 0 < x) (hk : 0 ≤ p.k) (hρ : 0 ≤ p.ρ) :
    0 < optFire p t x lam ↔ p.ρ * p.k * x ^ p.α < p.γ * x := by
  rw [← not_le, optFire_le_zero_iff p t hlam hx hk hρ, not_le]

/-- Nonnegatively projected optimal fire control `max 0 (optFire p t x lam)` on `[0, ∞)`. -/
@[expose] noncomputable def optFirePos (p : CounterTerrorParams) (t x lam : ℝ) : ℝ :=
  max 0 (optFire p t x lam)

/-- Definitional unfolding of `optFirePos`. -/
lemma optFirePos_def (p : CounterTerrorParams) :
    optFirePos p = fun t x lam ↦ max 0 (optFire p t x lam) :=
  rfl

/-- Pointwise evaluation of `optFirePos`. -/
@[simp, grind =]
lemma optFirePos_apply (p : CounterTerrorParams) (t x lam : ℝ) :
    optFirePos p t x lam = max 0 (optFire p t x lam) :=
  rfl

/-- Nonnegativity of the projected fire control `optFirePos`. -/
theorem optFirePos_nonneg (p : CounterTerrorParams) (t x lam : ℝ) :
    0 ≤ optFirePos p t x lam :=
  le_max_left 0 (optFire p t x lam)

/-- At zero costate `lam = 0`, the projected fire control vanishes identically. -/
lemma optFirePos_lam_zero (p : CounterTerrorParams) (t x : ℝ) : optFirePos p t x 0 = 0 := by
  rw [optFirePos_apply, optFire_lam_zero, max_self]

/-! ### Control second derivatives, convexity, and first-order equations -/

private lemma quadHamiltonian_eq_linearHamiltonian_add (p : CounterTerrorParams)
    (t x u v lam : ℝ) :
    quadHamiltonian p t x u v lam =
      linearHamiltonian p t x u v lam + (p.c * x ^ 2 - p.c * x) * Real.exp (-p.r * t) := by
  simp only [quadHamiltonian_apply, linearHamiltonian_apply]
  ring

private lemma deriv_quadHamiltonian_u_eq (p : CounterTerrorParams) (t x u v lam : ℝ) :
    deriv (fun z ↦ quadHamiltonian p t x z v lam) u =
      deriv (fun z ↦ linearHamiltonian p t x z v lam) u := by
  have hfun : (fun z ↦ quadHamiltonian p t x z v lam) =
      fun z ↦ linearHamiltonian p t x z v lam + (p.c * x ^ 2 - p.c * x) * Real.exp (-p.r * t) :=
    funext fun z ↦ quadHamiltonian_eq_linearHamiltonian_add p t x z v lam
  rw [hfun, deriv_add_const]

private lemma deriv_quadHamiltonian_v_eq (p : CounterTerrorParams) (t x u v lam : ℝ) :
    deriv (fun z ↦ quadHamiltonian p t x u z lam) v =
      deriv (fun z ↦ linearHamiltonian p t x u z lam) v := by
  have hfun : (fun z ↦ quadHamiltonian p t x u z lam) =
      fun z ↦ linearHamiltonian p t x u z lam + (p.c * x ^ 2 - p.c * x) * Real.exp (-p.r * t) :=
    funext fun z ↦ quadHamiltonian_eq_linearHamiltonian_add p t x u z lam
  rw [hfun, deriv_add_const]

private lemma hasDerivAt_deriv_u_formula (p : CounterTerrorParams) (t x : ℝ) {u : ℝ} (hu : -1 < u)
    (lam : ℝ) :
    HasDerivAt (fun s ↦ 2 * s * Real.exp (-p.r * t) - p.β * lam * x ^ p.θ / (1 + s))
      (2 * Real.exp (-p.r * t) + p.β * lam * x ^ p.θ / (1 + u) ^ 2) u := by
  have h1u : 1 + u ≠ 0 := by linarith
  have hlin1 :
      HasDerivAt (fun s : ℝ ↦ 2 * s * Real.exp (-p.r * t)) (2 * Real.exp (-p.r * t)) u := by
    have hd := ((hasDerivAt_id' u).const_mul 2).mul_const (Real.exp (-p.r * t))
    exact hd.congr_deriv (by ring)
  have hadd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 u := (hasDerivAt_id' u).const_add 1
  have hinv : HasDerivAt (fun s : ℝ ↦ (1 + s)⁻¹) (-(1 : ℝ) / (1 + u) ^ 2) u :=
    hadd1.inv h1u
  have hquot : HasDerivAt (fun s : ℝ ↦ p.β * lam * x ^ p.θ / (1 + s))
      (p.β * lam * x ^ p.θ * (-(1 : ℝ) / (1 + u) ^ 2)) u := by
    simpa only [div_eq_mul_inv] using hinv.const_mul (p.β * lam * x ^ p.θ)
  refine (hlin1.sub hquot).congr_deriv ?_
  ring

private lemma hasDerivAt_deriv_v_formula (p : CounterTerrorParams) (t x : ℝ) {v : ℝ} (hv : -1 < v)
    (lam : ℝ) :
    HasDerivAt
      (fun s ↦ 2 * s * Real.exp (-p.r * t) + lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + s)))
      (2 * Real.exp (-p.r * t) + lam * p.γ * x / (1 + v) ^ 2) v := by
  have h1v : 1 + v ≠ 0 := by linarith
  have hlin1 :
      HasDerivAt (fun s : ℝ ↦ 2 * s * Real.exp (-p.r * t)) (2 * Real.exp (-p.r * t)) v := by
    have hd := ((hasDerivAt_id' v).const_mul 2).mul_const (Real.exp (-p.r * t))
    exact hd.congr_deriv (by ring)
  have hadd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 v := (hasDerivAt_id' v).const_add 1
  have hinv : HasDerivAt (fun s : ℝ ↦ (1 + s)⁻¹) (-(1 : ℝ) / (1 + v) ^ 2) v :=
    hadd1.inv h1v
  have hquot : HasDerivAt (fun s : ℝ ↦ p.γ * x / (1 + s))
      (p.γ * x * (-(1 : ℝ) / (1 + v) ^ 2)) v := by
    simpa only [div_eq_mul_inv] using hinv.const_mul (p.γ * x)
  have htail : HasDerivAt (fun s : ℝ ↦ lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + s)))
      (lam * (0 - p.γ * x * (-(1 : ℝ) / (1 + v) ^ 2))) v :=
    ((hasDerivAt_const v (p.k * p.ρ * x ^ p.α)).sub hquot).const_mul lam
  refine (hlin1.add htail).congr_deriv ?_
  ring

/-- Second partial derivative `H_{uu}` of `linearHamiltonian` for `-1 < u` (Section 6.2
L1173--1174). -/
theorem hasDerivAt_linearHamiltonian_u_deriv (p : CounterTerrorParams) (t x : ℝ) {u : ℝ}
    (hu : -1 < u) (v lam : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun z ↦ linearHamiltonian p t x z v lam) s)
      (2 * Real.exp (-p.r * t) + p.β * lam * x ^ p.θ / (1 + u) ^ 2) u := by
  have hev : (fun s ↦ deriv (fun z ↦ linearHamiltonian p t x z v lam) s) =ᶠ[𝓝 u]
      fun s ↦ 2 * s * Real.exp (-p.r * t) - p.β * lam * x ^ p.θ / (1 + s) := by
    filter_upwards [Ioi_mem_nhds hu] with s hs
    exact (hasDerivAt_linearHamiltonian_u p t x hs v lam).deriv
  exact (hasDerivAt_deriv_u_formula p t x hu lam).congr_of_eventuallyEq hev

/-- Second partial derivative `H_{uu}` of `quadHamiltonian` for `-1 < u` (Section 6.2
L1173--1174). -/
theorem hasDerivAt_quadHamiltonian_u_deriv (p : CounterTerrorParams) (t x : ℝ) {u : ℝ}
    (hu : -1 < u) (v lam : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun z ↦ quadHamiltonian p t x z v lam) s)
      (2 * Real.exp (-p.r * t) + p.β * lam * x ^ p.θ / (1 + u) ^ 2) u := by
  have hfun : (fun s ↦ deriv (fun z ↦ quadHamiltonian p t x z v lam) s) =
      fun s ↦ deriv (fun z ↦ linearHamiltonian p t x z v lam) s :=
    funext fun s ↦ deriv_quadHamiltonian_u_eq p t x s v lam
  rw [hfun]
  exact hasDerivAt_linearHamiltonian_u_deriv p t x hu v lam

/-- Second partial derivative `H_{vv}` of `linearHamiltonian` for `-1 < v` (Section 6.2
L1175--1176). -/
theorem hasDerivAt_linearHamiltonian_v_deriv (p : CounterTerrorParams) (t x u : ℝ) {v : ℝ}
    (hv : -1 < v) (lam : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun z ↦ linearHamiltonian p t x u z lam) s)
      (2 * Real.exp (-p.r * t) + lam * p.γ * x / (1 + v) ^ 2) v := by
  have hev : (fun s ↦ deriv (fun z ↦ linearHamiltonian p t x u z lam) s) =ᶠ[𝓝 v]
      fun s ↦ 2 * s * Real.exp (-p.r * t) + lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + s)) := by
    filter_upwards [Ioi_mem_nhds hv] with s hs
    exact (hasDerivAt_linearHamiltonian_v p t x u hs lam).deriv
  exact (hasDerivAt_deriv_v_formula p t x hv lam).congr_of_eventuallyEq hev

/-- Second partial derivative `H_{vv}` of `quadHamiltonian` for `-1 < v` (Section 6.2
L1175--1176). -/
theorem hasDerivAt_quadHamiltonian_v_deriv (p : CounterTerrorParams) (t x u : ℝ) {v : ℝ}
    (hv : -1 < v) (lam : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun z ↦ quadHamiltonian p t x u z lam) s)
      (2 * Real.exp (-p.r * t) + lam * p.γ * x / (1 + v) ^ 2) v := by
  have hfun : (fun s ↦ deriv (fun z ↦ quadHamiltonian p t x u z lam) s) =
      fun s ↦ deriv (fun z ↦ linearHamiltonian p t x u z lam) s :=
    funext fun s ↦ deriv_quadHamiltonian_v_eq p t x u s lam
  rw [hfun]
  exact hasDerivAt_linearHamiltonian_v_deriv p t x u hv lam

/-- Positivity and lower bound `H_{uu} ≥ 2 e^{-rt} > 0` for `linearHamiltonian` on `(-1, ∞)`
(Section 6.2 L1173--1174). -/
theorem deriv2_linearHamiltonian_u_ge (p : CounterTerrorParams) (t : ℝ) {x u lam : ℝ}
    (hβ : 0 ≤ p.β) (hx : 0 ≤ x) (hlam : 0 ≤ lam) (hu : -1 < u) (v : ℝ) :
    0 < 2 * Real.exp (-p.r * t) ∧
      2 * Real.exp (-p.r * t) ≤ deriv^[2] (fun z ↦ linearHamiltonian p t x z v lam) u := by
  rw [Function.iterate_succ_apply, Function.iterate_one,
    (hasDerivAt_linearHamiltonian_u_deriv p t x hu v lam).deriv]
  have hexp : 0 < Real.exp (-p.r * t) := Real.exp_pos _
  have hxθ : 0 ≤ x ^ p.θ := Real.rpow_nonneg hx p.θ
  have hnonneg : 0 ≤ p.β * lam * x ^ p.θ / (1 + u) ^ 2 := by positivity
  exact ⟨by positivity, le_add_of_nonneg_right hnonneg⟩

/-- Positivity and lower bound `H_{uu} ≥ 2 e^{-rt} > 0` for `quadHamiltonian` on `(-1, ∞)`. -/
theorem deriv2_quadHamiltonian_u_ge (p : CounterTerrorParams) (t : ℝ) {x u lam : ℝ}
    (hβ : 0 ≤ p.β) (hx : 0 ≤ x) (hlam : 0 ≤ lam) (hu : -1 < u) (v : ℝ) :
    0 < 2 * Real.exp (-p.r * t) ∧
      2 * Real.exp (-p.r * t) ≤ deriv^[2] (fun z ↦ quadHamiltonian p t x z v lam) u := by
  have hfun : (fun z ↦ deriv (fun w ↦ quadHamiltonian p t x w v lam) z) =
      fun z ↦ deriv (fun w ↦ linearHamiltonian p t x w v lam) z :=
    funext fun z ↦ deriv_quadHamiltonian_u_eq p t x z v lam
  simpa only [Function.iterate_succ_apply, Function.iterate_one, hfun] using
    deriv2_linearHamiltonian_u_ge p t hβ hx hlam hu v

/-- Positivity and lower bound `H_{vv} ≥ 2 e^{-rt} > 0` for `linearHamiltonian` on `(-1, ∞)`
(Section 6.2 L1175--1176). -/
theorem deriv2_linearHamiltonian_v_ge (p : CounterTerrorParams) (t : ℝ) {x v lam : ℝ}
    (hγ : 0 ≤ p.γ) (hx : 0 ≤ x) (hlam : 0 ≤ lam) (hv : -1 < v) (u : ℝ) :
    0 < 2 * Real.exp (-p.r * t) ∧
      2 * Real.exp (-p.r * t) ≤ deriv^[2] (fun z ↦ linearHamiltonian p t x u z lam) v := by
  rw [Function.iterate_succ_apply, Function.iterate_one,
    (hasDerivAt_linearHamiltonian_v_deriv p t x u hv lam).deriv]
  have hexp : 0 < Real.exp (-p.r * t) := Real.exp_pos _
  have hnonneg : 0 ≤ lam * p.γ * x / (1 + v) ^ 2 := by positivity
  exact ⟨by positivity, le_add_of_nonneg_right hnonneg⟩

/-- Positivity and lower bound `H_{vv} ≥ 2 e^{-rt} > 0` for `quadHamiltonian` on `(-1, ∞)`. -/
theorem deriv2_quadHamiltonian_v_ge (p : CounterTerrorParams) (t : ℝ) {x v lam : ℝ}
    (hγ : 0 ≤ p.γ) (hx : 0 ≤ x) (hlam : 0 ≤ lam) (hv : -1 < v) (u : ℝ) :
    0 < 2 * Real.exp (-p.r * t) ∧
      2 * Real.exp (-p.r * t) ≤ deriv^[2] (fun z ↦ quadHamiltonian p t x u z lam) v := by
  have hfun : (fun z ↦ deriv (fun w ↦ quadHamiltonian p t x u w lam) z) =
      fun z ↦ deriv (fun w ↦ linearHamiltonian p t x u w lam) z :=
    funext fun z ↦ deriv_quadHamiltonian_v_eq p t x u z lam
  simpa only [Function.iterate_succ_apply, Function.iterate_one, hfun] using
    deriv2_linearHamiltonian_v_ge p t hγ hx hlam hv u

/-- Joint strict convexity of `(u, v) ↦ linearHamiltonian p t x u v lam` on `controlSet`
(Section 6.2 L1171--1177). -/
theorem strictConvexOn_linearHamiltonian_controlSet (p : CounterTerrorParams) (t : ℝ)
    {x lam : ℝ} (hβ : 0 ≤ p.β) (hγ : 0 ≤ p.γ) (hx : 0 ≤ x) (hlam : 0 ≤ lam) :
    StrictConvexOn ℝ controlSet (fun uv : ℝ × ℝ ↦ linearHamiltonian p t x uv.1 uv.2 lam) := by
  have hc1 : StrictConvexOn ℝ (Ici (0 : ℝ)) (fun u ↦ linearHamiltonian p t x u 0 lam) := by
    refine strictConvexOn_of_deriv2_pos' (convex_Ici 0) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · have hu1 : -1 < u := lt_of_lt_of_le (by norm_num) hu
      exact (hasDerivAt_linearHamiltonian_u p t x hu1 0 lam).continuousAt.continuousWithinAt
    · have hu1 : -1 < u := lt_of_lt_of_le (by norm_num) hu
      obtain ⟨hpos, hge⟩ := deriv2_linearHamiltonian_u_ge p t hβ hx hlam hu1 0
      exact hpos.trans_le hge
  have hc2 : StrictConvexOn ℝ (Ici (0 : ℝ)) (fun v ↦ linearHamiltonian p t x 0 v lam) := by
    refine strictConvexOn_of_deriv2_pos' (convex_Ici 0) (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    · have hv1 : -1 < v := lt_of_lt_of_le (by norm_num) hv
      exact (hasDerivAt_linearHamiltonian_v p t x 0 hv1 lam).continuousAt.continuousWithinAt
    · have hv1 : -1 < v := lt_of_lt_of_le (by norm_num) hv
      obtain ⟨hpos, hge⟩ := deriv2_linearHamiltonian_v_ge p t hγ hx hlam hv1 0
      exact hpos.trans_le hge
  refine ⟨convex_controlSet, ?_⟩
  intro uv₁ huv₁ uv₂ huv₂ hne a b ha hb hab
  have hsep : ∀ u v : ℝ, linearHamiltonian p t x u v lam =
      linearHamiltonian p t x u 0 lam + linearHamiltonian p t x 0 v lam -
        linearHamiltonian p t x 0 0 lam := by
    intro u v
    simp only [linearHamiltonian_apply, flow_apply]
    ring
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  rw [hsep (a * uv₁.1 + b * uv₂.1) (a * uv₁.2 + b * uv₂.2), hsep uv₁.1 uv₁.2, hsep uv₂.1 uv₂.2]
  have hconst : a * linearHamiltonian p t x 0 0 lam + b * linearHamiltonian p t x 0 0 lam =
      linearHamiltonian p t x 0 0 lam := by
    calc
      a * linearHamiltonian p t x 0 0 lam + b * linearHamiltonian p t x 0 0 lam
          = (a + b) * linearHamiltonian p t x 0 0 lam := by ring
      _ = linearHamiltonian p t x 0 0 lam := by rw [hab, one_mul]
  rcases mem_controlSet_iff.mp huv₁ with ⟨hu₁, hv₁⟩
  rcases mem_controlSet_iff.mp huv₂ with ⟨hu₂, hv₂⟩
  have hconv1 : linearHamiltonian p t x (a * uv₁.1 + b * uv₂.1) 0 lam ≤
      a * linearHamiltonian p t x uv₁.1 0 lam + b * linearHamiltonian p t x uv₂.1 0 lam :=
    hc1.convexOn.2 hu₁ hu₂ ha.le hb.le hab
  have hconv2 : linearHamiltonian p t x 0 (a * uv₁.2 + b * uv₂.2) lam ≤
      a * linearHamiltonian p t x 0 uv₁.2 lam + b * linearHamiltonian p t x 0 uv₂.2 lam :=
    hc2.convexOn.2 hv₁ hv₂ ha.le hb.le hab
  by_cases h1 : uv₁.1 = uv₂.1
  · have h2 : uv₁.2 ≠ uv₂.2 := fun h2eq ↦ hne (Prod.ext h1 h2eq)
    have hlt2 := hc2.2 hv₁ hv₂ h2 ha hb hab
    simp only [smul_eq_mul] at hlt2
    linarith
  · have hlt1 := hc1.2 hu₁ hu₂ h1 ha hb hab
    simp only [smul_eq_mul] at hlt1
    linarith

/-- Joint strict convexity of `(u, v) ↦ quadHamiltonian p t x u v lam` on `controlSet`
(Section 6.2 L1171--1177). -/
theorem strictConvexOn_quadHamiltonian_controlSet (p : CounterTerrorParams) (t : ℝ)
    {x lam : ℝ} (hβ : 0 ≤ p.β) (hγ : 0 ≤ p.γ) (hx : 0 ≤ x) (hlam : 0 ≤ lam) :
    StrictConvexOn ℝ controlSet (fun uv : ℝ × ℝ ↦ quadHamiltonian p t x uv.1 uv.2 lam) := by
  have hc := (strictConvexOn_linearHamiltonian_controlSet p t hβ hγ hx hlam).add_const
    ((p.c * x ^ 2 - p.c * x) * Real.exp (-p.r * t))
  refine ⟨hc.1, ?_⟩
  intro uv₁ huv₁ uv₂ huv₂ hne a b ha hb hab
  have hlt := hc.2 huv₁ huv₂ hne ha hb hab
  simp only [Pi.add_apply, smul_eq_mul] at hlt
  simp only [smul_eq_mul, quadHamiltonian_eq_linearHamiltonian_add]
  linarith

/-- First-order equivalence for the water control derivative `H_u = 0` on `(-1, ∞)`
(Section 6.2 L1180, L1185--1186). -/
theorem hasDerivAt_linearHamiltonian_u_eq_zero_iff (p : CounterTerrorParams) (t : ℝ)
    {x u lam : ℝ} (hβ : 0 ≤ p.β) (hlam : 0 ≤ lam) (hx : 0 < x) (hu : -1 < u) :
    2 * u * Real.exp (-p.r * t) - p.β * lam * x ^ p.θ / (1 + u) = 0 ↔ u = optWater p t x lam := by
  have h1u : 0 < 1 + u := by linarith
  have hexp_pos : 0 < Real.exp (p.r * t) := Real.exp_pos _
  have hE : Real.exp (-p.r * t) * Real.exp (p.r * t) = 1 := by
    rw [← Real.exp_add, show -p.r * t + p.r * t = 0 by ring, Real.exp_zero]
  set D : ℝ := 2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ
  have hD : 0 ≤ D := by
    have hxθ : 0 ≤ x ^ p.θ := (Real.rpow_pos_of_pos hx p.θ).le
    positivity
  have hsqrt_sq : Real.sqrt (D + 1) ^ 2 = D + 1 := Real.sq_sqrt (by linarith)
  constructor
  · intro hzero
    have hmul : (2 * u * Real.exp (-p.r * t) - p.β * lam * x ^ p.θ / (1 + u)) *
        (2 * (1 + u) * Real.exp (p.r * t)) = 0 := by
      rw [hzero, zero_mul]
    have hsq : (2 * u + 1) ^ 2 = D + 1 := by
      have hdiv : p.β * lam * x ^ p.θ / (1 + u) * (2 * (1 + u) * Real.exp (p.r * t)) =
          2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ := by
        field_simp [h1u.ne']
      have hexpand : (2 * u + 1) ^ 2 - (D + 1) =
          (2 * u * Real.exp (-p.r * t) - p.β * lam * x ^ p.θ / (1 + u)) *
            (2 * (1 + u) * Real.exp (p.r * t)) := by
        calc
          (2 * u + 1) ^ 2 - (D + 1)
              = 4 * u * (1 + u) * (Real.exp (-p.r * t) * Real.exp (p.r * t)) -
                  2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ := by
                rw [hE]
                dsimp [D]
                ring
          _ = 4 * u * (1 + u) * Real.exp (-p.r * t) * Real.exp (p.r * t) -
                p.β * lam * x ^ p.θ / (1 + u) * (2 * (1 + u) * Real.exp (p.r * t)) := by
              rw [hdiv]; ring
          _ = (2 * u * Real.exp (-p.r * t) - p.β * lam * x ^ p.θ / (1 + u)) *
                (2 * (1 + u) * Real.exp (p.r * t)) := by ring
      linarith
    have hpos2u : 0 < 2 * u + 1 := by
      by_contra hle
      push Not at hle
      have hneg : 1 ≤ -(2 * u + 1) := by
        have hsq1 : 1 ≤ (-(2 * u + 1)) ^ 2 := by
          have : (-(2 * u + 1)) ^ 2 = (2 * u + 1) ^ 2 := by ring
          linarith
        nlinarith
      linarith
    have hsqrt : 2 * u + 1 = Real.sqrt (D + 1) := by
      rw [← Real.sqrt_sq hpos2u.le, hsq]
    rw [optWater_apply]
    linarith
  · intro heq
    rw [heq, optWater_apply]
    have hsqrt_ge : 1 ≤ Real.sqrt (D + 1) := Real.one_le_sqrt.mpr (by linarith)
    have h1u_pos : 0 < 1 + (Real.sqrt (D + 1) - 1) / 2 := by linarith
    have h2u : 2 * ((Real.sqrt (D + 1) - 1) / 2) + 1 = Real.sqrt (D + 1) := by ring
    have hsq : (2 * ((Real.sqrt (D + 1) - 1) / 2) + 1) ^ 2 = D + 1 := by
      rw [h2u, hsqrt_sq]
    have hmul : (2 * ((Real.sqrt (D + 1) - 1) / 2) * Real.exp (-p.r * t) -
          p.β * lam * x ^ p.θ / (1 + (Real.sqrt (D + 1) - 1) / 2)) *
        (2 * (1 + (Real.sqrt (D + 1) - 1) / 2) * Real.exp (p.r * t)) = 0 := by
      have hdiv : p.β * lam * x ^ p.θ / (1 + (Real.sqrt (D + 1) - 1) / 2) *
            (2 * (1 + (Real.sqrt (D + 1) - 1) / 2) * Real.exp (p.r * t)) =
          2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ := by
        field_simp [h1u_pos.ne']
      calc
        (2 * ((Real.sqrt (D + 1) - 1) / 2) * Real.exp (-p.r * t) -
              p.β * lam * x ^ p.θ / (1 + (Real.sqrt (D + 1) - 1) / 2)) *
            (2 * (1 + (Real.sqrt (D + 1) - 1) / 2) * Real.exp (p.r * t))
            = 4 * ((Real.sqrt (D + 1) - 1) / 2) * (1 + (Real.sqrt (D + 1) - 1) / 2) *
                (Real.exp (-p.r * t) * Real.exp (p.r * t)) -
                2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ := by
              rw [← hdiv]; ring
        _ = (2 * ((Real.sqrt (D + 1) - 1) / 2) + 1) ^ 2 - (D + 1) := by
            rw [hE]
            dsimp [D]
            ring
        _ = 0 := sub_eq_zero.mpr hsq
    have hfac_ne : 2 * (1 + (Real.sqrt (D + 1) - 1) / 2) * Real.exp (p.r * t) ≠ 0 := by
      positivity
    exact (mul_eq_zero.mp hmul).resolve_right hfac_ne

/-- First-order equivalence `deriv H_u = 0 ↔ u = optWater` for `linearHamiltonian`. -/
theorem deriv_linearHamiltonian_u_eq_zero_iff (p : CounterTerrorParams) (t : ℝ)
    {x u lam : ℝ} (hβ : 0 ≤ p.β) (hlam : 0 ≤ lam) (hx : 0 < x) (hu : -1 < u) (v : ℝ) :
    deriv (fun s ↦ linearHamiltonian p t x s v lam) u = 0 ↔ u = optWater p t x lam := by
  rw [(hasDerivAt_linearHamiltonian_u p t x hu v lam).deriv]
  exact hasDerivAt_linearHamiltonian_u_eq_zero_iff p t hβ hlam hx hu

/-- First-order equivalence `deriv H_u = 0 ↔ u = optWater` for `quadHamiltonian`. -/
theorem deriv_quadHamiltonian_u_eq_zero_iff (p : CounterTerrorParams) (t : ℝ)
    {x u lam : ℝ} (hβ : 0 ≤ p.β) (hlam : 0 ≤ lam) (hx : 0 < x) (hu : -1 < u) (v : ℝ) :
    deriv (fun s ↦ quadHamiltonian p t x s v lam) u = 0 ↔ u = optWater p t x lam := by
  rw [(hasDerivAt_quadHamiltonian_u p t x hu v lam).deriv]
  exact hasDerivAt_linearHamiltonian_u_eq_zero_iff p t hβ hlam hx hu

/-- First-order equivalence for the fire control derivative `H_v = 0` on `(-1, ∞)`
(Section 6.2 L1181, L1187--1189). -/
theorem hasDerivAt_linearHamiltonian_v_eq_zero_iff (p : CounterTerrorParams) (t : ℝ)
    {x v lam : ℝ} (hγ : 0 < p.γ) (hlam : 0 < lam) (hx : 0 < x) (hv : -1 < v) :
    2 * v * Real.exp (-p.r * t) + lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v)) = 0 ↔
      v = optFire p t x lam := by
  have h1v : 0 < 1 + v := by linarith
  have hexp_pos : 0 < Real.exp (p.r * t) := Real.exp_pos _
  have hE : Real.exp (-p.r * t) * Real.exp (p.r * t) = 1 := by
    rw [← Real.exp_add, show -p.r * t + p.r * t = 0 by ring, Real.exp_zero]
  set A : ℝ := p.k * lam * p.ρ * Real.exp (p.r * t) * x ^ p.α
  set C : ℝ := p.γ * lam * x * Real.exp (p.r * t)
  have hC : 0 < C := by positivity
  have hrad_nonneg : 0 ≤ (A - 2) ^ 2 + 8 * C := by positivity
  have hsqrt_sq : Real.sqrt ((A - 2) ^ 2 + 8 * C) ^ 2 = (A - 2) ^ 2 + 8 * C :=
    Real.sq_sqrt hrad_nonneg
  have hv_form : optFire p t x lam = (Real.sqrt ((A - 2) ^ 2 + 8 * C) - A - 2) / 4 := by
    rw [optFire_apply]
    dsimp [A, C]
    ring_nf
  constructor
  · intro hzero
    have hmul : (2 * v * Real.exp (-p.r * t) + lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v))) *
        (8 * (1 + v) * Real.exp (p.r * t)) = 0 := by
      rw [hzero, zero_mul]
    have hsq : (4 * v + A + 2) ^ 2 = (A - 2) ^ 2 + 8 * C := by
      have hdiv : p.γ * x / (1 + v) * (8 * (1 + v) * Real.exp (p.r * t)) =
          8 * p.γ * x * Real.exp (p.r * t) := by
        field_simp [h1v.ne']
      have h1 : lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v)) *
            (8 * (1 + v) * Real.exp (p.r * t)) =
          8 * (1 + v) * A - 8 * C := by
        have hlin : lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v)) *
              (8 * (1 + v) * Real.exp (p.r * t)) =
            lam * p.k * p.ρ * x ^ p.α * (8 * (1 + v) * Real.exp (p.r * t)) -
              lam * (p.γ * x / (1 + v) * (8 * (1 + v) * Real.exp (p.r * t))) := by ring
        rw [hlin, hdiv]
        dsimp [A, C]
        ring
      have hexpand : (4 * v + A + 2) ^ 2 - ((A - 2) ^ 2 + 8 * C) =
          (2 * v * Real.exp (-p.r * t) + lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v))) *
            (8 * (1 + v) * Real.exp (p.r * t)) := by
        calc
          (4 * v + A + 2) ^ 2 - ((A - 2) ^ 2 + 8 * C)
              = 16 * v * (1 + v) * (Real.exp (-p.r * t) * Real.exp (p.r * t)) +
                  (8 * (1 + v) * A - 8 * C) := by
                rw [hE]; ring
          _ = 2 * v * Real.exp (-p.r * t) * (8 * (1 + v) * Real.exp (p.r * t)) +
                lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v)) *
                  (8 * (1 + v) * Real.exp (p.r * t)) := by
              rw [h1]; ring
          _ = _ := by ring
      linarith
    have hpos4v : 0 < 4 * v + A + 2 := by
      by_contra hle
      push Not at hle
      have hgt : A - 2 < 4 * v + A + 2 := by linarith
      have hnegA : A - 2 < 0 := by linarith
      have hlt_sq : (4 * v + A + 2) ^ 2 < (A - 2) ^ 2 := by nlinarith
      linarith
    have hsqrt : 4 * v + A + 2 = Real.sqrt ((A - 2) ^ 2 + 8 * C) := by
      rw [← Real.sqrt_sq hpos4v.le, hsq]
    rw [hv_form]
    linarith
  · intro heq
    rw [hv_form] at heq
    set v₀ : ℝ := (Real.sqrt ((A - 2) ^ 2 + 8 * C) - A - 2) / 4
    have h1v₀_pos : 0 < 1 + v₀ := by linarith
    have h4v : 4 * v₀ + A + 2 = Real.sqrt ((A - 2) ^ 2 + 8 * C) := by
      dsimp [v₀]; ring
    have hsq : (4 * v₀ + A + 2) ^ 2 = (A - 2) ^ 2 + 8 * C := by
      rw [h4v, hsqrt_sq]
    have hdiv : p.γ * x / (1 + v₀) * (8 * (1 + v₀) * Real.exp (p.r * t)) =
        8 * p.γ * x * Real.exp (p.r * t) := by
      field_simp [h1v₀_pos.ne']
    have h1 : lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v₀)) *
          (8 * (1 + v₀) * Real.exp (p.r * t)) =
        8 * (1 + v₀) * A - 8 * C := by
      have hlin : lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v₀)) *
            (8 * (1 + v₀) * Real.exp (p.r * t)) =
          lam * p.k * p.ρ * x ^ p.α * (8 * (1 + v₀) * Real.exp (p.r * t)) -
            lam * (p.γ * x / (1 + v₀) * (8 * (1 + v₀) * Real.exp (p.r * t))) := by ring
      rw [hlin, hdiv]
      dsimp [A, C]
      ring
    have hmul : (2 * v₀ * Real.exp (-p.r * t) + lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v₀))) *
        (8 * (1 + v₀) * Real.exp (p.r * t)) = 0 := by
      calc
        (2 * v₀ * Real.exp (-p.r * t) + lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v₀))) *
            (8 * (1 + v₀) * Real.exp (p.r * t))
            = 16 * v₀ * (1 + v₀) * (Real.exp (-p.r * t) * Real.exp (p.r * t)) +
                (8 * (1 + v₀) * A - 8 * C) := by
              rw [← h1]; ring
        _ = (4 * v₀ + A + 2) ^ 2 - ((A - 2) ^ 2 + 8 * C) := by
            rw [hE]; ring
        _ = 0 := sub_eq_zero.mpr hsq
    have hfac_ne : 8 * (1 + v₀) * Real.exp (p.r * t) ≠ 0 := by positivity
    rw [heq]
    exact (mul_eq_zero.mp hmul).resolve_right hfac_ne

/-- First-order equivalence `deriv H_v = 0 ↔ v = optFire` for `linearHamiltonian`. -/
theorem deriv_linearHamiltonian_v_eq_zero_iff (p : CounterTerrorParams) (t : ℝ)
    {x v lam : ℝ} (hγ : 0 < p.γ) (hlam : 0 < lam) (hx : 0 < x) (hv : -1 < v) (u : ℝ) :
    deriv (fun s ↦ linearHamiltonian p t x u s lam) v = 0 ↔ v = optFire p t x lam := by
  rw [(hasDerivAt_linearHamiltonian_v p t x u hv lam).deriv]
  exact hasDerivAt_linearHamiltonian_v_eq_zero_iff p t hγ hlam hx hv

/-- First-order equivalence `deriv H_v = 0 ↔ v = optFire` for `quadHamiltonian`. -/
theorem deriv_quadHamiltonian_v_eq_zero_iff (p : CounterTerrorParams) (t : ℝ)
    {x v lam : ℝ} (hγ : 0 < p.γ) (hlam : 0 < lam) (hx : 0 < x) (hv : -1 < v) (u : ℝ) :
    deriv (fun s ↦ quadHamiltonian p t x u s lam) v = 0 ↔ v = optFire p t x lam := by
  rw [(hasDerivAt_quadHamiltonian_v p t x u hv lam).deriv]
  exact hasDerivAt_linearHamiltonian_v_eq_zero_iff p t hγ hlam hx hv

/-! ### Global constrained minimization on `controlSet` and `minimizedHamiltonian` -/

private lemma strictMin_of_deriv2_pos_Ici {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ s ∈ Ici (0 : ℝ), HasDerivAt φ (φ' s) s)
    (hφ' : ∀ s ∈ Ici (0 : ℝ), HasDerivAt φ' (φ'' s) s)
    (hφ'' : ∀ s ∈ Ici (0 : ℝ), 0 < φ'' s)
    {s₀ : ℝ} (hs₀ : 0 ≤ s₀) (hnonneg : 0 ≤ φ' s₀) (hcomp : s₀ = 0 ∨ φ' s₀ = 0) :
    ∀ s ∈ Ici (0 : ℝ), s ≠ s₀ → φ s₀ < φ s := by
  have hmono : StrictMonoOn φ' (Ici (0 : ℝ)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun s hs ↦ (hφ' s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hφ' s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ hφ'' s (interior_subset hs))
  intro s hs hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hzero : φ' s₀ = 0 := hcomp.resolve_left (by linarith [mem_Ici.mp hs])
    have hIcc : Icc s s₀ ⊆ Ici (0 : ℝ) := fun z hz ↦ mem_Ici.mpr ((mem_Ici.mp hs).trans hz.1)
    have hcont : ContinuousOn φ (Icc s s₀) := fun z hz ↦
      (hφ z (hIcc hz)).continuousAt.continuousWithinAt
    have hderiv : ∀ z ∈ Ioo s s₀, HasDerivAt φ (φ' z) z := fun z hz ↦
      hφ z (hIcc (Ioo_subset_Icc_self hz))
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hcont hderiv
    have hξ_mem : ξ ∈ Ici (0 : ℝ) := hIcc (Ioo_subset_Icc_self hξ)
    have hφξ : φ' ξ < 0 := hzero ▸ hmono hξ_mem hs₀ hξ.2
    have hsub_pos : 0 < s₀ - s := sub_pos.mpr hlt
    have heq : φ s₀ - φ s = φ' ξ * (s₀ - s) := by
      field_simp [hsub_pos.ne'] at hslope
      linarith
    have hneg : φ s₀ - φ s < 0 := by rw [heq]; exact mul_neg_of_neg_of_pos hφξ hsub_pos
    linarith
  · have hIcc : Icc s₀ s ⊆ Ici (0 : ℝ) := fun z hz ↦ mem_Ici.mpr (le_trans hs₀ hz.1)
    have hcont : ContinuousOn φ (Icc s₀ s) := fun z hz ↦
      (hφ z (hIcc hz)).continuousAt.continuousWithinAt
    have hderiv : ∀ z ∈ Ioo s₀ s, HasDerivAt φ (φ' z) z := fun z hz ↦
      hφ z (hIcc (Ioo_subset_Icc_self hz))
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hgt hcont hderiv
    have hξ_mem : ξ ∈ Ici (0 : ℝ) := hIcc (Ioo_subset_Icc_self hξ)
    have hφξ : 0 < φ' ξ := hnonneg.trans_lt (hmono hs₀ hξ_mem hξ.1)
    have hsub_pos : 0 < s - s₀ := sub_pos.mpr hgt
    have heq : φ s - φ s₀ = φ' ξ * (s - s₀) := by
      field_simp [hsub_pos.ne'] at hslope
      linarith
    have hpos : 0 < φ s - φ s₀ := by rw [heq]; exact mul_pos hφξ hsub_pos
    linarith

private lemma linearHamiltonian_u_strictMin (p : CounterTerrorParams) (t : ℝ)
    {x lam : ℝ} (hβ : 0 ≤ p.β) (hlam : 0 ≤ lam) (hx : 0 < x) (v₀ : ℝ) :
    ∀ u ∈ Ici (0 : ℝ), u ≠ optWater p t x lam →
      linearHamiltonian p t x (optWater p t x lam) v₀ lam < linearHamiltonian p t x u v₀ lam := by
  let u₀ : ℝ := optWater p t x lam
  have hu₀_nonneg : 0 ≤ u₀ := optWater_nonneg p t hβ hx.le hlam
  have hu₀_gt : -1 < u₀ := by linarith
  have hderiv0 : 2 * u₀ * Real.exp (-p.r * t) - p.β * lam * x ^ p.θ / (1 + u₀) = 0 :=
    (hasDerivAt_linearHamiltonian_u_eq_zero_iff p t hβ hlam hx hu₀_gt).mpr rfl
  refine strictMin_of_deriv2_pos_Ici
    (φ := fun s ↦ linearHamiltonian p t x s v₀ lam)
    (φ' := fun s ↦ 2 * s * Real.exp (-p.r * t) - p.β * lam * x ^ p.θ / (1 + s))
    (φ'' := fun s ↦ 2 * Real.exp (-p.r * t) + p.β * lam * x ^ p.θ / (1 + s) ^ 2)
    (fun s hs ↦ hasDerivAt_linearHamiltonian_u p t x (by linarith [mem_Ici.mp hs]) v₀ lam)
    (fun s hs ↦ hasDerivAt_deriv_u_formula p t x (by linarith [mem_Ici.mp hs]) lam)
    (fun s hs ↦ ?_) hu₀_nonneg (by linarith) (Or.inr hderiv0)
  have hexp : 0 < Real.exp (-p.r * t) := Real.exp_pos _
  have hxθ : 0 ≤ x ^ p.θ := (Real.rpow_pos_of_pos hx p.θ).le
  have hnonneg : 0 ≤ p.β * lam * x ^ p.θ / (1 + s) ^ 2 := by positivity
  linarith

private lemma linearHamiltonian_v_strictMin (p : CounterTerrorParams) (t : ℝ)
    {x lam : ℝ} (hγ : 0 < p.γ) (hρ : 0 ≤ p.ρ) (hk : 0 ≤ p.k) (hlam : 0 ≤ lam) (hx : 0 < x)
    (u₀ : ℝ) :
    ∀ v ∈ Ici (0 : ℝ), v ≠ optFirePos p t x lam →
      linearHamiltonian p t x u₀ (optFirePos p t x lam) lam < linearHamiltonian p t x u₀ v lam := by
  let v₀ : ℝ := optFirePos p t x lam
  have hv₀_nonneg : 0 ≤ v₀ := optFirePos_nonneg p t x lam
  have hv₀_gt : -1 < v₀ := by linarith
  have hcond : 0 ≤ 2 * v₀ * Real.exp (-p.r * t) +
        lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v₀)) ∧
      (v₀ = 0 ∨ 2 * v₀ * Real.exp (-p.r * t) +
        lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v₀)) = 0) := by
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · have hvz : v₀ = 0 := optFirePos_lam_zero p t x
      rw [hvz]
      simp
    · by_cases hpos : 0 < optFire p t x lam
      · have hveq : v₀ = optFire p t x lam := max_eq_right hpos.le
        have hz : 2 * v₀ * Real.exp (-p.r * t) +
            lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v₀)) = 0 :=
          (hasDerivAt_linearHamiltonian_v_eq_zero_iff p t hγ hlam_pos hx hv₀_gt).mpr hveq
        exact ⟨hz.ge, Or.inr hz⟩
      · have hle : optFire p t x lam ≤ 0 := le_of_not_gt hpos
        have hvz : v₀ = 0 := max_eq_left hle
        have hkr : p.γ * x ≤ p.ρ * p.k * x ^ p.α :=
          (optFire_le_zero_iff p t hlam_pos hx hk hρ).mp hle
        have hd_nonneg : 0 ≤ 2 * v₀ * Real.exp (-p.r * t) +
            lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v₀)) := by
          rw [hvz]
          simp only [mul_zero, zero_mul, add_zero, div_one, zero_add]
          exact mul_nonneg hlam_pos.le (by linarith)
        exact ⟨hd_nonneg, Or.inl hvz⟩
  refine strictMin_of_deriv2_pos_Ici
    (φ := fun s ↦ linearHamiltonian p t x u₀ s lam)
    (φ' := fun s ↦ 2 * s * Real.exp (-p.r * t) +
      lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + s)))
    (φ'' := fun s ↦ 2 * Real.exp (-p.r * t) + lam * p.γ * x / (1 + s) ^ 2)
    (fun s hs ↦ hasDerivAt_linearHamiltonian_v p t x u₀ (by linarith [mem_Ici.mp hs]) lam)
    (fun s hs ↦ hasDerivAt_deriv_v_formula p t x (by linarith [mem_Ici.mp hs]) lam)
    (fun s hs ↦ ?_) hv₀_nonneg hcond.1 hcond.2
  have hexp : 0 < Real.exp (-p.r * t) := Real.exp_pos _
  have hnonneg : 0 ≤ lam * p.γ * x / (1 + s) ^ 2 := by positivity
  linarith

private lemma linearHamiltonian_separable_sub (p : CounterTerrorParams) (t x u v u₀ v₀ lam : ℝ) :
    linearHamiltonian p t x u v lam - linearHamiltonian p t x u₀ v₀ lam =
      (linearHamiltonian p t x u v₀ lam - linearHamiltonian p t x u₀ v₀ lam) +
        (linearHamiltonian p t x u₀ v lam - linearHamiltonian p t x u₀ v₀ lam) := by
  simp only [linearHamiltonian_apply, flow_apply]
  ring

/-- Global constrained minimization of `linearHamiltonian` over `controlSet = [0, ∞) × [0, ∞)`
at `(optWater p t x lam, optFirePos p t x lam)` (Section 6.2 L1178--1190 and Section 5.1). -/
theorem isMinOn_linearHamiltonian_controlSet (p : CounterTerrorParams) (t : ℝ)
    {x lam : ℝ} (hβ : 0 ≤ p.β) (hγ : 0 < p.γ) (hρ : 0 ≤ p.ρ) (hk : 0 ≤ p.k)
    (hlam : 0 ≤ lam) (hx : 0 < x) :
    (optWater p t x lam, optFirePos p t x lam) ∈ controlSet ∧
      IsMinOn (fun uv : ℝ × ℝ ↦ linearHamiltonian p t x uv.1 uv.2 lam) controlSet
        (optWater p t x lam, optFirePos p t x lam) := by
  have hmem : (optWater p t x lam, optFirePos p t x lam) ∈ controlSet :=
    mem_controlSet_iff.mpr ⟨optWater_nonneg p t hβ hx.le hlam, optFirePos_nonneg p t x lam⟩
  refine ⟨hmem, fun uv huv ↦ ?_⟩
  rcases mem_controlSet_iff.mp huv with ⟨hu, hv⟩
  have h1 : 0 ≤ linearHamiltonian p t x uv.1 (optFirePos p t x lam) lam -
      linearHamiltonian p t x (optWater p t x lam) (optFirePos p t x lam) lam := by
    by_cases heq : uv.1 = optWater p t x lam
    · rw [heq, sub_self]
    · exact sub_nonneg.mpr (linearHamiltonian_u_strictMin p t hβ hlam hx _ uv.1 hu heq).le
  have h2 : 0 ≤ linearHamiltonian p t x (optWater p t x lam) uv.2 lam -
      linearHamiltonian p t x (optWater p t x lam) (optFirePos p t x lam) lam := by
    by_cases heq : uv.2 = optFirePos p t x lam
    · rw [heq, sub_self]
    · exact sub_nonneg.mpr (linearHamiltonian_v_strictMin p t hγ hρ hk hlam hx _ uv.2 hv heq).le
  have hsub := linearHamiltonian_separable_sub p t x uv.1 uv.2
    (optWater p t x lam) (optFirePos p t x lam) lam
  change linearHamiltonian p t x (optWater p t x lam) (optFirePos p t x lam) lam ≤
    linearHamiltonian p t x uv.1 uv.2 lam
  linarith

/-- Strict uniqueness of the constrained minimizer `(optWater p t x lam, optFirePos p t x lam)`
of `linearHamiltonian` on `controlSet`. -/
theorem linearHamiltonian_lt_of_ne (p : CounterTerrorParams) (t : ℝ)
    {x lam : ℝ} (hβ : 0 ≤ p.β) (hγ : 0 < p.γ) (hρ : 0 ≤ p.ρ) (hk : 0 ≤ p.k)
    (hlam : 0 ≤ lam) (hx : 0 < x) {uv : ℝ × ℝ} (huv : uv ∈ controlSet)
    (hne : uv ≠ (optWater p t x lam, optFirePos p t x lam)) :
    linearHamiltonian p t x (optWater p t x lam) (optFirePos p t x lam) lam <
      linearHamiltonian p t x uv.1 uv.2 lam := by
  rcases mem_controlSet_iff.mp huv with ⟨hu, hv⟩
  have h1 : 0 ≤ linearHamiltonian p t x uv.1 (optFirePos p t x lam) lam -
      linearHamiltonian p t x (optWater p t x lam) (optFirePos p t x lam) lam := by
    by_cases heq : uv.1 = optWater p t x lam
    · rw [heq, sub_self]
    · exact sub_nonneg.mpr (linearHamiltonian_u_strictMin p t hβ hlam hx _ uv.1 hu heq).le
  have h2 : 0 ≤ linearHamiltonian p t x (optWater p t x lam) uv.2 lam -
      linearHamiltonian p t x (optWater p t x lam) (optFirePos p t x lam) lam := by
    by_cases heq : uv.2 = optFirePos p t x lam
    · rw [heq, sub_self]
    · exact sub_nonneg.mpr (linearHamiltonian_v_strictMin p t hγ hρ hk hlam hx _ uv.2 hv heq).le
  have hsub := linearHamiltonian_separable_sub p t x uv.1 uv.2
    (optWater p t x lam) (optFirePos p t x lam) lam
  by_cases heq1 : uv.1 = optWater p t x lam
  · have heq2 : uv.2 ≠ optFirePos p t x lam := fun h ↦ hne (Prod.ext heq1 h)
    have hlt2 := linearHamiltonian_v_strictMin p t hγ hρ hk hlam hx
      (optWater p t x lam) uv.2 hv heq2
    linarith
  · have hlt1 := linearHamiltonian_u_strictMin p t hβ hlam hx
      (optFirePos p t x lam) uv.1 hu heq1
    linarith

/-- Global constrained minimization of `quadHamiltonian` over `controlSet = [0, ∞) × [0, ∞)`
at `(optWater p t x lam, optFirePos p t x lam)` (Section 6.2 L1178--1190). -/
theorem isMinOn_quadHamiltonian_controlSet (p : CounterTerrorParams) (t : ℝ)
    {x lam : ℝ} (hβ : 0 ≤ p.β) (hγ : 0 < p.γ) (hρ : 0 ≤ p.ρ) (hk : 0 ≤ p.k)
    (hlam : 0 ≤ lam) (hx : 0 < x) :
    (optWater p t x lam, optFirePos p t x lam) ∈ controlSet ∧
      IsMinOn (fun uv : ℝ × ℝ ↦ quadHamiltonian p t x uv.1 uv.2 lam) controlSet
        (optWater p t x lam, optFirePos p t x lam) := by
  obtain ⟨hmem, hmin⟩ := isMinOn_linearHamiltonian_controlSet p t hβ hγ hρ hk hlam hx
  refine ⟨hmem, fun uv huv ↦ ?_⟩
  change quadHamiltonian p t x (optWater p t x lam) (optFirePos p t x lam) lam ≤
    quadHamiltonian p t x uv.1 uv.2 lam
  rw [quadHamiltonian_eq_linearHamiltonian_add, quadHamiltonian_eq_linearHamiltonian_add]
  have hle : linearHamiltonian p t x (optWater p t x lam) (optFirePos p t x lam) lam ≤
      linearHamiltonian p t x uv.1 uv.2 lam := hmin huv
  linarith

/-- Strict uniqueness of the constrained minimizer `(optWater p t x lam, optFirePos p t x lam)`
of `quadHamiltonian` on `controlSet`. -/
theorem quadHamiltonian_lt_of_ne (p : CounterTerrorParams) (t : ℝ)
    {x lam : ℝ} (hβ : 0 ≤ p.β) (hγ : 0 < p.γ) (hρ : 0 ≤ p.ρ) (hk : 0 ≤ p.k)
    (hlam : 0 ≤ lam) (hx : 0 < x) {uv : ℝ × ℝ} (huv : uv ∈ controlSet)
    (hne : uv ≠ (optWater p t x lam, optFirePos p t x lam)) :
    quadHamiltonian p t x (optWater p t x lam) (optFirePos p t x lam) lam <
      quadHamiltonian p t x uv.1 uv.2 lam := by
  rw [quadHamiltonian_eq_linearHamiltonian_add, quadHamiltonian_eq_linearHamiltonian_add]
  linarith [linearHamiltonian_lt_of_ne p t hβ hγ hρ hk hlam hx huv hne]

/-- Lower boundedness of the `linearHamiltonian` image over `controlSet`. -/
theorem bddBelow_linearHamiltonian_image (p : CounterTerrorParams) (t : ℝ)
    {x lam : ℝ} (hβ : 0 ≤ p.β) (hγ : 0 < p.γ) (hρ : 0 ≤ p.ρ) (hk : 0 ≤ p.k)
    (hlam : 0 ≤ lam) (hx : 0 < x) :
    BddBelow ((fun uv : ℝ × ℝ ↦ linearHamiltonian p t x uv.1 uv.2 lam) '' controlSet) := by
  obtain ⟨_, hmin⟩ := isMinOn_linearHamiltonian_controlSet p t hβ hγ hρ hk hlam hx
  refine ⟨linearHamiltonian p t x (optWater p t x lam) (optFirePos p t x lam) lam, ?_⟩
  rintro _ ⟨uv, huv, rfl⟩
  exact hmin huv

/-- Lower boundedness of the `pontryaginHamiltonian` image for `linearCost` over `controlSet`. -/
theorem bddBelow_pontryaginHamiltonian_linearCost_image (p : CounterTerrorParams) (t : ℝ)
    {x lam : ℝ} (hβ : 0 ≤ p.β) (hγ : 0 < p.γ) (hρ : 0 ≤ p.ρ) (hk : 0 ≤ p.k)
    (hlam : 0 ≤ lam) (hx : 0 < x) :
    BddBelow ((fun uv : ℝ × ℝ ↦
      pontryaginHamiltonian (vecFlow p) (linearCost p) t x lam uv) '' controlSet) := by
  have hfun : (fun uv : ℝ × ℝ ↦ pontryaginHamiltonian (vecFlow p) (linearCost p) t x lam uv) =
      fun uv ↦ linearHamiltonian p t x uv.1 uv.2 lam :=
    funext (pontryaginHamiltonian_linearCost_eq p t x lam)
  rw [hfun]
  exact bddBelow_linearHamiltonian_image p t hβ hγ hρ hk hlam hx

/-- Lower boundedness of the `quadHamiltonian` image over `controlSet`. -/
theorem bddBelow_quadHamiltonian_image (p : CounterTerrorParams) (t : ℝ)
    {x lam : ℝ} (hβ : 0 ≤ p.β) (hγ : 0 < p.γ) (hρ : 0 ≤ p.ρ) (hk : 0 ≤ p.k)
    (hlam : 0 ≤ lam) (hx : 0 < x) :
    BddBelow ((fun uv : ℝ × ℝ ↦ quadHamiltonian p t x uv.1 uv.2 lam) '' controlSet) := by
  obtain ⟨_, hmin⟩ := isMinOn_quadHamiltonian_controlSet p t hβ hγ hρ hk hlam hx
  refine ⟨quadHamiltonian p t x (optWater p t x lam) (optFirePos p t x lam) lam, ?_⟩
  rintro _ ⟨uv, huv, rfl⟩
  exact hmin huv

/-- Lower boundedness of the `pontryaginHamiltonian` image for `quadCost` over `controlSet`. -/
theorem bddBelow_pontryaginHamiltonian_quadCost_image (p : CounterTerrorParams) (t : ℝ)
    {x lam : ℝ} (hβ : 0 ≤ p.β) (hγ : 0 < p.γ) (hρ : 0 ≤ p.ρ) (hk : 0 ≤ p.k)
    (hlam : 0 ≤ lam) (hx : 0 < x) :
    BddBelow ((fun uv : ℝ × ℝ ↦
      pontryaginHamiltonian (vecFlow p) (quadCost p) t x lam uv) '' controlSet) := by
  have hfun : (fun uv : ℝ × ℝ ↦ pontryaginHamiltonian (vecFlow p) (quadCost p) t x lam uv) =
      fun uv ↦ quadHamiltonian p t x uv.1 uv.2 lam :=
    funext (pontryaginHamiltonian_quadCost_eq p t x lam)
  rw [hfun]
  exact bddBelow_quadHamiltonian_image p t hβ hγ hρ hk hlam hx

/-- Closed-form evaluation of `Dynamics.minimizedHamiltonian` for the linear-cost problem. -/
theorem minimizedHamiltonian_linearCost_eq (p : CounterTerrorParams) (t : ℝ)
    {x lam : ℝ} (hβ : 0 ≤ p.β) (hγ : 0 < p.γ) (hρ : 0 ≤ p.ρ) (hk : 0 ≤ p.k)
    (hlam : 0 ≤ lam) (hx : 0 < x) :
    Dynamics.minimizedHamiltonian (vecFlow p) (linearCost p) controlSet t x lam =
      linearHamiltonian p t x (optWater p t x lam) (optFirePos p t x lam) lam := by
  obtain ⟨hmem, hmin⟩ := isMinOn_linearHamiltonian_controlSet p t hβ hγ hρ hk hlam hx
  have hmin' : IsMinOn (fun uv : ℝ × ℝ ↦
        pontryaginHamiltonian (vecFlow p) (linearCost p) t x lam uv)
      controlSet (optWater p t x lam, optFirePos p t x lam) := by
    simpa only [pontryaginHamiltonian_linearCost_eq] using hmin
  rw [Dynamics.eq_minimizedHamiltonian_of_isMinOn hmem hmin',
    pontryaginHamiltonian_linearCost_eq]

/-- Closed-form evaluation of `Dynamics.minimizedHamiltonian` for the Section 6.2 quadratic-cost
problem (`H⁰(x, λ, t)` in L1192--1200). -/
theorem minimizedHamiltonian_quadCost_eq (p : CounterTerrorParams) (t : ℝ)
    {x lam : ℝ} (hβ : 0 ≤ p.β) (hγ : 0 < p.γ) (hρ : 0 ≤ p.ρ) (hk : 0 ≤ p.k)
    (hlam : 0 ≤ lam) (hx : 0 < x) :
    Dynamics.minimizedHamiltonian (vecFlow p) (quadCost p) controlSet t x lam =
      quadHamiltonian p t x (optWater p t x lam) (optFirePos p t x lam) lam := by
  obtain ⟨hmem, hmin⟩ := isMinOn_quadHamiltonian_controlSet p t hβ hγ hρ hk hlam hx
  have hmin' : IsMinOn (fun uv : ℝ × ℝ ↦
        pontryaginHamiltonian (vecFlow p) (quadCost p) t x lam uv)
      controlSet (optWater p t x lam, optFirePos p t x lam) := by
    simpa only [pontryaginHamiltonian_quadCost_eq] using hmin
  rw [Dynamics.eq_minimizedHamiltonian_of_isMinOn hmem hmin',
    pontryaginHamiltonian_quadCost_eq]

/-! ### Switching point `x^S` and Table 1 value -/

/-- Fire-control switching threshold `x^S = (ρ k / γ)^{1 / (1 - α)}` (Section 3 L275--282 and
Section 5.1 L579). -/
@[expose] noncomputable def switchingPoint (p : CounterTerrorParams) : ℝ :=
  (p.ρ * p.k / p.γ) ^ (1 / (1 - p.α))

/-- Definitional unfolding of `switchingPoint`. -/
lemma switchingPoint_def (p : CounterTerrorParams) :
    switchingPoint p = (p.ρ * p.k / p.γ) ^ (1 / (1 - p.α)) :=
  rfl

/-- Pointwise evaluation of `switchingPoint`. -/
@[simp, grind =]
lemma switchingPoint_apply (p : CounterTerrorParams) :
    switchingPoint p = (p.ρ * p.k / p.γ) ^ (1 / (1 - p.α)) :=
  rfl

/-- Strict positivity of `switchingPoint p` when `p.ρ, p.k, p.γ > 0`. -/
theorem switchingPoint_pos (p : CounterTerrorParams) (hρ : 0 < p.ρ) (hk : 0 < p.k)
    (hγ : 0 < p.γ) :
    0 < switchingPoint p := by
  rw [switchingPoint_apply]
  exact Real.rpow_pos_of_pos (div_pos (mul_pos hρ hk) hγ) _

private lemma switchingPoint_base_eq (p : CounterTerrorParams) (hα : p.α < 1) {x : ℝ}
    (hx : 0 < x) :
    (x ^ (1 - p.α)) ^ (1 / (1 - p.α)) = x := by
  have h1α : 1 - p.α ≠ 0 := (sub_pos.mpr hα).ne'
  rw [← Real.rpow_mul hx.le, mul_one_div_cancel h1α, Real.rpow_one]

/-- Non-strict switching equivalence: `γ x ≤ ρ k x^α ↔ x ≤ switchingPoint p` (Section 5.1
L570--580). -/
theorem le_switchingPoint_iff (p : CounterTerrorParams) (hρ : 0 < p.ρ) (hk : 0 < p.k)
    (hγ : 0 < p.γ) (hα : p.α < 1) {x : ℝ} (hx : 0 < x) :
    p.γ * x ≤ p.ρ * p.k * x ^ p.α ↔ x ≤ switchingPoint p := by
  have h1α_pos : 0 < 1 / (1 - p.α) := div_pos zero_lt_one (sub_pos.mpr hα)
  have hxα_pos : 0 < x ^ p.α := Real.rpow_pos_of_pos hx p.α
  have hx_eq : x = x ^ (1 - p.α) * x ^ p.α := by
    rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have hstep1 : p.γ * x ≤ p.ρ * p.k * x ^ p.α ↔ x ^ (1 - p.α) ≤ p.ρ * p.k / p.γ := by
    calc
      p.γ * x ≤ p.ρ * p.k * x ^ p.α
          ↔ p.γ * x ^ (1 - p.α) * x ^ p.α ≤ p.ρ * p.k * x ^ p.α := by
            nth_rw 1 [hx_eq]
            rw [← mul_assoc p.γ]
      _ ↔ p.γ * x ^ (1 - p.α) ≤ p.ρ * p.k := mul_le_mul_iff_left₀ hxα_pos
      _ ↔ x ^ (1 - p.α) ≤ p.ρ * p.k / p.γ := by
            rw [le_div_iff₀ hγ, mul_comm]
  have hiff := Real.rpow_le_rpow_iff (Real.rpow_nonneg hx.le (1 - p.α))
    (div_pos (mul_pos hρ hk) hγ).le h1α_pos
  rw [switchingPoint_base_eq p hα hx, ← switchingPoint_apply] at hiff
  exact hstep1.trans hiff.symm

/-- Strict switching equivalence: `γ x < ρ k x^α ↔ x < switchingPoint p` (Section 5.1
L570--580). -/
theorem lt_switchingPoint_iff (p : CounterTerrorParams) (hρ : 0 < p.ρ) (hk : 0 < p.k)
    (hγ : 0 < p.γ) (hα : p.α < 1) {x : ℝ} (hx : 0 < x) :
    p.γ * x < p.ρ * p.k * x ^ p.α ↔ x < switchingPoint p := by
  have h1α_pos : 0 < 1 / (1 - p.α) := div_pos zero_lt_one (sub_pos.mpr hα)
  have hxα_pos : 0 < x ^ p.α := Real.rpow_pos_of_pos hx p.α
  have hx_eq : x = x ^ (1 - p.α) * x ^ p.α := by
    rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have hstep1 : p.γ * x < p.ρ * p.k * x ^ p.α ↔ x ^ (1 - p.α) < p.ρ * p.k / p.γ := by
    calc
      p.γ * x < p.ρ * p.k * x ^ p.α
          ↔ p.γ * x ^ (1 - p.α) * x ^ p.α < p.ρ * p.k * x ^ p.α := by
            nth_rw 1 [hx_eq]
            rw [← mul_assoc p.γ]
      _ ↔ p.γ * x ^ (1 - p.α) < p.ρ * p.k := mul_lt_mul_iff_left₀ hxα_pos
      _ ↔ x ^ (1 - p.α) < p.ρ * p.k / p.γ := by
            rw [lt_div_iff₀ hγ, mul_comm]
  have hiff := Real.rpow_lt_rpow_iff (Real.rpow_nonneg hx.le (1 - p.α))
    (div_pos (mul_pos hρ hk) hγ).le h1α_pos
  rw [switchingPoint_base_eq p hα hx, ← switchingPoint_apply] at hiff
  exact hstep1.trans hiff.symm

/-- Below or at the switching point (`x ≤ switchingPoint p`), the optimal constrained fire control
is `0` (Section 3 L278--280 and Section 5.1 L581). -/
theorem optFirePos_eq_zero_of_le_switchingPoint (p : CounterTerrorParams)
    (hp : p.StrictAdmissible) (t : ℝ) {x lam : ℝ} (hlam : 0 ≤ lam) (hx : 0 < x)
    (hxS : x ≤ switchingPoint p) :
    optFirePos p t x lam = 0 := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · exact optFirePos_lam_zero p t x
  · obtain ⟨hadm, hρ, hα, _, _⟩ := (CounterTerrorParams.strictAdmissible_iff p).mp hp
    obtain ⟨_, _, hk, _, _, _, _, _, hγ, _, _⟩ :=
      (CounterTerrorParams.admissible_iff p).mp hadm
    have hkr : p.γ * x ≤ p.ρ * p.k * x ^ p.α :=
      (le_switchingPoint_iff p hρ hk hγ hα hx).mpr hxS
    have hle : optFire p t x lam ≤ 0 :=
      (optFire_le_zero_iff p t hlam_pos hx hk.le hρ.le).mpr hkr
    exact max_eq_left hle

/-- Strictly above the switching point (`switchingPoint p < x`) with `lam > 0`, the optimal fire
control is strictly positive (Section 3 L281--282). -/
theorem optFirePos_pos_of_switchingPoint_lt (p : CounterTerrorParams)
    (hp : p.StrictAdmissible) (t : ℝ) {x lam : ℝ} (hlam : 0 < lam)
    (hxS : switchingPoint p < x) :
    0 < optFirePos p t x lam := by
  obtain ⟨hadm, hρ, hα, _, _⟩ := (CounterTerrorParams.strictAdmissible_iff p).mp hp
  obtain ⟨_, _, hk, _, _, _, _, _, hγ, _, _⟩ :=
    (CounterTerrorParams.admissible_iff p).mp hadm
  have hx : 0 < x := (switchingPoint_pos p hρ hk hγ).trans hxS
  have hnot : ¬ p.γ * x ≤ p.ρ * p.k * x ^ p.α := by
    rw [le_switchingPoint_iff p hρ hk hγ hα hx]
    exact not_le_of_gt hxS
  have hlt : p.ρ * p.k * x ^ p.α < p.γ * x := lt_of_not_ge hnot
  have hpos : 0 < optFire p t x lam :=
    (optFire_pos_iff p t hlam hx hk.le hρ.le).mpr hlt
  exact lt_of_lt_of_le hpos (le_max_right 0 _)

private lemma baseCase_ρ_eq : baseCase.ρ = 1 := rfl
private lemma baseCase_k_eq : baseCase.k = 1 / 20 := rfl
private lemma baseCase_γ_eq : baseCase.γ = 1 / 10 := rfl
private lemma baseCase_α_eq : baseCase.α = 3 / 4 := rfl
private lemma baseCase_r_eq : baseCase.r = 1 / 20 := rfl

/-- Exact Table 1 switching point `switchingPoint baseCase = 1 / 16` (`0.0625`, Section 5.1
L582). -/
theorem baseCase_switchingPoint_eq : switchingPoint baseCase = 1 / 16 := by
  rw [switchingPoint_apply, baseCase_ρ_eq, baseCase_k_eq, baseCase_γ_eq, baseCase_α_eq]
  have hbase : (1 : ℝ) * (1 / 20) / (1 / 10) = 1 / 2 := by norm_num
  have hexp : (1 : ℝ) / (1 - 3 / 4) = ((4 : ℕ) : ℝ) := by norm_num
  rw [hbase, hexp, Real.rpow_natCast]
  norm_num

/-- Non-vacuity witness on `baseCase` (`t = 1`, `lam = 1`) across both switching regimes:
at `x = 1 / 32 ≤ 1 / 16`, fire control shuts off (`optFirePos = 0`) while water is positive;
at `x = 1 > 1 / 16`, both optimal controls are strictly positive and achieve
`Dynamics.minimizedHamiltonian`. -/
theorem baseCase_switching_regimes_witness :
    0 < optWater baseCase 1 (1 / 32) 1 ∧
      optFirePos baseCase 1 (1 / 32) 1 = 0 ∧
      0 < optWater baseCase 1 1 1 ∧
      0 < optFirePos baseCase 1 1 1 ∧
      Dynamics.minimizedHamiltonian (vecFlow baseCase) (linearCost baseCase) controlSet 1 1 1 =
        linearHamiltonian baseCase 1 1
          (optWater baseCase 1 1 1) (optFirePos baseCase 1 1 1) 1 ∧
      Dynamics.minimizedHamiltonian (vecFlow baseCase) (quadCost baseCase) controlSet 1 1 1 =
        quadHamiltonian baseCase 1 1
          (optWater baseCase 1 1 1) (optFirePos baseCase 1 1 1) 1 := by
  have hadm := baseCase_strictAdmissible
  obtain ⟨hstrict, _, _, _, _⟩ := (CounterTerrorParams.strictAdmissible_iff baseCase).mp hadm
  obtain ⟨_, hρ, hk, _, _, _, hβ, _, hγ, _, _⟩ :=
    (CounterTerrorParams.admissible_iff baseCase).mp hstrict
  have hS_le : (1 / 32 : ℝ) ≤ switchingPoint baseCase := by
    rw [baseCase_switchingPoint_eq]; norm_num
  have hS_lt : switchingPoint baseCase < 1 := by
    rw [baseCase_switchingPoint_eq]; norm_num
  refine ⟨optWater_pos baseCase 1 hβ (by norm_num) zero_lt_one,
    optFirePos_eq_zero_of_le_switchingPoint baseCase hadm 1 zero_le_one (by norm_num) hS_le,
    optWater_pos baseCase 1 hβ zero_lt_one zero_lt_one,
    optFirePos_pos_of_switchingPoint_lt baseCase hadm 1 zero_lt_one hS_lt,
    minimizedHamiltonian_linearCost_eq baseCase 1 hβ.le hγ hρ hk.le zero_le_one zero_lt_one,
    minimizedHamiltonian_quadCost_eq baseCase 1 hβ.le hγ hρ hk.le zero_le_one zero_lt_one⟩

/-! ### Compiled-TeX sign erratum in Section 5.1 (Eq. `(39)`) -/

/-- Literal formula printed in Section 5.1 Eq. `(39)` (L549--555) using `e^{-rt}` in place
of `e^{rt}` (with `\nu` identified with `p.γ`). -/
@[expose] noncomputable def paperVoptWrong (p : CounterTerrorParams) (t x lam : ℝ) : ℝ :=
  (Real.sqrt ((p.ρ * p.k * x ^ p.α * lam * Real.exp (-p.r * t) - 2) ^ 2 +
      8 * lam * Real.exp (-p.r * t) * p.γ * x) -
    p.ρ * p.k * x ^ p.α * lam * Real.exp (-p.r * t) - 2) / 4

/-- Definitional unfolding of `paperVoptWrong`. -/
lemma paperVoptWrong_def (p : CounterTerrorParams) :
    paperVoptWrong p = fun t x lam ↦
      (Real.sqrt ((p.ρ * p.k * x ^ p.α * lam * Real.exp (-p.r * t) - 2) ^ 2 +
          8 * lam * Real.exp (-p.r * t) * p.γ * x) -
        p.ρ * p.k * x ^ p.α * lam * Real.exp (-p.r * t) - 2) / 4 :=
  rfl

/-- Pointwise evaluation of `paperVoptWrong`. -/
@[simp, grind =]
lemma paperVoptWrong_apply (p : CounterTerrorParams) (t x lam : ℝ) :
    paperVoptWrong p t x lam =
      (Real.sqrt ((p.ρ * p.k * x ^ p.α * lam * Real.exp (-p.r * t) - 2) ^ 2 +
          8 * lam * Real.exp (-p.r * t) * p.γ * x) -
        p.ρ * p.k * x ^ p.α * lam * Real.exp (-p.r * t) - 2) / 4 :=
  rfl

/-- Counterexample to Section 5.1 Eq. `(39)` (L549--555): at `baseCase`, `t = 1`, `x = 1`,
`lam = 1`, `paperVoptWrong` is strictly positive, yet differs from `optFire`, gives a strictly
negative fire-control derivative `H_v < 0` (so `H_v ≠ 0`), and fails constrained minimization of
both `linearHamiltonian` and `quadHamiltonian` over `controlSet`. -/
theorem erratum_eqVopt_sign_counterexample :
    0 < paperVoptWrong baseCase 1 1 1 ∧
      paperVoptWrong baseCase 1 1 1 ≠ optFire baseCase 1 1 1 ∧
      2 * paperVoptWrong baseCase 1 1 1 * Real.exp (-baseCase.r * 1) +
          1 * (baseCase.k * baseCase.ρ * (1 : ℝ) ^ baseCase.α -
            baseCase.γ * 1 / (1 + paperVoptWrong baseCase 1 1 1)) < 0 ∧
      ¬ IsMinOn (fun uv : ℝ × ℝ ↦ linearHamiltonian baseCase 1 1 uv.1 uv.2 1) controlSet
          (optWater baseCase 1 1 1, paperVoptWrong baseCase 1 1 1) ∧
      ¬ IsMinOn (fun uv : ℝ × ℝ ↦ quadHamiltonian baseCase 1 1 uv.1 uv.2 1) controlSet
          (optWater baseCase 1 1 1, paperVoptWrong baseCase 1 1 1) := by
  set v : ℝ := paperVoptWrong baseCase 1 1 1
  set E : ℝ := Real.exp (-baseCase.r * 1)
  have hE_exp_lt : -baseCase.r * 1 < 0 := by rw [baseCase_r_eq]; norm_num
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_lt : E < 1 := Real.exp_lt_one_iff.mpr hE_exp_lt
  have hv_eq : v = (Real.sqrt ((1 / 20 * E - 2) ^ 2 + 8 / 10 * E) - 1 / 20 * E - 2) / 4 := by
    dsimp only [v]
    rw [paperVoptWrong_apply, baseCase_ρ_eq, baseCase_k_eq, baseCase_γ_eq, Real.one_rpow]
    change (Real.sqrt ((1 * (1 / 20) * 1 * 1 * E - 2) ^ 2 + 8 * 1 * E * (1 / 10) * 1) -
      1 * (1 / 20) * 1 * 1 * E - 2) / 4 = _
    ring_nf
  have hrad_eq : (1 / 20 * E - 2) ^ 2 + 8 / 10 * E = (1 / 20 * E + 2) ^ 2 + 2 / 5 * E := by
    ring
  have hv_pos : 0 < v := by
    rw [hv_eq, hrad_eq]
    have hlt : 1 / 20 * E + 2 < Real.sqrt ((1 / 20 * E + 2) ^ 2 + 2 / 5 * E) := by
      rw [Real.lt_sqrt (by positivity)]
      linarith
    linarith
  have h1v_pos : 0 < 1 + v := by linarith
  have hquad : 2 * v + E * (1 / 20 - (1 / 10) / (1 + v)) = 0 := by
    have h4v : 4 * v + 1 / 20 * E + 2 = Real.sqrt ((1 / 20 * E - 2) ^ 2 + 8 / 10 * E) := by
      rw [hv_eq]; ring
    have hrad_nonneg : 0 ≤ (1 / 20 * E - 2) ^ 2 + 8 / 10 * E := by positivity
    have hsq : (4 * v + 1 / 20 * E + 2) ^ 2 = (1 / 20 * E - 2) ^ 2 + 8 / 10 * E := by
      rw [h4v, Real.sq_sqrt hrad_nonneg]
    have hdiv : (1 / 10 : ℝ) / (1 + v) * (8 * (1 + v)) = 8 / 10 := by
      field_simp [h1v_pos.ne']
    have hmul : (2 * v + E * (1 / 20 - (1 / 10) / (1 + v))) * (8 * (1 + v)) = 0 := by
      calc
        (2 * v + E * (1 / 20 - (1 / 10) / (1 + v))) * (8 * (1 + v))
            = 16 * v * (1 + v) + 8 / 20 * E * (1 + v) -
                E * ((1 / 10 : ℝ) / (1 + v) * (8 * (1 + v))) := by ring
        _ = (4 * v + 1 / 20 * E + 2) ^ 2 - ((1 / 20 * E - 2) ^ 2 + 8 / 10 * E) := by
            rw [hdiv]; ring
        _ = 0 := sub_eq_zero.mpr hsq
    exact (mul_eq_zero.mp hmul).resolve_right (by positivity)
  have hderiv_neg : 2 * v * Real.exp (-baseCase.r * 1) +
      1 * (baseCase.k * baseCase.ρ * (1 : ℝ) ^ baseCase.α - baseCase.γ * 1 / (1 + v)) < 0 := by
    rw [baseCase_k_eq, baseCase_ρ_eq, baseCase_γ_eq, Real.one_rpow]
    change 2 * v * E + 1 * (1 / 20 * 1 * 1 - (1 / 10) * 1 / (1 + v)) < 0
    have htail : 1 / 20 - (1 / 10) / (1 + v) = -(2 * v) / E := by
      rw [eq_div_iff hE_pos.ne']
      linarith
    have hval : 2 * v * E + 1 * (1 / 20 * 1 * 1 - (1 / 10) * 1 / (1 + v)) =
        2 * v * (E ^ 2 - 1) / E := by
      have hsub : 1 / 20 * 1 * 1 - (1 / 10 : ℝ) * 1 / (1 + v) = -(2 * v) / E := by
        simpa only [mul_one] using htail
      rw [hsub]
      field_simp [hE_pos.ne']
      ring
    rw [hval]
    have hE2 : E ^ 2 - 1 < 0 := by nlinarith
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hE2) hE_pos
  have hadm := baseCase_strictAdmissible
  obtain ⟨hstrict, hρ_pos, hα, _, _⟩ :=
    (CounterTerrorParams.strictAdmissible_iff baseCase).mp hadm
  obtain ⟨_, hρ_nonneg, hk, _, _, _, hβ, _, hγ, _, _⟩ :=
    (CounterTerrorParams.admissible_iff baseCase).mp hstrict
  have hne : v ≠ optFire baseCase 1 1 1 := by
    intro heq
    have hz := (hasDerivAt_linearHamiltonian_v_eq_zero_iff baseCase 1 hγ zero_lt_one
      zero_lt_one (by linarith : -1 < v)).mpr heq
    linarith
  have hfire_pos : 0 < optFire baseCase 1 1 1 := by
    have hxS : switchingPoint baseCase < 1 := by
      rw [baseCase_switchingPoint_eq]; norm_num
    have hnot : ¬ baseCase.γ * 1 ≤ baseCase.ρ * baseCase.k * (1 : ℝ) ^ baseCase.α := by
      rw [le_switchingPoint_iff baseCase hρ_pos hk hγ hα (by norm_num)]
      exact not_le_of_gt hxS
    exact (optFire_pos_iff baseCase 1 zero_lt_one zero_lt_one hk.le hρ_nonneg).mpr
      (lt_of_not_ge hnot)
  have hne_pair : (optWater baseCase 1 1 1, v) ≠
      (optWater baseCase 1 1 1, optFirePos baseCase 1 1 1) := by
    intro heq
    have hveq : v = optFirePos baseCase 1 1 1 := congrArg Prod.snd heq
    rw [optFirePos_apply, max_eq_right hfire_pos.le] at hveq
    exact hne hveq
  have hmem : (optWater baseCase 1 1 1, v) ∈ controlSet :=
    mem_controlSet_iff.mpr ⟨optWater_nonneg baseCase 1 hβ.le zero_le_one zero_le_one, hv_pos.le⟩
  have hnot_lin : ¬ IsMinOn (fun uv : ℝ × ℝ ↦ linearHamiltonian baseCase 1 1 uv.1 uv.2 1)
      controlSet (optWater baseCase 1 1 1, v) := by
    intro hmin
    have hlt := linearHamiltonian_lt_of_ne baseCase 1 hβ.le hγ hρ_nonneg hk.le
      zero_le_one zero_lt_one hmem hne_pair
    have hmem_opt : (optWater baseCase 1 1 1, optFirePos baseCase 1 1 1) ∈ controlSet :=
      (isMinOn_linearHamiltonian_controlSet baseCase 1 hβ.le hγ hρ_nonneg hk.le
        zero_le_one zero_lt_one).1
    have hle : linearHamiltonian baseCase 1 1 (optWater baseCase 1 1 1) v 1 ≤
        linearHamiltonian baseCase 1 1 (optWater baseCase 1 1 1) (optFirePos baseCase 1 1 1) 1 :=
      hmin hmem_opt
    dsimp only at hlt
    linarith
  have hnot_quad : ¬ IsMinOn (fun uv : ℝ × ℝ ↦ quadHamiltonian baseCase 1 1 uv.1 uv.2 1)
      controlSet (optWater baseCase 1 1 1, v) := by
    intro hmin
    have hlt := quadHamiltonian_lt_of_ne baseCase 1 hβ.le hγ hρ_nonneg hk.le
      zero_le_one zero_lt_one hmem hne_pair
    have hmem_opt : (optWater baseCase 1 1 1, optFirePos baseCase 1 1 1) ∈ controlSet :=
      (isMinOn_quadHamiltonian_controlSet baseCase 1 hβ.le hγ hρ_nonneg hk.le
        zero_le_one zero_lt_one).1
    have hle : quadHamiltonian baseCase 1 1 (optWater baseCase 1 1 1) v 1 ≤
        quadHamiltonian baseCase 1 1 (optWater baseCase 1 1 1) (optFirePos baseCase 1 1 1) 1 :=
      hmin hmem_opt
    dsimp only at hlt
    linarith
  exact ⟨hv_pos, hne, hderiv_neg, hnot_lin, hnot_quad⟩

attribute [nolint defsWithUnderscore] optWater optFire optFirePos switchingPoint paperVoptWrong

end Papers.arxiv_2501_08706

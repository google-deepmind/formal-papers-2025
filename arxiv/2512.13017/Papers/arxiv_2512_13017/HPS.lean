module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Rajoriya, Prateek Priyaranjan
   Pradhan, Ketan Rajawat, "Hinge-Proximal Stochastic Gradient Methods for Convex Optimization
   with Functional Constraints", arXiv:2512.13017, https://arxiv.org/abs/2512.13017. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13017.ExactPenalty
public import Papers.arxiv_2512_13017.Recurrence

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Hinge-Proximal Stochastic Gradient Descent

Formalization of the baseline Hinge-Proximal Stochastic Gradient Descent (HPS) algorithm,
diminishing step-size schedules, multi-step trajectory API, single-step deterministic and expected
contraction bounds under componentwise and aggregate-only strong convexity, and general recurrence
wrappers for Rajoriya, Pradhan, and Rajawat, *Hinge-Proximal Stochastic Gradient Methods for Convex
Optimization with Functional Constraints* (`arXiv:2512.13017`), proved under standard Lean axioms.
Multi-step convergence rates, feasible-set distance decay, SFO complexity bounds, and non-smooth
strongly convex rates appear in `Papers.arxiv_2512_13017.HPSRates`.

## Main declarations

* `Papers.arxiv_2512_13017.hpsStep`, `Papers.arxiv_2512_13017.hpsPenaltyParam`,
  `Papers.arxiv_2512_13017.hpsTildeL`, `Papers.arxiv_2512_13017.hpsStepsize`,
  `Papers.arxiv_2512_13017.hpsStepsize_eq_reclemStepsize`,
  `Papers.arxiv_2512_13017.hpsAggTildeL`, `Papers.arxiv_2512_13017.hpsAggStepsize`,
  `Papers.arxiv_2512_13017.hpsNonsmoothTildeL`, `Papers.arxiv_2512_13017.hpsNonsmoothStepsize`,
  `Papers.arxiv_2512_13017.hpsTraj`: single-step update, exact-penalty parameter, diminishing
  step-size schedules (with `ℝ≥0` wrappers `hpsStepsizeNN`, `hpsAggStepsizeNN`,
  `hpsNonsmoothStepsizeNN`), and multi-step trajectory of Hinge-Proximal SGD.
* `Papers.arxiv_2512_13017.hpsStep_sq_dist_le`,
  `Papers.arxiv_2512_13017.hpsStep_expected_drift_le`,
  `Papers.arxiv_2512_13017.hpsStep_expected_sq_dist_le`,
  `Papers.arxiv_2512_13017.hpsStep_expected_sq_dist_le_of_aggregate_strongConvexOn`:
  per-iteration deterministic bound, expected drift bound, and expected squared-distance
  contractions under componentwise and aggregate-only strong convexity.
* `Papers.arxiv_2512_13017.hpsTraj_reclem_bound_on`,
  `Papers.arxiv_2512_13017.hpsTraj_reclem_bound`,
  `Papers.arxiv_2512_13017.hpsTraj_smooth_rate`: multi-step recurrence wrappers converting
  single-step expected contractions (including invariant domain subsets) into `O(1 / T + 1 / T ^ 2)`
  trajectory bounds.

## Source correspondence

Read against `arxiv15.tex` (`arXiv:2512.13017`):

* Section 3 (`\eqref{xupdate-sgd}`, lines 393–415): `hpsStep`, `hpsTraj`.
* `\label{hps-thm}`, `\eqref{hps-proof}`–`\eqref{hps-proof4}` (lines 442–498): `hpsPenaltyParam`,
  `hpsTildeL`, `hpsStepsize`, `hpsStepsize_eq_reclemStepsize`, `hpsAggTildeL`, `hpsAggStepsize`,
  `hpsStep_sq_dist_le`, `hpsStep_expected_drift_le`, `hpsStep_expected_sq_dist_le`,
  `hpsStep_expected_sq_dist_le_of_aggregate_strongConvexOn`, `hpsTraj_reclem_bound_on`,
  `hpsTraj_reclem_bound`, `hpsTraj_smooth_rate`.
* Supplementary Section C (`\label{nonsmooth}`, `\eqref{hps-ns}`, `\eqref{hps-ns2}`,
  lines 1097–1113): `hpsNonsmoothTildeL`, `hpsNonsmoothStepsize`.

## Formalization notes

* Proof of `\label{hps-thm}` (`\eqref{hps-t1}`, lines 470–473) invokes extended cocoercivity on
  each component `f_i`, whereas `\label{sc}` (line 353) only assumes aggregate `μ`-strong
  convexity of `f`. Both the componentwise schedule (`hpsStepsize`, `hpsStep_expected_sq_dist_le`)
  and the aggregate-only schedule (`hpsAggStepsize`,
  `hpsStep_expected_sq_dist_le_of_aggregate_strongConvexOn`) attain the stated contraction rate.
-/

public section

noncomputable section

open MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2512_13017

/-! ### Section 1: Algorithm Definitions, Step-Size Schedules, and Trajectory API -/

section Definitions

/-- Single iteration of Hinge-Proximal SGD, taking a stochastic gradient step along `df i x`
followed by a hinge-proximal step on the `j`-th linearized constraint penalty. -/
def hpsStep {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}
    (df : ι → H → H) (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (η : ℝ≥0) (x : H) (i : ι) (j : Fin m) : H :=
  hingeProxStep h γ g dg j η x (x - (η : ℝ) • df i x)

/-- Defining formula for `hpsStep`. -/
theorem hpsStep_def {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}
    (df : ι → H → H) (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (η : ℝ≥0) (x : H) (i : ι) (j : Fin m) :
    hpsStep df h γ g dg η x i j = hingeProxStep h γ g dg j η x (x - (η : ℝ) • df i x) := by
  rfl

/-- Canonical exact-penalty parameter `2 * m * Btilde / ν` under Slater's condition. -/
def hpsPenaltyParam (m : ℕ) (Btilde ν : ℝ) : ℝ :=
  2 * (m : ℝ) * Btilde / ν

/-- Defining formula for `hpsPenaltyParam`. -/
theorem hpsPenaltyParam_def (m : ℕ) (Btilde ν : ℝ) :
    hpsPenaltyParam m Btilde ν = 2 * (m : ℝ) * Btilde / ν := by
  rfl

/-- `hpsPenaltyParam m Btilde ν` is nonnegative when `0 ≤ Btilde` and `0 ≤ ν`. -/
theorem hpsPenaltyParam_nonneg (m : ℕ) {Btilde ν : ℝ} (hB : 0 ≤ Btilde) (hν : 0 ≤ ν) :
    0 ≤ hpsPenaltyParam m Btilde ν := by
  rw [hpsPenaltyParam_def]
  positivity

/-- For `0 ≤ Btilde` and `0 < ν`, `(m : ℝ) * (Btilde / ν) ≤ hpsPenaltyParam m Btilde ν`. -/
theorem mul_div_le_hpsPenaltyParam (m : ℕ) {Btilde ν : ℝ} (hB : 0 ≤ Btilde) (hν : 0 < ν) :
    (m : ℝ) * (Btilde / ν) ≤ hpsPenaltyParam m Btilde ν := by
  rw [hpsPenaltyParam_def, mul_div_assoc', le_div_iff₀ hν, div_mul_cancel₀ _ hν.ne']
  have hmB : 0 ≤ (m : ℝ) * Btilde := mul_nonneg (Nat.cast_nonneg m) hB
  linarith

/-- Effective smoothness threshold `2 * max (γ * Lg) (μ + Lf)` for Hinge-Proximal SGD under
componentwise strong convexity. -/
def hpsTildeL (γ Lg μ Lf : ℝ) : ℝ :=
  2 * max (γ * Lg) (μ + Lf)

/-- Defining formula for `hpsTildeL`. -/
theorem hpsTildeL_def (γ Lg μ Lf : ℝ) :
    hpsTildeL γ Lg μ Lf = 2 * max (γ * Lg) (μ + Lf) := by
  rfl

/-- `hpsTildeL γ Lg μ Lf` is strictly positive whenever `0 < μ + Lf`. -/
theorem hpsTildeL_pos (γ Lg : ℝ) {μ Lf : ℝ} (hμLf : 0 < μ + Lf) :
    0 < hpsTildeL γ Lg μ Lf := by
  rw [hpsTildeL_def]
  exact mul_pos zero_lt_two (lt_of_lt_of_le hμLf (le_max_right _ _))

/-- Diminishing step-size schedule `(μ + Lf) / (μ * Lf * t + hpsTildeL γ Lg μ Lf * (μ + Lf))` for
Hinge-Proximal SGD under componentwise strong convexity. -/
def hpsStepsize (γ Lg μ Lf : ℝ) (t : ℕ) : ℝ :=
  (μ + Lf) / (μ * Lf * (t : ℝ) + hpsTildeL γ Lg μ Lf * (μ + Lf))

/-- Defining formula for `hpsStepsize`. -/
theorem hpsStepsize_def (γ Lg μ Lf : ℝ) (t : ℕ) :
    hpsStepsize γ Lg μ Lf t =
      (μ + Lf) / (μ * Lf * (t : ℝ) + hpsTildeL γ Lg μ Lf * (μ + Lf)) := by
  rfl

/-- Algebraic equivalence between `hpsStepsize` and `reclemStepsize`: for `0 < μ + Lf`,
`hpsStepsize γ Lg μ Lf t = reclemStepsize (2 * μ * Lf / (μ + Lf)) (hpsTildeL γ Lg μ Lf) t`. -/
theorem hpsStepsize_eq_reclemStepsize (γ Lg : ℝ) {μ Lf : ℝ} (hμLf : 0 < μ + Lf) (t : ℕ) :
    hpsStepsize γ Lg μ Lf t =
      reclemStepsize (2 * μ * Lf / (μ + Lf)) (hpsTildeL γ Lg μ Lf) t := by
  rw [hpsStepsize_def, reclemStepsize_def]
  have hne : μ + Lf ≠ 0 := hμLf.ne'
  field_simp [hne]

/-- For `0 < μ` and `0 < Lf`, `hpsStepsize γ Lg μ Lf t` is strictly positive for all `t`. -/
theorem hpsStepsize_pos (γ Lg : ℝ) {μ Lf : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) (t : ℕ) :
    0 < hpsStepsize γ Lg μ Lf t := by
  have hμLf : 0 < μ + Lf := add_pos hμ hLf
  rw [hpsStepsize_eq_reclemStepsize γ Lg hμLf t]
  exact reclemStepsize_pos (by positivity) (hpsTildeL_pos γ Lg hμLf) t

/-- For `0 < μ` and `0 < Lf`, `hpsStepsize γ Lg μ Lf t ≤ (hpsTildeL γ Lg μ Lf)⁻¹`. -/
theorem hpsStepsize_le_inv (γ Lg : ℝ) {μ Lf : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) (t : ℕ) :
    hpsStepsize γ Lg μ Lf t ≤ (hpsTildeL γ Lg μ Lf)⁻¹ := by
  have hμLf : 0 < μ + Lf := add_pos hμ hLf
  rw [hpsStepsize_eq_reclemStepsize γ Lg hμLf t]
  exact reclemStepsize_le_inv (by positivity) (hpsTildeL_pos γ Lg hμLf) t

/-- Effective smoothness threshold `2 * max (γ * Lg) (2 * Lf)` for Hinge-Proximal SGD under
aggregate-only strong convexity. -/
def hpsAggTildeL (γ Lg Lf : ℝ) : ℝ :=
  2 * max (γ * Lg) (2 * Lf)

/-- Defining formula for `hpsAggTildeL`. -/
theorem hpsAggTildeL_def (γ Lg Lf : ℝ) :
    hpsAggTildeL γ Lg Lf = 2 * max (γ * Lg) (2 * Lf) := by
  rfl

/-- `hpsAggTildeL γ Lg Lf` is strictly positive whenever `0 < Lf`. -/
theorem hpsAggTildeL_pos (γ Lg : ℝ) {Lf : ℝ} (hLf : 0 < Lf) :
    0 < hpsAggTildeL γ Lg Lf := by
  rw [hpsAggTildeL_def]
  exact mul_pos zero_lt_two (lt_of_lt_of_le (by positivity : 0 < 2 * Lf) (le_max_right _ _))

/-- Diminishing step-size schedule `reclemStepsize μ (hpsAggTildeL γ Lg Lf) t` for Hinge-Proximal
SGD under aggregate-only strong convexity. -/
def hpsAggStepsize (γ Lg μ Lf : ℝ) (t : ℕ) : ℝ :=
  reclemStepsize μ (hpsAggTildeL γ Lg Lf) t

/-- Defining formula for `hpsAggStepsize`. -/
theorem hpsAggStepsize_def (γ Lg μ Lf : ℝ) (t : ℕ) :
    hpsAggStepsize γ Lg μ Lf t = reclemStepsize μ (hpsAggTildeL γ Lg Lf) t := by
  rfl

/-- For `0 ≤ μ` and `0 < Lf`, `hpsAggStepsize γ Lg μ Lf t` is strictly positive for all `t`. -/
theorem hpsAggStepsize_pos (γ Lg : ℝ) {μ Lf : ℝ} (hμ : 0 ≤ μ) (hLf : 0 < Lf) (t : ℕ) :
    0 < hpsAggStepsize γ Lg μ Lf t := by
  rw [hpsAggStepsize_def]
  exact reclemStepsize_pos hμ (hpsAggTildeL_pos γ Lg hLf) t

/-- For `0 ≤ μ` and `0 < Lf`, `hpsAggStepsize γ Lg μ Lf t ≤ (hpsAggTildeL γ Lg Lf)⁻¹`. -/
theorem hpsAggStepsize_le_inv (γ Lg : ℝ) {μ Lf : ℝ} (hμ : 0 ≤ μ) (hLf : 0 < Lf) (t : ℕ) :
    hpsAggStepsize γ Lg μ Lf t ≤ (hpsAggTildeL γ Lg Lf)⁻¹ := by
  rw [hpsAggStepsize_def]
  exact reclemStepsize_le_inv hμ (hpsAggTildeL_pos γ Lg hLf) t

/-- Effective threshold `max (2 * γ * Lg) (2 * μ)` for Hinge-Proximal SGD with non-smooth strongly
convex objectives. -/
def hpsNonsmoothTildeL (γ Lg μ : ℝ) : ℝ :=
  max (2 * γ * Lg) (2 * μ)

/-- Defining formula for `hpsNonsmoothTildeL`. -/
theorem hpsNonsmoothTildeL_def (γ Lg μ : ℝ) :
    hpsNonsmoothTildeL γ Lg μ = max (2 * γ * Lg) (2 * μ) := by
  rfl

/-- `hpsNonsmoothTildeL γ Lg μ` is strictly positive whenever `0 < μ`. -/
theorem hpsNonsmoothTildeL_pos (γ Lg : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    0 < hpsNonsmoothTildeL γ Lg μ := by
  rw [hpsNonsmoothTildeL_def]
  exact lt_of_lt_of_le (by positivity : 0 < 2 * μ) (le_max_right _ _)

/-- Diminishing step-size schedule `reclemStepsize (2 * μ) (hpsNonsmoothTildeL γ Lg μ) t` for
Hinge-Proximal SGD with non-smooth strongly convex objectives. -/
def hpsNonsmoothStepsize (γ Lg μ : ℝ) (t : ℕ) : ℝ :=
  reclemStepsize (2 * μ) (hpsNonsmoothTildeL γ Lg μ) t

/-- Defining formula for `hpsNonsmoothStepsize`. -/
theorem hpsNonsmoothStepsize_def (γ Lg μ : ℝ) (t : ℕ) :
    hpsNonsmoothStepsize γ Lg μ t = reclemStepsize (2 * μ) (hpsNonsmoothTildeL γ Lg μ) t := by
  rfl

/-- For `0 < μ`, `hpsNonsmoothStepsize γ Lg μ t` is strictly positive for all `t`. -/
theorem hpsNonsmoothStepsize_pos (γ Lg : ℝ) {μ : ℝ} (hμ : 0 < μ) (t : ℕ) :
    0 < hpsNonsmoothStepsize γ Lg μ t := by
  rw [hpsNonsmoothStepsize_def]
  exact reclemStepsize_pos (by positivity) (hpsNonsmoothTildeL_pos γ Lg hμ) t

/-- For `0 < μ`, `hpsNonsmoothStepsize γ Lg μ t ≤ (hpsNonsmoothTildeL γ Lg μ)⁻¹`. -/
theorem hpsNonsmoothStepsize_le_inv (γ Lg : ℝ) {μ : ℝ} (hμ : 0 < μ) (t : ℕ) :
    hpsNonsmoothStepsize γ Lg μ t ≤ (hpsNonsmoothTildeL γ Lg μ)⁻¹ := by
  rw [hpsNonsmoothStepsize_def]
  exact reclemStepsize_le_inv (by positivity) (hpsNonsmoothTildeL_pos γ Lg hμ) t

/-- Multi-step stochastic trajectory of Hinge-Proximal SGD over `k` random index pairs
`(i_1, j_1), ..., (i_k, j_k)` starting from initial iterate `x₁` and using step sizes
`η 1, ..., η k` (so `k = T - 1` produces the `T`-th iterate `x_T` using `T - 1` oracle calls). -/
def hpsTraj {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}
    (df : ι → H → H) (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (η : ℕ → ℝ≥0) (x₁ : H) : ∀ k : ℕ, (Fin k → ι × Fin m) → H
  | 0 => fun _ ↦ x₁
  | k + 1 => fun ω ↦
      hpsStep df h γ g dg (η (k + 1)) (hpsTraj df h γ g dg η x₁ k (Fin.init ω))
        (ω (Fin.last k)).1 (ω (Fin.last k)).2

/-- At `k = 0` steps, `hpsTraj` returns the initial point `x₁`. -/
@[simp, grind =]
theorem hpsTraj_zero {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}
    (df : ι → H → H) (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (η : ℕ → ℝ≥0) (x₁ : H) (ω : Fin 0 → ι × Fin m) :
    hpsTraj df h γ g dg η x₁ 0 ω = x₁ := by
  rfl

/-- One-step recursion formula for `hpsTraj` at step `k + 1`. -/
@[simp, grind =]
theorem hpsTraj_succ {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}
    (df : ι → H → H) (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (η : ℕ → ℝ≥0) (x₁ : H) (k : ℕ) (ω : Fin (k + 1) → ι × Fin m) :
    hpsTraj df h γ g dg η x₁ (k + 1) ω =
      hpsStep df h γ g dg (η (k + 1)) (hpsTraj df h γ g dg η x₁ k (Fin.init ω))
        (ω (Fin.last k)).1 (ω (Fin.last k)).2 := by
  rfl

/-- Every `hpsStep` iterate belongs to the effective domain `{u | h u ≠ ⊤}` when `0 < η`. -/
theorem h_hpsStep_ne_top {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} {df : ι → H → H} {h : H → EReal} {γ : ℝ}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {η : ℝ≥0}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hγ : 0 ≤ γ) (hη : 0 < η) (x : H) (i : ι) (j : Fin m) :
    h (hpsStep df h γ g dg η x i j) ≠ ⊤ := by
  rw [hpsStep_def]
  exact h_hingeProxStep_ne_top hh_prop hh_conv hh_lsc hγ hη x (x - (η : ℝ) • df i x)

/-- Every iterate along `hpsTraj` belongs to `{u | h u ≠ ⊤}` when `h x₁ ≠ ⊤` and step sizes are
positive. -/
theorem h_hpsTraj_ne_top {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} {df : ι → H → H} {h : H → EReal} {γ : ℝ}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {η : ℕ → ℝ≥0} {x₁ : H}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hγ : 0 ≤ γ) (hx₁ : h x₁ ≠ ⊤)
    {k : ℕ} (hη : ∀ t, 1 ≤ t → t ≤ k → 0 < η t) (ω : Fin k → ι × Fin m) :
    h (hpsTraj df h γ g dg η x₁ k ω) ≠ ⊤ := by
  induction k with
  | zero =>
    rw [hpsTraj_zero]
    exact hx₁
  | succ k _ =>
    rw [hpsTraj_succ]
    exact h_hpsStep_ne_top hh_prop hh_conv hh_lsc hγ
      (hη (k + 1) (Nat.succ_pos k) le_rfl) _ _ _

/-- `ℝ≥0` wrapper for `hpsStepsize` used in `hpsTraj`. -/
def hpsStepsizeNN (γ Lg μ Lf : ℝ) (t : ℕ) : ℝ≥0 := Real.toNNReal (hpsStepsize γ Lg μ Lf t)

/-- Defining formula for `hpsStepsizeNN`. -/
theorem hpsStepsizeNN_def (γ Lg μ Lf : ℝ) (t : ℕ) :
    hpsStepsizeNN γ Lg μ Lf t = Real.toNNReal (hpsStepsize γ Lg μ Lf t) := by rfl

/-- For `0 < μ` and `0 < Lf`, `hpsStepsizeNN` casts back to `hpsStepsize`. -/
theorem coe_hpsStepsizeNN (γ Lg : ℝ) {μ Lf : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) (t : ℕ) :
    (hpsStepsizeNN γ Lg μ Lf t : ℝ) = hpsStepsize γ Lg μ Lf t :=
  Real.coe_toNNReal _ (hpsStepsize_pos γ Lg hμ hLf t).le

/-- For `0 < μ` and `0 < Lf`, `0 < hpsStepsizeNN γ Lg μ Lf t`. -/
theorem hpsStepsizeNN_pos (γ Lg : ℝ) {μ Lf : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) (t : ℕ) :
    0 < hpsStepsizeNN γ Lg μ Lf t :=
  NNReal.coe_pos.1 (by rw [coe_hpsStepsizeNN γ Lg hμ hLf t]; exact hpsStepsize_pos γ Lg hμ hLf t)

/-- `ℝ≥0` wrapper for `hpsAggStepsize` used in `hpsTraj`. -/
def hpsAggStepsizeNN (γ Lg μ Lf : ℝ) (t : ℕ) : ℝ≥0 := Real.toNNReal (hpsAggStepsize γ Lg μ Lf t)

/-- Defining formula for `hpsAggStepsizeNN`. -/
theorem hpsAggStepsizeNN_def (γ Lg μ Lf : ℝ) (t : ℕ) :
    hpsAggStepsizeNN γ Lg μ Lf t = Real.toNNReal (hpsAggStepsize γ Lg μ Lf t) := by rfl

/-- For `0 ≤ μ` and `0 < Lf`, `hpsAggStepsizeNN` casts back to `hpsAggStepsize`. -/
theorem coe_hpsAggStepsizeNN (γ Lg : ℝ) {μ Lf : ℝ} (hμ : 0 ≤ μ) (hLf : 0 < Lf) (t : ℕ) :
    (hpsAggStepsizeNN γ Lg μ Lf t : ℝ) = hpsAggStepsize γ Lg μ Lf t :=
  Real.coe_toNNReal _ (hpsAggStepsize_pos γ Lg hμ hLf t).le

/-- For `0 ≤ μ` and `0 < Lf`, `0 < hpsAggStepsizeNN γ Lg μ Lf t`. -/
theorem hpsAggStepsizeNN_pos (γ Lg : ℝ) {μ Lf : ℝ} (hμ : 0 ≤ μ) (hLf : 0 < Lf) (t : ℕ) :
    0 < hpsAggStepsizeNN γ Lg μ Lf t :=
  NNReal.coe_pos.1
    (by rw [coe_hpsAggStepsizeNN γ Lg hμ hLf t]; exact hpsAggStepsize_pos γ Lg hμ hLf t)

/-- `ℝ≥0` wrapper for `hpsNonsmoothStepsize` used in `hpsTraj`. -/
def hpsNonsmoothStepsizeNN (γ Lg μ : ℝ) (t : ℕ) : ℝ≥0 :=
  Real.toNNReal (hpsNonsmoothStepsize γ Lg μ t)

/-- Defining formula for `hpsNonsmoothStepsizeNN`. -/
theorem hpsNonsmoothStepsizeNN_def (γ Lg μ : ℝ) (t : ℕ) :
    hpsNonsmoothStepsizeNN γ Lg μ t = Real.toNNReal (hpsNonsmoothStepsize γ Lg μ t) := by rfl

/-- For `0 < μ`, `hpsNonsmoothStepsizeNN` casts back to `hpsNonsmoothStepsize`. -/
theorem coe_hpsNonsmoothStepsizeNN (γ Lg : ℝ) {μ : ℝ} (hμ : 0 < μ) (t : ℕ) :
    (hpsNonsmoothStepsizeNN γ Lg μ t : ℝ) = hpsNonsmoothStepsize γ Lg μ t :=
  Real.coe_toNNReal _ (hpsNonsmoothStepsize_pos γ Lg hμ t).le

/-- For `0 < μ`, `0 < hpsNonsmoothStepsizeNN γ Lg μ t`. -/
theorem hpsNonsmoothStepsizeNN_pos (γ Lg : ℝ) {μ : ℝ} (hμ : 0 < μ) (t : ℕ) :
    0 < hpsNonsmoothStepsizeNN γ Lg μ t :=
  NNReal.coe_pos.1
    (by rw [coe_hpsNonsmoothStepsizeNN γ Lg hμ t]; exact hpsNonsmoothStepsize_pos γ Lg hμ t)

end Definitions

/-! ### Section 2: Single-Step Deterministic and Expected Contraction Bounds -/

section SingleStepBounds

/-- **Single-step deterministic Hinge-Proximal SGD inequality (`\eqref{hps-proof}`):** plugging
`z_t = x - η • df i x` and `w_t = hpsStep df h γ g dg η x i j` into the hinge-proximal
three-point inequality decomposes `2 * ⟪x - z_t, xRef - w_t⟫_ℝ` into
`2 * η * ⟪df i x, xRef - x⟫_ℝ + 2 * η * ⟪df i x, x - w_t⟫_ℝ`. -/
theorem hpsStep_sq_dist_le {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} {df : ι → H → H} {h : H → EReal} {γ Lg : ℝ}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {i : ι} {j : Fin m} {η : ℝ≥0}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hg_conv : ConvexOn ℝ univ (g j)) (hg_smooth : TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {xRef : H} (hxRef : h xRef ≠ ⊤) (x : H) :
    let xNext := hpsStep df h γ g dg η x i j
    ‖xNext - xRef‖ ^ 2 ≤
      ‖x - xRef‖ ^ 2 - (1 - (η : ℝ) * γ * Lg) * ‖xNext - x‖ ^ 2 +
        2 * (η : ℝ) * ⟪df i x, xRef - x⟫_ℝ +
        2 * (η : ℝ) *
          ((penaltyComponent h γ g j xRef).toReal - (penaltyComponent h γ g j xNext).toReal) +
        2 * (η : ℝ) * ⟪df i x, x - xNext⟫_ℝ := by
  intro xNext
  have h3 := hingeProx_three_point_ineq hh_prop hh_conv hh_lsc hγ hη hg_conv hg_smooth hxRef
    x (x - (η : ℝ) • df i x)
  dsimp only at h3; rw [← hpsStep_def] at h3
  have hxz : x - (x - (η : ℝ) • df i x) = (η : ℝ) • df i x := by abel
  have hsplit : xRef - xNext = (xRef - x) + (x - xNext) := by abel
  have hinner :
      2 * ⟪x - (x - (η : ℝ) • df i x), xRef - xNext⟫_ℝ =
        2 * (η : ℝ) * ⟪df i x, xRef - x⟫_ℝ + 2 * (η : ℝ) * ⟪df i x, x - xNext⟫_ℝ := by
    rw [hxz, hsplit, real_inner_smul_left, inner_add_right]; ring
  linarith

/-- Core single-step expected drift bound corresponding to `\eqref{hps-proof3}` plus Young's
inequality `\eqref{hps-t2}`, `\eqref{vgradbound}`, and `\eqref{vsgbound}`, shared by the
componentwise, aggregate-only, and non-smooth analyses. -/
theorem hpsStep_expected_drift_le {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι] {m : ℕ} (hm : 0 < m) (p : PMF ι)
    {γ Lg σStar GStar : ℝ} {df : ι → H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {η : ℝ≥0}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {xStar : H} (hxStar_top : h xStar ≠ ⊤) {yStarComp : Fin m → H}
    (hy_sub : ∀ j : Fin m,
      yStarComp j ∈ TauCeti.subdifferential (innerₗ H) (penaltyComponent h γ g j) xStar)
    (hkkt : ∑ i : ι, (p i).toReal • df i xStar + (m : ℝ)⁻¹ • ∑ j : Fin m, yStarComp j = 0)
    (hy_var : (m : ℝ)⁻¹ * ∑ j : Fin m, ‖yStarComp j - (m : ℝ)⁻¹ • ∑ k : Fin m, yStarComp k‖ ^ 2 ≤
      γ ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖dg j xStar‖ ^ 2))
    (hσ : ∑ i : ι, (p i).toReal * ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤
      σStar ^ 2)
    (hG : (m : ℝ)⁻¹ * ∑ j : Fin m, ‖dg j xStar‖ ^ 2 ≤ GStar ^ 2) (x : H) :
    let q := @PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩
    ∑ ij : ι × Fin m, (p.prod q ij).toReal *
        ‖hpsStep df h γ g dg η x ij.1 ij.2 - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 -
        (1 / 2 - (η : ℝ) * γ * Lg) *
          ∑ ij : ι × Fin m, (p.prod q ij).toReal *
            ‖hpsStep df h γ g dg η x ij.1 ij.2 - x‖ ^ 2 -
        2 * (η : ℝ) * ∑ i : ι, (p i).toReal * ⟪df i x - df i xStar, x - xStar⟫_ℝ +
        4 * (η : ℝ) ^ 2 * ∑ i : ι, (p i).toReal * ‖df i x - df i xStar‖ ^ 2 +
        (η : ℝ) ^ 2 * (4 * γ ^ 2 * GStar ^ 2 + 8 * σStar ^ 2) := by
  intro q
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hη_ne : (η : ℝ) ≠ 0 := hη_pos.ne'
  have hp1 : ∑ i : ι, (p i).toReal = 1 := PMF.sum_toReal_eq_one p
  have hq1 : ∑ j : Fin m, (q j).toReal = 1 := PMF.sum_toReal_eq_one q
  have hqp1 : ∑ ij : ι × Fin m, (p.prod q ij).toReal = 1 :=
    PMF.sum_toReal_eq_one (p.prod q)
  set dfStar : H := ∑ k : ι, (p k).toReal • df k xStar
  set yStarAvg : H := (m : ℝ)⁻¹ • ∑ k : Fin m, yStarComp k
  set step : ι → Fin m → H := fun i j ↦ hpsStep df h γ g dg η x i j
  set tail : ι → Fin m → ℝ := fun i j ↦
    2 * (η : ℝ) * ⟪df i x - dfStar, x - step i j⟫_ℝ +
      2 * (η : ℝ) * ⟪yStarComp j - yStarAvg, x - step i j⟫_ℝ
  have two_eta_inner (u v : H) :
      2 * (η : ℝ) * ⟪u, v⟫_ℝ ≤ 2 * (η : ℝ) ^ 2 * ‖u‖ ^ 2 + 1 / 2 * ‖v‖ ^ 2 := by
    have hy := mul_le_mul_of_nonneg_left
      (inner_le_young u v (by positivity : (0 : ℝ) < 2 * (η : ℝ))) (by positivity : (0 : ℝ) ≤ 2 * η)
    have hrew : 2 * (η : ℝ) * (2 * (η : ℝ) / 2 * ‖u‖ ^ 2 +
        1 / (2 * (2 * (η : ℝ))) * ‖v‖ ^ 2) =
        2 * (η : ℝ) ^ 2 * ‖u‖ ^ 2 + 1 / 2 * ‖v‖ ^ 2 := by field_simp [hη_ne]
    linarith
  have hpt (ij : ι × Fin m) :
      ‖step ij.1 ij.2 - xStar‖ ^ 2 ≤
        ‖x - xStar‖ ^ 2 - (1 - (η : ℝ) * γ * Lg) * ‖step ij.1 ij.2 - x‖ ^ 2 +
          2 * (η : ℝ) * ⟪df ij.1 x + yStarComp ij.2, xStar - x⟫_ℝ + tail ij.1 ij.2 := by
    have hdet := hpsStep_sq_dist_le (df := df) (i := ij.1) hh_prop hh_conv hh_lsc hγ hη
      (hg_conv ij.2) (hg_smooth ij.2) hxStar_top x
    dsimp only at hdet
    have hpen := penaltyComponent_toReal_sub_le_inner (w := step ij.1 ij.2) (hy_sub ij.2)
      (h_hpsStep_ne_top (df := df) (g := g) (dg := dg) hh_prop hh_conv hh_lsc hγ hη x ij.1 ij.2)
    have hpen_split : ⟪yStarComp ij.2, xStar - step ij.1 ij.2⟫_ℝ =
        ⟪yStarComp ij.2, xStar - x⟫_ℝ + ⟪yStarComp ij.2, x - step ij.1 ij.2⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    have hsum_vec : df ij.1 x + yStarComp ij.2 =
        (df ij.1 x - dfStar) + (yStarComp ij.2 - yStarAvg) := by
      rw [show df ij.1 x + yStarComp ij.2 = df ij.1 x + yStarComp ij.2 - (dfStar + yStarAvg) by
        rw [hkkt, sub_zero]]; abel
    have hcomb1 : 2 * (η : ℝ) * ⟪df ij.1 x, xStar - x⟫_ℝ +
        2 * (η : ℝ) * ⟪yStarComp ij.2, xStar - x⟫_ℝ =
        2 * (η : ℝ) * ⟪df ij.1 x + yStarComp ij.2, xStar - x⟫_ℝ := by rw [inner_add_left]; ring
    have hcomb2 : 2 * (η : ℝ) * ⟪yStarComp ij.2, x - step ij.1 ij.2⟫_ℝ +
        2 * (η : ℝ) * ⟪df ij.1 x, x - step ij.1 ij.2⟫_ℝ = tail ij.1 ij.2 := by
      dsimp only [tail]
      rw [add_comm (2 * (η : ℝ) * ⟪yStarComp ij.2, _⟫_ℝ), ← mul_add, ← inner_add_left,
        hsum_vec, inner_add_left, mul_add]
    have hpen_mul := mul_le_mul_of_nonneg_left hpen (by positivity : (0 : ℝ) ≤ 2 * (η : ℝ))
    rw [hpen_split, mul_add] at hpen_mul; dsimp only [step] at hcomb1 hcomb2 hpen_mul ⊢; linarith
  have hrow_young (i : ι) :
      ∑ j : Fin m, (q j).toReal * tail i j ≤
        1 / 2 * ∑ j : Fin m, (q j).toReal * ‖step i j - x‖ ^ 2 +
          2 * (η : ℝ) ^ 2 * ‖df i x - dfStar‖ ^ 2 +
          2 * (η : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖yStarComp j - yStarAvg‖ ^ 2) := by
    set u_i : H := df i x - dfStar
    set d_i : H := ∑ j : Fin m, (q j).toReal • (x - step i j)
    have hfirst_eq : ∑ j : Fin m, (q j).toReal * (2 * (η : ℝ) * ⟪u_i, x - step i j⟫_ℝ) =
        2 * (η : ℝ) * ⟪u_i, d_i⟫_ℝ := by
      dsimp only [d_i]; rw [inner_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_right]; ring
    have hy_mean_zero : ∑ j : Fin m, (q j).toReal • (yStarComp j - yStarAvg) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hq1, one_smul]
      dsimp only [q, yStarAvg]
      simp_rw [@uniformFintype_fin_apply_toReal m ⟨⟨0, hm⟩⟩, ← Finset.smul_sum]
      exact sub_self _
    have hsecond_eq :
        ∑ j : Fin m, (q j).toReal * (2 * (η : ℝ) * ⟪yStarComp j - yStarAvg, x - step i j⟫_ℝ) =
          ∑ j : Fin m, (q j).toReal *
            (2 * (η : ℝ) * ⟪yStarComp j - yStarAvg, (x - step i j) - d_i⟫_ℝ) := by
      have hdiff :
          ∑ j : Fin m, (q j).toReal * (2 * (η : ℝ) * ⟪yStarComp j - yStarAvg, x - step i j⟫_ℝ) -
            ∑ j : Fin m, (q j).toReal *
              (2 * (η : ℝ) * ⟪yStarComp j - yStarAvg, (x - step i j) - d_i⟫_ℝ) =
          2 * (η : ℝ) * ⟪∑ j : Fin m, (q j).toReal • (yStarComp j - yStarAvg), d_i⟫_ℝ := by
        rw [← Finset.sum_sub_distrib, sum_inner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_left, ← mul_sub, ← mul_sub, ← inner_sub_right,
          show (x - step i j) - ((x - step i j) - d_i) = d_i by abel]; ring
      rw [hy_mean_zero, inner_zero_left, mul_zero] at hdiff; exact sub_eq_zero.1 hdiff
    have hsecond_le :
        ∑ j : Fin m, (q j).toReal *
            (2 * (η : ℝ) * ⟪yStarComp j - yStarAvg, (x - step i j) - d_i⟫_ℝ) ≤
          2 * (η : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖yStarComp j - yStarAvg‖ ^ 2) +
            1 / 2 * ∑ j : Fin m, (q j).toReal * ‖(x - step i j) - d_i‖ ^ 2 := by
      refine (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (two_eta_inner (yStarComp j - yStarAvg) ((x - step i j) - d_i))
        ENNReal.toReal_nonneg).trans_eq ?_
      simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
      · dsimp only [q]; simp_rw [@uniformFintype_fin_apply_toReal m ⟨⟨0, hm⟩⟩]
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hpythag : ‖d_i‖ ^ 2 + ∑ j : Fin m, (q j).toReal * ‖(x - step i j) - d_i‖ ^ 2 =
        ∑ j : Fin m, (q j).toReal * ‖step i j - x‖ ^ 2 := by
      have h1 (j : Fin m) : (q j).toReal * ‖(x - step i j) - d_i‖ ^ 2 =
          (q j).toReal * ‖step i j - x‖ ^ 2 -
            2 * ⟪(q j).toReal • (x - step i j), d_i⟫_ℝ + (q j).toReal * ‖d_i‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_sub_rev x (step i j), real_inner_smul_left]; ring
      have hinner_d : ∑ j : Fin m, ⟪(q j).toReal • (x - step i j), d_i⟫_ℝ = ‖d_i‖ ^ 2 := by
        rw [← sum_inner]; exact real_inner_self_eq_norm_sq d_i
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hinner_d, hq1, one_mul]; ring
    dsimp only [tail]; simp_rw [mul_add, Finset.sum_add_distrib]
    linarith [hfirst_eq, two_eta_inner u_i d_i, hsecond_eq, hsecond_le, hpythag]
  have hsum_pt := Finset.sum_le_sum fun ij (_ : ij ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (hpt ij) (ENNReal.toReal_nonneg : 0 ≤ (p.prod q ij).toReal)
  have hterm_inner :
      ∑ ij : ι × Fin m,
          (p.prod q ij).toReal * (2 * (η : ℝ) * ⟪df ij.1 x + yStarComp ij.2, xStar - x⟫_ℝ) =
        -2 * (η : ℝ) * ∑ i : ι, (p i).toReal * ⟪df i x - df i xStar, x - xStar⟫_ℝ := by
    have hfub :
        ∑ ij : ι × Fin m, (p.prod q ij).toReal * ⟪df ij.1 x + yStarComp ij.2, xStar - x⟫_ℝ =
          ∑ i : ι, (p i).toReal * ⟪df i x, xStar - x⟫_ℝ +
            ∑ j : Fin m, (q j).toReal * ⟪yStarComp j, xStar - x⟫_ℝ := by
      rw [Fintype.sum_prod_type]
      simp_rw [pmf_prod_apply_toReal, inner_add_left, mul_add, Finset.sum_add_distrib]; congr 1
      · refine Finset.sum_congr rfl fun _ _ ↦ ?_
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hq1, one_mul]
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        simp_rw [mul_assoc, ← Finset.sum_mul, hp1, one_mul]
    have hy_avg_inner : ∑ j : Fin m, (q j).toReal * ⟪yStarComp j, xStar - x⟫_ℝ =
        -∑ i : ι, (p i).toReal * ⟪df i xStar, xStar - x⟫_ℝ := by
      have h1 : ∑ j : Fin m, (q j).toReal * ⟪yStarComp j, xStar - x⟫_ℝ =
          ⟪yStarAvg, xStar - x⟫_ℝ := by
        dsimp only [q, yStarAvg]
        simp_rw [@uniformFintype_fin_apply_toReal m ⟨⟨0, hm⟩⟩, ← real_inner_smul_left,
          ← sum_inner, ← Finset.smul_sum]
      rw [h1, eq_neg_of_add_eq_zero_right hkkt, inner_neg_left]; congr 1
      dsimp only [dfStar]; rw [sum_inner]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_left]
    rw [show ∑ ij : ι × Fin m,
        (p.prod q ij).toReal * (2 * (η : ℝ) * ⟪df ij.1 x + yStarComp ij.2, xStar - x⟫_ℝ) =
      2 * (η : ℝ) * ∑ ij : ι × Fin m,
        (p.prod q ij).toReal * ⟪df ij.1 x + yStarComp ij.2, xStar - x⟫_ℝ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hfub, hy_avg_inner]
    have hsub_sum : ∑ i : ι, (p i).toReal * ⟪df i x, xStar - x⟫_ℝ +
        -∑ i : ι, (p i).toReal * ⟪df i xStar, xStar - x⟫_ℝ =
        -∑ i : ι, (p i).toReal * ⟪df i x - df i xStar, x - xStar⟫_ℝ := by
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [show xStar - x = -(x - xStar) by abel, inner_neg_right, inner_neg_right,
        inner_sub_left]; ring
    rw [hsub_sum]; ring
  have hyoung_total :
      ∑ ij : ι × Fin m, (p.prod q ij).toReal * tail ij.1 ij.2 ≤
        1 / 2 * ∑ ij : ι × Fin m, (p.prod q ij).toReal * ‖step ij.1 ij.2 - x‖ ^ 2 +
          2 * (η : ℝ) ^ 2 * ∑ i : ι, (p i).toReal * ‖df i x - dfStar‖ ^ 2 +
          2 * (η : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖yStarComp j - yStarAvg‖ ^ 2) := by
    rw [Fintype.sum_prod_type]
    have hsum_i :
        ∑ i : ι, (p i).toReal * ∑ j : Fin m, (q j).toReal * tail i j ≤
          ∑ i : ι, (p i).toReal *
            (1 / 2 * ∑ j : Fin m, (q j).toReal * ‖step i j - x‖ ^ 2 +
              2 * (η : ℝ) ^ 2 * ‖df i x - dfStar‖ ^ 2 +
              2 * (η : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖yStarComp j - yStarAvg‖ ^ 2)) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hrow_young i) ENNReal.toReal_nonneg
    have hlhs : ∑ i : ι, (p i).toReal * ∑ j : Fin m, (q j).toReal * tail i j =
        ∑ i : ι, ∑ j : Fin m, (p.prod q (i, j)).toReal * tail i j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pmf_prod_apply_toReal]; ring
    have hrhs :
        ∑ i : ι, (p i).toReal *
            (1 / 2 * ∑ j : Fin m, (q j).toReal * ‖step i j - x‖ ^ 2 +
              2 * (η : ℝ) ^ 2 * ‖df i x - dfStar‖ ^ 2 +
              2 * (η : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖yStarComp j - yStarAvg‖ ^ 2)) =
          1 / 2 * ∑ ij : ι × Fin m, (p.prod q ij).toReal * ‖step ij.1 ij.2 - x‖ ^ 2 +
            2 * (η : ℝ) ^ 2 * ∑ i : ι, (p i).toReal * ‖df i x - dfStar‖ ^ 2 +
            2 * (η : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖yStarComp j - yStarAvg‖ ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
      · congr 1
        · rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [pmf_prod_apply_toReal]; ring
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [← Finset.sum_mul, hp1, one_mul]
    rwa [hlhs, hrhs] at hsum_i
  have hsum_pt_rew :
      ∑ ij : ι × Fin m, (p.prod q ij).toReal *
          (‖x - xStar‖ ^ 2 - (1 - (η : ℝ) * γ * Lg) * ‖step ij.1 ij.2 - x‖ ^ 2 +
            2 * (η : ℝ) * ⟪df ij.1 x + yStarComp ij.2, xStar - x⟫_ℝ + tail ij.1 ij.2) =
        ‖x - xStar‖ ^ 2 -
          (1 - (η : ℝ) * γ * Lg) *
            ∑ ij : ι × Fin m, (p.prod q ij).toReal * ‖step ij.1 ij.2 - x‖ ^ 2 -
          2 * (η : ℝ) * ∑ i : ι, (p i).toReal * ⟪df i x - df i xStar, x - xStar⟫_ℝ +
          ∑ ij : ι × Fin m, (p.prod q ij).toReal * tail ij.1 ij.2 := by
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hqp1, one_mul]
    rw [show ∑ ij : ι × Fin m,
        (p.prod q ij).toReal * ((1 - (η : ℝ) * γ * Lg) * ‖step ij.1 ij.2 - x‖ ^ 2) =
      (1 - (η : ℝ) * γ * Lg) *
        ∑ ij : ι × Fin m, (p.prod q ij).toReal * ‖step ij.1 ij.2 - x‖ ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hterm_inner]; ring
  rw [hsum_pt_rew] at hsum_pt
  have hm_df := mul_le_mul_of_nonneg_left (pmf_grad_variance_split p df dfStar x xStar)
    (by positivity : (0 : ℝ) ≤ 2 * (η : ℝ) ^ 2)
  have hm_σ := mul_le_mul_of_nonneg_left hσ (by positivity : (0 : ℝ) ≤ 4 * (η : ℝ) ^ 2)
  have hm_y := mul_le_mul_of_nonneg_left
    (hy_var.trans (mul_le_mul_of_nonneg_left hG (sq_nonneg γ)))
    (by positivity : (0 : ℝ) ≤ 2 * (η : ℝ) ^ 2)
  have hG_nn : 0 ≤ 2 * (η : ℝ) ^ 2 * (γ ^ 2 * GStar ^ 2) := by positivity
  have hσ_nn : 0 ≤ 4 * (η : ℝ) ^ 2 * σStar ^ 2 := by positivity
  dsimp only [step] at hsum_pt hyoung_total
  linarith

/-- Helper proving convexity and Fréchet differentiability of `z ↦ ∑ i, (p i).toReal * f i z`. -/
private lemma pmf_expectation_convex_and_fderiv {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Fintype ι] (p : PMF ι) {Lf : ℝ}
    {f : ι → H → ℝ} {df : ι → H → H}
    (hf_conv : ∀ i : ι, ConvexOn ℝ univ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i)) (xStar : H) :
    ConvexOn ℝ univ (fun z ↦ ∑ i : ι, (p i).toReal * f i z) ∧
      HasFDerivAt (fun z ↦ ∑ i : ι, (p i).toReal * f i z)
        (innerSL ℝ ((fun z ↦ ∑ i : ι, (p i).toReal • df i z) xStar)) xStar := by
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, ?_⟩
  · dsimp only; rw [smul_eq_mul, smul_eq_mul]
    have hsum : ∑ i : ι, (p i).toReal * f i (a • x + b • y) ≤
        ∑ i : ι, (p i).toReal * (a * f i x + b * f i y) :=
      Finset.sum_le_sum fun i _ ↦ by
        have hc := (hf_conv i).2 (mem_univ x) (mem_univ y) ha hb hab
        rw [smul_eq_mul, smul_eq_mul] at hc
        exact mul_le_mul_of_nonneg_left hc ENNReal.toReal_nonneg
    refine hsum.trans_eq ?_
    simp_rw [show ∀ i : ι, (p i).toReal * (a * f i x + b * f i y) =
      a * ((p i).toReal * f i x) + b * ((p i).toReal * f i y) from fun _ ↦ by ring]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  · refine (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      ((hf_smooth i).hasFDerivAt xStar).const_mul (p i).toReal).congr_fderiv ?_
    ext v; simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, innerSL_apply_apply, sum_inner, real_inner_smul_left]

/-- **Single-step expected squared-distance contraction under componentwise strong convexity
(`\eqref{hps-proof3}`–`\eqref{hps-proof4}`):** under componentwise `μ`-strong convexity and
`Lf`-smoothness of `f i`, Slater's condition (`(m : ℝ) * (Btilde / ν) ≤ γ`), bounded gradient
variance `σStar ^ 2`, and mean-square constraint gradient bound `GStar ^ 2`. -/
theorem hpsStep_expected_sq_dist_le {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Fintype ι] {m : ℕ} (hm : 0 < m) (p : PMF ι)
    {μ Lf Lg ν Btilde γ σStar GStar : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) (hν : 0 < ν)
    {f : ι → H → ℝ} {df : ι → H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {η : ℝ≥0} (hη : 0 < η)
    (hf_sc : ∀ i : ι, StrongConvexOn univ μ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {xTil xStar : H} (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj (fun z ↦ ∑ i : ι, (p i).toReal * f i z) h)
      (feasibleSet g) xStar)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hγ : (m : ℝ) * (Btilde / ν) ≤ γ)
    (hσ : ∑ i : ι, (p i).toReal * ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤
      σStar ^ 2)
    (hG : (m : ℝ)⁻¹ * ∑ j : Fin m, ‖dg j xStar‖ ^ 2 ≤ GStar ^ 2) (x : H) :
    let q := @PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩
    ∑ ij : ι × Fin m, (p.prod q ij).toReal *
        ‖hpsStep df h γ g dg η x ij.1 ij.2 - xStar‖ ^ 2 ≤
      (1 - 2 * (η : ℝ) * μ * Lf / (μ + Lf)) * ‖x - xStar‖ ^ 2 -
        (1 / 2 - (η : ℝ) * γ * Lg) *
          ∑ ij : ι × Fin m, (p.prod q ij).toReal *
            ‖hpsStep df h γ g dg η x ij.1 ij.2 - x‖ ^ 2 -
        2 * (η : ℝ) * (1 / (μ + Lf) - 2 * (η : ℝ)) *
          ∑ i : ι, (p i).toReal * ‖df i x - df i xStar‖ ^ 2 +
        (η : ℝ) ^ 2 * (4 * γ ^ 2 * GStar ^ 2 + 8 * σStar ^ 2) := by
  intro q
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hBtilde_nn : 0 ≤ Btilde :=
    slater_gap_nonneg hh_prop hν hxTil_top hxTil_slater hxStar_top hmin hgap
  have hγ_nn : 0 ≤ γ := (mul_nonneg (Nat.cast_nonneg m) (div_nonneg hBtilde_nn hν.le)).trans hγ
  have hf_conv : ∀ i : ι, ConvexOn ℝ univ (f i) :=
    fun i ↦ strongConvexOn_zero.1 ((hf_sc i).mono hμ.le)
  obtain ⟨hfAvg_conv, hdfAvg⟩ := pmf_expectation_convex_and_fderiv p hf_conv hf_smooth xStar
  obtain ⟨-, -, -, yStarComp, -, -, -, hy_sub, -, hkkt, -, hy_var⟩ :=
    exists_kkt_penaltyComponent_subgradients (df := fun z ↦ ∑ i : ι, (p i).toReal • df i z)
      hm hfAvg_conv hh_prop hh_conv hg_conv hν hxTil_top hxTil_slater hxStar_feas hxStar_top
      hmin hgap hγ hdfAvg (fun j ↦ (hg_smooth j).hasFDerivAt xStar)
  have hdr := hpsStep_expected_drift_le hm p hh_prop hh_conv hh_lsc hγ_nn hη hg_conv hg_smooth
    hxStar_top hy_sub hkkt hy_var hσ hG x
  dsimp only at hdr
  have hp1 : ∑ i : ι, (p i).toReal = 1 := PMF.sum_toReal_eq_one p
  have hcoco_sum :
      (μ * Lf) / (μ + Lf) * ‖x - xStar‖ ^ 2 +
          1 / (μ + Lf) * ∑ i : ι, (p i).toReal * ‖df i x - df i xStar‖ ^ 2 ≤
        ∑ i : ι, (p i).toReal * ⟪df i x - df i xStar, x - xStar⟫_ℝ := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left
        (extended_cocoercivity hμ hLf (hf_sc i) (hf_smooth i) x xStar)
        (ENNReal.toReal_nonneg : 0 ≤ (p i).toReal)
    have hlhs :
        ∑ i : ι, (p i).toReal *
            ((μ * Lf) / (μ + Lf) * ‖x - xStar‖ ^ 2 +
              1 / (μ + Lf) * ‖df i x - df i xStar‖ ^ 2) =
          (μ * Lf) / (μ + Lf) * ‖x - xStar‖ ^ 2 +
            1 / (μ + Lf) * ∑ i : ι, (p i).toReal * ‖df i x - df i xStar‖ ^ 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
      · simp_rw [← Finset.sum_mul, hp1, one_mul]
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rwa [hlhs] at hsum
  have hcoco_mul := mul_le_mul_of_nonneg_left hcoco_sum (by positivity : (0 : ℝ) ≤ 2 * (η : ℝ))
  have hμLf_ne : μ + Lf ≠ 0 := (add_pos hμ hLf).ne'
  have hrew : ‖x - xStar‖ ^ 2 - 2 * (η : ℝ) * ((μ * Lf) / (μ + Lf) * ‖x - xStar‖ ^ 2) =
      (1 - 2 * (η : ℝ) * μ * Lf / (μ + Lf)) * ‖x - xStar‖ ^ 2 := by field_simp [hμLf_ne]
  linarith

/-- **Single-step expected squared-distance contraction under aggregate-only strong convexity:**
when only the aggregate objective `z ↦ ∑ i, (p i).toReal * f i z` is `μ`-strongly convex while
each `f i` is convex and `Lf`-smooth, applying `aggregate_strongConvex_smooth_interpolation` with
`θ = 1 / 2` yields contraction rate `1 - η * μ` and smoothness threshold `1 / (2 * Lf)`. -/
theorem hpsStep_expected_sq_dist_le_of_aggregate_strongConvexOn {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι] {m : ℕ}
    (hm : 0 < m) (p : PMF ι) {μ Lf Lg ν Btilde γ σStar GStar : ℝ}
    (hLf : 0 < Lf) (hν : 0 < ν) {f : ι → H → ℝ} {df : ι → H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {η : ℝ≥0} (hη : 0 < η)
    (hf_conv : ∀ i : ι, ConvexOn ℝ univ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hf_agg_sc : StrongConvexOn univ μ (fun z ↦ ∑ i : ι, (p i).toReal * f i z))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {xTil xStar : H} (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj (fun z ↦ ∑ i : ι, (p i).toReal * f i z) h)
      (feasibleSet g) xStar)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hγ : (m : ℝ) * (Btilde / ν) ≤ γ)
    (hσ : ∑ i : ι, (p i).toReal * ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤
      σStar ^ 2)
    (hG : (m : ℝ)⁻¹ * ∑ j : Fin m, ‖dg j xStar‖ ^ 2 ≤ GStar ^ 2) (x : H) :
    let q := @PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩
    ∑ ij : ι × Fin m, (p.prod q ij).toReal *
        ‖hpsStep df h γ g dg η x ij.1 ij.2 - xStar‖ ^ 2 ≤
      (1 - (η : ℝ) * μ) * ‖x - xStar‖ ^ 2 -
        (1 / 2 - (η : ℝ) * γ * Lg) *
          ∑ ij : ι × Fin m, (p.prod q ij).toReal *
            ‖hpsStep df h γ g dg η x ij.1 ij.2 - x‖ ^ 2 -
        2 * (η : ℝ) * (1 / (2 * Lf) - 2 * (η : ℝ)) *
          ∑ i : ι, (p i).toReal * ‖df i x - df i xStar‖ ^ 2 +
        (η : ℝ) ^ 2 * (4 * γ ^ 2 * GStar ^ 2 + 8 * σStar ^ 2) := by
  intro q
  have hBtilde_nn : 0 ≤ Btilde :=
    slater_gap_nonneg hh_prop hν hxTil_top hxTil_slater hxStar_top hmin hgap
  have hγ_nn : 0 ≤ γ := (mul_nonneg (Nat.cast_nonneg m) (div_nonneg hBtilde_nn hν.le)).trans hγ
  obtain ⟨hfAvg_conv, hdfAvg⟩ := pmf_expectation_convex_and_fderiv p hf_conv hf_smooth xStar
  obtain ⟨-, -, -, yStarComp, -, -, -, hy_sub, -, hkkt, -, hy_var⟩ :=
    exists_kkt_penaltyComponent_subgradients (df := fun z ↦ ∑ i : ι, (p i).toReal • df i z)
      hm hfAvg_conv hh_prop hh_conv hg_conv hν hxTil_top hxTil_slater hxStar_feas hxStar_top
      hmin hgap hγ hdfAvg (fun j ↦ (hg_smooth j).hasFDerivAt xStar)
  have hdr := hpsStep_expected_drift_le hm p hh_prop hh_conv hh_lsc hγ_nn hη hg_conv hg_smooth
    hxStar_top hy_sub hkkt hy_var hσ hG x
  dsimp only at hdr
  have hinterp := aggregate_strongConvex_smooth_interpolation p hLf hf_conv hf_smooth hf_agg_sc
    (θ := 1 / 2) ⟨by norm_num, by norm_num⟩ x xStar
  have hinterp_mul := mul_le_mul_of_nonneg_left hinterp
    (by positivity : (0 : ℝ) ≤ 2 * (η : ℝ))
  have hLf_ne : Lf ≠ 0 := hLf.ne'
  rw [show (1 - (1 / 2 : ℝ)) / Lf = 1 / (2 * Lf) by field_simp [hLf_ne]; norm_num] at hinterp_mul
  linarith

end SingleStepBounds

/-! ### Section 3: Multi-Step Convergence Rates, Feasible-Set Distance, and SFO Complexity -/

section MultiStepAndComplexity

/-- Variant of `hpsTraj_reclem_bound` restricting the single-step hypothesis to an invariant
predicate `P : H → Prop` preserved along `hpsTraj` (such as effective-domain membership
`fun x ↦ h x ≠ ⊤`). -/
theorem hpsTraj_reclem_bound_on {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {m : ℕ} (hm : 0 < m) (p : PMF ι) {a L B Bx γ : ℝ}
    (ha : 0 < a) (hL : 0 < L) (haL : a ≤ 2 * L) (hB : 0 ≤ B)
    {df : ι → H → H} {h : H → EReal} {g : Fin m → H → ℝ} {dg : Fin m → H → H}
    {η : ℕ → ℝ≥0} (hη_eq : ∀ t, 1 ≤ t → (η t : ℝ) = reclemStepsize a L t)
    {P : H → Prop} {x₁ xStar : H} (hP₁ : P x₁)
    (hP_step : ∀ t, 1 ≤ t → ∀ (x : H) (i : ι) (j : Fin m),
      P x → P (hpsStep df h γ g dg (η t) x i j))
    (hx₁_bound : ‖x₁ - xStar‖ ^ 2 ≤ Bx)
    (hstep : ∀ t, 1 ≤ t → ∀ x : H, P x →
      ∑ ij : ι × Fin m, (p.prod (@PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩) ij).toReal *
          ‖hpsStep df h γ g dg (η t) x ij.1 ij.2 - xStar‖ ^ 2 ≤
        (1 - a * (η t : ℝ)) * ‖x - xStar‖ ^ 2 + (η t : ℝ) ^ 2 * B)
    {T : ℕ} (hT : 1 ≤ T) :
    let pq := p.prod (@PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩)
    ∫ ω, ‖hpsTraj df h γ g dg η x₁ (T - 1) ω - xStar‖ ^ 2
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ pq.toMeasure) ≤
      4 * B / (a ^ 2 * (T : ℝ)) + (4 * L ^ 2 / (a ^ 2 * (T : ℝ) ^ 2)) * Bx := by
  intro pq
  have hP_traj : ∀ (k : ℕ) (ω : Fin k → ι × Fin m), P (hpsTraj df h γ g dg η x₁ k ω) := by
    intro k
    induction k with
    | zero => intro _; simpa only [hpsTraj_zero] using hP₁
    | succ k ih =>
      intro ω
      rw [hpsTraj_succ]
      exact hP_step (k + 1) (Nat.succ_pos k) _ _ _ (ih (Fin.init ω))
  set X : ℕ → ℝ := fun t ↦ if t = 0 then 0 else
    ∫ ω, ‖hpsTraj df h γ g dg η x₁ (t - 1) ω - xStar‖ ^ 2
      ∂Measure.pi (fun _ : Fin (t - 1) ↦ pq.toMeasure)
  have hX_nn (t : ℕ) : 0 ≤ X t := by
    dsimp only [X]; split_ifs with ht0
    · exact le_rfl
    · rw [integral_pi_toMeasure_eq_sum]; exact Finset.sum_nonneg fun ω _ ↦
        mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (sq_nonneg _)
  have hrec (t : ℕ) (ht1 : 1 ≤ t) (_ : t < T) :
      X (t + 1) ≤ (1 - a * reclemStepsize a L t) * X t + (reclemStepsize a L t) ^ 2 * B := by
    have ht0 : t ≠ 0 := by omega
    have ht1_ne : t + 1 ≠ 0 := by omega
    set k : ℕ := t - 1
    have hk_succ : k + 1 = t := Nat.sub_add_cancel ht1
    have hinit_id (ω : Fin k → ι × Fin m) (ij : ι × Fin m) :
        Fin.init (Fin.snoc (α := fun _ ↦ ι × Fin m) ω ij) = ω := by
      funext s; simp [Fin.init, Fin.snoc_castSucc]
    have hX_succ :
        X (t + 1) =
          ∫ ω, ∑ ij : ι × Fin m, (pq ij).toReal *
            ‖hpsStep df h γ g dg (η (k + 1))
              (hpsTraj df h γ g dg η x₁ k ω) ij.1 ij.2 - xStar‖ ^ 2
            ∂Measure.pi (fun _ : Fin k ↦ pq.toMeasure) := by
      simp only [X, ht1_ne, ↓reduceIte]
      rw [show t + 1 - 1 = k + 1 by omega, integral_pi_toMeasure_succ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
        Finset.sum_congr rfl fun ij _ ↦ ?_)
      simp [hinit_id ω ij]
    have hstep_ω (ω : Fin k → ι × Fin m) :
        ∑ ij : ι × Fin m, (pq ij).toReal *
            ‖hpsStep df h γ g dg (η (k + 1))
              (hpsTraj df h γ g dg η x₁ k ω) ij.1 ij.2 - xStar‖ ^ 2 ≤
          (1 - a * (η (k + 1) : ℝ)) * ‖hpsTraj df h γ g dg η x₁ k ω - xStar‖ ^ 2 +
            (η (k + 1) : ℝ) ^ 2 * B :=
      hk_succ ▸ hstep t ht1 (hpsTraj df h γ g dg η x₁ k ω) (hP_traj k ω)
    have hmono := integral_pi_toMeasure_mono pq k hstep_ω
    have hη_t : (η (k + 1) : ℝ) = reclemStepsize a L t := hk_succ ▸ hη_eq t ht1
    rw [hX_succ, integral_pi_toMeasure_eq_sum]
    simp only [X, ht0, ↓reduceIte]
    change _ ≤ (1 - a * reclemStepsize a L t) *
      (∫ ω, ‖hpsTraj df h γ g dg η x₁ k ω - xStar‖ ^ 2
        ∂Measure.pi (fun _ : Fin k ↦ pq.toMeasure)) +
      reclemStepsize a L t ^ 2 * B
    rw [integral_pi_toMeasure_eq_sum]
    rw [hη_t, integral_pi_toMeasure_eq_sum, integral_pi_toMeasure_eq_sum] at hmono
    simp only [smul_eq_mul] at hmono ⊢
    have hrhs_int :
        ∑ ω : Fin k → ι × Fin m, (∏ s : Fin k, (pq (ω s)).toReal) *
            ((1 - a * (η (k + 1) : ℝ)) * ‖hpsTraj df h γ g dg η x₁ k ω - xStar‖ ^ 2 +
              (η (k + 1) : ℝ) ^ 2 * B) =
          (1 - a * (η (k + 1) : ℝ)) *
              (∑ ω : Fin k → ι × Fin m, (∏ s : Fin k, (pq (ω s)).toReal) *
                ‖hpsTraj df h γ g dg η x₁ k ω - xStar‖ ^ 2) +
            (η (k + 1) : ℝ) ^ 2 * B := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [← Finset.sum_mul, sum_prod_pmf_toReal_eq_one, one_mul]
    rw [hη_t] at hrhs_int; linarith
  have hbound := reclem_bound_zero_Y ha hL haL hB hT (fun t _ _ ↦ hX_nn t) hrec
  have hT0 : T ≠ 0 := by omega
  have hX1 : X 1 ≤ Bx := by
    have h10 : (1 : ℕ) ≠ 0 := one_ne_zero
    simp only [X, h10, ↓reduceIte]
    rw [show (1 : ℕ) - 1 = 0 from rfl, integral_pi_toMeasure_zero]
    simpa only [hpsTraj_zero] using hx₁_bound
  have hXT : X T =
      ∫ ω, ‖hpsTraj df h γ g dg η x₁ (T - 1) ω - xStar‖ ^ 2
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ pq.toMeasure) := by
    simp only [X, hT0, ↓reduceIte]
  rw [← hXT]
  linarith [mul_le_mul_of_nonneg_left hX1
    (by positivity : (0 : ℝ) ≤ 4 * L ^ 2 / (a ^ 2 * (T : ℝ) ^ 2))]

/-- Generic multi-step recurrence wrapper for `hpsTraj` under `reclemStepsize a L`, converting a
single-step expected squared-distance contraction into the `T`-iterate bound via
`reclem_bound_zero_Y`. -/
theorem hpsTraj_reclem_bound {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {m : ℕ} (hm : 0 < m) (p : PMF ι) {a L B Bx γ : ℝ}
    (ha : 0 < a) (hL : 0 < L) (haL : a ≤ 2 * L) (hB : 0 ≤ B)
    {df : ι → H → H} {h : H → EReal} {g : Fin m → H → ℝ} {dg : Fin m → H → H}
    {η : ℕ → ℝ≥0} (hη_eq : ∀ t, 1 ≤ t → (η t : ℝ) = reclemStepsize a L t)
    {x₁ xStar : H} (hx₁_bound : ‖x₁ - xStar‖ ^ 2 ≤ Bx)
    (hstep : ∀ t, 1 ≤ t → ∀ x : H,
      ∑ ij : ι × Fin m, (p.prod (@PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩) ij).toReal *
          ‖hpsStep df h γ g dg (η t) x ij.1 ij.2 - xStar‖ ^ 2 ≤
        (1 - a * (η t : ℝ)) * ‖x - xStar‖ ^ 2 + (η t : ℝ) ^ 2 * B)
    {T : ℕ} (hT : 1 ≤ T) :
    let pq := p.prod (@PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩)
    ∫ ω, ‖hpsTraj df h γ g dg η x₁ (T - 1) ω - xStar‖ ^ 2
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ pq.toMeasure) ≤
      4 * B / (a ^ 2 * (T : ℝ)) + (4 * L ^ 2 / (a ^ 2 * (T : ℝ) ^ 2)) * Bx :=
  hpsTraj_reclem_bound_on hm p ha hL haL hB hη_eq (P := fun _ ↦ True) trivial
    (fun _ _ _ _ _ _ ↦ trivial) hx₁_bound (fun t ht x _ ↦ hstep t ht x) hT

/-- Shared smooth multi-step rate wrapper converting any single-step smooth contraction with
parameters `(a, c_sm, L)` satisfying `μ ≤ a`, `0 < c_sm`, `a ≤ 2 * L`, `2 * (γ * Lg) ≤ L`,
`2 ≤ c_sm * L`, and `L ^ 2 ≤ 16 * max (γ ^ 2 * Lg ^ 2) (Lf ^ 2)` into the `O(1 / T + 1 / T ^ 2)`
trajectory bound. -/
theorem hpsTraj_smooth_rate {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {m : ℕ} (hm : 0 < m) (p : PMF ι)
    {μ Lf Lg γ σStar GStar Bx a c_sm L : ℝ}
    (hμ : 0 < μ) (hBx : 0 ≤ Bx) (hμ_le_a : μ ≤ a) (hc_sm : 0 < c_sm) (hL : 0 < L)
    (haL : a ≤ 2 * L) (hLgL : 2 * (γ * Lg) ≤ L) (hcL : 2 ≤ c_sm * L)
    (hL_sq : L ^ 2 ≤ 16 * max (γ ^ 2 * Lg ^ 2) (Lf ^ 2))
    {df : ι → H → H} {h : H → EReal} {g : Fin m → H → ℝ} {dg : Fin m → H → H}
    {η : ℕ → ℝ≥0} (hη_pos : ∀ t, 0 < η t) (hη_le : ∀ t, (η t : ℝ) ≤ L⁻¹)
    (hη_eq : ∀ t, 1 ≤ t → (η t : ℝ) = reclemStepsize a L t)
    {x₁ xStar : H} (hx₁_bound : ‖x₁ - xStar‖ ^ 2 ≤ Bx)
    (hstep : ∀ t, 1 ≤ t → ∀ x : H,
      ∑ ij : ι × Fin m, (p.prod (@PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩) ij).toReal *
          ‖hpsStep df h γ g dg (η t) x ij.1 ij.2 - xStar‖ ^ 2 ≤
        (1 - a * (η t : ℝ)) * ‖x - xStar‖ ^ 2 -
          (1 / 2 - (η t : ℝ) * γ * Lg) *
            ∑ ij : ι × Fin m, (p.prod (@PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩) ij).toReal *
              ‖hpsStep df h γ g dg (η t) x ij.1 ij.2 - x‖ ^ 2 -
          2 * (η t : ℝ) * (c_sm - 2 * (η t : ℝ)) *
            ∑ i : ι, (p i).toReal * ‖df i x - df i xStar‖ ^ 2 +
          (η t : ℝ) ^ 2 * (4 * γ ^ 2 * GStar ^ 2 + 8 * σStar ^ 2))
    {T : ℕ} (hT : 1 ≤ T) :
    let pq := p.prod (@PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩)
    ∫ ω, ‖hpsTraj df h γ g dg η x₁ (T - 1) ω - xStar‖ ^ 2
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ pq.toMeasure) ≤
      16 * (γ ^ 2 * GStar ^ 2 + 2 * σStar ^ 2) / (μ ^ 2 * (T : ℝ)) +
        64 * max (γ ^ 2 * Lg ^ 2) (Lf ^ 2) * Bx / (μ ^ 2 * (T : ℝ) ^ 2) := by
  intro pq
  have ha_pos : 0 < a := lt_of_lt_of_le hμ hμ_le_a
  set B : ℝ := 4 * γ ^ 2 * GStar ^ 2 + 8 * σStar ^ 2
  have hB_nn : 0 ≤ B := by positivity
  have hstep' (t : ℕ) (ht1 : 1 ≤ t) (x : H) :
      ∑ ij : ι × Fin m, (pq ij).toReal *
          ‖hpsStep df h γ g dg (η t) x ij.1 ij.2 - xStar‖ ^ 2 ≤
        (1 - a * (η t : ℝ)) * ‖x - xStar‖ ^ 2 + (η t : ℝ) ^ 2 * B := by
    have hηt_pos : (0 : ℝ) < (η t : ℝ) := NNReal.coe_pos.2 (hη_pos t)
    have hηL : (η t : ℝ) * L ≤ 1 := by
      have h1 := hη_le t; rw [inv_eq_one_div] at h1; exact (le_div_iff₀ hL).1 h1
    have hc1_nn : 0 ≤ 1 / 2 - (η t : ℝ) * γ * Lg := by
      linarith [mul_le_mul_of_nonneg_left hLgL hηt_pos.le]
    have hc2_nn : 0 ≤ c_sm - 2 * (η t : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_left hcL hηt_pos.le
      have hm2 : 2 * (η t : ℝ) ≤ (η t : ℝ) * L * c_sm := by
        have hrew : (η t : ℝ) * (c_sm * L) = (η t : ℝ) * L * c_sm := by ring
        linarith
      nlinarith
    have hdrop1 : 0 ≤ (1 / 2 - (η t : ℝ) * γ * Lg) *
        ∑ ij : ι × Fin m, (pq ij).toReal * ‖hpsStep df h γ g dg (η t) x ij.1 ij.2 - x‖ ^ 2 :=
      mul_nonneg hc1_nn (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    have hdrop2 : 0 ≤ 2 * (η t : ℝ) * (c_sm - 2 * (η t : ℝ)) *
        ∑ i : ι, (p i).toReal * ‖df i x - df i xStar‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) hc2_nn)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    have hs := hstep t ht1 x; dsimp only [pq, B] at hs ⊢; linarith
  have hmain := hpsTraj_reclem_bound hm p ha_pos hL haL hB_nn hη_eq hx₁_bound hstep' hT
  dsimp only at hmain
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have ha_sq_ge : μ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hμ.le hμ_le_a 2
  have hterm1 : 4 * B / (a ^ 2 * (T : ℝ)) ≤
      16 * (γ ^ 2 * GStar ^ 2 + 2 * σStar ^ 2) / (μ ^ 2 * (T : ℝ)) := by
    rw [show 4 * B = 16 * (γ ^ 2 * GStar ^ 2 + 2 * σStar ^ 2) by dsimp only [B]; ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right ha_sq_ge hT_pos.le)
  have hterm2 : (4 * L ^ 2 / (a ^ 2 * (T : ℝ) ^ 2)) * Bx ≤
      64 * max (γ ^ 2 * Lg ^ 2) (Lf ^ 2) * Bx / (μ ^ 2 * (T : ℝ) ^ 2) := by
    have h1 : 4 * L ^ 2 / (a ^ 2 * (T : ℝ) ^ 2) ≤ 4 * L ^ 2 / (μ ^ 2 * (T : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right ha_sq_ge (sq_nonneg (T : ℝ)))
    have h2 : 4 * L ^ 2 / (μ ^ 2 * (T : ℝ) ^ 2) ≤
        64 * max (γ ^ 2 * Lg ^ 2) (Lf ^ 2) / (μ ^ 2 * (T : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right (h1.trans h2) hBx
  linarith

end MultiStepAndComplexity

end Papers.arxiv_2512_13017

end

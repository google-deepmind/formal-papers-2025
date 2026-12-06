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

public import Papers.arxiv_2512_13017.NHPSRates

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Nested Hinge-Proximal SGD (N-HPS): Convergence Rates Under Aggregate Strong Convexity

Formalization of last-iterate convergence rates, inner-iteration budget, and SFO complexity
(`Theorem \label{nhps-thm}`) under aggregate-only `μ`-strong convexity (`Assumption \ref{sc}`)
and componentwise convexity and `Lf`-smoothness (`Assumption \ref{a1}`) for Rajoriya, Pradhan,
and Rajawat (`arXiv:2512.13017`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_13017.nhpsAggStepsize`, `Papers.arxiv_2512_13017.nhpsAggOmega`,
  `Papers.arxiv_2512_13017.nhpsAggInnerIters`,
  `Papers.arxiv_2512_13017.nhpsAdaptiveAggInnerIters`: schedule, splitting parameter, and
  inner-loop iteration budgets.
* `Papers.arxiv_2512_13017.nhpsAggOuterStep_expected_sq_dist_le`,
  `Papers.arxiv_2512_13017.nhpsAgg_expected_sq_dist_le`: `O(1 / T + 1 / T ^ 2)` convergence.
* `Papers.arxiv_2512_13017.nhpsAgg_expected_z_dist_sq_le`,
  `Papers.arxiv_2512_13017.nhpsAgg_expected_total_inner_iters_le`,
  `Papers.arxiv_2512_13017.nhpsAgg_sfo_complexity`: `O(1)` iterate bound, `O(T log T)` inner
  SFO budget, and `O((1 / (μ^2 ε) + κ_f / √ε) log(1 / ε))` SFO complexity.

## Source correspondence & notes

`arxiv15.tex`, Assumption `\ref{sc}` (line 353) and Theorem
`\label{nhps-thm}` (lines 722–812); handles aggregate-only strong convexity via
`nhpsSubproblem_expected_sq_dist_le_of_aggregate_strongConvexOn` and wires `nhpsAdaptiveRegBound`
to eliminate extra regularizer monotonicity assumptions.
-/

public section

noncomputable section

open MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2512_13017

private lemma pos_of_pmf_fin_agg {m : ℕ} (q : PMF (Fin m)) : 0 < m := by
  by_contra! hm0
  obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm0
  have h1 := PMF.sum_toReal_eq_one q
  simp at h1

/-! ### Section 1: Aggregate-Strong-Convexity Schedule and Inner-Loop Budget -/

section AggSchedule

/-- Diminishing outer step-size schedule `η_t = reclemStepsize (μ / 2) (8 * Lf) t` under
aggregate-only strong convexity. -/
def nhpsAggStepsize (μ Lf : ℝ) (t : ℕ) : ℝ := reclemStepsize (μ / 2) (8 * Lf) t

/-- Defining formula for `nhpsAggStepsize`. -/
theorem nhpsAggStepsize_def (μ Lf : ℝ) (t : ℕ) :
    nhpsAggStepsize μ Lf t = reclemStepsize (μ / 2) (8 * Lf) t := by rfl

/-- `nhpsAggStepsize μ Lf t` is strictly positive whenever `0 < μ` and `0 < Lf`. -/
theorem nhpsAggStepsize_pos {μ Lf : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) (t : ℕ) :
    0 < nhpsAggStepsize μ Lf t :=
  nhpsAggStepsize_def μ Lf t ▸ reclemStepsize_pos (by positivity) (by positivity) t

/-- Upper bound `nhpsAggStepsize μ Lf t ≤ (8 * Lf)⁻¹` for `0 < μ`, `0 < Lf`, and all `t`. -/
theorem nhpsAggStepsize_le_inv {μ Lf : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) (t : ℕ) :
    nhpsAggStepsize μ Lf t ≤ (8 * Lf)⁻¹ :=
  nhpsAggStepsize_def μ Lf t ▸ reclemStepsize_le_inv (by positivity) (by positivity) t

/-- `nhpsAggStepsize μ Lf` is antitone in `t`. -/
theorem nhpsAggStepsize_antitone {μ Lf : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) :
    Antitone (nhpsAggStepsize μ Lf) := fun _ _ hst ↦
  nhpsAggStepsize_def μ Lf _ ▸ nhpsAggStepsize_def μ Lf _ ▸
    reclemStepsize_antitone (by positivity) (by positivity) hst

/-- Young-splitting parameter `ω_t = 2 / (η_t * μ) - 2` under aggregate-only strong convexity. -/
def nhpsAggOmega (μ η : ℝ) : ℝ := 2 / (η * μ) - 2

/-- Defining formula for `nhpsAggOmega`. -/
theorem nhpsAggOmega_def (μ η : ℝ) : nhpsAggOmega μ η = 2 / (η * μ) - 2 := by rfl

/-- When `0 < μ ≤ Lf`, `0 < η`, and `η ≤ (8 * Lf)⁻¹`, we have `14 ≤ nhpsAggOmega μ η`. -/
theorem fourteen_le_nhpsAggOmega {μ Lf η : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) (hμLf : μ ≤ Lf)
    (hη0 : 0 < η) (hη_le : η ≤ (8 * Lf)⁻¹) : 14 ≤ nhpsAggOmega μ η := by
  rw [nhpsAggOmega_def]; rw [inv_eq_one_div] at hη_le
  have hηLf : η * (8 * Lf) ≤ 1 := (le_div_iff₀ (by positivity)).1 hη_le
  linarith [(le_div_iff₀ (by positivity)).2 (by nlinarith : 16 * (η * μ) ≤ 2)]

/-- Exact contraction-factor identity
`(1 + 1 / nhpsAggOmega μ η) * (1 - μ * η) = 1 - (μ / 2) * η`. -/
theorem nhpsAggOmega_contract_coeff {μ Lf η : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) (hμLf : μ ≤ Lf)
    (hη0 : 0 < η) (hη_le : η ≤ (8 * Lf)⁻¹) :
    (1 + 1 / nhpsAggOmega μ η) * (1 - μ * η) = 1 - (μ / 2) * η := by
  have hω_ne : nhpsAggOmega μ η ≠ 0 := by linarith [fourteen_le_nhpsAggOmega hμ hLf hμLf hη0 hη_le]
  rw [inv_eq_one_div] at hη_le
  have hηLf : η * (8 * Lf) ≤ 1 := (le_div_iff₀ (by positivity)).1 hη_le
  rw [nhpsAggOmega_def] at hω_ne ⊢
  field_simp [hω_ne, hμ.ne', hη0.ne', (by nlinarith : 2 - 2 * (η * μ) ≠ 0),
    (by nlinarith : 1 - η * μ ≠ 0)]; ring

/-- Upper bound `1 + 1 / nhpsAggOmega μ η ≤ 5 / 4` when `0 < μ ≤ Lf` and `0 < η ≤ (8 * Lf)⁻¹`. -/
theorem one_add_inv_nhpsAggOmega_le {μ Lf η : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf) (hμLf : μ ≤ Lf)
    (hη0 : 0 < η) (hη_le : η ≤ (8 * Lf)⁻¹) : 1 + 1 / nhpsAggOmega μ η ≤ 5 / 4 := by
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 14)
    (fourteen_le_nhpsAggOmega hμ hLf hμLf hη0 hη_le)]

section InnerBudget

variable {H : Type*} [NormedAddCommGroup H]

/-- Inner-loop iteration count
`τ_t = max 1 (Nat.ceil ((1 / 2) * Real.log (((t : ℝ) + 32) * (2 * Lf / μ)) *
  (1 + Lg / (2 * ν) * ‖z - xTil‖ ^ 2)))` under aggregate-only strong convexity. -/
def nhpsAggInnerIters (μ Lf Lg ν : ℝ) (t : ℕ) (z xTil : H) : ℕ :=
  max 1 (Nat.ceil ((1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (2 * Lf / μ)) *
    (1 + Lg / (2 * ν) * ‖z - xTil‖ ^ 2)))

/-- Defining formula for `nhpsAggInnerIters`. -/
theorem nhpsAggInnerIters_def (μ Lf Lg ν : ℝ) (t : ℕ) (z xTil : H) :
    nhpsAggInnerIters μ Lf Lg ν t z xTil =
      max 1 (Nat.ceil ((1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (2 * Lf / μ)) *
        (1 + Lg / (2 * ν) * ‖z - xTil‖ ^ 2))) := by rfl

/-- `nhpsAggInnerIters` is always at least `1`. -/
theorem one_le_nhpsAggInnerIters (μ Lf Lg ν : ℝ) (t : ℕ) (z xTil : H) :
    1 ≤ nhpsAggInnerIters μ Lf Lg ν t z xTil := le_max_left 1 _

/-- Upper bound on `(nhpsAggInnerIters μ Lf Lg ν t z xTil : ℝ)` for `0 < μ ≤ Lf`. -/
theorem nhpsAggInnerIters_le {μ Lf Lg ν : ℝ} (hμ : 0 < μ) (hμLf : μ ≤ Lf) (hLg : 0 ≤ Lg)
    (hν : 0 < ν) (t : ℕ) (z xTil : H) :
    (nhpsAggInnerIters μ Lf Lg ν t z xTil : ℝ) ≤
      1 + (1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (2 * Lf / μ)) *
        (1 + Lg / (2 * ν) * ‖z - xTil‖ ^ 2) := by
  have h1 : 1 ≤ Lf / μ := (one_le_div hμ).2 hμLf
  have hlog_nn : 0 ≤ Real.log (((t : ℝ) + 32) * (2 * Lf / μ)) := Real.log_nonneg (by
    have : 2 ≤ 2 * Lf / μ := by rw [mul_div_assoc]; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) t])
  have hy_nn : 0 ≤ (1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (2 * Lf / μ)) *
      (1 + Lg / (2 * ν) * ‖z - xTil‖ ^ 2) := by positivity
  rw [nhpsAggInnerIters_def, Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (by linarith [Nat.ceil_lt_add_one hy_nn])

/-- Sufficient inner-loop contraction guarantee under aggregate-only strong convexity: for
`η = nhpsAggStepsize μ Lf t`, `ω = nhpsAggOmega μ η`, `β = nhpsBeta ν Lg z xTil`, and
`τ = nhpsAggInnerIters μ Lf Lg ν t z xTil`, we have `((1 - β) / (1 + β)) ^ τ ≤ 1 / (4 * ω)`. -/
theorem pow_nhpsBeta_nhpsAggInnerIters_le {μ Lf Lg ν : ℝ} (hμ : 0 < μ) (hLf : 0 < Lf)
    (hμLf : μ ≤ Lf) (hLg : 0 ≤ Lg) (hν : 0 < ν) (t : ℕ) (z xTil : H) :
    let η := nhpsAggStepsize μ Lf t
    let ω := nhpsAggOmega μ η
    let β := nhpsBeta ν Lg z xTil
    let τ := nhpsAggInnerIters μ Lf Lg ν t z xTil
    ((1 - β) / (1 + β)) ^ τ ≤ 1 / (4 * ω) := by
  intro η ω β τ
  have hη_pos : 0 < η := nhpsAggStepsize_pos hμ hLf t
  have hω_pos : 0 < ω := by
    linarith [fourteen_le_nhpsAggOmega hμ hLf hμLf hη_pos (nhpsAggStepsize_le_inv hμ hLf t)]
  have h4ω : 4 * ω ≤ ((t : ℝ) + 32) * (2 * Lf / μ) := by
    have hη_eq : η = 2 / ((μ / 2) * (t : ℝ) + 2 * (8 * Lf)) :=
      (nhpsAggStepsize_def μ Lf t).trans (reclemStepsize_def _ _ t)
    have h8_eq : 8 / (η * μ) = 2 * (t : ℝ) + 64 * (Lf / μ) := by
      rw [hη_eq]; field_simp [hμ.ne', (by positivity : (μ / 2) * (t : ℝ) + 2 * (8 * Lf) ≠ 0)]
      ring
    have h4ω_le : 4 * ω ≤ 8 / (η * μ) := by
      dsimp only [ω]; rw [nhpsAggOmega_def]
      linarith [show 4 * (2 / (η * μ) - 2) = 8 / (η * μ) - 8 by ring]
    have h1 : 1 ≤ Lf / μ := (one_le_div hμ).2 hμLf
    have hmul : 2 * (t : ℝ) ≤ (t : ℝ) * (2 * (Lf / μ)) := by
      nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ (t : ℝ))]
    linarith [show (t : ℝ) * (2 * (Lf / μ)) + 64 * (Lf / μ) = ((t : ℝ) + 32) * (2 * Lf / μ) by
      ring]
  have hlog_le : Real.log (1 / (1 / (4 * ω))) ≤ Real.log (((t : ℝ) + 32) * (2 * Lf / μ)) := by
    rw [show 1 / (1 / (4 * ω)) = 4 * ω by field_simp [hω_pos.ne']]
    exact Real.log_le_log (by positivity) h4ω
  have hdiv_eq : Real.log (((t : ℝ) + 32) * (2 * Lf / μ)) / (2 * β) =
      (1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (2 * Lf / μ)) *
        (1 + Lg / (2 * ν) * ‖z - xTil‖ ^ 2) := by
    dsimp only [β]; rw [nhpsBeta_def]
    field_simp [hν.ne', (by positivity : 2 * ν + Lg * ‖z - xTil‖ ^ 2 ≠ 0)]
  refine pow_one_sub_div_one_add_le (nhpsBeta_pos hν hLg z xTil) (nhpsBeta_le_one hν hLg z xTil)
    (div_pos one_pos (mul_pos (by norm_num) hω_pos))
    (one_le_nhpsAggInnerIters μ Lf Lg ν t z xTil) ?_
  exact (div_le_div_of_nonneg_right hlog_le
    (mul_nonneg zero_le_two (nhpsBeta_pos hν hLg z xTil).le)).trans (hdiv_eq.trans_le
    ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 1 _))))

/-- Adaptive inner-loop iteration count under aggregate-only strong convexity
`τ_t = max 1 (Nat.ceil ((1 / 2) * Real.log (((t : ℝ) + 32) * (2 * Lf / μ)) *
  (1 + Lg / (2 * ν) * (‖z - xTil‖ ^ 2 + 2 * η * Bh))))` matching `nhpsAdaptiveBeta`. -/
def nhpsAdaptiveAggInnerIters (μ Lf Lg ν : ℝ) (η : ℝ≥0) (Bh : ℝ) (t : ℕ) (z xTil : H) : ℕ :=
  max 1 (Nat.ceil ((1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (2 * Lf / μ)) *
    (1 + Lg / (2 * ν) * (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh))))

/-- Defining formula for `nhpsAdaptiveAggInnerIters`. -/
theorem nhpsAdaptiveAggInnerIters_def (μ Lf Lg ν : ℝ) (η : ℝ≥0) (Bh : ℝ) (t : ℕ)
    (z xTil : H) :
    nhpsAdaptiveAggInnerIters μ Lf Lg ν η Bh t z xTil =
      max 1 (Nat.ceil ((1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (2 * Lf / μ)) *
        (1 + Lg / (2 * ν) * (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh)))) := by rfl

/-- At `Bh = 0`, `nhpsAdaptiveAggInnerIters` reduces to `nhpsAggInnerIters`. -/
@[simp, grind =]
theorem nhpsAdaptiveAggInnerIters_zero (μ Lf Lg ν : ℝ) (η : ℝ≥0) (t : ℕ) (z xTil : H) :
    nhpsAdaptiveAggInnerIters μ Lf Lg ν η 0 t z xTil =
      nhpsAggInnerIters μ Lf Lg ν t z xTil := by
  simp [nhpsAdaptiveAggInnerIters_def, nhpsAggInnerIters_def]

/-- `nhpsAdaptiveAggInnerIters` is always at least `1`. -/
theorem one_le_nhpsAdaptiveAggInnerIters (μ Lf Lg ν : ℝ) (η : ℝ≥0) (Bh : ℝ) (t : ℕ)
    (z xTil : H) :
    1 ≤ nhpsAdaptiveAggInnerIters μ Lf Lg ν η Bh t z xTil := le_max_left 1 _

/-- Upper bound on `(nhpsAdaptiveAggInnerIters μ Lf Lg ν η Bh t z xTil : ℝ)` for
`0 < μ ≤ Lf`, `0 ≤ Lg`, `0 < ν`, and `0 ≤ Bh`. -/
theorem nhpsAdaptiveAggInnerIters_le {μ Lf Lg ν : ℝ} (hμ : 0 < μ) (hμLf : μ ≤ Lf) (hLg : 0 ≤ Lg)
    (hν : 0 < ν) (η : ℝ≥0) {Bh : ℝ} (hBh : 0 ≤ Bh) (t : ℕ) (z xTil : H) :
    (nhpsAdaptiveAggInnerIters μ Lf Lg ν η Bh t z xTil : ℝ) ≤
      1 + (1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (2 * Lf / μ)) *
        (1 + Lg / (2 * ν) * (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh)) := by
  have h1 : 1 ≤ Lf / μ := (one_le_div hμ).2 hμLf
  have hlog_nn : 0 ≤ Real.log (((t : ℝ) + 32) * (2 * Lf / μ)) := Real.log_nonneg (by
    have : 2 ≤ 2 * Lf / μ := by rw [mul_div_assoc]; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) t])
  have hy_nn : 0 ≤ (1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (2 * Lf / μ)) *
      (1 + Lg / (2 * ν) * (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh)) := by positivity
  rw [nhpsAdaptiveAggInnerIters_def, Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (by linarith [Nat.ceil_lt_add_one hy_nn])

/-- Sufficient adaptive inner-loop contraction guarantee under aggregate-only strong convexity: for
`(η : ℝ) = nhpsAggStepsize μ Lf t`, `ω = nhpsAggOmega μ (η : ℝ)`,
`β = nhpsAdaptiveBeta ν Lg η Bh z xTil`, and
`τ = nhpsAdaptiveAggInnerIters μ Lf Lg ν η Bh t z xTil`, we have
`((1 - β) / (1 + β)) ^ τ ≤ 1 / (4 * ω)`. -/
theorem pow_nhpsAdaptiveBeta_nhpsAdaptiveAggInnerIters_le {μ Lf Lg ν : ℝ} (hμ : 0 < μ)
    (hLf : 0 < Lf) (hμLf : μ ≤ Lf) (hLg : 0 ≤ Lg) (hν : 0 < ν) (t : ℕ) {η : ℝ≥0}
    (hη : (η : ℝ) = nhpsAggStepsize μ Lf t) {Bh : ℝ} (hBh : 0 ≤ Bh) (z xTil : H) :
    let ω := nhpsAggOmega μ (η : ℝ)
    let β := nhpsAdaptiveBeta ν Lg η Bh z xTil
    let τ := nhpsAdaptiveAggInnerIters μ Lf Lg ν η Bh t z xTil
    ((1 - β) / (1 + β)) ^ τ ≤ 1 / (4 * ω) := by
  intro ω β τ
  have hη_pos : 0 < (η : ℝ) := by rw [hη]; exact nhpsAggStepsize_pos hμ hLf t
  have hη_le : (η : ℝ) ≤ (8 * Lf)⁻¹ := by rw [hη]; exact nhpsAggStepsize_le_inv hμ hLf t
  have hω_pos : 0 < ω := by
    linarith [fourteen_le_nhpsAggOmega hμ hLf hμLf hη_pos hη_le]
  have h4ω : 4 * ω ≤ ((t : ℝ) + 32) * (2 * Lf / μ) := by
    have hη_eq : (η : ℝ) = 2 / ((μ / 2) * (t : ℝ) + 2 * (8 * Lf)) :=
      hη.trans ((nhpsAggStepsize_def μ Lf t).trans (reclemStepsize_def _ _ t))
    have h8_eq : 8 / ((η : ℝ) * μ) = 2 * (t : ℝ) + 64 * (Lf / μ) := by
      rw [hη_eq]; field_simp [hμ.ne', (by positivity : (μ / 2) * (t : ℝ) + 2 * (8 * Lf) ≠ 0)]
      ring
    have h4ω_le : 4 * ω ≤ 8 / ((η : ℝ) * μ) := by
      dsimp only [ω]; rw [nhpsAggOmega_def]
      linarith [show 4 * (2 / ((η : ℝ) * μ) - 2) = 8 / ((η : ℝ) * μ) - 8 by ring]
    have h1 : 1 ≤ Lf / μ := (one_le_div hμ).2 hμLf
    have hmul : 2 * (t : ℝ) ≤ (t : ℝ) * (2 * (Lf / μ)) := by
      nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ (t : ℝ))]
    linarith [show (t : ℝ) * (2 * (Lf / μ)) + 64 * (Lf / μ) = ((t : ℝ) + 32) * (2 * Lf / μ) by
      ring]
  have hlog_le : Real.log (1 / (1 / (4 * ω))) ≤ Real.log (((t : ℝ) + 32) * (2 * Lf / μ)) := by
    rw [show 1 / (1 / (4 * ω)) = 4 * ω by field_simp [hω_pos.ne']]
    exact Real.log_le_log (by positivity) h4ω
  have hdiv_eq : Real.log (((t : ℝ) + 32) * (2 * Lf / μ)) / (2 * β) =
      (1 / 2 : ℝ) * Real.log (((t : ℝ) + 32) * (2 * Lf / μ)) *
        (1 + Lg / (2 * ν) * (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh)) := by
    dsimp only [β]; rw [nhpsAdaptiveBeta_def]
    have hden : 2 * ν + Lg * (‖z - xTil‖ ^ 2 + 2 * (η : ℝ) * Bh) ≠ 0 := by positivity
    field_simp [hν.ne', hden]
  refine pow_one_sub_div_one_add_le (nhpsAdaptiveBeta_pos hν hLg η hBh z xTil)
    (nhpsAdaptiveBeta_le_one hν hLg η hBh z xTil)
    (div_pos one_pos (mul_pos (by norm_num) hω_pos))
    (one_le_nhpsAdaptiveAggInnerIters μ Lf Lg ν η Bh t z xTil) ?_
  exact (div_le_div_of_nonneg_right hlog_le
    (mul_nonneg zero_le_two (nhpsAdaptiveBeta_pos hν hLg η hBh z xTil).le)).trans
    (hdiv_eq.trans_le ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 1 _))))

end InnerBudget

end AggSchedule

/-! ### Section 2: Convergence Rates and SFO Complexity Under Aggregate Strong Convexity -/

section AggConvergenceAnalysis

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}
variable {df : ι → H → H} {h : H → EReal} {g : Fin m → H → ℝ} {dg : Fin m → H → H}

private lemma sum_mul_pull_agg {α : Type*} [Fintype α] (w φ : α → ℝ) (c : ℝ) :
    ∑ x : α, w x * (c * φ x) = c * ∑ x : α, w x * φ x := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

omit [CompleteSpace H] in
private lemma isMinOn_constrainedObj_of_variational_ineq_agg [Fintype ι] (p : PMF ι) {Lf : ℝ}
    {f : ι → H → ℝ} {xStar vh : H}
    (hf_conv : ∀ i : ι, ConvexOn ℝ univ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hh_prop : TauCeti.IsProper h) (hxStar_top : h xStar ≠ ⊤)
    (hvh_sub : vh ∈ TauCeti.subdifferential (innerₗ H) h xStar)
    (hopt : ∀ u ∈ feasibleSet g,
      0 ≤ ⟪(∑ i : ι, (p i).toReal • df i xStar) + vh, u - xStar⟫_ℝ) :
    IsMinOn (constrainedObj (fun z ↦ ∑ i : ι, (p i).toReal * f i z) h)
      (feasibleSet g) xStar := by
  let fAvg : H → ℝ := fun z ↦ ∑ i : ι, (p i).toReal * f i z
  let dfAvgStar : H := ∑ i : ι, (p i).toReal • df i xStar
  have hfAvg_conv : ConvexOn ℝ univ fAvg := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left ((hf_conv i).2 (mem_univ x) (mem_univ y) ha hb hab)
        (ENNReal.toReal_nonneg : 0 ≤ (p i).toReal)
    simp only [fAvg, smul_eq_mul, mul_add, Finset.sum_add_distrib] at hsum ⊢
    refine hsum.trans_eq ?_; congr 1 <;> rw [Finset.mul_sum] <;>
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let dfAvg : H → H := fun _ ↦ dfAvgStar
  have hdfAvg : HasFDerivAt fAvg (innerSL ℝ (dfAvg xStar)) xStar := by
    refine (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      ((hf_smooth i).hasFDerivAt xStar).const_mul (p i).toReal).congr_fderiv ?_
    ext v; simp only [dfAvg, dfAvgStar, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left, sum_inner]
  intro u hu; simp only [Set.mem_ofPred_eq]
  by_cases hu_top : h u = ⊤
  · simp [constrainedObj_def, hu_top]
  · have hf_ineq := hfAvg_conv.add_inner_le_of_hasFDerivAt hdfAvg u
    have hh_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hvh_sub hu_top
    rw [innerₗ_apply_apply, real_inner_comm] at hh_ineq
    have hopt_u := hopt u hu; rw [inner_add_left] at hopt_u
    rw [← EReal.coe_toReal (constrainedObj_ne_top_iff.2 hxStar_top)
        (constrainedObj_ne_bot (hh_prop.ne_bot xStar)),
      ← EReal.coe_toReal (constrainedObj_ne_top_iff.2 hu_top)
        (constrainedObj_ne_bot (hh_prop.ne_bot u)),
      EReal.coe_le_coe_iff, constrainedObj_toReal hxStar_top (hh_prop.ne_bot xStar),
      constrainedObj_toReal hu_top (hh_prop.ne_bot u)]
    dsimp only [fAvg, dfAvg, dfAvgStar] at hf_ineq ⊢; linarith

omit [CompleteSpace H] in
private lemma slater_dist_sq_le_of_variational_ineq_agg [Fintype ι] (p : PMF ι)
    {μ Lf ν Btilde : ℝ} {f : ι → H → ℝ} {xTil xStar vh : H}
    (hμ : 0 < μ) (hν : 0 < ν)
    (hf_conv : ∀ i : ι, ConvexOn ℝ univ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hf_agg_sc : StrongConvexOn univ μ (fun z ↦ ∑ i : ι, (p i).toReal * f i z))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hvh_sub : vh ∈ TauCeti.subdifferential (innerₗ H) h xStar)
    (hopt : ∀ u ∈ feasibleSet g, 0 ≤ ⟪(∑ i : ι, (p i).toReal • df i xStar) + vh, u - xStar⟫_ℝ)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde) :
    ‖xTil - xStar‖ ^ 2 ≤ 2 * Btilde / μ ∧ 0 ≤ Btilde := by
  have hmin_opt := isMinOn_constrainedObj_of_variational_ineq_agg p hf_conv hf_smooth hh_prop
    hxStar_top hvh_sub hopt
  have hxTil_feas : xTil ∈ feasibleSet g :=
    mem_feasibleSet_iff.2 fun j ↦ (hxTil_slater j).trans (neg_nonpos.2 hν.le)
  have hsq := slater_dist_sq_le_of_le hμ hf_agg_sc hh_prop hh_conv hg_conv
    hxStar_feas hxStar_top hmin_opt hxTil_feas hxTil_top hgap
  exact ⟨(le_div_iff₀ hμ).2 (by linarith),
    (by positivity : 0 ≤ (μ / 2) * ‖xTil - xStar‖ ^ 2).trans hsq⟩

/-- **Single outer-step expected squared-distance recursion under aggregate-only strong
convexity:** for outer step `t` with `η = Real.toNNReal (nhpsAggStepsize μ Lf t)`,
`BhFn z = nhpsAdaptiveRegBound η Btilde Bstar z xTil`,
`γFn z = nhpsAdaptivePenaltyParam z xTil η ν (BhFn z)`,
`βFn z = nhpsAdaptiveBeta ν Lg η (BhFn z) z xTil`, and
`τFn z = nhpsAdaptiveAggInnerIters μ Lf Lg ν η (BhFn z) t z xTil`,
`E_{i, j}[‖nhpsOuterStep ... x i j - xStar‖ ^ 2] ≤
  (1 - (μ / 2) * η) * ‖x - xStar‖ ^ 2 + 10 * η ^ 2 * ((1 + 1 / r) * Bstar + sigStarSq)`. -/
theorem nhpsAggOuterStep_expected_sq_dist_le [Fintype ι] (p : PMF ι) (q : PMF (Fin m))
    {μ Lf Lg ν r Btilde Bstar sigStarSq : ℝ} {f : ι → H → ℝ} {xTil xStar vh : H}
    (hμ : 0 < μ) (hLf : 0 < Lf) (hμLf : μ ≤ Lf) (hν : 0 < ν) (hr : 0 < r)
    (hf_conv : ∀ i : ι, ConvexOn ℝ univ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hf_agg_sc : StrongConvexOn univ μ (fun z ↦ ∑ i : ι, (p i).toReal * f i z))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    (hreg : HasLinearRegularity g q r)
    (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hvh_sub : vh ∈ TauCeti.subdifferential (innerₗ H) h xStar)
    (hopt : ∀ u ∈ feasibleSet g, 0 ≤ ⟪(∑ i : ι, (p i).toReal • df i xStar) + vh, u - xStar⟫_ℝ)
    (hBstar : ‖∑ i : ι, (p i).toReal • df i xStar‖ ^ 2 + ‖vh‖ ^ 2 ≤ Bstar)
    (hsig : ∑ i : ι, (p i).toReal *
      ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤ sigStarSq)
    (t : ℕ) (x : H) :
    let η := Real.toNNReal (nhpsAggStepsize μ Lf t)
    let BhFn : H → ℝ := fun z ↦ nhpsAdaptiveRegBound η Btilde Bstar z xTil
    let γFn : H → ℝ := fun z ↦ nhpsAdaptivePenaltyParam z xTil η ν (BhFn z)
    let βFn : H → ℝ := fun z ↦ nhpsAdaptiveBeta ν Lg η (BhFn z) z xTil
    let τFn : H → ℕ := fun z ↦ nhpsAdaptiveAggInnerIters μ Lf Lg ν η (BhFn z) t z xTil
    ∑ ij : ι × Fin m, (p.prod q ij).toReal *
        ‖nhpsOuterStep df h g dg η γFn βFn τFn x ij.1 ij.2 - xStar‖ ^ 2 ≤
      (1 - (μ / 2) * (η : ℝ)) * ‖x - xStar‖ ^ 2 +
        10 * (η : ℝ) ^ 2 * ((1 + 1 / r) * Bstar + sigStarSq) := by
  intro η BhFn γFn βFn τFn
  have hLg : 0 ≤ Lg := (hg_smooth ⟨0, pos_of_pmf_fin_agg q⟩).1
  have hη : 0 < η := Real.toNNReal_pos.2 (nhpsAggStepsize_pos hμ hLf t)
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hη_coe : (η : ℝ) = nhpsAggStepsize μ Lf t :=
    Real.coe_toNNReal _ (nhpsAggStepsize_pos hμ hLf t).le
  have hη_inv : (η : ℝ) ≤ (8 * Lf)⁻¹ := hη_coe ▸ nhpsAggStepsize_le_inv hμ hLf t
  have hη_le : (η : ℝ) ≤ 1 / (8 * Lf) := by rwa [one_div]
  have hBstar_nn : 0 ≤ Bstar := le_trans (by positivity) hBstar
  have hsig_nn : 0 ≤ sigStarSq := le_trans
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) hsig
  obtain ⟨-, hBtilde_nn⟩ := slater_dist_sq_le_of_variational_ineq_agg p hμ hν hf_conv hf_smooth
    hf_agg_sc hh_prop hh_conv hg_conv hxTil_top hxTil_slater hxStar_feas hxStar_top hvh_sub hopt
    hgap
  let fAvg : H → ℝ := fun z ↦ ∑ i : ι, (p i).toReal * f i z
  let dfAvgStar : H := ∑ i : ι, (p i).toReal • df i xStar
  have hfAvg_conv : ConvexOn ℝ univ fAvg := strongConvexOn_zero.1 (hf_agg_sc.mono hμ.le)
  have hfAvg_fderiv : HasFDerivAt fAvg (innerSL ℝ dfAvgStar) xStar := by
    refine (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      ((hf_smooth i).hasFDerivAt xStar).const_mul (p i).toReal).congr_fderiv ?_
    ext v; simp only [dfAvgStar, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, innerSL_apply_apply, real_inner_smul_left, sum_inner]
  have hxTil_feas : xTil ∈ feasibleSet g :=
    mem_feasibleSet_iff.2 fun j ↦ (hxTil_slater j).trans (neg_nonpos.2 hν.le)
  have hvh_norm : ‖vh‖ ^ 2 ≤ Bstar := by linarith [sq_nonneg ‖dfAvgStar‖]
  have hopt_til : 0 ≤ ⟪dfAvgStar + vh, xTil - xStar⟫_ℝ := hopt xTil hxTil_feas
  set ω : ℝ := nhpsAggOmega μ (η : ℝ)
  have hω_pos : 0 < ω := by linarith [fourteen_le_nhpsAggOmega hμ hLf hμLf hη_pos hη_inv]
  have hg_cont : ∀ j : Fin m, Continuous (g j) := fun j ↦
    continuous_iff_continuousAt.2 fun u ↦ ((hg_smooth j).2.1 u).continuousAt
  have hsub := nhpsSubproblem_expected_sq_dist_le_of_aggregate_strongConvexOn p q hLf hη hη_le hr
    hf_conv hf_smooth hf_agg_sc hh_prop hh_conv hh_lsc hg_conv hg_cont hreg hxStar_feas
    hxStar_top hvh_sub hopt hBstar hsig x
  have hpoint (ij : ι × Fin m) :
      ‖nhpsOuterStep df h g dg η γFn βFn τFn x ij.1 ij.2 - xStar‖ ^ 2 ≤
        (1 / 4 : ℝ) * (1 + 1 / ω) *
          ‖x - nhpsSubproblemPoint h g ij.2 η (x - (η : ℝ) • df ij.1 x)‖ ^ 2 +
        (1 + 1 / ω) *
          ‖nhpsSubproblemPoint h g ij.2 η (x - (η : ℝ) • df ij.1 x) - xStar‖ ^ 2 := by
    set z := x - (η : ℝ) • df ij.1 x; set y := nhpsSubproblemPoint h g ij.2 η z
    set x' := nhpsOuterStep df h g dg η γFn βFn τFn x ij.1 ij.2
    have hBh_nn : 0 ≤ BhFn z := nhpsAdaptiveRegBound_nonneg η hBtilde_nn hBstar_nn z xTil
    have hBh_le : (h xTil).toReal - (h y).toReal ≤ BhFn z :=
      nhpsSubproblemPoint_reg_sub_le hh_prop hh_conv hh_lsc (hg_conv ij.2) (hg_cont ij.2) hη
        hfAvg_conv hfAvg_fderiv hxTil_top (mem_feasibleSet_iff.1 hxTil_feas ij.2)
        hvh_sub hopt_til hgap hvh_norm z
    have hyoung := norm_add_sq_le_young (x' - y) (y - xStar) (inv_pos.2 hω_pos)
    rw [show (x' - y) + (y - xStar) = x' - xStar by abel, div_inv_eq_mul, one_mul,
      inv_eq_one_div ω] at hyoung
    have htau := pow_nhpsAdaptiveBeta_nhpsAdaptiveAggInnerIters_le hμ hLf hμLf hLg hν t hη_coe
      hBh_nn z xTil
    have hcon := (nhpsInnerLoop_contract_of_adaptivePenaltyParam hh_prop hh_conv hh_lsc hη hν
      (hg_conv ij.2) (hg_smooth ij.2) hxTil_top (hxTil_slater ij.2) z hBh_nn hBh_le
      (τFn z) x).trans (mul_le_mul_of_nonneg_right htau (sq_nonneg ‖x - y‖))
    change ‖x' - y‖ ^ 2 ≤ (1 / (4 * ω)) * ‖x - y‖ ^ 2 at hcon
    have hmul := mul_le_mul_of_nonneg_left hcon (by positivity : 0 ≤ 1 + ω)
    rw [← mul_assoc, show (1 + ω) * (1 / (4 * ω)) = (1 / 4 : ℝ) * (1 + 1 / ω) by
      field_simp [hω_pos.ne']; ring] at hmul; linarith
  have hsum := Finset.sum_le_sum fun ij (_ : ij ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (hpoint ij) (ENNReal.toReal_nonneg : 0 ≤ (p.prod q ij).toReal)
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  rw [sum_mul_pull_agg _ _ (1 / 4 * 1 + 1 / 4 * (1 / ω)), sum_mul_pull_agg _ _ (1 + 1 / ω),
    show (1 / 4 : ℝ) * 1 + 1 / 4 * (1 / ω) = (1 / 4 : ℝ) * (1 + 1 / ω) by ring] at hsum
  have hsub_mul := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 1 + 1 / ω)
  have hcoeff := nhpsAggOmega_contract_coeff hμ hLf hμLf hη_pos hη_inv
  have h1ω_le := one_add_inv_nhpsAggOmega_le hμ hLf hμLf hη_pos hη_inv
  have hnoise : (1 + 1 / ω) * (8 * (η : ℝ) ^ 2 * (1 + 1 / r) * Bstar +
      8 * (η : ℝ) ^ 2 * sigStarSq) ≤ 10 * (η : ℝ) ^ 2 * ((1 + 1 / r) * Bstar + sigStarSq) :=
    by nlinarith [show 0 ≤ (η : ℝ) ^ 2 * ((1 + 1 / r) * Bstar + sigStarSq) by positivity]
  have hle : ∑ ij : ι × Fin m, (p.prod q ij).toReal *
      ‖nhpsOuterStep df h g dg η γFn βFn τFn x ij.1 ij.2 - xStar‖ ^ 2 ≤
      ((1 + 1 / ω) * (1 - μ * (η : ℝ))) * ‖x - xStar‖ ^ 2 + (1 + 1 / ω) *
        (8 * (η : ℝ) ^ 2 * (1 + 1 / r) * Bstar + 8 * (η : ℝ) ^ 2 * sigStarSq) := by linarith
  rw [hcoeff] at hle; linarith

/-- **Last-iterate expected squared-distance convergence under aggregate-only strong convexity:**
for `T ≥ 1` with `η t = Real.toNNReal (nhpsAggStepsize μ Lf t)`,
`BhFn t z = nhpsAdaptiveRegBound (η t) Btilde Bstar z xTil`,
`γFn t z = nhpsAdaptivePenaltyParam z xTil (η t) ν (BhFn t z)`,
`βFn t z = nhpsAdaptiveBeta ν Lg (η t) (BhFn t z) z xTil`, and
`τFn t z = nhpsAdaptiveAggInnerIters μ Lf Lg ν (η t) (BhFn t z) t z xTil`,
`E[‖x_T - xStar‖ ^ 2] ≤ (1024 * Lf ^ 2 / (μ ^ 2 * T ^ 2)) * Bx +
  (160 / (μ ^ 2 * T)) * ((1 + 1 / r) * Bstar + sigStarSq)`. -/
theorem nhpsAgg_expected_sq_dist_le [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (p : PMF ι) (q : PMF (Fin m)) {μ Lf Lg ν r Bx Btilde Bstar sigStarSq : ℝ} {f : ι → H → ℝ}
    {x₁ xTil xStar vh : H} (hμ : 0 < μ) (hLf : 0 < Lf) (hμLf : μ ≤ Lf)
    (hν : 0 < ν) (hr : 0 < r) (hf_conv : ∀ i : ι, ConvexOn ℝ univ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hf_agg_sc : StrongConvexOn univ μ (fun z ↦ ∑ i : ι, (p i).toReal * f i z))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    (hreg : HasLinearRegularity g q r) (hx₁ : ‖x₁ - xStar‖ ^ 2 ≤ Bx)
    (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hvh_sub : vh ∈ TauCeti.subdifferential (innerₗ H) h xStar)
    (hopt : ∀ u ∈ feasibleSet g, 0 ≤ ⟪(∑ i : ι, (p i).toReal • df i xStar) + vh, u - xStar⟫_ℝ)
    (hBstar : ‖∑ i : ι, (p i).toReal • df i xStar‖ ^ 2 + ‖vh‖ ^ 2 ≤ Bstar)
    (hsig : ∑ i : ι, (p i).toReal *
      ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤ sigStarSq)
    {T : ℕ} (hT : 1 ≤ T) :
    let η : ℕ → ℝ≥0 := fun t ↦ Real.toNNReal (nhpsAggStepsize μ Lf t)
    let BhFn : ℕ → H → ℝ := fun t z ↦ nhpsAdaptiveRegBound (η t) Btilde Bstar z xTil
    let γFn : ℕ → H → ℝ := fun t z ↦ nhpsAdaptivePenaltyParam z xTil (η t) ν (BhFn t z)
    let βFn : ℕ → H → ℝ := fun t z ↦ nhpsAdaptiveBeta ν Lg (η t) (BhFn t z) z xTil
    let τFn : ℕ → H → ℕ := fun t z ↦ nhpsAdaptiveAggInnerIters μ Lf Lg ν (η t) (BhFn t z) t z xTil
    ∫ ω, ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (T - 1) ω - xStar‖ ^ 2
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) ≤
      (1024 * Lf ^ 2 / (μ ^ 2 * (T : ℝ) ^ 2)) * Bx +
        (160 / (μ ^ 2 * (T : ℝ))) * ((1 + 1 / r) * Bstar + sigStarSq) := by
  intro η BhFn γFn βFn τFn
  have hη_coe (t : ℕ) : (η t : ℝ) = nhpsAggStepsize μ Lf t :=
    Real.coe_toNNReal _ (nhpsAggStepsize_pos hμ hLf t).le
  have hBstar_nn : 0 ≤ Bstar := le_trans (by positivity) hBstar
  have hsig_nn : 0 ≤ sigStarSq := le_trans
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) hsig
  set a : ℝ := μ / 2; set L : ℝ := 8 * Lf; set B : ℝ := 10 * ((1 + 1 / r) * Bstar + sigStarSq)
  let X : ℕ → ℝ := fun t ↦ ∫ ω, ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1) ω - xStar‖ ^ 2
    ∂Measure.pi (fun _ : Fin (t - 1) ↦ (p.prod q).toMeasure)
  have hrec (t : ℕ) (ht : 1 ≤ t) (_ : t < T) :
      X (t + 1) ≤ (1 - a * reclemStepsize a L t) * X t + (reclemStepsize a L t) ^ 2 * B := by
    have hsucc_t : t = (t - 1) + 1 := (Nat.sub_add_cancel ht).symm
    dsimp only [X]; rw [Nat.add_sub_cancel]; conv_lhs => rw [hsucc_t]
    rw [integral_pi_toMeasure_succ]
    simp_rw [nhpsTraj_succ, Fin.init_snoc, Fin.snoc_last, ← hsucc_t]
    have hstep_t : ∀ x, ∑ ij : ι × Fin m, (p.prod q ij).toReal *
        ‖nhpsOuterStep df h g dg (η t) (γFn t) (βFn t) (τFn t) x ij.1 ij.2 - xStar‖ ^ 2 ≤
      (1 - (μ / 2) * (η t : ℝ)) * ‖x - xStar‖ ^ 2 +
        10 * (η t : ℝ) ^ 2 * ((1 + 1 / r) * Bstar + sigStarSq) :=
      nhpsAggOuterStep_expected_sq_dist_le p q hμ hLf hμLf hν hr hf_conv hf_smooth hf_agg_sc
        hh_prop hh_conv hh_lsc hg_conv hg_smooth hreg hxTil_top hxTil_slater hxStar_feas
        hxStar_top hgap hvh_sub hopt hBstar hsig t
    have hη_rec : (η t : ℝ) = reclemStepsize a L t :=
      (hη_coe t).trans (nhpsAggStepsize_def μ Lf t)
    simp_rw [smul_eq_mul] at ⊢; simp_rw [hη_rec] at hstep_t
    refine (integral_pi_toMeasure_mono (p.prod q) (t - 1)
      fun ω ↦ hstep_t (nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1) ω)).trans_eq ?_
    rw [integral_pi_toMeasure_eq_sum, integral_pi_toMeasure_eq_sum]
    simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_prod_pmf_toReal_eq_one, one_mul]
    rw [show 10 * (reclemStepsize a L t) ^ 2 * ((1 + 1 / r) * Bstar) +
      10 * (reclemStepsize a L t) ^ 2 * sigStarSq = (reclemStepsize a L t) ^ 2 * B by
        dsimp only [B]; ring, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [a]; ring
  have hX_nn (t : ℕ) (_ : 1 ≤ t) (_ : t ≤ T) : 0 ≤ X t := integral_nonneg fun _ ↦ sq_nonneg _
  have hbnd := reclem_bound_zero_Y (by positivity : 0 < a) (by positivity : 0 < L)
    (by dsimp only [a, L]; linarith) (by positivity : 0 ≤ B) hT hX_nn hrec
  have hX1 : X 1 ≤ Bx := by dsimp only [X]; rw [Nat.sub_self, integral_pi_toMeasure_zero]; exact hx₁
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  refine (hbnd.trans (add_le_add (mul_le_mul_of_nonneg_left hX1 (by positivity))
    le_rfl)).trans_eq ?_
  dsimp only [a, L, B]; field_simp [hμ.ne', hT_pos.ne']; ring

omit [CompleteSpace H] in
private lemma agg_z_single_step_bound [Fintype ι] (p : PMF ι) (q : PMF (Fin m))
    {μ Lf Btilde Bstar sigStarSq ηt : ℝ} {f : ι → H → ℝ} {xTil xStar vh : H}
    (hμ : 0 < μ) (hLf : 0 < Lf) (hη_nn : 0 ≤ ηt) (hη_sq : ηt ^ 2 ≤ 1 / (64 * Lf ^ 2))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hf_agg_sc : StrongConvexOn univ μ (fun z ↦ ∑ i : ι, (p i).toReal * f i z))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j)) (hxTil_feas : xTil ∈ feasibleSet g)
    (hxTil_top : h xTil ≠ ⊤) (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin_opt : IsMinOn (constrainedObj (fun z ↦ ∑ i : ι, (p i).toReal * f i z) h)
      (feasibleSet g) xStar) (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hBstar : ‖∑ i : ι, (p i).toReal • df i xStar‖ ^ 2 + ‖vh‖ ^ 2 ≤ Bstar)
    (hsig : ∑ i : ι, (p i).toReal *
      ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤ sigStarSq) (x : H) :
    ∑ ij : ι × Fin m, (p.prod q ij).toReal * ‖x - ηt • df ij.1 x - xTil‖ ^ 2 ≤
      5 * (1 + 1 / 64 : ℝ) * ‖x - xStar‖ ^ 2 +
        (10 * Btilde / μ + (5 / (64 * Lf ^ 2)) * (sigStarSq + Bstar)) := by
  have hp1 : ∑ i : ι, (p i).toReal = 1 := PMF.sum_toReal_eq_one p
  have hq1 : ∑ j : Fin m, (q j).toReal = 1 := PMF.sum_toReal_eq_one q
  have htil_dist : ‖xTil - xStar‖ ^ 2 ≤ 2 * Btilde / μ := by
    rw [le_div_iff₀ hμ]; linarith [slater_dist_sq_le_of_le hμ hf_agg_sc hh_prop hh_conv hg_conv
      hxStar_feas hxStar_top hmin_opt hxTil_feas hxTil_top hgap]
  set dfAvgStar : H := ∑ k : ι, (p k).toReal • df k xStar
  have h5 (i : ι) : ‖x - ηt • df i x - xTil‖ ^ 2 ≤
      5 * (‖x - xStar‖ ^ 2 + ‖xStar - xTil‖ ^ 2 + ηt ^ 2 * ‖df i x - df i xStar‖ ^ 2 +
        ηt ^ 2 * ‖df i xStar - dfAvgStar‖ ^ 2 + ηt ^ 2 * ‖dfAvgStar‖ ^ 2) := by
    let v : Fin 5 → H := ![x - xStar, xStar - xTil, -(ηt • (df i x - df i xStar)),
      -(ηt • (df i xStar - dfAvgStar)), -(ηt • dfAvgStar)]
    have hcs := norm_finset_sum_sq_le Finset.univ v
    rw [show ∑ s : Fin 5, v s = x - ηt • df i x - xTil by
        simp only [Fin.sum_univ_five, v, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, smul_sub]; abel,
      Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_five] at hcs
    simpa only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, norm_neg,
      norm_smul, Real.norm_of_nonneg hη_nn, mul_pow] using hcs
  have hsum_ij : ∑ ij : ι × Fin m, (p.prod q ij).toReal * ‖x - ηt • df ij.1 x - xTil‖ ^ 2 =
      ∑ i : ι, (p i).toReal * ‖x - ηt • df i x - xTil‖ ^ 2 := by
    have h1 := sum_pmf_prod_toReal (E := ℝ) p q (fun ij ↦ ‖x - ηt • df ij.1 x - xTil‖ ^ 2)
    simp only [smul_eq_mul, ← Finset.sum_mul, hq1, one_mul] at h1; exact h1
  rw [hsum_ij]
  have hp_sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (h5 i) (ENNReal.toReal_nonneg : 0 ≤ (p i).toReal)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul] at hp_sum
  rw [sum_mul_pull_agg _ _ 5, sum_mul_pull_agg _ _ 5, sum_mul_pull_agg _ _ (ηt ^ 2),
    sum_mul_pull_agg _ _ (ηt ^ 2), norm_sub_rev xStar xTil] at hp_sum
  have hlip_sum : ∑ i : ι, (p i).toReal * ‖df i x - df i xStar‖ ^ 2 ≤ Lf ^ 2 * ‖x - xStar‖ ^ 2 := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((hf_smooth i).2.2 x xStar) 2)
      (ENNReal.toReal_nonneg : 0 ≤ (p i).toReal)
    simpa only [mul_pow, ← Finset.sum_mul, hp1, one_mul] using h1
  have hsum_nn : ∀ φ : ι → ℝ, (∀ i, 0 ≤ φ i) → 0 ≤ ∑ i : ι, (p i).toReal * φ i := fun φ hφ ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (hφ i)
  have h1 : ηt ^ 2 * ∑ i : ι, (p i).toReal * ‖df i x - df i xStar‖ ^ 2 ≤
      (1 / 64 : ℝ) * ‖x - xStar‖ ^ 2 := (mul_le_mul hη_sq hlip_sum
    (hsum_nn _ fun _ ↦ sq_nonneg _) (by positivity)).trans_eq (by field_simp [hLf.ne'])
  have h2 : ηt ^ 2 * ∑ i : ι, (p i).toReal * ‖df i xStar - dfAvgStar‖ ^ 2 ≤
      (1 / (64 * Lf ^ 2)) * sigStarSq :=
    mul_le_mul hη_sq hsig (hsum_nn _ fun _ ↦ sq_nonneg _) (by positivity)
  have h3 : ηt ^ 2 * ‖dfAvgStar‖ ^ 2 ≤ (1 / (64 * Lf ^ 2)) * Bstar := mul_le_mul hη_sq
    (by dsimp only [dfAvgStar]; linarith [sq_nonneg ‖vh‖]) (sq_nonneg _) (by positivity)
  have h4 : ∑ i : ι, (p i).toReal * ‖x - ηt • df i x - xTil‖ ^ 2 ≤
      5 * ‖x - xStar‖ ^ 2 + 5 * (2 * Btilde / μ) + 5 * ((1 / 64 : ℝ) * ‖x - xStar‖ ^ 2) +
        5 * ((1 / (64 * Lf ^ 2)) * sigStarSq) + 5 * ((1 / (64 * Lf ^ 2)) * Bstar) :=
    hp_sum.trans (by gcongr)
  exact h4.trans_eq (by ring)

/-- **Uniform `O(1)` bound on expected squared distance `E[‖z_t - xTil‖ ^ 2]` under aggregate-only
strong convexity:** at every outer iteration `t ∈ Finset.Ico 1 T`,
`E[‖z_t - xTil‖ ^ 2] ≤ 5 * (1 + 1 / 64 : ℝ) * Cx + 10 * Btilde / μ +
  (5 / (64 * Lf ^ 2)) * (sigStarSq + Bstar)`. -/
theorem nhpsAgg_expected_z_dist_sq_le [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (p : PMF ι) (q : PMF (Fin m)) {μ Lf Lg ν r Bx Btilde Bstar sigStarSq : ℝ} {f : ι → H → ℝ}
    {x₁ xTil xStar vh : H} (hμ : 0 < μ) (hLf : 0 < Lf) (hμLf : μ ≤ Lf)
    (hν : 0 < ν) (hr : 0 < r) (hf_conv : ∀ i : ι, ConvexOn ℝ univ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hf_agg_sc : StrongConvexOn univ μ (fun z ↦ ∑ i : ι, (p i).toReal * f i z))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    (hreg : HasLinearRegularity g q r) (hx₁ : ‖x₁ - xStar‖ ^ 2 ≤ Bx)
    (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hvh_sub : vh ∈ TauCeti.subdifferential (innerₗ H) h xStar)
    (hopt : ∀ u ∈ feasibleSet g, 0 ≤ ⟪(∑ i : ι, (p i).toReal • df i xStar) + vh, u - xStar⟫_ℝ)
    (hBstar : ‖∑ i : ι, (p i).toReal • df i xStar‖ ^ 2 + ‖vh‖ ^ 2 ≤ Bstar)
    (hsig : ∑ i : ι, (p i).toReal *
      ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤ sigStarSq)
    {T t : ℕ} (ht1 : 1 ≤ t) (htT : t < T) :
    let η : ℕ → ℝ≥0 := fun s ↦ Real.toNNReal (nhpsAggStepsize μ Lf s)
    let BhFn : ℕ → H → ℝ := fun s z ↦ nhpsAdaptiveRegBound (η s) Btilde Bstar z xTil
    let γFn : ℕ → H → ℝ := fun s z ↦ nhpsAdaptivePenaltyParam z xTil (η s) ν (BhFn s z)
    let βFn : ℕ → H → ℝ := fun s z ↦ nhpsAdaptiveBeta ν Lg (η s) (BhFn s z) z xTil
    let τFn : ℕ → H → ℕ := fun s z ↦ nhpsAdaptiveAggInnerIters μ Lf Lg ν (η s) (BhFn s z) s z xTil
    have ht : t - 1 < T - 1 := Nat.sub_lt_sub_right ht1 htT
    let Cx := (1024 * Lf ^ 2 / μ ^ 2) * Bx + (160 / μ ^ 2) * ((1 + 1 / r) * Bstar + sigStarSq)
    ∫ ω : Fin (T - 1) → ι × Fin m,
        ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1) (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩) -
          (η t : ℝ) • df (ω ⟨t - 1, ht⟩).1
            (nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1)
              (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩)) - xTil‖ ^ 2
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) ≤
      5 * (1 + 1 / 64 : ℝ) * Cx + 10 * Btilde / μ + (5 / (64 * Lf ^ 2)) * (sigStarSq + Bstar) := by
  intro η BhFn γFn βFn τFn ht Cx
  have hBx_nn : 0 ≤ Bx := le_trans (sq_nonneg _) hx₁
  have hBstar_nn : 0 ≤ Bstar := le_trans (by positivity) hBstar
  have hsig_nn : 0 ≤ sigStarSq := le_trans
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) hsig
  have hmin_opt := isMinOn_constrainedObj_of_variational_ineq_agg p hf_conv hf_smooth hh_prop
    hxStar_top hvh_sub hopt
  have hxTil_feas : xTil ∈ feasibleSet g :=
    mem_feasibleSet_iff.2 fun j ↦ (hxTil_slater j).trans (neg_nonpos.2 hν.le)
  have hη_le : (η t : ℝ) ≤ 1 / (8 * Lf) := by
    rw [Real.coe_toNNReal _ (nhpsAggStepsize_pos hμ hLf t).le, one_div]
    exact nhpsAggStepsize_le_inv hμ hLf t
  have hη_sq_le : (η t : ℝ) ^ 2 ≤ 1 / (64 * Lf ^ 2) :=
    (pow_le_pow_left₀ (NNReal.coe_nonneg (η t)) hη_le 2).trans_eq (by field_simp [hLf.ne']; ring)
  set α : ℝ := 5 * (1 + 1 / 64 : ℝ)
  set c : ℝ := 10 * Btilde / μ + (5 / (64 * Lf ^ 2)) * (sigStarSq + Bstar)
  have hsingle (x : H) : ∑ ij : ι × Fin m, (p.prod q ij).toReal *
      ‖x - (η t : ℝ) • df ij.1 x - xTil‖ ^ 2 ≤ α * ‖x - xStar‖ ^ 2 + c :=
    agg_z_single_step_bound p q hμ hLf (NNReal.coe_nonneg (η t)) hη_sq_le hf_smooth hf_agg_sc
      hh_prop hh_conv hg_conv hxTil_feas hxTil_top hxStar_feas hxStar_top hmin_opt hgap
      hBstar hsig x
  have hpref_eq : ∫ ω : Fin (T - 1) → ι × Fin m,
      ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1) (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩) -
        (η t : ℝ) • df (ω ⟨t - 1, ht⟩).1 (nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1)
          (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩)) - xTil‖ ^ 2
      ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) =
      ∫ ω : Fin (t - 1) → ι × Fin m, (∑ ij : ι × Fin m, (p.prod q ij).toReal *
        ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1) ω -
          (η t : ℝ) • df ij.1 (nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1) ω) - xTil‖ ^ 2)
        ∂Measure.pi (fun _ : Fin (t - 1) ↦ (p.prod q).toMeasure) := by
    refine (integral_pi_toMeasure_prefix (p.prod q) ((t - 1) + 1) (T - 1)
      (Nat.succ_le_of_lt ht) (fun ω : Fin ((t - 1) + 1) → ι × Fin m ↦
        ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1) (Fin.init ω) -
          (η t : ℝ) • df (ω (Fin.last (t - 1))).1 (nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1)
            (Fin.init ω)) - xTil‖ ^ 2)).trans ?_
    rw [integral_pi_toMeasure_succ]; simp_rw [smul_eq_mul, Fin.snoc_last, Fin.init_snoc]
  rw [hpref_eq]
  have hx_bound : ∫ ω : Fin (t - 1) → ι × Fin m, ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1) ω -
      xStar‖ ^ 2 ∂Measure.pi (fun _ : Fin (t - 1) ↦ (p.prod q).toMeasure) ≤ Cx := by
    have hrate := nhpsAgg_expected_sq_dist_le p q hμ hLf hμLf hν hr hf_conv hf_smooth hf_agg_sc
      hh_prop hh_conv hh_lsc hg_conv hg_smooth hreg hx₁ hxTil_top hxTil_slater hxStar_feas
      hxStar_top hgap hvh_sub hopt hBstar hsig ht1
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.2 ht1
    exact hrate.trans (add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
        (by positivity) (by positivity) (le_mul_of_one_le_right (by positivity) (by nlinarith)))
        hBx_nn) (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (le_mul_of_one_le_right (by positivity) ht_ge1)) (by positivity)))
  refine (integral_pi_toMeasure_mono (p.prod q) (t - 1)
    fun ω ↦ hsingle (nhpsTraj df h g dg η γFn βFn τFn x₁ (t - 1) ω)).trans ?_
  rw [integral_pi_toMeasure_eq_sum] at hx_bound ⊢
  simp only [smul_eq_mul] at hx_bound
  simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_prod_pmf_toReal_eq_one, one_mul]
  rw [sum_mul_pull_agg _ _ α]; dsimp only [c]
  linarith [mul_le_mul_of_nonneg_left hx_bound (by change 0 ≤ 5 * (1 + 1 / 64 : ℝ); positivity)]

/-- **Expected total inner-loop SFO calls under aggregate-only strong convexity:** with adaptive
penalty `γ_t`, `β_t`, and inner budget
`τ_t = nhpsAdaptiveAggInnerIters μ Lf Lg ν (η t) (BhFn t z) t z xTil`,
`E[∑ t ∈ Finset.Ico 1 T, τ_t] = O(T * log((T + 32) * (2 * Lf / μ)))`, independent of `m`, `n`. -/
theorem nhpsAgg_expected_total_inner_iters_le [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (p : PMF ι) (q : PMF (Fin m))
    {μ Lf Lg ν r Bx Btilde Bstar sigStarSq : ℝ} {f : ι → H → ℝ} {x₁ xTil xStar vh : H}
    (hμ : 0 < μ) (hLf : 0 < Lf) (hμLf : μ ≤ Lf) (hν : 0 < ν) (hr : 0 < r)
    (hf_conv : ∀ i : ι, ConvexOn ℝ univ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hf_agg_sc : StrongConvexOn univ μ (fun z ↦ ∑ i : ι, (p i).toReal * f i z))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    (hreg : HasLinearRegularity g q r) (hx₁ : ‖x₁ - xStar‖ ^ 2 ≤ Bx)
    (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hvh_sub : vh ∈ TauCeti.subdifferential (innerₗ H) h xStar)
    (hopt : ∀ u ∈ feasibleSet g, 0 ≤ ⟪(∑ i : ι, (p i).toReal • df i xStar) + vh, u - xStar⟫_ℝ)
    (hBstar : ‖∑ i : ι, (p i).toReal • df i xStar‖ ^ 2 + ‖vh‖ ^ 2 ≤ Bstar)
    (hsig : ∑ i : ι, (p i).toReal *
      ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤ sigStarSq)
    {T : ℕ} (hT : 1 ≤ T) :
    let η : ℕ → ℝ≥0 := fun s ↦ Real.toNNReal (nhpsAggStepsize μ Lf s)
    let BhFn : ℕ → H → ℝ := fun s z ↦ nhpsAdaptiveRegBound (η s) Btilde Bstar z xTil
    let γFn : ℕ → H → ℝ := fun t z ↦ nhpsAdaptivePenaltyParam z xTil (η t) ν (BhFn t z)
    let βFn : ℕ → H → ℝ := fun t z ↦ nhpsAdaptiveBeta ν Lg (η t) (BhFn t z) z xTil
    let τFn : ℕ → H → ℕ := fun t z ↦ nhpsAdaptiveAggInnerIters μ Lf Lg ν (η t) (BhFn t z) t z xTil
    let Cx := (1024 * Lf ^ 2 / μ ^ 2) * Bx + (160 / μ ^ 2) * ((1 + 1 / r) * Bstar + sigStarSq)
    let Cz := 5 * (1 + 1 / 64 : ℝ) * Cx + 10 * Btilde / μ +
      (5 / (64 * Lf ^ 2)) * (sigStarSq + Bstar)
    let Czh := 2 * Cz + Btilde / (2 * Lf) + Bstar / (16 * Lf ^ 2)
    ∫ ω : Fin (T - 1) → ι × Fin m, (nhpsTotalInnerIters df h g dg η γFn βFn τFn x₁ T ω : ℝ)
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) ≤
      (T : ℝ) * (1 + (1 / 2 : ℝ) * (1 + Lg / (2 * ν) * Czh) *
        Real.log (((T : ℝ) + 32) * (2 * Lf / μ))) := by
  intro η BhFn γFn βFn τFn Cx Cz Czh
  have hLg : 0 ≤ Lg := (hg_smooth ⟨0, pos_of_pmf_fin_agg q⟩).1
  have hBx_nn : 0 ≤ Bx := le_trans (sq_nonneg _) hx₁
  have hBstar_nn : 0 ≤ Bstar := le_trans (by positivity) hBstar
  have hsig_nn : 0 ≤ sigStarSq := le_trans
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) hsig
  have hmin_opt := isMinOn_constrainedObj_of_variational_ineq_agg p hf_conv hf_smooth hh_prop
    hxStar_top hvh_sub hopt
  have hxTil_feas : xTil ∈ feasibleSet g :=
    mem_feasibleSet_iff.2 fun j ↦ (hxTil_slater j).trans (neg_nonpos.2 hν.le)
  have hBtilde_nn : 0 ≤ Btilde := (by positivity : 0 ≤ (μ / 2) * ‖xTil - xStar‖ ^ 2).trans
    (slater_dist_sq_le_of_le hμ hf_agg_sc hh_prop hh_conv hg_conv hxStar_feas hxStar_top hmin_opt
      hxTil_feas hxTil_top hgap)
  let term (t : {x // x ∈ Finset.Ico 1 T}) (ω : Fin (T - 1) → ι × Fin m) : ℝ :=
    have ht : t.1 - 1 < T - 1 := Nat.sub_lt_sub_right
      (Finset.mem_Ico.1 t.2).1 (Finset.mem_Ico.1 t.2).2
    let x_t := nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1) (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩)
    (τFn t.1 (x_t - (η t.1 : ℝ) • df (ω ⟨t.1 - 1, ht⟩).1 x_t) : ℝ)
  rw [show (∫ ω : Fin (T - 1) → ι × Fin m,
        (nhpsTotalInnerIters df h g dg η γFn βFn τFn x₁ T ω : ℝ)
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure)) =
      ∑ t ∈ (Finset.Ico 1 T).attach,
        ∫ ω : Fin (T - 1) → ι × Fin m, term t ω
          ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) by
    simp_rw [integral_pi_toMeasure_eq_sum, nhpsTotalInnerIters_def, Nat.cast_sum, smul_eq_mul,
      Finset.mul_sum]; exact Finset.sum_comm]
  have h2Lf_ge : 1 ≤ 2 * Lf / μ := by rw [mul_div_assoc]; linarith [(one_le_div hμ).2 hμLf]
  have hterm (t : {x // x ∈ Finset.Ico 1 T}) (_ : t ∈ (Finset.Ico 1 T).attach) :
      ∫ ω : Fin (T - 1) → ι × Fin m, term t ω
          ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) ≤
        1 + (1 / 2 : ℝ) * (1 + Lg / (2 * ν) * Czh) *
          Real.log (((t.1 : ℝ) + 32) * (2 * Lf / μ)) := by
    obtain ⟨ht1, htT⟩ := Finset.mem_Ico.1 t.2
    have ht : t.1 - 1 < T - 1 := Nat.sub_lt_sub_right ht1 htT
    have hlog_nn : 0 ≤ Real.log (((t.1 : ℝ) + 32) * (2 * Lf / μ)) :=
      Real.log_nonneg (by have : (1 : ℝ) ≤ (t.1 : ℝ) := Nat.one_le_cast.2 ht1; nlinarith)
    have hη_pos : 0 < η t.1 := Real.toNNReal_pos.2 (nhpsAggStepsize_pos hμ hLf t.1)
    have hη_le : (η t.1 : ℝ) ≤ (8 * Lf)⁻¹ := by
      rw [show (η t.1 : ℝ) = nhpsAggStepsize μ Lf t.1 from
        Real.coe_toNNReal _ (nhpsAggStepsize_pos hμ hLf t.1).le]
      exact nhpsAggStepsize_le_inv hμ hLf t.1
    have h4η : 4 * (η t.1 : ℝ) ≤ 1 / (2 * Lf) := by
      refine (mul_le_mul_of_nonneg_left hη_le (by norm_num)).trans_eq ?_
      field_simp [hLf.ne']; ring
    have h4η_sq : 4 * (η t.1 : ℝ) ^ 2 ≤ 1 / (16 * Lf ^ 2) := by
      have hsq := pow_le_pow_left₀ (NNReal.coe_nonneg (η t.1)) hη_le 2
      have hpow : ((8 * Lf)⁻¹ : ℝ) ^ 2 = 1 / (64 * Lf ^ 2) := by
        field_simp [hLf.ne']; ring
      refine (mul_le_mul_of_nonneg_left (hsq.trans_eq hpow) (by norm_num)).trans_eq ?_
      field_simp [hLf.ne']; ring
    have hz_bnd : ∫ ω : Fin (T - 1) → ι × Fin m, ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
          (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩) - (η t.1 : ℝ) • df (ω ⟨t.1 - 1, ht⟩).1
          (nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1) (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩)) -
          xTil‖ ^ 2 ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) ≤ Cz :=
      nhpsAgg_expected_z_dist_sq_le p q hμ hLf hμLf hν hr hf_conv hf_smooth hf_agg_sc hh_prop
        hh_conv hh_lsc hg_conv hg_smooth hreg hx₁ hxTil_top hxTil_slater hxStar_feas hxStar_top
        hgap hvh_sub hopt hBstar hsig ht1 htT
    have hpt (ω : Fin (T - 1) → ι × Fin m) :
        term t ω ≤ 1 + (1 / 2 : ℝ) * Real.log (((t.1 : ℝ) + 32) * (2 * Lf / μ)) *
          (1 + Lg / (2 * ν) * (2 * ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
              (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩) -
            (η t.1 : ℝ) • df (ω ⟨t.1 - 1, ht⟩).1
              (nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
                (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩)) - xTil‖ ^ 2 +
            Btilde / (2 * Lf) + Bstar / (16 * Lf ^ 2))) := by
      set z_ω := nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
          (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩) -
        (η t.1 : ℝ) • df (ω ⟨t.1 - 1, ht⟩).1
          (nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
            (fun s ↦ ω ⟨s.1, Nat.lt_trans s.2 ht⟩))
      have h1 := nhpsAdaptiveAggInnerIters_le hμ hμLf hLg hν (η t.1)
        (nhpsAdaptiveRegBound_nonneg (η t.1) hBtilde_nn hBstar_nn z_ω xTil) t.1 z_ω xTil
      have h2 := norm_sq_add_two_mul_nhpsAdaptiveRegBound hη_pos Btilde Bstar z_ω xTil
      have hbt : 4 * (η t.1 : ℝ) * Btilde ≤ Btilde / (2 * Lf) := by
        simpa [one_div, div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right h4η hBtilde_nn
      have hbs : 4 * (η t.1 : ℝ) ^ 2 * Bstar ≤ Bstar / (16 * Lf ^ 2) := by
        simpa [one_div, div_eq_mul_inv, mul_comm] using
          mul_le_mul_of_nonneg_right h4η_sq hBstar_nn
      have hlog_fac : 0 ≤ (1 / 2 : ℝ) * Real.log (((t.1 : ℝ) + 32) * (2 * Lf / μ)) *
          (Lg / (2 * ν)) := by positivity
      have hnum : ‖z_ω - xTil‖ ^ 2 + 2 * (η t.1 : ℝ) * BhFn t.1 z_ω ≤
          2 * ‖z_ω - xTil‖ ^ 2 + Btilde / (2 * Lf) + Bstar / (16 * Lf ^ 2) := by
        dsimp only [BhFn]; linarith
      have hmul := mul_le_mul_of_nonneg_left hnum hlog_fac
      change (τFn t.1 z_ω : ℝ) ≤ _
      dsimp only [τFn]
      linarith
    set logt : ℝ := Real.log (((t.1 : ℝ) + 32) * (2 * Lf / μ))
    refine (integral_pi_toMeasure_mono (p.prod q) (T - 1) hpt).trans ?_
    rw [integral_pi_toMeasure_eq_sum] at hz_bnd ⊢
    change ∑ x : Fin (T - 1) → ι × Fin m, (∏ s : Fin (T - 1), (p.prod q (x s)).toReal) *
        (1 + (1 / 2 : ℝ) * logt *
          (1 + Lg / (2 * ν) * (2 * ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
              (fun s ↦ x ⟨s.1, Nat.lt_trans s.2 ht⟩) -
            (η t.1 : ℝ) • df (x ⟨t.1 - 1, ht⟩).1
              (nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
                (fun s ↦ x ⟨s.1, Nat.lt_trans s.2 ht⟩)) - xTil‖ ^ 2 +
            Btilde / (2 * Lf) + Bstar / (16 * Lf ^ 2)))) ≤ _
    simp only [smul_eq_mul] at hz_bnd
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_prod_pmf_toReal_eq_one, one_mul]
    have hexp_sum : ∑ x : Fin (T - 1) → ι × Fin m,
        (∏ s : Fin (T - 1), (p.prod q (x s)).toReal) *
          ((1 / 2 : ℝ) * logt * (Lg / (2 * ν) *
            (2 * ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
                (fun s ↦ x ⟨s.1, Nat.lt_trans s.2 ht⟩) -
              (η t.1 : ℝ) • df (x ⟨t.1 - 1, ht⟩).1
                (nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
                  (fun s ↦ x ⟨s.1, Nat.lt_trans s.2 ht⟩)) - xTil‖ ^ 2))) =
        ((1 / 2 : ℝ) * logt * (Lg / (2 * ν)) * 2) *
          ∑ x : Fin (T - 1) → ι × Fin m,
            (∏ s : Fin (T - 1), (p.prod q (x s)).toReal) *
              ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
                  (fun s ↦ x ⟨s.1, Nat.lt_trans s.2 ht⟩) -
                (η t.1 : ℝ) • df (x ⟨t.1 - 1, ht⟩).1
                  (nhpsTraj df h g dg η γFn βFn τFn x₁ (t.1 - 1)
                    (fun s ↦ x ⟨s.1, Nat.lt_trans s.2 ht⟩)) - xTil‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hfac_nn : 0 ≤ (1 / 2 : ℝ) * logt * (Lg / (2 * ν)) * 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hz_bnd hfac_nn
    rw [hexp_sum]
    dsimp only [Czh, logt] at hmul ⊢
    linarith
  have hsum_Ico := (Finset.sum_le_sum hterm).trans_eq (Finset.sum_attach (Finset.Ico 1 T) fun s ↦
    1 + (1 / 2 : ℝ) * (1 + Lg / (2 * ν) * Czh) * Real.log (((s : ℝ) + 32) * (2 * Lf / μ)))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum_Ico
  have hcard : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 (Nat.sub_le T 1)
  have hfac2_nn : 0 ≤ (1 / 2 : ℝ) * (1 + Lg / (2 * ν) * Czh) := by
    dsimp only [Czh, Cz, Cx]; positivity
  refine hsum_Ico.trans ((add_le_add (mul_le_mul_of_nonneg_right hcard zero_le_one)
    (mul_le_mul_of_nonneg_left (sum_Ico_log_le hT h2Lf_ge) hfac2_nn)).trans_eq (by ring))

private lemma nhpsAgg_sfo_horizon_sub_one_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((max 1 (max (Nat.ceil x) (Nat.ceil y)) - 1 : ℕ) : ℝ) ≤ x + y := by
  set T := max 1 (max (Nat.ceil x) (Nat.ceil y))
  rcases le_or_gt (max (Nat.ceil x) (Nat.ceil y)) 1 with hm | hm
  · have hT1 : T = 1 := max_eq_left hm
    rw [hT1, Nat.sub_self, Nat.cast_zero]; linarith
  · have hTm : T = max (Nat.ceil x) (Nat.ceil y) := max_eq_right hm.le
    have hT1 : 1 ≤ T := le_max_left 1 _
    rw [Nat.cast_sub hT1, Nat.cast_one, sub_le_iff_le_add]
    rcases le_total (Nat.ceil x) (Nat.ceil y) with hxy | hxy
    · have hTy : T = Nat.ceil y := hTm.trans (max_eq_right hxy)
      rw [hTy]; linarith [Nat.ceil_lt_add_one hy]
    · have hTx : T = Nat.ceil x := hTm.trans (max_eq_left hxy)
      rw [hTx]; linarith [Nat.ceil_lt_add_one hx]

/-- **SFO complexity under aggregate-only strong convexity:** for any target accuracy `0 < ε`,
constructing `T = max 1 (max ⌈2 * C₁ / ε⌉ ⌈√(2 * C₂ / ε)⌉)` explicitly achieves
`E[‖x_T - xStar‖ ^ 2] ≤ ε` while requiring `T - 1 ≤ K` outer objective gradient evaluations and
at most `(K + 1) * (1 + (1 / 2) * (1 + Lg / (2 * ν) * Czh) * Real.log ((K + 33) * (2 * Lf / μ)))`
expected constraint SFO calls, where
`K = 320 * ((1 + 1 / r) * Bstar + sigStarSq) / (μ ^ 2 * ε) + 32 * √(2 * Bx) * (Lf / μ) / √ε`
(`O((1 / (μ ^ 2 * ε) + κ_f / √ε) * log(1 / ε))`, independent of `m` and `n`). -/
theorem nhpsAgg_sfo_complexity [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (p : PMF ι) (q : PMF (Fin m)) {μ Lf Lg ν r Bx Btilde Bstar sigStarSq ε : ℝ}
    {f : ι → H → ℝ} {x₁ xTil xStar vh : H} (hμ : 0 < μ) (hLf : 0 < Lf) (hμLf : μ ≤ Lf)
    (hν : 0 < ν) (hr : 0 < r) (hε : 0 < ε)
    (hf_conv : ∀ i : ι, ConvexOn ℝ univ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hf_agg_sc : StrongConvexOn univ μ (fun z ↦ ∑ i : ι, (p i).toReal * f i z))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    (hreg : HasLinearRegularity g q r) (hx₁ : ‖x₁ - xStar‖ ^ 2 ≤ Bx)
    (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hvh_sub : vh ∈ TauCeti.subdifferential (innerₗ H) h xStar)
    (hopt : ∀ u ∈ feasibleSet g, 0 ≤ ⟪(∑ i : ι, (p i).toReal • df i xStar) + vh, u - xStar⟫_ℝ)
    (hBstar : ‖∑ i : ι, (p i).toReal • df i xStar‖ ^ 2 + ‖vh‖ ^ 2 ≤ Bstar)
    (hsig : ∑ i : ι, (p i).toReal *
      ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤ sigStarSq) :
    let η : ℕ → ℝ≥0 := fun s ↦ Real.toNNReal (nhpsAggStepsize μ Lf s)
    let BhFn : ℕ → H → ℝ := fun s z ↦ nhpsAdaptiveRegBound (η s) Btilde Bstar z xTil
    let γFn : ℕ → H → ℝ := fun t z ↦ nhpsAdaptivePenaltyParam z xTil (η t) ν (BhFn t z)
    let βFn : ℕ → H → ℝ := fun t z ↦ nhpsAdaptiveBeta ν Lg (η t) (BhFn t z) z xTil
    let τFn : ℕ → H → ℕ := fun t z ↦ nhpsAdaptiveAggInnerIters μ Lf Lg ν (η t) (BhFn t z) t z xTil
    let C₁ := (160 / μ ^ 2) * ((1 + 1 / r) * Bstar + sigStarSq)
    let C₂ := (1024 * Lf ^ 2 / μ ^ 2) * Bx
    let T := max 1 (max (Nat.ceil (2 * C₁ / ε)) (Nat.ceil (Real.sqrt (2 * C₂ / ε))))
    let Cx := (1024 * Lf ^ 2 / μ ^ 2) * Bx + (160 / μ ^ 2) * ((1 + 1 / r) * Bstar + sigStarSq)
    let Cz := 5 * (1 + 1 / 64 : ℝ) * Cx + 10 * Btilde / μ +
      (5 / (64 * Lf ^ 2)) * (sigStarSq + Bstar)
    let Czh := 2 * Cz + Btilde / (2 * Lf) + Bstar / (16 * Lf ^ 2)
    let K := 320 * ((1 + 1 / r) * Bstar + sigStarSq) / (μ ^ 2 * ε) +
      32 * Real.sqrt (2 * Bx) * (Lf / μ) / Real.sqrt ε
    (∫ ω, ‖nhpsTraj df h g dg η γFn βFn τFn x₁ (T - 1) ω - xStar‖ ^ 2
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) ≤ ε) ∧
      (((T - 1 : ℕ) : ℝ) ≤ K) ∧
      (∫ ω : Fin (T - 1) → ι × Fin m,
          (nhpsTotalInnerIters df h g dg η γFn βFn τFn x₁ T ω : ℝ)
          ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod q).toMeasure) ≤
        (K + 1) * (1 + (1 / 2 : ℝ) * (1 + Lg / (2 * ν) * Czh) *
          Real.log ((K + 33) * (2 * Lf / μ)))) := by
  intro η BhFn γFn βFn τFn C₁ C₂ T Cx Cz Czh K
  have hLg : 0 ≤ Lg := (hg_smooth ⟨0, pos_of_pmf_fin_agg q⟩).1
  have hBx_nn : 0 ≤ Bx := le_trans (sq_nonneg _) hx₁
  have hBstar_nn : 0 ≤ Bstar := le_trans (by positivity) hBstar
  have hsig_nn : 0 ≤ sigStarSq := le_trans
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) hsig
  have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hT : 1 ≤ T := le_max_left 1 _
  have hT1 : 2 * C₁ / ε ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right 1 _)))
  have hT2 : Real.sqrt (2 * C₂ / ε) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans (le_max_right 1 _)))
  have hmin_opt := isMinOn_constrainedObj_of_variational_ineq_agg p hf_conv hf_smooth hh_prop
    hxStar_top hvh_sub hopt
  have hxTil_feas : xTil ∈ feasibleSet g :=
    mem_feasibleSet_iff.2 fun j ↦ (hxTil_slater j).trans (neg_nonpos.2 hν.le)
  have hBtilde_nn : 0 ≤ Btilde := (by positivity : 0 ≤ (μ / 2) * ‖xTil - xStar‖ ^ 2).trans
    (slater_dist_sq_le_of_le hμ hf_agg_sc hh_prop hh_conv hg_conv hxStar_feas hxStar_top hmin_opt
      hxTil_feas hxTil_top hgap)
  have hC₁_eq : 2 * C₁ / ε = 320 * ((1 + 1 / r) * Bstar + sigStarSq) / (μ ^ 2 * ε) := by
    dsimp only [C₁]; ring
  have hC₂_eq : Real.sqrt (2 * C₂ / ε) = 32 * Real.sqrt (2 * Bx) * (Lf / μ) / Real.sqrt ε := by
    have hsq_rhs : (32 * Real.sqrt (2 * Bx) * (Lf / μ) / Real.sqrt ε) ^ 2 = 2 * C₂ / ε := by
      have hsq1 : Real.sqrt (2 * Bx) ^ 2 = 2 * Bx := Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
      dsimp only [C₂]; rw [div_pow, mul_pow, mul_pow, hsq1, hsq2]
      field_simp [hμ.ne', hε.ne']; ring
    rw [← hsq_rhs, Real.sqrt_sq (by positivity)]
  have hT_sub_le : ((T - 1 : ℕ) : ℝ) ≤ K :=
    (nhpsAgg_sfo_horizon_sub_one_le (by positivity) (Real.sqrt_nonneg _)).trans
      (by dsimp only [K]; linarith)
  refine ⟨?_, hT_sub_le, ?_⟩
  · have hrate := nhpsAgg_expected_sq_dist_le p q hμ hLf hμLf hν hr hf_conv hf_smooth hf_agg_sc
      hh_prop hh_conv hh_lsc hg_conv hg_smooth hreg hx₁ hxTil_top hxTil_slater hxStar_feas
      hxStar_top hgap hvh_sub hopt hBstar hsig hT
    rw [show (1024 * Lf ^ 2 / (μ ^ 2 * (T : ℝ) ^ 2)) * Bx + (160 / (μ ^ 2 * (T : ℝ))) *
        ((1 + 1 / r) * Bstar + sigStarSq) = C₁ / (T : ℝ) + C₂ / (T : ℝ) ^ 2 by
      dsimp only [C₁, C₂]; ring] at hrate
    exact hrate.trans (div_add_div_sq_le_of_ge hε hC₂_nn hT hT1 hT2)
  · have hiters := nhpsAgg_expected_total_inner_iters_le p q hμ hLf hμLf hν hr hf_conv
      hf_smooth hf_agg_sc hh_prop hh_conv hh_lsc hg_conv hg_smooth hreg hx₁ hxTil_top hxTil_slater
      hxStar_feas hxStar_top hgap hvh_sub hopt hBstar hsig hT
    have hT_le_K : (T : ℝ) ≤ K + 1 := by
      have := hT_sub_le
      rw [Nat.cast_sub hT, Nat.cast_one] at this; linarith
    have hT1_cast : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.2 hT
    have h2Lf_ge : 1 ≤ 2 * Lf / μ := by rw [mul_div_assoc]; linarith [(one_le_div hμ).2 hμLf]
    have hlog_le : Real.log (((T : ℝ) + 32) * (2 * Lf / μ)) ≤
        Real.log ((K + 33) * (2 * Lf / μ)) := Real.log_le_log (by positivity) (by nlinarith)
    have hlog_T_nn : 0 ≤ Real.log (((T : ℝ) + 32) * (2 * Lf / μ)) := Real.log_nonneg (by nlinarith)
    have hfac_nn : 0 ≤ (1 / 2 : ℝ) * (1 + Lg / (2 * ν) * Czh) := by
      dsimp only [Czh, Cz, Cx]; positivity
    have hbr_nn : 0 ≤ 1 + (1 / 2 : ℝ) * (1 + Lg / (2 * ν) * Czh) *
        Real.log (((T : ℝ) + 32) * (2 * Lf / μ)) :=
      add_nonneg zero_le_one (mul_nonneg hfac_nn hlog_T_nn)
    have hbr_le : 1 + (1 / 2 : ℝ) * (1 + Lg / (2 * ν) * Czh) *
        Real.log (((T : ℝ) + 32) * (2 * Lf / μ)) ≤
        1 + (1 / 2 : ℝ) * (1 + Lg / (2 * ν) * Czh) * Real.log ((K + 33) * (2 * Lf / μ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog_le hfac_nn)
    exact hiters.trans (mul_le_mul hT_le_K hbr_le hbr_nn (by dsimp only [K]; positivity))

end AggConvergenceAnalysis

end Papers.arxiv_2512_13017

end

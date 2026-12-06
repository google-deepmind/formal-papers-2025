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

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2501_08706.MaximumCondition
public import Papers.arxiv_2501_08706.SwitchingPoint

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Steady-State Feedback Maps, Tsur–Zemel Evolution Functions, and Non-Vacuity

Formalization of Section 4 (`Eq. (L)`, `(W)`, `(CN)`, water feedback `R₁(x)` in L455--456, and
fire feedback `R₂(x)` via `Real.lambertW` in L461--473), Section 6.2 quadratic counterparts,
simultaneous two-control equilibrium characterization, and intended-domain joint non-vacuity
witnesses for `counterTerror_reduced_theorem1` and `counterTerror_reduced_quad_theorem1` of
Bayón--Fortuny Ayuso--García-Nieto--Grau--Ruiz, *"Optimal Control of Counter-Terrorism Tactics"*
(`arXiv:2501.08706`).

## Main declarations

- `Papers.arxiv_2501_08706.waterFeedbackArg`, `Papers.arxiv_2501_08706.waterFeedback`,
  `Papers.arxiv_2501_08706.waterFeedbackDeriv`,
  `Papers.arxiv_2501_08706.neg_one_lt_waterFeedback`,
  `Papers.arxiv_2501_08706.waterFeedback_nonneg_iff`,
  `Papers.arxiv_2501_08706.waterFeedback_pos_iff`,
  `Papers.arxiv_2501_08706.flow_waterFeedback_eq_zero`,
  `Papers.arxiv_2501_08706.flow_eq_zero_iff_eq_waterFeedback`,
  `Papers.arxiv_2501_08706.hasDerivAt_waterFeedback`,
  `Papers.arxiv_2501_08706.flowDerivX_add_flowDerivU_mul_waterFeedbackDeriv`:
  water steady-state feedback `R₁(x)`, sign/root equivalences, derivative, and `f_x + f_u R₁' = 0`.
- `Papers.arxiv_2501_08706.fireFeedbackArg`, `Papers.arxiv_2501_08706.fireFeedback`,
  `Papers.arxiv_2501_08706.fireBranchThreshold`, `Papers.arxiv_2501_08706.fireFeedbackDeriv`,
  `Papers.arxiv_2501_08706.fireFeedbackArg_neg`,
  `Papers.arxiv_2501_08706.fireFeedback_principal_branch_le`,
  `Papers.arxiv_2501_08706.fireFeedback_principal_branch_lt`,
  `Papers.arxiv_2501_08706.flow_fireFeedback_eq_zero`,
  `Papers.arxiv_2501_08706.fireFeedbackArg_ge_neg_exp_neg_one_of_flow_eq_zero`,
  `Papers.arxiv_2501_08706.flow_eq_zero_iff_eq_fireFeedback`,
  `Papers.arxiv_2501_08706.hasDerivAt_fireFeedback`,
  `Papers.arxiv_2501_08706.flowDerivX_add_flowDerivV_mul_fireFeedbackDeriv`:
  fire steady-state feedback `R₂(x)` via `Real.lambertW`, branch feasibility, root equivalences,
  derivative via `Real.hasDerivAt_lambertW_of_ne_zero`, and `f_x + f_v R₂' = 0`.
- `Papers.arxiv_2501_08706.waterValue`, `Papers.arxiv_2501_08706.waterEvolution`,
  `Papers.arxiv_2501_08706.reducedEvolution`, `Papers.arxiv_2501_08706.fireValue`,
  `Papers.arxiv_2501_08706.fireEvolution`, `Papers.arxiv_2501_08706.quadWaterValue`,
  `Papers.arxiv_2501_08706.quadWaterEvolution`, `Papers.arxiv_2501_08706.quadFireValue`,
  `Papers.arxiv_2501_08706.quadFireEvolution`,
  `Papers.arxiv_2501_08706.steadyState_characterization_linear`,
  `Papers.arxiv_2501_08706.steadyState_characterization_quad`:
  Tsur–Zemel value/evolution functions for linear/quadratic costs and equilibrium characterizations.
- `Papers.arxiv_2501_08706.reducedNonVacuityParams`,
  `Papers.arxiv_2501_08706.reducedQuadNonVacuityParams`,
  `Papers.arxiv_2501_08706.reducedNonVacuity_witness`,
  `Papers.arxiv_2501_08706.reducedQuadNonVacuity_witness`,
  `Papers.arxiv_2501_08706.steadyStateLinearNonVacuityParams`,
  `Papers.arxiv_2501_08706.steadyState_linear_nonVacuity_witness`:
  intended-domain joint non-vacuity witnesses for `counterTerror_reduced_theorem1`,
  `counterTerror_reduced_quad_theorem1`, and `steadyState_characterization_linear`.

## Source correspondence

- `20181002-terror-pfa-LUIS.tex` (Section 4 `(L)`, `(W)`, `(CN)`,
  L455--456, L461--473; Section 6.2 quadratic cost extension).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2501_08706

open Dynamics

private lemma rpow_mul_rpow_eq {x a b c : ℝ} (hx : 0 < x) (h : a + b = c) :
    x ^ a * x ^ b = x ^ c := by rw [← Real.rpow_add hx, h]

private lemma mul_rpow_eq {x b c : ℝ} (hx : 0 < x) (h : 1 + b = c) :
    x * x ^ b = x ^ c := by nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx, h]

/-! ### Water steady-state feedback `R₁(x)` (Section 4, Eq. L455--456) -/

section WaterFeedback

/-- Exponent argument inside `waterFeedback`:
`x^(-θ) * (τ + (1 + ρ v) k x^α - μ x - γ ln(1 + v) x) / β`. -/
@[expose] noncomputable def waterFeedbackArg (p : CounterTerrorParams) (v x : ℝ) : ℝ :=
  x ^ (-p.θ) *
    (p.τ + (1 + p.ρ * v) * p.k * x ^ p.α - p.μ * x - p.γ * Real.log (1 + v) * x) / p.β

lemma waterFeedbackArg_def (p : CounterTerrorParams) : waterFeedbackArg p = fun v x ↦
    x ^ (-p.θ) *
      (p.τ + (1 + p.ρ * v) * p.k * x ^ p.α - p.μ * x - p.γ * Real.log (1 + v) * x) / p.β := rfl

@[simp, grind =] lemma waterFeedbackArg_apply (p : CounterTerrorParams) (v x : ℝ) :
    waterFeedbackArg p v x = x ^ (-p.θ) *
      (p.τ + (1 + p.ρ * v) * p.k * x ^ p.α - p.μ * x - p.γ * Real.log (1 + v) * x) / p.β := rfl

/-- Water steady-state feedback `R₁(x) = -1 + exp (waterFeedbackArg p v x)` solving `flow = 0` for
`u` at fixed fire control `v` (Section 4, L455--456). -/
@[expose] noncomputable def waterFeedback (p : CounterTerrorParams) (v x : ℝ) : ℝ :=
  -1 + Real.exp (waterFeedbackArg p v x)

lemma waterFeedback_def (p : CounterTerrorParams) :
    waterFeedback p = fun v x ↦ -1 + Real.exp (waterFeedbackArg p v x) := rfl

@[simp, grind =] lemma waterFeedback_apply (p : CounterTerrorParams) (v x : ℝ) :
    waterFeedback p v x = -1 + Real.exp (waterFeedbackArg p v x) := rfl

/-- The water steady-state feedback strictly exceeds `-1` everywhere. -/
theorem neg_one_lt_waterFeedback (p : CounterTerrorParams) (v x : ℝ) :
    -1 < waterFeedback p v x := by
  rw [waterFeedback_apply]; linarith [Real.exp_pos (waterFeedbackArg p v x)]

/-- Reduction of `flow p x 0 v` at zero water control (`u = 0`). -/
lemma flow_zero_left (p : CounterTerrorParams) (x v : ℝ) : flow p x 0 v =
    p.τ + (1 + p.ρ * v) * p.k * x ^ p.α - p.μ * x - p.γ * Real.log (1 + v) * x := by
  rw [flow_apply]; simp only [add_zero, Real.log_one, mul_zero, zero_mul, sub_zero]

/-- Nonnegativity of `waterFeedback p v x` for `0 < p.β` and `0 < x`:
`0 ≤ R₁(x) ↔ 0 ≤ flow p x 0 v`. -/
theorem waterFeedback_nonneg_iff (p : CounterTerrorParams) (hβ : 0 < p.β) (v : ℝ) {x : ℝ}
    (hx : 0 < x) : 0 ≤ waterFeedback p v x ↔ 0 ≤ flow p x 0 v := by
  rw [waterFeedback_apply, flow_zero_left, show (0 ≤ -1 + Real.exp (waterFeedbackArg p v x)) ↔
      1 ≤ Real.exp (waterFeedbackArg p v x) from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    Real.one_le_exp_iff, waterFeedbackArg_apply, le_div_iff₀ hβ, zero_mul,
    mul_nonneg_iff_of_pos_left (Real.rpow_pos_of_pos hx (-p.θ))]

/-- Strict positivity of `waterFeedback p v x` for `0 < p.β` and `0 < x`:
`0 < R₁(x) ↔ 0 < flow p x 0 v`. -/
theorem waterFeedback_pos_iff (p : CounterTerrorParams) (hβ : 0 < p.β) (v : ℝ) {x : ℝ}
    (hx : 0 < x) : 0 < waterFeedback p v x ↔ 0 < flow p x 0 v := by
  rw [waterFeedback_apply, flow_zero_left, show (0 < -1 + Real.exp (waterFeedbackArg p v x)) ↔
      1 < Real.exp (waterFeedbackArg p v x) from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    Real.one_lt_exp_iff, waterFeedbackArg_apply, lt_div_iff₀ hβ, zero_mul,
    mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos hx (-p.θ))]

/-- `waterFeedback p v x` solves `flow p x u v = 0` whenever `0 < p.β` and `0 < x`. -/
theorem flow_waterFeedback_eq_zero (p : CounterTerrorParams) (hβ : 0 < p.β) (v : ℝ) {x : ℝ}
    (hx : 0 < x) : flow p x (waterFeedback p v x) v = 0 := by
  rw [flow_apply, waterFeedback_apply,
    show 1 + (-1 + Real.exp (waterFeedbackArg p v x)) = Real.exp (waterFeedbackArg p v x) by ring,
    Real.log_exp, waterFeedbackArg_apply]
  have hpow : x ^ (-p.θ) * x ^ p.θ = 1 := by
    simpa only [Real.rpow_zero] using rpow_mul_rpow_eq hx (neg_add_cancel p.θ)
  let B := p.τ + (1 + p.ρ * v) * p.k * x ^ p.α - p.μ * x - p.γ * Real.log (1 + v) * x
  have hc : p.β * (x ^ (-p.θ) * B / p.β) * x ^ p.θ = B := by
    calc _ = (p.β / p.β) * (x ^ (-p.θ) * x ^ p.θ) * B := by ring
      _ = B := by rw [div_self hβ.ne', hpow, one_mul, one_mul]
  dsimp only [B] at hc; linarith

/-- Exact steady-state equivalence for water control on `(-1, ∞)` when `0 < p.β` and `0 < x`:
`flow p x u v = 0 ↔ u = waterFeedback p v x`. -/
theorem flow_eq_zero_iff_eq_waterFeedback (p : CounterTerrorParams) (hβ : 0 < p.β) {x u : ℝ}
    (hx : 0 < x) (hu : -1 < u) (v : ℝ) : flow p x u v = 0 ↔ u = waterFeedback p v x := by
  constructor
  · intro hflow
    have h1u : 0 < 1 + u := by linarith
    have hxθ : 0 < x ^ p.θ := Real.rpow_pos_of_pos hx p.θ
    rw [flow_apply] at hflow
    have hlog : Real.log (1 + u) = waterFeedbackArg p v x := by
      rw [waterFeedbackArg_apply, Real.rpow_neg hx.le p.θ]
      apply eq_of_sub_eq_zero; field_simp [hβ.ne', hxθ.ne']; linarith
    have hexp : 1 + u = Real.exp (waterFeedbackArg p v x) := by rw [← hlog, Real.exp_log h1u]
    rw [waterFeedback_apply]; linarith
  · rintro rfl; exact flow_waterFeedback_eq_zero p hβ v hx

/-- Closed-form derivative `R₁'(x)` of `waterFeedback p v` at `x > 0`. -/
@[expose] noncomputable def waterFeedbackDeriv (p : CounterTerrorParams) (v x : ℝ) : ℝ :=
  Real.exp (waterFeedbackArg p v x) * (x ^ (-p.θ) *
    ((1 + p.ρ * v) * p.k * p.α * x ^ (p.α - 1) - p.μ - p.γ * Real.log (1 + v)) -
    p.θ * x ^ (-p.θ - 1) *
      (p.τ + (1 + p.ρ * v) * p.k * x ^ p.α - p.μ * x - p.γ * Real.log (1 + v) * x)) / p.β

lemma waterFeedbackDeriv_def (p : CounterTerrorParams) : waterFeedbackDeriv p = fun v x ↦
    Real.exp (waterFeedbackArg p v x) * (x ^ (-p.θ) *
      ((1 + p.ρ * v) * p.k * p.α * x ^ (p.α - 1) - p.μ - p.γ * Real.log (1 + v)) -
      p.θ * x ^ (-p.θ - 1) *
        (p.τ + (1 + p.ρ * v) * p.k * x ^ p.α - p.μ * x - p.γ * Real.log (1 + v) * x)) / p.β := rfl

@[simp, grind =] lemma waterFeedbackDeriv_apply (p : CounterTerrorParams) (v x : ℝ) :
    waterFeedbackDeriv p v x = Real.exp (waterFeedbackArg p v x) * (x ^ (-p.θ) *
      ((1 + p.ρ * v) * p.k * p.α * x ^ (p.α - 1) - p.μ - p.γ * Real.log (1 + v)) -
      p.θ * x ^ (-p.θ - 1) *
        (p.τ + (1 + p.ρ * v) * p.k * x ^ p.α - p.μ * x - p.γ * Real.log (1 + v) * x)) / p.β := rfl

/-- Exact differentiability of `x ↦ waterFeedback p v x` at every `x > 0`. -/
theorem hasDerivAt_waterFeedback (p : CounterTerrorParams) (v : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (waterFeedback p v) (waterFeedbackDeriv p v x) x := by
  have hxθ : HasDerivAt (fun y : ℝ ↦ y ^ (-p.θ)) ((-p.θ) * x ^ (-p.θ - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hxα : HasDerivAt (fun y : ℝ ↦ y ^ p.α) (p.α * x ^ (p.α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hB : HasDerivAt (fun y : ℝ ↦
        p.τ + (1 + p.ρ * v) * p.k * y ^ p.α - p.μ * y - p.γ * Real.log (1 + v) * y)
      ((1 + p.ρ * v) * p.k * (p.α * x ^ (p.α - 1)) - p.μ - p.γ * Real.log (1 + v)) x :=
    (((hxα.const_mul ((1 + p.ρ * v) * p.k)).const_add p.τ).sub
      (by simpa only [mul_one] using (hasDerivAt_id' x).const_mul p.μ)).sub
      (by simpa only [mul_one] using (hasDerivAt_id' x).const_mul (p.γ * Real.log (1 + v)))
  have harg : HasDerivAt (waterFeedbackArg p v) ((x ^ (-p.θ) *
        ((1 + p.ρ * v) * p.k * p.α * x ^ (p.α - 1) - p.μ - p.γ * Real.log (1 + v)) -
      p.θ * x ^ (-p.θ - 1) *
        (p.τ + (1 + p.ρ * v) * p.k * x ^ p.α - p.μ * x - p.γ * Real.log (1 + v) * x)) / p.β) x :=
    (((hxθ.mul hB).div_const p.β).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ waterFeedbackArg_apply p v y)).congr_deriv (by ring)
  refine ((harg.exp.const_add (-1 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ waterFeedback_apply p v y)).congr_deriv ?_
  rw [waterFeedbackDeriv_apply]; ring

/-- Implicit-function identity `f_x + f_u * R₁'(x) = 0` along `u = waterFeedback p v x`. -/
theorem flowDerivX_add_flowDerivU_mul_waterFeedbackDeriv (p : CounterTerrorParams)
    (hβ : 0 < p.β) (v : ℝ) {x : ℝ} (hx : 0 < x) :
    flowDerivX p x (waterFeedback p v x) v +
      (-(p.β * x ^ p.θ / (1 + waterFeedback p v x))) * waterFeedbackDeriv p v x = 0 := by
  have h1u : 1 + waterFeedback p v x = Real.exp (waterFeedbackArg p v x) := by
    rw [waterFeedback_apply]; ring
  have hlog : Real.log (1 + waterFeedback p v x) = waterFeedbackArg p v x := by
    rw [h1u, Real.log_exp]
  have hx0 : x ^ p.θ * x ^ (-p.θ) = 1 := by
    simpa only [Real.rpow_zero] using rpow_mul_rpow_eq hx (add_neg_cancel p.θ)
  have hx1 : x ^ p.θ * x ^ (-p.θ - 1) = x ^ (-1 : ℝ) := rpow_mul_rpow_eq hx (by ring)
  have hx2 : x ^ (p.θ - 1) * x ^ (-p.θ) = x ^ (-1 : ℝ) := rpow_mul_rpow_eq hx (by ring)
  rw [flowDerivX_apply, waterFeedbackDeriv_apply, hlog, h1u, waterFeedbackArg_apply]
  let B := p.τ + (1 + p.ρ * v) * p.k * x ^ p.α - p.μ * x - p.γ * Real.log (1 + v) * x
  let dB := (1 + p.ρ * v) * p.k * p.α * x ^ (p.α - 1) - p.μ - p.γ * Real.log (1 + v)
  have hfu : (-(p.β * x ^ p.θ / Real.exp (x ^ (-p.θ) * B / p.β))) *
      (Real.exp (x ^ (-p.θ) * B / p.β) * (x ^ (-p.θ) * dB - p.θ * x ^ (-p.θ - 1) * B) / p.β) =
      -dB + p.θ * x ^ (-1 : ℝ) * B := by
    calc _ = -(p.β / p.β) * (Real.exp (x ^ (-p.θ) * B / p.β) / Real.exp (x ^ (-p.θ) * B / p.β)) *
          ((x ^ p.θ * x ^ (-p.θ)) * dB - p.θ * (x ^ p.θ * x ^ (-p.θ - 1)) * B) := by ring
      _ = -dB + p.θ * x ^ (-1 : ℝ) * B := by
          rw [div_self hβ.ne', div_self (Real.exp_ne_zero _), hx0, hx1]; ring
  have hlogt : p.β * (x ^ (-p.θ) * B / p.β) * p.θ * x ^ (p.θ - 1) = p.θ * x ^ (-1 : ℝ) * B := by
    calc _ = (p.β / p.β) * p.θ * (x ^ (p.θ - 1) * x ^ (-p.θ)) * B := by ring
      _ = p.θ * x ^ (-1 : ℝ) * B := by rw [div_self hβ.ne', hx2, one_mul]
  dsimp only [B, dB] at hfu hlogt; linarith

end WaterFeedback

/-! ### Fire steady-state feedback `R₂(x)` via principal Lambert `W₀` (Section 4, L461--473) -/

section FireFeedback

/-- Lambert `W` argument inside `fireFeedback`:
`-(1/γ) * exp((τ - μ x - k x^α (ρ - 1)) / (x γ)) * k * (1 + u)^(-x^(θ-1) β / γ) * x^(α-1) * ρ`.
-/
@[expose] noncomputable def fireFeedbackArg (p : CounterTerrorParams) (u x : ℝ) : ℝ :=
  -(1 / p.γ) * Real.exp ((p.τ - p.μ * x - p.k * x ^ p.α * (p.ρ - 1)) / (x * p.γ)) *
    p.k * (1 + u) ^ (-(x ^ (p.θ - 1) * p.β) / p.γ) * x ^ (p.α - 1) * p.ρ

lemma fireFeedbackArg_def (p : CounterTerrorParams) : fireFeedbackArg p = fun u x ↦
    -(1 / p.γ) * Real.exp ((p.τ - p.μ * x - p.k * x ^ p.α * (p.ρ - 1)) / (x * p.γ)) *
      p.k * (1 + u) ^ (-(x ^ (p.θ - 1) * p.β) / p.γ) * x ^ (p.α - 1) * p.ρ := rfl

@[simp, grind =] lemma fireFeedbackArg_apply (p : CounterTerrorParams) (u x : ℝ) :
    fireFeedbackArg p u x = -(1 / p.γ) *
      Real.exp ((p.τ - p.μ * x - p.k * x ^ p.α * (p.ρ - 1)) / (x * p.γ)) *
      p.k * (1 + u) ^ (-(x ^ (p.θ - 1) * p.β) / p.γ) * x ^ (p.α - 1) * p.ρ := rfl

/-- Fire steady-state feedback via the principal Lambert `W₀` branch (`Real.lambertW`):
`R₂(x) = -1 - x^(1-α) γ / (k ρ) * W₀(fireFeedbackArg p u x)` (Section 4, L461--473). -/
@[expose] noncomputable def fireFeedback (p : CounterTerrorParams) (u x : ℝ) : ℝ :=
  -1 - x ^ (1 - p.α) * p.γ / (p.k * p.ρ) * Real.lambertW (fireFeedbackArg p u x)

lemma fireFeedback_def (p : CounterTerrorParams) : fireFeedback p = fun u x ↦
    -1 - x ^ (1 - p.α) * p.γ / (p.k * p.ρ) * Real.lambertW (fireFeedbackArg p u x) := rfl

@[simp, grind =] lemma fireFeedback_apply (p : CounterTerrorParams) (u x : ℝ) : fireFeedback p u x =
    -1 - x ^ (1 - p.α) * p.γ / (p.k * p.ρ) * Real.lambertW (fireFeedbackArg p u x) := rfl

/-- Principal-branch threshold `γ x^(1 - α) / (k ρ)` bounding `1 + v` for `W₀`. -/
@[expose] noncomputable def fireBranchThreshold (p : CounterTerrorParams) (x : ℝ) : ℝ :=
  p.γ * x ^ (1 - p.α) / (p.k * p.ρ)

lemma fireBranchThreshold_def (p : CounterTerrorParams) :
    fireBranchThreshold p = fun x ↦ p.γ * x ^ (1 - p.α) / (p.k * p.ρ) := rfl

@[simp, grind =] lemma fireBranchThreshold_apply (p : CounterTerrorParams) (x : ℝ) :
    fireBranchThreshold p x = p.γ * x ^ (1 - p.α) / (p.k * p.ρ) := rfl

/-- Strict negativity of `fireFeedbackArg p u x` when `0 < p.k`, `0 < p.ρ`, `0 < p.γ`, `-1 < u`,
and `0 < x`. -/
theorem fireFeedbackArg_neg (p : CounterTerrorParams) (hk : 0 < p.k) (hρ : 0 < p.ρ)
    (hγ : 0 < p.γ) {u x : ℝ} (hu : -1 < u) (hx : 0 < x) : fireFeedbackArg p u x < 0 := by
  rw [fireFeedbackArg_apply]
  have h1u : 0 < 1 + u := by linarith
  have hexp := Real.exp_pos ((p.τ - p.μ * x - p.k * x ^ p.α * (p.ρ - 1)) / (x * p.γ))
  have hpow1 := Real.rpow_pos_of_pos h1u (-(x ^ (p.θ - 1) * p.β) / p.γ)
  have hpow2 := Real.rpow_pos_of_pos hx (p.α - 1)
  have hpos : 0 < (1 / p.γ) * Real.exp ((p.τ - p.μ * x - p.k * x ^ p.α * (p.ρ - 1)) / (x * p.γ)) *
      p.k * (1 + u) ^ (-(x ^ (p.θ - 1) * p.β) / p.γ) * x ^ (p.α - 1) * p.ρ := by positivity
  linarith

/-- Positivity of `fireBranchThreshold p x` when `0 < p.k`, `0 < p.ρ`, `0 < p.γ`, and `0 < x`. -/
theorem fireBranchThreshold_pos (p : CounterTerrorParams) (hk : 0 < p.k) (hρ : 0 < p.ρ)
    (hγ : 0 < p.γ) {x : ℝ} (hx : 0 < x) : 0 < fireBranchThreshold p x := by
  rw [fireBranchThreshold_apply]; have := Real.rpow_pos_of_pos hx (1 - p.α); positivity

private lemma lambertW_neg_of_neg {z : ℝ} (hz_ge : -Real.exp (-1) ≤ z) (hz_neg : z < 0) :
    Real.lambertW z < 0 := by
  by_contra hle; push Not at hle; linarith [(Real.lambertW_nonneg_iff hz_ge).mp hle]

/-- On `-exp(-1) ≤ fireFeedbackArg p u x`, `fireFeedback p u x` satisfies
`-1 < R₂(x)` and `1 + R₂(x) ≤ fireBranchThreshold p x`. -/
theorem fireFeedback_principal_branch_le (p : CounterTerrorParams) (hk : 0 < p.k) (hρ : 0 < p.ρ)
    (hγ : 0 < p.γ) {u x : ℝ} (hu : -1 < u) (hx : 0 < x)
    (hz : -Real.exp (-1) ≤ fireFeedbackArg p u x) :
    -1 < fireFeedback p u x ∧ 1 + fireFeedback p u x ≤ fireBranchThreshold p x := by
  have hW_ge := Real.lambertW_ge_neg_one hz
  have hW_neg := lambertW_neg_of_neg hz (fireFeedbackArg_neg p hk hρ hγ hu hx)
  have hthresh := fireBranchThreshold_pos p hk hρ hγ hx
  have h1 : 1 + fireFeedback p u x =
      -fireBranchThreshold p x * Real.lambertW (fireFeedbackArg p u x) := by
    rw [fireFeedback_apply, fireBranchThreshold_apply]; ring
  exact ⟨by have := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hthresh) hW_neg; linarith,
    by rw [h1]; nlinarith⟩

/-- Strictly inside the principal branch `-exp(-1) < fireFeedbackArg p u x`, `fireFeedback p u x`
satisfies `-1 < R₂(x)` and `1 + R₂(x) < fireBranchThreshold p x`. -/
theorem fireFeedback_principal_branch_lt (p : CounterTerrorParams) (hk : 0 < p.k) (hρ : 0 < p.ρ)
    (hγ : 0 < p.γ) {u x : ℝ} (hu : -1 < u) (hx : 0 < x)
    (hz : -Real.exp (-1) < fireFeedbackArg p u x) :
    -1 < fireFeedback p u x ∧ 1 + fireFeedback p u x < fireBranchThreshold p x := by
  have hle := fireFeedback_principal_branch_le p hk hρ hγ hu hx hz.le
  have hW_gt := Real.lambertW_neg_one_lt hz
  have hthresh := fireBranchThreshold_pos p hk hρ hγ hx
  have h1 : 1 + fireFeedback p u x =
      -fireBranchThreshold p x * Real.lambertW (fireFeedbackArg p u x) := by
    rw [fireFeedback_apply, fireBranchThreshold_apply]; ring
  exact ⟨hle.1, by rw [h1]; nlinarith⟩

private lemma flow_eq_zero_iff_mul_exp_eq_fireFeedbackArg (p : CounterTerrorParams)
    (hk : 0 < p.k) (hρ : 0 < p.ρ) (hγ : 0 < p.γ) {u v x : ℝ} (hu : -1 < u) (hv : -1 < v)
    (hx : 0 < x) :
    flow p x u v = 0 ↔ (-(p.k * p.ρ * x ^ (p.α - 1) / p.γ) * (1 + v)) *
        Real.exp (-(p.k * p.ρ * x ^ (p.α - 1) / p.γ) * (1 + v)) = fireFeedbackArg p u x := by
  have h1u : 0 < 1 + u := by linarith
  have h1v : 0 < 1 + v := by linarith
  have hxα : 0 < x ^ (p.α - 1) := Real.rpow_pos_of_pos hx _
  let a : ℝ := p.k * p.ρ * x ^ (p.α - 1) / p.γ
  let C : ℝ := (p.τ - p.μ * x - p.k * x ^ p.α * (p.ρ - 1)) / (x * p.γ) -
    x ^ (p.θ - 1) * p.β / p.γ * Real.log (1 + u)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have harg_eq : fireFeedbackArg p u x = -a * Real.exp C := by
    have hexp_C : Real.exp C =
        Real.exp ((p.τ - p.μ * x - p.k * x ^ p.α * (p.ρ - 1)) / (x * p.γ)) *
          Real.exp (Real.log (1 + u) * (-(x ^ (p.θ - 1) * p.β) / p.γ)) := by
      dsimp [C]; rw [sub_eq_add_neg, Real.exp_add]; congr 2; ring
    rw [fireFeedbackArg_apply, Real.rpow_def_of_pos h1u, hexp_C]; dsimp [a]; ring
  have hmul_iff : (-a * (1 + v)) * Real.exp (-a * (1 + v)) = -a * Real.exp C ↔
      (1 + v) * Real.exp (-a * (1 + v)) = Real.exp C :=
    ⟨fun h ↦ mul_left_cancel₀ (neg_ne_zero.mpr ha_pos.ne') (by linarith),
     fun h ↦ by calc _ = (-a) * ((1 + v) * Real.exp (-a * (1 + v))) := by ring
        _ = -a * Real.exp C := by rw [h]⟩
  have hlog_iff : (1 + v) * Real.exp (-a * (1 + v)) = Real.exp C ↔
      Real.log (1 + v) - a * (1 + v) = C :=
    ⟨fun h ↦ by have hl := congrArg Real.log h
                rw [Real.log_mul h1v.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp] at hl
                linarith,
     fun h ↦ by have he := congrArg Real.exp h
                rw [sub_eq_add_neg, Real.exp_add, Real.exp_log h1v, ← neg_mul] at he; exact he⟩
  have hflow_iff : Real.log (1 + v) - a * (1 + v) = C ↔ flow p x u v = 0 := by
    have hxγ : x * p.γ ≠ 0 := (mul_pos hx hγ).ne'
    have hxa : x * p.γ * a = p.k * p.ρ * x ^ p.α := by
      dsimp [a]; calc _ = (p.γ / p.γ) * p.k * p.ρ * (x * x ^ (p.α - 1)) := by ring
        _ = p.k * p.ρ * x ^ p.α := by
            rw [div_self hγ.ne', mul_rpow_eq hx (add_sub_cancel 1 p.α), one_mul]
    have hxC : x * p.γ * C =
        p.τ - p.μ * x - p.k * x ^ p.α * (p.ρ - 1) - p.β * Real.log (1 + u) * x ^ p.θ := by
      dsimp [C]; calc _ = (x * p.γ / (x * p.γ)) * (p.τ - p.μ * x - p.k * x ^ p.α * (p.ρ - 1)) -
            (p.γ / p.γ) * p.β * Real.log (1 + u) * (x * x ^ (p.θ - 1)) := by ring
        _ = _ := by rw [div_self hxγ, div_self hγ.ne', mul_rpow_eq hx (add_sub_cancel 1 p.θ)]; ring
    rw [flow_apply]; constructor
    · intro h; have hm := congrArg (x * p.γ * ·) h
      rw [mul_sub, ← mul_assoc (x * p.γ) a, hxa, hxC] at hm; linarith
    · intro h; apply mul_left_cancel₀ hxγ; rw [mul_sub, ← mul_assoc (x * p.γ) a, hxa, hxC]; linarith
  rw [harg_eq]; exact hflow_iff.symm.trans (hmul_iff.trans hlog_iff).symm

/-- `fireFeedback p u x` solves `flow p x u v = 0` on `-exp(-1) ≤ fireFeedbackArg p u x`. -/
theorem flow_fireFeedback_eq_zero (p : CounterTerrorParams) (hk : 0 < p.k) (hρ : 0 < p.ρ)
    (hγ : 0 < p.γ) {u x : ℝ} (hu : -1 < u) (hx : 0 < x)
    (hz : -Real.exp (-1) ≤ fireFeedbackArg p u x) :
    flow p x u (fireFeedback p u x) = 0 := by
  have hv := (fireFeedback_principal_branch_le p hk hρ hγ hu hx hz).1
  rw [flow_eq_zero_iff_mul_exp_eq_fireFeedbackArg p hk hρ hγ hu hv hx]
  have hx1α : x ^ (p.α - 1) * x ^ (1 - p.α) = 1 := by
    simpa only [Real.rpow_zero] using rpow_mul_rpow_eq hx (by ring : (p.α - 1) + (1 - p.α) = 0)
  have hw : -(p.k * p.ρ * x ^ (p.α - 1) / p.γ) * (1 + fireFeedback p u x) =
      Real.lambertW (fireFeedbackArg p u x) := by
    rw [fireFeedback_apply]
    calc _ = ((p.k * p.ρ) / (p.k * p.ρ)) * (p.γ / p.γ) * (x ^ (p.α - 1) * x ^ (1 - p.α)) *
          Real.lambertW (fireFeedbackArg p u x) := by ring
      _ = Real.lambertW (fireFeedbackArg p u x) := by
          rw [div_self (mul_pos hk hρ).ne', div_self hγ.ne', hx1α, one_mul, one_mul, one_mul]
  rw [hw]; exact Real.lambertW_mul_exp hz

private lemma neg_exp_neg_one_le_mul_exp (w : ℝ) : -Real.exp (-1) ≤ w * Real.exp w := by
  have h2 : -w ≤ Real.exp (-w - 1) := by linarith [Real.add_one_le_exp (-w - 1)]
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos w).le
  rw [← Real.exp_add, show (-w - 1) + w = -1 by ring] at h3; linarith

/-- Necessary principal-branch feasibility: any steady-state solution `v > -1` of `flow p x u v = 0`
satisfies `-exp(-1) ≤ fireFeedbackArg p u x`. -/
theorem fireFeedbackArg_ge_neg_exp_neg_one_of_flow_eq_zero (p : CounterTerrorParams)
    (hk : 0 < p.k) (hρ : 0 < p.ρ) (hγ : 0 < p.γ) {u v x : ℝ} (hu : -1 < u) (hv : -1 < v)
    (hx : 0 < x) (hflow : flow p x u v = 0) : -Real.exp (-1) ≤ fireFeedbackArg p u x := by
  rw [← (flow_eq_zero_iff_mul_exp_eq_fireFeedbackArg p hk hρ hγ hu hv hx).mp hflow]
  exact neg_exp_neg_one_le_mul_exp _

/-- Exact principal-branch equivalence for fire steady-state control: under `-1 < v`,
`1 + v ≤ fireBranchThreshold p x`, and `-exp(-1) ≤ fireFeedbackArg p u x`,
`flow p x u v = 0 ↔ v = fireFeedback p u x`. -/
theorem flow_eq_zero_iff_eq_fireFeedback (p : CounterTerrorParams) (hk : 0 < p.k) (hρ : 0 < p.ρ)
    (hγ : 0 < p.γ) {u v x : ℝ} (hu : -1 < u) (hv : -1 < v) (hx : 0 < x)
    (hz : -Real.exp (-1) ≤ fireFeedbackArg p u x)
    (hbranch : 1 + v ≤ fireBranchThreshold p x) : flow p x u v = 0 ↔ v = fireFeedback p u x := by
  rw [flow_eq_zero_iff_mul_exp_eq_fireFeedbackArg p hk hρ hγ hu hv hx]
  let z := fireFeedbackArg p u x; let c := x ^ (1 - p.α) * p.γ / (p.k * p.ρ)
  let w := -(p.k * p.ρ * x ^ (p.α - 1) / p.γ) * (1 + v)
  have hx1α : x ^ (p.α - 1) * x ^ (1 - p.α) = 1 := by
    simpa only [Real.rpow_zero] using rpow_mul_rpow_eq hx (by ring : (p.α - 1) + (1 - p.α) = 0)
  have hw_ge : -1 ≤ w := by
    have hc : 0 < p.k * p.ρ * x ^ (p.α - 1) / p.γ := by
      have := Real.rpow_pos_of_pos hx (p.α - 1); positivity
    have hprod := mul_le_mul_of_nonneg_left hbranch hc.le
    have h1 : p.k * p.ρ * x ^ (p.α - 1) / p.γ * fireBranchThreshold p x = 1 := by
      rw [fireBranchThreshold_apply]; calc _ = ((p.k * p.ρ) / (p.k * p.ρ)) * (p.γ / p.γ) *
            (x ^ (p.α - 1) * x ^ (1 - p.α)) := by ring
        _ = 1 := by rw [div_self (mul_pos hk hρ).ne', div_self hγ.ne', hx1α, one_mul, one_mul]
    dsimp [w]; linarith
  have hinv : c * (-(p.k * p.ρ * x ^ (p.α - 1) / p.γ)) = -1 := by
    dsimp [c]; calc _ = -(((p.k * p.ρ) / (p.k * p.ρ)) * (p.γ / p.γ) *
          (x ^ (p.α - 1) * x ^ (1 - p.α))) := by ring
      _ = -1 := by rw [div_self (mul_pos hk hρ).ne', div_self hγ.ne', hx1α, one_mul, one_mul]
  have hcw : c * w = -(1 + v) := by dsimp [w]; rw [← mul_assoc, hinv]; ring
  have hv_iff : Real.lambertW z = w ↔ v = fireFeedback p u x := by
    change Real.lambertW z = w ↔ v = -1 - c * Real.lambertW z
    have hne : c ≠ 0 := by have := Real.rpow_pos_of_pos hx (1 - p.α); dsimp [c]; positivity
    exact ⟨fun hW ↦ by rw [hW, hcw]; ring, fun _ ↦ mul_left_cancel₀ hne (by linarith [hcw])⟩
  exact (Real.lambertW_eq_iff hz hw_ge).symm.trans hv_iff

/-- Closed-form derivative `R₂'(x)` of `fireFeedback p u` on the strict principal-branch domain. -/
@[expose] noncomputable def fireFeedbackDeriv (p : CounterTerrorParams) (u x : ℝ) : ℝ :=
  let W := Real.lambertW (fireFeedbackArg p u x)
  let g' := -p.τ / (p.γ * x ^ 2) - p.k * (p.ρ - 1) * (p.α - 1) * x ^ (p.α - 2) / p.γ -
    p.β * Real.log (1 + u) * (p.θ - 1) * x ^ (p.θ - 2) / p.γ + (p.α - 1) / x
  (-(p.γ / (p.k * p.ρ)) * ((1 - p.α) * x ^ (-p.α) * W + x ^ (1 - p.α) * (W / (1 + W)) * g'))

lemma fireFeedbackDeriv_def (p : CounterTerrorParams) : fireFeedbackDeriv p = fun u x ↦
    let W := Real.lambertW (fireFeedbackArg p u x)
    let g' := -p.τ / (p.γ * x ^ 2) - p.k * (p.ρ - 1) * (p.α - 1) * x ^ (p.α - 2) / p.γ -
      p.β * Real.log (1 + u) * (p.θ - 1) * x ^ (p.θ - 2) / p.γ + (p.α - 1) / x
    (-(p.γ / (p.k * p.ρ)) *
      ((1 - p.α) * x ^ (-p.α) * W + x ^ (1 - p.α) * (W / (1 + W)) * g')) := rfl

@[simp, grind =] lemma fireFeedbackDeriv_apply (p : CounterTerrorParams) (u x : ℝ) :
    fireFeedbackDeriv p u x =
      let W := Real.lambertW (fireFeedbackArg p u x)
      let g' := -p.τ / (p.γ * x ^ 2) - p.k * (p.ρ - 1) * (p.α - 1) * x ^ (p.α - 2) / p.γ -
        p.β * Real.log (1 + u) * (p.θ - 1) * x ^ (p.θ - 2) / p.γ + (p.α - 1) / x
      (-(p.γ / (p.k * p.ρ)) *
        ((1 - p.α) * x ^ (-p.α) * W + x ^ (1 - p.α) * (W / (1 + W)) * g')) := rfl

/-- Exact differentiability of `x ↦ fireFeedback p u x` at any `x > 0` strictly inside the
principal branch (`-exp(-1) < fireFeedbackArg p u x`). -/
theorem hasDerivAt_fireFeedback (p : CounterTerrorParams) (hk : 0 < p.k) (hρ : 0 < p.ρ)
    (hγ : 0 < p.γ) {u x : ℝ} (hu : -1 < u) (hx : 0 < x)
    (hz : -Real.exp (-1) < fireFeedbackArg p u x) :
    HasDerivAt (fireFeedback p u) (fireFeedbackDeriv p u x) x := by
  have h1u : 0 < 1 + u := by linarith
  let g : ℝ → ℝ := fun y ↦ Real.log (p.k * p.ρ / p.γ) +
    (p.τ / (p.γ * y) - p.μ / p.γ - p.k * (p.ρ - 1) / p.γ * y ^ (p.α - 1)) -
    p.β * Real.log (1 + u) / p.γ * y ^ (p.θ - 1) + (p.α - 1) * Real.log y
  let g' : ℝ := -p.τ / (p.γ * x ^ 2) - p.k * (p.ρ - 1) * (p.α - 1) * x ^ (p.α - 2) / p.γ -
    p.β * Real.log (1 + u) * (p.θ - 1) * x ^ (p.θ - 2) / p.γ + (p.α - 1) / x
  have harg_eq : ∀ y ∈ Ioi (0 : ℝ), fireFeedbackArg p u y = -Real.exp (g y) := fun y hy ↦ by
    have hy0 : 0 < y := mem_Ioi.mp hy
    have hy_a : y ^ (p.α - 1) = Real.exp ((p.α - 1) * Real.log y) := by
      rw [Real.rpow_def_of_pos hy0, mul_comm]
    have hlog_eq : g y = Real.log (p.k * p.ρ / p.γ) +
        (p.τ - p.μ * y - p.k * y ^ p.α * (p.ρ - 1)) / (y * p.γ) +
        Real.log (1 + u) * (-(y ^ (p.θ - 1) * p.β) / p.γ) + (p.α - 1) * Real.log y := by
      dsimp [g]; rw [← mul_rpow_eq hy0 (add_sub_cancel 1 p.α)]; field_simp [hγ.ne', hy0.ne']; ring
    rw [fireFeedbackArg_apply, hlog_eq, Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_log (by positivity), ← hy_a, ← Real.rpow_def_of_pos h1u]; ring
  have hinv : HasDerivAt (fun y : ℝ ↦ p.τ / (p.γ * y)) (-p.τ / (p.γ * x ^ 2)) x :=
    (((hasDerivAt_id' x).inv hx.ne').const_mul (p.τ / p.γ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp only [Pi.inv_apply]; ring) |>.congr_deriv (by ring)
  have hyα : HasDerivAt (fun y : ℝ ↦ y ^ (p.α - 1)) ((p.α - 1) * x ^ (p.α - 2)) x := by
    simpa only [show p.α - 1 - 1 = p.α - 2 by ring] using
      Real.hasDerivAt_rpow_const (p := p.α - 1) (Or.inl hx.ne')
  have hyθ : HasDerivAt (fun y : ℝ ↦ y ^ (p.θ - 1)) ((p.θ - 1) * x ^ (p.θ - 2)) x := by
    simpa only [show p.θ - 1 - 1 = p.θ - 2 by ring] using
      Real.hasDerivAt_rpow_const (p := p.θ - 1) (Or.inl hx.ne')
  have hg : HasDerivAt g g' x :=
    ((((hinv.sub_const (p.μ / p.γ)).sub (hyα.const_mul (p.k * (p.ρ - 1) / p.γ))).const_add
      (Real.log (p.k * p.ρ / p.γ))).sub (hyθ.const_mul (p.β * Real.log (1 + u) / p.γ))).add
      ((Real.hasDerivAt_log hx.ne').const_mul (p.α - 1)) |>.congr_deriv (by dsimp [g']; ring)
  have hz_deriv : HasDerivAt (fireFeedbackArg p u) (fireFeedbackArg p u x * g') x :=
    (hg.exp.fun_neg.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hx)
      harg_eq)).congr_deriv (by rw [harg_eq x (mem_Ioi.mpr hx)]; ring)
  have hz_ne : fireFeedbackArg p u x ≠ 0 := (fireFeedbackArg_neg p hk hρ hγ hu hx).ne
  have hW_comp : HasDerivAt (fun y ↦ Real.lambertW (fireFeedbackArg p u y))
      (Real.lambertW (fireFeedbackArg p u x) / (1 + Real.lambertW (fireFeedbackArg p u x)) * g')
      x := by
    have h1W : 1 + Real.lambertW (fireFeedbackArg p u x) ≠ 0 := by
      linarith [Real.lambertW_neg_one_lt hz]
    exact ((Real.hasDerivAt_lambertW_of_ne_zero hz hz_ne).comp x hz_deriv).congr_deriv
      (by field_simp [hz_ne, h1W])
  have hx1α : HasDerivAt (fun y : ℝ ↦ y ^ (1 - p.α)) ((1 - p.α) * x ^ (-p.α)) x := by
    simpa only [show (1 - p.α) - 1 = -p.α by ring] using
      Real.hasDerivAt_rpow_const (p := 1 - p.α) (Or.inl hx.ne')
  have htot := ((hx1α.mul hW_comp).const_mul (p.γ / (p.k * p.ρ))).const_sub (-1 : ℝ)
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · simp only [Pi.mul_apply, fireFeedback_apply]; ring
  · rw [fireFeedbackDeriv_apply]; dsimp only [g']; ring

/-- Strict negativity of `∂f/∂v` along `v = fireFeedback p u x` strictly inside the principal
branch (`-exp(-1) < fireFeedbackArg p u x`). -/
theorem flowDerivV_fireFeedback_neg (p : CounterTerrorParams) (hk : 0 < p.k) (hρ : 0 < p.ρ)
    (hγ : 0 < p.γ) {u x : ℝ} (hu : -1 < u) (hx : 0 < x)
    (hz : -Real.exp (-1) < fireFeedbackArg p u x) :
    p.k * p.ρ * x ^ p.α - p.γ * x / (1 + fireFeedback p u x) < 0 := by
  obtain ⟨hv_gt, hlt⟩ := fireFeedback_principal_branch_lt p hk hρ hγ hu hx hz
  have h1v : 0 < 1 + fireFeedback p u x := by linarith
  have hx_eq : x ^ (1 - p.α) * x ^ p.α = x := by
    simpa only [Real.rpow_one] using rpow_mul_rpow_eq hx (sub_add_cancel 1 p.α)
  have hkρx : 0 < p.k * p.ρ * x ^ p.α := by have := Real.rpow_pos_of_pos hx p.α; positivity
  have hmul := mul_lt_mul_of_pos_left hlt hkρx
  have hrhs : p.k * p.ρ * x ^ p.α * fireBranchThreshold p x = p.γ * x := by
    rw [fireBranchThreshold_apply]; calc _ = ((p.k * p.ρ) / (p.k * p.ρ)) * p.γ *
          (x ^ (1 - p.α) * x ^ p.α) := by ring
      _ = p.γ * x := by rw [div_self (mul_pos hk hρ).ne', hx_eq, one_mul]
  rw [hrhs] at hmul; linarith [(lt_div_iff₀ h1v).mpr hmul]

/-- Implicit-function identity `f_x + f_v * R₂'(x) = 0` along `v = fireFeedback p u x` strictly
inside the principal branch. -/
theorem flowDerivX_add_flowDerivV_mul_fireFeedbackDeriv (p : CounterTerrorParams)
    (hk : 0 < p.k) (hρ : 0 < p.ρ) (hγ : 0 < p.γ) {u x : ℝ} (hu : -1 < u) (hx : 0 < x)
    (hz : -Real.exp (-1) < fireFeedbackArg p u x) :
    flowDerivX p x u (fireFeedback p u x) +
      (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + fireFeedback p u x)) *
        fireFeedbackDeriv p u x = 0 := by
  let v := fireFeedback p u x; let W := Real.lambertW (fireFeedbackArg p u x)
  have hv_gt : -1 < v := (fireFeedback_principal_branch_lt p hk hρ hγ hu hx hz).1
  have h1v : 0 < 1 + v := by linarith
  have h1W : 1 + W ≠ 0 := by linarith [Real.lambertW_neg_one_lt hz]
  have hflow0 : flow p x u v = 0 := flow_fireFeedback_eq_zero p hk hρ hγ hu hx hz.le
  rw [flow_apply] at hflow0
  have hxα1 := mul_rpow_eq hx (add_sub_cancel 1 p.α)
  have hxθ1 := mul_rpow_eq hx (add_sub_cancel 1 p.θ)
  have hpow1 : x ^ (p.α - 1) * x ^ (1 - p.α) = 1 := by
    simpa only [Real.rpow_zero] using rpow_mul_rpow_eq hx (by ring : (p.α - 1) + (1 - p.α) = 0)
  have hv_W : 1 + v = -(x ^ (1 - p.α) * p.γ / (p.k * p.ρ)) * W := by
    dsimp only [v, W]; rw [fireFeedback_apply]; ring
  have hW_v : p.γ * W = -p.k * p.ρ * x ^ (p.α - 1) * (1 + v) := by
    rw [hv_W]; calc _ = (p.k * p.ρ / (p.k * p.ρ)) * (x ^ (p.α - 1) * x ^ (1 - p.α)) *
          (p.γ * W) := by rw [div_self (mul_pos hk hρ).ne', hpow1, one_mul, one_mul]
      _ = _ := by ring
  have hfv_eq : p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v) = -(p.γ * x / (1 + v)) * (1 + W) := by
    have hW_x : p.k * p.ρ * x ^ p.α * (1 + v) = -p.γ * x * W := by
      calc _ = -x * (-p.k * p.ρ * x ^ (p.α - 1) * (1 + v)) := by rw [← hxα1]; ring
        _ = -p.γ * x * W := by rw [← hW_v]; ring
    field_simp [h1v.ne']; linarith
  let tail := -p.τ / (p.γ * x) - p.k * (p.ρ - 1) * (p.α - 1) * x ^ (p.α - 1) / p.γ -
    p.β * Real.log (1 + u) * (p.θ - 1) * x ^ (p.θ - 1) / p.γ + (p.α - 1)
  have hR2_eq :
      fireFeedbackDeriv p u x = ((1 + v) / (x * (1 + W))) * ((1 - p.α) * (1 + W) + tail) := by
    rw [fireFeedbackDeriv_apply]; dsimp only [W, tail]
    set g' := -p.τ / (p.γ * x ^ 2) - p.k * (p.ρ - 1) * (p.α - 1) * x ^ (p.α - 2) / p.γ -
      p.β * Real.log (1 + u) * (p.θ - 1) * x ^ (p.θ - 2) / p.γ + (p.α - 1) / x
    have hcoeff_W : -(p.γ / (p.k * p.ρ)) * x ^ (1 - p.α) * W = 1 + v := by
      dsimp only [W] at hv_W; rw [hv_W]; ring
    have hcoeff_x : -(p.γ / (p.k * p.ρ)) * x ^ (-p.α) * W = (1 + v) / x := by
      calc _ = (-(p.γ / (p.k * p.ρ)) * (x * x ^ (-p.α)) * W) / x := by field_simp [hx.ne']
        _ = (1 + v) / x := by rw [mul_rpow_eq hx (by ring : 1 + (-p.α) = 1 - p.α), hcoeff_W]
    have hx_dist : x * g' = tail := by
      calc _ = -p.τ / (p.γ * x) * (x / x) - p.k * (p.ρ - 1) * (p.α - 1) *
            (x * x ^ (p.α - 2)) / p.γ - p.β * Real.log (1 + u) * (p.θ - 1) *
            (x * x ^ (p.θ - 2)) / p.γ + (p.α - 1) * (x / x) := by dsimp only [g']; ring
        _ = tail := by rw [div_self hx.ne', mul_rpow_eq hx (by ring : 1 + (p.α - 2) = p.α - 1),
            mul_rpow_eq hx (by ring : 1 + (p.θ - 2) = p.θ - 1)]; dsimp only [tail]; ring
    have h1W' : 1 + Real.lambertW (fireFeedbackArg p u x) ≠ 0 := h1W
    calc _ = (1 - p.α) * (-(p.γ / (p.k * p.ρ)) * x ^ (-p.α) * W) +
            (-(p.γ / (p.k * p.ρ)) * x ^ (1 - p.α) * W) / (x * (1 + W)) * (x * g') := by
          dsimp only [W] at *; field_simp [hx.ne', h1W']; ring
      _ = (1 - p.α) * ((1 + v) / x) + ((1 + v) / (x * (1 + W))) * tail := by
          rw [hcoeff_x, hcoeff_W, hx_dist]
      _ = _ := by dsimp only [W, tail] at h1W ⊢; field_simp [hx.ne', h1W]
  have hprod_eq : (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v)) * fireFeedbackDeriv p u x =
      -p.γ * ((1 - p.α) * (1 + W) + tail) := by
    rw [hfv_eq, hR2_eq]; dsimp only [W, tail] at h1W ⊢; field_simp [h1v.ne', hx.ne', h1W]
  have hτ_div : p.τ / x = -(1 + p.ρ * v) * p.k * x ^ (p.α - 1) + p.μ +
      p.β * Real.log (1 + u) * x ^ (p.θ - 1) + p.γ * Real.log (1 + v) := by
    apply eq_of_sub_eq_zero; field_simp [hx.ne']
    calc _ = p.τ + (1 + p.ρ * v) * p.k * (x * x ^ (p.α - 1)) - p.μ * x -
          p.β * Real.log (1 + u) * (x * x ^ (p.θ - 1)) - p.γ * Real.log (1 + v) * x := by ring
      _ = x * 0 := by rw [hxα1, hxθ1, hflow0, mul_zero]
  change flowDerivX p x u v +
      (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v)) * fireFeedbackDeriv p u x = 0
  rw [hprod_eq, flowDerivX_apply]
  have hsum : -p.γ * ((1 - p.α) * (1 + W) + tail) =
      -((1 - p.α) * (p.γ + p.γ * W) - p.τ / x - p.k * (p.ρ - 1) * (p.α - 1) * x ^ (p.α - 1) -
        p.β * Real.log (1 + u) * (p.θ - 1) * x ^ (p.θ - 1) + p.γ * (p.α - 1)) := by
    dsimp only [tail]; field_simp [hγ.ne', hx.ne']; ring
  rw [hsum, hW_v, hτ_div]; ring

end FireFeedback

/-! ### Tsur–Zemel Value and Evolution Functions & Two-Control Characterization -/

section TsurZemelCounterTerror

/-- Tsur–Zemel water steady-state value function `W₁(x) = linearCurrentCost(x, R₁(x), v) / r`. -/
@[expose] noncomputable def waterValue (p : CounterTerrorParams) (v x : ℝ) : ℝ :=
  Dynamics.tsurZemelValue p.r (fun y u ↦ linearCurrentCost p y u v) (waterFeedback p v) x

lemma waterValue_def (p : CounterTerrorParams) (v : ℝ) : waterValue p v =
    Dynamics.tsurZemelValue p.r (fun y u ↦ linearCurrentCost p y u v) (waterFeedback p v) := rfl

@[simp, grind =] lemma waterValue_apply (p : CounterTerrorParams) (v x : ℝ) :
    waterValue p v x = (p.c * x + waterFeedback p v x ^ 2 + v ^ 2) / p.r := rfl

/-- Tsur–Zemel water evolution function `L₁(x)` for `linearCurrentCost` (Section 4, Eq. `(L)`). -/
@[expose] noncomputable def waterEvolution (p : CounterTerrorParams) (v x : ℝ) : ℝ :=
  Dynamics.tsurZemelEvolution p.r (fun y u ↦ linearCurrentCost p y u v) (waterFeedback p v)
    (fun y ↦ 2 * waterFeedback p v y) (fun y ↦ -(p.β * y ^ p.θ / (1 + waterFeedback p v y))) x

lemma waterEvolution_def (p : CounterTerrorParams) (v : ℝ) : waterEvolution p v =
    Dynamics.tsurZemelEvolution p.r (fun y u ↦ linearCurrentCost p y u v) (waterFeedback p v)
      (fun y ↦ 2 * waterFeedback p v y) (fun y ↦ -(p.β * y ^ p.θ / (1 + waterFeedback p v y))) :=
  rfl

@[simp, grind =] lemma waterEvolution_apply (p : CounterTerrorParams) (v x : ℝ) :
    waterEvolution p v x = p.r * (-(2 * waterFeedback p v x /
      (p.β * x ^ p.θ / (1 + waterFeedback p v x))) + deriv (waterValue p v) x) := by
  rw [waterEvolution_def, Dynamics.tsurZemelEvolution_apply, div_neg, waterValue_def]

/-- Reduced one-dimensional (`v = 0`) Tsur–Zemel evolution function `L₁(x)` (Section 4, L479--487).
-/
@[expose] noncomputable def reducedEvolution (p : CounterTerrorParams) (x : ℝ) : ℝ :=
  waterEvolution p 0 x

lemma reducedEvolution_def (p : CounterTerrorParams) :
    reducedEvolution p = fun x ↦ waterEvolution p 0 x := rfl

@[simp, grind =] lemma reducedEvolution_apply (p : CounterTerrorParams) (x : ℝ) :
    reducedEvolution p x = waterEvolution p 0 x := rfl

/-- Tsur–Zemel fire steady-state value function `W₂(x) = linearCurrentCost(x, u, R₂(x)) / r`. -/
@[expose] noncomputable def fireValue (p : CounterTerrorParams) (u x : ℝ) : ℝ :=
  Dynamics.tsurZemelValue p.r (fun y v ↦ linearCurrentCost p y u v) (fireFeedback p u) x

lemma fireValue_def (p : CounterTerrorParams) (u : ℝ) : fireValue p u =
    Dynamics.tsurZemelValue p.r (fun y v ↦ linearCurrentCost p y u v) (fireFeedback p u) := rfl

@[simp, grind =] lemma fireValue_apply (p : CounterTerrorParams) (u x : ℝ) :
    fireValue p u x = (p.c * x + u ^ 2 + fireFeedback p u x ^ 2) / p.r := rfl

/-- Tsur–Zemel fire evolution function `L₂(x)` for `linearCurrentCost` (Section 4, Eq. `(L)`). -/
@[expose] noncomputable def fireEvolution (p : CounterTerrorParams) (u x : ℝ) : ℝ :=
  Dynamics.tsurZemelEvolution p.r (fun y v ↦ linearCurrentCost p y u v) (fireFeedback p u)
    (fun y ↦ 2 * fireFeedback p u y)
    (fun y ↦ p.k * p.ρ * y ^ p.α - p.γ * y / (1 + fireFeedback p u y)) x

lemma fireEvolution_def (p : CounterTerrorParams) (u : ℝ) : fireEvolution p u =
    Dynamics.tsurZemelEvolution p.r (fun y v ↦ linearCurrentCost p y u v) (fireFeedback p u)
      (fun y ↦ 2 * fireFeedback p u y)
      (fun y ↦ p.k * p.ρ * y ^ p.α - p.γ * y / (1 + fireFeedback p u y)) := rfl

@[simp, grind =] lemma fireEvolution_apply (p : CounterTerrorParams) (u x : ℝ) :
    fireEvolution p u x = p.r * (2 * fireFeedback p u x /
      (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + fireFeedback p u x)) + deriv (fireValue p u) x) := rfl

/-- Section 6.2 quadratic-cost Tsur–Zemel water steady-state value function. -/
@[expose] noncomputable def quadWaterValue (p : CounterTerrorParams) (v x : ℝ) : ℝ :=
  Dynamics.tsurZemelValue p.r (fun y u ↦ quadCurrentCost p y u v) (waterFeedback p v) x

lemma quadWaterValue_def (p : CounterTerrorParams) (v : ℝ) : quadWaterValue p v =
    Dynamics.tsurZemelValue p.r (fun y u ↦ quadCurrentCost p y u v) (waterFeedback p v) := rfl

@[simp, grind =] lemma quadWaterValue_apply (p : CounterTerrorParams) (v x : ℝ) :
    quadWaterValue p v x = (p.c * x ^ 2 + waterFeedback p v x ^ 2 + v ^ 2) / p.r := rfl

/-- Section 6.2 quadratic-cost Tsur–Zemel water evolution function. -/
@[expose] noncomputable def quadWaterEvolution (p : CounterTerrorParams) (v x : ℝ) : ℝ :=
  Dynamics.tsurZemelEvolution p.r (fun y u ↦ quadCurrentCost p y u v) (waterFeedback p v)
    (fun y ↦ 2 * waterFeedback p v y) (fun y ↦ -(p.β * y ^ p.θ / (1 + waterFeedback p v y))) x

lemma quadWaterEvolution_def (p : CounterTerrorParams) (v : ℝ) : quadWaterEvolution p v =
    Dynamics.tsurZemelEvolution p.r (fun y u ↦ quadCurrentCost p y u v) (waterFeedback p v)
      (fun y ↦ 2 * waterFeedback p v y) (fun y ↦ -(p.β * y ^ p.θ / (1 + waterFeedback p v y))) :=
  rfl

@[simp, grind =] lemma quadWaterEvolution_apply (p : CounterTerrorParams) (v x : ℝ) :
    quadWaterEvolution p v x = p.r * (-(2 * waterFeedback p v x /
      (p.β * x ^ p.θ / (1 + waterFeedback p v x))) + deriv (quadWaterValue p v) x) := by
  rw [quadWaterEvolution_def, Dynamics.tsurZemelEvolution_apply, div_neg, quadWaterValue_def]

/-- Section 6.2 quadratic-cost Tsur–Zemel fire steady-state value function. -/
@[expose] noncomputable def quadFireValue (p : CounterTerrorParams) (u x : ℝ) : ℝ :=
  Dynamics.tsurZemelValue p.r (fun y v ↦ quadCurrentCost p y u v) (fireFeedback p u) x

lemma quadFireValue_def (p : CounterTerrorParams) (u : ℝ) : quadFireValue p u =
    Dynamics.tsurZemelValue p.r (fun y v ↦ quadCurrentCost p y u v) (fireFeedback p u) := rfl

@[simp, grind =] lemma quadFireValue_apply (p : CounterTerrorParams) (u x : ℝ) :
    quadFireValue p u x = (p.c * x ^ 2 + u ^ 2 + fireFeedback p u x ^ 2) / p.r := rfl

/-- Section 6.2 quadratic-cost Tsur–Zemel fire evolution function. -/
@[expose] noncomputable def quadFireEvolution (p : CounterTerrorParams) (u x : ℝ) : ℝ :=
  Dynamics.tsurZemelEvolution p.r (fun y v ↦ quadCurrentCost p y u v) (fireFeedback p u)
    (fun y ↦ 2 * fireFeedback p u y)
    (fun y ↦ p.k * p.ρ * y ^ p.α - p.γ * y / (1 + fireFeedback p u y)) x

lemma quadFireEvolution_def (p : CounterTerrorParams) (u : ℝ) : quadFireEvolution p u =
    Dynamics.tsurZemelEvolution p.r (fun y v ↦ quadCurrentCost p y u v) (fireFeedback p u)
      (fun y ↦ 2 * fireFeedback p u y)
      (fun y ↦ p.k * p.ρ * y ^ p.α - p.γ * y / (1 + fireFeedback p u y)) := rfl

@[simp, grind =] lemma quadFireEvolution_apply (p : CounterTerrorParams) (u x : ℝ) :
    quadFireEvolution p u x = p.r * (2 * fireFeedback p u x /
      (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + fireFeedback p u x)) + deriv (quadFireValue p u) x) :=
  rfl

/-- Exact derivative of `waterValue p v` at `x > 0`. -/
theorem hasDerivAt_waterValue (p : CounterTerrorParams) (v : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (waterValue p v) ((p.c + 2 * waterFeedback p v x * waterFeedbackDeriv p v x) / p.r)
      x := by
  have hcx : HasDerivAt (fun y : ℝ ↦ p.c * y) p.c x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul p.c
  exact (((hcx.add ((hasDerivAt_waterFeedback p v hx).pow 2)).add_const (v ^ 2)).div_const
    p.r).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (waterValue_apply p v y).symm)
    |>.congr_deriv (by norm_num)

/-- Exact derivative of `quadWaterValue p v` at `x > 0`. -/
theorem hasDerivAt_quadWaterValue (p : CounterTerrorParams) (v : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (quadWaterValue p v)
      ((2 * p.c * x + 2 * waterFeedback p v x * waterFeedbackDeriv p v x) / p.r) x := by
  have hcx : HasDerivAt (fun y : ℝ ↦ p.c * y ^ 2) (p.c * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul p.c
  exact (((hcx.add ((hasDerivAt_waterFeedback p v hx).pow 2)).add_const (v ^ 2)).div_const
    p.r).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (quadWaterValue_apply p v y).symm)
    |>.congr_deriv (by norm_num; ring)

/-- Exact derivative of `fireValue p u` at `x > 0` strictly inside the principal branch. -/
theorem hasDerivAt_fireValue (p : CounterTerrorParams) (hk : 0 < p.k) (hρ : 0 < p.ρ)
    (hγ : 0 < p.γ) {u x : ℝ} (hu : -1 < u) (hx : 0 < x)
    (hz : -Real.exp (-1) < fireFeedbackArg p u x) :
    HasDerivAt (fireValue p u) ((p.c + 2 * fireFeedback p u x * fireFeedbackDeriv p u x) / p.r)
      x := by
  have hcx : HasDerivAt (fun y : ℝ ↦ p.c * y) p.c x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul p.c
  refine (((hcx.add_const (u ^ 2)).add
    ((hasDerivAt_fireFeedback p hk hρ hγ hu hx hz).pow 2)).div_const p.r).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv (by norm_num)
  simp only [fireValue_apply, Pi.add_apply, Pi.pow_apply]

/-- Exact derivative of `quadFireValue p u` at `x > 0` strictly inside the principal branch. -/
theorem hasDerivAt_quadFireValue (p : CounterTerrorParams) (hk : 0 < p.k) (hρ : 0 < p.ρ)
    (hγ : 0 < p.γ) {u x : ℝ} (hu : -1 < u) (hx : 0 < x)
    (hz : -Real.exp (-1) < fireFeedbackArg p u x) :
    HasDerivAt (quadFireValue p u)
      ((2 * p.c * x + 2 * fireFeedback p u x * fireFeedbackDeriv p u x) / p.r) x := by
  have hcx : HasDerivAt (fun y : ℝ ↦ p.c * y ^ 2) (p.c * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul p.c
  refine (((hcx.add_const (u ^ 2)).add
    ((hasDerivAt_fireFeedback p hk hρ hγ hu hx hz).pow 2)).div_const p.r).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv (by norm_num; ring)
  simp only [quadFireValue_apply, Pi.add_apply, Pi.pow_apply]

private lemma water_fu_ne_zero (p : CounterTerrorParams) (hβ : 0 < p.β) (v : ℝ) {x : ℝ}
    (hx : 0 < x) : -(p.β * x ^ p.θ / (1 + waterFeedback p v x)) ≠ 0 := by
  have h1u : 0 < 1 + waterFeedback p v x := by linarith [neg_one_lt_waterFeedback p v x]
  have hxθ : 0 < x ^ p.θ := Real.rpow_pos_of_pos hx p.θ
  exact neg_ne_zero.mpr (div_pos (mul_pos hβ hxθ) h1u).ne'

private lemma water_tsurZemel_eq (p : CounterTerrorParams) (hβ : 0 < p.β) (hr : p.r ≠ 0) (v : ℝ)
    {x G_x : ℝ} (hx : 0 < x) (G : ℝ → ℝ → ℝ)
    (hW : HasDerivAt (Dynamics.tsurZemelValue p.r G (waterFeedback p v))
      ((G_x + 2 * waterFeedback p v x * waterFeedbackDeriv p v x) / p.r) x) :
    Dynamics.tsurZemelEvolution p.r G (waterFeedback p v) (fun y ↦ 2 * waterFeedback p v y)
        (fun y ↦ -(p.β * y ^ p.θ / (1 + waterFeedback p v y))) x =
      G_x - (p.r - flowDerivX p x (waterFeedback p v x) v) *
        (2 * waterFeedback p v x * (1 + waterFeedback p v x) / (p.β * x ^ p.θ)) := by
  rw [Dynamics.tsurZemelEvolution_eq_add_mul_div (x_s := x)
    (G_u := fun y ↦ 2 * waterFeedback p v y)
    (f_u := fun y ↦ -(p.β * y ^ p.θ / (1 + waterFeedback p v y)))
    hr (water_fu_ne_zero p hβ v hx) (flowDerivX_add_flowDerivU_mul_waterFeedbackDeriv p hβ v hx) hW]
  have h1u : 0 < 1 + waterFeedback p v x := by linarith [neg_one_lt_waterFeedback p v x]
  have hxθ : 0 < x ^ p.θ := Real.rpow_pos_of_pos hx p.θ
  field_simp [hβ.ne', hxθ.ne', h1u.ne']; ring

private lemma water_tsurZemel_iff (p : CounterTerrorParams) (hβ : 0 < p.β) (hr : p.r ≠ 0) (v : ℝ)
    {x G_x m : ℝ} (hx : 0 < x) (G : ℝ → ℝ → ℝ)
    (hW : HasDerivAt (Dynamics.tsurZemelValue p.r G (waterFeedback p v))
      ((G_x + 2 * waterFeedback p v x * waterFeedbackDeriv p v x) / p.r) x)
    (hm : 2 * waterFeedback p v x - p.β * m * x ^ p.θ / (1 + waterFeedback p v x) = 0) :
    Dynamics.tsurZemelEvolution p.r G (waterFeedback p v) (fun y ↦ 2 * waterFeedback p v y)
        (fun y ↦ -(p.β * y ^ p.θ / (1 + waterFeedback p v y))) x = 0 ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ m * Real.exp (-p.r * s))
        (-(G_x * Real.exp (-p.r * t) +
          (m * Real.exp (-p.r * t)) * flowDerivX p x (waterFeedback p v x) v)) t := by
  have hm' : 2 * waterFeedback p v x + m * (-(p.β * x ^ p.θ / (1 + waterFeedback p v x))) = 0 :=
    (by ring : 2 * waterFeedback p v x + m * (-(p.β * x ^ p.θ / (1 + waterFeedback p v x))) =
      2 * waterFeedback p v x - p.β * m * x ^ p.θ / (1 + waterFeedback p v x)).trans hm
  refine (Dynamics.tsurZemelEvolution_eq_zero_iff_discounted_extremal (x_s := x)
    (G_u := fun y ↦ 2 * waterFeedback p v y)
    (f_u := fun y ↦ -(p.β * y ^ p.θ / (1 + waterFeedback p v y)))
    hr (water_fu_ne_zero p hβ v hx) (flowDerivX_add_flowDerivU_mul_waterFeedbackDeriv p hβ v hx)
    hW hm').trans (forall_congr' fun t ↦ ?_)
  rw [show -G_x * Real.exp (-p.r * t) - m * Real.exp (-p.r * t) *
      flowDerivX p x (waterFeedback p v x) v = -(G_x * Real.exp (-p.r * t) +
        m * Real.exp (-p.r * t) * flowDerivX p x (waterFeedback p v x) v) by ring]

private lemma fire_tsurZemel_iff (p : CounterTerrorParams) (hk : 0 < p.k) (hρ : 0 < p.ρ)
    (hγ : 0 < p.γ) (hr : p.r ≠ 0) {u x G_x m : ℝ} (hu : -1 < u) (hx : 0 < x)
    (hz : -Real.exp (-1) < fireFeedbackArg p u x) (G : ℝ → ℝ → ℝ)
    (hW : HasDerivAt (Dynamics.tsurZemelValue p.r G (fireFeedback p u))
      ((G_x + 2 * fireFeedback p u x * fireFeedbackDeriv p u x) / p.r) x)
    (hm : 2 * fireFeedback p u x +
      m * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + fireFeedback p u x)) = 0) :
    Dynamics.tsurZemelEvolution p.r G (fireFeedback p u) (fun y ↦ 2 * fireFeedback p u y)
        (fun y ↦ p.k * p.ρ * y ^ p.α - p.γ * y / (1 + fireFeedback p u y)) x = 0 ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ m * Real.exp (-p.r * s))
        (-(G_x * Real.exp (-p.r * t) +
          (m * Real.exp (-p.r * t)) * flowDerivX p x u (fireFeedback p u x))) t := by
  refine (Dynamics.tsurZemelEvolution_eq_zero_iff_discounted_extremal (x_s := x)
    (G_u := fun y ↦ 2 * fireFeedback p u y)
    (f_u := fun y ↦ p.k * p.ρ * y ^ p.α - p.γ * y / (1 + fireFeedback p u y))
    hr (flowDerivV_fireFeedback_neg p hk hρ hγ hu hx hz).ne
    (flowDerivX_add_flowDerivV_mul_fireFeedbackDeriv p hk hρ hγ hu hx hz) hW hm).trans
    (forall_congr' fun t ↦ ?_)
  rw [show -G_x * Real.exp (-p.r * t) - m * Real.exp (-p.r * t) *
      flowDerivX p x u (fireFeedback p u x) = -(G_x * Real.exp (-p.r * t) +
        m * Real.exp (-p.r * t) * flowDerivX p x u (fireFeedback p u x)) by ring]

/-- Closed-form algebraic evaluation of `waterEvolution`. -/
theorem waterEvolution_eq (p : CounterTerrorParams) (hβ : 0 < p.β) (hr : p.r ≠ 0) (v : ℝ) {x : ℝ}
    (hx : 0 < x) : waterEvolution p v x = p.c - (p.r - flowDerivX p x (waterFeedback p v x) v) *
      (2 * waterFeedback p v x * (1 + waterFeedback p v x) / (p.β * x ^ p.θ)) :=
  water_tsurZemel_eq p hβ hr v hx _ (hasDerivAt_waterValue p v hx)

/-- Discounted extremal equivalence for `waterEvolution`. -/
theorem waterEvolution_eq_zero_iff_discounted_extremal (p : CounterTerrorParams) (hβ : 0 < p.β)
    (hr : p.r ≠ 0) (v : ℝ) {x : ℝ} (hx : 0 < x) {m : ℝ}
    (hm : 2 * waterFeedback p v x - p.β * m * x ^ p.θ / (1 + waterFeedback p v x) = 0) :
    waterEvolution p v x = 0 ↔ ∀ t : ℝ, HasDerivAt (fun s ↦ m * Real.exp (-p.r * s))
      (-(p.c * Real.exp (-p.r * t) +
        (m * Real.exp (-p.r * t)) * flowDerivX p x (waterFeedback p v x) v)) t :=
  water_tsurZemel_iff p hβ hr v hx _ (hasDerivAt_waterValue p v hx) hm

/-- Closed-form algebraic evaluation of `reducedEvolution`. -/
theorem reducedEvolution_eq (p : CounterTerrorParams) (hβ : 0 < p.β) (hr : p.r ≠ 0) {x : ℝ}
    (hx : 0 < x) : reducedEvolution p x = p.c - (p.r - flowDerivX p x (waterFeedback p 0 x) 0) *
      (2 * waterFeedback p 0 x * (1 + waterFeedback p 0 x) / (p.β * x ^ p.θ)) :=
  waterEvolution_eq p hβ hr 0 hx

/-- Discounted extremal equivalence for `reducedEvolution`. -/
theorem reducedEvolution_eq_zero_iff_discounted_extremal (p : CounterTerrorParams) (hβ : 0 < p.β)
    (hr : p.r ≠ 0) {x : ℝ} (hx : 0 < x) {m : ℝ}
    (hm : 2 * waterFeedback p 0 x - p.β * m * x ^ p.θ / (1 + waterFeedback p 0 x) = 0) :
    reducedEvolution p x = 0 ↔ ∀ t : ℝ, HasDerivAt (fun s ↦ m * Real.exp (-p.r * s))
      (-(p.c * Real.exp (-p.r * t) +
        (m * Real.exp (-p.r * t)) * flowDerivX p x (waterFeedback p 0 x) 0)) t :=
  waterEvolution_eq_zero_iff_discounted_extremal p hβ hr 0 hx hm

/-- Closed-form algebraic evaluation of `quadWaterEvolution`. -/
theorem quadWaterEvolution_eq (p : CounterTerrorParams) (hβ : 0 < p.β) (hr : p.r ≠ 0) (v : ℝ)
    {x : ℝ} (hx : 0 < x) :
    quadWaterEvolution p v x = 2 * p.c * x - (p.r - flowDerivX p x (waterFeedback p v x) v) *
      (2 * waterFeedback p v x * (1 + waterFeedback p v x) / (p.β * x ^ p.θ)) :=
  water_tsurZemel_eq p hβ hr v hx _ (hasDerivAt_quadWaterValue p v hx)

/-- Discounted extremal equivalence for `quadWaterEvolution`. -/
theorem quadWaterEvolution_eq_zero_iff_discounted_extremal (p : CounterTerrorParams)
    (hβ : 0 < p.β) (hr : p.r ≠ 0) (v : ℝ) {x : ℝ} (hx : 0 < x) {m : ℝ}
    (hm : 2 * waterFeedback p v x - p.β * m * x ^ p.θ / (1 + waterFeedback p v x) = 0) :
    quadWaterEvolution p v x = 0 ↔ ∀ t : ℝ, HasDerivAt (fun s ↦ m * Real.exp (-p.r * s))
      (-(2 * p.c * x * Real.exp (-p.r * t) +
        (m * Real.exp (-p.r * t)) * flowDerivX p x (waterFeedback p v x) v)) t :=
  water_tsurZemel_iff p hβ hr v hx _ (hasDerivAt_quadWaterValue p v hx) hm

/-- Closed-form algebraic evaluation of `fireEvolution` strictly inside the principal branch. -/
theorem fireEvolution_eq (p : CounterTerrorParams) (hk : 0 < p.k) (hρ : 0 < p.ρ) (hγ : 0 < p.γ)
    (hr : p.r ≠ 0) {u x : ℝ} (hu : -1 < u) (hx : 0 < x)
    (hz : -Real.exp (-1) < fireFeedbackArg p u x) :
    fireEvolution p u x = p.c + (p.r - flowDerivX p x u (fireFeedback p u x)) *
      (2 * fireFeedback p u x / (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + fireFeedback p u x))) :=
  Dynamics.tsurZemelEvolution_eq_add_mul_div (x_s := x) (G_u := fun y ↦ 2 * fireFeedback p u y)
    (f_u := fun y ↦ p.k * p.ρ * y ^ p.α - p.γ * y / (1 + fireFeedback p u y)) hr
    (flowDerivV_fireFeedback_neg p hk hρ hγ hu hx hz).ne
    (flowDerivX_add_flowDerivV_mul_fireFeedbackDeriv p hk hρ hγ hu hx hz)
    (hasDerivAt_fireValue p hk hρ hγ hu hx hz)

/-- Discounted extremal equivalence for `fireEvolution` strictly inside the principal branch. -/
theorem fireEvolution_eq_zero_iff_discounted_extremal (p : CounterTerrorParams) (hk : 0 < p.k)
    (hρ : 0 < p.ρ) (hγ : 0 < p.γ) (hr : p.r ≠ 0) {u x : ℝ} (hu : -1 < u) (hx : 0 < x)
    (hz : -Real.exp (-1) < fireFeedbackArg p u x) {m : ℝ}
    (hm : 2 * fireFeedback p u x +
      m * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + fireFeedback p u x)) = 0) :
    fireEvolution p u x = 0 ↔ ∀ t : ℝ, HasDerivAt (fun s ↦ m * Real.exp (-p.r * s))
      (-(p.c * Real.exp (-p.r * t) +
        (m * Real.exp (-p.r * t)) * flowDerivX p x u (fireFeedback p u x))) t :=
  fire_tsurZemel_iff p hk hρ hγ hr hu hx hz _ (hasDerivAt_fireValue p hk hρ hγ hu hx hz) hm

/-- Closed-form algebraic evaluation of `quadFireEvolution` strictly inside the principal branch. -/
theorem quadFireEvolution_eq (p : CounterTerrorParams) (hk : 0 < p.k) (hρ : 0 < p.ρ)
    (hγ : 0 < p.γ) (hr : p.r ≠ 0) {u x : ℝ} (hu : -1 < u) (hx : 0 < x)
    (hz : -Real.exp (-1) < fireFeedbackArg p u x) :
    quadFireEvolution p u x = 2 * p.c * x + (p.r - flowDerivX p x u (fireFeedback p u x)) *
      (2 * fireFeedback p u x / (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + fireFeedback p u x))) :=
  Dynamics.tsurZemelEvolution_eq_add_mul_div (x_s := x) (G_u := fun y ↦ 2 * fireFeedback p u y)
    (f_u := fun y ↦ p.k * p.ρ * y ^ p.α - p.γ * y / (1 + fireFeedback p u y)) hr
    (flowDerivV_fireFeedback_neg p hk hρ hγ hu hx hz).ne
    (flowDerivX_add_flowDerivV_mul_fireFeedbackDeriv p hk hρ hγ hu hx hz)
    (hasDerivAt_quadFireValue p hk hρ hγ hu hx hz)

/-- Discounted extremal equivalence for `quadFireEvolution` strictly inside the principal branch. -/
theorem quadFireEvolution_eq_zero_iff_discounted_extremal (p : CounterTerrorParams)
    (hk : 0 < p.k) (hρ : 0 < p.ρ) (hγ : 0 < p.γ) (hr : p.r ≠ 0) {u x : ℝ} (hu : -1 < u)
    (hx : 0 < x) (hz : -Real.exp (-1) < fireFeedbackArg p u x) {m : ℝ}
    (hm : 2 * fireFeedback p u x +
      m * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + fireFeedback p u x)) = 0) :
    quadFireEvolution p u x = 0 ↔ ∀ t : ℝ, HasDerivAt (fun s ↦ m * Real.exp (-p.r * s))
      (-(2 * p.c * x * Real.exp (-p.r * t) +
        (m * Real.exp (-p.r * t)) * flowDerivX p x u (fireFeedback p u x))) t :=
  fire_tsurZemel_iff p hk hρ hγ hr hu hx hz _ (hasDerivAt_quadFireValue p hk hρ hγ hu hx hz) hm

private lemma steadyState_core (p : CounterTerrorParams) (hp : p.Admissible) (hρ : 0 < p.ρ)
    {x u v m : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (hv : 0 < v) (hm : 0 < m)
    (hu_opt : u = optWater p 0 x m) (hv_opt : v = optFire p 0 x m) (hflow : flow p x u v = 0) :
    1 + v < fireBranchThreshold p x ∧ u = waterFeedback p v x ∧ v = fireFeedback p u x ∧
      -Real.exp (-1) < fireFeedbackArg p u x ∧ 2 * u - p.β * m * x ^ p.θ / (1 + u) = 0 ∧
      2 * v + m * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v)) = 0 ∧
      (∀ t : ℝ, optWater p t x (m * Real.exp (-p.r * t)) = u ∧
        optFirePos p t x (m * Real.exp (-p.r * t)) = v) ∧
      (∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ x) (flow p x u v) t) ∧
      Tendsto (fun t ↦ m * Real.exp (-p.r * t)) atTop (𝓝 0) := by
  obtain ⟨_, _, hk, _, _, _, hβ, _, hγ, _, hr⟩ := (CounterTerrorParams.admissible_iff p).mp hp
  have hu_gt : -1 < u := by linarith
  have hv_gt : -1 < v := by linarith
  have hstat_u : 2 * u - p.β * m * x ^ p.θ / (1 + u) = 0 := by
    simpa only [mul_zero, neg_zero, Real.exp_zero, mul_one] using
      (hasDerivAt_linearHamiltonian_u_eq_zero_iff p 0 hβ.le hm.le hx hu_gt).mpr hu_opt
  have hstat_v : 2 * v + m * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v)) = 0 := by
    simpa only [mul_zero, neg_zero, Real.exp_zero, mul_one] using
      (hasDerivAt_linearHamiltonian_v_eq_zero_iff p 0 hγ hm hx hv_gt).mpr hv_opt
  have hlt : p.k * p.ρ * x ^ p.α < p.γ * x / (1 + v) := by
    have hm_neg : m * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v)) < 0 := by linarith
    linarith [neg_of_mul_neg_right hm_neg hm.le]
  have hbranch : 1 + v < fireBranchThreshold p x := by
    have hmul := (lt_div_iff₀ (by linarith : 0 < 1 + v)).mp hlt
    have hx_eq : x ^ (1 - p.α) * x ^ p.α = x := by
      simpa only [Real.rpow_one] using rpow_mul_rpow_eq hx (sub_add_cancel 1 p.α)
    rw [fireBranchThreshold_apply, lt_div_iff₀ (mul_pos hk hρ)]
    have hmul' : (1 + v) * (p.k * p.ρ) * x ^ p.α < (p.γ * x ^ (1 - p.α)) * x ^ p.α := by
      rw [mul_assoc p.γ, hx_eq]; linarith
    exact (mul_lt_mul_iff_left₀ (Real.rpow_pos_of_pos hx p.α)).mp hmul'
  have hu_fb := (flow_eq_zero_iff_eq_waterFeedback p hβ hx hu_gt v).mp hflow
  have hz_ge := fireFeedbackArg_ge_neg_exp_neg_one_of_flow_eq_zero p hk hρ hγ hu_gt hv_gt hx hflow
  have hv_fb := (flow_eq_zero_iff_eq_fireFeedback p hk hρ hγ hu_gt hv_gt hx hz_ge hbranch.le).mp
    hflow
  have hz_gt : -Real.exp (-1) < fireFeedbackArg p u x := by
    refine lt_of_le_of_ne hz_ge fun heq ↦ ?_
    have hW : Real.lambertW (fireFeedbackArg p u x) = -1 := by
      rw [← heq, Real.lambertW_neg_exp_neg_one]
    have hfb_eq : 1 + fireFeedback p u x = fireBranchThreshold p x := by
      rw [fireFeedback_apply, fireBranchThreshold_apply, hW]; ring
    linarith [hv_fb]
  have hopt_t : ∀ t : ℝ, optWater p t x (m * Real.exp (-p.r * t)) = u ∧
      optFirePos p t x (m * Real.exp (-p.r * t)) = v := fun t ↦ by
    have hexp : Real.exp (-p.r * t) * Real.exp (p.r * t) = 1 := by
      rw [← Real.exp_add, show -p.r * t + p.r * t = 0 by ring, Real.exp_zero]
    have hu_t : optWater p t x (m * Real.exp (-p.r * t)) = optWater p 0 x m := by
      simp only [optWater_apply, mul_zero, Real.exp_zero, mul_one]
      rw [show 2 * p.β * (m * Real.exp (-p.r * t)) * Real.exp (p.r * t) * x ^ p.θ + 1 =
        2 * p.β * m * x ^ p.θ + 1 by linear_combination 2 * p.β * m * x ^ p.θ * hexp]
    have hv_t : optFire p t x (m * Real.exp (-p.r * t)) = optFire p 0 x m := by
      simp only [optFire_apply, mul_zero, Real.exp_zero, mul_one]
      rw [show p.k * (m * Real.exp (-p.r * t)) * p.ρ * Real.exp (p.r * t) * x ^ p.α =
          p.k * m * p.ρ * x ^ p.α by linear_combination p.k * m * p.ρ * x ^ p.α * hexp,
        show 8 * p.γ * (m * Real.exp (-p.r * t)) * x * Real.exp (p.r * t) =
          8 * p.γ * m * x by linear_combination 8 * p.γ * m * x * hexp]
    exact ⟨hu_t.trans hu_opt.symm, by rw [optFirePos_apply, hv_t, ← hv_opt, max_eq_right hv.le]⟩
  have hode_x : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ x) (flow p x u v) t := fun t ↦ by
    rw [hflow]; exact hasDerivAt_const t x
  have htend : Tendsto (fun t ↦ m * Real.exp (-p.r * t)) atTop (𝓝 0) := by
    have h0 := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))
    simpa only [Function.comp_def, id_eq, mul_zero] using tendsto_const_nhds.mul h0
  exact ⟨hbranch, hu_fb, hv_fb, hz_gt, hstat_u, hstat_v, hopt_t, hode_x, htend⟩

private lemma isInfiniteHorizon_const_process (p : CounterTerrorParams)
    (L : ℝ → ℝ → (ℝ × ℝ) → ℝ) {x u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hflow : flow p x u v = 0)
    (hL : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable (fun t ↦ L t x (u, v)) volume 0 T) :
    Dynamics.IsInfiniteHorizonProcess (vecFlow p) L controlSet 0 x
      (fun _ ↦ x) (fun _ ↦ (u, v)) := by
  rw [Dynamics.isInfiniteHorizonProcess_iff]; intro T hT
  rw [Dynamics.isPiecewiseAdmissibleProcess_iff]
  refine ⟨rfl, continuousOn_const, fun _ _ ↦ ⟨hu, hv⟩, ?_, hL T hT, ∅, fun t _ ↦ ?_⟩
  · simp only [vecFlow_apply]; exact continuous_const.intervalIntegrable 0 T
  · simp only [vecFlow_apply, hflow]; exact hasDerivAt_const t x

private lemma steadyState_adjoint_const {r m cVal fx : ℝ} (hc : cVal = m * (r - fx)) (t : ℝ) :
    HasDerivAt (fun s ↦ m * Real.exp (-r * s))
      (-(cVal * Real.exp (-r * t) + (m * Real.exp (-r * t)) * fx)) t := by
  have hlin : HasDerivAt (fun s ↦ -r * s) (-r) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-r)
  exact (hlin.exp.const_mul m).congr_deriv (by rw [hc]; ring)

/-- **Simultaneous two-control steady-state characterization for `linearCost`.** If `(x, u, v, m)`
(`x, v, m > 0`, `u ≥ 0`) satisfies interior optimality at `(0, x, m)`, `flow p x u v = 0`, and
`c = m * (r - f_x)`, then `1 + v < fireBranchThreshold p x`, `u = R₁(x)`, `v = R₂(x)`,
`waterEvolution p v x = 0`, `fireEvolution p u x = 0`, and
`(fun _ ↦ x, fun _ ↦ (u, v), fun t ↦ m * exp (-r * t))` solves the state ODE, adjoint ODE,
Hamiltonian minimization, and `λ(t) → 0`. -/
theorem steadyState_characterization_linear (p : CounterTerrorParams) (hp : p.Admissible)
    (hρ : 0 < p.ρ) {x u v m : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (hv : 0 < v) (hm : 0 < m)
    (hu_opt : u = optWater p 0 x m) (hv_opt : v = optFire p 0 x m) (hflow : flow p x u v = 0)
    (hc_eq : p.c = m * (p.r - flowDerivX p x u v)) :
    1 + v < fireBranchThreshold p x ∧ u = waterFeedback p v x ∧ v = fireFeedback p u x ∧
      waterEvolution p v x = 0 ∧ fireEvolution p u x = 0 ∧
      Dynamics.IsInfiniteHorizonProcess (vecFlow p) (linearCost p) controlSet 0 x
        (fun _ ↦ x) (fun _ ↦ (u, v)) ∧
      (∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ x) (flow p x u v) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ m * Real.exp (-p.r * s))
        (-(p.c * Real.exp (-p.r * t) + (m * Real.exp (-p.r * t)) * flowDerivX p x u v)) t) ∧
      (∀ t : ℝ, IsMinOn (fun uv : ℝ × ℝ ↦
        linearHamiltonian p t x uv.1 uv.2 (m * Real.exp (-p.r * t))) controlSet (u, v)) ∧
      Tendsto (fun t ↦ m * Real.exp (-p.r * t)) atTop (𝓝 0) := by
  obtain ⟨_, _, hk, _, _, _, hβ, _, hγ, _, hr⟩ := (CounterTerrorParams.admissible_iff p).mp hp
  obtain ⟨hbranch, hu_fb, hv_fb, hz_gt, hstat_u, hstat_v, hopt_t, hode_x, htend⟩ :=
    steadyState_core p hp hρ hx hu hv hm hu_opt hv_opt hflow
  have hadj := steadyState_adjoint_const hc_eq
  have hL1 : waterEvolution p v x = 0 :=
    (waterEvolution_eq_zero_iff_discounted_extremal p hβ hr.ne' v hx (by rwa [← hu_fb])).mpr
      (by simpa only [← hu_fb] using hadj)
  have hL2 : fireEvolution p u x = 0 :=
    (fireEvolution_eq_zero_iff_discounted_extremal p hk hρ hγ hr.ne'
      (by linarith : -1 < u) hx hz_gt (by rwa [← hv_fb])).mpr (by simpa only [← hv_fb] using hadj)
  have hadm := isInfiniteHorizon_const_process p (linearCost p) hu hv.le hflow fun T _ ↦ by
    simp only [linearCost_apply]; exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 T
  have hmin : ∀ t : ℝ, IsMinOn (fun uv : ℝ × ℝ ↦
      linearHamiltonian p t x uv.1 uv.2 (m * Real.exp (-p.r * t))) controlSet (u, v) := fun t ↦ by
    have h0 := (isMinOn_linearHamiltonian_controlSet p t hβ.le hγ hρ.le hk.le
      (mul_nonneg hm.le (Real.exp_pos (-p.r * t)).le) hx).2
    rwa [(hopt_t t).1, (hopt_t t).2] at h0
  exact ⟨hbranch, hu_fb, hv_fb, hL1, hL2, hadm, hode_x, hadj, hmin, htend⟩

/-- **Simultaneous two-control steady-state characterization for Section 6.2 `quadCost`.** Under
`2 * c * x = m * (r - f_x)`, the same feedback identifications, vanishing quadratic evolutions,
infinite-horizon admissibility, adjoint ODE, `quadHamiltonian` minimization, and `λ(t) → 0` hold. -/
theorem steadyState_characterization_quad (p : CounterTerrorParams) (hp : p.Admissible)
    (hρ : 0 < p.ρ) {x u v m : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (hv : 0 < v) (hm : 0 < m)
    (hu_opt : u = optWater p 0 x m) (hv_opt : v = optFire p 0 x m) (hflow : flow p x u v = 0)
    (hc_eq : 2 * p.c * x = m * (p.r - flowDerivX p x u v)) :
    1 + v < fireBranchThreshold p x ∧ u = waterFeedback p v x ∧ v = fireFeedback p u x ∧
      quadWaterEvolution p v x = 0 ∧ quadFireEvolution p u x = 0 ∧
      Dynamics.IsInfiniteHorizonProcess (vecFlow p) (quadCost p) controlSet 0 x
        (fun _ ↦ x) (fun _ ↦ (u, v)) ∧
      (∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ x) (flow p x u v) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ m * Real.exp (-p.r * s))
        (-(2 * p.c * x * Real.exp (-p.r * t) +
          (m * Real.exp (-p.r * t)) * flowDerivX p x u v)) t) ∧
      (∀ t : ℝ, IsMinOn (fun uv : ℝ × ℝ ↦
        quadHamiltonian p t x uv.1 uv.2 (m * Real.exp (-p.r * t))) controlSet (u, v)) ∧
      Tendsto (fun t ↦ m * Real.exp (-p.r * t)) atTop (𝓝 0) := by
  obtain ⟨_, _, hk, _, _, _, hβ, _, hγ, _, hr⟩ := (CounterTerrorParams.admissible_iff p).mp hp
  obtain ⟨hbranch, hu_fb, hv_fb, hz_gt, hstat_u, hstat_v, hopt_t, hode_x, htend⟩ :=
    steadyState_core p hp hρ hx hu hv hm hu_opt hv_opt hflow
  have hadj := steadyState_adjoint_const hc_eq
  have hL1 : quadWaterEvolution p v x = 0 :=
    (quadWaterEvolution_eq_zero_iff_discounted_extremal p hβ hr.ne' v hx
      (by rwa [← hu_fb])).mpr (by simpa only [← hu_fb] using hadj)
  have hL2 : quadFireEvolution p u x = 0 :=
    (quadFireEvolution_eq_zero_iff_discounted_extremal p hk hρ hγ hr.ne'
      (by linarith : -1 < u) hx hz_gt (by rwa [← hv_fb])).mpr (by simpa only [← hv_fb] using hadj)
  have hadm := isInfiniteHorizon_const_process p (quadCost p) hu hv.le hflow fun T _ ↦ by
    simp only [quadCost_apply]; exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 T
  have hmin : ∀ t : ℝ, IsMinOn (fun uv : ℝ × ℝ ↦
      quadHamiltonian p t x uv.1 uv.2 (m * Real.exp (-p.r * t))) controlSet (u, v) := fun t ↦ by
    have h0 := (isMinOn_quadHamiltonian_controlSet p t hβ.le hγ hρ.le hk.le
      (mul_nonneg hm.le (Real.exp_pos (-p.r * t)).le) hx).2
    rwa [(hopt_t t).1, (hopt_t t).2] at h0
  exact ⟨hbranch, hu_fb, hv_fb, hL1, hL2, hadm, hode_x, hadj, hmin, htend⟩

end TsurZemelCounterTerror

/-! ### Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- Explicit `StrictAdmissible` parameter witness for the reduced (`v ≡ 0`) linear-cost Theorem 1
and Tsur–Zemel steady-state characterization (`x* ≡ 1`, `u* ≡ 1`, `λ(t) = 4 e^{-t}`). -/
@[expose] noncomputable def reducedNonVacuityParams : CounterTerrorParams where
  τ := Real.log 2; ρ := 1; k := 1; α := 1 / 2; μ := 1; β := 1; θ := 0; γ := 2; c := 6; r := 1

private lemma reducedNonVacuityParams_with_c_strictAdmissible {cVal : ℝ} (hc : 0 < cVal) :
    ({ reducedNonVacuityParams with c := cVal } : CounterTerrorParams).StrictAdmissible := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  simp only [CounterTerrorParams.strictAdmissible_iff, CounterTerrorParams.admissible_iff,
    reducedNonVacuityParams]
  exact ⟨⟨hlog, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hc, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Verification that `reducedNonVacuityParams` satisfies `CounterTerrorParams.StrictAdmissible`. -/
theorem reducedNonVacuityParams_strictAdmissible : reducedNonVacuityParams.StrictAdmissible :=
  reducedNonVacuityParams_with_c_strictAdmissible (by norm_num)

/-- Explicit `StrictAdmissible` parameter witness for the reduced (`v ≡ 0`) Section 6.2
quadratic-cost Theorem 1 (`c := 3`). -/
@[expose] noncomputable def reducedQuadNonVacuityParams : CounterTerrorParams :=
  { reducedNonVacuityParams with c := 3 }

/-- Verification that `reducedQuadNonVacuityParams` satisfies
`CounterTerrorParams.StrictAdmissible`. -/
theorem reducedQuadNonVacuityParams_strictAdmissible :
    reducedQuadNonVacuityParams.StrictAdmissible :=
  reducedNonVacuityParams_with_c_strictAdmissible (by norm_num)

private lemma reduced_flow_eq (p : CounterTerrorParams) (hτ : p.τ = Real.log 2) (hρ : p.ρ = 1)
    (hk : p.k = 1) (hμ : p.μ = 1) (hβ : p.β = 1) : flow p 1 1 0 = 0 := by
  rw [flow_apply, hτ, hρ, hk, hμ, hβ]
  simp only [Real.one_rpow, mul_zero, add_zero, mul_one, Real.log_one, sub_zero]; norm_num

private lemma reduced_feedback_eq (p : CounterTerrorParams) (hτ : p.τ = Real.log 2) (hρ : p.ρ = 1)
    (hk : p.k = 1) (hμ : p.μ = 1) (hβ : p.β = 1) : waterFeedback p 0 1 = 1 := by
  rw [waterFeedback_apply, waterFeedbackArg_apply, hτ, hρ, hk, hμ, hβ]
  simp only [Real.one_rpow, mul_zero, add_zero, mul_one, Real.log_one, sub_zero, div_one]
  rw [show (1 : ℝ) * (Real.log 2 + 1 - 1) = Real.log 2 by ring, Real.exp_log (by norm_num)]
  norm_num

private lemma reduced_flowDerivX_eq (p : CounterTerrorParams) (hρ : p.ρ = 1) (hk : p.k = 1)
    (hα : p.α = 1 / 2) (hμ : p.μ = 1) (hθ : p.θ = 0) : flowDerivX p 1 1 0 = -(1 / 2 : ℝ) := by
  rw [flowDerivX_apply, hρ, hk, hα, hμ, hθ]
  simp only [Real.one_rpow, mul_zero, add_zero, mul_one, Real.log_one, sub_zero]; norm_num

private lemma reduced_optWater_eq (p : CounterTerrorParams) (hβ : p.β = 1) (hr : p.r = 1) (t : ℝ) :
    optWater p t 1 (4 * Real.exp (-t)) = 1 := by
  rw [optWater_apply, hβ, hr]; simp only [Real.one_rpow, one_mul, mul_one]
  have hexp : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [show 2 * (4 * Real.exp (-t)) * Real.exp t + 1 = 9 by linear_combination 8 * hexp,
    show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

private lemma reduced_tendsto_zero (p : CounterTerrorParams) (hfx : flowDerivX p 1 1 0 = -(1 / 2)) :
    Tendsto (fun t ↦ (4 * Real.exp (-t)) *
      Real.exp (∫ s in (0 : ℝ)..t, flowDerivX p ((fun _ ↦ 1) s) ((fun _ ↦ 1) s) 0))
      atTop (𝓝 0) := by
  have heq : (fun t ↦ (4 * Real.exp (-t)) *
      Real.exp (∫ s in (0 : ℝ)..t, flowDerivX p ((fun _ ↦ 1) s) ((fun _ ↦ 1) s) 0)) =
      fun t ↦ 4 * Real.exp (-(3 / 2 : ℝ) * t) := by
    ext t; dsimp only
    rw [hfx, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [heq]
  have h0 := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(3 / 2 : ℝ) < 0))
  simpa only [Function.comp_def, id_eq, mul_zero] using tendsto_const_nhds.mul h0

private lemma reduced_hmin_linear (p : CounterTerrorParams) (hp : p.Admissible)
    (hβ1 : p.β = 1) (hr1 : p.r = 1) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    linearHamiltonian p t 1 1 0 (4 * Real.exp (-t)) ≤
      linearHamiltonian p t 1 u 0 (4 * Real.exp (-t)) := by
  obtain ⟨_, hρ, hk, _, _, _, hβ, _, hγ, _, _⟩ := (CounterTerrorParams.admissible_iff p).mp hp
  have h0 := (isMinOn_linearHamiltonian_controlSet p t hβ.le hγ hρ hk.le
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.exp_pos (-t)).le) zero_lt_one).2
  have hmem : (u, optFirePos p t 1 (4 * Real.exp (-t))) ∈ controlSet :=
    mem_controlSet_iff.mpr ⟨hu, optFirePos_nonneg p t 1 (4 * Real.exp (-t))⟩
  have hle := h0 hmem
  change linearHamiltonian p t 1 (optWater p t 1 (4 * Real.exp (-t)))
      (optFirePos p t 1 (4 * Real.exp (-t))) (4 * Real.exp (-t)) ≤
    linearHamiltonian p t 1 u (optFirePos p t 1 (4 * Real.exp (-t))) (4 * Real.exp (-t)) at hle
  rw [reduced_optWater_eq p hβ1 hr1 t] at hle
  have hsep : linearHamiltonian p t 1 u 0 (4 * Real.exp (-t)) -
      linearHamiltonian p t 1 1 0 (4 * Real.exp (-t)) =
      linearHamiltonian p t 1 u (optFirePos p t 1 (4 * Real.exp (-t))) (4 * Real.exp (-t)) -
        linearHamiltonian p t 1 1 (optFirePos p t 1 (4 * Real.exp (-t))) (4 * Real.exp (-t)) := by
    simp only [linearHamiltonian_apply, flow_apply]; ring
  linarith

/-- **Intended-domain joint non-vacuity witness for `counterTerror_reduced_theorem1`.** On
`reducedNonVacuityParams` (`StrictAdmissible`), `(x* ≡ 1, u* ≡ 1, λ(t) = 4 e^{-t})` satisfies
the steady-state ODE (`flow = 0`), `reducedEvolution = 0`, and every hypothesis of
`counterTerror_reduced_theorem1`, yielding `0 < lam 0` and `coordFunctional = lam 0`. -/
theorem reducedNonVacuity_witness :
    let p := reducedNonVacuityParams; let x_star : ℝ → ℝ := fun _ ↦ 1
    let u_star : ℝ → ℝ := fun _ ↦ 1; let lam : ℝ → ℝ := fun t ↦ 4 * Real.exp (-t)
    let F_lam : ℝ → Finset ℝ := fun _ ↦ ∅
    let F_x : ℝ → ℝ := fun s ↦ p.c * Real.exp (-p.r * s)
    let F_u : ℝ → ℝ := fun s ↦ 2 * u_star s * Real.exp (-p.r * s)
    let f_x : ℝ → ℝ := fun s ↦ flowDerivX p (x_star s) (u_star s) 0
    let f_u : ℝ → ℝ := fun s ↦ -(p.β * (x_star s) ^ p.θ / (1 + u_star s))
    p.StrictAdmissible ∧ flow p 1 1 0 = 0 ∧
      (∀ t : ℝ, HasDerivAt x_star (flow p (x_star t) (u_star t) 0) t) ∧
      reducedEvolution p 1 = 0 ∧ ContinuousOn x_star (Ici 0) ∧ ContinuousOn u_star (Ici 0) ∧
      ContinuousOn lam (Ici 0) ∧ (∀ t ≥ 0, 0 < x_star t) ∧ (∀ t ≥ 0, 0 ≤ u_star t) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ t ∈ Ioo 0 T \ (F_lam T : Set ℝ),
        HasDerivAt lam (-(p.c * Real.exp (-p.r * t) +
          lam t * flowDerivX p (x_star t) (u_star t) 0)) t) ∧
      (∀ t ≥ 0, ∀ u ≥ 0, linearHamiltonian p t (x_star t) (u_star t) 0 (lam t) ≤
        linearHamiltonian p t (x_star t) u 0 (lam t)) ∧
      Tendsto (fun t ↦
        lam t * Real.exp (∫ s in (0 : ℝ)..t, flowDerivX p (x_star s) (u_star s) 0))
        atTop (𝓝 0) ∧
      0 < lam 0 ∧ ∀ t ≥ 0, Dynamics.coordFunctional F_x F_u f_x f_u t = lam 0 := by
  dsimp only
  let p := reducedNonVacuityParams; let x_star : ℝ → ℝ := fun _ ↦ 1
  let u_star : ℝ → ℝ := fun _ ↦ 1; let lam : ℝ → ℝ := fun t ↦ 4 * Real.exp (-t)
  let F_lam : ℝ → Finset ℝ := fun _ ↦ ∅
  have hadm := reducedNonVacuityParams_strictAdmissible; have hp_adm := hadm.admissible
  have hflow0 := reduced_flow_eq p rfl rfl rfl rfl rfl
  have hfb := reduced_feedback_eq p rfl rfl rfl rfl rfl
  have hfx := reduced_flowDerivX_eq p rfl rfl rfl rfl rfl
  have hode_x : ∀ t : ℝ, HasDerivAt x_star (flow p (x_star t) (u_star t) 0) t := fun t ↦ by
    dsimp only [x_star, u_star]; rw [hflow0]; exact hasDerivAt_const t 1
  have hL0 : reducedEvolution p 1 = 0 := by
    rw [reducedEvolution_eq p (by norm_num [p, reducedNonVacuityParams]) one_ne_zero zero_lt_one,
      hfb, hfx]
    simp only [p, reducedNonVacuityParams, Real.one_rpow, mul_one]; norm_num
  have hlam_cont : ContinuousOn lam (Ici 0) :=
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
  have hlam_deriv : ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Ioo 0 T \ (F_lam T : Set ℝ),
      HasDerivAt lam (-(p.c * Real.exp (-p.r * t) +
        lam t * flowDerivX p (x_star t) (u_star t) 0)) t := fun T _ t _ ↦ by
    refine (((hasDerivAt_neg' t).exp).const_mul (4 : ℝ)).congr_deriv ?_
    dsimp only [lam, x_star, u_star]; rw [hfx]
    simp only [p, reducedNonVacuityParams, neg_one_mul]; ring
  have hmin : ∀ t ≥ 0, ∀ u ≥ 0, linearHamiltonian p t (x_star t) (u_star t) 0 (lam t) ≤
      linearHamiltonian p t (x_star t) u 0 (lam t) := fun t _ u hu ↦
    reduced_hmin_linear p hp_adm rfl rfl t hu
  have htend := reduced_tendsto_zero p hfx
  have hthm1 := counterTerror_reduced_theorem1 p hp_adm continuousOn_const (B_u := fun _ ↦ ∅)
    (fun _ _ ↦ ⟨fun _ _ ↦ continuousAt_const, ⟨1, fun _ _ ↦ le_rfl⟩⟩)
    hlam_cont (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_le_one) hlam_deriv hmin htend
  refine ⟨hadm, hflow0, hode_x, hL0, continuousOn_const, continuousOn_const, hlam_cont,
    fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_le_one, hlam_deriv, hmin, htend, hthm1.1,
    fun t ht ↦ (hthm1.2 t ht).1 (by norm_num [u_star])⟩

/-- **Intended-domain joint non-vacuity witness for `counterTerror_reduced_quad_theorem1`.** On
`reducedQuadNonVacuityParams` (`c := 3`, `StrictAdmissible`), `(x* ≡ 1, u* ≡ 1, λ(t) = 4 e^{-t})`
satisfies the steady-state ODE (`flow = 0`), `quadWaterEvolution p 0 1 = 0`, and every hypothesis of
`counterTerror_reduced_quad_theorem1`, yielding `0 < lam 0` and `coordFunctional = lam 0`. -/
theorem reducedQuadNonVacuity_witness :
    let p := reducedQuadNonVacuityParams; let x_star : ℝ → ℝ := fun _ ↦ 1
    let u_star : ℝ → ℝ := fun _ ↦ 1; let lam : ℝ → ℝ := fun t ↦ 4 * Real.exp (-t)
    let F_lam : ℝ → Finset ℝ := fun _ ↦ ∅
    let F_x : ℝ → ℝ := fun s ↦ 2 * p.c * x_star s * Real.exp (-p.r * s)
    let F_u : ℝ → ℝ := fun s ↦ 2 * u_star s * Real.exp (-p.r * s)
    let f_x : ℝ → ℝ := fun s ↦ flowDerivX p (x_star s) (u_star s) 0
    let f_u : ℝ → ℝ := fun s ↦ -(p.β * (x_star s) ^ p.θ / (1 + u_star s))
    p.StrictAdmissible ∧ flow p 1 1 0 = 0 ∧
      (∀ t : ℝ, HasDerivAt x_star (flow p (x_star t) (u_star t) 0) t) ∧
      quadWaterEvolution p 0 1 = 0 ∧ ContinuousOn x_star (Ici 0) ∧ ContinuousOn u_star (Ici 0) ∧
      ContinuousOn lam (Ici 0) ∧ (∀ t ≥ 0, 0 < x_star t) ∧ (∀ t ≥ 0, 0 ≤ u_star t) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ t ∈ Ioo 0 T \ (F_lam T : Set ℝ),
        HasDerivAt lam (-(2 * p.c * x_star t * Real.exp (-p.r * t) +
          lam t * flowDerivX p (x_star t) (u_star t) 0)) t) ∧
      (∀ t ≥ 0, ∀ u ≥ 0, quadHamiltonian p t (x_star t) (u_star t) 0 (lam t) ≤
        quadHamiltonian p t (x_star t) u 0 (lam t)) ∧
      Tendsto (fun t ↦
        lam t * Real.exp (∫ s in (0 : ℝ)..t, flowDerivX p (x_star s) (u_star s) 0))
        atTop (𝓝 0) ∧
      0 < lam 0 ∧ ∀ t ≥ 0, Dynamics.coordFunctional F_x F_u f_x f_u t = lam 0 := by
  dsimp only
  let p := reducedQuadNonVacuityParams; let x_star : ℝ → ℝ := fun _ ↦ 1
  let u_star : ℝ → ℝ := fun _ ↦ 1; let lam : ℝ → ℝ := fun t ↦ 4 * Real.exp (-t)
  let F_lam : ℝ → Finset ℝ := fun _ ↦ ∅
  have hadm := reducedQuadNonVacuityParams_strictAdmissible; have hp_adm := hadm.admissible
  have hflow0 := reduced_flow_eq p rfl rfl rfl rfl rfl
  have hfb := reduced_feedback_eq p rfl rfl rfl rfl rfl
  have hfx := reduced_flowDerivX_eq p rfl rfl rfl rfl rfl
  have hode_x : ∀ t : ℝ, HasDerivAt x_star (flow p (x_star t) (u_star t) 0) t := fun t ↦ by
    dsimp only [x_star, u_star]; rw [hflow0]; exact hasDerivAt_const t 1
  have hL0 : quadWaterEvolution p 0 1 = 0 := by
    rw [quadWaterEvolution_eq p (by norm_num [p, reducedQuadNonVacuityParams,
      reducedNonVacuityParams]) one_ne_zero 0 zero_lt_one, hfb, hfx]
    simp only [p, reducedQuadNonVacuityParams, reducedNonVacuityParams, Real.one_rpow, mul_one]
    norm_num
  have hlam_cont : ContinuousOn lam (Ici 0) :=
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
  have hlam_deriv : ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Ioo 0 T \ (F_lam T : Set ℝ),
      HasDerivAt lam (-(2 * p.c * x_star t * Real.exp (-p.r * t) +
        lam t * flowDerivX p (x_star t) (u_star t) 0)) t := fun T _ t _ ↦ by
    refine (((hasDerivAt_neg' t).exp).const_mul (4 : ℝ)).congr_deriv ?_
    dsimp only [lam, x_star, u_star]; rw [hfx]
    simp only [p, reducedQuadNonVacuityParams, reducedNonVacuityParams, neg_one_mul]; ring
  have hmin : ∀ t ≥ 0, ∀ u ≥ 0, quadHamiltonian p t (x_star t) (u_star t) 0 (lam t) ≤
      quadHamiltonian p t (x_star t) u 0 (lam t) := fun t _ u hu ↦ by
    have h1 := reduced_hmin_linear p hp_adm rfl rfl t hu
    simpa only [x_star, u_star, quadHamiltonian_apply, linearHamiltonian_apply,
      one_pow, mul_one] using h1
  have htend := reduced_tendsto_zero p hfx
  have hthm1 := counterTerror_reduced_quad_theorem1 p hp_adm continuousOn_const (B_u := fun _ ↦ ∅)
    (fun _ _ ↦ ⟨fun _ _ ↦ continuousAt_const, ⟨1, fun _ _ ↦ le_rfl⟩⟩)
    hlam_cont (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_le_one) hlam_deriv hmin htend
  refine ⟨hadm, hflow0, hode_x, hL0, continuousOn_const, continuousOn_const, hlam_cont,
    fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_le_one, hlam_deriv, hmin, htend, hthm1.1,
    fun t ht ↦ (hthm1.2 t ht).1 (by norm_num [u_star])⟩

/-- Explicit `StrictAdmissible` parameter witness for the two-control steady-state characterization
(`x = 1`, `u = 1`, `v = 1`, `m = 4`). -/
@[expose] noncomputable def steadyStateLinearNonVacuityParams : CounterTerrorParams where
  τ := 4 * Real.log 2 - 1; ρ := 1; k := 1; α := 1 / 2; μ := 1; β := 1; θ := 0; γ := 3
  c := 4 * (1 + 3 * Real.log 2); r := 1

/-- Intended-domain joint non-vacuity witness for `steadyState_characterization_linear`. -/
theorem steadyState_linear_nonVacuity_witness :
    let p := steadyStateLinearNonVacuityParams
    p.StrictAdmissible ∧ 1 + (1 : ℝ) < fireBranchThreshold p 1 ∧
      (1 : ℝ) = waterFeedback p 1 1 ∧ (1 : ℝ) = fireFeedback p 1 1 ∧
      waterEvolution p 1 1 = 0 ∧ fireEvolution p 1 1 = 0 := by
  dsimp only
  let p := steadyStateLinearNonVacuityParams
  have hlog_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have hthird : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
    have hexp_third : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
      have hm := mul_le_mul_of_nonneg_left hthird (Real.exp_pos (1 / 3 : ℝ)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm; linarith
    have hexp1 : Real.exp 1 < 4 := by
      calc Real.exp 1 = Real.exp (1 / 3 : ℝ) ^ 3 := by
            rw [← Real.exp_nat_mul]; congr 1; norm_num
        _ ≤ (3 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le hexp_third 3
        _ < 4 := by norm_num
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlog := Real.log_lt_log (Real.exp_pos _) hexp_half
    rwa [Real.log_exp] at hlog
  have hadm : p.StrictAdmissible := by
    simp only [CounterTerrorParams.strictAdmissible_iff, CounterTerrorParams.admissible_iff,
      p, steadyStateLinearNonVacuityParams]
    refine ⟨⟨by linarith, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by linarith, by norm_num⟩,
      by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hu_opt : (1 : ℝ) = optWater p 0 1 4 := by
    simp only [optWater_apply, p, steadyStateLinearNonVacuityParams, mul_zero, Real.exp_zero,
      Real.one_rpow, mul_one]
    rw [show (2 * 4 + 1 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hv_opt : (1 : ℝ) = optFire p 0 1 4 := by
    simp only [optFire_apply, p, steadyStateLinearNonVacuityParams, mul_zero, Real.exp_zero,
      Real.one_rpow, mul_one, one_mul]
    rw [show ((4 - 2 : ℝ) ^ 2 + 8 * 3 * 4 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hflow : flow p 1 1 1 = 0 := by
    simp only [flow_apply, p, steadyStateLinearNonVacuityParams, Real.one_rpow, mul_one,
      show (1 + 1 : ℝ) = 2 by norm_num]; ring
  have hc_eq : p.c = 4 * (p.r - flowDerivX p 1 1 1) := by
    simp only [flowDerivX_apply, p, steadyStateLinearNonVacuityParams, Real.one_rpow, mul_one,
      mul_zero, sub_zero, show (1 + 1 : ℝ) = 2 by norm_num]; ring
  obtain ⟨hbranch, hu_fb, hv_fb, hL1, hL2, _⟩ :=
    steadyState_characterization_linear p hadm.admissible
      (by simp [p, steadyStateLinearNonVacuityParams]) zero_lt_one zero_le_one zero_lt_one
      (by norm_num) hu_opt hv_opt hflow hc_eq
  exact ⟨hadm, hbranch, hu_fb, hv_fb, hL1, hL2⟩

end NonVacuity

attribute [nolint defsWithUnderscore]
  waterFeedbackArg waterFeedback waterFeedbackDeriv fireFeedbackArg fireFeedback
  fireBranchThreshold fireFeedbackDeriv waterValue waterEvolution reducedEvolution fireValue
  fireEvolution quadWaterValue quadWaterEvolution quadFireValue quadFireEvolution
  reducedNonVacuityParams reducedQuadNonVacuityParams steadyStateLinearNonVacuityParams

end Papers.arxiv_2501_08706

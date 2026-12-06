module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. K. Kazemi, S. M. Taheri, "Entropy of
   spatial network with applications to non-extensive statistical mechanics", arXiv:2502.13225
   (v1), https://arxiv.org/abs/2502.13225. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spatial Network Connection Models and 3D Unit-Ball Pair Distance Density

This module formalizes the concrete pairwise connection probability functions and the
three-dimensional unit-ball pair distance density from Section 5 of Kazemi and Taheri,
*Entropy of spatial network with applications to non-extensive statistical mechanics*
(`arXiv:2502.13225v1`):

1. **Rayleigh fading connection function**:
   `rayleighConnection`, positivity, range bounds in `[0, β]` and `[0, 1]`, value at `0`,
   unit-interval wrapper `rayleighConnectionUnit` with measurability, strict anti-monotonicity in
   distance `x ≥ 0`, exact monotonicity regime in the path-loss exponent `η > 0` (`x < x₀`,
   `x = x₀`, `x > x₀`), and convergence to the hard-disk indicator as `η → ∞` when `β = 1`.
2. **Three-dimensional unit-ball pair distance density**:
   `unitBall3DPairDistDensity`, algebraic factorization `3 / 16 * x^2 * (2 - x)^2 * (x + 4)`,
   nonnegativity on `[0, 2]`, vanishing at `0` and `2`, measurability, and unit normalization
   `∫ x in 0..2, unitBall3DPairDistDensity x = 1`.
3. **MIMO connection function**:
   `mimoConnection`, positivity and upper bound `≤ 1` on `x ≥ 0`, value `1` at `0`, unit-interval
   wrapper `mimoConnectionUnit` with measurability, and asymptotic decay to `0` as `x → ∞`.

## Main declarations

- `Papers.arxiv_2502_13225.rayleighConnection`,
  `Papers.arxiv_2502_13225.rayleighConnection_def`,
  `Papers.arxiv_2502_13225.rayleighConnection_pos`,
  `Papers.arxiv_2502_13225.rayleighConnection_le_beta`,
  `Papers.arxiv_2502_13225.rayleighConnection_le_one`,
  `Papers.arxiv_2502_13225.rayleighConnection_zero`,
  `Papers.arxiv_2502_13225.rayleighConnectionUnit`,
  `Papers.arxiv_2502_13225.coe_rayleighConnectionUnit_of_nonneg`,
  `Papers.arxiv_2502_13225.measurable_rayleighConnectionUnit`,
  `Papers.arxiv_2502_13225.rayleighConnection_strictAntiOn_nonneg`,
  `Papers.arxiv_2502_13225.rayleighConnection_strictMono_eta_of_lt`,
  `Papers.arxiv_2502_13225.rayleighConnection_at_radius`,
  `Papers.arxiv_2502_13225.rayleighConnection_strictAnti_eta_of_gt`,
  `Papers.arxiv_2502_13225.tendsto_rayleighConnection_atTop_of_lt`,
  `Papers.arxiv_2502_13225.tendsto_rayleighConnection_atTop_of_gt`.
- `Papers.arxiv_2502_13225.unitBall3DPairDistDensity`,
  `Papers.arxiv_2502_13225.unitBall3DPairDistDensity_def`,
  `Papers.arxiv_2502_13225.unitBall3DPairDistDensity_factor`,
  `Papers.arxiv_2502_13225.unitBall3DPairDistDensity_nonneg`,
  `Papers.arxiv_2502_13225.unitBall3DPairDistDensity_zero`,
  `Papers.arxiv_2502_13225.unitBall3DPairDistDensity_two`,
  `Papers.arxiv_2502_13225.measurable_unitBall3DPairDistDensity`,
  `Papers.arxiv_2502_13225.integral_unitBall3DPairDistDensity`.
- `Papers.arxiv_2502_13225.mimoConnection`, `Papers.arxiv_2502_13225.mimoConnection_def`,
  `Papers.arxiv_2502_13225.mimoConnection_pos`,
  `Papers.arxiv_2502_13225.mimoConnection_le_one`,
  `Papers.arxiv_2502_13225.mimoConnection_zero`,
  `Papers.arxiv_2502_13225.mimoConnectionUnit`,
  `Papers.arxiv_2502_13225.coe_mimoConnectionUnit_of_nonneg`,
  `Papers.arxiv_2502_13225.measurable_mimoConnectionUnit`,
  `Papers.arxiv_2502_13225.tendsto_mimoConnection_atTop`.

## Source correspondence

- `manu.tex`:
  - Section 5.1, Eq. (27) (`manu.tex:333-335`): `rayleighConnection` and associated monotonicity and
    limit properties.
  - Section 5.1, Eq. (28) (`manu.tex:345-347`): `unitBall3DPairDistDensity` and its normalization
    on `[0, 2]`.
  - Section 5.2, Eq. (29) (`manu.tex:392-394`): `mimoConnection` and its range and asymptotic
    properties.

## Formalization Notes

- Section 5.1 (`manu.tex:349`) states without qualification that the Rayleigh connection probability
  $g$ increases with $\eta$. In fact this holds only for $0 < x < x_0$
  (`rayleighConnection_strictMono_eta_of_lt`), whereas $g(x_0)$ is constant in $\eta$
  (`rayleighConnection_at_radius`) and $g$ strictly decreases with $\eta$ for $x > x_0$
  (`rayleighConnection_strictAnti_eta_of_gt`, `rayleighConnection_eta_counterexample`).
-/

public section

namespace Papers.arxiv_2502_13225

open Filter

/-! ### 1. Rayleigh fading connection function -/

section RayleighConnection

/-- Rayleigh fading pair connection function `g(x) = β * exp (- (x / x₀)^η)`, giving the edge
connection probability at Euclidean distance `x` with short-range probability `β`, scale radius
`x₀`, and path-loss exponent `η`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rayleighConnection (beta x0 eta x : ℝ) : ℝ :=
  beta * Real.exp (-((x / x0) ^ eta))

/-- Definitional unfolding of `rayleighConnection`. -/
theorem rayleighConnection_def (beta x0 eta x : ℝ) :
    rayleighConnection beta x0 eta x = beta * Real.exp (-((x / x0) ^ eta)) :=
  rfl

/-- For positive short-range probability `β > 0`, the Rayleigh connection function is strictly
positive at every distance `x`. -/
theorem rayleighConnection_pos {beta x0 eta : ℝ} (hbeta : 0 < beta) (x : ℝ) :
    0 < rayleighConnection beta x0 eta x :=
  mul_pos hbeta (Real.exp_pos _)

/-- For `β ≥ 0`, `x₀ > 0`, and `x ≥ 0`, the Rayleigh connection probability is bounded above by
`β`. -/
theorem rayleighConnection_le_beta {beta x0 eta x : ℝ}
    (hbeta : 0 ≤ beta) (hx0 : 0 < x0) (hx : 0 ≤ x) :
    rayleighConnection beta x0 eta x ≤ beta := by
  rw [rayleighConnection_def]
  have hexp : Real.exp (-((x / x0) ^ eta)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (div_nonneg hx hx0.le) eta))
  exact mul_le_of_le_one_right hbeta hexp

/-- For `0 ≤ β ≤ 1`, `x₀ > 0`, and `x ≥ 0`, the Rayleigh connection probability lies in `[0, 1]`. -/
theorem rayleighConnection_le_one {beta x0 eta x : ℝ}
    (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1) (hx0 : 0 < x0) (hx : 0 ≤ x) :
    rayleighConnection beta x0 eta x ≤ 1 :=
  (rayleighConnection_le_beta hbeta0 hx0 hx).trans hbeta1

/-- At zero distance, for any nonzero path-loss exponent `η ≠ 0`, the Rayleigh connection
probability equals `β`. -/
@[simp, grind =]
theorem rayleighConnection_zero {beta x0 eta : ℝ} (heta : eta ≠ 0) :
    rayleighConnection beta x0 eta 0 = beta := by
  simp [rayleighConnection_def, Real.zero_rpow heta]

/-- The Rayleigh fading connection function packaged as a map `ℝ → unitInterval` by clamping
negative distances via `max 0 x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rayleighConnectionUnit (beta x0 eta : ℝ)
    (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1) (hx0 : 0 < x0) : ℝ → unitInterval :=
  fun x ↦ ⟨rayleighConnection beta x0 eta (max 0 x),
    mul_nonneg hbeta0 (Real.exp_pos _).le,
    rayleighConnection_le_one hbeta0 hbeta1 hx0 (le_max_left 0 x)⟩

/-- On nonnegative distances `x ≥ 0`, coercing `rayleighConnectionUnit` to `ℝ` agrees with
`rayleighConnection`. -/
@[simp, grind =]
theorem coe_rayleighConnectionUnit_of_nonneg {beta x0 eta : ℝ}
    {hbeta0 : 0 ≤ beta} {hbeta1 : beta ≤ 1} {hx0 : 0 < x0} {x : ℝ} (hx : 0 ≤ x) :
    (rayleighConnectionUnit beta x0 eta hbeta0 hbeta1 hx0 x : ℝ) =
      rayleighConnection beta x0 eta x := by
  simp [rayleighConnectionUnit, max_eq_right hx]

/-- The `unitInterval`-valued Rayleigh fading connection map is Borel measurable on `ℝ`. -/
theorem measurable_rayleighConnectionUnit (beta x0 eta : ℝ)
    (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1) (hx0 : 0 < x0) :
    Measurable (rayleighConnectionUnit beta x0 eta hbeta0 hbeta1 hx0) := by
  refine Measurable.subtype_mk ?_
  have hm0 : Measurable (fun x : ℝ ↦ max 0 x) :=
    (continuous_const.max continuous_id).measurable
  exact measurable_const.mul
    (Real.continuous_exp.measurable.comp ((hm0.div_const x0).pow_const eta).neg)

/-- For `β > 0`, `x₀ > 0`, and `η > 0`, the Rayleigh connection probability is strictly decreasing
in the distance `x` on `[0, ∞)`. -/
theorem rayleighConnection_strictAntiOn_nonneg {beta x0 eta : ℝ}
    (hbeta : 0 < beta) (hx0 : 0 < x0) (heta : 0 < eta) :
    StrictAntiOn (rayleighConnection beta x0 eta) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [rayleighConnection_def, rayleighConnection_def]
  have hdiv : x / x0 < y / x0 := div_lt_div_of_pos_right hxy hx0
  have hrpow : (x / x0) ^ eta < (y / x0) ^ eta :=
    Real.rpow_lt_rpow (div_nonneg hx hx0.le) hdiv heta
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hrpow)) hbeta

/-- Inside the scale radius (`0 < x < x₀`), the Rayleigh connection probability is strictly
increasing in the path-loss exponent `η > 0`. -/
theorem rayleighConnection_strictMono_eta_of_lt {beta x0 x : ℝ}
    (hbeta : 0 < beta) (hx : 0 < x) (hxx0 : x < x0) :
    StrictMonoOn (fun eta ↦ rayleighConnection beta x0 eta x) (Set.Ioi 0) := by
  intro eta1 _ eta2 _ heta
  dsimp only
  rw [rayleighConnection_def, rayleighConnection_def]
  have hx0 : 0 < x0 := hx.trans hxx0
  have hrpow : (x / x0) ^ eta2 < (x / x0) ^ eta1 :=
    Real.rpow_lt_rpow_of_exponent_gt (div_pos hx hx0) ((div_lt_one hx0).mpr hxx0) heta
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hrpow)) hbeta

/-- At the scale radius `x = x₀` (`x₀ > 0`), the Rayleigh connection probability equals
`β * exp (-1)` independently of `η`. -/
@[simp, grind =]
theorem rayleighConnection_at_radius {beta x0 eta : ℝ} (hx0 : 0 < x0) :
    rayleighConnection beta x0 eta x0 = beta * Real.exp (-1) := by
  simp [rayleighConnection_def, div_self hx0.ne']

/-- Outside the scale radius (`0 < x₀ < x`), the Rayleigh connection probability is strictly
decreasing in the path-loss exponent `η > 0`. -/
theorem rayleighConnection_strictAnti_eta_of_gt {beta x0 x : ℝ}
    (hbeta : 0 < beta) (hx0 : 0 < x0) (hx0x : x0 < x) :
    StrictAntiOn (fun eta ↦ rayleighConnection beta x0 eta x) (Set.Ioi 0) := by
  intro eta1 _ eta2 _ heta
  dsimp only
  rw [rayleighConnection_def, rayleighConnection_def]
  have hrpow : (x / x0) ^ eta1 < (x / x0) ^ eta2 :=
    Real.rpow_lt_rpow_of_exponent_lt ((one_lt_div hx0).mpr hx0x) heta
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hrpow)) hbeta

/-- Explicit counterexample to the unqualified claim (`manu.tex:349`) that Rayleigh connection
probability increases with $\eta$: at $\beta = 1, x_0 = 1, x = 2 > x_0$, increasing $\eta$ from
$1$ to $2$ strictly decreases $g(x)$. -/
theorem rayleighConnection_eta_counterexample :
    rayleighConnection 1 1 2 2 < rayleighConnection 1 1 1 2 :=
  rayleighConnection_strictAnti_eta_of_gt zero_lt_one zero_lt_one one_lt_two
    (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr zero_lt_two) one_lt_two

/-- In the hard-disk limit `η → ∞` (with `β = 1`), the Rayleigh connection probability converges to
`1` at any distance `0 ≤ x < x₀`. -/
theorem tendsto_rayleighConnection_atTop_of_lt {x0 x : ℝ} (hx : 0 ≤ x) (hxx0 : x < x0) :
    Tendsto (fun eta ↦ rayleighConnection 1 x0 eta x) atTop (nhds 1) := by
  have hx0 : 0 < x0 := hx.trans_lt hxx0
  have hpow : Tendsto (fun eta : ℝ ↦ (x / x0) ^ eta) atTop (nhds 0) :=
    tendsto_rpow_atTop_of_base_lt_one (x / x0)
      (by linarith [div_nonneg hx hx0.le]) ((div_lt_one hx0).mpr hxx0)
  have hexp : Tendsto (fun eta : ℝ ↦ Real.exp (-((x / x0) ^ eta))) atTop (nhds (Real.exp (-0))) :=
    (Real.continuous_exp.tendsto (-0)).comp hpow.neg
  simpa [rayleighConnection_def] using hexp

/-- In the hard-disk limit `η → ∞` (with `β = 1`), the Rayleigh connection probability converges to
`0` at any distance `x > x₀ > 0`. -/
theorem tendsto_rayleighConnection_atTop_of_gt {x0 x : ℝ} (hx0 : 0 < x0) (hx0x : x0 < x) :
    Tendsto (fun eta ↦ rayleighConnection 1 x0 eta x) atTop (nhds 0) := by
  have hpow : Tendsto (fun eta : ℝ ↦ (x / x0) ^ eta) atTop atTop :=
    tendsto_rpow_atTop_of_base_gt_one (x / x0) ((one_lt_div hx0).mpr hx0x)
  have hexp : Tendsto (fun eta : ℝ ↦ Real.exp (-((x / x0) ^ eta))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpow)
  simpa [rayleighConnection_def] using hexp

end RayleighConnection

/-! ### 2. Three-dimensional unit-ball pair distance density -/

section UnitBall3DPairDistDensity

/-- Probability density function `f(x) = 3 x^2 (1 - 3/4 x + 1/16 x^3)` for the Euclidean distance
`x ∈ [0, 2]` between two independent uniformly distributed points in the three-dimensional unit
ball. -/
@[expose, nolint defsWithUnderscore]
noncomputable def unitBall3DPairDistDensity (x : ℝ) : ℝ :=
  3 * x ^ 2 * (1 - 3 / 4 * x + 1 / 16 * x ^ 3)

/-- Definitional unfolding of `unitBall3DPairDistDensity`. -/
theorem unitBall3DPairDistDensity_def (x : ℝ) :
    unitBall3DPairDistDensity x = 3 * x ^ 2 * (1 - 3 / 4 * x + 1 / 16 * x ^ 3) :=
  rfl

/-- Factored form `f(x) = 3 / 16 * x^2 * (2 - x)^2 * (x + 4)` of the three-dimensional unit-ball
pair distance density. -/
theorem unitBall3DPairDistDensity_factor (x : ℝ) :
    unitBall3DPairDistDensity x = 3 / 16 * x ^ 2 * (2 - x) ^ 2 * (x + 4) := by
  rw [unitBall3DPairDistDensity_def]
  ring

/-- The three-dimensional unit-ball pair distance density is nonnegative on `[0, 2]`. -/
theorem unitBall3DPairDistDensity_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    0 ≤ unitBall3DPairDistDensity x := by
  rw [unitBall3DPairDistDensity_factor]
  have h2x : 0 ≤ 2 - x := sub_nonneg.mpr hx2
  have hx4 : 0 ≤ x + 4 := by linarith
  positivity

/-- The three-dimensional unit-ball pair distance density vanishes at `x = 0`. -/
@[simp, grind =]
theorem unitBall3DPairDistDensity_zero : unitBall3DPairDistDensity 0 = 0 := by
  rw [unitBall3DPairDistDensity_def]
  norm_num

/-- The three-dimensional unit-ball pair distance density vanishes at the diameter `x = 2`. -/
@[simp, grind =]
theorem unitBall3DPairDistDensity_two : unitBall3DPairDistDensity 2 = 0 := by
  rw [unitBall3DPairDistDensity_def]
  norm_num

/-- The three-dimensional unit-ball pair distance density is Borel measurable on `ℝ`. -/
theorem measurable_unitBall3DPairDistDensity : Measurable unitBall3DPairDistDensity := by
  unfold unitBall3DPairDistDensity
  fun_prop

/-- The three-dimensional unit-ball pair distance density integrates to `1` over `[0, 2]`. -/
theorem integral_unitBall3DPairDistDensity :
    ∫ x in (0 : ℝ)..2, unitBall3DPairDistDensity x = 1 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 2,
      HasDerivAt (fun t : ℝ ↦ t ^ 3 - 9 / 16 * t ^ 4 + 1 / 32 * t ^ 6)
        (unitBall3DPairDistDensity x) x := by
    intro x _
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
      simpa using (hasDerivAt_id x).fun_pow 3
    have h4 : HasDerivAt (fun t : ℝ ↦ 9 / 16 * t ^ 4) (9 / 16 * (4 * x ^ 3)) x := by
      simpa using ((hasDerivAt_id x).fun_pow 4).const_mul (9 / 16 : ℝ)
    have h6 : HasDerivAt (fun t : ℝ ↦ 1 / 32 * t ^ 6) (1 / 32 * (6 * x ^ 5)) x := by
      simpa using ((hasDerivAt_id x).fun_pow 6).const_mul (1 / 32 : ℝ)
    convert (h3.sub h4).add h6 using 1
    rw [unitBall3DPairDistDensity_def]
    ring
  have hcont : Continuous unitBall3DPairDistDensity := by
    unfold unitBall3DPairDistDensity
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 2)]
  norm_num

end UnitBall3DPairDistDensity

/-! ### 3. MIMO connection function -/

section MimoConnection

/-- Multiple-input multiple-output (MIMO) pair connection function
`g(x) = exp (- (x / x₀)^η) * (2 + (x / x₀)^(2η) - exp (- (x / x₀)^η))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mimoConnection (x0 eta x : ℝ) : ℝ :=
  Real.exp (-((x / x0) ^ eta)) *
    (2 + (x / x0) ^ (2 * eta) - Real.exp (-((x / x0) ^ eta)))

/-- Definitional unfolding of `mimoConnection`. -/
theorem mimoConnection_def (x0 eta x : ℝ) :
    mimoConnection x0 eta x =
      Real.exp (-((x / x0) ^ eta)) *
        (2 + (x / x0) ^ (2 * eta) - Real.exp (-((x / x0) ^ eta))) :=
  rfl

/-- For `x₀ > 0` and `x ≥ 0`, the MIMO connection probability is strictly positive. -/
theorem mimoConnection_pos {x0 eta : ℝ} (hx0 : 0 < x0) (x : ℝ) (hx : 0 ≤ x) :
    0 < mimoConnection x0 eta x := by
  rw [mimoConnection_def]
  have hdiv : 0 ≤ x / x0 := div_nonneg hx hx0.le
  have hexp_le : Real.exp (-((x / x0) ^ eta)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hdiv eta))
  have hrpow2 : 0 ≤ (x / x0) ^ (2 * eta) := Real.rpow_nonneg hdiv (2 * eta)
  exact mul_pos (Real.exp_pos _) (by linarith)

/-- Auxiliary identity `(exp u - exp (-u))^2 = exp (2u) - 2 + exp (-2u)`. -/
private lemma exp_sub_exp_neg_sq (u : ℝ) :
    (Real.exp u - Real.exp (-u)) ^ 2 = Real.exp (2 * u) - 2 + Real.exp (-2 * u) := by
  have h1 : Real.exp u * Real.exp u = Real.exp (2 * u) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : Real.exp (-u) * Real.exp (-u) = Real.exp (-2 * u) := by
    rw [← Real.exp_add]
    ring_nf
  have h12 : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    (Real.exp u - Real.exp (-u)) ^ 2
        = Real.exp u * Real.exp u - 2 * (Real.exp u * Real.exp (-u)) +
            Real.exp (-u) * Real.exp (-u) := by ring
    _ = Real.exp (2 * u) - 2 + Real.exp (-2 * u) := by rw [h1, h2, h12, mul_one]

/-- Auxiliary bound `t ≤ exp (t / 2) - exp (-t / 2)` for all `t ≥ 0`. -/
private lemma self_le_exp_half_sub_exp_neg_half {t : ℝ} (ht : 0 ≤ t) :
    t ≤ Real.exp (t / 2) - Real.exp (-t / 2) := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (s / 2) - Real.exp (-s / 2) - s
  have hderiv : ∀ s : ℝ,
      HasDerivAt φ (1 / 2 * (Real.exp (s / 4) - Real.exp (-s / 4)) ^ 2) s := by
    intro s
    have hd1 : HasDerivAt (fun u : ℝ ↦ Real.exp (u / 2)) (Real.exp (s / 2) * (1 / 2)) s := by
      simpa using ((hasDerivAt_id s).div_const 2).exp
    have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u / 2))
        (Real.exp (-s / 2) * (-1 / 2)) s := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -u / 2) (-1 / 2) s := by
        simpa using (hasDerivAt_id s).neg.div_const 2
      exact hlin.exp
    refine ((hd1.sub hd2).sub (hasDerivAt_id s)).congr_deriv ?_
    have h4 : -s / 4 = -(s / 4) := neg_div _ _
    rw [h4, exp_sub_exp_neg_sq (s / 4)]
    have h2a : 2 * (s / 4) = s / 2 := by ring
    have h2b : -2 * (s / 4) = -s / 2 := by ring
    rw [h2a, h2b]
    ring
  have hmono : Monotone φ :=
    monotone_of_hasDerivAt_nonneg hderiv fun s ↦ by positivity
  have h0t : φ 0 ≤ φ t := hmono ht
  have hφ0 : φ 0 = 0 := by simp [φ]
  dsimp [φ] at h0t
  linarith

/-- For `x₀ > 0` and `x ≥ 0`, the MIMO connection probability is bounded above by `1`. -/
theorem mimoConnection_le_one {x0 eta : ℝ} (hx0 : 0 < x0) (x : ℝ) (hx : 0 ≤ x) :
    mimoConnection x0 eta x ≤ 1 := by
  rw [mimoConnection_def]
  have hdiv : 0 ≤ x / x0 := div_nonneg hx hx0.le
  set t : ℝ := (x / x0) ^ eta
  have ht : 0 ≤ t := Real.rpow_nonneg hdiv eta
  have hrpow2 : (x / x0) ^ (2 * eta) = t ^ 2 := by
    rw [mul_comm, Real.rpow_mul hdiv eta 2, Real.rpow_two]
  rw [hrpow2]
  have hsinh : t ≤ Real.exp (t / 2) - Real.exp (-t / 2) :=
    self_le_exp_half_sub_exp_neg_half ht
  have hsq : t ^ 2 ≤ (Real.exp (t / 2) - Real.exp (-t / 2)) ^ 2 :=
    pow_le_pow_left₀ ht hsinh 2
  have hexp_sq : (Real.exp (t / 2) - Real.exp (-t / 2)) ^ 2 =
      Real.exp t - 2 + Real.exp (-t) := by
    rw [neg_div, exp_sub_exp_neg_sq (t / 2)]
    have h2a : 2 * (t / 2) = t := by ring
    have h2b : -2 * (t / 2) = -t := by ring
    rw [h2a, h2b]
  have hmul : Real.exp (-t) * t ^ 2 ≤ Real.exp (-t) * (Real.exp t - 2 + Real.exp (-t)) :=
    mul_le_mul_of_nonneg_left (hsq.trans_eq hexp_sq) (Real.exp_pos _).le
  have hprod : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hgoal : Real.exp (-t) * (2 + t ^ 2 - Real.exp (-t)) =
      2 * Real.exp (-t) + Real.exp (-t) * t ^ 2 - Real.exp (-t) * Real.exp (-t) := by
    ring
  have hrhs : Real.exp (-t) * (Real.exp t - 2 + Real.exp (-t)) =
      1 - 2 * Real.exp (-t) + Real.exp (-t) * Real.exp (-t) := by
    calc
      Real.exp (-t) * (Real.exp t - 2 + Real.exp (-t))
          = Real.exp (-t) * Real.exp t - 2 * Real.exp (-t) + Real.exp (-t) * Real.exp (-t) := by
            ring
      _ = 1 - 2 * Real.exp (-t) + Real.exp (-t) * Real.exp (-t) := by rw [hprod]
  linarith

/-- At zero distance, for any nonzero path-loss exponent `η ≠ 0`, the MIMO connection
probability equals `1`. -/
@[simp, grind =]
theorem mimoConnection_zero {x0 eta : ℝ} (heta : eta ≠ 0) :
    mimoConnection x0 eta 0 = 1 := by
  have h2eta : (2 : ℝ) * eta ≠ 0 := mul_ne_zero two_ne_zero heta
  simp [mimoConnection_def, Real.zero_rpow heta, Real.zero_rpow h2eta]
  norm_num

/-- The MIMO connection function packaged as a map `ℝ → unitInterval` by clamping negative
distances via `max 0 x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mimoConnectionUnit (x0 eta : ℝ) (hx0 : 0 < x0) : ℝ → unitInterval :=
  fun x ↦ ⟨mimoConnection x0 eta (max 0 x),
    (mimoConnection_pos hx0 (max 0 x) (le_max_left 0 x)).le,
    mimoConnection_le_one hx0 (max 0 x) (le_max_left 0 x)⟩

/-- On nonnegative distances `x ≥ 0`, coercing `mimoConnectionUnit` to `ℝ` agrees with
`mimoConnection`. -/
@[simp, grind =]
theorem coe_mimoConnectionUnit_of_nonneg {x0 eta : ℝ} {hx0 : 0 < x0} {x : ℝ} (hx : 0 ≤ x) :
    (mimoConnectionUnit x0 eta hx0 x : ℝ) = mimoConnection x0 eta x := by
  simp [mimoConnectionUnit, max_eq_right hx]

/-- The `unitInterval`-valued MIMO connection map is Borel measurable on `ℝ`. -/
theorem measurable_mimoConnectionUnit (x0 eta : ℝ) (hx0 : 0 < x0) :
    Measurable (mimoConnectionUnit x0 eta hx0) := by
  refine Measurable.subtype_mk ?_
  have hm0 : Measurable (fun x : ℝ ↦ max 0 x) :=
    (continuous_const.max continuous_id).measurable
  have hm1 : Measurable (fun x : ℝ ↦ Real.exp (-((max 0 x / x0) ^ eta))) :=
    Real.continuous_exp.measurable.comp ((hm0.div_const x0).pow_const eta).neg
  have hm2 : Measurable (fun x : ℝ ↦ (max 0 x / x0) ^ (2 * eta)) :=
    (hm0.div_const x0).pow_const (2 * eta)
  exact hm1.mul ((measurable_const.add hm2).sub hm1)

/-- For `x₀ > 0` and `η > 0`, the MIMO connection probability tends to `0` as `x → ∞`. -/
theorem tendsto_mimoConnection_atTop {x0 eta : ℝ} (hx0 : 0 < x0) (heta : 0 < eta) :
    Tendsto (mimoConnection x0 eta) atTop (nhds 0) := by
  let u : ℝ → ℝ := fun x ↦ (x / x0) ^ eta
  have hu : Tendsto u atTop atTop :=
    (tendsto_rpow_atTop heta).comp (tendsto_id.atTop_div_const hx0)
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(u x))) atTop (nhds 0) :=
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp hu
  have hmid : Tendsto (fun x : ℝ ↦ u x ^ (2 : ℝ) * Real.exp (-1 * u x)) atTop (nhds 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 1 zero_lt_one).comp hu
  have hlim : Tendsto
      (fun x : ℝ ↦ 2 * Real.exp (-(u x)) + u x ^ (2 : ℝ) * Real.exp (-1 * u x) -
        Real.exp (-(u x)) * Real.exp (-(u x))) atTop (nhds 0) := by
    simpa using ((hexp.const_mul 2).add hmid).sub (hexp.mul hexp)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hdiv : 0 ≤ x / x0 := div_nonneg hx hx0.le
  rw [mimoConnection_def]
  have hrpow2 : (x / x0) ^ (2 * eta) = u x ^ (2 : ℝ) := by
    rw [mul_comm, Real.rpow_mul hdiv eta 2]
  have hneg1 : -1 * u x = -(u x) := by ring
  rw [hrpow2, hneg1]
  ring

end MimoConnection

end Papers.arxiv_2502_13225

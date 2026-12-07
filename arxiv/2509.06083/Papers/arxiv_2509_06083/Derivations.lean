module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Piu, Giuseppe Visconti, Gabriella
   Puppo, "Second-order multilane traffic flow models: from the microscopic to the macroscopic
   scale", arXiv:2509.06083 (v2), https://arxiv.org/abs/2509.06083, DOI:
   https://doi.org/10.1051/m2an/2026055. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2509_06083.LaneChanging
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Microscopic-to-Macroscopic Derivations of Multilane Traffic Models 1 and 2

Microscopic-to-macroscopic derivations of Model 1 (velocity formulation) and Model 2 (generalized
momentum formulation), classical PDE solution predicates, and smooth positive-density equivalence
between the conservative and non-conservative forms of Model 2, from Matteo Piu, Giuseppe
Visconti, and Gabriella Puppo, *Second-order multilane traffic flow models: from the microscopic
to the macroscopic scale* (`arXiv:2509.06083v2`), proved under standard Lean axioms.

## Main declarations

* `discreteAccelJump`, `bftlAccel_jump_eq_discreteAccelJump`: discrete acceleration jump under
  (V1)-(V3), gain/loss specializations, and convex insertion (V4).
* `hasDerivAt_headway_along_trajectory`, `headway_deriv_eq_of_mass_conservation`,
  `gainVelocityVar`, `lossVelocityVar`: kinematic chain rule (Steps A, B) and pressure terms.
* `bernoulliPairPMF`, `stochVelocityStep`, `expectedVelocityStep`,
  `model1_velocity_rhs_rearrangement`: Bernoulli expectation, $o(\Delta t)$ limit, and Model 1.
* `discreteMomentumJump`, `gainMomentumVar`, `lossMomentumVar`, `stochMomentumStep`: momentum
  jump under (V1), (V2), (V4), Bernoulli limit, and conservative flux identities.
* `SatisfiesModel1PDE`, `SatisfiesModel2NonconservativePDE`, `SatisfiesModel2ConservativePDE`,
  `satisfiesModel2ConservativePDE_iff_nonconservative`: classical PDEs and Model 2 equivalence.

## Source correspondence

* Section 3.1, Model 1 derivation (`arxiv.tex:378-531`).
* Section 3.2 & Section 3.4, Model 2 derivation and PDE equivalence (`arxiv.tex:533-586`,
  `658-681`, `739-756`).

## Formalization Notes

* In `\label{ydiff}` (`arxiv.tex:551`), $y_j^{(p_n^{j'})}(t^-)$ is a minor superscript typo for
  $y_j^{(p_n^j)}(t^-)$ defined on `arxiv.tex:549`; we formalize line 549.
* In `\label{eq:arz_cons}` (`arxiv.tex:185`), $V(\rho) - y/\rho - P(\rho)$ carries a minus sign,
  whereas `\label{finalemod2}` (`arxiv.tex:575`) and `arxiv.tex:754` correctly write $+ P(\rho_j)$.
-/

public section

namespace Papers.arxiv_2509_06083

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology unitInterval

/-! ### Microscopic acceleration jump for Model 1 -/

/-- Discrete acceleration jump of vehicle $p_n^j$ across a lane change under (V1)-(V3). -/
noncomputable def discreteAccelJump (α β K l ds γ : ℝ) (V : ℝ → ℝ)
    (ρMinus ρPlus vp vStarMinus : ℝ) : ℝ :=
  α * (V ρPlus - V ρMinus) -
    β * ((vStarMinus - vp) / (l + ds) ^ (γ + 1)) * (1 / ρMinus - K / (l + ds)) ^ (-(γ + 1))

@[simp, grind =]
theorem discreteAccelJump_apply (α β K l ds γ : ℝ) (V : ℝ → ℝ) (ρMinus ρPlus vp vStarMinus : ℝ) :
    discreteAccelJump α β K l ds γ V ρMinus ρPlus vp vStarMinus =
      α * (V ρPlus - V ρMinus) - β * ((vStarMinus - vp) / (l + ds) ^ (γ + 1)) *
        (1 / ρMinus - K / (l + ds)) ^ (-(γ + 1)) := by rfl

/-- Exact microscopic acceleration jump under (V1)-(V3) ($\beta^+ = 0$, continuous follower state,
and $\tilde{V}(\Delta x) = V((l + d_s)/\Delta x)$ on positive headways with $\Delta x^- > K$). -/
theorem bftlAccel_jump_eq_discreteAccelJump {α β K l ds γ ΔxMinus ΔxPlus vp vStarMinus ΔvPlus : ℝ}
    {Vtilde V : ℝ → ℝ} (hlds : 0 < l + ds) (hΔxMinus : 0 < ΔxMinus) (hΔxPlus : 0 < ΔxPlus)
    (hK : K < ΔxMinus) (hV : ∀ Δx > 0, Vtilde Δx = V (localDiscreteDensity l ds Δx)) :
    bftlAccel α 0 K γ Vtilde ΔxPlus vp ΔvPlus -
        bftlAccel α β K γ Vtilde ΔxMinus vp (vStarMinus - vp) =
      discreteAccelJump α β K l ds γ V (localDiscreteDensity l ds ΔxMinus)
        (localDiscreteDensity l ds ΔxPlus) vp vStarMinus := by
  rw [bftlAccel_zero_beta, bftlAccel_apply, discreteAccelJump_apply]
  simp only [hV ΔxPlus hΔxPlus, hV ΔxMinus hΔxMinus, localDiscreteDensity_apply]
  have hsub_pos : 0 < ΔxMinus - K := sub_pos.mpr hK
  have hlds_pow_ne : (l + ds) ^ (γ + 1) ≠ 0 := (Real.rpow_pos_of_pos hlds (γ + 1)).ne'
  have hgap_eq : 1 / ((l + ds) / ΔxMinus) - K / (l + ds) = (ΔxMinus - K) / (l + ds) := by
    field_simp [hlds.ne', hΔxMinus.ne']
  rw [hgap_eq, Real.rpow_neg (div_nonneg hsub_pos.le hlds.le),
    Real.div_rpow hsub_pos.le hlds.le, inv_div]
  have hftl : ((vStarMinus - vp) / (l + ds) ^ (γ + 1)) *
      ((l + ds) ^ (γ + 1) / (ΔxMinus - K) ^ (γ + 1)) =
      (vStarMinus - vp) / (ΔxMinus - K) ^ (γ + 1) := by field_simp [hlds_pow_ne]
  rw [mul_assoc, hftl]; ring

/-- Gain-scenario specialization of the BFtL acceleration jump under (V1)-(V3). -/
theorem bftlAccel_jump_gain_eq {α β K l ds γ xpMinus xpPlus xStarMinus xStarPlus vpMinus vpPlus
    vStarMinus ΔvPlus ρj' : ℝ} {A : ℝ → ℝ → ℝ} {Vtilde V : ℝ → ℝ}
    (hV1 : xpPlus = xpMinus) (hV2 : vpPlus = vpMinus) (hlds : 0 < l + ds)
    (hΔxMinus : 0 < xStarMinus - xpMinus) (hΔxPlus : 0 < xStarPlus - xpMinus)
    (hK : K < xStarMinus - xpMinus) (hV : ∀ Δx > 0, Vtilde Δx = V (localDiscreteDensity l ds Δx))
    (hgain : localDiscreteDensity l ds (xStarPlus - xpMinus) =
      gainDensity A (localDiscreteDensity l ds (xStarMinus - xpMinus)) ρj') :
    bftlAccel α 0 K γ Vtilde (xStarPlus - xpPlus) vpPlus ΔvPlus -
        bftlAccel α β K γ Vtilde (xStarMinus - xpMinus) vpMinus (vStarMinus - vpMinus) =
      discreteAccelJump α β K l ds γ V (localDiscreteDensity l ds (xStarMinus - xpMinus))
        (gainDensity A (localDiscreteDensity l ds (xStarMinus - xpMinus)) ρj')
        vpMinus vStarMinus := by
  rw [hV1, hV2, ← hgain]; exact bftlAccel_jump_eq_discreteAccelJump hlds hΔxMinus hΔxPlus hK hV

/-- Loss-scenario specialization of the BFtL acceleration jump under (V1)-(V3). -/
theorem bftlAccel_jump_loss_eq {α β K l ds γ xpMinus xpPlus xStarMinus xStarPlus vpMinus vpPlus
    vStarMinus ΔvPlus ρj' : ℝ} {A : ℝ → ℝ → ℝ} {Vtilde V : ℝ → ℝ}
    (hV1 : xpPlus = xpMinus) (hV2 : vpPlus = vpMinus) (hlds : 0 < l + ds)
    (hΔxMinus : 0 < xStarMinus - xpMinus) (hΔxPlus : 0 < xStarPlus - xpMinus)
    (hK : K < xStarMinus - xpMinus) (hV : ∀ Δx > 0, Vtilde Δx = V (localDiscreteDensity l ds Δx))
    (hloss : localDiscreteDensity l ds (xStarPlus - xpMinus) =
      lossDensity A (localDiscreteDensity l ds (xStarMinus - xpMinus)) ρj') :
    bftlAccel α 0 K γ Vtilde (xStarPlus - xpPlus) vpPlus ΔvPlus -
        bftlAccel α β K γ Vtilde (xStarMinus - xpMinus) vpMinus (vStarMinus - vpMinus) =
      discreteAccelJump α β K l ds γ V (localDiscreteDensity l ds (xStarMinus - xpMinus))
        (lossDensity A (localDiscreteDensity l ds (xStarMinus - xpMinus)) ρj')
        vpMinus vStarMinus := by
  rw [hV1, hV2, ← hloss]; exact bftlAccel_jump_eq_discreteAccelJump hlds hΔxMinus hΔxPlus hK hV

/-- Gain-scenario jump combining (V1)-(V4) via convex vehicle insertion `gainInsertedPosition`. -/
theorem bftlAccel_jump_gainInsertedPosition {α β K l ds γ xpMinus xpPlus xsMinus vpMinus vpPlus
    vsMinus ΔvPlus ρj' : ℝ} {lam Vtilde V : ℝ → ℝ}
    (hV1 : xpPlus = xpMinus) (hV2 : vpPlus = vpMinus) (hlds : 0 < l + ds)
    (hlam0 : 0 ≤ lam ρj') (hlam1 : lam ρj' ≤ 1) (hgap : 2 * (l + ds) ≤ xsMinus - xpMinus)
    (hK : K < xsMinus - xpMinus) (hV : ∀ Δx > 0, Vtilde Δx = V (localDiscreteDensity l ds Δx)) :
    let xnPlus := gainInsertedPosition l ds (lam ρj') xpMinus xsMinus
    let ρj := localDiscreteDensity l ds (xsMinus - xpMinus)
    bftlAccel α 0 K γ Vtilde (xnPlus - xpPlus) vpPlus ΔvPlus -
        bftlAccel α β K γ Vtilde (xsMinus - xpMinus) vpMinus (vsMinus - vpMinus) =
      discreteAccelJump α β K l ds γ V ρj
        (gainDensity (densityAmplification lam) ρj ρj') vpMinus vsMinus := by
  dsimp only
  have hΔxMinus : 0 < xsMinus - xpMinus := by linarith
  have hΔxPlus : 0 < gainInsertedPosition l ds (lam ρj') xpMinus xsMinus - xpMinus :=
    lt_of_lt_of_le hlds (gainInsertedPosition_margins hlam0 hlam1 hgap).1
  exact bftlAccel_jump_gain_eq hV1 hV2 hlds hΔxMinus hΔxPlus hK hV
    (localDiscreteDensity_gainInsertedPosition hlds.ne' hΔxMinus.ne')

/-! ### Continuum kinematic chain rule and pressure identification -/

/-- Continuum kinematic chain rule (Step A) for $s \mapsto (l + d_s) / \rho(s, x_p(s))$ along a
trajectory satisfying $\dot{x}_p(t) = v(t, x_p(t))$ with $\rho(t, x_p(t)) \ne 0$. -/
theorem hasDerivAt_headway_along_trajectory {l ds t : ℝ} {xp : ℝ → ℝ} {ρ v : ℝ × ℝ → ℝ}
    {Dρ : ℝ × ℝ →L[ℝ] ℝ} (hxp : HasDerivAt xp (v (t, xp t)) t)
    (hρ : HasFDerivAt ρ Dρ (t, xp t)) (hρ0 : ρ (t, xp t) ≠ 0) :
    HasDerivAt (fun s ↦ (l + ds) / ρ (s, xp s))
      (-(l + ds) / (ρ (t, xp t)) ^ 2 * (Dρ (1, 0) + v (t, xp t) * Dρ (0, 1))) t := by
  have hcomp : HasDerivAt (fun s ↦ ρ (s, xp s)) (Dρ (1, v (t, xp t))) t :=
    hρ.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hxp)
  have hdecomp : (1, v (t, xp t)) = (1, (0 : ℝ)) + v (t, xp t) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hlin : Dρ (1, v (t, xp t)) = Dρ (1, 0) + v (t, xp t) * Dρ (0, 1) := by
    rw [hdecomp, map_add, map_smul, smul_eq_mul]
  rw [hlin] at hcomp
  have hquot := (hasDerivAt_const t (l + ds)).div hcomp hρ0
  have hfn : ((fun _ : ℝ ↦ l + ds) / fun s ↦ ρ (s, xp s)) = fun s ↦ (l + ds) / ρ (s, xp s) := rfl
  rw [hfn] at hquot
  exact hquot.congr_deriv (by ring)

/-- Continuum mass-conservation reduction (Step B) under $\partial_t \rho + v \partial_x \rho +
\rho \partial_x v = 0$ and $\rho \ne 0$. -/
theorem headway_deriv_eq_of_mass_conservation {l ds ρval vval dtρ dxρ dxv : ℝ}
    (hρ : ρval ≠ 0) (hcons : dtρ + vval * dxρ + ρval * dxv = 0) :
    -(l + ds) / ρval ^ 2 * (dtρ + vval * dxρ) = ((l + ds) / ρval) * dxv := by
  have hmat : dtρ + vval * dxρ = -(ρval * dxv) := by linarith
  rw [hmat]; field_simp [hρ]

/-- Combined kinematic chain rule (Steps A and B) along $\dot{x}_p(t) = v(t, x_p(t))$. -/
theorem hasDerivAt_headway_of_mass_conservation {l ds t dxv : ℝ} {xp : ℝ → ℝ} {ρ v : ℝ × ℝ → ℝ}
    {Dρ : ℝ × ℝ →L[ℝ] ℝ} (hxp : HasDerivAt xp (v (t, xp t)) t)
    (hρ : HasFDerivAt ρ Dρ (t, xp t)) (hρ0 : ρ (t, xp t) ≠ 0)
    (hcons : Dρ (1, 0) + v (t, xp t) * Dρ (0, 1) + ρ (t, xp t) * dxv = 0) :
    HasDerivAt (fun s ↦ (l + ds) / ρ (s, xp s)) (((l + ds) / ρ (t, xp t)) * dxv) t := by
  rw [← headway_deriv_eq_of_mass_conservation hρ0 hcons]
  exact hasDerivAt_headway_along_trajectory hxp hρ hρ0

/-- Gain-scenario continuum velocity variation $\mathcal{G}^v$. -/
def gainVelocityVar (α : ℝ) (A : ℝ → ℝ → ℝ) (V P' : ℝ → ℝ) (ρj ρj' dxv : ℝ) : ℝ :=
  α * (V (gainDensity A ρj ρj') - V ρj) - ρj * P' ρj * dxv

@[simp, grind =]
theorem gainVelocityVar_apply (α : ℝ) (A : ℝ → ℝ → ℝ) (V P' : ℝ → ℝ) (ρj ρj' dxv : ℝ) :
    gainVelocityVar α A V P' ρj ρj' dxv =
      α * (V (gainDensity A ρj ρj') - V ρj) - ρj * P' ρj * dxv := by rfl

/-- Loss-scenario continuum velocity variation $\mathcal{L}^v$. -/
def lossVelocityVar (α : ℝ) (A : ℝ → ℝ → ℝ) (V P' : ℝ → ℝ) (ρj ρj' dxv : ℝ) : ℝ :=
  α * (V (lossDensity A ρj ρj') - V ρj) - ρj * P' ρj * dxv

@[simp, grind =]
theorem lossVelocityVar_apply (α : ℝ) (A : ℝ → ℝ → ℝ) (V P' : ℝ → ℝ) (ρj ρj' dxv : ℝ) :
    lossVelocityVar α A V P' ρj ρj' dxv =
      α * (V (lossDensity A ρj ρj') - V ρj) - ρj * P' ρj * dxv := by rfl

private lemma discreteAccelJump_eq_intermediate {α β K l ds γ ρj ρPlus vp vStarMinus dxv : ℝ}
    {V : ℝ → ℝ} (hlds : 0 < l + ds) (hgap : 0 ≤ 1 / ρj - K / (l + ds))
    (hv : vStarMinus - vp = ((l + ds) / ρj) * dxv) :
    discreteAccelJump α β K l ds γ V ρj ρPlus vp vStarMinus =
      α * (V ρPlus - V ρj) -
        ((β / (l + ds) ^ γ) * (1 / ρj) * (1 / (1 / ρj - K / (l + ds)) ^ (γ + 1))) * dxv := by
  rw [discreteAccelJump_apply, hv, Real.rpow_neg hgap, ← one_div,
    Real.rpow_add hlds γ 1, Real.rpow_one]
  have hlds_ne : l + ds ≠ 0 := hlds.ne'
  have hpow_ne : (l + ds) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hlds γ).ne'
  have hsub : ((l + ds) / ρj * dxv) / ((l + ds) ^ γ * (l + ds)) =
      (1 / (l + ds) ^ γ) * (1 / ρj) * dxv := by field_simp [hlds_ne, hpow_ne]
  rw [hsub]; ring

/-- Classical ARZ ($K = 0$) identification of `discreteAccelJump` with `gainVelocityVar`. -/
theorem discreteAccelJump_arz_eq_gainVelocityVar {α β l ds γ ρj ρj' vp vStarMinus dxv : ℝ}
    {A : ℝ → ℝ → ℝ} {V : ℝ → ℝ} (hlds : 0 < l + ds) (hρj : 0 < ρj)
    (hv : vStarMinus - vp = ((l + ds) / ρj) * dxv) :
    discreteAccelJump α β 0 l ds γ V ρj (gainDensity A ρj ρj') vp vStarMinus =
      gainVelocityVar α A V (arzPressureDeriv β l ds γ) ρj ρj' dxv := by
  have hgap : 0 ≤ 1 / ρj - 0 / (l + ds) := by simp [hρj.le]
  rw [discreteAccelJump_eq_intermediate hlds hgap hv, zero_div, sub_zero,
    ← rho_mul_arzPressureDeriv_eq hρj, gainVelocityVar_apply]

/-- Classical ARZ ($K = 0$) identification of `discreteAccelJump` with `lossVelocityVar`. -/
theorem discreteAccelJump_arz_eq_lossVelocityVar {α β l ds γ ρj ρj' vp vStarMinus dxv : ℝ}
    {A : ℝ → ℝ → ℝ} {V : ℝ → ℝ} (hlds : 0 < l + ds) (hρj : 0 < ρj)
    (hv : vStarMinus - vp = ((l + ds) / ρj) * dxv) :
    discreteAccelJump α β 0 l ds γ V ρj (lossDensity A ρj ρj') vp vStarMinus =
      lossVelocityVar α A V (arzPressureDeriv β l ds γ) ρj ρj' dxv := by
  have hgap : 0 ≤ 1 / ρj - 0 / (l + ds) := by simp [hρj.le]
  rw [discreteAccelJump_eq_intermediate hlds hgap hv, zero_div, sub_zero,
    ← rho_mul_arzPressureDeriv_eq hρj, lossVelocityVar_apply]

/-- Modified ARZ ($K / (l + d_s) = 1 / \rho^{\max}$) identification with `gainVelocityVar`. -/
theorem discreteAccelJump_marz_eq_gainVelocityVar {α β K l ds γ ρmax ρj ρj' vp vStarMinus dxv : ℝ}
    {A : ℝ → ℝ → ℝ} {V : ℝ → ℝ} (hlds : 0 < l + ds) (hρj : 0 < ρj) (hρmax : ρj < ρmax)
    (hK : K / (l + ds) = 1 / ρmax) (hv : vStarMinus - vp = ((l + ds) / ρj) * dxv) :
    discreteAccelJump α β K l ds γ V ρj (gainDensity A ρj ρj') vp vStarMinus =
      gainVelocityVar α A V (marzPressureDeriv β l ds γ ρmax) ρj ρj' dxv := by
  have hgap : 0 ≤ 1 / ρj - K / (l + ds) := by
    rw [hK]; exact (sub_pos.mpr (one_div_lt_one_div_of_lt hρj hρmax)).le
  rw [discreteAccelJump_eq_intermediate hlds hgap hv, hK,
    ← rho_mul_marzPressureDeriv_eq hρj hρmax, gainVelocityVar_apply]

/-- Modified ARZ ($K / (l + d_s) = 1 / \rho^{\max}$) identification with `lossVelocityVar`. -/
theorem discreteAccelJump_marz_eq_lossVelocityVar {α β K l ds γ ρmax ρj ρj' vp vStarMinus dxv : ℝ}
    {A : ℝ → ℝ → ℝ} {V : ℝ → ℝ} (hlds : 0 < l + ds) (hρj : 0 < ρj) (hρmax : ρj < ρmax)
    (hK : K / (l + ds) = 1 / ρmax) (hv : vStarMinus - vp = ((l + ds) / ρj) * dxv) :
    discreteAccelJump α β K l ds γ V ρj (lossDensity A ρj ρj') vp vStarMinus =
      lossVelocityVar α A V (marzPressureDeriv β l ds γ ρmax) ρj ρj' dxv := by
  have hgap : 0 ≤ 1 / ρj - K / (l + ds) := by
    rw [hK]; exact (sub_pos.mpr (one_div_lt_one_div_of_lt hρj hρmax)).le
  rw [discreteAccelJump_eq_intermediate hlds hgap hv, hK,
    ← rho_mul_marzPressureDeriv_eq hρj hρmax, lossVelocityVar_apply]

/-! ### Stochastic Bernoulli expectation, $\Delta t \to 0^+$ limit, and Model 1 equation -/

/-- Canonical independent Bernoulli product PMF on `Bool × Bool` for $p_G, p_L \in [0, 1]$. -/
noncomputable def bernoulliPairPMF (pG pL : I) : PMF (Bool × Bool) :=
  ((bernoulliMeasure true false pG).prod (bernoulliMeasure true false pL)).toPMF

@[simp]
theorem bernoulliPairPMF_toMeasure (pG pL : I) :
    (bernoulliPairPMF pG pL).toMeasure =
      (bernoulliMeasure true false pG).prod (bernoulliMeasure true false pL) :=
  Measure.toPMF_toMeasure _

private lemma tendsto_affine_step_sub_div (u0 drift : ℝ) {r : ℝ → ℝ}
    (hr : r =o[nhdsWithin (0 : ℝ) (Ioi 0)] id) :
    Tendsto (fun Δt ↦ (u0 + Δt * drift + r Δt - u0) / Δt)
      (nhdsWithin 0 (Ioi 0)) (nhds drift) := by
  have hr0 : Tendsto (fun Δt : ℝ ↦ r Δt / Δt) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa only [id_eq] using hr.tendsto_div_nhds_zero
  have hsum : Tendsto (fun Δt : ℝ ↦ drift + r Δt / Δt) (nhdsWithin 0 (Ioi 0)) (nhds drift) := by
    simpa only [add_zero] using tendsto_const_nhds.add hr0
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δt hΔt
  have hne : Δt ≠ 0 := (mem_Ioi.mp hΔt).ne'
  field_simp [hne]; ring

/-- Two-event stochastic velocity step $\tilde{v}_j(x, t + \Delta t; X, Y)$ with remainder $r$. -/
def stochVelocityStep (α : ℝ) (Vj P' : ℝ → ℝ) (ρj vj dxv Gv Lv : ℝ) (r : ℝ → ℝ) (Δt : ℝ)
    (X Y : Bool) : ℝ :=
  vj + Δt * (-(vj - ρj * P' ρj) * dxv + α * (Vj ρj - vj) +
    (if X then 1 else 0) * Gv + (if Y then 1 else 0) * Lv) + r Δt

@[simp, grind =]
theorem stochVelocityStep_apply (α : ℝ) (Vj P' : ℝ → ℝ) (ρj vj dxv Gv Lv : ℝ) (r : ℝ → ℝ) (Δt : ℝ)
    (X Y : Bool) :
    stochVelocityStep α Vj P' ρj vj dxv Gv Lv r Δt X Y =
      vj + Δt * (-(vj - ρj * P' ρj) * dxv + α * (Vj ρj - vj) +
        (if X then 1 else 0) * Gv + (if Y then 1 else 0) * Lv) + r Δt := by rfl

/-- Expected velocity step $\mathbb{E}[\tilde{v}_j(x, t + \Delta t; X, Y)]$. -/
def expectedVelocityStep (α : ℝ) (Vj P' : ℝ → ℝ) (ρj vj dxv pG pL Gv Lv : ℝ) (r : ℝ → ℝ)
    (Δt : ℝ) : ℝ :=
  vj + Δt * (-(vj - ρj * P' ρj) * dxv + α * (Vj ρj - vj) + pG * Gv + pL * Lv) + r Δt

@[simp, grind =]
theorem expectedVelocityStep_apply (α : ℝ) (Vj P' : ℝ → ℝ) (ρj vj dxv pG pL Gv Lv : ℝ)
    (r : ℝ → ℝ) (Δt : ℝ) :
    expectedVelocityStep α Vj P' ρj vj dxv pG pL Gv Lv r Δt =
      vj + Δt * (-(vj - ρj * P' ρj) * dxv + α * (Vj ρj - vj) + pG * Gv + pL * Lv) + r Δt := by rfl

/-- Exact Bernoulli expectation of `stochVelocityStep` under `bernoulliPairPMF`. -/
theorem integral_stochVelocityStep_bernoulliPairPMF (pG pL : I) (α : ℝ) (Vj P' : ℝ → ℝ)
    (ρj vj dxv Gv Lv : ℝ) (r : ℝ → ℝ) (Δt : ℝ) :
    (∫ z : Bool × Bool, stochVelocityStep α Vj P' ρj vj dxv Gv Lv r Δt z.1 z.2
        ∂(bernoulliPairPMF pG pL).toMeasure) =
      expectedVelocityStep α Vj P' ρj vj dxv (pG : ℝ) (pL : ℝ) Gv Lv r Δt := by
  rw [bernoulliPairPMF_toMeasure, integral_prod _ Integrable.of_finite]
  simp only [integral_bernoulliMeasure, stochVelocityStep_apply, expectedVelocityStep_apply,
    smul_eq_mul, ↓reduceIte, Bool.false_eq_true]; ring

/-- Right-derivative continuum limit as $\Delta t \to 0^+$ for `expectedVelocityStep`. -/
theorem tendsto_expectedVelocityStep_sub_div (α : ℝ) (Vj P' : ℝ → ℝ) (ρj vj dxv pG pL Gv Lv : ℝ)
    {r : ℝ → ℝ} (hr : r =o[nhdsWithin (0 : ℝ) (Ioi 0)] id) :
    Tendsto (fun Δt ↦ (expectedVelocityStep α Vj P' ρj vj dxv pG pL Gv Lv r Δt - vj) / Δt)
      (nhdsWithin 0 (Ioi 0))
      (nhds (-(vj - ρj * P' ρj) * dxv + α * (Vj ρj - vj) + pG * Gv + pL * Lv)) := by
  simp_rw [expectedVelocityStep_apply]
  exact tendsto_affine_step_sub_div vj _ hr

/-- Multi-lane algebraic rearrangement producing the Model 1 velocity equation with $C_j, R_j$. -/
theorem model1_velocity_rhs_rearrangement {J : ℕ} (α : ℝ) (prob : Fin J → Fin J → ℝ)
    (A : ℝ → ℝ → ℝ) (V : Fin J → ℝ → ℝ) (P' : ℝ → ℝ) (ρ v : Fin J → ℝ) (j : Fin J) (dxv : ℝ) :
    -(v j - ρ j * P' (ρ j)) * dxv + α * (V j (ρ j) - v j) +
        ∑ j' ∈ interactingLanes j,
          (prob j' j * gainVelocityVar α A (V j) P' (ρ j) (ρ j') dxv +
            prob j j' * lossVelocityVar α A (V j) P' (ρ j) (ρ j') dxv) =
      -(v j - ρ j * P' (ρ j) * (1 - convectiveCoupling prob j)) * dxv +
        α * (V j (ρ j) - v j + relaxationShift prob A V ρ j) := by
  have hsum :
      ∑ j' ∈ interactingLanes j,
          (prob j' j * gainVelocityVar α A (V j) P' (ρ j) (ρ j') dxv +
            prob j j' * lossVelocityVar α A (V j) P' (ρ j) (ρ j') dxv) =
        α * relaxationShift prob A V ρ j -
          convectiveCoupling prob j * (ρ j * P' (ρ j) * dxv) := by
    rw [relaxationShift_apply, convectiveCoupling_apply, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [gainVelocityVar_apply, lossVelocityVar_apply]; ring
  rw [hsum]; ring

/-! ### Microscopic generalized-momentum jump and derivation of Model 2 -/

/-- Discrete generalized-momentum jump $\Delta y_j^{p_n^j} = y(\rho^+, v_p) - y(\rho^-, v_p)$. -/
def discreteMomentumJump (P : ℝ → ℝ) (ρMinus ρPlus vp : ℝ) : ℝ :=
  localGenMomentum P ρPlus vp - localGenMomentum P ρMinus vp

@[simp, grind =]
theorem discreteMomentumJump_apply (P : ℝ → ℝ) (ρMinus ρPlus vp : ℝ) :
    discreteMomentumJump P ρMinus ρPlus vp =
      localGenMomentum P ρPlus vp - localGenMomentum P ρMinus vp := by rfl

/-- Under (V1) and (V2) — without needing (V3) — the jump in `localGenMomentum` equals
`discreteMomentumJump`. -/
theorem localGenMomentum_jump_eq_discreteMomentumJump (P : ℝ → ℝ)
    {l ds xpMinus xpPlus xStarMinus xStarPlus vpMinus vpPlus : ℝ}
    (hV1 : xpPlus = xpMinus) (hV2 : vpPlus = vpMinus) :
    localGenMomentum P (localDiscreteDensity l ds (xStarPlus - xpPlus)) vpPlus -
        localGenMomentum P (localDiscreteDensity l ds (xStarMinus - xpMinus)) vpMinus =
      discreteMomentumJump P (localDiscreteDensity l ds (xStarMinus - xpMinus))
        (localDiscreteDensity l ds (xStarPlus - xpMinus)) vpMinus := by
  rw [hV1, hV2, discreteMomentumJump_apply]

/-- Gain-scenario continuum generalized-momentum variation $\mathcal{G}^y$. -/
def gainMomentumVar (A : ℝ → ℝ → ℝ) (P : ℝ → ℝ) (ρj ρj' vj : ℝ) : ℝ :=
  macroGenMomentum P (gainDensity A ρj ρj') vj - macroGenMomentum P ρj vj

@[simp, grind =]
theorem gainMomentumVar_apply (A : ℝ → ℝ → ℝ) (P : ℝ → ℝ) (ρj ρj' vj : ℝ) :
    gainMomentumVar A P ρj ρj' vj =
      macroGenMomentum P (gainDensity A ρj ρj') vj - macroGenMomentum P ρj vj := by rfl

/-- Loss-scenario continuum generalized-momentum variation $\mathcal{L}^y$. -/
def lossMomentumVar (A : ℝ → ℝ → ℝ) (P : ℝ → ℝ) (ρj ρj' vj : ℝ) : ℝ :=
  macroGenMomentum P (lossDensity A ρj ρj') vj - macroGenMomentum P ρj vj

@[simp, grind =]
theorem lossMomentumVar_apply (A : ℝ → ℝ → ℝ) (P : ℝ → ℝ) (ρj ρj' vj : ℝ) :
    lossMomentumVar A P ρj ρj' vj =
      macroGenMomentum P (lossDensity A ρj ρj') vj - macroGenMomentum P ρj vj := by rfl

/-- `discreteMomentumJump` equals `gainMomentumVar` and `lossMomentumVar` in the two scenarios. -/
theorem discreteMomentumJump_gain_and_loss_eq (A : ℝ → ℝ → ℝ) (P : ℝ → ℝ) (ρj ρj' vj : ℝ) :
    discreteMomentumJump P ρj (gainDensity A ρj ρj') vj = gainMomentumVar A P ρj ρj' vj ∧
      discreteMomentumJump P ρj (lossDensity A ρj ρj') vj = lossMomentumVar A P ρj ρj' vj := by
  simp [discreteMomentumJump_apply, gainMomentumVar_apply, lossMomentumVar_apply]

/-- Generalized-momentum jump under (V1), (V2), (V4) (without needing V3). -/
theorem localGenMomentum_jump_gainInsertedPosition (P : ℝ → ℝ) {l ds xpMinus xpPlus xsMinus
    vpMinus vpPlus ρj' : ℝ} {lam : ℝ → ℝ} (hV1 : xpPlus = xpMinus) (hV2 : vpPlus = vpMinus)
    (hlds : l + ds ≠ 0) (hgap : xsMinus - xpMinus ≠ 0) :
    let xnPlus := gainInsertedPosition l ds (lam ρj') xpMinus xsMinus
    let ρj := localDiscreteDensity l ds (xsMinus - xpMinus)
    localGenMomentum P (localDiscreteDensity l ds (xnPlus - xpPlus)) vpPlus -
        localGenMomentum P ρj vpMinus =
      gainMomentumVar (densityAmplification lam) P ρj ρj' vpMinus := by
  dsimp only
  rw [localGenMomentum_jump_eq_discreteMomentumJump P hV1 hV2,
    localDiscreteDensity_gainInsertedPosition hlds hgap,
    (discreteMomentumJump_gain_and_loss_eq _ _ _ _ _).1]

/-- Two-event stochastic generalized-momentum step $\tilde{y}_j(x, t + \Delta t; X, Y)$. -/
def stochMomentumStep (α : ℝ) (Vj : ℝ → ℝ) (ρj vj yj dxyv Gy Ly : ℝ) (r : ℝ → ℝ) (Δt : ℝ)
    (X Y : Bool) : ℝ :=
  yj + Δt * (-dxyv + α * ρj * (Vj ρj - vj) +
    (if X then 1 else 0) * Gy + (if Y then 1 else 0) * Ly) + r Δt

@[simp, grind =]
theorem stochMomentumStep_apply (α : ℝ) (Vj : ℝ → ℝ) (ρj vj yj dxyv Gy Ly : ℝ) (r : ℝ → ℝ) (Δt : ℝ)
    (X Y : Bool) :
    stochMomentumStep α Vj ρj vj yj dxyv Gy Ly r Δt X Y =
      yj + Δt * (-dxyv + α * ρj * (Vj ρj - vj) +
        (if X then 1 else 0) * Gy + (if Y then 1 else 0) * Ly) + r Δt := by rfl

/-- Expected generalized-momentum step $\mathbb{E}[\tilde{y}_j(x, t + \Delta t; X, Y)]$. -/
def expectedMomentumStep (α : ℝ) (Vj : ℝ → ℝ) (ρj vj yj dxyv pG pL Gy Ly : ℝ) (r : ℝ → ℝ)
    (Δt : ℝ) : ℝ :=
  yj + Δt * (-dxyv + α * ρj * (Vj ρj - vj) + pG * Gy + pL * Ly) + r Δt

@[simp, grind =]
theorem expectedMomentumStep_apply (α : ℝ) (Vj : ℝ → ℝ) (ρj vj yj dxyv pG pL Gy Ly : ℝ)
    (r : ℝ → ℝ) (Δt : ℝ) :
    expectedMomentumStep α Vj ρj vj yj dxyv pG pL Gy Ly r Δt =
      yj + Δt * (-dxyv + α * ρj * (Vj ρj - vj) + pG * Gy + pL * Ly) + r Δt := by rfl

/-- Exact Bernoulli expectation of `stochMomentumStep` under `bernoulliPairPMF`. -/
theorem integral_stochMomentumStep_bernoulliPairPMF (pG pL : I) (α : ℝ) (Vj : ℝ → ℝ)
    (ρj vj yj dxyv Gy Ly : ℝ) (r : ℝ → ℝ) (Δt : ℝ) :
    (∫ z : Bool × Bool, stochMomentumStep α Vj ρj vj yj dxyv Gy Ly r Δt z.1 z.2
        ∂(bernoulliPairPMF pG pL).toMeasure) =
      expectedMomentumStep α Vj ρj vj yj dxyv (pG : ℝ) (pL : ℝ) Gy Ly r Δt := by
  rw [bernoulliPairPMF_toMeasure, integral_prod _ Integrable.of_finite]
  simp only [integral_bernoulliMeasure, stochMomentumStep_apply, expectedMomentumStep_apply,
    smul_eq_mul, ↓reduceIte, Bool.false_eq_true]; ring

/-- Right-derivative continuum limit as $\Delta t \to 0^+$ for `expectedMomentumStep`. -/
theorem tendsto_expectedMomentumStep_sub_div (α : ℝ) (Vj : ℝ → ℝ) (ρj vj yj dxyv pG pL Gy Ly : ℝ)
    {r : ℝ → ℝ} (hr : r =o[nhdsWithin (0 : ℝ) (Ioi 0)] id) :
    Tendsto (fun Δt ↦ (expectedMomentumStep α Vj ρj vj yj dxyv pG pL Gy Ly r Δt - yj) / Δt)
      (nhdsWithin 0 (Ioi 0)) (nhds (-dxyv + α * ρj * (Vj ρj - vj) + pG * Gy + pL * Ly)) := by
  simp_rw [expectedMomentumStep_apply]
  exact tendsto_affine_step_sub_div yj _ hr

/-- Conservative mass-flux identity $y_j - \rho_j P(\rho_j) = \rho_j v_j$. -/
theorem macroGenMomentum_sub_mul_pressure (P : ℝ → ℝ) (ρj vj : ℝ) :
    macroGenMomentum P ρj vj - ρj * P ρj = ρj * vj := by
  rw [macroGenMomentum_apply]; ring

/-- Conservative momentum-flux identity $y_j^2 / \rho_j - y_j P(\rho_j) = y_j v_j$ for
$\rho_j \ne 0$. -/
theorem macroGenMomentum_flux_eq (P : ℝ → ℝ) {ρj : ℝ} (hρj : ρj ≠ 0) (vj : ℝ) :
    (macroGenMomentum P ρj vj) ^ 2 / ρj - macroGenMomentum P ρj vj * P ρj =
      macroGenMomentum P ρj vj * vj := by
  have hfactor : (macroGenMomentum P ρj vj) ^ 2 / ρj - macroGenMomentum P ρj vj * P ρj =
      macroGenMomentum P ρj vj * (macroGenMomentum P ρj vj / ρj - P ρj) := by ring
  rw [hfactor, velocity_of_macroGenMomentum P hρj vj]

/-- Conservative relaxation identity $\alpha \rho_j (V_j(\rho_j) - y_j / \rho_j + P(\rho_j)) =
\alpha \rho_j (V_j(\rho_j) - v_j)$ ($\rho_j \ne 0$). -/
theorem macroGenMomentum_relaxation_eq (α : ℝ) (Vj P : ℝ → ℝ) {ρj : ℝ} (hρj : ρj ≠ 0) (vj : ℝ) :
    α * ρj * (Vj ρj - macroGenMomentum P ρj vj / ρj + P ρj) = α * ρj * (Vj ρj - vj) := by
  have hsub : Vj ρj - macroGenMomentum P ρj vj / ρj + P ρj =
      Vj ρj - (macroGenMomentum P ρj vj / ρj - P ρj) := by ring
  rw [hsub, velocity_of_macroGenMomentum P hρj vj]

/-- Summing $\pi^{j' \to j} \mathcal{G}^y + \pi^{j \to j'} \mathcal{L}^y$ over $j' \in T_j$ equals
`momentumSource`. -/
theorem sum_momentumVar_eq_momentumSource {J : ℕ} (prob : Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (P : ℝ → ℝ) (ρ v : Fin J → ℝ) (j : Fin J) :
    ∑ j' ∈ interactingLanes j,
        (prob j' j * gainMomentumVar A P (ρ j) (ρ j') (v j) +
          prob j j' * lossMomentumVar A P (ρ j) (ρ j') (v j)) =
      momentumSource prob A P ρ v j := by
  simp [momentumSource_apply, gainMomentumVar_apply, lossMomentumVar_apply]

/-! ### Classical PDE solution predicates and smooth Model 2 equivalence -/

/-- Classical pointwise PDE predicate for Model 1 on $\Omega \subseteq \mathbb{R} \times
\mathbb{R}$, guarding partial differentiability in $t$ and $x$. -/
def SatisfiesModel1PDE {J : ℕ} (ν α : ℝ) (prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → ℝ)
    (A : ℝ → ℝ → ℝ) (V : Fin J → ℝ → ℝ) (P' : ℝ → ℝ) (Ω : Set (ℝ × ℝ))
    (ρ v : ℝ × ℝ → Fin J → ℝ) : Prop :=
  ∀ p ∈ Ω, ∀ j : Fin J,
    let π := prob (ρ p) (v p)
    DifferentiableAt ℝ (fun s ↦ ρ (s, p.2) j) p.1 ∧ DifferentiableAt ℝ (fun ξ ↦ ρ (p.1, ξ) j) p.2 ∧
    DifferentiableAt ℝ (fun s ↦ v (s, p.2) j) p.1 ∧ DifferentiableAt ℝ (fun ξ ↦ v (p.1, ξ) j) p.2 ∧
    deriv (fun s ↦ ρ (s, p.2) j) p.1 + v p j * deriv (fun ξ ↦ ρ (p.1, ξ) j) p.2 +
        ρ p j * deriv (fun ξ ↦ v (p.1, ξ) j) p.2 = ν * massSource π A (ρ p) j ∧
    deriv (fun s ↦ v (s, p.2) j) p.1 + (v p j - ρ p j * P' (ρ p j) * (1 - convectiveCoupling π j)) *
        deriv (fun ξ ↦ v (p.1, ξ) j) p.2 = α * (V j (ρ p j) - v p j + relaxationShift π A V (ρ p) j)

@[simp, grind =]
theorem satisfiesModel1PDE_iff {J : ℕ} (ν α : ℝ)
    (prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (V : Fin J → ℝ → ℝ) (P' : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (ρ v : ℝ × ℝ → Fin J → ℝ) :
    SatisfiesModel1PDE ν α prob A V P' Ω ρ v ↔ ∀ p ∈ Ω, ∀ j : Fin J,
      let π := prob (ρ p) (v p)
      DifferentiableAt ℝ (fun s ↦ ρ (s, p.2) j) p.1 ∧
      DifferentiableAt ℝ (fun ξ ↦ ρ (p.1, ξ) j) p.2 ∧
      DifferentiableAt ℝ (fun s ↦ v (s, p.2) j) p.1 ∧
      DifferentiableAt ℝ (fun ξ ↦ v (p.1, ξ) j) p.2 ∧
      deriv (fun s ↦ ρ (s, p.2) j) p.1 + v p j * deriv (fun ξ ↦ ρ (p.1, ξ) j) p.2 +
          ρ p j * deriv (fun ξ ↦ v (p.1, ξ) j) p.2 = ν * massSource π A (ρ p) j ∧
      deriv (fun s ↦ v (s, p.2) j) p.1 +
          (v p j - ρ p j * P' (ρ p j) * (1 - convectiveCoupling π j)) *
            deriv (fun ξ ↦ v (p.1, ξ) j) p.2 =
        α * (V j (ρ p j) - v p j + relaxationShift π A V (ρ p) j) := by rfl

/-- Classical pointwise PDE predicate for non-conservative Model 2 in $(\rho, v)$ on $\Omega$,
guarding nonzero density and partial differentiability. -/
def SatisfiesModel2NonconservativePDE {J : ℕ} (ν α : ℝ)
    (prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (V : Fin J → ℝ → ℝ) (P P' : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (ρ v : ℝ × ℝ → Fin J → ℝ) : Prop :=
  ∀ p ∈ Ω, ∀ j : Fin J,
    let π := prob (ρ p) (v p)
    ρ p j ≠ 0 ∧
    DifferentiableAt ℝ (fun s ↦ ρ (s, p.2) j) p.1 ∧ DifferentiableAt ℝ (fun ξ ↦ ρ (p.1, ξ) j) p.2 ∧
    DifferentiableAt ℝ (fun s ↦ v (s, p.2) j) p.1 ∧ DifferentiableAt ℝ (fun ξ ↦ v (p.1, ξ) j) p.2 ∧
    deriv (fun s ↦ ρ (s, p.2) j) p.1 + v p j * deriv (fun ξ ↦ ρ (p.1, ξ) j) p.2 +
        ρ p j * deriv (fun ξ ↦ v (p.1, ξ) j) p.2 = ν * massSource π A (ρ p) j ∧
    deriv (fun s ↦ v (s, p.2) j) p.1 + (v p j - ρ p j * P' (ρ p j)) *
        deriv (fun ξ ↦ v (p.1, ξ) j) p.2 =
      α * (V j (ρ p j) - v p j) + momentumSource π A P (ρ p) (v p) j / ρ p j -
        ν * massSource π A (ρ p) j * (P' (ρ p j) + (v p j + P (ρ p j)) / ρ p j)

@[simp, grind =]
theorem satisfiesModel2NonconservativePDE_iff {J : ℕ} (ν α : ℝ)
    (prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (V : Fin J → ℝ → ℝ) (P P' : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (ρ v : ℝ × ℝ → Fin J → ℝ) :
    SatisfiesModel2NonconservativePDE ν α prob A V P P' Ω ρ v ↔ ∀ p ∈ Ω, ∀ j : Fin J,
      let π := prob (ρ p) (v p)
      ρ p j ≠ 0 ∧ DifferentiableAt ℝ (fun s ↦ ρ (s, p.2) j) p.1 ∧
      DifferentiableAt ℝ (fun ξ ↦ ρ (p.1, ξ) j) p.2 ∧
      DifferentiableAt ℝ (fun s ↦ v (s, p.2) j) p.1 ∧
      DifferentiableAt ℝ (fun ξ ↦ v (p.1, ξ) j) p.2 ∧
      deriv (fun s ↦ ρ (s, p.2) j) p.1 + v p j * deriv (fun ξ ↦ ρ (p.1, ξ) j) p.2 +
          ρ p j * deriv (fun ξ ↦ v (p.1, ξ) j) p.2 = ν * massSource π A (ρ p) j ∧
      deriv (fun s ↦ v (s, p.2) j) p.1 +
          (v p j - ρ p j * P' (ρ p j)) * deriv (fun ξ ↦ v (p.1, ξ) j) p.2 =
        α * (V j (ρ p j) - v p j) + momentumSource π A P (ρ p) (v p) j / ρ p j -
          ν * massSource π A (ρ p) j * (P' (ρ p j) + (v p j + P (ρ p j)) / ρ p j) := by rfl

/-- Classical pointwise PDE predicate for conservative Model 2 in $W_j = (\rho_j, y_j)$ on
$\Omega$, guarding nonzero lane densities and differentiability of states and fluxes. -/
def SatisfiesModel2ConservativePDE {J : ℕ} (ν α : ℝ)
    (prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (V : Fin J → ℝ → ℝ) (P : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (ρ y : ℝ × ℝ → Fin J → ℝ) : Prop :=
  ∀ p ∈ Ω, (∀ k : Fin J, ρ p k ≠ 0) ∧ ∀ j : Fin J,
    let vRec : Fin J → ℝ := fun k ↦ y p k / ρ p k - P (ρ p k)
    let π := prob (ρ p) vRec
    DifferentiableAt ℝ (fun s ↦ ρ (s, p.2) j) p.1 ∧ DifferentiableAt ℝ (fun ξ ↦ ρ (p.1, ξ) j) p.2 ∧
    DifferentiableAt ℝ (fun ξ ↦ y (p.1, ξ) j - ρ (p.1, ξ) j * P (ρ (p.1, ξ) j)) p.2 ∧
    DifferentiableAt ℝ (fun s ↦ y (s, p.2) j) p.1 ∧
    DifferentiableAt ℝ
      (fun ξ ↦ (y (p.1, ξ) j) ^ 2 / ρ (p.1, ξ) j - y (p.1, ξ) j * P (ρ (p.1, ξ) j)) p.2 ∧
    deriv (fun s ↦ ρ (s, p.2) j) p.1 +
        deriv (fun ξ ↦ y (p.1, ξ) j - ρ (p.1, ξ) j * P (ρ (p.1, ξ) j)) p.2 =
      ν * massSource π A (ρ p) j ∧
    deriv (fun s ↦ y (s, p.2) j) p.1 +
        deriv (fun ξ ↦ (y (p.1, ξ) j) ^ 2 / ρ (p.1, ξ) j - y (p.1, ξ) j * P (ρ (p.1, ξ) j)) p.2 =
      α * ρ p j * (V j (ρ p j) - y p j / ρ p j + P (ρ p j)) + momentumSource π A P (ρ p) vRec j

@[simp, grind =]
theorem satisfiesModel2ConservativePDE_iff {J : ℕ} (ν α : ℝ)
    (prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (V : Fin J → ℝ → ℝ) (P : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (ρ y : ℝ × ℝ → Fin J → ℝ) :
    SatisfiesModel2ConservativePDE ν α prob A V P Ω ρ y ↔
      ∀ p ∈ Ω, (∀ k : Fin J, ρ p k ≠ 0) ∧ ∀ j : Fin J,
        let vRec : Fin J → ℝ := fun k ↦ y p k / ρ p k - P (ρ p k)
        let π := prob (ρ p) vRec
        DifferentiableAt ℝ (fun s ↦ ρ (s, p.2) j) p.1 ∧
        DifferentiableAt ℝ (fun ξ ↦ ρ (p.1, ξ) j) p.2 ∧
        DifferentiableAt ℝ (fun ξ ↦ y (p.1, ξ) j - ρ (p.1, ξ) j * P (ρ (p.1, ξ) j)) p.2 ∧
        DifferentiableAt ℝ (fun s ↦ y (s, p.2) j) p.1 ∧
        DifferentiableAt ℝ
          (fun ξ ↦ (y (p.1, ξ) j) ^ 2 / ρ (p.1, ξ) j - y (p.1, ξ) j * P (ρ (p.1, ξ) j)) p.2 ∧
        deriv (fun s ↦ ρ (s, p.2) j) p.1 +
            deriv (fun ξ ↦ y (p.1, ξ) j - ρ (p.1, ξ) j * P (ρ (p.1, ξ) j)) p.2 =
          ν * massSource π A (ρ p) j ∧
        deriv (fun s ↦ y (s, p.2) j) p.1 +
            deriv (fun ξ ↦
              (y (p.1, ξ) j) ^ 2 / ρ (p.1, ξ) j - y (p.1, ξ) j * P (ρ (p.1, ξ) j)) p.2 =
          α * ρ p j * (V j (ρ p j) - y p j / ρ p j + P (ρ p j)) +
            momentumSource π A P (ρ p) vRec j := by rfl

private lemma hasDerivAt_macroGenMomentum_comp {P ρf vf : ℝ → ℝ} {z dtρ dtv P'val : ℝ}
    (hρ : HasDerivAt ρf dtρ z) (hv : HasDerivAt vf dtv z) (hP : HasDerivAt P P'val (ρf z)) :
    HasDerivAt (fun s ↦ macroGenMomentum P (ρf s) (vf s))
      (ρf z * dtv + (vf z + P (ρf z) + ρf z * P'val) * dtρ) z := by
  simp_rw [macroGenMomentum_apply]
  have hPcomp : HasDerivAt (fun s ↦ P (ρf s)) (P'val * dtρ) z := hP.comp z hρ
  have hsum : HasDerivAt (fun s ↦ vf s + P (ρf s)) (dtv + P'val * dtρ) z := hv.add hPcomp
  have hmul : HasDerivAt (fun s ↦ ρf s * (vf s + P (ρf s)))
      (dtρ * (vf z + P (ρf z)) + ρf z * (dtv + P'val * dtρ)) z := hρ.mul hsum
  exact hmul.congr_deriv (by ring)

private lemma hasDerivAt_conservativeFlux2_comp {P ρf vf : ℝ → ℝ} {z dxρ dxv P'val : ℝ}
    (hρ0 : ρf z ≠ 0) (hρ : HasDerivAt ρf dxρ z) (hv : HasDerivAt vf dxv z)
    (hP : HasDerivAt P P'val (ρf z)) :
    HasDerivAt
      (fun ξ ↦ (macroGenMomentum P (ρf ξ) (vf ξ)) ^ 2 / ρf ξ -
        macroGenMomentum P (ρf ξ) (vf ξ) * P (ρf ξ))
      ((2 * vf z + P (ρf z)) * ρf z * dxv +
        vf z * (vf z + P (ρf z) + ρf z * P'val) * dxρ) z := by
  set y := fun ξ ↦ macroGenMomentum P (ρf ξ) (vf ξ)
  set dxy := ρf z * dxv + (vf z + P (ρf z) + ρf z * P'val) * dxρ
  have hy : HasDerivAt y dxy z := hasDerivAt_macroGenMomentum_comp hρ hv hP
  have hy0 : y z = ρf z * (vf z + P (ρf z)) := macroGenMomentum_apply P (ρf z) (vf z)
  have hsq : HasDerivAt (fun ξ ↦ (y ξ) ^ 2) (2 * y z * dxy) z := by
    have hp := hy.pow 2
    have hfn : ((y ^ 2 : ℝ → ℝ)) = fun ξ ↦ (y ξ) ^ 2 := rfl
    rw [hfn] at hp; exact hp.congr_deriv (by ring)
  have hquot : HasDerivAt (fun ξ ↦ (y ξ) ^ 2 / ρf ξ)
      ((2 * y z * dxy * ρf z - (y z) ^ 2 * dxρ) / (ρf z) ^ 2) z := hsq.div hρ hρ0
  have hPcomp : HasDerivAt (fun ξ ↦ P (ρf ξ)) (P'val * dxρ) z := hP.comp z hρ
  have hprod : HasDerivAt (fun ξ ↦ y ξ * P (ρf ξ)) (dxy * P (ρf z) + y z * (P'val * dxρ)) z :=
    hy.mul hPcomp
  have hsub : HasDerivAt (fun ξ ↦ (y ξ) ^ 2 / ρf ξ - y ξ * P (ρf ξ))
      (((2 * y z * dxy * ρf z - (y z) ^ 2 * dxρ) / (ρf z) ^ 2) -
        (dxy * P (ρf z) + y z * (P'val * dxρ))) z := hquot.sub hprod
  refine hsub.congr_deriv ?_
  rw [hy0]; dsimp only [dxy]; field_simp [hρ0]; ring

/-- General smooth equivalence of Model 2 under pointwise pressure differentiability on $\Omega$
(covering both classical ARZ and modified MARZ pressure laws). -/
theorem satisfiesModel2ConservativePDE_iff_nonconservative_of_hasDerivAt {J : ℕ} (ν α : ℝ)
    (prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (V : Fin J → ℝ → ℝ) (P P' : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (ρ v : ℝ × ℝ → Fin J → ℝ)
    (hρ_ne : ∀ p ∈ Ω, ∀ j : Fin J, ρ p j ≠ 0)
    (hρ_t : ∀ p ∈ Ω, ∀ j : Fin J, DifferentiableAt ℝ (fun s ↦ ρ (s, p.2) j) p.1)
    (hρ_x : ∀ p ∈ Ω, ∀ j : Fin J, DifferentiableAt ℝ (fun ξ ↦ ρ (p.1, ξ) j) p.2)
    (hv_t : ∀ p ∈ Ω, ∀ j : Fin J, DifferentiableAt ℝ (fun s ↦ v (s, p.2) j) p.1)
    (hv_x : ∀ p ∈ Ω, ∀ j : Fin J, DifferentiableAt ℝ (fun ξ ↦ v (p.1, ξ) j) p.2)
    (hP : ∀ p ∈ Ω, ∀ j : Fin J, HasDerivAt P (P' (ρ p j)) (ρ p j)) :
    SatisfiesModel2ConservativePDE ν α prob A V P Ω ρ
        (fun p j ↦ macroGenMomentum P (ρ p j) (v p j)) ↔
      SatisfiesModel2NonconservativePDE ν α prob A V P P' Ω ρ v := by
  let y : ℝ × ℝ → Fin J → ℝ := fun p j ↦ macroGenMomentum P (ρ p j) (v p j)
  have hvRec_eq : ∀ p ∈ Ω, (fun k ↦ y p k / ρ p k - P (ρ p k)) = v p := fun p hp ↦ by
    ext k; exact velocity_of_macroGenMomentum P (hρ_ne p hp k) (v p k)
  have hflux1_eq : ∀ (t : ℝ) (j : Fin J),
      (fun ξ ↦ y (t, ξ) j - ρ (t, ξ) j * P (ρ (t, ξ) j)) = fun ξ ↦ ρ (t, ξ) j * v (t, ξ) j :=
    fun t j ↦ by ext ξ; exact macroGenMomentum_sub_mul_pressure P (ρ (t, ξ) j) (v (t, ξ) j)
  constructor
  · intro hcons p hp j
    rcases hcons p hp with ⟨_, hj⟩
    specialize hj j; dsimp only at hj; rw [hvRec_eq p hp] at hj
    rcases hj with ⟨_, _, _, _, _, hmass_cons, hmom_cons⟩
    have hρ0 := hρ_ne p hp j
    have hdF1 : HasDerivAt (fun ξ ↦ y (p.1, ξ) j - ρ (p.1, ξ) j * P (ρ (p.1, ξ) j))
        (deriv (fun ξ ↦ ρ (p.1, ξ) j) p.2 * v p j +
          ρ p j * deriv (fun ξ ↦ v (p.1, ξ) j) p.2) p.2 := by
      rw [hflux1_eq p.1 j]; exact (hρ_x p hp j).hasDerivAt.mul (hv_x p hp j).hasDerivAt
    have hmass_nc :
        deriv (fun s ↦ ρ (s, p.2) j) p.1 + v p j * deriv (fun ξ ↦ ρ (p.1, ξ) j) p.2 +
          ρ p j * deriv (fun ξ ↦ v (p.1, ξ) j) p.2 =
        ν * massSource (prob (ρ p) (v p)) A (ρ p) j := by
      rw [hdF1.deriv] at hmass_cons; linarith
    rw [(hasDerivAt_macroGenMomentum_comp (hρ_t p hp j).hasDerivAt
          (hv_t p hp j).hasDerivAt (hP p hp j)).deriv,
        (hasDerivAt_conservativeFlux2_comp hρ0 (hρ_x p hp j).hasDerivAt
          (hv_x p hp j).hasDerivAt (hP p hp j)).deriv,
        macroGenMomentum_relaxation_eq α (V j) P hρ0 (v p j)] at hmom_cons
    refine ⟨hρ0, hρ_t p hp j, hρ_x p hp j, hv_t p hp j, hv_x p hp j, hmass_nc, ?_⟩
    have hlin :
        ρ p j * (deriv (fun s ↦ v (s, p.2) j) p.1 +
            (v p j - ρ p j * P' (ρ p j)) * deriv (fun ξ ↦ v (p.1, ξ) j) p.2) =
          α * ρ p j * (V j (ρ p j) - v p j) +
            momentumSource (prob (ρ p) (v p)) A P (ρ p) (v p) j -
            ν * massSource (prob (ρ p) (v p)) A (ρ p) j *
              (ρ p j * P' (ρ p j) + v p j + P (ρ p j)) := by
      linear_combination hmom_cons - (v p j + P (ρ p j) + ρ p j * P' (ρ p j)) * hmass_nc
    have hdiv := congr_arg (fun z ↦ z / ρ p j) hlin
    rw [mul_div_cancel_left₀ _ hρ0] at hdiv
    rw [hdiv]; field_simp [hρ0]; ring
  · intro hnc p hp
    refine ⟨hρ_ne p hp, fun j ↦ ?_⟩
    dsimp only; rw [hvRec_eq p hp]
    rcases hnc p hp j with ⟨hρ0, _, _, _, _, hmass_nc, hvel_nc⟩
    have hdF1 : HasDerivAt (fun ξ ↦ y (p.1, ξ) j - ρ (p.1, ξ) j * P (ρ (p.1, ξ) j))
        (deriv (fun ξ ↦ ρ (p.1, ξ) j) p.2 * v p j +
          ρ p j * deriv (fun ξ ↦ v (p.1, ξ) j) p.2) p.2 := by
      rw [hflux1_eq p.1 j]; exact (hρ_x p hp j).hasDerivAt.mul (hv_x p hp j).hasDerivAt
    have hdy_t := hasDerivAt_macroGenMomentum_comp (hρ_t p hp j).hasDerivAt
      (hv_t p hp j).hasDerivAt (hP p hp j)
    have hdF2_x := hasDerivAt_conservativeFlux2_comp hρ0 (hρ_x p hp j).hasDerivAt
      (hv_x p hp j).hasDerivAt (hP p hp j)
    refine ⟨hρ_t p hp j, hρ_x p hp j, hdF1.differentiableAt, hdy_t.differentiableAt,
      hdF2_x.differentiableAt, by rw [hdF1.deriv]; linarith, ?_⟩
    rw [hdy_t.deriv, hdF2_x.deriv, macroGenMomentum_relaxation_eq α (V j) P hρ0 (v p j)]
    have hmul := congr_arg (fun z ↦ ρ p j * z) hvel_nc
    have hmul' :
        ρ p j * (deriv (fun s ↦ v (s, p.2) j) p.1 +
            (v p j - ρ p j * P' (ρ p j)) * deriv (fun ξ ↦ v (p.1, ξ) j) p.2) =
          α * ρ p j * (V j (ρ p j) - v p j) +
            momentumSource (prob (ρ p) (v p)) A P (ρ p) (v p) j -
            ν * massSource (prob (ρ p) (v p)) A (ρ p) j *
              (ρ p j * P' (ρ p j) + v p j + P (ρ p j)) := by
      rw [hmul]; field_simp [hρ0]; ring
    linear_combination hmul' + (v p j + P (ρ p j) + ρ p j * P' (ρ p j)) * hmass_nc

/-- Smooth equivalence between conservative $(\rho, y)$ and non-conservative $(\rho, v)$ forms of
Model 2 for $\rho(t, x, j) > 0$ on $\Omega$ and $P$ differentiable on $(0, \infty)$. -/
theorem satisfiesModel2ConservativePDE_iff_nonconservative {J : ℕ} (ν α : ℝ)
    (prob : (Fin J → ℝ) → (Fin J → ℝ) → Fin J → Fin J → ℝ) (A : ℝ → ℝ → ℝ)
    (V : Fin J → ℝ → ℝ) (P P' : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (ρ v : ℝ × ℝ → Fin J → ℝ)
    (hρ_pos : ∀ p ∈ Ω, ∀ j : Fin J, 0 < ρ p j)
    (hρ_t : ∀ p ∈ Ω, ∀ j : Fin J, DifferentiableAt ℝ (fun s ↦ ρ (s, p.2) j) p.1)
    (hρ_x : ∀ p ∈ Ω, ∀ j : Fin J, DifferentiableAt ℝ (fun ξ ↦ ρ (p.1, ξ) j) p.2)
    (hv_t : ∀ p ∈ Ω, ∀ j : Fin J, DifferentiableAt ℝ (fun s ↦ v (s, p.2) j) p.1)
    (hv_x : ∀ p ∈ Ω, ∀ j : Fin J, DifferentiableAt ℝ (fun ξ ↦ v (p.1, ξ) j) p.2)
    (hP : ∀ r > 0, HasDerivAt P (P' r) r) :
    SatisfiesModel2ConservativePDE ν α prob A V P Ω ρ
        (fun p j ↦ macroGenMomentum P (ρ p j) (v p j)) ↔
      SatisfiesModel2NonconservativePDE ν α prob A V P P' Ω ρ v :=
  satisfiesModel2ConservativePDE_iff_nonconservative_of_hasDerivAt ν α prob A V P P' Ω ρ v
    (fun p hp j ↦ (hρ_pos p hp j).ne') hρ_t hρ_x hv_t hv_x
    (fun p hp j ↦ hP (ρ p j) (hρ_pos p hp j))

/-- Intended-domain two-lane ($J = 2$) witness with $\rho_j \in (0, 1/2)$, $v_j > 0$,
`syncLaneChangeProb`, and `arzPressure`, simultaneously satisfying all three PDE systems. -/
theorem exists_positive_two_lane_pde_witness :
    ∃ (ρ v : ℝ × ℝ → Fin 2 → ℝ),
      (∀ p j, 0 < ρ p j ∧ ρ p j < 1 / 2 ∧ 0 < v p j) ∧
      SatisfiesModel1PDE 1 1 (syncLaneChangeProb (linearTransferFraction 1) 0 (1 / 2))
        (densityAmplification (insertionWeight 1)) (fun _ r ↦ 1 - r)
        (arzPressureDeriv 1 1 0 1) univ ρ v ∧
      SatisfiesModel2NonconservativePDE 1 1
        (syncLaneChangeProb (linearTransferFraction 1) 0 (1 / 2))
        (densityAmplification (insertionWeight 1)) (fun _ r ↦ 1 - r)
        (arzPressure 1 1 0 1) (arzPressureDeriv 1 1 0 1) univ ρ v ∧
      SatisfiesModel2ConservativePDE 1 1
        (syncLaneChangeProb (linearTransferFraction 1) 0 (1 / 2))
        (densityAmplification (insertionWeight 1)) (fun _ r ↦ 1 - r)
        (arzPressure 1 1 0 1) univ ρ
        (fun p j ↦ macroGenMomentum (arzPressure 1 1 0 1) (ρ p j) (v p j)) := by
  let ρ : ℝ × ℝ → Fin 2 → ℝ := fun _ _ ↦ 1 / 4
  let v : ℝ × ℝ → Fin 2 → ℝ := fun _ _ ↦ 3 / 4
  have hraw0 : ∀ a b : Fin 2, rawLaneChangeProb (linearTransferFraction 1) 0 (1 / 2)
      (fun _ ↦ 1 / 4) (fun _ ↦ 3 / 4) a b = 0 := fun a b ↦ by
    rw [rawLaneChangeProb_apply, laneChangeIndicator_eq_ite]
    split_ifs with _ hc <;> [linarith [hc.1]; exact mul_zero _; rfl]
  have hsync0 : ∀ a b : Fin 2, syncLaneChangeProb (linearTransferFraction 1) 0 (1 / 2)
      (fun _ ↦ 1 / 4) (fun _ ↦ 3 / 4) a b = 0 := fun a b ↦ by
    have hle : ∀ j : Fin 2, laneEventProb (linearTransferFraction 1) 0 (1 / 2)
        (fun _ ↦ 1 / 4) (fun _ ↦ 3 / 4) j a b = 0 := fun j ↦ by
      rw [laneEventProb_apply]; dsimp only
      simp only [rawOutLeft_apply, rawOutRight_apply, rawInRight_apply, rawInLeft_apply, hraw0,
        dite_eq_ite, ite_self]
    rw [syncLaneChangeProb_apply, hle a, hle b, min_self]
  have hcoup := fun j : Fin 2 ↦
    coupling_terms_eq_zero_of_prob_zero (densityAmplification (insertionWeight 1))
      (arzPressure 1 1 0 1) (fun _ r ↦ 1 - r) (fun _ ↦ 1 / 4) (fun _ ↦ 3 / 4)
      (j := j) fun j' _ ↦ ⟨hsync0 j' j, hsync0 j j'⟩
  have hm2 : SatisfiesModel2NonconservativePDE 1 1
      (syncLaneChangeProb (linearTransferFraction 1) 0 (1 / 2))
      (densityAmplification (insertionWeight 1)) (fun _ r ↦ 1 - r)
      (arzPressure 1 1 0 1) (arzPressureDeriv 1 1 0 1) univ ρ v := fun _ _ j ↦ by
    rcases hcoup j with ⟨hS, _, _, hQ⟩
    refine ⟨by norm_num [ρ], differentiableAt_const _, differentiableAt_const _,
      differentiableAt_const _, differentiableAt_const _, ?_, ?_⟩
    · dsimp only [ρ, v]; rw [hS]; simp
    · dsimp only [ρ, v]; rw [hS, hQ]; simp; ring
  refine ⟨ρ, v, fun _ _ ↦ by norm_num [ρ, v], fun _ _ j ↦ ?_, hm2, ?_⟩
  · rcases hcoup j with ⟨hS, hC, hR, _⟩
    refine ⟨differentiableAt_const _, differentiableAt_const _,
      differentiableAt_const _, differentiableAt_const _, ?_, ?_⟩
    · dsimp only [ρ, v]; rw [hS]; simp
    · dsimp only [ρ, v]; rw [hC, hR]; simp; ring
  · exact (satisfiesModel2ConservativePDE_iff_nonconservative 1 1 _ _ _ _ _ univ ρ v
      (fun _ _ _ ↦ by norm_num [ρ]) (fun _ _ _ ↦ differentiableAt_const _)
      (fun _ _ _ ↦ differentiableAt_const _) (fun _ _ _ ↦ differentiableAt_const _)
      (fun _ _ _ ↦ differentiableAt_const _)
      (fun _ hr ↦ hasDerivAt_arzPressure one_ne_zero hr)).mpr hm2

end Papers.arxiv_2509_06083

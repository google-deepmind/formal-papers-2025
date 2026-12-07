module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young-Pil Choi, Dong-ha Kim, Dowan Koo,
   Eitan Tadmor, "Large-time behavior of pressureless Euler--Poisson equations with background
   states", arXiv:2506.07812, https://arxiv.org/abs/2506.07812, DOI:
   https://doi.org/10.1016/j.physd.2025.134979. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2506_07812.PhasePlane
public import Papers.arxiv_2506_07812.System

import PaperLib.Analysis.Sobolev.VerticalAverageOscillation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Characteristic Flow, Lagrangian Reduction, and Theorem `thm:general`

This module proves the characteristic-flow Lagrangian reduction and global large-time convergence
theorems for the 1D damped pressureless Euler–Poisson system with general asymptotically constant
backgrounds (`k = 1`) from `arXiv:2506.07812v1`.

## Main declarations

* `Papers.arxiv_2506_07812.clampedVelLift`,
  `Papers.arxiv_2506_07812.continuous_clampedVelLift`,
  `Papers.arxiv_2506_07812.abs_clampedVelLift_sub_le`: global-in-time clamped spatial lift of
  the velocity field and its uniform spatial Lipschitz regularity.
* `Papers.arxiv_2506_07812.charCurve`, `Papers.arxiv_2506_07812.charCurve_init`,
  `Papers.arxiv_2506_07812.continuous_charCurve`,
  `Papers.arxiv_2506_07812.hasDerivAt_charCurve`,
  `Papers.arxiv_2506_07812.charCurve_backward_hit`: global characteristic flow on `ℝ` and
  backward-hitting surjectivity onto `(t, x)`.
* `Papers.arxiv_2506_07812.lagrS`, `Papers.arxiv_2506_07812.lagrW`,
  `Papers.arxiv_2506_07812.phasePlaneBound`,
  `Papers.arxiv_2506_07812.isPhasePlaneSol_lagr`: Lagrangian variables `s = 1 / ρ` and
  `w = ∂_x u / ρ` along characteristics, uniform `L^∞` bounds, and reduction to
  `Papers.arxiv_2506_07812.IsPhasePlaneSol`.
* `Papers.arxiv_2506_07812.torusLInfNorm_spaceDeriv_phi_le`,
  `Papers.arxiv_2506_07812.abs_spaceDeriv2_phi_le`,
  `Papers.arxiv_2506_07812.torusLInfNorm_u_le`: elliptic and Poincaré `L^∞` recovery bounds for
  `∂_x φ`, `∂_x^2 φ`, and `u`.
* `Papers.arxiv_2506_07812.general_asymptotic_convergence`: asymptotic convergence to
  `(cBar, 0, 0, 0, 0)` in `generalQuantNorm5` under `‖c(t, ·) - cBar‖_{L^∞} → 0`.
* `Papers.arxiv_2506_07812.generalDecayRate2`, `Papers.arxiv_2506_07812.generalDecayConst2`,
  `Papers.arxiv_2506_07812.generalDecayConst2_pos`,
  `Papers.arxiv_2506_07812.generalDecayConst2_mono_u0L1`,
  `Papers.arxiv_2506_07812.general_exponential_convergence_uniform`,
  `Papers.arxiv_2506_07812.general_exponential_convergence_param_indep`,
  `Papers.arxiv_2506_07812.general_exponential_convergence`: uniform exponential convergence in
  `generalQuantNorm5` (`C₂(C₁, ρMin, ρMax, M, cMin, cMax, u₀L1)` and `r₂(r₁, ν, cBar)`).
* `Papers.arxiv_2506_07812.general_nonconst_witness`: non-constant space-time classical global
  solution satisfying all hypotheses of the general convergence theorem.
* `Papers.arxiv_2506_07812.erratum_line705_counterexample`: genuine global classical solution
  disproving the un-absoluted `+ m(t)` inequality in the source proof while establishing the
  repaired `+ |m(t)|` inequality.

## Source correspondence

* Formalizes Section 2 of `CKKT_EP_Large-Time_v2.tex`
  (`arXiv:2506.07812v1`).

## Formalization notes

* At `CKKT_EP_Large-Time_v2.tex` line 705 (`Proof of Theorem \ref{thm:general}`), the intermediate
  decomposition writes `\|u\|_{L^2(\T)} ≤ \|u - m(t)\|_{L^2(\T)} + m(t)` instead of `+ |m(t)|`;
  when `m(t) < 0` (e.g., `u(t, x) = -exp (-t)`), the un-absoluted form fails for every `t ≥ 0`
  (`Papers.arxiv_2506_07812.erratum_line705_counterexample`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open UnitAddCircle (spaceTimeLift spaceDeriv timeDeriv torusLInfNorm)
open VerticalOscillation (circleDeriv)
open scoped ContDiff Real

namespace Papers.arxiv_2506_07812

/-! ### Private circle calculus helpers -/

private def circleLift (g : UnitAddCircle → ℝ) (x : ℝ) : ℝ := g (x : UnitAddCircle)

private lemma circleLift_apply (g : UnitAddCircle → ℝ) (x : ℝ) :
    circleLift g x = g (x : UnitAddCircle) := rfl

private lemma circleDeriv_const (c : ℝ) (x : UnitAddCircle) :
    circleDeriv 1 (fun _ : UnitAddCircle ↦ c) x = 0 := by
  rw [VerticalOscillation.circleDeriv_apply]
  exact deriv_const 0 c

private lemma differentiableAt_circleShift_of_contDiff {g : UnitAddCircle → ℝ}
    (hg : ContDiff ℝ 1 (circleLift g)) (x : UnitAddCircle) :
    DifferentiableAt ℝ (fun s : ℝ ↦ g (x + (s : UnitAddCircle))) 0 :=
  (VerticalOscillation.hasDerivAt_circle_add hg x 0).differentiableAt

private lemma circleDeriv_mul {f g : UnitAddCircle → ℝ} {x : UnitAddCircle}
    (hf : DifferentiableAt ℝ (fun s : ℝ ↦ f (x + (s : UnitAddCircle))) 0)
    (hg : DifferentiableAt ℝ (fun s : ℝ ↦ g (x + (s : UnitAddCircle))) 0) :
    circleDeriv 1 (fun z ↦ f z * g z) x =
      circleDeriv 1 f x * g x + f x * circleDeriv 1 g x := by
  have h0 : x + ((0 : ℝ) : UnitAddCircle) = x := by simp
  simpa only [VerticalOscillation.circleDeriv_apply, h0] using deriv_fun_mul hf hg

/-! ### 1. Clamped velocity lift and characteristic flow -/

section CharacteristicFlow

/-- Clamped spacetime lift of `u : ℝ → UnitAddCircle → ℝ`, freezing `τ < 0` at `τ = 0` so the
vector field is globally continuous and spatially Lipschitz on `ℝ × ℝ`. -/
def clampedVelLift (u : ℝ → UnitAddCircle → ℝ) (τ x : ℝ) : ℝ :=
  spaceTimeLift u (max τ 0, x)

theorem clampedVelLift_def (u : ℝ → UnitAddCircle → ℝ) :
    clampedVelLift u = fun τ x ↦ spaceTimeLift u (max τ 0, x) := by
  unfold clampedVelLift; rfl
@[simp, grind =] theorem clampedVelLift_apply (u : ℝ → UnitAddCircle → ℝ) (τ x : ℝ) :
    clampedVelLift u τ x = spaceTimeLift u (max τ 0, x) := by
  unfold clampedVelLift; rfl

/-- On `[0, ∞)`, `clampedVelLift u τ x` agrees with `u τ (x : UnitAddCircle)`. -/
theorem clampedVelLift_of_nonneg (u : ℝ → UnitAddCircle → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) :
    clampedVelLift u τ x = u τ (x : UnitAddCircle) := by
  simp [clampedVelLift_apply, max_eq_left hτ]

/-- Continuity of `uncurry (clampedVelLift u)` on `ℝ × ℝ` from continuity on `[0, ∞) × ℝ`. -/
theorem continuous_clampedVelLift {u : ℝ → UnitAddCircle → ℝ}
    (hu : ContinuousOn (spaceTimeLift u) (Ici 0 ×ˢ univ)) :
    Continuous (uncurry (clampedVelLift u)) :=
  hu.comp_continuous ((continuous_fst.max continuous_const).prodMk continuous_snd)
    fun p ↦ ⟨mem_Ici.2 (le_max_right p.1 0), mem_univ p.2⟩

/-- Global spatial Lipschitz bound `|clampedVelLift u τ x - clampedVelLift u τ y| ≤ M * |x - y|`
for all `τ, x, y : ℝ`. -/
theorem abs_clampedVelLift_sub_le {ν k : ℝ} {ρ u φ c : ℝ → UnitAddCircle → ℝ}
    {ρMin ρMax M : ℝ} (h : IsClassicalEulerPoisson ν k ρ u φ c)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) (τ x y : ℝ) :
    |clampedVelLift u τ x - clampedVelLift u τ y| ≤ M * |x - y| := by
  have hpos : ∀ {t : ℝ}, 0 < t →
      |clampedVelLift u t x - clampedVelLift u t y| ≤ M * |x - y| := by
    intro t ht
    rw [clampedVelLift_of_nonneg u ht.le x, clampedVelLift_of_nonneg u ht.le y]
    have hcd := UnitAddCircle.contDiff_circleLift_of_contDiffOn_spaceTimeLift h.contDiffOn_u ht
    have hdiff : ∀ z ∈ (univ : Set ℝ),
        DifferentiableAt ℝ (fun s : ℝ ↦ u t (s : UnitAddCircle)) z :=
      fun z _ ↦ hcd.differentiable one_ne_zero z
    have hbound : ∀ z ∈ (univ : Set ℝ),
        ‖deriv (fun s : ℝ ↦ u t (s : UnitAddCircle)) z‖ ≤ M := fun z _ ↦ by
      rw [← VerticalOscillation.circleDeriv_coe 1 (u t) z, ← UnitAddCircle.spaceDeriv_apply,
        Real.norm_eq_abs]
      exact hb.spaceDeriv_u_abs_le ht.le (z : UnitAddCircle)
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_deriv_le hdiff hbound (mem_univ y) (mem_univ x)
  rcases le_or_gt τ 0 with hτ | hτ
  · have ht0 : clampedVelLift u τ x = clampedVelLift u 0 x ∧
        clampedVelLift u τ y = clampedVelLift u 0 y := by
      simp [clampedVelLift_apply, max_eq_right hτ]
    rw [ht0.1, ht0.2]
    let tSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hcont := continuous_clampedVelLift h.continuousOn_u
    have hpt (z : ℝ) : Tendsto (fun n : ℕ ↦ clampedVelLift u (tSeq n) z) atTop
        (𝓝 (clampedVelLift u 0 z)) :=
      ((hcont.comp (continuous_id.prodMk continuous_const)).continuousAt (x := 0)).tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_of_tendsto ((hpt x).sub (hpt y)).abs
      (Eventually.of_forall fun n ↦ hpos (by positivity))
  · exact hpos hτ

/-- Global characteristic curve `τ ↦ γ(τ)` solving `γ'(τ) = u(max τ 0, γ(τ))` with `γ(t₀) = x₀`.
-/
def charCurve (u : ℝ → UnitAddCircle → ℝ) (t₀ x₀ τ : ℝ) : ℝ :=
  ODE.nonautFlowGlobal (clampedVelLift u) t₀ x₀ τ
theorem charCurve_def (u : ℝ → UnitAddCircle → ℝ) (t₀ x₀ τ : ℝ) :
    charCurve u t₀ x₀ τ = ODE.nonautFlowGlobal (clampedVelLift u) t₀ x₀ τ := by
  unfold charCurve; rfl
@[grind =] theorem charCurve_apply (u : ℝ → UnitAddCircle → ℝ) (t₀ x₀ τ : ℝ) :
    charCurve u t₀ x₀ τ = ODE.nonautFlowGlobal (clampedVelLift u) t₀ x₀ τ := by
  unfold charCurve; rfl
/-- Initial condition `charCurve u t₀ x₀ t₀ = x₀`. -/
@[simp, grind =] theorem charCurve_init (u : ℝ → UnitAddCircle → ℝ) (t₀ x₀ : ℝ) :
    charCurve u t₀ x₀ t₀ = x₀ :=
  ODE.nonautFlowGlobal_init (clampedVelLift u) t₀ x₀

private lemma charCurve_hasDerivAt_global {ν k : ℝ} {ρ u φ c : ℝ → UnitAddCircle → ℝ}
    {ρMin ρMax M : ℝ} (h : IsClassicalEulerPoisson ν k ρ u φ c)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) (t₀ x₀ τ : ℝ) :
    HasDerivAt (charCurve u t₀ x₀) (clampedVelLift u τ (charCurve u t₀ x₀ τ)) τ :=
  ODE.hasDerivAt_nonautFlowGlobal (continuous_clampedVelLift h.continuousOn_u)
    (fun s x y ↦ by
      simpa only [Real.norm_eq_abs] using abs_clampedVelLift_sub_le h hb s x y)
    t₀ x₀ τ

/-- Continuity of `charCurve u t₀ x₀` on `ℝ`. -/
theorem continuous_charCurve {ν k : ℝ} {ρ u φ c : ℝ → UnitAddCircle → ℝ}
    {ρMin ρMax M : ℝ} (h : IsClassicalEulerPoisson ν k ρ u φ c)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) (t₀ x₀ : ℝ) :
    Continuous (charCurve u t₀ x₀) :=
  continuous_iff_continuousAt.2 fun τ ↦ (charCurve_hasDerivAt_global h hb t₀ x₀ τ).continuousAt

/-- Forward derivative of `charCurve u t₀ x₀` at `τ > 0`:
`HasDerivAt (charCurve u t₀ x₀) (u τ (charCurve u t₀ x₀ τ : UnitAddCircle)) τ`. -/
theorem hasDerivAt_charCurve {ν k : ℝ} {ρ u φ c : ℝ → UnitAddCircle → ℝ}
    {ρMin ρMax M : ℝ} (h : IsClassicalEulerPoisson ν k ρ u φ c)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) (t₀ x₀ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (charCurve u t₀ x₀) (u τ (charCurve u t₀ x₀ τ : UnitAddCircle)) τ := by
  simpa only [clampedVelLift_of_nonneg u hτ.le] using charCurve_hasDerivAt_global h hb t₀ x₀ τ

/-- Backward characteristic hitting identity: for `t ≥ 0` and `x : ℝ`, starting at
`x₀ := charCurve u t x 0` hits `x` at time `t`. -/
theorem charCurve_backward_hit {ν k : ℝ} {ρ u φ c : ℝ → UnitAddCircle → ℝ}
    {ρMin ρMax M : ℝ} (h : IsClassicalEulerPoisson ν k ρ u φ c)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    charCurve u 0 (charCurve u t x 0) t = x := by
  have hcont : ContinuousOn (uncurry (clampedVelLift u)) (Icc 0 t ×ˢ univ) :=
    (continuous_clampedVelLift h.continuousOn_u).continuousOn
  have hlip : ∀ τ ∈ Icc 0 t, ∀ y z,
      ‖clampedVelLift u τ y - clampedVelLift u τ z‖ ≤ M * ‖y - z‖ := fun τ _ y z ↦ by
    simpa only [Real.norm_eq_abs] using abs_clampedVelLift_sub_le h hb τ y z
  have h0_mem : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have ht_mem : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  rw [charCurve_apply, charCurve_apply,
    ODE.nonautFlowGlobal_eq_nonautFlow ht_mem h0_mem hcont hlip x,
    ODE.nonautFlowGlobal_eq_nonautFlow h0_mem ht_mem hcont hlip _]
  exact ODE.nonautFlow_inv ht_mem h0_mem hcont hlip x

end CharacteristicFlow

/-! ### 2. Lagrangian variables and reduction to `IsPhasePlaneSol` -/

section LagrangianReduction

/-- Lagrangian specific volume `s(t) = 1 / ρ(t, γ(t))` along a curve `γ`. -/
def lagrS (ρ : ℝ → UnitAddCircle → ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / ρ t (γ t : UnitAddCircle)

theorem lagrS_def (ρ : ℝ → UnitAddCircle → ℝ) (γ : ℝ → ℝ) :
    lagrS ρ γ = fun t ↦ 1 / ρ t (γ t : UnitAddCircle) := by
  unfold lagrS; rfl
@[simp, grind =] theorem lagrS_apply (ρ : ℝ → UnitAddCircle → ℝ) (γ : ℝ → ℝ) (t : ℝ) :
    lagrS ρ γ t = 1 / ρ t (γ t : UnitAddCircle) := by
  unfold lagrS; rfl

/-- Lagrangian velocity gradient `w(t) = ∂_x u(t, γ(t)) / ρ(t, γ(t))` along a curve `γ`. -/
def lagrW (ρ u : ℝ → UnitAddCircle → ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  spaceDeriv u t (γ t : UnitAddCircle) / ρ t (γ t : UnitAddCircle)
theorem lagrW_def (ρ u : ℝ → UnitAddCircle → ℝ) (γ : ℝ → ℝ) :
    lagrW ρ u γ = fun t ↦ spaceDeriv u t (γ t : UnitAddCircle) / ρ t (γ t : UnitAddCircle) := by
  unfold lagrW; rfl
@[simp, grind =] theorem lagrW_apply (ρ u : ℝ → UnitAddCircle → ℝ) (γ : ℝ → ℝ) (t : ℝ) :
    lagrW ρ u γ t = spaceDeriv u t (γ t : UnitAddCircle) / ρ t (γ t : UnitAddCircle) := by
  unfold lagrW; rfl

/-- Uniform phase-plane bound `B = max 1 M / ρMin`. -/
def phasePlaneBound (ρMin M : ℝ) : ℝ := max 1 M / ρMin
theorem phasePlaneBound_def (ρMin M : ℝ) : phasePlaneBound ρMin M = max 1 M / ρMin := by
  unfold phasePlaneBound; rfl

/-- Strict positivity of `phasePlaneBound ρMin M` when `0 < ρMin`. -/
theorem phasePlaneBound_pos {ρMin : ℝ} (hρMin : 0 < ρMin) (M : ℝ) : 0 < phasePlaneBound ρMin M :=
  div_pos (lt_of_lt_of_le one_pos (le_max_left 1 M)) hρMin

/-- Uniform bound `|lagrS ρ γ t| ≤ phasePlaneBound ρMin M` for `t ≥ 0`. -/
theorem abs_lagrS_le {ρ u : ℝ → UnitAddCircle → ℝ} {ρMin ρMax M : ℝ}
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) (γ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |lagrS ρ γ t| ≤ phasePlaneBound ρMin M := by
  rw [lagrS_apply, abs_of_pos (one_div_pos.mpr (hb.rho_pos ht _)), phasePlaneBound_def]
  exact (one_div_le_one_div_of_le hb.rhoMin_pos (hb.le_rho ht _)).trans
    (div_le_div_of_nonneg_right (le_max_left 1 M) hb.rhoMin_pos.le)

/-- Uniform bound `|lagrW ρ u γ t| ≤ phasePlaneBound ρMin M` for `t ≥ 0`. -/
theorem abs_lagrW_le {ρ u : ℝ → UnitAddCircle → ℝ} {ρMin ρMax M : ℝ}
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) (γ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |lagrW ρ u γ t| ≤ phasePlaneBound ρMin M := by
  rw [lagrW_apply, abs_div, abs_of_pos (hb.rho_pos ht _), phasePlaneBound_def]
  exact div_le_div₀ (lt_of_lt_of_le one_pos (le_max_left 1 M)).le
    ((hb.spaceDeriv_u_abs_le ht _).trans (le_max_right 1 M)) hb.rhoMin_pos (hb.le_rho ht _)

private lemma hasDerivAt_rho_along_char {ν k : ℝ} {ρ u φ c : ℝ → UnitAddCircle → ℝ}
    {ρMin ρMax M : ℝ} (h : IsClassicalEulerPoisson ν k ρ u φ c)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) (x₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ ρ τ (charCurve u 0 x₀ τ : UnitAddCircle))
      (-ρ t (charCurve u 0 x₀ t : UnitAddCircle) *
        spaceDeriv u t (charCurve u 0 x₀ t : UnitAddCircle)) t := by
  have hγ := hasDerivAt_charCurve h hb 0 x₀ ht
  have hcurve := UnitAddCircle.hasDerivAt_spaceTimeLift_along_curve
    (UnitAddCircle.differentiableAt_spaceTimeLift_of_contDiffOn h.contDiffOn_rho ht) hγ rfl
  have hcont_eq := h.continuity_eq ht (charCurve u 0 x₀ t : UnitAddCircle)
  have hcd_rho := UnitAddCircle.contDiff_circleLift_of_contDiffOn_spaceTimeLift h.contDiffOn_rho ht
  have hcd_u := UnitAddCircle.contDiff_circleLift_of_contDiffOn_spaceTimeLift h.contDiffOn_u ht
  have hprod : spaceDeriv (fun τ y ↦ ρ τ y * u τ y) t (charCurve u 0 x₀ t : UnitAddCircle) =
      spaceDeriv ρ t (charCurve u 0 x₀ t : UnitAddCircle) *
          u t (charCurve u 0 x₀ t : UnitAddCircle) +
        ρ t (charCurve u 0 x₀ t : UnitAddCircle) *
          spaceDeriv u t (charCurve u 0 x₀ t : UnitAddCircle) := by
    simp_rw [UnitAddCircle.spaceDeriv_apply]
    exact circleDeriv_mul (differentiableAt_circleShift_of_contDiff hcd_rho _)
      (differentiableAt_circleShift_of_contDiff hcd_u _)
  refine hcurve.congr_deriv (by linarith)

private lemma hasDerivAt_spaceDeriv_u_along_char {ν : ℝ} {ρ u φ c : ℝ → UnitAddCircle → ℝ}
    {ρMin ρMax M : ℝ} (h : IsClassicalEulerPoisson ν 1 ρ u φ c)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) (x₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ spaceDeriv u τ (charCurve u 0 x₀ τ : UnitAddCircle))
      (-ν * spaceDeriv u t (charCurve u 0 x₀ t : UnitAddCircle) +
        (ρ t (charCurve u 0 x₀ t : UnitAddCircle) - c t (charCurve u 0 x₀ t : UnitAddCircle)) -
        spaceDeriv u t (charCurve u 0 x₀ t : UnitAddCircle) ^ 2) t := by
  set γ := charCurve u 0 x₀
  have hcurve := UnitAddCircle.hasDerivAt_spaceTimeLift_along_curve
    (UnitAddCircle.differentiableAt_spaceTimeLift_of_contDiffOn h.contDiffOn_spaceDeriv_u ht)
    (hasDerivAt_charCurve h hb 0 x₀ ht) rfl
  have hlhs := UnitAddCircle.hasDerivAt_timeDeriv_eq_timeDeriv_spaceDeriv h.contDiffOn_u
    h.contDiffOn_spaceDeriv_u ht (x := γ t)
  have hcd_φx : ContDiff ℝ 1 (circleLift (spaceDeriv φ t)) := by
    rw [show circleLift (spaceDeriv φ t) = deriv (circleLift (φ t)) from
      funext fun y ↦ by
        rw [circleLift_apply, UnitAddCircle.spaceDeriv_apply, VerticalOscillation.circleDeriv_coe]
        rfl]
    exact (h.contDiff_phi ht.le).deriv'
  have hdu := UnitAddCircle.hasDerivAt_spaceTimeLift_space
    (UnitAddCircle.differentiableAt_spaceTimeLift_of_contDiffOn h.contDiffOn_u ht) (x := γ t)
  have hdux := UnitAddCircle.hasDerivAt_spaceTimeLift_space
    (UnitAddCircle.differentiableAt_spaceTimeLift_of_contDiffOn h.contDiffOn_spaceDeriv_u ht)
    (x := γ t)
  have hdφx : HasDerivAt (fun y : ℝ ↦ spaceDeriv φ t (y : UnitAddCircle))
      (spaceDeriv (spaceDeriv φ) t (γ t : UnitAddCircle)) (γ t) := by
    rw [UnitAddCircle.spaceDeriv_apply]
    exact VerticalOscillation.hasDerivAt_lift_eq_circleDeriv hcd_φx (γ t)
  have hrhs_fn : (fun y : ℝ ↦ timeDeriv u t (y : UnitAddCircle)) =
      fun y : ℝ ↦ -ν * u t (y : UnitAddCircle) - spaceDeriv φ t (y : UnitAddCircle) -
        u t (y : UnitAddCircle) * spaceDeriv u t (y : UnitAddCircle) :=
    funext fun y ↦ by linarith [h.momentum_eq ht (y : UnitAddCircle)]
  have htime_eq := (hlhs.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    simp only [Pi.sub_apply, Pi.mul_apply]; exact (congrFun hrhs_fn y).symm)).unique
    (((hdu.const_mul (-ν)).sub hdφx).sub (hdu.mul hdux))
  have hpois := h.poisson_eq ht.le (γ t : UnitAddCircle)
  refine hcurve.congr_deriv (by linarith)

/-- Reduction to the Lagrangian phase-plane system `\label{eq:1sys}`: along `γ := charCurve u 0 x₀`,
`(lagrW ρ u γ, lagrS ρ γ)` is a global classical solution to `IsPhasePlaneSol`. -/
theorem isPhasePlaneSol_lagr {ν : ℝ} {ρ u φ c : ℝ → UnitAddCircle → ℝ}
    {ρMin ρMax M : ℝ} (h : IsClassicalEulerPoisson ν 1 ρ u φ c)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) (x₀ : ℝ) :
    IsPhasePlaneSol ν (lagrW ρ u (charCurve u 0 x₀)) (lagrS ρ (charCurve u 0 x₀))
      (fun t ↦ c t (charCurve u 0 x₀ t : UnitAddCircle)) := by
  have hpair_cont : ContinuousOn (fun t : ℝ ↦ (t, charCurve u 0 x₀ t)) (Ici 0) :=
    continuousOn_id.prodMk (continuous_charCurve h hb 0 x₀).continuousOn
  have hpair_mem : ∀ t ∈ Ici (0 : ℝ), (t, charCurve u 0 x₀ t) ∈ Ici (0 : ℝ) ×ˢ univ :=
    fun t ht ↦ ⟨ht, mem_univ _⟩
  have hρ_cont : ContinuousOn (fun t : ℝ ↦ ρ t (charCurve u 0 x₀ t : UnitAddCircle)) (Ici 0) := by
    simpa only [Function.comp_def, UnitAddCircle.spaceTimeLift_apply] using
      h.continuousOn_rho.comp hpair_cont hpair_mem
  have hux_cont :
      ContinuousOn (fun t : ℝ ↦ spaceDeriv u t (charCurve u 0 x₀ t : UnitAddCircle)) (Ici 0) := by
    simpa only [Function.comp_def, UnitAddCircle.spaceTimeLift_apply] using
      h.continuousOn_spaceDeriv_u.comp hpair_cont hpair_mem
  have hρ_ne : ∀ t ∈ Ici (0 : ℝ), ρ t (charCurve u 0 x₀ t : UnitAddCircle) ≠ 0 :=
    fun t ht ↦ (hb.rho_pos (mem_Ici.1 ht) _).ne'
  refine isPhasePlaneSol_iff.2
    ⟨hux_cont.div hρ_cont hρ_ne, continuousOn_const.div hρ_cont hρ_ne, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := mem_Ioi.1 ht
  have hρ_deriv := hasDerivAt_rho_along_char h hb x₀ ht_pos
  have hux_deriv := hasDerivAt_spaceDeriv_u_along_char h hb x₀ ht_pos
  have hρ_ne_t : ρ t (charCurve u 0 x₀ t : UnitAddCircle) ≠ 0 := (hb.rho_pos ht_pos.le _).ne'
  refine ⟨?_, ?_⟩
  · refine (hux_deriv.div hρ_deriv hρ_ne_t).congr_deriv ?_
    rw [lagrW_apply, lagrS_apply]; field_simp [hρ_ne_t]; ring
  · refine ((hasDerivAt_const t (1 : ℝ)).div hρ_deriv hρ_ne_t).congr_deriv ?_
    rw [lagrW_apply]; field_simp [hρ_ne_t]; ring

end LagrangianReduction

/-! ### 3. Elliptic and Poincaré `L^∞` recovery bounds and Theorem `thm:general` -/

section GeneralTheorem

/-- Elliptic first-derivative recovery bound `‖∂_x φ(t)‖_{L^∞} ≤ ‖∂_x^2 φ(t)‖_{L^∞}` for
`t ≥ 0`. -/
theorem torusLInfNorm_spaceDeriv_phi_le {ν k : ℝ} {ρ u φ c : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalEulerPoisson ν k ρ u φ c) {t : ℝ} (ht : 0 ≤ t) :
    torusLInfNorm (spaceDeriv φ t) ≤ torusLInfNorm (spaceDeriv (spaceDeriv φ) t) := by
  have hcd1 : ContDiff ℝ 1 (circleLift (spaceDeriv φ t)) := by
    rw [show circleLift (spaceDeriv φ t) = deriv (circleLift (φ t)) from
      funext fun y ↦ by
        rw [circleLift_apply, UnitAddCircle.spaceDeriv_apply, VerticalOscillation.circleDeriv_coe]
        rfl]
    exact (h.contDiff_phi ht).deriv'
  have hmean : ∫ x : UnitAddCircle, spaceDeriv φ t x = 0 := by
    simp_rw [UnitAddCircle.spaceDeriv_apply]
    exact VerticalOscillation.integral_circleDeriv_eq_zero ((h.contDiff_phi ht).of_le one_le_two)
  rw [show spaceDeriv (spaceDeriv φ) t = VerticalOscillation.circleDeriv 1 (spaceDeriv φ t) from
    funext fun x ↦ UnitAddCircle.spaceDeriv_apply _ t x]
  exact UnitAddCircle.torusLInfNorm_le_torusLInfNorm_circleDeriv_of_integral_eq_zero hcd1 hmean

/-- Pointwise Poisson second-derivative bound
`|∂_x^2 φ(t, x)| ≤ |ρ(t, x) - cBar| + |c(t, x) - cBar|` for `t ≥ 0`. -/
theorem abs_spaceDeriv2_phi_le {ν k : ℝ} {ρ u φ c : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalEulerPoisson ν k ρ u φ c) {t : ℝ} (ht : 0 ≤ t) (cBar : ℝ)
    (x : UnitAddCircle) :
    |spaceDeriv (spaceDeriv φ) t x| ≤ |ρ t x - cBar| + |c t x - cBar| := by
  have hpois := h.poisson_eq ht x
  calc |spaceDeriv (spaceDeriv φ) t x|
      = |-(spaceDeriv (spaceDeriv φ) t x)| := (abs_neg _).symm
    _ = |(ρ t x - cBar) - (c t x - cBar)| := by rw [hpois]; ring_nf
    _ ≤ |ρ t x - cBar| + |c t x - cBar| := abs_sub _ _

private lemma integral_sq_eq_integral_sub_sq_add_sq_integral {g : UnitAddCircle → ℝ}
    (hg : Continuous g) :
    ∫ x : UnitAddCircle, g x ^ 2 =
      (∫ x : UnitAddCircle, (g x - ∫ y : UnitAddCircle, g y) ^ 2) +
        (∫ y : UnitAddCircle, g y) ^ 2 := by
  set m : ℝ := ∫ y : UnitAddCircle, g y
  have hsub_int : ∫ x : UnitAddCircle, (g x - m) = 0 := by
    rw [integral_sub (hg.integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const m)]
    simp [m, Measure.real]
  have hexp : (fun x : UnitAddCircle ↦ (g x - m) ^ 2) =
      fun x ↦ (g x ^ 2 - (2 * m) * g x) + m ^ 2 := funext fun x ↦ by ring
  have h1 : Continuous fun x : UnitAddCircle ↦ g x ^ 2 := hg.pow 2
  have h2 : Continuous fun x : UnitAddCircle ↦ (2 * m) * g x := continuous_const.mul hg
  rw [hexp, integral_add (f := fun x ↦ g x ^ 2 - (2 * m) * g x) (g := fun _ ↦ m ^ 2)
      ((h1.sub h2).integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _),
    integral_sub (f := fun x ↦ g x ^ 2) (g := fun x ↦ (2 * m) * g x)
      (h1.integrable_of_hasCompactSupport (.of_compactSpace _))
      (h2.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_const_mul, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, m]
  ring

private lemma sqrt_integral_sq_le_add_abs_integral {g : UnitAddCircle → ℝ} (hg : Continuous g) :
    √(∫ x : UnitAddCircle, g x ^ 2) ≤
      √(∫ x : UnitAddCircle, (g x - ∫ y : UnitAddCircle, g y) ^ 2) +
        |∫ y : UnitAddCircle, g y| := by
  set A := √(∫ x : UnitAddCircle, (g x - ∫ y : UnitAddCircle, g y) ^ 2)
  set B := |∫ y : UnitAddCircle, g y|
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := abs_nonneg _
  refine Real.sqrt_le_iff.2 ⟨add_nonneg hA hB, ?_⟩
  rw [integral_sq_eq_integral_sub_sq_add_sq_integral hg]
  have hA_sq : A ^ 2 = ∫ x : UnitAddCircle, (g x - ∫ y : UnitAddCircle, g y) ^ 2 :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB_sq : B ^ 2 = (∫ y : UnitAddCircle, g y) ^ 2 := sq_abs _
  nlinarith [mul_nonneg hA hB]

/-- Velocity `L^∞` bound `‖u(t)‖_{L^∞} ≤ (3 / 2) * ‖∂_x u(t)‖_{L^∞} + (∫ |u(0)|) * exp (-ν t)`
for all `t ≥ 0`. -/
theorem torusLInfNorm_u_le {ν k : ℝ} {ρ u φ c : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalEulerPoisson ν k ρ u φ c) {t : ℝ} (ht : 0 ≤ t) :
    torusLInfNorm (u t) ≤
      (3 / 2 : ℝ) * torusLInfNorm (spaceDeriv u t) +
        (∫ y : UnitAddCircle, |u 0 y|) * Real.exp (-ν * t) := by
  have hpos : ∀ {τ : ℝ}, 0 < τ →
      torusLInfNorm (u τ) ≤ (3 / 2 : ℝ) * torusLInfNorm (spaceDeriv u τ) +
        (∫ y : UnitAddCircle, |u 0 y|) * Real.exp (-ν * τ) := by
    intro τ hτ
    have hu1 := UnitAddCircle.contDiff_circleLift_of_contDiffOn_spaceTimeLift h.contDiffOn_u hτ
    have hsob : torusLInfNorm (u τ) ≤
        √(∫ y : UnitAddCircle, u τ y ^ 2) + torusLInfNorm (spaceDeriv u τ) := by
      rw [UnitAddCircle.spaceDeriv_def]
      exact UnitAddCircle.torusLInfNorm_le_sqrt_integral_sq_add_circleDeriv hu1
    have hl2 := sqrt_integral_sq_le_add_abs_integral
      (VerticalOscillation.continuous_of_continuous_lift hu1.continuous)
    have hpoin : ∫ x : UnitAddCircle, (u τ x - ∫ y : UnitAddCircle, u τ y) ^ 2 ≤
        (1 / 4 : ℝ) * ∫ x : UnitAddCircle, spaceDeriv u τ x ^ 2 := by
      simp_rw [UnitAddCircle.spaceDeriv_apply]
      exact UnitAddCircle.integral_sub_integral_sq_le_quarter_integral_sq_circleDeriv hu1
    have hux_sq : ∫ x : UnitAddCircle, spaceDeriv u τ x ^ 2 ≤
        torusLInfNorm (spaceDeriv u τ) ^ 2 := by
      refine UnitAddCircle.integral_sq_le_torusLInfNorm_sq ?_
      rw [UnitAddCircle.spaceDeriv_def]
      exact VerticalOscillation.continuous_circleDeriv hu1
    have hsqrt_fluc : √(∫ x : UnitAddCircle, (u τ x - ∫ y : UnitAddCircle, u τ y) ^ 2) ≤
        (1 / 2 : ℝ) * torusLInfNorm (spaceDeriv u τ) := by
      refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by norm_num) (UnitAddCircle.torusLInfNorm_nonneg _),
        ?_⟩
      calc ∫ x : UnitAddCircle, (u τ x - ∫ y : UnitAddCircle, u τ y) ^ 2
          ≤ (1 / 4 : ℝ) * ∫ x : UnitAddCircle, spaceDeriv u τ x ^ 2 := hpoin
        _ ≤ (1 / 4 : ℝ) * torusLInfNorm (spaceDeriv u τ) ^ 2 := by gcongr
        _ = ((1 / 2 : ℝ) * torusLInfNorm (spaceDeriv u τ)) ^ 2 := by ring
    have hmean := h.abs_mean_velocity_le hτ.le
    linarith
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · let tSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have htSeq_lim : Tendsto tSeq atTop (𝓝[Ici (0 : ℝ)] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within tSeq
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun n ↦ mem_Ici.2 (by positivity))
    have hexp_cont : ContinuousOn (fun τ ↦ (3 / 2 : ℝ) * torusLInfNorm (spaceDeriv u τ) +
        (∫ y : UnitAddCircle, |u 0 y|) * Real.exp (-ν * τ)) (Ici 0) :=
      (continuousOn_const.mul
        (UnitAddCircle.continuousOn_torusLInfNorm h.continuousOn_spaceDeriv_u)).add
        (continuousOn_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).continuousOn)
    have hlim_l := ((UnitAddCircle.continuousOn_torusLInfNorm h.continuousOn_u) 0
      (mem_Ici.2 le_rfl)).tendsto.comp htSeq_lim
    have hlim_r := (hexp_cont 0 (mem_Ici.2 le_rfl)).tendsto.comp htSeq_lim
    exact le_of_tendsto_of_tendsto hlim_l hlim_r (Eventually.of_forall fun n ↦ hpos (by positivity))
  · exact hpos ht_pos

private lemma continuous_background_sub {ν k : ℝ} {ρ u φ c : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalEulerPoisson ν k ρ u φ c) {t : ℝ} (ht : 0 ≤ t) (cBar : ℝ) :
    Continuous (fun x : UnitAddCircle ↦ c t x - cBar) :=
  ((UnitAddCircle.continuousOn_of_continuousOn_spaceTimeLift
    h.continuousOn_background).comp_continuous
    (continuous_const.prodMk continuous_id) fun x ↦ ⟨mem_Ici.2 ht, mem_univ x⟩).sub continuous_const

private lemma continuous_rho_sub {ν k : ℝ} {ρ u φ c : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalEulerPoisson ν k ρ u φ c) {t : ℝ} (ht : 0 ≤ t) (cBar : ℝ) :
    Continuous (fun x : UnitAddCircle ↦ ρ t x - cBar) :=
  ((UnitAddCircle.continuousOn_of_continuousOn_spaceTimeLift h.continuousOn_rho).comp_continuous
    (continuous_const.prodMk continuous_id) fun x ↦ ⟨mem_Ici.2 ht, mem_univ x⟩).sub continuous_const

private lemma abs_rho_sub_cBar_le {ρMax cBar r : ℝ} (hρ_pos : 0 < r) (hρ_le : r ≤ ρMax)
    (hcBar : 0 < cBar) :
    |r - cBar| ≤ ρMax * cBar * |1 / r - 1 / cBar| := by
  have hid : r - cBar = -r * cBar * (1 / r - 1 / cBar) := by
    field_simp [hρ_pos.ne', hcBar.ne']; ring
  rw [hid, abs_mul, abs_mul, abs_neg, abs_of_pos hρ_pos, abs_of_pos hcBar]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ_le hcBar.le) (abs_nonneg _)

private lemma abs_spaceDeriv_u_le_mul {ρMax r ux : ℝ} (hρ_pos : 0 < r) (hρ_le : r ≤ ρMax) :
    |ux| ≤ ρMax * |ux / r| := by
  have hid : ux = (ux / r) * r := by field_simp [hρ_pos.ne']
  conv_lhs => rw [hid]
  rw [abs_mul, abs_of_pos hρ_pos, mul_comm]
  exact mul_le_mul_of_nonneg_right hρ_le (abs_nonneg _)

private lemma norm_recovery_of_lagr_bounds {ν ρMin ρMax M cBar t E : ℝ}
    {ρ u φ c : ℝ → UnitAddCircle → ℝ} (h : IsClassicalEulerPoisson ν 1 ρ u φ c)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) (hcBar : 0 < cBar) (ht : 0 ≤ t)
    (hs : ∀ x : UnitAddCircle, |1 / ρ t x - 1 / cBar| ≤ E)
    (hw : ∀ x : UnitAddCircle, |spaceDeriv u t x / ρ t x| ≤ E) :
    torusLInfNorm (fun x ↦ ρ t x - cBar) ≤ ρMax * cBar * E ∧
      torusLInfNorm (spaceDeriv u t) ≤ ρMax * E ∧
      torusLInfNorm (spaceDeriv (spaceDeriv φ) t) ≤
        ρMax * cBar * E + torusLInfNorm (fun x ↦ c t x - cBar) ∧
      torusLInfNorm (spaceDeriv φ t) ≤
        ρMax * cBar * E + torusLInfNorm (fun x ↦ c t x - cBar) ∧
      torusLInfNorm (u t) ≤ (3 / 2 : ℝ) * (ρMax * E) +
        (∫ y : UnitAddCircle, |u 0 y|) * Real.exp (-ν * t) := by
  have hρ_norm : torusLInfNorm (fun x ↦ ρ t x - cBar) ≤ ρMax * cBar * E :=
    UnitAddCircle.torusLInfNorm_le fun x ↦
      (abs_rho_sub_cBar_le (hb.rho_pos ht x) (hb.rho_le ht x) hcBar).trans
        (mul_le_mul_of_nonneg_left (hs x) (mul_nonneg hb.rhoMax_pos.le hcBar.le))
  have hux_norm : torusLInfNorm (spaceDeriv u t) ≤ ρMax * E :=
    UnitAddCircle.torusLInfNorm_le fun x ↦
      (abs_spaceDeriv_u_le_mul (hb.rho_pos ht x) (hb.rho_le ht x)).trans
        (mul_le_mul_of_nonneg_left (hw x) hb.rhoMax_pos.le)
  have hφxx_norm : torusLInfNorm (spaceDeriv (spaceDeriv φ) t) ≤
      ρMax * cBar * E + torusLInfNorm (fun x ↦ c t x - cBar) :=
    UnitAddCircle.torusLInfNorm_le fun x ↦ (abs_spaceDeriv2_phi_le h ht cBar x).trans
      (add_le_add ((UnitAddCircle.abs_le_torusLInfNorm (continuous_rho_sub h ht cBar) x).trans
        hρ_norm) (UnitAddCircle.abs_le_torusLInfNorm (continuous_background_sub h ht cBar) x))
  have hφx_norm := (torusLInfNorm_spaceDeriv_phi_le h ht).trans hφxx_norm
  have hu_norm : torusLInfNorm (u t) ≤
      (3 / 2 : ℝ) * (ρMax * E) + (∫ y : UnitAddCircle, |u 0 y|) * Real.exp (-ν * t) :=
    (torusLInfNorm_u_le h ht).trans (add_le_add (mul_le_mul_of_nonneg_left hux_norm (by norm_num))
      le_rfl)
  exact ⟨hρ_norm, hux_norm, hφxx_norm, hφx_norm, hu_norm⟩

/-- Part (1) of Theorem `thm:general`: if `‖c(t, ·) - cBar‖_{L^∞} → 0`, then
`‖(ρ - cBar, u, ∂_x u, ∂_x φ, ∂_x^2 φ)(t)‖_{L^∞} → 0` as `t → ∞`. -/
theorem general_asymptotic_convergence {ν ρMin ρMax M cMin cMax cBar : ℝ}
    {ρ u φ c : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalEulerPoisson ν 1 ρ u φ c)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M)
    (hc : HasBackgroundBounds c cMin cMax)
    (hcBar : 0 < cBar)
    (hlim : Tendsto (fun t ↦ torusLInfNorm (fun x ↦ c t x - cBar)) atTop (𝓝 0)) :
    Tendsto
      (fun t ↦ generalQuantNorm5 (fun x ↦ ρ t x - cBar) (u t) (spaceDeriv u t)
        (spaceDeriv φ t) (spaceDeriv (spaceDeriv φ) t))
      atTop (𝓝 0) := by
  let B : ℝ := phasePlaneBound ρMin M
  have hB : 0 < B := phasePlaneBound_pos hb.rhoMin_pos M
  let g : ℝ → ℝ := fun t ↦ torusLInfNorm (fun x ↦ c t x - cBar)
  have hg_cont : ContinuousOn g (Ici 0) :=
    UnitAddCircle.continuousOn_torusLInfNorm
      ((h.continuousOn_background.sub (continuousOn_const (c := cBar))).congr fun _ _ ↦ by
        simp only [Pi.sub_apply, UnitAddCircle.spaceTimeLift_apply])
  have hg_nonneg : ∀ t ≥ 0, 0 ≤ g t := fun t _ ↦ UnitAddCircle.torusLInfNorm_nonneg _
  let rhs : ℝ → ℝ := fun t ↦ phaseDecayConst0 ν B cMin cMax *
    (Real.exp (-phaseDecayRate0 ν cBar * t) + sSup (g '' Icc (t / 2) t))
  have hrhs_tendsto : Tendsto rhs atTop (𝓝 0) :=
    tendsto_phase_asymptotic_bound (phaseDecayRate0_pos h.nu_pos hcBar) hg_nonneg hlim
  have hpt : ∀ t ≥ 0, ∀ x : UnitAddCircle,
      (1 / ρ t x - 1 / cBar) ^ 2 + (spaceDeriv u t x / ρ t x) ^ 2 ≤ rhs t := by
    intro t ht x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    let x₀ := charCurve u t y 0
    have hhit : charCurve u 0 x₀ t = y := charCurve_backward_hit h hb ht y
    have hdec := (phase_asymptotic_decay_explicit h.nu_pos hB hc.cMin_pos hc.cMin_le_cMax hcBar
      hg_cont hg_nonneg hlim (isPhasePlaneSol_lagr h hb x₀)
      (fun τ hτ ↦ ⟨abs_lagrS_le hb _ hτ, abs_lagrW_le hb _ hτ⟩)
      (fun τ hτ ↦ hc.c_mem_Icc hτ _)
      (fun τ hτ ↦ UnitAddCircle.abs_le_torusLInfNorm
        (continuous_background_sub h hτ cBar) _)).1 t ht
    simpa only [lagrS_apply, lagrW_apply, hhit] using hdec
  have hbound : ∀ t ≥ 0,
      generalQuantNorm5 (fun x ↦ ρ t x - cBar) (u t) (spaceDeriv u t)
        (spaceDeriv φ t) (spaceDeriv (spaceDeriv φ) t) ≤
        max (ρMax * cBar * √(rhs t) + g t) ((3 / 2 : ℝ) * (ρMax * √(rhs t)) +
          (∫ y : UnitAddCircle, |u 0 y|) * Real.exp (-ν * t)) := by
    intro t ht
    have hsqrt_nn : 0 ≤ √(rhs t) := Real.sqrt_nonneg _
    have hs : ∀ x : UnitAddCircle, |1 / ρ t x - 1 / cBar| ≤ √(rhs t) := fun x ↦
      Real.le_sqrt_of_sq_le
        (by rw [sq_abs]; linarith [hpt t ht x, sq_nonneg (spaceDeriv u t x / ρ t x)])
    have hw : ∀ x : UnitAddCircle, |spaceDeriv u t x / ρ t x| ≤ √(rhs t) := fun x ↦
      Real.le_sqrt_of_sq_le
        (by rw [sq_abs]; linarith [hpt t ht x, sq_nonneg (1 / ρ t x - 1 / cBar)])
    obtain ⟨hρ_n, hux_n, hφxx_n, hφx_n, hu_n⟩ :=
      norm_recovery_of_lagr_bounds h hb hcBar ht hs hw
    refine generalQuantNorm5_le
      ((hρ_n.trans (le_add_of_nonneg_right (hg_nonneg t ht))).trans (le_max_left _ _))
      (hu_n.trans (le_max_right _ _)) ?_
      (hφx_n.trans (le_max_left _ _)) (hφxx_n.trans (le_max_left _ _))
    have hux1 : ρMax * √(rhs t) ≤ (3 / 2 : ℝ) * (ρMax * √(rhs t)) := by
      nlinarith [mul_nonneg hb.rhoMax_pos.le hsqrt_nn]
    have hint_nn : 0 ≤ (∫ y : UnitAddCircle, |u 0 y|) * Real.exp (-ν * t) :=
      mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (Real.exp_pos _).le
    exact ((hux_n.trans hux1).trans (le_add_of_nonneg_right hint_nn)).trans (le_max_right _ _)
  have hsqrt_lim : Tendsto (fun t ↦ √(rhs t)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hrhs_tendsto.sqrt
  have hexp_lim : Tendsto (fun t ↦ (∫ y : UnitAddCircle, |u 0 y|) * Real.exp (-ν * t))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 h.nu_pos)))
  have ht1 : Tendsto (fun t ↦ ρMax * cBar * √(rhs t) + g t) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (tendsto_const_nhds.mul hsqrt_lim).add hlim
  have ht2 : Tendsto (fun t ↦ (3 / 2 : ℝ) * (ρMax * √(rhs t)) +
      (∫ y : UnitAddCircle, |u 0 y|) * Real.exp (-ν * t)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul hsqrt_lim)).add hexp_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [max_self] using ht1.max ht2)
    (Eventually.of_forall fun t ↦ generalQuantNorm5_nonneg _ _ _ _ _)
    (eventually_atTop.2 ⟨0, hbound⟩)

/-- Exponential decay rate `min (phaseDecayRate2 r₁ ν cBar) ν` for Theorem `thm:general` (2). -/
def generalDecayRate2 (r₁ ν cBar : ℝ) : ℝ := min (phaseDecayRate2 r₁ ν cBar) ν
theorem generalDecayRate2_def (r₁ ν cBar : ℝ) :
    generalDecayRate2 r₁ ν cBar = min (phaseDecayRate2 r₁ ν cBar) ν := by
  unfold generalDecayRate2; rfl

/-- Strict positivity of `generalDecayRate2 r₁ ν cBar`. -/
theorem generalDecayRate2_pos {r₁ ν cBar : ℝ} (hr₁ : 0 < r₁) (hν : 0 < ν) (hcBar : 0 < cBar) :
    0 < generalDecayRate2 r₁ ν cBar :=
  lt_min (phaseDecayRate2_pos hr₁ hν hcBar) hν

/-- Uniform exponential decay constant for Theorem `thm:general` (2), monotone in `u₀L1`. -/
def generalDecayConst2 (ν C₁ ρMin ρMax M cMin cMax u₀L1 : ℝ) : ℝ :=
  max (ρMax * cMax) (3 / 2 * ρMax) *
      phaseDecayConst2 ν C₁ (phasePlaneBound ρMin M) cMin cMax + C₁ + u₀L1
theorem generalDecayConst2_def (ν C₁ ρMin ρMax M cMin cMax u₀L1 : ℝ) :
    generalDecayConst2 ν C₁ ρMin ρMax M cMin cMax u₀L1 =
      max (ρMax * cMax) (3 / 2 * ρMax) *
          phaseDecayConst2 ν C₁ (phasePlaneBound ρMin M) cMin cMax + C₁ + u₀L1 := by
  unfold generalDecayConst2; rfl

/-- Strict positivity of `generalDecayConst2`. -/
theorem generalDecayConst2_pos {ν C₁ ρMin ρMax M cMin cMax u₀L1 : ℝ}
    (hν : 0 < ν) (hρMin : 0 < ρMin) (hρ : ρMin ≤ ρMax) (hM : 0 < M)
    (hcMin : 0 < cMin) (hc : cMin ≤ cMax) (hC₁ : 0 ≤ C₁) (hu₀ : 0 ≤ u₀L1) :
    0 < generalDecayConst2 ν C₁ ρMin ρMax M cMin cMax u₀L1 := by
  rw [generalDecayConst2_def]
  have hB : 0 < phasePlaneBound ρMin M := div_pos (lt_of_lt_of_le hM (le_max_right 1 M)) hρMin
  have hK := phaseDecayConst2_pos (C₁ := C₁) hν hB hcMin hc
  have hmax : 0 < max (ρMax * cMax) (3 / 2 * ρMax) :=
    lt_of_lt_of_le (mul_pos (hρMin.trans_le hρ) (hcMin.trans_le hc)) (le_max_left _ _)
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos hmax hK) hC₁) hu₀

/-- Monotonicity of `generalDecayConst2` in `u₀L1`. -/
theorem generalDecayConst2_mono_u0L1 {ν C₁ ρMin ρMax M cMin cMax u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) :
    generalDecayConst2 ν C₁ ρMin ρMax M cMin cMax u₁ ≤
      generalDecayConst2 ν C₁ ρMin ρMax M cMin cMax u₂ := by
  rw [generalDecayConst2_def, generalDecayConst2_def]; gcongr

/-- Uniform explicit exponential convergence for Theorem `thm:general` (2) with
`u₀L1 = ∫ y, |u 0 y|`. -/
theorem general_exponential_convergence_uniform {ν C₁ r₁ ρMin ρMax M cMin cMax cBar : ℝ}
    {ρ u φ c : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalEulerPoisson ν 1 ρ u φ c)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M)
    (hc : HasBackgroundBounds c cMin cMax)
    (hcBar : 0 < cBar) (hr₁ : 0 < r₁)
    (hexp : ∀ t ≥ 0, torusLInfNorm (fun x ↦ c t x - cBar) ≤ C₁ * Real.exp (-r₁ * t)) :
    ∀ t ≥ 0,
      generalQuantNorm5 (fun x ↦ ρ t x - cBar) (u t) (spaceDeriv u t)
        (spaceDeriv φ t) (spaceDeriv (spaceDeriv φ) t) ≤
        generalDecayConst2 ν C₁ ρMin ρMax M cMin cMax (∫ y : UnitAddCircle, |u 0 y|) *
          Real.exp (-generalDecayRate2 r₁ ν cBar * t) := by
  have hC₁ : 0 ≤ C₁ := by
    have h0 := hexp 0 le_rfl
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    exact (UnitAddCircle.torusLInfNorm_nonneg _).trans h0
  have hcBar_le_cMax : cBar ≤ cMax := by
    have htend : Tendsto (fun t ↦ cMax + C₁ * Real.exp (-r₁ * t)) atTop (𝓝 cMax) := by
      have hlin : Tendsto (fun t ↦ -r₁ * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hr₁)
      simpa only [Function.comp_def, mul_zero, add_zero] using
        tendsto_const_nhds.add (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin))
    refine ge_of_tendsto htend (eventually_atTop.2 ⟨0, fun t ht ↦ ?_⟩)
    have hpt :=
      (UnitAddCircle.abs_le_torusLInfNorm (continuous_background_sub h ht cBar) 0).trans (hexp t ht)
    linarith [(abs_le.1 hpt).1, hc.c_le ht 0]
  let B : ℝ := phasePlaneBound ρMin M
  have hB : 0 < B := phasePlaneBound_pos hb.rhoMin_pos M
  let K : ℝ := phaseDecayConst2 ν C₁ B cMin cMax
  let r₂ : ℝ := generalDecayRate2 r₁ ν cBar
  have hK_nn : 0 ≤ K := (phaseDecayConst2_pos h.nu_pos hB hc.cMin_pos hc.cMin_le_cMax).le
  have hr₂_le_phase : r₂ ≤ phaseDecayRate2 r₁ ν cBar := min_le_left _ _
  have hr₂_le_r₁ : r₂ ≤ r₁ := hr₂_le_phase.trans (by
    rw [phaseDecayRate2_def]; linarith [min_le_right (phaseLambda ν cBar / 4) r₁])
  have hr₂_le_ν : r₂ ≤ ν := min_le_right _ _
  intro t ht
  have hexp_phase : Real.exp (-phaseDecayRate2 r₁ ν cBar * t) ≤ Real.exp (-r₂ * t) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hexp_r₁ : Real.exp (-r₁ * t) ≤ Real.exp (-r₂ * t) := Real.exp_le_exp.2 (by nlinarith)
  have hexp_ν : Real.exp (-ν * t) ≤ Real.exp (-r₂ * t) := Real.exp_le_exp.2 (by nlinarith)
  have hpt : ∀ x : UnitAddCircle,
      |1 / ρ t x - 1 / cBar| + |spaceDeriv u t x / ρ t x| ≤ K * Real.exp (-r₂ * t) := by
    intro x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    let x₀ := charCurve u t y 0
    have hhit : charCurve u 0 x₀ t = y := charCurve_backward_hit h hb ht y
    have hdec := phase_exponential_decay_uniform h.nu_pos hr₁ hB hc.cMin_pos hc.cMin_le_cMax
      hcBar (isPhasePlaneSol_lagr h hb x₀)
      (fun τ hτ ↦ ⟨abs_lagrS_le hb _ hτ, abs_lagrW_le hb _ hτ⟩)
      (fun τ hτ ↦ hc.c_mem_Icc hτ _)
      (fun τ hτ ↦ (UnitAddCircle.abs_le_torusLInfNorm
        (continuous_background_sub h hτ cBar) _).trans (hexp τ hτ))
      t ht
    rw [lagrS_apply, lagrW_apply, hhit] at hdec
    exact hdec.trans (mul_le_mul_of_nonneg_left hexp_phase hK_nn)
  obtain ⟨hρ_n, hux_n, hφxx_n, hφx_n, hu_n⟩ := norm_recovery_of_lagr_bounds h hb hcBar ht
    (fun x ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hpt x))
    (fun x ↦ (le_add_of_nonneg_left (abs_nonneg _)).trans (hpt x))
  let C₂ := generalDecayConst2 ν C₁ ρMin ρMax M cMin cMax (∫ y : UnitAddCircle, |u 0 y|)
  have hu₀_nn : 0 ≤ ∫ y : UnitAddCircle, |u 0 y| := integral_nonneg fun _ ↦ abs_nonneg _
  have hC₂_left : ρMax * cMax * K + C₁ ≤ C₂ := by
    dsimp only [C₂]; rw [generalDecayConst2_def]
    have hm := mul_le_mul_of_nonneg_right (le_max_left (ρMax * cMax) (3 / 2 * ρMax)) hK_nn
    linarith
  have hC₂_right : 3 / 2 * ρMax * K + ∫ y : UnitAddCircle, |u 0 y| ≤ C₂ := by
    dsimp only [C₂]; rw [generalDecayConst2_def]
    have hm := mul_le_mul_of_nonneg_right (le_max_right (ρMax * cMax) (3 / 2 * ρMax)) hK_nn
    linarith
  have hexp_pos : 0 ≤ Real.exp (-r₂ * t) := (Real.exp_pos _).le
  have hρc_le : ρMax * cBar ≤ ρMax * cMax :=
    mul_le_mul_of_nonneg_left hcBar_le_cMax hb.rhoMax_pos.le
  have hρK_le : ρMax * cBar * K ≤ C₂ :=
    (mul_le_mul_of_nonneg_right hρc_le hK_nn).trans (by linarith)
  have huxK_le : ρMax * K ≤ C₂ := by nlinarith [hb.rhoMax_pos.le, hK_nn, hu₀_nn]
  have hφxx_ub : torusLInfNorm (spaceDeriv (spaceDeriv φ) t) ≤ C₂ * Real.exp (-r₂ * t) := by
    have hc_le : torusLInfNorm (fun x ↦ c t x - cBar) ≤ C₁ * Real.exp (-r₂ * t) :=
      (hexp t ht).trans (mul_le_mul_of_nonneg_left hexp_r₁ hC₁)
    have h1 : ρMax * cBar * (K * Real.exp (-r₂ * t)) + torusLInfNorm (fun x ↦ c t x - cBar) ≤
        (ρMax * cMax * K + C₁) * Real.exp (-r₂ * t) := by
      have hrc : ρMax * cBar * (K * Real.exp (-r₂ * t)) ≤ ρMax * cMax * K * Real.exp (-r₂ * t) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρc_le hK_nn) hexp_pos
      linarith
    exact hφxx_n.trans (h1.trans (mul_le_mul_of_nonneg_right hC₂_left hexp_pos))
  refine generalQuantNorm5_le (hρ_n.trans ?_) (hu_n.trans ?_) (hux_n.trans ?_)
    ((torusLInfNorm_spaceDeriv_phi_le h ht).trans hφxx_ub) hφxx_ub
  · calc ρMax * cBar * (K * Real.exp (-r₂ * t))
        = (ρMax * cBar * K) * Real.exp (-r₂ * t) := by ring
      _ ≤ C₂ * Real.exp (-r₂ * t) := mul_le_mul_of_nonneg_right hρK_le hexp_pos
  · calc 3 / 2 * (ρMax * (K * Real.exp (-r₂ * t))) +
          (∫ y : UnitAddCircle, |u 0 y|) * Real.exp (-ν * t)
        ≤ 3 / 2 * ρMax * K * Real.exp (-r₂ * t) +
          (∫ y : UnitAddCircle, |u 0 y|) * Real.exp (-r₂ * t) := by
            nlinarith [mul_le_mul_of_nonneg_left hexp_ν hu₀_nn]
      _ = (3 / 2 * ρMax * K + ∫ y : UnitAddCircle, |u 0 y|) * Real.exp (-r₂ * t) := by ring
      _ ≤ C₂ * Real.exp (-r₂ * t) := mul_le_mul_of_nonneg_right hC₂_right hexp_pos
  · calc ρMax * (K * Real.exp (-r₂ * t))
        = (ρMax * K) * Real.exp (-r₂ * t) := by ring
      _ ≤ C₂ * Real.exp (-r₂ * t) := mul_le_mul_of_nonneg_right huxK_le hexp_pos

private lemma generalQuantNorm5_apriori_le {ν ρMin ρMax M cMin cMax cBar C₁ r₁ u₀L1 : ℝ}
    {ρ u φ c : ℝ → UnitAddCircle → ℝ} (h : IsClassicalEulerPoisson ν 1 ρ u φ c)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) (hc : HasBackgroundBounds c cMin cMax)
    (hr₁ : 0 < r₁) (hu₀ : ∫ x : UnitAddCircle, |u 0 x| ≤ u₀L1)
    (hexp : ∀ t ≥ 0, torusLInfNorm (fun x ↦ c t x - cBar) ≤ C₁ * Real.exp (-r₁ * t))
    {t : ℝ} (ht : 0 ≤ t) :
    generalQuantNorm5 (fun x ↦ ρ t x - cBar) (u t) (spaceDeriv u t) (spaceDeriv φ t)
      (spaceDeriv (spaceDeriv φ) t) ≤ max (ρMax + cMax) ((3 / 2) * M + u₀L1) := by
  have hCexp : Tendsto (fun τ ↦ C₁ * Real.exp (-r₁ * τ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hr₁)))
  have hpt (τ : ℝ) (hτ : 0 ≤ τ) := abs_le.1
    ((UnitAddCircle.abs_le_torusLInfNorm (continuous_background_sub h hτ cBar) 0).trans (hexp τ hτ))
  have hcBar_min : cMin ≤ cBar := le_of_tendsto
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := cMin)).sub hCexp)
    (eventually_atTop.2 ⟨(0 : ℝ), fun τ hτ ↦ by linarith [hc.le_c hτ 0, (hpt τ hτ).2]⟩)
  have hcBar_max : cBar ≤ cMax := ge_of_tendsto
    (by simpa only [add_zero] using (tendsto_const_nhds (x := cMax)).add hCexp)
    (eventually_atTop.2 ⟨(0 : ℝ), fun τ hτ ↦ by linarith [hc.c_le hτ 0, (hpt τ hτ).1]⟩)
  have hux_le : torusLInfNorm (spaceDeriv u t) ≤ M :=
    UnitAddCircle.torusLInfNorm_le fun x ↦ hb.spaceDeriv_u_abs_le ht x
  have hu_nn : 0 ≤ ∫ y : UnitAddCircle, |u 0 y| := integral_nonneg fun _ ↦ abs_nonneg _
  have hexp_le : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [h.nu_pos, ht])
  have hφxx_le : torusLInfNorm (spaceDeriv (spaceDeriv φ) t) ≤ ρMax + cMax :=
    UnitAddCircle.torusLInfNorm_le fun x ↦ by
      rw [← abs_neg, h.poisson_eq ht x]
      exact abs_le.2 ⟨by linarith [hb.rho_pos ht x, hb.rhoMax_pos, hc.c_le ht x],
        by linarith [hb.rho_le ht x, hc.c_pos ht x, hc.cMax_pos]⟩
  refine generalQuantNorm5_le ((UnitAddCircle.torusLInfNorm_le fun x ↦ abs_le.2
      ⟨by linarith [hb.rho_pos ht x, hb.rhoMax_pos, hcBar_max],
        by linarith [hb.rho_le ht x, hc.cMin_pos, hc.cMax_pos, hcBar_min]⟩).trans (le_max_left _ _))
    (((torusLInfNorm_u_le h ht).trans (by nlinarith)).trans (le_max_right _ _))
    ((hux_le.trans (by linarith [hb.M_pos, hu_nn, hu₀])).trans (le_max_right _ _))
    (((torusLInfNorm_spaceDeriv_phi_le h ht).trans hφxx_le).trans (le_max_left _ _))
    (hφxx_le.trans (le_max_left _ _))

private def nuSepScale (ν : ℝ) : ℝ := Real.sqrt (max (ν + 3 / ν) 1)
private lemma nuSepScale_ge_one {ν : ℝ} : 1 ≤ nuSepScale ν :=
  Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (le_max_right _ _))
private def generalDecayConstIndep (C₁ ρMin ρMax M cMin cMax u₀L1 : ℝ) : ℝ :=
  let B := phasePlaneBound ρMin M
  max (ρMax * cMax) (3 / 2 * ρMax) * Real.sqrt (2 * (4 / min cMin 1) *
    (2 * ((cMax / 2) * (B + 1 / cMin) ^ 2 + (1 / 2) * B ^ 2) +
      4 * (B * (B + (Real.sqrt cMax / 2) * (B + 1 / cMin))) * max C₁ 0 *
        max (1 / (2 * cMin) + 1 / 2) (2 / Real.sqrt cMin))) + C₁ + u₀L1

private lemma generalDecayConst2_le_nuSepScale {ν C₁ ρMin ρMax M cMin cMax u₀L1 : ℝ}
    (hν : 0 < ν) (hρMin : 0 < ρMin) (hρ : ρMin ≤ ρMax) (hcMin : 0 < cMin) (hc : cMin ≤ cMax)
    (hC₁ : 0 ≤ C₁) (hu₀ : 0 ≤ u₀L1) :
    generalDecayConst2 ν C₁ ρMin ρMax M cMin cMax u₀L1 ≤
      nuSepScale ν * generalDecayConstIndep C₁ ρMin ρMax M cMin cMax u₀L1 := by
  set B := phasePlaneBound ρMin M; set T := max (ν + 3 / ν) 1
  set L₀ := max (1 / (2 * cMin) + 1 / 2) (2 / Real.sqrt cMin)
  have hT1 : 1 ≤ T := le_max_right _ _; have hT_nn : 0 ≤ T := zero_le_one.trans hT1
  have hlam : 1 / phaseLambda ν cMin ≤ T * L₀ := by
    rw [phaseLambda_def]
    rcases le_total (ν / (ν ^ 2 / (2 * cMin) + 3 / 2)) (Real.sqrt cMin / 2) with hle | hle
    · rw [min_eq_left hle, show 1 / (ν / (ν ^ 2 / (2 * cMin) + 3 / 2)) =
          ν * (1 / (2 * cMin)) + (3 / ν) * (1 / 2) by field_simp [hν.ne', hcMin.ne']]
      have hTν : ν ≤ T := le_trans (le_add_of_nonneg_right (by positivity)) (le_max_left _ _)
      have hT3 : 3 / ν ≤ T := le_trans (le_add_of_nonneg_left hν.le) (le_max_left _ _)
      exact (by nlinarith [show 0 ≤ 1 / (2 * cMin) by positivity] : _ ≤
          T * (1 / (2 * cMin) + 1 / 2)).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hT_nn)
    · rw [min_eq_right hle, show 1 / (Real.sqrt cMin / 2) = 1 * (2 / Real.sqrt cMin) by ring]
      exact (mul_le_mul_of_nonneg_right hT1 (by positivity)).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hT_nn)
  have := phasePlaneBound_pos hρMin M; have := hcMin.trans_le hc; have := hρMin.trans_le hρ
  have := lt_min hcMin one_pos
  set m := 2 * (4 / min cMin 1); set a := 2 * ((cMax / 2) * (B + 1 / cMin) ^ 2 + (1 / 2) * B ^ 2)
  set b := 4 * (B * (B + (Real.sqrt cMax / 2) * (B + 1 / cMin))) * max C₁ 0
  have hphase : phaseDecayConst2 ν C₁ B cMin cMax ≤
      nuSepScale ν * Real.sqrt (m * (a + b * L₀)) := by
    rw [phaseDecayConst2_def, nuSepScale, ← Real.sqrt_mul hT_nn, div_eq_mul_one_div b]
    exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left
      (by positivity : 0 ≤ a) hT1) (mul_le_mul_of_nonneg_left hlam (by positivity : 0 ≤ b)))
      (by positivity : 0 ≤ m)).trans_eq (by ring :
        m * (T * a + b * (T * L₀)) = T * (m * (a + b * L₀))))
  rw [generalDecayConst2_def, generalDecayConstIndep]
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hphase (by positivity))
      (le_mul_of_one_le_left hC₁ nuSepScale_ge_one))
    (le_mul_of_one_le_left hu₀ nuSepScale_ge_one)).trans_eq (by ring)

private lemma exp_interp_le {Q K S r t : ℝ} (hK : 0 ≤ K) (hS : 1 ≤ S) (hr : 0 < r)
    (hQ_unif : Q ≤ K) (hQ_exp : Q ≤ S * K * Real.exp (-r * t)) :
    Q ≤ Real.exp 1 * K * Real.exp (-(r / (1 + Real.log S)) * t) := by
  set L := Real.log S; set r' := r / (1 + L)
  have hL : 0 ≤ L := Real.log_nonneg hS; have h1L : 0 < 1 + L := by linarith
  rcases le_or_gt t (L / r) with ht_le | ht_gt
  · have hr't : r' * t ≤ 1 := (show r' * t = r * t / (1 + L) by dsimp only [r']; ring) ▸
      (div_le_one h1L).2 (by linarith [(le_div_iff₀ hr).1 ht_le])
    have hexp : 1 ≤ Real.exp 1 * Real.exp (-r' * t) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    exact hQ_unif.trans ((le_mul_of_one_le_right hK hexp).trans_eq (by dsimp only [r', L]; ring))
  · have hdiff : 0 ≤ r - r' := (show r - r' = r * L / (1 + L) by
      dsimp only [r']; field_simp [h1L.ne']; ring) ▸ by positivity
    have h1 : L - 1 ≤ (r - r') * (L / r) := by
      rw [show (r - r') * (L / r) = L ^ 2 / (1 + L) by
        dsimp only [r']; field_simp [hr.ne', h1L.ne']; ring, le_div_iff₀ h1L]; nlinarith
    refine hQ_exp.trans ((by
        rw [show S = Real.exp L from (Real.exp_log (one_pos.trans_le hS)).symm,
          sub_eq_add_neg, Real.exp_add]; ring :
        S * K * Real.exp (-r * t) = K * Real.exp (L - r * t)).symm ▸
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
        linarith [mul_le_mul_of_nonneg_left ht_gt.le hdiff] : L - r * t ≤ 1 - r' * t))
        hK).trans_eq (by rw [sub_eq_add_neg, Real.exp_add]; dsimp only [r', L]; ring))

/-- Parameter-independence formulation of Theorem `thm:general` (2): `C₂` depends only on
`(C₁, ρMin, ρMax, M, cMin, cMax, u₀L1)` (independent of `ν`, `r₁`, `cBar`, and the solution) and
`r₂` depends only on `(r₁, ν, cBar)` (independent of `C₁, ρMin, ρMax, M, cMin, cMax, u₀L1`). -/
theorem general_exponential_convergence_param_indep :
    ∃ C₂ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ, ∃ r₂ : ℝ → ℝ → ℝ → ℝ,
      (∀ {C₁ ρMin ρMax M cMin cMax u₀L1 : ℝ},
        0 < ρMin → ρMin ≤ ρMax → 0 < M → 0 < cMin → cMin ≤ cMax →
        0 ≤ C₁ → 0 ≤ u₀L1 →
        0 < C₂ C₁ ρMin ρMax M cMin cMax u₀L1) ∧
      (∀ {r₁ ν cBar : ℝ}, 0 < r₁ → 0 < ν → 0 < cBar → 0 < r₂ r₁ ν cBar) ∧
      ∀ {ν ρMin ρMax M cMin cMax cBar C₁ r₁ u₀L1 : ℝ},
        0 < ν → 0 < ρMin → ρMin ≤ ρMax → 0 < M →
        0 < cMin → cMin ≤ cMax → 0 < cBar →
        0 ≤ C₁ → 0 < r₁ → 0 ≤ u₀L1 →
        ∀ ρ u φ c : ℝ → UnitAddCircle → ℝ,
          IsClassicalEulerPoisson ν 1 ρ u φ c →
          HasDensityVelBounds ρ u ρMin ρMax M →
          HasBackgroundBounds c cMin cMax →
          ∫ x : UnitAddCircle, |u 0 x| ≤ u₀L1 →
          (∀ t ≥ 0, torusLInfNorm (fun x ↦ c t x - cBar) ≤ C₁ * Real.exp (-r₁ * t)) →
          ∀ t ≥ 0,
            generalQuantNorm5 (fun x ↦ ρ t x - cBar) (u t) (spaceDeriv u t)
              (spaceDeriv φ t) (spaceDeriv (spaceDeriv φ) t) ≤
              C₂ C₁ ρMin ρMax M cMin cMax u₀L1 * Real.exp (-r₂ r₁ ν cBar * t) :=
  ⟨fun C₁ ρMin ρMax M cMin cMax u₀L1 ↦
      Real.exp 1 * max (max (ρMax + cMax) ((3 / 2) * M + u₀L1))
        (generalDecayConstIndep C₁ ρMin ρMax M cMin cMax u₀L1),
    fun r₁ ν cBar ↦ generalDecayRate2 r₁ ν cBar / (1 + Real.log (nuSepScale ν)),
    fun hρMin hρ _ hcMin hc _ _ ↦ mul_pos (Real.exp_pos 1) ((add_pos (hρMin.trans_le hρ)
      (hcMin.trans_le hc)).trans_le ((le_max_left _ _).trans (le_max_left _ _))),
    fun {_ ν _} hr₁ hν hcBar ↦ div_pos (generalDecayRate2_pos hr₁ hν hcBar)
      (by linarith [Real.log_nonneg (@nuSepScale_ge_one ν)]),
    fun hν hρMin hρ _ hcMin hc hcBar hC₁ hr₁ hu₀ _ _ _ _ h hb hc_bnd hu₀_le hexp t ht ↦
      exp_interp_le ((add_pos (hρMin.trans_le hρ) (hcMin.trans_le hc)).le.trans
        ((le_max_left _ _).trans (le_max_left _ _))) nuSepScale_ge_one
        (generalDecayRate2_pos hr₁ hν hcBar)
        ((generalQuantNorm5_apriori_le h hb hc_bnd hr₁ hu₀_le hexp ht).trans (le_max_left _ _))
        (((general_exponential_convergence_uniform h hb hc_bnd hcBar hr₁ hexp t ht).trans
          (mul_le_mul_of_nonneg_right (generalDecayConst2_mono_u0L1 hu₀_le)
            (Real.exp_pos _).le)).trans (mul_le_mul_of_nonneg_right
          ((generalDecayConst2_le_nuSepScale hν hρMin hρ hcMin hc hC₁ hu₀).trans
            (mul_le_mul_of_nonneg_left (le_max_right _ _)
              (zero_le_one.trans nuSepScale_ge_one))) (Real.exp_pos _).le))⟩

/-- Part (2) of Theorem `thm:general`: uniform exponential convergence in `generalQuantNorm5` for
all global classical solutions satisfying uniform density, velocity-gradient, background, and
initial velocity `L^1` bounds. -/
theorem general_exponential_convergence {ν ρMin ρMax M cMin cMax cBar C₁ r₁ u₀L1 : ℝ}
    (hν : 0 < ν) (hρMin : 0 < ρMin) (hρ : ρMin ≤ ρMax) (hM : 0 < M)
    (hcMin : 0 < cMin) (hc : cMin ≤ cMax) (hcBar : 0 < cBar)
    (hC₁ : 0 < C₁) (hr₁ : 0 < r₁) (hu₀ : 0 ≤ u₀L1) :
    ∃ C₂ > 0, ∃ r₂ > 0,
      ∀ ρ u φ c : ℝ → UnitAddCircle → ℝ,
        IsClassicalEulerPoisson ν 1 ρ u φ c →
        HasDensityVelBounds ρ u ρMin ρMax M →
        HasBackgroundBounds c cMin cMax →
        ∫ x : UnitAddCircle, |u 0 x| ≤ u₀L1 →
        (∀ t ≥ 0, torusLInfNorm (fun x ↦ c t x - cBar) ≤ C₁ * Real.exp (-r₁ * t)) →
        ∀ t ≥ 0,
          generalQuantNorm5 (fun x ↦ ρ t x - cBar) (u t) (spaceDeriv u t)
            (spaceDeriv φ t) (spaceDeriv (spaceDeriv φ) t) ≤ C₂ * Real.exp (-r₂ * t) := by
  obtain ⟨C₂, r₂, hC₂, hr₂, hmain⟩ := general_exponential_convergence_param_indep
  exact ⟨C₂ C₁ ρMin ρMax M cMin cMax u₀L1, hC₂ hρMin hρ hM hcMin hc hC₁.le hu₀,
    r₂ r₁ ν cBar, hr₂ hr₁ hν hcBar,
    hmain hν hρMin hρ hM hcMin hc hcBar hC₁.le hr₁ hu₀⟩

end GeneralTheorem

/-! ### 4. Space-time non-constant witness and line-705 counterexample -/

section Witnesses

private lemma toCircle_coe_re (x : ℝ) :
    (AddCircle.toCircle (x : UnitAddCircle) : ℂ).re = Real.cos (2 * π * x) := by
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
private lemma toCircle_coe_im (x : ℝ) :
    (AddCircle.toCircle (x : UnitAddCircle) : ℂ).im = Real.sin (2 * π * x) := by
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

private def wEps : ℝ := 1 / 10000
private def wAmp (t : ℝ) : ℝ := wEps * Real.exp (-t)
private def wRhoL (t x : ℝ) : ℝ := 1 + wAmp t * Real.cos (2 * π * x)
private def wUL (t x : ℝ) : ℝ :=
  (wEps / (2 * π)) * Real.exp (-t) * Real.sin (2 * π * x) / wRhoL t x
private def wLL (t x : ℝ) : ℝ := Real.log (wRhoL t x)
private def wLtL (t x : ℝ) : ℝ := -(wEps * Real.exp (-t) * Real.cos (2 * π * x)) / wRhoL t x
private def wPhiL (t x : ℝ) : ℝ :=
  (1 / (4 * π ^ 2)) * (wLtL t x + wLL t x) - (1 / 2) * wUL t x ^ 2
private def wUxL (t x : ℝ) : ℝ := wAmp t * (Real.cos (2 * π * x) + wAmp t) / wRhoL t x ^ 2
private def wPhixL (t x : ℝ) : ℝ :=
  (wAmp t / (2 * π)) * Real.sin (2 * π * x) / wRhoL t x ^ 2 - wUL t x - wUL t x * wUxL t x
private def wPhixxL (t x : ℝ) : ℝ :=
  wAmp t * (Real.cos (2 * π * x) * wRhoL t x + 2 * wAmp t * Real.sin (2 * π * x) ^ 2) /
      wRhoL t x ^ 3 - wUxL t x - (wUxL t x ^ 2 + wAmp t ^ 2 * Real.sin (2 * π * x) ^ 2 *
        (-wRhoL t x + 2 * wAmp t * (Real.cos (2 * π * x) + wAmp t)) / wRhoL t x ^ 4)

private def wRho (t : ℝ) (x : UnitAddCircle) : ℝ :=
  1 + wEps * Real.exp (-t) * (AddCircle.toCircle x : ℂ).re
private def wU (t : ℝ) (x : UnitAddCircle) : ℝ :=
  (wEps / (2 * π)) * Real.exp (-t) * (AddCircle.toCircle x : ℂ).im / wRho t x
private def wL (t : ℝ) (x : UnitAddCircle) : ℝ := Real.log (wRho t x)
private def wLt (t : ℝ) (x : UnitAddCircle) : ℝ :=
  -(wEps * Real.exp (-t) * (AddCircle.toCircle x : ℂ).re) / wRho t x
private def wPhi (t : ℝ) (x : UnitAddCircle) : ℝ :=
  (1 / (4 * π ^ 2)) * (wLt t x + wL t x) - (1 / 2) * wU t x ^ 2
private def wC (t : ℝ) (x : UnitAddCircle) : ℝ := wRho t x + spaceDeriv (spaceDeriv wPhi) t x

private lemma wAmp_bounds {t : ℝ} (ht : 0 ≤ t) : 0 < wAmp t ∧ wAmp t ≤ wEps := by
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine ⟨mul_pos (by norm_num [wEps]) (Real.exp_pos (-t)), ?_⟩
  rw [wAmp]; nlinarith [show (0 : ℝ) < wEps by norm_num [wEps]]

private lemma wRhoL_bounds {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    (1 / 2 : ℝ) ≤ wRhoL t x ∧ wRhoL t x ≤ (3 / 2 : ℝ) := by
  obtain ⟨ha_pos, ha_le⟩ := wAmp_bounds ht
  have hc := abs_le.1 (Real.abs_cos_le_one (2 * π * x))
  rw [wRhoL]; norm_num [wEps] at *; exact ⟨by nlinarith, by nlinarith⟩

private lemma uncurry_wRhoL_ne_zero {p : ℝ × ℝ} (hp : p ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) :
    uncurry wRhoL p ≠ 0 := by
  have h1 := (wRhoL_bounds (mem_Ici.1 (mem_prod.1 hp).1) p.2).1
  change wRhoL p.1 p.2 ≠ 0; linarith

private lemma abs_div_le_of_le {n d c b : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hbd : b ≤ d)
    (hn : |n| ≤ c * b) : |n / d| ≤ c := by
  have hd : 0 < d := hb.trans_le hbd
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
  exact hn.trans (mul_le_mul_of_nonneg_left hbd hc)

private lemma hasDerivAt_cos_two_pi (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.cos (2 * π * y)) (-2 * π * Real.sin (2 * π * x)) x :=
  (((hasDerivAt_id' x).const_mul (2 * π)).cos).congr_deriv (by ring)

private lemma hasDerivAt_sin_two_pi (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sin (2 * π * y)) (2 * π * Real.cos (2 * π * x)) x :=
  (((hasDerivAt_id' x).const_mul (2 * π)).sin).congr_deriv (by ring)

private lemma hasDerivAt_wRhoL_x {t : ℝ} (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ wRhoL t y) (-2 * π * wAmp t * Real.sin (2 * π * x)) x :=
  ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_cos_two_pi x).const_mul (wAmp t))).congr_deriv
    (by ring)

private lemma hasDerivAt_wRhoL_t (t y : ℝ) :
    HasDerivAt (fun τ ↦ wRhoL τ y) (-wAmp t * Real.cos (2 * π * y)) t := by
  have hexp : HasDerivAt (fun τ ↦ wEps * Real.exp (-τ) * Real.cos (2 * π * y))
      (wEps * (-Real.exp (-t)) * Real.cos (2 * π * y)) t := by
    simpa using (((hasDerivAt_id' t).neg.exp.const_mul wEps).mul_const (Real.cos (2 * π * y)))
  refine ((hasDerivAt_const t (1 : ℝ)).add hexp).congr_deriv ?_; rw [wAmp]; ring

private lemma hasDerivAt_wUL_x {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ wUL t y) (wUxL t x) x := by
  have hρ_ne : wRhoL t x ≠ 0 := by linarith [(wRhoL_bounds ht x).1]
  rw [show wUL t = fun y ↦ (wAmp t / (2 * π)) * Real.sin (2 * π * y) / wRhoL t y from
    funext fun y ↦ by simp only [wUL, wAmp]; ring]
  have hnum := (hasDerivAt_sin_two_pi x).const_mul (wAmp t / (2 * π))
  refine (hnum.div (hasDerivAt_wRhoL_x x) hρ_ne).congr_deriv ?_
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have htrig : Real.cos (2 * π * x) ^ 2 + Real.sin (2 * π * x) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (2 * π * x)
  have hρ_def : wRhoL t x = 1 + wAmp t * Real.cos (2 * π * x) := rfl
  rw [wUxL]; refine congrArg (· / wRhoL t x ^ 2) ?_
  calc (wAmp t / (2 * π)) * (2 * π * Real.cos (2 * π * x)) * wRhoL t x -
        (wAmp t / (2 * π)) * Real.sin (2 * π * x) * (-2 * π * wAmp t * Real.sin (2 * π * x))
      = wAmp t * Real.cos (2 * π * x) * wRhoL t x + wAmp t ^ 2 * Real.sin (2 * π * x) ^ 2 := by
        field_simp [hpi]; ring
    _ = wAmp t * (Real.cos (2 * π * x) + wAmp t) := by
        rw [hρ_def]; linear_combination wAmp t ^ 2 * htrig

private lemma hasDerivAt_wPhiL_x {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ wPhiL t y) (wPhixL t x) x := by
  have hρ_ne : wRhoL t x ≠ 0 := by linarith [(wRhoL_bounds ht x).1]
  have hlt_eq : (fun y : ℝ ↦ wLtL t y) = fun y : ℝ ↦ 1 / wRhoL t y - 1 := funext fun y ↦ by
    have hy : wRhoL t y = 1 + wEps * Real.exp (-t) * Real.cos (2 * π * y) := by simp [wRhoL, wAmp]
    have hne : wRhoL t y ≠ 0 := by linarith [(wRhoL_bounds ht y).1]
    rw [wLtL]; field_simp [hne]; linarith [hy]
  have hlt : HasDerivAt (fun y : ℝ ↦ wLtL t y)
      (2 * π * wAmp t * Real.sin (2 * π * x) / wRhoL t x ^ 2) x := by
    rw [hlt_eq]
    exact (((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_wRhoL_x x) hρ_ne).sub_const 1).congr_deriv
      (by ring)
  have hll := (hasDerivAt_wRhoL_x (t := t) x).log hρ_ne
  refine (((hlt.add hll).const_mul (1 / (4 * π ^ 2))).sub
    (((hasDerivAt_wUL_x ht x).pow 2).const_mul (1 / 2 : ℝ))).congr_deriv ?_
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [wPhixL, wUL, wAmp]; simp only [Nat.add_one_sub_one, pow_one]; push_cast
  field_simp [hpi, hρ_ne]; ring

private lemma hasDerivAt_wPhixL_x {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ wPhixL t y) (wPhixxL t x) x := by
  have hρ_ne : wRhoL t x ≠ 0 := by linarith [(wRhoL_bounds ht x).1]
  have hden : HasDerivAt (fun y : ℝ ↦ wRhoL t y ^ 2)
      (2 * wRhoL t x * (-2 * π * wAmp t * Real.sin (2 * π * x))) x := by
    refine ((hasDerivAt_wRhoL_x (t := t) x).pow 2).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one]; push_cast; ring
  have hnum1 := (hasDerivAt_sin_two_pi x).const_mul (wAmp t / (2 * π))
  have hnum2 := ((hasDerivAt_cos_two_pi x).add_const (wAmp t)).const_mul (wAmp t)
  have hux' : HasDerivAt (fun y : ℝ ↦ wUxL t y)
      (2 * π * wAmp t * Real.sin (2 * π * x) *
        (-wRhoL t x + 2 * wAmp t * (Real.cos (2 * π * x) + wAmp t)) / wRhoL t x ^ 3) x := by
    refine (hnum2.div hden (pow_ne_zero 2 hρ_ne)).congr_deriv ?_; field_simp [hρ_ne]; ring
  refine (((hnum1.div hden (pow_ne_zero 2 hρ_ne)).sub (hasDerivAt_wUL_x ht x)).sub
    ((hasDerivAt_wUL_x ht x).mul hux')).congr_deriv ?_
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [wPhixxL, wUL, wAmp]; field_simp [hpi, hρ_ne]; ring

private lemma hwUx_eq {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    spaceDeriv wU t (x : UnitAddCircle) = wUxL t x := by
  rw [UnitAddCircle.spaceDeriv_apply, VerticalOscillation.circleDeriv_coe,
    show (fun y : ℝ ↦ wU t (y : UnitAddCircle)) = fun y ↦ wUL t y from funext fun y ↦ by
      simp [wU, wUL, wRho, wRhoL, wAmp, toCircle_coe_re, toCircle_coe_im]]
  exact (hasDerivAt_wUL_x ht x).deriv

private lemma hwPhix_eq {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    spaceDeriv wPhi t (x : UnitAddCircle) = wPhixL t x := by
  rw [UnitAddCircle.spaceDeriv_apply, VerticalOscillation.circleDeriv_coe,
    show (fun y : ℝ ↦ wPhi t (y : UnitAddCircle)) = fun y ↦ wPhiL t y from funext fun y ↦ by
      simp [wPhi, wPhiL, wLt, wLtL, wL, wLL, wU, wUL, wRho, wRhoL, wAmp,
        toCircle_coe_re, toCircle_coe_im]]
  exact (hasDerivAt_wPhiL_x ht x).deriv

private lemma hwPhixx_eq {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    spaceDeriv (spaceDeriv wPhi) t (x : UnitAddCircle) = wPhixxL t x := by
  rw [UnitAddCircle.spaceDeriv_apply, VerticalOscillation.circleDeriv_coe,
    show (fun y : ℝ ↦ spaceDeriv wPhi t (y : UnitAddCircle)) = fun y ↦ wPhixL t y from
      funext fun y ↦ hwPhix_eq ht y]
  exact (hasDerivAt_wPhixL_x ht x).deriv

private lemma wPhixxL_sub_bound {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |wRhoL t x + wPhixxL t x - 1| ≤ (1 / 2 : ℝ) * Real.exp (-t) := by
  obtain ⟨ha_pos, ha_le⟩ := wAmp_bounds ht
  have ha_le_one : wAmp t ≤ 1 := ha_le.trans (by norm_num [wEps])
  obtain ⟨hρ_lo, hρ_hi⟩ := wRhoL_bounds ht x
  have hρ_pos : 0 < wRhoL t x := by linarith
  have hc_abs := Real.abs_cos_le_one (2 * π * x)
  have hsin_sq := Real.sin_sq_le_one (2 * π * x)
  have hpow2 : (1 / 4 : ℝ) ≤ wRhoL t x ^ 2 := by nlinarith
  have hpow3 : (1 / 8 : ℝ) ≤ wRhoL t x ^ 3 := by nlinarith
  have hpow4 : (1 / 16 : ℝ) ≤ wRhoL t x ^ 4 := by nlinarith
  have h1 : |wAmp t * Real.cos (2 * π * x)| ≤ wAmp t := by
    rw [abs_mul, abs_of_pos ha_pos]; exact mul_le_of_le_one_right ha_pos.le hc_abs
  have h2 : |wAmp t * (Real.cos (2 * π * x) * wRhoL t x + 2 * wAmp t * Real.sin (2 * π * x) ^ 2) /
      wRhoL t x ^ 3| ≤ 32 * wAmp t := by
    refine abs_div_le_of_le (by positivity) (by positivity) hpow3 ?_
    rw [abs_mul, abs_of_pos ha_pos]
    have htri : |Real.cos (2 * π * x) * wRhoL t x + 2 * wAmp t * Real.sin (2 * π * x) ^ 2| ≤ 4 :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos hρ_pos, abs_mul, abs_of_pos (mul_pos two_pos ha_pos),
          abs_of_nonneg (sq_nonneg (Real.sin (2 * π * x)))]
        nlinarith)
    exact (mul_le_mul_of_nonneg_left htri ha_pos.le).trans_eq (by ring)
  have h3 : |wUxL t x| ≤ 8 * wAmp t := by
    rw [wUxL]; refine abs_div_le_of_le (by positivity) (by positivity) hpow2 ?_
    rw [abs_mul, abs_of_pos ha_pos]
    have htri : |Real.cos (2 * π * x) + wAmp t| ≤ 2 :=
      (abs_add_le _ _).trans (by rw [abs_of_pos ha_pos]; linarith)
    exact (mul_le_mul_of_nonneg_left htri ha_pos.le).trans_eq (by ring)
  have h4 : |wUxL t x ^ 2| ≤ 64 * wAmp t := by
    rw [abs_pow]; nlinarith [pow_le_pow_left₀ (abs_nonneg _) h3 2]
  have h5 : |wAmp t ^ 2 * Real.sin (2 * π * x) ^ 2 *
      (-wRhoL t x + 2 * wAmp t * (Real.cos (2 * π * x) + wAmp t)) / wRhoL t x ^ 4| ≤
      96 * wAmp t := by
    refine abs_div_le_of_le (by positivity) (by positivity) hpow4 ?_
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos ha_pos,
      abs_of_nonneg (sq_nonneg (Real.sin (2 * π * x)))]
    have ha_sq : wAmp t ^ 2 ≤ wAmp t := by nlinarith
    have htri : |-wRhoL t x + 2 * wAmp t * (Real.cos (2 * π * x) + wAmp t)| ≤ 6 :=
      (abs_add_le _ _).trans (by
        rw [abs_neg, abs_of_pos hρ_pos, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos ha_pos]
        have hca : |Real.cos (2 * π * x) + wAmp t| ≤ 2 :=
          (abs_add_le _ _).trans (by rw [abs_of_pos ha_pos]; linarith)
        nlinarith)
    have hmul : wAmp t ^ 2 * Real.sin (2 * π * x) ^ 2 *
        |-wRhoL t x + 2 * wAmp t * (Real.cos (2 * π * x) + wAmp t)| ≤ wAmp t * 1 * 6 := by gcongr
    exact hmul.trans_eq (by ring)
  have hsplit : wRhoL t x + wPhixxL t x - 1 = (wAmp t * Real.cos (2 * π * x) +
        wAmp t * (Real.cos (2 * π * x) * wRhoL t x + 2 * wAmp t * Real.sin (2 * π * x) ^ 2) /
          wRhoL t x ^ 3) - wUxL t x - wUxL t x ^ 2 - wAmp t ^ 2 * Real.sin (2 * π * x) ^ 2 *
          (-wRhoL t x + 2 * wAmp t * (Real.cos (2 * π * x) + wAmp t)) / wRhoL t x ^ 4 := by
    rw [wPhixxL]; nth_rw 1 [wRhoL]; ring
  have htri_all : |wRhoL t x + wPhixxL t x - 1| ≤ |wAmp t * Real.cos (2 * π * x)| +
        |wAmp t * (Real.cos (2 * π * x) * wRhoL t x + 2 * wAmp t * Real.sin (2 * π * x) ^ 2) /
          wRhoL t x ^ 3| + |wUxL t x| + |wUxL t x ^ 2| +
        |wAmp t ^ 2 * Real.sin (2 * π * x) ^ 2 *
          (-wRhoL t x + 2 * wAmp t * (Real.cos (2 * π * x) + wAmp t)) / wRhoL t x ^ 4| := by
    rw [hsplit]
    calc |(_ - _ - _ - _ : ℝ)| ≤ |(_ - _ - _ : ℝ)| + |_| := abs_sub _ _
      _ ≤ (|(_ - _ : ℝ)| + |_|) + |_| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ ((|(_ + _ : ℝ)| + |_|) + |_|) + |_| :=
          add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
      _ ≤ _ := add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl
  have hsum : 201 * wAmp t ≤ (1 / 2 : ℝ) * Real.exp (-t) := by
    rw [wAmp, wEps]; linarith [Real.exp_pos (-t)]
  linarith

private lemma general_nonconst_witness_isClassical :
    IsClassicalEulerPoisson 1 1 wRho wU wPhi wC := by
  have hwRho_lift : spaceTimeLift wRho = uncurry wRhoL := by
    ext ⟨t, x⟩; simp [wRho, wRhoL, wAmp, toCircle_coe_re]
  have hwU_lift : spaceTimeLift wU = uncurry wUL := by
    ext ⟨t, x⟩; simp [wU, wUL, wRho, wRhoL, wAmp, toCircle_coe_re, toCircle_coe_im]
  have hρ_cd : ContDiff ℝ 1 (uncurry wRhoL) :=
    contDiff_const.add ((contDiff_const.mul contDiff_fst.neg.exp).mul
      ((contDiff_const.mul contDiff_snd).cos))
  have hu_cdOn : ContDiffOn ℝ 1 (uncurry wUL) (Ici 0 ×ˢ univ) :=
    ((contDiff_const.mul contDiff_fst.neg.exp).mul
      ((contDiff_const.mul contDiff_snd).sin)).contDiffOn.div hρ_cd.contDiffOn
      fun _ hp ↦ uncurry_wRhoL_ne_zero hp
  have hux_cdOn : ContDiffOn ℝ 1 (uncurry wUxL) (Ici 0 ×ˢ univ) := by
    have ha : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ wAmp p.1) := contDiff_const.mul contDiff_fst.neg.exp
    exact (ha.mul (((contDiff_const.mul contDiff_snd).cos).add ha)).contDiffOn.div
      ((hρ_cd.pow 2).contDiffOn) fun _ hp ↦ pow_ne_zero 2 (uncurry_wRhoL_ne_zero hp)
  have ha_c : Continuous (fun p : ℝ × ℝ ↦ wAmp p.1) :=
    continuous_const.mul (Real.continuous_exp.comp continuous_fst.neg)
  have hcos_c : Continuous (fun p : ℝ × ℝ ↦ Real.cos (2 * π * p.2)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_snd)
  have hsin_c : Continuous (fun p : ℝ × ℝ ↦ Real.sin (2 * π * p.2)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_snd)
  have hwPhix_cont : ContinuousOn (uncurry wPhixL) (Ici 0 ×ˢ univ) :=
    ((((ha_c.div_const _).mul hsin_c).continuousOn.div ((hρ_cd.continuous.pow 2).continuousOn)
      fun _ hp ↦ pow_ne_zero 2 (uncurry_wRhoL_ne_zero hp)).sub hu_cdOn.continuousOn).sub
      (hu_cdOn.continuousOn.mul hux_cdOn.continuousOn)
  have hwPhixx_cont : ContinuousOn (uncurry wPhixxL) (Ici 0 ×ˢ univ) := by
    have ht1 : ContinuousOn (fun p : ℝ × ℝ ↦ wAmp p.1 *
        (Real.cos (2 * π * p.2) * uncurry wRhoL p + 2 * wAmp p.1 * Real.sin (2 * π * p.2) ^ 2) /
          uncurry wRhoL p ^ 3) (Ici 0 ×ˢ univ) :=
      (ha_c.mul ((hcos_c.mul hρ_cd.continuous).add
        ((continuous_const.mul ha_c).mul (hsin_c.pow 2)))).continuousOn.div
        ((hρ_cd.continuous.pow 3).continuousOn) fun _ hp ↦ pow_ne_zero 3 (uncurry_wRhoL_ne_zero hp)
    have ht3 : ContinuousOn (fun p : ℝ × ℝ ↦ wAmp p.1 ^ 2 * Real.sin (2 * π * p.2) ^ 2 *
          (-uncurry wRhoL p + 2 * wAmp p.1 * (Real.cos (2 * π * p.2) + wAmp p.1)) /
          uncurry wRhoL p ^ 4) (Ici 0 ×ˢ univ) :=
      (((ha_c.pow 2).mul (hsin_c.pow 2)).mul (hρ_cd.continuous.neg.add
        ((continuous_const.mul ha_c).mul (hcos_c.add ha_c)))).continuousOn.div
        ((hρ_cd.continuous.pow 4).continuousOn) fun _ hp ↦ pow_ne_zero 4 (uncurry_wRhoL_ne_zero hp)
    exact (ht1.sub hux_cdOn.continuousOn).sub ((hux_cdOn.continuousOn.pow 2).add ht3)
  refine isClassicalEulerPoisson_iff.2 ⟨one_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hwRho_lift]; exact hρ_cd.continuous.continuousOn
  · rw [hwU_lift]; exact hu_cdOn.continuousOn
  · exact hux_cdOn.continuousOn.congr fun p hp ↦ by
      rw [UnitAddCircle.spaceTimeLift_apply]; exact hwUx_eq (mem_Ici.1 (mem_prod.1 hp).1) p.2
  · exact hwPhix_cont.congr fun p hp ↦ by
      rw [UnitAddCircle.spaceTimeLift_apply]; exact hwPhix_eq (mem_Ici.1 (mem_prod.1 hp).1) p.2
  · exact hwPhixx_cont.congr fun p hp ↦ by
      rw [UnitAddCircle.spaceTimeLift_apply]; exact hwPhixx_eq (mem_Ici.1 (mem_prod.1 hp).1) p.2
  · rw [hwRho_lift]; exact hρ_cd.contDiffOn
  · rw [hwU_lift]; exact hu_cdOn.mono (prod_mono_left Ioi_subset_Ici_self)
  · exact (hux_cdOn.mono (prod_mono_left Ioi_subset_Ici_self)).congr fun p hp ↦ by
      rw [UnitAddCircle.spaceTimeLift_apply]
      exact hwUx_eq (mem_Ioi.1 (mem_prod.1 hp).1).le p.2
  · intro t ht
    rw [show (fun x : ℝ ↦ wPhi t (x : UnitAddCircle)) = fun x : ℝ ↦ wPhiL t x from
      funext fun x ↦ by
        simp [wPhi, wPhiL, wLt, wLtL, wL, wLL, wU, wUL, wRho, wRhoL, wAmp,
          toCircle_coe_re, toCircle_coe_im]]
    have hρ2 : ContDiff ℝ 2 (wRhoL t) :=
      contDiff_const.add (contDiff_const.mul ((contDiff_const.mul contDiff_id).cos))
    have hρ_ne : ∀ x : ℝ, wRhoL t x ≠ 0 := fun x ↦ by linarith [(wRhoL_bounds ht x).1]
    have hwLt2 : ContDiff ℝ 2 (wLtL t) :=
      (contDiff_const.mul ((contDiff_const.mul contDiff_id).cos)).neg.div hρ2 hρ_ne
    have hwU2 : ContDiff ℝ 2 (wUL t) :=
      (contDiff_const.mul ((contDiff_const.mul contDiff_id).sin)).div hρ2 hρ_ne
    exact (contDiff_const.mul (hwLt2.add (hρ2.log hρ_ne))).sub (contDiff_const.mul (hwU2.pow 2))
  · intro t ht x; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    have htime : timeDeriv wRho t (y : UnitAddCircle) = -wAmp t * Real.cos (2 * π * y) := by
      rw [UnitAddCircle.timeDeriv_apply,
        show (fun τ ↦ wRho τ (y : UnitAddCircle)) = fun τ ↦ wRhoL τ y from funext fun τ ↦ by
          simp [wRho, wRhoL, wAmp, toCircle_coe_re]]
      exact (hasDerivAt_wRhoL_t t y).deriv
    have hdx : HasDerivAt (fun s : ℝ ↦ wRhoL t s * wUL t s) (wAmp t * Real.cos (2 * π * y)) y := by
      rw [show (fun s : ℝ ↦ wRhoL t s * wUL t s) =
          fun s : ℝ ↦ (wEps / (2 * π)) * Real.exp (-t) * Real.sin (2 * π * s) from funext fun s ↦ by
        have hs_ne : wRhoL t s ≠ 0 := by linarith [(wRhoL_bounds ht.le s).1]
        rw [wUL]; field_simp [hs_ne]]
      refine ((hasDerivAt_sin_two_pi y).const_mul ((wEps / (2 * π)) * Real.exp (-t))).congr_deriv ?_
      have hpi : (2 * π : ℝ) ≠ 0 := by positivity
      rw [wAmp]; field_simp [hpi]
    have hspace : spaceDeriv (fun τ z ↦ wRho τ z * wU τ z) t (y : UnitAddCircle) =
        wAmp t * Real.cos (2 * π * y) := by
      rw [UnitAddCircle.spaceDeriv_apply, VerticalOscillation.circleDeriv_coe,
        show (fun s : ℝ ↦ wRho t (s : UnitAddCircle) * wU t (s : UnitAddCircle)) =
          fun s : ℝ ↦ wRhoL t s * wUL t s from funext fun s ↦ by
            simp [wRho, wRhoL, wU, wUL, wAmp, toCircle_coe_re, toCircle_coe_im]]
      exact hdx.deriv
    rw [htime, hspace]; ring
  · intro t ht x; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hρ_ne : wRhoL t y ≠ 0 := by linarith [(wRhoL_bounds ht.le y).1]
    have hd_num : HasDerivAt (fun τ ↦ (wEps / (2 * π)) * Real.exp (-τ) * Real.sin (2 * π * y))
        (-((wEps / (2 * π)) * Real.exp (-t) * Real.sin (2 * π * y))) t := by
      have hexp := (((hasDerivAt_id' t).neg.exp.const_mul (wEps / (2 * π))).mul_const
        (Real.sin (2 * π * y)))
      exact (by simpa using hexp : HasDerivAt
        (fun τ ↦ (wEps / (2 * π)) * Real.exp (-τ) * Real.sin (2 * π * y))
        ((wEps / (2 * π)) * (-Real.exp (-t)) * Real.sin (2 * π * y)) t).congr_deriv (by ring)
    have hd_u : HasDerivAt (fun τ ↦ wUL τ y)
        (-(wAmp t / (2 * π)) * Real.sin (2 * π * y) / wRhoL t y ^ 2) t := by
      refine (hd_num.div (hasDerivAt_wRhoL_t t y) hρ_ne).congr_deriv ?_
      have hρ_def : wRhoL t y = 1 + wAmp t * Real.cos (2 * π * y) := rfl
      refine congrArg (· / wRhoL t y ^ 2) ?_; rw [hρ_def, wAmp]; ring
    have htime : timeDeriv wU t (y : UnitAddCircle) =
        -(wAmp t / (2 * π)) * Real.sin (2 * π * y) / wRhoL t y ^ 2 := by
      rw [UnitAddCircle.timeDeriv_apply,
        show (fun τ ↦ wU τ (y : UnitAddCircle)) = fun τ ↦ wUL τ y from funext fun τ ↦ by
          simp [wU, wUL, wRho, wRhoL, wAmp, toCircle_coe_re, toCircle_coe_im]]
      exact hd_u.deriv
    have hu_val : wU t (y : UnitAddCircle) = wUL t y := by
      simp [wU, wUL, wRho, wRhoL, wAmp, toCircle_coe_re, toCircle_coe_im]
    rw [htime, hu_val, hwUx_eq ht.le y, hwPhix_eq ht.le y, wPhixL]; ring
  · intro t _ x; dsimp only [wC]; ring

/-- Non-constant space-time global classical solution witness with `ν = 1`, `k = 1`, `cBar = 1`
satisfying uniform density, velocity-gradient, background bounds, and exponential convergence
`‖wC(t, ·) - 1‖_{L^∞} ≤ (1 / 2) * exp (-t)`. -/
theorem general_nonconst_witness :
    let ε : ℝ := 1 / 10000
    let ρ : ℝ → UnitAddCircle → ℝ :=
      fun t x ↦ 1 + ε * Real.exp (-t) * (AddCircle.toCircle x : ℂ).re
    let u : ℝ → UnitAddCircle → ℝ :=
      fun t x ↦ (ε / (2 * π)) * Real.exp (-t) * (AddCircle.toCircle x : ℂ).im / ρ t x
    let L : ℝ → UnitAddCircle → ℝ := fun t x ↦ Real.log (ρ t x)
    let Lt : ℝ → UnitAddCircle → ℝ :=
      fun t x ↦ -(ε * Real.exp (-t) * (AddCircle.toCircle x : ℂ).re) / ρ t x
    let φ : ℝ → UnitAddCircle → ℝ :=
      fun t x ↦ (1 / (4 * π ^ 2)) * (Lt t x + L t x) - (1 / 2) * u t x ^ 2
    let c : ℝ → UnitAddCircle → ℝ := fun t x ↦ ρ t x + spaceDeriv (spaceDeriv φ) t x
    IsClassicalEulerPoisson 1 1 ρ u φ c ∧ HasDensityVelBounds ρ u (1 / 2) (3 / 2) 1 ∧
      HasBackgroundBounds c (1 / 2) (3 / 2) ∧
      (∀ t ≥ 0, torusLInfNorm (fun x ↦ c t x - 1) ≤ (1 / 2 : ℝ) * Real.exp (-t)) ∧
      ρ 0 0 ≠ ρ 0 ((1 / 2 : ℝ) : UnitAddCircle) ∧ u 0 ((1 / 4 : ℝ) : UnitAddCircle) ≠ 0 := by
  change IsClassicalEulerPoisson 1 1 wRho wU wPhi wC ∧
      HasDensityVelBounds wRho wU (1 / 2) (3 / 2) 1 ∧ HasBackgroundBounds wC (1 / 2) (3 / 2) ∧
      (∀ t ≥ 0, torusLInfNorm (fun x ↦ wC t x - 1) ≤ (1 / 2 : ℝ) * Real.exp (-t)) ∧
      wRho 0 0 ≠ wRho 0 ((1 / 2 : ℝ) : UnitAddCircle) ∧ wU 0 ((1 / 4 : ℝ) : UnitAddCircle) ≠ 0
  have hcl := general_nonconst_witness_isClassical
  have hdv : HasDensityVelBounds wRho wU (1 / 2) (3 / 2) 1 := by
    refine hasDensityVelBounds_iff.2 ⟨by norm_num, by norm_num, one_pos, fun t ht x ↦ ?_,
      fun t ht x ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [show wRho t (y : UnitAddCircle) = wRhoL t y from by
        simp [wRho, wRhoL, wAmp, toCircle_coe_re]]
      exact wRhoL_bounds ht y
    · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x; rw [hwUx_eq ht y, wUxL]
      obtain ⟨ha_pos, ha_le⟩ := wAmp_bounds ht
      have hpow : (1 / 4 : ℝ) ≤ wRhoL t y ^ 2 := by nlinarith [(wRhoL_bounds ht y).1]
      refine abs_div_le_of_le (by norm_num) zero_le_one hpow ?_; rw [abs_mul, abs_of_pos ha_pos]
      have htri : |Real.cos (2 * π * y) + wAmp t| ≤ 2 := (abs_add_le _ _).trans (by
        rw [abs_of_pos ha_pos]
        linarith [Real.abs_cos_le_one (2 * π * y), ha_le.trans (by norm_num [wEps] : wEps ≤ 1)])
      nlinarith [show (wEps : ℝ) = 1 / 10000 by rfl]
  have hcexp : ∀ t ≥ 0, torusLInfNorm (fun x ↦ wC t x - 1) ≤ (1 / 2 : ℝ) * Real.exp (-t) := by
    intro t ht; refine UnitAddCircle.torusLInfNorm_le fun x ↦ ?_
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [show wC t (y : UnitAddCircle) - 1 = wRhoL t y + wPhixxL t y - 1 from by
      simp only [wC]
      rw [show wRho t (y : UnitAddCircle) = wRhoL t y from by
        simp [wRho, wRhoL, wAmp, toCircle_coe_re], hwPhixx_eq ht y]]
    exact wPhixxL_sub_bound ht y
  have hc_bnd : HasBackgroundBounds wC (1 / 2) (3 / 2) := by
    refine hasBackgroundBounds_iff.2 ⟨by norm_num, by norm_num, fun t ht x ↦ ?_⟩
    have hpt :=
      (UnitAddCircle.abs_le_torusLInfNorm (continuous_background_sub hcl ht 1) x).trans (hcexp t ht)
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rcases abs_le.1 (hpt.trans (by nlinarith) : |wC t x - 1| ≤ 1 / 2) with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hrho_ne : wRho 0 0 ≠ wRho 0 ((1 / 2 : ℝ) : UnitAddCircle) := by
    have h0 : (AddCircle.toCircle ((0 : ℝ) : UnitAddCircle) : ℂ).re = 1 := by
      rw [toCircle_coe_re, mul_zero, Real.cos_zero]
    have h1 : (AddCircle.toCircle ((1 / 2 : ℝ) : UnitAddCircle) : ℂ).re = -1 := by
      rw [toCircle_coe_re, show (2 * π * (1 / 2 : ℝ)) = π by ring, Real.cos_pi]
    change wRho 0 ((0 : ℝ) : UnitAddCircle) ≠ _
    simp only [wRho, neg_zero, Real.exp_zero, mul_one, h0, h1]; norm_num [wEps]
  have hu_ne : wU 0 ((1 / 4 : ℝ) : UnitAddCircle) ≠ 0 := by
    have hre : (AddCircle.toCircle ((1 / 4 : ℝ) : UnitAddCircle) : ℂ).re = 0 := by
      rw [toCircle_coe_re, show (2 * π * (1 / 4 : ℝ)) = π / 2 by ring, Real.cos_pi_div_two]
    have him : (AddCircle.toCircle ((1 / 4 : ℝ) : UnitAddCircle) : ℂ).im = 1 := by
      rw [toCircle_coe_im, show (2 * π * (1 / 4 : ℝ)) = π / 2 by ring, Real.sin_pi_div_two]
    simp only [wU, wRho, neg_zero, Real.exp_zero, mul_one, hre, him, mul_zero, add_zero, div_one]
    have hpi := Real.pi_ne_zero; have heps : (0 : ℝ) < wEps := by norm_num [wEps]
    positivity
  exact ⟨hcl, hdv, hc_bnd, hcexp, hrho_ne, hu_ne⟩

/-- Counterexample to the un-absoluted `+ m(t)` step at line 705 of
`CKKT_EP_Large-Time_v2.tex`, with `ρ ≡ 1`, `u(t, x) = -exp (-t)`, `φ ≡ 0`, `c ≡ 1`, `ν = 1`,
`k = 1`, together with the repaired `+ |m(t)|` inequality. -/
theorem erratum_line705_counterexample :
    let ρ : ℝ → UnitAddCircle → ℝ := fun _ _ ↦ 1
    let u : ℝ → UnitAddCircle → ℝ := fun t _ ↦ -Real.exp (-t)
    let φ : ℝ → UnitAddCircle → ℝ := fun _ _ ↦ 0
    let c : ℝ → UnitAddCircle → ℝ := fun _ _ ↦ 1
    IsClassicalEulerPoisson 1 1 ρ u φ c ∧ HasDensityVelBounds ρ u 1 1 1 ∧
      HasBackgroundBounds c 1 1 ∧
      (∀ t ≥ 0, ¬ (√(∫ x : UnitAddCircle, u t x ^ 2) ≤
        √(∫ x : UnitAddCircle, (u t x - ∫ y : UnitAddCircle, u t y) ^ 2) +
          ∫ x : UnitAddCircle, u t x)) ∧
      (∀ t ≥ 0, √(∫ x : UnitAddCircle, u t x ^ 2) ≤
        √(∫ x : UnitAddCircle, (u t x - ∫ y : UnitAddCircle, u t y) ^ 2) +
          |∫ x : UnitAddCircle, u t x|) := by
  dsimp only
  let ρ : ℝ → UnitAddCircle → ℝ := fun _ _ ↦ 1
  let u : ℝ → UnitAddCircle → ℝ := fun t _ ↦ -Real.exp (-t)
  let φ : ℝ → UnitAddCircle → ℝ := fun _ _ ↦ 0
  let c : ℝ → UnitAddCircle → ℝ := fun _ _ ↦ 1
  have hu_cd : ContDiff ℝ 1 fun p : ℝ × ℝ ↦ -Real.exp (-p.1) := by fun_prop
  have hux : spaceDeriv u = fun _ _ ↦ 0 := by
    ext t x; rw [UnitAddCircle.spaceDeriv_apply]; exact circleDeriv_const _ x
  have hφx : spaceDeriv φ = fun _ _ ↦ 0 := by
    ext t x; rw [UnitAddCircle.spaceDeriv_apply]; exact circleDeriv_const 0 x
  have hcl : IsClassicalEulerPoisson 1 1 ρ u φ c := by
    have hρ_l : spaceTimeLift ρ = fun _ ↦ 1 := by
      rw [UnitAddCircle.spaceTimeLift_def]
    have hu_l : spaceTimeLift u = fun p : ℝ × ℝ ↦ -Real.exp (-p.1) := by
      rw [UnitAddCircle.spaceTimeLift_def]
    have hux_l : spaceTimeLift (spaceDeriv u) = fun _ ↦ 0 := by
      rw [hux, UnitAddCircle.spaceTimeLift_def]
    have hφx_l : spaceTimeLift (spaceDeriv φ) = fun _ ↦ 0 := by
      rw [hφx, UnitAddCircle.spaceTimeLift_def]
    have hφxx_l : spaceTimeLift (spaceDeriv (spaceDeriv φ)) = fun _ ↦ 0 := by
      rw [hφx]; exact hφx_l
    refine isClassicalEulerPoisson_iff.2 ⟨one_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun _ _ ↦ contDiff_const, fun t _ x ↦ ?_, fun t _ x ↦ ?_, fun t _ x ↦ ?_⟩
    · rw [hρ_l]; exact continuousOn_const
    · rw [hu_l]; exact hu_cd.continuous.continuousOn
    · rw [hux_l]; exact continuousOn_const
    · rw [hφx_l]; exact continuousOn_const
    · rw [hφxx_l]; exact continuousOn_const
    · rw [hρ_l]; exact contDiffOn_const
    · rw [hu_l]; exact hu_cd.contDiffOn
    · rw [hux_l]; exact contDiffOn_const
    · rw [UnitAddCircle.timeDeriv_apply, UnitAddCircle.spaceDeriv_apply]
      dsimp only [ρ, u]; simp [deriv_const']
    · have hdu : timeDeriv u t x = Real.exp (-t) := by
        rw [UnitAddCircle.timeDeriv_apply]
        exact (by simpa using ((hasDerivAt_id t).neg.exp).fun_neg :
          HasDerivAt (fun τ ↦ -Real.exp (-τ)) (Real.exp (-t)) t).deriv
      rw [hdu, hux, hφx]; ring
    · rw [hφx, hφx]; simp [ρ, c]
  refine ⟨hcl,
    hasDensityVelBounds_iff.2 ⟨one_pos, le_rfl, one_pos, fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩,
      fun t _ x ↦ by rw [hux]; simp⟩,
    hasBackgroundBounds_iff.2 ⟨one_pos, le_rfl, fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩⟩,
    fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · have hm : ∫ x : UnitAddCircle, u t x = -Real.exp (-t) := by
      simp [u, integral_const, Measure.real]
    have hl2 : √(∫ x : UnitAddCircle, u t x ^ 2) = Real.exp (-t) := by
      have hsq : ∫ x : UnitAddCircle, u t x ^ 2 = Real.exp (-t) ^ 2 := by
        simp [u, integral_const, Measure.real]
      rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]
    have hfluc : √(∫ x : UnitAddCircle, (u t x - ∫ y : UnitAddCircle, u t y) ^ 2) = 0 := by
      simp [u, hm]
    rw [hl2, hfluc, hm]; linarith [Real.exp_pos (-t)]
  · exact sqrt_integral_sq_le_add_abs_integral continuous_const
end Witnesses
end Papers.arxiv_2506_07812

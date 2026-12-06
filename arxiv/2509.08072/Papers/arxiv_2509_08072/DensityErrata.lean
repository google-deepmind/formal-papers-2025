module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghun Hong, Stephen Pankavich, "The
   non-relativistic limit of scattering states for the Vlasov equation with short-range
   interaction potentials", arXiv:2509.08072, https://arxiv.org/abs/2509.08072. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2509_08072.WaveOperators

import Papers.arxiv_2509_08072.Defs
import PaperLib.Analysis.KineticTransport.RelativisticDispersion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Counterexample to Literal Unit Constant in Proposition 3.10 (`arXiv:2509.08072v1`)

Explicit Lean 4 counterexample (under standard Lean axioms) for the literal unit constant in
Proposition 3.10 eq. `(3.16)`: for $E = 0$,
$c = 1$, arbitrarily small force-field smallness thresholds $\eta_0 > 0$ satisfying
`waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2`, and compactly supported nonnegative $C^1$ plateau initial
data $f^0(x, p) = \varepsilon \varphi(x) \psi(p)$, `(3.16)` with unit constant fails at large
$t \ge 1$ for every $\eta > 0$.

## Main declarations

- `hermiteCutoff`, `radialPlateau`, `counterexamplePlateauData`: explicit compactly supported $C^1$
  nonnegative radial product initial data.
- `not_prop38_literal_unit_constant`: refutation of Proposition 3.10 eq. `(3.16)` with literal
  unit constant for all $\eta > 0$ and arbitrarily small field amplitude $\eta_0$.

## Source correspondence

Specification file `relativistic_Vlasov_equation.tex`:
Proposition 3.10 eq. `(3.16)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 2. Counterexample to Literal Unit Constant in Proposition 3.10 `(3.16)` -/

section Prop38Counterexample

/-- Cubic Hermite $C^1$ transition profile: $1$ on $(-\infty, 0]$, $(1-u)^2(1+2u)$ on $[0, 1]$,
and $0$ on $[1, \infty)$. -/
@[expose, nolint defsWithUnderscore] def hermiteCutoff (u : ℝ) : ℝ :=
  if u ≤ 0 then 1 else if 1 ≤ u then 0 else (1 - u) ^ 2 * (1 + 2 * u)

lemma hermiteCutoff_def :
    hermiteCutoff = fun u ↦ if u ≤ 0 then 1 else if 1 ≤ u then 0 else (1 - u) ^ 2 * (1 + 2 * u) :=
  rfl

@[simp, grind =] lemma hermiteCutoff_apply (u : ℝ) :
    hermiteCutoff u = if u ≤ 0 then 1 else if 1 ≤ u then 0 else (1 - u) ^ 2 * (1 + 2 * u) := rfl

/-- Derivative of `hermiteCutoff`: $-6 u (1 - u)$ on $[0, 1]$ and $0$ outside. -/
private def hermiteCutoffDeriv (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 0 else -6 * u * (1 - u)

/-- Compactly supported $C^1$ radial plateau equal to $1$ on $\overline{B(0, R_1)}$ and $0$ outside
$B(0, R_2)$ for $0 < R_1 < R_2$. -/
@[expose, nolint defsWithUnderscore] def radialPlateau (R₁ R₂ : ℝ) (x : E3) : ℝ :=
  hermiteCutoff ((‖x‖ - R₁) / (R₂ - R₁))

lemma radialPlateau_def (R₁ R₂ : ℝ) :
    radialPlateau R₁ R₂ = fun x ↦ hermiteCutoff ((‖x‖ - R₁) / (R₂ - R₁)) := rfl

@[simp, grind =] lemma radialPlateau_apply (R₁ R₂ : ℝ) (x : E3) :
    radialPlateau R₁ R₂ x = hermiteCutoff ((‖x‖ - R₁) / (R₂ - R₁)) := rfl

/-- Explicit compactly supported nonnegative $C^1$ product initial data
$f^0_\varepsilon(x, p) = \varepsilon\,\varphi(x)\,\psi(p)$ with spatial cutoff
$\varphi = \mathrm{radialPlateau}\,2000\,4000$ and momentum cutoff
$\psi = \mathrm{radialPlateau}\,100\,101$, used to refute the literal unit constant in
the extra-decay $L^1$ gradient inequality at $E = 0$, $c = 1$, and sufficiently large $t \ge 1$. -/
@[expose, nolint defsWithUnderscore] def counterexamplePlateauData (ε : ℝ) (x p : E3) : ℝ :=
  ε * radialPlateau 2000 4000 x * radialPlateau 100 101 p

lemma counterexamplePlateauData_def (ε : ℝ) :
    counterexamplePlateauData ε =
      fun x p ↦ ε * radialPlateau 2000 4000 x * radialPlateau 100 101 p := rfl

@[simp, grind =] lemma counterexamplePlateauData_apply (ε : ℝ) (x p : E3) :
    counterexamplePlateauData ε x p =
      ε * radialPlateau 2000 4000 x * radialPlateau 100 101 p := rfl

private lemma zeroField_isDecayingForceField {α η₀ : ℝ} (hη₀ : 0 ≤ η₀) :
    IsDecayingForceField α η₀ (fun _ _ ↦ (0 : E3)) :=
  ⟨continuous_const, fun _ ↦ contDiff_const,
    (by ext ⟨t, x⟩ v; simp : (fun q : ℝ × E3 ↦ fderiv ℝ (fun _ : E3 ↦ (0 : E3)) q.2) = fun _ ↦ 0) ▸
      continuous_const,
    fun _ _ _ _ ↦ by simp [hη₀]⟩

private lemma charFlow_zeroField (c : WithTop ℝ) (s t : ℝ) (x p : E3) :
    charFlow c (fun _ _ ↦ 0) s t x p =
      (x + (s - t) • KineticTransport.relativisticVelocity c p, p) := by
  have hE := zeroField_isDecayingForceField (α := 0) le_rfl
  let γ : ℝ → E3 × E3 := fun τ ↦ (x + (τ - t) • KineticTransport.relativisticVelocity c p, p)
  have hderiv : ∀ τ : ℝ, HasDerivAt γ (charVecField c (fun _ _ ↦ 0) τ (γ τ)) τ := fun τ ↦ by
    have hs :=
      ((hasDerivAt_id τ).sub_const t).smul_const (KineticTransport.relativisticVelocity c p)
    exact (by simpa using hs.const_add x :
      HasDerivAt (fun r : ℝ ↦ x + (r - t) • KineticTransport.relativisticVelocity c p) _ τ).prodMk
      (hasDerivAt_const τ p)
  exact (ODE.eq_nonautFlowGlobal_of_hasDerivAt
    (continuous_uncurry_charVecField c hE.continuous.continuousOn)
    (fun τ z₁ z₂ ↦ by
      simpa only [dist_eq_norm] using
        lipschitzWith_iff_dist_le_mul.mp (hE.lipschitzWith_charVecField c (by norm_num) τ) z₁ z₂)
    (by simp [γ]) hderiv s).symm

private lemma hermiteCutoff_nonneg (u : ℝ) : 0 ≤ hermiteCutoff u := by
  rw [hermiteCutoff_apply]; split_ifs with h1 h2 <;>
    [exact zero_le_one; exact le_rfl; (push Not at h1 h2; positivity)]

private lemma hermiteCutoff_le_one (u : ℝ) : hermiteCutoff u ≤ 1 := by
  rw [hermiteCutoff_apply]; split_ifs with h1 h2 <;>
    [exact le_rfl; exact zero_le_one; (push Not at h1 h2; nlinarith [sq_nonneg u])]

private lemma hermiteCutoff_eq_one {u : ℝ} (hu : u ≤ 0) : hermiteCutoff u = 1 :=
  hermiteCutoff_apply u ▸ ite_eq_left_iff.mpr fun h ↦ absurd hu h

private lemma hermiteCutoff_eq_zero {u : ℝ} (hu : 1 ≤ u) : hermiteCutoff u = 0 := by
  rw [hermiteCutoff_apply, ite_eq_right_iff.mpr fun _ ↦ by linarith,
    ite_eq_left_iff.mpr fun h ↦ absurd hu h]

private lemma hermiteCutoffDeriv_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    hermiteCutoffDeriv u = 0 :=
  (ite_eq_left_iff.mpr fun h ↦ absurd hu h :
    (if u ≤ 0 then 0 else if 1 ≤ u then 0 else -6 * u * (1 - u)) = 0)

private lemma hermiteCutoffDeriv_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    hermiteCutoffDeriv u = 0 := by
  unfold hermiteCutoffDeriv
  rw [ite_eq_right_iff.mpr fun _ ↦ by linarith, ite_eq_left_iff.mpr fun h ↦ absurd hu h]

private lemma abs_hermiteCutoffDeriv_le (u : ℝ) : |hermiteCutoffDeriv u| ≤ 3 / 2 := by
  unfold hermiteCutoffDeriv; split_ifs with h1 h2 <;>
    [norm_num; norm_num;
     (push Not at h1 h2; rw [abs_of_nonpos (by nlinarith)]; nlinarith [sq_nonneg (u - 1 / 2)])]

private lemma radialPlateau_nonneg (R₁ R₂ : ℝ) (x : E3) : 0 ≤ radialPlateau R₁ R₂ x :=
  hermiteCutoff_nonneg _

private lemma radialPlateau_le_one (R₁ R₂ : ℝ) (x : E3) : radialPlateau R₁ R₂ x ≤ 1 :=
  hermiteCutoff_le_one _

private lemma continuous_hermiteCutoffDeriv : Continuous hermiteCutoffDeriv := by
  rw [show hermiteCutoffDeriv = fun u : ℝ ↦ -6 * max 0 (min 1 u) * (1 - max 0 (min 1 u)) from
    funext fun u ↦ by
      unfold hermiteCutoffDeriv; split_ifs with h1 h2
      · rw [min_eq_right (by linarith), max_eq_left h1]; ring
      · rw [min_eq_left h2, max_eq_right (by norm_num)]; ring
      · push Not at h1 h2; rw [min_eq_right h2.le, max_eq_right h1.le]]; fun_prop

private lemma continuous_hermiteCutoff : Continuous hermiteCutoff := by
  rw [show hermiteCutoff = fun u : ℝ ↦ (1 - max 0 (min 1 u)) ^ 2 * (1 + 2 * max 0 (min 1 u)) from
    funext fun u ↦ by
      rw [hermiteCutoff_apply]; split_ifs with h1 h2
      · rw [min_eq_right (by linarith), max_eq_left h1]; norm_num
      · rw [min_eq_left h2, max_eq_right (by norm_num)]; norm_num
      · push Not at h1 h2; rw [min_eq_right h2.le, max_eq_right h1.le]]; fun_prop

private lemma hasDerivAt_hermiteCutoff (u : ℝ) :
    HasDerivAt hermiteCutoff (hermiteCutoffDeriv u) u := by
  have hpoly : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2 * (1 + 2 * s)) (-6 * t * (1 - t)) t := fun t ↦
    (((hasDerivAt_pow 2 (1 - t)).comp t
      (by simpa using (hasDerivAt_id t).const_sub (1 : ℝ))).mul
      (by simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_add (1 : ℝ))).congr_deriv
      (by dsimp only [Function.comp_def]; ring)
  have hne : ∀ y : ℝ, y ≠ 0 → HasDerivAt hermiteCutoff (hermiteCutoffDeriv y) y := fun y hy ↦ by
    rcases lt_trichotomy y 0 with hy0 | rfl | hy0
    · rw [hermiteCutoffDeriv_eq_zero_of_nonpos hy0.le]
      exact (hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hy0) fun _ ht ↦ hermiteCutoff_eq_one ht.le)
    · exact absurd rfl hy
    · rcases lt_trichotomy y 1 with hy1 | rfl | hy1
      · rw [show hermiteCutoffDeriv y = -6 * y * (1 - y) from by
          unfold hermiteCutoffDeriv
          rw [ite_eq_right_iff.mpr fun _ ↦ by linarith, ite_eq_right_iff.mpr fun _ ↦ by linarith]]
        exact (hpoly y).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hy0 hy1)
          fun t ht ↦ by
            dsimp only; rw [hermiteCutoff_apply, ite_eq_right_iff.mpr fun _ ↦ by linarith [ht.1],
              ite_eq_right_iff.mpr fun _ ↦ by linarith [ht.2]])
      · let f₁ : ℝ → ℝ := fun s ↦ if 1 ≤ s then 0 else (1 - s) ^ 2 * (1 + 2 * s)
        let d₁ : ℝ → ℝ := fun s ↦ if 1 ≤ s then 0 else -6 * s * (1 - s)
        have hf₁_c : Continuous f₁ := by
          rw [show f₁ = fun s : ℝ ↦ (1 - min 1 s) ^ 2 * (1 + 2 * min 1 s) from funext fun s ↦ by
            dsimp only [f₁]; split_ifs with h1
            · rw [min_eq_left h1]; norm_num
            · rw [min_eq_right (not_le.mp h1).le]]; fun_prop
        have hd₁_c : Continuous d₁ := by
          rw [show d₁ = fun s : ℝ ↦ -6 * min 1 s * (1 - min 1 s) from funext fun s ↦ by
            dsimp only [d₁]; split_ifs with h1
            · rw [min_eq_left h1]; ring
            · rw [min_eq_right (not_le.mp h1).le]]; fun_prop
        have hf₁_1 : HasDerivAt f₁ 0 1 := (hasDerivAt_of_hasDerivAt_of_ne (f := f₁) (g := d₁)
          (x := 1) (fun z hz ↦ by
            rcases lt_or_gt_of_ne hz with hz1 | hz1
            · rw [show d₁ z = -6 * z * (1 - z) from ite_eq_right (c := 1 ≤ z) hz1.not_ge]
              exact (hpoly z).congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hz1)
                fun s hs ↦ ite_eq_right (c := 1 ≤ s) (Set.mem_Iio.mp hs).not_ge)
            · rw [show d₁ z = 0 from ite_eq_left (c := 1 ≤ z) hz1.le]
              exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem
                (Ioi_mem_nhds hz1) fun s hs ↦ ite_eq_left (c := 1 ≤ s) (Set.mem_Ioi.mp hs).le))
          hf₁_c.continuousAt hd₁_c.continuousAt).congr_deriv (by simp [d₁])
        rw [hermiteCutoffDeriv_eq_zero_of_one_le le_rfl]
        exact hf₁_1.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one)
          fun s hs ↦ by
            rw [hermiteCutoff_apply, ite_eq_right_iff.mpr fun _ ↦ by linarith [Set.mem_Ioi.mp hs]])
      · rw [hermiteCutoffDeriv_eq_zero_of_one_le hy1.le]
        exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioi_mem_nhds hy1) fun _ ht ↦ hermiteCutoff_eq_zero ht.le)
  by_cases hu : u = 0
  · subst hu; exact hasDerivAt_of_hasDerivAt_of_ne hne
      continuous_hermiteCutoff.continuousAt continuous_hermiteCutoffDeriv.continuousAt
  · exact hne u hu

private lemma hasFDerivAt_radialPlateau {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) (x : E3) :
    HasFDerivAt (radialPlateau R₁ R₂)
      ((hermiteCutoffDeriv ((‖x‖ - R₁) / (R₂ - R₁)) / (R₂ - R₁) * ‖x‖⁻¹) • innerSL ℝ x) x := by
  by_cases hx : ‖x‖ < R₁
  · have hmem : x ∈ Metric.ball (0 : E3) R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    rw [hermiteCutoffDeriv_eq_zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_div, zero_mul, zero_smul]
    exact (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hmem) fun y hy ↦ by
        simp only [Metric.mem_ball, dist_zero_right] at hy
        exact radialPlateau_apply R₁ R₂ y ▸ hermiteCutoff_eq_one
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  · push Not at hx
    have hnorm := TauCeti.hasFDerivAt_norm_of_ne (norm_pos_iff.mp (by linarith) : x ≠ 0)
    have hlin : HasFDerivAt (fun y : E3 ↦ (‖y‖ - R₁) / (R₂ - R₁))
        (((R₂ - R₁)⁻¹ * ‖x‖⁻¹) • innerSL ℝ x) x := by
      simpa only [div_eq_inv_mul] using ((hnorm.sub_const R₁).const_mul (R₂ - R₁)⁻¹).congr_fderiv
        (by rw [smul_smul])
    exact ((hasDerivAt_hermiteCutoff ((‖x‖ - R₁) / (R₂ - R₁))).comp_hasFDerivAt x
      hlin).congr_fderiv (by rw [smul_smul]; congr 1; ring)

private lemma contDiff_radialPlateau {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    ContDiff ℝ 1 (radialPlateau R₁ R₂) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_radialPlateau hR₁ hR x).differentiableAt, ?_⟩
  rw [funext fun x ↦ (hasFDerivAt_radialPlateau hR₁ hR x).fderiv]
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : ‖x‖ < R₁
  · have hmem : x ∈ Metric.ball (0 : E3) R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hEq : (fun y : E3 ↦ (hermiteCutoffDeriv ((‖y‖ - R₁) / (R₂ - R₁)) / (R₂ - R₁) * ‖y‖⁻¹) •
        innerSL ℝ y) =ᶠ[𝓝 x] fun _ ↦ 0 :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hmem) fun y hy ↦ by
        simp only [Metric.mem_ball, dist_zero_right] at hy; dsimp only
        rw [hermiteCutoffDeriv_eq_zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]; simp
    exact continuousAt_const.congr hEq.symm
  · push Not at hx
    exact ((((continuous_hermiteCutoffDeriv.comp
      ((continuous_norm.sub continuous_const).div_const _)).div_const _).continuousAt).mul
      (continuous_norm.continuousAt.inv₀ (by linarith : 0 < ‖x‖).ne')).smul
      (innerSL ℝ (E := E3)).continuous.continuousAt

private lemma norm_fderiv_radialPlateau_eq {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) (x : E3) :
    ‖fderiv ℝ (radialPlateau R₁ R₂) x‖ =
      |hermiteCutoffDeriv ((‖x‖ - R₁) / (R₂ - R₁))| / (R₂ - R₁) := by
  rw [(hasFDerivAt_radialPlateau hR₁ hR x).fderiv, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
    abs_mul, abs_div, abs_of_pos (by linarith : 0 < R₂ - R₁), abs_inv,
    abs_of_nonneg (norm_nonneg x)]
  by_cases hx : x = 0
  · subst hx; rw [hermiteCutoffDeriv_eq_zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by simp; linarith) (by linarith))]; simp
  · rw [mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), mul_one]

private lemma norm_fderiv_radialPlateau_le {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) (x : E3) :
    ‖fderiv ℝ (radialPlateau R₁ R₂) x‖ ≤ 3 / (2 * (R₂ - R₁)) := by
  rw [norm_fderiv_radialPlateau_eq hR₁ hR x, div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [abs_hermiteCutoffDeriv_le ((‖x‖ - R₁) / (R₂ - R₁))]

private lemma radialPlateau_eq_zero_of_le {R₁ R₂ : ℝ} (hR : R₁ < R₂) {x : E3} (hx : R₂ ≤ ‖x‖) :
    radialPlateau R₁ R₂ x = 0 :=
  radialPlateau_apply R₁ R₂ x ▸ hermiteCutoff_eq_zero ((one_le_div (by linarith)).mpr (by linarith))

private lemma fderiv_radialPlateau_eq_zero_of_le {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    {x : E3} (hx : R₂ ≤ ‖x‖) : fderiv ℝ (radialPlateau R₁ R₂) x = 0 := by
  rw [(hasFDerivAt_radialPlateau hR₁ hR x).fderiv,
    hermiteCutoffDeriv_eq_zero_of_one_le ((one_le_div (by linarith)).mpr (by linarith))]; simp

private lemma hasFDerivAt_counterexamplePlateauData (ε : ℝ) (x p : E3) :
    HasFDerivAt (Function.uncurry (counterexamplePlateauData ε))
      (ε • (radialPlateau 2000 4000 x •
          ((fderiv ℝ (radialPlateau 100 101) p).comp (ContinuousLinearMap.snd ℝ E3 E3)) +
        radialPlateau 100 101 p •
          ((fderiv ℝ (radialPlateau 2000 4000) x).comp (ContinuousLinearMap.fst ℝ E3 E3))))
      (x, p) := by
  have h1 : HasFDerivAt (fun q : E3 × E3 ↦ radialPlateau 2000 4000 q.1)
      ((fderiv ℝ (radialPlateau 2000 4000) x).comp (ContinuousLinearMap.fst ℝ E3 E3)) (x, p) := by
    simpa [Function.comp_def] using (((contDiff_radialPlateau (by norm_num)
      (by norm_num)).differentiable (by simp) x).hasFDerivAt).comp (x, p) (hasFDerivAt_fst (𝕜 := ℝ))
  have h2 : HasFDerivAt (fun q : E3 × E3 ↦ radialPlateau 100 101 q.2)
      ((fderiv ℝ (radialPlateau 100 101) p).comp (ContinuousLinearMap.snd ℝ E3 E3)) (x, p) := by
    simpa [Function.comp_def] using (((contDiff_radialPlateau (by norm_num)
      (by norm_num)).differentiable (by simp) p).hasFDerivAt).comp (x, p) (hasFDerivAt_snd (𝕜 := ℝ))
  rw [show Function.uncurry (counterexamplePlateauData ε) = fun q : E3 × E3 ↦
      ε * (radialPlateau 2000 4000 q.1 * radialPlateau 100 101 q.2) from funext fun ⟨_, _⟩ ↦ by
    dsimp only [Function.uncurry]; rw [counterexamplePlateauData_apply]; ring]
  exact (h1.mul h2).const_mul ε

private lemma norm_fderiv_counterexamplePlateauData_le {ε : ℝ} (hε0 : 0 ≤ ε) (x p : E3) :
    ‖fderiv ℝ (Function.uncurry (counterexamplePlateauData ε)) (x, p)‖ ≤
      ε * (radialPlateau 2000 4000 x * ‖fderiv ℝ (radialPlateau 100 101) p‖ +
        radialPlateau 100 101 p * ‖fderiv ℝ (radialPlateau 2000 4000) x‖) := by
  set φ := radialPlateau 2000 4000; set ψ := radialPlateau 100 101
  have hφ0 := radialPlateau_nonneg 2000 4000 x; have hψ0 := radialPlateau_nonneg 100 101 p
  rw [(hasFDerivAt_counterexamplePlateauData ε x p).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Real.norm_eq_abs]
  rw [abs_mul, abs_of_nonneg hε0]
  have h1 : |fderiv ℝ ψ p v.2| ≤ ‖fderiv ℝ ψ p‖ * ‖v‖ :=
    ((fderiv ℝ ψ p).le_opNorm v.2).trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
      (norm_nonneg _))
  have h2 : |fderiv ℝ φ x v.1| ≤ ‖fderiv ℝ φ x‖ * ‖v‖ :=
    ((fderiv ℝ φ x).le_opNorm v.1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (norm_nonneg _))
  calc ε * |φ x * fderiv ℝ ψ p v.2 + ψ p * fderiv ℝ φ x v.1|
      ≤ ε * (φ x * |fderiv ℝ ψ p v.2| + ψ p * |fderiv ℝ φ x v.1|) := by
          gcongr; refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hφ0, abs_of_nonneg hψ0]
    _ ≤ ε * (φ x * (‖fderiv ℝ ψ p‖ * ‖v‖) + ψ p * (‖fderiv ℝ φ x‖ * ‖v‖)) := by gcongr
    _ = ε * (φ x * ‖fderiv ℝ ψ p‖ + ψ p * ‖fderiv ℝ φ x‖) * ‖v‖ := by ring

private lemma jb_le_102_of_norm_lt {p : E3} (hp : ‖p‖ < 101) :
    TauCeti.PDE.japaneseBracket p ≤ 102 :=
  TauCeti.PDE.japaneseBracket_apply p ▸
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [norm_nonneg p]⟩

private lemma contDiff_counterexamplePlateauData (ε : ℝ) :
    ContDiff ℝ 1 (Function.uncurry (counterexamplePlateauData ε)) := by
  rw [show Function.uncurry (counterexamplePlateauData ε) = fun q : E3 × E3 ↦
      ε * radialPlateau 2000 4000 q.1 * radialPlateau 100 101 q.2 from by ext ⟨_, _⟩; rfl]
  exact ((contDiff_const.mul ((contDiff_radialPlateau (by norm_num) (by norm_num)).comp
    contDiff_fst)).mul ((contDiff_radialPlateau (by norm_num) (by norm_num)).comp contDiff_snd))

private lemma isSmallInitialData_counterexamplePlateauData {η ε : ℝ} (hη : 0 < η)
    (hε0 : 0 ≤ ε) (hε : ε ≤ η * (10 : ℝ) ^ (-36 : ℝ)) :
    IsSmallInitialData 4 η (counterexamplePlateauData ε) := by
  set φ : E3 → ℝ := radialPlateau 2000 4000; set ψ : E3 → ℝ := radialPlateau 100 101
  refine ⟨contDiff_counterexamplePlateauData ε, fun x p ↦ mul_nonneg (mul_nonneg hε0
    (radialPlateau_nonneg _ _ _)) (radialPlateau_nonneg _ _ _), fun x p ↦ ?_⟩
  by_cases hxp : (4000 : ℝ) ≤ ‖x‖ ∨ 101 ≤ ‖p‖
  · have hfd : fderiv ℝ (Function.uncurry (counterexamplePlateauData ε)) (x, p) = 0 := by
      rw [(hasFDerivAt_counterexamplePlateauData ε x p).fderiv]; rcases hxp with hx | hp <;>
        [rw [radialPlateau_eq_zero_of_le (by norm_num) hx,
          fderiv_radialPlateau_eq_zero_of_le (by norm_num) (by norm_num) hx];
         rw [radialPlateau_eq_zero_of_le (by norm_num) hp,
          fderiv_radialPlateau_eq_zero_of_le (by norm_num) (by norm_num) hp]] <;> simp
    have hval : counterexamplePlateauData ε x p = 0 := by
      rw [counterexamplePlateauData_apply]; rcases hxp with hx | hp <;>
        [rw [radialPlateau_eq_zero_of_le (by norm_num) hx];
         rw [radialPlateau_eq_zero_of_le (by norm_num) hp]] <;> ring
    rw [hval, hfd]; simp [hη.le]
  · push Not at hxp
    have hbx4 : TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) ≤ (4001 : ℝ) ^ (4 : ℕ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        TauCeti.PDE.japaneseBracket_apply]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [norm_nonneg x]⟩) 4
    have hbp := jb_le_102_of_norm_lt hxp.2
    have hfd_le : ‖fderiv ℝ (Function.uncurry (counterexamplePlateauData ε)) (x, p)‖ ≤ 2 * ε := by
      have hd1 : ‖fderiv ℝ ψ p‖ ≤ 3 / 2 := (norm_fderiv_radialPlateau_le (R₁ := 100) (R₂ := 101)
        (by norm_num) (by norm_num) p).trans_eq (by norm_num)
      have hd2 := (norm_fderiv_radialPlateau_le (R₁ := 2000) (R₂ := 4000) (by norm_num)
        (by norm_num) x).trans (by norm_num : (3 : ℝ) / (2 * (4000 - 2000)) ≤ 1 / 2)
      have hsum : φ x * ‖fderiv ℝ ψ p‖ + ψ p * ‖fderiv ℝ φ x‖ ≤ 2 := by
        nlinarith [radialPlateau_le_one 2000 4000 x, radialPlateau_le_one 100 101 p,
          radialPlateau_nonneg 2000 4000 x, radialPlateau_nonneg 100 101 p,
          norm_nonneg (fderiv ℝ ψ p), norm_nonneg (fderiv ℝ φ x)]
      exact (norm_fderiv_counterexamplePlateauData_le hε0 x p).trans
        ((mul_le_mul_of_nonneg_left hsum hε0).trans_eq (by ring))
    have hval_le : |counterexamplePlateauData ε x p| ≤ ε := by
      rw [counterexamplePlateauData_apply, abs_of_nonneg (mul_nonneg
        (mul_nonneg hε0 (radialPlateau_nonneg _ _ _)) (radialPlateau_nonneg _ _ _))]
      exact (mul_le_of_le_one_right (mul_nonneg hε0 (radialPlateau_nonneg _ _ _))
        (radialPlateau_le_one 100 101 p)).trans
        (mul_le_of_le_one_right hε0 (radialPlateau_le_one 2000 4000 x))
    have hε_bound : (10 : ℝ) ^ (36 : ℕ) * ε ≤ η := by
      have hpow : (10 : ℝ) ^ (36 : ℕ) * (10 : ℝ) ^ (-36 : ℝ) = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]; norm_num
      nlinarith [hε]
    have hjb_le :
        TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) * TauCeti.PDE.japaneseBracket p ^ (8 : ℕ) *
            |counterexamplePlateauData ε x p| +
          TauCeti.PDE.japaneseBracket x ^ (4 : ℝ) * TauCeti.PDE.japaneseBracket p ^ (9 : ℕ) *
            ‖fderiv ℝ (Function.uncurry (counterexamplePlateauData ε)) (x, p)‖ ≤
          (4001 : ℝ) ^ (4 : ℕ) * (102 : ℝ) ^ (8 : ℕ) * ε +
            (4001 : ℝ) ^ (4 : ℕ) * (102 : ℝ) ^ (9 : ℕ) * (2 * ε) := by
      have hbp8 := pow_le_pow_left₀ (TauCeti.PDE.japaneseBracket_nonneg p) hbp 8
      have hbp9 := pow_le_pow_left₀ (TauCeti.PDE.japaneseBracket_nonneg p) hbp 9
      have := Real.rpow_nonneg (TauCeti.PDE.japaneseBracket_nonneg x) (4 : ℝ)
      have := pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) 8
      have := pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) 9; gcongr
    exact hjb_le.trans ((by nlinarith [show ((4001 : ℝ) ^ (4 : ℕ) * (102 : ℝ) ^ (8 : ℕ) +
      (4001 : ℝ) ^ (4 : ℕ) * (102 : ℝ) ^ (9 : ℕ) * 2 : ℝ) ≤ (10 : ℝ) ^ (36 : ℕ) by norm_num] :
        (4001 : ℝ) ^ (4 : ℕ) * (102 : ℝ) ^ (8 : ℕ) * ε +
          (4001 : ℝ) ^ (4 : ℕ) * (102 : ℝ) ^ (9 : ℕ) * (2 * ε) ≤ (10 : ℝ) ^ (36 : ℕ) * ε).trans
      hε_bound)

private lemma integral_radial_E3 (g : ℝ → ℝ) :
    ∫ x : E3, g ‖x‖ = 4 * Real.pi * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * g r := by
  have hvol : volume.real (Metric.ball (0 : E3) 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
  rw [integral_fun_norm_addHaar volume g, finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul,
    hvol]; simp only [Nat.cast_ofNat, show (3 - 1 : ℕ) = 2 by rfl, smul_eq_mul]; ring

private lemma volume_real_ball_E3 {R : ℝ} (hR : 0 ≤ R) :
    volume.real (Metric.ball (0 : E3) R) = 4 * Real.pi / 3 * R ^ 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR, ENNReal.toReal_ofReal (by positivity)]; ring

private lemma hasCompactSupport_radialPlateau {R₁ R₂ : ℝ} (hR : R₁ < R₂) :
    HasCompactSupport (radialPlateau R₁ R₂) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) R₂) fun _ hx ↦ by
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt; exact hx (radialPlateau_eq_zero_of_le hR (le_of_not_ge hlt))

private lemma hasCompactSupport_norm_fderiv_radialPlateau {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR : R₁ < R₂) : HasCompactSupport (fun x : E3 ↦ ‖fderiv ℝ (radialPlateau R₁ R₂) x‖) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) R₂) fun _ hx ↦ by
    simp only [Metric.mem_closedBall, dist_zero_right]; by_contra hlt
    exact hx (by simp [fderiv_radialPlateau_eq_zero_of_le hR₁ hR (le_of_not_ge hlt)])

private lemma integrable_radialPlateau {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    Integrable (radialPlateau R₁ R₂) volume :=
  (contDiff_radialPlateau hR₁ hR).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_radialPlateau hR)

private lemma integrable_norm_fderiv_radialPlateau {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    Integrable (fun x : E3 ↦ ‖fderiv ℝ (radialPlateau R₁ R₂) x‖) volume :=
  ((contDiff_radialPlateau hR₁ hR).continuous_fderiv
    one_ne_zero).norm.integrable_of_hasCompactSupport
    (hasCompactSupport_norm_fderiv_radialPlateau hR₁ hR)

private lemma radialPlateau_mass_ge {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    4 * Real.pi / 3 * R₁ ^ 3 ≤ ∫ x : E3, radialPlateau R₁ R₂ x := by
  have hint := integrable_radialPlateau hR₁ hR
  calc 4 * Real.pi / 3 * R₁ ^ 3 = ∫ _ in Metric.ball (0 : E3) R₁, (1 : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, mul_one, volume_real_ball_E3 hR₁.le]
    _ ≤ ∫ x in Metric.ball (0 : E3) R₁, radialPlateau R₁ R₂ x := setIntegral_mono_on
          (integrableOn_const measure_ball_lt_top.ne) hint.integrableOn measurableSet_ball
          fun x hx ↦ (radialPlateau_apply R₁ R₂ x ▸ hermiteCutoff_eq_one
            (div_nonpos_of_nonpos_of_nonneg (by
              simp only [Metric.mem_ball, dist_zero_right] at hx; linarith) (by linarith))).ge
    _ ≤ ∫ x : E3, radialPlateau R₁ R₂ x :=
          setIntegral_le_integral hint (ae_of_all _ fun x ↦ radialPlateau_nonneg _ _ x)

private lemma integral_jb_pow_radialPlateau_le (n : ℕ) :
    ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ n * radialPlateau 100 101 p ≤
      4 * Real.pi * ((102 : ℝ) ^ n * (101 : ℝ) ^ 3 / 3) := by
  set ψ : E3 → ℝ := radialPlateau 100 101
  have hint : Integrable (fun p : E3 ↦ TauCeti.PDE.japaneseBracket p ^ n * ψ p) volume :=
    ((TauCeti.PDE.contDiff_japaneseBracket.continuous.pow n).mul
      (contDiff_radialPlateau (by norm_num) (by norm_num)).continuous
      ).integrable_of_hasCompactSupport (hasCompactSupport_radialPlateau (by norm_num)).mul_left
  rw [show ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ n * ψ p =
      ∫ p in Metric.ball (0 : E3) 101, TauCeti.PDE.japaneseBracket p ^ n * ψ p from by
    symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_
    simp only [Metric.mem_ball, dist_zero_right, not_lt] at hp
    rw [show ψ p = 0 from radialPlateau_eq_zero_of_le (by norm_num) hp, mul_zero]]
  calc ∫ p in Metric.ball (0 : E3) 101, TauCeti.PDE.japaneseBracket p ^ n * ψ p
      ≤ ∫ _ in Metric.ball (0 : E3) 101, (102 : ℝ) ^ n := setIntegral_mono_on hint.integrableOn
          (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun p hp ↦ by
            simp only [Metric.mem_ball, dist_zero_right] at hp
            exact (mul_le_of_le_one_right (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) n)
              (radialPlateau_le_one _ _ _)).trans (pow_le_pow_left₀
                (TauCeti.PDE.japaneseBracket_nonneg p) (jb_le_102_of_norm_lt hp) n)
    _ = 4 * Real.pi * ((102 : ℝ) ^ n * (101 : ℝ) ^ 3 / 3) := by
          rw [setIntegral_const, smul_eq_mul, volume_real_ball_E3 (by norm_num)]; ring

private lemma prop38_rhs_upper {ε : ℝ} (hε : 0 < ε) :
    let φ : E3 → ℝ := radialPlateau 2000 4000
    let f₀ := counterexamplePlateauData ε
    (∫ q : E3 × E3, TauCeti.PDE.japaneseBracket q.2 ^ 3 *
        ‖fderiv ℝ (Function.uncurry f₀) q‖) +
      KineticTransport.invSpeedSq (1 : WithTop ℝ) *
        (∫ q : E3 × E3, TauCeti.PDE.japaneseBracket q.2 ^ 2 * |f₀ q.1 q.2|) ≤
      (170 / 100 : ℝ) * (4 * Real.pi * (100 : ℝ) ^ 5 * ε * ∫ x : E3, φ x) := by
  intro φ f₀; set ψ : E3 → ℝ := radialPlateau 100 101
  have hψ_cd := contDiff_radialPlateau (R₁ := 100) (R₂ := 101) (by norm_num) (by norm_num)
  have hφ_int := integrable_radialPlateau (R₁ := 2000) (R₂ := 4000) (by norm_num) (by norm_num)
  have hM_pos : 0 < ∫ x : E3, φ x :=
    lt_of_lt_of_le (by positivity) (radialPlateau_mass_ge (by norm_num) (by norm_num))
  have hgradφ_int :=
    integrable_norm_fderiv_radialPlateau (R₁ := 2000) (R₂ := 4000) (by norm_num) (by norm_num)
  have hgradφ_bound : ∫ x : E3, ‖fderiv ℝ φ x‖ ≤ (12 / 2000 : ℝ) * ∫ x : E3, φ x := by
    rw [show ∫ x : E3, ‖fderiv ℝ φ x‖ = ∫ x in Metric.ball (0 : E3) 4000, ‖fderiv ℝ φ x‖ from by
      symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      simp only [Metric.mem_ball, dist_zero_right, not_lt] at hx
      rw [fderiv_radialPlateau_eq_zero_of_le (R₁ := 2000) (R₂ := 4000)
        (by norm_num) (by norm_num) hx, norm_zero]]
    calc ∫ x in Metric.ball (0 : E3) 4000, ‖fderiv ℝ φ x‖
        ≤ ∫ _ in Metric.ball (0 : E3) 4000, (3 / 4000 : ℝ) := setIntegral_mono_on
            hgradφ_int.integrableOn (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball
            fun x _ ↦ (norm_fderiv_radialPlateau_le (R₁ := 2000) (R₂ := 4000)
              (by norm_num) (by norm_num) x).trans_eq (by norm_num)
      _ = (12 / 2000 : ℝ) * (4 * Real.pi / 3 * (2000 : ℝ) ^ 3) := by
          rw [setIntegral_const, smul_eq_mul, volume_real_ball_E3 (by norm_num)]; ring
      _ ≤ (12 / 2000 : ℝ) * ∫ x : E3, φ x := by
          gcongr; exact radialPlateau_mass_ge (by norm_num) (by norm_num)
  have hjb_cont := (TauCeti.PDE.contDiff_japaneseBracket (d := 3)).continuous
  have hψ_jb3_int : Integrable (fun p : E3 ↦ TauCeti.PDE.japaneseBracket p ^ 3 * ψ p) volume :=
    ((hjb_cont.pow 3).mul hψ_cd.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_radialPlateau (by norm_num)).mul_left
  have hgradψ_jb3_int :
      Integrable (fun p : E3 ↦ TauCeti.PDE.japaneseBracket p ^ 3 * ‖fderiv ℝ ψ p‖) volume :=
    ((hjb_cont.pow 3).mul (hψ_cd.continuous_fderiv one_ne_zero).norm
      ).integrable_of_hasCompactSupport
      (hasCompactSupport_norm_fderiv_radialPlateau (by norm_num) (by norm_num)).mul_left
  have hI2_p := integral_jb_pow_radialPlateau_le 2
  have hI1x_p := integral_jb_pow_radialPlateau_le 3
  have hI1p_p : ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ 3 * ‖fderiv ℝ ψ p‖ ≤
      4 * Real.pi * ((101 : ℝ) ^ 2 * (102 : ℝ) ^ 3) := by
    let g : ℝ → ℝ := fun r ↦ Real.sqrt (1 + r ^ 2) ^ 3 * |hermiteCutoffDeriv (r - 100)|
    have hfun : (fun p : E3 ↦ TauCeti.PDE.japaneseBracket p ^ 3 * ‖fderiv ℝ ψ p‖) =
        fun p ↦ g ‖p‖ := funext fun p ↦ by
      dsimp only [g, ψ]; rw [TauCeti.PDE.japaneseBracket_apply,
        norm_fderiv_radialPlateau_eq (by norm_num) (by norm_num) p,
        show (101 : ℝ) - 100 = 1 by norm_num, div_one, div_one]
    have hIoi_eq : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * g r = ∫ r in (100 : ℝ)..101, r ^ 2 * g r := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
        (fun _ hr ↦ Set.mem_Ioi.mpr (by linarith [hr.1])) (ae_of_all _ fun r hr ↦ ?_)
      dsimp only [g]; rcases le_or_gt r 100 with h0 | h0
      · rw [hermiteCutoffDeriv_eq_zero_of_nonpos (by linarith), abs_zero, mul_zero, mul_zero]
      · rw [hermiteCutoffDeriv_eq_zero_of_one_le (by by_contra hle; exact hr.2 ⟨h0, by linarith⟩),
          abs_zero, mul_zero, mul_zero]
    have hmono : ∫ r in (100 : ℝ)..101, r ^ 2 * g r ≤ ∫ r in (100 : ℝ)..101,
        ((101 : ℝ) ^ 2 * (102 : ℝ) ^ 3) * (-hermiteCutoffDeriv (r - 100)) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (((continuous_pow 2).mul (((Real.continuous_sqrt.comp (by fun_prop)).pow 3).mul
          (continuous_hermiteCutoffDeriv.comp
            (continuous_id.sub continuous_const)).abs)).intervalIntegrable _ _)
        ((continuous_const.mul (continuous_hermiteCutoffDeriv.comp
          (continuous_id.sub continuous_const)).neg).intervalIntegrable _ _) fun r hr ↦ ?_
      dsimp only [g]
      have hnn_d : hermiteCutoffDeriv (r - 100) ≤ 0 := by
        unfold hermiteCutoffDeriv; split_ifs with h1 h2 <;>
          [norm_num; norm_num; (push Not at h1 h2; nlinarith)]
      rw [abs_of_nonpos hnn_d]
      have hsq : Real.sqrt (1 + r ^ 2) ≤ 102 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [hr.1, hr.2]⟩
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by linarith [hr.1]) hr.2 2)
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 3) (by positivity) (by positivity))
        (neg_nonneg.mpr hnn_d)
    have hftc : ∫ r in (100 : ℝ)..101, (-hermiteCutoffDeriv (r - 100)) = 1 := by
      have hd : ∀ r ∈ Set.uIcc (100 : ℝ) 101, HasDerivAt (fun s : ℝ ↦ -hermiteCutoff (s - 100))
          (-hermiteCutoffDeriv (r - 100)) r := fun r _ ↦ by
        have hsub : HasDerivAt (fun s : ℝ ↦ s - 100) 1 r := by
          simpa using (hasDerivAt_id r).sub_const (100 : ℝ)
        exact (((hasDerivAt_hermiteCutoff (r - 100)).comp r hsub).congr_deriv (mul_one _)).neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_hermiteCutoffDeriv.comp
          (continuous_id.sub continuous_const)).neg.intervalIntegrable _ _),
        show (101 : ℝ) - 100 = 1 by norm_num, show (100 : ℝ) - 100 = 0 by norm_num,
        hermiteCutoff_eq_zero le_rfl, hermiteCutoff_eq_one le_rfl]; norm_num
    rw [hfun, integral_radial_E3 g, hIoi_eq]
    exact mul_le_mul_of_nonneg_left
      (hmono.trans_eq (by rw [intervalIntegral.integral_const_mul, hftc, mul_one])) (by positivity)
  have hI2_eq : ∫ q : E3 × E3, TauCeti.PDE.japaneseBracket q.2 ^ 2 * |f₀ q.1 q.2| =
      ε * (∫ x : E3, φ x) * (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ 2 * ψ p) := by
    rw [show (fun q : E3 × E3 ↦ TauCeti.PDE.japaneseBracket q.2 ^ 2 * |f₀ q.1 q.2|) =
        fun q ↦ (ε * φ q.1) * (TauCeti.PDE.japaneseBracket q.2 ^ 2 * ψ q.2) from
      funext fun ⟨x, p⟩ ↦ by
        dsimp only [f₀]; rw [counterexamplePlateauData_apply, abs_of_nonneg (mul_nonneg
          (mul_nonneg hε.le (radialPlateau_nonneg _ _ _)) (radialPlateau_nonneg _ _ _))]; ring,
      Measure.volume_eq_prod, integral_prod_mul (fun x : E3 ↦ ε * φ x)
        (fun p : E3 ↦ TauCeti.PDE.japaneseBracket p ^ 2 * ψ p), integral_const_mul]
  have hfd_pt : ∀ q : E3 × E3, TauCeti.PDE.japaneseBracket q.2 ^ 3 *
      ‖fderiv ℝ (Function.uncurry f₀) q‖ ≤
        (ε * φ q.1) * (TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ ψ q.2‖) +
          (ε * ‖fderiv ℝ φ q.1‖) * (TauCeti.PDE.japaneseBracket q.2 ^ 3 * ψ q.2) := fun ⟨x, p⟩ ↦ by
    have := mul_le_mul_of_nonneg_left (norm_fderiv_counterexamplePlateauData_le hε.le x p)
      (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) 3); linarith
  have hI1_rhs1 := (hφ_int.const_mul ε).mul_prod hgradψ_jb3_int
  have hI1_rhs2 := (hgradφ_int.const_mul ε).mul_prod hψ_jb3_int
  have hI1_lhs : Integrable (fun q : E3 × E3 ↦
      TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖) volume := by
    rw [Measure.volume_eq_prod]
    exact (hI1_rhs1.add hI1_rhs2).mono' (((hjb_cont.comp continuous_snd).pow 3).mul
      ((contDiff_counterexamplePlateauData ε).continuous_fderiv one_ne_zero).norm
      ).aestronglyMeasurable (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg q.2) 3)
          (norm_nonneg _))]; exact hfd_pt q)
  have hI1_le : ∫ q : E3 × E3,
        TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖ ≤
      ε * (∫ x : E3, φ x) * (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ 3 * ‖fderiv ℝ ψ p‖) +
        ε * (∫ x : E3, ‖fderiv ℝ φ x‖) * (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ 3 * ψ p) := by
    rw [Measure.volume_eq_prod] at hI1_lhs ⊢
    refine (integral_mono hI1_lhs (hI1_rhs1.add hI1_rhs2) hfd_pt).trans_eq ?_
    rw [Pi.add_def, integral_add hI1_rhs1 hI1_rhs2, integral_prod_mul (fun x : E3 ↦ ε * φ x)
        (fun p : E3 ↦ TauCeti.PDE.japaneseBracket p ^ 3 * ‖fderiv ℝ ψ p‖),
      integral_prod_mul (fun x : E3 ↦ ε * ‖fderiv ℝ φ x‖)
        (fun p : E3 ↦ TauCeti.PDE.japaneseBracket p ^ 3 * ψ p),
      integral_const_mul, integral_const_mul]
  rw [KineticTransport.invSpeedSq_one, one_mul, hI2_eq]
  have hnn1 : 0 ≤ ∫ x : E3, ‖fderiv ℝ φ x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hnn2 : 0 ≤ ∫ p : E3, TauCeti.PDE.japaneseBracket p ^ 3 * ψ p := integral_nonneg fun p ↦
    mul_nonneg (pow_nonneg (TauCeti.PDE.japaneseBracket_nonneg p) 3) (radialPlateau_nonneg _ _ _)
  calc (∫ q : E3 × E3, TauCeti.PDE.japaneseBracket q.2 ^ 3 * ‖fderiv ℝ (Function.uncurry f₀) q‖) +
        ε * (∫ x : E3, φ x) * (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ 2 * ψ p)
      ≤ (ε * (∫ x : E3, φ x) * (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ 3 * ‖fderiv ℝ ψ p‖) +
          ε * (∫ x : E3, ‖fderiv ℝ φ x‖) * (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ 3 * ψ p)) +
          ε * (∫ x : E3, φ x) * (∫ p : E3, TauCeti.PDE.japaneseBracket p ^ 2 * ψ p) :=
        add_le_add hI1_le le_rfl
    _ ≤ ε * (∫ x : E3, φ x) * (4 * Real.pi * ((101 : ℝ) ^ 2 * (102 : ℝ) ^ 3)) +
          ε * ((12 / 2000 : ℝ) * ∫ x : E3, φ x) * (4 * Real.pi * ((102 : ℝ) ^ 3 *
            (101 : ℝ) ^ 3 / 3)) + ε * (∫ x : E3, φ x) * (4 * Real.pi * ((102 : ℝ) ^ 2 *
            (101 : ℝ) ^ 3 / 3)) := by gcongr
    _ ≤ (170 / 100 : ℝ) * (4 * Real.pi * (100 : ℝ) ^ 5 * ε * ∫ x : E3, φ x) := by
          have := mul_le_mul_of_nonneg_left (by norm_num : (101 : ℝ) ^ 2 * (102 : ℝ) ^ 3 +
            (12 / 2000 : ℝ) * ((102 : ℝ) ^ 3 * (101 : ℝ) ^ 3 / 3) +
            (102 : ℝ) ^ 2 * (101 : ℝ) ^ 3 / 3 ≤ (170 / 100 : ℝ) * (100 : ℝ) ^ 5)
            (by positivity : 0 ≤ 4 * Real.pi * ε * ∫ x : E3, φ x); linarith

private def velRadialProfile (r : ℝ) : ℝ :=
  if r < 1 then (Real.sqrt (1 - r ^ 2))⁻¹ ^ 5 * hermiteCutoff (r * (Real.sqrt (1 - r ^ 2))⁻¹ - 100)
  else 0

private def velRadialDeriv (r : ℝ) : ℝ :=
  if r < 1 then 5 * r * (Real.sqrt (1 - r ^ 2))⁻¹ ^ 7 *
      hermiteCutoff (r * (Real.sqrt (1 - r ^ 2))⁻¹ - 100) +
    (Real.sqrt (1 - r ^ 2))⁻¹ ^ 8 * hermiteCutoffDeriv (r * (Real.sqrt (1 - r ^ 2))⁻¹ - 100)
  else 0

private def velBallKernel (q : E3) : ℝ := velRadialProfile ‖q‖

private lemma hr_cut_lt_one : 101 / Real.sqrt 10202 < 1 :=
  (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr (Real.lt_sqrt_of_sq_lt (by norm_num))

private lemma inv_sqrt_one_sub_sq_le_102 {q : E3} (hge : ‖q‖ < 101 / Real.sqrt 10202) :
    ‖q‖ < 1 ∧ (Real.sqrt (1 - ‖q‖ ^ 2))⁻¹ ≤ 102 := by
  have hsq_ge : 1 / 10202 ≤ 1 - ‖q‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg q) hge.le 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
  refine ⟨hge.trans hr_cut_lt_one, ?_⟩
  simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 102⁻¹)
    (Real.le_sqrt_of_sq_le (by linarith [hsq_ge, show (102 : ℝ)⁻¹ ^ 2 ≤ 1 / 10202 by norm_num]))

private lemma arg_ge_101_of_ge {r : ℝ} (hr : 101 / Real.sqrt 10202 ≤ r) (hlt : r < 1) :
    101 ≤ r * (Real.sqrt (1 - r ^ 2))⁻¹ := by
  have hpos : 0 < 1 - r ^ 2 := by nlinarith [hr, show 0 < 101 / Real.sqrt 10202 by positivity]
  have hsq_le : 1 - r ^ 2 ≤ 1 / 10202 := by
    have h1 := pow_le_pow_left₀ (by positivity) hr 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
  have hsqrt_le : Real.sqrt (1 - r ^ 2) ≤ 1 / Real.sqrt 10202 := by
    rw [show (1 / Real.sqrt 10202 : ℝ) = Real.sqrt (1 / 10202) by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]; exact Real.sqrt_le_sqrt hsq_le
  rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hpos)]
  exact (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)).trans
    ((show 101 * (1 / Real.sqrt 10202) = 101 / Real.sqrt 10202 by ring).le.trans hr)

private lemma velRadialProfile_eq_zero_of_ge {r : ℝ} (hr : 101 / Real.sqrt 10202 ≤ r) :
    velRadialProfile r = 0 := by
  unfold velRadialProfile; split_ifs with hlt
  · rw [hermiteCutoff_eq_zero (by linarith [arg_ge_101_of_ge hr hlt]), mul_zero]
  · rfl

private lemma velRadialDeriv_eq_zero_of_ge {r : ℝ} (hr : 101 / Real.sqrt 10202 ≤ r) :
    velRadialDeriv r = 0 := by
  unfold velRadialDeriv; split_ifs with hlt
  · have hge := arg_ge_101_of_ge hr hlt
    rw [hermiteCutoff_eq_zero (by linarith), hermiteCutoffDeriv_eq_zero_of_one_le (by linarith)]
    ring
  · rfl

private lemma hasDerivAt_velRadialProfile {r : ℝ} (hr0 : -1 < r) (hr1 : r < 1) :
    HasDerivAt velRadialProfile (velRadialDeriv r) r := by
  have hpos : 0 < 1 - r ^ 2 := by nlinarith [abs_lt.mpr ⟨hr0, hr1⟩]
  have hsqrt_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hpos.le
  have hd_sqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2))
      (-r * (Real.sqrt (1 - r ^ 2))⁻¹) r :=
    ((by simpa using ((hasDerivAt_pow 2 r).const_sub (1 : ℝ)).congr_deriv (by ring) :
      HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * r) r).sqrt hpos.ne').congr_deriv
      (by field_simp [hsqrt_pos.ne'])
  have hd_inv : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (1 - s ^ 2))⁻¹)
      (r * (Real.sqrt (1 - r ^ 2))⁻¹ ^ 3) r :=
    (hd_sqrt.inv hsqrt_pos.ne').congr_deriv (by field_simp [hsqrt_pos.ne'])
  have hd_pow5 : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (1 - s ^ 2))⁻¹ ^ 5)
      (5 * r * (Real.sqrt (1 - r ^ 2))⁻¹ ^ 7) r := (hd_inv.pow 5).congr_deriv (by ring)
  have hd_arg : HasDerivAt (fun s : ℝ ↦ s * (Real.sqrt (1 - s ^ 2))⁻¹ - 100)
      ((Real.sqrt (1 - r ^ 2))⁻¹ ^ 3) r := by
    refine (((hasDerivAt_id r).mul hd_inv).sub_const 100).congr_deriv ?_
    simp only [id_eq, one_mul]; field_simp [hsqrt_pos.ne']; nlinarith [hsq]
  have hd_cut : HasDerivAt (fun s : ℝ ↦ hermiteCutoff (s * (Real.sqrt (1 - s ^ 2))⁻¹ - 100))
      (hermiteCutoffDeriv (r * (Real.sqrt (1 - r ^ 2))⁻¹ - 100) * (Real.sqrt (1 - r ^ 2))⁻¹ ^ 3)
      r := by
    simpa [Function.comp_def] using
      (hasDerivAt_hermiteCutoff (r * (Real.sqrt (1 - r ^ 2))⁻¹ - 100)).comp r hd_arg
  exact ((hd_pow5.mul hd_cut).congr_deriv (by
    unfold velRadialDeriv; rw [ite_eq_left_iff.mpr fun hc ↦ absurd hr1 hc]; ring)
    ).congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hr1) fun s hs ↦ by
      dsimp only [Pi.mul_apply]; unfold velRadialProfile
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd (Set.mem_Iio.mp hs) hc])

private lemma velBallKernel_small_aux {z : E3} (hz : ‖z‖ < 1 / 2) :
    velBallKernel z = (1 - ‖z‖ ^ 2) ^ (-(5 / 2 : ℝ)) ∧
      (velRadialDeriv ‖z‖ * ‖z‖⁻¹) • innerSL ℝ z =
        (5 * (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ ^ 7) • innerSL ℝ z := by
  have hz1 : ‖z‖ < 1 := by linarith
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have harg_le : ‖z‖ * (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ - 100 ≤ 0 := by
    have hinv : (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ ≤ 2 :=
      inv_le_of_inv_le₀ (by norm_num) (Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg z]))
    have := mul_le_mul hz.le hinv (by positivity) (by norm_num); linarith
  refine ⟨?_, ?_⟩
  · unfold velBallKernel velRadialProfile
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hz1 hc, hermiteCutoff_eq_one harg_le, mul_one,
      Real.sqrt_eq_rpow, ← Real.rpow_neg hz_pos.le, ← Real.rpow_natCast (n := 5),
      ← Real.rpow_mul hz_pos.le]; norm_num
  · rw [show velRadialDeriv ‖z‖ = 5 * ‖z‖ * (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ ^ 7 from by
      unfold velRadialDeriv; rw [ite_eq_left_iff.mpr fun hc ↦ absurd hz1 hc,
        hermiteCutoff_eq_one harg_le, hermiteCutoffDeriv_eq_zero_of_nonpos harg_le]; ring]
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    by_cases hz0 : z = 0
    · subst hz0; simp
    · field_simp [norm_ne_zero_iff.mpr hz0]

private lemma hasFDerivAt_velBallKernel (q : E3) :
    HasFDerivAt velBallKernel ((velRadialDeriv ‖q‖ * ‖q‖⁻¹) • innerSL ℝ q) q := by
  have hr_cut := hr_cut_lt_one
  by_cases hq_sm : ‖q‖ < 1 / 2
  · have hmem : q ∈ Metric.ball (0 : E3) (1 / 2) := by
      simpa [Metric.mem_ball, dist_zero_right] using hq_sm
    have hEq : velBallKernel =ᶠ[𝓝 q] fun z : E3 ↦ (1 - ‖z‖ ^ 2) ^ (-(5 / 2 : ℝ)) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hmem) fun z hz ↦
        (velBallKernel_small_aux (by simpa [Metric.mem_ball, dist_zero_right] using hz)).1
    have hpos : 0 < 1 - ‖q‖ ^ 2 := by nlinarith [norm_nonneg q]
    have hd1 : HasFDerivAt (fun z : E3 ↦ 1 - ‖z‖ ^ 2) ((-2 : ℝ) • innerSL ℝ q) q := by
      have hnsq : HasFDerivAt (fun z : E3 ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ q) q := by
        simpa [real_inner_self_eq_norm_sq] using ((hasFDerivAt_id q).inner ℝ
          (hasFDerivAt_id q)).congr_fderiv (by ext v; simp [real_inner_comm]; ring)
      simpa [neg_smul] using hnsq.const_sub (1 : ℝ)
    rw [(velBallKernel_small_aux hq_sm).2]
    refine ((hd1.rpow_const (Or.inl hpos.ne')).congr_fderiv ?_).congr_of_eventuallyEq hEq
    ext v; rw [show (1 - ‖q‖ ^ 2) ^ (-(5 / 2 : ℝ) - 1) = (Real.sqrt (1 - ‖q‖ ^ 2))⁻¹ ^ 7 by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, ← Real.rpow_natCast (n := 7),
        ← Real.rpow_mul hpos.le]; norm_num]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  · push Not at hq_sm
    by_cases hq_hi : (101 / Real.sqrt 10202 + 1) / 2 < ‖q‖
    · rw [velRadialDeriv_eq_zero_of_ge (by linarith), zero_mul, zero_smul]
      exact (hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq (Filter.eventually_of_mem
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hq_hi) fun z hz ↦
          velRadialProfile_eq_zero_of_ge (by linarith [Set.mem_ofPred.mp hz]))
    · push Not at hq_hi
      have hnorm := TauCeti.hasFDerivAt_norm_of_ne (norm_pos_iff.mp (by linarith) : q ≠ 0)
      exact ((hasDerivAt_velRadialProfile (by linarith) (by linarith)).comp_hasFDerivAt q
        hnorm).congr_fderiv (by rw [smul_smul])

private lemma continuous_velBallKernel_fderiv : Continuous (fderiv ℝ velBallKernel) := by
  have hr_cut := hr_cut_lt_one
  refine continuous_iff_continuousAt.mpr fun q ↦ ?_
  rw [funext fun z ↦ (hasFDerivAt_velBallKernel z).fderiv]
  by_cases hq_sm : ‖q‖ < 1 / 2
  · have hmem : q ∈ Metric.ball (0 : E3) (1 / 2) := by
      simpa [Metric.mem_ball, dist_zero_right] using hq_sm
    have hEq : (fun z : E3 ↦ (velRadialDeriv ‖z‖ * ‖z‖⁻¹) • innerSL ℝ z) =ᶠ[𝓝 q]
        fun z : E3 ↦ (5 * (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ ^ 7) • innerSL ℝ z :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hmem) fun z hz ↦
        (velBallKernel_small_aux (by simpa [Metric.mem_ball, dist_zero_right] using hz)).2
    have hpos : Real.sqrt (1 - ‖q‖ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg q])).ne'
    exact ((continuousAt_const.mul (((Real.continuous_sqrt.comp
      (continuous_const.sub (continuous_norm.pow 2))).continuousAt.inv₀ hpos).pow 7)).smul
      (innerSL ℝ (E := E3)).continuous.continuousAt).congr hEq.symm
  · push Not at hq_sm
    by_cases hq_hi : (101 / Real.sqrt 10202 + 1) / 2 < ‖q‖
    · have hEq : (fun z : E3 ↦ (velRadialDeriv ‖z‖ * ‖z‖⁻¹) • innerSL ℝ z) =ᶠ[𝓝 q]
          fun _ ↦ 0 := Filter.eventually_of_mem
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hq_hi) fun z hz ↦ by
          dsimp only; rw [velRadialDeriv_eq_zero_of_ge (by linarith [Set.mem_ofPred.mp hz]),
            zero_mul, zero_smul]
      exact continuousAt_const.congr hEq.symm
    · push Not at hq_hi
      have hq1 : ‖q‖ < 1 := by linarith
      have hEq : (fun z : E3 ↦ (velRadialDeriv ‖z‖ * ‖z‖⁻¹) • innerSL ℝ z) =ᶠ[𝓝 q]
          fun z : E3 ↦ ((5 * ‖z‖ * (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ ^ 7 *
              hermiteCutoff (‖z‖ * (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ - 100) +
            (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ ^ 8 *
              hermiteCutoffDeriv (‖z‖ * (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ - 100)) * ‖z‖⁻¹) •
            innerSL ℝ z := Filter.eventually_of_mem
        ((isOpen_lt continuous_norm continuous_const).mem_nhds hq1) fun z hz ↦ by
          dsimp only; unfold velRadialDeriv
          rw [ite_eq_left_iff.mpr fun hc ↦ absurd (Set.mem_ofPred.mp hz) hc]
      have hpos : Real.sqrt (1 - ‖q‖ ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg q])).ne'
      have hinv_at : ContinuousAt (fun z : E3 ↦ (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹) q :=
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).continuousAt.inv₀
          hpos
      have harg_at : ContinuousAt (fun z : E3 ↦ ‖z‖ * (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ - 100) q :=
        (continuous_norm.continuousAt.mul hinv_at).sub continuousAt_const
      exact (((((continuousAt_const.mul continuous_norm.continuousAt).mul (hinv_at.pow 7)).mul
        (continuous_hermiteCutoff.continuousAt.comp harg_at) |>.add
        ((hinv_at.pow 8).mul (continuous_hermiteCutoffDeriv.continuousAt.comp harg_at))).mul
        (continuous_norm.continuousAt.inv₀ (by linarith : 0 < ‖q‖).ne')).smul
        (innerSL ℝ (E := E3)).continuous.continuousAt).congr hEq.symm

private lemma norm_fderiv_velBallKernel_eq (q : E3) :
    ‖fderiv ℝ velBallKernel q‖ = |velRadialDeriv ‖q‖| := by
  rw [(hasFDerivAt_velBallKernel q).fderiv, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
    abs_mul, abs_inv, abs_of_nonneg (norm_nonneg q)]
  by_cases hq : q = 0
  · subst hq; simp [velRadialDeriv,
      hermiteCutoffDeriv_eq_zero_of_nonpos (by norm_num : (-100 : ℝ) ≤ 0)]
  · rw [mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq), mul_one]

private lemma norm_fderiv_velBallKernel_le (q : E3) :
    ‖fderiv ℝ velBallKernel q‖ ≤ 7 * (102 : ℝ) ^ 8 := by
  rw [norm_fderiv_velBallKernel_eq]
  by_cases hge : 101 / Real.sqrt 10202 ≤ ‖q‖
  · rw [velRadialDeriv_eq_zero_of_ge hge, abs_zero]; positivity
  · push Not at hge; obtain ⟨hq1, hinv_le⟩ := inv_sqrt_one_sub_sq_le_102 hge
    have hp7 := pow_le_pow_left₀ (by positivity) hinv_le 7
    have hp8 := pow_le_pow_left₀ (by positivity) hinv_le 8
    unfold velRadialDeriv; rw [ite_eq_left_iff.mpr fun hc ↦ absurd hq1 hc]
    have h1 : |5 * ‖q‖ * (Real.sqrt (1 - ‖q‖ ^ 2))⁻¹ ^ 7 *
        hermiteCutoff (‖q‖ * (Real.sqrt (1 - ‖q‖ ^ 2))⁻¹ - 100)| ≤ 5 * (102 : ℝ) ^ 7 := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (hermiteCutoff_nonneg _))]
      have := mul_le_mul (by linarith : 5 * ‖q‖ ≤ 5 * 1) hp7 (by positivity) (by norm_num)
      exact (mul_le_of_le_one_right (by positivity) (hermiteCutoff_le_one _)).trans (by linarith)
    have h2 : |(Real.sqrt (1 - ‖q‖ ^ 2))⁻¹ ^ 8 *
        hermiteCutoffDeriv (‖q‖ * (Real.sqrt (1 - ‖q‖ ^ 2))⁻¹ - 100)| ≤
        (102 : ℝ) ^ 8 * (3 / 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul hp8 (abs_hermiteCutoffDeriv_le _) (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (by norm_num at *; linarith)

private lemma continuousOn_velRadialDeriv_Icc {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ContinuousOn velRadialDeriv (Set.Icc a b) := by
  refine ContinuousOn.congr ?_ fun r hr ↦ by
    unfold velRadialDeriv; rw [ite_eq_left_iff.mpr fun hc ↦ absurd (hr.2.trans_lt hb) hc]
  have hinv : ContinuousOn (fun r : ℝ ↦ (Real.sqrt (1 - r ^ 2))⁻¹) (Set.Icc a b) :=
    (by fun_prop : Continuous (fun r : ℝ ↦ Real.sqrt (1 - r ^ 2))).continuousOn.inv₀ fun r hr ↦
      (Real.sqrt_pos.mpr (by nlinarith [ha.le.trans hr.1, hr.2.trans_lt hb])).ne'
  have harg : ContinuousOn (fun r : ℝ ↦ r * (Real.sqrt (1 - r ^ 2))⁻¹ - 100) (Set.Icc a b) :=
    (continuousOn_id.mul hinv).sub continuousOn_const
  exact (((continuousOn_const.mul continuousOn_id).mul (hinv.pow 7)).mul
    (continuous_hermiteCutoff.comp_continuousOn harg)).add
    ((hinv.pow 8).mul (continuous_hermiteCutoffDeriv.comp_continuousOn harg))

private lemma velRadialProfile_at_momentum (s : ℝ) :
    velRadialProfile (s / Real.sqrt (1 + s ^ 2)) =
      Real.sqrt (1 + s ^ 2) ^ 5 * hermiteCutoff (s - 100) := by
  have hpos : 0 < 1 + s ^ 2 := by positivity
  have hlt1 : s / Real.sqrt (1 + s ^ 2) < 1 := by
    rcases le_or_gt s 0 with hs | hs
    · exact (div_nonpos_of_nonpos_of_nonneg hs (Real.sqrt_nonneg _)).trans_lt zero_lt_one
    · exact (div_lt_one (Real.sqrt_pos.mpr hpos)).mpr (Real.lt_sqrt_of_sq_lt (by linarith))
  have h1mr : 1 - (s / Real.sqrt (1 + s ^ 2)) ^ 2 = 1 / (1 + s ^ 2) := by
    rw [div_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; ring
  unfold velRadialProfile; rw [ite_eq_left_iff.mpr fun hc ↦ absurd hlt1 hc, h1mr,
    Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, inv_inv,
    show s / Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + s ^ 2) - 100 = s - 100 by
      field_simp [(Real.sqrt_pos.mpr hpos).ne']]

private lemma momentum_to_vel_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    a / Real.sqrt (1 + a ^ 2) < b / Real.sqrt (1 + b ^ 2) := by
  have hb : 0 < b := ha.trans_lt hab
  refine (div_lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_pos.mpr (by positivity))).mpr (lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [pow_lt_pow_left₀ hab ha two_ne_zero]

private lemma integral_norm_fderiv_velBallKernel_ge :
    (175 / 100 : ℝ) * (4 * Real.pi * (100 : ℝ) ^ 5) ≤
      ∫ q : E3, ‖fderiv ℝ velBallKernel q‖ := by
  have hfun : (fun q : E3 ↦ ‖fderiv ℝ velBallKernel q‖) = fun q ↦ |velRadialDeriv ‖q‖| :=
    funext norm_fderiv_velBallKernel_eq
  have hr_cut := hr_cut_lt_one
  have hint_E3 : Integrable (fun q : E3 ↦ |velRadialDeriv ‖q‖|) volume := by
    rw [← hfun]
    exact continuous_velBallKernel_fderiv.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) 1)
        fun q hq ↦ by
          simp only [Metric.mem_closedBall, dist_zero_right]; by_contra hlt; apply hq; dsimp only
          rw [norm_fderiv_velBallKernel_eq, velRadialDeriv_eq_zero_of_ge (by linarith), abs_zero])
  have hint_Ioi : IntegrableOn (fun r : ℝ ↦ r ^ 2 * |velRadialDeriv r|) (Set.Ioi 0) volume := by
    simpa [finrank_euclideanSpace_fin, show (3 - 1 : ℕ) = 2 by rfl, smul_eq_mul] using
      (integrable_fun_norm_addHaar (μ := (volume : Measure E3))
        (f := fun r ↦ |velRadialDeriv r|)).mp hint_E3
  rw [hfun, integral_radial_E3 (fun r ↦ |velRadialDeriv r|)]
  let r₁ : ℝ := (20 : ℝ) / Real.sqrt (1 + (20 : ℝ) ^ 2)
  let r₂ : ℝ := (100 : ℝ) / Real.sqrt (1 + (100 : ℝ) ^ 2)
  let r₃ : ℝ := (1001 / 10 : ℝ) / Real.sqrt (1 + (1001 / 10 : ℝ) ^ 2)
  let r₄ : ℝ := (1009 / 10 : ℝ) / Real.sqrt (1 + (1009 / 10 : ℝ) ^ 2)
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁₂ : r₁ < r₂ := momentum_to_vel_lt (by norm_num) (by norm_num)
  have hr₂₃ : r₂ < r₃ := momentum_to_vel_lt (by norm_num) (by norm_num)
  have hr₃₄ : r₃ < r₄ := momentum_to_vel_lt (by norm_num) (by norm_num)
  have hr₄_lt1 : r₄ < 1 := (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr
    (Real.lt_sqrt_of_sq_lt (by norm_num))
  have hr₃_pos : 0 < r₃ := hr₁_pos.trans (hr₁₂.trans hr₂₃)
  have hsub : Set.Ioc r₁ r₂ ∪ Set.Ioc r₃ r₄ ⊆ Set.Ioi (0 : ℝ) := by
    rintro r (hr | hr) <;> exact Set.mem_Ioi.mpr (by linarith [hr.1, hr₁_pos, hr₃_pos])
  have hunion_le : (∫ r in Set.Ioc r₁ r₂, r ^ 2 * |velRadialDeriv r|) +
      (∫ r in Set.Ioc r₃ r₄, r ^ 2 * |velRadialDeriv r|) ≤
      ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * |velRadialDeriv r| := by
    rw [← setIntegral_union (Set.disjoint_left.mpr fun _ ha hb ↦ by linarith [ha.2, hb.1, hr₂₃])
      measurableSet_Ioc (hint_Ioi.mono_set (fun _ h ↦ hsub (Or.inl h)))
      (hint_Ioi.mono_set (fun _ h ↦ hsub (Or.inr h)))]
    exact setIntegral_mono_set hint_Ioi (ae_of_all _ fun _ ↦ by positivity) hsub.eventuallySubset
  have hshell1 : (400 / 401 : ℝ) * ((100 : ℝ) ^ 5 - (21 : ℝ) ^ 5) ≤
      ∫ r in Set.Ioc r₁ r₂, r ^ 2 * |velRadialDeriv r| := by
    rw [← intervalIntegral.integral_of_le hr₁₂.le]
    have hr₂_lt1 : r₂ < 1 := hr₂₃.trans (hr₃₄.trans hr₄_lt1)
    have hint_d1 : IntervalIntegrable velRadialDeriv volume r₁ r₂ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr₁₂.le).mpr
        ((continuousOn_velRadialDeriv_Icc hr₁_pos hr₂_lt1).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self)
    have hmono1 := intervalIntegral.integral_mono_on hr₁₂.le (hint_d1.const_mul (400 / 401))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr₁₂.le).mpr
        (hint_Ioi.mono_set (fun r hr ↦ hsub (Or.inl hr)))) fun r hr ↦ by
      have hr_lt1 : r < 1 := hr.2.trans_lt hr₂_lt1
      have hpos : 0 < 1 - r ^ 2 := by nlinarith [hr_lt1, hr₁_pos.trans_le hr.1]
      have hle_100 : r * (Real.sqrt (1 - r ^ 2))⁻¹ ≤ 100 := by
        have h1 : r ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ (hr₁_pos.le.trans hr.1) hr.2 2
        dsimp only [r₂] at h1; rw [div_pow, Real.sq_sqrt (by norm_num)] at h1
        rw [← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hpos)]
        exact hr.2.trans ((show r₂ = 100 * (1 / Real.sqrt 10001) by
          dsimp only [r₂]; rw [show (1 : ℝ) + 100 ^ 2 = 10001 by norm_num]; ring).le.trans
          (mul_le_mul_of_nonneg_left (show 1 / Real.sqrt 10001 ≤ Real.sqrt (1 - r ^ 2) by
            rw [show (1 / Real.sqrt 10001 : ℝ) = Real.sqrt (1 / 10001) by
              rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]; exact Real.sqrt_le_sqrt (by linarith))
            (by norm_num)))
      have hd_nn : 0 ≤ velRadialDeriv r := by
        unfold velRadialDeriv; rw [ite_eq_left_iff.mpr fun hc ↦ absurd hr_lt1 hc,
          hermiteCutoff_eq_one (by linarith), hermiteCutoffDeriv_eq_zero_of_nonpos (by linarith)]
        have : 0 ≤ r := hr₁_pos.le.trans hr.1; positivity
      have hr_sq_ge : 400 / 401 ≤ r ^ 2 := by
        have h1 : r₁ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr₁_pos.le hr.1 2
        dsimp only [r₁] at h1; rw [div_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
      rw [abs_of_nonneg hd_nn]; exact mul_le_mul_of_nonneg_right hr_sq_ge hd_nn
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := velRadialProfile) (fun r hr ↦ by
        rw [Set.uIcc_of_le hr₁₂.le] at hr
        exact hasDerivAt_velRadialProfile (by linarith [hr₁_pos, hr.1])
          (hr.2.trans_lt hr₂_lt1)) hint_d1] at hmono1
    have hv₂ : (100 : ℝ) ^ 5 ≤ velRadialProfile r₂ := by
      rw [velRadialProfile_at_momentum, hermiteCutoff_eq_one (by norm_num), mul_one]
      exact pow_le_pow_left₀ (by norm_num) (Real.le_sqrt_of_sq_le (by norm_num)) 5
    have hv₁ : velRadialProfile r₁ ≤ (21 : ℝ) ^ 5 := by
      rw [velRadialProfile_at_momentum, hermiteCutoff_eq_one (by norm_num), mul_one]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) 5
    linarith
  have hshell2 : (10000 / 10001 : ℝ) * (velRadialProfile r₃ - velRadialProfile r₄) ≤
      ∫ r in Set.Ioc r₃ r₄, r ^ 2 * |velRadialDeriv r| := by
    rw [← intervalIntegral.integral_of_le hr₃₄.le]
    have hint_d2 : IntervalIntegrable (fun r ↦ -velRadialDeriv r) volume r₃ r₄ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr₃₄.le).mpr
        ((continuousOn_velRadialDeriv_Icc hr₃_pos hr₄_lt1).neg.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self)
    have hmono2 := intervalIntegral.integral_mono_on hr₃₄.le (hint_d2.const_mul (10000 / 10001))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr₃₄.le).mpr
        (hint_Ioi.mono_set (fun r hr ↦ hsub (Or.inr hr)))) fun r hr ↦ by
      have hr_sq_ge : 10000 / 10001 ≤ r ^ 2 := by
        have h1 := pow_le_pow_left₀ (hr₁_pos.trans hr₁₂).le (hr₂₃.le.trans hr.1) 2
        dsimp only [r₂] at h1; rw [div_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
      exact (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)).trans
        (mul_le_mul_of_nonneg_right hr_sq_ge (abs_nonneg _))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r ↦ -velRadialProfile r) (fun r hr ↦ by
        rw [Set.uIcc_of_le hr₃₄.le] at hr
        exact (hasDerivAt_velRadialProfile (by linarith [hr₃_pos, hr.1])
          (hr.2.trans_lt hr₄_lt1)).neg) hint_d2] at hmono2; linarith
  have hv₃ : (972 / 1000 : ℝ) * (100 : ℝ) ^ 5 ≤ velRadialProfile r₃ := by
    rw [velRadialProfile_at_momentum, show (1001 / 10 : ℝ) - 100 = 1 / 10 by norm_num,
      show hermiteCutoff (1 / 10) = 972 / 1000 by rw [hermiteCutoff_apply]; norm_num]
    have := pow_le_pow_left₀ (by norm_num) (Real.le_sqrt_of_sq_le (by norm_num :
      (100 : ℝ) ^ 2 ≤ 1 + (1001 / 10 : ℝ) ^ 2)) 5; linarith
  have hv₄ : velRadialProfile r₄ ≤ (28 / 1000 : ℝ) * (102 : ℝ) ^ 5 := by
    rw [velRadialProfile_at_momentum, show (1009 / 10 : ℝ) - 100 = 9 / 10 by norm_num,
      show hermiteCutoff (9 / 10) = 28 / 1000 by rw [hermiteCutoff_apply]; norm_num]
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩ :
      Real.sqrt (1 + (1009 / 10 : ℝ) ^ 2) ≤ 102) 5; linarith
  have hrad_ge : (175 / 100 : ℝ) * (100 : ℝ) ^ 5 ≤
      ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * |velRadialDeriv r| := by
    linarith [show (175 / 100 : ℝ) * (100 : ℝ) ^ 5 ≤ (400 / 401 : ℝ) * ((100 : ℝ) ^ 5 -
      (21 : ℝ) ^ 5) + (10000 / 10001 : ℝ) * ((972 / 1000 : ℝ) * (100 : ℝ) ^ 5 -
      (28 / 1000 : ℝ) * (102 : ℝ) ^ 5) by norm_num]
  nlinarith [Real.pi_pos]

private lemma momentumAverage_counterexample_eq {ε t : ℝ} (ht : 0 < t) (x : E3) :
    let φ : E3 → ℝ := radialPlateau 2000 4000
    let f₀ := counterexamplePlateauData ε
    momentumAverage (fun y p ↦ f₀ (y - t • KineticTransport.relativisticVelocity 1 p) p) x =
      ε * t⁻¹ ^ 3 * ∫ z : E3, φ z * velBallKernel (t⁻¹ • (x - z)) := by
  intro φ f₀
  have hd3 : 0 < Module.finrank ℝ E3 := by rw [finrank_euclideanSpace_fin]; norm_num
  rw [momentumAverage_apply,
    KineticTransport.integral_freeFlow_eq_velocityRange_integral hd3 (c := 1) le_rfl ht,
    finrank_euclideanSpace_fin, smul_eq_mul,
    show (fun z : E3 ↦ (KineticTransport.velocityRange (1 : WithTop ℝ)).indicator
        (fun q ↦ (Real.sqrt (1 - KineticTransport.invSpeedSq 1 * ‖q‖ ^ 2))⁻¹ ^ 5 •
          f₀ (x - t • q) (KineticTransport.relativisticVelocityInv 1 q)) (t⁻¹ • (x - z))) =
      fun z : E3 ↦ ε * (φ z * velBallKernel (t⁻¹ • (x - z))) from funext fun z ↦ by
    set q : E3 := t⁻¹ • (x - z); by_cases hq : q ∈ KineticTransport.velocityRange (1 : WithTop ℝ)
    · have hq1 : ‖q‖ < 1 := by
        simpa [← WithTop.coe_one, KineticTransport.velocityRange_coe, Metric.mem_ball,
          dist_zero_right] using hq
      have hxtq : x - t • q = z := by
        dsimp only [q]; rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, sub_sub_cancel]
      have hnorm_inv : ‖KineticTransport.relativisticVelocityInv 1 q‖ =
          ‖q‖ * (Real.sqrt (1 - ‖q‖ ^ 2))⁻¹ := by
        rw [KineticTransport.relativisticVelocityInv_apply, KineticTransport.invSpeedSq_one,
          one_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_comm]
      rw [Set.indicator_of_mem hq, smul_eq_mul, KineticTransport.invSpeedSq_one, one_mul, hxtq]
      dsimp only [f₀, φ, velBallKernel, velRadialProfile]
      rw [counterexamplePlateauData_apply, radialPlateau_apply 100 101, hnorm_inv,
        show (101 : ℝ) - 100 = 1 by norm_num, div_one,
        ite_eq_left_iff.mpr fun hc ↦ absurd hq1 hc]; ring
    · have hq1 : 1 ≤ ‖q‖ := by
        simpa [← WithTop.coe_one, KineticTransport.velocityRange_coe, Metric.mem_ball,
          dist_zero_right, not_lt] using hq
      rw [Set.indicator_of_notMem hq]; dsimp only [velBallKernel, velRadialProfile]
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_lt.mpr hq1), mul_zero, mul_zero],
    integral_const_mul]; ring

private lemma velBallKernel_abs_le (q : E3) : |velBallKernel q| ≤ (102 : ℝ) ^ 5 := by
  by_cases hge : 101 / Real.sqrt 10202 ≤ ‖q‖
  · dsimp only [velBallKernel]; rw [velRadialProfile_eq_zero_of_ge hge, abs_zero]; positivity
  · push Not at hge; obtain ⟨hq1, hinv_le⟩ := inv_sqrt_one_sub_sq_le_102 hge
    dsimp only [velBallKernel, velRadialProfile]
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hq1 hc,
      abs_of_nonneg (mul_nonneg (by positivity) (hermiteCutoff_nonneg _))]
    exact (mul_le_of_le_one_right (by positivity) (hermiteCutoff_le_one _)).trans
      (pow_le_pow_left₀ (by positivity) hinv_le 5)

private lemma norm_fderiv_momentumAverage_counterexample {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t)
    (x : E3) :
    ‖fderiv ℝ (momentumAverage (fun y p ↦
        counterexamplePlateauData ε (y - t • KineticTransport.relativisticVelocity 1 p) p)) x‖ =
      ε * t⁻¹ ^ 4 * ‖∫ z : E3,
        radialPlateau 2000 4000 z • fderiv ℝ velBallKernel (t⁻¹ • (x - z))‖ := by
  set φ : E3 → ℝ := radialPlateau 2000 4000
  have hφ_cd := contDiff_radialPlateau (R₁ := 2000) (R₂ := 4000) (by norm_num) (by norm_num)
  have hφ_int := integrable_radialPlateau (R₁ := 2000) (R₂ := 4000) (by norm_num) (by norm_num)
  have hvb_diff : Differentiable ℝ velBallKernel :=
    fun q ↦ (hasFDerivAt_velBallKernel q).differentiableAt
  have hvb_cont : Continuous velBallKernel :=
    (contDiff_one_iff_fderiv.mpr ⟨hvb_diff, continuous_velBallKernel_fderiv⟩).continuous
  let F : E3 → E3 → ℝ := fun y z ↦ φ z * velBallKernel (t⁻¹ • (y - z))
  let F' : E3 → E3 → E3 →L[ℝ] ℝ := fun y z ↦ (t⁻¹ * φ z) • fderiv ℝ velBallKernel (t⁻¹ • (y - z))
  have hF_meas : ∀ y : E3, AEStronglyMeasurable (F y) volume := fun y ↦ (hφ_cd.continuous.mul
    (hvb_cont.comp ((continuous_const.sub continuous_id).const_smul t⁻¹))).aestronglyMeasurable
  have hF_int : Integrable (F x) volume :=
    (hφ_int.mul_const ((102 : ℝ) ^ 5)).mono' (hF_meas x) (ae_of_all _ fun z ↦ by
      dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (radialPlateau_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_left (velBallKernel_abs_le _) (radialPlateau_nonneg _ _ _))
  have hF'_meas : AEStronglyMeasurable (F' x) volume :=
    ((continuous_const.mul hφ_cd.continuous).smul (continuous_velBallKernel_fderiv.comp
      ((continuous_const.sub continuous_id).const_smul t⁻¹))).aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂volume, ∀ y ∈ (Set.univ : Set E3),
      ‖F' y z‖ ≤ (t⁻¹ * (7 * (102 : ℝ) ^ 8)) * φ z := ae_of_all _ fun z y _ ↦ by
    dsimp only [F']; have hφ_nn := radialPlateau_nonneg 2000 4000 z
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr ht.le) hφ_nn)]
    exact (mul_le_mul_of_nonneg_left (norm_fderiv_velBallKernel_le _)
      (mul_nonneg (inv_nonneg.mpr ht.le) hφ_nn)).trans_eq (by ring)
  have h_diff : ∀ᵐ z ∂volume, ∀ y ∈ (Set.univ : Set E3), HasFDerivAt (F · z) (F' y z) y :=
    ae_of_all _ fun z y _ ↦ by
      have haff : HasFDerivAt (fun w : E3 ↦ t⁻¹ • (w - z))
          (t⁻¹ • ContinuousLinearMap.id ℝ E3) y := ((hasFDerivAt_id y).sub_const z).const_smul t⁻¹
      have hcomp : HasFDerivAt (fun w : E3 ↦ φ z * velBallKernel (t⁻¹ • (w - z))) (φ z •
          ((fderiv ℝ velBallKernel (t⁻¹ • (y - z))).comp (t⁻¹ • ContinuousLinearMap.id ℝ E3))) y :=
        by simpa [Function.comp_def] using
          ((hvb_diff (t⁻¹ • (y - z))).hasFDerivAt.comp y haff).const_mul (φ z)
      exact hcomp.congr_fderiv (by
        ext v; dsimp only [F']; simp only [smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]; ring)
  have hparam := hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas h_bound (hφ_int.const_mul _) h_diff
  rw [show momentumAverage (fun y p ↦ counterexamplePlateauData ε
        (y - t • KineticTransport.relativisticVelocity 1 p) p) =
      fun y ↦ (ε * t⁻¹ ^ 3) * ∫ z : E3, F y z from funext fun y ↦
    momentumAverage_counterexample_eq ht y, (hparam.const_mul (ε * t⁻¹ ^ 3)).fderiv,
    show ∫ z : E3, F' x z = t⁻¹ • ∫ z : E3, φ z • fderiv ℝ velBallKernel (t⁻¹ • (x - z)) from by
      simp_rw [F', mul_smul]; exact integral_smul t⁻¹ _,
    smul_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ε * t⁻¹ ^ 3 * t⁻¹)]; ring

private lemma tendsto_scaled_grad_norm_integral :
    Tendsto (fun n : ℕ ↦ ∫ q : E3, ‖∫ z : E3, radialPlateau 2000 4000 z •
        fderiv ℝ velBallKernel (q - ((n : ℝ) + 4000)⁻¹ • z)‖)
      atTop (𝓝 ((∫ z : E3, radialPlateau 2000 4000 z) *
        ∫ q : E3, ‖fderiv ℝ velBallKernel q‖)) := by
  set φ : E3 → ℝ := radialPlateau 2000 4000; set tn : ℕ → ℝ := fun n ↦ (n : ℝ) + 4000
  have hφ_cd := contDiff_radialPlateau (R₁ := 2000) (R₂ := 4000) (by norm_num) (by norm_num)
  have hφ_int := integrable_radialPlateau (R₁ := 2000) (R₂ := 4000) (by norm_num) (by norm_num)
  have hM_nn : 0 ≤ ∫ z : E3, φ z := integral_nonneg fun z ↦ radialPlateau_nonneg _ _ z
  have htn_ge : ∀ n : ℕ, (4000 : ℝ) ≤ tn n := fun n ↦ by
    dsimp only [tn]; linarith [n.cast_nonneg (α := ℝ)]
  have htn_pos : ∀ n : ℕ, 0 < tn n := fun n ↦ lt_of_lt_of_le (by norm_num) (htn_ge n)
  have htn_inv_lim : Tendsto (fun n : ℕ ↦ (tn n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
  have hfd_zero : ∀ w : E3, 1 ≤ ‖w‖ → fderiv ℝ velBallKernel w = 0 := fun w hw ↦ by
    rw [(hasFDerivAt_velBallKernel w).fderiv,
      velRadialDeriv_eq_zero_of_ge (hr_cut_lt_one.le.trans hw), zero_mul, zero_smul]
  have hpt_cont : ∀ (q : E3) (s : ℝ),
      Continuous (fun z : E3 ↦ φ z • fderiv ℝ velBallKernel (q - s • z)) := fun q s ↦
    hφ_cd.continuous.smul (continuous_velBallKernel_fderiv.comp
      (continuous_const.sub (continuous_id.const_smul s)))
  have hpt_bound : ∀ (q z : E3) (s : ℝ),
      ‖φ z • fderiv ℝ velBallKernel (q - s • z)‖ ≤ (7 * (102 : ℝ) ^ 8) * φ z := fun q z s ↦ by
    rw [norm_smul, Real.norm_of_nonneg (radialPlateau_nonneg _ _ _), mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_fderiv_velBallKernel_le _) (radialPlateau_nonneg _ _ _)
  let G : ℕ → E3 → ℝ := fun n q ↦ ‖∫ z : E3, φ z • fderiv ℝ velBallKernel (q - (tn n)⁻¹ • z)‖
  let bound : E3 → ℝ := (Metric.ball (0 : E3) 3).indicator
    (fun _ ↦ (7 * (102 : ℝ) ^ 8) * ∫ z : E3, φ z)
  have hG_meas : ∀ n : ℕ, AEStronglyMeasurable (G n) volume := fun n ↦
    (MeasureTheory.continuous_of_dominated (fun q ↦ (hpt_cont q _).aestronglyMeasurable)
      (fun q ↦ ae_of_all _ fun z ↦ hpt_bound q z _) (hφ_int.const_mul _)
      (ae_of_all _ fun z ↦ (continuous_velBallKernel_fderiv.comp
        (continuous_id.sub continuous_const)).const_smul (φ z))).norm.aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  have hG_le : ∀ n : ℕ, ∀ᵐ q ∂volume, ‖G n q‖ ≤ bound q := fun n ↦ ae_of_all _ fun q ↦ by
    dsimp only [G, bound]; rw [Real.norm_of_nonneg (norm_nonneg _)]
    by_cases hq : q ∈ Metric.ball (0 : E3) 3
    · rw [Set.indicator_of_mem hq]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono
        ((hφ_int.const_mul _).mono' (hpt_cont q _).norm.aestronglyMeasurable
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_bound q z _))
        (hφ_int.const_mul _) fun z ↦ hpt_bound q z _).trans_eq (integral_const_mul _ _))
    · rw [Set.indicator_of_notMem hq]
      have hq3 : 3 ≤ ‖q‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hq
      rw [show (fun z : E3 ↦ φ z • fderiv ℝ velBallKernel (q - (tn n)⁻¹ • z)) = fun _ ↦ 0 from
        funext fun z ↦ by
          by_cases hz : (4000 : ℝ) ≤ ‖z‖
          · dsimp only [φ]; rw [radialPlateau_eq_zero_of_le (by norm_num) hz, zero_smul]
          · push Not at hz
            have hsz : ‖(tn n)⁻¹ • z‖ < 1 := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (htn_pos n).le),
                inv_mul_lt_iff₀ (htn_pos n), mul_one]; exact hz.trans_le (htn_ge n)
            rw [hfd_zero _ (by linarith [norm_sub_norm_le q ((tn n)⁻¹ • z)]), smul_zero],
        integral_zero, norm_zero]
  have hG_lim : ∀ᵐ q ∂volume,
      Tendsto (fun n : ℕ ↦ G n q) atTop (𝓝 ((∫ z : E3, φ z) * ‖fderiv ℝ velBallKernel q‖)) :=
    ae_of_all _ fun q ↦ by
      have hinner := tendsto_integral_of_dominated_convergence
        (fun z ↦ (7 * (102 : ℝ) ^ 8) * φ z)
        (fun n ↦ (hpt_cont q _).aestronglyMeasurable) (hφ_int.const_mul _)
        (fun n ↦ ae_of_all _ fun z ↦ hpt_bound q z _)
        (ae_of_all _ fun z ↦ (continuous_velBallKernel_fderiv.continuousAt.tendsto.comp
          (by simpa using tendsto_const_nhds.sub (htn_inv_lim.smul_const z))).const_smul (φ z))
      have hval : ‖∫ z : E3, φ z • fderiv ℝ velBallKernel q‖ =
          (∫ z : E3, φ z) * ‖fderiv ℝ velBallKernel q‖ := by
        rw [integral_smul_const, norm_smul, Real.norm_of_nonneg hM_nn]
      simpa [G, hval] using hinner.norm
  simpa [integral_const_mul] using
    tendsto_integral_of_dominated_convergence bound hG_meas hbound_int hG_le hG_lim

/-- Counterexample refuting the literal unit constant `1` in the extra-decay $L^1$ density
gradient bound: for $E = 0$, $c = 1$, every initial-data threshold $\eta > 0$, and every
force-field smallness threshold $\eta_{\mathrm{req}} > 0$, there exist $0 < \eta_0 \le
\min(\eta_{\mathrm{req}}, 3/2)$ with `waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2`, $t \ge 1$, and
smooth compactly supported initial data $f^0 = \mathrm{counterexamplePlateauData}\,\varepsilon$
satisfying `IsSmallInitialData 4 η f₀` for which the literal unit-constant inequality fails
strictly (written both via `charFlow 1 0 0 t` and via $x - t v_1(p)$). -/
theorem not_prop38_literal_unit_constant {η η_req : ℝ} (hη : 0 < η) (hη_req : 0 < η_req) :
    let E : ℝ → E3 → E3 := fun _ _ ↦ 0
    let ε : ℝ := η * (10 : ℝ) ^ (-36 : ℝ)
    let f₀ : E3 → E3 → ℝ := counterexamplePlateauData ε
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ min η_req (3 / 2) ∧ waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2 ∧
      IsDecayingForceField (3 / 2) η₀ E ∧
      IsSmallInitialData 4 η f₀ ∧
      ∃ t : ℝ, 1 ≤ t ∧
        t⁻¹ * ((∫ q : E3 × E3, TauCeti.PDE.japaneseBracket q.2 ^ 3 *
              ‖fderiv ℝ (Function.uncurry f₀) q‖) +
            KineticTransport.invSpeedSq (1 : WithTop ℝ) *
              (∫ q : E3 × E3, TauCeti.PDE.japaneseBracket q.2 ^ 2 * |f₀ q.1 q.2|)) <
          ∫ x : E3, ‖fderiv ℝ (momentumAverage
            (fun y p ↦ f₀ (charFlow 1 E 0 t y p).1 (charFlow 1 E 0 t y p).2)) x‖ ∧
        t⁻¹ * ((∫ q : E3 × E3, TauCeti.PDE.japaneseBracket q.2 ^ 3 *
              ‖fderiv ℝ (Function.uncurry f₀) q‖) +
            KineticTransport.invSpeedSq (1 : WithTop ℝ) *
              (∫ q : E3 × E3, TauCeti.PDE.japaneseBracket q.2 ^ 2 * |f₀ q.1 q.2|)) <
          ∫ x : E3, ‖fderiv ℝ (momentumAverage
            (fun y p ↦ f₀ (y - t • KineticTransport.relativisticVelocity 1 p) p)) x‖ := by
  intro E ε f₀
  have hWC_pos : 0 < waveOpDerivConst (3 / 2) := waveOpDerivConst_pos (by norm_num)
  let η₀ : ℝ := min η_req (min (3 / 2) (1 / (2 * waveOpDerivConst (3 / 2))))
  have hη₀_pos : 0 < η₀ := lt_min hη_req (lt_min (by norm_num) (by positivity))
  have hη₀_cap : η₀ ≤ min η_req (3 / 2) :=
    le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
  have hη₀_small : waveOpDerivConst (3 / 2) * η₀ ≤ 1 / 2 := by
    have hle : η₀ ≤ 1 / (2 * waveOpDerivConst (3 / 2)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc waveOpDerivConst (3 / 2) * η₀
        ≤ waveOpDerivConst (3 / 2) * (1 / (2 * waveOpDerivConst (3 / 2))) :=
          mul_le_mul_of_nonneg_left hle hWC_pos.le
      _ = 1 / 2 := by field_simp [hWC_pos.ne']
  have hε_pos : 0 < ε := mul_pos hη (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨η₀, hη₀_pos, hη₀_cap, hη₀_small, zeroField_isDecayingForceField hη₀_pos.le,
    isSmallInitialData_counterexamplePlateauData hη hε_pos.le le_rfl, ?_⟩
  set φ : E3 → ℝ := radialPlateau 2000 4000
  have hM_pos : 0 < ∫ z : E3, φ z :=
    lt_of_lt_of_le (by positivity) (radialPlateau_mass_ge (by norm_num) (by norm_num))
  have hlim_ge : (175 / 100 : ℝ) * (4 * Real.pi * (100 : ℝ) ^ 5) * ∫ z : E3, φ z ≤
      (∫ z : E3, φ z) * ∫ q : E3, ‖fderiv ℝ velBallKernel q‖ := by
    rw [mul_comm (∫ z : E3, φ z)]
    exact mul_le_mul_of_nonneg_right integral_norm_fderiv_velBallKernel_ge hM_pos.le
  have hlt_lim : (172 / 100 : ℝ) * (4 * Real.pi * (100 : ℝ) ^ 5) * ∫ z : E3, φ z <
      (∫ z : E3, φ z) * ∫ q : E3, ‖fderiv ℝ velBallKernel q‖ :=
    (mul_lt_mul_of_pos_right (by nlinarith [Real.pi_pos]) hM_pos).trans_le hlim_ge
  rcases ((tendsto_order.mp tendsto_scaled_grad_norm_integral).1 _ hlt_lim).exists with ⟨n, hn⟩
  set t : ℝ := (n : ℝ) + 4000
  have ht1 : 1 ≤ t := by dsimp only [t]; linarith [n.cast_nonneg (α := ℝ)]
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hscale : t * ∫ x : E3, ‖fderiv ℝ (momentumAverage
      (fun y p ↦ f₀ (y - t • KineticTransport.relativisticVelocity 1 p) p)) x‖ =
      ε * ∫ q : E3, ‖∫ z : E3, φ z • fderiv ℝ velBallKernel (q - t⁻¹ • z)‖ := by
    let H : E3 → ℝ := fun x ↦ ‖fderiv ℝ (momentumAverage
      (fun y p ↦ f₀ (y - t • KineticTransport.relativisticVelocity 1 p) p)) x‖
    have hcomp := Measure.integral_comp_smul_of_nonneg (μ := volume) H t (hR := ht0.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hcomp
    have hHtq : ∀ q : E3, H (t • q) =
        (ε * t⁻¹ ^ 4) * ‖∫ z : E3, φ z • fderiv ℝ velBallKernel (q - t⁻¹ • z)‖ := fun q ↦ by
      dsimp only [H, f₀]; rw [norm_fderiv_momentumAverage_counterexample hε_pos.le ht0 (t • q)]
      simp_rw [show ∀ z : E3, t⁻¹ • (t • q - z) = q - t⁻¹ • z from fun z ↦ by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]]; rfl
    change t * ∫ x : E3, H x = _
    rw [show ∫ x : E3, H x = t ^ 3 * ∫ q : E3, H (t • q) from by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 ht0.ne'), one_mul]]
    simp_rw [hHtq, integral_const_mul]; field_simp [ht0.ne']
  have hstrict : t⁻¹ * ((∫ q : E3 × E3, TauCeti.PDE.japaneseBracket q.2 ^ 3 *
          ‖fderiv ℝ (Function.uncurry f₀) q‖) +
        KineticTransport.invSpeedSq (1 : WithTop ℝ) *
          (∫ q : E3 × E3, TauCeti.PDE.japaneseBracket q.2 ^ 2 * |f₀ q.1 q.2|)) <
      ∫ x : E3, ‖fderiv ℝ (momentumAverage
        (fun y p ↦ f₀ (y - t • KineticTransport.relativisticVelocity 1 p) p)) x‖ := by
    refine (inv_mul_lt_iff₀ ht0).mpr ?_; rw [hscale]
    have h1 : (170 / 100 : ℝ) * (4 * Real.pi * (100 : ℝ) ^ 5 * ε * ∫ z : E3, φ z) <
        (172 / 100 : ℝ) * (4 * Real.pi * (100 : ℝ) ^ 5 * ε * ∫ z : E3, φ z) := by
      have : 0 < 4 * Real.pi * (100 : ℝ) ^ 5 * ε * ∫ z : E3, φ z := by positivity
      linarith
    exact (prop38_rhs_upper hε_pos).trans_lt (h1.trans
      ((mul_lt_mul_of_pos_left hn hε_pos).trans_eq' (by ring)))
  have hflow_eq : (fun y p : E3 ↦ f₀ (charFlow 1 E 0 t y p).1 (charFlow 1 E 0 t y p).2) =
      fun y p : E3 ↦ f₀ (y - t • KineticTransport.relativisticVelocity 1 p) p := by
    ext y p; dsimp only [E]; rw [charFlow_zeroField, zero_sub, neg_smul, ← sub_eq_add_neg]
  exact ⟨t, ht1, hflow_eq ▸ hstrict, hstrict⟩

end Prop38Counterexample

end Papers.arxiv_2509_08072

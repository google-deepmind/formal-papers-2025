module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamad Al Sayed Ali, Stéphane Balac,
   Germain Bourcier, Gabriel Caloz, Monique Dauge, Arnaud Fernandez, Olivier Llopis, Fabrice
   Mahé, "Numerical simulation of Lugiato-Lefever equation for Kerr combs generation in
   Fabry-Perot resonators", arXiv:2502.02136 (v2), https://arxiv.org/abs/2502.02136v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02136.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Steady-State Reformulations, Flat Solutions, and Root Classification

This module formalizes the steady-state reformulations, flat-solution bijection, cubic
multiplicity classification in the $(\alpha, F^2)$ parameter plane, linearized steady-state
uniqueness, and Section 4.2 three-root parameter verification for the Fabry-Perot
Lugiato-Lefever equation (FP-LLE).

## Main declarations

- `IsSteadyStateLLE.to_rs_lle`, `IsSteadyStateLLE.to_rs_lle_fp`: equivalence between steady-state
  FP-LLE solutions and ring-shaped LLE (`σ = 0`) solutions with shifted detuning
  $\alpha - \frac{\sigma}{\pi}\|\psi\|^2$.
- `integral_re_sq_add_im_sq`, `isSteadyStateLLE_iff_real`: equivalence between the complex
  steady-state FP-LLE and the coupled real-valued system for $(\mathrm{Re}\,\psi,
  \mathrm{Im}\,\psi)$.
- `isSteadyStateLLE_const_iff`, `flat_solution_bijection`, `flatSolutionEquivIntensity`:
  characterization of spatially constant ("flat") steady-state solutions and bijection with
  positive roots of `flatCubicMap α σ ρ = F ^ 2`.
- `hasDerivAt_flatCubicMap`, `flatCubicMap_ncard_eq_one_of_sq_le_three`,
  `flatCubicMap_ncard_eq_one_of_lt_neg_sqrt_three`, `flatExtremaAbscissa`,
  `flatCubicMap_three_roots_of_between`, `flatCubicMap_two_roots_of_eq_extrema`,
  `flatCubicMap_one_root_of_outside_extrema`: complete positive root-count classification of the
  flat-solution cubic in the $(\alpha, F^2)$ plane.
- `linearized_steady_state_unique`: uniqueness of the flat steady-state solution for the
  linearized steady-state LLE operator.
- `section4_three_flat_solutions_at_alpha_six`: existence of three distinct flat steady-state
  solutions at $\alpha = 6$, $F = 1.6$, $\sigma = 1$.

## Source correspondence

- `article_1.tex` (`arXiv:2502.02136v2`), Section 2.2
  (Remark `rem:1853`, Equations `\eqref{eq:mods2}`), Section 2.3 (`\ref{sec:flat}`, Equations
  `\eqref{eq:LLEf}`, `\eqref{eq:1518}`, `\eqref{eq:1520}`, `\eqref{eq:1638}`, `\eqref{eq:1536}`,
  `\eqref{eq:1556}`), and Section 4.2.
-/

public section

namespace Papers.arxiv_2502_02136

open Complex Real intervalIntegral MeasureTheory Set

/-! ### 1. Detuning Shift Equivalence (`rem:1853`) -/

/-- The spatial FP-LLE operator with parameters `(β, α, σ, F)` coincides pointwise with the
ring-shaped LLE operator (`σ = 0`) at shifted detuning `α - (σ / π) * ‖ψ‖²`. -/
lemma lleSpatialOperator_eq_rs (β α σ F : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) :
    lleSpatialOperator β α σ F ψ θ =
      lleSpatialOperator β (α - σ / Real.pi * energyNormSq ψ) 0 F ψ θ := by
  simp only [lleSpatialOperator_def, zero_div, zero_mul, Complex.ofReal_zero, add_zero,
    Complex.ofReal_sub]
  ring

/-- Any steady-state solution `ψ` to the generalized LLE with parameters `(β, α, σ, F)` is also a
steady-state solution to the ring-shaped LLE (`σ = 0`) with shifted detuning
`α - (σ / π) * ‖ψ‖²`. -/
theorem IsSteadyStateLLE.to_rs_lle {β α σ F : ℝ} {ψ : ℝ → ℂ}
    (h : IsSteadyStateLLE β α σ F ψ) :
    IsSteadyStateLLE β (α - σ / Real.pi * energyNormSq ψ) 0 F ψ :=
  ⟨h.1, h.2.1, fun θ ↦ (lleSpatialOperator_eq_rs β α σ F ψ θ).symm.trans (h.2.2 θ)⟩

/-- Specialization of `IsSteadyStateLLE.to_rs_lle` to the Fabry-Perot resonator (`σ = 1`): every
steady-state FP-LLE solution `ψ` solves the ring-shaped LLE (`σ = 0`) with detuning
`α - (1 / π) * ‖ψ‖²`. -/
theorem IsSteadyStateLLE.to_rs_lle_fp {β α F : ℝ} {ψ : ℝ → ℂ}
    (h : IsSteadyStateLLE β α 1 F ψ) :
    IsSteadyStateLLE β (α - 1 / Real.pi * energyNormSq ψ) 0 F ψ :=
  h.to_rs_lle

/-- A function `ψ : ℝ → ℂ` solves the steady-state FP-LLE with parameters `(β, α, σ, F)` if and
only if it solves the ring-shaped steady-state LLE (`σ = 0`) with shifted detuning
`α - (σ / π) * ‖ψ‖²`. -/
theorem isSteadyStateLLE_iff_rs_lle (β α σ F : ℝ) (ψ : ℝ → ℂ) :
    IsSteadyStateLLE β α σ F ψ ↔
      IsSteadyStateLLE β (α - σ / Real.pi * energyNormSq ψ) 0 F ψ :=
  ⟨IsSteadyStateLLE.to_rs_lle, fun h ↦
    ⟨h.1, h.2.1, fun θ ↦ (lleSpatialOperator_eq_rs β α σ F ψ θ).trans (h.2.2 θ)⟩⟩

/-! ### 2. Coupled Real-Valued Steady-State System (`\eqref{eq:mods2}`) -/

/-- The integral functional $\mathcal{I}(u_1, u_2) = \int_{-\pi}^{\pi} (u_1^2 + u_2^2)\,d\zeta$
for $u_1 = \mathrm{Re}\,\psi$ and $u_2 = \mathrm{Im}\,\psi$ equals `energyNormSq ψ`. -/
theorem integral_re_sq_add_im_sq (ψ : ℝ → ℂ) :
    (∫ ζ in (-Real.pi)..Real.pi, ((ψ ζ).re ^ 2 + (ψ ζ).im ^ 2)) = energyNormSq ψ := by
  rw [energyNormSq_def]
  refine intervalIntegral.integral_congr fun ζ _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma periodic_complex_iff_re_im (ψ : ℝ → ℂ) (T : ℝ) :
    Function.Periodic ψ T ↔
      Function.Periodic (fun θ ↦ (ψ θ).re) T ∧ Function.Periodic (fun θ ↦ (ψ θ).im) T :=
  ⟨fun h ↦ ⟨fun x ↦ congrArg Complex.re (h x), fun x ↦ congrArg Complex.im (h x)⟩,
    fun ⟨hre, him⟩ x ↦ Complex.ext (hre x) (him x)⟩

private lemma contDiff_two_complex_iff_re_im (ψ : ℝ → ℂ) :
    ContDiff ℝ 2 ψ ↔
      ContDiff ℝ 2 (fun θ ↦ (ψ θ).re) ∧ ContDiff ℝ 2 (fun θ ↦ (ψ θ).im) := by
  refine ⟨fun h ↦ ⟨Complex.reCLM.contDiff.comp h, Complex.imCLM.contDiff.comp h⟩, ?_⟩
  rintro ⟨hre, him⟩
  have hfun : ψ = fun θ ↦ ((ψ θ).re : ℂ) + Complex.I * ((ψ θ).im : ℂ) := by
    ext θ; rw [mul_comm Complex.I]; exact (Complex.re_add_im (ψ θ)).symm
  rw [hfun]
  exact (Complex.ofRealCLM.contDiff.comp hre).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp him))

private lemma deriv_deriv_re_eq {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) (θ : ℝ) :
    deriv (deriv (fun x ↦ (ψ x).re)) θ = (deriv (deriv ψ) θ).re := by
  have hd1 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hc1 : ContDiff ℝ 1 (deriv ψ) := (contDiff_succ_iff_deriv.mp hψ).2.2
  have hd2 : Differentiable ℝ (deriv ψ) := hc1.differentiable (by norm_num)
  have hfn : deriv (fun x ↦ (ψ x).re) = fun x ↦ (deriv ψ x).re := funext fun x ↦
    (Complex.reCLM.hasFDerivAt.comp x (hd1 x).hasFDerivAt).hasDerivAt.deriv
  rw [hfn]
  exact (Complex.reCLM.hasFDerivAt.comp θ (hd2 θ).hasFDerivAt).hasDerivAt.deriv

private lemma deriv_deriv_im_eq {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) (θ : ℝ) :
    deriv (deriv (fun x ↦ (ψ x).im)) θ = (deriv (deriv ψ) θ).im := by
  have hd1 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hc1 : ContDiff ℝ 1 (deriv ψ) := (contDiff_succ_iff_deriv.mp hψ).2.2
  have hd2 : Differentiable ℝ (deriv ψ) := hc1.differentiable (by norm_num)
  have hfn : deriv (fun x ↦ (ψ x).im) = fun x ↦ (deriv ψ x).im := funext fun x ↦
    (Complex.imCLM.hasFDerivAt.comp x (hd1 x).hasFDerivAt).hasDerivAt.deriv
  rw [hfn]
  exact (Complex.imCLM.hasFDerivAt.comp θ (hd2 θ).hasFDerivAt).hasDerivAt.deriv

private lemma lleSpatialOperator_re_im (β α σ F : ℝ) (ψ : ℝ → ℂ) (θ : ℝ) :
    (lleSpatialOperator β α σ F ψ θ).re =
      -(-(β / 2) * (deriv (deriv ψ) θ).im + (ψ θ).re - α * (ψ θ).im +
        (ψ θ).im * ((ψ θ).re ^ 2 + (ψ θ).im ^ 2 + (σ / Real.pi) * energyNormSq ψ) - F) ∧
    (lleSpatialOperator β α σ F ψ θ).im =
      -(β / 2) * (deriv (deriv ψ) θ).re - α * (ψ θ).re - (ψ θ).im +
        (ψ θ).re * ((ψ θ).re ^ 2 + (ψ θ).im ^ 2 + (σ / Real.pi) * energyNormSq ψ) := by
  have hnorm : ‖ψ θ‖ ^ 2 = (ψ θ).re ^ 2 + (ψ θ).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [lleSpatialOperator_def, hnorm, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.neg_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
    Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im]
  constructor <;> ring

/-- Equivalence between the complex steady-state FP-LLE (`IsSteadyStateLLE`) and the coupled
real-valued steady-state system (`IsSteadyStateRealLLE`) for
$u_1 = \mathrm{Re}\,\psi$ and $u_2 = \mathrm{Im}\,\psi$. -/
theorem isSteadyStateLLE_iff_real (β α σ F : ℝ) (ψ : ℝ → ℂ) :
    IsSteadyStateLLE β α σ F ψ ↔
      IsSteadyStateRealLLE β α σ F (fun θ ↦ (ψ θ).re) (fun θ ↦ (ψ θ).im) := by
  rw [isSteadyStateLLE_iff, isSteadyStateRealLLE_iff, periodic_complex_iff_re_im,
    contDiff_two_complex_iff_re_im]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hp1, hp2⟩, ⟨hc1, hc2⟩, heq⟩
    have hc : ContDiff ℝ 2 ψ := (contDiff_two_complex_iff_re_im ψ).mpr ⟨hc1, hc2⟩
    refine ⟨hp1, hp2, hc1, hc2, ?_, ?_⟩ <;> intro θ
    · rw [integral_re_sq_add_im_sq, deriv_deriv_re_eq hc]
      have h0 := congrArg Complex.im (heq θ)
      rwa [(lleSpatialOperator_re_im β α σ F ψ θ).2, Complex.zero_im] at h0
    · rw [integral_re_sq_add_im_sq, deriv_deriv_im_eq hc]
      have h0 := congrArg Complex.re (heq θ)
      rwa [(lleSpatialOperator_re_im β α σ F ψ θ).1, Complex.zero_re, neg_eq_zero] at h0
  · rintro ⟨hp1, hp2, hc1, hc2, heq1, heq2⟩
    have hc : ContDiff ℝ 2 ψ := (contDiff_two_complex_iff_re_im ψ).mpr ⟨hc1, hc2⟩
    refine ⟨⟨hp1, hp2⟩, ⟨hc1, hc2⟩, fun θ ↦ Complex.ext ?_ ?_⟩
    · rw [(lleSpatialOperator_re_im β α σ F ψ θ).1, Complex.zero_re, neg_eq_zero]
      have h2 := heq2 θ
      rwa [integral_re_sq_add_im_sq, deriv_deriv_im_eq hc] at h2
    · rw [(lleSpatialOperator_re_im β α σ F ψ θ).2, Complex.zero_im]
      have h1 := heq1 θ
      rwa [integral_re_sq_add_im_sq, deriv_deriv_re_eq hc] at h1

/-! ### 3. Flat Solutions and Intensity Bijection (`\ref{sec:flat}`) -/

private lemma energyNormSq_const (c : ℂ) :
    energyNormSq (fun _ : ℝ ↦ c) = 2 * Real.pi * ‖c‖ ^ 2 := by
  simp only [energyNormSq_def, intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul,
    smul_eq_mul]

/-- A spatially constant function $\theta \mapsto \psi_\bullet$ solves the steady-state FP-LLE if
and only if $(1 + i\alpha)\psi_\bullet - i\psi_\bullet |\psi_\bullet|^2 (1 + 2\sigma) = F$,
independently of the dispersion parameter $\beta$. -/
theorem isSteadyStateLLE_const_iff (β α σ F : ℝ) (ψ_bullet : ℂ) :
    IsSteadyStateLLE β α σ F (fun _ ↦ ψ_bullet) ↔
      ((1 : ℂ) + Complex.I * (α : ℂ)) * ψ_bullet -
        Complex.I * ψ_bullet * (((‖ψ_bullet‖ ^ 2 : ℝ) : ℂ) * (1 + 2 * (σ : ℂ))) = (F : ℂ) := by
  rw [isSteadyStateLLE_iff]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨fun ⟨_, _, heq⟩ ↦ ?_, fun halg ↦ ⟨fun _ ↦ rfl, contDiff_const, fun θ ↦ ?_⟩⟩
  · have h0 := heq 0
    simp only [lleSpatialOperator_def, deriv_const', mul_zero, zero_sub,
      energyNormSq_const] at h0
    push_cast at h0 ⊢
    have h1 : (σ : ℂ) / (Real.pi : ℂ) * (2 * (Real.pi : ℂ) * ((‖ψ_bullet‖ : ℂ) ^ 2)) =
        2 * (σ : ℂ) * ((‖ψ_bullet‖ : ℂ) ^ 2) := by field_simp [hpi]
    rw [h1] at h0
    linear_combination -h0
  · simp only [lleSpatialOperator_def, deriv_const', mul_zero, zero_sub, energyNormSq_const]
    push_cast at halg ⊢
    have h1 : (σ : ℂ) / (Real.pi : ℂ) * (2 * (Real.pi : ℂ) * ((‖ψ_bullet‖ : ℂ) ^ 2)) =
        2 * (σ : ℂ) * ((‖ψ_bullet‖ : ℂ) ^ 2) := by field_simp [hpi]
    rw [h1]
    linear_combination -halg

/-- Flat steady-state solutions do not depend on the dispersion parameter $\beta$. -/
theorem isSteadyStateLLE_const_beta_iff (β β' α σ F : ℝ) (ψ_bullet : ℂ) :
    IsSteadyStateLLE β α σ F (fun _ ↦ ψ_bullet) ↔
      IsSteadyStateLLE β' α σ F (fun _ ↦ ψ_bullet) := by
  rw [isSteadyStateLLE_const_iff, isSteadyStateLLE_const_iff]

private def flatFactor (α σ ρ : ℝ) : ℂ :=
  (1 : ℂ) + Complex.I * ((α - (1 + 2 * σ) * ρ : ℝ) : ℂ)

private lemma flatFactor_ne_zero (α σ ρ : ℝ) : flatFactor α σ ρ ≠ 0 := by
  intro h; have hre := congrArg Complex.re h; simp [flatFactor] at hre

private lemma flatFactor_norm_sq (α σ ρ : ℝ) :
    ‖flatFactor α σ ρ‖ ^ 2 = 1 + (α - (1 + 2 * σ) * ρ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [flatFactor, sq]

private lemma flatFactor_mul_eq (α σ : ℝ) (ψ_bullet : ℂ) :
    flatFactor α σ (‖ψ_bullet‖ ^ 2) * ψ_bullet =
      ((1 : ℂ) + Complex.I * (α : ℂ)) * ψ_bullet -
        Complex.I * ψ_bullet * (((‖ψ_bullet‖ ^ 2 : ℝ) : ℂ) * (1 + 2 * (σ : ℂ))) := by
  simp only [flatFactor, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- Every positive root $\rho$ of `flatCubicMap α σ ρ = F ^ 2` yields a flat steady-state
solution `flatSolutionOfIntensity α σ F ρ` with squared modulus $\rho$. -/
theorem flatSolutionOfIntensity_spec (β α σ F ρ : ℝ) (hρ : 0 < ρ)
    (hroot : flatCubicMap α σ ρ = F ^ 2) :
    0 < ‖flatSolutionOfIntensity α σ F ρ‖ ^ 2 ∧
      ‖flatSolutionOfIntensity α σ F ρ‖ ^ 2 = ρ ∧
      IsSteadyStateLLE β α σ F (fun _ ↦ flatSolutionOfIntensity α σ F ρ) := by
  have hz : flatFactor α σ ρ ≠ 0 := flatFactor_ne_zero α σ ρ
  have hnorm : ‖flatSolutionOfIntensity α σ F ρ‖ ^ 2 = ρ := by
    rw [flatSolutionOfIntensity_def]
    change ‖(F : ℂ) / flatFactor α σ ρ‖ ^ 2 = ρ
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, flatFactor_norm_sq]
    have hpos : 0 < 1 + (α - (1 + 2 * σ) * ρ) ^ 2 := by positivity
    rw [div_eq_iff hpos.ne']
    linarith [flatCubicMap_def α σ ρ]
  refine ⟨hnorm.symm ▸ hρ, hnorm, (isSteadyStateLLE_const_iff β α σ F _).mpr ?_⟩
  rw [← flatFactor_mul_eq, hnorm, flatSolutionOfIntensity_def]
  change flatFactor α σ ρ * ((F : ℂ) / flatFactor α σ ρ) = (F : ℂ)
  exact mul_div_cancel₀ _ hz

/-- Bijection between flat steady-state solutions $\psi_\bullet$ with $F > 0$ and positive roots
$\rho_\bullet = |\psi_\bullet|^2$ of `flatCubicMap α σ ρ = F ^ 2`. -/
theorem flat_solution_bijection (β α σ F : ℝ) (hF : 0 < F) (ψ_bullet : ℂ) :
    IsSteadyStateLLE β α σ F (fun _ ↦ ψ_bullet) ↔
      0 < ‖ψ_bullet‖ ^ 2 ∧ flatCubicMap α σ (‖ψ_bullet‖ ^ 2) = F ^ 2 ∧
        ψ_bullet = flatSolutionOfIntensity α σ F (‖ψ_bullet‖ ^ 2) := by
  rw [isSteadyStateLLE_const_iff, ← flatFactor_mul_eq]
  refine ⟨fun h ↦ ?_, fun ⟨_, _, hψ⟩ ↦ ?_⟩
  · have hnorm : flatCubicMap α σ (‖ψ_bullet‖ ^ 2) = F ^ 2 := by
      rw [flatCubicMap_def, ← flatFactor_norm_sq, ← mul_pow, ← norm_mul, h,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hpos : 0 < ‖ψ_bullet‖ ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : ‖ψ_bullet‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      rw [h0, flatCubicMap_zero] at hnorm
      linarith [sq_pos_of_pos hF]
    refine ⟨hpos, hnorm, ?_⟩
    rw [flatSolutionOfIntensity_def]
    change ψ_bullet = (F : ℂ) / flatFactor α σ (‖ψ_bullet‖ ^ 2)
    exact eq_div_of_mul_eq (flatFactor_ne_zero α σ _) (by rw [mul_comm, h])
  · have hψ' : ψ_bullet = (F : ℂ) / flatFactor α σ (‖ψ_bullet‖ ^ 2) := by
      rw [flatSolutionOfIntensity_def] at hψ
      exact hψ
    have hgoal : flatFactor α σ (‖ψ_bullet‖ ^ 2) * ψ_bullet =
        flatFactor α σ (‖ψ_bullet‖ ^ 2) * ((F : ℂ) / flatFactor α σ (‖ψ_bullet‖ ^ 2)) :=
      congrArg (flatFactor α σ (‖ψ_bullet‖ ^ 2) * ·) hψ'
    exact hgoal.trans (mul_div_cancel₀ _ (flatFactor_ne_zero α σ _))

/-- Explicit equivalence between flat steady-state solutions and positive roots of
`flatCubicMap α σ ρ = F ^ 2` when $F > 0$. -/
@[expose] noncomputable def flatSolutionEquivIntensity (β α σ F : ℝ) (hF : 0 < F) :
    {ψ_bullet : ℂ // IsSteadyStateLLE β α σ F (fun _ ↦ ψ_bullet)} ≃
      {ρ : ℝ // 0 < ρ ∧ flatCubicMap α σ ρ = F ^ 2} where
  toFun ψ := ⟨‖ψ.1‖ ^ 2, by
    have h := (flat_solution_bijection β α σ F hF ψ.1).mp ψ.2
    exact ⟨h.1, h.2.1⟩⟩
  invFun ρ := ⟨flatSolutionOfIntensity α σ F ρ.1,
    (flatSolutionOfIntensity_spec β α σ F ρ.1 ρ.2.1 ρ.2.2).2.2⟩
  left_inv ψ := by
    ext; exact (((flat_solution_bijection β α σ F hF ψ.1).mp ψ.2).2.2).symm
  right_inv ρ := by
    ext; exact (flatSolutionOfIntensity_spec β α σ F ρ.1 ρ.2.1 ρ.2.2).2.1

/-! ### 4. Cubic Root-Count Classification in the $(\alpha, F^2)$ Plane
(`\eqref{eq:1536}`, `\eqref{eq:1556}`) -/

/-- Derivative of the flat-solution cubic mapping
$G_\alpha(\rho) = (1 + (\alpha - (1 + 2\sigma)\rho)^2)\rho$. -/
theorem hasDerivAt_flatCubicMap (α σ ρ : ℝ) :
    HasDerivAt (flatCubicMap α σ)
      (3 * (1 + 2 * σ) ^ 2 * ρ ^ 2 - 4 * α * (1 + 2 * σ) * ρ + (1 + α ^ 2)) ρ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + (α - (1 + 2 * σ) * x) ^ 2)
      (2 * (α - (1 + 2 * σ) * ρ) * (-(1 + 2 * σ))) ρ := by
    have ha : HasDerivAt (fun x : ℝ ↦ α - (1 + 2 * σ) * x) (-(1 + 2 * σ)) ρ := by
      simpa using ((hasDerivAt_id ρ).const_mul (1 + 2 * σ)).const_sub α
    simpa [pow_two] using (ha.pow 2).const_add 1
  exact (h1.mul (hasDerivAt_id ρ)).congr_deriv (by simp; ring)

/-- Differentiability of `flatCubicMap α σ`. -/
lemma differentiable_flatCubicMap (α σ : ℝ) : Differentiable ℝ (flatCubicMap α σ) :=
  fun ρ ↦ (hasDerivAt_flatCubicMap α σ ρ).differentiableAt

/-- Continuity of `flatCubicMap α σ`. -/
lemma continuous_flatCubicMap (α σ : ℝ) : Continuous (flatCubicMap α σ) :=
  (differentiable_flatCubicMap α σ).continuous

private lemma flatCubicMap_ge_of_nonneg (α σ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    R ≤ flatCubicMap α σ R := by
  rw [flatCubicMap_def]
  have h1 : 1 ≤ 1 + (α - (1 + 2 * σ) * R) ^ 2 := by
    linarith [sq_nonneg (α - (1 + 2 * σ) * R)]
  nlinarith

private lemma flatCubicMap_large_gt (α σ F : ℝ) :
    F ^ 2 < flatCubicMap α σ (F ^ 2 + 1) := by
  have h0 : (0 : ℝ) ≤ F ^ 2 + 1 := by positivity
  linarith [flatCubicMap_ge_of_nonneg α σ h0]

private lemma exists_pos_root_of_le_val {α σ y R : ℝ} (hR : 0 < R) (hy0 : 0 < y)
    (hyR : y ≤ flatCubicMap α σ R) :
    ∃ ρ ∈ Ioc 0 R, flatCubicMap α σ ρ = y := by
  have hyIcc : y ∈ Icc (flatCubicMap α σ 0) (flatCubicMap α σ R) := by
    rw [flatCubicMap_zero]; exact ⟨hy0.le, hyR⟩
  obtain ⟨ρ, hρmem, hρeq⟩ :=
    intermediate_value_Icc hR.le (continuous_flatCubicMap α σ).continuousOn hyIcc
  have hρpos : 0 < ρ := by
    rcases eq_or_lt_of_le hρmem.1 with rfl | hlt
    · rw [flatCubicMap_zero] at hρeq; linarith
    · exact hlt
  exact ⟨ρ, ⟨hρpos, hρmem.2⟩, hρeq⟩

/-- When $1 + 2\sigma > 0$ and $\alpha^2 \le 3$, the cubic mapping $G_\alpha$ is strictly
increasing on all of $\mathbb{R}$. -/
theorem flatCubicMap_strictMono_of_sq_le_three {α σ : ℝ} (hσ : 0 < 1 + 2 * σ)
    (hα : α ^ 2 ≤ 3) :
    StrictMono (flatCubicMap α σ) := by
  set ρ₀ : ℝ := 2 * α / (3 * (1 + 2 * σ))
  have hderiv_pos : ∀ x : ℝ, x ≠ ρ₀ → 0 < deriv (flatCubicMap α σ) x := by
    intro x hx
    rw [(hasDerivAt_flatCubicMap α σ x).deriv]
    have hne : 3 * (1 + 2 * σ) * x - 2 * α ≠ 0 := by
      intro heq; apply hx; rw [eq_div_iff (by positivity)]; linarith
    have hsq : 0 < (3 * (1 + 2 * σ) * x - 2 * α) ^ 2 := sq_pos_of_ne_zero hne
    have hdecomp : 3 * (1 + 2 * σ) ^ 2 * x ^ 2 - 4 * α * (1 + 2 * σ) * x + (1 + α ^ 2) =
        (1 / 3) * (3 * (1 + 2 * σ) * x - 2 * α) ^ 2 + (3 - α ^ 2) / 3 := by ring
    rw [hdecomp]; linarith
  have hleft : StrictMonoOn (flatCubicMap α σ) (Iic ρ₀) :=
    strictMonoOn_of_deriv_pos (convex_Iic ρ₀) (continuous_flatCubicMap α σ).continuousOn fun x hx ↦
      hderiv_pos x (by rw [interior_Iic] at hx; exact hx.ne)
  have hright : StrictMonoOn (flatCubicMap α σ) (Ici ρ₀) :=
    strictMonoOn_of_deriv_pos (convex_Ici ρ₀) (continuous_flatCubicMap α σ).continuousOn fun x hx ↦
      hderiv_pos x (by rw [interior_Ici] at hx; exact hx.ne')
  intro x y hxy
  rcases le_total y ρ₀ with hy | hy
  · exact hleft (hxy.le.trans hy) hy hxy
  · rcases le_total ρ₀ x with hx | hx
    · exact hright hx (hx.trans hxy.le) hxy
    · rcases eq_or_lt_of_le hx with rfl | hxlt
      · exact hright le_rfl hy hxy
      · rcases eq_or_lt_of_le hy with rfl | hylt
        · exact hleft hxlt.le le_rfl hxlt
        · exact (hleft hxlt.le le_rfl hxlt).trans (hright le_rfl hy hylt)

/-- When $1 + 2\sigma > 0$, $F > 0$, and $\alpha^2 \le 3$, the equation `flatCubicMap α σ ρ = F ^ 2`
has a unique positive solution. -/
theorem flatCubicMap_ncard_eq_one_of_sq_le_three {α σ F : ℝ} (hσ : 0 < 1 + 2 * σ)
    (hF : 0 < F) (hα : α ^ 2 ≤ 3) :
    {ρ : ℝ | 0 < ρ ∧ flatCubicMap α σ ρ = F ^ 2}.ncard = 1 := by
  obtain ⟨ρ₀, hρ₀mem, hρ₀eq⟩ := exists_pos_root_of_le_val (by positivity : (0 : ℝ) < F ^ 2 + 1)
    (sq_pos_of_pos hF) (flatCubicMap_large_gt α σ F).le
  have hmono := flatCubicMap_strictMono_of_sq_le_three hσ hα
  have hset : {ρ : ℝ | 0 < ρ ∧ flatCubicMap α σ ρ = F ^ 2} = {ρ₀} := by
    ext ρ; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨_, hρ⟩ ↦ hmono.injective (hρ.trans hρ₀eq.symm), fun h ↦ h ▸ ⟨hρ₀mem.1, hρ₀eq⟩⟩
  rw [hset, Set.ncard_singleton]

/-- When $1 + 2\sigma > 0$ and $\alpha < -\sqrt{3}$, the cubic mapping $G_\alpha$ is strictly
increasing on $[0, \infty)$. -/
theorem flatCubicMap_strictMonoOn_nonneg_of_lt_neg_sqrt_three {α σ : ℝ} (hσ : 0 < 1 + 2 * σ)
    (hα : α < -Real.sqrt 3) :
    StrictMonoOn (flatCubicMap α σ) (Ici 0) := by
  have hαneg : α < 0 := by linarith [Real.sqrt_nonneg 3]
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_flatCubicMap α σ).continuousOn
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_flatCubicMap α σ x).deriv]
  have h1 : 0 ≤ 3 * (1 + 2 * σ) ^ 2 * x ^ 2 := by positivity
  have h2 : 0 ≤ -4 * α * (1 + 2 * σ) * x :=
    mul_nonneg (mul_nonneg (by linarith) hσ.le) hx.le
  have h3 : 0 < 1 + α ^ 2 := by positivity
  linarith

/-- When $1 + 2\sigma > 0$, $F > 0$, and $\alpha < -\sqrt{3}$, the equation
`flatCubicMap α σ ρ = F ^ 2` has a unique positive solution. -/
theorem flatCubicMap_ncard_eq_one_of_lt_neg_sqrt_three {α σ F : ℝ} (hσ : 0 < 1 + 2 * σ)
    (hF : 0 < F) (hα : α < -Real.sqrt 3) :
    {ρ : ℝ | 0 < ρ ∧ flatCubicMap α σ ρ = F ^ 2}.ncard = 1 := by
  obtain ⟨ρ₀, hρ₀mem, hρ₀eq⟩ := exists_pos_root_of_le_val (by positivity : (0 : ℝ) < F ^ 2 + 1)
    (sq_pos_of_pos hF) (flatCubicMap_large_gt α σ F).le
  have hmono := flatCubicMap_strictMonoOn_nonneg_of_lt_neg_sqrt_three hσ hα
  have hset : {ρ : ℝ | 0 < ρ ∧ flatCubicMap α σ ρ = F ^ 2} = {ρ₀} := by
    ext ρ; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨hρpos, hρ⟩ ↦ hmono.injOn hρpos.le hρ₀mem.1.le (hρ.trans hρ₀eq.symm),
      fun h ↦ h ▸ ⟨hρ₀mem.1, hρ₀eq⟩⟩
  rw [hset, Set.ncard_singleton]

/-- The local extrema abscissas $\rho_\pm = \frac{2\alpha \pm \sqrt{\alpha^2 - 3}}{3(1 + 2\sigma)}$
(`s = 1` for $\rho_+$, `s = -1` for $\rho_-$) of $G_\alpha$ when $\alpha^2 > 3$. -/
@[expose] noncomputable def flatExtremaAbscissa (α σ s : ℝ) : ℝ :=
  (2 * α + s * Real.sqrt (α ^ 2 - 3)) / (3 * (1 + 2 * σ))

lemma flatExtremaAbscissa_def (α σ s : ℝ) :
    flatExtremaAbscissa α σ s = (2 * α + s * Real.sqrt (α ^ 2 - 3)) / (3 * (1 + 2 * σ)) := rfl

private lemma three_lt_sq_of_sqrt_three_lt {α : ℝ} (hα : Real.sqrt 3 < α) : 3 < α ^ 2 := by
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- For $1 + 2\sigma > 0$ and $\alpha > \sqrt{3}$, the two local extrema abscissas satisfy
$0 < \rho_- < \rho_+$. -/
theorem flatExtremaAbscissa_pos_and_lt {α σ : ℝ} (hσ : 0 < 1 + 2 * σ)
    (hα : Real.sqrt 3 < α) :
    0 < flatExtremaAbscissa α σ (-1) ∧
      flatExtremaAbscissa α σ (-1) < flatExtremaAbscissa α σ 1 := by
  have h3 : 3 < α ^ 2 := three_lt_sq_of_sqrt_three_lt hα
  have hαpos : 0 < α := (Real.sqrt_nonneg 3).trans_lt hα
  have hd_pos : 0 < Real.sqrt (α ^ 2 - 3) := Real.sqrt_pos.mpr (by linarith)
  have hd_sq : Real.sqrt (α ^ 2 - 3) ^ 2 = α ^ 2 - 3 := Real.sq_sqrt (by linarith)
  have hnum_pos : 0 < 2 * α - Real.sqrt (α ^ 2 - 3) := by nlinarith
  have hden_pos : 0 < 3 * (1 + 2 * σ) := by positivity
  simp only [flatExtremaAbscissa_def]
  refine ⟨div_pos (by linarith) hden_pos, div_lt_div_of_pos_right (by linarith) hden_pos⟩

/-- Closed-form value of $G_\alpha(\rho_+)$ when $\alpha > \sqrt{3}$ and $1 + 2\sigma \ne 0$. -/
theorem flatCubicMap_extrema_plus {α σ : ℝ} (hσ : 1 + 2 * σ ≠ 0) :
    flatCubicMap α σ (flatExtremaAbscissa α σ 1) =
      (2 * α + Real.sqrt (α ^ 2 - 3)) / (27 * (1 + 2 * σ)) *
        (9 + (α - Real.sqrt (α ^ 2 - 3)) ^ 2) := by
  simp only [flatCubicMap_def, flatExtremaAbscissa_def]; field_simp [hσ]; ring

/-- Closed-form value of $G_\alpha(\rho_-)$ when $\alpha > \sqrt{3}$ and $1 + 2\sigma \ne 0$. -/
theorem flatCubicMap_extrema_minus {α σ : ℝ} (hσ : 1 + 2 * σ ≠ 0) :
    flatCubicMap α σ (flatExtremaAbscissa α σ (-1)) =
      (2 * α - Real.sqrt (α ^ 2 - 3)) / (27 * (1 + 2 * σ)) *
        (9 + (α + Real.sqrt (α ^ 2 - 3)) ^ 2) := by
  simp only [flatCubicMap_def, flatExtremaAbscissa_def]; field_simp [hσ]; ring

/-- For $1 + 2\sigma > 0$ and $\alpha > \sqrt{3}$, the critical values satisfy
$0 < G_\alpha(\rho_+) < G_\alpha(\rho_-)$. -/
theorem flatCubicMap_extrema_pos_and_lt {α σ : ℝ} (hσ : 0 < 1 + 2 * σ)
    (hα : Real.sqrt 3 < α) :
    0 < flatCubicMap α σ (flatExtremaAbscissa α σ 1) ∧
      flatCubicMap α σ (flatExtremaAbscissa α σ 1) <
        flatCubicMap α σ (flatExtremaAbscissa α σ (-1)) := by
  have h3 : 3 < α ^ 2 := three_lt_sq_of_sqrt_three_lt hα
  have hαpos : 0 < α := (Real.sqrt_nonneg 3).trans_lt hα
  have hd_pos : 0 < Real.sqrt (α ^ 2 - 3) := Real.sqrt_pos.mpr (by linarith)
  have hd_sq : Real.sqrt (α ^ 2 - 3) ^ 2 = α ^ 2 - 3 := Real.sq_sqrt (by linarith)
  rw [flatCubicMap_extrema_plus hσ.ne', flatCubicMap_extrema_minus hσ.ne']
  have hden : 0 < 27 * (1 + 2 * σ) := by positivity
  refine ⟨mul_pos (div_pos (by linarith) hden) (by positivity), ?_⟩
  have hdiff :
      (2 * α - Real.sqrt (α ^ 2 - 3)) / (27 * (1 + 2 * σ)) *
        (9 + (α + Real.sqrt (α ^ 2 - 3)) ^ 2) -
      (2 * α + Real.sqrt (α ^ 2 - 3)) / (27 * (1 + 2 * σ)) *
        (9 + (α - Real.sqrt (α ^ 2 - 3)) ^ 2) =
      4 * Real.sqrt (α ^ 2 - 3) * (α ^ 2 - 3) / (27 * (1 + 2 * σ)) := by
    field_simp [hσ.ne']; nlinarith
  have hdiff_pos : 0 < 4 * Real.sqrt (α ^ 2 - 3) * (α ^ 2 - 3) / (27 * (1 + 2 * σ)) :=
    div_pos (by nlinarith) hden
  linarith

private lemma deriv_flatCubicMap_factored {α σ : ℝ} (hσ : 1 + 2 * σ ≠ 0) (hα : Real.sqrt 3 < α)
    (ρ : ℝ) :
    deriv (flatCubicMap α σ) ρ =
      3 * (1 + 2 * σ) ^ 2 *
        (ρ - flatExtremaAbscissa α σ (-1)) * (ρ - flatExtremaAbscissa α σ 1) := by
  have h3 : 3 < α ^ 2 := three_lt_sq_of_sqrt_three_lt hα
  have hd_sq : Real.sqrt (α ^ 2 - 3) ^ 2 = α ^ 2 - 3 := Real.sq_sqrt (by linarith)
  rw [(hasDerivAt_flatCubicMap α σ ρ).deriv]
  simp only [flatExtremaAbscissa_def]; field_simp [hσ]; nlinarith

/-- Piecewise monotonicity of $G_\alpha$ for $1 + 2\sigma > 0$ and $\alpha > \sqrt{3}$: strictly
increasing on $(-\infty, \rho_-]$, strictly decreasing on $[\rho_-, \rho_+]$, and strictly
increasing on $[\rho_+, \infty)$. -/
theorem flatCubicMap_piecewise_mono {α σ : ℝ} (hσ : 0 < 1 + 2 * σ) (hα : Real.sqrt 3 < α) :
    StrictMonoOn (flatCubicMap α σ) (Iic (flatExtremaAbscissa α σ (-1))) ∧
    StrictAntiOn (flatCubicMap α σ)
      (Icc (flatExtremaAbscissa α σ (-1)) (flatExtremaAbscissa α σ 1)) ∧
    StrictMonoOn (flatCubicMap α σ) (Ici (flatExtremaAbscissa α σ 1)) := by
  have hlt := (flatExtremaAbscissa_pos_and_lt hσ hα).2
  have hc : ∀ s : Set ℝ, ContinuousOn (flatCubicMap α σ) s :=
    fun _ ↦ (continuous_flatCubicMap α σ).continuousOn
  have hk : 0 < 3 * (1 + 2 * σ) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Iic _) (hc _) fun x hx ↦ ?_
    rw [interior_Iic] at hx; rw [deriv_flatCubicMap_factored hσ.ne' hα]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hk (sub_neg.mpr hx))
      (sub_neg.mpr (hx.trans hlt))
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc _) fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [deriv_flatCubicMap_factored hσ.ne' hα]
    exact mul_neg_of_pos_of_neg (mul_pos hk (sub_pos.mpr hx.1)) (sub_neg.mpr hx.2)
  · refine strictMonoOn_of_deriv_pos (convex_Ici _) (hc _) fun x hx ↦ ?_
    rw [interior_Ici] at hx; rw [deriv_flatCubicMap_factored hσ.ne' hα]
    exact mul_pos (mul_pos hk (sub_pos.mpr (hlt.trans hx))) (sub_pos.mpr hx)

private lemma exists_gt_root_of_ge_val (α σ F a : ℝ) (ha : 0 < a)
    (hya : flatCubicMap α σ a ≤ F ^ 2) :
    ∃ ρ, a ≤ ρ ∧ flatCubicMap α σ ρ = F ^ 2 := by
  set R : ℝ := max (a + 1) (F ^ 2 + 1)
  have haR : a ≤ R := by linarith [le_max_left (a + 1) (F ^ 2 + 1)]
  have hFR : F ^ 2 < flatCubicMap α σ R := by
    have hR0 : 0 ≤ R := ha.le.trans haR
    linarith [le_max_right (a + 1) (F ^ 2 + 1), flatCubicMap_ge_of_nonneg α σ hR0]
  obtain ⟨ρ, hρmem, hρeq⟩ := intermediate_value_Icc haR
    (continuous_flatCubicMap α σ).continuousOn ⟨hya, hFR.le⟩
  exact ⟨ρ, hρmem.1, hρeq⟩

/-- When $1 + 2\sigma > 0$, $F > 0$, $\alpha > \sqrt{3}$, and
$G_\alpha(\rho_+) < F^2 < G_\alpha(\rho_-)$, there exist three positive roots
$0 < \rho_1 < \rho_- < \rho_2 < \rho_+ < \rho_3$ and the set of positive roots has
cardinality $3$. -/
theorem flatCubicMap_three_roots_of_between {α σ F : ℝ} (hσ : 0 < 1 + 2 * σ)
    (hF : 0 < F) (hα : Real.sqrt 3 < α)
    (hlow : flatCubicMap α σ (flatExtremaAbscissa α σ 1) < F ^ 2)
    (hhigh : F ^ 2 < flatCubicMap α σ (flatExtremaAbscissa α σ (-1))) :
    {ρ : ℝ | 0 < ρ ∧ flatCubicMap α σ ρ = F ^ 2}.ncard = 3 ∧
      ∃ ρ₁ ρ₂ ρ₃ : ℝ,
        0 < ρ₁ ∧ ρ₁ < flatExtremaAbscissa α σ (-1) ∧
        flatExtremaAbscissa α σ (-1) < ρ₂ ∧ ρ₂ < flatExtremaAbscissa α σ 1 ∧
        flatExtremaAbscissa α σ 1 < ρ₃ ∧
        flatCubicMap α σ ρ₁ = F ^ 2 ∧
        flatCubicMap α σ ρ₂ = F ^ 2 ∧
        flatCubicMap α σ ρ₃ = F ^ 2 := by
  set ρm := flatExtremaAbscissa α σ (-1)
  set ρp := flatExtremaAbscissa α σ 1
  obtain ⟨hρm_pos, hρmp⟩ := flatExtremaAbscissa_pos_and_lt hσ hα
  obtain ⟨hm1, ha2, hm3⟩ := flatCubicMap_piecewise_mono hσ hα
  obtain ⟨ρ₁, hρ₁mem, hρ₁eq⟩ := exists_pos_root_of_le_val hρm_pos (sq_pos_of_pos hF) hhigh.le
  have hρ₁lt : ρ₁ < ρm := lt_of_le_of_ne hρ₁mem.2 fun h ↦ by rw [h] at hρ₁eq; linarith
  obtain ⟨ρ₂, hρ₂mem, hρ₂eq⟩ := intermediate_value_Icc' hρmp.le
    (continuous_flatCubicMap α σ).continuousOn ⟨hlow.le, hhigh.le⟩
  have hρ₂gt : ρm < ρ₂ := lt_of_le_of_ne hρ₂mem.1 fun h ↦ by rw [← h] at hρ₂eq; linarith
  have hρ₂lt : ρ₂ < ρp := lt_of_le_of_ne hρ₂mem.2 fun h ↦ by rw [h] at hρ₂eq; linarith
  obtain ⟨ρ₃, hρ₃ge, hρ₃eq⟩ :=
    exists_gt_root_of_ge_val α σ F ρp (hρm_pos.trans hρmp) hlow.le
  have hρ₃gt : ρp < ρ₃ := lt_of_le_of_ne hρ₃ge fun h ↦ by rw [← h] at hρ₃eq; linarith
  have hset : {ρ : ℝ | 0 < ρ ∧ flatCubicMap α σ ρ = F ^ 2} = {ρ₁, ρ₂, ρ₃} := by
    ext ρ; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨_, hρ⟩ ↦ ?_, ?_⟩
    · rcases le_or_gt ρ ρm with h1 | h1
      · left; exact hm1.injOn h1 hρ₁lt.le (hρ.trans hρ₁eq.symm)
      · rcases le_or_gt ρ ρp with h2 | h2
        · right; left; exact ha2.injOn ⟨h1.le, h2⟩ ⟨hρ₂gt.le, hρ₂lt.le⟩ (hρ.trans hρ₂eq.symm)
        · right; right; exact hm3.injOn h2.le hρ₃gt.le (hρ.trans hρ₃eq.symm)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hρ₁mem.1, hρ₁eq⟩
      · exact ⟨hρm_pos.trans hρ₂gt, hρ₂eq⟩
      · exact ⟨(hρm_pos.trans hρmp).trans hρ₃gt, hρ₃eq⟩
  refine ⟨?_, ⟨ρ₁, ρ₂, ρ₃, hρ₁mem.1, hρ₁lt, hρ₂gt, hρ₂lt, hρ₃gt, hρ₁eq, hρ₂eq, hρ₃eq⟩⟩
  rw [hset, Set.ncard_insert_of_notMem, Set.ncard_pair (by linarith)]
  simp only [mem_insert_iff, mem_singleton_iff]; push Not; exact ⟨by linarith, by linarith⟩

/-- When $1 + 2\sigma > 0$, $F > 0$, $\alpha > \sqrt{3}$, and $F^2 = G_\alpha(\rho_+)$ or
$F^2 = G_\alpha(\rho_-)$, the equation `flatCubicMap α σ ρ = F ^ 2` has exactly two positive
solutions. -/
theorem flatCubicMap_two_roots_of_eq_extrema {α σ F : ℝ} (hσ : 0 < 1 + 2 * σ)
    (hF : 0 < F) (hα : Real.sqrt 3 < α)
    (heq : F ^ 2 = flatCubicMap α σ (flatExtremaAbscissa α σ 1) ∨
      F ^ 2 = flatCubicMap α σ (flatExtremaAbscissa α σ (-1))) :
    {ρ : ℝ | 0 < ρ ∧ flatCubicMap α σ ρ = F ^ 2}.ncard = 2 := by
  set ρm := flatExtremaAbscissa α σ (-1)
  set ρp := flatExtremaAbscissa α σ 1
  obtain ⟨hρm_pos, hρmp⟩ := flatExtremaAbscissa_pos_and_lt hσ hα
  obtain ⟨_, hcrit⟩ := flatCubicMap_extrema_pos_and_lt hσ hα
  obtain ⟨hm1, ha2, hm3⟩ := flatCubicMap_piecewise_mono hσ hα
  rcases heq with hp | hm
  · obtain ⟨ρ₁, hρ₁mem, hρ₁eq⟩ :=
      exists_pos_root_of_le_val hρm_pos (sq_pos_of_pos hF) (by linarith)
    have hρ₁lt : ρ₁ < ρm := lt_of_le_of_ne hρ₁mem.2 fun h ↦ by rw [h] at hρ₁eq; linarith
    have hset : {ρ : ℝ | 0 < ρ ∧ flatCubicMap α σ ρ = F ^ 2} = {ρ₁, ρp} := by
      ext ρ; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun ⟨_, hρ⟩ ↦ ?_, ?_⟩
      · rcases le_or_gt ρ ρm with h1 | h1
        · left; exact hm1.injOn h1 hρ₁lt.le (hρ.trans hρ₁eq.symm)
        · rcases le_or_gt ρ ρp with h2 | h2
          · right; exact ha2.injOn ⟨h1.le, h2⟩ ⟨hρmp.le, le_rfl⟩ (hρ.trans hp)
          · right; exact hm3.injOn h2.le le_rfl (hρ.trans hp)
      · rintro (rfl | rfl)
        · exact ⟨hρ₁mem.1, hρ₁eq⟩
        · exact ⟨hρm_pos.trans hρmp, hp.symm⟩
    rw [hset, Set.ncard_pair (by linarith)]
  · obtain ⟨ρ₃, hρ₃ge, hρ₃eq⟩ :=
      exists_gt_root_of_ge_val α σ F ρp (hρm_pos.trans hρmp) (by linarith)
    have hρ₃gt : ρp < ρ₃ := lt_of_le_of_ne hρ₃ge fun h ↦ by rw [← h] at hρ₃eq; linarith
    have hset : {ρ : ℝ | 0 < ρ ∧ flatCubicMap α σ ρ = F ^ 2} = {ρm, ρ₃} := by
      ext ρ; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun ⟨_, hρ⟩ ↦ ?_, ?_⟩
      · rcases le_or_gt ρ ρm with h1 | h1
        · left; exact hm1.injOn h1 le_rfl (hρ.trans hm)
        · rcases le_or_gt ρ ρp with h2 | h2
          · left; exact ha2.injOn ⟨h1.le, h2⟩ ⟨le_rfl, hρmp.le⟩ (hρ.trans hm)
          · right; exact hm3.injOn h2.le hρ₃gt.le (hρ.trans hρ₃eq.symm)
      · rintro (rfl | rfl)
        · exact ⟨hρm_pos, hm.symm⟩
        · exact ⟨(hρm_pos.trans hρmp).trans hρ₃gt, hρ₃eq⟩
    rw [hset, Set.ncard_pair (by linarith)]

/-- When $1 + 2\sigma > 0$, $F > 0$, $\alpha > \sqrt{3}$, and $F^2 < G_\alpha(\rho_+)$ or
$F^2 > G_\alpha(\rho_-)$, the equation `flatCubicMap α σ ρ = F ^ 2` has a unique positive
solution. -/
theorem flatCubicMap_one_root_of_outside_extrema {α σ F : ℝ} (hσ : 0 < 1 + 2 * σ)
    (hF : 0 < F) (hα : Real.sqrt 3 < α)
    (hout : F ^ 2 < flatCubicMap α σ (flatExtremaAbscissa α σ 1) ∨
      flatCubicMap α σ (flatExtremaAbscissa α σ (-1)) < F ^ 2) :
    {ρ : ℝ | 0 < ρ ∧ flatCubicMap α σ ρ = F ^ 2}.ncard = 1 := by
  set ρm := flatExtremaAbscissa α σ (-1)
  set ρp := flatExtremaAbscissa α σ 1
  obtain ⟨hρm_pos, hρmp⟩ := flatExtremaAbscissa_pos_and_lt hσ hα
  obtain ⟨_, hcrit⟩ := flatCubicMap_extrema_pos_and_lt hσ hα
  obtain ⟨hm1, ha2, hm3⟩ := flatCubicMap_piecewise_mono hσ hα
  rcases hout with hlow | hhigh
  · obtain ⟨ρ₁, hρ₁mem, hρ₁eq⟩ :=
      exists_pos_root_of_le_val hρm_pos (sq_pos_of_pos hF) (by linarith)
    have hρ₁lt : ρ₁ < ρm := lt_of_le_of_ne hρ₁mem.2 fun h ↦ by rw [h] at hρ₁eq; linarith
    have hset : {ρ : ℝ | 0 < ρ ∧ flatCubicMap α σ ρ = F ^ 2} = {ρ₁} := by
      ext ρ; simp only [mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun ⟨_, hρ⟩ ↦ ?_, fun h ↦ h ▸ ⟨hρ₁mem.1, hρ₁eq⟩⟩
      rcases le_or_gt ρ ρm with h1 | h1
      · exact hm1.injOn h1 hρ₁lt.le (hρ.trans hρ₁eq.symm)
      · rcases le_or_gt ρ ρp with h2 | h2
        · exfalso; have := ha2.antitoneOn ⟨h1.le, h2⟩ ⟨hρmp.le, le_rfl⟩ h2; linarith
        · exfalso; have := hm3.monotoneOn le_rfl h2.le h2.le; linarith
    rw [hset, Set.ncard_singleton]
  · obtain ⟨ρ₃, hρ₃ge, hρ₃eq⟩ :=
      exists_gt_root_of_ge_val α σ F ρp (hρm_pos.trans hρmp) (by linarith)
    have hρ₃gt : ρp < ρ₃ := lt_of_le_of_ne hρ₃ge fun h ↦ by rw [← h] at hρ₃eq; linarith
    have hset : {ρ : ℝ | 0 < ρ ∧ flatCubicMap α σ ρ = F ^ 2} = {ρ₃} := by
      ext ρ; simp only [mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun ⟨_, hρ⟩ ↦ ?_, fun h ↦ h ▸ ⟨(hρm_pos.trans hρmp).trans hρ₃gt, hρ₃eq⟩⟩
      rcases le_or_gt ρ ρm with h1 | h1
      · exfalso; have := hm1.monotoneOn h1 le_rfl h1; linarith
      · rcases le_or_gt ρ ρp with h2 | h2
        · exfalso; have := ha2.antitoneOn ⟨le_rfl, hρmp.le⟩ ⟨h1.le, h2⟩ h1.le; linarith
        · exact hm3.injOn h2.le hρ₃gt.le (hρ.trans hρ₃eq.symm)
    rw [hset, Set.ncard_singleton]

/-! ### 5. Linearized Steady-State Uniqueness and Section 4.2 Verification -/

private lemma periodic_shift_to_Icc {w : ℝ → ℂ} (hper : Function.Periodic w (2 * Real.pi))
    (θ : ℝ) : ∃ θ₀ ∈ Icc (-Real.pi) Real.pi, w θ = w θ₀ := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  set k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  have hk1 : (k : ℝ) * (2 * Real.pi) ≤ θ + Real.pi := (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hk2 : θ + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  refine ⟨θ - (k : ℝ) * (2 * Real.pi), ⟨by linarith, by linarith⟩, ?_⟩
  have hshift := hper.int_mul k (θ - (k : ℝ) * (2 * Real.pi))
  simpa only [sub_add_cancel] using hshift

private lemma eq_zero_on_Icc_of_integral_norm_sq_eq_zero {w : ℝ → ℂ}
    (hw_cont : Continuous w) (hint : (∫ θ in (-Real.pi)..Real.pi, ‖w θ‖ ^ 2) = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-Real.pi) Real.pi) : w x₀ = 0 := by
  by_contra hne
  have hpos0 : 0 < ‖w x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hf_cont : Continuous (fun θ : ℝ ↦ ‖w θ‖ ^ 2) := hw_cont.norm.pow 2
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt
    (‖w x₀‖ ^ 2 / 2) (half_pos hpos0)
  set a' : ℝ := max (-Real.pi) (x₀ - δ / 2)
  set b' : ℝ := min Real.pi (x₀ + δ / 2)
  have hab' : a' < b' :=
    lt_min (max_lt (by linarith [Real.pi_pos]) (by linarith [hx₀.2]))
      (max_lt (by linarith [hx₀.1]) (by linarith))
  have hpos_on : ∀ x ∈ Ioo a' b', 0 < ‖w x‖ ^ 2 := by
    intro x hx
    have hx_gt : x₀ - δ / 2 < x := (le_max_right _ _).trans_lt hx.1
    have hx_lt : x < x₀ + δ / 2 := hx.2.trans_le (min_le_right _ _)
    have hd := hδ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hint_sub_pos : 0 < ∫ x in a'..b', ‖w x‖ ^ 2 :=
    intervalIntegral_pos_of_pos_on (hf_cont.intervalIntegrable a' b') hpos_on hab'
  have hint_le : ∫ x in a'..b', ‖w x‖ ^ 2 ≤ ∫ x in (-Real.pi)..Real.pi, ‖w x‖ ^ 2 :=
    intervalIntegral.integral_mono_interval (le_max_left _ _) hab'.le (min_le_left _ _)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hf_cont.intervalIntegrable (-Real.pi) Real.pi)
  linarith

/-- Any $2\pi$-periodic $C^2$ solution $\psi$ to the linearized steady-state LLE
$-i\frac{\beta}{2}\psi''(\theta) - (1 + i\alpha)\psi(\theta) + F = 0$ is uniquely equal to
the constant solution $\theta \mapsto \frac{F}{1 + i\alpha}$. -/
theorem linearized_steady_state_unique (β α F : ℝ) (ψ : ℝ → ℂ)
    (hper : Function.Periodic ψ (2 * Real.pi)) (hcont : ContDiff ℝ 2 ψ)
    (heq : ∀ θ : ℝ,
      -Complex.I * ((β : ℂ) / 2) * deriv (deriv ψ) θ -
        ((1 : ℂ) + Complex.I * (α : ℂ)) * ψ θ + (F : ℂ) = 0) :
    ψ = fun _ ↦ (F : ℂ) / ((1 : ℂ) + Complex.I * (α : ℂ)) := by
  set c0 : ℂ := (1 : ℂ) + Complex.I * (α : ℂ)
  have hc0 : c0 ≠ 0 := by intro h; have hre := congrArg Complex.re h; simp [c0] at hre
  set ψ_lin : ℂ := (F : ℂ) / c0
  set w : ℝ → ℂ := fun θ ↦ ψ θ - ψ_lin
  have hw_per : Function.Periodic w (2 * Real.pi) := fun θ ↦ by simp [w, hper θ]
  have hw_cont : ContDiff ℝ 2 w := hcont.sub contDiff_const
  have hw_diff1 : Differentiable ℝ w := hw_cont.differentiable (by norm_num)
  have hwc1 : ContDiff ℝ ((0 : ℕ) + 1) (deriv w) := (contDiff_succ_iff_deriv.mp hw_cont).2.2
  have hw_diff2 : Differentiable ℝ (deriv w) := hwc1.differentiable (by norm_num)
  have hw_c0_2 : Continuous (deriv (deriv w)) :=
    (contDiff_succ_iff_deriv.mp hwc1).2.2.continuous
  have hdw2 : deriv (deriv w) = deriv (deriv ψ) := by
    have hdw1 : deriv w = deriv ψ := funext fun θ ↦ deriv_sub_const ψ_lin
    rw [hdw1]
  have hw_ode : ∀ θ : ℝ, -Complex.I * ((β : ℂ) / 2) * deriv (deriv w) θ - c0 * w θ = 0 := by
    intro θ; rw [hdw2]
    have hcF : c0 * ψ_lin = (F : ℂ) := mul_div_cancel₀ _ hc0
    have h0 := heq θ; simp only [w, c0] at h0 ⊢; linear_combination h0 + hcF
  set g : ℝ → ℂ := fun θ ↦ deriv w θ * star (w θ)
  have hg_hasDeriv : ∀ θ : ℝ,
      HasDerivAt g (deriv (deriv w) θ * star (w θ) + ((‖deriv w θ‖ ^ 2 : ℝ) : ℂ)) θ := by
    intro θ
    have h1 : HasDerivAt (fun x ↦ star (w x)) (star (deriv w θ)) θ :=
      (Complex.conjCLE.hasFDerivAt.comp θ (hw_diff1 θ).hasFDerivAt).hasDerivAt
    have hmul : deriv w θ * star (deriv w θ) = ((‖deriv w θ‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    exact ((hw_diff2 θ).hasDerivAt.mul h1).congr_deriv (by rw [hmul])
  have hg_deriv : deriv g = fun θ ↦
      deriv (deriv w) θ * star (w θ) + ((‖deriv w θ‖ ^ 2 : ℝ) : ℂ) :=
    funext fun θ ↦ (hg_hasDeriv θ).deriv
  have hg_cont : Continuous (deriv g) := by
    rw [hg_deriv]
    exact (hw_c0_2.mul (Complex.conjCLE.continuous.comp hw_diff1.continuous)).add
      (Complex.continuous_ofReal.comp (hw_diff2.continuous.norm.pow 2))
  have hg_per : Function.Periodic g (2 * Real.pi) := by
    intro θ
    have hdw_per : Function.Periodic (deriv w) (2 * Real.pi) := by
      intro x
      have hfn : (fun y ↦ w (y + 2 * Real.pi)) = w := funext hw_per
      have hd := (((hw_diff1 _).hasDerivAt).scomp x
        ((hasDerivAt_id x).add_const (2 * Real.pi))).deriv
      simp only [Function.comp_def, id_eq, one_smul] at hd
      rw [← hd, hfn]
    simp [g, hdw_per θ, hw_per θ]
  have hg_int : (∫ θ in (-Real.pi)..Real.pi, deriv g θ) = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun θ _ ↦ (hg_hasDeriv θ).differentiableAt)
      (hg_cont.intervalIntegrable _ _)]
    have hpi : Real.pi = -Real.pi + 2 * Real.pi := by ring
    have hg_pi : g Real.pi = g (-Real.pi) := by
      conv_lhs => rw [hpi]
      exact hg_per (-Real.pi)
    rw [hg_pi, sub_self]
  have him_int :
      (∫ θ in (-Real.pi)..Real.pi, (deriv (deriv w) θ * star (w θ)).im) = 0 := by
    have hfun : (fun θ ↦ (deriv (deriv w) θ * star (w θ)).im) =
        fun θ ↦ Complex.imCLM (deriv g θ) := by
      ext θ; rw [hg_deriv]; simp only [Complex.imCLM_apply, Complex.add_im]; norm_cast; ring
    rw [hfun, Complex.imCLM.intervalIntegral_comp_comm
      (hg_cont.intervalIntegrable (-Real.pi) Real.pi), hg_int, map_zero]
  have hpoint_re : ∀ θ : ℝ,
      (β / 2) * (deriv (deriv w) θ * star (w θ)).im - ‖w θ‖ ^ 2 = 0 := by
    intro θ
    have hmul := congrArg (fun z : ℂ ↦ (z * star (w θ)).re) (hw_ode θ)
    have hw_star : w θ * star (w θ) = ((‖w θ‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hrew : (-Complex.I * ((β : ℂ) / 2) * deriv (deriv w) θ - c0 * w θ) * star (w θ) =
        -Complex.I * ((β : ℂ) / 2) * (deriv (deriv w) θ * star (w θ)) -
          c0 * ((‖w θ‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_mul, ← hw_star]; ring
    rw [hrew, zero_mul, Complex.zero_re] at hmul
    simp only [c0, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.one_re, Complex.mul_im, Complex.add_im, Complex.neg_im,
      Complex.one_im] at hmul ⊢
    linarith
  have hw_norm_int : (∫ θ in (-Real.pi)..Real.pi, ‖w θ‖ ^ 2) = 0 := by
    have hcont1 : IntervalIntegrable
        (fun θ ↦ (β / 2) * (deriv (deriv w) θ * star (w θ)).im) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (Complex.continuous_im.comp (hw_c0_2.mul
        (Complex.conjCLE.continuous.comp hw_diff1.continuous)))).intervalIntegrable _ _
    have hcont2 : IntervalIntegrable (fun θ ↦ ‖w θ‖ ^ 2) volume (-Real.pi) Real.pi :=
      (hw_diff1.continuous.norm.pow 2).intervalIntegrable _ _
    have h0 : (∫ θ in (-Real.pi)..Real.pi,
        ((β / 2) * (deriv (deriv w) θ * star (w θ)).im - ‖w θ‖ ^ 2)) = 0 := by
      simp only [hpoint_re, intervalIntegral.integral_zero]
    rw [intervalIntegral.integral_sub hcont1 hcont2, intervalIntegral.integral_const_mul,
      him_int, mul_zero, zero_sub, neg_eq_zero] at h0
    exact h0
  ext θ
  obtain ⟨θ₀, hθ₀, hshift⟩ := periodic_shift_to_Icc hw_per θ
  exact sub_eq_zero.mp (hshift.trans
    (eq_zero_on_Icc_of_integral_norm_sq_eq_zero hw_diff1.continuous hw_norm_int hθ₀))

/-- Section 4.2 parameter verification: for $\alpha = 6$, $F = 1.6$, and $\sigma = 1$ (and any
dispersion $\beta \in \mathbb{R}$, e.g. $\beta = -0.2$), the Fabry-Perot LLE admits three
distinct flat steady-state solutions. -/
theorem section4_three_flat_solutions_at_alpha_six (β : ℝ) :
    ∃ ψ₁ ψ₂ ψ₃ : ℝ → ℂ,
      IsFlatSolution ψ₁ ∧ IsFlatSolution ψ₂ ∧ IsFlatSolution ψ₃ ∧
      IsSteadyStateLLE β 6 1 1.6 ψ₁ ∧
      IsSteadyStateLLE β 6 1 1.6 ψ₂ ∧
      IsSteadyStateLLE β 6 1 1.6 ψ₃ ∧
      ψ₁ ≠ ψ₂ ∧ ψ₁ ≠ ψ₃ ∧ ψ₂ ≠ ψ₃ := by
  have hσ : (0 : ℝ) < 1 + 2 * 1 := by norm_num
  have hF : (0 : ℝ) < 1.6 := by norm_num
  have h33 : (6 : ℝ) ^ 2 - 3 = 33 := by norm_num
  set d : ℝ := Real.sqrt ((6 : ℝ) ^ 2 - 3)
  have hd_sq : d ^ 2 = 33 := by rw [← h33]; exact Real.sq_sqrt (by norm_num)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by norm_num)
  have hd_gt : (5.5 : ℝ) < d := by nlinarith
  have hα : Real.sqrt 3 < 6 := by
    have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hlow : flatCubicMap 6 1 (flatExtremaAbscissa 6 1 1) < (1.6 : ℝ) ^ 2 := by
    rw [flatCubicMap_extrema_plus hσ.ne']
    change (2 * 6 + d) / (27 * (1 + 2 * 1)) * (9 + (6 - d) ^ 2) < 1.6 ^ 2
    nlinarith
  have hhigh : (1.6 : ℝ) ^ 2 < flatCubicMap 6 1 (flatExtremaAbscissa 6 1 (-1)) := by
    rw [flatCubicMap_extrema_minus hσ.ne']
    change 1.6 ^ 2 < (2 * 6 - d) / (27 * (1 + 2 * 1)) * (9 + (6 + d) ^ 2)
    nlinarith
  obtain ⟨_, ρ₁, ρ₂, ρ₃, hρ₁pos, hρ₁m, hmρ₂, hρ₂p, hpρ₃, hρ₁eq, hρ₂eq, hρ₃eq⟩ :=
    flatCubicMap_three_roots_of_between hσ hF hα hlow hhigh
  set c₁ := flatSolutionOfIntensity 6 1 1.6 ρ₁
  set c₂ := flatSolutionOfIntensity 6 1 1.6 ρ₂
  set c₃ := flatSolutionOfIntensity 6 1 1.6 ρ₃
  obtain ⟨_, hn₁, hs₁⟩ := flatSolutionOfIntensity_spec β 6 1 1.6 ρ₁ hρ₁pos hρ₁eq
  obtain ⟨_, hn₂, hs₂⟩ :=
    flatSolutionOfIntensity_spec β 6 1 1.6 ρ₂ (hρ₁pos.trans (hρ₁m.trans hmρ₂)) hρ₂eq
  obtain ⟨_, hn₃, hs₃⟩ :=
    flatSolutionOfIntensity_spec β 6 1 1.6 ρ₃
      ((hρ₁pos.trans hρ₁m).trans (hmρ₂.trans (hρ₂p.trans hpρ₃))) hρ₃eq
  refine ⟨fun _ ↦ c₁, fun _ ↦ c₂, fun _ ↦ c₃,
    isFlatSolution_const c₁, isFlatSolution_const c₂, isFlatSolution_const c₃,
    hs₁, hs₂, hs₃, ?_, ?_, ?_⟩
  · intro h; have h0 := congrFun h 0
    change flatSolutionOfIntensity 6 1 1.6 ρ₁ = flatSolutionOfIntensity 6 1 1.6 ρ₂ at h0
    rw [h0] at hn₁; linarith
  · intro h; have h0 := congrFun h 0
    change flatSolutionOfIntensity 6 1 1.6 ρ₁ = flatSolutionOfIntensity 6 1 1.6 ρ₃ at h0
    rw [h0] at hn₁; linarith
  · intro h; have h0 := congrFun h 0
    change flatSolutionOfIntensity 6 1 1.6 ρ₂ = flatSolutionOfIntensity 6 1 1.6 ρ₃ at h0
    rw [h0] at hn₂; linarith

end Papers.arxiv_2502_02136

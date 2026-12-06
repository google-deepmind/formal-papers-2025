module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Gwee, Mihail Zervos, "A
   Risk-Sensitive Ergodic Singular Stochastic Control Problem", arXiv:2509.09835v1,
   https://arxiv.org/abs/2509.09835v1, DOI: https://doi.org/10.1137/24m166557x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2509_09835.Formulation
public import Papers.arxiv_2509_09835.HJBExistence
public import Papers.arxiv_2509_09835.SturmLiouville

import PaperLib.Analysis.ODE.RobinSturmLiouville.PrincipalEigenpair
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2509_09835.Examples

/-!
# Classical Solution to the Variational HJB Equation (Section 4, Theorem 3(II))

Lean 4 formalization of Theorem 3(II) (eq. (41)) and the global variational
Rayleigh lower bound `lambdaStar_le_slEigenvalue` for Gwee and Zervos, *A Risk-Sensitive
Ergodic Singular Stochastic Control Problem* (`arXiv:2509.09835v1`), under standard Lean axioms.

## Main declarations

- `optimalValueDeriv`, `optimalValue`: piecewise optimal gradient $w_x(\cdot, \theta)$ and
  normalized value function $w(x, \theta) = \int_0^x w_x(y, \theta)\,\mathrm{d}y$.
- `contDiff_one_optimalValueDeriv`, `contDiff_two_optimalValue`: smooth pasting across
  $\alpha_\star(\theta)$ and $\beta_\star(\theta)$ and global $C^2(\mathbb{R})$ regularity.
- `optimalValue_pde_nonneg_of_le_alphaStar`, `optimalValue_pde_nonneg_of_ge_betaStar`,
  `optimalValue_pde_eq_zero_of_mem_Icc`, `slValueDeriv_lt_kNeg_of_mem_Ioo`,
  `neg_kPos_lt_slValueDeriv_of_mem_Ioo`, `optimalValueDeriv_mem_Icc`: exterior PDE inequalities
  and unconditional integrating-factor interior gradient bounds.
- `isHJBSolution_optimalValue`: Theorem 3(II) (`IsHJBSolution` for `optimalValue` and
  `lambdaStar`).
- `optimalValue_unique_up_to_const`: uniqueness of the primitive up to an additive constant.
- `le_slEigenvalue_of_isHJBSolution`, `lambdaStar_le_slEigenvalue`: global variational lower
  bound $\lambda_\star(\theta) \le \uplambda(\alpha, \beta, \theta)$ for all $\alpha < \beta$.
- `example3_hjbSolution_witness`: concrete non-vacuity witness on Example 3.

## Source correspondence

- `GweeZervos.tex` (`arXiv:2509.09835v1`), Section 4:
  - Theorem 3(II) (eq. (41)): `optimalValueDeriv`,
    `optimalValue`, `contDiff_two_optimalValue`, `isHJBSolution_optimalValue`,
    `optimalValue_unique_up_to_const`.
  - Verification inequalities:
    `optimalValue_pde_nonneg_of_le_alphaStar`, `optimalValue_pde_nonneg_of_ge_betaStar`,
    `slValueDeriv_lt_kNeg_of_mem_Ioo`, `neg_kPos_lt_slValueDeriv_of_mem_Ioo`.
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Topology

namespace Papers.arxiv_2509_09835

/-! ### 1. Piecewise Gluing Helpers -/

section PiecewiseHelpers

private lemma piecewise3_continuous {a b : ℝ} {g₁ g₂ g₃ : ℝ → ℝ} (hab : a < b)
    (hg₁ : Continuous g₁) (hg₂ : ContinuousOn g₂ (Icc a b)) (hg₃ : Continuous g₃)
    (ha : g₁ a = g₂ a) (hb : g₂ b = g₃ b) :
    Continuous (fun x ↦ if x ≤ a then g₁ x else if x < b then g₂ x else g₃ x) := by
  let g : ℝ → ℝ := fun x ↦ if x ≤ a then g₁ x else if x < b then g₂ x else g₃ x
  have hg_le : ∀ x ≤ a, g x = g₁ x := fun x hx ↦ by simp [g, hx]
  have hg_Icc : ∀ x ∈ Icc a b, g x = g₂ x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · simp [g, ha]
    · rcases lt_or_eq_of_le hx.2 with hxb | rfl
      · simp [g, not_le.mpr hax, hxb]
      · simp [g, not_le.mpr hax, hb]
  have hg_ge : ∀ x ≥ b, g x = g₃ x := fun x hx ↦ by
    have hax : ¬ x ≤ a := not_le.mpr (hab.trans_le hx)
    simp [g, hax, not_lt.mpr hx]
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases lt_trichotomy x a with hxa | hxa | hax
  · exact hg₁.continuousAt.congr ((eventually_le_nhds hxa).mono fun y hy ↦ (hg_le y hy).symm)
  · subst hxa
    have hleft : ContinuousWithinAt g (Iic x) x :=
      hg₁.continuousWithinAt.congr (fun y hy ↦ hg_le y hy) (hg_le x le_rfl)
    have hright : ContinuousWithinAt g (Ici x) x := by
      have h1 : ContinuousWithinAt g (Icc x b) x :=
        (hg₂ x (left_mem_Icc.2 hab.le)).congr hg_Icc (hg_Icc x (left_mem_Icc.2 hab.le))
      exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hab)
    have hunion := hleft.union hright
    rwa [Iic_union_Ici, continuousWithinAt_univ] at hunion
  · rcases lt_trichotomy x b with hxb | hxb | hbx
    · have hmem : Icc a b ∈ 𝓝 x := Icc_mem_nhds hax hxb
      exact ((hg₂ x ⟨hax.le, hxb.le⟩).continuousAt hmem).congr
        ((Filter.eventually_of_mem hmem hg_Icc).mono fun _ hy ↦ hy.symm)
    · subst hxb
      have hleft : ContinuousWithinAt g (Iic x) x := by
        have h1 : ContinuousWithinAt g (Icc a x) x :=
          (hg₂ x (right_mem_Icc.2 hab.le)).congr hg_Icc (hg_Icc x (right_mem_Icc.2 hab.le))
        exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hab)
      have hright : ContinuousWithinAt g (Ici x) x :=
        hg₃.continuousWithinAt.congr (fun y hy ↦ hg_ge y hy) (hg_ge x le_rfl)
      have hunion := hleft.union hright
      rwa [Iic_union_Ici, continuousWithinAt_univ] at hunion
    · exact hg₃.continuousAt.congr ((eventually_ge_nhds hbx).mono fun y hy ↦ (hg_ge y hy).symm)

private lemma piecewise3_hasDerivAt {a b : ℝ} {f₁ f₂ f₃ g₁ g₂ g₃ : ℝ → ℝ} (hab : a < b)
    (hf₁ : ∀ x, HasDerivAt f₁ (g₁ x) x)
    (hf₂ : ∀ x ∈ Icc a b, HasDerivAt f₂ (g₂ x) x)
    (hf₃ : ∀ x, HasDerivAt f₃ (g₃ x) x)
    (hfa : f₁ a = f₂ a) (hfb : f₂ b = f₃ b) (hga : g₁ a = g₂ a) (hgb : g₂ b = g₃ b) (x : ℝ) :
    HasDerivAt (fun y ↦ if y ≤ a then f₁ y else if y < b then f₂ y else f₃ y)
      (if x ≤ a then g₁ x else if x < b then g₂ x else g₃ x) x := by
  let f : ℝ → ℝ := fun y ↦ if y ≤ a then f₁ y else if y < b then f₂ y else f₃ y
  have hf_le : ∀ y ≤ a, f y = f₁ y := fun y hy ↦ by simp [f, hy]
  have hf_Icc : ∀ y ∈ Icc a b, f y = f₂ y := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.1 with rfl | hay
    · simp [f, hfa]
    · rcases lt_or_eq_of_le hy.2 with hyb | rfl
      · simp [f, not_le.mpr hay, hyb]
      · simp [f, not_le.mpr hay, hfb]
  have hf_ge : ∀ y ≥ b, f y = f₃ y := fun y hy ↦ by
    have hay : ¬ y ≤ a := not_le.mpr (hab.trans_le hy)
    simp [f, hay, not_lt.mpr hy]
  change HasDerivAt f (if x ≤ a then g₁ x else if x < b then g₂ x else g₃ x) x
  rcases lt_trichotomy x a with hxa | hxa | hax
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxa.le h]
    exact (hf₁ x).congr_of_eventuallyEq ((eventually_le_nhds hxa).mono fun y hy ↦ hf_le y hy)
  · subst hxa
    rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    have hleft : HasDerivWithinAt f (g₁ x) (Iic x) x :=
      (hf₁ x).hasDerivWithinAt.congr (fun y hy ↦ hf_le y hy) (hf_le x le_rfl)
    have hright : HasDerivWithinAt f (g₁ x) (Ici x) x := by
      have h1 : HasDerivWithinAt f (g₁ x) (Icc x b) x := by
        rw [hga]
        exact (hf₂ x (left_mem_Icc.2 hab.le)).hasDerivWithinAt.congr
          hf_Icc (hf_Icc x (left_mem_Icc.2 hab.le))
      exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hab)
    have hunion := hleft.union hright
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · rcases lt_trichotomy x b with hxb | hxb | hbx
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hax),
        ite_eq_left_iff.mpr fun h ↦ absurd hxb h]
      have hmem : Icc a b ∈ 𝓝 x := Icc_mem_nhds hax hxb
      exact (hf₂ x ⟨hax.le, hxb.le⟩).congr_of_eventuallyEq (Filter.eventually_of_mem hmem hf_Icc)
    · subst hxb
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hab),
        ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl x)]
      have hleft : HasDerivWithinAt f (g₃ x) (Iic x) x := by
        have h1 : HasDerivWithinAt f (g₃ x) (Icc a x) x := by
          rw [← hgb]
          exact (hf₂ x (right_mem_Icc.2 hab.le)).hasDerivWithinAt.congr
            hf_Icc (hf_Icc x (right_mem_Icc.2 hab.le))
        exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hab)
      have hright : HasDerivWithinAt f (g₃ x) (Ici x) x :=
        (hf₃ x).hasDerivWithinAt.congr (fun y hy ↦ hf_ge y hy) (hf_ge x le_rfl)
      have hunion := hleft.union hright
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hax),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hbx.le)]
      exact (hf₃ x).congr_of_eventuallyEq ((eventually_ge_nhds hbx).mono fun y hy ↦ hf_ge y hy)

end PiecewiseHelpers

/-! ### 2. Optimal Value Gradient and Primitive -/

section OptimalValueDefs

/-- Piecewise gradient $w_x(\cdot, \theta)$ of the candidate HJB value function, equal to $-k_+$
below $\alpha_\star(\theta)$, the Riccati logarithmic derivative `slValueDeriv` on
$(\alpha_\star(\theta), \beta_\star(\theta))$, and $k_-$ above $\beta_\star(\theta)$. -/
@[nolint defsWithUnderscore]
noncomputable def optimalValueDeriv (b σ h kPos kNeg : ℝ → ℝ) (θ x : ℝ) : ℝ :=
  if x ≤ alphaStar b σ h kPos kNeg θ then -kPos x
  else if x < betaStar b σ h kPos kNeg θ then
    slValueDeriv b σ h kPos kNeg (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ) θ x
  else kNeg x

theorem optimalValueDeriv_def (b σ h kPos kNeg : ℝ → ℝ) (θ : ℝ) :
    optimalValueDeriv b σ h kPos kNeg θ = fun x ↦
      if x ≤ alphaStar b σ h kPos kNeg θ then -kPos x
      else if x < betaStar b σ h kPos kNeg θ then
        slValueDeriv b σ h kPos kNeg (alphaStar b σ h kPos kNeg θ)
          (betaStar b σ h kPos kNeg θ) θ x
      else kNeg x := by rfl

@[simp, grind =]
theorem optimalValueDeriv_apply (b σ h kPos kNeg : ℝ → ℝ) (θ x : ℝ) :
    optimalValueDeriv b σ h kPos kNeg θ x =
      if x ≤ alphaStar b σ h kPos kNeg θ then -kPos x
      else if x < betaStar b σ h kPos kNeg θ then
        slValueDeriv b σ h kPos kNeg (alphaStar b σ h kPos kNeg θ)
          (betaStar b σ h kPos kNeg θ) θ x
      else kNeg x := by rfl

/-- Normalized candidate HJB value function
$w(x, \theta) = \int_0^x w_x(y, \theta)\,\mathrm{d}y$ with $w(0, \theta) = 0$. -/
@[nolint defsWithUnderscore]
noncomputable def optimalValue (b σ h kPos kNeg : ℝ → ℝ) (θ x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, optimalValueDeriv b σ h kPos kNeg θ y

theorem optimalValue_def (b σ h kPos kNeg : ℝ → ℝ) (θ : ℝ) :
    optimalValue b σ h kPos kNeg θ = fun x ↦
      ∫ y in (0 : ℝ)..x, optimalValueDeriv b σ h kPos kNeg θ y := by rfl

@[simp, grind =]
theorem optimalValue_apply (b σ h kPos kNeg : ℝ → ℝ) (θ x : ℝ) :
    optimalValue b σ h kPos kNeg θ x =
      ∫ y in (0 : ℝ)..x, optimalValueDeriv b σ h kPos kNeg θ y := by rfl

theorem optimalValue_zero (b σ h kPos kNeg : ℝ → ℝ) (θ : ℝ) :
    optimalValue b σ h kPos kNeg θ 0 = 0 := by
  simp [optimalValue_apply]

theorem optimalValueDeriv_of_le_alphaStar {b σ h kPos kNeg : ℝ → ℝ} {θ x : ℝ}
    (hx : x ≤ alphaStar b σ h kPos kNeg θ) :
    optimalValueDeriv b σ h kPos kNeg θ x = -kPos x := by
  rw [optimalValueDeriv_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

theorem optimalValueDeriv_of_mem_Ioo {b σ h kPos kNeg : ℝ → ℝ} {θ x : ℝ}
    (hx : x ∈ Ioo (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ)) :
    optimalValueDeriv b σ h kPos kNeg θ x =
      slValueDeriv b σ h kPos kNeg (alphaStar b σ h kPos kNeg θ)
        (betaStar b σ h kPos kNeg θ) θ x := by
  rw [optimalValueDeriv_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx.1),
    ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h]

theorem optimalValueDeriv_of_ge_betaStar {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ x : ℝ} (hθ : 0 < θ)
    (hx : betaStar b σ h kPos kNeg θ ≤ x) :
    optimalValueDeriv b σ h kPos kNeg θ x = kNeg x := by
  have hab : alphaStar b σ h kPos kNeg θ < betaStar b σ h kPos kNeg θ :=
    alphaStar_lt_betaStar h1 h2 hθ
  rw [optimalValueDeriv_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (hab.trans_le hx)),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

theorem optimalValueDeriv_of_mem_Icc {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ x : ℝ} (hθ : 0 < θ)
    (hx : x ∈ Icc (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ)) :
    optimalValueDeriv b σ h kPos kNeg θ x =
      slValueDeriv b σ h kPos kNeg (alphaStar b σ h kPos kNeg θ)
        (betaStar b σ h kPos kNeg θ) θ x := by
  have hab := alphaStar_lt_betaStar h1 h2 hθ
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rw [optimalValueDeriv_of_le_alphaStar le_rfl, slValueDeriv_left h1 h2 hab hθ]
  · rcases lt_or_eq_of_le hx.2 with hxb | rfl
    · exact optimalValueDeriv_of_mem_Ioo ⟨hax, hxb⟩
    · rw [optimalValueDeriv_of_ge_betaStar h1 h2 hθ le_rfl, slValueDeriv_right h1 h2 hab hθ]

end OptimalValueDefs

/-! ### 3. Smooth Pasting and $C^2$ Regularity -/

section SmoothPasting

private lemma slEigenvalue_star_eq_HMinus {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    slEigenvalue b σ h kPos kNeg (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ) θ =
      HMinus b σ h kPos (alphaStar b σ h kPos kNeg θ) θ :=
  (lambdaStar_apply b σ h kPos kNeg θ).symm.trans (lambdaStar_eq_HMinus h1 h2 hθ)

private lemma slEigenvalue_star_eq_HPlus {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    slEigenvalue b σ h kPos kNeg (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ) θ =
      HPlus b σ h kNeg (betaStar b σ h kPos kNeg θ) θ :=
  (lambdaStar_apply b σ h kPos kNeg θ).symm.trans (lambdaStar_eq_HPlus h1 h2 hθ)

/-- Pointwise derivative of `optimalValueDeriv` across all three regions and free boundaries. -/
theorem hasDerivAt_optimalValueDeriv {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    HasDerivAt (optimalValueDeriv b σ h kPos kNeg θ)
      (if x ≤ alphaStar b σ h kPos kNeg θ then -deriv kPos x
        else if x < betaStar b σ h kPos kNeg θ then
          deriv (slValueDeriv b σ h kPos kNeg (alphaStar b σ h kPos kNeg θ)
            (betaStar b σ h kPos kNeg θ) θ) x
        else deriv kNeg x) x := by
  let α := alphaStar b σ h kPos kNeg θ
  let β := betaStar b σ h kPos kNeg θ
  have hab : α < β := alphaStar_lt_betaStar h1 h2 hθ
  have h1d : ∀ y : ℝ, HasDerivAt (fun z ↦ -kPos z) (-deriv kPos y) y := fun y ↦
    (h2.contDiff_kPos.differentiable two_ne_zero y).hasDerivAt.neg
  have h2d : ∀ y ∈ Icc α β, HasDerivAt (slValueDeriv b σ h kPos kNeg α β θ)
      (deriv (slValueDeriv b σ h kPos kNeg α β θ) y) y := fun y hy ↦
    (hasDerivAt_slValueDeriv_of_continuous (kPos := kPos) (kNeg := kNeg)
      h1 h2.continuous_h hab hθ hy).differentiableAt.hasDerivAt
  have h3d : ∀ y : ℝ, HasDerivAt kNeg (deriv kNeg y) y := fun y ↦
    (h2.contDiff_kNeg.differentiable two_ne_zero y).hasDerivAt
  have hfa : -kPos α = slValueDeriv b σ h kPos kNeg α β θ α :=
    (slValueDeriv_left h1 h2 hab hθ).symm
  have hfb : slValueDeriv b σ h kPos kNeg α β θ β = kNeg β :=
    slValueDeriv_right h1 h2 hab hθ
  have hga : -deriv kPos α = deriv (slValueDeriv b σ h kPos kNeg α β θ) α :=
    (slValueDeriv_deriv_left h1 h2 hab hθ (slEigenvalue_star_eq_HMinus h1 h2 hθ)).symm
  have hgb : deriv (slValueDeriv b σ h kPos kNeg α β θ) β = deriv kNeg β :=
    slValueDeriv_deriv_right h1 h2 hab hθ (slEigenvalue_star_eq_HPlus h1 h2 hθ)
  rw [optimalValueDeriv_def]
  exact piecewise3_hasDerivAt hab h1d h2d h3d hfa hfb hga hgb x

theorem deriv_optimalValueDeriv_of_le_alphaStar {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ x : ℝ} (hθ : 0 < θ)
    (hx : x ≤ alphaStar b σ h kPos kNeg θ) :
    deriv (optimalValueDeriv b σ h kPos kNeg θ) x = -deriv kPos x := by
  rw [(hasDerivAt_optimalValueDeriv h1 h2 hθ x).deriv, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

theorem deriv_optimalValueDeriv_of_mem_Icc {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ x : ℝ} (hθ : 0 < θ)
    (hx : x ∈ Icc (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ)) :
    deriv (optimalValueDeriv b σ h kPos kNeg θ) x =
      deriv (slValueDeriv b σ h kPos kNeg (alphaStar b σ h kPos kNeg θ)
        (betaStar b σ h kPos kNeg θ) θ) x := by
  have hab := alphaStar_lt_betaStar h1 h2 hθ
  rw [(hasDerivAt_optimalValueDeriv h1 h2 hθ x).deriv]
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
      slValueDeriv_deriv_left h1 h2 hab hθ (slEigenvalue_star_eq_HMinus h1 h2 hθ)]
  · rcases lt_or_eq_of_le hx.2 with hxb | rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hax),
        ite_eq_left_iff.mpr fun h ↦ absurd hxb h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hax),
        ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
        slValueDeriv_deriv_right h1 h2 hab hθ (slEigenvalue_star_eq_HPlus h1 h2 hθ)]

theorem deriv_optimalValueDeriv_of_ge_betaStar {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ x : ℝ} (hθ : 0 < θ)
    (hx : betaStar b σ h kPos kNeg θ ≤ x) :
    deriv (optimalValueDeriv b σ h kPos kNeg θ) x = deriv kNeg x := by
  have hab := alphaStar_lt_betaStar h1 h2 hθ
  rw [(hasDerivAt_optimalValueDeriv h1 h2 hθ x).deriv,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (hab.trans_le hx)),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

/-- Global $C^1(\mathbb{R})$ regularity of `optimalValueDeriv` via smooth pasting at
$\alpha_\star(\theta)$ and $\beta_\star(\theta)$. -/
theorem contDiff_one_optimalValueDeriv {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    ContDiff ℝ 1 (optimalValueDeriv b σ h kPos kNeg θ) := by
  let α := alphaStar b σ h kPos kNeg θ
  let β := betaStar b σ h kPos kNeg θ
  have hab : α < β := alphaStar_lt_betaStar h1 h2 hθ
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_optimalValueDeriv h1 h2 hθ x).differentiableAt, ?_⟩
  have hdeq : deriv (optimalValueDeriv b σ h kPos kNeg θ) = fun x ↦
      if x ≤ α then -deriv kPos x
      else if x < β then deriv (slValueDeriv b σ h kPos kNeg α β θ) x
      else deriv kNeg x :=
    funext fun x ↦ (hasDerivAt_optimalValueDeriv h1 h2 hθ x).deriv
  rw [hdeq]
  have hg₁ : Continuous (fun x ↦ -deriv kPos x) :=
    ((h2.contDiff_kPos.deriv' (n := 1)).continuous).neg
  have hg₂ : ContinuousOn (deriv (slValueDeriv b σ h kPos kNeg α β θ)) (Icc α β) :=
    (contDiffOn_one_deriv_slValueDeriv h1 h2 hab hθ).continuousOn
  have hg₃ : Continuous (deriv kNeg) := (h2.contDiff_kNeg.deriv' (n := 1)).continuous
  exact piecewise3_continuous hab hg₁ hg₂ hg₃
    (slValueDeriv_deriv_left h1 h2 hab hθ (slEigenvalue_star_eq_HMinus h1 h2 hθ)).symm
    (slValueDeriv_deriv_right h1 h2 hab hθ (slEigenvalue_star_eq_HPlus h1 h2 hθ))

/-- Global continuity of `optimalValueDeriv`. -/
theorem continuous_optimalValueDeriv {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    Continuous (optimalValueDeriv b σ h kPos kNeg θ) :=
  (contDiff_one_optimalValueDeriv h1 h2 hθ).continuous

/-- Fundamental theorem of calculus for `optimalValue`: its derivative everywhere is
`optimalValueDeriv`. -/
theorem hasDerivAt_optimalValue {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    HasDerivAt (optimalValue b σ h kPos kNeg θ) (optimalValueDeriv b σ h kPos kNeg θ x) x := by
  have hc := continuous_optimalValueDeriv h1 h2 hθ
  rw [optimalValue_def]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter volume (𝓝 x)) hc.continuousAt

theorem deriv_optimalValue {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    deriv (optimalValue b σ h kPos kNeg θ) = optimalValueDeriv b σ h kPos kNeg θ :=
  funext fun x ↦ (hasDerivAt_optimalValue h1 h2 hθ x).deriv

/-- Global $C^2(\mathbb{R})$ regularity of `optimalValue`. -/
theorem contDiff_two_optimalValue {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    ContDiff ℝ 2 (optimalValue b σ h kPos kNeg θ) := by
  refine (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).2
    ⟨fun x ↦ (hasDerivAt_optimalValue h1 h2 hθ x).differentiableAt, by simp, ?_⟩
  rw [deriv_optimalValue h1 h2 hθ]
  exact contDiff_one_optimalValueDeriv h1 h2 hθ

end SmoothPasting

/-! ### 4. Exterior PDE Inequalities and Interior Gradient Bounds -/

section VerificationInequalities

/-- On $(-\infty, \alpha_\star(\theta)]$, the HJB differential operator applied to `optimalValue`
equals $H_-(x, \theta) - \lambda_\star(\theta)$. -/
theorem optimalValue_pde_eq_HMinus_sub {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ x : ℝ} (hθ : 0 < θ)
    (hx : x ≤ alphaStar b σ h kPos kNeg θ) :
    (1 / 2) * σ x ^ 2 * deriv (deriv (optimalValue b σ h kPos kNeg θ)) x +
        (1 / 2) * θ * (σ x * deriv (optimalValue b σ h kPos kNeg θ) x) ^ 2 +
        b x * deriv (optimalValue b σ h kPos kNeg θ) x + h x -
        lambdaStar b σ h kPos kNeg θ =
      HMinus b σ h kPos x θ - lambdaStar b σ h kPos kNeg θ := by
  rw [deriv_optimalValue h1 h2 hθ, optimalValueDeriv_of_le_alphaStar hx,
    deriv_optimalValueDeriv_of_le_alphaStar h1 h2 hθ hx, HMinus_apply]
  ring

/-- Exterior lower PDE inequality on $(-\infty, \alpha_\star(\theta)]$. -/
theorem optimalValue_pde_nonneg_of_le_alphaStar {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ x : ℝ} (hθ : 0 < θ)
    (hx : x ≤ alphaStar b σ h kPos kNeg θ) :
    0 ≤ (1 / 2) * σ x ^ 2 * deriv (deriv (optimalValue b σ h kPos kNeg θ)) x +
      (1 / 2) * θ * (σ x * deriv (optimalValue b σ h kPos kNeg θ) x) ^ 2 +
      b x * deriv (optimalValue b σ h kPos kNeg θ) x + h x -
      lambdaStar b σ h kPos kNeg θ := by
  rw [optimalValue_pde_eq_HMinus_sub h1 h2 hθ hx, lambdaStar_eq_HMinus h1 h2 hθ]
  have hlt := alphaStar_lt_alphaMinus h1 h2 hθ
  have hanti := (isHMinusSplit_alpha h2 hθ).strictAntiOn_Iic (h2.continuous_HMinus_fst h1 θ)
  exact sub_nonneg.mpr (hanti.antitoneOn (hx.trans hlt.le) hlt.le hx)

/-- On $[\beta_\star(\theta), \infty)$, the HJB differential operator applied to `optimalValue`
equals $H_+(x, \theta) - \lambda_\star(\theta)$. -/
theorem optimalValue_pde_eq_HPlus_sub {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ x : ℝ} (hθ : 0 < θ)
    (hx : betaStar b σ h kPos kNeg θ ≤ x) :
    (1 / 2) * σ x ^ 2 * deriv (deriv (optimalValue b σ h kPos kNeg θ)) x +
        (1 / 2) * θ * (σ x * deriv (optimalValue b σ h kPos kNeg θ) x) ^ 2 +
        b x * deriv (optimalValue b σ h kPos kNeg θ) x + h x -
        lambdaStar b σ h kPos kNeg θ =
      HPlus b σ h kNeg x θ - lambdaStar b σ h kPos kNeg θ := by
  rw [deriv_optimalValue h1 h2 hθ, optimalValueDeriv_of_ge_betaStar h1 h2 hθ hx,
    deriv_optimalValueDeriv_of_ge_betaStar h1 h2 hθ hx, HPlus_apply]
  ring

/-- Exterior upper PDE inequality on $[\beta_\star(\theta), \infty)$. -/
theorem optimalValue_pde_nonneg_of_ge_betaStar {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ x : ℝ} (hθ : 0 < θ)
    (hx : betaStar b σ h kPos kNeg θ ≤ x) :
    0 ≤ (1 / 2) * σ x ^ 2 * deriv (deriv (optimalValue b σ h kPos kNeg θ)) x +
      (1 / 2) * θ * (σ x * deriv (optimalValue b σ h kPos kNeg θ) x) ^ 2 +
      b x * deriv (optimalValue b σ h kPos kNeg θ) x + h x -
      lambdaStar b σ h kPos kNeg θ := by
  rw [optimalValue_pde_eq_HPlus_sub h1 h2 hθ hx, lambdaStar_eq_HPlus h1 h2 hθ]
  have hlt := betaPlus_lt_betaStar h1 h2 hθ
  have hmono := (isHPlusSplit_beta h2 hθ).strictMonoOn_Ici (h2.continuous_HPlus_fst h1 θ)
  exact sub_nonneg.mpr (hmono.monotoneOn hlt.le (hlt.le.trans hx) hx)

/-- On $[\alpha_\star(\theta), \beta_\star(\theta)]$, `optimalValue` solves the HJB Riccati ODE
with equality. -/
theorem optimalValue_pde_eq_zero_of_mem_Icc {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ x : ℝ} (hθ : 0 < θ)
    (hx : x ∈ Icc (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ)) :
    (1 / 2) * σ x ^ 2 * deriv (deriv (optimalValue b σ h kPos kNeg θ)) x +
        (1 / 2) * θ * (σ x * deriv (optimalValue b σ h kPos kNeg θ) x) ^ 2 +
        b x * deriv (optimalValue b σ h kPos kNeg θ) x + h x -
        lambdaStar b σ h kPos kNeg θ = 0 := by
  rw [deriv_optimalValue h1 h2 hθ, optimalValueDeriv_of_mem_Icc h1 h2 hθ hx,
    deriv_optimalValueDeriv_of_mem_Icc h1 h2 hθ hx, lambdaStar_apply]
  exact slValueDeriv_riccati h1 h2 (alphaStar_lt_betaStar h1 h2 hθ) hθ hx

private lemma HPlus_lt_HPlus_betaStar {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ x : ℝ} (hθ : 0 < θ)
    (hx : x ∈ Ico (betaMinus b σ h kNeg θ) (betaStar b σ h kPos kNeg θ)) :
    HPlus b σ h kNeg x θ < HPlus b σ h kNeg (betaStar b σ h kPos kNeg θ) θ := by
  have hsp := isHPlusSplit_beta h2 hθ
  have hc := h2.continuous_HPlus_fst h1 θ
  have hbp := betaPlus_lt_betaStar h1 h2 hθ
  have hlam_pos : 0 < HPlus b σ h kNeg (betaStar b σ h kPos kNeg θ) θ :=
    lambdaStar_eq_HPlus h1 h2 hθ ▸ lambdaStar_pos h1 h2 hθ
  rcases le_or_gt (betaPlus b σ h kNeg θ) x with hle | hlt
  · exact hsp.strictMonoOn_Ici hc hle hbp.le hx.2
  · rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · exact (hsp.eq_zero_of_lt hc hlt).1.symm ▸ hlam_pos
    · exact (((isHPlusSplit_iff _ _ _ _ _ _ _).1 hsp).2.2.2.1 x ⟨hgt, hlt⟩).trans hlam_pos

/-- Strict upper gradient bound $w'(x, \theta) < k_-(x)$ on
$(\alpha_\star(\theta), \beta_\star(\theta))$, proved unconditionally via an integrating factor
without requiring $H_+'(\beta_\star(\theta)) > 0$. -/
theorem slValueDeriv_lt_kNeg_of_mem_Ioo {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ x : ℝ} (hθ : 0 < θ)
    (hx : x ∈ Ioo (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ)) :
    slValueDeriv b σ h kPos kNeg (alphaStar b σ h kPos kNeg θ)
      (betaStar b σ h kPos kNeg θ) θ x < kNeg x := by
  let α := alphaStar b σ h kPos kNeg θ
  let β := betaStar b σ h kPos kNeg θ
  let u : ℝ → ℝ := slValueDeriv b σ h kPos kNeg α β θ
  let f : ℝ → ℝ := fun y ↦ u y - kNeg y
  let p : ℝ → ℝ := fun y ↦ θ * (u y + kNeg y) + 2 * b y / σ y ^ 2
  have hab : α < β := alphaStar_lt_betaStar h1 h2 hθ
  have hp_cont : ContinuousOn p (Icc α β) :=
    (continuousOn_const.mul ((slValueDeriv_contDiffOn h1 h2 hab hθ).continuousOn.add
      h2.continuous_kNeg.continuousOn)).add
      ((continuousOn_const.mul h1.continuous_drift.continuousOn).div
        (h1.continuous_diff.continuousOn.pow 2) fun y _ ↦ h1.sq_diff_ne_zero y)
  let pExt : ℝ → ℝ := fun y ↦ p (Set.projIcc α β hab.le y)
  have hpExt_cont : Continuous pExt :=
    hp_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun y ↦
      (Set.projIcc α β hab.le y).2
  let E : ℝ → ℝ := fun y ↦ Real.exp (∫ t in α..y, pExt t)
  let F : ℝ → ℝ := fun y ↦ E y * f y
  have hF_deriv : ∀ y ∈ Icc α β, HasDerivAt F
      (E y * ((2 / σ y ^ 2) * (HPlus b σ h kNeg β θ - HPlus b σ h kNeg y θ))) y := fun y hy ↦ by
    have hI : HasDerivAt (fun z ↦ ∫ t in α..z, pExt t) (pExt y) y :=
      intervalIntegral.integral_hasDerivAt_right (hpExt_cont.intervalIntegrable α y)
        (hpExt_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hpExt_cont.continuousAt
    have hpExt_eq : pExt y = p y := by
      dsimp only [pExt]
      rw [congrArg Subtype.val (Set.projIcc_of_mem hab.le hy)]
    have hE : HasDerivAt E (p y * E y) y := by
      refine hI.exp.congr_deriv ?_
      dsimp only [E]
      rw [hpExt_eq]
      ring
    have hu : HasDerivAt u (deriv u y) y :=
      (hasDerivAt_slValueDeriv_of_continuous (kPos := kPos) (kNeg := kNeg)
        h1 h2.continuous_h hab hθ hy).differentiableAt.hasDerivAt
    have hf : HasDerivAt f (deriv u y - deriv kNeg y) y :=
      hu.sub (h2.contDiff_kNeg.differentiable two_ne_zero y).hasDerivAt
    refine (hE.mul hf).congr_deriv ?_
    have hric := slValueDeriv_riccati h1 h2 hab hθ hy
    rw [slEigenvalue_star_eq_HPlus h1 h2 hθ] at hric
    have hσ : σ y ≠ 0 := h1.diff_ne_zero y
    have hHy := HPlus_apply b σ h kNeg y θ
    dsimp only [f, p, u] at hric ⊢
    have hlin : (deriv u y - deriv kNeg y) +
        (θ * (u y + kNeg y) + 2 * b y / σ y ^ 2) * (u y - kNeg y) =
        (2 / σ y ^ 2) * (HPlus b σ h kNeg β θ - HPlus b σ h kNeg y θ) := by
      rw [hHy]
      field_simp [hσ]
      linarith
    calc p y * E y * (u y - kNeg y) + E y * (deriv u y - deriv kNeg y)
        = E y * ((deriv u y - deriv kNeg y) + p y * (u y - kNeg y)) := by ring
      _ = E y * ((2 / σ y ^ 2) * (HPlus b σ h kNeg β θ - HPlus b σ h kNeg y θ)) := by
          dsimp only [p]; rw [hlin]
  have hF_left : F α < 0 := by
    have hfα : f α < 0 := by
      dsimp only [f, u]
      rw [slValueDeriv_left h1 h2 hab hθ]
      linarith [h2.kPos_pos α, h2.kNeg_pos α]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hfα
  have hF_right : F β = 0 := by
    have hfβ : f β = 0 := by
      dsimp only [f, u]
      rw [slValueDeriv_right h1 h2 hab hθ, sub_self]
    simp [F, hfβ]
  let bm := betaMinus b σ h kNeg θ
  have hbm_lt_β : bm < β :=
    (betaMinus_le_betaPlus h2 hθ).trans_lt (betaPlus_lt_betaStar h1 h2 hθ)
  have hF_neg_right : ∀ y ∈ Ico (max α bm) β, F y < 0 := fun y hy ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F
      (fun t ↦ E t * ((2 / σ t ^ 2) * (HPlus b σ h kNeg β θ - HPlus b σ h kNeg t θ))) hy.2
      (fun t ht ↦ (hF_deriv t ⟨(le_max_left α bm).trans (hy.1.trans ht.1), ht.2⟩).continuousAt
        |>.continuousWithinAt)
      (fun t ht ↦ hF_deriv t ⟨(le_max_left α bm).trans (hy.1.trans ht.1.le), ht.2.le⟩)
    have hH : 0 < HPlus b σ h kNeg β θ - HPlus b σ h kNeg c θ :=
      sub_pos.mpr (HPlus_lt_HPlus_betaStar h1 h2 hθ
        ⟨(le_max_right α bm).trans (hy.1.trans hc.1.le), hc.2⟩)
    have hpos : 0 < (F β - F y) / (β - y) := by
      rw [← hslope]
      exact mul_pos (Real.exp_pos _) (mul_pos (div_pos two_pos (h1.sq_diff_pos c)) hH)
    rw [hF_right, zero_sub] at hpos
    linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hy.2)).1 hpos]
  suffices hFx : F x < 0 by
    exact sub_neg.mp (neg_of_mul_neg_right hFx (Real.exp_pos _).le)
  by_contra! hFx_ge
  have hx_lt_max : x < max α bm := by
    by_contra! hge
    exact absurd (hF_neg_right x ⟨hge, hx.2⟩) (not_lt.mpr hFx_ge)
  have hx_lt_bm : x < bm := by
    rcases max_choice α bm with hmax | hmax
    · linarith [hx.1, hmax]
    · exact hmax ▸ hx_lt_max
  have hα_lt_bm : α < bm := hx.1.trans hx_lt_bm
  have hF_bm : F bm < 0 := hF_neg_right bm ⟨max_le hα_lt_bm.le le_rfl, hbm_lt_β⟩
  have hF_cont : ContinuousOn F (Icc α bm) := fun t ht ↦
    (hF_deriv t ⟨ht.1, ht.2.trans hbm_lt_β.le⟩).continuousAt.continuousWithinAt
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨α, left_mem_Icc.2 hα_lt_bm.le⟩ hF_cont
  have hFm_ge : 0 ≤ F m := hFx_ge.trans (hmax ⟨hx.1.le, hx_lt_bm.le⟩)
  have hα_lt_m : α < m := lt_of_le_of_ne hm.1 fun heq ↦ by linarith [heq ▸ hF_left]
  have hm_lt_bm : m < bm := lt_of_le_of_ne hm.2 fun heq ↦ by linarith [heq ▸ hF_bm]
  have hm_mem : m ∈ Icc α β := ⟨hm.1, hm.2.trans hbm_lt_β.le⟩
  have hd0 := (hmax.isLocalMax (Icc_mem_nhds hα_lt_m hm_lt_bm)).hasDerivAt_eq_zero
    (hF_deriv m hm_mem)
  have hHm_eq : HPlus b σ h kNeg m θ = HPlus b σ h kNeg β θ := by
    have hfac := (mul_eq_zero.1 hd0).resolve_left (Real.exp_pos _).ne'
    have hsub := (mul_eq_zero.1 hfac).resolve_left (div_pos two_pos (h1.sq_diff_pos m)).ne'
    linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F
    (fun t ↦ E t * ((2 / σ t ^ 2) * (HPlus b σ h kNeg β θ - HPlus b σ h kNeg t θ))) hα_lt_m
    (fun t ht ↦ (hF_deriv t ⟨ht.1, ht.2.trans hm_mem.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hF_deriv t ⟨ht.1.le, ht.2.le.trans hm_mem.2⟩)
  have hHc_gt : HPlus b σ h kNeg m θ < HPlus b σ h kNeg c θ :=
    (isHPlusSplit_beta h2 hθ).strictAntiOn_Iic (h2.continuous_HPlus_fst h1 θ)
      (hc.2.le.trans hm.2) hm.2 hc.2
  have hneg : (F m - F α) / (m - α) < 0 := by
    rw [← hslope]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _)
      (mul_neg_of_pos_of_neg (div_pos two_pos (h1.sq_diff_pos c)) (by linarith))
  have hFm_lt : F m < F α := by
    linarith [(div_neg_iff.1 hneg).resolve_right fun h ↦ by linarith [h.2, sub_pos.mpr hα_lt_m]]
  linarith

private lemma HMinus_lt_HMinus_alphaStar {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ x : ℝ} (hθ : 0 < θ)
    (hx : x ∈ Ioc (alphaStar b σ h kPos kNeg θ) (alphaPlus b σ h kPos θ)) :
    HMinus b σ h kPos x θ < HMinus b σ h kPos (alphaStar b σ h kPos kNeg θ) θ := by
  have hsp := isHMinusSplit_alpha h2 hθ
  have hc := h2.continuous_HMinus_fst h1 θ
  have ham := alphaStar_lt_alphaMinus h1 h2 hθ
  have hlam_pos : 0 < HMinus b σ h kPos (alphaStar b σ h kPos kNeg θ) θ :=
    lambdaStar_eq_HMinus h1 h2 hθ ▸ lambdaStar_pos h1 h2 hθ
  rcases le_or_gt x (alphaMinus b σ h kPos θ) with hle | hgt
  · exact hsp.strictAntiOn_Iic hc ham.le hle hx.1
  · rcases lt_or_eq_of_le hx.2 with hlt | rfl
    · exact (((isHMinusSplit_iff _ _ _ _ _ _ _).1 hsp).2.2.2.1 x ⟨hgt, hlt⟩).trans hlam_pos
    · exact (hsp.eq_zero_of_lt hc hgt).2.symm ▸ hlam_pos

/-- Strict lower gradient bound $-k_+(x) < w'(x, \theta)$ on
$(\alpha_\star(\theta), \beta_\star(\theta))$, proved unconditionally via an integrating factor
without requiring $H_-'(\alpha_\star(\theta)) < 0$. -/
theorem neg_kPos_lt_slValueDeriv_of_mem_Ioo {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ x : ℝ} (hθ : 0 < θ)
    (hx : x ∈ Ioo (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ)) :
    -kPos x < slValueDeriv b σ h kPos kNeg (alphaStar b σ h kPos kNeg θ)
      (betaStar b σ h kPos kNeg θ) θ x := by
  let α := alphaStar b σ h kPos kNeg θ
  let β := betaStar b σ h kPos kNeg θ
  let u : ℝ → ℝ := slValueDeriv b σ h kPos kNeg α β θ
  let g : ℝ → ℝ := fun y ↦ u y + kPos y
  let q : ℝ → ℝ := fun y ↦ θ * (u y - kPos y) + 2 * b y / σ y ^ 2
  have hab : α < β := alphaStar_lt_betaStar h1 h2 hθ
  have hq_cont : ContinuousOn q (Icc α β) :=
    (continuousOn_const.mul ((slValueDeriv_contDiffOn h1 h2 hab hθ).continuousOn.sub
      h2.continuous_kPos.continuousOn)).add
      ((continuousOn_const.mul h1.continuous_drift.continuousOn).div
        (h1.continuous_diff.continuousOn.pow 2) fun y _ ↦ h1.sq_diff_ne_zero y)
  let qExt : ℝ → ℝ := fun y ↦ q (Set.projIcc α β hab.le y)
  have hqExt_cont : Continuous qExt :=
    hq_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun y ↦
      (Set.projIcc α β hab.le y).2
  let E : ℝ → ℝ := fun y ↦ Real.exp (∫ t in α..y, qExt t)
  let G : ℝ → ℝ := fun y ↦ E y * g y
  have hG_deriv : ∀ y ∈ Icc α β, HasDerivAt G
      (E y * ((2 / σ y ^ 2) * (HMinus b σ h kPos α θ - HMinus b σ h kPos y θ))) y := fun y hy ↦ by
    have hI : HasDerivAt (fun z ↦ ∫ t in α..z, qExt t) (qExt y) y :=
      intervalIntegral.integral_hasDerivAt_right (hqExt_cont.intervalIntegrable α y)
        (hqExt_cont.stronglyMeasurableAtFilter volume (𝓝 y)) hqExt_cont.continuousAt
    have hqExt_eq : qExt y = q y := by
      dsimp only [qExt]
      rw [congrArg Subtype.val (Set.projIcc_of_mem hab.le hy)]
    have hE : HasDerivAt E (q y * E y) y := by
      refine hI.exp.congr_deriv ?_
      dsimp only [E]
      rw [hqExt_eq]
      ring
    have hu : HasDerivAt u (deriv u y) y :=
      (hasDerivAt_slValueDeriv_of_continuous (kPos := kPos) (kNeg := kNeg)
        h1 h2.continuous_h hab hθ hy).differentiableAt.hasDerivAt
    have hg : HasDerivAt g (deriv u y + deriv kPos y) y :=
      hu.add (h2.contDiff_kPos.differentiable two_ne_zero y).hasDerivAt
    refine (hE.mul hg).congr_deriv ?_
    have hric := slValueDeriv_riccati h1 h2 hab hθ hy
    rw [slEigenvalue_star_eq_HMinus h1 h2 hθ] at hric
    have hσ : σ y ≠ 0 := h1.diff_ne_zero y
    have hHy := HMinus_apply b σ h kPos y θ
    dsimp only [g, q, u] at hric ⊢
    have hlin : (deriv u y + deriv kPos y) +
        (θ * (u y - kPos y) + 2 * b y / σ y ^ 2) * (u y + kPos y) =
        (2 / σ y ^ 2) * (HMinus b σ h kPos α θ - HMinus b σ h kPos y θ) := by
      rw [hHy]
      field_simp [hσ]
      linarith
    calc q y * E y * (u y + kPos y) + E y * (deriv u y + deriv kPos y)
        = E y * ((deriv u y + deriv kPos y) + q y * (u y + kPos y)) := by ring
      _ = E y * ((2 / σ y ^ 2) * (HMinus b σ h kPos α θ - HMinus b σ h kPos y θ)) := by
          dsimp only [q]; rw [hlin]
  have hG_left : G α = 0 := by
    have hgα : g α = 0 := by
      dsimp only [g, u]
      rw [slValueDeriv_left h1 h2 hab hθ, neg_add_cancel]
    simp [G, hgα]
  have hG_right : 0 < G β := by
    have hgβ : 0 < g β := by
      dsimp only [g, u]
      rw [slValueDeriv_right h1 h2 hab hθ]
      linarith [h2.kPos_pos β, h2.kNeg_pos β]
    exact mul_pos (Real.exp_pos _) hgβ
  let ap := alphaPlus b σ h kPos θ
  have hα_lt_ap : α < ap :=
    (alphaStar_lt_alphaMinus h1 h2 hθ).trans_le (alphaMinus_le_alphaPlus h2 hθ)
  have hG_pos_left : ∀ y ∈ Ioc α (min ap β), 0 < G y := fun y hy ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G
      (fun t ↦ E t * ((2 / σ t ^ 2) * (HMinus b σ h kPos α θ - HMinus b σ h kPos t θ))) hy.1
      (fun t ht ↦ (hG_deriv t ⟨ht.1, ht.2.trans (hy.2.trans (min_le_right ap β))⟩).continuousAt
        |>.continuousWithinAt)
      (fun t ht ↦ hG_deriv t ⟨ht.1.le, ht.2.le.trans (hy.2.trans (min_le_right ap β))⟩)
    have hH : 0 < HMinus b σ h kPos α θ - HMinus b σ h kPos c θ :=
      sub_pos.mpr (HMinus_lt_HMinus_alphaStar h1 h2 hθ
        ⟨hc.1, hc.2.le.trans (hy.2.trans (min_le_left ap β))⟩)
    have hpos : 0 < (G y - G α) / (y - α) := by
      rw [← hslope]
      exact mul_pos (Real.exp_pos _) (mul_pos (div_pos two_pos (h1.sq_diff_pos c)) hH)
    rw [hG_left, sub_zero] at hpos
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hy.1)).1 hpos
  suffices hGx : 0 < G x by
    have hgx : 0 < g x := pos_of_mul_pos_right hGx (Real.exp_pos _).le
    dsimp only [g, u] at hgx
    linarith
  by_contra! hGx_le
  have hmin_lt_x : min ap β < x := by
    by_contra! hle
    exact absurd (hG_pos_left x ⟨hx.1, hle⟩) (not_lt.mpr hGx_le)
  have hap_lt_x : ap < x := by
    rcases min_choice ap β with hmin | hmin
    · exact hmin ▸ hmin_lt_x
    · linarith [hx.2, hmin]
  have hap_lt_β : ap < β := hap_lt_x.trans hx.2
  have hG_ap : 0 < G ap := hG_pos_left ap ⟨hα_lt_ap, le_min le_rfl hap_lt_β.le⟩
  have hG_cont : ContinuousOn G (Icc ap β) := fun t ht ↦
    (hG_deriv t ⟨hα_lt_ap.le.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨β, right_mem_Icc.2 hap_lt_β.le⟩ hG_cont
  have hGm_le : G m ≤ 0 := (hmin ⟨hap_lt_x.le, hx.2.le⟩).trans hGx_le
  have hap_lt_m : ap < m := lt_of_le_of_ne hm.1 fun heq ↦ by linarith [heq ▸ hG_ap]
  have hm_lt_β : m < β := lt_of_le_of_ne hm.2 fun heq ↦ by linarith [heq ▸ hG_right]
  have hm_mem : m ∈ Icc α β := ⟨hα_lt_ap.le.trans hm.1, hm.2⟩
  have hd0 := (hmin.isLocalMin (Icc_mem_nhds hap_lt_m hm_lt_β)).hasDerivAt_eq_zero
    (hG_deriv m hm_mem)
  have hHm_eq : HMinus b σ h kPos m θ = HMinus b σ h kPos α θ := by
    have hfac := (mul_eq_zero.1 hd0).resolve_left (Real.exp_pos _).ne'
    have hsub := (mul_eq_zero.1 hfac).resolve_left (div_pos two_pos (h1.sq_diff_pos m)).ne'
    linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G
    (fun t ↦ E t * ((2 / σ t ^ 2) * (HMinus b σ h kPos α θ - HMinus b σ h kPos t θ))) hm_lt_β
    (fun t ht ↦ (hG_deriv t ⟨hm_mem.1.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hG_deriv t ⟨hm_mem.1.trans ht.1.le, ht.2.le⟩)
  have hHc_gt : HMinus b σ h kPos m θ < HMinus b σ h kPos c θ :=
    (isHMinusSplit_alpha h2 hθ).strictMonoOn_Ici (h2.continuous_HMinus_fst h1 θ)
      hm.1 (hm.1.trans hc.1.le) hc.1
  have hneg : (G β - G m) / (β - m) < 0 := by
    rw [← hslope]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _)
      (mul_neg_of_pos_of_neg (div_pos two_pos (h1.sq_diff_pos c)) (by linarith))
  have hGβ_lt : G β < G m := by
    linarith [(div_neg_iff.1 hneg).resolve_right fun h ↦ by linarith [h.2, sub_pos.mpr hm_lt_β]]
  linarith

/-- Strict interior gradient bounds $-k_+(x) < w_x(x, \theta) < k_-(x)$ on
$(\alpha_\star(\theta), \beta_\star(\theta))$. -/
theorem optimalValueDeriv_mem_Ioo_of_mem_Ioo {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ x : ℝ} (hθ : 0 < θ)
    (hx : x ∈ Ioo (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ)) :
    optimalValueDeriv b σ h kPos kNeg θ x ∈ Ioo (-kPos x) (kNeg x) := by
  rw [optimalValueDeriv_of_mem_Ioo hx]
  exact ⟨neg_kPos_lt_slValueDeriv_of_mem_Ioo h1 h2 hθ hx,
    slValueDeriv_lt_kNeg_of_mem_Ioo h1 h2 hθ hx⟩

/-- Global gradient bounds $-k_+(x) \le w_x(x, \theta) \le k_-(x)$ everywhere on $\mathbb{R}$. -/
theorem optimalValueDeriv_mem_Icc {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    optimalValueDeriv b σ h kPos kNeg θ x ∈ Icc (-kPos x) (kNeg x) := by
  rcases le_or_gt x (alphaStar b σ h kPos kNeg θ) with hle | hgt
  · rw [optimalValueDeriv_of_le_alphaStar hle]
    exact ⟨le_rfl, by linarith [h2.kPos_pos x, h2.kNeg_pos x]⟩
  · rcases lt_or_ge x (betaStar b σ h kPos kNeg θ) with hlt | hge
    · exact Ioo_subset_Icc_self (optimalValueDeriv_mem_Ioo_of_mem_Ioo h1 h2 hθ ⟨hgt, hlt⟩)
    · rw [optimalValueDeriv_of_ge_betaStar h1 h2 hθ hge]
      exact ⟨by linarith [h2.kPos_pos x, h2.kNeg_pos x], le_rfl⟩

end VerificationInequalities

/-! ### 5. Main Theorem, Uniqueness, Variational Bound, and Witness -/

section MainResults

/-- Under `Assumption1` and `Assumption2`, for every $\theta > 0$ the pair
`(optimalValue b σ h kPos kNeg θ, lambdaStar b σ h kPos kNeg θ)` is a classical $C^2$ solution
to the variational HJB equation. -/
theorem isHJBSolution_optimalValue {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    IsHJBSolution b σ h kPos kNeg θ (optimalValue b σ h kPos kNeg θ)
      (lambdaStar b σ h kPos kNeg θ) := by
  rw [isHJBSolution_iff]
  refine ⟨contDiff_two_optimalValue h1 h2 hθ, fun x ↦ ?_⟩
  have hgrad := optimalValueDeriv_mem_Icc h1 h2 hθ x
  have hB_nn : 0 ≤ kPos x + deriv (optimalValue b σ h kPos kNeg θ) x := by
    rw [deriv_optimalValue h1 h2 hθ]; linarith [hgrad.1]
  have hC_nn : 0 ≤ kNeg x - deriv (optimalValue b σ h kPos kNeg θ) x := by
    rw [deriv_optimalValue h1 h2 hθ]; linarith [hgrad.2]
  rcases le_or_gt x (alphaStar b σ h kPos kNeg θ) with hle | hgt
  · have hA_nn := optimalValue_pde_nonneg_of_le_alphaStar h1 h2 hθ hle
    have hB0 : kPos x + deriv (optimalValue b σ h kPos kNeg θ) x = 0 := by
      rw [deriv_optimalValue h1 h2 hθ, optimalValueDeriv_of_le_alphaStar hle]; ring
    rw [hB0, min_eq_left hC_nn, min_eq_right hA_nn]
  · rcases lt_or_ge x (betaStar b σ h kPos kNeg θ) with hlt | hge
    · have hA0 := optimalValue_pde_eq_zero_of_mem_Icc h1 h2 hθ ⟨hgt.le, hlt.le⟩
      rw [hA0, min_eq_left (le_min hB_nn hC_nn)]
    · have hA_nn := optimalValue_pde_nonneg_of_ge_betaStar h1 h2 hθ hge
      have hC0 : kNeg x - deriv (optimalValue b σ h kPos kNeg θ) x = 0 := by
        rw [deriv_optimalValue h1 h2 hθ, optimalValueDeriv_of_ge_betaStar h1 h2 hθ hge]; ring
      rw [hC0, min_eq_right hB_nn, min_eq_right hA_nn]

/-- Any differentiable function whose derivative equals `optimalValueDeriv` agrees with
`optimalValue` up to the additive constant `v 0`. -/
theorem optimalValue_unique_up_to_const {b σ h kPos kNeg v : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) (hv : Differentiable ℝ v)
    (hdv : deriv v = optimalValueDeriv b σ h kPos kNeg θ) :
    ∀ x : ℝ, v x = optimalValue b σ h kPos kNeg θ x + v 0 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ v y - optimalValue b σ h kPos kNeg θ y) 0 x := fun x ↦ by
    have hsub := (hv x).hasDerivAt.sub (hasDerivAt_optimalValue h1 h2 hθ x)
    have h0 : deriv v x - optimalValueDeriv b σ h kPos kNeg θ x = 0 := by
      rw [hdv, sub_self]
    rwa [h0] at hsub
  have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
    (fun x ↦ (hd x).deriv)
  intro x
  have hEq := hconst x 0
  rw [optimalValue_zero, sub_zero] at hEq
  linarith

/-- Variational Rayleigh lower bound for any classical HJB solution $(w, \lambda)$: for every
$\alpha < \beta$ and $\theta > 0$, $\lambda \le \uplambda(\alpha, \beta, \theta)$. -/
theorem le_slEigenvalue_of_isHJBSolution {b σ h kPos kNeg w : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {α β θ lam : ℝ} (hab : α < β) (hθ : 0 < θ)
    (hs : IsHJBSolution b σ h kPos kNeg θ w lam) :
    lam ≤ slEigenvalue b σ h kPos kNeg α β θ := by
  let ψ : ℝ → ℝ := fun x ↦ Real.exp (θ * w x)
  have hw_c2 : ContDiff ℝ 2 w := hs.contDiff
  have hdw_c1 : ContDiff ℝ 1 (deriv w) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).1 hw_c2).2.2
  have hψ_c1 : ContDiff ℝ 1 ψ :=
    Real.contDiff_exp.comp (contDiff_const.mul (hw_c2.of_le one_le_two))
  have hψ_d : ∀ x : ℝ, HasDerivAt ψ (θ * deriv w x * ψ x) x := fun x ↦ by
    refine ((hw_c2.differentiable two_ne_zero x).hasDerivAt.const_mul θ).exp.congr_deriv ?_
    dsimp only [ψ]; ring
  have hw := (contDiff_one_slWeight h1 θ).continuous
  have hp := continuous_slPotential h1 h2.continuous_h θ
  have hray := ODE.robinRayleighNumerator_le_robinPrincipalEigenvalue_of_contDiff
    (p := scaleDensity b σ) (r := slPotential b σ h θ) (w := slWeight b σ θ)
    (κa := slKappaLeft b σ kPos θ α) (κb := slKappaRight b σ kNeg θ β) hab
    (contDiff_one_scaleDensity h1).contDiffOn hp.continuousOn hw.continuousOn
    (fun x _ ↦ scaleDensity_pos b σ x) (fun x _ ↦ slWeight_pos h1 hθ x) hψ_c1
  rw [← slEigenvalue_apply] at hray
  let L : ℝ → ℝ := fun x ↦
    (1 / 2) * σ x ^ 2 * deriv (deriv w) x + (1 / 2) * θ * (σ x * deriv w x) ^ 2 +
      b x * deriv w x + h x
  have hL_cont : Continuous L := by
    have hd2w : Continuous (deriv (deriv w)) := (contDiff_one_iff_deriv.1 hdw_c1).2
    have hdw : Continuous (deriv w) := hdw_c1.continuous
    exact ((((continuous_const.mul (h1.continuous_diff.pow 2)).mul hd2w).add
      (continuous_const.mul ((h1.continuous_diff.mul hdw).pow 2))).add
      (h1.continuous_drift.mul hdw)).add h2.continuous_h
  have h1i : IntervalIntegrable (fun y ↦ slWeight b σ θ y * ψ y ^ 2 * L y) volume α β :=
    ((hw.mul (hψ_c1.continuous.pow 2)).mul hL_cont).intervalIntegrable α β
  have h2i : IntervalIntegrable (fun y ↦
      slPotential b σ h θ y * ψ y ^ 2 - scaleDensity b σ y * deriv ψ y ^ 2) volume α β :=
    ((hp.mul (hψ_c1.continuous.pow 2)).sub ((continuous_scaleDensity h1).mul
      ((contDiff_one_iff_deriv.1 hψ_c1).2.pow 2))).intervalIntegrable α β
  have hF : ∀ x : ℝ, HasDerivAt (fun t ↦ θ * scaleDensity b σ t * deriv w t * ψ t ^ 2)
      (slWeight b σ θ x * ψ x ^ 2 * L x -
        (slPotential b σ h θ x * ψ x ^ 2 - scaleDensity b σ x * deriv ψ x ^ 2)) x := fun x ↦ by
    refine ((((hasDerivAt_scaleDensity h1 x).const_mul θ).mul
      (hdw_c1.differentiable one_ne_zero x).hasDerivAt).mul ((hψ_d x).pow 2)).congr_deriv ?_
    dsimp only [Pi.mul_apply, Pi.pow_apply, ψ, L]
    rw [(hψ_d x).deriv, slWeight_apply, slPotential_apply]
    field_simp [h1.diff_ne_zero x]
    ring
  have hftc := integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x) (h1i.sub h2i)
  rw [integral_sub h1i h2i] at hftc
  have hba_nn :
      0 ≤ (slKappaLeft b σ kPos θ α + θ * scaleDensity b σ α * deriv w α) * ψ α ^ 2 := by
    rw [slKappaLeft_apply]
    have hfac : θ * scaleDensity b σ α * kPos α + θ * scaleDensity b σ α * deriv w α =
        θ * scaleDensity b σ α * (kPos α + deriv w α) := by ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg (mul_nonneg hθ.le (scaleDensity_pos b σ α).le)
      (by linarith [hs.neg_kPos_le_deriv α])) (sq_nonneg _)
  have hbb_nn :
      0 ≤ (slKappaRight b σ kNeg θ β - θ * scaleDensity b σ β * deriv w β) * ψ β ^ 2 := by
    rw [slKappaRight_apply]
    have hfac : θ * scaleDensity b σ β * kNeg β - θ * scaleDensity b σ β * deriv w β =
        θ * scaleDensity b σ β * (kNeg β - deriv w β) := by ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg (mul_nonneg hθ.le (scaleDensity_pos b σ β).le)
      (by linarith [hs.deriv_le_kNeg β])) (sq_nonneg _)
  have hwψ_cont : Continuous (fun y ↦ slWeight b σ θ y * ψ y ^ 2) :=
    hw.mul (hψ_c1.continuous.pow 2)
  have hwψ_pos : ∀ y ∈ Icc α β, 0 < slWeight b σ θ y * ψ y ^ 2 := fun y _ ↦
    mul_pos (slWeight_pos h1 hθ y) (sq_pos_of_ne_zero (Real.exp_pos _).ne')
  have hint_pos : 0 < ∫ y in α..β, slWeight b σ θ y * ψ y ^ 2 :=
    integral_pos hab hwψ_cont.continuousOn
      (fun y hy ↦ (hwψ_pos y (Ioc_subset_Icc_self hy)).le)
      ⟨(α + β) / 2, ⟨by linarith, by linarith⟩, hwψ_pos _ ⟨by linarith, by linarith⟩⟩
  have hint_mono : lam * (∫ y in α..β, slWeight b σ θ y * ψ y ^ 2) ≤
      ∫ y in α..β, slWeight b σ θ y * ψ y ^ 2 * L y := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_mono_on hab.le ((hwψ_cont.const_mul lam).intervalIntegrable α β) h1i
      fun y hy ↦ by
        rw [mul_comm lam]
        exact mul_le_mul_of_nonneg_left (by dsimp only [L]; linarith [hs.pde_nonneg y])
          (hwψ_pos y hy).le
  have hcomb : lam * ∫ y in α..β, slWeight b σ θ y * ψ y ^ 2 ≤
      slEigenvalue b σ h kPos kNeg α β θ * ∫ y in α..β, slWeight b σ θ y * ψ y ^ 2 := by
    linarith
  exact le_of_mul_le_mul_right hcomb hint_pos

/-- Global variational optimality of `lambdaStar`: for all $\alpha < \beta$ and $\theta > 0$,
$\lambda_\star(\theta) \le \uplambda(\alpha, \beta, \theta)$. -/
theorem lambdaStar_le_slEigenvalue {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {α β θ : ℝ} (hab : α < β) (hθ : 0 < θ) :
    lambdaStar b σ h kPos kNeg θ ≤ slEigenvalue b σ h kPos kNeg α β θ :=
  le_slEigenvalue_of_isHJBSolution h1 h2 hab hθ (isHJBSolution_optimalValue h1 h2 hθ)

/-- Concrete non-vacuity witness on Brownian motion with quadratic running cost $h(x) = c x^2$
and constant proportional costs $k_+ = k_- = K$: `optimalValue` and `lambdaStar` solve the
variational HJB equation, satisfy `0 < lambdaStar`, and minimize `slEigenvalue` over all
intervals $(\alpha, \beta)$. -/
theorem example3_hjbSolution_witness {c K θ : ℝ} (hc : 0 < c) (hK : 0 < K) (hθ : 0 < θ) :
    let b : ℝ → ℝ := fun _ ↦ 0
    let σ : ℝ → ℝ := fun _ ↦ 1
    let h : ℝ → ℝ := fun x ↦ c * x ^ 2
    let kPos : ℝ → ℝ := fun _ ↦ K
    let kNeg : ℝ → ℝ := fun _ ↦ K
    Assumption1 b σ ∧
      Assumption2 b σ h kPos kNeg ∧
      IsHJBSolution b σ h kPos kNeg θ (optimalValue b σ h kPos kNeg θ)
        (lambdaStar b σ h kPos kNeg θ) ∧
      0 < lambdaStar b σ h kPos kNeg θ ∧
      ∀ α β : ℝ, α < β →
        lambdaStar b σ h kPos kNeg θ ≤ slEigenvalue b σ h kPos kNeg α β θ := by
  intro b σ h kPos kNeg
  obtain ⟨h1, h2⟩ := assumption1_and_assumption2_ex3 one_ne_zero hc hK
  exact ⟨h1, h2, isHJBSolution_optimalValue h1 h2 hθ, lambdaStar_pos h1 h2 hθ,
    fun α β hab ↦ lambdaStar_le_slEigenvalue h1 h2 hab hθ⟩

end MainResults

end Papers.arxiv_2509_09835

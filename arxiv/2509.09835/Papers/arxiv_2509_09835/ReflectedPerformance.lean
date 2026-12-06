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

public import PaperLib.Probability.Diffusion.TwoBarrierControl
public import PaperLib.Probability.Diffusion.TwoBarrierExistence
public import PaperLib.Probability.Diffusion.TwoBarrierSDE
public import PaperLib.Probability.FunctionalLimit.BrownianGluing
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2509_09835.Formulation
public import Papers.arxiv_2509_09835.SturmLiouville
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.BrownianMotion.UsualFiltration
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

import PaperLib.Probability.StochasticCalculus.Girsanov
import PaperLib.Probability.StochasticCalculus.ItoFormula.Caglad
import PaperLib.Probability.StochasticCalculus.ItoFormula.CagladTanaka
import PaperLib.Probability.StochasticCalculus.Novikov
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Itô–Tanaka Cost Identity and Reflected-Control Performance (Section 3, Lemma 2)

Lean 4 formalization of the general Itô–Tanaka total-cost identity (eq. (36)),
the piecewise-$C^2$ Sturm–Liouville value function on $[\alpha, \beta]$, the canonical two-barrier
reflected control $\xi^{\alpha, \beta} \in \mathcal{A}$, and Lemma 2 (eq. (32)) from Section 3
of Gwee and Zervos, *A Risk-Sensitive Ergodic Singular Stochastic Control Problem*
(`arXiv:2509.09835v1`), under standard Lean axioms.

## Main declarations

- `slPiecewiseValueDeriv`, `slPiecewiseValue`: the $C^1$, piecewise-$C^2$ off $\{\alpha, \beta\}$
  value function $w$ constructed from `slValueDeriv` inside $(\alpha, \beta)$ and extended by
  $-k_+$ on $(-\infty, \alpha]$ and $k_-$ on $[\beta, \infty)$.
- `itoTanaka_totalCost_indist`, `itoTanaka_totalCost_contDiff_lt_indist`: general piecewise-$C^2$
  and global-$C^2$ Itô–Tanaka cost identities for arbitrary controlled state processes.
- `reflectedControl`, `reflectedDriver`, `reflectedState`: canonical two-barrier reflected control
  $\xi^{\alpha, \beta}$, continuous Itô driver, and constrained state $X^{\alpha, \beta}$.
- `isControlledState_reflectedControl`, `isAdmissibleControl_reflectedControl`: admissibility
  $\xi^{\alpha, \beta} \in \mathcal{A}$ and boundary-support Stieltjes identities.
- `totalCost_reflectedControl_eq_indist`: exact cancellation identity.
- `performanceIndex_reflectedControl_eq`: Lemma 2,
  $J_x(\theta, \xi^{\alpha, \beta}) = \uplambda(\alpha, \beta, \theta) > 0$.
- `example3_reflectedPerformance_witness`: non-vacuity witness on `SingleWienerSpace` with
  Example 3 ($b = 0$, $\sigma = 1$, $h(x) = c x^2$, $k_+ = k_- = K$).

## Source correspondence

- `GweeZervos.tex` (`arXiv:2509.09835v1`), Section 3:
  - Eqs. (33)–(34): `reflectedControl`, `reflectedState`,
    `ae_cagladContPos_support_reflectedState`,
    `ae_cagladContNeg_support_reflectedState`, `isAdmissibleControl_reflectedControl`.
  - Eq. (36): `itoTanaka_totalCost_indist`,
    `itoTanaka_totalCost_contDiff_lt_indist`.
  - Eq. (37): `totalCost_reflectedControl_eq_indist`.
  - Lemma 2 (eq. (32)): `performanceIndex_reflectedControl_eq`.

## Formalization Notes

None for Section 3.
-/

public section

namespace Papers.arxiv_2509_09835

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Piecewise-$C^2$ Sturm–Liouville Value Function -/

section PiecewiseValue

/-- Derivative $w'(x)$ of the piecewise-$C^2$ value function associated with $(\alpha, \beta)$:
$-k_+(x)$ for $x \le \alpha$, `slValueDeriv` on $(\alpha, \beta)$, and $k_-(x)$ for $x \ge \beta$.
-/
@[nolint defsWithUnderscore]
noncomputable def slPiecewiseValueDeriv (b σ h kPos kNeg : ℝ → ℝ) (α β θ x : ℝ) : ℝ :=
  if x ≤ α then -kPos x
  else if x < β then slValueDeriv b σ h kPos kNeg α β θ x
  else kNeg x

theorem slPiecewiseValueDeriv_def (b σ h kPos kNeg : ℝ → ℝ) (α β θ : ℝ) :
    slPiecewiseValueDeriv b σ h kPos kNeg α β θ = fun x ↦
      if x ≤ α then -kPos x
      else if x < β then slValueDeriv b σ h kPos kNeg α β θ x
      else kNeg x := by rfl

@[simp, grind =]
theorem slPiecewiseValueDeriv_apply (b σ h kPos kNeg : ℝ → ℝ) (α β θ x : ℝ) :
    slPiecewiseValueDeriv b σ h kPos kNeg α β θ x =
      if x ≤ α then -kPos x
      else if x < β then slValueDeriv b σ h kPos kNeg α β θ x
      else kNeg x := by rfl

theorem slPiecewiseValueDeriv_of_le_left (b σ h kPos kNeg : ℝ → ℝ) {α β θ x : ℝ} (hx : x ≤ α) :
    slPiecewiseValueDeriv b σ h kPos kNeg α β θ x = -kPos x := by
  rw [slPiecewiseValueDeriv_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

theorem slPiecewiseValueDeriv_of_mem_Ioo (b σ h kPos kNeg : ℝ → ℝ) {α β θ x : ℝ}
    (hx : x ∈ Ioo α β) :
    slPiecewiseValueDeriv b σ h kPos kNeg α β θ x = slValueDeriv b σ h kPos kNeg α β θ x := by
  rw [slPiecewiseValueDeriv_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hx.1),
    ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h]

theorem slPiecewiseValueDeriv_of_right_le (b σ h kPos kNeg : ℝ → ℝ) {α β θ x : ℝ}
    (hab : α < β) (hx : β ≤ x) :
    slPiecewiseValueDeriv b σ h kPos kNeg α β θ x = kNeg x := by
  rw [slPiecewiseValueDeriv_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (hab.trans_le hx)),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hx)]

theorem slPiecewiseValueDeriv_eq_slValueDeriv_of_mem_Icc {b σ h kPos kNeg : ℝ → ℝ}
    {α β θ x : ℝ} (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg)
    (hab : α < β) (hθ : 0 < θ) (hx : x ∈ Icc α β) :
    slPiecewiseValueDeriv b σ h kPos kNeg α β θ x = slValueDeriv b σ h kPos kNeg α β θ x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hαx
  · rw [slPiecewiseValueDeriv_of_le_left _ _ _ _ _ le_rfl, slValueDeriv_left h1 h2 hab hθ]
  · rcases lt_or_eq_of_le hx.2 with hxβ | rfl
    · exact slPiecewiseValueDeriv_of_mem_Ioo _ _ _ _ _ ⟨hαx, hxβ⟩
    · rw [slPiecewiseValueDeriv_of_right_le _ _ _ _ _ hab le_rfl,
        slValueDeriv_right h1 h2 hab hθ]

/-- Piecewise-$C^2$ Sturm–Liouville value function $w(x) = \int_0^x w'(y)\,\mathrm{d}y$
normalized by $w(0) = 0$. -/
@[nolint defsWithUnderscore]
noncomputable def slPiecewiseValue (b σ h kPos kNeg : ℝ → ℝ) (α β θ x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, slPiecewiseValueDeriv b σ h kPos kNeg α β θ y

theorem slPiecewiseValue_def (b σ h kPos kNeg : ℝ → ℝ) (α β θ : ℝ) :
    slPiecewiseValue b σ h kPos kNeg α β θ =
      fun x ↦ ∫ y in (0 : ℝ)..x, slPiecewiseValueDeriv b σ h kPos kNeg α β θ y := by rfl

@[simp, grind =]
theorem slPiecewiseValue_apply (b σ h kPos kNeg : ℝ → ℝ) (α β θ x : ℝ) :
    slPiecewiseValue b σ h kPos kNeg α β θ x =
      ∫ y in (0 : ℝ)..x, slPiecewiseValueDeriv b σ h kPos kNeg α β θ y := by rfl

/-- Global continuity of `slPiecewiseValueDeriv` under `Assumption1` and `Assumption2`. -/
theorem continuous_slPiecewiseValueDeriv {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    Continuous (slPiecewiseValueDeriv b σ h kPos kNeg α β θ) := by
  have hc1 : ContinuousOn (slPiecewiseValueDeriv b σ h kPos kNeg α β θ) (Iic α) :=
    h2.continuous_kPos.neg.continuousOn.congr fun x hx ↦
      slPiecewiseValueDeriv_of_le_left _ _ _ _ _ hx
  have hc2 : ContinuousOn (slPiecewiseValueDeriv b σ h kPos kNeg α β θ) (Icc α β) :=
    (slValueDeriv_contDiffOn h1 h2 hab hθ).continuousOn.congr fun x hx ↦
      slPiecewiseValueDeriv_eq_slValueDeriv_of_mem_Icc h1 h2 hab hθ hx
  have hc3 : ContinuousOn (slPiecewiseValueDeriv b σ h kPos kNeg α β θ) (Ici β) :=
    h2.continuous_kNeg.continuousOn.congr fun x hx ↦
      slPiecewiseValueDeriv_of_right_le _ _ _ _ _ hab hx
  have hc12 : ContinuousOn (slPiecewiseValueDeriv b σ h kPos kNeg α β θ) (Iic α ∪ Icc α β) :=
    hc1.union_of_isClosed hc2 isClosed_Iic isClosed_Icc
  have h123 : ContinuousOn (slPiecewiseValueDeriv b σ h kPos kNeg α β θ)
      ((Iic α ∪ Icc α β) ∪ Ici β) :=
    hc12.union_of_isClosed hc3 (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  have huniv : (Iic α ∪ Icc α β) ∪ Ici β = univ := by
    ext x
    simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    rcases le_total x α with hα | hα
    · exact Or.inl (Or.inl hα)
    · rcases le_total x β with hβ | hβ
      · exact Or.inl (Or.inr ⟨hα, hβ⟩)
      · exact Or.inr hβ
  rw [huniv] at h123
  exact continuousOn_univ.mp h123

/-- Everywhere derivative of `slPiecewiseValue` is `slPiecewiseValueDeriv`. -/
theorem hasDerivAt_slPiecewiseValue {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ)
    (x : ℝ) :
    HasDerivAt (slPiecewiseValue b σ h kPos kNeg α β θ)
      (slPiecewiseValueDeriv b σ h kPos kNeg α β θ x) x := by
  have hc := continuous_slPiecewiseValueDeriv h1 h2 hab hθ
  simpa only [slPiecewiseValue_def] using
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter volume (𝓝 x)) hc.continuousAt

theorem deriv_slPiecewiseValue {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    deriv (slPiecewiseValue b σ h kPos kNeg α β θ) =
      slPiecewiseValueDeriv b σ h kPos kNeg α β θ :=
  funext fun x ↦ (hasDerivAt_slPiecewiseValue h1 h2 hab hθ x).deriv

/-- Global $C^1(\mathbb{R})$ regularity of `slPiecewiseValue`. -/
theorem contDiff_one_slPiecewiseValue {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    ContDiff ℝ 1 (slPiecewiseValue b σ h kPos kNeg α β θ) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun x ↦ (hasDerivAt_slPiecewiseValue h1 h2 hab hθ x).differentiableAt, by
    rw [deriv_slPiecewiseValue h1 h2 hab hθ]
    exact continuous_slPiecewiseValueDeriv h1 h2 hab hθ⟩

/-- $C^2$ regularity of `slPiecewiseValue` on $\mathbb{R} \setminus \{\alpha, \beta\}$. -/
theorem contDiffOn_two_slPiecewiseValue {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    ContDiffOn ℝ 2 (slPiecewiseValue b σ h kPos kNeg α β θ) (({α, β} : Finset ℝ) : Set ℝ)ᶜ := by
  let U : Set ℝ := (({α, β} : Finset ℝ) : Set ℝ)ᶜ
  have hU : IsOpen U := (Finset.finite_toSet ({α, β} : Finset ℝ)).isClosed.isOpen_compl
  have hdw_eq := deriv_slPiecewiseValue h1 h2 hab hθ
  have hdiff : DifferentiableOn ℝ (slPiecewiseValue b σ h kPos kNeg α β θ) U :=
    (show Differentiable ℝ (slPiecewiseValue b σ h kPos kNeg α β θ) from
      fun x ↦ (hasDerivAt_slPiecewiseValue h1 h2 hab hθ x).differentiableAt).differentiableOn
  have hcd1 : ContDiffOn ℝ 1 (slPiecewiseValueDeriv b σ h kPos kNeg α β θ) U := by
    intro x hx
    have hx_ne : x ≠ α ∧ x ≠ β := by
      simpa [U, Finset.coe_insert, Finset.coe_singleton, not_or] using hx
    rcases lt_or_gt_of_ne hx_ne.1 with hlt | hgt
    · have hev : slPiecewiseValueDeriv b σ h kPos kNeg α β θ =ᶠ[𝓝 x] fun y ↦ -kPos y :=
        Filter.mem_of_superset (isOpen_Iio.mem_nhds hlt) fun y hy ↦
          slPiecewiseValueDeriv_of_le_left _ _ _ _ _ (le_of_lt hy)
      exact (((h2.contDiff_kPos.of_le one_le_two).neg.contDiffAt).congr_of_eventuallyEq
        hev).contDiffWithinAt
    · rcases lt_or_gt_of_ne hx_ne.2 with hltβ | hgtβ
      · have hev : slPiecewiseValueDeriv b σ h kPos kNeg α β θ =ᶠ[𝓝 x]
            slValueDeriv b σ h kPos kNeg α β θ :=
          Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hgt, hltβ⟩) fun y hy ↦
            slPiecewiseValueDeriv_of_mem_Ioo _ _ _ _ _ hy
        have hcat := ((slValueDeriv_contDiffOn h1 h2 hab hθ).of_le one_le_two).contDiffAt
          (Icc_mem_nhds hgt hltβ)
        exact (hcat.congr_of_eventuallyEq hev).contDiffWithinAt
      · have hev : slPiecewiseValueDeriv b σ h kPos kNeg α β θ =ᶠ[𝓝 x] kNeg :=
          Filter.mem_of_superset (isOpen_Ioi.mem_nhds hgtβ) fun y hy ↦
            slPiecewiseValueDeriv_of_right_le _ _ _ _ _ hab (le_of_lt hy)
        exact (((h2.contDiff_kNeg.of_le one_le_two).contDiffAt).congr_of_eventuallyEq
          hev).contDiffWithinAt
  have hdw_within : ContDiffOn ℝ 1 (derivWithin (slPiecewiseValue b σ h kPos kNeg α β θ) U) U := by
    refine hcd1.congr fun x hx ↦ ?_
    rw [derivWithin_of_isOpen hU hx, hdw_eq]
  exact (contDiffOn_succ_iff_derivWithin (n := (1 : WithTop ℕ∞)) hU.uniqueDiffOn).2
    ⟨hdiff, by simp, hdw_within⟩

theorem deriv_deriv_slPiecewiseValue_of_lt_left {b σ h kPos kNeg : ℝ → ℝ} {α β θ x : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ)
    (hx : x < α) :
    deriv (deriv (slPiecewiseValue b σ h kPos kNeg α β θ)) x = -deriv kPos x := by
  rw [deriv_slPiecewiseValue h1 h2 hab hθ]
  have hev : slPiecewiseValueDeriv b σ h kPos kNeg α β θ =ᶠ[𝓝 x] fun y ↦ -kPos y :=
    Filter.mem_of_superset (isOpen_Iio.mem_nhds hx) fun y hy ↦
      slPiecewiseValueDeriv_of_le_left _ _ _ _ _ (le_of_lt hy)
  rw [hev.deriv_eq, deriv.fun_neg]

theorem deriv_deriv_slPiecewiseValue_of_mem_Ioo {b σ h kPos kNeg : ℝ → ℝ} {α β θ x : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ)
    (hx : x ∈ Ioo α β) :
    deriv (deriv (slPiecewiseValue b σ h kPos kNeg α β θ)) x =
      deriv (slValueDeriv b σ h kPos kNeg α β θ) x := by
  rw [deriv_slPiecewiseValue h1 h2 hab hθ]
  have hev : slPiecewiseValueDeriv b σ h kPos kNeg α β θ =ᶠ[𝓝 x]
      slValueDeriv b σ h kPos kNeg α β θ :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun y hy ↦
      slPiecewiseValueDeriv_of_mem_Ioo _ _ _ _ _ hy
  exact hev.deriv_eq

theorem deriv_deriv_slPiecewiseValue_of_right_lt {b σ h kPos kNeg : ℝ → ℝ} {α β θ x : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ)
    (hx : β < x) :
    deriv (deriv (slPiecewiseValue b σ h kPos kNeg α β θ)) x = deriv kNeg x := by
  rw [deriv_slPiecewiseValue h1 h2 hab hθ]
  have hev : slPiecewiseValueDeriv b σ h kPos kNeg α β θ =ᶠ[𝓝 x] kNeg :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds hx) fun y hy ↦
      slPiecewiseValueDeriv_of_right_le _ _ _ _ _ hab (le_of_lt hy)
  exact hev.deriv_eq

/-- Compact-interval bound on the second derivative of `slPiecewiseValue` off $\{\alpha, \beta\}$.
-/
theorem exists_bound_deriv_deriv_slPiecewiseValue {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ)
    (R : ℝ) :
    ∃ C : ℝ, ∀ x ∈ Icc (-R) R, x ∉ (({α, β} : Finset ℝ) : Set ℝ) →
      |deriv (deriv (slPiecewiseValue b σ h kPos kNeg α β θ)) x| ≤ C := by
  have hdkPos : Continuous (deriv kPos) := (h2.contDiff_kPos.deriv' (n := 1)).continuous
  have hdkNeg : Continuous (deriv kNeg) := (h2.contDiff_kNeg.deriv' (n := 1)).continuous
  have hdv : ContinuousOn (deriv (slValueDeriv b σ h kPos kNeg α β θ)) (Icc α β) :=
    (contDiffOn_one_deriv_slValueDeriv h1 h2 hab hθ).continuousOn
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hdkPos.continuousOn (s := Icc (-R) R))
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hdkNeg.continuousOn (s := Icc (-R) R))
  obtain ⟨C3, hC3⟩ := isCompact_Icc.exists_bound_of_continuousOn hdv
  refine ⟨max C1 (max C2 C3), fun x hx hnot ↦ ?_⟩
  have hx_ne : x ≠ α ∧ x ≠ β := by
    simpa [Finset.coe_insert, Finset.coe_singleton, not_or] using hnot
  rcases lt_or_gt_of_ne hx_ne.1 with hlt | hgt
  · rw [deriv_deriv_slPiecewiseValue_of_lt_left h1 h2 hab hθ hlt, abs_neg]
    exact le_trans (by simpa only [Real.norm_eq_abs] using hC1 x hx) (le_max_left _ _)
  · rcases lt_or_gt_of_ne hx_ne.2 with hltβ | hgtβ
    · rw [deriv_deriv_slPiecewiseValue_of_mem_Ioo h1 h2 hab hθ ⟨hgt, hltβ⟩]
      exact le_trans (by simpa only [Real.norm_eq_abs] using hC3 x ⟨hgt.le, hltβ.le⟩)
        ((le_max_right _ _).trans (le_max_right _ _))
    · rw [deriv_deriv_slPiecewiseValue_of_right_lt h1 h2 hab hθ hgtβ]
      exact le_trans (by simpa only [Real.norm_eq_abs] using hC2 x hx)
        ((le_max_left _ _).trans (le_max_right _ _))

/-- Global uniform bound on `deriv (slPiecewiseValue ...)`. -/
theorem exists_bound_deriv_slPiecewiseValue {b σ h kPos kNeg : ℝ → ℝ} {α β θ : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |deriv (slPiecewiseValue b σ h kPos kNeg α β θ) x| ≤ C := by
  obtain ⟨K, hK, hk_bd⟩ := h2.exists_k_bound
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (slValueDeriv_contDiffOn h1 h2 hab hθ).continuousOn
  refine ⟨max K M, lt_of_lt_of_le hK (le_max_left _ _), fun x ↦ ?_⟩
  rw [deriv_slPiecewiseValue h1 h2 hab hθ, slPiecewiseValueDeriv_apply]
  split_ifs with h1x h2x
  · rw [abs_neg, abs_of_pos (hk_bd x).1]
    exact (hk_bd x).2.1.le.trans (le_max_left _ _)
  · have hx_mem : x ∈ Icc α β := ⟨le_of_not_ge h1x, h2x.le⟩
    exact le_trans (by simpa only [Real.norm_eq_abs] using hM x hx_mem) (le_max_right _ _)
  · rw [abs_of_pos (hk_bd x).2.2.1]
    exact (hk_bd x).2.2.2.le.trans (le_max_left _ _)

/-- Riccati ODE on $(\alpha, \beta)$ for `slPiecewiseValue`. -/
theorem slPiecewiseValue_riccati_of_mem_Ioo {b σ h kPos kNeg : ℝ → ℝ} {α β θ x : ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) (hab : α < β) (hθ : 0 < θ)
    (hx : x ∈ Ioo α β) :
    let w := slPiecewiseValue b σ h kPos kNeg α β θ
    (1 / 2) * σ x ^ 2 * deriv (deriv w) x +
      (1 / 2) * θ * (σ x * deriv w x) ^ 2 + b x * deriv w x +
      h x - slEigenvalue b σ h kPos kNeg α β θ = 0 := by
  dsimp only
  rw [deriv_deriv_slPiecewiseValue_of_mem_Ioo h1 h2 hab hθ hx,
    deriv_slPiecewiseValue h1 h2 hab hθ, slPiecewiseValueDeriv_of_mem_Ioo _ _ _ _ _ hx]
  exact slValueDeriv_riccati h1 h2 hab hθ (Ioo_subset_Icc_self hx)

end PiecewiseValue

/-! ### 2. General Itô–Tanaka Cost Identities (Eq. (36)) -/

section ItoTanakaCost

private lemma measurable_of_isCagladBVZero_path {f : ℝ≥0 → ℝ} (hf : IsCagladBVZero f) :
    Measurable f := by
  have heq : f = fun t ↦ cagladPosPart f t - cagladNegPart f t :=
    funext fun t ↦ (cagladPosPart_sub_cagladNegPart f t).symm
  rw [heq]
  exact (monotone_cagladPosPart hf.locallyBoundedVariationOn).measurable.sub
    (monotone_cagladNegPart hf.locallyBoundedVariationOn).measurable

private lemma integrableOn_comp_Ioc_of_bdd {μ : Measure ℝ≥0} {X : ℝ≥0 → ℝ} {g : ℝ → ℝ}
    {T : ℝ≥0} (hμ : μ (Ioc 0 T) ≠ ∞) (hXm : Measurable X) (hg : Continuous g)
    {B : ℝ} (hB : ∀ s ∈ Icc 0 T, |X s| ≤ B) :
    IntegrableOn (fun s ↦ g (X s)) (Ioc 0 T) μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc (-B) B))
  refine Integrable.mono' (integrableOn_const (C := max C 0) hμ)
    (hg.measurable.comp hXm).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  have hmem : X s ∈ Icc (-B) B := abs_le.mp (hB s ⟨zero_le, hs.2⟩)
  exact (hC (X s) hmem).trans (le_max_left _ _)

private lemma summable_ite_lt_of_summable_ite_le {f : ℝ≥0 → ℝ} (T : ℝ≥0)
    (h : Summable (fun s : ℝ≥0 ↦ if s ≤ T then f s else 0)) :
    Summable (fun s : ℝ≥0 ↦ if s < T then f s else 0) := by
  have hT : Summable (fun s : ℝ≥0 ↦ if s = T then f T else 0) :=
    summable_of_ne_finset_zero (s := {T}) fun s hs ↦
      ite_eq_right_iff.mpr fun heq ↦ absurd (Finset.mem_singleton.mpr heq) hs
  refine (h.sub hT).congr fun s ↦ ?_
  rcases lt_trichotomy s T with hlt | rfl | hgt
  · simp [hlt, hlt.le, hlt.ne]
  · simp
  · simp [not_le.mpr hgt, not_lt.mpr hgt.le, hgt.ne']

private lemma tsum_ite_le_eq_lt_add {f : ℝ≥0 → ℝ} (T : ℝ≥0)
    (h : Summable (fun s : ℝ≥0 ↦ if s ≤ T then f s else 0)) :
    (∑' s : ℝ≥0, if s ≤ T then f s else 0) =
      (∑' s : ℝ≥0, if s < T then f s else 0) + f T := by
  have hlt := summable_ite_lt_of_summable_ite_le T h
  have hT : Summable (fun s : ℝ≥0 ↦ if s = T then f s else 0) :=
    summable_of_ne_finset_zero (s := {T}) fun s hs ↦
      ite_eq_right_iff.mpr fun heq ↦ absurd (Finset.mem_singleton.mpr heq) hs
  have hpt : (fun s : ℝ≥0 ↦ if s ≤ T then f s else 0) =
      fun s ↦ (if s < T then f s else 0) + (if s = T then f s else 0) := by
    ext s
    rcases lt_trichotomy s T with hlt' | rfl | hgt
    · simp [hlt', hlt'.le, hlt'.ne]
    · simp
    · simp [not_le.mpr hgt, not_lt.mpr hgt.le, hgt.ne']
  rw [hpt, hlt.tsum_add hT, tsum_ite_eq]

/-- General piecewise-$C^2$ Itô–Tanaka total-cost identity (eq. (36)): for any
controlled state `X = Y + ξ` and any $C^1$ function `w` that is $C^2$ off a finite set `S` with
locally bounded second derivative off `S`, the sum of `totalCost` and `w(X_{T+})` decomposes into
$\lambda T + w(x) - \frac{1}{2}\theta \langle M \rangle_T + M_T$ plus the five variational
integral/jump terms. -/
theorem itoTanaka_totalCost_indist
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : IsFilteredPreBrownianReal ℱ W P}
    {b σ h kPos kNeg : ℝ → ℝ} {x : ℝ} {ξ Y X : ℝ≥0 → Ω → ℝ}
    (hc : IsControlledState hW b σ x ξ Y X)
    (hh : Continuous h) (hkPos : Continuous kPos) (hkNeg : Continuous kNeg)
    {w : ℝ → ℝ} (hw₁ : ContDiff ℝ 1 w) (S : Finset ℝ) (hw₂ : ContDiffOn ℝ 2 w (S : Set ℝ)ᶜ)
    (hw₂_bdd : ∀ R : ℝ, ∃ C : ℝ, ∀ y ∈ Icc (-R) R, y ∉ (S : Set ℝ) → |deriv (deriv w) y| ≤ C)
    (θ lam : ℝ) :
    let M : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv w (X s ω) * σ (X s ω)
    (fun T ω ↦ totalCost h kPos kNeg ξ hc.isCagladBVZero X T ω +
      w (Y T ω + Function.rightLim (fun u ↦ ξ u ω) T)) ≡ᵐ[P] fun T ω ↦
      lam * (T : ℝ) + w x - (1 / 2) * θ * itoQuadVar M T ω + hW.localItoIntegral M T ω +
        (∫ s in Ioc 0 T, ((1 / 2) * (S : Set ℝ)ᶜ.indicator (deriv (deriv w)) (X s ω) *
            σ (X s ω) ^ 2 + b (X s ω) * deriv w (X s ω) +
            (1 / 2) * θ * (σ (X s ω) * deriv w (X s ω)) ^ 2 + h (X s ω) - lam) ∂nnvolume) +
        (∫ s in Ioc 0 T, (kPos (X s ω) + deriv w (X s ω))
          ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hc.isCagladBVZero ω)).measure) +
        (∫ s in Ioc 0 T, (kNeg (X s ω) - deriv w (X s ω))
          ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hc.isCagladBVZero ω)).measure) +
        (∑' s : ℝ≥0, if s ≤ T then
          ∫ r in (0 : ℝ)..cagladJumpPos (fun u ↦ ξ u ω) s,
            (kPos (X s ω + r) + deriv w (X s ω + r)) else 0) +
        (∑' s : ℝ≥0, if s ≤ T then
          ∫ r in (0 : ℝ)..cagladJumpNeg (fun u ↦ ξ u ω) s,
            (kNeg (X s ω - r) - deriv w (X s ω - r)) else 0) := by
  have hXeq : X = Y + ξ := hc.eq_add
  subst hXeq
  have hdw_cont : Continuous (deriv w) := hw₁.continuous_deriv le_rfl
  have hg₂_meas : Measurable ((S : Set ℝ)ᶜ.indicator (deriv (deriv w))) :=
    (measurable_deriv _).indicator S.measurableSet.compl
  have hg₂_bdd : ∀ R : ℝ, ∃ C : ℝ, ∀ y ∈ Icc (-R) R,
      |(S : Set ℝ)ᶜ.indicator (deriv (deriv w)) y| ≤ C := fun R ↦ by
    obtain ⟨C, hC⟩ := hw₂_bdd R
    refine ⟨max C 0, fun y hy ↦ ?_⟩
    by_cases hyS : y ∈ (S : Set ℝ)
    · simp [hyS]
    · rw [indicator_of_mem (show y ∈ (S : Set ℝ)ᶜ from hyS)]
      exact (hC y hy hyS).trans (le_max_left _ _)
  have hY := hc.isItoProcess
  have hM_loc : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ deriv w (Y s ω + ξ s ω) * σ (Y s ω + ξ s ω)) :=
    locallyBrownianIntegrable_comp_add_caglad_mul hdw_cont hY.isStronglyPredictable_X
      hY.ae_continuous_X hc.stronglyAdapted_control hc.isCagladBVZero
      hY.locallyBrownianIntegrable_diff
  have hdrift_int := ae_integrableOn_add_caglad_drift hY.isStronglyPredictable_X
    hY.ae_continuous_X hY.ae_integrableOn_drift hY.locallyBrownianIntegrable_diff
    hc.stronglyAdapted_control hc.isCagladBVZero hdw_cont hg₂_meas hg₂_bdd
  have hito := hY.comp_piecewiseContDiff_add_caglad_rightLim_jumpIntegral_indist
    hc.stronglyAdapted_control hc.isCagladBVZero hw₁ S hw₂ hw₂_bdd
  filter_upwards [hito, hc.init_ae, hY.ae_continuous_X,
    ae_bdd_abs_add_caglad hY.ae_continuous_X hc.isCagladBVZero,
    hdrift_int, hM_loc.ae_integrableOn_sq] with ω hitoω hy0 hcY hB hdi hMsq T
  obtain ⟨B, _, hBbd⟩ := hB T
  have hXm : Measurable (fun s ↦ Y s ω + ξ s ω) :=
    hcY.measurable.add (measurable_of_isCagladBVZero_path (hc.isCagladBVZero ω))
  have hXbd_set : Bornology.IsBounded ((fun s ↦ Y s ω + ξ s ω) '' Icc 0 T) :=
    Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨B, by
      rintro _ ⟨s, hs, rfl⟩
      simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using (hBbd s hs).1⟩
  have hnn_fin : nnvolume (Ioc 0 T) ≠ ∞ := by
    rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top
  have hInt_h : IntegrableOn (fun s ↦ h (Y s ω + ξ s ω)) (Ioc 0 T) nnvolume :=
    integrableOn_comp_Ioc_of_bdd hnn_fin hXm hh fun s hs ↦ (hBbd s hs).1
  have hInt_lam : IntegrableOn (fun _ : ℝ≥0 ↦ lam) (Ioc 0 T) nnvolume :=
    integrableOn_const hnn_fin
  have hInt_qv : IntegrableOn
      (fun s ↦ (1 / 2) * θ * (σ (Y s ω + ξ s ω) * deriv w (Y s ω + ξ s ω)) ^ 2)
      (Ioc 0 T) nnvolume := by
    have hsq : IntegrableOn
        (fun s ↦ (σ (Y s ω + ξ s ω) * deriv w (Y s ω + ξ s ω)) ^ 2) (Ioc 0 T) nnvolume :=
      (hMsq T).congr_fun (fun s _ ↦ by dsimp only; ring) measurableSet_Ioc
    exact hsq.const_mul ((1 / 2) * θ)
  have hInt_leb :
      (∫ s in Ioc 0 T, h (Y s ω + ξ s ω) ∂nnvolume) +
        (∫ s in Ioc 0 T, (deriv w (Y s ω + ξ s ω) * b (Y s ω + ξ s ω) +
          (1 / 2) * (S : Set ℝ)ᶜ.indicator (deriv (deriv w)) (Y s ω + ξ s ω) *
            σ (Y s ω + ξ s ω) ^ 2) ∂nnvolume) =
        lam * (T : ℝ) -
          (1 / 2) * θ * itoQuadVar (fun s ω ↦ deriv w (Y s ω + ξ s ω) * σ (Y s ω + ξ s ω)) T ω +
          ∫ s in Ioc 0 T, ((1 / 2) * (S : Set ℝ)ᶜ.indicator (deriv (deriv w)) (Y s ω + ξ s ω) *
              σ (Y s ω + ξ s ω) ^ 2 + b (Y s ω + ξ s ω) * deriv w (Y s ω + ξ s ω) +
              (1 / 2) * θ * (σ (Y s ω + ξ s ω) * deriv w (Y s ω + ξ s ω)) ^ 2 +
              h (Y s ω + ξ s ω) - lam) ∂nnvolume := by
    have hlam_eq : ∫ _ in Ioc 0 T, lam ∂nnvolume = lam * (T : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
        ENNReal.coe_toReal, mul_comm]
    have hqv_eq : ∫ s in Ioc 0 T,
        (1 / 2) * θ * (σ (Y s ω + ξ s ω) * deriv w (Y s ω + ξ s ω)) ^ 2 ∂nnvolume =
        (1 / 2) * θ * itoQuadVar (fun s ω ↦ deriv w (Y s ω + ξ s ω) * σ (Y s ω + ξ s ω)) T ω := by
      rw [integral_const_mul, itoQuadVar_apply]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
    have hcomb :
        (∫ s in Ioc 0 T, ((1 / 2) * (S : Set ℝ)ᶜ.indicator (deriv (deriv w)) (Y s ω + ξ s ω) *
            σ (Y s ω + ξ s ω) ^ 2 + b (Y s ω + ξ s ω) * deriv w (Y s ω + ξ s ω) +
            (1 / 2) * θ * (σ (Y s ω + ξ s ω) * deriv w (Y s ω + ξ s ω)) ^ 2 +
            h (Y s ω + ξ s ω) - lam) ∂nnvolume) =
        ((∫ s in Ioc 0 T, (deriv w (Y s ω + ξ s ω) * b (Y s ω + ξ s ω) +
            (1 / 2) * (S : Set ℝ)ᶜ.indicator (deriv (deriv w)) (Y s ω + ξ s ω) *
              σ (Y s ω + ξ s ω) ^ 2) ∂nnvolume) +
          (∫ s in Ioc 0 T, (1 / 2) * θ *
            (σ (Y s ω + ξ s ω) * deriv w (Y s ω + ξ s ω)) ^ 2 ∂nnvolume) +
          (∫ s in Ioc 0 T, h (Y s ω + ξ s ω) ∂nnvolume)) -
          ∫ _ in Ioc 0 T, lam ∂nnvolume := by
      have hdiT : IntegrableOn
          (fun s ↦ deriv w (Y s ω + ξ s ω) * b (Y s ω + ξ s ω) +
            (1 / 2) * (S : Set ℝ)ᶜ.indicator (deriv (deriv w)) (Y s ω + ξ s ω) *
              σ (Y s ω + ξ s ω) ^ 2) (Ioc 0 T) nnvolume := by
        simpa only [Pi.add_apply] using hdi T
      have h12 : IntegrableOn
          (fun s ↦ deriv w (Y s ω + ξ s ω) * b (Y s ω + ξ s ω) +
            (1 / 2) * (S : Set ℝ)ᶜ.indicator (deriv (deriv w)) (Y s ω + ξ s ω) *
              σ (Y s ω + ξ s ω) ^ 2 +
            (1 / 2) * θ * (σ (Y s ω + ξ s ω) * deriv w (Y s ω + ξ s ω)) ^ 2)
          (Ioc 0 T) nnvolume := hdiT.add hInt_qv
      have h123 : IntegrableOn
          (fun s ↦ deriv w (Y s ω + ξ s ω) * b (Y s ω + ξ s ω) +
            (1 / 2) * (S : Set ℝ)ᶜ.indicator (deriv (deriv w)) (Y s ω + ξ s ω) *
              σ (Y s ω + ξ s ω) ^ 2 +
            (1 / 2) * θ * (σ (Y s ω + ξ s ω) * deriv w (Y s ω + ξ s ω)) ^ 2 +
            h (Y s ω + ξ s ω))
          (Ioc 0 T) nnvolume := h12.add hInt_h
      rw [← integral_add hdiT hInt_qv, ← integral_add h12 hInt_h,
        ← integral_sub h123 hInt_lam]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
    rw [hcomb, hlam_eq, hqv_eq]
    ring
  have hμPos_fin :
      (cagladContPosStieltjes (fun u ↦ ξ u ω) (hc.isCagladBVZero ω)).measure (Ioc 0 T) ≠ ∞ := by
    rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_lt_top.ne
  have hμNeg_fin :
      (cagladContNegStieltjes (fun u ↦ ξ u ω) (hc.isCagladBVZero ω)).measure (Ioc 0 T) ≠ ∞ := by
    rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_lt_top.ne
  have hContPos :
      (∫ s in Ioc 0 T, kPos (Y s ω + ξ s ω)
          ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hc.isCagladBVZero ω)).measure) +
        (∫ s in Ioc 0 T, deriv w (Y s ω + ξ s ω)
          ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hc.isCagladBVZero ω)).measure) =
      ∫ s in Ioc 0 T, (kPos (Y s ω + ξ s ω) + deriv w (Y s ω + ξ s ω))
        ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hc.isCagladBVZero ω)).measure :=
    (integral_add
      (integrableOn_comp_Ioc_of_bdd hμPos_fin hXm hkPos fun s hs ↦ (hBbd s hs).1)
      (integrableOn_comp_Ioc_of_bdd hμPos_fin hXm hdw_cont fun s hs ↦ (hBbd s hs).1)).symm
  have hContNeg :
      (∫ s in Ioc 0 T, kNeg (Y s ω + ξ s ω)
          ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hc.isCagladBVZero ω)).measure) -
        (∫ s in Ioc 0 T, deriv w (Y s ω + ξ s ω)
          ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hc.isCagladBVZero ω)).measure) =
      ∫ s in Ioc 0 T, (kNeg (Y s ω + ξ s ω) - deriv w (Y s ω + ξ s ω))
        ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hc.isCagladBVZero ω)).measure :=
    (integral_sub
      (integrableOn_comp_Ioc_of_bdd hμNeg_fin hXm hkNeg fun s hs ↦ (hBbd s hs).1)
      (integrableOn_comp_Ioc_of_bdd hμNeg_fin hXm hdw_cont fun s hs ↦ (hBbd s hs).1)).symm
  have hJumpPos :
      (∑' s : ℝ≥0, if s ≤ T then
          ∫ r in (0 : ℝ)..cagladJumpPos (fun u ↦ ξ u ω) s, kPos (Y s ω + ξ s ω + r) else 0) +
        (∑' s : ℝ≥0, if s ≤ T then
          ∫ r in (0 : ℝ)..cagladJumpPos (fun u ↦ ξ u ω) s, deriv w (Y s ω + ξ s ω + r) else 0) =
      ∑' s : ℝ≥0, if s ≤ T then
        ∫ r in (0 : ℝ)..cagladJumpPos (fun u ↦ ξ u ω) s,
          (kPos (Y s ω + ξ s ω + r) + deriv w (Y s ω + ξ s ω + r)) else 0 := by
    rw [← (summable_ite_le_integral_cagladJumpPos_add (hc.isCagladBVZero ω) hkPos hXbd_set).tsum_add
      (summable_ite_le_integral_cagladJumpPos_add (hc.isCagladBVZero ω) hdw_cont hXbd_set)]
    congr 1 with s
    by_cases hs : s ≤ T
    · simp only [hs, ↓reduceIte]
      exact (intervalIntegral.integral_add
        ((hkPos.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
        ((hdw_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)).symm
    · simp [hs]
  have hJumpNeg :
      (∑' s : ℝ≥0, if s ≤ T then
          ∫ r in (0 : ℝ)..cagladJumpNeg (fun u ↦ ξ u ω) s, kNeg (Y s ω + ξ s ω - r) else 0) -
        (∑' s : ℝ≥0, if s ≤ T then
          ∫ r in (0 : ℝ)..cagladJumpNeg (fun u ↦ ξ u ω) s, deriv w (Y s ω + ξ s ω - r) else 0) =
      ∑' s : ℝ≥0, if s ≤ T then
        ∫ r in (0 : ℝ)..cagladJumpNeg (fun u ↦ ξ u ω) s,
          (kNeg (Y s ω + ξ s ω - r) - deriv w (Y s ω + ξ s ω - r)) else 0 := by
    rw [← (summable_ite_le_integral_cagladJumpNeg_sub (hc.isCagladBVZero ω) hkNeg hXbd_set).tsum_sub
      (summable_ite_le_integral_cagladJumpNeg_sub (hc.isCagladBVZero ω) hdw_cont hXbd_set)]
    congr 1 with s
    by_cases hs : s ≤ T
    · simp only [hs, ↓reduceIte]
      exact (intervalIntegral.integral_sub
        ((hkNeg.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
        ((hdw_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)).symm
    · simp [hs]
  rw [totalCost_apply, pathwiseTotalCost_apply, interventionPosCost_apply,
    interventionNegCost_apply, hitoω T, hy0]
  dsimp only [Pi.add_apply]
  linarith

private lemma tsum_ite_le_jumpPos_eq_lt_add {f X : ℝ≥0 → ℝ} {kPos dw : ℝ → ℝ} {T : ℝ≥0}
    (hf : IsCagladBVZero f) (hkPos : Continuous kPos) (hdw : Continuous dw)
    (hX : Bornology.IsBounded (X '' Icc 0 T)) :
    (∑' s : ℝ≥0, if s ≤ T then
        ∫ r in (0 : ℝ)..cagladJumpPos f s, (kPos (X s + r) + dw (X s + r)) else 0) =
      (∑' s : ℝ≥0, if s < T then
        ∫ r in (0 : ℝ)..cagladJumpPos f s, (kPos (X s + r) + dw (X s + r)) else 0) +
      ((∫ r in (0 : ℝ)..cagladJumpPos f T, kPos (X T + r)) +
        ∫ r in (0 : ℝ)..cagladJumpPos f T, dw (X T + r)) := by
  have hsum : Summable (fun s : ℝ≥0 ↦ if s ≤ T then
      ∫ r in (0 : ℝ)..cagladJumpPos f s, (kPos (X s + r) + dw (X s + r)) else 0) :=
    ((summable_ite_le_integral_cagladJumpPos_add hf hkPos hX).add
      (summable_ite_le_integral_cagladJumpPos_add hf hdw hX)).congr fun s ↦ by
        by_cases hs : s ≤ T
        · simp only [hs, ↓reduceIte]
          exact (intervalIntegral.integral_add
            ((hkPos.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
            ((hdw.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)).symm
        · simp [hs]
  rw [tsum_ite_le_eq_lt_add T hsum]
  congr 1
  exact intervalIntegral.integral_add
    ((hkPos.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
    ((hdw.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)

private lemma tsum_ite_le_jumpNeg_eq_lt_sub {f X : ℝ≥0 → ℝ} {kNeg dw : ℝ → ℝ} {T : ℝ≥0}
    (hf : IsCagladBVZero f) (hkNeg : Continuous kNeg) (hdw : Continuous dw)
    (hX : Bornology.IsBounded (X '' Icc 0 T)) :
    (∑' s : ℝ≥0, if s ≤ T then
        ∫ r in (0 : ℝ)..cagladJumpNeg f s, (kNeg (X s - r) - dw (X s - r)) else 0) =
      (∑' s : ℝ≥0, if s < T then
        ∫ r in (0 : ℝ)..cagladJumpNeg f s, (kNeg (X s - r) - dw (X s - r)) else 0) +
      ((∫ r in (0 : ℝ)..cagladJumpNeg f T, kNeg (X T - r)) -
        ∫ r in (0 : ℝ)..cagladJumpNeg f T, dw (X T - r)) := by
  have hsum : Summable (fun s : ℝ≥0 ↦ if s ≤ T then
      ∫ r in (0 : ℝ)..cagladJumpNeg f s, (kNeg (X s - r) - dw (X s - r)) else 0) :=
    ((summable_ite_le_integral_cagladJumpNeg_sub hf hkNeg hX).sub
      (summable_ite_le_integral_cagladJumpNeg_sub hf hdw hX)).congr fun s ↦ by
        by_cases hs : s ≤ T
        · simp only [hs, ↓reduceIte]
          exact (intervalIntegral.integral_sub
            ((hkNeg.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
            ((hdw.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)).symm
        · simp [hs]
  rw [tsum_ite_le_eq_lt_add T hsum]
  congr 1
  exact intervalIntegral.integral_sub
    ((hkNeg.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
    ((hdw.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)

private lemma itoTanaka_lt_alg {a wX wR base jP jN kP kN dP dN : ℝ}
    (h1 : a + wR = base + (jP + (kP + dP)) + (jN + (kN - dN)))
    (h2 : wR - wX = dP - dN) :
    a + wX = base + jP + jN + kP + kN := by
  linarith

/-- Global $C^2$ Itô–Tanaka total-cost identity evaluating at $w(X_T)$ (instead of $w(X_{T+})$)
with jump pairs summed over $s < T$ plus the terminal jump costs at $t = T$. -/
theorem itoTanaka_totalCost_contDiff_lt_indist
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : IsFilteredPreBrownianReal ℱ W P}
    {b σ h kPos kNeg : ℝ → ℝ} {x : ℝ} {ξ Y X : ℝ≥0 → Ω → ℝ}
    (hc : IsControlledState hW b σ x ξ Y X)
    (hh : Continuous h) (hkPos : Continuous kPos) (hkNeg : Continuous kNeg)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) (θ lam : ℝ) :
    let M : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv w (X s ω) * σ (X s ω)
    (fun T ω ↦ totalCost h kPos kNeg ξ hc.isCagladBVZero X T ω + w (X T ω)) ≡ᵐ[P] fun T ω ↦
      lam * (T : ℝ) + w x - (1 / 2) * θ * itoQuadVar M T ω + hW.localItoIntegral M T ω +
        (∫ s in Ioc 0 T, ((1 / 2) * σ (X s ω) ^ 2 * deriv (deriv w) (X s ω) +
            (1 / 2) * θ * (σ (X s ω) * deriv w (X s ω)) ^ 2 +
            b (X s ω) * deriv w (X s ω) + h (X s ω) - lam) ∂nnvolume) +
        (∫ s in Ioc 0 T, (kPos (X s ω) + deriv w (X s ω))
          ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hc.isCagladBVZero ω)).measure) +
        (∫ s in Ioc 0 T, (kNeg (X s ω) - deriv w (X s ω))
          ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hc.isCagladBVZero ω)).measure) +
        (∑' s : ℝ≥0, if s < T then
          ∫ r in (0 : ℝ)..cagladJumpPos (fun u ↦ ξ u ω) s,
            (kPos (X s ω + r) + deriv w (X s ω + r)) else 0) +
        (∑' s : ℝ≥0, if s < T then
          ∫ r in (0 : ℝ)..cagladJumpNeg (fun u ↦ ξ u ω) s,
            (kNeg (X s ω - r) - deriv w (X s ω - r)) else 0) +
        (∫ r in (0 : ℝ)..cagladJumpPos (fun u ↦ ξ u ω) T, kPos (X T ω + r)) +
        (∫ r in (0 : ℝ)..cagladJumpNeg (fun u ↦ ξ u ω) T, kNeg (X T ω - r)) := by
  have hw₁ : ContDiff ℝ 1 w := hw.of_le one_le_two
  have hdw_cont : Continuous (deriv w) := hw₁.continuous_deriv le_rfl
  have hdw2_cont : Continuous (deriv (deriv w)) := (hw.deriv' (n := 1)).continuous_deriv le_rfl
  have hdw2_bdd : ∀ R : ℝ, ∃ C : ℝ, ∀ y ∈ Icc (-R) R, y ∉ ((∅ : Finset ℝ) : Set ℝ) →
      |deriv (deriv w) y| ≤ C := fun R ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hdw2_cont.continuousOn (s := Icc (-R) R))
    exact ⟨C, fun y hy _ ↦ by simpa only [Real.norm_eq_abs] using hC y hy⟩
  have hbase := itoTanaka_totalCost_indist hc hh hkPos hkNeg hw₁ ∅ hw.contDiffOn hdw2_bdd θ lam
  filter_upwards [hbase, ae_bdd_abs_add_caglad hc.isItoProcess.ae_continuous_X hc.isCagladBVZero]
    with ω hω hB T
  obtain ⟨B, _, hBbd⟩ := hB T
  have hXeq : ∀ s, X s ω = Y s ω + ξ s ω := fun s ↦ by rw [hc.eq_add]; rfl
  have hXbd_set : Bornology.IsBounded ((fun s ↦ X s ω) '' Icc 0 T) :=
    Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨B, by
      rintro _ ⟨s, hs, rfl⟩
      dsimp only
      rw [hXeq s]
      simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using (hBbd s hs).1⟩
  have hsplitP := tsum_ite_le_jumpPos_eq_lt_add (hc.isCagladBVZero ω) hkPos hdw_cont hXbd_set
  have hsplitN := tsum_ite_le_jumpNeg_eq_lt_sub (hc.isCagladBVZero ω) hkNeg hdw_cont hXbd_set
  have hjumpT := sub_eq_integral_cagladJumpPos_sub_integral_cagladJumpNeg hw₁
    (fun u ↦ ξ u ω) (X T ω) T
  have hright : X T ω + cagladJump (fun u ↦ ξ u ω) T =
      Y T ω + Function.rightLim (fun u ↦ ξ u ω) T := by
    rw [hXeq T, cagladJump_apply]; ring
  rw [hright] at hjumpT
  have hleb : (∫ s in Ioc 0 T, ((1 / 2) *
      ((∅ : Finset ℝ) : Set ℝ)ᶜ.indicator (deriv (deriv w)) (X s ω) * σ (X s ω) ^ 2 +
      b (X s ω) * deriv w (X s ω) +
      (1 / 2) * θ * (σ (X s ω) * deriv w (X s ω)) ^ 2 + h (X s ω) - lam) ∂nnvolume) =
      ∫ s in Ioc 0 T, ((1 / 2) * σ (X s ω) ^ 2 * deriv (deriv w) (X s ω) +
        (1 / 2) * θ * (σ (X s ω) * deriv w (X s ω)) ^ 2 +
        b (X s ω) * deriv w (X s ω) + h (X s ω) - lam) ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    simp only [Finset.coe_empty, compl_empty, indicator_univ]
    ring
  have hT := hω T
  rw [hleb, hsplitP, hsplitN] at hT
  exact itoTanaka_lt_alg hT hjumpT

end ItoTanakaCost

/-! ### 3. Canonical Two-Barrier Reflected Control $\xi^{\alpha, \beta}$ -/

section ReflectedControl

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {P : Measure Ω}

private noncomputable def reflectedRawX
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) : ℝ≥0 → Ω → ℝ :=
  (existsUnique_twoBarrierReflectedSDESolution_of_contDiff hW hcW hab
    h1.contDiff_drift h1.contDiff_diff x).choose

private noncomputable def reflectedRawY
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) : ℝ≥0 → Ω → ℝ :=
  (existsUnique_twoBarrierReflectedSDESolution_of_contDiff hW hcW hab
    h1.contDiff_drift h1.contDiff_diff x).choose_spec.choose

private noncomputable def reflectedRawEllPos
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) : ℝ≥0 → Ω → ℝ :=
  (existsUnique_twoBarrierReflectedSDESolution_of_contDiff hW hcW hab
    h1.contDiff_drift h1.contDiff_diff x).choose_spec.choose_spec.choose

private noncomputable def reflectedRawEllNeg
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) : ℝ≥0 → Ω → ℝ :=
  (existsUnique_twoBarrierReflectedSDESolution_of_contDiff hW hcW hab
    h1.contDiff_drift h1.contDiff_diff x).choose_spec.choose_spec.choose_spec.choose

private lemma reflectedRaw_isSol
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) :
    IsTwoBarrierReflectedSDESolution ℱ W P α β b σ x
      (reflectedRawX hW hcW h1 hab x) (reflectedRawY hW hcW h1 hab x)
      (reflectedRawEllPos hW hcW h1 hab x) (reflectedRawEllNeg hW hcW h1 hab x) :=
  (existsUnique_twoBarrierReflectedSDESolution_of_contDiff hW hcW hab
    h1.contDiff_drift h1.contDiff_diff x).choose_spec.choose_spec.choose_spec.choose_spec.1

/-- Canonical two-barrier reflected control $\xi^{\alpha, \beta}$ associated with $(\alpha, \beta)$
and initial state `x` (eqs. (33)–(34)). -/
@[nolint defsWithUnderscore]
noncomputable def reflectedControl
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) : ℝ≥0 → Ω → ℝ :=
  cagladTwoBarrierControl (reflectedRaw_isSol hW hcW h1 hab x)

/-- Canonical continuous Itô driver $Y^{\alpha, \beta}$ associated with `reflectedControl`. -/
@[nolint defsWithUnderscore]
noncomputable def reflectedDriver
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) : ℝ≥0 → Ω → ℝ :=
  cagladTwoBarrierDriver (reflectedRaw_isSol hW hcW h1 hab x)

/-- Canonical reflected state process $X^{\alpha, \beta} = Y^{\alpha, \beta} + \xi^{\alpha, \beta}$.
-/
@[nolint defsWithUnderscore]
noncomputable def reflectedState
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) : ℝ≥0 → Ω → ℝ :=
  cagladTwoBarrierState (reflectedRaw_isSol hW hcW h1 hab x)

theorem reflectedState_def
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) :
    reflectedState hW hcW h1 hab x =
      reflectedDriver hW hcW h1 hab x + reflectedControl hW hcW h1 hab x := by
  ext t ω
  exact cagladTwoBarrierState_apply (reflectedRaw_isSol hW hcW h1 hab x) t ω

@[simp, grind =]
theorem reflectedState_apply
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ)
    (t : ℝ≥0) (ω : Ω) :
    reflectedState hW hcW h1 hab x t ω =
      reflectedDriver hW hcW h1 hab x t ω + reflectedControl hW hcW h1 hab x t ω :=
  cagladTwoBarrierState_apply (reflectedRaw_isSol hW hcW h1 hab x) t ω

@[simp, grind =]
theorem reflectedControl_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) (ω : Ω) :
    reflectedControl hW hcW h1 hab x 0 ω = 0 :=
  cagladTwoBarrierControl_zero (reflectedRaw_isSol hW hcW h1 hab x) ω

@[simp, grind =]
theorem reflectedDriver_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) (ω : Ω) :
    reflectedDriver hW hcW h1 hab x 0 ω = x :=
  cagladTwoBarrierDriver_zero (reflectedRaw_isSol hW hcW h1 hab x) ω

@[grind =]
theorem reflectedState_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) (ω : Ω) :
    reflectedState hW hcW h1 hab x 0 ω = x := by
  rw [reflectedState_apply, reflectedDriver_zero, reflectedControl_zero, add_zero]

theorem isCagladBVZero_reflectedControl
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) (ω : Ω) :
    IsCagladBVZero (fun t ↦ reflectedControl hW hcW h1 hab x t ω) :=
  isCagladBVZero_cagladTwoBarrierControl (reflectedRaw_isSol hW hcW h1 hab x) ω

theorem reflectedControl_stronglyAdapted
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) :
    StronglyAdapted ℱ (reflectedControl hW hcW h1 hab x) :=
  cagladTwoBarrierControl_stronglyAdapted (reflectedRaw_isSol hW hcW h1 hab x) hnull

theorem reflectedJumpPos_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) :
    ∀ᵐ ω ∂P, cagladJumpPos (fun t ↦ reflectedControl hW hcW h1 hab x t ω) 0 = max 0 (α - x) :=
  cagladJumpPos_cagladTwoBarrierControl_zero (reflectedRaw_isSol hW hcW h1 hab x)

theorem reflectedJumpNeg_zero
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) :
    ∀ᵐ ω ∂P, cagladJumpNeg (fun t ↦ reflectedControl hW hcW h1 hab x t ω) 0 = max 0 (x - β) :=
  cagladJumpNeg_cagladTwoBarrierControl_zero (reflectedRaw_isSol hW hcW h1 hab x)

theorem reflectedJump_of_pos
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ)
    (ω : Ω) {t : ℝ≥0} (ht : 0 < t) :
    cagladJump (fun s ↦ reflectedControl hW hcW h1 hab x s ω) t = 0 :=
  cagladJump_cagladTwoBarrierControl_of_pos (reflectedRaw_isSol hW hcW h1 hab x) ω ht

theorem reflectedState_ae_mem_Icc_of_pos
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → reflectedState hW hcW h1 hab x t ω ∈ Icc α β :=
  cagladTwoBarrierState_ae_mem_Icc_of_pos (reflectedRaw_isSol hW hcW h1 hab x)

private lemma ae_reflectedState_eq_raw_of_pos
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      reflectedState hW hcW h1 hab x t ω = reflectedRawX hW hcW h1 hab x t ω := by
  let hsol := reflectedRaw_isSol hW hcW h1 hab x
  filter_upwards [cagladTwoBarrierDriver_ae_eq hsol, cagladTwoBarrierControl_ae_eq hsol,
    hsol.ae_eq_add_sub] with ω hdrv hctl hadd t ht
  rw [reflectedState_apply, reflectedDriver, reflectedControl, hdrv t, hctl t]
  simp only [ht.ne', ↓reduceIte]
  rw [hadd t]
  ring

/-- Boundary support: the continuous positive variation measure of
`reflectedControl` is supported on $\{t : X^{\alpha, \beta}_t = \alpha\}$. -/
theorem ae_cagladContPos_support_reflectedState
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) :
    ∀ᵐ ω ∂P,
      let μ := (cagladContPosStieltjes (fun t ↦ reflectedControl hW hcW h1 hab x t ω)
        (isCagladBVZero_reflectedControl hW hcW h1 hab x ω)).measure
      ∀ᵐ s ∂μ, reflectedState hW hcW h1 hab x s ω = α := by
  let hsol := reflectedRaw_isSol hW hcW h1 hab x
  filter_upwards [ae_setIntegral_cagladContPos_cagladTwoBarrierControl hsol,
    ae_reflectedState_eq_raw_of_pos hW hcW h1 hab x] with ω hpos hraw
  have h0 : ∀ᵐ s ∂(cagladContPosStieltjes (fun t ↦ reflectedControl hW hcW h1 hab x t ω)
      (isCagladBVZero_reflectedControl hW hcW h1 hab x ω)).measure, 0 < s := by
    rw [ae_iff]
    have hsub : {s : ℝ≥0 | ¬ (0 < s)} = {0} := by
      ext s; simp [pos_iff_ne_zero]
    rw [hsub]
    exact measure_cagladContPosStieltjes_singleton _ _ 0
  filter_upwards [hpos.1, h0] with s hs hpos_s
  rw [hraw s hpos_s, hs]

/-- Boundary support: the continuous negative variation measure of
`reflectedControl` is supported on $\{t : X^{\alpha, \beta}_t = \beta\}$. -/
theorem ae_cagladContNeg_support_reflectedState
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) :
    ∀ᵐ ω ∂P,
      let μ := (cagladContNegStieltjes (fun t ↦ reflectedControl hW hcW h1 hab x t ω)
        (isCagladBVZero_reflectedControl hW hcW h1 hab x ω)).measure
      ∀ᵐ s ∂μ, reflectedState hW hcW h1 hab x s ω = β := by
  let hsol := reflectedRaw_isSol hW hcW h1 hab x
  filter_upwards [ae_setIntegral_cagladContNeg_cagladTwoBarrierControl hsol,
    ae_reflectedState_eq_raw_of_pos hW hcW h1 hab x] with ω hneg hraw
  have h0 : ∀ᵐ s ∂(cagladContNegStieltjes (fun t ↦ reflectedControl hW hcW h1 hab x t ω)
      (isCagladBVZero_reflectedControl hW hcW h1 hab x ω)).measure, 0 < s := by
    rw [ae_iff]
    have hsub : {s : ℝ≥0 | ¬ (0 < s)} = {0} := by
      ext s; simp [pos_iff_ne_zero]
    rw [hsub]
    exact measure_cagladContNegStieltjes_singleton _ _ 0
  filter_upwards [hneg.1, h0] with s hs hpos_s
  rw [hraw s hpos_s, hs]

/-- `(reflectedControl, reflectedDriver, reflectedState)` satisfies the controlled SDE (1). -/
theorem isControlledState_reflectedControl
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) :
    IsControlledState hW b σ x (reflectedControl hW hcW h1 hab x)
      (reflectedDriver hW hcW h1 hab x) (reflectedState hW hcW h1 hab x) := by
  let hsol := reflectedRaw_isSol hW hcW h1 hab x
  rw [isControlledState_iff]
  exact ⟨reflectedControl_stronglyAdapted hW hcW hnull h1 hab x,
    isCagladBVZero_reflectedControl hW hcW h1 hab x,
    isItoProcess_cagladTwoBarrierDriver hsol hnull,
    .of_forall (reflectedDriver_zero hW hcW h1 hab x),
    reflectedState_def hW hcW h1 hab x⟩

/-- Admissibility $\xi^{\alpha, \beta} \in \mathcal{A}$ (Definition 1). -/
theorem isAdmissibleControl_reflectedControl
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {b σ : ℝ → ℝ} (h1 : Assumption1 b σ) {α β : ℝ} (hab : α < β) (x : ℝ) :
    IsAdmissibleControl hW b σ x (reflectedControl hW hcW h1 hab x) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hsol := reflectedRaw_isSol hW hcW h1 hab x
  let X := reflectedState hW hcW h1 hab x
  let Y := reflectedDriver hW hcW h1 hab x
  rw [isAdmissibleControl_iff]
  refine ⟨X, Y, isControlledState_reflectedControl hW hcW hnull h1 hab x, ?_, ?_⟩
  · intro X' Y' hc'
    exact (indist_of_unconstrained_cagladReflectedSDE hsol hnull
      h1.contDiff_drift h1.contDiff_diff hc'.isItoProcess hc'.init_ae
      (.of_forall fun ω t ↦ by rw [hc'.eq_add]; rfl)).1
  · intro p hp
    rw [admissible_limsup_eq_zero_iff_le_zero X hp.le]
    let M : ℝ := max |α| |β|
    have hM_nn : 0 ≤ M := le_max_of_le_left (abs_nonneg α)
    have hbound : ∀ᶠ T : ℝ≥0 in atTop,
        ((T : ℝ)⁻¹ : EReal) *
          erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (p * |X T ω|)) ∂P) ≤
        ((p * M / (T : ℝ) : ℝ) : EReal) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with T hT
      have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (p * |X T ω|)) ∂P ≤
          ENNReal.ofReal (Real.exp (p * M)) := by
        calc ∫⁻ ω, ENNReal.ofReal (Real.exp (p * |X T ω|)) ∂P
            ≤ ∫⁻ _ : Ω, ENNReal.ofReal (Real.exp (p * M)) ∂P := by
              refine lintegral_mono_ae ?_
              filter_upwards [reflectedState_ae_mem_Icc_of_pos hW hcW h1 hab x] with ω hω
              have hmem := hω T hT
              have habs : |X T ω| ≤ M := abs_le.mpr
                ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le α).trans hmem.1),
                  hmem.2.trans ((le_abs_self β).trans (le_max_right _ _))⟩
              exact ENNReal.ofReal_le_ofReal
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hp.le))
          _ = ENNReal.ofReal (Real.exp (p * M)) := by simp
      have hlog : erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (p * |X T ω|)) ∂P) ≤
          ((p * M : ℝ) : EReal) := by
        calc erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (p * |X T ω|)) ∂P)
            ≤ erealLog (ENNReal.ofReal (Real.exp (p * M))) := erealLog_mono hlint
          _ = ((Real.log (Real.exp (p * M)) : ℝ) : EReal) := erealLog_ofReal (Real.exp_pos _)
          _ = ((p * M : ℝ) : EReal) := by rw [Real.log_exp]
      have hinv_nn : (0 : EReal) ≤ ((T : ℝ)⁻¹ : EReal) :=
        EReal.coe_nonneg.mpr (inv_nonneg.mpr T.coe_nonneg)
      calc ((T : ℝ)⁻¹ : EReal) *
            erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (p * |X T ω|)) ∂P)
          ≤ ((T : ℝ)⁻¹ : EReal) * ((p * M : ℝ) : EReal) :=
            mul_le_mul_of_nonneg_left hlog hinv_nn
        _ = ((p * M / (T : ℝ) : ℝ) : EReal) := by
            rw [← EReal.coe_inv, ← EReal.coe_mul, div_eq_inv_mul]
    have hlim_real : Tendsto (fun T : ℝ≥0 ↦ p * M / (T : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    have hlim_ereal : Tendsto (fun T : ℝ≥0 ↦ ((p * M / (T : ℝ) : ℝ) : EReal)) atTop (𝓝 0) :=
      (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hlim_real
    exact (Filter.limsup_le_limsup hbound).trans hlim_ereal.limsup_eq.le

end ReflectedControl

/-! ### 4. Cancellation Identity and Lemma 2 -/

section Lemma2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {P : Measure Ω}

/-- Exact Itô–Tanaka cancellation identity for the reflected control
$\xi^{\alpha, \beta}$ and the piecewise-$C^2$ Sturm–Liouville value function $w$: all five
variational error terms in eq. (36) vanish $P$-almost surely for every $T > 0$. -/
theorem totalCost_reflectedControl_eq_indist
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg)
    {α β θ : ℝ} (hab : α < β) (hθ : 0 < θ) (x : ℝ) :
    let w := slPiecewiseValue b σ h kPos kNeg α β θ
    let lam := slEigenvalue b σ h kPos kNeg α β θ
    let ξ := reflectedControl hW hcW h1 hab x
    let X := reflectedState hW hcW h1 hab x
    let M : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv w (X s ω) * σ (X s ω)
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, 0 < T →
      totalCost h kPos kNeg ξ (isCagladBVZero_reflectedControl hW hcW h1 hab x) X T ω =
        lam * (T : ℝ) + w x - w (X T ω) -
          (1 / 2) * θ * itoQuadVar M T ω + hW.localItoIntegral M T ω := by
  intro w lam ξ X M
  have hc := isControlledState_reflectedControl hW hcW hnull h1 hab x
  have hS_occ := hc.isItoProcess.add_caglad_integral_indicator_eq_zero
    hc.stronglyAdapted_control hc.isCagladBVZero ({α, β} : Finset ℝ)
  have hito := itoTanaka_totalCost_indist hc h2.continuous_h h2.continuous_kPos h2.continuous_kNeg
    (contDiff_one_slPiecewiseValue h1 h2 hab hθ) ({α, β} : Finset ℝ)
    (contDiffOn_two_slPiecewiseValue h1 h2 hab hθ)
    (exists_bound_deriv_deriv_slPiecewiseValue h1 h2 hab hθ) θ lam
  obtain ⟨Cσ, hCσ_pos, hCσ⟩ := h1.exists_sq_bound
  filter_upwards [hito, hS_occ, hc.isItoProcess.ae_continuous_X,
    reflectedState_ae_mem_Icc_of_pos hW hcW h1 hab x,
    ae_cagladContPos_support_reflectedState hW hcW h1 hab x,
    ae_cagladContNeg_support_reflectedState hW hcW h1 hab x,
    reflectedJumpPos_zero hW hcW h1 hab x,
    reflectedJumpNeg_zero hW hcW h1 hab x] with
      ω hitoω hoccω hcY hmem hsuppPos hsuppNeg hjPos0 hjNeg0 T hT
  have hright_eq : reflectedDriver hW hcW h1 hab x T ω +
      Function.rightLim (fun u ↦ ξ u ω) T = X T ω := by
    have hj0 := reflectedJump_of_pos hW hcW h1 hab x ω hT
    rw [cagladJump_apply, sub_eq_zero] at hj0
    dsimp only [ξ, X]
    rw [hj0, reflectedState_apply]
  have hXm : Measurable (fun s ↦ X s ω) := by
    rw [show (fun s ↦ X s ω) = fun s ↦ reflectedDriver hW hcW h1 hab x s ω + ξ s ω from
      funext fun s ↦ reflectedState_apply hW hcW h1 hab x s ω]
    exact hcY.measurable.add (measurable_of_isCagladBVZero_path (hc.isCagladBVZero ω))
  have hS_ae : ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 T)), X s ω ∈ Ioo α β := by
    let f : ℝ≥0 → ℝ := fun s ↦
      (({α, β} : Finset ℝ) : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (X s ω) * σ (X s ω) ^ 2
    have hf_nn : 0 ≤ᵐ[nnvolume.restrict (Ioc 0 T)] f :=
      .of_forall fun s ↦ mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (sq_nonneg _)
    have hf_int : IntegrableOn f (Ioc 0 T) nnvolume := by
      refine Integrable.mono'
        (integrableOn_const (C := Cσ) (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
        (((measurable_const.indicator (Finset.measurableSet _)).comp hXm).mul
          ((h1.continuous_diff.measurable.comp hXm).pow_const 2)).aestronglyMeasurable
        (.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (sq_nonneg _))]
      dsimp only [f]
      by_cases hmemS : X s ω ∈ (({α, β} : Finset ℝ) : Set ℝ)
      · rw [indicator_of_mem hmemS, one_mul]; exact (hCσ (X s ω)).2.le
      · rw [indicator_of_notMem hmemS, zero_mul]; exact hCσ_pos.le
    have hf_zero : ∫ s in Ioc 0 T, f s ∂nnvolume = 0 := by
      simpa only [f, ← reflectedState_apply] using hoccω T
    have hf_ae0 := (integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).1 hf_zero
    filter_upwards [hf_ae0, ae_restrict_mem measurableSet_Ioc] with s hs0 hs_mem
    have hIcc := hmem s hs_mem.1
    have hind0 : (({α, β} : Finset ℝ) : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (X s ω) = 0 :=
      (mul_eq_zero.mp hs0).resolve_right (h1.sq_diff_ne_zero (X s ω))
    have hnotS : X s ω ∉ (({α, β} : Finset ℝ) : Set ℝ) := by
      intro hin
      rw [indicator_of_mem hin] at hind0
      exact one_ne_zero hind0
    have hne : X s ω ≠ α ∧ X s ω ≠ β := by
      simpa [Finset.coe_insert, Finset.coe_singleton, not_or] using hnotS
    exact ⟨lt_of_le_of_ne hIcc.1 hne.1.symm, lt_of_le_of_ne hIcc.2 hne.2⟩
  have hterm1 : ∫ s in Ioc 0 T, ((1 / 2) *
      (({α, β} : Finset ℝ) : Set ℝ)ᶜ.indicator (deriv (deriv w)) (X s ω) * σ (X s ω) ^ 2 +
      b (X s ω) * deriv w (X s ω) +
      (1 / 2) * θ * (σ (X s ω) * deriv w (X s ω)) ^ 2 + h (X s ω) - lam) ∂nnvolume = 0 := by
    have hzero : (fun s ↦ (1 / 2) *
        (({α, β} : Finset ℝ) : Set ℝ)ᶜ.indicator (deriv (deriv w)) (X s ω) * σ (X s ω) ^ 2 +
        b (X s ω) * deriv w (X s ω) +
        (1 / 2) * θ * (σ (X s ω) * deriv w (X s ω)) ^ 2 + h (X s ω) - lam) =ᵐ[
        nnvolume.restrict (Ioc 0 T)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hS_ae] with s hs
      have hnotS : X s ω ∈ (({α, β} : Finset ℝ) : Set ℝ)ᶜ := by
        simp only [mem_compl_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hs.1.ne', hs.2.ne⟩
      rw [indicator_of_mem hnotS]
      have hric := slPiecewiseValue_riccati_of_mem_Ioo h1 h2 hab hθ hs
      dsimp only [w, lam] at hric ⊢
      linear_combination hric
    rw [integral_congr_ae hzero, integral_zero]
  have hterm2 : ∫ s in Ioc 0 T, (kPos (X s ω) + deriv w (X s ω))
      ∂(cagladContPosStieltjes (fun u ↦ ξ u ω) (hc.isCagladBVZero ω)).measure = 0 := by
    have hzero : (fun s ↦ kPos (X s ω) + deriv w (X s ω)) =ᵐ[
        (cagladContPosStieltjes (fun u ↦ ξ u ω) (hc.isCagladBVZero ω)).measure.restrict
          (Ioc 0 T)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_of_ae hsuppPos] with s hs
      dsimp only [w, X]
      rw [hs, deriv_slPiecewiseValue h1 h2 hab hθ,
        slPiecewiseValueDeriv_of_le_left _ _ _ _ _ le_rfl]
      ring
    rw [integral_congr_ae hzero, integral_zero]
  have hterm3 : ∫ s in Ioc 0 T, (kNeg (X s ω) - deriv w (X s ω))
      ∂(cagladContNegStieltjes (fun u ↦ ξ u ω) (hc.isCagladBVZero ω)).measure = 0 := by
    have hzero : (fun s ↦ kNeg (X s ω) - deriv w (X s ω)) =ᵐ[
        (cagladContNegStieltjes (fun u ↦ ξ u ω) (hc.isCagladBVZero ω)).measure.restrict
          (Ioc 0 T)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_of_ae hsuppNeg] with s hs
      dsimp only [w, X]
      rw [hs, deriv_slPiecewiseValue h1 h2 hab hθ,
        slPiecewiseValueDeriv_of_right_le _ _ _ _ _ hab le_rfl]
      ring
    rw [integral_congr_ae hzero, integral_zero]
  have hterm4 : (∑' s : ℝ≥0, if s ≤ T then
      ∫ r in (0 : ℝ)..cagladJumpPos (fun u ↦ ξ u ω) s,
        (kPos (X s ω + r) + deriv w (X s ω + r)) else 0) = 0 := by
    have hpt : ∀ s : ℝ≥0, (if s ≤ T then
        ∫ r in (0 : ℝ)..cagladJumpPos (fun u ↦ ξ u ω) s,
          (kPos (X s ω + r) + deriv w (X s ω + r)) else 0) = 0 := fun s ↦ by
      by_cases hs : s ≤ T
      · simp only [hs, ↓reduceIte]
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hs_pos
        · dsimp only [X]
          rw [hjPos0, reflectedState_zero]
          rcases le_or_gt α x with hαx | hxα
          · rw [max_eq_left (sub_nonpos.mpr hαx), intervalIntegral.integral_same]
          · rw [max_eq_right (sub_nonneg.mpr hxα.le)]
            have hcongr : ∀ r ∈ uIcc (0 : ℝ) (α - x),
                kPos (x + r) + deriv w (x + r) = 0 := fun r hr ↦ by
              rw [uIcc_of_le (sub_nonneg.mpr hxα.le)] at hr
              dsimp only [w]
              rw [deriv_slPiecewiseValue h1 h2 hab hθ,
                slPiecewiseValueDeriv_of_le_left _ _ _ _ _ (by linarith [hr.2])]
              ring
            rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
        · have hj0 : cagladJumpPos (fun u ↦ ξ u ω) s = 0 := by
            rw [cagladJumpPos_apply, reflectedJump_of_pos hW hcW h1 hab x ω hs_pos, max_self]
          rw [hj0, intervalIntegral.integral_same]
      · simp [hs]
    rw [show (fun s : ℝ≥0 ↦ if s ≤ T then
        ∫ r in (0 : ℝ)..cagladJumpPos (fun u ↦ ξ u ω) s,
          (kPos (X s ω + r) + deriv w (X s ω + r)) else 0) = fun _ ↦ 0 from funext hpt,
      tsum_zero]
  have hterm5 : (∑' s : ℝ≥0, if s ≤ T then
      ∫ r in (0 : ℝ)..cagladJumpNeg (fun u ↦ ξ u ω) s,
        (kNeg (X s ω - r) - deriv w (X s ω - r)) else 0) = 0 := by
    have hpt : ∀ s : ℝ≥0, (if s ≤ T then
        ∫ r in (0 : ℝ)..cagladJumpNeg (fun u ↦ ξ u ω) s,
          (kNeg (X s ω - r) - deriv w (X s ω - r)) else 0) = 0 := fun s ↦ by
      by_cases hs : s ≤ T
      · simp only [hs, ↓reduceIte]
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hs_pos
        · dsimp only [X]
          rw [hjNeg0, reflectedState_zero]
          rcases le_or_gt x β with hxβ | hβx
          · rw [max_eq_left (sub_nonpos.mpr hxβ), intervalIntegral.integral_same]
          · rw [max_eq_right (sub_nonneg.mpr hβx.le)]
            have hcongr : ∀ r ∈ uIcc (0 : ℝ) (x - β),
                kNeg (x - r) - deriv w (x - r) = 0 := fun r hr ↦ by
              rw [uIcc_of_le (sub_nonneg.mpr hβx.le)] at hr
              dsimp only [w]
              rw [deriv_slPiecewiseValue h1 h2 hab hθ,
                slPiecewiseValueDeriv_of_right_le _ _ _ _ _ hab (by linarith [hr.2])]
              ring
            rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
        · have hj0 : cagladJumpNeg (fun u ↦ ξ u ω) s = 0 := by
            rw [cagladJumpNeg_apply, reflectedJump_of_pos hW hcW h1 hab x ω hs_pos, neg_zero,
              max_self]
          rw [hj0, intervalIntegral.integral_same]
      · simp [hs]
    rw [show (fun s : ℝ≥0 ↦ if s ≤ T then
        ∫ r in (0 : ℝ)..cagladJumpNeg (fun u ↦ ξ u ω) s,
          (kNeg (X s ω - r) - deriv w (X s ω - r)) else 0) = fun _ ↦ 0 from funext hpt,
      tsum_zero]
  have hT_eq := hitoω T
  dsimp only [w, lam, ξ, X, M] at hT_eq hright_eq hterm1 hterm2 hterm3 hterm4 hterm5 ⊢
  rw [hright_eq, hterm1, hterm2, hterm3, hterm4, hterm5] at hT_eq
  linarith

/-- **Lemma 2 (eq. (32))**: under Assumptions 1 and 2,
for any $\alpha < \beta$, $\theta > 0$, and $x \in \mathbb{R}$, the risk-sensitive ergodic
performance index of the canonical two-barrier reflected control $\xi^{\alpha, \beta} \in
\mathcal{A}$ equals the principal Robin Sturm–Liouville eigenvalue $\uplambda(\alpha, \beta,
\theta)$, and this common value is strictly positive. -/
theorem performanceIndex_reflectedControl_eq
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg)
    {α β θ : ℝ} (hab : α < β) (hθ : 0 < θ) (x : ℝ) :
    performanceIndex hW b σ h kPos kNeg x θ
        (reflectedControl hW hcW h1 hab x)
        (isAdmissibleControl_reflectedControl hW hcW hnull h1 hab x) =
      (slEigenvalue b σ h kPos kNeg α β θ : EReal) ∧
    0 < slEigenvalue b σ h kPos kNeg α β θ := by
  refine ⟨?_, slEigenvalue_pos h1 h2 hab hθ⟩
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let w := slPiecewiseValue b σ h kPos kNeg α β θ
  let lam := slEigenvalue b σ h kPos kNeg α β θ
  let ξ := reflectedControl hW hcW h1 hab x
  let X := reflectedState hW hcW h1 hab x
  let M : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv w (X s ω) * σ (X s ω)
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ θ * M s ω
  let Z : ℝ≥0 → Ω → ℝ := hW.stochasticExp H
  have hc := isControlledState_reflectedControl hW hcW hnull h1 hab x
  rw [performanceIndex_eq_of_isControlledState
    (isAdmissibleControl_reflectedControl hW hcW hnull h1 hab x) hc
    (isCagladBVZero_reflectedControl hW hcW h1 hab x), rawPerformanceIndex_def]
  have hw_c1 := contDiff_one_slPiecewiseValue h1 h2 hab hθ
  have hM_loc : LocallyBrownianIntegrable ℱ P M := by
    have hloc := locallyBrownianIntegrable_comp_add_caglad_mul (hw_c1.continuous_deriv le_rfl)
      hc.isItoProcess.isStronglyPredictable_X hc.isItoProcess.ae_continuous_X
      hc.stronglyAdapted_control hc.isCagladBVZero
      hc.isItoProcess.locallyBrownianIntegrable_diff
    simpa only [M, ← reflectedState_apply] using hloc
  have hH_loc : LocallyBrownianIntegrable ℱ P H := hM_loc.const_mul θ
  obtain ⟨Cw, hCw_pos, hCw⟩ := exists_bound_deriv_slPiecewiseValue h1 h2 hab hθ
  obtain ⟨Cσ, hCσ_pos, hCσ⟩ := h1.exists_sq_bound
  have hH_bdd : ∀ s ω, |H s ω| ≤ θ * Cw * Real.sqrt Cσ := fun s ω ↦ by
    dsimp only [H, M]
    rw [abs_mul, abs_mul, abs_of_pos hθ]
    have hσ_abs : |σ (X s ω)| ≤ Real.sqrt Cσ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hCσ (X s ω)).2.le
    calc θ * (|deriv w (X s ω)| * |σ (X s ω)|)
        ≤ θ * (Cw * Real.sqrt Cσ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hCw (X s ω)) hσ_abs (abs_nonneg _) hCw_pos.le) hθ.le
      _ = θ * Cw * Real.sqrt Cσ := by ring
  obtain ⟨Bw, hBw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw_c1.continuous.continuousOn (s := Icc α β))
  let B : ℝ := max Bw 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hw_Icc : ∀ y ∈ Icc α β, |w y| ≤ B := fun y hy ↦
    le_trans (by simpa only [Real.norm_eq_abs] using hBw y hy) (le_max_left _ _)
  have hcost := totalCost_reflectedControl_eq_indist hW hcW hnull h1 h2 hab hθ x
  have hloc_mul := hW.localItoIntegral_const_mul_indist hcW θ hM_loc
  have hev_eval : ∀ᶠ T : ℝ≥0 in atTop,
      (((θ * (T : ℝ))⁻¹ : ℝ) : EReal) *
        erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (θ *
          totalCost h kPos kNeg ξ (isCagladBVZero_reflectedControl hW hcW h1 hab x) X T ω)) ∂P) ∈
      Icc (((lam + (w x - B) / (T : ℝ) : ℝ) : EReal))
          (((lam + (w x + B) / (T : ℝ) : ℝ) : EReal)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with T hT
    have hnov := hW.martingale_stochasticExp_of_bdd_on_Ioc hcW hH_loc T
      (fun s _ ω ↦ hH_bdd s ω)
    have hZ_int : Integrable (Z T) P := memLp_one_iff_integrable.mp (by
      simpa using (hnov.1 1 le_rfl).1)
    have hZ_nn : 0 ≤ᵐ[P] Z T := .of_forall fun ω ↦ hW.stochasticExp_nonneg H T ω
    have hZ_one : ∫ ω, Z T ω ∂P = 1 := hnov.2.2.2
    let Q : Measure Ω := girsanovMeasure P Z T
    have hQ_prob : IsProbabilityMeasure Q :=
      isProbabilityMeasure_girsanovMeasure hZ_int hZ_nn hZ_one
    have hf_ae_bd : ∀ᵐ ω ∂P,
        Real.exp (-(θ * B)) ≤ Real.exp (-θ * w (X T ω)) ∧
          Real.exp (-θ * w (X T ω)) ≤ Real.exp (θ * B) := by
      filter_upwards [reflectedState_ae_mem_Icc_of_pos hW hcW h1 hab x] with ω hmem
      have hwb := abs_le.mp (hw_Icc (X T ω) (hmem T hT))
      exact ⟨Real.exp_le_exp.mpr (by nlinarith [hwb.2]),
        Real.exp_le_exp.mpr (by nlinarith [hwb.1])⟩
    have hf_sm : AEStronglyMeasurable (fun ω ↦ Real.exp (-θ * w (X T ω))) P :=
      (Real.continuous_exp.comp (continuous_const.mul hw_c1.continuous)).comp_aestronglyMeasurable
        ((hc.stronglyAdapted_state T).mono (ℱ.le T)).aestronglyMeasurable
    have hZf_int : Integrable (fun ω ↦ Z T ω * Real.exp (-θ * w (X T ω))) P := by
      refine (hZ_int.const_mul (Real.exp (θ * B))).mono'
        (hZ_int.aestronglyMeasurable.mul hf_sm) ?_
      filter_upwards [hf_ae_bd] with ω ⟨_, hup⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW.stochasticExp_nonneg H T ω)
        (Real.exp_pos _).le)]
      calc Z T ω * Real.exp (-θ * w (X T ω))
          ≤ Z T ω * Real.exp (θ * B) :=
            mul_le_mul_of_nonneg_left hup (hW.stochasticExp_nonneg H T ω)
        _ = Real.exp (θ * B) * Z T ω := mul_comm _ _
    have hQ_eq : ∫ ω, Real.exp (-θ * w (X T ω)) ∂Q =
        ∫ ω, Z T ω * Real.exp (-θ * w (X T ω)) ∂P := by
      simpa only [Measure.restrict_univ, smul_eq_mul] using
        setIntegral_girsanovMeasure_eq hZ_int.aestronglyMeasurable.aemeasurable hZ_nn
          MeasurableSet.univ (fun ω ↦ Real.exp (-θ * w (X T ω)))
    have hQ_int : Integrable (fun ω ↦ Real.exp (-θ * w (X T ω))) Q := by
      refine Integrable.mono' (integrable_const (Real.exp (θ * B)))
        (hf_sm.mono_ac (girsanovMeasure_absolutelyContinuous P Z T)) ?_
      filter_upwards [(girsanovMeasure_absolutelyContinuous P Z T).ae_le hf_ae_bd] with ω ⟨_, hup⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact hup
    have hQ_lo : Real.exp (-(θ * B)) ≤ ∫ ω, Real.exp (-θ * w (X T ω)) ∂Q := by
      calc Real.exp (-(θ * B))
          = ∫ _ : Ω, Real.exp (-(θ * B)) ∂Q := by simp
        _ ≤ ∫ ω, Real.exp (-θ * w (X T ω)) ∂Q :=
            integral_mono_ae (integrable_const _) hQ_int
              ((girsanovMeasure_absolutelyContinuous P Z T).ae_le (hf_ae_bd.mono fun _ h ↦ h.1))
    have hQ_hi : ∫ ω, Real.exp (-θ * w (X T ω)) ∂Q ≤ Real.exp (θ * B) := by
      calc ∫ ω, Real.exp (-θ * w (X T ω)) ∂Q
          ≤ ∫ _ : Ω, Real.exp (θ * B) ∂Q :=
            integral_mono_ae hQ_int (integrable_const _)
              ((girsanovMeasure_absolutelyContinuous P Z T).ae_le (hf_ae_bd.mono fun _ h ↦ h.2))
        _ = Real.exp (θ * B) := by simp
    have hQ_pos : 0 < ∫ ω, Real.exp (-θ * w (X T ω)) ∂Q :=
      lt_of_lt_of_le (Real.exp_pos _) hQ_lo
    let cT : ℝ := Real.exp (θ * lam * (T : ℝ) + θ * w x)
    have hExp_ae : (fun ω ↦ Real.exp (θ *
          totalCost h kPos kNeg ξ (isCagladBVZero_reflectedControl hW hcW h1 hab x) X T ω)) =ᵐ[P]
        fun ω ↦ cT * (Z T ω * Real.exp (-θ * w (X T ω))) := by
      filter_upwards [hcost, hloc_mul] with ω hcostω hlm
      have hqv_mul : itoQuadVar H T ω = θ ^ 2 * itoQuadVar M T ω := by
        simpa only [H] using congrFun (congrFun (itoQuadVar_const_mul θ M) T) ω
      dsimp only [cT, Z]
      rw [hW.stochasticExp_apply, hlm T, hqv_mul, hcostω T hT, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hlint_eq : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ *
          totalCost h kPos kNeg ξ (isCagladBVZero_reflectedControl hW hcW h1 hab x) X T ω)) ∂P =
        ENNReal.ofReal (cT * ∫ ω, Real.exp (-θ * w (X T ω)) ∂Q) := by
      rw [lintegral_congr_ae (hExp_ae.mono fun ω hω ↦ congrArg ENNReal.ofReal hω),
        ← ofReal_integral_eq_lintegral_ofReal (hZf_int.const_mul cT)
          (.of_forall fun ω ↦ mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (hW.stochasticExp_nonneg H T ω) (Real.exp_pos _).le)),
        integral_const_mul, hQ_eq]
    have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
    have hθT_pos : 0 < θ * (T : ℝ) := mul_pos hθ hT_pos
    have hlog_eq : (((θ * (T : ℝ))⁻¹ : ℝ) : EReal) *
        erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (θ *
          totalCost h kPos kNeg ξ (isCagladBVZero_reflectedControl hW hcW h1 hab x) X T ω)) ∂P) =
        ((lam + w x / (T : ℝ) +
          (θ * (T : ℝ))⁻¹ * Real.log (∫ ω, Real.exp (-θ * w (X T ω)) ∂Q) : ℝ) : EReal) := by
      rw [hlint_eq, erealLog_ofReal (mul_pos (Real.exp_pos _) hQ_pos), ← EReal.coe_mul,
        Real.log_mul (Real.exp_pos _).ne' hQ_pos.ne', Real.log_exp]
      congr 1
      field_simp [hθ.ne', hT_pos.ne']
    have hlog_lo : -(θ * B) ≤ Real.log (∫ ω, Real.exp (-θ * w (X T ω)) ∂Q) := by
      rw [← Real.log_exp (-(θ * B))]
      exact Real.log_le_log (Real.exp_pos _) hQ_lo
    have hlog_hi : Real.log (∫ ω, Real.exp (-θ * w (X T ω)) ∂Q) ≤ θ * B := by
      rw [← Real.log_exp (θ * B)]
      exact Real.log_le_log hQ_pos hQ_hi
    rw [hlog_eq]
    refine ⟨EReal.coe_le_coe_iff.mpr ?_, EReal.coe_le_coe_iff.mpr ?_⟩
    · have hmul : (θ * (T : ℝ))⁻¹ * (-(θ * B)) ≤
          (θ * (T : ℝ))⁻¹ * Real.log (∫ ω, Real.exp (-θ * w (X T ω)) ∂Q) :=
        mul_le_mul_of_nonneg_left hlog_lo (inv_nonneg.mpr hθT_pos.le)
      have hsimp : (θ * (T : ℝ))⁻¹ * (-(θ * B)) = -B / (T : ℝ) := by
        field_simp [hθ.ne', hT_pos.ne']
      have hdiv : (w x - B) / (T : ℝ) = w x / (T : ℝ) + -B / (T : ℝ) := by ring
      linarith
    · have hmul : (θ * (T : ℝ))⁻¹ * Real.log (∫ ω, Real.exp (-θ * w (X T ω)) ∂Q) ≤
          (θ * (T : ℝ))⁻¹ * (θ * B) :=
        mul_le_mul_of_nonneg_left hlog_hi (inv_nonneg.mpr hθT_pos.le)
      have hsimp : (θ * (T : ℝ))⁻¹ * (θ * B) = B / (T : ℝ) := by
        field_simp [hθ.ne', hT_pos.ne']
      have hdiv : (w x + B) / (T : ℝ) = w x / (T : ℝ) + B / (T : ℝ) := by ring
      linarith
  have hlim_lo : Tendsto (fun T : ℝ≥0 ↦ ((lam + (w x - B) / (T : ℝ) : ℝ) : EReal))
      atTop (𝓝 (lam : EReal)) := by
    have hr : Tendsto (fun T : ℝ≥0 ↦ lam + (w x - B) / (T : ℝ)) atTop (𝓝 lam) := by
      simpa only [add_zero, id_eq] using
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id))
    exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hr
  have hlim_hi : Tendsto (fun T : ℝ≥0 ↦ ((lam + (w x + B) / (T : ℝ) : ℝ) : EReal))
      atTop (𝓝 (lam : EReal)) := by
    have hr : Tendsto (fun T : ℝ≥0 ↦ lam + (w x + B) / (T : ℝ)) atTop (𝓝 lam) := by
      simpa only [add_zero, id_eq] using
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id))
    exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hr
  have htend : Tendsto
      (fun T : ℝ≥0 ↦ (((θ * (T : ℝ))⁻¹ : ℝ) : EReal) *
        erealLog (∫⁻ ω, ENNReal.ofReal (Real.exp (θ *
          totalCost h kPos kNeg ξ (isCagladBVZero_reflectedControl hW hcW h1 hab x) X T ω)) ∂P))
      atTop (𝓝 (lam : EReal)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi
      (hev_eval.mono fun _ h ↦ h.1) (hev_eval.mono fun _ h ↦ h.2)
  exact htend.limsup_eq

end Lemma2

/-! ### 5. Non-Vacuity Witness on `SingleWienerSpace` (Example 3) -/

section Witness

/-- Non-vacuity witness for Lemma 2 on `ProbabilityTheory.SingleWienerSpace` with ambient
null-augmented Wiener filtration and Example 3 ($b = 0$, $\sigma = 1$, $h(x) = c x^2$,
$k_+ = k_- = K$). -/
theorem example3_reflectedPerformance_witness {c K α β θ : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hab : α < β) (hθ : 0 < θ) (x : ℝ) :
    let hW := isFilteredPreBrownianReal_singleGluedWiener.ambientNullAugmentation
    let b : ℝ → ℝ := fun _ ↦ 0
    let σ : ℝ → ℝ := fun _ ↦ 1
    let h : ℝ → ℝ := fun y ↦ c * y ^ 2
    let kPos : ℝ → ℝ := fun _ ↦ K
    let kNeg : ℝ → ℝ := fun _ ↦ K
    ∃ (ξ : ℝ≥0 → SingleWienerSpace → ℝ) (hξ : IsAdmissibleControl hW b σ x ξ),
      performanceIndex hW b σ h kPos kNeg x θ ξ hξ =
        (slEigenvalue b σ h kPos kNeg α β θ : EReal) ∧
      0 < slEigenvalue b σ h kPos kNeg α β θ := by
  intro hW b σ h kPos kNeg
  let ℱ := singleWienerFiltration.ambientNullAugmentation stdWienerInfinitePi
  have hwit := example3_sl_witness hc hK hab hθ
  have h1 : Assumption1 b σ := hwit.1
  have h2 : Assumption2 b σ h kPos kNeg := hwit.2.1
  have hcW : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous fun t ↦ gluedWienerProcess t ω :=
    .of_forall continuous_gluedWienerProcess
  have hnull : ∀ s : Set SingleWienerSpace, MeasurableSet s → stdWienerInfinitePi s = 0 →
      MeasurableSet[ℱ 0] s := fun _ hs hP ↦
    Filtration.measurableSet_ambientNullAugmentation_of_null _ _ 0 hs hP
  exact ⟨reflectedControl hW hcW h1 hab x,
    isAdmissibleControl_reflectedControl hW hcW hnull h1 hab x,
    performanceIndex_reflectedControl_eq hW hcW hnull h1 h2 hab hθ x⟩

end Witness

end Papers.arxiv_2509_09835

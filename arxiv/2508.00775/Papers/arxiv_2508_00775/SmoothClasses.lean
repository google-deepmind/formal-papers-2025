module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Martin, Ian R. Manchester, Luca
   Furieri, "Learning to optimize with guarantees: a complete characterization of linearly
   convergent algorithms", arXiv:2508.00775 (v2), https://arxiv.org/abs/2508.00775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2508_00775.Basic

import PaperLib.Optimization.FirstOrder.ProximalGradient
import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.FirstOrder.StronglyConvexAPG
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Optimization Classes, Hierarchy, and Baseline Linear Convergence

This module formalizes the unconstrained smooth optimization function classes, their structural
inclusions, the nonconvex restricted secant witness, Polyak–Łojasiewicz quadratic growth and
function-value convergence, and the baseline linear convergence theory for gradient descent and
Nesterov's accelerated gradient (NAG) method from Andrea Martin, Ian R. Manchester, and Luca
Furieri, *Learning to Optimize with Guarantees: A Complete Characterization of Linearly Convergent
Algorithms* (`arXiv:2508.00775v2`, Section 3.1), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.00775».argminSet`: the global minimizer set $\mathcal{X}^\star$ of an
  unconstrained objective $F : H \to \mathbb{R}$, with closedness under continuity, convexity under
  convexity of $F$, and unconditional Fermat vanishing `gradient_eq_zero_of_mem_argminSet`.
* `Papers.«arxiv-2508.00775».StronglyConvexSmoothClass`,
  `Papers.«arxiv-2508.00775».ConvexPLSmoothClass`,
  `Papers.«arxiv-2508.00775».RsiSmoothClass`, and
  `Papers.«arxiv-2508.00775».PLSmoothClass`: the Hilbert-space smooth objective classes
  $\mathcal{F}_{\mathrm{SC}}^{\beta,\mu}$, $\mathcal{F}_{\mathrm{cPL}}^{\beta,\mu}$,
  $\mathcal{F}_{\mathrm{RSI}}^{\beta,\mu}$, and $\mathcal{F}_{\mathrm{PL}}^{\beta,\mu}$.
* `Papers.«arxiv-2508.00775».half_mul_infDist_sq_le_of_mem_plSmoothClass`,
  `Papers.«arxiv-2508.00775».stronglyConvexSmoothClass_subset_convexPLSmoothClass`,
  `Papers.«arxiv-2508.00775».convexPLSmoothClass_subset_rsiSmoothClass`, and
  `Papers.«arxiv-2508.00775».rsiSmoothClass_subset_plSmoothClass`: the sharp quadratic growth bound
  for smooth Polyak–Łojasiewicz objectives and the hierarchy
  $\mathcal{F}_{\mathrm{SC}}^{\beta,\mu} \subseteq \mathcal{F}_{\mathrm{cPL}}^{\beta,\mu} \subseteq
  \mathcal{F}_{\mathrm{RSI}}^{\beta,\mu} \subseteq
  \mathcal{F}_{\mathrm{PL}}^{\beta,\mu^2/(4\beta)}$.
* `Papers.«arxiv-2508.00775».nonconvexRsiWitness` and
  `Papers.«arxiv-2508.00775».gradDescent_sub_le_pow_of_mem_plSmoothClass`: a concrete nonconvex
  objective in $\mathcal{F}_{\mathrm{RSI}}^{5,2}$ separating $\mathcal{F}_{\mathrm{cPL}}^{5,2}$ from
  $\mathcal{F}_{\mathrm{RSI}}^{5,2}$, and linear objective-value convergence on
  $\mathcal{F}_{\mathrm{PL}}^{\beta,\mu}$ at step size $1 / \beta$.
* `Papers.«arxiv-2508.00775».gradDescentBaseline`,
  `Papers.«arxiv-2508.00775».lipschitzWith_gradDescentBaseline`,
  `Papers.«arxiv-2508.00775».fixedPointSet_gradDescentBaseline_of_rsi`,
  `Papers.«arxiv-2508.00775».gradDescentBaseline_memExp_rsi_of_mem_Ioo`, and
  `Papers.«arxiv-2508.00775».gradDescentBaseline_memExp_rsi`: Lipschitz regularity, fixed-point
  identification, and monotonic linear convergence $\mathtt{Exp}$ of gradient descent over
  $\mathcal{F}_{\mathrm{RSI}}^{\beta,\mu}$.
* `Papers.«arxiv-2508.00775».nagMomentum`, `Papers.«arxiv-2508.00775».nagBaseline`,
  `Papers.«arxiv-2508.00775».fixedPointSet_nagBaseline`,
  `Papers.«arxiv-2508.00775».nagCertPoly`,
  `Papers.«arxiv-2508.00775».nagBaseline_certifiesPExp_zero`, and
  `Papers.«arxiv-2508.00775».nagBaseline_memPExp_zero`: Nesterov's constant-momentum accelerated
  gradient operator on `WithLp 2 (H × H)`, its fixed-point set, and uniform zero-degree linear
  convergence $\mathtt{pExp}^0(\sqrt{1 - 1 / \sqrt{\beta / \mu}})$ over
  $\mathcal{F}_{\mathrm{SC}}^{\beta,\mu}$ for $0 < \mu < \beta$.

## Source correspondence

* Section 3.1, Corollary 1 and equations (8)–(9) (`main.tex`, lines 197–234): `argminSet`,
  `StronglyConvexSmoothClass`, `ConvexPLSmoothClass`, `RsiSmoothClass`,
  `stronglyConvexSmoothClass_subset_convexPLSmoothClass`,
  `convexPLSmoothClass_subset_rsiSmoothClass`, `nonconvexRsiWitness`, `gradDescentBaseline`,
  `lipschitzWith_gradDescentBaseline`, `fixedPointSet_gradDescentBaseline_of_rsi`,
  `gradDescentBaseline_memExp_rsi_of_mem_Ioo`, and `gradDescentBaseline_memExp_rsi`.
* Section 3.1, Remark 1 (`main.tex`, lines 235–241): `PLSmoothClass`,
  `half_mul_infDist_sq_le_of_mem_plSmoothClass`, `rsiSmoothClass_subset_plSmoothClass`, and
  `gradDescent_sub_le_pow_of_mem_plSmoothClass`.
* Section 3.1, Corollary 2 and equation (10) (`main.tex`, lines 246–274): `nagMomentum`,
  `nagBaseline`, `lipschitzWith_nagBaseline`, `fixedPointSet_nagBaseline`, `nagCertPoly`,
  `nagBaseline_certifiesPExp_zero`, and `nagBaseline_memPExp_zero`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2508_00775

/-! ### Global minimizer sets and Hilbert gradient bridges -/

/-- The set $\mathcal{X}^\star = \arg\min_{x \in H} F(x)$ of global minimizers of `F : H → ℝ`. -/
def argminSet {H : Type*} (F : H → ℝ) : Set H := {x : H | IsMinOn F Set.univ x}

/-- Unfolding equation for `argminSet`. -/
theorem argminSet_def {H : Type*} (F : H → ℝ) :
    argminSet F = {x : H | IsMinOn F Set.univ x} := rfl

/-- Membership characterization for `argminSet`. -/
@[simp, grind =]
theorem mem_argminSet_iff {H : Type*} {F : H → ℝ} {x : H} :
    x ∈ argminSet F ↔ IsMinOn F Set.univ x := Iff.rfl

/-- Every point in `argminSet F` globally bounds `F` from below. -/
theorem apply_le_of_mem_argminSet {H : Type*} {F : H → ℝ} {xStar : H}
    (hxStar : xStar ∈ argminSet F) (x : H) : F xStar ≤ F x :=
  isMinOn_univ_iff.mp hxStar x

/-- Any two global minimizers in `argminSet F` attain the same objective value. -/
theorem apply_eq_of_mem_argminSet {H : Type*} {F : H → ℝ} {x₁ x₂ : H}
    (hx₁ : x₁ ∈ argminSet F) (hx₂ : x₂ ∈ argminSet F) : F x₁ = F x₂ :=
  le_antisymm (apply_le_of_mem_argminSet hx₁ x₂) (apply_le_of_mem_argminSet hx₂ x₁)

/-- Any point whose value does not exceed that of a global minimizer lies in `argminSet F`. -/
theorem mem_argminSet_of_apply_le {H : Type*} {F : H → ℝ} {xStar x : H}
    (hxStar : xStar ∈ argminSet F) (hle : F x ≤ F xStar) : x ∈ argminSet F :=
  isMinOn_univ_iff.mpr fun y ↦ hle.trans (apply_le_of_mem_argminSet hxStar y)

/-- For any continuous objective `F`, the global minimizer set `argminSet F` is closed. -/
theorem isClosed_argminSet_of_continuous {H : Type*} [TopologicalSpace H] {F : H → ℝ}
    (hF : Continuous F) : IsClosed (argminSet F) := by
  have heq : argminSet F = ⋂ y : H, {x : H | F x ≤ F y} := by ext x; simp [isMinOn_univ_iff]
  exact heq ▸ isClosed_iInter fun _ ↦ isClosed_le hF continuous_const

/-- For any convex objective `F` on `Set.univ`, `argminSet F` is convex. -/
theorem convex_argminSet_of_convexOn {H : Type*} [AddCommMonoid H] [Module ℝ H] {F : H → ℝ}
    (hF : ConvexOn ℝ Set.univ F) : Convex ℝ (argminSet F) := by
  intro x hx y hy a b ha hb hab
  refine isMinOn_univ_iff.mpr fun z ↦ ?_
  have hconv := hF.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hconv
  have hcomb : a * F x + b * F y ≤ (a + b) * F z := by
    nlinarith [apply_le_of_mem_argminSet hx z, apply_le_of_mem_argminSet hy z]
  rw [hab, one_mul] at hcomb
  exact hconv.trans hcomb

section HilbertGradients

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a complete real inner product space, `InnerProductSpace.toDual ℝ H v` coincides with
`innerSL ℝ v`. -/
private theorem toDual_eq_innerSL (v : H) : InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
  ext; rfl

/-- Equivalence between `HasFDerivAt F (innerSL ℝ g) x` and `HasGradientAt F g x` on a real Hilbert
space. -/
private theorem hasFDerivAt_innerSL_iff_hasGradientAt {F : H → ℝ} {g x : H} :
    HasFDerivAt F (innerSL ℝ g) x ↔ HasGradientAt F g x := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]

/-- Equivalence between `HasFDerivAt F (innerSL ℝ (gradient F x)) x` and
`HasGradientAt F (gradient F x) x` on a real Hilbert space. -/
private theorem hasFDerivAt_innerSL_gradient_iff_hasGradientAt {F : H → ℝ} {x : H} :
    HasFDerivAt F (innerSL ℝ (gradient F x)) x ↔ HasGradientAt F (gradient F x) x :=
  hasFDerivAt_innerSL_iff_hasGradientAt

/-- If `HasFDerivAt F (innerSL ℝ g) x`, then `gradient F x = g`. -/
private theorem gradient_eq_of_hasFDerivAt_innerSL {F : H → ℝ} {g x : H}
    (h : HasFDerivAt F (innerSL ℝ g) x) : gradient F x = g :=
  (hasFDerivAt_innerSL_iff_hasGradientAt.mp h).gradient

/-- First-order Fermat stationarity for `gradient`: `gradient F xStar = 0` at every
`xStar ∈ argminSet F`. -/
theorem gradient_eq_zero_of_mem_argminSet {F : H → ℝ} {xStar : H}
    (hxStar : xStar ∈ argminSet F) : gradient F xStar = 0 := by
  apply (InnerProductSpace.toDual ℝ H).injective
  rw [toDual_gradient, map_zero]
  exact (hxStar.isLocalMin Filter.univ_mem).fderiv_eq_zero

end HilbertGradients

/-! ### Smooth optimization function classes -/

/-- The class $\mathcal{F}_{\mathrm{SC}}^{\beta,\mu}$ of $\beta$-smooth, $\mu$-strongly convex
functions on a real Hilbert space `H` (`0 < μ`, `0 < β`). -/
def StronglyConvexSmoothClass (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (β μ : ℝ) : Set (H → ℝ) :=
  {F : H → ℝ | 0 < μ ∧ 0 < β ∧ TauCeti.HasLipschitzGrad β F (gradient F) ∧
    StrongConvexOn Set.univ μ F}

/-- Unfolding equation for `StronglyConvexSmoothClass`. -/
theorem stronglyConvexSmoothClass_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (β μ : ℝ) :
    StronglyConvexSmoothClass H β μ =
      {F : H → ℝ | 0 < μ ∧ 0 < β ∧ TauCeti.HasLipschitzGrad β F (gradient F) ∧
        StrongConvexOn Set.univ μ F} := rfl

/-- Membership characterization for `StronglyConvexSmoothClass`. -/
@[simp, grind =]
theorem mem_stronglyConvexSmoothClass_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {β μ : ℝ} {F : H → ℝ} :
    F ∈ StronglyConvexSmoothClass H β μ ↔
      0 < μ ∧ 0 < β ∧ TauCeti.HasLipschitzGrad β F (gradient F) ∧
        StrongConvexOn Set.univ μ F := Iff.rfl

/-- The class $\mathcal{F}_{\mathrm{cPL}}^{\beta,\mu}$ of $\beta$-smooth convex functions with
nonempty minimizer set satisfying the Polyak–Łojasiewicz inequality with parameter $\mu > 0$. -/
def ConvexPLSmoothClass (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (β μ : ℝ) : Set (H → ℝ) :=
  {F : H → ℝ | 0 < μ ∧ 0 < β ∧ TauCeti.HasLipschitzGrad β F (gradient F) ∧
    ConvexOn ℝ Set.univ F ∧ (argminSet F).Nonempty ∧
    ∀ x : H, ∀ xStar ∈ argminSet F, F x - F xStar ≤ 1 / (2 * μ) * ‖gradient F x‖ ^ 2}

/-- Unfolding equation for `ConvexPLSmoothClass`. -/
theorem convexPLSmoothClass_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (β μ : ℝ) :
    ConvexPLSmoothClass H β μ =
      {F : H → ℝ | 0 < μ ∧ 0 < β ∧ TauCeti.HasLipschitzGrad β F (gradient F) ∧
        ConvexOn ℝ Set.univ F ∧ (argminSet F).Nonempty ∧
        ∀ x : H, ∀ xStar ∈ argminSet F, F x - F xStar ≤ 1 / (2 * μ) * ‖gradient F x‖ ^ 2} := rfl

/-- Membership characterization for `ConvexPLSmoothClass`. -/
@[simp, grind =]
theorem mem_convexPLSmoothClass_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {β μ : ℝ} {F : H → ℝ} :
    F ∈ ConvexPLSmoothClass H β μ ↔
      0 < μ ∧ 0 < β ∧ TauCeti.HasLipschitzGrad β F (gradient F) ∧
        ConvexOn ℝ Set.univ F ∧ (argminSet F).Nonempty ∧
        ∀ x : H, ∀ xStar ∈ argminSet F,
          F x - F xStar ≤ 1 / (2 * μ) * ‖gradient F x‖ ^ 2 := Iff.rfl

/-- The class $\mathcal{F}_{\mathrm{RSI}}^{\beta,\mu}$ of $\beta$-smooth functions with nonempty
minimizer set satisfying the restricted secant inequality with parameter $\mu > 0$. -/
def RsiSmoothClass (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (β μ : ℝ) : Set (H → ℝ) :=
  {F : H → ℝ | 0 < μ ∧ 0 < β ∧ TauCeti.HasLipschitzGrad β F (gradient F) ∧
    (argminSet F).Nonempty ∧
    ∀ x : H, ∀ xStar ∈ argminSet F, ‖x - xStar‖ = Metric.infDist x (argminSet F) →
      μ / 2 * Metric.infDist x (argminSet F) ^ 2 ≤ ⟪gradient F x, x - xStar⟫_ℝ}

/-- Unfolding equation for `RsiSmoothClass`. -/
theorem rsiSmoothClass_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (β μ : ℝ) :
    RsiSmoothClass H β μ =
      {F : H → ℝ | 0 < μ ∧ 0 < β ∧ TauCeti.HasLipschitzGrad β F (gradient F) ∧
        (argminSet F).Nonempty ∧
        ∀ x : H, ∀ xStar ∈ argminSet F, ‖x - xStar‖ = Metric.infDist x (argminSet F) →
          μ / 2 * Metric.infDist x (argminSet F) ^ 2 ≤ ⟪gradient F x, x - xStar⟫_ℝ} := rfl

/-- Membership characterization for `RsiSmoothClass`. -/
@[simp, grind =]
theorem mem_rsiSmoothClass_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {β μ : ℝ} {F : H → ℝ} :
    F ∈ RsiSmoothClass H β μ ↔
      0 < μ ∧ 0 < β ∧ TauCeti.HasLipschitzGrad β F (gradient F) ∧
        (argminSet F).Nonempty ∧
        ∀ x : H, ∀ xStar ∈ argminSet F, ‖x - xStar‖ = Metric.infDist x (argminSet F) →
          μ / 2 * Metric.infDist x (argminSet F) ^ 2 ≤ ⟪gradient F x, x - xStar⟫_ℝ := Iff.rfl

/-- The class $\mathcal{F}_{\mathrm{PL}}^{\beta,\mu}$ of possibly nonconvex $\beta$-smooth
functions with nonempty minimizer set satisfying the Polyak–Łojasiewicz inequality ($\mu > 0$). -/
def PLSmoothClass (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (β μ : ℝ) : Set (H → ℝ) :=
  {F : H → ℝ | 0 < μ ∧ 0 < β ∧ TauCeti.HasLipschitzGrad β F (gradient F) ∧
    (argminSet F).Nonempty ∧
    ∀ x : H, ∀ xStar ∈ argminSet F, F x - F xStar ≤ 1 / (2 * μ) * ‖gradient F x‖ ^ 2}

/-- Unfolding equation for `PLSmoothClass`. -/
theorem plSmoothClass_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (β μ : ℝ) :
    PLSmoothClass H β μ =
      {F : H → ℝ | 0 < μ ∧ 0 < β ∧ TauCeti.HasLipschitzGrad β F (gradient F) ∧
        (argminSet F).Nonempty ∧
        ∀ x : H, ∀ xStar ∈ argminSet F, F x - F xStar ≤ 1 / (2 * μ) * ‖gradient F x‖ ^ 2} := rfl

/-- Membership characterization for `PLSmoothClass`. -/
@[simp, grind =]
theorem mem_plSmoothClass_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {β μ : ℝ} {F : H → ℝ} :
    F ∈ PLSmoothClass H β μ ↔
      0 < μ ∧ 0 < β ∧ TauCeti.HasLipschitzGrad β F (gradient F) ∧
        (argminSet F).Nonempty ∧
        ∀ x : H, ∀ xStar ∈ argminSet F,
          F x - F xStar ≤ 1 / (2 * μ) * ‖gradient F x‖ ^ 2 := Iff.rfl

/-! ### Minimizer existence, quadratic growth, smooth class hierarchy, and PL value decay -/

section SmoothClassHierarchy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every objective in `StronglyConvexSmoothClass H β μ` admits a unique global minimizer in `H`. -/
theorem existsUnique_mem_argminSet_of_mem_stronglyConvexSmoothClass {β μ : ℝ} {F : H → ℝ}
    (hF : F ∈ StronglyConvexSmoothClass H β μ) : ∃! xStar : H, xStar ∈ argminSet F := by
  rcases mem_stronglyConvexSmoothClass_iff.mp hF with ⟨hμ, _, hsmooth, hsc⟩
  have hzero_prop : TauCeti.IsProper (0 : H → EReal) :=
    TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.zero_ne_bot, ⟨0, EReal.zero_ne_top⟩⟩
  have hzero_conv : Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ p.2} := by
    have hepi : {p : H × ℝ | (0 : H → EReal) p.1 ≤ p.2} = Set.univ ×ˢ Set.Ici (0 : ℝ) := by
      ext ⟨_, r⟩; change (0 : EReal) ≤ (r : EReal) ↔ True ∧ 0 ≤ r; simp
    exact hepi ▸ convex_univ.prod (convex_Ici 0)
  have hdom_eq : {x : H | (0 : H → EReal) x ≠ ⊤} = Set.univ := by ext; simp
  have hcomp_eq : TauCeti.compositeObj F (0 : H → EReal) = F :=
    funext (TauCeti.compositeObj_zero_right F)
  obtain ⟨xStar, hxStar, huniq⟩ :=
    TauCeti.existsUnique_isMinOn_compositeObj_of_strongConvexOn isClosed_univ (Set.subset_univ _)
      hzero_prop continuous_const.lowerSemicontinuous hzero_conv hμ hsc
      hsmooth.continuous.continuousOn.lowerSemicontinuousOn
  rw [hdom_eq, hcomp_eq] at hxStar huniq
  exact ⟨xStar, hxStar.2, fun y hy ↦ huniq y ⟨EReal.zero_ne_top, hy⟩⟩

/-- Every objective in `StronglyConvexSmoothClass H β μ` has a nonempty global minimizer set. -/
theorem argminSet_nonempty_of_mem_stronglyConvexSmoothClass {β μ : ℝ} {F : H → ℝ}
    (hF : F ∈ StronglyConvexSmoothClass H β μ) : (argminSet F).Nonempty :=
  let ⟨xStar, hxStar, _⟩ := existsUnique_mem_argminSet_of_mem_stronglyConvexSmoothClass hF
  ⟨xStar, hxStar⟩

/-- For `F ∈ StronglyConvexSmoothClass H β μ` and `xStar ∈ argminSet F`,
`argminSet F = {xStar}`. -/
theorem argminSet_eq_singleton_of_mem_stronglyConvexSmoothClass {β μ : ℝ} {F : H → ℝ}
    (hF : F ∈ StronglyConvexSmoothClass H β μ) {xStar : H} (hxStar : xStar ∈ argminSet F) :
    argminSet F = {xStar} := by
  obtain ⟨_, _, huniq⟩ := existsUnique_mem_argminSet_of_mem_stronglyConvexSmoothClass hF
  ext y
  simp only [mem_argminSet_iff, Set.mem_singleton_iff]
  exact ⟨fun hy ↦ (huniq y hy).trans (huniq xStar hxStar).symm, fun hy ↦ hy ▸ hxStar⟩

/-- Scaled quadratic non-vacuity witness: for `0 < μ` and `μ ≤ β`, `x ↦ (μ / 2) * ‖x‖ ^ 2` belongs
to `StronglyConvexSmoothClass H β μ` on any real Hilbert space `H`. -/
theorem half_mul_norm_sq_mem_stronglyConvexSmoothClass {β μ : ℝ} (hμ : 0 < μ) (hμβ : μ ≤ β) :
    (fun x : H ↦ μ / 2 * ‖x‖ ^ 2) ∈ StronglyConvexSmoothClass H β μ := by
  let Q : H → ℝ := fun x ↦ μ / 2 * ‖x‖ ^ 2
  have hderiv : ∀ x : H, HasFDerivAt Q (innerSL ℝ (μ • x)) x := fun x ↦ by
    have hsmul := ((TauCeti.hasLipschitzGrad_half_norm_sq (E := H)).hasFDerivAt x).const_smul μ
    rw [show (μ • fun y : H ↦ ‖y‖ ^ 2 / 2) = Q by ext y; simp [Q]; ring] at hsmul
    exact hsmul.congr_fderiv (by ext v; simp)
  have hgrad : gradient Q = fun x : H ↦ μ • x :=
    funext fun x ↦ gradient_eq_of_hasFDerivAt_innerSL (hderiv x)
  have hsmooth : TauCeti.HasLipschitzGrad β Q (gradient Q) := by
    rw [hgrad, TauCeti.hasLipschitzGrad_iff]
    refine ⟨(hμ.trans_le hμβ).le, hderiv, fun x y ↦ ?_⟩
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hμ.le]
    exact mul_le_mul_of_nonneg_right hμβ (norm_nonneg _)
  exact ⟨hμ, hμ.trans_le hμβ, hsmooth, TauCeti.strongConvexOn_half_mul_norm_sq μ⟩

/-- Every convex Polyak–Łojasiewicz smooth objective belongs to `PLSmoothClass`. -/
theorem convexPLSmoothClass_subset_plSmoothClass {β μ : ℝ} :
    ConvexPLSmoothClass H β μ ⊆ PLSmoothClass H β μ :=
  fun _ ⟨hμ, hβ, hsmooth, _, hne, hpl⟩ ↦ ⟨hμ, hβ, hsmooth, hne, hpl⟩

private theorem isPolyakLojasiewicz_of_mem_plSmoothClass {β μ : ℝ} {F : H → ℝ}
    (hF : F ∈ PLSmoothClass H β μ) {xStar : H} (hxStar : xStar ∈ argminSet F) :
    TauCeti.IsPolyakLojasiewicz μ (F xStar) F (gradient F) := by
  rcases mem_plSmoothClass_iff.mp hF with ⟨hμ, _, _, _, hpl⟩
  rw [TauCeti.isPolyakLojasiewicz_iff]
  refine ⟨hμ, fun x ↦ ⟨apply_le_of_mem_argminSet hxStar x, ?_⟩⟩
  have hmul := mul_le_mul_of_nonneg_left (hpl x xStar hxStar) (by positivity : 0 ≤ 2 * μ)
  have hrhs : 2 * μ * (1 / (2 * μ) * ‖gradient F x‖ ^ 2) = ‖gradient F x‖ ^ 2 := by
    have : 2 * μ ≠ 0 := by positivity
    field_simp
  rwa [hrhs] at hmul

/-- **Smooth Polyak–Łojasiewicz implies quadratic growth:** for every `F ∈ PLSmoothClass H β μ`,
`x : H`, and `xStar ∈ argminSet F`,
`μ / 2 * Metric.infDist x (argminSet F) ^ 2 ≤ F x - F xStar`. -/
theorem half_mul_infDist_sq_le_of_mem_plSmoothClass {β μ : ℝ} {F : H → ℝ}
    (hF : F ∈ PLSmoothClass H β μ) (x : H) {xStar : H} (hxStar : xStar ∈ argminSet F) :
    μ / 2 * Metric.infDist x (argminSet F) ^ 2 ≤ F x - F xStar := by
  have hpl := isPolyakLojasiewicz_of_mem_plSmoothClass hF hxStar
  rcases mem_plSmoothClass_iff.mp hF with ⟨hμ, hβ, hsmooth, _, _⟩
  have hstep_η : ∀ η ∈ Set.Ioo 0 (2 / β),
      Real.sqrt (μ / 2) * (1 - η * β / 2) * Metric.infDist x (argminSet F) ≤
        Real.sqrt (F x - F xStar) := by
    intro η hη
    have hη0 : 0 < η := hη.1
    have hfac : 0 < 1 - η * β / 2 := by linarith [(lt_div_iff₀ hβ).mp hη.2]
    let c : ℝ := Real.sqrt (μ / 2) * (1 - η * β / 2)
    have hc : 0 < c := mul_pos (Real.sqrt_pos.mpr (by positivity)) hfac
    let z : ℕ → H := fun k ↦ (fun u ↦ u - η • gradient F u)^[k] x
    let Δ : ℕ → ℝ := fun k ↦ F (z k) - F xStar
    have hΔ_nonneg : ∀ k : ℕ, 0 ≤ Δ k :=
      fun k ↦ sub_nonneg.mpr (apply_le_of_mem_argminSet hxStar (z k))
    have hz_succ : ∀ k : ℕ, z (k + 1) = z k - η • gradient F (z k) :=
      fun k ↦ Function.iterate_succ_apply' _ k x
    have hroot_step : ∀ k : ℕ, c * ‖z (k + 1) - z k‖ ≤ Real.sqrt (Δ k) - Real.sqrt (Δ (k + 1)) := by
      intro k
      have hdisp : ‖z (k + 1) - z k‖ = η * ‖gradient F (z k)‖ := by
        rw [hz_succ k, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hη0.le]
      rcases (hΔ_nonneg k).eq_or_lt with h0 | hpos
      · have hmin_zk : z k ∈ argminSet F :=
          mem_argminSet_of_apply_le hxStar (by dsimp only [Δ] at h0; linarith)
        have hg0 : gradient F (z k) = 0 := gradient_eq_zero_of_mem_argminSet hmin_zk
        have hzk1 : z (k + 1) = z k := by simp [hz_succ k, hg0]
        have hΔk1 : Δ (k + 1) = Δ k := by dsimp only [Δ]; rw [hzk1]
        rw [hzk1, hΔk1, sub_self, norm_zero, mul_zero, sub_self]
      · have hsm := hsmooth.apply_le_add_inner_add_div_norm_sq (z k) (z (k + 1))
        have hstep_sub : z (k + 1) - z k = -(η • gradient F (z k)) := by rw [hz_succ k]; abel
        rw [hstep_sub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          norm_neg, norm_smul, Real.norm_of_nonneg hη0.le, mul_pow] at hsm
        have hdesc : η * (1 - η * β / 2) * ‖gradient F (z k)‖ ^ 2 ≤ Δ k - Δ (k + 1) := by
          dsimp only [Δ]; nlinarith
        have hΔ_le : Δ (k + 1) ≤ Δ k := by
          linarith [mul_nonneg (mul_nonneg hη0.le hfac.le) (sq_nonneg ‖gradient F (z k)‖)]
        have hsqrt_pos : 0 < Real.sqrt (Δ k) := Real.sqrt_pos.mpr hpos
        have hsqrt_le : Real.sqrt (Δ (k + 1)) ≤ Real.sqrt (Δ k) := Real.sqrt_le_sqrt hΔ_le
        have hdiff_sq : (Real.sqrt (Δ k) + Real.sqrt (Δ (k + 1))) *
            (Real.sqrt (Δ k) - Real.sqrt (Δ (k + 1))) = Δ k - Δ (k + 1) := by
          nlinarith [Real.sq_sqrt (hΔ_nonneg k), Real.sq_sqrt (hΔ_nonneg (k + 1))]
        have hgrad_lb : 2 * Real.sqrt (μ / 2) * Real.sqrt (Δ k) ≤ ‖gradient F (z k)‖ := by
          refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
          have hplk : 2 * μ * Δ k ≤ ‖gradient F (z k)‖ ^ 2 :=
            ((TauCeti.isPolyakLojasiewicz_iff.mp hpl).2 (z k)).2
          have hsq : (2 * Real.sqrt (μ / 2) * Real.sqrt (Δ k)) ^ 2 = 2 * μ * Δ k := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (hΔ_nonneg k)]; ring
          linarith
        have hmul_lb : 2 * Real.sqrt (Δ k) * (c * ‖z (k + 1) - z k‖) ≤
            η * (1 - η * β / 2) * ‖gradient F (z k)‖ ^ 2 := by
          rw [hdisp]
          have h1 := mul_le_mul_of_nonneg_right hgrad_lb
            (mul_nonneg (mul_nonneg hη0.le hfac.le) (norm_nonneg (gradient F (z k))))
          dsimp only [c]; nlinarith
        have hmul_ub : Δ k - Δ (k + 1) ≤
            2 * Real.sqrt (Δ k) * (Real.sqrt (Δ k) - Real.sqrt (Δ (k + 1))) := by
          rw [← hdiff_sq]; nlinarith
        exact le_of_mul_le_mul_left (hmul_lb.trans (hdesc.trans hmul_ub)) (by positivity)
    have htel : ∀ m d : ℕ, c * ‖z (m + d) - z m‖ ≤ Real.sqrt (Δ m) - Real.sqrt (Δ (m + d)) := by
      intro m d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc]
        have htri : ‖z (m + d + 1) - z m‖ ≤ ‖z (m + d + 1) - z (m + d)‖ + ‖z (m + d) - z m‖ := by
          rw [show z (m + d + 1) - z m = (z (m + d + 1) - z (m + d)) + (z (m + d) - z m) by abel]
          exact norm_add_le _ _
        linarith [mul_le_mul_of_nonneg_left htri hc.le, hroot_step (m + d)]
    have hdist_le : ∀ {m n : ℕ}, m ≤ n → ‖z n - z m‖ ≤ Real.sqrt (Δ m) / c := by
      intro m n hmn
      rw [le_div_iff₀' hc]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      linarith [htel m d, Real.sqrt_nonneg (Δ (m + d))]
    have hΔ_tendsto : Filter.Tendsto Δ Filter.atTop (nhds 0) := by
      let q : ℝ := 1 - 2 * μ * η * (1 - η * β / 2)
      have hrate := fun k : ℕ ↦ TauCeti.sub_le_pow_mul_of_isPolyakLojasiewicz hβ
        hsmooth.apply_le_add_inner_add_div_norm_sq hpl hη x k
      rcases (hΔ_nonneg 0).eq_or_lt with hΔ0 | hΔ0_pos
      · have hzero : Δ = fun _ ↦ 0 := by
          ext k
          have hk := (hrate k).2.2
          have h0_k : 0 ≤ F ((fun u ↦ u - η • gradient F u)^[k] x) - F xStar := hΔ_nonneg k
          dsimp only [Δ, z] at hΔ0 ⊢
          rw [Function.iterate_zero_apply] at hΔ0
          linarith [show (1 - 2 * μ * η * (1 - η * β / 2)) ^ k * (F x - F xStar) = 0 by
            rw [← hΔ0, mul_zero]]
        exact hzero ▸ tendsto_const_nhds
      · have hq_lt : q < 1 := by dsimp only [q]; linarith [(hrate 0).1]
        have hq_nonneg : 0 ≤ q := nonneg_of_mul_nonneg_left
          ((hΔ_nonneg 1).trans (by simpa [Δ, z, q] using (hrate 1).2.2)) hΔ0_pos
        have hpow : Filter.Tendsto (fun k : ℕ ↦ q ^ k * Δ 0) Filter.atTop (nhds 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt).mul_const (Δ 0)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow hΔ_nonneg
          (fun k ↦ (hrate k).2.2)
    have hsqrt_tendsto : Filter.Tendsto (fun k : ℕ ↦ Real.sqrt (Δ k)) Filter.atTop (nhds 0) :=
      (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp hΔ_tendsto
    have hcauchy : CauchySeq z := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hlim : Filter.Tendsto (fun N : ℕ ↦ 2 * (Real.sqrt (Δ N) / c)) Filter.atTop (nhds 0) := by
        simpa using (hsqrt_tendsto.div_const c).const_mul 2
      rcases (hlim.eventually (gt_mem_nhds hε)).exists with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      calc dist (z m) (z n) ≤ dist (z m) (z N) + dist (z n) (z N) := dist_triangle_right _ _ _
        _ = ‖z m - z N‖ + ‖z n - z N‖ := by rw [dist_eq_norm, dist_eq_norm]
        _ ≤ Real.sqrt (Δ N) / c + Real.sqrt (Δ N) / c := add_le_add (hdist_le hm) (hdist_le hn)
        _ < ε := by linarith
    obtain ⟨zInf, hzInf⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hF_tendsto : Filter.Tendsto Δ Filter.atTop (nhds (F zInf - F xStar)) :=
      (hsmooth.continuous.continuousAt.tendsto.comp hzInf).sub_const (F xStar)
    have hzInf_mem : zInf ∈ argminSet F :=
      mem_argminSet_of_apply_le hxStar (by linarith [tendsto_nhds_unique hF_tendsto hΔ_tendsto])
    have hbound_lim : c * ‖zInf - x‖ ≤ Real.sqrt (Δ 0) :=
      le_of_tendsto (((hzInf.sub_const x).norm).const_mul c)
        (Filter.Eventually.of_forall fun n ↦ by
          have hn := htel 0 n
          rw [zero_add] at hn
          exact hn.trans (sub_le_self _ (Real.sqrt_nonneg _)))
    calc c * Metric.infDist x (argminSet F)
        ≤ c * dist x zInf :=
          mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hzInf_mem) hc.le
      _ = c * ‖zInf - x‖ := by rw [dist_eq_norm, norm_sub_rev]
      _ ≤ Real.sqrt (F x - F xStar) := hbound_lim
  have hev : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
      Real.sqrt (μ / 2) * (1 - η * β / 2) * Metric.infDist x (argminSet F) ≤
        Real.sqrt (F x - F xStar) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (by positivity : 0 < 2 / β)) hstep_η
  have hcont : Continuous (fun η : ℝ ↦
      Real.sqrt (μ / 2) * (1 - η * β / 2) * Metric.infDist x (argminSet F)) := by fun_prop
  have hsqrt_ineq : Real.sqrt (μ / 2) * Metric.infDist x (argminSet F) ≤
      Real.sqrt (F x - F xStar) := by
    simpa using le_of_tendsto hcont.continuousWithinAt hev
  have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) Metric.infDist_nonneg) hsqrt_ineq 2
  rwa [mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (sub_nonneg.mpr (apply_le_of_mem_argminSet hxStar x))] at hsq

/-- Inclusion $\mathcal{F}_{\mathrm{SC}}^{\beta,\mu} \subseteq
\mathcal{F}_{\mathrm{cPL}}^{\beta,\mu}$ on any real Hilbert space `H`. -/
theorem stronglyConvexSmoothClass_subset_convexPLSmoothClass {β μ : ℝ} :
    StronglyConvexSmoothClass H β μ ⊆ ConvexPLSmoothClass H β μ := by
  intro F hF
  rcases mem_stronglyConvexSmoothClass_iff.mp hF with ⟨hμ, hβ, hsmooth, hsc⟩
  refine ⟨hμ, hβ, hsmooth, strongConvexOn_zero.mp (hsc.mono hμ.le),
    argminSet_nonempty_of_mem_stronglyConvexSmoothClass hF, fun x xStar hxStar ↦ ?_⟩
  have hpar := hsc.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) xStar
  rw [show xStar - x = -(x - xStar) by abel, inner_neg_right, norm_neg] at hpar
  have hmul : 2 * μ * (F x - F xStar) ≤ ‖gradient F x‖ ^ 2 := by
    nlinarith [real_inner_le_norm (gradient F x) (x - xStar),
      sq_nonneg (‖gradient F x‖ - μ * ‖x - xStar‖)]
  rw [show 1 / (2 * μ) * ‖gradient F x‖ ^ 2 = ‖gradient F x‖ ^ 2 / (2 * μ) by ring,
    le_div_iff₀ (by positivity)]
  linarith

/-- Inclusion $\mathcal{F}_{\mathrm{cPL}}^{\beta,\mu} \subseteq
\mathcal{F}_{\mathrm{RSI}}^{\beta,\mu}$ on any real Hilbert space `H`. -/
theorem convexPLSmoothClass_subset_rsiSmoothClass {β μ : ℝ} :
    ConvexPLSmoothClass H β μ ⊆ RsiSmoothClass H β μ := by
  intro F hF
  have hF_pl : F ∈ PLSmoothClass H β μ := convexPLSmoothClass_subset_plSmoothClass hF
  rcases mem_convexPLSmoothClass_iff.mp hF with ⟨hμ, hβ, hsmooth, hconv, hne, _⟩
  refine ⟨hμ, hβ, hsmooth, hne, fun x xStar hxStar _ ↦ ?_⟩
  have hqg := half_mul_infDist_sq_le_of_mem_plSmoothClass hF_pl x hxStar
  have hsupp := hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) xStar
  rw [show xStar - x = -(x - xStar) by abel, inner_neg_right] at hsupp
  linarith

/-- Transitive inclusion $\mathcal{F}_{\mathrm{SC}}^{\beta,\mu} \subseteq
\mathcal{F}_{\mathrm{RSI}}^{\beta,\mu}$ on any real Hilbert space `H`. -/
theorem stronglyConvexSmoothClass_subset_rsiSmoothClass {β μ : ℝ} :
    StronglyConvexSmoothClass H β μ ⊆ RsiSmoothClass H β μ :=
  stronglyConvexSmoothClass_subset_convexPLSmoothClass.trans
    convexPLSmoothClass_subset_rsiSmoothClass

/-- Inclusion $\mathcal{F}_{\mathrm{RSI}}^{\beta,\mu} \subseteq
\mathcal{F}_{\mathrm{PL}}^{\beta,\mu^2/(4\beta)}$ on any proper real Hilbert space `H` (including
`EuclideanSpace ℝ (Fin d)`). -/
theorem rsiSmoothClass_subset_plSmoothClass [ProperSpace H] {β μ : ℝ} :
    RsiSmoothClass H β μ ⊆ PLSmoothClass H β (μ ^ 2 / (4 * β)) := by
  intro F hF
  rcases mem_rsiSmoothClass_iff.mp hF with ⟨hμ, hβ, hsmooth, hne, hrsi⟩
  refine ⟨by positivity, hβ, hsmooth, hne, fun x xStar hxStar ↦ ?_⟩
  obtain ⟨xProj, hxProj, hdist⟩ :=
    (isClosed_argminSet_of_continuous hsmooth.continuous).exists_infDist_eq_dist hne x
  have hnorm_eq : ‖x - xProj‖ = Metric.infDist x (argminSet F) := by rw [hdist, dist_eq_norm]
  have hsec : μ / 2 * ‖x - xProj‖ ^ 2 ≤ ‖gradient F x‖ * ‖x - xProj‖ := by
    have h1 := hrsi x xProj hxProj hnorm_eq
    rw [← hnorm_eq] at h1
    exact h1.trans (real_inner_le_norm _ _)
  have hgrad_sq : μ ^ 2 / 4 * ‖x - xProj‖ ^ 2 ≤ ‖gradient F x‖ ^ 2 := by
    rcases (norm_nonneg (x - xProj)).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hsq := pow_le_pow_left₀ (by positivity)
        (le_of_mul_le_mul_right (by nlinarith) hpos : μ / 2 * ‖x - xProj‖ ≤ ‖gradient F x‖) 2
      nlinarith
  have hval_eq : F xStar = F xProj := apply_eq_of_mem_argminSet hxStar hxProj
  have hub := hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hxProj x
  have hmul := mul_le_mul_of_nonneg_left hgrad_sq (by positivity : 0 ≤ 2 * β / μ ^ 2)
  have hlhs : 2 * β / μ ^ 2 * (μ ^ 2 / 4 * ‖x - xProj‖ ^ 2) = β / 2 * ‖x - xProj‖ ^ 2 := by
    field_simp [hμ.ne']; ring
  have hrhs : 2 * β / μ ^ 2 * ‖gradient F x‖ ^ 2 =
      1 / (2 * (μ ^ 2 / (4 * β))) * ‖gradient F x‖ ^ 2 := by
    field_simp [hμ.ne', hβ.ne']; ring
  rw [hval_eq, ← hrhs]
  linarith [hlhs]

/-- Linear function-value convergence of gradient descent with step size `1 / β` over
`PLSmoothClass H β μ`. -/
theorem gradDescent_sub_le_pow_of_mem_plSmoothClass {β μ : ℝ} {F : H → ℝ}
    (hF : F ∈ PLSmoothClass H β μ) {xStar : H} (hxStar : xStar ∈ argminSet F)
    (x₀ : H) (t : ℕ) :
    F ((fun u ↦ u - (1 / β) • gradient F u)^[t] x₀) - F xStar ≤
      (1 - μ / β) ^ t * (F x₀ - F xStar) := by
  have hpl := isPolyakLojasiewicz_of_mem_plSmoothClass hF hxStar
  rcases mem_plSmoothClass_iff.mp hF with ⟨_, hβ, hsmooth, _, _⟩
  exact (TauCeti.sub_le_one_sub_div_pow_mul_of_isPolyakLojasiewicz hβ
    hsmooth.apply_le_add_inner_add_div_norm_sq hpl x₀ t).2

end SmoothClassHierarchy

/-! ### Nonconvex smooth restricted secant witness -/

/-- Concrete nonconvex smooth restricted secant witness
`x ↦ ‖x‖ ^ 2 + (3 / 2) * Real.sin (x.ofLp 0) ^ 2` on `EuclideanSpace ℝ (Fin 1)`. -/
def nonconvexRsiWitness (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ‖x‖ ^ 2 + (3 / 2 : ℝ) * Real.sin (x.ofLp 0) ^ 2

/-- Unfolding equation for `nonconvexRsiWitness`. -/
theorem nonconvexRsiWitness_def :
    nonconvexRsiWitness =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 + (3 / 2 : ℝ) * Real.sin (x.ofLp 0) ^ 2 := rfl

/-- Pointwise formula for `nonconvexRsiWitness`. -/
@[simp, grind =]
theorem nonconvexRsiWitness_apply (x : EuclideanSpace ℝ (Fin 1)) :
    nonconvexRsiWitness x = ‖x‖ ^ 2 + (3 / 2 : ℝ) * Real.sin (x.ofLp 0) ^ 2 := rfl

private theorem hasFDerivAt_nonconvexRsiWitness (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt nonconvexRsiWitness
      (innerSL ℝ (WithLp.toLp 2 fun _ : Fin 1 ↦
        2 * x.ofLp 0 + (3 / 2 : ℝ) * Real.sin (2 * x.ofLp 0))) x := by
  let t : ℝ := x.ofLp 0
  have hscalar : HasDerivAt (fun s : ℝ ↦ s ^ 2 + (3 / 2 : ℝ) * Real.sin s ^ 2)
      (2 * t + (3 / 2 : ℝ) * Real.sin (2 * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      have h := (hasDerivAt_id' t).mul (hasDerivAt_id' t)
      have hfn : ((fun s : ℝ ↦ s) * fun s : ℝ ↦ s) = fun s : ℝ ↦ s ^ 2 := by ext s; simp [sq]
      rwa [hfn, show 1 * t + t * 1 = 2 * t by ring] at h
    have h2 : HasDerivAt (fun s : ℝ ↦ (3 / 2 : ℝ) * Real.sin s ^ 2)
        ((3 / 2 : ℝ) * Real.sin (2 * t)) t := by
      have hsin := (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_sin t)
      have hfn : Real.sin * Real.sin = fun s : ℝ ↦ Real.sin s ^ 2 := by ext s; simp [sq]
      rw [hfn, show Real.cos t * Real.sin t + Real.sin t * Real.cos t = Real.sin (2 * t) by
        rw [Real.sin_two_mul]; ring] at hsin
      exact hsin.const_mul (3 / 2 : ℝ)
    exact h1.add h2
  have hcomp := hscalar.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hfun : ((fun s : ℝ ↦ s ^ 2 + (3 / 2 : ℝ) * Real.sin s ^ 2) ∘
      ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) = nonconvexRsiWitness := by
    ext y; simp [nonconvexRsiWitness_apply, EuclideanSpace.real_norm_sq_eq]
  rw [hfun] at hcomp
  exact hcomp.congr_fderiv (by ext v; simp [PiLp.inner_apply, t, mul_comm])

/-- `nonconvexRsiWitness` belongs to `RsiSmoothClass (EuclideanSpace ℝ (Fin 1)) 5 2` and is not
convex on `Set.univ`. -/
theorem nonconvexRsiWitness_mem_rsiSmoothClass_and_not_convexOn :
    nonconvexRsiWitness ∈ RsiSmoothClass (EuclideanSpace ℝ (Fin 1)) 5 2 ∧
      ¬ ConvexOn ℝ Set.univ nonconvexRsiWitness := by
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ 2 * x.ofLp 0 + (3 / 2 : ℝ) * Real.sin (2 * x.ofLp 0)
  have hgrad : gradient nonconvexRsiWitness = g :=
    funext fun x ↦ gradient_eq_of_hasFDerivAt_innerSL (hasFDerivAt_nonconvexRsiWitness x)
  have hargmin : argminSet nonconvexRsiWitness = {0} := by
    ext x
    simp only [mem_argminSet_iff, isMinOn_univ_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun hx y ↦ ?_⟩
    · have h0 : nonconvexRsiWitness x ≤ 0 := by simpa [nonconvexRsiWitness_apply] using h 0
      have hsq : 0 ≤ (3 / 2 : ℝ) * Real.sin (x.ofLp 0) ^ 2 := by positivity
      have hnorm0 : ‖x‖ ^ 2 ≤ 0 := by rw [nonconvexRsiWitness_apply] at h0; linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg ‖x‖)))
    · rw [hx]
      simp only [nonconvexRsiWitness_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, WithLp.ofLp_zero, Pi.zero_apply, Real.sin_zero, mul_zero,
        add_zero]
      positivity
  refine ⟨⟨by norm_num, by norm_num, ?_, ⟨0, by simp [hargmin]⟩, ?_⟩, ?_⟩
  · rw [hgrad, TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num, hasFDerivAt_nonconvexRsiWitness, fun x y ↦ ?_⟩
    have hnorm_diff : ‖x - y‖ = |x.ofLp 0 - y.ofLp 0| := by
      have hsq : ‖x - y‖ ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (x - y)), hsq]
    have hg_norm : ‖g x - g y‖ =
        |(2 * x.ofLp 0 + (3 / 2 : ℝ) * Real.sin (2 * x.ofLp 0)) -
          (2 * y.ofLp 0 + (3 / 2 : ℝ) * Real.sin (2 * y.ofLp 0))| := by
      have hsq : ‖g x - g y‖ ^ 2 =
          ((2 * x.ofLp 0 + (3 / 2 : ℝ) * Real.sin (2 * x.ofLp 0)) -
            (2 * y.ofLp 0 + (3 / 2 : ℝ) * Real.sin (2 * y.ofLp 0))) ^ 2 := by
        simp [EuclideanSpace.real_norm_sq_eq, g]
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (g x - g y)), hsq]
    rw [hg_norm, hnorm_diff]
    have hsin_lip : |Real.sin (2 * x.ofLp 0) - Real.sin (2 * y.ofLp 0)| ≤
        2 * |x.ofLp 0 - y.ofLp 0| := by
      calc |Real.sin (2 * x.ofLp 0) - Real.sin (2 * y.ofLp 0)|
          ≤ |2 * x.ofLp 0 - 2 * y.ofLp 0| := Real.abs_sin_sub_sin_le _ _
        _ = 2 * |x.ofLp 0 - y.ofLp 0| := by
            rw [show 2 * x.ofLp 0 - 2 * y.ofLp 0 = 2 * (x.ofLp 0 - y.ofLp 0) by ring, abs_mul,
              abs_of_pos two_pos]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [(abs_le.mp hsin_lip).1, neg_le_abs (x.ofLp 0 - y.ofLp 0)]
    · linarith [(abs_le.mp hsin_lip).2, le_abs_self (x.ofLp 0 - y.ofLp 0)]
  · intro x xStar hxStar _
    rw [hargmin] at hxStar ⊢
    rw [Set.mem_singleton_iff.mp hxStar, Metric.infDist_singleton, dist_zero_right, sub_zero, hgrad]
    have hnorm_sq : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
    have hinner : ⟪g x, x⟫_ℝ =
        2 * x.ofLp 0 ^ 2 + (3 / 2 : ℝ) * x.ofLp 0 * Real.sin (2 * x.ofLp 0) := by
      simp [PiLp.inner_apply, g]; ring
    rw [hnorm_sq, hinner]
    suffices hpos : ∀ s : ℝ, 0 ≤ s →
        2 / 2 * s ^ 2 ≤ 2 * s ^ 2 + (3 / 2 : ℝ) * s * Real.sin (2 * s) by
      rcases le_total 0 (x.ofLp 0) with hs | hs
      · exact hpos (x.ofLp 0) hs
      · have hp := hpos (-x.ofLp 0) (neg_nonneg.mpr hs)
        rw [show 2 * -x.ofLp 0 = -(2 * x.ofLp 0) by ring, Real.sin_neg] at hp
        linarith [show (-x.ofLp 0) ^ 2 = x.ofLp 0 ^ 2 by ring,
          show (3 / 2 : ℝ) * -x.ofLp 0 * -Real.sin (2 * x.ofLp 0) =
            (3 / 2 : ℝ) * x.ofLp 0 * Real.sin (2 * x.ofLp 0) by ring]
    intro s hs
    by_cases hs_pi : s ≤ Real.pi / 2
    · nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith : 2 * s ≤ Real.pi)]
    · push Not at hs_pi
      nlinarith [Real.pi_gt_d2, Real.neg_one_le_sin (2 * s)]
  · intro hconv
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ Real.pi / 4
    let x₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 3 * Real.pi / 4
    have hmid := hconv.2 (Set.mem_univ x₁) (Set.mem_univ x₂)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid_pt : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.pi / 2) := by
      ext i; fin_cases i; simp [x₁, x₂]; ring
    have hsin34 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_four]
    have hsq2 : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hmid_pt] at hmid
    simp only [smul_eq_mul, nonconvexRsiWitness_apply, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_one, x₁, x₂, Real.sin_pi_div_two, Real.sin_pi_div_four, hsin34, hsq2] at hmid
    nlinarith [Real.pi_lt_d2, Real.pi_pos]

/-- Strict inclusion $\mathcal{F}_{\mathrm{cPL}}^{5,2} \subset \mathcal{F}_{\mathrm{RSI}}^{5,2}$ on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem convexPLSmoothClass_ssubset_rsiSmoothClass_five_two :
    ConvexPLSmoothClass (EuclideanSpace ℝ (Fin 1)) 5 2 ⊂
      RsiSmoothClass (EuclideanSpace ℝ (Fin 1)) 5 2 := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨convexPLSmoothClass_subset_rsiSmoothClass, fun heq ↦ ?_⟩
  rcases nonconvexRsiWitness_mem_rsiSmoothClass_and_not_convexOn with ⟨hrsi, hnconv⟩
  rw [← heq, mem_convexPLSmoothClass_iff] at hrsi
  exact hnconv hrsi.2.2.2.1

/-! ### Gradient descent baseline on $\mathcal{F}_{\mathrm{RSI}}^{\beta,\mu}$ -/

section GradDescentBaseline

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Stationary gradient descent baseline operator `π(F, x) = x - η • gradient F x`. -/
def gradDescentBaseline (η : ℝ) (F : H → ℝ) (x : H) : H := x - η • gradient F x

/-- Unfolding equation for `gradDescentBaseline`. -/
theorem gradDescentBaseline_def (η : ℝ) (F : H → ℝ) (x : H) :
    gradDescentBaseline η F x = x - η • gradient F x := rfl

/-- Pointwise evaluation of `gradDescentBaseline`. -/
@[simp, grind =]
theorem gradDescentBaseline_apply (η : ℝ) (F : H → ℝ) (x : H) :
    gradDescentBaseline η F x = x - η • gradient F x := rfl

/-- For `0 ≤ η` and `β`-smooth `F`, `gradDescentBaseline η F` is `(1 + η * β)`-Lipschitz. -/
theorem lipschitzWith_gradDescentBaseline {η β : ℝ} {F : H → ℝ}
    (hη : 0 ≤ η) (hsmooth : TauCeti.HasLipschitzGrad β F (gradient F)) :
    LipschitzWith (Real.toNNReal (1 + η * β)) (gradDescentBaseline η F) := by
  have hβ0 : 0 ≤ β := hsmooth.nonneg
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity), gradDescentBaseline_apply,
    gradDescentBaseline_apply,
    show (x - η • gradient F x) - (y - η • gradient F y) =
      (x - y) - η • (gradient F x - gradient F y) by rw [smul_sub]; abel]
  calc ‖(x - y) - η • (gradient F x - gradient F y)‖
      ≤ ‖x - y‖ + ‖η • (gradient F x - gradient F y)‖ := norm_sub_le _ _
    _ = ‖x - y‖ + η * ‖gradient F x - gradient F y‖ := by rw [norm_smul, Real.norm_of_nonneg hη]
    _ ≤ ‖x - y‖ + η * (β * ‖x - y‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsmooth.lipschitz x y) hη)
    _ = (1 + η * β) * ‖x - y‖ := by ring

/-- For `η ≠ 0` and `F ∈ PLSmoothClass H β μ`, the fixed points of `gradDescentBaseline η F`
coincide with `argminSet F`. -/
theorem fixedPointSet_gradDescentBaseline_of_pl {η β μ : ℝ} {F : H → ℝ}
    (hη : η ≠ 0) (hF : F ∈ PLSmoothClass H β μ) :
    fixedPointSet (gradDescentBaseline η) F = argminSet F := by
  rcases mem_plSmoothClass_iff.mp hF with ⟨_, _, _, ⟨xStar, hxStar⟩, hpl⟩
  ext x
  rw [mem_fixedPointSet_iff, gradDescentBaseline_apply, sub_eq_self, smul_eq_zero, or_iff_right hη]
  refine ⟨fun hg ↦ ?_, gradient_eq_zero_of_mem_argminSet⟩
  have hle := hpl x xStar hxStar
  rw [hg, norm_zero] at hle
  norm_num at hle
  exact mem_argminSet_of_apply_le hxStar hle

/-- For `0 < η` and `F ∈ RsiSmoothClass H β μ` on a proper Hilbert space,
`fixedPointSet (gradDescentBaseline η) F = argminSet F`. -/
theorem fixedPointSet_gradDescentBaseline_of_rsi [ProperSpace H] {η β μ : ℝ} {F : H → ℝ}
    (hη : 0 < η) (hF : F ∈ RsiSmoothClass H β μ) :
    fixedPointSet (gradDescentBaseline η) F = argminSet F :=
  fixedPointSet_gradDescentBaseline_of_pl hη.ne' (rsiSmoothClass_subset_plSmoothClass hF)

/-- General step-size monotonic linear convergence of `gradDescentBaseline η` over
`RsiSmoothClass H β μ` for `0 < μ`, `μ < 2 * β`, and `η ∈ Set.Ioo 0 (μ / β ^ 2)`, with contraction
rate `Real.sqrt (1 - η * μ + η ^ 2 * β ^ 2)`. -/
theorem gradDescentBaseline_memExp_rsi_of_mem_Ioo [ProperSpace H] {β μ η : ℝ}
    (hμ : 0 < μ) (hμβ : μ < 2 * β) (hη : η ∈ Set.Ioo 0 (μ / β ^ 2)) :
    MemExp (gradDescentBaseline η) (RsiSmoothClass H β μ)
      (Real.sqrt (1 - η * μ + η ^ 2 * β ^ 2)) (ofBaseline (gradDescentBaseline η)) := by
  have hβ : 0 < β := by linarith
  have hη0 : 0 < η := hη.1
  have hη_ub : η * β ^ 2 < μ := (lt_div_iff₀ (sq_pos_of_pos hβ)).mp hη.2
  let r : ℝ := 1 - η * μ + η ^ 2 * β ^ 2
  have hr_pos : 0 < r := by
    have hsq : 0 ≤ (η * β - μ / (2 * β)) ^ 2 := sq_nonneg _
    have hgap : 0 < (2 * β - μ) * (2 * β + μ) / (4 * β ^ 2) :=
      div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    have hident : r = (η * β - μ / (2 * β)) ^ 2 + (2 * β - μ) * (2 * β + μ) / (4 * β ^ 2) := by
      dsimp only [r]; field_simp [hβ.ne']; ring
    linarith
  have hr_lt : r < 1 := by dsimp only [r]; nlinarith [mul_pos hη0 (sub_pos.mpr hη_ub)]
  rw [memExp_ofBaseline_iff]
  refine ⟨⟨Real.sqrt_pos.mpr hr_pos, (Real.sqrt_lt' zero_lt_one).mpr (by linarith)⟩,
    fun F hF ↦ ?_, fun F hF x ↦ ?_⟩
  · rw [fixedPointSet_gradDescentBaseline_of_rsi hη0 hF]
    exact (mem_rsiSmoothClass_iff.mp hF).2.2.2.1
  · rw [fixedPointSet_gradDescentBaseline_of_rsi hη0 hF]
    rcases mem_rsiSmoothClass_iff.mp hF with ⟨_, _, hsmooth, hne, hrsi⟩
    obtain ⟨xStar, hxStar, hdist⟩ :=
      (isClosed_argminSet_of_continuous hsmooth.continuous).exists_infDist_eq_dist hne x
    have hnorm_eq : ‖x - xStar‖ = Metric.infDist x (argminSet F) := by rw [hdist, dist_eq_norm]
    have hg_lip : ‖gradient F x‖ ^ 2 ≤ β ^ 2 * ‖x - xStar‖ ^ 2 := by
      have h1 := hsmooth.lipschitz x xStar
      rw [gradient_eq_zero_of_mem_argminSet hxStar, sub_zero] at h1
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsec : μ / 2 * ‖x - xStar‖ ^ 2 ≤ ⟪gradient F x, x - xStar⟫_ℝ := by
      have h1 := hrsi x xStar hxStar hnorm_eq
      rwa [← hnorm_eq] at h1
    have hstep_sq : ‖gradDescentBaseline η F x - xStar‖ ^ 2 ≤
        (Real.sqrt r * Metric.infDist x (argminSet F)) ^ 2 := by
      rw [gradDescentBaseline_apply,
        show x - η • gradient F x - xStar = (x - xStar) - η • gradient F x by abel,
        norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη0.le, mul_pow, real_inner_smul_right,
        real_inner_comm (gradient F x) (x - xStar), mul_pow, Real.sq_sqrt hr_pos.le, ← hnorm_eq]
      dsimp only [r]; nlinarith
    exact (Metric.infDist_le_dist_of_mem hxStar).trans <| by
      rw [dist_eq_norm]
      exact le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (Real.sqrt_nonneg r) Metric.infDist_nonneg) hstep_sq

/-- Optimal step-size monotonic linear convergence of `gradDescentBaseline (μ / (2 * β ^ 2))` over
`RsiSmoothClass H β μ` (`0 < μ`, `μ < 2 * β`), with contraction rate
`Real.sqrt (1 - μ ^ 2 / (4 * β ^ 2))`. -/
theorem gradDescentBaseline_memExp_rsi [ProperSpace H] {β μ : ℝ}
    (hμ : 0 < μ) (hμβ : μ < 2 * β) :
    MemExp (gradDescentBaseline (μ / (2 * β ^ 2))) (RsiSmoothClass H β μ)
      (Real.sqrt (1 - μ ^ 2 / (4 * β ^ 2)))
      (ofBaseline (gradDescentBaseline (μ / (2 * β ^ 2)))) := by
  have hβ : 0 < β := by linarith
  have hη : μ / (2 * β ^ 2) ∈ Set.Ioo 0 (μ / β ^ 2) := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hβ]
  have hrate : 1 - (μ / (2 * β ^ 2)) * μ + (μ / (2 * β ^ 2)) ^ 2 * β ^ 2 =
      1 - μ ^ 2 / (4 * β ^ 2) := by field_simp [hβ.ne']; ring
  simpa [hrate] using gradDescentBaseline_memExp_rsi_of_mem_Ioo (H := H) hμ hμβ hη

/-- Automatic update regularity of `gradDescentBaseline (μ / (2 * β ^ 2))` on
`RsiSmoothClass H β μ` (`0 < μ`, `μ < 2 * β`). -/
theorem isRegularAlg_gradDescentBaseline_rsi [ProperSpace H] {β μ : ℝ}
    (hμ : 0 < μ) (hμβ : μ < 2 * β) :
    IsRegularAlg 0 (Real.sqrt (1 - μ ^ 2 / (4 * β ^ 2))) (RsiSmoothClass H β μ)
      (ofBaseline (gradDescentBaseline (μ / (2 * β ^ 2)))) := by
  have hβ : 0 < β := by linarith
  refine isRegularAlg_ofBaseline_of_lipschitz
    (gradDescentBaseline_memExp_rsi (H := H) hμ hμβ).memPExp_zero fun F hF ↦ ?_
  exact ⟨_, lipschitzWith_gradDescentBaseline (by positivity) (mem_rsiSmoothClass_iff.mp hF).2.2.1⟩

end GradDescentBaseline

/-- Quadratic witness `x ↦ (1 / 4) * ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 1)` demonstrating that under
the `μ / 2` normalization of `RsiSmoothClass`, step size `μ / β ^ 2` does not achieve rate
`Real.sqrt (1 - μ ^ 2 / β ^ 2)`. -/
def rsiStepSizeCounterexample (x : EuclideanSpace ℝ (Fin 1)) : ℝ := (1 / 4 : ℝ) * ‖x‖ ^ 2

/-- Unfolding equation for `rsiStepSizeCounterexample`. -/
theorem rsiStepSizeCounterexample_def :
    rsiStepSizeCounterexample = fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 4 : ℝ) * ‖x‖ ^ 2 := rfl

/-- At `μ = 1` and `β = 2`,
`rsiStepSizeCounterexample ∈ RsiSmoothClass (EuclideanSpace ℝ (Fin 1)) 2 1`, yet
`gradDescentBaseline (1 / 2 ^ 2)` belongs neither to `MemExp` nor to `MemPExpHat` at rate
`Real.sqrt (1 - 1 ^ 2 / 2 ^ 2)`. -/
theorem rsiStepSizeCounterexample_mem_rsiSmoothClass_and_not_memPExpHat :
    rsiStepSizeCounterexample ∈ RsiSmoothClass (EuclideanSpace ℝ (Fin 1)) 2 1 ∧
      ¬ MemExp (gradDescentBaseline (1 / 2 ^ 2))
          (RsiSmoothClass (EuclideanSpace ℝ (Fin 1)) 2 1) (Real.sqrt (1 - 1 ^ 2 / 2 ^ 2))
          (ofBaseline (gradDescentBaseline (1 / 2 ^ 2))) ∧
      ¬ MemPExpHat (gradDescentBaseline (1 / 2 ^ 2))
          (RsiSmoothClass (EuclideanSpace ℝ (Fin 1)) 2 1) (Real.sqrt (1 - 1 ^ 2 / 2 ^ 2))
          (ofBaseline (gradDescentBaseline (1 / 2 ^ 2))) := by
  let E := EuclideanSpace ℝ (Fin 1)
  have hsc : rsiStepSizeCounterexample ∈ StronglyConvexSmoothClass E 2 (1 / 2) := by
    have heq : rsiStepSizeCounterexample = fun x : E ↦ (1 / 2 : ℝ) / 2 * ‖x‖ ^ 2 := by
      ext x; rw [rsiStepSizeCounterexample_def]; ring
    exact heq ▸ half_mul_norm_sq_mem_stronglyConvexSmoothClass (by norm_num) (by norm_num)
  have hgrad : gradient rsiStepSizeCounterexample = fun x : E ↦ (1 / 2 : ℝ) • x := by
    ext x i
    have hsmul :=
      ((TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt x).const_smul (1 / 2 : ℝ)
    rw [show ((1 / 2 : ℝ) • fun y : E ↦ ‖y‖ ^ 2 / 2) = rsiStepSizeCounterexample by
      ext y; simp [rsiStepSizeCounterexample_def]; ring] at hsmul
    have hd : HasFDerivAt rsiStepSizeCounterexample (innerSL ℝ ((1 / 2 : ℝ) • x)) x :=
      hsmul.congr_fderiv (by ext v; simp)
    rw [gradient_eq_of_hasFDerivAt_innerSL hd]
  have hargmin : argminSet rsiStepSizeCounterexample = {0} := by
    refine argminSet_eq_singleton_of_mem_stronglyConvexSmoothClass hsc ?_
    rw [mem_argminSet_iff, isMinOn_univ_iff]
    intro y; rw [rsiStepSizeCounterexample_def]; simp
  have hrsi : rsiStepSizeCounterexample ∈ RsiSmoothClass E 2 1 := by
    refine ⟨by norm_num, by norm_num, (mem_stronglyConvexSmoothClass_iff.mp hsc).2.2.1,
      ⟨0, by simp [hargmin]⟩, fun x xStar hxStar _ ↦ ?_⟩
    rw [hargmin] at hxStar ⊢
    rw [Set.mem_singleton_iff.mp hxStar, Metric.infDist_singleton, dist_zero_right, sub_zero,
      hgrad, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hnot_hat : ¬ MemPExpHat (gradDescentBaseline (1 / 2 ^ 2)) (RsiSmoothClass E 2 1)
      (Real.sqrt (1 - 1 ^ 2 / 2 ^ 2)) (ofBaseline (gradDescentBaseline (1 / 2 ^ 2))) := by
    rintro ⟨m, p, hcert⟩
    rcases certifiesPExp_iff.mp hcert with ⟨hγ, hp, _, hbound⟩
    let e₀ : E := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq e₀]; simp [e₀]
      rw [← Real.sqrt_sq (norm_nonneg e₀), hsq, Real.sqrt_one]
    have hfix : fixedPointSet (gradDescentBaseline (1 / 2 ^ 2)) rsiStepSizeCounterexample = {0} :=
      (fixedPointSet_gradDescentBaseline_of_rsi (by norm_num) hrsi).trans hargmin
    have hiter : ∀ t : ℕ, (gradDescentBaseline (1 / 2 ^ 2) rsiStepSizeCounterexample)^[t] e₀ =
        ((7 / 8 : ℝ) ^ t) • e₀ := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih, gradDescentBaseline_apply, hgrad, smul_smul,
          smul_smul, ← sub_smul]
        congr 1; ring
    let seq : ℕ → ℝ := fun t ↦
      Metric.infDist (iterates (ofBaseline (gradDescentBaseline (1 / 2 ^ 2)))
        rsiStepSizeCounterexample e₀ t)
        (fixedPointSet (gradDescentBaseline (1 / 2 ^ 2)) rsiStepSizeCounterexample)
    have hmem_exp : seq ∈ ExpDecaySeq ℝ m (Real.sqrt (1 - 1 ^ 2 / 2 ^ 2)) := by
      rw [mem_expDecaySeq_iff]
      refine ⟨hγ, p, hp, fun t ↦ ?_⟩
      rw [Real.norm_of_nonneg Metric.infDist_nonneg]
      have ht := hbound rsiStepSizeCounterexample hrsi e₀ t
      simpa only [seq, hfix, Metric.infDist_singleton, dist_zero_right, he₀_norm, mul_one] using ht
    have hlt_rate : Real.sqrt (1 - 1 ^ 2 / 2 ^ 2) < (7 / 8 : ℝ) :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hnot_exp : seq ∉ ExpDecaySeq ℝ m (Real.sqrt (1 - 1 ^ 2 / 2 ^ 2)) := by
      refine not_mem_expDecaySeq_of_subseq_ge hγ.1 hlt_rate one_pos zero_lt_one (fun k ↦ ?_) m
      rw [one_mul, one_mul]
      dsimp only [seq]
      rw [iterates_ofBaseline, hiter (k + 1), hfix, Metric.infDist_singleton, dist_zero_right,
        norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
    exact hnot_exp hmem_exp
  exact ⟨hrsi, fun hexp ↦ hnot_hat hexp.memPExpHat, hnot_hat⟩

/-! ### Nesterov's accelerated gradient (NAG) baseline on $\mathcal{F}_{\mathrm{SC}}^{\beta,\mu}$ -/

/-- Constant Nesterov momentum coefficient
`α = (Real.sqrt (β / μ) - 1) / (Real.sqrt (β / μ) + 1)`. -/
def nagMomentum (β μ : ℝ) : ℝ := (Real.sqrt (β / μ) - 1) / (Real.sqrt (β / μ) + 1)

/-- Unfolding equation for `nagMomentum`. -/
theorem nagMomentum_def (β μ : ℝ) :
    nagMomentum β μ = (Real.sqrt (β / μ) - 1) / (Real.sqrt (β / μ) + 1) := rfl

/-- Ratio identity `nagMomentum β μ = (1 - Real.sqrt (μ / β)) / (1 + Real.sqrt (μ / β))` for
`0 < μ` and `0 < β`. -/
theorem nagMomentum_eq_div_sqrt_div {β μ : ℝ} (hμ : 0 < μ) (hβ : 0 < β) :
    nagMomentum β μ = (1 - Real.sqrt (μ / β)) / (1 + Real.sqrt (μ / β)) := by
  have hsqrtμ : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hsqrtβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hden1 : Real.sqrt β / Real.sqrt μ + 1 ≠ 0 := by positivity
  have hden2 : 1 + Real.sqrt μ / Real.sqrt β ≠ 0 := by positivity
  rw [nagMomentum_def, Real.sqrt_div hβ.le, Real.sqrt_div hμ.le]
  field_simp

/-- Nonnegativity `0 ≤ nagMomentum β μ` for `0 < μ ≤ β`. -/
theorem nagMomentum_nonneg {β μ : ℝ} (hμ : 0 < μ) (hμβ : μ ≤ β) : 0 ≤ nagMomentum β μ := by
  rw [nagMomentum_def]
  exact div_nonneg (sub_nonneg.mpr (Real.one_le_sqrt.mpr ((one_le_div hμ).mpr hμβ))) (by positivity)

/-- Upper bound `nagMomentum β μ < 1` for every `β, μ : ℝ`. -/
theorem nagMomentum_lt_one (β μ : ℝ) : nagMomentum β μ < 1 := by
  rw [nagMomentum_def, div_lt_one (by positivity : 0 < Real.sqrt (β / μ) + 1)]; linarith

section NagBaseline

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Stationary two-state Nesterov accelerated gradient baseline on `WithLp 2 (H × H)` mapping
`ξ = (x_t, x_{t-1})` to `(y_t - (1 / β) • gradient F y_t, x_t)` where
`y_t = (1 + nagMomentum β μ) • x_t - nagMomentum β μ • x_{t-1}`. -/
def nagBaseline (β μ : ℝ) (F : H → ℝ) (ξ : WithLp 2 (H × H)) : WithLp 2 (H × H) :=
  let y := (1 + nagMomentum β μ) • ξ.ofLp.1 - nagMomentum β μ • ξ.ofLp.2
  WithLp.toLp 2 (y - (1 / β) • gradient F y, ξ.ofLp.1)

/-- Unfolding equation for `nagBaseline`. -/
theorem nagBaseline_def (β μ : ℝ) (F : H → ℝ) (ξ : WithLp 2 (H × H)) :
    nagBaseline β μ F ξ =
      let y := (1 + nagMomentum β μ) • ξ.ofLp.1 - nagMomentum β μ • ξ.ofLp.2
      WithLp.toLp 2 (y - (1 / β) • gradient F y, ξ.ofLp.1) := rfl

/-- First coordinate of `nagBaseline β μ F ξ`. -/
@[simp, grind =]
theorem nagBaseline_fst (β μ : ℝ) (F : H → ℝ) (ξ : WithLp 2 (H × H)) :
    (nagBaseline β μ F ξ).fst =
      ((1 + nagMomentum β μ) • ξ.fst - nagMomentum β μ • ξ.snd) -
        (1 / β) • gradient F ((1 + nagMomentum β μ) • ξ.fst - nagMomentum β μ • ξ.snd) := rfl

/-- Second coordinate of `nagBaseline β μ F ξ`. -/
@[simp, grind =]
theorem nagBaseline_snd (β μ : ℝ) (F : H → ℝ) (ξ : WithLp 2 (H × H)) :
    (nagBaseline β μ F ξ).snd = ξ.fst := rfl

/-- Global Lipschitz continuity of `nagBaseline β μ F` for `0 < β` and `β`-smooth `F`. -/
theorem lipschitzWith_nagBaseline {β μ : ℝ} {F : H → ℝ} (hβ : 0 < β)
    (hsmooth : TauCeti.HasLipschitzGrad β F (gradient F)) :
    LipschitzWith (Real.toNNReal (2 * (|1 + nagMomentum β μ| + |nagMomentum β μ|) + 1))
      (nagBaseline β μ F) := by
  let α : ℝ := nagMomentum β μ
  let A : ℝ := |1 + α| + |α|
  have hA_nn : 0 ≤ A := by positivity
  let L : ℝ := 2 * A + 1
  have hL_nn : 0 ≤ L := by positivity
  refine LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL_nn]
  have hfst_sq : ‖ξ₁.fst - ξ₂.fst‖ ^ 2 ≤ ‖ξ₁ - ξ₂‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp only [WithLp.sub_fst, WithLp.sub_snd]
    linarith [sq_nonneg ‖ξ₁.snd - ξ₂.snd‖]
  have hsnd_sq : ‖ξ₁.snd - ξ₂.snd‖ ^ 2 ≤ ‖ξ₁ - ξ₂‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp only [WithLp.sub_fst, WithLp.sub_snd]
    linarith [sq_nonneg ‖ξ₁.fst - ξ₂.fst‖]
  have hfst_le : ‖ξ₁.fst - ξ₂.fst‖ ≤ ‖ξ₁ - ξ₂‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hfst_sq
  have hsnd_le : ‖ξ₁.snd - ξ₂.snd‖ ≤ ‖ξ₁ - ξ₂‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsnd_sq
  let y₁ : H := (1 + α) • ξ₁.fst - α • ξ₁.snd
  let y₂ : H := (1 + α) • ξ₂.fst - α • ξ₂.snd
  have hy : ‖y₁ - y₂‖ ≤ A * ‖ξ₁ - ξ₂‖ := by
    rw [show y₁ - y₂ = (1 + α) • (ξ₁.fst - ξ₂.fst) - α • (ξ₁.snd - ξ₂.snd) by
      dsimp only [y₁, y₂]; module]
    calc ‖(1 + α) • (ξ₁.fst - ξ₂.fst) - α • (ξ₁.snd - ξ₂.snd)‖
        ≤ ‖(1 + α) • (ξ₁.fst - ξ₂.fst)‖ + ‖α • (ξ₁.snd - ξ₂.snd)‖ := norm_sub_le _ _
      _ = |1 + α| * ‖ξ₁.fst - ξ₂.fst‖ + |α| * ‖ξ₁.snd - ξ₂.snd‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |1 + α| * ‖ξ₁ - ξ₂‖ + |α| * ‖ξ₁ - ξ₂‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hfst_le (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hsnd_le (abs_nonneg _))
      _ = A * ‖ξ₁ - ξ₂‖ := by dsimp only [A]; ring
  have hgd : ‖(nagBaseline β μ F ξ₁).fst - (nagBaseline β μ F ξ₂).fst‖ ≤ 2 * A * ‖ξ₁ - ξ₂‖ := by
    have hstep :=
      (lipschitzWith_gradDescentBaseline (by positivity : 0 ≤ 1 / β) hsmooth).dist_le_mul y₁ y₂
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity),
      show 1 + 1 / β * β = (2 : ℝ) by field_simp [hβ.ne']; ring] at hstep
    exact (hstep.trans (mul_le_mul_of_nonneg_left hy two_pos.le)).trans_eq (by ring)
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hL_nn (norm_nonneg _)) ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd, nagBaseline_snd,
    nagBaseline_snd]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hgd 2
  have hcross : 0 ≤ 4 * A * ‖ξ₁ - ξ₂‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  have hexp : (L * ‖ξ₁ - ξ₂‖) ^ 2 = (2 * A * ‖ξ₁ - ξ₂‖) ^ 2 + 4 * A * ‖ξ₁ - ξ₂‖ ^ 2 +
      ‖ξ₁ - ξ₂‖ ^ 2 := by dsimp only [L]; ring
  linarith

/-- Fixed-point set characterization for `nagBaseline`: for
`F ∈ StronglyConvexSmoothClass H β μ`,
`fixedPointSet (nagBaseline β μ) F = {WithLp.toLp 2 (xStar, xStar) | xStar ∈ argminSet F}`. -/
theorem fixedPointSet_nagBaseline {β μ : ℝ} {F : H → ℝ}
    (hF : F ∈ StronglyConvexSmoothClass H β μ) :
    fixedPointSet (nagBaseline β μ) F =
      {WithLp.toLp 2 (xStar, xStar) | xStar ∈ argminSet F} := by
  have hβ : 0 < β := (mem_stronglyConvexSmoothClass_iff.mp hF).2.1
  have hF_pl : F ∈ PLSmoothClass H β μ :=
    convexPLSmoothClass_subset_plSmoothClass
      (stronglyConvexSmoothClass_subset_convexPLSmoothClass hF)
  have hfix_gd := fixedPointSet_gradDescentBaseline_of_pl (one_div_ne_zero hβ.ne') hF_pl
  ext ξ
  rw [mem_fixedPointSet_iff]
  constructor
  · intro hξ
    have hsnd : ξ.fst = ξ.snd := by simpa using congrArg WithLp.snd hξ
    have hy : (1 + nagMomentum β μ) • ξ.fst - nagMomentum β μ • ξ.snd = ξ.fst := by
      rw [← hsnd]; module
    have hfst : gradDescentBaseline (1 / β) F ξ.fst = ξ.fst := by
      simpa [gradDescentBaseline_apply, hy] using congrArg WithLp.fst hξ
    have hxStar : ξ.fst ∈ argminSet F := by rwa [← hfix_gd, mem_fixedPointSet_iff]
    exact ⟨ξ.fst, hxStar, WithLp.ofLp_injective 2 (Prod.ext rfl hsnd)⟩
  · rintro ⟨xStar, hxStar, rfl⟩
    have hg0 : gradient F xStar = 0 := gradient_eq_zero_of_mem_argminSet hxStar
    have hy : (1 + nagMomentum β μ) • xStar - nagMomentum β μ • xStar = xStar := by module
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ rfl
    change ((1 + nagMomentum β μ) • xStar - nagMomentum β μ • xStar) -
      (1 / β) • gradient F ((1 + nagMomentum β μ) • xStar - nagMomentum β μ • xStar) = xStar
    rw [hy, hg0, smul_zero, sub_zero]

/-- Singleton fixed-point form for `nagBaseline`: if `F ∈ StronglyConvexSmoothClass H β μ` and
`xStar ∈ argminSet F`, then
`fixedPointSet (nagBaseline β μ) F = {WithLp.toLp 2 (xStar, xStar)}`. -/
theorem fixedPointSet_nagBaseline_eq_singleton {β μ : ℝ} {F : H → ℝ}
    (hF : F ∈ StronglyConvexSmoothClass H β μ) {xStar : H} (hxStar : xStar ∈ argminSet F) :
    fixedPointSet (nagBaseline β μ) F = {WithLp.toLp 2 (xStar, xStar)} := by
  rw [fixedPointSet_nagBaseline hF,
    argminSet_eq_singleton_of_mem_stronglyConvexSmoothClass hF hxStar]
  ext ξ; simp [eq_comm]

private def nagAnchor (β μ : ℝ) (ξ : WithLp 2 (H × H)) : H :=
  let q := Real.sqrt (μ / β)
  ξ.fst + ((1 - q) / q) • (ξ.fst - ξ.snd)

private def nagLyapunov (β μ : ℝ) (F : H → ℝ) (xStar : H) (ξ : WithLp 2 (H × H)) : ℝ :=
  (F ξ.fst - F xStar) + μ / 2 * ‖nagAnchor β μ ξ - xStar‖ ^ 2

private theorem nagLyapunov_zero_le {β μ : ℝ} {F : H → ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hsmooth : TauCeti.HasLipschitzGrad β F (gradient F)) {xStar : H}
    (hxStar : xStar ∈ argminSet F) (ξ₀ : WithLp 2 (H × H)) :
    nagLyapunov β μ F xStar ξ₀ ≤ 3 * β / 2 * ‖ξ₀ - WithLp.toLp 2 (xStar, xStar)‖ ^ 2 := by
  have hβ : 0 < β := hμ.trans hμβ
  let q : ℝ := Real.sqrt (μ / β)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (div_pos hμ hβ)
  have hq_lt : q < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using (div_lt_one hβ).mpr hμβ)
  have hq_sq : q ^ 2 = μ / β := Real.sq_sqrt (div_nonneg hμ.le hβ.le)
  have hnorm_ξ : ‖ξ₀ - WithLp.toLp 2 (xStar, xStar)‖ ^ 2 =
      ‖ξ₀.fst - xStar‖ ^ 2 + ‖ξ₀.snd - xStar‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hf_ub : F ξ₀.fst - F xStar ≤ β / 2 * ‖ξ₀.fst - xStar‖ ^ 2 :=
    hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hxStar ξ₀.fst
  have hv_id : q • (nagAnchor β μ ξ₀ - xStar) =
      (ξ₀.fst - xStar) - (1 - q) • (ξ₀.snd - xStar) := by
    dsimp only [nagAnchor]
    change q • (ξ₀.fst + ((1 - q) / q) • (ξ₀.fst - ξ₀.snd) - xStar) = _
    rw [smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hq_pos.ne']; module
  have hv_sq : q ^ 2 * ‖nagAnchor β μ ξ₀ - xStar‖ ^ 2 ≤
      2 * (‖ξ₀.fst - xStar‖ ^ 2 + ‖ξ₀.snd - xStar‖ ^ 2) := by
    have hlhs : q ^ 2 * ‖nagAnchor β μ ξ₀ - xStar‖ ^ 2 =
        ‖(ξ₀.fst - xStar) - (1 - q) • (ξ₀.snd - xStar)‖ ^ 2 := by
      rw [← hv_id, norm_smul, Real.norm_of_nonneg hq_pos.le, mul_pow]
    rw [hlhs]
    have htri : ‖(ξ₀.fst - xStar) - (1 - q) • (ξ₀.snd - xStar)‖ ≤
        ‖ξ₀.fst - xStar‖ + ‖ξ₀.snd - xStar‖ := by
      calc ‖(ξ₀.fst - xStar) - (1 - q) • (ξ₀.snd - xStar)‖
          ≤ ‖ξ₀.fst - xStar‖ + ‖(1 - q) • (ξ₀.snd - xStar)‖ := norm_sub_le _ _
        _ = ‖ξ₀.fst - xStar‖ + (1 - q) * ‖ξ₀.snd - xStar‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        _ ≤ ‖ξ₀.fst - xStar‖ + ‖ξ₀.snd - xStar‖ := by nlinarith [norm_nonneg (ξ₀.snd - xStar)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖ξ₀.fst - xStar‖ - ‖ξ₀.snd - xStar‖)]
  have hv_term : μ / 2 * ‖nagAnchor β μ ξ₀ - xStar‖ ^ 2 ≤
      β * ‖ξ₀ - WithLp.toLp 2 (xStar, xStar)‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hv_sq (by positivity : 0 ≤ β / 2)
    have hlhs : β / 2 * (q ^ 2 * ‖nagAnchor β μ ξ₀ - xStar‖ ^ 2) =
        μ / 2 * ‖nagAnchor β μ ξ₀ - xStar‖ ^ 2 := by rw [hq_sq]; field_simp [hβ.ne']
    rw [hlhs, ← hnorm_ξ] at hmul
    linarith
  dsimp only [nagLyapunov]
  have hf_le : F ξ₀.fst - F xStar ≤ β / 2 * ‖ξ₀ - WithLp.toLp 2 (xStar, xStar)‖ ^ 2 := by
    rw [hnorm_ξ]; nlinarith [sq_nonneg ‖ξ₀.snd - xStar‖]
  linarith

private theorem nagLyapunov_succ_le {β μ : ℝ} {F : H → ℝ} (hμ : 0 < μ) (hμβ : μ < β)
    (hsmooth : TauCeti.HasLipschitzGrad β F (gradient F)) (hsc : StrongConvexOn Set.univ μ F)
    (xStar : H) (ξ : WithLp 2 (H × H)) :
    nagLyapunov β μ F xStar (nagBaseline β μ F ξ) ≤
      (1 - Real.sqrt (μ / β)) * nagLyapunov β μ F xStar ξ := by
  have hβ : 0 < β := hμ.trans hμβ
  let q : ℝ := Real.sqrt (μ / β)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (div_pos hμ hβ)
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr (Real.sqrt_le_one.mpr ((div_le_one hβ).mpr hμβ.le))
  have hβq2 : β * q ^ 2 = μ := by
    rw [Real.sq_sqrt (div_nonneg hμ.le hβ.le)]; field_simp [hβ.ne']
  let u : H := ξ.fst
  let w : H := ξ.snd
  let α : ℝ := nagMomentum β μ
  let y : H := (1 + α) • u - α • w
  let uNext : H := y - (1 / β) • gradient F y
  let v : H := nagAnchor β μ ξ
  let vNext : H := nagAnchor β μ (nagBaseline β μ F ξ)
  let p : H := (1 - q) • v + q • y
  have hα_eq : α = (1 - q) / (1 + q) := nagMomentum_eq_div_sqrt_div hμ hβ
  have hrel : (1 + q) • y = u + q • v := by
    change (1 + q) • ((1 + α) • u - α • w) = u + q • (u + ((1 - q) / q) • (u - w))
    have hc1 : (1 + q) * (1 + (1 - q) / (1 + q)) = 2 := by
      have : 1 + q ≠ 0 := by positivity
      field_simp; ring
    rw [hα_eq, smul_sub, smul_add, smul_smul, smul_smul, smul_smul, hc1,
      mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ hq_ne]
    module
  have hy_sub_u : y - u = q • (v - y) := by
    have hrel' : y + q • y = u + q • v := by simpa only [add_smul, one_smul] using hrel
    calc y - u = (y + q • y) - q • y - u := by rw [add_sub_cancel_right]
      _ = (u + q • v) - q • y - u := by rw [hrel']
      _ = q • v - q • y := by rw [sub_right_comm, add_sub_cancel_left]
      _ = q • (v - y) := (smul_sub q v y).symm
  have hdesc : F uNext ≤ F y - 1 / (2 * β) * ‖gradient F y‖ ^ 2 := by
    have hsm := hsmooth.apply_le_add_inner_add_div_norm_sq y uNext
    rw [show uNext - y = -((1 / β) • gradient F y) by dsimp only [uNext]; abel, inner_neg_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity), mul_pow] at hsm
    have halg : -(1 / β * ‖gradient F y‖ ^ 2) + β / 2 * ((1 / β) ^ 2 * ‖gradient F y‖ ^ 2) =
        -(1 / (2 * β) * ‖gradient F y‖ ^ 2) := by field_simp [hβ.ne']; ring
    linarith
  have hconv_u : F y - F u ≤ ⟪gradient F y, y - u⟫_ℝ := by
    have h1 := (strongConvexOn_zero.mp (hsc.mono hμ.le)).add_inner_le_of_hasFDerivAt
      (hsmooth.hasFDerivAt y) u
    rw [show u - y = -(y - u) by abel, inner_neg_right] at h1; linarith
  have hsc_star : F y - F xStar ≤ ⟪gradient F y, y - xStar⟫_ℝ - μ / 2 * ‖y - xStar‖ ^ 2 := by
    have h1 := hsc.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt y) xStar
    rw [show xStar - y = -(y - xStar) by abel, inner_neg_right, norm_neg] at h1; linarith
  have hcomb_inner : (1 - q) * ⟪gradient F y, y - u⟫_ℝ + q * ⟪gradient F y, y - xStar⟫_ℝ =
      q * ⟪gradient F y, p - xStar⟫_ℝ := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hy_sub_u,
      show (1 - q) • q • (v - y) + q • (y - xStar) = q • (p - xStar) by dsimp only [p]; module,
      real_inner_smul_right]
  have hv_step : vNext - xStar = (p - xStar) - (1 / (q * β)) • gradient F y := by
    apply smul_right_injective H hq_ne
    dsimp only
    have hqv : q • vNext = uNext - (1 - q) • u := by
      change q • (uNext + ((1 - q) / q) • (uNext - u)) = uNext - (1 - q) • u
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hq_ne]; module
    have hu_eq : u = (1 + q) • y - q • v := by rw [hrel]; abel
    rw [smul_sub, smul_sub, hqv, hu_eq, smul_smul,
      show q * (1 / (q * β)) = 1 / β by field_simp [hq_ne, hβ.ne']]
    dsimp only [uNext, p]; module
  have hv_norm : μ / 2 * ‖vNext - xStar‖ ^ 2 =
      μ / 2 * ‖p - xStar‖ ^ 2 - q * ⟪gradient F y, p - xStar⟫_ℝ +
        1 / (2 * β) * ‖gradient F y‖ ^ 2 := by
    rw [hv_step, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      real_inner_smul_right, real_inner_comm (p - xStar) (gradient F y), ← hβq2]
    field_simp [hq_ne, hβ.ne']
  have hp_norm : ‖p - xStar‖ ^ 2 ≤ (1 - q) * ‖v - xStar‖ ^ 2 + q * ‖y - xStar‖ ^ 2 := by
    rw [show p - xStar = (1 - q) • (v - xStar) + q • (y - xStar) by dsimp only [p]; module,
      norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg h1q,
      Real.norm_of_nonneg hq_pos.le, mul_pow, mul_pow, real_inner_smul_left,
      real_inner_smul_right]
    nlinarith [norm_sub_sq_real (v - xStar) (y - xStar),
      show (1 - q) ^ 2 = (1 - q) - q * (1 - q) by ring, show q ^ 2 = q - q * (1 - q) by ring,
      mul_nonneg hq_pos.le h1q, sq_nonneg ‖(v - xStar) - (y - xStar)‖]
  change (F uNext - F xStar) + μ / 2 * ‖vNext - xStar‖ ^ 2 ≤
    (1 - q) * ((F u - F xStar) + μ / 2 * ‖v - xStar‖ ^ 2)
  linarith [mul_le_mul_of_nonneg_left hconv_u h1q, mul_le_mul_of_nonneg_left hsc_star hq_pos.le,
    mul_le_mul_of_nonneg_left hp_norm (by positivity : 0 ≤ μ / 2)]

/-- Constant certificate polynomial
`C (Real.sqrt (6 * β / (μ * (1 - Real.sqrt (μ / β)))))` for Nesterov's accelerated gradient
baseline on `StronglyConvexSmoothClass H β μ`. -/
def nagCertPoly (β μ : ℝ) : Polynomial ℝ :=
  Polynomial.C (Real.sqrt (6 * β / (μ * (1 - Real.sqrt (μ / β)))))

/-- Unfolding equation for `nagCertPoly`. -/
theorem nagCertPoly_def (β μ : ℝ) :
    nagCertPoly β μ = Polynomial.C (Real.sqrt (6 * β / (μ * (1 - Real.sqrt (μ / β))))) := rfl

/-- Evaluation formula for `nagCertPoly`. -/
@[simp, grind =]
theorem eval_nagCertPoly (β μ x : ℝ) :
    (nagCertPoly β μ).eval x = Real.sqrt (6 * β / (μ * (1 - Real.sqrt (μ / β)))) :=
  Polynomial.eval_C

/-- For `0 < μ < β`, `nagCertPoly β μ` belongs to `PolyClass m` for every degree bound `m`. -/
theorem nagCertPoly_mem_polyClass {β μ : ℝ} {m : ℕ} (hμ : 0 < μ) (hμβ : μ < β) :
    nagCertPoly β μ ∈ PolyClass m := by
  have hβ : 0 < β := hμ.trans hμβ
  have hq_lt : Real.sqrt (μ / β) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by simpa using (div_lt_one hβ).mpr hμβ)
  have h1q_pos : 0 < 1 - Real.sqrt (μ / β) := sub_pos.mpr hq_lt
  rw [nagCertPoly_def]
  refine const_mem_polyClass (Real.one_le_sqrt.mpr ?_)
  rw [one_le_div (mul_pos hμ h1q_pos)]
  nlinarith [Real.sqrt_nonneg (μ / β)]

/-- Explicit zero-degree polynomial-exponential certificate `nagCertPoly β μ` for Nesterov's
accelerated gradient baseline `nagBaseline β μ` over `StronglyConvexSmoothClass H β μ`
(`0 < μ < β`), with rate `Real.sqrt (1 - 1 / Real.sqrt (β / μ))`. -/
theorem nagBaseline_certifiesPExp_zero {β μ : ℝ} (hμ : 0 < μ) (hμβ : μ < β) :
    CertifiesPExp (nagBaseline β μ) (StronglyConvexSmoothClass H β μ) (nagCertPoly β μ) 0
      (Real.sqrt (1 - 1 / Real.sqrt (β / μ))) (ofBaseline (nagBaseline β μ)) := by
  have hβ : 0 < β := hμ.trans hμβ
  let q : ℝ := Real.sqrt (μ / β)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (div_pos hμ hβ)
  have hq_lt : q < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using (div_lt_one hβ).mpr hμβ)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hq_inv : 1 / Real.sqrt (β / μ) = q := by
    rw [Real.sqrt_div hβ.le, one_div_div, ← Real.sqrt_div hμ.le]
  let γ : ℝ := Real.sqrt (1 - 1 / Real.sqrt (β / μ))
  have hγ_eq : γ = Real.sqrt (1 - q) := by rw [← hq_inv]
  have hγ_sq : γ ^ 2 = 1 - q := by rw [hγ_eq, Real.sq_sqrt h1q_pos.le]
  have hγ_mem : γ ∈ Set.Ioo 0 1 := by
    rw [hγ_eq]
    exact ⟨Real.sqrt_pos.mpr h1q_pos, (Real.sqrt_lt' zero_lt_one).mpr (by linarith)⟩
  let C : ℝ := Real.sqrt (6 * β / (μ * (1 - q)))
  have hC_ge : 1 ≤ C :=
    Real.one_le_sqrt.mpr (by rw [one_le_div (mul_pos hμ h1q_pos)]; nlinarith [hq_pos])
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge
  have hC_sq : C ^ 2 = 6 * β / (μ * (1 - q)) := Real.sq_sqrt (by positivity)
  refine certifiesPExp_iff.mpr ⟨hγ_mem, nagCertPoly_mem_polyClass hμ hμβ, ?_, ?_⟩
  · intro F hF
    obtain ⟨xStar, hxStar⟩ := argminSet_nonempty_of_mem_stronglyConvexSmoothClass hF
    rw [fixedPointSet_nagBaseline_eq_singleton hF hxStar]
    exact Set.singleton_nonempty _
  · intro F hF ξ₀ t
    obtain ⟨xStar, hxStar⟩ := argminSet_nonempty_of_mem_stronglyConvexSmoothClass hF
    rcases mem_stronglyConvexSmoothClass_iff.mp hF with ⟨_, _, hsmooth, hsc⟩
    let ξStar : WithLp 2 (H × H) := WithLp.toLp 2 (xStar, xStar)
    rw [fixedPointSet_nagBaseline_eq_singleton hF hxStar, Metric.infDist_singleton,
      Metric.infDist_singleton, dist_eq_norm, dist_eq_norm, iterates_ofBaseline, eval_nagCertPoly]
    have hlyap : ∀ k : ℕ, nagLyapunov β μ F xStar ((nagBaseline β μ F)^[k] ξ₀) ≤
        (1 - q) ^ k * (3 * β / 2 * ‖ξ₀ - ξStar‖ ^ 2) := fun k ↦ by
      induction k with
      | zero => simpa using nagLyapunov_zero_le hμ hμβ hsmooth hxStar ξ₀
      | succ k ih =>
        rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
        exact (nagLyapunov_succ_le hμ hμβ hsmooth hsc xStar _).trans
          (mul_le_mul_of_nonneg_left ih h1q_pos.le)
    have hu_sq : ∀ k : ℕ, ‖((nagBaseline β μ F)^[k] ξ₀).fst - xStar‖ ^ 2 ≤
        3 * β / μ * (1 - q) ^ k * ‖ξ₀ - ξStar‖ ^ 2 := fun k ↦ by
      have hqg := hsc.half_mul_norm_sub_sq_le_of_isMin hxStar ((nagBaseline β μ F)^[k] ξ₀).fst
      have hk := hlyap k
      dsimp only [nagLyapunov] at hk
      have hmul : μ / 2 * ‖((nagBaseline β μ F)^[k] ξ₀).fst - xStar‖ ^ 2 ≤
          (1 - q) ^ k * (3 * β / 2 * ‖ξ₀ - ξStar‖ ^ 2) := by
        linarith [show 0 ≤ μ / 2 * ‖nagAnchor β μ ((nagBaseline β μ F)^[k] ξ₀) - xStar‖ ^ 2 by
          positivity]
      have hdiv := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 / μ)
      have hlhs : 2 / μ * (μ / 2 * ‖((nagBaseline β μ F)^[k] ξ₀).fst - xStar‖ ^ 2) =
          ‖((nagBaseline β μ F)^[k] ξ₀).fst - xStar‖ ^ 2 := by field_simp [hμ.ne']
      have hrhs : 2 / μ * ((1 - q) ^ k * (3 * β / 2 * ‖ξ₀ - ξStar‖ ^ 2)) =
          3 * β / μ * (1 - q) ^ k * ‖ξ₀ - ξStar‖ ^ 2 := by field_simp [hμ.ne']
      rwa [hlhs, hrhs] at hdiv
    cases t with
    | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, mul_one]
      exact le_mul_of_one_le_left (norm_nonneg _) hC_ge
    | succ m =>
      refine le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (mul_nonneg hC_pos.le (pow_nonneg hγ_mem.1.le (m + 1))) (norm_nonneg _)) ?_
      have hsnd_eq : ((nagBaseline β μ F)^[m + 1] ξ₀).snd =
          ((nagBaseline β μ F)^[m] ξ₀).fst := by
        rw [Function.iterate_succ_apply', nagBaseline_snd]
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd, hsnd_eq]
      change ‖((nagBaseline β μ F)^[m + 1] ξ₀).fst - xStar‖ ^ 2 +
          ‖((nagBaseline β μ F)^[m] ξ₀).fst - xStar‖ ^ 2 ≤ (C * γ ^ (m + 1) * ‖ξ₀ - ξStar‖) ^ 2
      have hpow_γ : (γ ^ (m + 1)) ^ 2 = (1 - q) ^ (m + 1) := by
        rw [← pow_mul, mul_comm, pow_mul, hγ_sq]
      have hrhs_eq : (C * γ ^ (m + 1) * ‖ξ₀ - ξStar‖) ^ 2 =
          6 * β / (μ * (1 - q)) * (1 - q) ^ (m + 1) * ‖ξ₀ - ξStar‖ ^ 2 := by
        rw [mul_pow, mul_pow, hC_sq, hpow_γ]
      have hsum_eq : 3 * β / μ * (1 - q) ^ (m + 1) * ‖ξ₀ - ξStar‖ ^ 2 +
          3 * β / μ * (1 - q) ^ m * ‖ξ₀ - ξStar‖ ^ 2 =
          3 * β * (2 - q) / (μ * (1 - q)) * (1 - q) ^ (m + 1) * ‖ξ₀ - ξStar‖ ^ 2 := by
        rw [pow_succ]; field_simp [h1q_pos.ne', hμ.ne']; ring
      have hcoeff_le : 3 * β * (2 - q) / (μ * (1 - q)) ≤ 6 * β / (μ * (1 - q)) :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      have hprod_le : 3 * β * (2 - q) / (μ * (1 - q)) * (1 - q) ^ (m + 1) * ‖ξ₀ - ξStar‖ ^ 2 ≤
          6 * β / (μ * (1 - q)) * (1 - q) ^ (m + 1) * ‖ξ₀ - ξStar‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoeff_le (pow_nonneg h1q_pos.le (m + 1))) (sq_nonneg _)
      rw [hrhs_eq]
      linarith [hu_sq (m + 1), hu_sq m]

/-- Uniform zero-degree polynomial-exponential linear convergence of Nesterov's accelerated
gradient baseline `nagBaseline β μ` over `StronglyConvexSmoothClass H β μ` for `0 < μ < β`, with
rate `Real.sqrt (1 - 1 / Real.sqrt (β / μ))`. -/
theorem nagBaseline_memPExp_zero {β μ : ℝ} (hμ : 0 < μ) (hμβ : μ < β) :
    MemPExp (nagBaseline β μ) (StronglyConvexSmoothClass H β μ) 0
      (Real.sqrt (1 - 1 / Real.sqrt (β / μ))) (ofBaseline (nagBaseline β μ)) :=
  ⟨nagCertPoly β μ, nagBaseline_certifiesPExp_zero hμ hμβ⟩

end NagBaseline

end Papers.arxiv_2508_00775

end

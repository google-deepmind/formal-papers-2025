/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Iannelli, "Adaptive control
   mechanisms in gradient descent algorithms", arXiv:2508.19100,
   https://arxiv.org/abs/2508.19100. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Optimization.FirstOrder.AffineSmoothness

/-!
# Definitions for Adaptive Control Mechanisms in Gradient Descent

Core definitions, standing assumptions, gradient descent recurrences, local smoothness estimates,
adaptive feedback-feedforward gradient descent (AFFGD) stepsize laws, Lyapunov functions, and
logistic regression objectives for Andrea Iannelli, "Adaptive control mechanisms in gradient
descent algorithms" (`arXiv:2508.19100`).

## Main declarations

* `Papers.arxiv_2508_19100.minimizerSet`, `Papers.arxiv_2508_19100.optVal`,
  `Papers.arxiv_2508_19100.optGap`: global minimizer set $X^\star$, optimal value $f^\star$, and
  optimality gap $F_k = f(x_k) - f^\star$.
* `Papers.arxiv_2508_19100.IsLocallySmooth`,
  `Papers.arxiv_2508_19100.IsStandingAssumption`: local smoothness on convex compact sets and
  standing convexity/attainability assumptions.
* `Papers.arxiv_2508_19100.IsGDSeq`: gradient descent iteration
  $x_{k+1} = x_k - \alpha_k \nabla f(x_k)$.
* `Papers.arxiv_2508_19100.lyapunovSmooth`: standard quadratic distance Lyapunov function
  $V^{\mathrm{s}}_k(x^\star) = \|x_k - x^\star\|^2$.
* `Papers.arxiv_2508_19100.localSmoothnessEst`,
  `Papers.arxiv_2508_19100.seqLocalSmoothness`: pairwise and iterate local smoothness estimates
  $L(y, x)$ and $L_k = L(x_{k+1}, x_k)$.
* `Papers.arxiv_2508_19100.prevAlpha`, `Papers.arxiv_2508_19100.prevGamma`,
  `Papers.arxiv_2508_19100.affgdBound1`, `Papers.arxiv_2508_19100.affgdBound2`,
  `Papers.arxiv_2508_19100.IsAFFGDStepSeq`: adaptive feedback-feedforward gradient descent
  stepsize update law.
* `Papers.arxiv_2508_19100.lyapunovAFFGD`, `Papers.arxiv_2508_19100.affgdDissipation`:
  adaptive Lyapunov function $V^{\mathrm{a}}_k(x^\star)$ and
  dissipation term $v_k$.
* `Papers.arxiv_2508_19100.lyapunovPerturbed`,
  `Papers.arxiv_2508_19100.lyapunovPerturbedUnsquared`: perturbation Lyapunov function
  $V^{\mathrm{p}}_k(x^\star)$.
* `Papers.arxiv_2508_19100.logisticRegressionLoss`: binary logistic regression objective.

## Source correspondence

From `main.tex` (`arXiv:2508.19100v1`):

* Eq. `(1)` (`main.tex:145`): `minimizerSet`, `optVal`.
* Assumption 1 and Eq. `(3)` (`main.tex:153-170`): `IsLocallySmooth`,
  `IsStandingAssumption`.
* Eq. `(4)` (`main.tex:174-177`): `IsGDSeq`, `optGap`.
* Eq. `(7)` (`main.tex:191`): `lyapunovSmooth`.
* Eq. `(9)` (`main.tex:219`): `localSmoothnessEst`, `seqLocalSmoothness`.
* Eq. `(14)` (`main.tex:275-282`): `prevAlpha`, `prevGamma`, `affgdBound1`, `affgdBound2`,
  `IsAFFGDStepSeq`.
* Eqs. `(15)` and `(17)` (`main.tex:304, 318`): `lyapunovAFFGD`, `affgdDissipation`.
* Eq. `(21)` (`main.tex:369-370`): `lyapunovPerturbed`, `lyapunovPerturbedUnsquared`.
* Eq. `(24)` (`main.tex:404-405`): `logisticRegressionLoss`.

## Formalization Notes

In Eq. `(21)` (`main.tex:369-370`), the paper defines $V^{\mathrm{p}}_k(x^\star)$
with first-power ratio $\alpha_{k-1} / \alpha_k$, whereas the proof step at `main.tex:724`
requires the squared ratio $\alpha_{k-1}^2 / \alpha_k^2$. `lyapunovPerturbed` records the
repaired squared-ratio Lyapunov function, while `lyapunovPerturbedUnsquared` preserves the literal
expression for the counterexample in `README.md#formalization-notes`.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2508_19100

section ScalarSequences

/-- Previous stepsize $\alpha_{k-1}$ with initialization $\alpha_{-1} = \alpha_{\mathrm{init}}$
at $k = 0$. -/
@[expose, nolint defsWithUnderscore]
def prevAlpha (α_init : ℝ) (α : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then α_init else α (k - 1)

/-- Defining equality for `prevAlpha`. -/
theorem prevAlpha_def (α_init : ℝ) (α : ℕ → ℝ) (k : ℕ) :
    prevAlpha α_init α k = if k = 0 then α_init else α (k - 1) := rfl

/-- `prevAlpha` at `k = 0`. -/
@[simp]
theorem prevAlpha_zero (α_init : ℝ) (α : ℕ → ℝ) :
    prevAlpha α_init α 0 = α_init := rfl

/-- `prevAlpha` at `k + 1`. -/
@[simp]
theorem prevAlpha_succ (α_init : ℝ) (α : ℕ → ℝ) (k : ℕ) :
    prevAlpha α_init α (k + 1) = α k := rfl

/-- Previous parameter $\gamma_{k-1}$ with initialization $\gamma_{-1} = \gamma_{\mathrm{init}}$
at $k = 0$. -/
@[expose, nolint defsWithUnderscore]
def prevGamma (γ_init : ℝ) (γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then γ_init else γ (k - 1)

/-- Defining equality for `prevGamma`. -/
theorem prevGamma_def (γ_init : ℝ) (γ : ℕ → ℝ) (k : ℕ) :
    prevGamma γ_init γ k = if k = 0 then γ_init else γ (k - 1) := rfl

/-- `prevGamma` at `k = 0`. -/
@[simp]
theorem prevGamma_zero (γ_init : ℝ) (γ : ℕ → ℝ) :
    prevGamma γ_init γ 0 = γ_init := rfl

/-- `prevGamma` at `k + 1`. -/
@[simp]
theorem prevGamma_succ (γ_init : ℝ) (γ : ℕ → ℝ) (k : ℕ) :
    prevGamma γ_init γ (k + 1) = γ k := rfl

/-- Second AFFGD growth bound
$\alpha_k^{(2)} = \frac{\alpha_{k-1}}{\gamma_k^2}\frac{1 - \gamma_k^2}{1 - \gamma_{k-1}^2}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def affgdBound2 (α_init γ_init : ℝ) (α γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (prevAlpha α_init α k / (γ k) ^ 2) *
    ((1 - (γ k) ^ 2) / (1 - (prevGamma γ_init γ k) ^ 2))

/-- Defining equality for `affgdBound2`. -/
theorem affgdBound2_def (α_init γ_init : ℝ) (α γ : ℕ → ℝ) (k : ℕ) :
    affgdBound2 α_init γ_init α γ k =
      (prevAlpha α_init α k / (γ k) ^ 2) *
        ((1 - (γ k) ^ 2) / (1 - (prevGamma γ_init γ k) ^ 2)) := rfl

/-- Evaluation lemma for `affgdBound2`. -/
@[simp, grind =]
theorem affgdBound2_apply (α_init γ_init : ℝ) (α γ : ℕ → ℝ) (k : ℕ) :
    affgdBound2 α_init γ_init α γ k =
      (prevAlpha α_init α k / (γ k) ^ 2) *
        ((1 - (γ k) ^ 2) / (1 - (prevGamma γ_init γ k) ^ 2)) := rfl

end ScalarSequences

section ObjectiveBasic

variable {E : Type*}

/-- The set $X^\star = \arg\min_{x \in E} f(x)$ of global minimizers of `f`. -/
@[expose, nolint defsWithUnderscore]
def minimizerSet (f : E → ℝ) : Set E :=
  {xstar : E | IsMinOn f univ xstar}

/-- Defining equality for `minimizerSet`. -/
theorem minimizerSet_def (f : E → ℝ) :
    minimizerSet f = {xstar : E | IsMinOn f univ xstar} := rfl

/-- Membership characterization for `minimizerSet`. -/
@[simp, grind =]
theorem mem_minimizerSet_iff {f : E → ℝ} {xstar : E} :
    xstar ∈ minimizerSet f ↔ IsMinOn f univ xstar := Iff.rfl

/-- The optimal value $f^\star = \inf_{x \in E} f(x)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def optVal (f : E → ℝ) : ℝ :=
  sInf (range f)

/-- Defining equality for `optVal`. -/
theorem optVal_def (f : E → ℝ) : optVal f = sInf (range f) := rfl

/-- At any global minimizer `xstar ∈ minimizerSet f`, `optVal f = f xstar`. -/
theorem optVal_eq_of_mem_minimizerSet {f : E → ℝ} {xstar : E} (hx : xstar ∈ minimizerSet f) :
    optVal f = f xstar := by
  have : Nonempty E := ⟨xstar⟩
  apply le_antisymm
  · exact csInf_le ⟨f xstar, forall_mem_range.2 fun y ↦ hx (mem_univ y)⟩ (mem_range_self xstar)
  · exact le_csInf (range_nonempty f) (forall_mem_range.2 fun y ↦ hx (mem_univ y))

/-- Every value `f x` is at least `optVal f` whenever a global minimizer exists. -/
theorem optVal_le_of_nonempty {f : E → ℝ} (hne : (minimizerSet f).Nonempty) (x : E) :
    optVal f ≤ f x := by
  rcases hne with ⟨xstar, hxstar⟩
  rw [optVal_eq_of_mem_minimizerSet hxstar]
  exact hxstar (mem_univ x)

/-- The optimality gap $F_k \coloneqq f(x_k) - f^\star$ at iteration `k`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def optGap (f : E → ℝ) (x : ℕ → E) (k : ℕ) : ℝ :=
  f (x k) - optVal f

/-- Defining equality for `optGap`. -/
theorem optGap_def (f : E → ℝ) (x : ℕ → E) (k : ℕ) :
    optGap f x k = f (x k) - optVal f := rfl

/-- Evaluation of `optGap` in terms of `f (x k)` and `optVal f`. -/
@[simp, grind =]
theorem optGap_apply (f : E → ℝ) (x : ℕ → E) (k : ℕ) :
    optGap f x k = f (x k) - optVal f := rfl

/-- When `xstar ∈ minimizerSet f`, `optGap f x k = f (x k) - f xstar`. -/
theorem optGap_eq_sub_of_mem_minimizerSet {f : E → ℝ} {xstar : E}
    (hx : xstar ∈ minimizerSet f) (x : ℕ → E) (k : ℕ) :
    optGap f x k = f (x k) - f xstar := by
  rw [optGap_apply, optVal_eq_of_mem_minimizerSet hx]

/-- Nonnegativity of the optimality gap when `minimizerSet f` is nonempty. -/
theorem optGap_nonneg {f : E → ℝ} (hne : (minimizerSet f).Nonempty) (x : ℕ → E) (k : ℕ) :
    0 ≤ optGap f x k :=
  sub_nonneg.2 (optVal_le_of_nonempty hne (x k))

end ObjectiveBasic

section NormedDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Standard quadratic distance Lyapunov function $V^{\mathrm{s}}_k(x^\star) = \|x_k -
x^\star\|^2$. -/
@[expose, nolint defsWithUnderscore]
def lyapunovSmooth (x : ℕ → E) (xstar : E) (k : ℕ) : ℝ :=
  ‖x k - xstar‖ ^ 2

/-- Defining equality for `lyapunovSmooth`. -/
theorem lyapunovSmooth_def (x : ℕ → E) (xstar : E) (k : ℕ) :
    lyapunovSmooth x xstar k = ‖x k - xstar‖ ^ 2 := rfl

/-- Evaluation lemma for `lyapunovSmooth`. -/
@[simp, grind =]
theorem lyapunovSmooth_apply (x : ℕ → E) (xstar : E) (k : ℕ) :
    lyapunovSmooth x xstar k = ‖x k - xstar‖ ^ 2 := rfl

/-- Nonnegativity of `lyapunovSmooth`. -/
theorem lyapunovSmooth_nonneg (x : ℕ → E) (xstar : E) (k : ℕ) :
    0 ≤ lyapunovSmooth x xstar k :=
  sq_nonneg _

/-- Adaptive Lyapunov function
$V^{\mathrm{a}}_k(x^\star) \coloneqq \|x_k - x^\star\|^2 +
\frac{2 \alpha_{k-1}}{1 - \gamma_{k-1}^2} F_k$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lyapunovAFFGD (f : E → ℝ) (x : ℕ → E) (α_init γ_init : ℝ)
    (α γ : ℕ → ℝ) (xstar : E) (k : ℕ) : ℝ :=
  ‖x k - xstar‖ ^ 2 +
    (2 * prevAlpha α_init α k / (1 - (prevGamma γ_init γ k) ^ 2)) * optGap f x k

/-- Defining equality for `lyapunovAFFGD`. -/
theorem lyapunovAFFGD_def (f : E → ℝ) (x : ℕ → E) (α_init γ_init : ℝ)
    (α γ : ℕ → ℝ) (xstar : E) (k : ℕ) :
    lyapunovAFFGD f x α_init γ_init α γ xstar k =
      ‖x k - xstar‖ ^ 2 +
        (2 * prevAlpha α_init α k / (1 - (prevGamma γ_init γ k) ^ 2)) * optGap f x k := rfl

/-- Evaluation lemma for `lyapunovAFFGD`. -/
@[simp, grind =]
theorem lyapunovAFFGD_apply (f : E → ℝ) (x : ℕ → E) (α_init γ_init : ℝ)
    (α γ : ℕ → ℝ) (xstar : E) (k : ℕ) :
    lyapunovAFFGD f x α_init γ_init α γ xstar k =
      ‖x k - xstar‖ ^ 2 +
        (2 * prevAlpha α_init α k / (1 - (prevGamma γ_init γ k) ^ 2)) * optGap f x k := rfl

/-- Repaired perturbation Lyapunov function:
$V^{\mathrm{p}}_k(x^\star) \coloneqq \|x_k - x^\star\|^2 +
\frac{\alpha_{k-1}^2}{\alpha_k^2} \|x_{k+1} - x_k\|^2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lyapunovPerturbed (x : ℕ → E) (α_init : ℝ) (α : ℕ → ℝ) (xstar : E)
    (k : ℕ) : ℝ :=
  ‖x k - xstar‖ ^ 2 + (prevAlpha α_init α k / α k) ^ 2 * ‖x (k + 1) - x k‖ ^ 2

/-- Defining equality for `lyapunovPerturbed`. -/
theorem lyapunovPerturbed_def (x : ℕ → E) (α_init : ℝ) (α : ℕ → ℝ) (xstar : E) (k : ℕ) :
    lyapunovPerturbed x α_init α xstar k =
      ‖x k - xstar‖ ^ 2 + (prevAlpha α_init α k / α k) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := rfl

/-- Evaluation lemma for `lyapunovPerturbed`. -/
@[simp, grind =]
theorem lyapunovPerturbed_apply (x : ℕ → E) (α_init : ℝ) (α : ℕ → ℝ) (xstar : E) (k : ℕ) :
    lyapunovPerturbed x α_init α xstar k =
      ‖x k - xstar‖ ^ 2 + (prevAlpha α_init α k / α k) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := rfl

/-- Literal un-squared stepsize-ratio Lyapunov expression
$\|x_k - x^\star\|^2 + (\alpha_{k-1}/\alpha_k)\|x_{k+1} - x_k\|^2$, recorded to witness the
counterexample in
`README.md#formalization-notes`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def lyapunovPerturbedUnsquared (x : ℕ → E) (α_init : ℝ) (α : ℕ → ℝ)
    (xstar : E) (k : ℕ) : ℝ :=
  ‖x k - xstar‖ ^ 2 + (prevAlpha α_init α k / α k) * ‖x (k + 1) - x k‖ ^ 2

/-- Defining equality for `lyapunovPerturbedUnsquared`. -/
theorem lyapunovPerturbedUnsquared_def (x : ℕ → E) (α_init : ℝ) (α : ℕ → ℝ) (xstar : E) (k : ℕ) :
    lyapunovPerturbedUnsquared x α_init α xstar k =
      ‖x k - xstar‖ ^ 2 + (prevAlpha α_init α k / α k) * ‖x (k + 1) - x k‖ ^ 2 := rfl

/-- Evaluation lemma for `lyapunovPerturbedUnsquared`. -/
@[simp, grind =]
theorem lyapunovPerturbedUnsquared_apply (x : ℕ → E) (α_init : ℝ) (α : ℕ → ℝ) (xstar : E)
    (k : ℕ) :
    lyapunovPerturbedUnsquared x α_init α xstar k =
      ‖x k - xstar‖ ^ 2 + (prevAlpha α_init α k / α k) * ‖x (k + 1) - x k‖ ^ 2 := rfl

end NormedDefs

section InnerProductDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- At a global minimizer of a differentiable function, `gradient f xstar = 0`. -/
theorem gradient_eq_zero_of_mem_minimizerSet {f : E → ℝ} {xstar : E}
    (hx : xstar ∈ minimizerSet f) : gradient f xstar = 0 :=
  Optimization.gradient_eq_zero_of_isMinOn hx

/-- Local smoothness of `f`: `f` is Fréchet differentiable everywhere and for every convex and
compact subset `D ⊂ E`, there exists `L_D > 0` such that `gradient f` is `L_D`-Lipschitz on `D`. -/
@[expose, nolint defsWithUnderscore]
def IsLocallySmooth (f : E → ℝ) : Prop :=
  Differentiable ℝ f ∧
    ∀ D : Set E, Convex ℝ D → IsCompact D →
      ∃ L_D : ℝ, 0 < L_D ∧ ∀ x ∈ D, ∀ y ∈ D, ‖gradient f y - gradient f x‖ ≤ L_D * ‖y - x‖

/-- Defining equality for `IsLocallySmooth`. -/
theorem isLocallySmooth_def (f : E → ℝ) :
    IsLocallySmooth f =
      (Differentiable ℝ f ∧
        ∀ D : Set E, Convex ℝ D → IsCompact D →
          ∃ L_D : ℝ, 0 < L_D ∧ ∀ x ∈ D, ∀ y ∈ D, ‖gradient f y - gradient f x‖ ≤ L_D * ‖y - x‖) :=
  rfl

/-- Characterization of `IsLocallySmooth`. -/
@[simp, grind =]
theorem isLocallySmooth_iff {f : E → ℝ} :
    IsLocallySmooth f ↔
      Differentiable ℝ f ∧
        ∀ D : Set E, Convex ℝ D → IsCompact D →
          ∃ L_D : ℝ, 0 < L_D ∧ ∀ x ∈ D, ∀ y ∈ D, ‖gradient f y - gradient f x‖ ≤ L_D * ‖y - x‖ :=
  Iff.rfl

/-- Standing assumptions: `f` is locally smooth, convex on `Set.univ`,
and admits at least one global minimizer (`minimizerSet f` is nonempty, so `optVal f > -∞`). -/
@[expose, nolint defsWithUnderscore]
def IsStandingAssumption (f : E → ℝ) : Prop :=
  IsLocallySmooth f ∧ ConvexOn ℝ univ f ∧ (minimizerSet f).Nonempty

/-- Defining equality for `IsStandingAssumption`. -/
theorem isStandingAssumption_def (f : E → ℝ) :
    IsStandingAssumption f = (IsLocallySmooth f ∧ ConvexOn ℝ univ f ∧ (minimizerSet f).Nonempty) :=
  rfl

/-- Characterization of `IsStandingAssumption`. -/
@[simp, grind =]
theorem isStandingAssumption_iff {f : E → ℝ} :
    IsStandingAssumption f ↔ IsLocallySmooth f ∧ ConvexOn ℝ univ f ∧ (minimizerSet f).Nonempty :=
  Iff.rfl

/-- A globally `L`-smooth function (`0 < L`, `TauCeti.HasLipschitzGrad L f (gradient f)`) is
locally smooth on every convex compact subset. -/
theorem isLocallySmooth_of_hasLipschitzGrad {L : ℝ} {f : E → ℝ} (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) : IsLocallySmooth f :=
  ⟨fun x ↦ (hsmooth.hasFDerivAt x).differentiableAt,
    fun _ _ _ ↦ ⟨L, hL, fun x _ y _ ↦ hsmooth.lipschitz y x⟩⟩

/-- Gradient descent sequence $x_{k+1} = x_k - \alpha_k \nabla f(x_k)$. -/
@[expose, nolint defsWithUnderscore]
def IsGDSeq (f : E → ℝ) (α : ℕ → ℝ) (x : ℕ → E) : Prop :=
  ∀ k : ℕ, x (k + 1) = x k - α k • gradient f (x k)

/-- Defining equality for `IsGDSeq`. -/
theorem isGDSeq_def (f : E → ℝ) (α : ℕ → ℝ) (x : ℕ → E) :
    IsGDSeq f α x = ∀ k : ℕ, x (k + 1) = x k - α k • gradient f (x k) := rfl

/-- Characterization of `IsGDSeq`. -/
@[simp, grind =]
theorem isGDSeq_iff {f : E → ℝ} {α : ℕ → ℝ} {x : ℕ → E} :
    IsGDSeq f α x ↔ ∀ k : ℕ, x (k + 1) = x k - α k • gradient f (x k) := Iff.rfl

/-- Pairwise local smoothness estimate $L(y, x) \coloneqq \|\nabla f(y) - \nabla f(x)\| / \|y -
x\|$, evaluating to `0` when `y = x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def localSmoothnessEst (f : E → ℝ) (y x : E) : ℝ :=
  ‖gradient f y - gradient f x‖ / ‖y - x‖

/-- Defining equality for `localSmoothnessEst`. -/
theorem localSmoothnessEst_def (f : E → ℝ) (y x : E) :
    localSmoothnessEst f y x = ‖gradient f y - gradient f x‖ / ‖y - x‖ := rfl

/-- Evaluation lemma for `localSmoothnessEst`. -/
@[simp, grind =]
theorem localSmoothnessEst_apply (f : E → ℝ) (y x : E) :
    localSmoothnessEst f y x = ‖gradient f y - gradient f x‖ / ‖y - x‖ := rfl

/-- Nonnegativity of `localSmoothnessEst`. -/
theorem localSmoothnessEst_nonneg (f : E → ℝ) (y x : E) :
    0 ≤ localSmoothnessEst f y x :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Self-evaluation `localSmoothnessEst f x x = 0`. -/
theorem localSmoothnessEst_self (f : E → ℝ) (x : E) :
    localSmoothnessEst f x x = 0 := by
  simp [localSmoothnessEst_apply]

/-- Symmetry `localSmoothnessEst f y x = localSmoothnessEst f x y`. -/
theorem localSmoothnessEst_symm (f : E → ℝ) (y x : E) :
    localSmoothnessEst f y x = localSmoothnessEst f x y := by
  simp only [localSmoothnessEst_apply, norm_sub_rev]

/-- Iterate local smoothness estimate $L_k \coloneqq L(x_{k+1}, x_k)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def seqLocalSmoothness (f : E → ℝ) (x : ℕ → E) (k : ℕ) : ℝ :=
  localSmoothnessEst f (x (k + 1)) (x k)

/-- Defining equality for `seqLocalSmoothness`. -/
theorem seqLocalSmoothness_def (f : E → ℝ) (x : ℕ → E) (k : ℕ) :
    seqLocalSmoothness f x k = localSmoothnessEst f (x (k + 1)) (x k) := rfl

/-- Evaluation lemma for `seqLocalSmoothness`. -/
@[simp, grind =]
theorem seqLocalSmoothness_apply (f : E → ℝ) (x : ℕ → E) (k : ℕ) :
    seqLocalSmoothness f x k = localSmoothnessEst f (x (k + 1)) (x k) := rfl

/-- Nonnegativity of `seqLocalSmoothness`. -/
theorem seqLocalSmoothness_nonneg (f : E → ℝ) (x : ℕ → E) (k : ℕ) :
    0 ≤ seqLocalSmoothness f x k :=
  localSmoothnessEst_nonneg f (x (k + 1)) (x k)

/-- First AFFGD upper bound $\alpha_k^{(1)} = \gamma_k / L_k$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def affgdBound1 (f : E → ℝ) (x : ℕ → E) (γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  γ k / seqLocalSmoothness f x k

/-- Defining equality for `affgdBound1`. -/
theorem affgdBound1_def (f : E → ℝ) (x : ℕ → E) (γ : ℕ → ℝ) (k : ℕ) :
    affgdBound1 f x γ k = γ k / seqLocalSmoothness f x k := rfl

/-- Evaluation lemma for `affgdBound1`. -/
@[simp, grind =]
theorem affgdBound1_apply (f : E → ℝ) (x : ℕ → E) (γ : ℕ → ℝ) (k : ℕ) :
    affgdBound1 f x γ k = γ k / seqLocalSmoothness f x k := rfl

/-- Adaptive feedback-feedforward gradient descent (AFFGD) stepsize law:
`0 < α_init`, `γ_init ∈ (0, 1)`, `γ k ∈ (0, 1)`, and at each iteration `k`,
$\alpha_k = \min\{\alpha_k^{(1)}, \alpha_k^{(2)}\}$ when $L_k > 0$, and $\alpha_k = \alpha_k^{(2)}$
in the degenerate flat case $L_k = 0$ (where $\alpha_k^{(1)} = +\infty$). -/
@[expose, nolint defsWithUnderscore]
def IsAFFGDStepSeq (f : E → ℝ) (x : ℕ → E) (α_init γ_init : ℝ) (α γ : ℕ → ℝ) : Prop :=
  0 < α_init ∧ γ_init ∈ Ioo (0 : ℝ) 1 ∧
    ∀ k : ℕ, γ k ∈ Ioo (0 : ℝ) 1 ∧
      α k = if seqLocalSmoothness f x k = 0 then affgdBound2 α_init γ_init α γ k
        else min (affgdBound1 f x γ k) (affgdBound2 α_init γ_init α γ k)

/-- Defining equality for `IsAFFGDStepSeq`. -/
theorem isAFFGDStepSeq_def (f : E → ℝ) (x : ℕ → E) (α_init γ_init : ℝ) (α γ : ℕ → ℝ) :
    IsAFFGDStepSeq f x α_init γ_init α γ =
      (0 < α_init ∧ γ_init ∈ Ioo (0 : ℝ) 1 ∧
        ∀ k : ℕ, γ k ∈ Ioo (0 : ℝ) 1 ∧
          α k = if seqLocalSmoothness f x k = 0 then affgdBound2 α_init γ_init α γ k
            else min (affgdBound1 f x γ k) (affgdBound2 α_init γ_init α γ k)) := rfl

/-- Characterization of `IsAFFGDStepSeq`. -/
@[simp, grind =]
theorem isAFFGDStepSeq_iff {f : E → ℝ} {x : ℕ → E} {α_init γ_init : ℝ} {α γ : ℕ → ℝ} :
    IsAFFGDStepSeq f x α_init γ_init α γ ↔
      0 < α_init ∧ γ_init ∈ Ioo (0 : ℝ) 1 ∧
        ∀ k : ℕ, γ k ∈ Ioo (0 : ℝ) 1 ∧
          α k = if seqLocalSmoothness f x k = 0 then affgdBound2 α_init γ_init α γ k
            else min (affgdBound1 f x γ k) (affgdBound2 α_init γ_init α γ k) := Iff.rfl

/-- Nonnegative dissipation term
$v_k \coloneqq \frac{\alpha_k}{L_{D_k}} \|\nabla f(x_k)\|^2 +
\frac{\alpha_k^2}{1 - \gamma_k^2} \|\nabla f(x_{k+1})\|^2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def affgdDissipation (f : E → ℝ) (x : ℕ → E) (α γ : ℕ → ℝ)
    (L_D : ℝ) (k : ℕ) : ℝ :=
  (α k / L_D) * ‖gradient f (x k)‖ ^ 2 +
    ((α k) ^ 2 / (1 - (γ k) ^ 2)) * ‖gradient f (x (k + 1))‖ ^ 2

/-- Defining equality for `affgdDissipation`. -/
theorem affgdDissipation_def (f : E → ℝ) (x : ℕ → E) (α γ : ℕ → ℝ)
    (L_D : ℝ) (k : ℕ) :
    affgdDissipation f x α γ L_D k =
      (α k / L_D) * ‖gradient f (x k)‖ ^ 2 +
        ((α k) ^ 2 / (1 - (γ k) ^ 2)) * ‖gradient f (x (k + 1))‖ ^ 2 := rfl

/-- Evaluation lemma for `affgdDissipation`. -/
@[simp, grind =]
theorem affgdDissipation_apply (f : E → ℝ) (x : ℕ → E) (α γ : ℕ → ℝ)
    (L_D : ℝ) (k : ℕ) :
    affgdDissipation f x α γ L_D k =
      (α k / L_D) * ‖gradient f (x k)‖ ^ 2 +
        ((α k) ^ 2 / (1 - (γ k) ^ 2)) * ‖gradient f (x (k + 1))‖ ^ 2 := rfl

/-- Nonnegativity of `affgdDissipation` when `0 ≤ α k`, `0 < L_D`, and `γ k ∈ (0, 1)`. -/
theorem affgdDissipation_nonneg (f : E → ℝ) (x : ℕ → E) {α γ : ℕ → ℝ} {L_D : ℝ} {k : ℕ}
    (hα : 0 ≤ α k) (hL : 0 < L_D) (hγ : γ k ∈ Ioo (0 : ℝ) 1) :
    0 ≤ affgdDissipation f x α γ L_D k := by
  rw [affgdDissipation_apply]
  have hden : 0 < 1 - (γ k) ^ 2 := by nlinarith [hγ.1, hγ.2]
  positivity

end InnerProductDefs

section LogisticRegression

open scoped BigOperators

/-- Binary logistic regression objective:
$f(x) = \frac{1}{N} \sum_{i=1}^N \log(1 + \exp(-y_i \langle x, s_i \rangle))$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def logisticRegressionLoss {N n : ℕ}
    (s : Fin N → EuclideanSpace ℝ (Fin n))
    (y : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (1 + Real.exp (-y i * ⟪x, s i⟫))

/-- Defining equality for `logisticRegressionLoss`. -/
theorem logisticRegressionLoss_def {N n : ℕ}
    (s : Fin N → EuclideanSpace ℝ (Fin n))
    (y : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    logisticRegressionLoss s y x =
      (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (1 + Real.exp (-y i * ⟪x, s i⟫)) := rfl

/-- Evaluation lemma for `logisticRegressionLoss`. -/
@[simp, grind =]
theorem logisticRegressionLoss_apply {N n : ℕ}
    (s : Fin N → EuclideanSpace ℝ (Fin n))
    (y : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    logisticRegressionLoss s y x =
      (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (1 + Real.exp (-y i * ⟪x, s i⟫)) := rfl

end LogisticRegression

end Papers.arxiv_2508_19100

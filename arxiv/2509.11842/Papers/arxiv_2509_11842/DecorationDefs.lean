module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erdal Catak, Mustafa Mullahasanoglu, "More
   solutions to the decoration transformation", arXiv:2509.11842 (v1),
   https://arxiv.org/abs/2509.11842v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# General Decoration Transformation for Integrable Lattice Spin Models

Formalizes the abstract decoration (iteration) transformation equation from Section 2 of *More
solutions to the decoration transformation* (`arXiv:2509.11842v1`).
Given a continuous spin contour functional, discrete spin index type, spectral composition rule,
Boltzmann weights $W_\alpha(\sigma_i, \sigma_j)$, self-interaction $S(\sigma_0)$, and
spin-independent factor $\mathcal{R}(\alpha, \beta)$, the decoration transformation reads
$$\sum_{m_0} \int dx_0\, S(\sigma_0) W_\alpha(\sigma_1, \sigma_0) W_\beta(\sigma_2, \sigma_0)
  = \mathcal{R}(\alpha, \beta) W_{\alpha \circ \beta}(\sigma_1, \sigma_2).$$

## Main declarations

* `Papers.arxiv_2509_11842.IsDecorationSolution`: general discrete-and-continuous spin
  decoration transformation predicate.
* `Papers.arxiv_2509_11842.IsContinuousDecorationSolution`: continuous-spin specialization
  when no discrete spin variable is present.
* `Papers.arxiv_2509_11842.isDecorationSolution_unit_iff`,
  `Papers.arxiv_2509_11842.isDecorationSolution_of_integrand_eq`,
  `Papers.arxiv_2509_11842.isContinuousDecorationSolution_of_integrand_eq`,
  `Papers.arxiv_2509_11842.isDecorationSolution_swap`: structural congruence and outer-spin
  symmetry properties, plus Gaussian concrete satisfiability witness under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2509.11842v1`), Section 2:
  - Eq. (2.1): `IsDecorationSolution`,
    `IsContinuousDecorationSolution`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_11842

open MeasureTheory

section GeneralDecoration

/-- The **decoration transformation**: eliminating a central spin
$\sigma_0 = (x_0, m_0)$ against continuous contour functional `contour` and discrete sum over
`m₀ : M` transforms a pair of nearest-neighbor interactions $W_\alpha(\sigma_1, \sigma_0)$ and
$W_\beta(\sigma_2, \sigma_0)$ weighted by self-interaction $S(\sigma_0)$ into a single effective
interaction $\mathcal{R}(\alpha, \beta) W_{\mathrm{comp}\,\alpha\,\beta}(\sigma_1, \sigma_2)$. -/
def IsDecorationSolution {X M Λ : Type*}
    (contour : (X → ℂ) → ℂ) (comp : Λ → Λ → Λ)
    (W : Λ → X × M → X × M → ℂ) (S : X × M → ℂ) (R : Λ → Λ → ℂ)
    (α β : Λ) (σ₁ σ₂ : X × M) : Prop :=
  (∑' m₀ : M, contour fun x₀ ↦ S (x₀, m₀) * W α σ₁ (x₀, m₀) * W β σ₂ (x₀, m₀)) =
    R α β * W (comp α β) σ₁ σ₂

/-- Definitional unfolding of `IsDecorationSolution`. -/
theorem isDecorationSolution_def {X M Λ : Type*}
    (contour : (X → ℂ) → ℂ) (comp : Λ → Λ → Λ)
    (W : Λ → X × M → X × M → ℂ) (S : X × M → ℂ) (R : Λ → Λ → ℂ)
    (α β : Λ) (σ₁ σ₂ : X × M) :
    IsDecorationSolution contour comp W S R α β σ₁ σ₂ ↔
      (∑' m₀ : M, contour fun x₀ ↦ S (x₀, m₀) * W α σ₁ (x₀, m₀) * W β σ₂ (x₀, m₀)) =
        R α β * W (comp α β) σ₁ σ₂ :=
  Iff.rfl

/-- Continuous-spin specialization of the decoration transformation when no discrete spin variable
is present (`M = Unit`), used by the hyperbolic model. -/
def IsContinuousDecorationSolution {X Λ : Type*}
    (contour : (X → ℂ) → ℂ) (comp : Λ → Λ → Λ)
    (W : Λ → X → X → ℂ) (S : X → ℂ) (R : Λ → Λ → ℂ)
    (α β : Λ) (x₁ x₂ : X) : Prop :=
  contour (fun x₀ ↦ S x₀ * W α x₁ x₀ * W β x₂ x₀) = R α β * W (comp α β) x₁ x₂

/-- Definitional unfolding of `IsContinuousDecorationSolution`. -/
theorem isContinuousDecorationSolution_def {X Λ : Type*}
    (contour : (X → ℂ) → ℂ) (comp : Λ → Λ → Λ)
    (W : Λ → X → X → ℂ) (S : X → ℂ) (R : Λ → Λ → ℂ)
    (α β : Λ) (x₁ x₂ : X) :
    IsContinuousDecorationSolution contour comp W S R α β x₁ x₂ ↔
      contour (fun x₀ ↦ S x₀ * W α x₁ x₀ * W β x₂ x₀) = R α β * W (comp α β) x₁ x₂ :=
  Iff.rfl

/-- Equivalence between `IsDecorationSolution` with trivial discrete spin space `Unit` and
`IsContinuousDecorationSolution`. -/
theorem isDecorationSolution_unit_iff {X Λ : Type*}
    (contour : (X → ℂ) → ℂ) (comp : Λ → Λ → Λ)
    (W : Λ → X → X → ℂ) (S : X → ℂ) (R : Λ → Λ → ℂ)
    (α β : Λ) (x₁ x₂ : X) :
    IsDecorationSolution contour comp (fun γ u v ↦ W γ u.1 v.1) (fun u ↦ S u.1) R
        α β (x₁, ()) (x₂, ()) ↔
      IsContinuousDecorationSolution contour comp W S R α β x₁ x₂ := by
  simp only [isDecorationSolution_def, isContinuousDecorationSolution_def,
    tsum_eq_single () fun b hb ↦ (hb rfl).elim]

/-- Congruence transfer for `IsDecorationSolution` when the integrand matches another
representation pointwise and the right-hand side matches. -/
theorem isDecorationSolution_of_integrand_eq {X M Λ : Type*}
    {contour : (X → ℂ) → ℂ} {comp : Λ → Λ → Λ}
    {W : Λ → X × M → X × M → ℂ} {S : X × M → ℂ} {R : Λ → Λ → ℂ}
    {α β : Λ} {σ₁ σ₂ : X × M} {F : M → X → ℂ} {rhs : ℂ}
    (hF : ∀ m₀ x₀, S (x₀, m₀) * W α σ₁ (x₀, m₀) * W β σ₂ (x₀, m₀) = F m₀ x₀)
    (hsum : (∑' m₀ : M, contour (F m₀)) = rhs)
    (hrhs : rhs = R α β * W (comp α β) σ₁ σ₂) :
    IsDecorationSolution contour comp W S R α β σ₁ σ₂ := by
  rw [isDecorationSolution_def, ← hrhs, ← hsum]
  refine tsum_congr fun m₀ ↦ congrArg contour (funext (hF m₀))

/-- Congruence transfer for `IsContinuousDecorationSolution`. -/
theorem isContinuousDecorationSolution_of_integrand_eq {X Λ : Type*}
    {contour : (X → ℂ) → ℂ} {comp : Λ → Λ → Λ}
    {W : Λ → X → X → ℂ} {S : X → ℂ} {R : Λ → Λ → ℂ}
    {α β : Λ} {x₁ x₂ : X} {F : X → ℂ} {rhs : ℂ}
    (hF : ∀ x₀, S x₀ * W α x₁ x₀ * W β x₂ x₀ = F x₀)
    (hint : contour F = rhs)
    (hrhs : rhs = R α β * W (comp α β) x₁ x₂) :
    IsContinuousDecorationSolution contour comp W S R α β x₁ x₂ := by
  rw [isContinuousDecorationSolution_def, ← hrhs, ← hint]
  exact congrArg contour (funext hF)

/-- Exchanging the two outer spins and spectral parameters preserves `IsDecorationSolution`
whenever the spectral composition and normalization factor are symmetric. -/
theorem isDecorationSolution_swap {X M Λ : Type*}
    {contour : (X → ℂ) → ℂ} {comp : Λ → Λ → Λ}
    {W : Λ → X × M → X × M → ℂ} {S : X × M → ℂ} {R : Λ → Λ → ℂ}
    {α β : Λ} {σ₁ σ₂ : X × M}
    (hcomp : comp α β = comp β α)
    (hR : R α β = R β α)
    (hW : W (comp α β) σ₁ σ₂ = W (comp α β) σ₂ σ₁)
    (hsol : IsDecorationSolution contour comp W S R α β σ₁ σ₂) :
    IsDecorationSolution contour comp W S R β α σ₂ σ₁ := by
  rw [isDecorationSolution_def] at hsol ⊢
  rw [← hcomp, ← hR, ← hW, ← hsol]
  refine tsum_congr fun m₀ ↦ congrArg contour ?_
  funext x₀
  ring

/-- Canonical Gaussian witness verifying that `IsContinuousDecorationSolution` is nontrivially
inhabited on `ℝ` with Lebesgue contour `∫ x₀ : ℝ, ...` under standard Lean axioms. -/
theorem gaussian_isContinuousDecorationSolution_witness (x₁ x₂ : ℝ) :
    IsContinuousDecorationSolution
      (fun f : ℝ → ℂ ↦ ∫ x₀ : ℝ, f x₀)
      (fun a b : ℝ ↦ (a * b) / (a + b))
      (fun a x y : ℝ ↦ Complex.exp (-((a : ℂ) * ((x : ℂ) - (y : ℂ)) ^ 2)))
      (fun _ : ℝ ↦ (1 : ℂ))
      (fun a b : ℝ ↦ (Real.pi / (a + b)) ^ (1 / 2 : ℂ))
      1 1 x₁ x₂ := by
  rw [isContinuousDecorationSolution_def]
  push_cast
  have hexp : ∀ x₀ : ℝ, (1 : ℂ) * Complex.exp (-((1 : ℂ) * ((x₁ : ℂ) - (x₀ : ℂ)) ^ 2)) *
      Complex.exp (-((1 : ℂ) * ((x₂ : ℂ) - (x₀ : ℂ)) ^ 2)) =
      Complex.exp (-(1 / 2 : ℂ) * ((x₁ : ℂ) - (x₂ : ℂ)) ^ 2) *
        Complex.exp (-((2 : ℂ) * (((x₀ - (x₁ + x₂) / 2 : ℝ) : ℂ)) ^ 2)) := by
    intro x₀
    rw [one_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hexp, integral_const_mul]
  have hshift : (∫ x₀ : ℝ, Complex.exp (-((2 : ℂ) * (((x₀ - (x₁ + x₂) / 2 : ℝ) : ℂ)) ^ 2))) =
      ∫ u : ℝ, Complex.exp (-((2 : ℂ) * (u : ℂ) ^ 2)) := by
    have htr := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun u : ℝ ↦ Complex.exp (-((2 : ℂ) * (u : ℂ) ^ 2))) (-((x₁ + x₂) / 2))
    simpa [sub_eq_add_neg] using htr
  rw [hshift]
  have hg := integral_gaussian_complex (by norm_num : (0 : ℝ) < (2 : ℂ).re)
  simp only [neg_mul] at hg
  rw [hg]
  rw [show (1 : ℂ) + 1 = 2 by norm_num, show (1 : ℂ) * 1 / 2 = 1 / 2 by norm_num, mul_comm,
    neg_mul]

end GeneralDecoration

end Papers.arxiv_2509_11842

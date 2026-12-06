module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajebbar Omar, Elqorachi Elhoucien, Jafar
   Ahmed, "Integral Kannappan-Sine subtraction and addition law on semigroups", arXiv:2504.21057
   (v1), https://arxiv.org/abs/2504.21057. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Algebra.MulAction

import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Core Definitions and Discrete-Measure Calculus for Kannappan–Sine Functional Equations

This module defines the discrete complex integral with respect to a finitely supported complex
measure `μ : S →₀ ℂ` on a semigroup `S`, together with multiplicative functions, exponentials,
the special sine addition law, the classical sine addition and subtraction laws with an involutive
automorphism `σ : S ≃* S`, and the integral Kannappan–Sine subtraction and addition laws from
Sections 1–2 of Ajebbar, Elqorachi, and Jafar (`arXiv:2504.21057v1`).

## Main declarations

- `Papers.arxiv_2504_21057.discreteIntegral`: integration against a finitely supported complex
  discrete measure `μ : S →₀ ℂ`, with linearity, Fubini interchange, Dirac evaluation, and
  continuity lemmas.
- `Papers.arxiv_2504_21057.IsMultiplicative`, `Papers.arxiv_2504_21057.IsExponential`:
  multiplicative functions and non-zero exponentials `S → ℂ`.
- `Papers.arxiv_2504_21057.IsSpecialSineAdd`, `Papers.arxiv_2504_21057.IsSineSub`,
  `Papers.arxiv_2504_21057.IsSineAdd`: the special sine addition law
  `\varphi(xy) = \varphi(x)\chi(y) + \chi(x)\varphi(y)` and the sine subtraction/addition laws
  with an involutive automorphism.
- `Papers.arxiv_2504_21057.IsIntegralKannappanSineSub`,
  `Papers.arxiv_2504_21057.IsIntegralKannappanSineAdd`,
  `Papers.arxiv_2504_21057.IsSpecialIntegralKannappanSineAdd`: the integral Kannappan–Sine
  subtraction law (Eq. `1.7`), integral Kannappan–Sine addition law (Eq. `1.8`), and special
  integral Kannappan–Sine addition law (Eq. `1.12`).
- `Papers.arxiv_2504_21057.linearIndependent_exponentials`,
  `Papers.arxiv_2504_21057.continuous_exponentials_of_linearComb`,
  `Papers.arxiv_2504_21057.linearIndependent_exp_specialSineAdd`: linear independence and
  continuity extraction for distinct exponentials and special sine addition solutions.

## Source correspondence

- Section 2 (`Notation and terminology`),
  `integral_kannappan-sine.tex:58-120`
  (Eqs. 1.1, 1.2, 1.7, 1.8, 1.12, 2.1).

## Formalization Notes

- The discrete measure `\mu = \sum_{i \in I} \alpha_i \delta_{z_i}`
  (`integral_kannappan-sine.tex:98`) is modeled as finitely supported (`μ : S →₀ ℂ`). See
  `Papers/arxiv_2504_21057/WitnessesAndCounterexamples.lean` for formal counterexamples showing why
  unbounded/infinite discrete measures fail unconditional integrability and continuity.
-/

public section

namespace Papers.arxiv_2504_21057

section DiscreteIntegral

variable {S T : Type*}

/-- The discrete complex integral `\int_S h(t) \, d\mu(t)` with respect to a finitely supported
complex measure `\mu = \sum_{i \in I} \alpha_i \delta_{z_i}` represented as `μ : S →₀ ℂ`. -/
@[expose, nolint defsWithUnderscore]
def discreteIntegral (μ : S →₀ ℂ) (h : S → ℂ) : ℂ :=
  μ.sum fun t c ↦ c * h t

theorem discreteIntegral_def (μ : S →₀ ℂ) (h : S → ℂ) :
    discreteIntegral μ h = μ.sum fun t c ↦ c * h t :=
  rfl

@[simp]
theorem discreteIntegral_zero_measure (h : S → ℂ) : discreteIntegral (0 : S →₀ ℂ) h = 0 := by
  simp [discreteIntegral]

@[simp]
theorem discreteIntegral_zero_fun (μ : S →₀ ℂ) : discreteIntegral μ (fun _ ↦ 0) = 0 := by
  simp [discreteIntegral]

@[simp]
theorem discreteIntegral_single (z : S) (c : ℂ) (h : S → ℂ) :
    discreteIntegral (Finsupp.single z c) h = c * h z := by
  simp [discreteIntegral]

theorem discreteIntegral_add_fun (μ : S →₀ ℂ) (f g : S → ℂ) :
    discreteIntegral μ (fun t ↦ f t + g t) = discreteIntegral μ f + discreteIntegral μ g := by
  simp only [discreteIntegral, Finsupp.sum, mul_add, Finset.sum_add_distrib]

theorem discreteIntegral_sub_fun (μ : S →₀ ℂ) (f g : S → ℂ) :
    discreteIntegral μ (fun t ↦ f t - g t) = discreteIntegral μ f - discreteIntegral μ g := by
  simp only [discreteIntegral, Finsupp.sum, mul_sub, Finset.sum_sub_distrib]

theorem discreteIntegral_neg_fun (μ : S →₀ ℂ) (f : S → ℂ) :
    discreteIntegral μ (fun t ↦ -f t) = -discreteIntegral μ f := by
  simp only [discreteIntegral, Finsupp.sum, mul_neg, Finset.sum_neg_distrib]

theorem discreteIntegral_const_mul (μ : S →₀ ℂ) (c : ℂ) (f : S → ℂ) :
    discreteIntegral μ (fun t ↦ c * f t) = c * discreteIntegral μ f := by
  simp only [discreteIntegral, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

theorem discreteIntegral_mul_const (μ : S →₀ ℂ) (f : S → ℂ) (c : ℂ) :
    discreteIntegral μ (fun t ↦ f t * c) = discreteIntegral μ f * c := by
  simp only [discreteIntegral, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

theorem discreteIntegral_div_const (μ : S →₀ ℂ) (f : S → ℂ) (c : ℂ) :
    discreteIntegral μ (fun t ↦ f t / c) = discreteIntegral μ f / c := by
  simp only [div_eq_mul_inv, discreteIntegral_mul_const]

theorem discreteIntegral_comm (μ : S →₀ ℂ) (ν : T →₀ ℂ) (F : S → T → ℂ) :
    discreteIntegral μ (fun s ↦ discreteIntegral ν (fun t ↦ F s t)) =
      discreteIntegral ν (fun t ↦ discreteIntegral μ (fun s ↦ F s t)) := by
  simp only [discreteIntegral, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

theorem continuous_discreteIntegral {X : Type*} [TopologicalSpace X] (μ : S →₀ ℂ)
    {F : X → S → ℂ} (hF : ∀ t ∈ μ.support, Continuous (fun x ↦ F x t)) :
    Continuous (fun x ↦ discreteIntegral μ (F x)) := by
  classical
  simp only [discreteIntegral, Finsupp.sum]
  revert hF
  induction μ.support using Finset.induction_on with
  | empty =>
    intro _
    simpa using continuous_const
  | @insert a s ha ih =>
    intro hF
    have hsum : (fun x ↦ ∑ t ∈ insert a s, μ t * F x t) =
        fun x ↦ μ a * F x a + ∑ t ∈ s, μ t * F x t := by
      funext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (continuous_const.mul (hF a (Finset.mem_insert_self a s))).add
      (ih fun t ht ↦ hF t (Finset.mem_insert_of_mem ht))

end DiscreteIntegral

section Definitions

variable {S : Type*} [Semigroup S]

/-- A function `\chi : S \to \mathbb{C}` is multiplicative if `\chi(xy) = \chi(x)\chi(y)` for all
`x, y \in S`. -/
@[expose, nolint defsWithUnderscore]
def IsMultiplicative (χ : S → ℂ) : Prop :=
  ∀ x y : S, χ (x * y) = χ x * χ y

theorem isMultiplicative_def (χ : S → ℂ) :
    IsMultiplicative χ ↔ ∀ x y : S, χ (x * y) = χ x * χ y :=
  Iff.rfl

theorem IsMultiplicative.comp_mulEquiv {χ : S → ℂ} (hχ : IsMultiplicative χ) (σ : S ≃* S) :
    IsMultiplicative (χ ∘ σ) := by
  intro x y
  simp [hχ (σ x) (σ y)]

/-- An exponential on a semigroup `S` is a non-zero multiplicative function
`\chi : S \to \mathbb{C}`. -/
@[expose, nolint defsWithUnderscore]
def IsExponential (χ : S → ℂ) : Prop :=
  IsMultiplicative χ ∧ χ ≠ 0

theorem isExponential_def (χ : S → ℂ) :
    IsExponential χ ↔ IsMultiplicative χ ∧ χ ≠ 0 :=
  Iff.rfl

theorem IsExponential.exists_ne_zero {χ : S → ℂ} (hχ : IsExponential χ) :
    ∃ x : S, χ x ≠ 0 := by
  by_contra h
  push Not at h
  exact hχ.2 (funext h)

theorem IsExponential.comp_mulEquiv {χ : S → ℂ} (hχ : IsExponential χ) (σ : S ≃* S) :
    IsExponential (χ ∘ σ) := by
  refine ⟨hχ.1.comp_mulEquiv σ, fun h ↦ hχ.2 (funext fun x ↦ ?_)⟩
  have hx := congr_fun h (σ.symm x)
  simpa using hx

/-- The special sine addition law `\phi_\chi(xy) = \phi_\chi(x)\chi(y) + \chi(x)\phi_\chi(y)`
associated to an exponential `\chi : S \to \mathbb{C}` (Eq. `2.1`). -/
@[expose, nolint defsWithUnderscore]
def IsSpecialSineAdd (χ φ : S → ℂ) : Prop :=
  ∀ x y : S, φ (x * y) = φ x * χ y + χ x * φ y

theorem isSpecialSineAdd_def (χ φ : S → ℂ) :
    IsSpecialSineAdd χ φ ↔ ∀ x y : S, φ (x * y) = φ x * χ y + χ x * φ y :=
  Iff.rfl

theorem IsSpecialSineAdd.smul {χ φ : S → ℂ} (hφ : IsSpecialSineAdd χ φ) (c : ℂ) :
    IsSpecialSineAdd χ (fun x ↦ c * φ x) := by
  intro x y
  simp only [hφ x y]
  ring

/-- The sine subtraction law `F(x\sigma(y)) = F(x)G(y) - F(y)G(x)` on a semigroup `S` with
automorphism `\sigma` (Eq. `1.1`). -/
@[expose, nolint defsWithUnderscore]
def IsSineSub (σ : S ≃* S) (F G : S → ℂ) : Prop :=
  ∀ x y : S, F (x * σ y) = F x * G y - F y * G x

theorem isSineSub_def (σ : S ≃* S) (F G : S → ℂ) :
    IsSineSub σ F G ↔ ∀ x y : S, F (x * σ y) = F x * G y - F y * G x :=
  Iff.rfl

/-- The sine addition law `F(x\sigma(y)) = F(x)G(y) + F(y)G(x)` on a semigroup `S` with
automorphism `\sigma` (Eq. `1.2`). -/
@[expose, nolint defsWithUnderscore]
def IsSineAdd (σ : S ≃* S) (F G : S → ℂ) : Prop :=
  ∀ x y : S, F (x * σ y) = F x * G y + F y * G x

theorem isSineAdd_def (σ : S ≃* S) (F G : S → ℂ) :
    IsSineAdd σ F G ↔ ∀ x y : S, F (x * σ y) = F x * G y + F y * G x :=
  Iff.rfl

/-- The integral Kannappan–Sine subtraction law
`\int_S f(x\sigma(y)t) \, d\mu(t) = f(x)g(y) - f(y)g(x)` (Eq. `1.7`). -/
@[expose, nolint defsWithUnderscore]
def IsIntegralKannappanSineSub (σ : S ≃* S) (μ : S →₀ ℂ) (f g : S → ℂ) : Prop :=
  ∀ x y : S, discreteIntegral μ (fun t ↦ f (x * σ y * t)) = f x * g y - f y * g x

theorem isIntegralKannappanSineSub_def (σ : S ≃* S) (μ : S →₀ ℂ) (f g : S → ℂ) :
    IsIntegralKannappanSineSub σ μ f g ↔
      ∀ x y : S, discreteIntegral μ (fun t ↦ f (x * σ y * t)) = f x * g y - f y * g x :=
  Iff.rfl

/-- The integral Kannappan–Sine addition law
`\int_S f(x\sigma(y)t) \, d\mu(t) = f(x)g(y) + f(y)g(x)` (Eq. `1.8`). -/
@[expose, nolint defsWithUnderscore]
def IsIntegralKannappanSineAdd (σ : S ≃* S) (μ : S →₀ ℂ) (f g : S → ℂ) : Prop :=
  ∀ x y : S, discreteIntegral μ (fun t ↦ f (x * σ y * t)) = f x * g y + f y * g x

theorem isIntegralKannappanSineAdd_def (σ : S ≃* S) (μ : S →₀ ℂ) (f g : S → ℂ) :
    IsIntegralKannappanSineAdd σ μ f g ↔
      ∀ x y : S, discreteIntegral μ (fun t ↦ f (x * σ y * t)) = f x * g y + f y * g x :=
  Iff.rfl

/-- The special integral Kannappan–Sine addition law
`\int_S \Phi_\chi(x\sigma(y)t) \, d\mu(t) =
(\Phi_\chi(x)\chi(y) + \Phi_\chi(y)\chi(x))\int_S \chi(t) \, d\mu(t)` (Eq. `1.12`). -/
@[expose, nolint defsWithUnderscore]
def IsSpecialIntegralKannappanSineAdd (σ : S ≃* S) (μ : S →₀ ℂ) (χ Φ : S → ℂ) : Prop :=
  ∀ x y : S,
    discreteIntegral μ (fun t ↦ Φ (x * σ y * t)) =
      (Φ x * χ y + Φ y * χ x) * discreteIntegral μ χ

theorem isSpecialIntegralKannappanSineAdd_def (σ : S ≃* S) (μ : S →₀ ℂ) (χ Φ : S → ℂ) :
    IsSpecialIntegralKannappanSineAdd σ μ χ Φ ↔
      ∀ x y : S,
        discreteIntegral μ (fun t ↦ Φ (x * σ y * t)) =
          (Φ x * χ y + Φ y * χ x) * discreteIntegral μ χ :=
  Iff.rfl

end Definitions

section LinearIndependence

variable {S : Type*}

/-- Characterization of `LinearIndependent ℂ ![f, g]` in terms of two-term scalar relations. -/
theorem linearIndependent_pair_iff {f g : S → ℂ} :
    LinearIndependent ℂ ![f, g] ↔ ∀ a b : ℂ, a • f + b • g = 0 → a = 0 ∧ b = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h a b hab
    have h0 := h ![a, b] (by simpa [Fin.sum_univ_two] using hab)
    exact ⟨by simpa using h0 0, by simpa using h0 1⟩
  · intro h c hc
    have h0 := h (c 0) (c 1) (by simpa [Fin.sum_univ_two] using hc)
    intro i
    fin_cases i
    · exact h0.1
    · exact h0.2

/-- Pointwise form of `linearIndependent_pair_iff`. -/
theorem linearIndependent_pair_pointwise_iff {f g : S → ℂ} :
    LinearIndependent ℂ ![f, g] ↔
      ∀ a b : ℂ, (∀ x : S, a * f x + b * g x = 0) → a = 0 ∧ b = 0 := by
  rw [linearIndependent_pair_iff]
  constructor
  · intro h a b hab
    exact h a b (funext fun x ↦ by simpa using hab x)
  · intro h a b hab
    exact h a b (fun x ↦ by simpa using congr_fun hab x)

/-- Two functions `f, g : S → ℂ` fail to be linearly independent iff `f = 0` or `g = k • f`. -/
theorem not_linearIndependent_pair_iff {f g : S → ℂ} :
    ¬ LinearIndependent ℂ ![f, g] ↔ f = 0 ∨ ∃ k : ℂ, g = k • f := by
  rw [linearIndependent_pair_iff]
  push Not
  constructor
  · rintro ⟨a, b, hab, hne⟩
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 0 := fun ha0 ↦ hne ha0 rfl
      left
      funext x
      have hx := congr_fun hab x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, Pi.zero_apply,
        mul_eq_zero] at hx
      exact hx.resolve_left ha
    · right
      refine ⟨-a / b, funext fun x ↦ ?_⟩
      have hx := congr_fun hab x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      field_simp [hb]
      linear_combination hx
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨1, 0, by simp, fun h _ ↦ one_ne_zero h⟩
    · refine ⟨k, -1, ?_, fun _ h ↦ ?_⟩
      · ext x
        simp
      · norm_num at h

theorem linearIndependent_left_ne_zero {f g : S → ℂ}
    (h : LinearIndependent ℂ ![f, g]) : f ≠ 0 := by
  intro hf
  exact not_linearIndependent_pair_iff.mpr (Or.inl hf) h

theorem linearIndependent_right_ne_zero {f g : S → ℂ}
    (h : LinearIndependent ℂ ![f, g]) : g ≠ 0 := by
  intro hg
  exact not_linearIndependent_pair_iff.mpr (Or.inr ⟨0, by simp [hg]⟩) h

theorem linearIndependent_exists_left_ne_zero {f g : S → ℂ}
    (h : LinearIndependent ℂ ![f, g]) : ∃ x : S, f x ≠ 0 := by
  by_contra hx
  push Not at hx
  exact linearIndependent_left_ne_zero h (funext hx)

theorem linearIndependent_exists_right_ne_zero {f g : S → ℂ}
    (h : LinearIndependent ℂ ![f, g]) : ∃ x : S, g x ≠ 0 := by
  by_contra hx
  push Not at hx
  exact linearIndependent_right_ne_zero h (funext hx)

theorem linearIndependent_pair_swap {f g : S → ℂ}
    (h : LinearIndependent ℂ ![f, g]) : LinearIndependent ℂ ![g, f] := by
  rw [linearIndependent_pair_iff] at h ⊢
  intro a b hab
  have h1 := h b a (by simpa [add_comm] using hab)
  exact ⟨h1.2, h1.1⟩

theorem linearIndependent_pair_sub_left {f g : S → ℂ} (α : ℂ)
    (h : LinearIndependent ℂ ![f, g]) : LinearIndependent ℂ ![f - α • g, g] := by
  rw [linearIndependent_pair_iff] at h ⊢
  intro a b hab
  have hab' : a • f + (b - a * α) • g = 0 := by
    ext x
    have hx := congr_fun hab x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    linear_combination hx
  obtain ⟨ha, hb⟩ := h a (b - a * α) hab'
  refine ⟨ha, ?_⟩
  simpa [ha] using hb

theorem linearIndependent_pair_smul_right {f g : S → ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : LinearIndependent ℂ ![f, g]) : LinearIndependent ℂ ![f, c • g] := by
  rw [linearIndependent_pair_iff] at h ⊢
  intro a b hab
  have hab' : a • f + (b * c) • g = 0 := by
    ext x
    have hx := congr_fun hab x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    linear_combination hx
  obtain ⟨ha, hb⟩ := h a (b * c) hab'
  exact ⟨ha, (mul_eq_zero.mp hb).resolve_right hc⟩

theorem linearIndependent_pair_smul_left {f g : S → ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : LinearIndependent ℂ ![f, g]) : LinearIndependent ℂ ![c • f, g] :=
  linearIndependent_pair_swap (linearIndependent_pair_smul_right hc (linearIndependent_pair_swap h))

end LinearIndependence

section ExponentialIndependence

variable {S : Type*} [Semigroup S]

/-- Linear independence of two distinct exponentials `\chi_1 \neq \chi_2` on a semigroup `S`
evaluated on products `xy` (Stetkær 2013, Theorem 3.18). -/
theorem linearIndependent_exponentials {χ₁ χ₂ : S → ℂ}
    (h₁ : IsExponential χ₁) (h₂ : IsExponential χ₂) (hne : χ₁ ≠ χ₂)
    {a b : ℂ} (hab : ∀ x y : S, a * χ₁ (x * y) + b * χ₂ (x * y) = 0) :
    a = 0 ∧ b = 0 := by
  have hy₀ : ∃ y₀ : S, χ₁ y₀ ≠ χ₂ y₀ := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨y₀, hy₀⟩ := hy₀
  obtain ⟨x₁, hx₁⟩ := h₁.exists_ne_zero
  obtain ⟨z₁, hz₁⟩ := h₁.exists_ne_zero
  obtain ⟨x₂, hx₂⟩ := h₂.exists_ne_zero
  obtain ⟨z₂, hz₂⟩ := h₂.exists_ne_zero
  have ha : a = 0 := by
    have e1 := hab x₁ z₁
    have e2 := hab (x₁ * y₀) z₁
    rw [h₁.1, h₂.1] at e1 e2
    rw [h₁.1, h₂.1] at e2
    have hdiff : a * χ₁ x₁ * (χ₁ y₀ - χ₂ y₀) * χ₁ z₁ = 0 := by
      calc
        a * χ₁ x₁ * (χ₁ y₀ - χ₂ y₀) * χ₁ z₁
            = (a * (χ₁ x₁ * χ₁ y₀ * χ₁ z₁) + b * (χ₂ x₁ * χ₂ y₀ * χ₂ z₁)) -
                χ₂ y₀ * (a * (χ₁ x₁ * χ₁ z₁) + b * (χ₂ x₁ * χ₂ z₁)) := by ring
        _ = 0 := by rw [e2, e1, mul_zero, sub_self]
    rcases mul_eq_zero.mp hdiff with h123 | hz
    · rcases mul_eq_zero.mp h123 with h12 | hy
      · rcases mul_eq_zero.mp h12 with ha0 | hx
        · exact ha0
        · exact absurd hx hx₁
      · exact absurd (sub_eq_zero.mp hy) hy₀
    · exact absurd hz hz₁
  have hb : b = 0 := by
    have e1 := hab x₂ z₂
    rw [ha, zero_mul, zero_add, h₂.1] at e1
    rcases mul_eq_zero.mp e1 with hb0 | hxz
    · exact hb0
    · rcases mul_eq_zero.mp hxz with hx | hz
      · exact absurd hx hx₂
      · exact absurd hz hz₂
  exact ⟨ha, hb⟩

/-- Pointwise linear independence of two distinct exponentials `\chi_1 \neq \chi_2`. -/
theorem linearIndependent_exponentials_pointwise {χ₁ χ₂ : S → ℂ}
    (h₁ : IsExponential χ₁) (h₂ : IsExponential χ₂) (hne : χ₁ ≠ χ₂) :
    LinearIndependent ℂ ![χ₁, χ₂] := by
  rw [linearIndependent_pair_pointwise_iff]
  intro a b hab
  refine linearIndependent_exponentials h₁ h₂ hne fun x y ↦ ?_
  exact hab (x * y)

/-- Continuity of two distinct exponentials from a non-degenerate continuous linear combination on
a topological semigroup (Stetkær 2013, Theorem 3.18(d)). -/
theorem continuous_exponentials_of_linearComb [TopologicalSpace S] [ContinuousMul S]
    {χ₁ χ₂ : S → ℂ} (h₁ : IsExponential χ₁) (h₂ : IsExponential χ₂) (hne : χ₁ ≠ χ₂)
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcont : Continuous (fun x ↦ a * χ₁ x + b * χ₂ x)) :
    Continuous χ₁ ∧ Continuous χ₂ := by
  have hy₀ : ∃ y₀ : S, χ₁ y₀ ≠ χ₂ y₀ := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨y₀, hy₀⟩ := hy₀
  have hshift : Continuous (fun x ↦ a * χ₁ (x * y₀) + b * χ₂ (x * y₀)) :=
    hcont.comp (continuous_id.mul continuous_const)
  have hd : χ₁ y₀ - χ₂ y₀ ≠ 0 := sub_ne_zero.mpr hy₀
  constructor
  · have heq : χ₁ = fun x ↦
        ((a * χ₁ (x * y₀) + b * χ₂ (x * y₀)) - χ₂ y₀ * (a * χ₁ x + b * χ₂ x)) /
          (a * (χ₁ y₀ - χ₂ y₀)) := by
      funext x
      rw [h₁.1, h₂.1]
      field_simp [ha, hd]
      ring
    rw [heq]
    exact (hshift.sub (continuous_const.mul hcont)).div_const _
  · have heq : χ₂ = fun x ↦
        ((a * χ₁ (x * y₀) + b * χ₂ (x * y₀)) - χ₁ y₀ * (a * χ₁ x + b * χ₂ x)) /
          (b * (χ₂ y₀ - χ₁ y₀)) := by
      funext x
      rw [h₁.1, h₂.1]
      have hd' : χ₂ y₀ - χ₁ y₀ ≠ 0 := sub_ne_zero.mpr hy₀.symm
      field_simp [hb, hd']
      ring
    rw [heq]
    exact (hshift.sub (continuous_const.mul hcont)).div_const _

/-- Linear independence of `\{\chi, \phi_\chi\}` when `\chi` is an exponential and `\phi_\chi`
is a non-zero solution of the special sine addition law (Ebanks 2022, Lemma 5.1(b)). -/
theorem linearIndependent_exp_specialSineAdd {χ φ : S → ℂ}
    (hχ : IsExponential χ) (hφ : IsSpecialSineAdd χ φ) (hφ_ne : φ ≠ 0) :
    LinearIndependent ℂ ![χ, φ] := by
  rw [linearIndependent_pair_pointwise_iff]
  intro a b hab
  by_cases hb : b = 0
  · subst hb
    refine ⟨?_, rfl⟩
    obtain ⟨x₀, hx₀⟩ := hχ.exists_ne_zero
    have h0 := hab x₀
    simp only [zero_mul, add_zero, mul_eq_zero] at h0
    exact h0.resolve_right hx₀
  · exfalso
    have hφ_eq : ∀ x : S, φ x = (-a / b) * χ x := by
      intro x
      have hx := hab x
      field_simp [hb]
      linear_combination hx
    obtain ⟨x₀, hx₀⟩ := hχ.exists_ne_zero
    obtain ⟨y₀, hy₀⟩ := hχ.exists_ne_zero
    have hmul := hφ x₀ y₀
    rw [hφ_eq (x₀ * y₀), hφ_eq x₀, hφ_eq y₀, hχ.1 x₀ y₀] at hmul
    have hc : -a / b = 0 := by
      have h0 : (-a / b) * χ x₀ * χ y₀ = 0 := by linear_combination -hmul
      rcases mul_eq_zero.mp h0 with h1 | h2
      · rcases mul_eq_zero.mp h1 with hc0 | hx
        · exact hc0
        · exact absurd hx hx₀
      · exact absurd h2 hy₀
    apply hφ_ne
    funext x
    simp [hφ_eq x, hc]

/-- If `\chi` is an exponential and `\phi_\chi \neq 0` is a continuous solution of the special
sine addition law on a topological semigroup `S`, then `\chi` is continuous. -/
theorem continuous_exp_of_specialSineAdd [TopologicalSpace S] [ContinuousMul S]
    {χ φ : S → ℂ} (hφ : IsSpecialSineAdd χ φ) (hφ_ne : φ ≠ 0) (hcont : Continuous φ) :
    Continuous χ := by
  have hq : ∃ q : S, φ q ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ_ne (funext h)
  obtain ⟨q, hq⟩ := hq
  have hshift : Continuous (fun x ↦ φ (x * q)) :=
    hcont.comp (continuous_id.mul continuous_const)
  have heq : χ = fun x ↦ (φ (x * q) - φ x * χ q) / φ q := by
    funext x
    rw [hφ x q]
    field_simp [hq]
    ring
  rw [heq]
  exact (hshift.sub (hcont.mul continuous_const)).div_const _

end ExponentialIndependence

end Papers.arxiv_2504_21057

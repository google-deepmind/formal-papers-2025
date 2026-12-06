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

public import Papers.arxiv_2504_21057.IntegralKannappanSineSubLemmas
public import Papers.arxiv_2504_21057.SineSubtractionLaw

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# General Solution of the Integral Kannappan–Sine Subtraction Law on Semigroups

This module formalizes Theorem 3.6 from Section 3 of Ajebbar, Elqorachi, and Jafar
(`arXiv:2504.21057v1`), determining all complex-valued solutions `f, g : S → ℂ` (and continuous
solutions on topological semigroups) of the integral Kannappan–Sine subtraction law
`\int_S f(x\sigma(y)t) \, d\mu(t) = f(x)g(y) - f(y)g(x)` on a semigroup `S` with an involutive
automorphism `\sigma : S \simeq* S` and discrete complex measure `\mu : S →₀ ℂ`.

## Main declarations

- `Papers.arxiv_2504_21057.IsIntegralKannappanSineSubClassification`: the 8-family algebraic
  classification predicate for solutions `(f, g)` of Eq. `1.7` (Theorem 3.6).
- `Papers.arxiv_2504_21057.isIntegralKannappanSineSubClassification_def`: definitional unfolding
  equivalence for `IsIntegralKannappanSineSubClassification`.
- `Papers.arxiv_2504_21057.theorem_3_6`: full logical equivalence
  `IsIntegralKannappanSineSub σ μ f g ↔ IsIntegralKannappanSineSubClassification σ μ f g`.
- `Papers.arxiv_2504_21057.theorem_3_6_continuous`: continuity of the constituent exponentials
  `\chi, \chi \circ \sigma` in families (3)–(5) and the functions `\chi, \phi_\chi` in families
  (6)–(8) when `S` is a topological semigroup and `f, g` are continuous.

## Source correspondence

- Section 3, Theorem 3.6,
  `integral_kannappan-sine.tex` (lines 296–420).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_21057

section Classification

variable {S : Type*} [Semigroup S]

/-- The 8-family classification of all solutions `f, g : S → ℂ` of the integral Kannappan–Sine
subtraction law (Theorem 3.6). -/
@[expose, nolint defsWithUnderscore]
def IsIntegralKannappanSineSubClassification (σ : S ≃* S) (μ : S →₀ ℂ) (f g : S → ℂ) : Prop :=
  f = 0 ∨
  (f ≠ 0 ∧ (∀ x y : S, discreteIntegral μ (fun t ↦ f (x * y * t)) = 0) ∧
    ∃ k : ℂ, g = fun x ↦ k * f x) ∨
  (∃ (γ b c : ℂ) (χ : S → ℂ),
    γ ≠ 0 ∧ b ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧
    IsExponential χ ∧ χ ≠ χ ∘ σ ∧
    discreteIntegral μ χ = -2 * b / (1 + c) ∧
    discreteIntegral μ (χ ∘ σ) = 2 * b / (1 - c) ∧
    f = (fun x ↦ (χ x + χ (σ x)) / (2 * γ) + c * ((χ x - χ (σ x)) / (2 * γ))) ∧
    g = (fun x ↦ b * (χ x - χ (σ x)))) ∨
  (∃ (β b c : ℂ) (χ : S → ℂ),
    β ≠ 0 ∧ b ≠ 0 ∧
    IsExponential χ ∧ χ ≠ χ ∘ σ ∧
    discreteIntegral μ χ = 1 / β ∧
    discreteIntegral μ (χ ∘ σ) = 1 / β ∧
    f = (fun x ↦ b * (χ x - χ (σ x))) ∧
    g = (fun x ↦ (χ x + χ (σ x)) / (2 * β) + c * ((χ x - χ (σ x)) / (2 * β)))) ∨
  (∃ (α δ b c : ℂ) (χ : S → ℂ),
    α ≠ 0 ∧ δ ≠ 0 ∧ b ≠ 0 ∧
    α ≠ 2 * b * δ + α * c ∧ α ≠ -(2 * b * δ + α * c) ∧
    IsExponential χ ∧ χ ≠ χ ∘ σ ∧
    discreteIntegral μ χ = 2 * b / (α * (1 + c) + 2 * b * δ) ∧
    discreteIntegral μ (χ ∘ σ) = 2 * b / (α * (c - 1) + 2 * b * δ) ∧
    f = (fun x ↦ α * ((χ x + χ (σ x)) / (2 * δ)) +
      (α * c + 2 * b * δ) * ((χ x - χ (σ x)) / (2 * δ))) ∧
    g = (fun x ↦ (χ x + χ (σ x)) / (2 * δ) + c * ((χ x - χ (σ x)) / (2 * δ)))) ∨
  (∃ (γ : ℂ) (χ φ : S → ℂ),
    γ ≠ 0 ∧ IsExponential χ ∧ IsSpecialSineAdd χ φ ∧ φ ≠ 0 ∧
    χ ∘ σ = χ ∧ φ ∘ σ = -φ ∧
    discreteIntegral μ χ ≠ 0 ∧
    discreteIntegral μ φ = (discreteIntegral μ χ) ^ 2 ∧
    f = (fun x ↦ (1 / γ) * (χ x - (1 / discreteIntegral μ χ) * φ x)) ∧
    g = φ) ∨
  (∃ (α c δ : ℂ) (χ φ : S → ℂ),
    δ ≠ 0 ∧ α * c + δ ≠ 0 ∧
    IsExponential χ ∧ IsSpecialSineAdd χ φ ∧ φ ≠ 0 ∧
    χ ∘ σ = χ ∧ φ ∘ σ = -φ ∧
    discreteIntegral μ χ = 1 / (α * c + δ) ∧
    discreteIntegral μ φ = -α / (α * c + δ) ^ 2 ∧
    f = (fun x ↦ (1 / δ) * (α * χ x + (α * c + δ) * φ x)) ∧
    g = (fun x ↦ (1 / δ) * (χ x + c * φ x))) ∨
  (∃ (c : ℂ) (χ φ : S → ℂ),
    IsExponential χ ∧ IsSpecialSineAdd χ φ ∧ φ ≠ 0 ∧
    χ ∘ σ = χ ∧ φ ∘ σ = -φ ∧
    discreteIntegral μ χ ≠ 0 ∧
    discreteIntegral μ φ = 0 ∧
    f = φ ∧
    g = (fun x ↦ discreteIntegral μ χ * (χ x + c * φ x)))

/-- Definitional unfolding equivalence for `IsIntegralKannappanSineSubClassification`. -/
theorem isIntegralKannappanSineSubClassification_def (σ : S ≃* S) (μ : S →₀ ℂ)
    (f g : S → ℂ) :
    IsIntegralKannappanSineSubClassification σ μ f g ↔
      f = 0 ∨
      (f ≠ 0 ∧ (∀ x y : S, discreteIntegral μ (fun t ↦ f (x * y * t)) = 0) ∧
        ∃ k : ℂ, g = fun x ↦ k * f x) ∨
      (∃ (γ b c : ℂ) (χ : S → ℂ),
        γ ≠ 0 ∧ b ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧
        IsExponential χ ∧ χ ≠ χ ∘ σ ∧
        discreteIntegral μ χ = -2 * b / (1 + c) ∧
        discreteIntegral μ (χ ∘ σ) = 2 * b / (1 - c) ∧
        f = (fun x ↦ (χ x + χ (σ x)) / (2 * γ) + c * ((χ x - χ (σ x)) / (2 * γ))) ∧
        g = (fun x ↦ b * (χ x - χ (σ x)))) ∨
      (∃ (β b c : ℂ) (χ : S → ℂ),
        β ≠ 0 ∧ b ≠ 0 ∧
        IsExponential χ ∧ χ ≠ χ ∘ σ ∧
        discreteIntegral μ χ = 1 / β ∧
        discreteIntegral μ (χ ∘ σ) = 1 / β ∧
        f = (fun x ↦ b * (χ x - χ (σ x))) ∧
        g = (fun x ↦ (χ x + χ (σ x)) / (2 * β) + c * ((χ x - χ (σ x)) / (2 * β)))) ∨
      (∃ (α δ b c : ℂ) (χ : S → ℂ),
        α ≠ 0 ∧ δ ≠ 0 ∧ b ≠ 0 ∧
        α ≠ 2 * b * δ + α * c ∧ α ≠ -(2 * b * δ + α * c) ∧
        IsExponential χ ∧ χ ≠ χ ∘ σ ∧
        discreteIntegral μ χ = 2 * b / (α * (1 + c) + 2 * b * δ) ∧
        discreteIntegral μ (χ ∘ σ) = 2 * b / (α * (c - 1) + 2 * b * δ) ∧
        f = (fun x ↦ α * ((χ x + χ (σ x)) / (2 * δ)) +
          (α * c + 2 * b * δ) * ((χ x - χ (σ x)) / (2 * δ))) ∧
        g = (fun x ↦ (χ x + χ (σ x)) / (2 * δ) + c * ((χ x - χ (σ x)) / (2 * δ)))) ∨
      (∃ (γ : ℂ) (χ φ : S → ℂ),
        γ ≠ 0 ∧ IsExponential χ ∧ IsSpecialSineAdd χ φ ∧ φ ≠ 0 ∧
        χ ∘ σ = χ ∧ φ ∘ σ = -φ ∧
        discreteIntegral μ χ ≠ 0 ∧
        discreteIntegral μ φ = (discreteIntegral μ χ) ^ 2 ∧
        f = (fun x ↦ (1 / γ) * (χ x - (1 / discreteIntegral μ χ) * φ x)) ∧
        g = φ) ∨
      (∃ (α c δ : ℂ) (χ φ : S → ℂ),
        δ ≠ 0 ∧ α * c + δ ≠ 0 ∧
        IsExponential χ ∧ IsSpecialSineAdd χ φ ∧ φ ≠ 0 ∧
        χ ∘ σ = χ ∧ φ ∘ σ = -φ ∧
        discreteIntegral μ χ = 1 / (α * c + δ) ∧
        discreteIntegral μ φ = -α / (α * c + δ) ^ 2 ∧
        f = (fun x ↦ (1 / δ) * (α * χ x + (α * c + δ) * φ x)) ∧
        g = (fun x ↦ (1 / δ) * (χ x + c * φ x))) ∨
      (∃ (c : ℂ) (χ φ : S → ℂ),
        IsExponential χ ∧ IsSpecialSineAdd χ φ ∧ φ ≠ 0 ∧
        χ ∘ σ = χ ∧ φ ∘ σ = -φ ∧
        discreteIntegral μ χ ≠ 0 ∧
        discreteIntegral μ φ = 0 ∧
        f = φ ∧
        g = (fun x ↦ discreteIntegral μ χ * (χ x + c * φ x))) :=
  Iff.rfl

omit [Semigroup S] in
private theorem eq_zero_of_mul_sub_mul_eq_zero {χ φ : S → ℂ}
    (hind : LinearIndependent ℂ ![χ, φ]) (a : ℂ)
    (h : ∀ x y : S, a * (φ x * χ y - χ x * φ y) = 0) : a = 0 := by
  by_contra ha
  obtain ⟨x₀, hx₀⟩ := linearIndependent_exists_left_ne_zero hind
  have hφ_dep : φ = (φ x₀ / χ x₀) • χ := funext fun y ↦ by
    have h0 := (mul_eq_zero.mp (h x₀ y)).resolve_left ha
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hx₀]
    linear_combination -h0
  exact not_linearIndependent_pair_iff.mpr (Or.inr ⟨φ x₀ / χ x₀, hφ_dep⟩) hind

private theorem discreteIntegral_exp_mul_sigma_mul {σ : S ≃* S} (μ : S →₀ ℂ)
    {χ : S → ℂ} (hχ : IsExponential χ) (x y : S) :
    discreteIntegral μ (fun t ↦ χ (x * σ y * t)) = χ x * χ (σ y) * discreteIntegral μ χ := by
  have heq : (fun t ↦ χ (x * σ y * t)) = fun t ↦ (χ x * χ (σ y)) * χ t := by
    funext t
    rw [hχ.1, hχ.1]
  rw [heq, discreteIntegral_const_mul]

private theorem discreteIntegral_exp_sigma_mul_sigma_mul {σ : S ≃* S}
    (hσ : Function.Involutive σ) (μ : S →₀ ℂ) {χ : S → ℂ} (hχ : IsExponential χ) (x y : S) :
    discreteIntegral μ (fun t ↦ χ (σ (x * σ y * t))) =
      χ (σ x) * χ y * discreteIntegral μ (χ ∘ σ) := by
  have heq : (fun t ↦ χ (σ (x * σ y * t))) = fun t ↦ (χ (σ x) * χ y) * (χ ∘ σ) t := by
    funext t
    simp only [Function.comp_apply, map_mul, hσ y]
    rw [hχ.1, hχ.1]
  rw [heq, discreteIntegral_const_mul]

private theorem discreteIntegral_specialSineAdd_mul_sigma_mul {σ : S ≃* S} (μ : S →₀ ℂ)
    {χ φ : S → ℂ} (hχ : IsExponential χ) (hφ : IsSpecialSineAdd χ φ)
    (hχ_inv : χ ∘ σ = χ) (hφ_inv : φ ∘ σ = -φ) (x y : S) :
    discreteIntegral μ (fun t ↦ φ (x * σ y * t)) =
      (φ x * χ y - χ x * φ y) * discreteIntegral μ χ + χ x * χ y * discreteIntegral μ φ := by
  have hχσy : χ (σ y) = χ y := congr_fun hχ_inv y
  have hφσy : φ (σ y) = -φ y := congr_fun hφ_inv y
  have heq : (fun t ↦ φ (x * σ y * t)) =
      fun t ↦ (φ x * χ y - χ x * φ y) * χ t + (χ x * χ y) * φ t := by
    funext t
    rw [hφ (x * σ y) t, hφ x (σ y), hχ.1 x (σ y), hχσy, hφσy]
    ring
  rw [heq, discreteIntegral_add_fun, discreteIntegral_const_mul, discreteIntegral_const_mul]

private theorem isIntegralKannappanSineSub_of_exp_pair {σ : S ≃* S}
    (hσ : Function.Involutive σ) (μ : S →₀ ℂ) {χ : S → ℂ} (hχ : IsExponential χ)
    {A B C D : ℂ}
    (h1 : A * discreteIntegral μ χ = A * D - B * C)
    (h2 : B * discreteIntegral μ (χ ∘ σ) = B * C - A * D) :
    IsIntegralKannappanSineSub σ μ
      (fun x ↦ A * χ x + B * (χ ∘ σ) x) (fun x ↦ C * χ x + D * (χ ∘ σ) x) := by
  intro x y
  simp only [Function.comp_apply]
  rw [discreteIntegral_add_fun, discreteIntegral_const_mul, discreteIntegral_const_mul,
    discreteIntegral_exp_mul_sigma_mul μ hχ, discreteIntegral_exp_sigma_mul_sigma_mul hσ μ hχ]
  have heq : A * (χ x * χ (σ y) * discreteIntegral μ χ) +
      B * (χ (σ x) * χ y * discreteIntegral μ (χ ∘ σ)) =
      (A * discreteIntegral μ χ) * (χ x * χ (σ y)) +
        (B * discreteIntegral μ (χ ∘ σ)) * (χ (σ x) * χ y) := by ring
  rw [heq, h1, h2]
  ring

private theorem isIntegralKannappanSineSub_of_exp_specialSineAdd {σ : S ≃* S} (μ : S →₀ ℂ)
    {χ φ : S → ℂ} (hχ : IsExponential χ) (hφ : IsSpecialSineAdd χ φ)
    (hχ_inv : χ ∘ σ = χ) (hφ_inv : φ ∘ σ = -φ)
    {A B C D : ℂ}
    (h1 : A * discreteIntegral μ χ + B * discreteIntegral μ φ = 0)
    (h2 : B * discreteIntegral μ χ = B * C - A * D) :
    IsIntegralKannappanSineSub σ μ
      (fun x ↦ A * χ x + B * φ x) (fun x ↦ C * χ x + D * φ x) := by
  intro x y
  have hχσy : χ (σ y) = χ y := congr_fun hχ_inv y
  rw [discreteIntegral_add_fun, discreteIntegral_const_mul, discreteIntegral_const_mul,
    discreteIntegral_exp_mul_sigma_mul μ hχ,
    discreteIntegral_specialSineAdd_mul_sigma_mul μ hχ hφ hχ_inv hφ_inv, hχσy]
  have heq : A * (χ x * χ y * discreteIntegral μ χ) +
      B * ((φ x * χ y - χ x * φ y) * discreteIntegral μ χ + χ x * χ y * discreteIntegral μ φ) =
      (A * discreteIntegral μ χ + B * discreteIntegral μ φ) * (χ x * χ y) +
        (B * discreteIntegral μ χ) * (φ x * χ y - χ x * φ y) := by ring
  rw [heq, h1, h2]
  ring

private theorem forward_case_one_a {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ}
    {f g : S → ℂ} (hfg : IsIntegralKannappanSineSub σ μ f g)
    {γ b c : ℂ} {χ : S → ℂ} (hγ : γ ≠ 0) (hb : b ≠ 0)
    (hχ : IsExponential χ) (hχ_inv : χ ∘ σ ≠ χ)
    (hg_eq : g = fun x ↦ b * (χ x - χ (σ x)))
    (hγf_eq : (fun x ↦ γ * f x) =
      fun x ↦ (χ x + χ (σ x)) / 2 + c * ((χ x - χ (σ x)) / 2)) :
    IsIntegralKannappanSineSubClassification σ μ f g := by
  have hf_eq : f = fun x ↦ (χ x + χ (σ x)) / (2 * γ) + c * ((χ x - χ (σ x)) / (2 * γ)) := by
    funext x
    have hx := congr_fun hγf_eq x
    field_simp [hγ] at hx ⊢
    linear_combination hx
  have hrel : ∀ x y : S,
      ((1 + c) * discreteIntegral μ χ + 2 * b) * χ (x * y) +
        ((1 - c) * discreteIntegral μ (χ ∘ σ) - 2 * b) * (χ ∘ σ) (x * y) = 0 := by
    intro x y
    have h := hfg x (σ y)
    rw [hσ y] at h
    have hlhs :
        discreteIntegral μ (fun t ↦ f (x * y * t)) =
          ((1 + c) / (2 * γ) * χ x * χ y) * discreteIntegral μ χ +
            ((1 - c) / (2 * γ) * χ (σ x) * χ (σ y)) * discreteIntegral μ (χ ∘ σ) := by
      have heq : (fun t ↦ f (x * y * t)) =
          fun t ↦ ((1 + c) / (2 * γ) * χ x * χ y) * χ t +
            ((1 - c) / (2 * γ) * χ (σ x) * χ (σ y)) * (χ ∘ σ) t := by
        funext t
        rw [hf_eq]
        simp only [Function.comp_apply, map_mul]
        rw [hχ.1, hχ.1, hχ.1, hχ.1]
        field_simp [hγ]
        ring
      rw [heq, discreteIntegral_add_fun, discreteIntegral_const_mul, discreteIntegral_const_mul]
    have hrhs : f x * g (σ y) - f (σ y) * g x =
        (-b / γ) * (χ x * χ y) + (b / γ) * (χ (σ x) * χ (σ y)) := by
      rw [hf_eq, hg_eq]
      dsimp
      rw [hσ y]
      field_simp [hγ]
      ring
    rw [hlhs, hrhs] at h
    simp only [Function.comp_apply, map_mul]
    rw [hχ.1, hχ.1]
    field_simp [hγ] at h
    linear_combination h
  obtain ⟨hc1_eq, hc2_eq⟩ :=
    linearIndependent_exponentials hχ (hχ.comp_mulEquiv σ) hχ_inv.symm hrel
  have h1c : (1 + c : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hc1_eq
    exact hb ((mul_eq_zero.mp hc1_eq).resolve_left (by norm_num))
  have h1mc : (1 - c : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_sub, neg_eq_zero] at hc2_eq
    exact hb ((mul_eq_zero.mp hc2_eq).resolve_left (by norm_num))
  have hc_ne1 : c ≠ 1 := fun h ↦ h1mc (by rw [h]; ring)
  have hc_nem1 : c ≠ -1 := fun h ↦ h1c (by rw [h]; ring)
  have hIχ : discreteIntegral μ χ = -2 * b / (1 + c) := by
    field_simp [h1c]; linear_combination hc1_eq
  have hIχσ : discreteIntegral μ (χ ∘ σ) = 2 * b / (1 - c) := by
    field_simp [h1mc]; linear_combination hc2_eq
  exact Or.inr <| Or.inr <| Or.inl
    ⟨γ, b, c, χ, hγ, hb, hc_ne1, hc_nem1, hχ, hχ_inv.symm, hIχ, hIχσ, hf_eq, hg_eq⟩

private theorem forward_case_one_b {σ : S ≃* S} {μ : S →₀ ℂ}
    {f g : S → ℂ} (hfg : IsIntegralKannappanSineSub σ μ f g)
    (hf_int : discreteIntegral μ f = 0) (hg_int : discreteIntegral μ g ≠ 0)
    {γ c : ℂ} {χ φ : S → ℂ} (hγ : γ ≠ 0)
    (hχ : IsExponential χ) (hφ : IsSpecialSineAdd χ φ) (hφ_ne : φ ≠ 0)
    (hχ_inv : χ ∘ σ = χ) (hφ_inv : φ ∘ σ = -φ)
    (hg_eq : g = φ)
    (hγf_eq : (fun x ↦ γ * f x) = fun x ↦ χ x + c * φ x) :
    IsIntegralKannappanSineSubClassification σ μ f g := by
  have hf_eq : f = fun x ↦ (1 / γ) * (χ x + c * φ x) := by
    funext x
    have hx := congr_fun hγf_eq x
    field_simp [hγ]
    linear_combination hx
  have hIφ_ne : discreteIntegral μ φ ≠ 0 := by rwa [← hg_eq]
  have hIχ_rel : discreteIntegral μ χ = -c * discreteIntegral μ φ := by
    have h0 : discreteIntegral μ (fun x ↦ (1 / γ) * (χ x + c * φ x)) = 0 := by
      rw [← hf_eq, hf_int]
    rw [discreteIntegral_const_mul, discreteIntegral_add_fun, discreteIntegral_const_mul] at h0
    have h1 := (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero hγ)
    linear_combination h1
  have hsub : ∀ x y : S,
      (1 - c ^ 2 * discreteIntegral μ φ) * (φ x * χ y - χ x * φ y) = 0 := by
    intro x y
    have h := hfg x y
    have hχσy : χ (σ y) = χ y := congr_fun hχ_inv y
    have hlhs :
        discreteIntegral μ (fun t ↦ f (x * σ y * t)) =
          (1 / γ) * (χ x * χ y * discreteIntegral μ χ +
            c * ((φ x * χ y - χ x * φ y) * discreteIntegral μ χ +
              χ x * χ y * discreteIntegral μ φ)) := by
      have heq : (fun t ↦ f (x * σ y * t)) =
          fun t ↦ (1 / γ) * χ (x * σ y * t) + (c / γ) * φ (x * σ y * t) := by
        funext t
        rw [hf_eq]
        ring
      rw [heq, discreteIntegral_add_fun, discreteIntegral_const_mul, discreteIntegral_const_mul,
        discreteIntegral_exp_mul_sigma_mul μ hχ,
        discreteIntegral_specialSineAdd_mul_sigma_mul μ hχ hφ hχ_inv hφ_inv, hχσy]
      field_simp [hγ]
    have hrhs : f x * g y - f y * g x = (1 / γ) * (χ x * φ y - φ x * χ y) := by
      rw [hf_eq, hg_eq]
      field_simp [hγ]
      ring
    rw [hlhs, hrhs, hIχ_rel] at h
    field_simp [hγ] at h
    linear_combination h
  have hc2φ : c ^ 2 * discreteIntegral μ φ = 1 := by
    have h0 := eq_zero_of_mul_sub_mul_eq_zero
      (linearIndependent_exp_specialSineAdd hχ hφ hφ_ne)
      (1 - c ^ 2 * discreteIntegral μ φ) hsub
    linear_combination -h0
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_pow (by norm_num), zero_mul] at hc2φ
    exact zero_ne_one hc2φ
  have hIχ_ne : discreteIntegral μ χ ≠ 0 := by
    rw [hIχ_rel]
    exact mul_ne_zero (neg_ne_zero.mpr hc_ne) hIφ_ne
  have hc_val : c = -1 / discreteIntegral μ χ := by
    have hmul : c * discreteIntegral μ χ = -1 := by
      rw [hIχ_rel]
      linear_combination -hc2φ
    field_simp [hIχ_ne]
    linear_combination hmul
  have hIφ_sq : discreteIntegral μ φ = (discreteIntegral μ χ) ^ 2 := by
    rw [hIχ_rel]
    linear_combination -discreteIntegral μ φ * hc2φ
  have hf_eq' : f = fun x ↦ (1 / γ) * (χ x - (1 / discreteIntegral μ χ) * φ x) := by
    funext x
    rw [hf_eq, hc_val]
    ring
  exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
    ⟨γ, χ, φ, hγ, hχ, hφ, hφ_ne, hχ_inv, hφ_inv, hIχ_ne, hIφ_sq, hf_eq', hg_eq⟩

private theorem forward_case_two_one_a {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ}
    {f g : S → ℂ} (hfg : IsIntegralKannappanSineSub σ μ f g)
    {β b c : ℂ} {χ : S → ℂ} (hβ : β ≠ 0) (hb : b ≠ 0)
    (hχ : IsExponential χ) (hχ_inv : χ ∘ σ ≠ χ)
    (hf_eq : f = fun x ↦ b * (χ x - χ (σ x)))
    (hβg_eq : (fun x ↦ β * g x) =
      fun x ↦ (χ x + χ (σ x)) / 2 + c * ((χ x - χ (σ x)) / 2)) :
    IsIntegralKannappanSineSubClassification σ μ f g := by
  have hg_eq : g = fun x ↦ (χ x + χ (σ x)) / (2 * β) + c * ((χ x - χ (σ x)) / (2 * β)) := by
    funext x
    have hx := congr_fun hβg_eq x
    field_simp [hβ] at hx ⊢
    linear_combination hx
  have hrel : ∀ x y : S,
      (b * discreteIntegral μ χ - b / β) * χ (x * y) +
        (-b * discreteIntegral μ (χ ∘ σ) + b / β) * (χ ∘ σ) (x * y) = 0 := by
    intro x y
    have h := hfg x (σ y)
    rw [hσ y] at h
    have hlhs :
        discreteIntegral μ (fun t ↦ f (x * y * t)) =
          (b * χ x * χ y) * discreteIntegral μ χ -
            (b * χ (σ x) * χ (σ y)) * discreteIntegral μ (χ ∘ σ) := by
      have heq : (fun t ↦ f (x * y * t)) =
          fun t ↦ (b * χ x * χ y) * χ t + (-b * χ (σ x) * χ (σ y)) * (χ ∘ σ) t := by
        funext t
        rw [hf_eq]
        simp only [Function.comp_apply, map_mul]
        rw [hχ.1, hχ.1, hχ.1, hχ.1]
        ring
      rw [heq, discreteIntegral_add_fun, discreteIntegral_const_mul, discreteIntegral_const_mul]
      ring
    have hrhs : f x * g (σ y) - f (σ y) * g x =
        (b / β) * (χ x * χ y) - (b / β) * (χ (σ x) * χ (σ y)) := by
      rw [hf_eq, hg_eq]
      dsimp
      rw [hσ y]
      field_simp [hβ]
      ring
    rw [hlhs, hrhs] at h
    simp only [Function.comp_apply, map_mul]
    rw [hχ.1, hχ.1]
    linear_combination h
  obtain ⟨hc1_eq, hc2_eq⟩ :=
    linearIndependent_exponentials hχ (hχ.comp_mulEquiv σ) hχ_inv.symm hrel
  have hIχ : discreteIntegral μ χ = 1 / β := by
    have h0 : b * (discreteIntegral μ χ - 1 / β) = 0 := by linear_combination hc1_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hb)
  have hIχσ : discreteIntegral μ (χ ∘ σ) = 1 / β := by
    have h0 : b * (discreteIntegral μ (χ ∘ σ) - 1 / β) = 0 := by linear_combination -hc2_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hb)
  exact Or.inr <| Or.inr <| Or.inr <| Or.inl
    ⟨β, b, c, χ, hβ, hb, hχ, hχ_inv.symm, hIχ, hIχσ, hf_eq, hg_eq⟩

private theorem forward_case_two_one_b {σ : S ≃* S} {μ : S →₀ ℂ}
    {f g : S → ℂ} (hfg : IsIntegralKannappanSineSub σ μ f g)
    (hf_int : discreteIntegral μ f = 0)
    {β c : ℂ} {χ φ : S → ℂ} (hβ : β ≠ 0)
    (hχ : IsExponential χ) (hφ : IsSpecialSineAdd χ φ) (hφ_ne : φ ≠ 0)
    (hχ_inv : χ ∘ σ = χ) (hφ_inv : φ ∘ σ = -φ)
    (hf_eq : f = φ)
    (hβg_eq : (fun x ↦ β * g x) = fun x ↦ χ x + c * φ x) :
    IsIntegralKannappanSineSubClassification σ μ f g := by
  have hIφ : discreteIntegral μ φ = 0 := by rwa [← hf_eq]
  have hsub : ∀ x y : S,
      (discreteIntegral μ χ - 1 / β) * (φ x * χ y - χ x * φ y) = 0 := by
    intro x y
    have h := hfg x y
    rw [hf_eq] at h
    rw [discreteIntegral_specialSineAdd_mul_sigma_mul μ hχ hφ hχ_inv hφ_inv, hIφ] at h
    have hrhs : φ x * g y - φ y * g x = (1 / β) * (φ x * χ y - χ x * φ y) := by
      have hy := congr_fun hβg_eq y
      have hx := congr_fun hβg_eq x
      field_simp [hβ]
      linear_combination φ x * hy - φ y * hx
    rw [hrhs] at h
    linear_combination h
  have hIχ : discreteIntegral μ χ = 1 / β :=
    sub_eq_zero.mp (eq_zero_of_mul_sub_mul_eq_zero
      (linearIndependent_exp_specialSineAdd hχ hφ hφ_ne)
      (discreteIntegral μ χ - 1 / β) hsub)
  have hg_eq : g = fun x ↦ discreteIntegral μ χ * (χ x + c * φ x) := by
    funext x
    have hx := congr_fun hβg_eq x
    rw [hIχ]
    field_simp [hβ]
    linear_combination hx
  exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
    ⟨c, χ, φ, hχ, hφ, hφ_ne, hχ_inv, hφ_inv,
      by rw [hIχ]; exact one_div_ne_zero hβ, hIφ, hf_eq, hg_eq⟩

private theorem forward_case_two_two_a {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ}
    {f g : S → ℂ} (hfg : IsIntegralKannappanSineSub σ μ f g)
    {α δ b c : ℂ} {χ : S → ℂ} (hα : α ≠ 0) (hδ : δ ≠ 0) (hb : b ≠ 0)
    (hχ : IsExponential χ) (hχ_inv : χ ∘ σ ≠ χ)
    (hF_eq : (fun x ↦ f x - α * g x) = fun x ↦ b * (χ x - χ (σ x)))
    (hδg_eq : (fun x ↦ δ * g x) =
      fun x ↦ (χ x + χ (σ x)) / 2 + c * ((χ x - χ (σ x)) / 2)) :
    IsIntegralKannappanSineSubClassification σ μ f g := by
  have hg_eq : g = fun x ↦ (χ x + χ (σ x)) / (2 * δ) + c * ((χ x - χ (σ x)) / (2 * δ)) := by
    funext x
    have hx := congr_fun hδg_eq x
    field_simp [hδ] at hx ⊢
    linear_combination hx
  have hf_eq : f = fun x ↦
      α * ((χ x + χ (σ x)) / (2 * δ)) + (α * c + 2 * b * δ) * ((χ x - χ (σ x)) / (2 * δ)) := by
    funext x
    have hxF := congr_fun hF_eq x
    rw [hg_eq] at hxF
    field_simp [hδ] at hxF ⊢
    linear_combination hxF
  have hrel : ∀ x y : S,
      ((α * (1 + c) + 2 * b * δ) * discreteIntegral μ χ - 2 * b) * χ (x * y) +
        (-(α * (c - 1) + 2 * b * δ) * discreteIntegral μ (χ ∘ σ) + 2 * b) *
          (χ ∘ σ) (x * y) = 0 := by
    intro x y
    have h := hfg x (σ y)
    rw [hσ y] at h
    have hlhs :
        discreteIntegral μ (fun t ↦ f (x * y * t)) =
          ((α * (1 + c) + 2 * b * δ) / (2 * δ) * χ x * χ y) * discreteIntegral μ χ +
            (-(α * (c - 1) + 2 * b * δ) / (2 * δ) * χ (σ x) * χ (σ y)) *
              discreteIntegral μ (χ ∘ σ) := by
      have heq : (fun t ↦ f (x * y * t)) =
          fun t ↦ ((α * (1 + c) + 2 * b * δ) / (2 * δ) * χ x * χ y) * χ t +
            (-(α * (c - 1) + 2 * b * δ) / (2 * δ) * χ (σ x) * χ (σ y)) * (χ ∘ σ) t := by
        funext t; rw [hf_eq]
        simp only [Function.comp_apply, map_mul]
        rw [hχ.1, hχ.1, hχ.1, hχ.1]
        field_simp [hδ]
        ring
      rw [heq, discreteIntegral_add_fun, discreteIntegral_const_mul, discreteIntegral_const_mul]
    have hrhs : f x * g (σ y) - f (σ y) * g x =
        (b / δ) * (χ x * χ y) - (b / δ) * (χ (σ x) * χ (σ y)) := by
      rw [hf_eq, hg_eq]
      dsimp
      rw [hσ y]
      field_simp [hδ]
      ring
    rw [hlhs, hrhs] at h
    simp only [Function.comp_apply, map_mul]
    rw [hχ.1, hχ.1]
    field_simp [hδ] at h
    linear_combination h
  obtain ⟨hc1_eq, hc2_eq⟩ :=
    linearIndependent_exponentials hχ (hχ.comp_mulEquiv σ) hχ_inv.symm hrel
  have hd1 : α * (1 + c) + 2 * b * δ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_sub, neg_eq_zero] at hc1_eq
    exact hb ((mul_eq_zero.mp hc1_eq).resolve_left (by norm_num))
  have hd2 : α * (c - 1) + 2 * b * δ ≠ 0 := by
    intro h0
    rw [h0, neg_zero, zero_mul, zero_add] at hc2_eq
    exact hb ((mul_eq_zero.mp hc2_eq).resolve_left (by norm_num))
  have hne1 : α ≠ 2 * b * δ + α * c := fun h ↦ hd2 (by linear_combination -h)
  have hne2 : α ≠ -(2 * b * δ + α * c) := fun h ↦ hd1 (by linear_combination h)
  have hIχ : discreteIntegral μ χ = 2 * b / (α * (1 + c) + 2 * b * δ) := by
    field_simp [hd1]; linear_combination hc1_eq
  have hIχσ : discreteIntegral μ (χ ∘ σ) = 2 * b / (α * (c - 1) + 2 * b * δ) := by
    field_simp [hd2]; linear_combination -hc2_eq
  exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
    ⟨α, δ, b, c, χ, hα, hδ, hb, hne1, hne2, hχ, hχ_inv.symm, hIχ, hIχσ, hf_eq, hg_eq⟩

private theorem forward_case_two_two_b {σ : S ≃* S} {μ : S →₀ ℂ}
    {f g : S → ℂ} (hfg : IsIntegralKannappanSineSub σ μ f g)
    (hf_int : discreteIntegral μ f = 0)
    {α c δ : ℂ} {χ φ : S → ℂ} (hδ : δ ≠ 0)
    (hχ : IsExponential χ) (hφ : IsSpecialSineAdd χ φ) (hφ_ne : φ ≠ 0)
    (hχ_inv : χ ∘ σ = χ) (hφ_inv : φ ∘ σ = -φ)
    (hF_eq : (fun x ↦ f x - α * g x) = φ)
    (hδg_eq : (fun x ↦ δ * g x) = fun x ↦ χ x + c * φ x) :
    IsIntegralKannappanSineSubClassification σ μ f g := by
  have hg_eq : g = fun x ↦ (1 / δ) * (χ x + c * φ x) := by
    funext x
    have hx := congr_fun hδg_eq x
    field_simp [hδ]
    linear_combination hx
  have hf_eq : f = fun x ↦ (1 / δ) * (α * χ x + (α * c + δ) * φ x) := by
    funext x
    have hxF := congr_fun hF_eq x
    rw [hg_eq] at hxF
    field_simp [hδ] at hxF ⊢
    linear_combination hxF
  have hint_rel : α * discreteIntegral μ χ + (α * c + δ) * discreteIntegral μ φ = 0 := by
    have h0 : discreteIntegral μ (fun x ↦ (1 / δ) * (α * χ x + (α * c + δ) * φ x)) = 0 := by
      rw [← hf_eq, hf_int]
    rw [discreteIntegral_const_mul, discreteIntegral_add_fun, discreteIntegral_const_mul,
      discreteIntegral_const_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero hδ)
  have hsub : ∀ x y : S,
      ((α * c + δ) * discreteIntegral μ χ - 1) * (φ x * χ y - χ x * φ y) = 0 := by
    intro x y
    have h := hfg x y
    have hχσy : χ (σ y) = χ y := congr_fun hχ_inv y
    have hlhs :
        discreteIntegral μ (fun t ↦ f (x * σ y * t)) =
          ((α * c + δ) * discreteIntegral μ χ / δ) * (φ x * χ y - χ x * φ y) := by
      have heq : (fun t ↦ f (x * σ y * t)) =
          fun t ↦ (α / δ) * χ (x * σ y * t) + ((α * c + δ) / δ) * φ (x * σ y * t) := by
        funext t
        rw [hf_eq]
        field_simp [hδ]
      rw [heq, discreteIntegral_add_fun, discreteIntegral_const_mul, discreteIntegral_const_mul,
        discreteIntegral_exp_mul_sigma_mul μ hχ,
        discreteIntegral_specialSineAdd_mul_sigma_mul μ hχ hφ hχ_inv hφ_inv, hχσy]
      have h0 : (α * discreteIntegral μ χ + (α * c + δ) * discreteIntegral μ φ) *
          (χ x * χ y) = 0 := by rw [hint_rel, zero_mul]
      field_simp [hδ]
      linear_combination h0
    have hrhs : f x * g y - f y * g x = (1 / δ) * (φ x * χ y - χ x * φ y) := by
      rw [hf_eq, hg_eq]
      field_simp [hδ]
      ring
    rw [hlhs, hrhs] at h
    field_simp [hδ] at h
    linear_combination h
  have hprod1 : (α * c + δ) * discreteIntegral μ χ = 1 :=
    sub_eq_zero.mp (eq_zero_of_mul_sub_mul_eq_zero
      (linearIndependent_exp_specialSineAdd hχ hφ hφ_ne)
      ((α * c + δ) * discreteIntegral μ χ - 1) hsub)
  have hD : α * c + δ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod1
    exact zero_ne_one hprod1
  have hIχ : discreteIntegral μ χ = 1 / (α * c + δ) := by
    field_simp [hD]; linear_combination hprod1
  have hIφ : discreteIntegral μ φ = -α / (α * c + δ) ^ 2 := by
    have h0 := hint_rel
    rw [hIχ] at h0
    field_simp [hD] at h0 ⊢
    linear_combination h0
  exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
    ⟨α, c, δ, χ, φ, hδ, hD, hχ, hφ, hφ_ne, hχ_inv, hφ_inv, hIχ, hIφ, hf_eq, hg_eq⟩

/-- Theorem 3.6: Complete classification of all complex-valued solutions
`f, g : S → ℂ` of the integral Kannappan–Sine subtraction law on a semigroup `S` with an
involutive automorphism `\sigma`. -/
theorem theorem_3_6 {σ : S ≃* S} (hσ : Function.Involutive σ) (μ : S →₀ ℂ) (f g : S → ℂ) :
    IsIntegralKannappanSineSub σ μ f g ↔ IsIntegralKannappanSineSubClassification σ μ f g := by
  constructor
  · intro hfg
    by_cases hf0 : f = 0
    · exact Or.inl hf0
    · by_cases hind : LinearIndependent ℂ ![f, g]
      · have hf_int := lemma_3_3 hσ hfg hind
        obtain ⟨hg_int, hnot_both⟩ := lemma_3_5 hσ hfg hind
        set Ig : ℂ := discreteIntegral μ g
        set Igg : ℂ := discreteIntegral μ (fun s ↦ discreteIntegral μ (fun k ↦ g (σ s * k)))
        set Iff : ℂ := discreteIntegral μ (fun s ↦ discreteIntegral μ (fun k ↦ f (σ s * k)))
        by_cases hIgg : Igg = 0
        · have hIff : Iff ≠ 0 := hnot_both hIgg
          set γ : ℂ := Ig / Iff
          have hγ : γ ≠ 0 := div_ne_zero hg_int hIff
          have hsub : IsSineSub σ g (fun x ↦ γ * f x) := fun x y ↦ by
            have h := lemma_3_4 hσ hfg hind x y
            dsimp [Igg, Ig, Iff] at hIgg h
            rw [hIgg, mul_zero] at h
            dsimp [γ]
            field_simp [hIff]
            linear_combination -h
          have hind' : LinearIndependent ℂ ![g, fun x ↦ γ * f x] := by
            have heq : (fun x ↦ γ * f x) = γ • f := funext fun _ ↦ rfl
            rw [heq]
            exact linearIndependent_pair_smul_right hγ (linearIndependent_pair_swap hind)
          rcases isSineSub_classification hσ hsub hind' with
            ⟨b, c, χ, hb, hχ, hχ_inv, hg_eq, hγf_eq⟩ |
            ⟨c, χ, φ, hχ, hφ, hφ_ne, hχ_inv, hφ_inv, hg_eq, hγf_eq⟩
          · exact forward_case_one_a hσ hfg hγ hb hχ hχ_inv hg_eq hγf_eq
          · exact forward_case_one_b hfg hf_int hg_int hγ hχ hφ hφ_ne hχ_inv hφ_inv hg_eq hγf_eq
        · set δ : ℂ := Ig / Igg
          have hδ : δ ≠ 0 := div_ne_zero hg_int hIgg
          by_cases hIff : Iff = 0
          · have hsub : IsSineSub σ f (fun x ↦ δ * g x) := fun x y ↦ by
              have h := lemma_3_4 hσ hfg hind x y
              dsimp [Igg, Ig, Iff] at hIff h
              rw [hIff, mul_zero, add_zero] at h
              dsimp [δ]
              field_simp [hIgg]
              linear_combination h
            have hind' : LinearIndependent ℂ ![f, fun x ↦ δ * g x] := by
              have heq : (fun x ↦ δ * g x) = δ • g := funext fun _ ↦ rfl
              rw [heq]
              exact linearIndependent_pair_smul_right hδ hind
            rcases isSineSub_classification hσ hsub hind' with
              ⟨b, c, χ, hb, hχ, hχ_inv, hf_eq, hδg_eq⟩ |
              ⟨c, χ, φ, hχ, hφ, hφ_ne, hχ_inv, hφ_inv, hf_eq, hδg_eq⟩
            · exact forward_case_two_one_a hσ hfg hδ hb hχ hχ_inv hf_eq hδg_eq
            · exact forward_case_two_one_b hfg hf_int hδ hχ hφ hφ_ne hχ_inv hφ_inv hf_eq hδg_eq
          · set α : ℂ := Iff / Igg
            have hα : α ≠ 0 := div_ne_zero hIff hIgg
            have hsub : IsSineSub σ (fun x ↦ f x - α * g x) (fun x ↦ δ * g x) := fun x y ↦ by
              have h := lemma_3_4 hσ hfg hind x y
              change f (x * σ y) * Igg = (f x * g y - f y * g x) * Ig + g (x * σ y) * Iff at h
              dsimp [α, δ]
              field_simp [hIgg]
              linear_combination Igg * h
            have hind' : LinearIndependent ℂ ![fun x ↦ f x - α * g x, fun x ↦ δ * g x] := by
              have heq1 : (fun x ↦ f x - α * g x) = f - α • g := funext fun _ ↦ rfl
              have heq2 : (fun x ↦ δ * g x) = δ • g := funext fun _ ↦ rfl
              rw [heq1, heq2]
              exact linearIndependent_pair_smul_right hδ (linearIndependent_pair_sub_left α hind)
            rcases isSineSub_classification hσ hsub hind' with
              ⟨b, c, χ, hb, hχ, hχ_inv, hF_eq, hδg_eq⟩ |
              ⟨c, χ, φ, hχ, hφ, hφ_ne, hχ_inv, hφ_inv, hF_eq, hδg_eq⟩
            · exact forward_case_two_two_a hσ hfg hα hδ hb hχ hχ_inv hF_eq hδg_eq
            · exact forward_case_two_two_b hfg hf_int hδ hχ hφ hφ_ne hχ_inv hφ_inv hF_eq hδg_eq
      · obtain ⟨k, rfl⟩ := (not_linearIndependent_pair_iff.mp hind).resolve_left hf0
        refine Or.inr <| Or.inl ⟨hf0, fun x y ↦ ?_, k, rfl⟩
        have h := hfg x (σ y)
        rw [hσ y] at h
        simp only [Pi.smul_apply, smul_eq_mul] at h
        linear_combination h
  · rintro (rfl | ⟨_, hvan, k, rfl⟩ |
      ⟨γ, b, c, χ, hγ, _, hc1, hcm1, hχ, _, hIχ, hIχσ, rfl, rfl⟩ |
      ⟨β, b, c, χ, hβ, _, hχ, _, hIχ, hIχσ, rfl, rfl⟩ |
      ⟨α, δ, b, c, χ, _, hδ, _, hne1, hne2, hχ, _, hIχ, hIχσ, rfl, rfl⟩ |
      ⟨γ, χ, φ, hγ, hχ, hφ, _, hχ_inv, hφ_inv, hIχ_ne, hIφ, rfl, rfl⟩ |
      ⟨α, c, δ, χ, φ, hδ, hD, hχ, hφ, _, hχ_inv, hφ_inv, hIχ, hIφ, rfl, rfl⟩ |
      ⟨c, χ, φ, hχ, hφ, _, hχ_inv, hφ_inv, _, hIφ, rfl, rfl⟩)
    · intro x y; simp
    · intro x y; rw [hvan x (σ y)]; ring
    · have h1c : (1 + c : ℂ) ≠ 0 := by intro h; apply hcm1; linear_combination h
      have h1mc : (1 - c : ℂ) ≠ 0 := sub_ne_zero.mpr hc1.symm
      convert isIntegralKannappanSineSub_of_exp_pair hσ μ hχ
        (A := (1 + c) / (2 * γ)) (B := (1 - c) / (2 * γ)) (C := b) (D := -b)
        (by rw [hIχ]; field_simp [hγ, h1c]; ring)
        (by rw [hIχσ]; field_simp [hγ, h1mc]; ring) using 2 <;>
        · simp only [Function.comp_apply]; field_simp [hγ]; ring
    · convert isIntegralKannappanSineSub_of_exp_pair hσ μ hχ
        (A := b) (B := -b) (C := (1 + c) / (2 * β)) (D := (1 - c) / (2 * β))
        (by rw [hIχ]; field_simp [hβ]; ring)
        (by rw [hIχσ]; field_simp [hβ]; ring) using 2 <;>
        · simp only [Function.comp_apply]; field_simp [hβ]; ring
    · have hd1 : α * (1 + c) + 2 * b * δ ≠ 0 := by intro h; apply hne2; linear_combination h
      have hd2 : α * (c - 1) + 2 * b * δ ≠ 0 := by intro h; apply hne1; linear_combination -h
      convert isIntegralKannappanSineSub_of_exp_pair hσ μ hχ
        (A := (α * (1 + c) + 2 * b * δ) / (2 * δ))
        (B := -(α * (c - 1) + 2 * b * δ) / (2 * δ))
        (C := (1 + c) / (2 * δ)) (D := (1 - c) / (2 * δ))
        (by rw [hIχ]; field_simp [hδ, hd1]; ring)
        (by rw [hIχσ]; field_simp [hδ, hd2]; ring) using 2 <;>
        · simp only [Function.comp_apply]; field_simp [hδ]; ring
    · convert isIntegralKannappanSineSub_of_exp_specialSineAdd μ hχ hφ hχ_inv hφ_inv
        (A := 1 / γ) (B := -1 / (γ * discreteIntegral μ χ)) (C := 0) (D := 1)
        (by rw [hIφ]; field_simp [hγ, hIχ_ne]; ring)
        (by field_simp [hγ, hIχ_ne]; ring) using 2 <;>
        · field_simp [hγ, hIχ_ne]; ring
    · convert isIntegralKannappanSineSub_of_exp_specialSineAdd μ hχ hφ hχ_inv hφ_inv
        (A := α / δ) (B := (α * c + δ) / δ) (C := 1 / δ) (D := c / δ)
        (by rw [hIχ, hIφ]; field_simp [hδ, hD]; ring)
        (by rw [hIχ]; field_simp [hδ, hD]; ring) using 2 <;>
        · field_simp [hδ]
    · convert isIntegralKannappanSineSub_of_exp_specialSineAdd μ hχ hφ hχ_inv hφ_inv
        (A := 0) (B := 1) (C := discreteIntegral μ χ) (D := discreteIntegral μ χ * c)
        (by rw [hIφ]; ring) (by ring) using 2 <;>
        ring

/-- Topological specialization of Theorem 3.6: when `S` is a topological semigroup and `f, g` are
continuous, the exponentials `\chi, \chi \circ \sigma` in families (3)–(5) and the functions
`\chi, \phi_\chi` in families (6)–(8) are continuous. -/
theorem theorem_3_6_continuous [TopologicalSpace S] [ContinuousMul S]
    {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ} {f g : S → ℂ}
    (hfg : IsIntegralKannappanSineSub σ μ f g) (hf : Continuous f) (hg : Continuous g) :
    f = 0 ∨
    (f ≠ 0 ∧ (∀ x y : S, discreteIntegral μ (fun t ↦ f (x * y * t)) = 0) ∧
      ∃ k : ℂ, g = fun x ↦ k * f x) ∨
    (∃ (γ b c : ℂ) (χ : S → ℂ),
      γ ≠ 0 ∧ b ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧
      IsExponential χ ∧ Continuous χ ∧ Continuous (χ ∘ σ) ∧ χ ≠ χ ∘ σ ∧
      discreteIntegral μ χ = -2 * b / (1 + c) ∧
      discreteIntegral μ (χ ∘ σ) = 2 * b / (1 - c) ∧
      f = (fun x ↦ (χ x + χ (σ x)) / (2 * γ) + c * ((χ x - χ (σ x)) / (2 * γ))) ∧
      g = (fun x ↦ b * (χ x - χ (σ x)))) ∨
    (∃ (β b c : ℂ) (χ : S → ℂ),
      β ≠ 0 ∧ b ≠ 0 ∧
      IsExponential χ ∧ Continuous χ ∧ Continuous (χ ∘ σ) ∧ χ ≠ χ ∘ σ ∧
      discreteIntegral μ χ = 1 / β ∧
      discreteIntegral μ (χ ∘ σ) = 1 / β ∧
      f = (fun x ↦ b * (χ x - χ (σ x))) ∧
      g = (fun x ↦ (χ x + χ (σ x)) / (2 * β) + c * ((χ x - χ (σ x)) / (2 * β)))) ∨
    (∃ (α δ b c : ℂ) (χ : S → ℂ),
      α ≠ 0 ∧ δ ≠ 0 ∧ b ≠ 0 ∧
      α ≠ 2 * b * δ + α * c ∧ α ≠ -(2 * b * δ + α * c) ∧
      IsExponential χ ∧ Continuous χ ∧ Continuous (χ ∘ σ) ∧ χ ≠ χ ∘ σ ∧
      discreteIntegral μ χ = 2 * b / (α * (1 + c) + 2 * b * δ) ∧
      discreteIntegral μ (χ ∘ σ) = 2 * b / (α * (c - 1) + 2 * b * δ) ∧
      f = (fun x ↦ α * ((χ x + χ (σ x)) / (2 * δ)) +
        (α * c + 2 * b * δ) * ((χ x - χ (σ x)) / (2 * δ))) ∧
      g = (fun x ↦ (χ x + χ (σ x)) / (2 * δ) + c * ((χ x - χ (σ x)) / (2 * δ)))) ∨
    (∃ (γ : ℂ) (χ φ : S → ℂ),
      γ ≠ 0 ∧ IsExponential χ ∧ Continuous χ ∧ IsSpecialSineAdd χ φ ∧ Continuous φ ∧ φ ≠ 0 ∧
      χ ∘ σ = χ ∧ φ ∘ σ = -φ ∧
      discreteIntegral μ χ ≠ 0 ∧
      discreteIntegral μ φ = (discreteIntegral μ χ) ^ 2 ∧
      f = (fun x ↦ (1 / γ) * (χ x - (1 / discreteIntegral μ χ) * φ x)) ∧
      g = φ) ∨
    (∃ (α c δ : ℂ) (χ φ : S → ℂ),
      δ ≠ 0 ∧ α * c + δ ≠ 0 ∧
      IsExponential χ ∧ Continuous χ ∧ IsSpecialSineAdd χ φ ∧ Continuous φ ∧ φ ≠ 0 ∧
      χ ∘ σ = χ ∧ φ ∘ σ = -φ ∧
      discreteIntegral μ χ = 1 / (α * c + δ) ∧
      discreteIntegral μ φ = -α / (α * c + δ) ^ 2 ∧
      f = (fun x ↦ (1 / δ) * (α * χ x + (α * c + δ) * φ x)) ∧
      g = (fun x ↦ (1 / δ) * (χ x + c * φ x))) ∨
    (∃ (c : ℂ) (χ φ : S → ℂ),
      IsExponential χ ∧ Continuous χ ∧ IsSpecialSineAdd χ φ ∧ Continuous φ ∧ φ ≠ 0 ∧
      χ ∘ σ = χ ∧ φ ∘ σ = -φ ∧
      discreteIntegral μ χ ≠ 0 ∧
      discreteIntegral μ φ = 0 ∧
      f = φ ∧
      g = (fun x ↦ discreteIntegral μ χ * (χ x + c * φ x))) := by
  rcases (theorem_3_6 hσ μ f g).mp hfg with
    h1 | h2 |
    ⟨γ, b, c, χ, hγ, hb, hc1, hcm1, hχ, hχ_ne, hIχ, hIχσ, hf_eq, hg_eq⟩ |
    ⟨β, b, c, χ, hβ, hb, hχ, hχ_ne, hIχ, hIχσ, hf_eq, hg_eq⟩ |
    ⟨α, δ, b, c, χ, hα, hδ, hb, hne1, hne2, hχ, hχ_ne, hIχ, hIχσ, hf_eq, hg_eq⟩ |
    ⟨γ, χ, φ, hγ, hχ, hφ, hφ_ne, hχ_inv, hφ_inv, hIχ_ne, hIφ, hf_eq, hg_eq⟩ |
    ⟨α, c, δ, χ, φ, hδ, hD, hχ, hφ, hφ_ne, hχ_inv, hφ_inv, hIχ, hIφ, hf_eq, hg_eq⟩ |
    ⟨c, χ, φ, hχ, hφ, hφ_ne, hχ_inv, hφ_inv, hIχ_ne, hIφ, hf_eq, hg_eq⟩
  · exact Or.inl h1
  · exact Or.inr <| Or.inl h2
  · have hcomb : Continuous (fun x ↦ b * χ x + (-b) * (χ ∘ σ) x) := by
      have heq : (fun x ↦ b * χ x + (-b) * (χ ∘ σ) x) = g := by
        funext x; rw [hg_eq]; simp only [Function.comp_apply]; ring
      rwa [heq]
    obtain ⟨hχ_c, hχσ_c⟩ := continuous_exponentials_of_linearComb
      hχ (hχ.comp_mulEquiv σ) hχ_ne hb (neg_ne_zero.mpr hb) hcomb
    exact Or.inr <| Or.inr <| Or.inl
      ⟨γ, b, c, χ, hγ, hb, hc1, hcm1, hχ, hχ_c, hχσ_c, hχ_ne, hIχ, hIχσ, hf_eq, hg_eq⟩
  · have hcomb : Continuous (fun x ↦ b * χ x + (-b) * (χ ∘ σ) x) := by
      have heq : (fun x ↦ b * χ x + (-b) * (χ ∘ σ) x) = f := by
        funext x; rw [hf_eq]; simp only [Function.comp_apply]; ring
      rwa [heq]
    obtain ⟨hχ_c, hχσ_c⟩ := continuous_exponentials_of_linearComb
      hχ (hχ.comp_mulEquiv σ) hχ_ne hb (neg_ne_zero.mpr hb) hcomb
    exact Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨β, b, c, χ, hβ, hb, hχ, hχ_c, hχσ_c, hχ_ne, hIχ, hIχσ, hf_eq, hg_eq⟩
  · have hcomb : Continuous (fun x ↦ b * χ x + (-b) * (χ ∘ σ) x) := by
      have heq : (fun x ↦ b * χ x + (-b) * (χ ∘ σ) x) = fun x ↦ f x - α * g x := by
        funext x; rw [hf_eq, hg_eq]; simp only [Function.comp_apply]; field_simp [hδ]; ring
      rw [heq]
      exact hf.sub (continuous_const.mul hg)
    obtain ⟨hχ_c, hχσ_c⟩ := continuous_exponentials_of_linearComb
      hχ (hχ.comp_mulEquiv σ) hχ_ne hb (neg_ne_zero.mpr hb) hcomb
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨α, δ, b, c, χ, hα, hδ, hb, hne1, hne2, hχ, hχ_c, hχσ_c, hχ_ne, hIχ, hIχσ, hf_eq, hg_eq⟩
  · have hφ_c : Continuous φ := hg_eq ▸ hg
    have hχ_c : Continuous χ := continuous_exp_of_specialSineAdd hφ hφ_ne hφ_c
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨γ, χ, φ, hγ, hχ, hχ_c, hφ, hφ_c, hφ_ne, hχ_inv, hφ_inv, hIχ_ne, hIφ, hf_eq, hg_eq⟩
  · have hφ_c : Continuous φ := by
      have heq : φ = fun x ↦ f x - α * g x := by
        funext x; rw [hf_eq, hg_eq]; field_simp [hδ]; ring
      rw [heq]
      exact hf.sub (continuous_const.mul hg)
    have hχ_c : Continuous χ := continuous_exp_of_specialSineAdd hφ hφ_ne hφ_c
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨α, c, δ, χ, φ, hδ, hD, hχ, hχ_c, hφ, hφ_c, hφ_ne, hχ_inv, hφ_inv, hIχ, hIφ, hf_eq, hg_eq⟩
  · have hφ_c : Continuous φ := hf_eq ▸ hf
    have hχ_c : Continuous χ := continuous_exp_of_specialSineAdd hφ hφ_ne hφ_c
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
      ⟨c, χ, φ, hχ, hχ_c, hφ, hφ_c, hφ_ne, hχ_inv, hφ_inv, hIχ_ne, hIφ, hf_eq, hg_eq⟩

end Classification

end Papers.arxiv_2504_21057

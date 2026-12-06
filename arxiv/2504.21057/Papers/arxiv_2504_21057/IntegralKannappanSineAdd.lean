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

public import Papers.arxiv_2504_21057.IntegralKannappanSineAddLemmas

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Solutions of the Integral Kannappan–Sine Addition Law

This module formalizes Theorem 4.4 from Section 4 of Ajebbar, Elqorachi, and Jafar
(`arXiv:2504.21057v1`), determining all complex-valued solutions `f, g : S → ℂ` of the integral
Kannappan–Sine addition law `\int_S f(x\sigma(y)t) \, d\mu(t) = f(x)g(y) + f(y)g(x)` on a
semigroup `S` with an involutive automorphism `\sigma : S \simeq* S` and discrete complex measure
`\mu : S →₀ ℂ`, together with continuity of solutions on topological semigroups.

## Main declarations

- `Papers.arxiv_2504_21057.IsIntegralKannappanSineAddClassification`: the six-family solution
  classification of Theorem 4.4.
- `Papers.arxiv_2504_21057.theorem_4_4`: full equivalence characterizing all solutions of
  Eq. `1.8` (Theorem 4.4).
- `Papers.arxiv_2504_21057.theorem_4_4_continuous`: continuity of `g` and of all constituent
  exponentials and special sine solutions when `S` is a topological semigroup and `f \neq 0` is
  continuous (Theorem 4.4).

## Source correspondence

- Section 4 (`Solution of Eq. 1.8`), Theorem 4.4,
  `integral_kannappan-sine.tex:563-645`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_21057

section Theorem44

variable {S : Type*} [Semigroup S]

/-- Six-family solution classification of the integral Kannappan–Sine addition law (Eq. `1.8`)
from Theorem 4.4. -/
@[expose, nolint defsWithUnderscore]
def IsIntegralKannappanSineAddClassification (σ : S ≃* S) (μ : S →₀ ℂ)
    (f g : S → ℂ) : Prop :=
  (f = 0) ∨
  (f ≠ 0 ∧ g = 0 ∧ ∀ x y : S, discreteIntegral μ (fun t ↦ f (x * y * t)) = 0) ∨
  (∃ (δ : ℂ) (χ : S → ℂ),
      δ ≠ 0 ∧ IsExponential χ ∧ χ ∘ σ = χ ∧ discreteIntegral μ χ ≠ 0 ∧
      f = (fun x ↦ (χ x / (2 * δ)) * discreteIntegral μ χ) ∧
      g = (fun x ↦ (χ x / 2) * discreteIntegral μ χ)) ∨
  (∃ (α : ℂ) (χ₁ χ₂ : S → ℂ),
      α ≠ 0 ∧ IsExponential χ₁ ∧ IsExponential χ₂ ∧ χ₁ ≠ χ₂ ∧
      χ₁ ∘ σ = χ₁ ∧ χ₂ ∘ σ = χ₂ ∧
      discreteIntegral μ χ₁ ≠ 0 ∧ discreteIntegral μ χ₂ ≠ 0 ∧
      f = (fun x ↦
        (1 / (2 * α)) * (χ₁ x * discreteIntegral μ χ₁ - χ₂ x * discreteIntegral μ χ₂)) ∧
      g = (fun x ↦
        (1 / 2) * (χ₁ x * discreteIntegral μ χ₁ + χ₂ x * discreteIntegral μ χ₂))) ∨
  (∃ (χ φ : S → ℂ),
      IsExponential χ ∧ IsSpecialSineAdd χ φ ∧ φ ≠ 0 ∧
      χ ∘ σ = χ ∧ discreteIntegral μ χ ≠ 0 ∧ discreteIntegral μ φ = 0 ∧ φ ∘ σ = φ ∧
      f = φ ∧ g = (fun x ↦ χ x * discreteIntegral μ χ)) ∨
  (∃ (χ Φ : S → ℂ),
      IsExponential χ ∧ IsSpecialIntegralKannappanSineAdd σ μ χ Φ ∧ Φ ≠ 0 ∧
      discreteIntegral μ χ ≠ 0 ∧ χ ∘ σ = χ ∧
      f = Φ ∧ g = (fun x ↦ χ x * discreteIntegral μ χ))

theorem isIntegralKannappanSineAddClassification_def (σ : S ≃* S) (μ : S →₀ ℂ)
    (f g : S → ℂ) :
    IsIntegralKannappanSineAddClassification σ μ f g ↔
      (f = 0) ∨
      (f ≠ 0 ∧ g = 0 ∧ ∀ x y : S, discreteIntegral μ (fun t ↦ f (x * y * t)) = 0) ∨
      (∃ (δ : ℂ) (χ : S → ℂ),
          δ ≠ 0 ∧ IsExponential χ ∧ χ ∘ σ = χ ∧ discreteIntegral μ χ ≠ 0 ∧
          f = (fun x ↦ (χ x / (2 * δ)) * discreteIntegral μ χ) ∧
          g = (fun x ↦ (χ x / 2) * discreteIntegral μ χ)) ∨
      (∃ (α : ℂ) (χ₁ χ₂ : S → ℂ),
          α ≠ 0 ∧ IsExponential χ₁ ∧ IsExponential χ₂ ∧ χ₁ ≠ χ₂ ∧
          χ₁ ∘ σ = χ₁ ∧ χ₂ ∘ σ = χ₂ ∧
          discreteIntegral μ χ₁ ≠ 0 ∧ discreteIntegral μ χ₂ ≠ 0 ∧
          f = (fun x ↦
            (1 / (2 * α)) * (χ₁ x * discreteIntegral μ χ₁ - χ₂ x * discreteIntegral μ χ₂)) ∧
          g = (fun x ↦
            (1 / 2) * (χ₁ x * discreteIntegral μ χ₁ + χ₂ x * discreteIntegral μ χ₂))) ∨
      (∃ (χ φ : S → ℂ),
          IsExponential χ ∧ IsSpecialSineAdd χ φ ∧ φ ≠ 0 ∧
          χ ∘ σ = χ ∧ discreteIntegral μ χ ≠ 0 ∧ discreteIntegral μ φ = 0 ∧ φ ∘ σ = φ ∧
          f = φ ∧ g = (fun x ↦ χ x * discreteIntegral μ χ)) ∨
      (∃ (χ Φ : S → ℂ),
          IsExponential χ ∧ IsSpecialIntegralKannappanSineAdd σ μ χ Φ ∧ Φ ≠ 0 ∧
          discreteIntegral μ χ ≠ 0 ∧ χ ∘ σ = χ ∧
          f = Φ ∧ g = (fun x ↦ χ x * discreteIntegral μ χ)) :=
  Iff.rfl

private theorem theorem_4_4_converse {σ : S ≃* S} {μ : S →₀ ℂ} {f g : S → ℂ}
    (hclass : IsIntegralKannappanSineAddClassification σ μ f g) :
    IsIntegralKannappanSineAdd σ μ f g := by
  rcases hclass with rfl | ⟨_, rfl, hf_zero⟩ |
    ⟨δ, χ, hδ, hχ, hχ_inv, _, rfl, rfl⟩ |
    ⟨α, χ₁, χ₂, hα, hχ₁, hχ₂, _, hχ₁_inv, hχ₂_inv, _, _, rfl, rfl⟩ |
    ⟨χ, φ, hχ, hφ, _, hχ_inv, _, hφ_int, hφ_inv, hf_eq, rfl⟩ |
    ⟨χ, Φ, _, hΦ, _, _, _, rfl, rfl⟩
  · intro x y
    simp
  · intro x y
    simp [hf_zero x (σ y)]
  · intro x y
    have hσy : χ (σ y) = χ y := congr_fun hχ_inv y
    have heq : (fun t ↦ (χ (x * σ y * t) / (2 * δ)) * discreteIntegral μ χ) =
        (fun t ↦ ((χ x * χ y * discreteIntegral μ χ) / (2 * δ)) * χ t) := by
      funext t
      rw [hχ.1, hχ.1, hσy]
      ring
    rw [heq, discreteIntegral_const_mul]
    field_simp [hδ]
    ring
  · intro x y
    have hσy₁ : χ₁ (σ y) = χ₁ y := congr_fun hχ₁_inv y
    have hσy₂ : χ₂ (σ y) = χ₂ y := congr_fun hχ₂_inv y
    have heq :
        (fun t ↦ (1 / (2 * α)) *
          (χ₁ (x * σ y * t) * discreteIntegral μ χ₁ -
            χ₂ (x * σ y * t) * discreteIntegral μ χ₂)) =
        (fun t ↦ ((1 / (2 * α)) * χ₁ x * χ₁ y * discreteIntegral μ χ₁) * χ₁ t -
          ((1 / (2 * α)) * χ₂ x * χ₂ y * discreteIntegral μ χ₂) * χ₂ t) := by
      funext t
      rw [hχ₁.1, hχ₁.1, hσy₁, hχ₂.1, hχ₂.1, hσy₂]
      ring
    rw [heq, discreteIntegral_sub_fun, discreteIntegral_const_mul, discreteIntegral_const_mul]
    field_simp [hα]
    ring
  · intro x y
    rw [hf_eq]
    have hσy_χ : χ (σ y) = χ y := congr_fun hχ_inv y
    have hσy_φ : φ (σ y) = φ y := congr_fun hφ_inv y
    have heq : (fun t ↦ φ (x * σ y * t)) =
        (fun t ↦ (φ x * χ y + χ x * φ y) * χ t + (χ x * χ y) * φ t) := by
      funext t
      rw [hφ (x * σ y) t, hφ x (σ y), hχ.1 x (σ y), hσy_χ, hσy_φ]
    rw [heq, discreteIntegral_add_fun, discreteIntegral_const_mul, discreteIntegral_const_mul,
      hφ_int, mul_zero, add_zero]
    dsimp
    ring
  · intro x y
    rw [hΦ x y]
    ring

private theorem theorem_4_4_forward_subcase_A1 {σ : S ≃* S} (hσ : Function.Involutive σ)
    {μ : S →₀ ℂ} {f g : S → ℂ} (hfg : IsIntegralKannappanSineAdd σ μ f g)
    (hf0 : discreteIntegral μ f = 0) (hind : LinearIndependent ℂ ![f, g])
    (hg2 : discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ g (σ t * s))) = 0) :
    IsIntegralKannappanSineAddClassification σ μ f g := by
  have hg0 : discreteIntegral μ g ≠ 0 := lemma_4_2_i hfg hf0 hind
  have hf2 : discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (σ t * s))) ≠ 0 :=
    lemma_4_2_ii hσ hfg hf0 hind hg2
  obtain ⟨β, hβ_def⟩ : ∃ β : ℂ, β = discreteIntegral μ g /
      discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (σ t * s))) :=
    ⟨_, rfl⟩
  have hβ : β ≠ 0 := hβ_def ▸ div_ne_zero hg0 hf2
  have he1 : IsSineAdd σ g (β • f) := by
    intro x y
    have h := lemma_4_1_i hσ hfg hf0 x y
    rw [hg2, mul_zero] at h
    rw [hβ_def]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hf2]
    linear_combination h
  have hind' : LinearIndependent ℂ ![g, β • f] :=
    linearIndependent_pair_smul_right hβ (linearIndependent_pair_swap hind)
  rcases isSineAdd_classification hσ he1 hind' with
    ⟨c, χ₁, χ₂, hc, hχ₁, hχ₂, hχ_ne, hχ₁_inv, hχ₂_inv, hg_eq, hβf_eq⟩ |
    ⟨χ, φ, hχ, hφ, hφ_ne, hχ_inv, hφ_inv, hg_eq, hβf_eq⟩
  · have hf_pt : ∀ z : S, f z = (χ₁ z + χ₂ z) / (2 * β) := fun z ↦ by
      have hz := congr_fun hβf_eq z
      simp only [Pi.smul_apply, smul_eq_mul] at hz
      rw [eq_div_iff (mul_ne_zero (by norm_num) hβ)]
      linear_combination 2 * hz
    have hint_eq : ∀ x y : S,
        ((1 / 2) * discreteIntegral μ χ₁ - c) * χ₁ (x * y) +
          ((1 / 2) * discreteIntegral μ χ₂ + c) * χ₂ (x * y) = 0 := by
      intro x y
      have h := hfg x y
      have hσy₁ : χ₁ (σ y) = χ₁ y := congr_fun hχ₁_inv y
      have hσy₂ : χ₂ (σ y) = χ₂ y := congr_fun hχ₂_inv y
      have hlhs : discreteIntegral μ (fun t ↦ f (x * σ y * t)) =
          (1 / (2 * β)) * (χ₁ (x * y) * discreteIntegral μ χ₁ +
            χ₂ (x * y) * discreteIntegral μ χ₂) := by
        have heq : (fun t ↦ f (x * σ y * t)) =
            (fun t ↦ ((1 / (2 * β)) * χ₁ (x * y)) * χ₁ t +
              ((1 / (2 * β)) * χ₂ (x * y)) * χ₂ t) := by
          funext t
          rw [hf_pt, hχ₁.1, hχ₁.1, hχ₁.1, hσy₁, hχ₂.1, hχ₂.1, hχ₂.1, hσy₂]
          ring
        rw [heq, discreteIntegral_add_fun, discreteIntegral_const_mul, discreteIntegral_const_mul]
        ring
      rw [hlhs, hf_pt x, hf_pt y, hg_eq] at h
      dsimp at h
      rw [hχ₁.1 x y, hχ₂.1 x y] at h ⊢
      field_simp [hβ] at h
      linear_combination (1 / 2 : ℂ) * h
    obtain ⟨hI₁_zero, hI₂_zero⟩ := linearIndependent_exponentials hχ₁ hχ₂ hχ_ne hint_eq
    have hI₁ : discreteIntegral μ χ₁ = 2 * c := by linear_combination 2 * hI₁_zero
    have hI₂ : discreteIntegral μ χ₂ = -(2 * c) := by linear_combination 2 * hI₂_zero
    have hI₁_ne : discreteIntegral μ χ₁ ≠ 0 := by
      rw [hI₁]
      exact mul_ne_zero (by norm_num) hc
    have hI₂_ne : discreteIntegral μ χ₂ ≠ 0 := by
      rw [hI₂]
      exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hc)
    obtain ⟨α, hα_def⟩ : ∃ α : ℂ, α = 2 * β * c := ⟨_, rfl⟩
    have hα : α ≠ 0 := hα_def ▸ mul_ne_zero (mul_ne_zero (by norm_num) hβ) hc
    right; right; right; left
    refine ⟨α, χ₁, χ₂, hα, hχ₁, hχ₂, hχ_ne, hχ₁_inv, hχ₂_inv, hI₁_ne, hI₂_ne, ?_, ?_⟩
    · funext x
      rw [hf_pt x, hI₁, hI₂, hα_def]
      field_simp [hβ, hc]
      ring
    · funext x
      rw [hg_eq, hI₁, hI₂]
      dsimp
      ring
  · exfalso
    have hf_pt : ∀ z : S, f z = χ z / β := fun z ↦ by
      have hz := congr_fun hβf_eq z
      simp only [Pi.smul_apply, smul_eq_mul] at hz
      rw [eq_div_iff hβ]
      linear_combination hz
    have hrel : ∀ y x : S,
        (φ y - χ y * discreteIntegral μ χ) * χ x + χ y * φ x = 0 := by
      intro y x
      have h := hfg x y
      have hσy : χ (σ y) = χ y := congr_fun hχ_inv y
      have hlhs : discreteIntegral μ (fun t ↦ f (x * σ y * t)) =
          (1 / β) * (χ x * χ y * discreteIntegral μ χ) := by
        have heq : (fun t ↦ f (x * σ y * t)) =
            (fun t ↦ ((1 / β) * χ x * χ y) * χ t) := by
          funext t
          rw [hf_pt, hχ.1, hχ.1, hσy]
          ring
        rw [heq, discreteIntegral_const_mul]
        ring
      rw [hlhs, hf_pt x, hf_pt y, hg_eq] at h
      field_simp [hβ] at h
      linear_combination -h
    have hind_χφ := linearIndependent_exp_specialSineAdd hχ hφ hφ_ne
    have hχ0 : χ = 0 := funext fun y ↦
      (linearIndependent_pair_pointwise_iff.mp hind_χφ _ _ (hrel y)).2
    exact hχ.2 hχ0

private theorem theorem_4_4_forward_subcase_A2 {σ : S ≃* S} (hσ : Function.Involutive σ)
    {μ : S →₀ ℂ} {f g : S → ℂ} (hfg : IsIntegralKannappanSineAdd σ μ f g)
    (hf0 : discreteIntegral μ f = 0) (hind : LinearIndependent ℂ ![f, g])
    (hg2 : discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ g (σ t * s))) ≠ 0) :
    IsIntegralKannappanSineAddClassification σ μ f g := by
  have hg0 : discreteIntegral μ g ≠ 0 := lemma_4_2_i hfg hf0 hind
  have hf2 : discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (σ t * s))) = 0 :=
    lemma_4_3_ii hσ hfg hf0 hind hg2
  obtain ⟨α₀, hα₀_def⟩ : ∃ α₀ : ℂ, α₀ = discreteIntegral μ g /
      discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ g (σ t * s))) :=
    ⟨_, rfl⟩
  have hα₀ : α₀ ≠ 0 := hα₀_def ▸ div_ne_zero hg0 hg2
  have he2 : IsSineAdd σ f (α₀ • g) := by
    intro x y
    have h := lemma_4_1_i hσ hfg hf0 x y
    rw [hf2, mul_zero, sub_zero] at h
    rw [hα₀_def]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hg2]
    linear_combination h
  have hind' : LinearIndependent ℂ ![f, α₀ • g] :=
    linearIndependent_pair_smul_right hα₀ hind
  rcases isSineAdd_classification hσ he2 hind' with
    ⟨c, χ₁, χ₂, hc, hχ₁, hχ₂, hχ_ne, hχ₁_inv, hχ₂_inv, hf_eq, hα₀g_eq⟩ |
    ⟨χ, φ, hχ, hφ, hφ_ne, hχ_inv, hφ_inv, hf_eq, hα₀g_eq⟩
  · have hg_pt : ∀ z : S, g z = (χ₁ z + χ₂ z) / (2 * α₀) := fun z ↦ by
      have hz := congr_fun hα₀g_eq z
      simp only [Pi.smul_apply, smul_eq_mul] at hz
      rw [eq_div_iff (mul_ne_zero (by norm_num) hα₀)]
      linear_combination 2 * hz
    have hint_eq : ∀ x y : S,
        (discreteIntegral μ χ₁ - 1 / α₀) * χ₁ (x * y) +
          (1 / α₀ - discreteIntegral μ χ₂) * χ₂ (x * y) = 0 := by
      intro x y
      have h := hfg x y
      have hσy₁ : χ₁ (σ y) = χ₁ y := congr_fun hχ₁_inv y
      have hσy₂ : χ₂ (σ y) = χ₂ y := congr_fun hχ₂_inv y
      have hlhs : discreteIntegral μ (fun t ↦ f (x * σ y * t)) =
          c * (χ₁ (x * y) * discreteIntegral μ χ₁ - χ₂ (x * y) * discreteIntegral μ χ₂) := by
        have heq : (fun t ↦ f (x * σ y * t)) =
            (fun t ↦ (c * χ₁ (x * y)) * χ₁ t - (c * χ₂ (x * y)) * χ₂ t) := by
          funext t
          rw [hf_eq]
          dsimp
          rw [hχ₁.1, hχ₁.1, hχ₁.1, hσy₁, hχ₂.1, hχ₂.1, hχ₂.1, hσy₂]
          ring
        rw [heq, discreteIntegral_sub_fun, discreteIntegral_const_mul, discreteIntegral_const_mul]
        ring
      rw [hlhs, hf_eq, hg_pt x, hg_pt y] at h
      dsimp at h
      rw [hχ₁.1 x y, hχ₂.1 x y] at h ⊢
      have hdiff : c * ((discreteIntegral μ χ₁ - 1 / α₀) * (χ₁ x * χ₁ y) +
          (1 / α₀ - discreteIntegral μ χ₂) * (χ₂ x * χ₂ y)) = 0 := by
        field_simp [hα₀] at h ⊢
        linear_combination (c / 2) * h
      exact (mul_eq_zero.mp hdiff).resolve_left hc
    obtain ⟨hI₁_zero, hI₂_zero⟩ := linearIndependent_exponentials hχ₁ hχ₂ hχ_ne hint_eq
    have hI₁ : discreteIntegral μ χ₁ = 1 / α₀ := sub_eq_zero.mp hI₁_zero
    have hI₂ : discreteIntegral μ χ₂ = 1 / α₀ := (sub_eq_zero.mp hI₂_zero).symm
    have hI₁_ne : discreteIntegral μ χ₁ ≠ 0 := by
      rw [hI₁]
      exact one_div_ne_zero hα₀
    have hI₂_ne : discreteIntegral μ χ₂ ≠ 0 := by
      rw [hI₂]
      exact one_div_ne_zero hα₀
    obtain ⟨α, hα_def⟩ : ∃ α : ℂ, α = 1 / (2 * α₀ * c) := ⟨_, rfl⟩
    have hα : α ≠ 0 :=
      hα_def ▸ one_div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hα₀) hc)
    right; right; right; left
    refine ⟨α, χ₁, χ₂, hα, hχ₁, hχ₂, hχ_ne, hχ₁_inv, hχ₂_inv, hI₁_ne, hI₂_ne, ?_, ?_⟩
    · funext x
      rw [hf_eq, hI₁, hI₂, hα_def]
      dsimp
      field_simp [hα₀, hc]
    · funext x
      rw [hg_pt x, hI₁, hI₂]
      field_simp [hα₀]
  · have hg_pt : ∀ z : S, g z = χ z / α₀ := fun z ↦ by
      have hz := congr_fun hα₀g_eq z
      simp only [Pi.smul_apply, smul_eq_mul] at hz
      rw [eq_div_iff hα₀]
      linear_combination hz
    have hrel : ∀ y x : S,
        (φ y * (discreteIntegral μ χ - 1 / α₀)) * χ x +
          (χ y * (discreteIntegral μ χ - 1 / α₀)) * φ x = 0 := by
      intro y x
      have h := hfg x y
      have hσy_χ : χ (σ y) = χ y := congr_fun hχ_inv y
      have hσy_φ : φ (σ y) = φ y := congr_fun hφ_inv y
      have hlhs : discreteIntegral μ (fun t ↦ f (x * σ y * t)) =
          (φ x * χ y + χ x * φ y) * discreteIntegral μ χ := by
        have heq : (fun t ↦ f (x * σ y * t)) =
            (fun t ↦ (φ x * χ y + χ x * φ y) * χ t + (χ x * χ y) * φ t) := by
          funext t
          rw [hf_eq, hφ (x * σ y) t, hφ x (σ y), hχ.1 x (σ y), hσy_χ, hσy_φ]
        have hφ_int0 : discreteIntegral μ φ = 0 := by
          rw [← hf_eq]
          exact hf0
        rw [heq, discreteIntegral_add_fun, discreteIntegral_const_mul, discreteIntegral_const_mul,
          hφ_int0, mul_zero, add_zero]
      rw [hlhs, hf_eq, hg_pt x, hg_pt y] at h
      linear_combination h
    have hind_χφ := linearIndependent_exp_specialSineAdd hχ hφ hφ_ne
    obtain ⟨y₀, hy₀⟩ := hχ.exists_ne_zero
    have hcoeff := (linearIndependent_pair_pointwise_iff.mp hind_χφ _ _ (hrel y₀)).2
    have hI : discreteIntegral μ χ = 1 / α₀ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_left hy₀)
    have hI_ne : discreteIntegral μ χ ≠ 0 := by
      rw [hI]
      exact one_div_ne_zero hα₀
    have hφ_int0 : discreteIntegral μ φ = 0 := by
      rw [← hf_eq]
      exact hf0
    right; right; right; right; left
    refine ⟨χ, φ, hχ, hφ, hφ_ne, hχ_inv, hI_ne, hφ_int0, hφ_inv, hf_eq, ?_⟩
    funext x
    rw [hg_pt x, hI]
    ring

private theorem theorem_4_4_forward_case_B {σ : S ≃* S} (hσ : Function.Involutive σ)
    {μ : S →₀ ℂ} {f g : S → ℂ} (hfg : IsIntegralKannappanSineAdd σ μ f g)
    (hf0 : discreteIntegral μ f ≠ 0) (hind : LinearIndependent ℂ ![f, g]) :
    IsIntegralKannappanSineAddClassification σ μ f g := by
  obtain ⟨α, hα_quad⟩ := lemma_4_1_ii hσ hfg hf0
  let h₁ : S → ℂ := fun x ↦ g x + α * f x
  let h₂ : S → ℂ := fun x ↦ g x - α * f x
  have hh₁_mul : IsIntegralKannappanMul σ μ h₁ := by
    intro x y
    have heq : (fun t ↦ h₁ (x * σ y * t)) =
        (fun t ↦ g (x * σ y * t) + α * f (x * σ y * t)) := rfl
    rw [heq, discreteIntegral_add_fun, discreteIntegral_const_mul, hα_quad x y, hfg x y]
    dsimp [h₁]
    ring
  have hh₂_mul : IsIntegralKannappanMul σ μ h₂ := by
    intro x y
    have heq : (fun t ↦ h₂ (x * σ y * t)) =
        (fun t ↦ g (x * σ y * t) - α * f (x * σ y * t)) := rfl
    rw [heq, discreteIntegral_sub_fun, discreteIntegral_const_mul, hα_quad x y, hfg x y]
    dsimp [h₂]
    ring
  have hh₁_ne : h₁ ≠ 0 := by
    intro h0
    have hrel : α • f + (1 : ℂ) • g = 0 := funext fun x ↦ by
      have hx := congr_fun h0 x
      dsimp [h₁] at hx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply]
      linear_combination hx
    exact one_ne_zero ((linearIndependent_pair_iff.mp hind α 1 hrel).2)
  have hh₂_ne : h₂ ≠ 0 := by
    intro h0
    have hrel : (-α) • f + (1 : ℂ) • g = 0 := funext fun x ↦ by
      have hx := congr_fun h0 x
      dsimp [h₂] at hx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply]
      linear_combination hx
    exact one_ne_zero ((linearIndependent_pair_iff.mp hind (-α) 1 hrel).2)
  obtain ⟨χ₁, hχ₁, hχ₁_inv, hI₁_ne, hh₁_eq⟩ := proposition_3_1_b_ne_zero hσ hh₁_mul hh₁_ne
  obtain ⟨χ₂, hχ₂, hχ₂_inv, hI₂_ne, hh₂_eq⟩ := proposition_3_1_b_ne_zero hσ hh₂_mul hh₂_ne
  by_cases hχ_eq : χ₁ = χ₂
  · subst hχ_eq
    have hg_eq : g = fun x ↦ χ₁ x * discreteIntegral μ χ₁ := funext fun x ↦ by
      have h1 := congr_fun hh₁_eq x
      have h2 := congr_fun hh₂_eq x
      dsimp [h₁, h₂] at h1 h2
      linear_combination (h1 + h2) / 2
    have hf_spec : IsSpecialIntegralKannappanSineAdd σ μ χ₁ f := by
      intro x y
      rw [hfg x y, hg_eq]
      dsimp
      ring
    right; right; right; right; right
    exact ⟨χ₁, f, hχ₁, hf_spec, linearIndependent_left_ne_zero hind, hI₁_ne, hχ₁_inv, rfl, hg_eq⟩
  · have hα : α ≠ 0 := by
      intro hα0
      have heq : (discreteIntegral μ χ₁) • χ₁ + (-discreteIntegral μ χ₂) • χ₂ = 0 :=
        funext fun x ↦ by
          have h1 := congr_fun hh₁_eq x
          have h2 := congr_fun hh₂_eq x
          dsimp [h₁, h₂] at h1 h2
          rw [hα0, zero_mul, add_zero] at h1
          rw [hα0, zero_mul, sub_zero] at h2
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          linear_combination -h1 + h2
      have hind_χ := linearIndependent_exponentials_pointwise hχ₁ hχ₂ hχ_eq
      exact hI₁_ne ((linearIndependent_pair_iff.mp hind_χ _ _ heq).1)
    right; right; right; left
    refine ⟨α, χ₁, χ₂, hα, hχ₁, hχ₂, hχ_eq, hχ₁_inv, hχ₂_inv, hI₁_ne, hI₂_ne, ?_, ?_⟩
    · funext x
      have h1 := congr_fun hh₁_eq x
      have h2 := congr_fun hh₂_eq x
      dsimp [h₁, h₂] at h1 h2
      field_simp [hα]
      linear_combination h1 - h2
    · funext x
      have h1 := congr_fun hh₁_eq x
      have h2 := congr_fun hh₂_eq x
      dsimp [h₁, h₂] at h1 h2
      linear_combination (h1 + h2) / 2

/-- Theorem 4.4: Complete characterization of all solutions `f, g : S → ℂ` of
the integral Kannappan–Sine addition law `\int_S f(x\sigma(y)t) \, d\mu(t) = f(x)g(y) + f(y)g(x)`
on a semigroup `S` with involutive automorphism `\sigma`. -/
theorem theorem_4_4 {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ}
    (f g : S → ℂ) :
    IsIntegralKannappanSineAdd σ μ f g ↔
      IsIntegralKannappanSineAddClassification σ μ f g := by
  constructor
  · intro hfg
    by_cases hf_ne : f = 0
    · exact Or.inl hf_ne
    · by_cases hind : LinearIndependent ℂ ![f, g]
      · by_cases hf0 : discreteIntegral μ f = 0
        · by_cases hg2 :
              discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ g (σ t * s))) = 0
          · exact theorem_4_4_forward_subcase_A1 hσ hfg hf0 hind hg2
          · exact theorem_4_4_forward_subcase_A2 hσ hfg hf0 hind hg2
        · exact theorem_4_4_forward_case_B hσ hfg hf0 hind
      · obtain rfl | ⟨δ, rfl⟩ := not_linearIndependent_pair_iff.mp hind
        · exact Or.inl rfl
        · by_cases hδ : δ = 0
          · subst hδ
            right; left
            refine ⟨hf_ne, by ext x; simp, fun x y ↦ ?_⟩
            have h := hfg x (σ y)
            rw [hσ y] at h
            simpa using h
          · have hmul : IsIntegralKannappanMul σ μ (fun x ↦ (2 * δ) * f x) := by
              intro x y
              have heq : (fun t ↦ (2 * δ) * f (x * σ y * t)) =
                  (fun t ↦ (2 * δ) * f (x * σ y * t)) := rfl
              rw [heq, discreteIntegral_const_mul, hfg x y]
              simp only [Pi.smul_apply, smul_eq_mul]
              ring
            have h2δf_ne : (fun x ↦ (2 * δ) * f x) ≠ 0 := by
              intro h0
              apply hf_ne
              funext x
              have hx := congr_fun h0 x
              exact (mul_eq_zero.mp hx).resolve_left (mul_ne_zero (by norm_num) hδ)
            obtain ⟨χ, hχ, hχ_inv, hI_ne, hfeq⟩ :=
              proposition_3_1_b_ne_zero hσ hmul h2δf_ne
            right; right; left
            refine ⟨δ, χ, hδ, hχ, hχ_inv, hI_ne, ?_, ?_⟩
            · funext x
              have hx := congr_fun hfeq x
              field_simp [hδ]
              linear_combination hx
            · funext x
              have hx := congr_fun hfeq x
              simp only [Pi.smul_apply, smul_eq_mul]
              linear_combination (1 / 2 : ℂ) * hx
  · exact theorem_4_4_converse

/-- Continuity supplement of Theorem 4.4: When `S` is a topological semigroup,
`f, g : S → ℂ` solve Eq. `1.8` with `f \neq 0` and `f` continuous, then `g` is continuous and
every constituent exponential or special sine solution in the non-zero classification cases
(2)–(6) is continuous. -/
theorem theorem_4_4_continuous [TopologicalSpace S] [ContinuousMul S]
    {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ} {f g : S → ℂ}
    (hfg : IsIntegralKannappanSineAdd σ μ f g) (hf_ne : f ≠ 0) (hf_cont : Continuous f) :
    Continuous g ∧
      ((g = 0 ∧ ∀ x y : S, discreteIntegral μ (fun t ↦ f (x * y * t)) = 0) ∨
       (∃ (δ : ℂ) (χ : S → ℂ),
           δ ≠ 0 ∧ IsExponential χ ∧ χ ∘ σ = χ ∧ discreteIntegral μ χ ≠ 0 ∧
           Continuous χ ∧
           f = (fun x ↦ (χ x / (2 * δ)) * discreteIntegral μ χ) ∧
           g = (fun x ↦ (χ x / 2) * discreteIntegral μ χ)) ∨
       (∃ (α : ℂ) (χ₁ χ₂ : S → ℂ),
           α ≠ 0 ∧ IsExponential χ₁ ∧ IsExponential χ₂ ∧ χ₁ ≠ χ₂ ∧
           χ₁ ∘ σ = χ₁ ∧ χ₂ ∘ σ = χ₂ ∧
           discreteIntegral μ χ₁ ≠ 0 ∧ discreteIntegral μ χ₂ ≠ 0 ∧
           Continuous χ₁ ∧ Continuous χ₂ ∧
           f = (fun x ↦
             (1 / (2 * α)) *
               (χ₁ x * discreteIntegral μ χ₁ - χ₂ x * discreteIntegral μ χ₂)) ∧
           g = (fun x ↦
             (1 / 2) *
               (χ₁ x * discreteIntegral μ χ₁ + χ₂ x * discreteIntegral μ χ₂))) ∨
       (∃ (χ φ : S → ℂ),
           IsExponential χ ∧ IsSpecialSineAdd χ φ ∧ φ ≠ 0 ∧
           χ ∘ σ = χ ∧ discreteIntegral μ χ ≠ 0 ∧ discreteIntegral μ φ = 0 ∧ φ ∘ σ = φ ∧
           Continuous χ ∧ Continuous φ ∧
           f = φ ∧ g = (fun x ↦ χ x * discreteIntegral μ χ)) ∨
       (∃ (χ Φ : S → ℂ),
           IsExponential χ ∧ IsSpecialIntegralKannappanSineAdd σ μ χ Φ ∧ Φ ≠ 0 ∧
           discreteIntegral μ χ ≠ 0 ∧ χ ∘ σ = χ ∧
           Continuous χ ∧ Continuous Φ ∧
           f = Φ ∧ g = (fun x ↦ χ x * discreteIntegral μ χ))) := by
  have hq : ∃ q : S, f q ≠ 0 := by
    by_contra h
    push Not at h
    exact hf_ne (funext h)
  obtain ⟨q, hq⟩ := hq
  have hg_cont : Continuous g := by
    have heq : g = fun x ↦
        (discreteIntegral μ (fun t ↦ f (x * σ q * t)) - f x * g q) / f q := by
      funext x
      have h := hfg x q
      rw [eq_div_iff hq]
      linear_combination -h
    rw [heq]
    refine ((continuous_discreteIntegral μ fun t _ ↦ ?_).sub
      (hf_cont.mul continuous_const)).div_const _
    exact hf_cont.comp ((continuous_id.mul continuous_const).mul continuous_const)
  refine ⟨hg_cont, ?_⟩
  rcases (theorem_4_4 hσ f g).mp hfg with
    hf0 | ⟨_, hg0, hzero⟩ | ⟨δ, χ, hδ, hχ, hχ_inv, hI_ne, hfeq, hgeq⟩ |
    ⟨α, χ₁, χ₂, hα, hχ₁, hχ₂, hχ_ne, hχ₁_inv, hχ₂_inv, hI₁_ne, hI₂_ne, hfeq, hgeq⟩ |
    ⟨χ, φ, hχ, hφ, hφ_ne, hχ_inv, hI_ne, hφ_int, hφ_inv, hfeq, hgeq⟩ |
    ⟨χ, Φ, hχ, hΦ, hΦ_ne, hI_ne, hχ_inv, hfeq, hgeq⟩
  · exact absurd hf0 hf_ne
  · exact Or.inl ⟨hg0, hzero⟩
  · right; left
    have hχ_cont : Continuous χ := by
      have heq : χ = fun x ↦ (2 / discreteIntegral μ χ) * g x := by
        funext x
        rw [hgeq]
        field_simp [hI_ne]
      rw [heq]
      exact continuous_const.mul hg_cont
    exact ⟨δ, χ, hδ, hχ, hχ_inv, hI_ne, hχ_cont, hfeq, hgeq⟩
  · right; right; left
    have hlin_cont : Continuous (fun x ↦
        (discreteIntegral μ χ₁ / 2) * χ₁ x + (discreteIntegral μ χ₂ / 2) * χ₂ x) := by
      have heq : (fun x ↦
          (discreteIntegral μ χ₁ / 2) * χ₁ x + (discreteIntegral μ χ₂ / 2) * χ₂ x) = g := by
        funext x
        rw [hgeq]
        ring
      rw [heq]
      exact hg_cont
    obtain ⟨hχ₁_cont, hχ₂_cont⟩ := continuous_exponentials_of_linearComb hχ₁ hχ₂ hχ_ne
      (div_ne_zero hI₁_ne (by norm_num)) (div_ne_zero hI₂_ne (by norm_num)) hlin_cont
    exact ⟨α, χ₁, χ₂, hα, hχ₁, hχ₂, hχ_ne, hχ₁_inv, hχ₂_inv, hI₁_ne, hI₂_ne,
      hχ₁_cont, hχ₂_cont, hfeq, hgeq⟩
  · right; right; right; left
    have hχ_cont : Continuous χ := by
      have heq : χ = fun x ↦ g x / discreteIntegral μ χ := by
        funext x
        rw [hgeq]
        field_simp [hI_ne]
      rw [heq]
      exact hg_cont.div_const _
    have hφ_cont : Continuous φ := by
      rw [← hfeq]
      exact hf_cont
    exact ⟨χ, φ, hχ, hφ, hφ_ne, hχ_inv, hI_ne, hφ_int, hφ_inv, hχ_cont, hφ_cont, hfeq, hgeq⟩
  · right; right; right; right
    have hχ_cont : Continuous χ := by
      have heq : χ = fun x ↦ g x / discreteIntegral μ χ := by
        funext x
        rw [hgeq]
        field_simp [hI_ne]
      rw [heq]
      exact hg_cont.div_const _
    have hΦ_cont : Continuous Φ := by
      rw [← hfeq]
      exact hf_cont
    exact ⟨χ, Φ, hχ, hΦ, hΦ_ne, hI_ne, hχ_inv, hχ_cont, hΦ_cont, hfeq, hgeq⟩

end Theorem44

end Papers.arxiv_2504_21057

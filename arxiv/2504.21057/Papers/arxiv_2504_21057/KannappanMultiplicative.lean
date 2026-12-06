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

public import Papers.arxiv_2504_21057.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Integral Kannappan Multiplicative Functional Equation on Semigroups

This module formalizes Section 3, Proposition 3.1 of Ajebbar, Elqorachi, and Jafar
(`arXiv:2504.21057v1`), characterizing all complex-valued solutions `f : S → ℂ` of
`\int_S f(x\sigma(y)t) \, d\mu(t) = f(x)f(y)` on a semigroup `S` with an involutive automorphism
`\sigma` and discrete complex measure `\mu`.

## Main declarations

- `Papers.arxiv_2504_21057.IsIntegralKannappanMul`: predicate for
  `\int_S f(x\sigma(y)t) \, d\mu(t) = f(x)f(y)`.
- `Papers.arxiv_2504_21057.proposition_3_1_a`: equivalence
  `\int_S f(t) \, d\mu(t) \neq 0 \iff f \neq 0` (Proposition 3.1(a)).
- `Papers.arxiv_2504_21057.proposition_3_1_b`: representation
  `f = (\int_S \chi(t) \, d\mu(t)) \chi` with `\chi` multiplicative and `\chi \circ \sigma = \chi`
  (Proposition 3.1(b)).
- `Papers.arxiv_2504_21057.proposition_3_1_b_ne_zero`: exponential specialization when `f \neq 0`.
- `Papers.arxiv_2504_21057.proposition_3_1_converse`: converse verification that every such
  `(\int_S \chi(t) \, d\mu(t)) \chi` solves Eq. `3.1`.
- `Papers.arxiv_2504_21057.proposition_3_1`: complete statement of Proposition 3.1.

## Source correspondence

- Section 3, Proposition 3.1, Eq. `3.1`,
  `integral_kannappan-sine.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_21057

section Proposition31

variable {S : Type*} [Semigroup S]

/-- The integral Kannappan multiplicative functional equation
`\int_S f(x\sigma(y)t) \, d\mu(t) = f(x)f(y)` on a semigroup `S` (Eq. `3.1`). -/
@[expose, nolint defsWithUnderscore]
def IsIntegralKannappanMul (σ : S ≃* S) (μ : S →₀ ℂ) (f : S → ℂ) : Prop :=
  ∀ x y : S, discreteIntegral μ (fun t ↦ f (x * σ y * t)) = f x * f y

theorem isIntegralKannappanMul_def (σ : S ≃* S) (μ : S →₀ ℂ) (f : S → ℂ) :
    IsIntegralKannappanMul σ μ f ↔
      ∀ x y : S, discreteIntegral μ (fun t ↦ f (x * σ y * t)) = f x * f y :=
  Iff.rfl

/-- Proposition 3.1(a): For a solution `f : S → ℂ` of Eq. `3.1`,
`\int_S f(t) \, d\mu(t) \neq 0` if and only if `f \neq 0`. -/
theorem proposition_3_1_a {σ : S ≃* S} {μ : S →₀ ℂ}
    {f : S → ℂ} (hf : IsIntegralKannappanMul σ μ f) :
    discreteIntegral μ f ≠ 0 ↔ f ≠ 0 := by
  constructor
  · intro hint hzero
    subst hzero
    exact hint (discreteIntegral_zero_fun μ)
  · intro hf_ne hint
    apply hf_ne
    have hsq : ∀ x : S, (discreteIntegral μ (fun k ↦ f (x * k))) ^ 2 = 0 := by
      intro x
      have h1 :
          discreteIntegral μ (fun s ↦ discreteIntegral μ (fun k ↦
            discreteIntegral μ (fun t ↦ f (x * s * σ (x * k) * t)))) =
            (discreteIntegral μ (fun k ↦ f (x * k))) ^ 2 := by
        have hinner : ∀ s k : S,
            discreteIntegral μ (fun t ↦ f (x * s * σ (x * k) * t)) = f (x * s) * f (x * k) :=
          fun s k ↦ hf (x * s) (x * k)
        simp_rw [hinner, discreteIntegral_const_mul, discreteIntegral_mul_const, sq]
      have h2 :
          discreteIntegral μ (fun s ↦ discreteIntegral μ (fun k ↦
            discreteIntegral μ (fun t ↦ f (x * s * σ (x * k) * t)))) = 0 := by
        have hinner : ∀ s k : S,
            discreteIntegral μ (fun t ↦ f (x * s * σ (x * k) * t)) =
              f (x * s * σ x) * f k := by
          intro s k
          have heq : (fun t ↦ f (x * s * σ (x * k) * t)) =
              (fun t ↦ f (x * s * σ x * σ k * t)) := by
            funext t
            rw [map_mul, ← mul_assoc (x * s)]
          rw [heq]
          exact hf (x * s * σ x) k
        simp_rw [hinner, discreteIntegral_const_mul, hint, mul_zero, discreteIntegral_zero_fun]
      rw [← h1, h2]
    have h0 : ∀ z : S, discreteIntegral μ (fun t ↦ f (z * t)) = 0 := by
      intro z
      have hsqz := hsq z
      rw [sq] at hsqz
      exact mul_self_eq_zero.mp hsqz
    funext x
    have hxx : f x * f x = 0 := by
      rw [← hf x x]
      exact h0 (x * σ x)
    exact mul_self_eq_zero.mp hxx

/-- Non-zero specialization of Proposition 3.1(b): when `f \neq 0` solves Eq. `3.1`, there exists
an exponential `\chi` with `\chi \circ \sigma = \chi`, `\int_S \chi(t) \, d\mu(t) \neq 0`, and
`f = (\int_S \chi(t) \, d\mu(t)) \chi`. -/
theorem proposition_3_1_b_ne_zero {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ}
    {f : S → ℂ} (hf : IsIntegralKannappanMul σ μ f) (hf_ne : f ≠ 0) :
    ∃ χ : S → ℂ, IsExponential χ ∧ χ ∘ σ = χ ∧ discreteIntegral μ χ ≠ 0 ∧
      f = fun x ↦ discreteIntegral μ χ * χ x := by
  have hint : discreteIntegral μ f ≠ 0 := (proposition_3_1_a hf).mpr hf_ne
  have hx₀ : ∃ x₀ : S, f x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hf_ne (funext h)
  obtain ⟨x₀, hx₀⟩ := hx₀
  have hkey : ∀ x y z : S,
      f (x * σ y) * discreteIntegral μ (fun s ↦ f (z * s)) =
        f (x * σ (y * z)) * discreteIntegral μ f := by
    intro x y z
    have h1 :
        discreteIntegral μ (fun s ↦ discreteIntegral μ (fun t ↦ f (x * σ (y * z * s) * t))) =
          f (x * σ y) * discreteIntegral μ (fun s ↦ f (z * s)) := by
      have hinner : ∀ s : S,
          discreteIntegral μ (fun t ↦ f (x * σ (y * z * s) * t)) =
            f (x * σ y) * f (z * s) := by
        intro s
        have heq : (fun t ↦ f (x * σ (y * z * s) * t)) =
            (fun t ↦ f (x * σ y * σ (z * s) * t)) := by
          funext t
          rw [mul_assoc y z s, map_mul, mul_assoc x (σ y)]
        rw [heq]
        exact hf (x * σ y) (z * s)
      simp_rw [hinner, discreteIntegral_const_mul]
    have h2 :
        discreteIntegral μ (fun s ↦ discreteIntegral μ (fun t ↦ f (x * σ (y * z * s) * t))) =
          f (x * σ (y * z)) * discreteIntegral μ f := by
      have hinner : ∀ s : S,
          discreteIntegral μ (fun t ↦ f (x * σ (y * z * s) * t)) =
            f (x * σ (y * z)) * f s := by
        intro s
        have heq : (fun t ↦ f (x * σ (y * z * s) * t)) =
            (fun t ↦ f (x * σ (y * z) * σ s * t)) := by
          funext t
          rw [map_mul, mul_assoc x (σ (y * z))]
        rw [heq]
        exact hf (x * σ (y * z)) s
      simp_rw [hinner, discreteIntegral_const_mul]
    rw [← h1, h2]
  set I₂ : ℂ := discreteIntegral μ (fun k ↦ discreteIntegral μ (fun s ↦ f (σ k * s)))
  have h09 : ∀ x y : S, f (x * σ y) * I₂ = f x * f y * discreteIntegral μ f := by
    intro x y
    have hfn :
        (fun k ↦ f (x * σ y) * discreteIntegral μ (fun s ↦ f (σ k * s))) =
          (fun k ↦ f (x * σ (y * σ k)) * discreteIntegral μ f) :=
      funext fun k ↦ hkey x y (σ k)
    have hsum :
        discreteIntegral μ (fun k ↦ f (x * σ y) * discreteIntegral μ (fun s ↦ f (σ k * s))) =
          discreteIntegral μ (fun k ↦ f (x * σ (y * σ k)) * discreteIntegral μ f) :=
      congr_arg (discreteIntegral μ) hfn
    rw [discreteIntegral_const_mul, discreteIntegral_mul_const] at hsum
    have hinner : discreteIntegral μ (fun k ↦ f (x * σ (y * σ k))) = f x * f y := by
      have heq : (fun k ↦ f (x * σ (y * σ k))) = (fun k ↦ f (x * σ y * k)) := by
        funext k
        rw [map_mul, hσ k, mul_assoc x (σ y)]
      rw [heq]
      exact hf x y
    rw [hinner] at hsum
    exact hsum
  have hI₂ : I₂ ≠ 0 := by
    intro hzero
    have h := h09 x₀ x₀
    rw [hzero, mul_zero] at h
    rcases mul_eq_zero.mp h.symm with hfx | hmu
    · rcases mul_eq_zero.mp hfx with h1 | h1
      · exact hx₀ h1
      · exact hx₀ h1
    · exact hint hmu
  set α : ℂ := discreteIntegral μ f / I₂
  have hα : α ≠ 0 := div_ne_zero hint hI₂
  have h333 : ∀ x y : S, f (x * σ y) = α * f x * f y := by
    intro x y
    have h := h09 x y
    dsimp [α]
    field_simp [hI₂]
    linear_combination h
  have hmul_f : ∀ y z : S, f (y * z) = α * f y * f z := by
    intro y z
    have h1 := h333 x₀ (y * z)
    have h2 : f (x₀ * σ (y * z)) = α * (α * f x₀ * f y) * f z := by
      rw [map_mul, ← mul_assoc x₀ (σ y) (σ z), h333 (x₀ * σ y) z, h333 x₀ y]
    rw [h1] at h2
    have hdiff : α * f x₀ * (f (y * z) - α * f y * f z) = 0 := by
      linear_combination h2
    rcases mul_eq_zero.mp hdiff with hαx | hsub
    · rcases mul_eq_zero.mp hαx with hα0 | hx0
      · exact absurd hα0 hα
      · exact absurd hx0 hx₀
    · exact sub_eq_zero.mp hsub
  let χ : S → ℂ := fun x ↦ α * f x
  have hχ_mul : IsMultiplicative χ := by
    intro y z
    dsimp [χ]
    rw [hmul_f y z]
    ring
  have hχ_ne : χ ≠ 0 := by
    intro hzero
    have h := congr_fun hzero x₀
    dsimp [χ] at h
    rcases mul_eq_zero.mp h with hα0 | hx0
    · exact hα hα0
    · exact hx₀ hx0
  have hχ_exp : IsExponential χ := ⟨hχ_mul, hχ_ne⟩
  have hχ_inv : χ ∘ σ = χ := by
    funext y
    dsimp [χ]
    have h1 := h333 x₀ y
    have h2 : α * f (x₀ * σ y) = χ x₀ * χ (σ y) := by
      have hm := hχ_mul x₀ (σ y)
      dsimp [χ] at hm
      exact hm
    rw [h1] at h2
    have hdiff : α * f x₀ * (α * f (σ y) - α * f y) = 0 := by
      linear_combination -h2
    rcases mul_eq_zero.mp hdiff with hαx | hsub
    · rcases mul_eq_zero.mp hαx with hα0 | hx0
      · exact absurd hα0 hα
      · exact absurd hx0 hx₀
    · exact sub_eq_zero.mp hsub
  have hint_χ : discreteIntegral μ χ = 1 / α := by
    have h := hf x₀ x₀
    have hlhs : discreteIntegral μ (fun t ↦ f (x₀ * σ x₀ * t)) =
        (f x₀ * f x₀ * α) * discreteIntegral μ χ := by
      have heq : (fun t ↦ f (x₀ * σ x₀ * t)) =
          (fun t ↦ (f x₀ * f x₀ * α) * χ t) := by
        funext t
        have h1 : χ (x₀ * σ x₀ * t) = χ x₀ * χ (σ x₀) * χ t := by
          rw [hχ_mul, hχ_mul]
        have hσx₀ : χ (σ x₀) = χ x₀ := congr_fun hχ_inv x₀
        rw [hσx₀] at h1
        dsimp [χ] at h1 ⊢
        have hdiff : α * (f (x₀ * σ x₀ * t) - (f x₀ * f x₀ * α) * (α * f t)) = 0 := by
          linear_combination h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hα)
      rw [heq, discreteIntegral_const_mul]
    rw [hlhs] at h
    have hdiff : f x₀ * f x₀ * (α * discreteIntegral μ χ - 1) = 0 := by
      linear_combination h
    have h1 : α * discreteIntegral μ χ = 1 := by
      rcases mul_eq_zero.mp hdiff with hxx | hsub
      · rcases mul_eq_zero.mp hxx with h0 | h0
        · exact absurd h0 hx₀
        · exact absurd h0 hx₀
      · exact sub_eq_zero.mp hsub
    field_simp [hα]
    rw [mul_comm]
    exact h1
  refine ⟨χ, hχ_exp, hχ_inv, ?_, ?_⟩
  · rw [hint_χ]
    exact one_div_ne_zero hα
  · funext x
    rw [hint_χ]
    dsimp [χ]
    field_simp [hα]

/-- Proposition 3.1(b): Every solution `f : S → ℂ` of Eq. `3.1` has the form
`f = (\int_S \chi(t) \, d\mu(t)) \chi` for some multiplicative function `\chi : S → ℂ` with
`\chi \circ \sigma = \chi`. -/
theorem proposition_3_1_b {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ}
    {f : S → ℂ} (hf : IsIntegralKannappanMul σ μ f) :
    ∃ χ : S → ℂ, IsMultiplicative χ ∧ χ ∘ σ = χ ∧
      f = fun x ↦ discreteIntegral μ χ * χ x := by
  by_cases hf_ne : f = 0
  · subst hf_ne
    refine ⟨0, fun _ _ ↦ by simp, rfl, ?_⟩
    funext x
    simp
  · obtain ⟨χ, hχ_exp, hχ_inv, _, hfeq⟩ := proposition_3_1_b_ne_zero hσ hf hf_ne
    exact ⟨χ, hχ_exp.1, hχ_inv, hfeq⟩

/-- Converse of Proposition 3.1: if `\chi : S → ℂ` is multiplicative and `\chi \circ \sigma = \chi`,
then `f = (\int_S \chi(t) \, d\mu(t)) \chi` solves Eq. `3.1`. -/
theorem proposition_3_1_converse {σ : S ≃* S} {μ : S →₀ ℂ}
    {χ : S → ℂ} (hχ : IsMultiplicative χ) (hχ_inv : χ ∘ σ = χ) :
    IsIntegralKannappanMul σ μ (fun x ↦ discreteIntegral μ χ * χ x) := by
  intro x y
  have hσy : χ (σ y) = χ y := congr_fun hχ_inv y
  have heq : (fun t ↦ discreteIntegral μ χ * χ (x * σ y * t)) =
      (fun t ↦ (discreteIntegral μ χ * χ x * χ y) * χ t) := by
    funext t
    rw [hχ, hχ, hσy]
    ring
  rw [heq, discreteIntegral_const_mul]
  ring

/-- Complete statement of Proposition 3.1: characterization of all solutions of
`\int_S f(x\sigma(y)t) \, d\mu(t) = f(x)f(y)`. -/
theorem proposition_3_1 {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ}
    (f : S → ℂ) :
    IsIntegralKannappanMul σ μ f ↔
      ∃ χ : S → ℂ, IsMultiplicative χ ∧ χ ∘ σ = χ ∧
        f = fun x ↦ discreteIntegral μ χ * χ x := by
  constructor
  · exact proposition_3_1_b hσ
  · rintro ⟨χ, hχ, hχ_inv, rfl⟩
    exact proposition_3_1_converse hχ hχ_inv

end Proposition31

end Papers.arxiv_2504_21057

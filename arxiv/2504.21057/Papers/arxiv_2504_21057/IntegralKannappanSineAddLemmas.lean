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

public import Papers.arxiv_2504_21057.KannappanMultiplicative
public import Papers.arxiv_2504_21057.SineAdditionLaw

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Auxiliary Lemmas for the Integral Kannappan–Sine Addition Law

This module formalizes Lemmas 4.1, 4.2, and 4.3 from
Section 4 of Ajebbar, Elqorachi, and Jafar (`arXiv:2504.21057v1`), establishing fundamental
discrete-integral identities and non-vanishing properties for solutions `f, g : S → ℂ` of
`\int_S f(x\sigma(y)t) \, d\mu(t) = f(x)g(y) + f(y)g(x)` on a semigroup `S` with an involutive
automorphism `\sigma : S \simeq* S`.

## Main declarations

- `Papers.arxiv_2504_21057.lemma_4_1_i`, `Papers.arxiv_2504_21057.lemma_4_1_ii`,
  `Papers.arxiv_2504_21057.lemma_4_1`: algebraic identities for solutions of Eq. `1.8` in the
  cases `\int_S f \, d\mu = 0` and `\int_S f \, d\mu \neq 0` (Lemma 4.1).
- `Papers.arxiv_2504_21057.lemma_4_2_i`, `Papers.arxiv_2504_21057.lemma_4_2_ii`,
  `Papers.arxiv_2504_21057.lemma_4_2`: non-vanishing integral properties for linearly independent
  solutions with `\int_S f \, d\mu = 0` (Lemma 4.2).
- `Papers.arxiv_2504_21057.lemma_4_3_i`, `Papers.arxiv_2504_21057.lemma_4_3_ii`,
  `Papers.arxiv_2504_21057.lemma_4_3`: double-integral symmetries and vanishing criteria for
  linearly independent solutions with `\int_S f \, d\mu = 0` (Lemma 4.3).

## Source correspondence

- Section 4 (`Solution of Eq. 1.8`), Lemmas 4.1–4.3,
  `integral_kannappan-sine.tex:421-562`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_21057

section LinearIndependenceSymm

variable {S : Type*}

private theorem not_linearIndependent_of_symm_mul {f g : S → ℂ}
    (hsymm : ∀ x y : S, f x * g y + f y * g x = 0) :
    ¬ LinearIndependent ℂ ![f, g] := by
  intro hind
  obtain ⟨x₀, hx₀⟩ := linearIndependent_exists_left_ne_zero hind
  have hxx : f x₀ * g x₀ = 0 := by
    have h := hsymm x₀ x₀
    have h2 : 2 * (f x₀ * g x₀) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hgx₀ : g x₀ = 0 := (mul_eq_zero.mp hxx).resolve_left hx₀
  have hg0 : g = 0 := funext fun y ↦ by
    have h := hsymm x₀ y
    rw [hgx₀, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hx₀
  exact linearIndependent_right_ne_zero hind hg0

end LinearIndependenceSymm

section Section4Lemmas

variable {S : Type*} [Semigroup S]

/-- Lemma 4.1(i): If `f, g : S → ℂ` solve Eq. `1.8` and `\int_S f(t) \, d\mu(t) = 0`, then for
all `x, y \in S`,
`f(x\sigma(y)) \int_S \int_S g(\sigma(t)s) \, d\mu(s) \, d\mu(t) =
  (f(x)g(y) + f(y)g(x)) \int_S g(s) \, d\mu(s) -
    g(x\sigma(y)) \int_S \int_S f(\sigma(t)s) \, d\mu(s) \, d\mu(t)`. -/
theorem lemma_4_1_i {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ}
    {f g : S → ℂ} (hfg : IsIntegralKannappanSineAdd σ μ f g)
    (hf0 : discreteIntegral μ f = 0) (x y : S) :
    f (x * σ y) * discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ g (σ t * s))) =
      (f x * g y + f y * g x) * discreteIntegral μ g -
        g (x * σ y) * discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (σ t * s))) := by
  have h1 :
      discreteIntegral μ (fun k ↦ discreteIntegral μ (fun s ↦
        discreteIntegral μ (fun t ↦ f (x * σ (y * σ k) * σ s * t)))) =
        (f x * g y + f y * g x) * discreteIntegral μ g := by
    have hinner : ∀ k s : S,
        discreteIntegral μ (fun t ↦ f (x * σ (y * σ k) * σ s * t)) =
          f (x * σ (y * σ k)) * g s + f s * g (x * σ (y * σ k)) :=
      fun k s ↦ hfg (x * σ (y * σ k)) s
    simp_rw [hinner, discreteIntegral_add_fun, discreteIntegral_const_mul,
      discreteIntegral_mul_const, hf0, zero_mul, discreteIntegral_zero_fun]
    have hfn : (fun k ↦ f (x * σ (y * σ k))) = (fun k ↦ f (x * σ y * k)) := by
      funext k
      rw [map_mul, hσ k, mul_assoc x (σ y)]
    rw [hfn, hfg x y]
    ring
  have h2 :
      discreteIntegral μ (fun k ↦ discreteIntegral μ (fun s ↦
        discreteIntegral μ (fun t ↦ f (x * σ (y * σ k) * σ s * t)))) =
        f (x * σ y) * discreteIntegral μ (fun k ↦ discreteIntegral μ (fun s ↦ g (σ k * s))) +
          g (x * σ y) *
            discreteIntegral μ (fun k ↦ discreteIntegral μ (fun s ↦ f (σ k * s))) := by
    have hinner : ∀ k s : S,
        discreteIntegral μ (fun t ↦ f (x * σ (y * σ k) * σ s * t)) =
          f (x * σ y) * g (σ k * s) + f (σ k * s) * g (x * σ y) := by
      intro k s
      have heq : (fun t ↦ f (x * σ (y * σ k) * σ s * t)) =
          (fun t ↦ f (x * σ y * σ (σ k * s) * t)) := by
        funext t
        rw [map_mul (σ) y (σ k), hσ k, map_mul (σ) (σ k) s, hσ k]
        exact congr_arg f (by simp only [mul_assoc])
      rw [heq]
      exact hfg (x * σ y) (σ k * s)
    simp_rw [hinner, discreteIntegral_add_fun, discreteIntegral_const_mul,
      discreteIntegral_mul_const]
    ring
  have heq := h1.symm.trans h2
  linear_combination -heq

/-- Lemma 4.1(ii): If `f, g : S → ℂ` solve Eq. `1.8` and `\int_S f(t) \, d\mu(t) \neq 0`, then
there exists `\alpha \in \mathbb{C}` such that
`\int_S g(x\sigma(y)t) \, d\mu(t) = g(x)g(y) + \alpha^2 f(x)f(y)` for all `x, y \in S`. -/
theorem lemma_4_1_ii {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ}
    {f g : S → ℂ} (hfg : IsIntegralKannappanSineAdd σ μ f g)
    (hf0 : discreteIntegral μ f ≠ 0) :
    ∃ α : ℂ, ∀ x y : S,
      discreteIntegral μ (fun t ↦ g (x * σ y * t)) = g x * g y + α ^ 2 * f x * f y := by
  have hrel : ∀ x y : S,
      discreteIntegral μ f * (discreteIntegral μ (fun t ↦ g (x * σ y * t)) - g x * g y) =
        f x * (discreteIntegral μ (fun s ↦ discreteIntegral μ (fun t ↦ g (y * σ s * t))) -
          g y * discreteIntegral μ g) := by
    intro x y
    have h1 :
        discreteIntegral μ (fun s ↦ discreteIntegral μ (fun k ↦
          discreteIntegral μ (fun t ↦ f (x * σ (y * σ s * k) * t)))) =
          f x * discreteIntegral μ (fun s ↦ discreteIntegral μ (fun k ↦ g (y * σ s * k))) +
            g x * (f y * discreteIntegral μ g + discreteIntegral μ f * g y) := by
      have hinner : ∀ s k : S,
          discreteIntegral μ (fun t ↦ f (x * σ (y * σ s * k) * t)) =
            f x * g (y * σ s * k) + f (y * σ s * k) * g x :=
        fun s k ↦ hfg x (y * σ s * k)
      simp_rw [hinner, discreteIntegral_add_fun, discreteIntegral_const_mul,
        discreteIntegral_mul_const, hfg y, discreteIntegral_add_fun,
        discreteIntegral_const_mul, discreteIntegral_mul_const]
      ring
    have h2 :
        discreteIntegral μ (fun s ↦ discreteIntegral μ (fun k ↦
          discreteIntegral μ (fun t ↦ f (x * σ (y * σ s * k) * t)))) =
          (f x * g y + f y * g x) * discreteIntegral μ g +
            discreteIntegral μ f * discreteIntegral μ (fun s ↦ g (x * σ y * s)) := by
      have hinner : ∀ s k : S,
          discreteIntegral μ (fun t ↦ f (x * σ (y * σ s * k) * t)) =
            f (x * σ (y * σ s)) * g k + f k * g (x * σ (y * σ s)) := by
        intro s k
        have heq : (fun t ↦ f (x * σ (y * σ s * k) * t)) =
            (fun t ↦ f (x * σ (y * σ s) * σ k * t)) := by
          funext t
          rw [map_mul (σ) (y * σ s) k]
          exact congr_arg f (by simp only [mul_assoc])
        rw [heq]
        exact hfg (x * σ (y * σ s)) k
      have hfnf : ∀ s : S, f (x * σ (y * σ s)) = f (x * σ y * s) := fun s ↦ by
        rw [map_mul, hσ s, mul_assoc x (σ y)]
      have hfng : ∀ s : S, g (x * σ (y * σ s)) = g (x * σ y * s) := fun s ↦ by
        rw [map_mul, hσ s, mul_assoc x (σ y)]
      simp_rw [hinner, hfnf, hfng, discreteIntegral_add_fun, discreteIntegral_const_mul,
        discreteIntegral_mul_const, hfg x y, discreteIntegral_const_mul]
    have heq := h1.symm.trans h2
    linear_combination -heq
  obtain ⟨ψ, hψ_def⟩ : ∃ ψ : S → ℂ, ψ = fun y ↦
      (discreteIntegral μ (fun s ↦ discreteIntegral μ (fun t ↦ g (y * σ s * t))) -
        g y * discreteIntegral μ g) / discreteIntegral μ f :=
    ⟨_, rfl⟩
  have hψ_pt : ∀ y : S, ψ y =
      (discreteIntegral μ (fun s ↦ discreteIntegral μ (fun t ↦ g (y * σ s * t))) -
        g y * discreteIntegral μ g) / discreteIntegral μ f :=
    fun y ↦ congr_fun hψ_def y
  have hψ : ∀ x y : S,
      discreteIntegral μ (fun t ↦ g (x * σ y * t)) - g x * g y = f x * ψ y := by
    intro x y
    have h := hrel x y
    rw [hψ_pt y]
    field_simp [hf0]
    rw [mul_comm] at h
    exact h
  have hψ_prop : ∀ x : S, f x * discreteIntegral μ ψ = ψ x * discreteIntegral μ f := by
    intro x
    have hfn : (fun s ↦ discreteIntegral μ (fun t ↦ g (x * σ s * t)) - g x * g s) =
        (fun s ↦ f x * ψ s) :=
      funext fun s ↦ hψ x s
    have hsum := congr_arg (discreteIntegral μ) hfn
    rw [discreteIntegral_sub_fun, discreteIntegral_const_mul, discreteIntegral_const_mul] at hsum
    rw [hψ_pt x]
    field_simp [hf0]
    linear_combination -hsum
  obtain ⟨ξ, hξ_def⟩ : ∃ ξ : ℂ, ξ = discreteIntegral μ ψ / discreteIntegral μ f := ⟨_, rfl⟩
  have hψ_eq : ∀ x : S, ψ x = ξ * f x := by
    intro x
    have h := hψ_prop x
    rw [hξ_def]
    field_simp [hf0]
    linear_combination -h
  obtain ⟨α, hα_sq⟩ := exists_complex_sq ξ
  refine ⟨α, fun x y ↦ ?_⟩
  have h := hψ x y
  rw [hψ_eq y, ← hα_sq] at h
  linear_combination h

/-- Lemma 4.1: Combined statement of Lemma 4.1(i) and Lemma 4.1(ii). -/
theorem lemma_4_1 {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ}
    {f g : S → ℂ} (hfg : IsIntegralKannappanSineAdd σ μ f g) :
    (discreteIntegral μ f = 0 → ∀ x y : S,
      f (x * σ y) * discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ g (σ t * s))) =
        (f x * g y + f y * g x) * discreteIntegral μ g -
          g (x * σ y) *
            discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (σ t * s)))) ∧
    (discreteIntegral μ f ≠ 0 → ∃ α : ℂ, ∀ x y : S,
      discreteIntegral μ (fun t ↦ g (x * σ y * t)) = g x * g y + α ^ 2 * f x * f y) :=
  ⟨lemma_4_1_i hσ hfg, lemma_4_1_ii hσ hfg⟩

/-- Lemma 4.2(i): If `f, g : S → ℂ` are linearly independent solutions of Eq. `1.8` with
`\int_S f(t) \, d\mu(t) = 0`, then `\int_S g(t) \, d\mu(t) \neq 0`. -/
theorem lemma_4_2_i {σ : S ≃* S} {μ : S →₀ ℂ}
    {f g : S → ℂ} (hfg : IsIntegralKannappanSineAdd σ μ f g)
    (hf0 : discreteIntegral μ f = 0) (hind : LinearIndependent ℂ ![f, g]) :
    discreteIntegral μ g ≠ 0 := by
  intro hg0
  have hzero_f : ∀ y : S, discreteIntegral μ (fun s ↦ f (y * s)) = 0 := by
    intro y
    have hrel : ∀ x : S,
        discreteIntegral μ (fun s ↦ g (y * s)) * f x +
          discreteIntegral μ (fun s ↦ f (y * s)) * g x = 0 := by
      intro x
      have h1 :
          discreteIntegral μ (fun s ↦ discreteIntegral μ (fun t ↦ f (x * σ (y * s) * t))) =
            discreteIntegral μ (fun s ↦ g (y * s)) * f x +
              discreteIntegral μ (fun s ↦ f (y * s)) * g x := by
        have hinner : ∀ s : S,
            discreteIntegral μ (fun t ↦ f (x * σ (y * s) * t)) =
              f x * g (y * s) + f (y * s) * g x :=
          fun s ↦ hfg x (y * s)
        simp_rw [hinner, discreteIntegral_add_fun, discreteIntegral_const_mul,
          discreteIntegral_mul_const]
        ring
      have h2 :
          discreteIntegral μ (fun s ↦ discreteIntegral μ (fun t ↦ f (x * σ (y * s) * t))) = 0 := by
        have hinner : ∀ s : S,
            discreteIntegral μ (fun t ↦ f (x * σ (y * s) * t)) =
              f (x * σ y) * g s + f s * g (x * σ y) := by
          intro s
          have heq : (fun t ↦ f (x * σ (y * s) * t)) = (fun t ↦ f (x * σ y * σ s * t)) := by
            funext t
            rw [map_mul (σ) y s]
            exact congr_arg f (by simp only [mul_assoc])
          rw [heq]
          exact hfg (x * σ y) s
        simp_rw [hinner, discreteIntegral_add_fun, discreteIntegral_const_mul,
          discreteIntegral_mul_const, hg0, hf0, mul_zero, zero_mul, add_zero]
      exact h1.symm.trans h2
    exact (linearIndependent_pair_pointwise_iff.mp hind _ _ hrel).2
  apply not_linearIndependent_of_symm_mul _ hind
  intro x y
  rw [← hfg x y]
  exact hzero_f (x * σ y)

/-- Lemma 4.2(ii): If `f, g : S → ℂ` are linearly independent solutions of Eq. `1.8` with
`\int_S f(t) \, d\mu(t) = 0` and `\int_S \int_S g(\sigma(t)s) \, d\mu(s) \, d\mu(t) = 0`, then
`\int_S \int_S f(\sigma(t)s) \, d\mu(s) \, d\mu(t) \neq 0`. -/
theorem lemma_4_2_ii {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ}
    {f g : S → ℂ} (hfg : IsIntegralKannappanSineAdd σ μ f g)
    (hf0 : discreteIntegral μ f = 0) (hind : LinearIndependent ℂ ![f, g])
    (hg2 : discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ g (σ t * s))) = 0) :
    discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (σ t * s))) ≠ 0 := by
  intro hf2
  have hg0 : discreteIntegral μ g ≠ 0 := lemma_4_2_i hfg hf0 hind
  apply not_linearIndependent_of_symm_mul _ hind
  intro x y
  have h := lemma_4_1_i hσ hfg hf0 x y
  rw [hg2, hf2, mul_zero, mul_zero, sub_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_right hg0

/-- Lemma 4.2: Combined statement of Lemma 4.2(i) and Lemma 4.2(ii). -/
theorem lemma_4_2 {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ}
    {f g : S → ℂ} (hfg : IsIntegralKannappanSineAdd σ μ f g)
    (hf0 : discreteIntegral μ f = 0) (hind : LinearIndependent ℂ ![f, g]) :
    discreteIntegral μ g ≠ 0 ∧
      (discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ g (σ t * s))) = 0 →
        discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (σ t * s))) ≠ 0) :=
  ⟨lemma_4_2_i hfg hf0 hind, lemma_4_2_ii hσ hfg hf0 hind⟩

/-- Lemma 4.3(i): If `f, g : S → ℂ` are linearly independent solutions of Eq. `1.8` with
`\int_S f(t) \, d\mu(t) = 0`, then
`\int_S \int_S f(ts) \, d\mu(s) \, d\mu(t) = \int_S \int_S f(\sigma(t)s) \, d\mu(s) \, d\mu(t) =
  \int_S \int_S f(s\sigma(t)) \, d\mu(t) \, d\mu(s)`. -/
theorem lemma_4_3_i {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ}
    {f g : S → ℂ} (hfg : IsIntegralKannappanSineAdd σ μ f g)
    (hf0 : discreteIntegral μ f = 0) (hind : LinearIndependent ℂ ![f, g]) :
    discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (t * s))) =
        discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (σ t * s))) ∧
      discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (σ t * s))) =
        discreteIntegral μ (fun s ↦ discreteIntegral μ (fun t ↦ f (s * σ t))) := by
  have hg0 : discreteIntegral μ g ≠ 0 := lemma_4_2_i hfg hf0 hind
  have hr1 :
      discreteIntegral μ (fun s ↦ discreteIntegral μ (fun t ↦ f (s * σ t))) =
        discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (t * s))) := by
    have h1 :
        discreteIntegral μ (fun r ↦ discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦
          discreteIntegral μ (fun k ↦ f (r * σ (t * s) * k))))) =
          discreteIntegral μ g *
            discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (t * s))) := by
      have hinner : ∀ r t s : S,
          discreteIntegral μ (fun k ↦ f (r * σ (t * s) * k)) =
            f r * g (t * s) + f (t * s) * g r :=
        fun r t s ↦ hfg r (t * s)
      simp_rw [hinner, discreteIntegral_add_fun, discreteIntegral_const_mul,
        discreteIntegral_mul_const, hf0, zero_mul, zero_add, discreteIntegral_const_mul]
      ring
    have h2 :
        discreteIntegral μ (fun r ↦ discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦
          discreteIntegral μ (fun k ↦ f (r * σ (t * s) * k))))) =
          discreteIntegral μ g *
            discreteIntegral μ (fun s ↦ discreteIntegral μ (fun t ↦ f (s * σ t))) := by
      have hinner : ∀ r t s : S,
          discreteIntegral μ (fun k ↦ f (r * σ (t * s) * k)) =
            f (r * σ t) * g s + f s * g (r * σ t) := by
        intro r t s
        have heq : (fun k ↦ f (r * σ (t * s) * k)) = (fun k ↦ f (r * σ t * σ s * k)) := by
          funext k
          rw [map_mul (σ) t s]
          exact congr_arg f (by simp only [mul_assoc])
        rw [heq]
        exact hfg (r * σ t) s
      simp_rw [hinner, discreteIntegral_add_fun, discreteIntegral_const_mul,
        discreteIntegral_mul_const, hf0]
      simp only [zero_mul, add_zero, discreteIntegral_zero_fun]
      rw [discreteIntegral_comm μ μ (fun r t ↦ f (r * σ t))]
      ring
    have heq := h1.symm.trans h2
    have hdiff : discreteIntegral μ g *
        (discreteIntegral μ (fun s ↦ discreteIntegral μ (fun t ↦ f (s * σ t))) -
          discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (t * s)))) = 0 := by
      linear_combination -heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hg0)
  have hr2 :
      discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (t * s))) =
        discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (σ t * s))) := by
    have h1 :
        discreteIntegral μ (fun r ↦ discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦
          discreteIntegral μ (fun k ↦ f (r * σ (σ t * s) * k))))) =
          discreteIntegral μ g *
            discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (σ t * s))) := by
      have hinner : ∀ r t s : S,
          discreteIntegral μ (fun k ↦ f (r * σ (σ t * s) * k)) =
            f r * g (σ t * s) + f (σ t * s) * g r :=
        fun r t s ↦ hfg r (σ t * s)
      simp_rw [hinner, discreteIntegral_add_fun, discreteIntegral_const_mul,
        discreteIntegral_mul_const, hf0, zero_mul, zero_add, discreteIntegral_const_mul]
      ring
    have h2 :
        discreteIntegral μ (fun r ↦ discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦
          discreteIntegral μ (fun k ↦ f (r * σ (σ t * s) * k))))) =
          discreteIntegral μ g *
            discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (t * s))) := by
      have hinner : ∀ r t s : S,
          discreteIntegral μ (fun k ↦ f (r * σ (σ t * s) * k)) =
            f (r * t) * g s + f s * g (r * t) := by
        intro r t s
        have heq : (fun k ↦ f (r * σ (σ t * s) * k)) = (fun k ↦ f (r * t * σ s * k)) := by
          funext k
          rw [map_mul (σ) (σ t) s, hσ t]
          exact congr_arg f (by simp only [mul_assoc])
        rw [heq]
        exact hfg (r * t) s
      simp_rw [hinner, discreteIntegral_add_fun, discreteIntegral_const_mul,
        discreteIntegral_mul_const, hf0]
      simp only [zero_mul, add_zero, discreteIntegral_zero_fun]
      rw [discreteIntegral_comm μ μ (fun r t ↦ f (r * t))]
      ring
    have heq := h1.symm.trans h2
    have hdiff : discreteIntegral μ g *
        (discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (t * s))) -
          discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (σ t * s)))) = 0 := by
      linear_combination -heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hg0)
  exact ⟨hr2, hr2.symm.trans hr1.symm⟩

/-- Lemma 4.3(ii): If `f, g : S → ℂ` are linearly independent solutions of Eq. `1.8` with
`\int_S f(t) \, d\mu(t) = 0` and `\int_S \int_S g(\sigma(t)s) \, d\mu(s) \, d\mu(t) \neq 0`, then
`\int_S \int_S f(\sigma(t)s) \, d\mu(s) \, d\mu(t) = 0`. -/
theorem lemma_4_3_ii {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ}
    {f g : S → ℂ} (hfg : IsIntegralKannappanSineAdd σ μ f g)
    (hf0 : discreteIntegral μ f = 0) (hind : LinearIndependent ℂ ![f, g])
    (hg2 : discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ g (σ t * s))) ≠ 0) :
    discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (σ t * s))) = 0 := by
  by_contra hf2
  obtain ⟨hI_ts, hI_tσs⟩ := lemma_4_3_i hσ hfg hf0 hind
  set Ig : ℂ := discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ g (σ t * s)))
  set If : ℂ := discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (σ t * s)))
  set Gg : ℂ := discreteIntegral μ g
  set fσ : ℂ := discreteIntegral μ (fun t ↦ f (σ t))
  set gσ : ℂ := discreteIntegral μ (fun t ↦ g (σ t))
  set G_ts : ℂ := discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ g (t * s)))
  set G_tσs : ℂ := discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ g (t * σ s)))
  have h14_σ : ∀ x : S,
      Ig * discreteIntegral μ (fun t ↦ f (x * t)) =
        f x * gσ * Gg + g x * fσ * Gg - If * discreteIntegral μ (fun t ↦ g (x * t)) := by
    intro x
    have hfn : (fun t ↦ f (x * t) * Ig) =
        (fun t ↦ (f x * g (σ t) + f (σ t) * g x) * Gg - g (x * t) * If) := by
      funext t
      have h := lemma_4_1_i hσ hfg hf0 x (σ t)
      rw [hσ t] at h
      exact h
    have hsum := congr_arg (discreteIntegral μ) hfn
    rw [discreteIntegral_mul_const, discreteIntegral_sub_fun, discreteIntegral_mul_const,
      discreteIntegral_add_fun, discreteIntegral_const_mul, discreteIntegral_mul_const,
      discreteIntegral_mul_const] at hsum
    dsimp [Ig, If, Gg, fσ, gσ]
    linear_combination hsum
  have hs1 : fσ * Gg ^ 2 = If * (Ig + G_ts) := by
    have hsum := congr_arg (discreteIntegral μ) (funext h14_σ)
    rw [discreteIntegral_const_mul, discreteIntegral_sub_fun, discreteIntegral_add_fun,
      discreteIntegral_mul_const, discreteIntegral_mul_const, discreteIntegral_mul_const,
      discreteIntegral_mul_const, discreteIntegral_const_mul, hf0] at hsum
    change Ig * discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (t * s))) =
      0 * gσ * Gg + Gg * fσ * Gg - If * G_ts at hsum
    rw [hI_ts] at hsum
    change Ig * If = 0 * gσ * Gg + Gg * fσ * Gg - If * G_ts at hsum
    linear_combination -hsum
  have htriple : ∀ x y : S,
      f x * discreteIntegral μ (fun k ↦ discreteIntegral μ (fun s ↦ g (y * k * s))) +
        g x * (g y * fσ + f y * gσ) =
        f (x * σ y) * G_ts + g (x * σ y) * If := by
    intro x y
    have ha :
        discreteIntegral μ (fun k ↦ discreteIntegral μ (fun s ↦
          discreteIntegral μ (fun t ↦ f (x * σ (y * k * s) * t)))) =
          f x * discreteIntegral μ (fun k ↦ discreteIntegral μ (fun s ↦ g (y * k * s))) +
            g x * (g y * fσ + f y * gσ) := by
      have hinner : ∀ k s : S,
          discreteIntegral μ (fun t ↦ f (x * σ (y * k * s) * t)) =
            f x * g (y * k * s) + f (y * k * s) * g x :=
        fun k s ↦ hfg x (y * k * s)
      simp_rw [hinner, discreteIntegral_add_fun, discreteIntegral_const_mul,
        discreteIntegral_mul_const]
      have hmid : ∀ k : S,
          discreteIntegral μ (fun s ↦ f (y * k * s)) = f y * g (σ k) + f (σ k) * g y := by
        intro k
        have heq : (fun s ↦ f (y * k * s)) = (fun s ↦ f (y * σ (σ k) * s)) := by
          funext s
          rw [hσ k]
        rw [heq]
        exact hfg y (σ k)
      simp_rw [hmid, discreteIntegral_add_fun, discreteIntegral_const_mul,
        discreteIntegral_mul_const]
      dsimp [fσ, gσ]
      ring
    have hb :
        discreteIntegral μ (fun k ↦ discreteIntegral μ (fun s ↦
          discreteIntegral μ (fun t ↦ f (x * σ (y * k * s) * t)))) =
          f (x * σ y) * G_ts + g (x * σ y) * If := by
      have hinner : ∀ k s : S,
          discreteIntegral μ (fun t ↦ f (x * σ (y * k * s) * t)) =
            f (x * σ y) * g (k * s) + f (k * s) * g (x * σ y) := by
        intro k s
        have heq : (fun t ↦ f (x * σ (y * k * s) * t)) =
            (fun t ↦ f (x * σ y * σ (k * s) * t)) := by
          funext t
          rw [mul_assoc y k s, map_mul (σ) y (k * s)]
          exact congr_arg f (by simp only [mul_assoc])
        rw [heq]
        exact hfg (x * σ y) (k * s)
      simp_rw [hinner, discreteIntegral_add_fun, discreteIntegral_const_mul,
        discreteIntegral_mul_const]
      change f (x * σ y) * G_ts +
        discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (t * s))) * g (x * σ y) =
        f (x * σ y) * G_ts + g (x * σ y) * If
      rw [hI_ts]
      ring
    exact ha.symm.trans hb
  have hs2 : fσ * Gg ^ 2 = If * (G_ts + G_tσs) := by
    have hinner_eq : ∀ s : S,
        discreteIntegral μ (fun t ↦
          f s * discreteIntegral μ (fun k ↦ discreteIntegral μ (fun r ↦ g (t * k * r))) +
            g s * (g t * fσ + f t * gσ)) =
          discreteIntegral μ (fun t ↦ f (s * σ t) * G_ts + g (s * σ t) * If) :=
      fun s ↦ congr_arg (discreteIntegral μ) (funext fun t ↦ htriple s t)
    have hsum := congr_arg (discreteIntegral μ) (funext hinner_eq)
    simp_rw [discreteIntegral_add_fun, discreteIntegral_const_mul, discreteIntegral_mul_const,
      hf0, zero_mul, zero_add] at hsum
    rw [discreteIntegral_add_fun, discreteIntegral_mul_const, discreteIntegral_mul_const,
      hf0] at hsum
    change Gg * (Gg * fσ + 0 * gσ) =
      discreteIntegral μ (fun s ↦ discreteIntegral μ (fun t ↦ f (s * σ t))) * G_ts +
        G_tσs * If at hsum
    rw [← hI_tσs] at hsum
    change Gg * (Gg * fσ + 0 * gσ) = If * G_ts + G_tσs * If at hsum
    linear_combination hsum
  have hs4 : Ig = G_tσs := by
    have hdiff : If * (Ig - G_tσs) = 0 := by
      rw [mul_sub]
      have h := hs1.symm.trans hs2
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hf2)
  have hs3 : Ig = -G_tσs := by
    have hinner_eq : ∀ t : S,
        discreteIntegral μ (fun s ↦ f (t * σ s) * Ig) =
          discreteIntegral μ (fun s ↦ (f t * g s + f s * g t) * Gg - g (t * σ s) * If) :=
      fun t ↦ congr_arg (discreteIntegral μ) (funext fun s ↦ lemma_4_1_i hσ hfg hf0 t s)
    have hsum := congr_arg (discreteIntegral μ) (funext hinner_eq)
    simp_rw [discreteIntegral_sub_fun, discreteIntegral_mul_const, discreteIntegral_add_fun,
      discreteIntegral_const_mul, discreteIntegral_mul_const, hf0] at hsum
    simp only [zero_mul, add_zero, discreteIntegral_zero_fun] at hsum
    change discreteIntegral μ (fun s ↦ discreteIntegral μ (fun t ↦ f (s * σ t))) * Ig =
      0 - G_tσs * If at hsum
    rw [← hI_tσs] at hsum
    change If * Ig = 0 - G_tσs * If at hsum
    have hdiff : If * (Ig + G_tσs) = 0 := by
      rw [mul_add]
      linear_combination hsum
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hdiff).resolve_left hf2)
  apply hg2
  linear_combination (hs4 + hs3) / 2

/-- Lemma 4.3: Combined statement of Lemma 4.3(i) and Lemma 4.3(ii). -/
theorem lemma_4_3 {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ}
    {f g : S → ℂ} (hfg : IsIntegralKannappanSineAdd σ μ f g)
    (hf0 : discreteIntegral μ f = 0) (hind : LinearIndependent ℂ ![f, g]) :
    (discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (t * s))) =
        discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (σ t * s))) ∧
      discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (σ t * s))) =
        discreteIntegral μ (fun s ↦ discreteIntegral μ (fun t ↦ f (s * σ t)))) ∧
    (discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ g (σ t * s))) ≠ 0 →
      discreteIntegral μ (fun t ↦ discreteIntegral μ (fun s ↦ f (σ t * s))) = 0) :=
  ⟨lemma_4_3_i hσ hfg hf0 hind, lemma_4_3_ii hσ hfg hf0 hind⟩

end Section4Lemmas

end Papers.arxiv_2504_21057

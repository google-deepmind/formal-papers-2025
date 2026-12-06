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
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classical Sine Addition Law on Semigroups with Involutive Automorphism

This module proves the invariance and classification theorems on general semigroups `S` with an
involutive automorphism `\sigma : S \simeq* S` for the classical sine addition law
`F(x\sigma(y)) = F(x)G(y) + F(y)G(x)` (Aserrar and Elqorachi 2023, Lemma 4.1 & Theorem 4.3),
used in Section 4 of Ajebbar, Elqorachi, and Jafar (`arXiv:2504.21057v1`).

## Main declarations

- `Papers.arxiv_2504_21057.exists_complex_sq`: existence of complex square roots.
- `Papers.arxiv_2504_21057.isSineAdd_involutive_invariant`: invariance
  `F \circ \sigma = F` and `G \circ \sigma = G` for linearly independent solutions of `IsSineAdd`
  (Aserrar and Elqorachi 2023, Lemma 4.1).
- `Papers.arxiv_2504_21057.isSineAdd_classification`: classification of linearly independent
  solutions of `IsSineAdd` (Aserrar and Elqorachi 2023, Theorem 4.3).

## Source correspondence

- Cited external results in Section 4 of
  `integral_kannappan-sine.tex:598-620`:
  Aserrar and Elqorachi (2023), Lemma 4.1 and Theorem 4.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_21057

section Helpers

/-- Every complex number `z : ℂ` admits a square root `\alpha : ℂ` with `\alpha ^ 2 = z`. -/
theorem exists_complex_sq (z : ℂ) : ∃ α : ℂ, α ^ 2 = z := by
  let r : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hr_sq : r ^ 2 = z.re ^ 2 + z.im ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have habs_re : |z.re| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h1_nonneg : 0 ≤ (r + z.re) / 2 := by
    have := neg_le_of_abs_le habs_re
    linarith
  have h2_nonneg : 0 ≤ (r - z.re) / 2 := by
    have := le_of_abs_le habs_re
    linarith
  let a : ℝ := Real.sqrt ((r + z.re) / 2)
  let b0 : ℝ := Real.sqrt ((r - z.re) / 2)
  let b : ℝ := if 0 ≤ z.im then b0 else -b0
  have ha_sq : a ^ 2 = (r + z.re) / 2 := Real.sq_sqrt h1_nonneg
  have hb0_sq : b0 ^ 2 = (r - z.re) / 2 := Real.sq_sqrt h2_nonneg
  have hb_sq : b ^ 2 = (r - z.re) / 2 := by
    dsimp [b]
    split_ifs <;> simp [hb0_sq]
  have hab_sq : (2 * a * b) ^ 2 = z.im ^ 2 := by
    calc
      (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
      _ = 4 * ((r + z.re) / 2) * ((r - z.re) / 2) := by rw [ha_sq, hb_sq]
      _ = r ^ 2 - z.re ^ 2 := by ring
      _ = z.im ^ 2 := by linarith [hr_sq]
  have hab_eq : 2 * a * b = z.im := by
    have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
    have hb0_nn : 0 ≤ b0 := Real.sqrt_nonneg _
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hab_sq with hpos | hneg
    · exact hpos
    · by_cases him : 0 ≤ z.im
      · have hnn : 0 ≤ 2 * a * b := by
          simp only [b, him, ↓reduceIte]
          positivity
        linarith
      · push Not at him
        have hnp : 2 * a * b ≤ 0 := by
          simp only [b, not_le.mpr him, ↓reduceIte]
          nlinarith
        linarith
  refine ⟨⟨a, b⟩, ?_⟩
  apply Complex.ext
  · simp only [sq, Complex.mul_re]
    linarith [ha_sq, hb_sq]
  · simp only [sq, Complex.mul_im]
    linarith [hab_eq]

private theorem isSineAdd_triple_inv {S : Type*} [Semigroup S] {σ : S ≃* S}
    (hσ : Function.Involutive σ) {F G : S → ℂ} (hFG : IsSineAdd σ F G) (x y z : S) :
    F (σ (x * y * z)) = F (x * y * z) := by
  have hsymm : ∀ a b : S, F (a * σ b) = F (b * σ a) := by
    intro a b
    rw [hFG a b, hFG b a]
    ring
  have hanti : ∀ a b : S, F (a * b) = F (σ (b * a)) := by
    intro a b
    calc
      F (a * b) = F (a * σ (σ b)) := by rw [hσ b]
      _ = F (σ b * σ a) := hsymm a (σ b)
      _ = F (σ (b * a)) := by rw [map_mul]
  have hcyc : ∀ a b c : S, F (a * b * c) = F (c * a * b) := by
    intro a b c
    calc
      F (a * b * c) = F (a * (b * c)) := by rw [mul_assoc]
      _ = F (σ (b * c * a)) := hanti a (b * c)
      _ = F (σ b * σ (c * a)) := by rw [mul_assoc b c a, map_mul]
      _ = F (c * a * σ (σ b)) := hsymm (σ b) (c * a)
      _ = F (c * a * b) := by rw [hσ b]
  calc
    F (σ (x * y * z)) = F (σ (x * (y * z))) := by rw [mul_assoc]
    _ = F (y * z * x) := (hanti (y * z) x).symm
    _ = F (x * y * z) := hcyc y z x

private theorem isSineAdd_bilinear {S : Type*} [Semigroup S] {σ : S ≃* S}
    (hσ : Function.Involutive σ) {F G : S → ℂ} (hFG : IsSineAdd σ F G) (x y z : S) :
    ((F x - F (σ x)) * (G (y * z) + G (σ (y * z))) +
        (F (y * z) + F (σ (y * z))) * (G x - G (σ x)) = 0) ∧
      ((F x + F (σ x)) * (G (y * z) - G (σ (y * z))) +
        (F (y * z) - F (σ (y * z))) * (G x + G (σ x)) = 0) := by
  set u : S := y * z
  have h1 : F (x * u) = F x * G (σ u) + F (σ u) * G x := by
    simpa [hσ u] using hFG x (σ u)
  have h2 : F (σ x * u) = F (σ x) * G (σ u) + F (σ u) * G (σ x) := by
    simpa [hσ u] using hFG (σ x) (σ u)
  have h3 : F (x * u) = F (σ x) * G u + F u * G (σ x) := by
    have ht := isSineAdd_triple_inv hσ hFG x y z
    rw [mul_assoc x y z] at ht
    rw [← ht, map_mul]
    exact hFG (σ x) u
  have h4 : F (σ x * u) = F x * G u + F u * G x := by
    have ht := isSineAdd_triple_inv hσ hFG (σ x) y z
    rw [mul_assoc (σ x) y z, map_mul, map_mul, hσ x, ← map_mul σ y z] at ht
    rw [← ht]
    exact hFG x u
  refine ⟨?_, ?_⟩
  · linear_combination -h1 + h2 + h3 - h4
  · linear_combination h1 + h2 - h3 - h4

private theorem isSineAdd_exists_plus_ne_zero {S : Type*} [Semigroup S] {σ : S ≃* S}
    (hσ : Function.Involutive σ) {F G : S → ℂ} (hFG : IsSineAdd σ F G)
    (hind : LinearIndependent ℂ ![F, G]) (hx₀ : ∃ x₀ : S, F x₀ - F (σ x₀) ≠ 0) :
    ∃ y₀ z₀ : S, F (y₀ * z₀) + F (σ (y₀ * z₀)) ≠ 0 ∨
      G (y₀ * z₀) + G (σ (y₀ * z₀)) ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨x₀, hx₀⟩ := hx₀
  have hF_anti2 : ∀ a b : S, F (σ (a * b)) = -F (a * b) := fun a b ↦ by
    have h := (hall a b).1
    linear_combination h
  have hG_anti2 : ∀ a b : S, G (σ (a * b)) = -G (a * b) := fun a b ↦ by
    have h := (hall a b).2
    linear_combination h
  have hF_zero4 : ∀ a b c d : S, F ((a * b) * σ (c * d)) = 0 := by
    intro a b c d
    have h1 := hFG (a * b) (c * d)
    have h2 := hFG (σ (a * b)) (σ (c * d))
    rw [← map_mul σ (a * b) (σ (c * d)), hF_anti2 (a * b) (σ (c * d)),
      hF_anti2 a b, hF_anti2 c d, hG_anti2 a b, hG_anti2 c d] at h2
    linear_combination (h1 - h2) / 2
  have hrel : ∀ x a b : S,
      (F x - F (σ x)) * G (a * b) + F (a * b) * (G x - G (σ x)) = 0 := by
    intro x a b
    have h1 := hFG x (a * b)
    have h2 : F (σ (x * σ (a * b))) = -F (x * σ (a * b)) := hF_anti2 x (σ (a * b))
    have h3 : F (σ (x * σ (a * b))) = F (σ x) * G (σ (a * b)) + F (σ (a * b)) * G (σ x) := by
      rw [map_mul, hσ (a * b)]
      have h := hFG (σ x) (σ (a * b))
      rw [hσ (a * b)] at h
      exact h
    rw [hF_anti2 a b, hG_anti2 a b] at h3
    linear_combination -h1 + h2 - h3
  by_cases hG₀ : G x₀ - G (σ x₀) = 0
  · have hG2 : ∀ a b : S, G (a * b) = 0 := by
      intro a b
      have hr := hrel x₀ a b
      rw [hG₀, mul_zero, add_zero] at hr
      exact (mul_eq_zero.mp hr).resolve_left hx₀
    obtain ⟨y₁, hy₁⟩ := linearIndependent_exists_right_ne_zero hind
    have hF_lin : ∀ x : S, F x = (F y₁ / G y₁) * G x := by
      have ha : ∀ x : S, F (x * σ y₁ * y₁) =
          (F x * G y₁ + F y₁ * G x) * G (σ y₁) := by
        intro x
        have h := hFG (x * σ y₁) (σ y₁)
        rw [hσ y₁, hFG x y₁, hG2 x (σ y₁), mul_zero, add_zero] at h
        exact h
      have hb : ∀ x : S, F (x * σ y₁ * y₁) =
          (F y₁ * G y₁ + F y₁ * G y₁) * G x := by
        intro x
        have h := hFG x (y₁ * σ y₁)
        rw [map_mul, hσ y₁, ← mul_assoc] at h
        rw [hG2 y₁ (σ y₁), mul_zero, zero_add, hFG y₁ y₁] at h
        exact h
      have hGσy₁ : G (σ y₁) = G y₁ := by
        by_contra hne
        have hsub : G (σ y₁) - G y₁ ≠ 0 := sub_ne_zero.mpr hne
        have h_at_y₁ := (ha y₁).symm.trans (hb y₁)
        have hFy₁0 : F y₁ = 0 := by
          have h0 : 2 * F y₁ * G y₁ * (G (σ y₁) - G y₁) = 0 := by linear_combination h_at_y₁
          have h1 := (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hsub)).resolve_right hy₁
          exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
        have hGy₁' : G (σ y₁) = 0 := by
          by_contra hGy₁'
          have hF0 : F = 0 := funext fun w ↦ by
            have hw := (ha w).symm.trans (hb w)
            simp only [hFy₁0, zero_mul, add_zero] at hw
            exact (mul_eq_zero.mp ((mul_eq_zero.mp hw).resolve_right hGy₁')).resolve_right hy₁
          exact linearIndependent_left_ne_zero hind hF0
        have h1 : F (σ y₁ * y₁) = 0 := by
          have h := hFG (σ y₁) (σ y₁)
          rw [hσ y₁, hGy₁', mul_zero, add_zero] at h
          exact h
        have h2 : F (y₁ * σ y₁) = 0 := by
          have h := hF_anti2 (σ y₁) y₁
          rw [map_mul, hσ y₁, h1, neg_zero] at h
          exact h
        have hFσy₁0 : F (σ y₁) = 0 := by
          have h4 := hFG (σ y₁) y₁
          rw [hFy₁0, zero_mul, add_zero] at h4
          have h5 : F (σ y₁ * σ y₁) = 0 := by
            have h := hF_anti2 y₁ y₁
            rw [map_mul] at h
            have h3 := hFG y₁ (σ y₁)
            rw [hσ y₁, hFy₁0, hGy₁', zero_mul, zero_add] at h3
            have h6 : 2 * (F (σ y₁) * G y₁) = 0 := by linear_combination -h4 + h - h3
            have h0 := (mul_eq_zero.mp h6).resolve_left (by norm_num)
            have hFσ0 : F (σ y₁) = 0 := (mul_eq_zero.mp h0).resolve_right hy₁
            rw [h4, hFσ0, zero_mul]
          rw [h5] at h4
          exact (mul_eq_zero.mp h4.symm).resolve_right hy₁
        have hFall0 : ∀ w : S, F w = 0 := fun w ↦ by
          have hσw0 : ∀ u : S, F (σ u) = 0 := fun u ↦ by
            have hprod0 : F (σ y₁ * σ u) = 0 := by
              have h := hFG (σ y₁) u
              rw [hFσy₁0, hGy₁', zero_mul, mul_zero, add_zero] at h
              exact h
            have hyw0 : F (y₁ * u) = 0 := by
              have h := hF_anti2 y₁ u
              rw [map_mul, hprod0] at h
              exact neg_eq_zero.mp h.symm
            have h := hFG y₁ (σ u)
            rw [hσ u, hyw0, hFy₁0, zero_mul, zero_add] at h
            exact (mul_eq_zero.mp h.symm).resolve_right hy₁
          have hw := hσw0 (σ w)
          rwa [hσ w] at hw
        exact linearIndependent_left_ne_zero hind (funext hFall0)
      intro x
      have h := (ha x).symm.trans (hb x)
      rw [hGσy₁] at h
      have hdiff : G y₁ * (F x - (F y₁ / G y₁) * G x) = 0 := by
        field_simp [hy₁] at h ⊢
        linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hy₁)
    have hdep : (1 : ℂ) • F + (-(F y₁ / G y₁)) • G = 0 := funext fun x ↦ by
      simp [hF_lin x]
    exact one_ne_zero ((linearIndependent_pair_iff.mp hind 1 (-(F y₁ / G y₁)) hdep).1)
  · let c : ℂ := -((G x₀ - G (σ x₀)) / (F x₀ - F (σ x₀)))
    have hc : c ≠ 0 := neg_ne_zero.mpr (div_ne_zero hG₀ hx₀)
    have hG2_eq : ∀ a b : S, G (a * b) = c * F (a * b) := by
      intro a b
      have hr := hrel x₀ a b
      dsimp [c]
      field_simp [hx₀]
      linear_combination hr
    have hF_sq0 : ∀ a b : S, F (a * b) * G (a * b) = 0 := by
      intro a b
      have h0 := hF_zero4 a b a b
      rw [hFG (a * b) (a * b)] at h0
      have h2 : 2 * (F (a * b) * G (a * b)) = 0 := by linear_combination h0
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hF2_zero : ∀ a b : S, F (a * b) = 0 := by
      intro a b
      have h := hF_sq0 a b
      rw [hG2_eq a b] at h
      have h' : c * (F (a * b) * F (a * b)) = 0 := by linear_combination h
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hc)
    have hFG_zero : ∀ x y : S, F x * G y + F y * G x = 0 := by
      intro x y
      rw [← hFG x y]
      exact hF2_zero x (σ y)
    have hFG_xx : ∀ x : S, F x * G x = 0 := by
      intro x
      have h := hFG_zero x x
      have h2 : 2 * (F x * G x) = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    obtain ⟨x₁, hx₁⟩ := linearIndependent_exists_left_ne_zero hind
    obtain ⟨y₁, hy₁⟩ := linearIndependent_exists_right_ne_zero hind
    have hGx₁ : G x₁ = 0 := (mul_eq_zero.mp (hFG_xx x₁)).resolve_left hx₁
    have hFy₁ : F y₁ = 0 := (mul_eq_zero.mp (hFG_xx y₁)).resolve_right hy₁
    have h0 := hFG_zero x₁ y₁
    rw [hGx₁, hFy₁] at h0
    simp only [mul_zero, add_zero] at h0
    exact absurd h0 (mul_ne_zero hx₁ hy₁)

private theorem isSineAdd_not_anti_pair {S : Type*} [Semigroup S] {σ : S ≃* S}
    (hσ : Function.Involutive σ) {F G : S → ℂ} (hFG : IsSineAdd σ F G)
    (hind : LinearIndependent ℂ ![F, G]) (hFm : F ≠ F ∘ σ) :
    ¬ ∃ c : ℂ, ∀ x : S, G x = -c * F (σ x) := by
  rintro ⟨c, hG⟩
  have hG_ne : G ≠ 0 := linearIndependent_right_ne_zero hind
  have hc : c ≠ 0 := by
    intro hc0
    apply hG_ne
    funext x
    simp [hG x, hc0]
  have hF_symm : ∀ x y : S, F (x * σ y) = F (σ x * y) := by
    intro x y
    calc
      F (x * σ y) = F x * G y + F y * G x := hFG x y
      _ = -c * (F x * F (σ y) + F y * F (σ x)) := by rw [hG x, hG y]; ring
      _ = F (σ x) * G (σ y) + F (σ y) * G (σ x) := by
        rw [hG (σ x), hG (σ y), hσ x, hσ y]; ring
      _ = F (σ x * σ (σ y)) := (hFG (σ x) (σ y)).symm
      _ = F (σ x * y) := by rw [hσ y]
  have hF_prod_inv : ∀ x y : S, F (σ (x * σ y)) = F (x * σ y) := by
    intro x y
    rw [map_mul, hσ y]
    exact (hF_symm x y).symm
  have hF_prod_inv2 : ∀ a b : S, F (σ (a * b)) = F (a * b) := by
    intro a b
    simpa [hσ b] using hF_prod_inv a (σ b)
  have hassoc : ∀ x y z : S,
      F (x * σ y) * (F z + F (σ z)) = F (y * σ z) * (F x + F (σ x)) := by
    intro x y z
    have h1 : F (x * σ y * z) = -c * F (x * σ y) * (F z + F (σ z)) := by
      calc
        F (x * σ y * z) = F ((x * σ y) * σ (σ z)) := by rw [hσ z]
        _ = F (x * σ y) * G (σ z) + F (σ z) * G (x * σ y) := hFG (x * σ y) (σ z)
        _ = -c * (F (x * σ y) * F z + F (σ z) * F (σ (x * σ y))) := by
          rw [hG (σ z), hG (x * σ y), hσ z]; ring
        _ = -c * (F (x * σ y) * F z + F (σ z) * F (x * σ y)) := by rw [hF_prod_inv x y]
        _ = -c * F (x * σ y) * (F z + F (σ z)) := by ring
    have h2 : F (x * σ y * z) = -c * F (y * σ z) * (F x + F (σ x)) := by
      calc
        F (x * σ y * z) = F (x * σ (y * σ z)) := by rw [mul_assoc, map_mul, hσ z]
        _ = F x * G (y * σ z) + F (y * σ z) * G x := hFG x (y * σ z)
        _ = -c * (F x * F (σ (y * σ z)) + F (y * σ z) * F (σ x)) := by
          rw [hG (y * σ z), hG x]; ring
        _ = -c * (F x * F (y * σ z) + F (y * σ z) * F (σ x)) := by rw [hF_prod_inv y z]
        _ = -c * F (y * σ z) * (F x + F (σ x)) := by ring
    have hdiff : -c * (F (x * σ y) * (F z + F (σ z)) - F (y * σ z) * (F x + F (σ x))) = 0 := by
      linear_combination -h1 + h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (neg_ne_zero.mpr hc))
  by_cases hFp0 : ∀ x : S, F x + F (σ x) = 0
  · have hdep : (-c) • F + (1 : ℂ) • G = 0 := funext fun x ↦ by
      have h0 : F (σ x) = -F x := by linear_combination hFp0 x
      simp [hG x, h0]
    exact one_ne_zero ((linearIndependent_pair_iff.mp hind (-c) 1 hdep).2)
  · push Not at hFp0
    obtain ⟨u₀, hu₀⟩ := hFp0
    have hshift : ∀ y z : S, F (σ y * σ z) = F (y * σ z) := by
      intro y z
      have ha1 := hassoc (σ y) z u₀
      have ha2 := hassoc y z u₀
      rw [hσ y, add_comm (F (σ y)) (F y)] at ha1
      have hdiff : (F u₀ + F (σ u₀)) * (F (σ y * σ z) - F (y * σ z)) = 0 := by
        linear_combination ha1 - ha2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hu₀)
    apply hFm
    funext y
    have h1 : F (y * y) = F (y * σ y) := by
      calc
        F (y * y) = F (σ (y * y)) := (hF_prod_inv2 y y).symm
        _ = F (σ y * σ y) := by rw [map_mul]
        _ = F (y * σ y) := hshift y y
    have hyy := hFG y (σ y)
    rw [hσ y] at hyy
    rw [hyy, hFG y y, hG y, hG (σ y), hσ y] at h1
    have hsq : -c * (F y - F (σ y)) ^ 2 = 0 := by linear_combination h1
    have hsub := sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left (neg_ne_zero.mpr hc))
    exact sub_eq_zero.mp hsub

end Helpers

section SineAdditionLaw

variable {S : Type*} [Semigroup S]

/-- Aserrar and Elqorachi (2023), Lemma 4.1: If `F, G : S → ℂ` are linearly independent solutions
of `F(x\sigma(y)) = F(x)G(y) + F(y)G(x)` on a semigroup `S` with involutive automorphism `\sigma`,
then `F \circ \sigma = F` and `G \circ \sigma = G`. -/
theorem isSineAdd_involutive_invariant {σ : S ≃* S} (hσ : Function.Involutive σ)
    {F G : S → ℂ} (hFG : IsSineAdd σ F G) (hind : LinearIndependent ℂ ![F, G]) :
    F ∘ σ = F ∧ G ∘ σ = G := by
  let Fp : S → ℂ := fun x ↦ F x + F (σ x)
  let Fm : S → ℂ := fun x ↦ F x - F (σ x)
  let Gp : S → ℂ := fun x ↦ G x + G (σ x)
  let Gm : S → ℂ := fun x ↦ G x - G (σ x)
  have hFm_zero : Fm = 0 := by
    by_contra hFm_ne
    have hFm_diff : F ≠ F ∘ σ :=
      fun h ↦ hFm_ne (funext fun x ↦ sub_eq_zero.mpr (congr_fun h x))
    have hx₀ : ∃ x₀ : S, Fm x₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hFm_ne (funext h)
    obtain ⟨x₀, hx₀⟩ := hx₀
    obtain ⟨y₀, z₀, hu₀⟩ := isSineAdd_exists_plus_ne_zero hσ hFG hind ⟨x₀, hx₀⟩
    set u₀ : S := y₀ * z₀
    have hFp_u₀ : Fp u₀ ≠ 0 := by
      intro hFp0
      have hGp0 : Gp u₀ ≠ 0 := by
        dsimp [Fp, Gp] at hFp0 ⊢
        exact hu₀.resolve_left (not_not.mpr hFp0)
      have hFm_all0 : Fm = 0 := funext fun x ↦ by
        have h := (isSineAdd_bilinear hσ hFG x y₀ z₀).1
        dsimp [Fp, Fm, Gp, Gm] at h hFp0 ⊢
        rw [hFp0, zero_mul, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_right hGp0
      exact hFm_ne hFm_all0
    let c : ℂ := -(Gp u₀ / Fp u₀)
    have hGm_eq : ∀ x : S, Gm x = c * Fm x := by
      intro x
      have h := (isSineAdd_bilinear hσ hFG x y₀ z₀).1
      dsimp [Fp, Fm, Gp, Gm, c, u₀] at hFp_u₀ h ⊢
      field_simp [hFp_u₀]
      linear_combination h
    by_cases hFm_u₀ : Fm u₀ ≠ 0
    · apply isSineAdd_not_anti_pair hσ hFG hind hFm_diff
      refine ⟨c, fun x ↦ ?_⟩
      have h2 := (isSineAdd_bilinear hσ hFG x y₀ z₀).2
      have hGm_u₀_eq : Gm u₀ = c * Fm u₀ := hGm_eq u₀
      dsimp [Fm, Gm] at hGm_u₀_eq
      rw [hGm_u₀_eq] at h2
      have hGp_eq : Gp x = -c * Fp x := by
        dsimp [Fp, Gp]
        have hdiff : Fm u₀ * (Gp x + c * Fp x) = 0 := by
          dsimp [Fp, Gp]
          linear_combination h2
        have h0 := (mul_eq_zero.mp hdiff).resolve_left hFm_u₀
        linear_combination h0
      have hGx := hGm_eq x
      dsimp [Fp, Fm, Gp, Gm] at hGp_eq hGx
      linear_combination (hGp_eq + hGx) / 2
    · push Not at hFm_u₀
      let H : S → ℂ := fun x ↦ Gp x + c * Fp x
      have hH_inv : ∀ x : S, H (σ x) = H x := fun x ↦ by
        dsimp [H, Gp, Fp]
        rw [hσ x]
        ring
      have hFm_prod : ∀ x y : S, 2 * Fm (x * σ y) = Fm x * H y + Fm y * H x := by
        intro x y
        have h1 := hFG x y
        have h2 := hFG (σ x) (σ y)
        rw [hσ y] at h2
        have hGx := hGm_eq x
        have hGy := hGm_eq y
        dsimp [Fm, Gm] at hGx hGy ⊢
        rw [map_mul, hσ y]
        dsimp [H, Gp, Fp]
        linear_combination 2 * (h1 - h2) + (F x + F (σ x)) * hGy + (F y + F (σ y)) * hGx
      have hFm_mul : ∀ x y : S, 2 * Fm (x * y) = Fm x * H y - Fm y * H x := by
        intro x y
        have h := hFm_prod x (σ y)
        rw [hσ y, hH_inv y] at h
        have hFmy : Fm (σ y) = -Fm y := by
          dsimp [Fm]
          rw [hσ y]
          ring
        rw [hFmy] at h
        linear_combination h
      have hFm_diag : ∀ x : S, Fm (x * σ x) = Fm x * H x := by
        intro x
        have h := hFm_prod x x
        linear_combination h / 2
      have hHx₀ : H x₀ = 0 := by
        have ht3 := isSineAdd_triple_inv hσ hFG x₀ (σ x₀) x₀
        have hFm3 : Fm (x₀ * σ x₀ * x₀) = 0 := by
          dsimp [Fm]
          exact sub_eq_zero.mpr ht3.symm
        have hm1 := hFm_mul (x₀ * σ x₀) x₀
        rw [hFm3, mul_zero] at hm1
        have hm2 := hFm_mul x₀ (σ x₀ * x₀)
        rw [← mul_assoc, hFm3, mul_zero] at hm2
        have hσ_eq : σ x₀ * x₀ = σ (x₀ * σ x₀) := by rw [map_mul, hσ x₀]
        have hFm_flip : Fm (σ x₀ * x₀) = -Fm (x₀ * σ x₀) := by
          rw [hσ_eq]; dsimp [Fm]; rw [hσ (x₀ * σ x₀)]; ring
        have hH_flip : H (σ x₀ * x₀) = H (x₀ * σ x₀) := by
          rw [hσ_eq]; exact hH_inv (x₀ * σ x₀)
        rw [hFm_flip, hH_flip] at hm2
        have hsum : 2 * Fm (x₀ * σ x₀) * H x₀ = 0 := by
          linear_combination -hm1 - hm2
        rw [hFm_diag x₀] at hsum
        have h0 : 2 * Fm x₀ * H x₀ ^ 2 = 0 := by linear_combination hsum
        have hsq := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (by norm_num) hx₀)
        exact sq_eq_zero_iff.mp hsq
      have hH_zero : ∀ y : S, H y = 0 := by
        have hHx₀y : ∀ y : S, H (x₀ * y) = 0 := by
          intro y
          have ht3 := isSineAdd_triple_inv hσ hFG x₀ y x₀
          have hFm3 : Fm (x₀ * y * x₀) = 0 := by
            dsimp [Fm]
            exact sub_eq_zero.mpr ht3.symm
          have hm3 := hFm_mul (x₀ * y) x₀
          rw [hFm3, mul_zero, hHx₀, mul_zero, zero_sub] at hm3
          have h0 : Fm x₀ * H (x₀ * y) = 0 := neg_eq_zero.mp hm3.symm
          exact (mul_eq_zero.mp h0).resolve_left hx₀
        intro y
        have ht3 := isSineAdd_triple_inv hσ hFG x₀ y y
        have hFm3 : Fm (x₀ * y * y) = 0 := by
          dsimp [Fm]
          exact sub_eq_zero.mpr ht3.symm
        have hm1 := hFm_mul (x₀ * y) y
        rw [hFm3, mul_zero, hHx₀y y, mul_zero, sub_zero] at hm1
        have hm2 := hFm_mul x₀ y
        rw [hHx₀, mul_zero, sub_zero] at hm2
        have hsq : Fm x₀ * (H y * H y) = 0 := by
          calc Fm x₀ * (H y * H y) = (Fm x₀ * H y) * H y := by ring
            _ = (2 * Fm (x₀ * y)) * H y := by rw [← hm2]
            _ = 2 * (Fm (x₀ * y) * H y) := by ring
            _ = 2 * 0 := by rw [← hm1]
            _ = 0 := mul_zero 2
        exact mul_self_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left hx₀)
      apply isSineAdd_not_anti_pair hσ hFG hind hFm_diff
      refine ⟨c, fun z ↦ ?_⟩
      have hGz := hGm_eq z
      have hGpz : Gp z = -c * Fp z := by
        have := hH_zero z
        dsimp [H] at this
        linear_combination this
      dsimp [Fp, Fm, Gp, Gm] at hGz hGpz
      linear_combination (hGpz + hGz) / 2
  have hF_inv : F ∘ σ = F := funext fun x ↦ by
    have h := congr_fun hFm_zero x
    dsimp [Fm] at h
    exact (sub_eq_zero.mp h).symm
  have hG_inv : G ∘ σ = G := funext fun x ↦ by
    have hFσx : F (σ x) = F x := congr_fun hF_inv x
    have h1 := hFG x x
    have h2 := hFG (σ x) (σ x)
    rw [hσ x, hFσx] at h2
    have hxx_eq : F (x * σ x) = F (σ x * x) := by
      have h := congr_fun hF_inv (σ x * x)
      dsimp at h
      rw [map_mul, hσ x] at h
      exact h
    have hdiff : 2 * F x * (G x - G (σ x)) = 0 := by linear_combination -h1 + h2 + hxx_eq
    by_cases hFx : F x = 0
    · obtain ⟨y₀, hy₀⟩ := linearIndependent_exists_left_ne_zero hind
      have hFσy₀ : F (σ y₀) = F y₀ := congr_fun hF_inv y₀
      have hFσx0 : F (σ x) = 0 := hFσx.trans hFx
      have ha1 := hFG y₀ x
      have ha2 := hFG (σ y₀) (σ x)
      rw [hFx, zero_mul, add_zero] at ha1
      rw [hσ x, hFσy₀, hFσx0, zero_mul, add_zero] at ha2
      have hxy_eq : F (y₀ * σ x) = F (σ y₀ * x) := by
        have h := congr_fun hF_inv (σ y₀ * x)
        dsimp at h
        rw [map_mul, hσ y₀] at h
        exact h
      have h0 : F y₀ * (G x - G (σ x)) = 0 := by linear_combination -ha1 + ha2 + hxy_eq
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hy₀)).symm
    · have h0 := (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (by norm_num) hFx)
      exact (sub_eq_zero.mp h0).symm
  exact ⟨hF_inv, hG_inv⟩

/-- Aserrar and Elqorachi (2023), Theorem 4.3: Classification of linearly independent solutions
`F, G : S → ℂ` of `F(x\sigma(y)) = F(x)G(y) + F(y)G(x)` on a semigroup `S` with involutive
automorphism `\sigma`. -/
theorem isSineAdd_classification {σ : S ≃* S} (hσ : Function.Involutive σ)
    {F G : S → ℂ} (hFG : IsSineAdd σ F G) (hind : LinearIndependent ℂ ![F, G]) :
    (∃ (c : ℂ) (χ₁ χ₂ : S → ℂ),
        c ≠ 0 ∧ IsExponential χ₁ ∧ IsExponential χ₂ ∧ χ₁ ≠ χ₂ ∧
        χ₁ ∘ σ = χ₁ ∧ χ₂ ∘ σ = χ₂ ∧
        F = (fun x ↦ c * (χ₁ x - χ₂ x)) ∧ G = (fun x ↦ (χ₁ x + χ₂ x) / 2)) ∨
    (∃ (χ φ : S → ℂ),
        IsExponential χ ∧ IsSpecialSineAdd χ φ ∧ φ ≠ 0 ∧
        χ ∘ σ = χ ∧ φ ∘ σ = φ ∧
        F = φ ∧ G = χ) := by
  obtain ⟨hF_inv, hG_inv⟩ := isSineAdd_involutive_invariant hσ hFG hind
  have hmul_eq : ∀ x y : S, F (x * y) = F x * G y + F y * G x := by
    intro x y
    have h := hFG x (σ y)
    have hFσy : F (σ y) = F y := congr_fun hF_inv y
    have hGσy : G (σ y) = G y := congr_fun hG_inv y
    rw [hσ y, hFσy, hGσy] at h
    exact h
  have hassoc : ∀ x y z : S,
      F x * (G (y * z) - G y * G z) = F z * (G (x * y) - G x * G y) := by
    intro x y z
    have h1 := hmul_eq (x * y) z
    rw [hmul_eq x y] at h1
    have h2 := hmul_eq x (y * z)
    rw [hmul_eq y z, ← mul_assoc] at h2
    linear_combination h1 - h2
  obtain ⟨z₀, hz₀⟩ := linearIndependent_exists_left_ne_zero hind
  let k : ℂ := (G (z₀ * z₀) - G z₀ * G z₀) / (F z₀ * F z₀)
  have hG_quad : ∀ x y : S, G (x * y) = G x * G y + k * F x * F y := by
    intro x y
    have hxz0 : F z₀ * (G (x * y) - G x * G y) = F x * (G (y * z₀) - G y * G z₀) :=
      (hassoc x y z₀).symm
    have hyz0 : F z₀ * (G (y * z₀) - G y * G z₀) = F y * (G (z₀ * z₀) - G z₀ * G z₀) :=
      (hassoc y z₀ z₀).symm
    have hcomb : F z₀ * F z₀ * (G (x * y) - G x * G y) =
        F x * F y * (G (z₀ * z₀) - G z₀ * G z₀) := by
      calc
        F z₀ * F z₀ * (G (x * y) - G x * G y)
            = F z₀ * (F z₀ * (G (x * y) - G x * G y)) := by ring
        _ = F z₀ * (F x * (G (y * z₀) - G y * G z₀)) := by rw [hxz0]
        _ = F x * (F z₀ * (G (y * z₀) - G y * G z₀)) := by ring
        _ = F x * (F y * (G (z₀ * z₀) - G z₀ * G z₀)) := by rw [hyz0]
        _ = F x * F y * (G (z₀ * z₀) - G z₀ * G z₀) := by ring
    dsimp [k]
    field_simp [hz₀]
    linear_combination hcomb
  obtain ⟨α, hα_sq⟩ := exists_complex_sq k
  by_cases hα : α = 0
  · subst hα
    have hk0 : k = 0 := by simpa using hα_sq.symm
    right
    have hG_mul : IsMultiplicative G := fun x y ↦ by
      rw [hG_quad x y, hk0]
      ring
    have hG_exp : IsExponential G := ⟨hG_mul, linearIndependent_right_ne_zero hind⟩
    refine ⟨G, F, hG_exp, fun x y ↦ ?_, linearIndependent_left_ne_zero hind,
      hG_inv, hF_inv, rfl, rfl⟩
    rw [hmul_eq x y]
    ring
  · left
    let χ₁ : S → ℂ := fun x ↦ G x + α * F x
    let χ₂ : S → ℂ := fun x ↦ G x - α * F x
    have hχ₁_mul : IsMultiplicative χ₁ := fun x y ↦ by
      dsimp [χ₁]
      rw [hmul_eq x y, hG_quad x y, ← hα_sq]
      ring
    have hχ₂_mul : IsMultiplicative χ₂ := fun x y ↦ by
      dsimp [χ₂]
      rw [hmul_eq x y, hG_quad x y, ← hα_sq]
      ring
    have hχ₁_ne : χ₁ ≠ 0 := by
      intro h0
      have h : α • F + (1 : ℂ) • G = 0 := funext fun x ↦ by
        have hx := congr_fun h0 x
        dsimp [χ₁] at hx
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply]
        linear_combination hx
      exact hα (linearIndependent_pair_iff.mp hind α 1 h).1
    have hχ₂_ne : χ₂ ≠ 0 := by
      intro h0
      have h : (-α) • F + (1 : ℂ) • G = 0 := funext fun x ↦ by
        have hx := congr_fun h0 x
        dsimp [χ₂] at hx
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply]
        linear_combination hx
      have hneg := (linearIndependent_pair_iff.mp hind (-α) 1 h).1
      exact hα (neg_eq_zero.mp hneg)
    have hχ_ne : χ₁ ≠ χ₂ := by
      intro heq
      have hF0 : F = 0 := funext fun x ↦ by
        have hx := congr_fun heq x
        dsimp [χ₁, χ₂] at hx
        have hdiff : 2 * α * F x = 0 := by linear_combination hx
        exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (by norm_num) hα)
      exact linearIndependent_left_ne_zero hind hF0
    have hχ₁_inv : χ₁ ∘ σ = χ₁ := funext fun x ↦ by
      dsimp [χ₁]
      have hGσx : G (σ x) = G x := congr_fun hG_inv x
      have hFσx : F (σ x) = F x := congr_fun hF_inv x
      rw [hGσx, hFσx]
    have hχ₂_inv : χ₂ ∘ σ = χ₂ := funext fun x ↦ by
      dsimp [χ₂]
      have hGσx : G (σ x) = G x := congr_fun hG_inv x
      have hFσx : F (σ x) = F x := congr_fun hF_inv x
      rw [hGσx, hFσx]
    refine ⟨1 / (2 * α), χ₁, χ₂, one_div_ne_zero (mul_ne_zero (by norm_num) hα),
      ⟨hχ₁_mul, hχ₁_ne⟩, ⟨hχ₂_mul, hχ₂_ne⟩, hχ_ne, hχ₁_inv, hχ₂_inv, ?_, ?_⟩
    · funext x
      dsimp [χ₁, χ₂]
      field_simp [hα]
      ring
    · funext x
      dsimp [χ₁, χ₂]
      ring

end SineAdditionLaw

end Papers.arxiv_2504_21057

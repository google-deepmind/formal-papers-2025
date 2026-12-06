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

public import Papers.arxiv_2504_21057.SineAdditionLaw

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classical Sine Subtraction Law on Semigroups with Involutive Automorphism

This module proves the classification theorem on general semigroups `S` with an involutive
automorphism `\sigma : S \simeq* S` for the classical sine subtraction law
`F(x\sigma(y)) = F(x)G(y) - F(y)G(x)` (Ebanks 2023, Theorem 4.2), used in Section 3 of
Ajebbar, Elqorachi, and Jafar (`arXiv:2504.21057v1`).

## Main declarations

- `Papers.arxiv_2504_21057.isSineSub_classification`: classification of linearly independent
  solutions of `IsSineSub` (Ebanks 2023, Theorem 4.2).

## Source correspondence

- Cited external result in Section 3 of
  `integral_kannappan-sine.tex:347-388`:
  Ebanks (2023), Theorem 4.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_21057

section SineSubtractionLaw

variable {S : Type*} [Semigroup S]

private theorem isSineSub_of_inv_G {σ : S ≃* S} (hσ : Function.Involutive σ)
    {F G : S → ℂ} (hFG : IsSineSub σ F G) (hind : LinearIndependent ℂ ![F, G])
    (hG_inv : G ∘ σ = G) :
    (∃ (b c : ℂ) (χ : S → ℂ),
        b ≠ 0 ∧ IsExponential χ ∧ χ ∘ σ ≠ χ ∧
        F = (fun x ↦ b * (χ x - χ (σ x))) ∧
        G = (fun x ↦ (χ x + χ (σ x)) / 2 + c * ((χ x - χ (σ x)) / 2))) ∨
    (∃ (c : ℂ) (χ φ : S → ℂ),
        IsExponential χ ∧ IsSpecialSineAdd χ φ ∧ φ ≠ 0 ∧
        χ ∘ σ = χ ∧ φ ∘ σ = -φ ∧
        F = φ ∧ G = (fun x ↦ χ x + c * φ x)) := by
  have hG_ne : G ≠ 0 := linearIndependent_right_ne_zero hind
  have hGσ : ∀ x : S, G (σ x) = G x := congr_fun hG_inv
  have hF_anti_inv : F ∘ σ = -F := by
    let Fp : S → ℂ := fun x ↦ F x + F (σ x)
    have hFp_sub : IsSineSub σ Fp G := fun x y ↦ by
      dsimp [Fp]
      rw [map_mul σ x (σ y), hFG x y, hFG (σ x) (σ y), hGσ x, hGσ y]
      ring
    have hFp_mul : ∀ x y : S, Fp (x * y) = Fp x * G y - Fp y * G x := fun x y ↦ by
      have h := hFp_sub x (σ y)
      dsimp [Fp] at h ⊢
      rw [hσ y, hGσ y] at h
      linear_combination h
    have hFp_anti : ∀ x y : S, Fp (y * x) = -Fp (x * y) := fun x y ↦ by
      rw [hFp_mul y x, hFp_mul x y]
      ring
    have hFp_zero : Fp = 0 := by
      by_contra hFp_ne
      obtain ⟨x₁, hx₁⟩ : ∃ x₁ : S, Fp x₁ ≠ 0 := by
        by_contra h; push Not at h; exact hFp_ne (funext h)
      have hassoc : ∀ x y z : S,
          Fp x * (G (y * z) - G y * G z) + Fp z * (G (x * y) + G x * G y) = 0 := by
        intro x y z
        have h1 := hFp_mul (x * y) z
        rw [hFp_mul x y] at h1
        have h2 := hFp_mul x (y * z)
        rw [hFp_mul y z, ← mul_assoc] at h2
        linear_combination h1 - h2
      have hG_anti_x₁ : ∀ y : S, G (y * x₁) + G (x₁ * y) = 0 := by
        intro y
        have h := hassoc x₁ y x₁
        have h0 : Fp x₁ * (G (y * x₁) + G (x₁ * y)) = 0 := by linear_combination h
        exact (mul_eq_zero.mp h0).resolve_left hx₁
      have hGx₁_sq0 : G (x₁ * x₁) = 0 := by
        have h := hG_anti_x₁ x₁
        have h2 : 2 * G (x₁ * x₁) = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      have hGx₁_ne : G x₁ ≠ 0 := by
        intro hGx₁0
        have hGy : ∀ y : S, G y = 0 := by
          intro y
          have hy_eq : Fp (x₁ * y) = Fp x₁ * G y := by
            rw [hFp_mul x₁ y, hGx₁0, mul_zero, sub_zero]
          by_cases hGy0 : G y = 0
          · exact hGy0
          · exfalso
            have hFpx₁y : Fp (x₁ * y) ≠ 0 := by
              rw [hy_eq]
              exact mul_ne_zero hx₁ hGy0
            have hG_x₁y_sq : G ((x₁ * y) * (x₁ * y)) = 0 := by
              have h3 := hassoc (x₁ * y) (x₁ * y) (x₁ * y)
              have h4 : 2 * Fp (x₁ * y) * G ((x₁ * y) * (x₁ * y)) = 0 := by linear_combination h3
              exact (mul_eq_zero.mp h4).resolve_left (mul_ne_zero (by norm_num) hFpx₁y)
            have hG_x₁yx₁ : G (x₁ * y * x₁) = 0 := by
              have h3 := hassoc (x₁ * y) x₁ x₁
              rw [hGx₁_sq0, hGx₁0, mul_zero, sub_self, mul_zero, zero_add, mul_zero, add_zero] at h3
              exact (mul_eq_zero.mp h3).resolve_left hx₁
            have h5 := hassoc (x₁ * y) (x₁ * y) x₁
            rw [hGx₁0, mul_zero, sub_zero, hG_x₁y_sq, zero_add, hG_x₁yx₁, mul_zero, zero_add] at h5
            have hG_x₁y0 : G (x₁ * y) = 0 :=
              mul_self_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left hx₁)
            have h6 := hassoc x₁ y x₁
            simp only [hGx₁0, mul_zero, zero_mul, hG_x₁y0, sub_zero, add_zero] at h6
            have hG_yx₁0 : G (y * x₁) = 0 := (mul_eq_zero.mp h6).resolve_left hx₁
            have h8 := hFp_mul (x₁ * y) y
            rw [hG_x₁y0, mul_zero, sub_zero, hy_eq] at h8
            have h9 := hFp_mul x₁ (y * y)
            rw [hGx₁0, mul_zero, sub_zero, ← mul_assoc] at h9
            rw [h8] at h9
            have hGyy : G (y * y) = G y * G y := by
              have hdiff : Fp x₁ * (G y * G y - G (y * y)) = 0 := by linear_combination h9
              exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hx₁)).symm
            have ha := hFp_mul y (y * x₁)
            rw [hG_yx₁0, mul_zero, zero_sub, hFp_anti x₁ y, hy_eq] at ha
            have hb := hFp_mul (y * y) x₁
            rw [hGx₁0, mul_zero, zero_sub, hGyy, ← mul_assoc] at hb
            rw [mul_assoc, ha] at hb
            have hsq : 2 * Fp x₁ * (G y * G y) = 0 := by linear_combination hb
            exact hGy0 (mul_self_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left
              (mul_ne_zero (by norm_num) hx₁)))
        exact hG_ne (funext hGy)
      have hG_xx₁ : ∀ x : S, G (x * x₁) = -G x * G x₁ + (G x₁ ^ 2 / Fp x₁) * Fp x := by
        intro x
        have h := hassoc x x₁ x₁
        rw [hGx₁_sq0, zero_sub] at h
        field_simp [hx₁]
        linear_combination h
      have hG_diag_diff : ∀ y : S,
          G (y * y) - G y ^ 2 =
            -(Fp y / Fp x₁) * (2 * G x₁ * G y - (G x₁ ^ 2 / Fp x₁) * Fp y) := by
        intro y
        have h := hassoc x₁ y y
        have hy : G (x₁ * y) = -G (y * x₁) := eq_neg_of_add_eq_zero_right (hG_anti_x₁ y)
        rw [hy, hG_xx₁ y] at h
        field_simp [hx₁] at h ⊢
        linear_combination h
      have hG_sq0 : ∀ y : S, G (y * y) = 0 := by
        intro y
        have h1 := hassoc y y x₁
        rw [hG_xx₁ y] at h1
        have h2 := hG_diag_diff y
        field_simp [hx₁] at h1 h2
        have h0 : 2 * Fp x₁ ^ 2 * G (y * y) = 0 := by linear_combination h1 + h2
        exact (mul_eq_zero.mp h0).resolve_left
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx₁))
      have hk₀ : ∀ w : S, G w = (G x₁ / Fp x₁) * Fp w := by
        intro w
        have h2 := hG_diag_diff w
        rw [hG_sq0 w, zero_sub] at h2
        field_simp [hx₁] at h2 ⊢
        have hsq : (Fp x₁ * G w - G x₁ * Fp w) ^ 2 = 0 := by linear_combination -h2
        have h0 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        linear_combination h0
      have hFp2 : ∀ u v : S, Fp (u * v) = 0 := fun u v ↦ by
        rw [hFp_mul u v, hk₀ u, hk₀ v]
        ring
      have hFx₁_diag : F (x₁ * σ x₁) = 0 := by
        rw [hFG x₁ x₁, hk₀ x₁]
        ring
      have hFσx₁_x₁ : F (σ x₁ * x₁) = 0 := by
        have h := hFp2 (σ x₁) x₁
        dsimp [Fp] at h
        rw [map_mul, hσ x₁, hFx₁_diag] at h
        simpa using h
      have hFx₁_sq : F (x₁ * x₁) = G x₁ * (F x₁ - F (σ x₁)) := by
        have h := hFG x₁ (σ x₁)
        rw [hσ x₁, hk₀ (σ x₁), hk₀ x₁] at h
        dsimp [Fp] at hx₁ h
        rw [hσ x₁] at h
        field_simp [hx₁] at h
        exact mul_right_cancel₀ hx₁ (by linear_combination h)
      have hway1 : F (x₁ * x₁ * σ x₁) = G x₁ ^ 2 * (F x₁ - F (σ x₁)) := by
        rw [hFG (x₁ * x₁) x₁, hFx₁_sq, hGx₁_sq0, mul_zero, sub_zero]
        ring
      have hway2 : F (x₁ * x₁ * σ x₁) = 0 := by
        rw [mul_assoc, ← hσ (x₁ * σ x₁), hFG x₁ (σ (x₁ * σ x₁)), hGσ (x₁ * σ x₁),
          hk₀ (x₁ * σ x₁), hFp2 x₁ (σ x₁), mul_zero, mul_zero, zero_sub,
          map_mul, hσ x₁, hFσx₁_x₁, zero_mul, neg_zero]
      rw [hway1] at hway2
      have hFx₁_inv : F (σ x₁) = F x₁ := by
        have h0 := (mul_eq_zero.mp hway2).resolve_left (pow_ne_zero 2 hGx₁_ne)
        exact (sub_eq_zero.mp h0).symm
      have hFx₁_sq0 : F (x₁ * x₁) = 0 := by
        rw [hFx₁_sq, hFx₁_inv, sub_self, mul_zero]
      have hFσx₁_sq0 : F (σ (x₁ * x₁)) = 0 := by
        have h := hFp2 x₁ x₁
        dsimp [Fp] at h
        rw [hFx₁_sq0, zero_add] at h
        exact h
      have hFx₁_ne : F x₁ ≠ 0 := by
        intro h0
        apply hx₁
        dsimp [Fp]
        rw [hFx₁_inv, h0, add_zero]
      have hFy_inv : ∀ y : S, F (σ y) = F y := by
        intro y
        have hFyx₁ : 2 * F (y * x₁) = G x₁ * (F y - F (σ y)) := by
          have h := hFG y (σ x₁)
          rw [hσ x₁, hk₀ (σ x₁), hk₀ y] at h
          dsimp [Fp] at h
          rw [hσ x₁, hFx₁_inv] at h
          field_simp [hFx₁_ne] at h
          linear_combination h
        have hw1 : 2 * F (y * x₁ * x₁) = G x₁ ^ 2 * (F y - F (σ y)) := by
          have h := hFG (y * x₁) (σ x₁)
          rw [hσ x₁, hGσ x₁, hk₀ (y * x₁), hFp2 y x₁, mul_zero, mul_zero, sub_zero] at h
          linear_combination 2 * h + G x₁ * hFyx₁
        have hw2 : 2 * F (y * x₁ * x₁) = 0 := by
          rw [mul_assoc, ← hσ (x₁ * x₁), hFG y (σ (x₁ * x₁)), hGσ (x₁ * x₁),
            hk₀ (x₁ * x₁), hFp2 x₁ x₁, mul_zero, mul_zero, zero_sub,
            hFσx₁_sq0, zero_mul, neg_zero, mul_zero]
        rw [hw1] at hw2
        have h0 := (mul_eq_zero.mp hw2).resolve_left (pow_ne_zero 2 hGx₁_ne)
        exact (sub_eq_zero.mp h0).symm
      have hG_lin : G = (2 * G x₁ / Fp x₁) • F := funext fun y ↦ by
        have h := hk₀ y
        dsimp [Fp] at h
        rw [hFy_inv y] at h
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [h]
        ring
      exact not_linearIndependent_pair_iff.mpr (Or.inr ⟨2 * G x₁ / Fp x₁, hG_lin⟩) hind
    funext x
    have h := congr_fun hFp_zero x
    dsimp [Fp] at h
    exact eq_neg_of_add_eq_zero_right h
  have hFσ : ∀ x : S, F (σ x) = -F x := fun x ↦ congr_fun hF_anti_inv x
  have hFG_add_id : IsSineAdd (MulEquiv.refl S) F G := fun x y ↦ by
    have h := hFG x (σ y)
    rw [hσ y, hGσ y, hFσ y] at h
    simpa [sub_neg_eq_add] using h
  rcases isSineAdd_classification (fun _ ↦ rfl) hFG_add_id hind with
    ⟨c, χ₁, χ₂, hc, hχ₁, hχ₂, hχ_ne, _, _, hF_eq, hG_eq⟩ |
    ⟨_, _, hχ, hφ, hφ_ne, _, _, rfl, rfl⟩
  · left
    have hχ₁_inv : χ₁ ∘ σ = χ₂ := funext fun x ↦ by
      have hF1 := congr_fun hF_eq (σ x)
      have hG1 := congr_fun hG_eq (σ x)
      rw [hFσ x, congr_fun hF_eq x] at hF1
      rw [hGσ x, congr_fun hG_eq x] at hG1
      have hF1' : -(χ₁ x - χ₂ x) = χ₁ (σ x) - χ₂ (σ x) :=
        mul_left_cancel₀ hc (by linear_combination hF1)
      have hG1' : χ₁ x + χ₂ x = χ₁ (σ x) + χ₂ (σ x) := by linear_combination 2 * hG1
      have hdiff : 2 * (χ₁ (σ x) - χ₂ x) = 0 := by
        linear_combination -(hG1' + hF1')
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (by norm_num))
    refine ⟨c, 0, χ₁, hc, hχ₁, ?_, ?_, ?_⟩
    · intro h
      exact hχ_ne (hχ₁_inv.symm.trans h).symm
    · rw [hF_eq, ← hχ₁_inv]
      rfl
    · funext x
      have hx := congr_fun hG_eq x
      have hσx : χ₁ (σ x) = χ₂ x := congr_fun hχ₁_inv x
      rw [hx, hσx]
      ring
  · right
    exact ⟨0, G, F, hχ, hφ, hφ_ne, hG_inv, hF_anti_inv, rfl, by ext x; simp⟩

/-- Ebanks (2023), Theorem 4.2: Classification of linearly independent solutions `F, G : S → ℂ`
of `F(x\sigma(y)) = F(x)G(y) - F(y)G(x)` on a semigroup `S` with involutive automorphism
`\sigma`. -/
theorem isSineSub_classification {σ : S ≃* S} (hσ : Function.Involutive σ)
    {F G : S → ℂ} (hFG : IsSineSub σ F G) (hind : LinearIndependent ℂ ![F, G]) :
    (∃ (b c : ℂ) (χ : S → ℂ),
        b ≠ 0 ∧ IsExponential χ ∧ χ ∘ σ ≠ χ ∧
        F = (fun x ↦ b * (χ x - χ (σ x))) ∧
        G = (fun x ↦ (χ x + χ (σ x)) / 2 + c * ((χ x - χ (σ x)) / 2))) ∨
    (∃ (c : ℂ) (χ φ : S → ℂ),
        IsExponential χ ∧ IsSpecialSineAdd χ φ ∧ φ ≠ 0 ∧
        χ ∘ σ = χ ∧ φ ∘ σ = -φ ∧
        F = φ ∧ G = (fun x ↦ χ x + c * φ x)) := by
  by_cases hG_inv : G ∘ σ = G
  · exact isSineSub_of_inv_G hσ hFG hind hG_inv
  · by_cases hF_anti : F ∘ σ = -F
    · have hFσ : ∀ x : S, F (σ x) = -F x := congr_fun hF_anti
      obtain ⟨x₀, hx₀⟩ := linearIndependent_exists_left_ne_zero hind
      let c : ℂ := (G x₀ - G (σ x₀)) / (2 * F x₀)
      have hG_rel : ∀ y : S, G y - G (σ y) = 2 * c * F y := by
        intro y
        have h1 := hFG x₀ y
        have h2 := hFG (σ x₀) (σ y)
        rw [hσ y, hFσ x₀, hFσ y] at h2
        have hanti_prod : ∀ a b : S, F (a * b) = -F (σ (b * a)) := by
          intro a b
          calc
            F (a * b) = F (a * σ (σ b)) := by rw [hσ b]
            _ = -(F (σ b * σ a)) := by rw [hFG a (σ b), hFG (σ b) a]; ring
            _ = -F (σ (b * a)) := by rw [map_mul]
        have hrel2 : F (x₀ * σ y) = -F (σ x₀ * y) := by
          calc
            F (x₀ * σ y) = -F (σ (σ y * x₀)) := hanti_prod x₀ (σ y)
            _ = F (σ y * x₀) := by rw [hFσ, neg_neg]
            _ = F (σ y * σ (σ x₀)) := by rw [hσ x₀]
            _ = -(F (σ x₀ * σ (σ y))) := by rw [hFG (σ y) (σ x₀), hFG (σ x₀) (σ y)]; ring
            _ = -F (σ x₀ * y) := by rw [hσ y]
        rw [h1, h2] at hrel2
        have hdiff : F x₀ * (G y - G (σ y)) = F y * (G x₀ - G (σ x₀)) := by
          linear_combination hrel2
        dsimp [c]
        field_simp [hx₀]
        linear_combination hdiff
      let G' : S → ℂ := fun x ↦ G x - c * F x
      have hG'_inv : G' ∘ σ = G' := funext fun x ↦ by
        dsimp [G']
        have h := hG_rel x
        rw [hFσ x]
        linear_combination -h
      have hFG'_sub : IsSineSub σ F G' := fun x y ↦ by
        dsimp [G']
        rw [hFG x y]
        ring
      have hind' : LinearIndependent ℂ ![F, G'] := by
        have hG'_eq : G' = G - c • F := funext fun x ↦ by simp [G', sub_eq_add_neg]
        rw [hG'_eq]
        exact linearIndependent_pair_swap
          (linearIndependent_pair_sub_left c (linearIndependent_pair_swap hind))
      rcases isSineSub_of_inv_G hσ hFG'_sub hind' hG'_inv with
        ⟨b, c₀, χ, hb, hχ, hχ_ne, hF_eq, hG'_eq⟩ |
        ⟨c₀, χ, φ, hχ, hφ, hφ_ne, hχ_inv, hφ_inv, hF_eq, hG'_eq⟩
      · left
        refine ⟨b, c₀ + 2 * b * c, χ, hb, hχ, hχ_ne, hF_eq, funext fun x ↦ ?_⟩
        have hxF := congr_fun hF_eq x
        have hxG' := congr_fun hG'_eq x
        dsimp [G'] at hxG'
        rw [hxF] at hxG'
        linear_combination hxG'
      · right
        refine ⟨c₀ + c, χ, φ, hχ, hφ, hφ_ne, hχ_inv, hφ_inv, hF_eq, funext fun x ↦ ?_⟩
        have hxF := congr_fun hF_eq x
        have hxG' := congr_fun hG'_eq x
        dsimp [G'] at hxG'
        rw [hxF] at hxG'
        linear_combination hxG'
    · exfalso
      let Fp : S → ℂ := fun x ↦ F x + F (σ x)
      let Gp : S → ℂ := fun x ↦ G x + G (σ x)
      have hFp_ne : Fp ≠ 0 := fun h ↦ hF_anti (funext fun x ↦
        eq_neg_of_add_eq_zero_right (congr_fun h x))
      obtain ⟨z₀, hz₀⟩ : ∃ z₀ : S, Fp z₀ ≠ 0 := by
        by_contra h; push Not at h; exact hFp_ne (funext h)
      have hmaster : ∀ x y z : S,
          F x * (G (y * z) + G (y * σ z) - G y * Gp z) +
            Fp z * (G x * G y + G (x * σ y)) = 0 := by
        intro x y z
        have hstar : ∀ w : S,
            F x * (G (y * w) - G y * G w) + F y * G x * (G w - G (σ w)) +
              F (σ w) * G x * G y + F w * G (x * σ y) = 0 := by
          intro w
          have ha : F (x * σ y * σ w) =
              (F x * G y - F y * G x) * G w - F w * G (x * σ y) := by
            rw [hFG (x * σ y) w, hFG x y]
          have hb : F (x * σ y * σ w) =
              F x * G (y * w) - (F y * G (σ w) - F (σ w) * G y) * G x := by
            rw [mul_assoc, ← map_mul σ y w, hFG x (y * w), ← hσ w, hFG y (σ w), hσ w]
          linear_combination ha - hb
        have hs1 := hstar z
        have hs2 := hstar (σ z)
        rw [hσ z] at hs2
        dsimp [Fp, Gp]
        linear_combination hs1 + hs2
      let ψ : S → ℂ := fun y ↦ -(G (y * z₀) + G (y * σ z₀) - G y * Gp z₀) / Fp z₀
      have hG_psi : ∀ x y : S, G (x * σ y) + G x * G y = F x * ψ y := by
        intro x y
        have h := hmaster x y z₀
        dsimp [ψ]
        field_simp [hz₀]
        linear_combination h
      have hG_psi2 : ∀ y z : S, G (y * z) + G (y * σ z) - G y * Gp z = -Fp z * ψ y := by
        intro y z
        obtain ⟨x₀, hx₀⟩ := linearIndependent_exists_left_ne_zero hind
        have h := hmaster x₀ y z
        have hgp := hG_psi x₀ y
        have h0 : F x₀ * (G (y * z) + G (y * σ z) - G y * Gp z + Fp z * ψ y) = 0 := by
          linear_combination h - Fp z * hgp
        have hsub := (mul_eq_zero.mp h0).resolve_left hx₀
        linear_combination hsub
      have hGGp : ∀ x y : S, 2 * G x * Gp y = F x * (ψ y + ψ (σ y)) + Fp y * ψ x := by
        intro x y
        have h1 := hG_psi x y
        have h2 := hG_psi x (σ y)
        rw [hσ y] at h2
        have h3 := hG_psi2 x y
        dsimp [Gp] at h3 ⊢
        linear_combination h1 + h2 - h3
      by_cases hGp0 : Gp = 0
      · have hG_anti : ∀ x : S, G (σ x) = -G x := fun x ↦
          eq_neg_of_add_eq_zero_right (congr_fun hGp0 x)
        obtain ⟨c₁, hc₁_def⟩ : ∃ c₁ : ℂ, c₁ = -((ψ z₀ + ψ (σ z₀)) / Fp z₀) := ⟨_, rfl⟩
        have hc₁_mul : c₁ * Fp z₀ = -(ψ z₀ + ψ (σ z₀)) := by
          rw [hc₁_def, neg_mul, div_mul_cancel₀ _ hz₀]
        have hpsi_F : ∀ x : S, ψ x = c₁ * F x := by
          intro x
          have h := hGGp x z₀
          simp only [congr_fun hGp0 z₀, Pi.zero_apply, mul_zero] at h
          have hmul : Fp z₀ * (ψ x - c₁ * F x) = 0 := by
            linear_combination -h - F x * hc₁_mul
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hz₀)
        have hc₁0 : c₁ = 0 := by
          have h := hG_psi z₀ z₀
          rw [hpsi_F z₀] at h
          have h' := hG_psi (σ z₀) (σ z₀)
          rw [hσ z₀, hG_anti z₀, hpsi_F (σ z₀)] at h'
          have h'' : G (σ z₀ * z₀) = -G (z₀ * σ z₀) := by
            have := hG_anti (z₀ * σ z₀); rw [map_mul, hσ z₀] at this; exact this
          rw [h''] at h'
          have h2 := hG_psi z₀ (σ z₀)
          rw [hσ z₀, hG_anti z₀, hpsi_F (σ z₀)] at h2
          have h2' := hG_psi (σ z₀) z₀
          rw [hG_anti z₀, hpsi_F z₀] at h2'
          have h2'' : G (σ z₀ * σ z₀) = -G (z₀ * z₀) := by
            have := hG_anti (z₀ * z₀); rw [map_mul] at this; exact this
          rw [h2''] at h2'
          have hs : c₁ * (Fp z₀ * Fp z₀) = 0 := by
            dsimp [Fp]
            linear_combination -h - h' - h2 - h2'
          exact (mul_eq_zero.mp hs).resolve_right (mul_ne_zero hz₀ hz₀)
        have hG_mul : ∀ u v : S, G (u * v) = G u * G v := fun u v ↦ by
          have hp := hG_psi u (σ v)
          rw [hσ v, hG_anti v, hpsi_F (σ v), hc₁0, zero_mul, mul_zero] at hp
          linear_combination hp
        exact linearIndependent_right_ne_zero hind (funext fun x ↦ by
          have h1' := hG_anti (x * x)
          rw [hG_mul x x, map_mul, hG_mul (σ x) (σ x), hG_anti x] at h1'
          have hsq : 2 * (G x * G x) = 0 := by linear_combination h1'
          exact mul_self_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left (by norm_num)))
      · obtain ⟨y₁, hy₁⟩ : ∃ y₁ : S, Gp y₁ ≠ 0 := by
          by_contra h; push Not at h; exact hGp0 (funext h)
        have hFp_y₁ : Fp y₁ ≠ 0 := by
          intro hFp0
          have hlin : G = ((ψ y₁ + ψ (σ y₁)) / (2 * Gp y₁)) • F := funext fun x ↦ by
            have h := hGGp x y₁
            rw [hFp0, zero_mul, add_zero] at h
            simp only [Pi.smul_apply, smul_eq_mul]
            field_simp [hy₁]
            linear_combination h
          exact not_linearIndependent_pair_iff.mpr
            (Or.inr ⟨(ψ y₁ + ψ (σ y₁)) / (2 * Gp y₁), hlin⟩) hind
        obtain ⟨p, hp_def⟩ : ∃ p : ℂ, p = (2 * Gp y₁) / Fp y₁ := ⟨_, rfl⟩
        obtain ⟨q, hq_def⟩ : ∃ q : ℂ, q = -((ψ y₁ + ψ (σ y₁)) / Fp y₁) := ⟨_, rfl⟩
        have hp_mul : p * Fp y₁ = 2 * Gp y₁ := by rw [hp_def]; exact div_mul_cancel₀ _ hFp_y₁
        have hq_mul : q * Fp y₁ = -(ψ y₁ + ψ (σ y₁)) := by
          rw [hq_def, neg_mul, div_mul_cancel₀ _ hFp_y₁]
        have hpsi_lin : ∀ x : S, ψ x = p * G x + q * F x := by
          intro x
          have h := hGGp x y₁
          have hmul : Fp y₁ * (ψ x - (p * G x + q * F x)) = 0 := by
            linear_combination -h - G x * hp_mul - F x * hq_mul
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hFp_y₁)
        have hG_bilin : ∀ x y : S,
            G (x * σ y) = -G x * G y + p * F x * G y + q * F x * F y := by
          intro x y
          have h := hG_psi x y
          rw [hpsi_lin y] at h
          linear_combination h
        obtain ⟨d, hd_sq⟩ := exists_complex_sq (p ^ 2 + 4 * q)
        obtain ⟨r₁, hr₁_def⟩ : ∃ r₁ : ℂ, r₁ = (p + d) / 2 := ⟨_, rfl⟩
        obtain ⟨r₂, hr₂_def⟩ : ∃ r₂ : ℂ, r₂ = (p - d) / 2 := ⟨_, rfl⟩
        have hr12 : r₁ + r₂ = p := by rw [hr₁_def, hr₂_def]; ring
        have hq12 : r₁ * r₂ + q = 0 := by rw [hr₁_def, hr₂_def]; linear_combination -hd_sq / 4
        let χ₁ : S → ℂ := fun x ↦ -G x + r₁ * F x
        let χ₂ : S → ℂ := fun x ↦ -G x + r₂ * F x
        have hχ₁_cross : ∀ x y : S, χ₁ (x * σ y) = χ₂ x * χ₁ y := fun x y ↦ by
          dsimp [χ₁, χ₂]
          rw [hG_bilin x y, hFG x y]
          linear_combination F x * G y * hr12 - F x * F y * hq12
        have hχ₂_cross : ∀ x y : S, χ₂ (x * σ y) = χ₁ x * χ₂ y := fun x y ↦ by
          dsimp [χ₁, χ₂]
          rw [hG_bilin x y, hFG x y]
          linear_combination F x * G y * hr12 - F x * F y * hq12
        have hχ₁_ne : χ₁ ≠ 0 := by
          intro h0
          have h : r₁ • F + (-1 : ℂ) • G = 0 := funext fun x ↦ by
            have hx := congr_fun h0 x
            dsimp [χ₁] at hx
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            linear_combination hx
          have h1 := (linearIndependent_pair_iff.mp hind r₁ (-1) h).2
          norm_num at h1
        have hχ₂_ne : χ₂ ≠ 0 := by
          intro h0
          have h : r₂ • F + (-1 : ℂ) • G = 0 := funext fun x ↦ by
            have hx := congr_fun h0 x
            dsimp [χ₂] at hx
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            linear_combination hx
          have h1 := (linearIndependent_pair_iff.mp hind r₂ (-1) h).2
          norm_num at h1
        obtain ⟨u₁, hu₁⟩ : ∃ u₁ : S, χ₁ u₁ ≠ 0 := by
          by_contra h; push Not at h; exact hχ₁_ne (funext h)
        obtain ⟨u₂, hu₂⟩ : ∃ u₂ : S, χ₂ u₂ ≠ 0 := by
          by_contra h; push Not at h; exact hχ₂_ne (funext h)
        have hrel1 : ∀ x y : S, χ₂ u₁ * χ₁ (x * y) = χ₁ u₁ * χ₂ x * χ₁ y := fun x y ↦ by
          have h1 := hχ₁_cross (u₁ * σ x) y
          rw [hχ₂_cross u₁ x] at h1
          have h2 := hχ₁_cross u₁ (x * y)
          rw [map_mul, ← mul_assoc, h1] at h2
          exact h2.symm
        have hu₁₂ : χ₂ u₁ ≠ 0 := by
          intro h0
          have h := hrel1 u₂ u₁
          rw [h0, zero_mul] at h
          have h1 := (mul_eq_zero.mp h.symm).resolve_right hu₁
          exact absurd ((mul_eq_zero.mp h1).resolve_right hu₂) hu₁
        have hrel2 : ∀ x y : S, χ₁ u₁ * χ₂ (x * y) = χ₂ u₁ * χ₁ x * χ₂ y := fun x y ↦ by
          have h1 := hχ₂_cross (u₁ * σ x) y
          rw [hχ₁_cross u₁ x] at h1
          have h2 := hχ₂_cross u₁ (x * y)
          rw [map_mul, ← mul_assoc, h1] at h2
          exact h2.symm
        have hχ₁_sq : χ₁ (u₁ * u₁) = χ₁ u₁ * χ₁ u₁ := by
          have h := hrel1 u₁ u₁
          have hdiff : χ₂ u₁ * (χ₁ (u₁ * u₁) - χ₁ u₁ * χ₁ u₁) = 0 := by linear_combination h
          exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hu₁₂)
        have hχ₂_sq : χ₂ (u₁ * u₁) = χ₂ u₁ * χ₂ u₁ := by
          have h := hrel2 u₁ u₁
          have hdiff : χ₁ u₁ * (χ₂ (u₁ * u₁) - χ₂ u₁ * χ₂ u₁) = 0 := by linear_combination h
          exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hu₁)
        have hu_eq : χ₂ u₁ = χ₁ u₁ := by
          have ha := hrel1 (u₁ * u₁) u₁
          rw [hχ₂_sq] at ha
          have hb := hrel1 u₁ (u₁ * u₁)
          rw [hχ₁_sq, ← mul_assoc] at hb
          rw [ha] at hb
          have hdiff : χ₁ u₁ ^ 2 * χ₂ u₁ * (χ₂ u₁ - χ₁ u₁) = 0 := by linear_combination hb
          have h0 := (mul_eq_zero.mp hdiff).resolve_left
            (mul_ne_zero (pow_ne_zero 2 hu₁) hu₁₂)
          exact sub_eq_zero.mp h0
        have hcross1 : ∀ x y : S, χ₁ (x * y) = χ₂ x * χ₁ y := fun x y ↦ by
          have h := hrel1 x y
          rw [hu_eq] at h
          have hdiff : χ₁ u₁ * (χ₁ (x * y) - χ₂ x * χ₁ y) = 0 := by linear_combination h
          exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hu₁)
        have hcross2 : ∀ x y : S, χ₂ (x * y) = χ₁ x * χ₂ y := fun x y ↦ by
          have h := hrel2 x y
          rw [hu_eq] at h
          have hdiff : χ₁ u₁ * (χ₂ (x * y) - χ₁ x * χ₂ y) = 0 := by linear_combination h
          exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hu₁)
        have hχ_eq : χ₁ = χ₂ := funext fun x ↦ by
          have ha := hcross1 (x * u₁) u₁
          rw [hcross2 x u₁] at ha
          have hb := hcross1 x (u₁ * u₁)
          rw [hcross1 u₁ u₁, hu_eq, ← mul_assoc] at hb
          rw [ha, hu_eq] at hb
          have hdiff : χ₁ u₁ ^ 2 * (χ₁ x - χ₂ x) = 0 := by linear_combination hb
          exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (pow_ne_zero 2 hu₁))
        have hχ₁_inv : ∀ y : S, χ₁ (σ y) = χ₁ y := fun y ↦ by
          have h1 := hχ₁_cross u₁ y
          have h3 := hcross1 u₁ (σ y)
          rw [← hχ_eq] at h1 h3
          exact mul_left_cancel₀ hu₁ (h3.symm.trans h1)
        have hG'_inv : (fun y ↦ G y - r₁ * F y) ∘ σ = fun y ↦ G y - r₁ * F y := funext fun y ↦ by
          have hy := hχ₁_inv y
          dsimp [χ₁] at hy ⊢
          linear_combination -hy
        have hFG'_sub : IsSineSub σ F (fun y ↦ G y - r₁ * F y) := fun a b ↦ by
          rw [hFG a b]; ring
        have hind' : LinearIndependent ℂ ![F, fun y ↦ G y - r₁ * F y] := by
          have heq : (fun y ↦ G y - r₁ * F y) = G - r₁ • F :=
            funext fun y ↦ by simp [sub_eq_add_neg]
          rw [heq]
          exact linearIndependent_pair_swap
            (linearIndependent_pair_sub_left r₁ (linearIndependent_pair_swap hind))
        apply hF_anti
        rcases isSineSub_of_inv_G hσ hFG'_sub hind' hG'_inv with
          ⟨b, _, χ, _, _, _, hFeq, _⟩ | ⟨_, χ, φ, _, _, _, _, hφ_inv, hFeq, _⟩
        · funext y
          simp only [Function.comp_apply, Pi.neg_apply, hFeq, hσ y]
          ring
        · rw [hFeq]
          exact hφ_inv

end SineSubtractionLaw

end Papers.arxiv_2504_21057

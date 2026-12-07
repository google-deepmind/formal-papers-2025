module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Mehtaab Sawhney, "Bounds for
   monochromatic solutions to $\{x+y,xy\}$", arXiv:2511.09365, https://arxiv.org/abs/2511.09365v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09365.InverseTheoremFourier

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Auxiliary Estimates for Claim `gen-avg-tau`

This module provides uniform-averaging identities, Cauchy--Schwarz reductions from exponential-sum
correlation averages to two-fold `diffOpScaled` box averages, and quantitative
exponential/logarithm parameter estimates supporting Claim `\label{gen-avg-tau}` in Section 5.2
of Green and Sawhney (`arXiv:2511.09365v2`), under standard Lean axioms.

## Main declarations

* `norm_sq_unifAvg_eq`: expansion of `‖unifAvg S g‖ ^ 2` into a product-set correlation average.
* `normalized_to_box_diffOp`: shift substitution, pigeonholing, phase absorption, and double
  Cauchy--Schwarz reduction to the two-fold `diffOpScaled` average.
* `q_le_log_x`, `subblock_Y_bounds`, `crit_cond_of_large`, `T_H_bounds_of_large`,
  `shift_error_I_le`: quantitative Proposition 5.1 parameter estimates.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Section 5:
* `\label{q-logx}` (line 595): `q_le_log_x`.
* `\label{p1p2k}` (line 546): `crit_cond_of_large`.
* `\label{eq317}` and double Cauchy--Schwarz (lines 633--654): `normalized_to_box_diffOp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset

/-! ### 1. Uniform Averaging and Pigeonhole Helpers -/

theorem unifAvg_re_eq {α : Type*} (S : Finset α) (f : α → ℂ) :
    (unifAvg S f).re = (S.card : ℝ)⁻¹ * ∑ x ∈ S, (f x).re := by
  rw [unifAvg_def, Complex.mul_re]
  have hcast : ((S.card : ℂ)⁻¹) = (((S.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero, Complex.re_sum]

theorem unifAvg_swap_eq {α β : Type*} (A : Finset α) (B : Finset β) (f : α → β → ℂ) :
    unifAvg A (fun a ↦ unifAvg B (fun b ↦ f a b)) =
      unifAvg B (fun b ↦ unifAvg A (fun a ↦ f a b)) := by
  simp only [unifAvg_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem unifAvg_const_mul_eq {α : Type*} (S : Finset α) (c : ℂ) (f : α → ℂ) :
    unifAvg S (fun x ↦ c * f x) = c * unifAvg S f := by
  simp only [unifAvg_def, ← Finset.mul_sum]; ring

theorem unifAvg_add_eq {α : Type*} (S : Finset α) (f g : α → ℂ) :
    unifAvg S (fun x ↦ f x + g x) = unifAvg S f + unifAvg S g := by
  simp only [unifAvg_def, Finset.sum_add_distrib, mul_add]

theorem unifAvg_sum_eq {α ι : Type*} (S : Finset α) (I : Finset ι) (f : ι → α → ℂ) :
    unifAvg S (fun x ↦ ∑ i ∈ I, f i x) = ∑ i ∈ I, unifAvg S (fun x ↦ f i x) := by
  simp only [unifAvg_def, Finset.mul_sum]; exact Finset.sum_comm

theorem unifAvg_re_le_of_le {α : Type*} {S : Finset α} {f : α → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ x ∈ S, f x ≤ B) :
    (unifAvg S (fun x ↦ (f x : ℂ))).re ≤ B := by
  by_cases hS : S.card = 0
  · rw [Finset.card_eq_zero] at hS; simpa [hS] using hB
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
  rw [unifAvg_ofReal_re]
  calc (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x
      ≤ (S.card : ℝ)⁻¹ * ∑ _x ∈ S, B := by gcongr with x hx; exact hf x hx
    _ = B := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hSpos.ne', one_mul]

theorem unifAvg_re_mono {α : Type*} (S : Finset α) {f g : α → ℝ}
    (hfg : ∀ x ∈ S, f x ≤ g x) :
    (unifAvg S (fun x ↦ (f x : ℂ))).re ≤ (unifAvg S (fun x ↦ (g x : ℂ))).re := by
  rw [unifAvg_ofReal_re, unifAvg_ofReal_re]
  gcongr with x hx; exact hfg x hx

theorem exists_ge_of_unifAvg_re_ge {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {f : α → ℝ} {B : ℝ} (havg : B ≤ (unifAvg S (fun x ↦ (f x : ℂ))).re) :
    ∃ x ∈ S, B ≤ f x := by
  by_contra! hlt
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  rw [unifAvg_ofReal_re] at havg
  have hsum_lt : ∑ x ∈ S, f x < ∑ _x ∈ S, B := Finset.sum_lt_sum (fun x hx ↦ (hlt x hx).le)
    ⟨hS.choose, hS.choose_spec, hlt _ hS.choose_spec⟩
  have hlt2 : (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x < (S.card : ℝ)⁻¹ * ∑ _x ∈ S, B :=
    mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hSpos)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hSpos.ne', one_mul] at hlt2
  linarith

theorem norm_sq_unifAvg_eq {α : Type*} (S : Finset α) (g : α → ℂ) :
    ((‖unifAvg S g‖ ^ 2 : ℝ) : ℂ) =
      unifAvg (S ×ˢ S) (fun p ↦ g p.1 * starRingEnd ℂ (g p.2)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [unifAvg_def, Finset.card_product, Nat.cast_mul, map_mul, map_inv₀,
    Complex.conj_natCast, map_sum, Finset.sum_product, mul_inv]
  rw [mul_mul_mul_comm, Finset.sum_mul_sum]

theorem unifAvg_image_natCast (S : Finset ℕ) (f : ℤ → ℂ) :
    unifAvg (S.image (Nat.cast : ℕ → ℤ)) f = unifAvg S (fun n ↦ f (n : ℤ)) := by
  rw [unifAvg_def, unifAvg_def, Finset.card_image_of_injective S Nat.cast_injective,
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h)]

theorem unifAvg_Ico_natCast {a b : ℕ} (f : ℤ → ℂ) :
    unifAvg (Finset.Ico a b) (fun n ↦ f (n : ℤ)) =
      unifAvg (Finset.Ico (a : ℤ) (b : ℤ)) f := by
  rw [unifAvg_def, unifAvg_def]
  have hcard : (Finset.Ico a b).card = (Finset.Ico (a : ℤ) (b : ℤ)).card := by
    rw [Nat.card_Ico, Int.card_Ico]; omega
  rw [hcard]; congr 1
  refine Finset.sum_bij (fun n _ ↦ (n : ℤ)) (fun n hn ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun m hm ↦ ⟨m.toNat, ?_, by rw [Finset.mem_Ico] at hm; omega⟩) (fun _ _ ↦ rfl)
  · rw [Finset.mem_Ico] at hn ⊢; omega
  · rw [Finset.mem_Ico] at hm ⊢; omega

/-! ### 2. Shift and Double Cauchy--Schwarz Reduction -/

private lemma shift_double_inner_bound {lam : ℕ} {a_I b_I : ℕ} {X : ℝ}
    (hX1 : 1 ≤ X) (hI_lt : a_I < b_I) {f₁ ψ : ℤ → ℂ} (hf₁ : IsOneBounded f₁)
    (hψ : IsOneBounded ψ) (p₁ p₂ t₁ t₂ : ℕ) :
    let h_n : ℤ := -((lam : ℤ) * (p₁ : ℤ) * (t₂ : ℤ) + (lam : ℤ) * (p₂ : ℤ) * (t₁ : ℤ))
    let h_x : ℤ := (p₁ : ℤ) * (t₁ : ℤ) + (p₂ : ℤ) * (t₂ : ℤ)
    ‖unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
        f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
          starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ))))) -
      unifAvg (dyadicInterval X) (fun x ↦
        ψ ((x : ℤ) + h_x) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
          f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ) +
              (lam : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2) * (t₁ : ℤ)) *
            starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ) +
              (lam : ℤ) * ((p₂ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2) * (t₂ : ℤ)))))‖ ≤
      2 * (h_n.natAbs : ℝ) / ((b_I - a_I : ℕ) : ℝ) +
        2 * (h_x.natAbs : ℝ) / ((dyadicInterval X).card : ℝ) := by
  intro h_n h_x
  let A₀ : ℂ := unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) *
    unifAvg (Finset.Ico a_I b_I) (fun n ↦
      f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
        starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))
  let G_x : ℤ → ℂ := fun x ↦ ψ x * unifAvg (Finset.Ico a_I b_I) (fun n ↦
    f₁ (((n : ℤ) + h_n) * (p₂ : ℤ) + (lam : ℤ) * x * (p₁ : ℤ)) *
      starRingEnd ℂ (f₁ (((n : ℤ) + h_n) * (p₁ : ℤ) + (lam : ℤ) * x * (p₂ : ℤ))))
  let A₁ : ℂ := unifAvg (dyadicInterval X) (fun x ↦ G_x (x : ℤ))
  let A₂ : ℂ := unifAvg (dyadicInterval X) (fun x ↦ G_x ((x : ℤ) + h_x))
  have h1 : ‖A₀ - A₁‖ ≤ 2 * (h_n.natAbs : ℝ) / ((b_I - a_I : ℕ) : ℝ) := by
    have hdiff : A₀ - A₁ = unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) *
        (unifAvg (Finset.Ico a_I b_I) (fun n ↦
          f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
            starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))) -
         unifAvg (Finset.Ico a_I b_I) (fun n ↦
          f₁ (((n : ℤ) + h_n) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
            starRingEnd ℂ
              (f₁ (((n : ℤ) + h_n) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))) := by
      simp only [A₀, A₁, G_x, unifAvg_def, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hdiff]
    refine norm_unifAvg_le _ _ (by positivity) fun x _ ↦ ?_
    rw [norm_mul]
    have hx_bd : ‖unifAvg (Finset.Ico a_I b_I) (fun n ↦
          f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
            starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))) -
        unifAvg (Finset.Ico a_I b_I) (fun n ↦
          f₁ (((n : ℤ) + h_n) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
            starRingEnd ℂ (f₁ (((n : ℤ) + h_n) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ))))‖ ≤
        2 * (h_n.natAbs : ℝ) / ((b_I - a_I : ℕ) : ℝ) := by
      let g_n : ℤ → ℂ := fun n ↦
        f₁ (n * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
          starRingEnd ℂ (f₁ (n * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))
      have hg_bdd : IsOneBounded g_n := fun n ↦ by
        dsimp [g_n]; rw [norm_mul, Complex.norm_conj]
        calc ‖f₁ _‖ * ‖f₁ _‖ ≤ 1 * ‖f₁ _‖ := mul_le_mul_of_nonneg_right (hf₁ _) (norm_nonneg _)
          _ ≤ 1 := by linarith [hf₁ (n * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ))]
      rw [unifAvg_Ico_natCast g_n, unifAvg_Ico_natCast (fun n ↦ g_n (n + h_n))]
      have hsh := norm_unifAvg_Ico_sub_shift_le (a := (a_I : ℤ)) (b := (b_I : ℤ))
        (by exact_mod_cast hI_lt) hg_bdd h_n
      rwa [show ((b_I : ℤ) - (a_I : ℤ)).toNat = b_I - a_I by omega] at hsh
    calc ‖ψ (x : ℤ)‖ * ‖_ - _‖
        ≤ 1 * (2 * (h_n.natAbs : ℝ) / ((b_I - a_I : ℕ) : ℝ)) :=
          mul_le_mul (hψ _) hx_bd (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hGx_bdd : IsOneBounded G_x := fun x ↦ by
    dsimp [G_x]; rw [norm_mul]
    have hinner : ‖unifAvg (Finset.Ico a_I b_I) (fun n ↦
        f₁ (((n : ℤ) + h_n) * (p₂ : ℤ) + (lam : ℤ) * x * (p₁ : ℤ)) *
          starRingEnd ℂ (f₁ (((n : ℤ) + h_n) * (p₁ : ℤ) + (lam : ℤ) * x * (p₂ : ℤ))))‖ ≤ 1 :=
      norm_unifAvg_le _ _ zero_le_one fun n _ ↦ by
        rw [norm_mul, Complex.norm_conj]
        calc ‖f₁ _‖ * ‖f₁ _‖ ≤ 1 * ‖f₁ _‖ := mul_le_mul_of_nonneg_right (hf₁ _) (norm_nonneg _)
          _ ≤ 1 := by linarith [hf₁ (((n : ℤ) + h_n) * (p₁ : ℤ) + (lam : ℤ) * x * (p₂ : ℤ))]
    calc ‖ψ x‖ * ‖unifAvg (Finset.Ico a_I b_I) _‖ ≤ 1 * 1 :=
          mul_le_mul (hψ _) hinner (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h2 : ‖A₁ - A₂‖ ≤ 2 * (h_x.natAbs : ℝ) / ((dyadicInterval X).card : ℝ) :=
    ord_avg_shift_dyadic hX1 hGx_bdd h_x
  have hA₂_eq : A₂ = unifAvg (dyadicInterval X) (fun x ↦
      ψ ((x : ℤ) + h_x) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
        f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ) +
            (lam : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2) * (t₁ : ℤ)) *
          starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ) +
            (lam : ℤ) * ((p₂ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2) * (t₂ : ℤ))))) := by
    refine congrArg (unifAvg (dyadicInterval X)) (funext fun x ↦ ?_)
    dsimp [G_x]; congr 1
    refine congrArg (unifAvg (Finset.Ico a_I b_I)) (funext fun n ↦ ?_)
    have e1 : ((n : ℤ) + h_n) * (p₂ : ℤ) + (lam : ℤ) * ((x : ℤ) + h_x) * (p₁ : ℤ) =
        (n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ) +
          (lam : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2) * (t₁ : ℤ) := by
      dsimp [h_n, h_x]; ring
    have e2 : ((n : ℤ) + h_n) * (p₁ : ℤ) + (lam : ℤ) * ((x : ℤ) + h_x) * (p₂ : ℤ) =
        (n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ) +
          (lam : ℤ) * ((p₂ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2) * (t₂ : ℤ) := by
      dsimp [h_n, h_x]; ring
    rw [e1, e2]
  rw [← hA₂_eq]
  calc ‖A₀ - A₂‖ = ‖(A₀ - A₁) + (A₁ - A₂)‖ := by ring_nf
    _ ≤ ‖A₀ - A₁‖ + ‖A₁ - A₂‖ := norm_add_le _ _
    _ ≤ _ := add_le_add h1 h2

private lemma unifAvg_prod_three {α β γ δ : Type*} (A : Finset α) (B : Finset β)
    (C : Finset γ) (D : Finset δ) (f : α → β → γ → δ → ℂ) :
    unifAvg (A ×ˢ B ×ˢ C ×ˢ D) (fun q ↦ f q.1 q.2.1 q.2.2.1 q.2.2.2) =
      unifAvg A (fun a ↦ unifAvg B (fun b ↦ unifAvg C (fun c ↦
        unifAvg D (fun d ↦ f a b c d)))) := by
  rw [unifAvg_product A (B ×ˢ C ×ˢ D) (fun a q ↦ f a q.1 q.2.1 q.2.2)]
  refine congrArg (unifAvg A) (funext fun a ↦ ?_)
  rw [unifAvg_product B (C ×ˢ D) (fun b q ↦ f a b q.1 q.2)]
  refine congrArg (unifAvg B) (funext fun b ↦ ?_)
  exact unifAvg_product C D (fun c d ↦ f a b c d)

private lemma unifAvg_prod_four {α β γ δ ε : Type*} (A : Finset α) (B : Finset β)
    (C : Finset γ) (D : Finset δ) (E : Finset ε) (f : α → β → γ → δ → ε → ℂ) :
    unifAvg (A ×ˢ B ×ˢ C ×ˢ D ×ˢ E) (fun q ↦ f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) =
      unifAvg A (fun a ↦ unifAvg B (fun b ↦ unifAvg C (fun c ↦
        unifAvg D (fun d ↦ unifAvg E (fun e ↦ f a b c d e))))) := by
  rw [unifAvg_product A (B ×ˢ C ×ˢ D ×ˢ E) (fun a q ↦ f a q.1 q.2.1 q.2.2.1 q.2.2.2)]
  refine congrArg (unifAvg A) (funext fun a ↦ ?_)
  exact unifAvg_prod_three B C D E (f a)

private lemma double_cs_corr_to_diffOp {S₁ S₂ : Finset ℕ} {X : ℝ} {T₁ T₂ : ℕ}
    {F₁ F₂ : ℕ → ℕ → ℕ → ℕ → ℂ} {ψ : ℤ → ℂ} {η : ℝ}
    (hη : 0 ≤ η)
    (hF₁ : ∀ p₁ p₂ x t₁, ‖F₁ p₁ p₂ x t₁‖ ≤ 1)
    (hF₂ : ∀ p₁ p₂ x t₂, ‖F₂ p₁ p₂ x t₂‖ ≤ 1)
    (havg : η ≤ (unifAvg (S₁ ×ˢ S₂ ×ˢ dyadicInterval X ×ˢ intervalIcc T₁ ×ˢ intervalIcc T₂)
      (fun q ↦
        F₁ q.1 q.2.1 q.2.2.1 q.2.2.2.1 * F₂ q.1 q.2.1 q.2.2.1 q.2.2.2.2 *
          ψ ((q.2.2.1 : ℤ) + (q.1 : ℤ) * (q.2.2.2.1 : ℤ) +
            (q.2.1 : ℤ) * (q.2.2.2.2 : ℤ)))).re) :
    η ^ 4 ≤ (unifAvg (dyadicInterval X) (fun n ↦
      unifAvg (intervalIcc T₁ ×ˢ intervalIcc T₁) (fun t₁ ↦
        unifAvg (intervalIcc T₂ ×ˢ intervalIcc T₂) (fun t₂ ↦
          unifAvg (S₁.image (Nat.cast : ℕ → ℤ)) (fun s₁ ↦
            unifAvg (S₂.image (Nat.cast : ℕ → ℤ)) (fun s₂ ↦
              diffOpScaled s₁ t₁.1 t₁.2 (diffOpScaled s₂ t₂.1 t₂.2 ψ) (n : ℤ))))))).re := by
  let A := S₁ ×ˢ S₂ ×ˢ dyadicInterval X ×ˢ intervalIcc T₁
  have h1 : η ≤ ‖unifAvg A (fun q ↦ F₁ q.1 q.2.1 q.2.2.1 q.2.2.2 *
      unifAvg (intervalIcc T₂) (fun t₂ ↦ F₂ q.1 q.2.1 q.2.2.1 t₂ *
        ψ ((q.2.2.1 : ℤ) + (q.1 : ℤ) * (q.2.2.2 : ℤ) + (q.2.1 : ℤ) * (t₂ : ℤ))))‖ := by
    refine havg.trans ((Complex.re_le_norm _).trans_eq (congrArg norm ?_))
    dsimp [A]
    rw [unifAvg_prod_four S₁ S₂ (dyadicInterval X) (intervalIcc T₁) (intervalIcc T₂)
        (fun p₁ p₂ x t₁ t₂ ↦ F₁ p₁ p₂ x t₁ * F₂ p₁ p₂ x t₂ *
          ψ ((x : ℤ) + (p₁ : ℤ) * (t₁ : ℤ) + (p₂ : ℤ) * (t₂ : ℤ))),
      unifAvg_prod_three S₁ S₂ (dyadicInterval X) (intervalIcc T₁)
        (fun p₁ p₂ x t₁ ↦ F₁ p₁ p₂ x t₁ * unifAvg (intervalIcc T₂) (fun t₂ ↦
          F₂ p₁ p₂ x t₂ * ψ ((x : ℤ) + (p₁ : ℤ) * (t₁ : ℤ) + (p₂ : ℤ) * (t₂ : ℤ))))]
    refine congrArg (unifAvg S₁) (funext fun p₁ ↦
      congrArg (unifAvg S₂) (funext fun p₂ ↦
        congrArg (unifAvg (dyadicInterval X)) (funext fun x ↦
          congrArg (unifAvg (intervalIcc T₁)) (funext fun t₁ ↦ ?_))))
    simp_rw [mul_assoc]
    exact unifAvg_const_mul_eq _ _ _
  have hcs1 := norm_unifAvg_mul_sq_le A (fun q ↦ F₁ q.1 q.2.1 q.2.2.1 q.2.2.2)
    (fun q ↦ unifAvg (intervalIcc T₂) (fun t₂ ↦ F₂ q.1 q.2.1 q.2.2.1 t₂ *
      ψ ((q.2.2.1 : ℤ) + (q.1 : ℤ) * (q.2.2.2 : ℤ) + (q.2.1 : ℤ) * (t₂ : ℤ))))
  have hF1_sq : (unifAvg A (fun q ↦ ((‖F₁ q.1 q.2.1 q.2.2.1 q.2.2.2‖ ^ 2 : ℝ) : ℂ))).re ≤ 1 :=
    unifAvg_re_le_of_le zero_le_one fun q _ ↦
      pow_le_one₀ (norm_nonneg _) (hF₁ _ _ _ _)
  have hsq1 : η ^ 2 ≤ (unifAvg A (fun q ↦
      ((‖unifAvg (intervalIcc T₂) (fun t₂ ↦ F₂ q.1 q.2.1 q.2.2.1 t₂ *
        ψ ((q.2.2.1 : ℤ) + (q.1 : ℤ) * (q.2.2.2 : ℤ) + (q.2.1 : ℤ) * (t₂ : ℤ)))‖ ^ 2 :
          ℝ) : ℂ))).re := by
    have hnn : 0 ≤ (unifAvg A (fun q ↦
        ((‖unifAvg (intervalIcc T₂) (fun t₂ ↦ F₂ q.1 q.2.1 q.2.2.1 t₂ *
          ψ ((q.2.2.1 : ℤ) + (q.1 : ℤ) * (q.2.2.2 : ℤ) + (q.2.1 : ℤ) * (t₂ : ℤ)))‖ ^ 2 :
            ℝ) : ℂ))).re := by
      rw [unifAvg_ofReal_re]; positivity
    calc η ^ 2 ≤ ‖unifAvg A _‖ ^ 2 := pow_le_pow_left₀ hη h1 2
      _ ≤ (unifAvg A (fun q ↦ ((‖F₁ q.1 q.2.1 q.2.2.1 q.2.2.2‖ ^ 2 : ℝ) : ℂ))).re * _ := hcs1
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hF1_sq hnn
      _ = _ := one_mul _
  let B := S₁ ×ˢ S₂ ×ˢ dyadicInterval X ×ˢ (intervalIcc T₂ ×ˢ intervalIcc T₂)
  have hexpand : unifAvg A (fun q ↦
      ((‖unifAvg (intervalIcc T₂) (fun t₂ ↦ F₂ q.1 q.2.1 q.2.2.1 t₂ *
        ψ ((q.2.2.1 : ℤ) + (q.1 : ℤ) * (q.2.2.2 : ℤ) + (q.2.1 : ℤ) * (t₂ : ℤ)))‖ ^ 2 :
          ℝ) : ℂ)) =
      unifAvg B (fun r ↦
        (F₂ r.1 r.2.1 r.2.2.1 r.2.2.2.1 * starRingEnd ℂ (F₂ r.1 r.2.1 r.2.2.1 r.2.2.2.2)) *
        unifAvg (intervalIcc T₁) (fun t₁ ↦
          diffOpScaled (r.2.1 : ℤ) r.2.2.2.1 r.2.2.2.2 ψ
            ((r.2.2.1 : ℤ) + (r.1 : ℤ) * (t₁ : ℤ)))) := by
    dsimp only [A, B]
    rw [unifAvg_prod_three S₁ S₂ (dyadicInterval X) (intervalIcc T₁)
        (fun p₁ p₂ x t₁ ↦ ((‖unifAvg (intervalIcc T₂) (fun t₂ ↦ F₂ p₁ p₂ x t₂ *
          ψ ((x : ℤ) + (p₁ : ℤ) * (t₁ : ℤ) + (p₂ : ℤ) * (t₂ : ℤ)))‖ ^ 2 : ℝ) : ℂ)),
      unifAvg_prod_three S₁ S₂ (dyadicInterval X) (intervalIcc T₂ ×ˢ intervalIcc T₂)
        (fun p₁ p₂ x t₂ ↦ (F₂ p₁ p₂ x t₂.1 * starRingEnd ℂ (F₂ p₁ p₂ x t₂.2)) *
          unifAvg (intervalIcc T₁) (fun t₁ ↦
            diffOpScaled (p₂ : ℤ) t₂.1 t₂.2 ψ ((x : ℤ) + (p₁ : ℤ) * (t₁ : ℤ))))]
    refine congrArg (unifAvg S₁) (funext fun p₁ ↦
      congrArg (unifAvg S₂) (funext fun p₂ ↦
        congrArg (unifAvg (dyadicInterval X)) (funext fun x ↦ ?_)))
    have hpt : ∀ t₁ : ℕ,
        ((‖unifAvg (intervalIcc T₂) (fun t₂ ↦ F₂ p₁ p₂ x t₂ *
          ψ ((x : ℤ) + (p₁ : ℤ) * (t₁ : ℤ) + (p₂ : ℤ) * (t₂ : ℤ)))‖ ^ 2 : ℝ) : ℂ) =
          unifAvg (intervalIcc T₂ ×ˢ intervalIcc T₂) (fun t₂ ↦
            (F₂ p₁ p₂ x t₂.1 * starRingEnd ℂ (F₂ p₁ p₂ x t₂.2)) *
              diffOpScaled (p₂ : ℤ) t₂.1 t₂.2 ψ ((x : ℤ) + (p₁ : ℤ) * (t₁ : ℤ))) := fun t₁ ↦ by
      rw [norm_sq_unifAvg_eq]
      refine congrArg (unifAvg (intervalIcc T₂ ×ˢ intervalIcc T₂)) (funext fun t₂ ↦ ?_)
      simp only [map_mul, diffOpScaled_apply]; ring
    simp_rw [hpt]
    rw [unifAvg_swap_eq]
    refine congrArg (unifAvg (intervalIcc T₂ ×ˢ intervalIcc T₂)) (funext fun t₂ ↦ ?_)
    exact unifAvg_const_mul_eq _ _ _
  rw [hexpand] at hsq1
  have h2 : η ^ 2 ≤ ‖unifAvg B (fun r ↦
      (F₂ r.1 r.2.1 r.2.2.1 r.2.2.2.1 * starRingEnd ℂ (F₂ r.1 r.2.1 r.2.2.1 r.2.2.2.2)) *
      unifAvg (intervalIcc T₁) (fun t₁ ↦
        diffOpScaled (r.2.1 : ℤ) r.2.2.2.1 r.2.2.2.2 ψ
          ((r.2.2.1 : ℤ) + (r.1 : ℤ) * (t₁ : ℤ))))‖ :=
    hsq1.trans (Complex.re_le_norm _)
  have hcs2 := norm_unifAvg_mul_sq_le B
    (fun r ↦ F₂ r.1 r.2.1 r.2.2.1 r.2.2.2.1 * starRingEnd ℂ (F₂ r.1 r.2.1 r.2.2.1 r.2.2.2.2))
    (fun r ↦ unifAvg (intervalIcc T₁) (fun t₁ ↦
      diffOpScaled (r.2.1 : ℤ) r.2.2.2.1 r.2.2.2.2 ψ
        ((r.2.2.1 : ℤ) + (r.1 : ℤ) * (t₁ : ℤ))))
  have hF2_sq : (unifAvg B (fun r ↦
      ((‖F₂ r.1 r.2.1 r.2.2.1 r.2.2.2.1 *
        starRingEnd ℂ (F₂ r.1 r.2.1 r.2.2.1 r.2.2.2.2)‖ ^ 2 : ℝ) : ℂ))).re ≤ 1 :=
    unifAvg_re_le_of_le zero_le_one fun r _ ↦ by
      refine pow_le_one₀ (norm_nonneg _) ?_
      rw [norm_mul, Complex.norm_conj]
      calc ‖F₂ r.1 r.2.1 r.2.2.1 r.2.2.2.1‖ * ‖F₂ r.1 r.2.1 r.2.2.1 r.2.2.2.2‖
          ≤ 1 * 1 := mul_le_mul (hF₂ _ _ _ _) (hF₂ _ _ _ _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hsq2 : (η ^ 2) ^ 2 ≤ (unifAvg B (fun r ↦
      ((‖unifAvg (intervalIcc T₁) (fun t₁ ↦
        diffOpScaled (r.2.1 : ℤ) r.2.2.2.1 r.2.2.2.2 ψ
          ((r.2.2.1 : ℤ) + (r.1 : ℤ) * (t₁ : ℤ)))‖ ^ 2 : ℝ) : ℂ))).re := by
    have hnn : 0 ≤ (unifAvg B (fun r ↦
        ((‖unifAvg (intervalIcc T₁) (fun t₁ ↦
          diffOpScaled (r.2.1 : ℤ) r.2.2.2.1 r.2.2.2.2 ψ
            ((r.2.2.1 : ℤ) + (r.1 : ℤ) * (t₁ : ℤ)))‖ ^ 2 : ℝ) : ℂ))).re := by
      rw [unifAvg_ofReal_re]; positivity
    calc (η ^ 2) ^ 2 ≤ ‖unifAvg B _‖ ^ 2 := pow_le_pow_left₀ (sq_nonneg η) h2 2
      _ ≤ _ * _ := hcs2
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hF2_sq hnn
      _ = _ := one_mul _
  have hpow4 : η ^ 4 = (η ^ 2) ^ 2 := by ring
  rw [hpow4]
  refine hsq2.trans_eq (congrArg Complex.re ?_)
  have hexpand2 : unifAvg B (fun r ↦
      ((‖unifAvg (intervalIcc T₁) (fun t₁ ↦
        diffOpScaled (r.2.1 : ℤ) r.2.2.2.1 r.2.2.2.2 ψ
          ((r.2.2.1 : ℤ) + (r.1 : ℤ) * (t₁ : ℤ)))‖ ^ 2 : ℝ) : ℂ)) =
      unifAvg S₁ (fun p₁ ↦ unifAvg S₂ (fun p₂ ↦ unifAvg (dyadicInterval X) (fun x ↦
        unifAvg (intervalIcc T₂ ×ˢ intervalIcc T₂) (fun t₂ ↦
          unifAvg (intervalIcc T₁ ×ˢ intervalIcc T₁) (fun t₁ ↦
            diffOpScaled (p₁ : ℤ) t₁.1 t₁.2
              (diffOpScaled (p₂ : ℤ) t₂.1 t₂.2 ψ) (x : ℤ)))))) := by
    dsimp only [B]
    rw [unifAvg_prod_three S₁ S₂ (dyadicInterval X) (intervalIcc T₂ ×ˢ intervalIcc T₂)
        (fun p₁ p₂ x t₂ ↦ ((‖unifAvg (intervalIcc T₁) (fun t₁ ↦
          diffOpScaled (p₂ : ℤ) t₂.1 t₂.2 ψ
            ((x : ℤ) + (p₁ : ℤ) * (t₁ : ℤ)))‖ ^ 2 : ℝ) : ℂ))]
    refine congrArg (unifAvg S₁) (funext fun p₁ ↦
      congrArg (unifAvg S₂) (funext fun p₂ ↦
        congrArg (unifAvg (dyadicInterval X)) (funext fun x ↦
          congrArg (unifAvg (intervalIcc T₂ ×ˢ intervalIcc T₂)) (funext fun t₂ ↦ ?_))))
    rw [norm_sq_unifAvg_eq]
    refine congrArg (unifAvg (intervalIcc T₁ ×ˢ intervalIcc T₁)) (funext fun t₁ ↦ ?_)
    simp only [diffOpScaled_apply]
  rw [hexpand2]
  simp_rw [unifAvg_image_natCast]
  have hinner : ∀ x : ℕ,
      unifAvg S₁ (fun p₁ ↦ unifAvg S₂ (fun p₂ ↦ unifAvg (intervalIcc T₂ ×ˢ intervalIcc T₂)
        (fun t₂ ↦ unifAvg (intervalIcc T₁ ×ˢ intervalIcc T₁) (fun t₁ ↦
          diffOpScaled (p₁ : ℤ) t₁.1 t₁.2 (diffOpScaled (p₂ : ℤ) t₂.1 t₂.2 ψ) (x : ℤ))))) =
      unifAvg (intervalIcc T₁ ×ˢ intervalIcc T₁) (fun t₁ ↦
        unifAvg (intervalIcc T₂ ×ˢ intervalIcc T₂) (fun t₂ ↦
          unifAvg S₁ (fun s₁ ↦ unifAvg S₂ (fun s₂ ↦
            diffOpScaled (s₁ : ℤ) t₁.1 t₁.2
              (diffOpScaled (s₂ : ℤ) t₂.1 t₂.2 ψ) (x : ℤ))))) := fun x ↦ by
    have hs2 : ∀ p₁ : ℕ,
        unifAvg S₂ (fun p₂ ↦ unifAvg (intervalIcc T₂ ×ˢ intervalIcc T₂) (fun t₂ ↦
          unifAvg (intervalIcc T₁ ×ˢ intervalIcc T₁) (fun t₁ ↦
            diffOpScaled (p₁ : ℤ) t₁.1 t₁.2
              (diffOpScaled (p₂ : ℤ) t₂.1 t₂.2 ψ) (x : ℤ)))) =
        unifAvg (intervalIcc T₁ ×ˢ intervalIcc T₁) (fun t₁ ↦
          unifAvg (intervalIcc T₂ ×ˢ intervalIcc T₂) (fun t₂ ↦
            unifAvg S₂ (fun s₂ ↦ diffOpScaled (p₁ : ℤ) t₁.1 t₁.2
              (diffOpScaled (s₂ : ℤ) t₂.1 t₂.2 ψ) (x : ℤ)))) := fun p₁ ↦ by
      rw [unifAvg_swap_eq S₂ (intervalIcc T₂ ×ˢ intervalIcc T₂)]
      simp_rw [unifAvg_swap_eq S₂ (intervalIcc T₁ ×ˢ intervalIcc T₁)]
      exact unifAvg_swap_eq (intervalIcc T₂ ×ˢ intervalIcc T₂)
        (intervalIcc T₁ ×ˢ intervalIcc T₁) _
    simp_rw [hs2]
    rw [unifAvg_swap_eq S₁ (intervalIcc T₁ ×ˢ intervalIcc T₁)]
    exact congrArg (unifAvg (intervalIcc T₁ ×ˢ intervalIcc T₁)) (funext fun t₁ ↦
      unifAvg_swap_eq S₁ (intervalIcc T₂ ×ˢ intervalIcc T₂) _)
  have hsx : ∀ p₁ : ℕ,
      unifAvg S₂ (fun p₂ ↦ unifAvg (dyadicInterval X) (fun x ↦
        unifAvg (intervalIcc T₂ ×ˢ intervalIcc T₂) (fun t₂ ↦
          unifAvg (intervalIcc T₁ ×ˢ intervalIcc T₁) (fun t₁ ↦
            diffOpScaled (p₁ : ℤ) t₁.1 t₁.2
              (diffOpScaled (p₂ : ℤ) t₂.1 t₂.2 ψ) (x : ℤ))))) =
      unifAvg (dyadicInterval X) (fun x ↦ unifAvg S₂ (fun p₂ ↦
        unifAvg (intervalIcc T₂ ×ˢ intervalIcc T₂) (fun t₂ ↦
          unifAvg (intervalIcc T₁ ×ˢ intervalIcc T₁) (fun t₁ ↦
            diffOpScaled (p₁ : ℤ) t₁.1 t₁.2
              (diffOpScaled (p₂ : ℤ) t₂.1 t₂.2 ψ) (x : ℤ))))) := fun p₁ ↦
    unifAvg_swap_eq S₂ (dyadicInterval X) _
  simp_rw [hsx]
  rw [unifAvg_swap_eq S₁ (dyadicInterval X)]
  exact congrArg (unifAvg (dyadicInterval X)) (funext hinner)

theorem normalized_to_box_diffOp {S₁ S₂ : Finset ℕ} {X τ : ℝ} {lam a_I b_I T₁ T₂ : ℕ}
    {f₁ ψ : ℤ → ℂ}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (hI : a_I < b_I)
    (hT₁ : 1 ≤ T₁) (hT₂ : 1 ≤ T₂) (hX1 : 1 ≤ X)
    (hf₁ : IsOneBounded f₁) (hψ : IsOneBounded ψ)
    (hτ0 : 0 ≤ τ)
    (hshift_bd : ∀ p₁ ∈ S₁, ∀ p₂ ∈ S₂, ∀ t₁ ∈ intervalIcc T₁, ∀ t₂ ∈ intervalIcc T₂,
      let h_n : ℤ := -((lam : ℤ) * (p₁ : ℤ) * (t₂ : ℤ) + (lam : ℤ) * (p₂ : ℤ) * (t₁ : ℤ))
      let h_x : ℤ := (p₁ : ℤ) * (t₁ : ℤ) + (p₂ : ℤ) * (t₂ : ℤ)
      2 * (h_n.natAbs : ℝ) / ((b_I - a_I : ℕ) : ℝ) +
        2 * (h_x.natAbs : ℝ) / ((dyadicInterval X).card : ℝ) ≤ τ / 2)
    (hlhs : τ ≤ (unifAvg S₁ (fun p₁ ↦ unifAvg S₂ (fun p₂ ↦
      (‖unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) * unifAvg (Finset.Ico a_I b_I) (fun n ↦
        f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
          starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ :
            ℂ)))).re) :
    (τ / 2) ^ 4 ≤ (unifAvg (dyadicInterval X) (fun n ↦
      unifAvg (intervalIcc T₁ ×ˢ intervalIcc T₁) (fun t₁ ↦
        unifAvg (intervalIcc T₂ ×ˢ intervalIcc T₂) (fun t₂ ↦
          unifAvg (S₁.image (Nat.cast : ℕ → ℤ)) (fun s₁ ↦
            unifAvg (S₂.image (Nat.cast : ℕ → ℤ)) (fun s₂ ↦
              diffOpScaled s₁ t₁.1 t₁.2 (diffOpScaled s₂ t₂.1 t₂.2 ψ) (n : ℤ))))))).re := by
  let T12 := intervalIcc T₁ ×ˢ intervalIcc T₂
  have hT12_ne : T12.Nonempty := (intervalIcc_nonempty_iff.mpr hT₁).product
    (intervalIcc_nonempty_iff.mpr hT₂)
  let I := Finset.Ico a_I b_I
  have hI_ne : I.Nonempty := Finset.nonempty_Ico.mpr hI
  let K : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun p₁ p₂ t₁ t₂ x n ↦
    ψ ((x : ℤ) + (p₁ : ℤ) * (t₁ : ℤ) + (p₂ : ℤ) * (t₂ : ℤ)) *
      (f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ) +
          (lam : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2) * (t₁ : ℤ)) *
        starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ) +
          (lam : ℤ) * ((p₂ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2) * (t₂ : ℤ))))
  have hshifted_each : ∀ p₁ ∈ S₁, ∀ p₂ ∈ S₂,
      ‖unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) * unifAvg I (fun n ↦
        f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
          starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ -
        τ / 2 ≤
      ‖unifAvg T12 (fun t ↦ unifAvg (dyadicInterval X) (fun x ↦
        unifAvg I (fun n ↦ K p₁ p₂ t.1 t.2 x n)))‖ := by
    intro p₁ hp₁ p₂ hp₂
    let z₀ : ℂ := unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) * unifAvg I (fun n ↦
      f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
        starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))
    let z : ℕ × ℕ → ℂ := fun t ↦ unifAvg (dyadicInterval X) (fun x ↦
      unifAvg I (fun n ↦ K p₁ p₂ t.1 t.2 x n))
    have hconst : z₀ = unifAvg T12 (fun _ ↦ z₀) := by
      have hcard_ne : (T12.card : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr hT12_ne.card_pos.ne'
      rw [unifAvg_def, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hcard_ne, one_mul]
    have hdiff_t : ∀ t ∈ T12, ‖z₀ - z t‖ ≤ τ / 2 := fun t ht ↦ by
      obtain ⟨ht₁, ht₂⟩ := Finset.mem_product.mp ht
      have hbound := (shift_double_inner_bound hX1 hI hf₁ hψ p₁ p₂ t.1 t.2).trans
        (hshift_bd p₁ hp₁ p₂ hp₂ t.1 ht₁ t.2 ht₂)
      have hz_eq : z t = unifAvg (dyadicInterval X) (fun x ↦
          ψ ((x : ℤ) + ((p₁ : ℤ) * (t.1 : ℤ) + (p₂ : ℤ) * (t.2 : ℤ))) *
            unifAvg I (fun n ↦
              f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ) +
                  (lam : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2) * (t.1 : ℤ)) *
                starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ) +
                  (lam : ℤ) * ((p₂ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2) * (t.2 : ℤ))))) := by
        refine congrArg (unifAvg (dyadicInterval X)) (funext fun x ↦ ?_)
        rw [← unifAvg_const_mul_eq]
        refine congrArg (unifAvg I) (funext fun n ↦ ?_)
        dsimp [K]; rw [add_assoc ((x : ℤ))]
      rwa [hz_eq]
    have hdiff_avg : ‖z₀ - unifAvg T12 z‖ ≤ τ / 2 := by
      have hrew : z₀ - unifAvg T12 z = unifAvg T12 (fun t ↦ z₀ - z t) := by
        conv_lhs => rw [hconst]
        simp only [unifAvg_def, Finset.sum_sub_distrib, mul_sub]
      rw [hrew]
      exact norm_unifAvg_le T12 _ (by positivity) hdiff_t
    linarith [norm_sub_norm_le z₀ (unifAvg T12 z)]
  have havg_T12 : τ / 2 ≤ (unifAvg S₁ (fun p₁ ↦ unifAvg S₂ (fun p₂ ↦
      (‖unifAvg T12 (fun t ↦ unifAvg (dyadicInterval X) (fun x ↦
        unifAvg I (fun n ↦ K p₁ p₂ t.1 t.2 x n)))‖ : ℂ)))).re := by
    have hsub : (unifAvg S₁ (fun p₁ ↦ unifAvg S₂ (fun p₂ ↦
        (‖unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) * unifAvg I (fun n ↦
          f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
            starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) +
              (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ : ℂ)))).re - τ / 2 ≤
        (unifAvg S₁ (fun p₁ ↦ unifAvg S₂ (fun p₂ ↦
          (‖unifAvg T12 (fun t ↦ unifAvg (dyadicInterval X) (fun x ↦
            unifAvg I (fun n ↦ K p₁ p₂ t.1 t.2 x n)))‖ : ℂ)))).re := by
      have hre_sub : ∀ p₁ ∈ S₁,
          (unifAvg S₂ (fun p₂ ↦
            (‖unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) * unifAvg I (fun n ↦
              f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) +
                  (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ : ℂ))).re - τ / 2 ≤
          (unifAvg S₂ (fun p₂ ↦
            (‖unifAvg T12 (fun t ↦ unifAvg (dyadicInterval X) (fun x ↦
              unifAvg I (fun n ↦ K p₁ p₂ t.1 t.2 x n)))‖ : ℂ))).re := fun p₁ hp₁ ↦ by
        rw [unifAvg_ofReal_re, unifAvg_ofReal_re]
        have hS2_pos : (0 : ℝ) < S₂.card := Nat.cast_pos.mpr hS₂.card_pos
        calc (S₂.card : ℝ)⁻¹ * ∑ p₂ ∈ S₂,
              ‖unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) * unifAvg I (fun n ↦
                f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                  starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) +
                    (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ - τ / 2
            = (S₂.card : ℝ)⁻¹ * ∑ p₂ ∈ S₂,
                (‖unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) * unifAvg I (fun n ↦
                  f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                    starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) +
                      (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ - τ / 2) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
                ← mul_assoc, inv_mul_cancel₀ hS2_pos.ne', one_mul]
          _ ≤ (S₂.card : ℝ)⁻¹ * ∑ p₂ ∈ S₂, ‖unifAvg T12 (fun t ↦ unifAvg (dyadicInterval X)
                (fun x ↦ unifAvg I (fun n ↦ K p₁ p₂ t.1 t.2 x n)))‖ := by
              gcongr with p₂ hp₂; exact hshifted_each p₁ hp₁ p₂ hp₂
      have hS1_pos : (0 : ℝ) < S₁.card := Nat.cast_pos.mpr hS₁.card_pos
      rw [unifAvg_re_eq, unifAvg_re_eq]
      calc (S₁.card : ℝ)⁻¹ * ∑ p₁ ∈ S₁, (unifAvg S₂ (fun p₂ ↦
              (‖unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) * unifAvg I (fun n ↦
                f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                  starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) +
                    (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ : ℂ))).re - τ / 2
          = (S₁.card : ℝ)⁻¹ * ∑ p₁ ∈ S₁, ((unifAvg S₂ (fun p₂ ↦
              (‖unifAvg (dyadicInterval X) (fun x ↦ ψ (x : ℤ) * unifAvg I (fun n ↦
                f₁ ((n : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ)) *
                  starRingEnd ℂ (f₁ ((n : ℤ) * (p₁ : ℤ) +
                    (lam : ℤ) * (x : ℤ) * (p₂ : ℤ)))))‖ : ℂ))).re - τ / 2) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
              ← mul_assoc, inv_mul_cancel₀ hS1_pos.ne', one_mul]
        _ ≤ (S₁.card : ℝ)⁻¹ * ∑ p₁ ∈ S₁, (unifAvg S₂ (fun p₂ ↦
              (‖unifAvg T12 (fun t ↦ unifAvg (dyadicInterval X) (fun x ↦
                unifAvg I (fun n ↦ K p₁ p₂ t.1 t.2 x n)))‖ : ℂ))).re := by
            gcongr with p₁ hp₁; exact hre_sub p₁ hp₁
    linarith
  let H : ℕ → ℕ → ℕ → ℂ := fun n p₁ p₂ ↦
    unifAvg T12 (fun t ↦ unifAvg (dyadicInterval X) (fun x ↦ K p₁ p₂ t.1 t.2 x n))
  have hnorm_I : ∀ p₁ p₂,
      ‖unifAvg T12 (fun t ↦ unifAvg (dyadicInterval X) (fun x ↦
        unifAvg I (fun n ↦ K p₁ p₂ t.1 t.2 x n)))‖ ≤
      (unifAvg I (fun n ↦ (‖H n p₁ p₂‖ : ℂ))).re := fun p₁ p₂ ↦ by
    have hswap : unifAvg T12 (fun t ↦ unifAvg (dyadicInterval X) (fun x ↦
          unifAvg I (fun n ↦ K p₁ p₂ t.1 t.2 x n))) =
        unifAvg I (fun n ↦ H n p₁ p₂) := by
      simp_rw [unifAvg_swap_eq (dyadicInterval X) I]
      exact unifAvg_swap_eq T12 I _
    rw [hswap, unifAvg_ofReal_re, unifAvg_def, norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have havg_I : τ / 2 ≤ (unifAvg I (fun n ↦ unifAvg S₁ (fun p₁ ↦
      unifAvg S₂ (fun p₂ ↦ (‖H n p₁ p₂‖ : ℂ))))).re := by
    have hswap_I : unifAvg I (fun n ↦ unifAvg S₁ (fun p₁ ↦ unifAvg S₂ (fun p₂ ↦
          (‖H n p₁ p₂‖ : ℂ)))) =
        unifAvg S₁ (fun p₁ ↦ unifAvg S₂ (fun p₂ ↦
          unifAvg I (fun n ↦ (‖H n p₁ p₂‖ : ℂ)))) := by
      rw [unifAvg_swap_eq I S₁]
      refine congrArg (unifAvg S₁) (funext fun p₁ ↦ unifAvg_swap_eq I S₂ _)
    rw [hswap_I]
    refine havg_T12.trans ?_
    rw [unifAvg_re_eq, unifAvg_re_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p₁ _ ↦ ?_) (by positivity)
    rw [unifAvg_ofReal_re, unifAvg_re_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p₂ _ ↦ ?_) (by positivity)
    exact hnorm_I p₁ p₂
  have havg_I_real : (unifAvg I (fun n ↦ unifAvg S₁ (fun p₁ ↦
      unifAvg S₂ (fun p₂ ↦ (‖H n p₁ p₂‖ : ℂ))))).re =
      (unifAvg I (fun n ↦ ((unifAvg S₁ (fun p₁ ↦
        unifAvg S₂ (fun p₂ ↦ (‖H n p₁ p₂‖ : ℂ)))).re : ℂ))).re := by
    rw [unifAvg_re_eq, unifAvg_ofReal_re]
  rw [havg_I_real] at havg_I
  obtain ⟨n₀, _, hn₀⟩ := exists_ge_of_unifAvg_re_ge hI_ne havg_I
  let u : ℕ → ℕ → ℂ := fun p₁ p₂ ↦
    if H n₀ p₁ p₂ = 0 then 1 else starRingEnd ℂ (H n₀ p₁ p₂) / (‖H n₀ p₁ p₂‖ : ℂ)
  have hu_norm : ∀ p₁ p₂, ‖u p₁ p₂‖ ≤ 1 := fun p₁ p₂ ↦ by
    dsimp [u]; split_ifs with h0
    · norm_num
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hu_mul : ∀ p₁ p₂, u p₁ p₂ * H n₀ p₁ p₂ = (‖H n₀ p₁ p₂‖ : ℂ) := fun p₁ p₂ ↦ by
    dsimp [u]; split_ifs with h0
    · simp [h0]
    · have hnorm_ne : ((‖H n₀ p₁ p₂‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      have hsq : starRingEnd ℂ (H n₀ p₁ p₂) * H n₀ p₁ p₂ = (‖H n₀ p₁ p₂‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [div_mul_eq_mul_div, hsq, sq, mul_div_cancel_right₀ _ hnorm_ne]
  let F₁ : ℕ → ℕ → ℕ → ℕ → ℂ := fun p₁ p₂ x t₁ ↦
    u p₁ p₂ * f₁ ((n₀ : ℤ) * (p₂ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₁ : ℤ) +
      (lam : ℤ) * ((p₁ : ℤ) ^ 2 - (p₂ : ℤ) ^ 2) * (t₁ : ℤ))
  let F₂ : ℕ → ℕ → ℕ → ℕ → ℂ := fun p₁ p₂ x t₂ ↦
    starRingEnd ℂ (f₁ ((n₀ : ℤ) * (p₁ : ℤ) + (lam : ℤ) * (x : ℤ) * (p₂ : ℤ) +
      (lam : ℤ) * ((p₂ : ℤ) ^ 2 - (p₁ : ℤ) ^ 2) * (t₂ : ℤ)))
  have hF₁_bdd : ∀ p₁ p₂ x t₁, ‖F₁ p₁ p₂ x t₁‖ ≤ 1 := fun p₁ p₂ x t₁ ↦ by
    dsimp [F₁]; rw [norm_mul]
    calc ‖u p₁ p₂‖ * ‖f₁ _‖ ≤ 1 * 1 :=
          mul_le_mul (hu_norm p₁ p₂) (hf₁ _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hF₂_bdd : ∀ p₁ p₂ x t₂, ‖F₂ p₁ p₂ x t₂‖ ≤ 1 := fun p₁ p₂ x t₂ ↦ by
    dsimp [F₂]; rw [Complex.norm_conj]; exact hf₁ _
  have hrew_n₀ :
      unifAvg S₁ (fun p₁ ↦ unifAvg S₂ (fun p₂ ↦ (‖H n₀ p₁ p₂‖ : ℂ))) =
        unifAvg (S₁ ×ˢ S₂ ×ˢ dyadicInterval X ×ˢ intervalIcc T₁ ×ˢ intervalIcc T₂)
          (fun q ↦ F₁ q.1 q.2.1 q.2.2.1 q.2.2.2.1 * F₂ q.1 q.2.1 q.2.2.1 q.2.2.2.2 *
            ψ ((q.2.2.1 : ℤ) + (q.1 : ℤ) * (q.2.2.2.1 : ℤ) +
              (q.2.1 : ℤ) * (q.2.2.2.2 : ℤ))) := by
    have hpt : ∀ p₁ p₂, (‖H n₀ p₁ p₂‖ : ℂ) =
        unifAvg (dyadicInterval X) (fun x ↦ unifAvg (intervalIcc T₁) (fun t₁ ↦
          unifAvg (intervalIcc T₂) (fun t₂ ↦
            F₁ p₁ p₂ x t₁ * F₂ p₁ p₂ x t₂ *
              ψ ((x : ℤ) + (p₁ : ℤ) * (t₁ : ℤ) + (p₂ : ℤ) * (t₂ : ℤ))))) := fun p₁ p₂ ↦ by
      rw [← hu_mul p₁ p₂]
      dsimp [H]
      rw [unifAvg_swap_eq T12 (dyadicInterval X), ← unifAvg_const_mul_eq]
      refine congrArg (unifAvg (dyadicInterval X)) (funext fun x ↦ ?_)
      rw [← unifAvg_const_mul_eq]
      dsimp [T12]
      rw [unifAvg_product (intervalIcc T₁) (intervalIcc T₂)
        (fun t₁ t₂ ↦ u p₁ p₂ * K p₁ p₂ t₁ t₂ x n₀)]
      refine congrArg (unifAvg (intervalIcc T₁)) (funext fun t₁ ↦
        congrArg (unifAvg (intervalIcc T₂)) (funext fun t₂ ↦ ?_))
      dsimp [K, F₁, F₂]; ring
    simp_rw [hpt]
    exact (unifAvg_prod_four S₁ S₂ (dyadicInterval X) (intervalIcc T₁) (intervalIcc T₂) _).symm
  rw [hrew_n₀] at hn₀
  exact double_cs_corr_to_diffOp (div_nonneg hτ0 zero_le_two) hF₁_bdd hF₂_bdd hn₀

/-! ### 3. Quantitative Proposition 5.1 Parameter Hierarchy Estimates -/

lemma exp_rpow_one_tenth_dom_pow (K : ℕ) :
    ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      U ^ K ≤ Real.exp (U ^ (1 / 10 : ℝ)) := by
  let B : ℕ := (10 * K + 1).factorial
  let U₀ : ℝ := max 2 ((B : ℝ) ^ 10)
  refine ⟨U₀, le_max_left _ _, fun U hU ↦ ?_⟩
  have hU2 : 2 ≤ U := (le_max_left _ _).trans hU
  have hUB : (B : ℝ) ^ 10 ≤ U := (le_max_right _ _).trans hU
  let t : ℝ := U ^ (1 / 10 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by linarith) _
  have ht10 : t ^ 10 = U := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have htB : (B : ℝ) ≤ t := by
    by_contra! hlt
    have h1 : t ^ 10 < (B : ℝ) ^ 10 := pow_lt_pow_left₀ hlt ht_pos.le (by norm_num)
    linarith
  have hsum := Real.sum_le_exp_of_nonneg ht_pos.le (10 * K + 2)
  have hmem : 10 * K + 1 ∈ Finset.range (10 * K + 2) := Finset.mem_range.mpr (by omega)
  have hterm : t ^ (10 * K + 1) / ((10 * K + 1).factorial : ℝ) ≤ Real.exp t :=
    (Finset.single_le_sum (f := fun i ↦ t ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) hmem).trans hsum
  have hfac_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hU_K : U ^ K = t ^ (10 * K) := by
    rw [← ht10, ← pow_mul]
  calc U ^ K = 1 * t ^ (10 * K) := by rw [hU_K, one_mul]
    _ ≤ (t / (B : ℝ)) * t ^ (10 * K) := by
        gcongr; rwa [one_le_div hfac_pos]
    _ = t ^ (10 * K + 1) / ((10 * K + 1).factorial : ℝ) := by
        dsimp [B]; rw [pow_succ]; ring
    _ ≤ Real.exp t := hterm

lemma exp_rpow_one_tenth_dom_mul_exp (C : ℝ) (_hC : 0 < C) :
    ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      C * Real.exp (C * U) ≤ Real.exp (Real.exp (U ^ (1 / 10 : ℝ))) := by
  let M : ℕ := Nat.ceil C + 2
  let B : ℕ := (11 : ℕ).factorial * M
  let U₀ : ℝ := max 2 (max ((B : ℝ) ^ 10) C)
  refine ⟨U₀, le_max_left _ _, fun U hU ↦ ?_⟩
  have hU2 : 2 ≤ U := (le_max_left _ _).trans hU
  have hUB : (B : ℝ) ^ 10 ≤ U := ((le_max_left _ _).trans (le_max_right _ _)).trans hU
  have hUC : C ≤ U := ((le_max_right _ _).trans (le_max_right _ _)).trans hU
  let t : ℝ := U ^ (1 / 10 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by linarith) _
  have ht10 : t ^ 10 = U := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have htB : (B : ℝ) ≤ t := by
    by_contra! hlt
    have h1 : t ^ 10 < (B : ℝ) ^ 10 := pow_lt_pow_left₀ hlt ht_pos.le (by norm_num)
    linarith
  have hsum := Real.sum_le_exp_of_nonneg ht_pos.le 12
  have hterm : t ^ 11 / ((11 : ℕ).factorial : ℝ) ≤ Real.exp t :=
    (Finset.single_le_sum (f := fun i ↦ t ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by omega))).trans hsum
  have hfac_pos : (0 : ℝ) < ((11 : ℕ).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos 11)
  have hexp_t : (M : ℝ) * U ≤ Real.exp t := by
    have hM_le : (M : ℝ) ≤ t / ((11 : ℕ).factorial : ℝ) := by
      rw [le_div_iff₀ hfac_pos]
      calc (M : ℝ) * ((11 : ℕ).factorial : ℝ) = (B : ℝ) := by dsimp [B]; push_cast; ring
        _ ≤ t := htB
    calc (M : ℝ) * U = (M : ℝ) * t ^ 10 := by rw [ht10]
      _ ≤ (t / ((11 : ℕ).factorial : ℝ)) * t ^ 10 := by gcongr
      _ = t ^ 11 / ((11 : ℕ).factorial : ℝ) := by rw [pow_succ]; ring
      _ ≤ Real.exp t := hterm
  have hCM : C + 1 ≤ (M : ℝ) := by
    have h1 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    dsimp [M]; push_cast; linarith
  have hexp_C : C ≤ Real.exp U := by
    have h1 := Real.add_one_le_exp U
    linarith
  calc C * Real.exp (C * U) ≤ Real.exp U * Real.exp (C * U) := by gcongr
    _ = Real.exp ((C + 1) * U) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((M : ℝ) * U) := Real.exp_le_exp.mpr (by gcongr)
    _ ≤ Real.exp (Real.exp t) := Real.exp_le_exp.mpr hexp_t

lemma q_le_log_x (C₂ : ℕ) :
    ∃ δ₀ > (0 : ℝ), δ₀ < 1 / 2 ∧
      ∀ {δ : ℝ} {N : ℕ} {P'₁ P'₂ P₁ X : ℝ},
        0 < δ → δ ≤ δ₀ → 1 / δ ≤ Real.log (Real.log (N : ℝ)) →
        Real.exp (Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))) ≤ P'₁ →
        P'₁ < P'₂ → P'₂ < P₁ → P₁ ≤ X →
        (⌊δ ^ (-(C₂ : ℝ))⌋₊ : ℝ) ≤ Real.log X := by
  obtain ⟨U₀, hU₀2, hdom⟩ := exp_rpow_one_tenth_dom_pow C₂
  let δ₀ : ℝ := min (1 / 3) (U₀⁻¹)
  refine ⟨δ₀, lt_min (by norm_num) (inv_pos.mpr (by linarith)),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  intro δ N P'₁ P'₂ P₁ X hδ0 hδ hinvδ hP'₁ hP'₁_lt hP'₂_lt hX_lo
  have hU_ge : U₀ ≤ Real.log (Real.log (N : ℝ)) := by
    have h1 : U₀ ≤ δ₀⁻¹ := by
      have hpos : 0 < δ₀ := lt_min (by norm_num) (inv_pos.mpr (by linarith))
      rw [le_inv_comm₀ (by linarith) hpos]
      exact min_le_right _ _
    have h2 : δ₀⁻¹ ≤ 1 / δ := by
      rw [one_div]; exact inv_anti₀ hδ0 hδ
    linarith
  have hPX : P'₁ ≤ X := by linarith
  have hP1_pos : 0 < P'₁ := lt_of_lt_of_le (Real.exp_pos _) hP'₁
  have hlogX : Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ)) ≤ Real.log X := by
    calc Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))
        = Real.log (Real.exp (Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ)))) :=
          (Real.log_exp _).symm
      _ ≤ Real.log P'₁ := Real.log_le_log (Real.exp_pos _) hP'₁
      _ ≤ Real.log X := Real.log_le_log hP1_pos hPX
  have hQ_le : (⌊δ ^ (-(C₂ : ℝ))⌋₊ : ℝ) ≤ δ ^ (-(C₂ : ℝ)) := Nat.floor_le (by positivity)
  have hrpow : δ ^ (-(C₂ : ℝ)) = (1 / δ) ^ C₂ := by
    rw [Real.rpow_neg hδ0.le, Real.rpow_natCast, one_div, inv_pow]
  have hpow_le : (1 / δ) ^ C₂ ≤ (Real.log (Real.log (N : ℝ))) ^ C₂ :=
    pow_le_pow_left₀ (by positivity) hinvδ C₂
  exact hQ_le.trans (hrpow ▸ (hpow_le.trans (hdom _ hU_ge)).trans hlogX)

lemma subblock_Y_bounds {k : ℕ} {a b j : Fin k → ℕ} {P'₁ P'₂ : ℝ}
    (hk : 1 ≤ k) (hP'₁ : 2 ≤ P'₁)
    (hab_rng : ∀ ℓ, P'₁ ≤ (a ℓ : ℝ) ∧ (b ℓ : ℝ) < P'₂)
    (ha64 : ∀ ℓ, 64 * k ^ 2 ≤ a ℓ) (hab4 : ∀ ℓ, 4 * a ℓ ≤ b ℓ)
    (hdisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (Set.Icc (a ℓ₁) (b ℓ₁)) (Set.Icc (a ℓ₂) (b ℓ₂))))
    (hj : ∀ ℓ, j ℓ < subdyadicSteps k (a ℓ) (b ℓ))
    (hne : (almostPrimeSubblock a b j).Nonempty)
    (hle : ∀ p ∈ almostPrimeSubblock a b j, (p : ℝ) ≤ P'₂) :
    let Y : ℝ := ∏ ℓ, (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ)
    P'₁ ≤ Y ∧ Y ≤ P'₂ ∧
      almostPrimeSubblock a b j ⊆ dyadicInterval Y ∧
      (∀ ℓ, a ℓ ≤ subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) ∧
        subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) ≤ b ℓ) ∧
      (∀ s ∈ (almostPrimeSubblock a b j).image (Nat.cast : ℕ → ℤ), |(s : ℝ)| ≤ 4 * Y) := by
  intro Y
  obtain ⟨hJ_props, _, _⟩ := subdyadic_tuple_props hk ha64 hab4 hdisj
  let J : Finset (Fin k → ℕ) :=
    Fintype.piFinset fun ℓ ↦ Finset.range (subdyadicSteps k (a ℓ) (b ℓ))
  have hjJ : j ∈ J := Fintype.mem_piFinset.mpr fun ℓ ↦ Finset.mem_range.mpr (hj ℓ)
  have hsub : almostPrimeSubblock a b j ⊆ dyadicInterval Y := (hJ_props j hjJ).1
  have hpts : ∀ ℓ, a ℓ ≤ subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) ∧
      subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) ≤ b ℓ := fun ℓ ↦ by
    obtain ⟨hs1, hM0, hMs, hstrict, _, _, _, _⟩ :=
      subdyadic_interval_props hk (ha64 ℓ) (hab4 ℓ)
    have hj_lt := hj ℓ
    have hlo : a ℓ ≤ subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) := by
      rcases eq_or_lt_of_le (Nat.zero_le (j ℓ)) with h0 | hpos
      · rw [← h0, hM0]
      · conv_lhs => rw [← hM0]
        exact (hstrict (Finset.mem_range.mpr (by omega))
          (Finset.mem_range.mpr (by omega)) hpos).le
    have hlt_b1 : subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) < b ℓ + 1 := by
      rw [← hMs]
      exact hstrict (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) hj_lt
    exact ⟨hlo, by omega⟩
  have hY_lo : P'₁ ≤ Y := by
    have h1 : ∀ ℓ : Fin k, (1 : ℝ) ≤ (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ) := fun ℓ ↦ by
      have ha1 : P'₁ ≤ (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ) :=
        (hab_rng ℓ).1.trans (by exact_mod_cast (hpts ℓ).1)
      linarith
    let ℓ₀ : Fin k := ⟨0, hk⟩
    have hℓ₀ : P'₁ ≤ (subdyadicPoint k (a ℓ₀) (b ℓ₀) (j ℓ₀) : ℝ) :=
      (hab_rng ℓ₀).1.trans (by exact_mod_cast (hpts ℓ₀).1)
    have hrest : (1 : ℝ) ≤ ∏ ℓ ∈ Finset.univ.erase ℓ₀,
        (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ) := by
      calc (1 : ℝ) = ∏ _ℓ ∈ Finset.univ.erase ℓ₀, (1 : ℝ) := by simp
        _ ≤ ∏ ℓ ∈ Finset.univ.erase ℓ₀, (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun ℓ _ ↦ h1 ℓ
    have hsplit : Y = (subdyadicPoint k (a ℓ₀) (b ℓ₀) (j ℓ₀) : ℝ) *
        ∏ ℓ ∈ Finset.univ.erase ℓ₀, (subdyadicPoint k (a ℓ) (b ℓ) (j ℓ) : ℝ) := by
      dsimp [Y]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ₀)]
    rw [hsplit]
    calc P'₁ = P'₁ * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul hℓ₀ hrest zero_le_one (by linarith)
  have hY_hi : Y ≤ P'₂ := by
    obtain ⟨p₀, hp₀⟩ := hne
    have h1 := (mem_dyadicInterval.mp (hsub hp₀)).1
    exact h1.trans (hle p₀ hp₀)
  refine ⟨hY_lo, hY_hi, hsub, hpts, fun s hs ↦ ?_⟩
  rw [Finset.mem_image] at hs
  obtain ⟨p, hp, rfl⟩ := hs
  have hp_bd := mem_dyadicInterval.mp (hsub hp)
  have hp_nn : (0 : ℝ) ≤ ((p : ℤ) : ℝ) := by exact_mod_cast Nat.zero_le p
  rw [abs_of_nonneg hp_nn, Int.cast_natCast]
  have hY_pos : 0 < Y := by linarith
  linarith [hp_bd.2]

lemma crit_cond_of_large (L₁ : ℝ) (hL₁ : 1 ≤ L₁) :
    ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ {N k : ℕ} {P'₁ P'₂ : ℝ} {M : Fin k → ℕ},
      1 ≤ k → (k : ℝ) ≤ Real.log (Real.log (N : ℝ)) →
      U₀ ≤ Real.log (Real.log (N : ℝ)) →
      Real.exp (Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))) ≤ P'₁ →
      P'₂ < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
      (∀ ℓ, P'₁ ≤ (M ℓ : ℝ) ∧ (M ℓ : ℝ) < P'₂) →
      ∀ i, ((k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)) ^ L₁ < (M i : ℝ) := by
  let B : ℕ := Nat.ceil (2 * L₁) + 2
  let C : ℕ := (21 : ℕ).factorial * B
  let U₀ : ℝ := max 2 ((C : ℝ) ^ 10)
  refine ⟨U₀, le_max_left _ _, fun {N k P'₁ P'₂ M} hk1 hk_log hU hP'₁ hP'₂ hM i ↦ ?_⟩
  have hU2 : 2 ≤ Real.log (Real.log (N : ℝ)) := (le_max_left _ _).trans hU
  have hUC : (C : ℝ) ^ 10 ≤ Real.log (Real.log (N : ℝ)) := (le_max_right _ _).trans hU
  let U := Real.log (Real.log (N : ℝ))
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    by_contra! hle
    have hN0 : N = 0 ∨ 1 ≤ N := by omega
    rcases hN0 with rfl | hN1
    · simp only [Nat.cast_zero, Real.log_zero] at hU2; linarith
    · have hnn : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
      have h0 : Real.log (N : ℝ) = 0 := le_antisymm hle hnn
      simp only [h0, Real.log_zero] at hU2; linarith
  have hlogN_eq : Real.log (N : ℝ) = Real.exp U := (Real.exp_log hlogN_pos).symm
  have hlogM_le : ∀ r, 0 ≤ Real.log (M r : ℝ) ∧
      Real.log (M r : ℝ) ≤ Real.exp (U / 4) := fun r ↦ by
    have hP1_ge2 : 2 ≤ P'₁ :=
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
        ((Real.exp_le_exp.mpr (Real.one_le_exp (by positivity))).trans hP'₁)
    have hMr1 : 1 ≤ (M r : ℝ) := by linarith [(hM r).1]
    have hMr_lt : (M r : ℝ) < Real.exp (Real.exp (U / 4)) := by
      calc (M r : ℝ) < P'₂ := (hM r).2
        _ < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) := hP'₂
        _ = Real.exp (Real.exp (U / 4)) := by
            rw [hlogN_eq, ← Real.exp_mul]; congr 2; ring
    refine ⟨Real.log_nonneg hMr1,
      (Real.log_le_log (by linarith) hMr_lt.le).trans_eq (Real.log_exp _)⟩
  have hprod_log : ∏ r : Fin k, Real.log (M r : ℝ) ≤ Real.exp (U ^ 2 / 4) := by
    calc ∏ r : Fin k, Real.log (M r : ℝ)
        ≤ ∏ _r : Fin k, Real.exp (U / 4) :=
          Finset.prod_le_prod₀ (fun r _ ↦ (hlogM_le r).1) fun r _ ↦ (hlogM_le r).2
      _ = (Real.exp (U / 4)) ^ k := by simp
      _ = Real.exp ((k : ℝ) * (U / 4)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (U * (U / 4)) := Real.exp_le_exp.mpr (by gcongr)
      _ = Real.exp (U ^ 2 / 4) := by congr 1; ring
  have hk_pow : (k : ℝ) ^ k ≤ Real.exp (U ^ 2) := by
    have hk_le_exp : (k : ℝ) ≤ Real.exp U := hk_log.trans (by linarith [Real.add_one_le_exp U])
    calc (k : ℝ) ^ k ≤ (Real.exp U) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le_exp k
      _ = Real.exp ((k : ℝ) * U) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (U * U) := Real.exp_le_exp.mpr (by gcongr)
      _ = Real.exp (U ^ 2) := by congr 1; ring
  have hQ_pos : 0 < (k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ) := by
    refine mul_pos (pow_pos (Nat.cast_pos.mpr hk1) _) (Finset.prod_pos fun r _ ↦ ?_)
    have hMr_ge : 2 ≤ (M r : ℝ) := by
      have hP1_ge2 : 2 ≤ P'₁ :=
        (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
          ((Real.exp_le_exp.mpr (Real.one_le_exp (by positivity))).trans hP'₁)
      linarith [(hM r).1]
    exact Real.log_pos (by linarith)
  have hQ_le : ((k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)) ^ L₁ ≤ Real.exp (2 * L₁ * U ^ 2) := by
    have h1 : (k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ) ≤ Real.exp ((5 / 4 : ℝ) * U ^ 2) := by
      calc (k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)
          ≤ Real.exp (U ^ 2) * Real.exp (U ^ 2 / 4) :=
            mul_le_mul hk_pow hprod_log
              (Finset.prod_nonneg fun r _ ↦ (hlogM_le r).1) (by positivity)
        _ = Real.exp ((5 / 4 : ℝ) * U ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    calc ((k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)) ^ L₁
        ≤ (Real.exp ((5 / 4 : ℝ) * U ^ 2)) ^ L₁ :=
          Real.rpow_le_rpow hQ_pos.le h1 (by linarith)
      _ = Real.exp (((5 / 4 : ℝ) * U ^ 2) * L₁) := (Real.exp_mul _ _).symm
      _ ≤ Real.exp (2 * L₁ * U ^ 2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg U])
  let t : ℝ := U ^ (1 / 10 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by linarith) _
  have ht10 : t ^ 10 = U := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have htC : (C : ℝ) ≤ t := by
    by_contra! hlt
    have h1 : t ^ 10 < (C : ℝ) ^ 10 := pow_lt_pow_left₀ hlt ht_pos.le (by norm_num)
    linarith
  have hsum := Real.sum_le_exp_of_nonneg ht_pos.le 22
  have hterm : t ^ 21 / ((21 : ℕ).factorial : ℝ) ≤ Real.exp t :=
    (Finset.single_le_sum (f := fun j ↦ t ^ j / (j.factorial : ℝ))
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (by omega))).trans hsum
  have hfac_pos : (0 : ℝ) < ((21 : ℕ).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos 21)
  have h2L1_lt_B : 2 * L₁ < (B : ℝ) := by
    have := Nat.le_ceil (2 * L₁); dsimp [B]; push_cast; linarith
  have hexp_lt : 2 * L₁ * U ^ 2 < Real.exp t := by
    have hB_le : (B : ℝ) ≤ t / ((21 : ℕ).factorial : ℝ) := by
      rw [le_div_iff₀ hfac_pos]
      calc (B : ℝ) * ((21 : ℕ).factorial : ℝ) = (C : ℝ) := by dsimp [C]; push_cast; ring
        _ ≤ t := htC
    calc 2 * L₁ * U ^ 2 < (B : ℝ) * U ^ 2 := mul_lt_mul_of_pos_right h2L1_lt_B (by positivity)
      _ = (B : ℝ) * t ^ 20 := by rw [← ht10, ← pow_mul]
      _ ≤ (t / ((21 : ℕ).factorial : ℝ)) * t ^ 20 := by gcongr
      _ = t ^ 21 / ((21 : ℕ).factorial : ℝ) := by rw [pow_succ]; ring
      _ ≤ Real.exp t := hterm
  calc ((k : ℝ) ^ k * ∏ r, Real.log (M r : ℝ)) ^ L₁
      ≤ Real.exp (2 * L₁ * U ^ 2) := hQ_le
    _ < Real.exp (Real.exp t) := Real.exp_lt_exp.mpr hexp_lt
    _ ≤ P'₁ := hP'₁
    _ ≤ (M i : ℝ) := (hM i).1

lemma log_log_n_bounds {N : ℕ} (hU2 : 2 ≤ Real.log (Real.log (N : ℝ))) :
    0 < Real.log (N : ℝ) ∧ Real.exp (Real.log (Real.log (N : ℝ))) = Real.log (N : ℝ) := by
  have hpos : 0 < Real.log (N : ℝ) := by
    by_contra! hle
    have hN0 : N = 0 ∨ 1 ≤ N := by omega
    rcases hN0 with rfl | hN1
    · simp only [Nat.cast_zero, Real.log_zero] at hU2; linarith
    · have h0 : Real.log (N : ℝ) = 0 := le_antisymm hle (Real.log_natCast_nonneg N)
      simp only [h0, Real.log_zero] at hU2; linarith
  exact ⟨hpos, Real.exp_log hpos⟩

lemma concat_Y_lower_of_large (A : ℝ) (hA : 1 ≤ A) (C₂ : ℕ) :
    ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ {N k : ℕ} {P'₁ P₂ X Y : ℝ},
      (k : ℝ) ≤ Real.log (Real.log (N : ℝ)) →
      U₀ ≤ Real.log (Real.log (N : ℝ)) →
      Real.exp (Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))) ≤ P'₁ →
      P'₁ ≤ Y → P₂ < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) → X ≤ P₂ →
      2 ≤ X → ∀ τ : ℝ, (Real.log X) ^ (-(C₂ : ℝ)) ≤ τ →
      ((k : ℝ) / ((τ / 2) ^ 4)) ^ A ≤ Y := by
  obtain ⟨U₀, hU₀2, hdom⟩ := exp_rpow_one_tenth_dom_mul_exp (A * ((C₂ : ℝ) + 5)) (by positivity)
  refine ⟨U₀, hU₀2, fun {N k P'₁ P₂ X Y} hk_log hU hP'₁ hY hP₂ hX_hi hX2 τ hτ ↦ ?_⟩
  have hU2 : 2 ≤ Real.log (Real.log (N : ℝ)) := hU₀2.trans hU
  obtain ⟨_, hexpU⟩ := log_log_n_bounds hU2
  let U := Real.log (Real.log (N : ℝ))
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hX_lt : X < Real.exp (Real.exp (U / 4)) := by
    calc X ≤ P₂ := hX_hi
      _ < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) := hP₂
      _ = Real.exp (Real.exp (U / 4)) := by
          rw [← hexpU, ← Real.exp_mul]; congr 2; ring
  have hlogX_le : Real.log X ≤ Real.exp (U / 4) :=
    (Real.log_le_log (by linarith) hX_lt.le).trans_eq (Real.log_exp _)
  have hτ_pos : 0 < τ := lt_of_lt_of_le (Real.rpow_pos_of_pos hlogX_pos _) hτ
  have hτ_inv : τ⁻¹ ≤ Real.exp ((C₂ : ℝ) * U / 4) := by
    have h1 : τ⁻¹ ≤ ((Real.log X) ^ (-(C₂ : ℝ)))⁻¹ := inv_anti₀ (by positivity) hτ
    have h2 : ((Real.log X) ^ (-(C₂ : ℝ)))⁻¹ = (Real.log X) ^ (C₂ : ℝ) := by
      rw [Real.rpow_neg hlogX_pos.le, inv_inv]
    calc τ⁻¹ ≤ (Real.log X) ^ (C₂ : ℝ) := h1.trans_eq h2
      _ ≤ (Real.exp (U / 4)) ^ (C₂ : ℝ) := Real.rpow_le_rpow hlogX_pos.le hlogX_le (by positivity)
      _ = Real.exp ((C₂ : ℝ) * U / 4) := by rw [← Real.exp_mul]; congr 1; ring
  have h16_le : (16 : ℝ) ≤ Real.exp (3 * U) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 3 * U) 3
    have h6 : (6 : ℝ) ≤ 3 * U := by linarith
    have h1 : (1 : ℝ) + 3 * U + (3 * U) ^ 2 / 2 ≤ Real.exp (3 * U) := by
      simpa [Finset.sum_range_succ, Nat.factorial] using hsum
    nlinarith
  have hk_le_exp : (k : ℝ) ≤ Real.exp U := hk_log.trans (by linarith [Real.add_one_le_exp U])
  have hbase : (k : ℝ) / ((τ / 2) ^ 4) ≤ Real.exp (((C₂ : ℝ) + 5) * U) := by
    calc (k : ℝ) / ((τ / 2) ^ 4)
        = 16 * (k : ℝ) * (τ⁻¹) ^ 4 := by ring
      _ ≤ Real.exp (3 * U) * Real.exp U * (Real.exp ((C₂ : ℝ) * U / 4)) ^ 4 := by
          gcongr
      _ = Real.exp (3 * U) * Real.exp U * Real.exp ((C₂ : ℝ) * U) := by
          rw [← Real.exp_nat_mul]; congr 2; ring
      _ = Real.exp (((C₂ : ℝ) + 4) * U) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (((C₂ : ℝ) + 5) * U) := Real.exp_le_exp.mpr (by nlinarith)
  have hA1 : 1 ≤ A * ((C₂ : ℝ) + 5) := by nlinarith
  calc ((k : ℝ) / ((τ / 2) ^ 4)) ^ A
      ≤ (Real.exp (((C₂ : ℝ) + 5) * U)) ^ A :=
        Real.rpow_le_rpow (by positivity) hbase (by positivity)
    _ = Real.exp ((A * ((C₂ : ℝ) + 5)) * U) := by rw [← Real.exp_mul]; congr 1; ring
    _ ≤ (A * ((C₂ : ℝ) + 5)) * Real.exp ((A * ((C₂ : ℝ) + 5)) * U) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hA1
    _ ≤ Real.exp (Real.exp (U ^ (1 / 10 : ℝ))) := hdom U hU
    _ ≤ P'₁ := hP'₁
    _ ≤ Y := hY

lemma T_H_bounds_of_large (C₁ : ℕ) (A : ℝ) (hA : 1 ≤ A) (C₂ : ℕ) :
    ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ {N k : ℕ} {P'₁ P'₂ P₁ X Y τ : ℝ},
      1 ≤ k → (k : ℝ) ≤ Real.log (Real.log (N : ℝ)) →
      U₀ ≤ Real.log (Real.log (N : ℝ)) →
      Real.exp (Real.exp ((Real.log (Real.log (N : ℝ))) ^ (1 / 10 : ℝ))) ≤ P'₁ →
      P'₁ ≤ Y → Y ≤ P'₂ → P'₂ ^ 10 ≤ P₁ → P₁ ≤ X →
      (Real.log X) ^ (-(C₂ : ℝ)) ≤ τ →
      (k : ℝ) ≤ Real.log X ∧
        ((k : ℝ) / ((τ / 2) ^ 4)) ^ A + 2 ≤ (τ / (k : ℝ)) ^ C₁ * X / Y ∧
        ((k : ℝ) / ((τ / 2) ^ 4)) ^ A + 2 ≤ (τ / (k : ℝ)) ^ (2 * C₁) * X := by
  let K : ℕ := 2 * C₁ * (C₂ + 1) + 4 * Nat.ceil A * C₂ + Nat.ceil A + 1
  let B_y : ℝ := (16 ^ Nat.ceil A + 2 : ℝ) * (10 / 9 : ℝ) ^ (K + 1) * ((K + 1).factorial : ℝ)
  let B_t : ℕ := (11 : ℕ).factorial
  let U₀ : ℝ := max 2 (max ((B_t : ℝ) ^ 10) ((Real.log B_y) ^ 10))
  refine ⟨U₀, le_max_left _ _, fun {N k P'₁ P'₂ P₁ X Y τ} hk1 hk_log hU hP'₁ hY_lo hY_hi
      hP'₂_10 hX_lo hτ ↦ ?_⟩
  let U := Real.log (Real.log (N : ℝ))
  have hU_max : max 2 (max ((B_t : ℝ) ^ 10) ((Real.log B_y) ^ 10)) ≤ U := hU
  have hU2 : 2 ≤ U := (le_max_left _ _).trans hU_max
  have hmax : max ((B_t : ℝ) ^ 10) ((Real.log B_y) ^ 10) ≤ U :=
    (le_max_right 2 (max ((B_t : ℝ) ^ 10) ((Real.log B_y) ^ 10))).trans hU_max
  have hBt_le : (B_t : ℝ) ^ 10 ≤ U :=
    (le_max_left ((B_t : ℝ) ^ 10) ((Real.log B_y) ^ 10)).trans hmax
  have hBy_le : (Real.log B_y) ^ 10 ≤ U :=
    (le_max_right ((B_t : ℝ) ^ 10) ((Real.log B_y) ^ 10)).trans hmax
  let t : ℝ := U ^ (1 / 10 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by linarith) _
  have ht10 : t ^ 10 = U := by
    dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have ht_ge_Bt : (B_t : ℝ) ≤ t := by
    by_contra! hlt
    have h1 : t ^ 10 < (B_t : ℝ) ^ 10 := pow_lt_pow_left₀ hlt ht_pos.le (by norm_num)
    linarith
  have hU_le_expt : U ≤ Real.exp t := by
    have hsum := Real.sum_le_exp_of_nonneg ht_pos.le 12
    have hterm : t ^ 11 / ((11 : ℕ).factorial : ℝ) ≤ Real.exp t :=
      (Finset.single_le_sum (f := fun i ↦ t ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by omega))).trans hsum
    have hfac_pos : (0 : ℝ) < (B_t : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 11)
    calc U = 1 * t ^ 10 := by rw [ht10, one_mul]
      _ ≤ (t / (B_t : ℝ)) * t ^ 10 := by gcongr; rwa [one_le_div hfac_pos]
      _ = t ^ 11 / ((11 : ℕ).factorial : ℝ) := by dsimp [B_t]; rw [pow_succ]; ring
      _ ≤ Real.exp t := hterm
  have hP1_ge2 : 2 ≤ P'₁ :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      ((Real.exp_le_exp.mpr (Real.one_le_exp (by positivity))).trans hP'₁)
  have hX_ge_P1 : P'₁ ^ 10 ≤ X := by
    have h1 : P'₁ ^ 10 ≤ P'₂ ^ 10 := pow_le_pow_left₀ (by linarith) (hY_lo.trans hY_hi) 10
    exact h1.trans (hP'₂_10.trans hX_lo)
  have hX_ge_P'1 : P'₁ ≤ X := by
    have h1 : P'₁ ≤ P'₁ ^ 10 := le_self_pow₀ (by linarith) (by omega)
    exact h1.trans hX_ge_P1
  have hlogX_ge_expt : Real.exp t ≤ Real.log X := by
    calc Real.exp t = Real.log (Real.exp (Real.exp t)) := (Real.log_exp _).symm
      _ ≤ Real.log P'₁ := Real.log_le_log (Real.exp_pos _) hP'₁
      _ ≤ Real.log X := Real.log_le_log (by linarith) hX_ge_P'1
  have hk_le_logX : (k : ℝ) ≤ Real.log X := hk_log.trans (hU_le_expt.trans hlogX_ge_expt)
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos t) hlogX_ge_expt
  have hlogX_ge1 : 1 ≤ Real.log X := (Real.one_le_exp ht_pos.le).trans hlogX_ge_expt
  have hlogX_ge_By : B_y ≤ Real.log X := by
    have ht_ge_logBy : Real.log B_y ≤ t := by
      by_cases hlogBy : Real.log B_y ≤ 0
      · linarith
      · push Not at hlogBy
        by_contra! hlt
        have h1 : t ^ 10 < (Real.log B_y) ^ 10 := pow_lt_pow_left₀ hlt ht_pos.le (by norm_num)
        linarith
    have hBy_pos : 0 < B_y := by dsimp [B_y]; positivity
    calc B_y = Real.exp (Real.log B_y) := (Real.exp_log hBy_pos).symm
      _ ≤ Real.exp t := Real.exp_le_exp.mpr ht_ge_logBy
      _ ≤ Real.log X := hlogX_ge_expt
  let y := Real.log X
  have hX_eq : X = Real.exp y := (Real.exp_log (by linarith)).symm
  have hy_dom : (16 ^ Nat.ceil A + 2 : ℝ) * y ^ K ≤ X ^ (9 / 10 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (9 / 10 : ℝ) * y) (K + 2)
    have hterm : ((9 / 10 : ℝ) * y) ^ (K + 1) / ((K + 1).factorial : ℝ) ≤
        Real.exp ((9 / 10 : ℝ) * y) :=
      (Finset.single_le_sum (f := fun i ↦ ((9 / 10 : ℝ) * y) ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by omega))).trans hsum
    have hX910 : Real.exp ((9 / 10 : ℝ) * y) = X ^ (9 / 10 : ℝ) := by
      rw [hX_eq, ← Real.exp_mul]; congr 1; ring
    have hBy_le_y : (16 ^ Nat.ceil A + 2 : ℝ) ≤
        (9 / 10 : ℝ) ^ (K + 1) * y / ((K + 1).factorial : ℝ) := by
      have hfac_pos : (0 : ℝ) < ((K + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [le_div_iff₀ hfac_pos]
      have h910_eq : ((9 / 10 : ℝ) ^ (K + 1))⁻¹ = (10 / 9 : ℝ) ^ (K + 1) := by
        rw [← inv_pow]; norm_num
      have h910_pos : (0 : ℝ) < (9 / 10 : ℝ) ^ (K + 1) := by positivity
      calc (16 ^ Nat.ceil A + 2 : ℝ) * ((K + 1).factorial : ℝ)
          = (9 / 10 : ℝ) ^ (K + 1) * ((16 ^ Nat.ceil A + 2 : ℝ) * (10 / 9 : ℝ) ^ (K + 1) *
              ((K + 1).factorial : ℝ)) := by
            rw [← h910_eq]; field_simp [h910_pos.ne']
        _ ≤ (9 / 10 : ℝ) ^ (K + 1) * y := by gcongr
    calc (16 ^ Nat.ceil A + 2 : ℝ) * y ^ K
        ≤ ((9 / 10 : ℝ) ^ (K + 1) * y / ((K + 1).factorial : ℝ)) * y ^ K := by gcongr
      _ = ((9 / 10 : ℝ) * y) ^ (K + 1) / ((K + 1).factorial : ℝ) := by
          rw [mul_pow, pow_succ]; ring
      _ ≤ Real.exp ((9 / 10 : ℝ) * y) := hterm
      _ = X ^ (9 / 10 : ℝ) := hX910
  have hτ_pos : 0 < τ := lt_of_lt_of_le (Real.rpow_pos_of_pos hlogX_pos _) hτ
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hτk_lo : y ^ (-(C₂ + 1 : ℕ) : ℝ) ≤ τ / (k : ℝ) := by
    have h1 : y ^ (-(C₂ : ℝ)) / y ≤ τ / (k : ℝ) :=
      div_le_div₀ (by positivity) hτ (by positivity) hk_le_logX
    have h2 : y ^ (-(C₂ + 1 : ℕ) : ℝ) = y ^ (-(C₂ : ℝ)) / y := by
      have hne : y ≠ 0 := hlogX_pos.ne'
      rw [Real.rpow_neg hlogX_pos.le, Real.rpow_neg hlogX_pos.le, Real.rpow_natCast,
        Real.rpow_natCast, pow_succ, mul_inv, ← div_eq_mul_inv]
    exact h2.symm ▸ h1
  have hlhs_bd : ((k : ℝ) / ((τ / 2) ^ 4)) ^ A + 2 ≤
      (16 ^ Nat.ceil A + 2 : ℝ) * y ^ (4 * Nat.ceil A * C₂ + Nat.ceil A) := by
    have hA_le : A ≤ (Nat.ceil A : ℝ) := Nat.le_ceil A
    have hkτ : (k : ℝ) / ((τ / 2) ^ 4) = 16 * (k : ℝ) * (τ⁻¹) ^ 4 := by ring
    have hτ_inv : τ⁻¹ ≤ y ^ (C₂ : ℕ) := by
      have h1 := inv_anti₀ (by positivity) hτ
      rwa [Real.rpow_neg hlogX_pos.le, Real.rpow_natCast, inv_inv] at h1
    have hbase : 16 * (k : ℝ) * (τ⁻¹) ^ 4 ≤ 16 * y * (y ^ C₂) ^ 4 := by gcongr
    have hpow : (16 * (k : ℝ) * (τ⁻¹) ^ 4) ^ A ≤ (16 * y * (y ^ C₂) ^ 4) ^ (Nat.ceil A : ℝ) := by
      calc (16 * (k : ℝ) * (τ⁻¹) ^ 4) ^ A
          ≤ (16 * y * (y ^ C₂) ^ 4) ^ A := Real.rpow_le_rpow (by positivity) hbase (by positivity)
        _ ≤ (16 * y * (y ^ C₂) ^ 4) ^ (Nat.ceil A : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by
              have : 1 ≤ y := hlogX_ge1
              have : 1 ≤ y ^ C₂ := one_le_pow₀ hlogX_ge1
              nlinarith [pow_nonneg (by linarith : 0 ≤ y ^ C₂) 4,
                show 1 ≤ (y ^ C₂) ^ 4 from one_le_pow₀ (one_le_pow₀ hlogX_ge1)]) hA_le
    rw [hkτ]
    have hrew : (16 * y * (y ^ C₂) ^ 4) ^ (Nat.ceil A : ℝ) =
        16 ^ Nat.ceil A * y ^ (4 * Nat.ceil A * C₂ + Nat.ceil A) := by
      rw [Real.rpow_natCast, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
      congr 2; ring
    have hpow_ge1 : 1 ≤ y ^ (4 * Nat.ceil A * C₂ + Nat.ceil A) := one_le_pow₀ hlogX_ge1
    nlinarith [hpow.trans_eq hrew]
  have hY_le_X10 : Y ≤ X ^ (1 / 10 : ℝ) := by
    have hY_nn : 0 ≤ Y := by linarith
    have hY10_le : Y ^ 10 ≤ X := by
      calc Y ^ 10 ≤ P'₂ ^ 10 := pow_le_pow_left₀ hY_nn hY_hi 10
        _ ≤ P₁ := hP'₂_10
        _ ≤ X := hX_lo
    calc Y = (Y ^ 10) ^ (1 / 10 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hY_nn]; norm_num
      _ ≤ X ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hY10_le (by norm_num)
  have hXY_ge : X ^ (9 / 10 : ℝ) ≤ X / Y := by
    have hY_pos : 0 < Y := by linarith
    calc X ^ (9 / 10 : ℝ) = X / X ^ (1 / 10 : ℝ) := by
          rw [eq_div_iff (Real.rpow_pos_of_pos (by linarith) _).ne',
            ← Real.rpow_add (by linarith)]; norm_num
      _ ≤ X / Y := div_le_div_of_nonneg_left (by linarith) hY_pos hY_le_X10
  have hX_ge_X910 : X ^ (9 / 10 : ℝ) ≤ X := by
    calc X ^ (9 / 10 : ℝ) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = X := Real.rpow_one X
  have hy_ratio_1 : (16 ^ Nat.ceil A + 2 : ℝ) * y ^ (4 * Nat.ceil A * C₂ + Nat.ceil A) ≤
      (τ / (k : ℝ)) ^ C₁ * X ^ (9 / 10 : ℝ) := by
    have hpow : y ^ (-((C₁ * (C₂ + 1) : ℕ) : ℝ)) ≤ (τ / (k : ℝ)) ^ C₁ := by
      have h := pow_le_pow_left₀ (by positivity) hτk_lo C₁
      rw [← Real.rpow_natCast (y ^ (-(C₂ + 1 : ℕ) : ℝ)), ← Real.rpow_mul hlogX_pos.le] at h
      refine le_trans (le_of_eq ?_) h
      congr 1; push_cast; ring
    have hcomb : (16 ^ Nat.ceil A + 2 : ℝ) * y ^ (4 * Nat.ceil A * C₂ + Nat.ceil A) *
        y ^ ((C₁ * (C₂ + 1) : ℕ) : ℝ) ≤ y ^ (-((C₁ * (C₂ + 1) : ℕ) : ℝ)) * X ^ (9 / 10 : ℝ) *
          y ^ ((C₁ * (C₂ + 1) : ℕ) : ℝ) := by
      have hmul1 : y ^ (-((C₁ * (C₂ + 1) : ℕ) : ℝ)) * X ^ (9 / 10 : ℝ) *
          y ^ ((C₁ * (C₂ + 1) : ℕ) : ℝ) = X ^ (9 / 10 : ℝ) := by
        rw [mul_assoc, mul_comm (X ^ (9 / 10 : ℝ)), ← mul_assoc,
          ← Real.rpow_add hlogX_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      rw [hmul1, mul_assoc, Real.rpow_natCast, ← pow_add]
      have hexp : 4 * Nat.ceil A * C₂ + Nat.ceil A + C₁ * (C₂ + 1) ≤ K := by
        dsimp [K]
        have : C₁ * (C₂ + 1) ≤ 2 * C₁ * (C₂ + 1) := by nlinarith
        omega
      calc (16 ^ Nat.ceil A + 2 : ℝ) * y ^ (4 * Nat.ceil A * C₂ + Nat.ceil A + C₁ * (C₂ + 1))
          ≤ (16 ^ Nat.ceil A + 2 : ℝ) * y ^ K := by gcongr
        _ ≤ X ^ (9 / 10 : ℝ) := hy_dom
    have hpos_pow : 0 < y ^ ((C₁ * (C₂ + 1) : ℕ) : ℝ) := Real.rpow_pos_of_pos hlogX_pos _
    have hmid := le_of_mul_le_mul_right hcomb hpos_pow
    exact hmid.trans (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by linarith) _))
  have hy_ratio_2 : (16 ^ Nat.ceil A + 2 : ℝ) * y ^ (4 * Nat.ceil A * C₂ + Nat.ceil A) ≤
      (τ / (k : ℝ)) ^ (2 * C₁) * X ^ (9 / 10 : ℝ) := by
    have hpow : y ^ (-((2 * C₁ * (C₂ + 1) : ℕ) : ℝ)) ≤ (τ / (k : ℝ)) ^ (2 * C₁) := by
      have h := pow_le_pow_left₀ (by positivity) hτk_lo (2 * C₁)
      rw [← Real.rpow_natCast (y ^ (-(C₂ + 1 : ℕ) : ℝ)), ← Real.rpow_mul hlogX_pos.le] at h
      refine le_trans (le_of_eq ?_) h
      congr 1; push_cast; ring
    have hcomb : (16 ^ Nat.ceil A + 2 : ℝ) * y ^ (4 * Nat.ceil A * C₂ + Nat.ceil A) *
        y ^ ((2 * C₁ * (C₂ + 1) : ℕ) : ℝ) ≤
        y ^ (-((2 * C₁ * (C₂ + 1) : ℕ) : ℝ)) * X ^ (9 / 10 : ℝ) *
          y ^ ((2 * C₁ * (C₂ + 1) : ℕ) : ℝ) := by
      have hmul1 : y ^ (-((2 * C₁ * (C₂ + 1) : ℕ) : ℝ)) * X ^ (9 / 10 : ℝ) *
          y ^ ((2 * C₁ * (C₂ + 1) : ℕ) : ℝ) = X ^ (9 / 10 : ℝ) := by
        rw [mul_assoc, mul_comm (X ^ (9 / 10 : ℝ)), ← mul_assoc,
          ← Real.rpow_add hlogX_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      rw [hmul1, mul_assoc, Real.rpow_natCast, ← pow_add]
      have hexp : 4 * Nat.ceil A * C₂ + Nat.ceil A + 2 * C₁ * (C₂ + 1) ≤ K := by dsimp [K]; omega
      calc (16 ^ Nat.ceil A + 2 : ℝ) * y ^ (4 * Nat.ceil A * C₂ + Nat.ceil A + 2 * C₁ * (C₂ + 1))
          ≤ (16 ^ Nat.ceil A + 2 : ℝ) * y ^ K := by gcongr
        _ ≤ X ^ (9 / 10 : ℝ) := hy_dom
    have hpos_pow : 0 < y ^ ((2 * C₁ * (C₂ + 1) : ℕ) : ℝ) := Real.rpow_pos_of_pos hlogX_pos _
    have hmid := le_of_mul_le_mul_right hcomb hpos_pow
    exact hmid.trans (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by linarith) _))
  refine ⟨hk_le_logX, ?_, ?_⟩
  · calc ((k : ℝ) / ((τ / 2) ^ 4)) ^ A + 2
        ≤ (16 ^ Nat.ceil A + 2 : ℝ) * y ^ (4 * Nat.ceil A * C₂ + Nat.ceil A) := hlhs_bd
      _ ≤ (τ / (k : ℝ)) ^ C₁ * X ^ (9 / 10 : ℝ) := hy_ratio_1
      _ ≤ (τ / (k : ℝ)) ^ C₁ * (X / Y) := mul_le_mul_of_nonneg_left hXY_ge (by positivity)
      _ = (τ / (k : ℝ)) ^ C₁ * X / Y := by ring
  · calc ((k : ℝ) / ((τ / 2) ^ 4)) ^ A + 2
        ≤ (16 ^ Nat.ceil A + 2 : ℝ) * y ^ (4 * Nat.ceil A * C₂ + Nat.ceil A) := hlhs_bd
      _ ≤ (τ / (k : ℝ)) ^ (2 * C₁) * X ^ (9 / 10 : ℝ) := hy_ratio_2
      _ ≤ (τ / (k : ℝ)) ^ (2 * C₁) * X := mul_le_mul_of_nonneg_left hX_ge_X910 (by positivity)

lemma shift_error_I_le (C₂ : ℕ) :
    ∃ U₀ : ℝ, 2 ≤ U₀ ∧ ∀ {N lam a_I b_I p₁ p₂ t₁ t₂ : ℕ} {P'₂ P₂ X τ : ℝ},
      U₀ ≤ Real.log (Real.log (N : ℝ)) →
      P'₂ < P₂ → P₂ < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
      X ≤ P₂ → 2 ≤ X →
      (lam : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) →
      Real.exp ((Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) ≤ ((b_I - a_I : ℕ) : ℝ) →
      (p₁ : ℝ) ≤ P'₂ → (p₂ : ℝ) ≤ P'₂ →
      (t₁ : ℝ) ≤ X → (t₂ : ℝ) ≤ X →
      (Real.log X) ^ (-(C₂ : ℝ)) ≤ τ →
      let h_n : ℤ := -((lam : ℤ) * (p₁ : ℤ) * (t₂ : ℤ) + (lam : ℤ) * (p₂ : ℤ) * (t₁ : ℤ))
      2 * (h_n.natAbs : ℝ) / ((b_I - a_I : ℕ) : ℝ) ≤ τ / 4 := by
  let B : ℝ := max 24 (((C₂ : ℝ) + 4) * 4)
  refine ⟨B, le_trans (by norm_num) (le_max_left _ _),
    fun {N lam a_I b_I p₁ p₂ t₁ t₂ P'₂ P₂ X τ} hU hP'₂_lt hP₂ hX_hi hX2 hlam_hi hI_len
      hp₁ hp₂ ht₁ ht₂ hτ ↦ ?_⟩
  intro h_n
  have hU2 : 2 ≤ Real.log (Real.log (N : ℝ)) :=
    (le_trans (by norm_num) (le_max_left _ _)).trans hU
  obtain ⟨hlogN_pos, hexpU⟩ := log_log_n_bounds hU2
  let U := Real.log (Real.log (N : ℝ))
  let w : ℝ := (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)
  have hw_eq : w = Real.exp (U / 4) := by
    dsimp [w]; rw [← hexpU, ← Real.exp_mul]; congr 1; ring
  have hw2_eq : w ^ 2 = (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
    dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlogN_pos.le]; norm_num
  have hU24 : 24 ≤ U := (le_max_left _ _).trans hU
  have hw_ge6 : 6 ≤ w := by
    rw [hw_eq]; linarith [Real.add_one_le_exp (U / 4)]
  have hw2_sub : w ^ 2 / 2 ≤ w ^ 2 - 3 * w := by nlinarith
  have hhn_le : (h_n.natAbs : ℝ) ≤ 2 * (Real.exp w) ^ 3 := by
    have hnat_eq : (h_n.natAbs : ℝ) = |(h_n : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hle1 : |(h_n : ℝ)| ≤ (lam : ℝ) * ((p₁ : ℝ) * (t₂ : ℝ) + (p₂ : ℝ) * (t₁ : ℝ)) := by
      dsimp [h_n]; push_cast; rw [abs_neg]
      have hnn : 0 ≤ (lam : ℝ) * (p₁ : ℝ) * (t₂ : ℝ) + (lam : ℝ) * (p₂ : ℝ) * (t₁ : ℝ) := by
        positivity
      rw [abs_of_nonneg hnn]; linarith
    have hp₁_lt : (p₁ : ℝ) ≤ Real.exp w := hp₁.trans (hP'₂_lt.le.trans hP₂.le)
    have hp₂_lt : (p₂ : ℝ) ≤ Real.exp w := hp₂.trans (hP'₂_lt.le.trans hP₂.le)
    have ht₁_lt : (t₁ : ℝ) ≤ Real.exp w := ht₁.trans (hX_hi.trans hP₂.le)
    have ht₂_lt : (t₂ : ℝ) ≤ Real.exp w := ht₂.trans (hX_hi.trans hP₂.le)
    calc (h_n.natAbs : ℝ) = |(h_n : ℝ)| := hnat_eq
      _ ≤ (lam : ℝ) * ((p₁ : ℝ) * (t₂ : ℝ) + (p₂ : ℝ) * (t₁ : ℝ)) := hle1
      _ ≤ Real.exp w * (Real.exp w * Real.exp w + Real.exp w * Real.exp w) := by gcongr
      _ = 2 * (Real.exp w) ^ 3 := by ring
  have hlogX_le : Real.log X ≤ Real.exp (U / 4) := by
    have h1 : X < Real.exp w := hX_hi.trans_lt hP₂
    rw [hw_eq] at h1
    exact (Real.log_le_log (by linarith) h1.le).trans_eq (Real.log_exp _)
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hτ_lo : Real.exp (-(C₂ : ℝ) * U / 4) ≤ τ := by
    have h1 : (Real.exp (U / 4)) ^ (-(C₂ : ℝ)) ≤ (Real.log X) ^ (-(C₂ : ℝ)) := by
      rw [Real.rpow_neg (Real.exp_pos _).le, Real.rpow_neg hlogX_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hlogX_pos _)
        (Real.rpow_le_rpow hlogX_pos.le hlogX_le (Nat.cast_nonneg _))
    calc Real.exp (-(C₂ : ℝ) * U / 4) = (Real.exp (U / 4)) ^ (-(C₂ : ℝ)) := by
          rw [← Real.exp_mul]; congr 1; ring
      _ ≤ _ := h1.trans hτ
  have hexp_dom : 16 * Real.exp (3 * w) ≤ Real.exp (-(C₂ : ℝ) * U / 4) * Real.exp (w ^ 2) := by
    rw [← Real.exp_add]
    have h16_le : (16 : ℝ) ≤ Real.exp 3 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
    have hw2_ge : Real.exp (U / 2) = w ^ 2 := by
      rw [hw_eq, ← Real.exp_nat_mul]; congr 1; ring
    have hU_exp : (1 : ℝ) + U / 2 + (U / 2) ^ 2 / 2 ≤ Real.exp (U / 2) := by
      have := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ U / 2) 3
      simpa [Finset.sum_range_succ, Nat.factorial] using this
    have hBU : ((C₂ : ℝ) + 4) * 4 ≤ U := (le_max_right _ _).trans hU
    have hsub : 3 + 3 * w ≤ -(C₂ : ℝ) * U / 4 + w ^ 2 := by
      have hw2_lo : (C₂ : ℝ) * U / 4 + 3 ≤ w ^ 2 / 2 := by
        rw [← hw2_ge]
        nlinarith [show (C₂ : ℝ) * U ≤ U ^ 2 / 4 - 4 * U by nlinarith]
      linarith
    calc 16 * Real.exp (3 * w) ≤ Real.exp 3 * Real.exp (3 * w) := by gcongr
      _ = Real.exp (3 + 3 * w) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(C₂ : ℝ) * U / 4 + w ^ 2) := Real.exp_le_exp.mpr hsub
  have hI_pos : 0 < ((b_I - a_I : ℕ) : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hI_len
  calc 2 * (h_n.natAbs : ℝ) / ((b_I - a_I : ℕ) : ℝ)
      ≤ 2 * (2 * (Real.exp w) ^ 3) / Real.exp (w ^ 2) := by
        gcongr; rwa [hw2_eq]
    _ = 4 * Real.exp (3 * w) / Real.exp (w ^ 2) := by
        rw [← Real.exp_nat_mul, Nat.cast_ofNat]; ring
    _ = (16 * Real.exp (3 * w) / Real.exp (w ^ 2)) / 4 := by ring
    _ ≤ (Real.exp (-(C₂ : ℝ) * U / 4) * Real.exp (w ^ 2) / Real.exp (w ^ 2)) / 4 := by gcongr
    _ = Real.exp (-(C₂ : ℝ) * U / 4) / 4 := by
        rw [mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
    _ ≤ τ / 4 := by gcongr

end Papers.arxiv_2511_09365

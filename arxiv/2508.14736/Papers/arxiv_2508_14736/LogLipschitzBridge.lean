module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damião J. Araújo, Aelson Sobral, Eduardo V.
   Teixeira, José Miguel Urbano, "Borderline regularity in singular free boundary problems",
   arXiv:2508.14736, https://arxiv.org/abs/2508.14736, DOI:
   https://doi.org/10.1080/03605302.2026.2704981. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dyadic Affine Approximation to Log-Lipschitz Continuity

Purely real-analytic dyadic affine approximation bridges supporting the interior Log-Lipschitz
regularity results in Section 3 of `ASTU4-FINAL.tex`
(`arXiv:2508.14736v1`), together with the sharp boundary-separation counterexample for
Proposition 3.2 on $B_{1/2}$.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2508.14736».logLipschitz_of_dyadic_affine_approx_of_dist_lt`,
  `Papers.«arxiv-2508.14736».logLipschitz_of_dyadic_affine_approx_half`,
  `Papers.«arxiv-2508.14736».logLipschitz_of_dyadic_affine_approx_ball_quarter`,
  `Papers.«arxiv-2508.14736».logLipschitz_of_dyadic_affine_approx_two_div`,
  `Papers.«arxiv-2508.14736».logLipschitz_of_dyadic_affine_approx_one_add`: dyadic affine
  approximation to Log-Lipschitz continuity.
- `Papers.«arxiv-2508.14736».not_logLipschitz_half_ball_literal`: sharp boundary-separation
  witness showing the literal $\ln(|x - y|^{-1})$ inequality fails on $B_{1/2}$ as
  $|x - y| \to 1^-$.

## Source correspondence

- `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`):
  - Section 3 (`\label{log lipschitz regularity}`, `\label{control of coefs}`):
    `logLipschitz_of_dyadic_affine_approx_of_dist_lt`,
    `logLipschitz_of_dyadic_affine_approx_half`,
    `logLipschitz_of_dyadic_affine_approx_ball_quarter`,
    `logLipschitz_of_dyadic_affine_approx_two_div`,
    `logLipschitz_of_dyadic_affine_approx_one_add`, `not_logLipschitz_half_ball_literal`.

## Formalization notes

1. **Proposition 3.2 (`\label{log lipschitz regularity}`, `arXiv:2508.14736v1`, line 420)**:
   The literal inequality $|u(x) - u(y)| \le C \|u\|_{L^2(B_1)} |x - y| \ln(|x - y|^{-1})$ on
   all of $B_{1/2}$ fails as $|x - y| \to 1^-$; e.g., the affine harmonic minimizer
   $u(x) = \langle v, x \rangle$ with $\|v\| = 1$ ($\sigma \equiv 0$) violates it for every $C$
   (`not_logLipschitz_half_ball_literal`). The literal $\ln(|x - y|^{-1})$ form holds for
   $|x - y| \le 1 / 2$ (and on $B_{1/4}$), while on all of $B_{1/2}$ it holds with
   $\ln(2 / |x - y|)$ or $1 + \ln(|x - y|^{-1})$.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open Metric Set
open scoped InnerProductSpace

/-! ### 1. Dyadic Bracket Helper -/

section Helpers

private lemma exists_dyadic_le_lt {r t : ℝ} (hr1 : r < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ k : ℕ, r ^ (k + 1) ≤ t ∧ t < r ^ k := by
  let P : ℕ → Prop := fun n ↦ r ^ n ≤ t
  have hP : ∃ n : ℕ, P n := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ht0 hr1; exact ⟨n, hn.le⟩
  classical
  have hm0 : Nat.find hP ≠ 0 := fun hm ↦ by
    have hs := Nat.find_spec hP; simp only [P] at hs; rw [hm, pow_zero] at hs; linarith
  obtain ⟨k, hkm⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  refine ⟨k, ?_, ?_⟩
  · have hs : r ^ (Nat.find hP) ≤ t := Nat.find_spec hP
    rwa [hkm] at hs
  · have hmin : ¬ P k := Nat.find_min hP (hkm ▸ Nat.lt_succ_self k)
    exact not_le.1 hmin

end Helpers

/-! ### 2. Dyadic Affine Approximation to Log-Lipschitz Continuity -/

section LogLipschitz

private lemma norm_at_step_le_of_step_le {E : Type*} [NormedAddCommGroup E]
    {b : ℕ → E} {C₃ C₂ : ℝ} (hb0 : ‖b 0‖ ≤ C₃)
    (hb_step : ∀ k : ℕ, ‖b (k + 1) - b k‖ ≤ C₂) (k : ℕ) :
    ‖b k‖ ≤ C₃ + (k : ℝ) * C₂ := by
  induction k with
  | zero => simpa using hb0
  | succ k ih =>
    calc ‖b (k + 1)‖ = ‖(b (k + 1) - b k) + b k‖ := by abel_nf
      _ ≤ ‖b (k + 1) - b k‖ + ‖b k‖ := norm_add_le _ _
      _ ≤ C₂ + (C₃ + (k : ℝ) * C₂) := add_le_add (hb_step k) ih
      _ = C₃ + ((k + 1 : ℕ) : ℝ) * C₂ := by push_cast; ring

private lemma dist_affine_approx_raw {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → ℝ} {r R₀ C₀ C₂ C₃ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hR₀ : 0 < R₀)
    (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂)
    {x y : E} (hxy_ne : x ≠ y) (hxy_lt : ‖x - y‖ < R₀)
    {a : ℕ → ℝ} {b : ℕ → E} (hb0 : ‖b 0‖ ≤ C₃)
    (hb_step : ∀ k : ℕ, ‖b (k + 1) - b k‖ ≤ C₂)
    (happrox : ∀ k : ℕ, ∀ z ∈ ball x (R₀ * r ^ k),
      |u z - (a k + ⟪b k, z - x⟫_ℝ)| ≤ C₀ * r ^ k) :
    |u x - u y| ≤ (2 * C₀ / (r * R₀) + C₃ +
      C₂ * Real.log (R₀ / ‖x - y‖) / Real.log r⁻¹) * ‖x - y‖ := by
  have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.2 hxy_ne
  have hratio_pos : 0 < ‖x - y‖ / R₀ := div_pos hxy_pos hR₀
  obtain ⟨k, hk_le, hk_lt⟩ := exists_dyadic_le_lt hr1 hratio_pos ((div_lt_one hR₀).2 hxy_lt)
  have hy_mem : y ∈ ball x (R₀ * r ^ k) := by
    rw [mem_ball, dist_eq_norm, norm_sub_rev]
    exact (div_lt_iff₀ hR₀).1 hk_lt |>.trans_eq (mul_comm _ _)
  have hux : |u x - a k| ≤ C₀ * r ^ k := by
    simpa [sub_self, inner_zero_right, add_zero] using
      happrox k x (mem_ball_self (mul_pos hR₀ (pow_pos hr0 k)))
  have huy := happrox k y hy_mem
  have hinner : |⟪b k, y - x⟫_ℝ| ≤ ‖b k‖ * ‖x - y‖ := by
    rw [← norm_sub_rev y x]; exact abs_real_inner_le_norm (b k) (y - x)
  have hbk := norm_at_step_le_of_step_le hb0 hb_step k
  have hdiff : |u x - u y| ≤ 2 * C₀ * r ^ k + (C₃ + (k : ℝ) * C₂) * ‖x - y‖ := by
    have hid :
        u x - u y = (u x - a k) - (u y - (a k + ⟪b k, y - x⟫_ℝ)) - ⟪b k, y - x⟫_ℝ := by ring
    have htri :
        |u x - u y| ≤ |u x - a k| + |u y - (a k + ⟪b k, y - x⟫_ℝ)| + |⟪b k, y - x⟫_ℝ| := by
      rw [hid]
      have h1 := abs_sub (u x - a k) (u y - (a k + ⟪b k, y - x⟫_ℝ))
      have h2 := abs_sub (u x - a k - (u y - (a k + ⟪b k, y - x⟫_ℝ))) ⟪b k, y - x⟫_ℝ
      linarith
    linarith [mul_le_mul_of_nonneg_right hbk hxy_pos.le]
  have hrk_le : r ^ k ≤ ‖x - y‖ / (r * R₀) := by
    calc r ^ k = r⁻¹ * r ^ (k + 1) := by rw [pow_succ]; field_simp
      _ ≤ r⁻¹ * (‖x - y‖ / R₀) := mul_le_mul_of_nonneg_left hk_le (by positivity)
      _ = ‖x - y‖ / (r * R₀) := by ring
  have hk_log : (k : ℝ) ≤ Real.log (R₀ / ‖x - y‖) / Real.log r⁻¹ := by
    have hlog_lt := Real.log_lt_log hratio_pos hk_lt
    rw [Real.log_pow] at hlog_lt
    have hneg : -((k : ℝ) * Real.log r) < -Real.log (‖x - y‖ / R₀) := neg_lt_neg hlog_lt
    rw [← mul_neg, ← Real.log_inv r, ← Real.log_inv (‖x - y‖ / R₀), inv_div] at hneg
    exact (le_div_iff₀ (Real.log_pos ((one_lt_inv₀ hr0).2 hr1))).2 hneg.le
  have hlog_r_pos : 0 < Real.log r⁻¹ := Real.log_pos ((one_lt_inv₀ hr0).2 hr1)
  have h1 : 2 * C₀ * r ^ k ≤ 2 * C₀ * (‖x - y‖ / (r * R₀)) :=
    mul_le_mul_of_nonneg_left hrk_le (by positivity)
  have h2 : (C₃ + (k : ℝ) * C₂) * ‖x - y‖ ≤
      (C₃ + Real.log (R₀ / ‖x - y‖) / Real.log r⁻¹ * C₂) * ‖x - y‖ :=
    mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_right hk_log hC₂) C₃)
      hxy_pos.le
  calc |u x - u y| ≤ 2 * C₀ * r ^ k + (C₃ + (k : ℝ) * C₂) * ‖x - y‖ := hdiff
    _ ≤ 2 * C₀ * (‖x - y‖ / (r * R₀)) +
          (C₃ + Real.log (R₀ / ‖x - y‖) / Real.log r⁻¹ * C₂) * ‖x - y‖ := add_le_add h1 h2
    _ = (2 * C₀ / (r * R₀) + C₃ + C₂ * Real.log (R₀ / ‖x - y‖) / Real.log r⁻¹) * ‖x - y‖ := by
        ring

/-- **Dyadic affine approximation implies sharp Log-Lipschitz continuity** for nearby points
`‖x - y‖ < R₀` and `‖x - y‖ ≤ θ < 1`. -/
theorem logLipschitz_of_dyadic_affine_approx_of_dist_lt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → ℝ} {S : Set E} {r R₀ θ C₀ C₂ C₃ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hR₀ : 0 < R₀) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (happrox : ∀ x ∈ S, ∃ (a : ℕ → ℝ) (b : ℕ → E),
      ‖b 0‖ ≤ C₃ ∧ (∀ k : ℕ, ‖b (k + 1) - b k‖ ≤ C₂) ∧
      ∀ k : ℕ, ∀ z ∈ ball x (R₀ * r ^ k), |u z - (a k + ⟪b k, z - x⟫_ℝ)| ≤ C₀ * r ^ k)
    {x y : E} (hx : x ∈ S) (hxy_ne : x ≠ y) (hxy_lt : ‖x - y‖ < R₀) (hxy_θ : ‖x - y‖ ≤ θ) :
    |u x - u y| ≤ ((2 * C₀ / (r * R₀) + C₃ +
      C₂ * max 0 (Real.log R₀) / Real.log r⁻¹) / Real.log θ⁻¹ + C₂ / Real.log r⁻¹) *
      ‖x - y‖ * Real.log (‖x - y‖⁻¹) := by
  obtain ⟨a, b, hb0, hb_step, hax⟩ := happrox x hx
  have hraw := dist_affine_approx_raw hr0 hr1 hR₀ hC₀ hC₂ hxy_ne hxy_lt hb0 hb_step hax
  have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.2 hxy_ne
  have hlog_θ_pos : 0 < Real.log θ⁻¹ := Real.log_pos ((one_lt_inv₀ hθ0).2 hθ1)
  have hlog_r_pos : 0 < Real.log r⁻¹ := Real.log_pos ((one_lt_inv₀ hr0).2 hr1)
  have hlog_le : Real.log θ⁻¹ ≤ Real.log (‖x - y‖⁻¹) :=
    Real.log_le_log (inv_pos.2 hθ0) ((inv_le_inv₀ hθ0 hxy_pos).2 hxy_θ)
  have hlog_split : Real.log (R₀ / ‖x - y‖) ≤ max 0 (Real.log R₀) + Real.log (‖x - y‖⁻¹) := by
    rw [div_eq_mul_inv, Real.log_mul hR₀.ne' (inv_ne_zero hxy_pos.ne')]
    linarith [le_max_right (0 : ℝ) (Real.log R₀)]
  have h1_le : 1 ≤ Real.log (‖x - y‖⁻¹) / Real.log θ⁻¹ := (one_le_div hlog_θ_pos).2 hlog_le
  have hlog_nonneg : 0 ≤ Real.log (‖x - y‖⁻¹) := hlog_θ_pos.le.trans hlog_le
  have hA : 0 ≤ 2 * C₀ / (r * R₀) + C₃ + C₂ * max 0 (Real.log R₀) / Real.log r⁻¹ := by positivity
  have hsplit_div : C₂ * Real.log (R₀ / ‖x - y‖) / Real.log r⁻¹ ≤
      C₂ * max 0 (Real.log R₀) / Real.log r⁻¹ + C₂ / Real.log r⁻¹ * Real.log (‖x - y‖⁻¹) := by
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_split hC₂) hlog_r_pos.le
    linarith [show C₂ * (max 0 (Real.log R₀) + Real.log (‖x - y‖⁻¹)) / Real.log r⁻¹ =
      C₂ * max 0 (Real.log R₀) / Real.log r⁻¹ + C₂ / Real.log r⁻¹ * Real.log (‖x - y‖⁻¹)
      from by ring]
  have hcoef : 2 * C₀ / (r * R₀) + C₃ + C₂ * Real.log (R₀ / ‖x - y‖) / Real.log r⁻¹ ≤
      ((2 * C₀ / (r * R₀) + C₃ + C₂ * max 0 (Real.log R₀) / Real.log r⁻¹) / Real.log θ⁻¹ +
        C₂ / Real.log r⁻¹) * Real.log (‖x - y‖⁻¹) := by
    calc 2 * C₀ / (r * R₀) + C₃ + C₂ * Real.log (R₀ / ‖x - y‖) / Real.log r⁻¹
        ≤ (2 * C₀ / (r * R₀) + C₃ + C₂ * max 0 (Real.log R₀) / Real.log r⁻¹) * 1 +
            C₂ / Real.log r⁻¹ * Real.log (‖x - y‖⁻¹) := by linarith
      _ ≤ (2 * C₀ / (r * R₀) + C₃ + C₂ * max 0 (Real.log R₀) / Real.log r⁻¹) *
              (Real.log (‖x - y‖⁻¹) / Real.log θ⁻¹) +
            C₂ / Real.log r⁻¹ * Real.log (‖x - y‖⁻¹) := by gcongr
      _ = _ := by ring
  calc |u x - u y| ≤ (2 * C₀ / (r * R₀) + C₃ +
        C₂ * Real.log (R₀ / ‖x - y‖) / Real.log r⁻¹) * ‖x - y‖ := hraw
    _ ≤ (((2 * C₀ / (r * R₀) + C₃ + C₂ * max 0 (Real.log R₀) / Real.log r⁻¹) / Real.log θ⁻¹ +
          C₂ / Real.log r⁻¹) * Real.log (‖x - y‖⁻¹)) * ‖x - y‖ := by gcongr
    _ = _ := by ring

/-- Specialization of `logLipschitz_of_dyadic_affine_approx_of_dist_lt` for `R₀ = 1`, `θ = 1 / 2`,
and `‖x - y‖ ≤ 1 / 2`. -/
theorem logLipschitz_of_dyadic_affine_approx_half
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → ℝ} {S : Set E} {r C₀ C₂ C₃ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (happrox : ∀ x ∈ S, ∃ (a : ℕ → ℝ) (b : ℕ → E),
      ‖b 0‖ ≤ C₃ ∧ (∀ k : ℕ, ‖b (k + 1) - b k‖ ≤ C₂) ∧
      ∀ k : ℕ, ∀ z ∈ ball x (r ^ k), |u z - (a k + ⟪b k, z - x⟫_ℝ)| ≤ C₀ * r ^ k)
    {x y : E} (hx : x ∈ S) (hxy_ne : x ≠ y) (hxy_le : ‖x - y‖ ≤ 1 / 2) :
    |u x - u y| ≤ ((2 * C₀ / r + C₃) / Real.log 2 + C₂ / Real.log r⁻¹) *
      ‖x - y‖ * Real.log (‖x - y‖⁻¹) := by
  have h := logLipschitz_of_dyadic_affine_approx_of_dist_lt hr0 hr1 one_pos (by norm_num)
    (by norm_num) hC₀ hC₂ hC₃ (fun z hz ↦ by
      obtain ⟨a, b, hb0, hbs, hap⟩ := happrox z hz
      exact ⟨a, b, hb0, hbs, fun k w hw ↦ hap k w (by simpa using hw)⟩)
    hx hxy_ne (hxy_le.trans_lt (by norm_num)) hxy_le
  simpa [Real.log_one, mul_zero, zero_div, add_zero, mul_one,
    show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num] using h

/-- On `ball 0 (1 / 4)`, any two distinct points satisfy `‖x - y‖ < 1 / 2`, so the literal
`‖x - y‖ * Real.log (‖x - y‖⁻¹)` Log-Lipschitz inequality holds everywhere on `ball 0 (1 / 4)`. -/
theorem logLipschitz_of_dyadic_affine_approx_ball_quarter
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → ℝ} {r C₀ C₂ C₃ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (happrox : ∀ x ∈ ball (0 : E) (1 / 4), ∃ (a : ℕ → ℝ) (b : ℕ → E),
      ‖b 0‖ ≤ C₃ ∧ (∀ k : ℕ, ‖b (k + 1) - b k‖ ≤ C₂) ∧
      ∀ k : ℕ, ∀ z ∈ ball x (r ^ k), |u z - (a k + ⟪b k, z - x⟫_ℝ)| ≤ C₀ * r ^ k)
    {x y : E} (hx : x ∈ ball (0 : E) (1 / 4)) (hy : y ∈ ball (0 : E) (1 / 4))
    (hxy_ne : x ≠ y) :
    |u x - u y| ≤ ((2 * C₀ / r + C₃) / Real.log 2 + C₂ / Real.log r⁻¹) *
      ‖x - y‖ * Real.log (‖x - y‖⁻¹) := by
  have hx_mem : x ∈ ball (0 : E) (1 / 4) := hx
  rw [mem_ball_zero_iff] at hx hy
  exact logLipschitz_of_dyadic_affine_approx_half hr0 hr1 hC₀ hC₂ hC₃ happrox hx_mem hxy_ne
    (by linarith [norm_sub_le x y])

/-- Global Log-Lipschitz estimate on `ball 0 (1 / 2)` with `Real.log (2 / ‖x - y‖)` (covering
all pairs `x ≠ y` in `ball 0 (1 / 2)`, including `1 / 2 ≤ ‖x - y‖ < 1`). -/
theorem logLipschitz_of_dyadic_affine_approx_two_div
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → ℝ} {r R₀ C₀ C₁ C₂ C₃ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hR₀ : 0 < R₀)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (happrox : ∀ x ∈ ball (0 : E) (1 / 2), ∃ (a : ℕ → ℝ) (b : ℕ → E),
      |a 0| ≤ C₁ ∧ ‖b 0‖ ≤ C₃ ∧ (∀ k : ℕ, ‖b (k + 1) - b k‖ ≤ C₂) ∧
      ∀ k : ℕ, ∀ z ∈ ball x (R₀ * r ^ k), |u z - (a k + ⟪b k, z - x⟫_ℝ)| ≤ C₀ * r ^ k)
    {x y : E} (hx : x ∈ ball (0 : E) (1 / 2)) (hy : y ∈ ball (0 : E) (1 / 2))
    (hxy_ne : x ≠ y) :
    |u x - u y| ≤ max (2 * (C₁ + C₀) / (R₀ * Real.log 2))
        ((2 * C₀ / (r * R₀) + C₃ + C₂ * max 0 (Real.log (R₀ / 2)) / Real.log r⁻¹) /
          Real.log 2 + C₂ / Real.log r⁻¹) *
      ‖x - y‖ * Real.log (2 / ‖x - y‖) := by
  have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.2 hxy_ne
  have hxy_lt1 : ‖x - y‖ < 1 := by rw [mem_ball_zero_iff] at hx hy; linarith [norm_sub_le x y]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < Real.log (2 / ‖x - y‖) :=
    Real.log_lt_log two_pos ((lt_div_iff₀ hxy_pos).2 (by linarith))
  have hln0 : 0 ≤ Real.log (2 / ‖x - y‖) := hlog2_pos.le.trans hlog2_lt.le
  rcases lt_or_ge ‖x - y‖ R₀ with hlt | hge
  · obtain ⟨a, b, _, hb0, hb_step, hax⟩ := happrox x hx
    have hraw := dist_affine_approx_raw hr0 hr1 hR₀ hC₀ hC₂ hxy_ne hlt hb0 hb_step hax
    have hlog_r_pos : 0 < Real.log r⁻¹ := Real.log_pos ((one_lt_inv₀ hr0).2 hr1)
    have hlog_split : Real.log (R₀ / ‖x - y‖) ≤
        max 0 (Real.log (R₀ / 2)) + Real.log (2 / ‖x - y‖) := by
      rw [show R₀ / ‖x - y‖ = (R₀ / 2) * (2 / ‖x - y‖) by ring,
        Real.log_mul (by positivity) (by positivity)]
      linarith [le_max_right (0 : ℝ) (Real.log (R₀ / 2))]
    have h1_le : 1 ≤ Real.log (2 / ‖x - y‖) / Real.log 2 := (one_le_div hlog2_pos).2 hlog2_lt.le
    have hA : 0 ≤ 2 * C₀ / (r * R₀) + C₃ + C₂ * max 0 (Real.log (R₀ / 2)) / Real.log r⁻¹ := by
      positivity
    have hsplit_div : C₂ * Real.log (R₀ / ‖x - y‖) / Real.log r⁻¹ ≤
        C₂ * max 0 (Real.log (R₀ / 2)) / Real.log r⁻¹ +
          C₂ / Real.log r⁻¹ * Real.log (2 / ‖x - y‖) := by
      have h1 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_split hC₂) hlog_r_pos.le
      linarith [show C₂ * (max 0 (Real.log (R₀ / 2)) + Real.log (2 / ‖x - y‖)) / Real.log r⁻¹ =
        C₂ * max 0 (Real.log (R₀ / 2)) / Real.log r⁻¹ +
          C₂ / Real.log r⁻¹ * Real.log (2 / ‖x - y‖) from by ring]
    have hcoef : 2 * C₀ / (r * R₀) + C₃ + C₂ * Real.log (R₀ / ‖x - y‖) / Real.log r⁻¹ ≤
        ((2 * C₀ / (r * R₀) + C₃ + C₂ * max 0 (Real.log (R₀ / 2)) / Real.log r⁻¹) /
            Real.log 2 +
          C₂ / Real.log r⁻¹) * Real.log (2 / ‖x - y‖) := by
      calc 2 * C₀ / (r * R₀) + C₃ + C₂ * Real.log (R₀ / ‖x - y‖) / Real.log r⁻¹
          ≤ (2 * C₀ / (r * R₀) + C₃ + C₂ * max 0 (Real.log (R₀ / 2)) / Real.log r⁻¹) * 1 +
              C₂ / Real.log r⁻¹ * Real.log (2 / ‖x - y‖) := by linarith
        _ ≤ (2 * C₀ / (r * R₀) + C₃ + C₂ * max 0 (Real.log (R₀ / 2)) / Real.log r⁻¹) *
                (Real.log (2 / ‖x - y‖) / Real.log 2) +
              C₂ / Real.log r⁻¹ * Real.log (2 / ‖x - y‖) := by gcongr
        _ = _ := by ring
    have hle_max := le_max_right (2 * (C₁ + C₀) / (R₀ * Real.log 2))
      ((2 * C₀ / (r * R₀) + C₃ + C₂ * max 0 (Real.log (R₀ / 2)) / Real.log r⁻¹) /
        Real.log 2 + C₂ / Real.log r⁻¹)
    calc |u x - u y| ≤ (2 * C₀ / (r * R₀) + C₃ +
          C₂ * Real.log (R₀ / ‖x - y‖) / Real.log r⁻¹) * ‖x - y‖ := hraw
      _ ≤ (((2 * C₀ / (r * R₀) + C₃ + C₂ * max 0 (Real.log (R₀ / 2)) / Real.log r⁻¹) /
            Real.log 2 + C₂ / Real.log r⁻¹) * Real.log (2 / ‖x - y‖)) * ‖x - y‖ := by gcongr
      _ ≤ _ := by
          have hmul := mul_le_mul_of_nonneg_right hle_max (mul_nonneg hxy_pos.le hln0)
          linarith
  · obtain ⟨ax, _, hax1, _, _, hax⟩ := happrox x hx
    obtain ⟨ay, _, hay1, _, _, hay⟩ := happrox y hy
    have hux : |u x - ax 0| ≤ C₀ := by
      simpa [sub_self, inner_zero_right, add_zero] using
        hax 0 x (mem_ball_self (by simpa using hR₀))
    have huy : |u y - ay 0| ≤ C₀ := by
      simpa [sub_self, inner_zero_right, add_zero] using
        hay 0 y (mem_ball_self (by simpa using hR₀))
    have h1 : |u x| ≤ C₁ + C₀ := by
      calc |u x| = |(u x - ax 0) + ax 0| := by ring_nf
        _ ≤ |u x - ax 0| + |ax 0| := abs_add_le _ _
        _ ≤ C₁ + C₀ := by linarith
    have h2 : |u y| ≤ C₁ + C₀ := by
      calc |u y| = |(u y - ay 0) + ay 0| := by ring_nf
        _ ≤ |u y - ay 0| + |ay 0| := abs_add_le _ _
        _ ≤ C₁ + C₀ := by linarith
    have hdiff : |u x - u y| ≤ 2 * (C₁ + C₀) := by
      calc |u x - u y| ≤ |u x| + |u y| := abs_sub _ _
        _ ≤ 2 * (C₁ + C₀) := by linarith
    have hprod_le : R₀ * Real.log 2 ≤ ‖x - y‖ * Real.log (2 / ‖x - y‖) :=
      mul_le_mul hge hlog2_lt.le hlog2_pos.le hxy_pos.le
    have hle_max := le_max_left (2 * (C₁ + C₀) / (R₀ * Real.log 2))
      ((2 * C₀ / (r * R₀) + C₃ + C₂ * max 0 (Real.log (R₀ / 2)) / Real.log r⁻¹) /
        Real.log 2 + C₂ / Real.log r⁻¹)
    calc |u x - u y| ≤ 2 * (C₁ + C₀) := hdiff
      _ = (2 * (C₁ + C₀) / (R₀ * Real.log 2)) * (R₀ * Real.log 2) := by field_simp
      _ ≤ (2 * (C₁ + C₀) / (R₀ * Real.log 2)) * (‖x - y‖ * Real.log (2 / ‖x - y‖)) := by gcongr
      _ ≤ _ := by
          have hmul := mul_le_mul_of_nonneg_right hle_max (mul_nonneg hxy_pos.le hln0)
          linarith

/-- Global Log-Lipschitz estimate on `ball 0 (1 / 2)` with `1 + Real.log (‖x - y‖⁻¹)`. -/
theorem logLipschitz_of_dyadic_affine_approx_one_add
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → ℝ} {r R₀ C₀ C₁ C₂ C₃ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hR₀ : 0 < R₀)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (happrox : ∀ x ∈ ball (0 : E) (1 / 2), ∃ (a : ℕ → ℝ) (b : ℕ → E),
      |a 0| ≤ C₁ ∧ ‖b 0‖ ≤ C₃ ∧ (∀ k : ℕ, ‖b (k + 1) - b k‖ ≤ C₂) ∧
      ∀ k : ℕ, ∀ z ∈ ball x (R₀ * r ^ k), |u z - (a k + ⟪b k, z - x⟫_ℝ)| ≤ C₀ * r ^ k)
    {x y : E} (hx : x ∈ ball (0 : E) (1 / 2)) (hy : y ∈ ball (0 : E) (1 / 2))
    (hxy_ne : x ≠ y) :
    |u x - u y| ≤ max (2 * (C₁ + C₀) / (R₀ * Real.log 2))
        ((2 * C₀ / (r * R₀) + C₃ + C₂ * max 0 (Real.log (R₀ / 2)) / Real.log r⁻¹) /
          Real.log 2 + C₂ / Real.log r⁻¹) *
      ‖x - y‖ * (1 + Real.log (‖x - y‖⁻¹)) := by
  have h := logLipschitz_of_dyadic_affine_approx_two_div hr0 hr1 hR₀ hC₀ hC₁ hC₂ hC₃
    happrox hx hy hxy_ne
  have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.2 hxy_ne
  have hlog2_le1 : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos zero_lt_two).trans_eq (by norm_num)
  have hlog_eq : Real.log (2 / ‖x - y‖) = Real.log 2 + Real.log (‖x - y‖⁻¹) := by
    rw [div_eq_mul_inv, Real.log_mul two_ne_zero (inv_ne_zero hxy_pos.ne')]
  have hC_nonneg : 0 ≤ max (2 * (C₁ + C₀) / (R₀ * Real.log 2))
      ((2 * C₀ / (r * R₀) + C₃ + C₂ * max 0 (Real.log (R₀ / 2)) / Real.log r⁻¹) /
        Real.log 2 + C₂ / Real.log r⁻¹) :=
    le_max_of_le_left (div_nonneg (mul_nonneg zero_le_two (add_nonneg hC₁ hC₀))
      (mul_nonneg hR₀.le (Real.log_pos one_lt_two).le))
  calc |u x - u y| ≤ _ * ‖x - y‖ * Real.log (2 / ‖x - y‖) := h
    _ = _ * ‖x - y‖ * (Real.log 2 + Real.log (‖x - y‖⁻¹)) := by rw [hlog_eq]
    _ ≤ _ * ‖x - y‖ * (1 + Real.log (‖x - y‖⁻¹)) := by gcongr

/-- **Erratum witness**: for every nontrivial real inner product space `E` and every constant
`C : ℝ`, the harmonic linear function `u x = ⟪v, x⟫_ℝ` (`‖v‖ = 1`) satisfies the exact dyadic
affine approximation hypothesis with `C₀ = 0`, `C₂ = 0` yet violates
`|u x - u y| ≤ C * ‖x - y‖ * Real.log (‖x - y‖⁻¹)` on `ball (0 : E) (1 / 2)`. -/
theorem not_logLipschitz_half_ball_literal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ v : E, ‖v‖ = 1 ∧
      (∀ x z : E, |(fun w ↦ ⟪v, w⟫_ℝ) z - ((fun w ↦ ⟪v, w⟫_ℝ) x + ⟪v, z - x⟫_ℝ)| ≤ 0) ∧
      ∀ C : ℝ, ∃ x ∈ ball (0 : E) (1 / 2), ∃ y ∈ ball (0 : E) (1 / 2),
        x ≠ y ∧
        C * ‖x - y‖ * Real.log (‖x - y‖⁻¹) <
          |(fun w ↦ ⟪v, w⟫_ℝ) x - (fun w ↦ ⟪v, w⟫_ℝ) y| := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  let v : E := (‖w‖)⁻¹ • w
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  refine ⟨v, hv_norm, fun x z ↦ by simp [inner_sub_right], fun C ↦ ?_⟩
  set K : ℝ := max C 1
  have hK : 1 ≤ K := le_max_right _ _
  have hCK : C ≤ K := le_max_left _ _
  let t : ℝ := (1 / 2 : ℝ) * Real.exp (-(1 / (2 * K)))
  have ht_pos : 0 < t := by positivity
  have hexp_gt1 : 1 < Real.exp (1 / (2 * K)) := Real.one_lt_exp_iff.2 (by positivity)
  have ht_lt : t < 1 / 2 := by
    dsimp [t]; rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]; linarith
  let x : E := t • v
  let y : E := (-t) • v
  have hx_mem : x ∈ ball (0 : E) (1 / 2) := by
    rw [mem_ball_zero_iff, norm_smul, hv_norm, mul_one, Real.norm_of_nonneg ht_pos.le]
    exact ht_lt
  have hy_mem : y ∈ ball (0 : E) (1 / 2) := by
    rw [mem_ball_zero_iff, norm_smul, hv_norm, mul_one, norm_neg, Real.norm_of_nonneg ht_pos.le]
    exact ht_lt
  have hxy_vec : x - y = (2 * t) • v := by
    dsimp [x, y]; rw [neg_smul, sub_neg_eq_add, ← add_smul, two_mul]
  have hxy_norm : ‖x - y‖ = 2 * t := by
    rw [hxy_vec, norm_smul, hv_norm, mul_one, Real.norm_of_nonneg (by positivity)]
  have hxy_ne : x ≠ y := fun heq ↦ by
    have h0 : ‖x - y‖ = 0 := by simp [heq]
    linarith [hxy_norm, ht_pos]
  have hu_diff : |(fun w ↦ ⟪v, w⟫_ℝ) x - (fun w ↦ ⟪v, w⟫_ℝ) y| = 2 * t := by
    change |⟪v, x⟫_ℝ - ⟪v, y⟫_ℝ| = 2 * t
    rw [← inner_sub_right, hxy_vec, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm,
      one_pow, mul_one, abs_of_pos (by positivity)]
  have hinv_eq : (2 * t)⁻¹ = Real.exp (1 / (2 * K)) := by
    dsimp [t]
    rw [show 2 * ((1 / 2 : ℝ) * Real.exp (-(1 / (2 * K)))) = Real.exp (-(1 / (2 * K))) by ring,
      ← Real.exp_neg, neg_neg]
  have hlog_eq : Real.log (‖x - y‖⁻¹) = 1 / (2 * K) := by rw [hxy_norm, hinv_eq, Real.log_exp]
  refine ⟨x, hx_mem, y, hy_mem, hxy_ne, ?_⟩
  rw [hlog_eq, hu_diff, hxy_norm]
  have hmul_le : C * (2 * t) * (1 / (2 * K)) ≤ K * (2 * t) * (1 / (2 * K)) := by gcongr
  have hK_eq : K * (2 * t) * (1 / (2 * K)) = t := by
    have hKne : K ≠ 0 := by linarith
    field_simp
  linarith

end LogLipschitz

end Papers.arxiv_2508_14736

end

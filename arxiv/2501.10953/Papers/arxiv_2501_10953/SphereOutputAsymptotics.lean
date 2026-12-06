/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, Aaron B. Wagner, "Channel
   Coding for Gaussian Channels With Mean and Variance Constraints", arXiv:2501.10953v2,
   https://arxiv.org/abs/2501.10953v2, DOI: https://doi.org/10.1109/tit.2025.3614670. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10953.SphereOutputDensity

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.UniformLargeOrder
import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Multi-Parameter Big-$O$ and Uniform Log-Density Bounds for $Q^{cc}$ and $Q^*$

This module formalizes Definition 5, Lemma 6 (`\label{Qccratiolemma}`, Appendix D), and
Lemma 7 (`\label{Logn_lemma}`, Appendix E) of `main.tex`
(`arXiv:2501.10953`), together with direct pointwise and uniform-on-`Icc` corollaries on the
typical output annulus `typicalOutputSet`:

1. **Multi-parameter big-$O$ notation (`Definition 5`)**: `IsMultiBigO` and `IsMultiBigO_def`.
2. **Lemma 6 (`\label{Qccratiolemma}`, Appendix D)**:
   `isMultiBigO_sup_abs_log_qccDensity_ratio`, `exists_abs_log_qccDensity_ratio_le`, and
   `exists_abs_log_qccDensity_ratio_le_on`.
3. **Lemma 7 (`\label{Logn_lemma}`, Appendix E)**:
   `isMultiBigO_sup_abs_log_qccDensity_div_qStar`, `exists_abs_log_qccDensity_div_qStar_le`, and
   `exists_abs_log_qccDensity_div_qStar_le_on`.

## Main declarations

In `namespace Papers.«arxiv-2501.10953»`:
* `IsMultiBigO`, `IsMultiBigO_def`.
* `exists_abs_log_qccDensity_ratio_le_on`, `exists_abs_log_qccDensity_ratio_le`,
  `isMultiBigO_sup_abs_log_qccDensity_ratio`.
* `exists_abs_log_qccDensity_div_qStar_le_on`, `exists_abs_log_qccDensity_div_qStar_le`,
  `isMultiBigO_sup_abs_log_qccDensity_div_qStar`.

## Source correspondence

In `namespace Papers.«arxiv-2501.10953»`:
* Definition 5: `IsMultiBigO`.
* Lemma 6 (`\label{Qccratiolemma}`, Appendix D): `isMultiBigO_sup_abs_log_qccDensity_ratio`,
  `exists_abs_log_qccDensity_ratio_le`.
* Lemma 7 (`\label{Logn_lemma}`, Appendix E): `isMultiBigO_sup_abs_log_qccDensity_div_qStar`,
  `exists_abs_log_qccDensity_div_qStar_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_10953

open InformationTheory

/-! ### Definition 5: multi-parameter big-$O$ notation -/

/-- **Multi-parameter and multi-variable big-$O$ notation**:
`f ε Δ n = O(g₀ ε Δ n, ..., g_{m-1} ε Δ n)` means there exist `ε₀ > 0`, `Δ₀ > 0`, `n₀ > 0`, and
positive constants `C₀, ..., C_{m-1}` such that `|f ε Δ n| ≤ ∑ i, C i * |g i ε Δ n|` whenever
`n ≥ n₀`, `|ε| ≤ ε₀`, and `|Δ| ≤ Δ₀`. -/
def IsMultiBigO {m : ℕ} (f : ℝ → ℝ → ℕ → ℝ) (g : Fin m → ℝ → ℝ → ℕ → ℝ) : Prop :=
  ∃ ε₀ > 0, ∃ Δ₀ > 0, ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ C : Fin m → ℝ, (∀ i, 0 < C i) ∧
    ∀ n ≥ n₀, ∀ ε Δ, |ε| ≤ ε₀ → |Δ| ≤ Δ₀ → |f ε Δ n| ≤ ∑ i, C i * |g i ε Δ n|

/-- Definitional unfolding of `IsMultiBigO`. -/
theorem IsMultiBigO_def {m : ℕ} (f : ℝ → ℝ → ℕ → ℝ) (g : Fin m → ℝ → ℝ → ℕ → ℝ) :
    IsMultiBigO f g ↔
      ∃ ε₀ > 0, ∃ Δ₀ > 0, ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ C : Fin m → ℝ, (∀ i, 0 < C i) ∧
        ∀ n ≥ n₀, ∀ ε Δ, |ε| ≤ ε₀ → |Δ| ≤ Δ₀ → |f ε Δ n| ≤ ∑ i, C i * |g i ε Δ n| :=
  Iff.rfl

/-! ### Shared Debye radial phase and Bessel helpers -/

private noncomputable def debyeRadialPsi (t : ℝ) : ℝ := √(1 + t) - Real.log (1 + √(1 + t))
private noncomputable def debyeRadialPsiDeriv (t : ℝ) : ℝ := (2 * (1 + √(1 + t)))⁻¹

private lemma hasDerivAt_debyeRadialPsi {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt debyeRadialPsi (debyeRadialPsiDeriv t) t := by
  have h1t : 0 < 1 + t := by linarith
  set r : ℝ := √(1 + t)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1t
  have h1r_pos : 0 < 1 + r := by positivity
  have hr_deriv := (((hasDerivAt_id t).const_add (1 : ℝ)).sqrt h1t.ne').congr_deriv (by
    change 1 * (2 * r)⁻¹ = 1 / (2 * r); ring)
  refine (hr_deriv.sub ((hr_deriv.const_add 1).log h1r_pos.ne')).congr_deriv ?_
  dsimp only [debyeRadialPsiDeriv]
  change 1 / (2 * r) - 1 / (2 * r) / (1 + r) = (2 * (1 + r))⁻¹
  field_simp [hr_pos.ne', h1r_pos.ne']; ring

private lemma hasDerivAt_debyeRadialPsiDeriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt debyeRadialPsiDeriv (-(4 * √(1 + t) * (1 + √(1 + t)) ^ 2)⁻¹) t := by
  have h1t : 0 < 1 + t := by linarith
  set r : ℝ := √(1 + t)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1t
  have h1r_pos : 0 < 1 + r := by positivity
  have hden := (((((hasDerivAt_id t).const_add (1 : ℝ)).sqrt h1t.ne').const_add 1).const_mul
    (2 : ℝ)).congr_deriv (by
      change 2 * (1 * (2 * r)⁻¹) = 1 / r; field_simp [hr_pos.ne'])
  have hden_pos : 0 < 2 * (1 + r) := by positivity
  refine (hden.inv hden_pos.ne').congr_deriv ?_
  change -(1 / r) / (2 * (1 + r)) ^ 2 = -(4 * r * (1 + r) ^ 2)⁻¹
  field_simp [hr_pos.ne', h1r_pos.ne']; ring

private lemma abs_debyeRadialPsiDeriv_le {t : ℝ} (ht : 0 ≤ t) :
    |debyeRadialPsiDeriv t| ≤ 1 / 4 := by
  have hr : 1 ≤ √(1 + t) := Real.one_le_sqrt.mpr (by linarith)
  rw [debyeRadialPsiDeriv, abs_inv, abs_of_pos (by linarith), one_div]
  exact inv_anti₀ (by norm_num) (by linarith)

private lemma abs_debyeRadialPsi_sub_le {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    |debyeRadialPsi u - debyeRadialPsi a| ≤ (1 / 4) * |u - a| := by
  have h : |debyeRadialPsi u - debyeRadialPsi a| ≤ (4 : ℝ)⁻¹ * |u - a| := by
    simpa [Real.norm_eq_abs] using (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hasDerivAt_debyeRadialPsi hs).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [Real.norm_eq_abs]; simpa only [one_div] using abs_debyeRadialPsiDeriv_le hs)
      ha hu
  simpa only [one_div] using h

private lemma abs_debyeRadialPsiDeriv_sub_le {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    |debyeRadialPsiDeriv u - debyeRadialPsiDeriv a| ≤ (1 / 16) * |u - a| := by
  have hbound : ∀ s ∈ Ici (0 : ℝ),
      ‖-(4 * √(1 + s) * (1 + √(1 + s)) ^ 2)⁻¹‖ ≤ (1 / 16 : ℝ) := fun s hs ↦ by
    have hr : 1 ≤ √(1 + s) := Real.one_le_sqrt.mpr (by linarith [mem_Ici.mp hs])
    have hden : 16 ≤ 4 * √(1 + s) * (1 + √(1 + s)) ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos (by positivity), one_div]
    exact inv_anti₀ (by norm_num) hden
  have h : |debyeRadialPsiDeriv u - debyeRadialPsiDeriv a| ≤ (16 : ℝ)⁻¹ * |u - a| := by
    simpa [Real.norm_eq_abs] using (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hasDerivAt_debyeRadialPsiDeriv hs).hasDerivWithinAt) hbound ha hu
  simpa only [one_div] using h

private lemma abs_debyeRadialPsi_taylor_le {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    |debyeRadialPsi u - debyeRadialPsi a - debyeRadialPsiDeriv a * (u - a)| ≤
      (1 / 16) * (u - a) ^ 2 := by
  let lo := min a u; let hi := max a u
  have hlo : 0 ≤ lo := le_min ha hu
  let h : ℝ → ℝ := fun s ↦ debyeRadialPsi s - debyeRadialPsi a - debyeRadialPsiDeriv a * (s - a)
  let h' : ℝ → ℝ := fun s ↦ debyeRadialPsiDeriv s - debyeRadialPsiDeriv a
  have hderiv : ∀ s ∈ Icc lo hi, HasDerivWithinAt h (h' s) (Icc lo hi) s := fun s hs ↦
    ((hasDerivAt_debyeRadialPsi (hlo.trans hs.1)).sub_const _ |>.sub (by
      simpa using ((hasDerivAt_id' s).sub_const a).const_mul (debyeRadialPsiDeriv a)))
    |>.hasDerivWithinAt
  have hbound : ∀ s ∈ Icc lo hi, ‖h' s‖ ≤ (1 / 16 : ℝ) * |u - a| := fun s hs ↦ by
    have hdist : |s - a| ≤ |u - a| := by
      rw [abs_le]
      rcases le_total a u with hau | hua
      · have h1 : a ≤ s := by simpa [lo, min_eq_left hau] using hs.1
        have h2 : s ≤ u := by simpa [hi, max_eq_right hau] using hs.2
        rw [abs_of_nonneg (sub_nonneg.mpr hau)]; exact ⟨by linarith, by linarith⟩
      · have h1 : u ≤ s := by simpa [lo, min_eq_right hua] using hs.1
        have h2 : s ≤ a := by simpa [hi, max_eq_left hua] using hs.2
        rw [abs_of_nonpos (sub_nonpos.mpr hua)]; exact ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs]
    exact (abs_debyeRadialPsiDeriv_sub_le ha (hlo.trans hs.1)).trans
      (mul_le_mul_of_nonneg_left hdist (by norm_num))
  have hmv := (convex_Icc lo hi).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  have hha : h a = 0 := by dsimp [h]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hha, sub_zero] at hmv
  calc |debyeRadialPsi u - debyeRadialPsi a - debyeRadialPsiDeriv a * (u - a)|
      ≤ (1 / 16) * |u - a| * |u - a| := hmv
    _ = (1 / 16) * (u - a) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

private lemma besselIDebyeEta_eq_debyeRadialPsi_add_log {z : ℝ} (hz : 0 < z) :
    Real.besselIDebyeEta z = debyeRadialPsi (z ^ 2) + Real.log z := by
  rw [Real.besselIDebyeEta_def, Real.log_div hz.ne' (by positivity), debyeRadialPsi]; ring

private noncomputable def debyeResBound (b N : ℝ) : ℝ :=
  5 / 8 * (2 * √((2 * b) * (3 * (b + N) / 2)) / N) ^ 2 +
    √(1 + (2 * √((2 * b) * (3 * (b + N) / 2)) / N) ^ 2) +
    Real.log (1 + √(1 + (2 * √((2 * b) * (3 * (b + N) / 2)) / N) ^ 2))

private lemma debyeResBound_nonneg (b N : ℝ) : 0 ≤ debyeResBound b N := by
  have hlog : 0 ≤ Real.log (1 + √(1 + (2 * √((2 * b) * (3 * (b + N) / 2)) / N) ^ 2)) :=
    Real.log_nonneg (by
      linarith [Real.sqrt_nonneg (1 + (2 * √((2 * b) * (3 * (b + N) / 2)) / N) ^ 2)])
  dsimp only [debyeResBound]
  positivity

private lemma abs_nu_debyeRadialPsi_sub_le {n : ℕ} (hn : 6 ≤ n) {b N s r : ℝ}
    (hb : 0 < b) (hN : 0 < N) (hs : 0 ≤ s) (hs_le : s ≤ 2 * b)
    (hr : 0 ≤ r) (hr_le : r ≤ 3 * (b + N) / 2) :
    |((n : ℝ) / 2 - 1) * debyeRadialPsi (((n : ℝ) / ((n : ℝ) - 2) * (2 * √(s * r) / N)) ^ 2) -
        (n : ℝ) / 2 * debyeRadialPsi (4 * s * r / N ^ 2)| ≤ debyeResBound b N := by
  let b₀ : ℝ := 2 * √((2 * b) * (3 * (b + N) / 2)) / N
  let z₀ : ℝ := 2 * √(s * r) / N
  let z : ℝ := (n : ℝ) / ((n : ℝ) - 2) * z₀
  let ν : ℝ := (n : ℝ) / 2 - 1
  have hn_real : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2_pos : 0 < (n : ℝ) - 2 := by linarith
  have hν_pos : 0 < ν := by dsimp [ν]; linarith
  have hz₀_nn : 0 ≤ z₀ := by dsimp [z₀]; positivity
  have hz₀_sq : z₀ ^ 2 = 4 * s * r / N ^ 2 := by
    dsimp [z₀]; rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hs hr)]; ring
  have hz₀_le : z₀ ≤ b₀ := by
    dsimp [z₀, b₀]
    have h1 : s * r ≤ (2 * b) * (3 * (b + N) / 2) := mul_le_mul hs_le hr_le hr (by positivity)
    have h2 := Real.sqrt_le_sqrt h1
    gcongr
  have hsplit : ν * debyeRadialPsi (z ^ 2) - (n : ℝ) / 2 * debyeRadialPsi (z₀ ^ 2) =
      ν * (debyeRadialPsi (z ^ 2) - debyeRadialPsi (z₀ ^ 2)) - debyeRadialPsi (z₀ ^ 2) := by
    dsimp [ν]; ring
  have hz_diff : |z ^ 2 - z₀ ^ 2| = 4 * ((n : ℝ) - 1) / ((n : ℝ) - 2) ^ 2 * z₀ ^ 2 := by
    have heq : z ^ 2 - z₀ ^ 2 = 4 * ((n : ℝ) - 1) / ((n : ℝ) - 2) ^ 2 * z₀ ^ 2 := by
      dsimp [z]; field_simp [hn2_pos.ne']; ring
    have hn1_nn : 0 ≤ (n : ℝ) - 1 := by linarith
    rw [heq, abs_of_nonneg (by positivity)]
  have hpsi_diff : ν * |debyeRadialPsi (z ^ 2) - debyeRadialPsi (z₀ ^ 2)| ≤ 5 / 8 * b₀ ^ 2 := by
    have hratio : ((n : ℝ) - 1) / ((n : ℝ) - 2) ≤ 5 / 4 := by
      rw [div_le_div_iff₀ hn2_pos (by norm_num)]; linarith
    have hν_eq : ν * (4 * ((n : ℝ) - 1) / ((n : ℝ) - 2) ^ 2) =
        2 * (((n : ℝ) - 1) / ((n : ℝ) - 2)) := by
      dsimp [ν]; field_simp [hn2_pos.ne']; ring
    have hz_sq_le : z₀ ^ 2 ≤ b₀ ^ 2 := pow_le_pow_left₀ hz₀_nn hz₀_le 2
    calc ν * |debyeRadialPsi (z ^ 2) - debyeRadialPsi (z₀ ^ 2)|
        ≤ ν * ((1 / 4) * |z ^ 2 - z₀ ^ 2|) :=
          mul_le_mul_of_nonneg_left (abs_debyeRadialPsi_sub_le (sq_nonneg z₀) (sq_nonneg z))
            hν_pos.le
      _ = (1 / 4) * (2 * (((n : ℝ) - 1) / ((n : ℝ) - 2))) * z₀ ^ 2 := by
          rw [hz_diff, ← hν_eq]; ring
      _ ≤ (1 / 4) * (2 * (5 / 4)) * b₀ ^ 2 := by gcongr
      _ = 5 / 8 * b₀ ^ 2 := by ring
  have hpsi0 : |debyeRadialPsi (z₀ ^ 2)| ≤ √(1 + b₀ ^ 2) + Real.log (1 + √(1 + b₀ ^ 2)) := by
    have hsqrt_le : √(1 + z₀ ^ 2) ≤ √(1 + b₀ ^ 2) :=
      Real.sqrt_le_sqrt (by have := pow_le_pow_left₀ hz₀_nn hz₀_le 2; linarith)
    have hlog_nn : 0 ≤ Real.log (1 + √(1 + z₀ ^ 2)) :=
      Real.log_nonneg (by linarith [Real.sqrt_nonneg (1 + z₀ ^ 2)])
    have hlog_le : Real.log (1 + √(1 + z₀ ^ 2)) ≤ Real.log (1 + √(1 + b₀ ^ 2)) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [debyeRadialPsi]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hlog_nn]; linarith
  rw [← hz₀_sq]
  change |ν * debyeRadialPsi (z ^ 2) - (n : ℝ) / 2 * debyeRadialPsi (z₀ ^ 2)| ≤ debyeResBound b N
  rw [hsplit]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos hν_pos]
  change ν * |debyeRadialPsi (z ^ 2) - debyeRadialPsi (z₀ ^ 2)| + |debyeRadialPsi (z₀ ^ 2)| ≤
    5 / 8 * b₀ ^ 2 + √(1 + b₀ ^ 2) + Real.log (1 + √(1 + b₀ ^ 2))
  linarith

private lemma debyeRadialPsi_at_eq {Γ N : ℝ} (hΓ : 0 < Γ) (hN : 0 < N) :
    debyeRadialPsi (4 * Γ * (Γ + N) / N ^ 2) =
      1 + 2 * Γ / N - Real.log (2 * (Γ + N) / N) ∧
    debyeRadialPsiDeriv (4 * Γ * (Γ + N) / N ^ 2) = N / (4 * (Γ + N)) := by
  have hsq : 1 + 4 * Γ * (Γ + N) / N ^ 2 = ((2 * Γ + N) / N) ^ 2 := by field_simp [hN.ne']; ring
  have hsqrt : √(1 + 4 * Γ * (Γ + N) / N ^ 2) = (2 * Γ + N) / N := by
    rw [hsq, Real.sqrt_sq (by positivity)]
  have h1r : 1 + (2 * Γ + N) / N = 2 * (Γ + N) / N := by field_simp [hN.ne']; ring
  refine ⟨?_, ?_⟩
  · rw [debyeRadialPsi, hsqrt, h1r]; field_simp [hN.ne']; ring
  · rw [debyeRadialPsiDeriv, hsqrt, h1r]; field_simp [hN.ne', (add_pos hΓ hN).ne']; ring

private lemma besselI_log_error_on {a b N : ℝ} (ha : 0 < a) (hab : a ≤ b) (hN : 0 < N) :
    ∃ C_bes > 0, ∀ n : ℕ, 6 ≤ n → ∀ s ∈ Set.Icc (a / 2) (2 * b),
      ∀ r ∈ Set.Icc ((a + N) / 2) (3 * (b + N) / 2),
      |Real.log (Real.besselI ((n : ℝ) / 2 - 1) (√((n : ℝ) * s) * √((n : ℝ) * r) / N)) -
        ((n : ℝ) / 2 - 1) * Real.besselIDebyeEta
          ((n : ℝ) / ((n : ℝ) - 2) * (2 * √(s * r) / N))| ≤
        C_bes * Real.log (n : ℝ) := by
  let z_lo : ℝ := 2 * √((a / 2) * ((a + N) / 2)) / N
  let z_hi : ℝ := 3 * √((2 * b) * (3 * (b + N) / 2)) / N
  have hz_lo_pos : 0 < z_lo := by positivity
  have hz_lo_le : z_lo ≤ z_hi := by
    dsimp [z_lo, z_hi]
    have hprod : (a / 2) * ((a + N) / 2) ≤ (2 * b) * (3 * (b + N) / 2) := by gcongr <;> linarith
    have hsqrt := Real.sqrt_le_sqrt hprod
    have h1 : 2 * √((a / 2) * ((a + N) / 2)) ≤ 3 * √((2 * b) * (3 * (b + N) / 2)) := by
      linarith [Real.sqrt_nonneg ((a / 2) * ((a + N) / 2))]
    exact div_le_div_of_nonneg_right h1 hN.le
  obtain ⟨C, hC_pos, hbd⟩ := Real.exists_abs_log_besselI_mul_sub_le hz_lo_pos hz_lo_le
  refine ⟨C, hC_pos, fun n hn s hs r hr ↦ ?_⟩
  have hn_real : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hν_ge : (2 : ℝ) ≤ (n : ℝ) / 2 - 1 := by linarith
  have hn2_pos : 0 < (n : ℝ) - 2 := by linarith
  have hs_pos : 0 < s := by linarith [hs.1]
  have hr_pos : 0 < r := by linarith [hr.1]
  let ν : ℝ := (n : ℝ) / 2 - 1
  let z : ℝ := (n : ℝ) / ((n : ℝ) - 2) * (2 * √(s * r) / N)
  have hratio_ge : 1 ≤ (n : ℝ) / ((n : ℝ) - 2) := (one_le_div hn2_pos).mpr (by linarith)
  have hratio_le : (n : ℝ) / ((n : ℝ) - 2) ≤ 3 / 2 := by
    rw [div_le_div_iff₀ hn2_pos (by norm_num)]; linarith
  have hz_mem : z ∈ Set.Icc z_lo z_hi := by
    dsimp [z, z_lo, z_hi]
    constructor
    · have h1 : (a / 2) * ((a + N) / 2) ≤ s * r :=
        mul_le_mul hs.1 hr.1 (by linarith [ha, hN]) hs_pos.le
      have h2 := Real.sqrt_le_sqrt h1
      calc 2 * √((a / 2) * ((a + N) / 2)) / N ≤ 2 * √(s * r) / N := by gcongr
        _ = 1 * (2 * √(s * r) / N) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hratio_ge (by positivity)
    · have h1 : s * r ≤ (2 * b) * (3 * (b + N) / 2) :=
        mul_le_mul hs.2 hr.2 hr_pos.le (by linarith [ha, hab])
      have h2 := Real.sqrt_le_sqrt h1
      calc (n : ℝ) / ((n : ℝ) - 2) * (2 * √(s * r) / N)
          ≤ (3 / 2) * (2 * √((2 * b) * (3 * (b + N) / 2)) / N) := by gcongr
        _ = 3 * √((2 * b) * (3 * (b + N) / 2)) / N := by ring
  have harg : √((n : ℝ) * s) * √((n : ℝ) * r) / N = ν * z := by
    have hmul : √((n : ℝ) * s) * √((n : ℝ) * r) = (n : ℝ) * √(s * r) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      calc _ = (√(n : ℝ) * √(n : ℝ)) * (√s * √r) := by ring
        _ = (n : ℝ) * √(s * r) := by
            rw [Real.mul_self_sqrt (by positivity), ← Real.sqrt_mul hs_pos.le]
    rw [hmul]; dsimp [ν, z]; field_simp [hn2_pos.ne', hN.ne']
  have hlog_nu : Real.log ν ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by dsimp [ν]; linarith) (by dsimp [ν]; linarith)
  rw [harg]
  exact (hbd ν hν_ge z hz_mem).trans (mul_le_mul_of_nonneg_left hlog_nu hC_pos.le)

private lemma typicalOutputSet_nonempty {n : ℕ} (hn : 1 ≤ n) {Γ N Δ : ℝ}
    (hGN : 0 ≤ Γ + N) (hΔ : 0 ≤ Δ) : (typicalOutputSet n Γ N Δ).Nonempty := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let y₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (√((n : ℝ) * (Γ + N)))
  refine ⟨y₀, ?_⟩
  rw [mem_typicalOutputSet_iff]
  have hy₀ : ‖y₀‖ ^ 2 / (n : ℝ) = Γ + N := by
    dsimp [y₀]
    rw [PiLp.norm_single, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (mul_nonneg hn_pos.le hGN), mul_div_cancel_left₀ _ hn_pos.ne']
  rw [hy₀]; exact ⟨by linarith, by linarith⟩

private lemma typicalOutputSet_delta_bounds {a b N : ℝ} (ha : 0 < a) (hab : a ≤ b) (hN : 0 < N)
    {Γ : ℝ} (hΓ : Γ ∈ Set.Icc a b) {n : ℕ} (hn : 1 ≤ n) {Δ : ℝ} (hΔ : Δ ≤ (a + N) / 2)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ typicalOutputSet n Γ N Δ) :
    let δ : ℝ := ‖y‖ ^ 2 / (n : ℝ) - (Γ + N)
    |δ| ≤ Δ ∧ Γ + N + δ ∈ Set.Icc ((a + N) / 2) (3 * (b + N) / 2) ∧
      ‖y‖ = √((n : ℝ) * (Γ + N + δ)) ∧ y ≠ 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hy_mem := mem_typicalOutputSet_iff.mp hy
  let δ : ℝ := ‖y‖ ^ 2 / (n : ℝ) - (Γ + N)
  have hδ_abs : |δ| ≤ Δ := abs_le.mpr ⟨by dsimp [δ]; linarith [hy_mem.1], by
    dsimp [δ]; linarith [hy_mem.2]⟩
  have hδ_mem : Γ + N + δ ∈ Set.Icc ((a + N) / 2) (3 * (b + N) / 2) := by
    have h1 := abs_le.mp hδ_abs; exact ⟨by linarith [hΓ.1, hΔ], by linarith [hΓ.2, hΔ]⟩
  have hnorm_sq : ‖y‖ ^ 2 = (n : ℝ) * (Γ + N + δ) := by
    dsimp [δ]; field_simp [hn_pos.ne']; ring
  have hnorm : ‖y‖ = √((n : ℝ) * (Γ + N + δ)) := by
    rw [← Real.sqrt_sq (norm_nonneg y), hnorm_sq]
  have hy_ne : y ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_sq; nlinarith [hδ_mem.1]
  exact ⟨hδ_abs, hδ_mem, hnorm, hy_ne⟩

/-! ### Lemma 6 (`\label{Qccratiolemma}`, Appendix D) -/

private lemma log_qccDensity_ratio_eq {n : ℕ} (hn : 1 ≤ n) {Γ ε N : ℝ}
    (hΓ : 0 < Γ) (hΓ' : 0 < Γ + ε) (hN : 0 < N) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    Real.log (qccDensity n (√((n : ℝ) * (Γ + ε))) N y / qccDensity n (√((n : ℝ) * Γ)) N y) =
      -(n : ℝ) * ε / (2 * N) + ((n : ℝ) / 2 - 1) * Real.log (√(Γ / (Γ + ε))) +
        Real.log (Real.besselI ((n : ℝ) / 2 - 1) (√((n : ℝ) * (Γ + ε)) * ‖y‖ / N)) -
        Real.log (Real.besselI ((n : ℝ) / 2 - 1) (√((n : ℝ) * Γ) * ‖y‖ / N)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hR : 0 < √((n : ℝ) * Γ) := Real.sqrt_pos.mpr (mul_pos hn_pos hΓ)
  have hR' : 0 < √((n : ℝ) * (Γ + ε)) := Real.sqrt_pos.mpr (mul_pos hn_pos hΓ')
  let ν : ℝ := (n : ℝ) / 2 - 1
  have hν : -1 < ν := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [ν]; linarith
  have hI : 0 < Real.besselI ν (√((n : ℝ) * Γ) * ‖y‖ / N) :=
    Real.besselI_pos hν (div_pos (mul_pos hR (norm_pos_iff.mpr hy)) hN)
  have hI' : 0 < Real.besselI ν (√((n : ℝ) * (Γ + ε)) * ‖y‖ / N) :=
    Real.besselI_pos hν (div_pos (mul_pos hR' (norm_pos_iff.mpr hy)) hN)
  have hpow_div :
      (N / (√((n : ℝ) * (Γ + ε)) * ‖y‖)) ^ ν / (N / (√((n : ℝ) * Γ) * ‖y‖)) ^ ν =
        (√(Γ / (Γ + ε))) ^ ν := by
    rw [← Real.div_rpow (by positivity) (by positivity)]
    congr 1
    rw [Real.sqrt_div hΓ.le, Real.sqrt_mul hn_pos.le, Real.sqrt_mul hn_pos.le]
    have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hny : ‖y‖ ≠ 0 := (norm_pos_iff.mpr hy).ne'
    have hsG : √Γ ≠ 0 := (Real.sqrt_pos.mpr hΓ).ne'
    have hsG' : √(Γ + ε) ≠ 0 := (Real.sqrt_pos.mpr hΓ').ne'
    field_simp [hN.ne', hs, hny, hsG, hsG']
  have hexp_div :
      Real.exp (-((√((n : ℝ) * (Γ + ε))) ^ 2 + ‖y‖ ^ 2) / (2 * N)) /
        Real.exp (-((√((n : ℝ) * Γ)) ^ 2 + ‖y‖ ^ 2) / (2 * N)) =
        Real.exp (-(n : ℝ) * ε / (2 * N)) := by
    rw [Real.sq_sqrt (mul_nonneg hn_pos.le hΓ'.le), Real.sq_sqrt (mul_nonneg hn_pos.le hΓ.le),
      ← Real.exp_sub]; congr 1; ring
  have hpref_ne : Real.Gamma ((n : ℝ) / 2) / (2 * (Real.pi * N) ^ ((n : ℝ) / 2)) ≠ 0 := by
    have : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity); positivity
  let E₁ := Real.exp (-((√((n : ℝ) * (Γ + ε))) ^ 2 + ‖y‖ ^ 2) / (2 * N))
  let E₀ := Real.exp (-((√((n : ℝ) * Γ)) ^ 2 + ‖y‖ ^ 2) / (2 * N))
  let P₁ := (N / (√((n : ℝ) * (Γ + ε)) * ‖y‖)) ^ ν
  let P₀ := (N / (√((n : ℝ) * Γ) * ‖y‖)) ^ ν
  let I₁ := Real.besselI ν (√((n : ℝ) * (Γ + ε)) * ‖y‖ / N)
  let I₀ := Real.besselI ν (√((n : ℝ) * Γ) * ‖y‖ / N)
  let C₀ := Real.Gamma ((n : ℝ) / 2) / (2 * (Real.pi * N) ^ ((n : ℝ) / 2))
  have hratio : qccDensity n (√((n : ℝ) * (Γ + ε))) N y / qccDensity n (√((n : ℝ) * Γ)) N y =
      Real.exp (-(n : ℝ) * ε / (2 * N)) * (√(Γ / (Γ + ε))) ^ ν * (I₁ / I₀) := by
    rw [qccDensity_eq_besselI hn hR' hN hy, qccDensity_eq_besselI hn hR hN hy]
    change (C₀ * E₁ * P₁ * I₁) / (C₀ * E₀ * P₀ * I₀) = _
    calc (C₀ * E₁ * P₁ * I₁) / (C₀ * E₀ * P₀ * I₀)
        = (C₀ * (E₁ * P₁ * I₁)) / (C₀ * (E₀ * P₀ * I₀)) := by ring
      _ = (E₁ * P₁ * I₁) / (E₀ * P₀ * I₀) := mul_div_mul_left _ _ hpref_ne
      _ = (E₁ / E₀) * (P₁ / P₀) * (I₁ / I₀) := by ring
      _ = _ := by rw [hexp_div, hpow_div]
  rw [hratio, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_rpow (by positivity), Real.log_div hI'.ne' hI.ne']
  change -(n : ℝ) * ε / (2 * N) + ν * Real.log √(Γ / (Γ + ε)) +
      (Real.log I₁ - Real.log I₀) = _
  ring

private lemma ratio_taylor_bound {b N Γ ε Δ δ : ℝ} (hb : Γ ≤ b) (hΓ : 0 < Γ) (hΓ' : 0 < Γ + ε)
    (hN : 0 < N) (hr : 0 < Γ + N + δ) (hr_le : Γ + N + δ ≤ 3 * (b + N) / 2)
    (hδ : |δ| ≤ Δ) {n : ℕ} (hn_pos : 0 < n) :
    |(n : ℝ) / 2 * (debyeRadialPsi (4 * (Γ + ε) * (Γ + N + δ) / N ^ 2) -
          debyeRadialPsi (4 * Γ * (Γ + N + δ) / N ^ 2)) - (n : ℝ) * ε / (2 * N)| ≤
      ((3 * (b + N) / N ^ 2) ^ 2 / 8) * ((n : ℝ) * ε ^ 2) +
        (1 / (4 * N ^ 2) * (3 * (b + N) / N ^ 2) * b + 1 / (2 * N ^ 2)) *
          ((n : ℝ) * |ε| * Δ) := by
  have hb0 : 0 < b := hΓ.trans_le hb
  let t : ℝ → ℝ := fun s ↦ 4 * s * (Γ + N + δ) / N ^ 2
  let t₀ : ℝ := 4 * Γ * (Γ + N) / N ^ 2
  have ht_nn : 0 ≤ t Γ := by dsimp [t]; positivity
  have ht₀_nn : 0 ≤ t₀ := by positivity
  have ht'_nn : 0 ≤ t (Γ + ε) := by dsimp [t]; positivity
  have hdiff_t : t (Γ + ε) - t Γ = 4 * ε * (Γ + N + δ) / N ^ 2 := by dsimp [t]; ring
  have hdiff_t_bd : |t (Γ + ε) - t Γ| ≤ 6 * (b + N) / N ^ 2 * |ε| := by
    rw [hdiff_t, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos hr, abs_of_pos (sq_pos_of_pos hN)]
    calc _ ≤ 4 * |ε| * (3 * (b + N) / 2) / N ^ 2 := by gcongr
      _ = 6 * (b + N) / N ^ 2 * |ε| := by ring
  have ht_shift_bd : |t Γ - t₀| ≤ 4 * b / N ^ 2 * Δ := by
    rw [show t Γ - t₀ = 4 * Γ * δ / N ^ 2 by dsimp [t, t₀]; ring,
      abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos hΓ, abs_of_pos (sq_pos_of_pos hN)]
    calc _ ≤ 4 * b * Δ / N ^ 2 := by gcongr
      _ = 4 * b / N ^ 2 * Δ := by ring
  have h1_quad : |debyeRadialPsi (t (Γ + ε)) - debyeRadialPsi (t Γ) -
      debyeRadialPsiDeriv (t Γ) * (t (Γ + ε) - t Γ)| ≤
      (3 * (b + N) / N ^ 2) ^ 2 / 4 * ε ^ 2 := by
    have hsq : (t (Γ + ε) - t Γ) ^ 2 ≤ (6 * (b + N) / N ^ 2 * |ε|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff_t_bd 2
    calc _ ≤ (1 / 16 : ℝ) * (t (Γ + ε) - t Γ) ^ 2 := abs_debyeRadialPsi_taylor_le ht_nn ht'_nn
      _ ≤ (1 / 16) * (6 * (b + N) / N ^ 2 * |ε|) ^ 2 := by gcongr
      _ = (3 * (b + N) / N ^ 2) ^ 2 / 4 * ε ^ 2 := by rw [mul_pow, sq_abs]; ring
  have hlin_eq : debyeRadialPsiDeriv t₀ * (4 * ε * (Γ + N) / N ^ 2) = ε / N := by
    rw [(debyeRadialPsi_at_eq hΓ hN).2]; field_simp [(add_pos hΓ hN).ne', hN.ne']
  have hdecomp : debyeRadialPsiDeriv (t Γ) * (t (Γ + ε) - t Γ) - ε / N =
      (debyeRadialPsiDeriv (t Γ) - debyeRadialPsiDeriv t₀) * (t (Γ + ε) - t Γ) +
        debyeRadialPsiDeriv t₀ * (4 * ε * δ / N ^ 2) := by
    rw [← hlin_eq, hdiff_t]; ring
  have hA : |(debyeRadialPsiDeriv (t Γ) - debyeRadialPsiDeriv t₀) * (t (Γ + ε) - t Γ)| ≤
      1 / (4 * N ^ 2) * (6 * (b + N) / N ^ 2) * b * (|ε| * Δ) := by
    rw [abs_mul]
    calc _ ≤ ((1 / 16) * |t Γ - t₀|) * (6 * (b + N) / N ^ 2 * |ε|) :=
          mul_le_mul (abs_debyeRadialPsiDeriv_sub_le ht₀_nn ht_nn) hdiff_t_bd
            (abs_nonneg _) (by positivity)
      _ ≤ ((1 / 16) * (4 * b / N ^ 2 * Δ)) * (6 * (b + N) / N ^ 2 * |ε|) := by gcongr
      _ = 1 / (4 * N ^ 2) * (6 * (b + N) / N ^ 2) * b * (|ε| * Δ) := by ring
  have hB : |debyeRadialPsiDeriv t₀ * (4 * ε * δ / N ^ 2)| ≤ 1 / N ^ 2 * (|ε| * Δ) := by
    rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (sq_pos_of_pos hN)]
    calc |debyeRadialPsiDeriv t₀| * (4 * |ε| * |δ| / N ^ 2)
        ≤ (1 / 4) * (4 * |ε| * Δ / N ^ 2) := by gcongr; exact abs_debyeRadialPsiDeriv_le ht₀_nn
      _ = 1 / N ^ 2 * (|ε| * Δ) := by ring
  have hpsi_eps : |debyeRadialPsi (t (Γ + ε)) - debyeRadialPsi (t Γ) - ε / N| ≤
      (3 * (b + N) / N ^ 2) ^ 2 / 4 * ε ^ 2 +
        (1 / (4 * N ^ 2) * (6 * (b + N) / N ^ 2) * b + 1 / N ^ 2) * (|ε| * Δ) := by
    have hsplit : debyeRadialPsi (t (Γ + ε)) - debyeRadialPsi (t Γ) - ε / N =
        (debyeRadialPsi (t (Γ + ε)) - debyeRadialPsi (t Γ) -
          debyeRadialPsiDeriv (t Γ) * (t (Γ + ε) - t Γ)) +
          (debyeRadialPsiDeriv (t Γ) * (t (Γ + ε) - t Γ) - ε / N) := by ring
    rw [hsplit, hdecomp]
    linarith [abs_add_le (debyeRadialPsi (t (Γ + ε)) - debyeRadialPsi (t Γ) -
        debyeRadialPsiDeriv (t Γ) * (t (Γ + ε) - t Γ))
      ((debyeRadialPsiDeriv (t Γ) - debyeRadialPsiDeriv t₀) * (t (Γ + ε) - t Γ) +
        debyeRadialPsiDeriv t₀ * (4 * ε * δ / N ^ 2)),
      abs_add_le ((debyeRadialPsiDeriv (t Γ) - debyeRadialPsiDeriv t₀) * (t (Γ + ε) - t Γ))
        (debyeRadialPsiDeriv t₀ * (4 * ε * δ / N ^ 2))]
  have hmul_n : (n : ℝ) / 2 * (debyeRadialPsi (t (Γ + ε)) - debyeRadialPsi (t Γ)) -
      (n : ℝ) * ε / (2 * N) =
      (n : ℝ) / 2 * (debyeRadialPsi (t (Γ + ε)) - debyeRadialPsi (t Γ) - ε / N) := by ring
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  rw [hmul_n, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 2)]
  calc (n : ℝ) / 2 * |debyeRadialPsi (t (Γ + ε)) - debyeRadialPsi (t Γ) - ε / N|
      ≤ (n : ℝ) / 2 * ((3 * (b + N) / N ^ 2) ^ 2 / 4 * ε ^ 2 +
          (1 / (4 * N ^ 2) * (6 * (b + N) / N ^ 2) * b + 1 / N ^ 2) * (|ε| * Δ)) :=
        mul_le_mul_of_nonneg_left hpsi_eps (by positivity)
    _ = _ := by ring

private lemma abs_log_qccDensity_ratio_pointwise {a b N C_bes : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hN : 0 < N)
    (hbes : ∀ n : ℕ, 6 ≤ n → ∀ s ∈ Set.Icc (a / 2) (2 * b),
      ∀ r ∈ Set.Icc ((a + N) / 2) (3 * (b + N) / 2),
      |Real.log (Real.besselI ((n : ℝ) / 2 - 1) (√((n : ℝ) * s) * √((n : ℝ) * r) / N)) -
        ((n : ℝ) / 2 - 1) * Real.besselIDebyeEta
          ((n : ℝ) / ((n : ℝ) - 2) * (2 * √(s * r) / N))| ≤ C_bes * Real.log (n : ℝ))
    {Γ : ℝ} (hΓ : Γ ∈ Set.Icc a b) {n : ℕ} (hn : 6 ≤ n) {ε Δ : ℝ}
    (hε : |ε| ≤ a / 2) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ (a + N) / 2)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ typicalOutputSet n Γ N Δ) :
    |Real.log (qccDensity n (√((n : ℝ) * (Γ + ε))) N y /
      qccDensity n (√((n : ℝ) * Γ)) N y)| ≤
      (2 * C_bes + 2 * debyeResBound b N / Real.log 6 + 1) * Real.log (n : ℝ) +
        ((3 * (b + N) / N ^ 2) ^ 2 / 8 + 1) * ((n : ℝ) * ε ^ 2) +
        1 * ((n : ℝ) * Δ ^ 2) +
        (1 / (4 * N ^ 2) * (3 * (b + N) / N ^ 2) * b + 1 / (2 * N ^ 2) + 1) *
          ((n : ℝ) * |ε| * Δ) := by
  have hb : 0 < b := ha.trans_le hab
  have hn_real : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn2_pos : 0 < (n : ℝ) - 2 := by linarith
  have hlog6_gt1 : 1 < Real.log (6 : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (6 : ℝ) := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog6_le : Real.log 6 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_real
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := hlog6_gt1.trans_le hlog6_le
  have hΓ_pos : 0 < Γ := ha.trans_le hΓ.1
  have hΓ_mem : Γ ∈ Set.Icc (a / 2) (2 * b) := ⟨by linarith [hΓ.1], by linarith [hΓ.2]⟩
  have hΓ'_mem : Γ + ε ∈ Set.Icc (a / 2) (2 * b) := by
    have h1 := abs_le.mp hε; exact ⟨by linarith [hΓ.1], by linarith [hΓ.2]⟩
  have hΓ'_pos : 0 < Γ + ε := by linarith [hΓ'_mem.1]
  obtain ⟨hδ_abs, hr_mem, hy_norm, hy_ne⟩ := typicalOutputSet_delta_bounds ha hab hN hΓ hn1 hΔ hy
  let δ : ℝ := ‖y‖ ^ 2 / (n : ℝ) - (Γ + N)
  have hr_pos : 0 < Γ + N + δ := by linarith [hr_mem.1]
  let ν : ℝ := (n : ℝ) / 2 - 1
  let z₀ : ℝ → ℝ := fun s ↦ 2 * √(s * (Γ + N + δ)) / N
  let z : ℝ → ℝ := fun s ↦ (n : ℝ) / ((n : ℝ) - 2) * z₀ s
  let t : ℝ → ℝ := fun s ↦ 4 * s * (Γ + N + δ) / N ^ 2
  have hz_pos (s : ℝ) (hs : 0 < s) : 0 < z s := by dsimp [z, z₀]; positivity
  have hη_split (s : ℝ) (hs : 0 < s) :
      ν * Real.besselIDebyeEta (z s) = ν * debyeRadialPsi ((z s) ^ 2) + ν * Real.log (z s) := by
    rw [besselIDebyeEta_eq_debyeRadialPsi_add_log (hz_pos s hs), mul_add]
  have hlog_cancel :
      ν * Real.log (√(Γ / (Γ + ε))) + ν * Real.log (z (Γ + ε)) - ν * Real.log (z Γ) = 0 := by
    have hratio_z : z (Γ + ε) / z Γ = √((Γ + ε) / Γ) := by
      dsimp [z, z₀]
      rw [Real.sqrt_div hΓ'_pos.le, Real.sqrt_mul hΓ'_pos.le, Real.sqrt_mul hΓ_pos.le]
      have hsr : √(Γ + N + δ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
      have hsG : √Γ ≠ 0 := (Real.sqrt_pos.mpr hΓ_pos).ne'
      have hsG' : √(Γ + ε) ≠ 0 := (Real.sqrt_pos.mpr hΓ'_pos).ne'
      field_simp [hn2_pos.ne', hN.ne', hsr, hsG, hsG']
    have hmul_one : Γ / (Γ + ε) * ((Γ + ε) / Γ) = 1 := by
      field_simp [hΓ_pos.ne', hΓ'_pos.ne']
    have hinv_sqrt : √(Γ / (Γ + ε)) * √((Γ + ε) / Γ) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hΓ_pos.le hΓ'_pos.le), hmul_one, Real.sqrt_one]
    calc _ = ν * (Real.log (√(Γ / (Γ + ε))) + Real.log (z (Γ + ε) / z Γ)) := by
          rw [Real.log_div (hz_pos _ hΓ'_pos).ne' (hz_pos _ hΓ_pos).ne']; ring
      _ = ν * Real.log (√(Γ / (Γ + ε)) * √((Γ + ε) / Γ)) := by
          rw [hratio_z, Real.log_mul (by positivity) (by positivity)]
      _ = 0 := by rw [hinv_sqrt, Real.log_one, mul_zero]
  have hbes_bd (s : ℝ) (hs : s ∈ Set.Icc (a / 2) (2 * b)) :
      |Real.log (Real.besselI ν (√((n : ℝ) * s) * ‖y‖ / N)) -
        ν * Real.besselIDebyeEta (z s)| ≤ C_bes * Real.log (n : ℝ) := by
    have h := hbes n hn s hs (Γ + N + δ) hr_mem; rwa [← hy_norm] at h
  have hres_bd (s : ℝ) (hs : s ∈ Set.Icc (a / 2) (2 * b)) :
      |ν * debyeRadialPsi ((z s) ^ 2) - (n : ℝ) / 2 * debyeRadialPsi (t s)| ≤
        debyeResBound b N / Real.log 6 * Real.log (n : ℝ) := by
    calc _ ≤ debyeResBound b N :=
          abs_nu_debyeRadialPsi_sub_le hn hb hN (by linarith [hs.1]) hs.2 hr_pos.le hr_mem.2
      _ = debyeResBound b N / Real.log 6 * Real.log 6 := by
          field_simp [(by linarith : (0 : ℝ) < Real.log 6).ne']
      _ ≤ debyeResBound b N / Real.log 6 * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlog6_le (div_nonneg (debyeResBound_nonneg b N) (by linarith))
  have hmain := ratio_taylor_bound hΓ.2 hΓ_pos hΓ'_pos hN hr_pos hr_mem.2 hδ_abs (by omega : 0 < n)
  have hdecomp :
      Real.log (qccDensity n (√((n : ℝ) * (Γ + ε))) N y / qccDensity n (√((n : ℝ) * Γ)) N y) =
        (Real.log (Real.besselI ν (√((n : ℝ) * (Γ + ε)) * ‖y‖ / N)) -
          ν * Real.besselIDebyeEta (z (Γ + ε))) -
        (Real.log (Real.besselI ν (√((n : ℝ) * Γ) * ‖y‖ / N)) -
          ν * Real.besselIDebyeEta (z Γ)) +
        (ν * debyeRadialPsi ((z (Γ + ε)) ^ 2) - (n : ℝ) / 2 * debyeRadialPsi (t (Γ + ε))) -
        (ν * debyeRadialPsi ((z Γ) ^ 2) - (n : ℝ) / 2 * debyeRadialPsi (t Γ)) +
        ((n : ℝ) / 2 * (debyeRadialPsi (t (Γ + ε)) - debyeRadialPsi (t Γ)) -
          (n : ℝ) * ε / (2 * N)) := by
    rw [log_qccDensity_ratio_eq hn1 hΓ_pos hΓ'_pos hN hy_ne,
      hη_split (Γ + ε) hΓ'_pos, hη_split Γ hΓ_pos]
    linear_combination hlog_cancel
  rw [hdecomp]
  have htri : ∀ x₁ x₂ x₃ x₄ x₅ : ℝ, |x₁ - x₂ + x₃ - x₄ + x₅| ≤
      |x₁| + |x₂| + |x₃| + |x₄| + |x₅| := fun x₁ x₂ x₃ x₄ x₅ ↦
    (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)) le_rfl)
  have hle := (htri _ _ _ _ _).trans (add_le_add (add_le_add (add_le_add (add_le_add
    (hbes_bd (Γ + ε) hΓ'_mem) (hbes_bd Γ hΓ_mem)) (hres_bd (Γ + ε) hΓ'_mem)) (hres_bd Γ hΓ_mem))
    hmain)
  dsimp only [t] at hle ⊢
  refine hle.trans ?_
  have h0 : 0 ≤ Real.log (n : ℝ) := by linarith
  have h1 : 0 ≤ (n : ℝ) * ε ^ 2 := mul_nonneg hn_pos.le (sq_nonneg ε)
  have h2 : 0 ≤ (n : ℝ) * Δ ^ 2 := mul_nonneg hn_pos.le (sq_nonneg Δ)
  have h3 : 0 ≤ (n : ℝ) * |ε| * Δ := mul_nonneg (mul_nonneg hn_pos.le (abs_nonneg ε)) hΔ0
  ring_nf; linarith

/-- Uniform pointwise log-density ratio bound for `qccDensity` over `Γ ∈ Set.Icc a b`. -/
theorem exists_abs_log_qccDensity_ratio_le_on {a b N : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hN : 0 < N) :
    ∃ ε₀ > 0, ∃ Δ₀ > 0, ∃ n₀ : ℕ, 0 < n₀ ∧
      ∃ C₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
        ∀ Γ ∈ Set.Icc a b, ∀ n ≥ n₀, ∀ ε Δ, |ε| ≤ ε₀ → 0 ≤ Δ → Δ ≤ Δ₀ →
          ∀ y ∈ typicalOutputSet n Γ N Δ,
            |Real.log (qccDensity n (√((n : ℝ) * (Γ + ε))) N y /
              qccDensity n (√((n : ℝ) * Γ)) N y)| ≤
              C₀ * Real.log (n : ℝ) + C₁ * ((n : ℝ) * ε ^ 2) +
                C₂ * ((n : ℝ) * Δ ^ 2) + C₃ * ((n : ℝ) * |ε| * Δ) := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨C_bes, hC_bes_pos, hbes⟩ := besselI_log_error_on ha hab hN
  have hres_nn := debyeResBound_nonneg b N
  have hlog6_pos : 0 < Real.log (6 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨a / 2, by positivity, (a + N) / 2, by positivity, 6, by omega,
    2 * C_bes + 2 * debyeResBound b N / Real.log 6 + 1, by positivity,
    (3 * (b + N) / N ^ 2) ^ 2 / 8 + 1, by positivity,
    1, by positivity,
    1 / (4 * N ^ 2) * (3 * (b + N) / N ^ 2) * b + 1 / (2 * N ^ 2) + 1, by positivity,
    fun Γ hΓ n hn ε Δ hε hΔ0 hΔ y hy ↦
      abs_log_qccDensity_ratio_pointwise ha hab hN hbes hΓ hn hε hΔ0 hΔ hy⟩

/-- Pointwise log-density ratio bound for `qccDensity`: explicit constants `(ε₀, Δ₀, n₀, Cᵢ)`
bounding `|log (qccDensity n (√(n * (Γ + ε))) N y / qccDensity n (√(n * Γ)) N y)|` for every
`y ∈ typicalOutputSet n Γ N Δ`. -/
theorem exists_abs_log_qccDensity_ratio_le {Γ N : ℝ} (hΓ : 0 < Γ) (hN : 0 < N) :
    ∃ ε₀ > 0, ∃ Δ₀ > 0, ∃ n₀ : ℕ, 0 < n₀ ∧
      ∃ C₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
        ∀ n ≥ n₀, ∀ ε Δ, |ε| ≤ ε₀ → 0 ≤ Δ → Δ ≤ Δ₀ →
          ∀ y ∈ typicalOutputSet n Γ N Δ,
            |Real.log (qccDensity n (√((n : ℝ) * (Γ + ε))) N y /
              qccDensity n (√((n : ℝ) * Γ)) N y)| ≤
              C₀ * Real.log (n : ℝ) + C₁ * ((n : ℝ) * ε ^ 2) +
                C₂ * ((n : ℝ) * Δ ^ 2) + C₃ * ((n : ℝ) * |ε| * Δ) := by
  obtain ⟨ε₀, hε₀, Δ₀, hΔ₀, n₀, hn₀, C₀, hC₀, C₁, hC₁, C₂, hC₂, C₃, hC₃, hbd⟩ :=
    exists_abs_log_qccDensity_ratio_le_on hΓ le_rfl hN
  exact ⟨ε₀, hε₀, Δ₀, hΔ₀, n₀, hn₀, C₀, hC₀, C₁, hC₁, C₂, hC₂, C₃, hC₃,
    fun n hn ε Δ hε hΔ0 hΔ y hy ↦ hbd Γ ⟨le_rfl, le_rfl⟩ n hn ε Δ hε hΔ0 hΔ y hy⟩

/-- Uniform `IsMultiBigO` log-ratio bound on `typicalOutputSet n Γ N Δ`: the supremum of
`|log (qccDensity n (√(n * (Γ + ε))) N y / qccDensity n (√(n * Γ)) N y)|` is
`O(log n, n * ε ^ 2, n * Δ ^ 2, n * ε * Δ)`. -/
theorem isMultiBigO_sup_abs_log_qccDensity_ratio {Γ N : ℝ} (hΓ : 0 < Γ) (hN : 0 < N) :
    IsMultiBigO
      (fun ε Δ n ↦ if 0 ≤ Δ then
        sSup ((fun y ↦ |Real.log (qccDensity n (√((n : ℝ) * (Γ + ε))) N y /
          qccDensity n (√((n : ℝ) * Γ)) N y)|) '' typicalOutputSet n Γ N Δ)
        else 0)
      ![fun _ _ n ↦ Real.log (n : ℝ), fun ε _ n ↦ (n : ℝ) * ε ^ 2,
        fun _ Δ n ↦ (n : ℝ) * Δ ^ 2, fun ε Δ n ↦ (n : ℝ) * ε * Δ] := by
  obtain ⟨ε₀, hε₀, Δ₀, hΔ₀, n₀, hn₀, C₀, hC₀, C₁, hC₁, C₂, hC₂, C₃, hC₃, hbd⟩ :=
    exists_abs_log_qccDensity_ratio_le hΓ hN
  let C : Fin 4 → ℝ := ![C₀, C₁, C₂, C₃]
  let g : Fin 4 → ℝ → ℝ → ℕ → ℝ :=
    ![fun _ _ n ↦ Real.log (n : ℝ), fun ε _ n ↦ (n : ℝ) * ε ^ 2,
      fun _ Δ n ↦ (n : ℝ) * Δ ^ 2, fun ε Δ n ↦ (n : ℝ) * ε * Δ]
  refine ⟨ε₀, hε₀, Δ₀, hΔ₀, max 2 n₀, by positivity, C,
    fun i ↦ by fin_cases i <;> assumption, fun n hn ε Δ hε hΔ ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left 2 n₀).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hsum_eq : ∑ i : Fin 4, C i * |g i ε Δ n| =
      C₀ * Real.log (n : ℝ) + C₁ * ((n : ℝ) * ε ^ 2) +
        C₂ * ((n : ℝ) * Δ ^ 2) + C₃ * ((n : ℝ) * |ε| * |Δ|) := by
    rw [Fin.sum_univ_four]
    simp only [C, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [abs_of_nonneg hlog_nn, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * ε ^ 2),
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * Δ ^ 2),
      abs_mul, abs_mul, abs_of_nonneg hn_pos.le]
  rw [hsum_eq]
  dsimp only
  split_ifs with hΔ0
  · let S := (fun y ↦ |Real.log (qccDensity n (√((n : ℝ) * (Γ + ε))) N y /
      qccDensity n (√((n : ℝ) * Γ)) N y)|) '' typicalOutputSet n Γ N Δ
    have hS_ne : S.Nonempty := (typicalOutputSet_nonempty (by omega) (by linarith) hΔ0).image _
    rw [abs_of_nonneg (Real.sSup_nonneg (by rintro _ ⟨y, _, rfl⟩; exact abs_nonneg _))]
    exact csSup_le hS_ne (by
      rintro _ ⟨y, hy, rfl⟩
      rw [abs_of_nonneg hΔ0]
      exact hbd n ((le_max_right _ _).trans hn) ε Δ hε hΔ0 ((le_abs_self Δ).trans hΔ) y hy)
  · rw [abs_zero]; positivity

/-! ### Lemma 7 (`\label{Logn_lemma}`, Appendix E) -/

private lemma log_qccDensity_div_qStarDensity_eq {n : ℕ} (hn : 1 ≤ n) {Γ N δ : ℝ}
    (hΓ : 0 < Γ) (hN : 0 < N) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0)
    (hy_sq : ‖y‖ ^ 2 = (n : ℝ) * (Γ + N + δ)) :
    Real.log (qccDensity n (√((n : ℝ) * Γ)) N y / qStarDensity n Γ N y) =
      Real.log (Real.Gamma ((n : ℝ) / 2)) - Real.log 2 +
        (n : ℝ) / 2 * Real.log (2 * (Γ + N) / N) -
        (n : ℝ) * Γ / N - Γ * (n : ℝ) * δ / (2 * N * (Γ + N)) +
        ((n : ℝ) / 2 - 1) * Real.log (N / (√((n : ℝ) * Γ) * ‖y‖)) +
        Real.log (Real.besselI ((n : ℝ) / 2 - 1) (√((n : ℝ) * Γ) * ‖y‖ / N)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hR_pos : 0 < √((n : ℝ) * Γ) := Real.sqrt_pos.mpr (mul_pos hn_pos hΓ)
  have hGN_pos : 0 < Γ + N := add_pos hΓ hN
  let ν : ℝ := (n : ℝ) / 2 - 1
  have hG_pos : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hI_pos : 0 < Real.besselI ν (√((n : ℝ) * Γ) * ‖y‖ / N) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.besselI_pos (by dsimp [ν]; linarith)
      (div_pos (mul_pos hR_pos (norm_pos_iff.mpr hy)) hN)
  have hpi_pow : (2 * Real.pi * (Γ + N)) ^ ((n : ℝ) / 2) / (Real.pi * N) ^ ((n : ℝ) / 2) =
      (2 * (Γ + N) / N) ^ ((n : ℝ) / 2) := by
    rw [← Real.div_rpow (by positivity) (by positivity)]
    congr 1; field_simp [Real.pi_ne_zero, hN.ne']
  have hexp_comb :
      Real.exp (-((√((n : ℝ) * Γ)) ^ 2 + ‖y‖ ^ 2) / (2 * N)) /
        Real.exp (-‖y‖ ^ 2 / (2 * (Γ + N))) =
        Real.exp (-((n : ℝ) * Γ / N + Γ * (n : ℝ) * δ / (2 * N * (Γ + N)))) := by
    rw [Real.sq_sqrt (mul_nonneg hn_pos.le hΓ.le), hy_sq, ← Real.exp_sub]
    congr 1; field_simp [hN.ne', hGN_pos.ne']; ring
  let E₁ := Real.exp (-((√((n : ℝ) * Γ)) ^ 2 + ‖y‖ ^ 2) / (2 * N))
  let E₂ := Real.exp (-‖y‖ ^ 2 / (2 * (Γ + N)))
  let A₁ := (Real.pi * N) ^ ((n : ℝ) / 2)
  let A₂ := (2 * Real.pi * (Γ + N)) ^ ((n : ℝ) / 2)
  let P₀ := (N / (√((n : ℝ) * Γ) * ‖y‖)) ^ ν
  let I₀ := Real.besselI ν (√((n : ℝ) * Γ) * ‖y‖ / N)
  have hA₁ : A₁ ≠ 0 := by dsimp [A₁]; positivity
  have hA₂ : A₂ ≠ 0 := by dsimp [A₂]; positivity
  have hratio : qccDensity n (√((n : ℝ) * Γ)) N y / qStarDensity n Γ N y =
      Real.Gamma ((n : ℝ) / 2) / 2 * (2 * (Γ + N) / N) ^ ((n : ℝ) / 2) *
        Real.exp (-((n : ℝ) * Γ / N + Γ * (n : ℝ) * δ / (2 * N * (Γ + N)))) * P₀ * I₀ := by
    rw [qccDensity_eq_besselI hn hR_pos hN hy, qStarDensity_def,
      show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]
    change (Real.Gamma ((n : ℝ) / 2) / (2 * A₁) * E₁ * P₀ * I₀) / (A₂⁻¹ * E₂) = _
    calc (Real.Gamma ((n : ℝ) / 2) / (2 * A₁) * E₁ * P₀ * I₀) / (A₂⁻¹ * E₂)
        = (Real.Gamma ((n : ℝ) / 2) / 2) * (A₂ / A₁) * (E₁ / E₂) * P₀ * I₀ := by
          field_simp [hA₁, hA₂]
      _ = _ := by rw [show A₂ / A₁ = (2 * (Γ + N) / N) ^ ((n : ℝ) / 2) from hpi_pow,
            show E₁ / E₂ = Real.exp (-((n : ℝ) * Γ / N + Γ * (n : ℝ) * δ / (2 * N * (Γ + N))))
              from hexp_comb]
  rw [hratio, Real.log_mul (by positivity) hI_pos.ne',
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_div hG_pos.ne' two_ne_zero, Real.log_rpow (by positivity), Real.log_exp,
    Real.log_rpow (div_pos hN (mul_pos hR_pos (norm_pos_iff.mpr hy)))]
  change Real.log (Real.Gamma ((n : ℝ) / 2)) - Real.log 2 +
      (n : ℝ) / 2 * Real.log (2 * (Γ + N) / N) +
      -((n : ℝ) * Γ / N + Γ * (n : ℝ) * δ / (2 * N * (Γ + N))) +
      ν * Real.log (N / (√((n : ℝ) * Γ) * ‖y‖)) + Real.log I₀ = _
  ring

private lemma abs_stirling_half_nat_sub_le {n : ℕ} (hn : 6 ≤ n) :
    |Real.log (Real.Gamma ((n : ℝ) / 2)) -
        ((n : ℝ) / 2 * Real.log ((n : ℝ) / 2) - (n : ℝ) / 2)| ≤
      (|Real.log (√(2 * Real.pi))| + 1) * Real.log (n : ℝ) := by
  have hn_real : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ht_pos : 0 < (n : ℝ) / 2 := by linarith
  have hG_pos : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos ht_pos
  have hlog6_gt1 : 1 < Real.log (6 : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (6 : ℝ) := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog6_le : Real.log 6 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_real
  have hlog_lo : Real.log (√(2 * Real.pi)) + ((n : ℝ) / 2 - 1 / 2) * Real.log ((n : ℝ) / 2) -
      (n : ℝ) / 2 < Real.log (Real.Gamma ((n : ℝ) / 2)) := by
    have h := Real.log_lt_log (by positivity) (Real.sqrt_two_pi_mul_rpow_lt_Gamma ht_pos)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (Real.rpow_pos_of_pos ht_pos _).ne',
      Real.log_rpow ht_pos, Real.log_exp] at h
    linarith
  have hlog_hi : Real.log (Real.Gamma ((n : ℝ) / 2)) <
      Real.log (√(2 * Real.pi)) + ((n : ℝ) / 2 - 1 / 2) * Real.log ((n : ℝ) / 2) -
        (n : ℝ) / 2 + 1 / (12 * ((n : ℝ) / 2)) := by
    have h := Real.log_lt_log hG_pos (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp ht_pos)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (Real.rpow_pos_of_pos ht_pos _).ne',
      Real.log_rpow ht_pos, Real.log_exp, Real.log_exp] at h
    linarith
  have h12 : 1 / (12 * ((n : ℝ) / 2)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hlog_half_nn : 0 ≤ Real.log ((n : ℝ) / 2) := Real.log_nonneg (by linarith)
  have hlog_half_le : Real.log ((n : ℝ) / 2) ≤ Real.log (n : ℝ) :=
    Real.log_le_log ht_pos (by linarith)
  rw [abs_le]
  have ha1 : -|Real.log (√(2 * Real.pi))| ≤ Real.log (√(2 * Real.pi)) := neg_abs_le _
  have ha2 : Real.log (√(2 * Real.pi)) ≤ |Real.log (√(2 * Real.pi))| := le_abs_self _
  have han : 0 ≤ |Real.log (√(2 * Real.pi))| := abs_nonneg _
  constructor <;> nlinarith

private lemma abs_half_n_log_sub_nu_log_le {n : ℕ} (hn : 6 ≤ n) {Γ N r ynorm : ℝ}
    (hΓ : 0 < Γ) (hN : 0 < N) (hr : 0 < r) (hyn : ynorm = √((n : ℝ) * r)) :
    |(n : ℝ) / 2 * Real.log ((n : ℝ) / 2) +
        ((n : ℝ) / 2 - 1) * Real.log (N / (√((n : ℝ) * Γ) * ynorm)) +
        ((n : ℝ) / 2 - 1) * Real.log ((n : ℝ) / ((n : ℝ) - 2) * (2 * √(Γ * r) / N))| ≤
      3 / 2 + Real.log (n : ℝ) := by
  have hn_real : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn2_pos : 0 < (n : ℝ) - 2 := by linarith
  let ν : ℝ := (n : ℝ) / 2 - 1
  let z : ℝ := (n : ℝ) / ((n : ℝ) - 2) * (2 * √(Γ * r) / N)
  have hν_pos : 0 < ν := by dsimp [ν]; linarith
  have hz_pos : 0 < z := by dsimp [z]; positivity
  have hmul_sq : √((n : ℝ) * Γ) * ynorm = (n : ℝ) * √(Γ * r) := by
    rw [hyn, Real.sqrt_mul hn_pos.le, Real.sqrt_mul hn_pos.le]
    calc _ = (√(n : ℝ) * √(n : ℝ)) * (√Γ * √r) := by ring
      _ = (n : ℝ) * √(Γ * r) := by rw [Real.mul_self_sqrt hn_pos.le, ← Real.sqrt_mul hΓ.le]
  have hprod_eq : N / (√((n : ℝ) * Γ) * ynorm) * z = ν⁻¹ := by
    rw [hmul_sq]; dsimp [z, ν]
    have hsr : √(Γ * r) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hΓ hr)).ne'
    field_simp [hN.ne', hn_pos.ne', hn2_pos.ne', hsr]
  have hnu_comb : ν * Real.log (N / (√((n : ℝ) * Γ) * ynorm)) + ν * Real.log z =
      -(ν * Real.log ν) := by
    have hypos : 0 < ynorm := by rw [hyn]; positivity
    rw [← mul_add, ← Real.log_mul (div_pos hN (mul_pos (Real.sqrt_pos.mpr (mul_pos hn_pos hΓ))
      hypos)).ne' hz_pos.ne', hprod_eq, Real.log_inv]; ring
  have hdiff_log : (n : ℝ) / 2 * Real.log ((n : ℝ) / 2) - ν * Real.log ν =
      (n : ℝ) / 2 * Real.log (((n : ℝ) / 2) / ν) + Real.log ν := by
    rw [Real.log_div (by positivity) hν_pos.ne']; dsimp [ν]; ring
  have hratio_ge : 1 ≤ ((n : ℝ) / 2) / ν := by rw [one_le_div hν_pos]; dsimp [ν]; linarith
  have hratio_le : Real.log (((n : ℝ) / 2) / ν) ≤ 2 / ((n : ℝ) - 2) := by
    calc Real.log (((n : ℝ) / 2) / ν)
        ≤ ((n : ℝ) / 2) / ν - 1 := Real.log_le_sub_one_of_pos (div_pos (by positivity) hν_pos)
      _ = 2 / ((n : ℝ) - 2) := by dsimp [ν]; field_simp [hn2_pos.ne']; ring
  have hterm1_le : (n : ℝ) / 2 * Real.log (((n : ℝ) / 2) / ν) ≤ 3 / 2 := by
    calc (n : ℝ) / 2 * Real.log (((n : ℝ) / 2) / ν)
        ≤ (n : ℝ) / 2 * (2 / ((n : ℝ) - 2)) :=
          mul_le_mul_of_nonneg_left hratio_le (by positivity)
      _ = (n : ℝ) / ((n : ℝ) - 2) := by field_simp [hn2_pos.ne']
      _ ≤ 3 / 2 := by rw [div_le_div_iff₀ hn2_pos (by norm_num)]; linarith
  have hlognu_nn : 0 ≤ Real.log ν := Real.log_nonneg (by dsimp [ν]; linarith)
  have hlognu_le : Real.log ν ≤ Real.log (n : ℝ) := Real.log_le_log hν_pos (by dsimp [ν]; linarith)
  change |(n : ℝ) / 2 * Real.log ((n : ℝ) / 2) +
    ν * Real.log (N / (√((n : ℝ) * Γ) * ynorm)) + ν * Real.log z| ≤ 3 / 2 + Real.log (n : ℝ)
  rw [add_assoc, hnu_comb, ← sub_eq_add_neg, hdiff_log,
    abs_of_nonneg (add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hratio_ge)) hlognu_nn)]
  linarith

private lemma abs_log_qccDensity_div_qStar_pointwise {a b N C_bes : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hN : 0 < N)
    (hbes : ∀ n : ℕ, 6 ≤ n → ∀ s ∈ Set.Icc (a / 2) (2 * b),
      ∀ r ∈ Set.Icc ((a + N) / 2) (3 * (b + N) / 2),
      |Real.log (Real.besselI ((n : ℝ) / 2 - 1) (√((n : ℝ) * s) * √((n : ℝ) * r) / N)) -
        ((n : ℝ) / 2 - 1) * Real.besselIDebyeEta
          ((n : ℝ) / ((n : ℝ) - 2) * (2 * √(s * r) / N))| ≤ C_bes * Real.log (n : ℝ))
    {Γ : ℝ} (hΓ : Γ ∈ Set.Icc a b) {n : ℕ} (hn : 6 ≤ n) {Δ : ℝ} (hΔ : Δ ≤ (a + N) / 2)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ typicalOutputSet n Γ N Δ) :
    |Real.log (qccDensity n (√((n : ℝ) * Γ)) N y / qStarDensity n Γ N y)| ≤
      (|Real.log (√(2 * Real.pi))| + 1 + C_bes +
          (Real.log 2 + 3 / 2 + debyeResBound b N) / Real.log 6 + 2) * Real.log (n : ℝ) +
        (b ^ 2 / (2 * N ^ 4) + 1) * ((n : ℝ) * Δ ^ 2) := by
  have hb : 0 < b := ha.trans_le hab
  have hn_real : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog6_gt1 : 1 < Real.log (6 : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (6 : ℝ) := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog6_le : Real.log 6 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_real
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := hlog6_gt1.trans_le hlog6_le
  have hΓ_pos : 0 < Γ := ha.trans_le hΓ.1
  have hΓ_mem : Γ ∈ Set.Icc (a / 2) (2 * b) := ⟨by linarith [hΓ.1], by linarith [hΓ.2]⟩
  obtain ⟨hδ_abs, hr_mem, hy_norm, hy_ne⟩ := typicalOutputSet_delta_bounds ha hab hN hΓ hn1 hΔ hy
  let δ : ℝ := ‖y‖ ^ 2 / (n : ℝ) - (Γ + N)
  have hr_pos : 0 < Γ + N + δ := by linarith [hr_mem.1]
  have hy_norm_sq : ‖y‖ ^ 2 = (n : ℝ) * (Γ + N + δ) := by
    dsimp [δ]; field_simp [hn_pos.ne']; ring
  let ν : ℝ := (n : ℝ) / 2 - 1
  let z : ℝ := (n : ℝ) / ((n : ℝ) - 2) * (2 * √(Γ * (Γ + N + δ)) / N)
  let t : ℝ := 4 * Γ * (Γ + N + δ) / N ^ 2
  let t₀ : ℝ := 4 * Γ * (Γ + N) / N ^ 2
  have hn2_pos : 0 < (n : ℝ) - 2 := by linarith
  have hz_pos : 0 < z := by dsimp [z]; positivity
  have hη_split : ν * Real.besselIDebyeEta z = ν * debyeRadialPsi (z ^ 2) + ν * Real.log z := by
    rw [besselIDebyeEta_eq_debyeRadialPsi_add_log hz_pos, mul_add]
  have hbes_bd : |Real.log (Real.besselI ν (√((n : ℝ) * Γ) * ‖y‖ / N)) -
      ν * Real.besselIDebyeEta z| ≤ C_bes * Real.log (n : ℝ) := by
    have h := hbes n hn Γ hΓ_mem (Γ + N + δ) hr_mem
    rwa [← hy_norm] at h
  have hres_bd : |ν * debyeRadialPsi (z ^ 2) - (n : ℝ) / 2 * debyeRadialPsi t| ≤
      debyeResBound b N :=
    abs_nu_debyeRadialPsi_sub_le hn hb hN hΓ_pos.le (by linarith [hΓ.2]) hr_pos.le hr_mem.2
  have hpsi_taylor : |(n : ℝ) / 2 * debyeRadialPsi t - (n : ℝ) / 2 - (n : ℝ) * Γ / N +
      (n : ℝ) / 2 * Real.log (2 * (Γ + N) / N) - Γ * (n : ℝ) * δ / (2 * N * (Γ + N))| ≤
      b ^ 2 / (2 * N ^ 4) * ((n : ℝ) * Δ ^ 2) := by
    obtain ⟨hval0, hder0⟩ := debyeRadialPsi_at_eq hΓ_pos hN
    have hdiff_t : t - t₀ = 4 * Γ * δ / N ^ 2 := by dsimp [t, t₀]; ring
    have heq : (n : ℝ) / 2 * debyeRadialPsi t - (n : ℝ) / 2 - (n : ℝ) * Γ / N +
          (n : ℝ) / 2 * Real.log (2 * (Γ + N) / N) - Γ * (n : ℝ) * δ / (2 * N * (Γ + N)) =
        (n : ℝ) / 2 * (debyeRadialPsi t - debyeRadialPsi t₀ -
          debyeRadialPsiDeriv t₀ * (t - t₀)) := by
      rw [hval0, hder0, hdiff_t]; field_simp [hN.ne', (add_pos hΓ_pos hN).ne']; ring
    have hsq : (t - t₀) ^ 2 ≤ (4 * b / N ^ 2 * Δ) ^ 2 := by
      rw [hdiff_t, ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos hΓ_pos, abs_of_pos (sq_pos_of_pos hN)]
      calc 4 * Γ * |δ| / N ^ 2 ≤ 4 * b * Δ / N ^ 2 := by gcongr; exact hΓ.2
        _ = 4 * b / N ^ 2 * Δ := by ring
    rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 2)]
    calc (n : ℝ) / 2 * |debyeRadialPsi t - debyeRadialPsi t₀ - debyeRadialPsiDeriv t₀ * (t - t₀)|
        ≤ (n : ℝ) / 2 * ((1 / 16) * (t - t₀) ^ 2) :=
          mul_le_mul_of_nonneg_left (abs_debyeRadialPsi_taylor_le (by dsimp [t₀]; positivity)
            (by dsimp [t]; positivity)) (by positivity)
      _ ≤ (n : ℝ) / 2 * ((1 / 16) * (4 * b / N ^ 2 * Δ) ^ 2) := by gcongr
      _ = b ^ 2 / (2 * N ^ 4) * ((n : ℝ) * Δ ^ 2) := by rw [mul_pow]; ring
  have hdecomp : Real.log (qccDensity n (√((n : ℝ) * Γ)) N y / qStarDensity n Γ N y) =
      (Real.log (Real.Gamma ((n : ℝ) / 2)) -
        ((n : ℝ) / 2 * Real.log ((n : ℝ) / 2) - (n : ℝ) / 2)) +
      ((n : ℝ) / 2 * Real.log ((n : ℝ) / 2) +
        ν * Real.log (N / (√((n : ℝ) * Γ) * ‖y‖)) + ν * Real.log z) +
      (Real.log (Real.besselI ν (√((n : ℝ) * Γ) * ‖y‖ / N)) - ν * Real.besselIDebyeEta z) +
      (ν * debyeRadialPsi (z ^ 2) - (n : ℝ) / 2 * debyeRadialPsi t) +
      ((n : ℝ) / 2 * debyeRadialPsi t - (n : ℝ) / 2 - (n : ℝ) * Γ / N +
        (n : ℝ) / 2 * Real.log (2 * (Γ + N) / N) - Γ * (n : ℝ) * δ / (2 * N * (Γ + N))) -
      Real.log 2 := by
    rw [log_qccDensity_div_qStarDensity_eq hn1 hΓ_pos hN hy_ne hy_norm_sq, hη_split]; ring
  rw [hdecomp]
  have hst := abs_stirling_half_nat_sub_le hn
  have hnul := abs_half_n_log_sub_nu_log_le hn hΓ_pos hN hr_pos hy_norm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hres_nn := debyeResBound_nonneg b N
  have hconst_le : Real.log 2 + 3 / 2 + debyeResBound b N ≤
      (Real.log 2 + 3 / 2 + debyeResBound b N) / Real.log 6 * Real.log (n : ℝ) := by
    calc Real.log 2 + 3 / 2 + debyeResBound b N
        = (Real.log 2 + 3 / 2 + debyeResBound b N) / Real.log 6 * Real.log 6 := by
          field_simp [(by linarith : (0 : ℝ) < Real.log 6).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog6_le (div_nonneg (by linarith) (by linarith))
  have htri : ∀ x₁ x₂ x₃ x₄ x₅ : ℝ, |x₁ + x₂ + x₃ + x₄ + x₅ - Real.log 2| ≤
      |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + Real.log 2 := fun x₁ x₂ x₃ x₄ x₅ ↦ by
    linarith [abs_sub (x₁ + x₂ + x₃ + x₄ + x₅) (Real.log 2),
      abs_add_le (x₁ + x₂ + x₃ + x₄) x₅, abs_add_le (x₁ + x₂ + x₃) x₄,
      abs_add_le (x₁ + x₂) x₃, abs_add_le x₁ x₂, abs_of_pos hlog2_pos]
  have hle := (htri _ _ _ _ _).trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    hst hnul) hbes_bd) hres_bd) hpsi_taylor) le_rfl)
  have hn_del_nn : 0 ≤ (n : ℝ) * Δ ^ 2 := mul_nonneg hn_pos.le (sq_nonneg Δ)
  linarith [hlogn_gt1]

/-- Uniform pointwise `qccDensity / qStarDensity` log-ratio bound over `Γ ∈ Set.Icc a b`. -/
theorem exists_abs_log_qccDensity_div_qStar_le_on {a b N : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hN : 0 < N) :
    ∃ Δ₀ > 0, ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ C₀ > 0, ∃ C₁ > 0,
      ∀ Γ ∈ Set.Icc a b, ∀ n ≥ n₀, ∀ Δ, 0 ≤ Δ → Δ ≤ Δ₀ →
        ∀ y ∈ typicalOutputSet n Γ N Δ,
          |Real.log (qccDensity n (√((n : ℝ) * Γ)) N y / qStarDensity n Γ N y)| ≤
            C₀ * Real.log (n : ℝ) + C₁ * ((n : ℝ) * Δ ^ 2) := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨C_bes, hC_bes_pos, hbes⟩ := besselI_log_error_on ha hab hN
  have hres_nn := debyeResBound_nonneg b N
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog6_pos : 0 < Real.log (6 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨(a + N) / 2, by positivity, 6, by omega,
    |Real.log (√(2 * Real.pi))| + 1 + C_bes +
      (Real.log 2 + 3 / 2 + debyeResBound b N) / Real.log 6 + 2, by positivity,
    b ^ 2 / (2 * N ^ 4) + 1, by positivity,
    fun Γ hΓ n hn Δ _ hΔ y hy ↦
      abs_log_qccDensity_div_qStar_pointwise ha hab hN hbes hΓ hn hΔ hy⟩

/-- Pointwise `qccDensity / qStarDensity` log-ratio bound: explicit constants `(Δ₀, n₀, C₀, C₁)`
bounding `|log (qccDensity n (√(n * Γ)) N y / qStarDensity n Γ N y)|` for every
`y ∈ typicalOutputSet n Γ N Δ`. -/
theorem exists_abs_log_qccDensity_div_qStar_le {Γ N : ℝ} (hΓ : 0 < Γ) (hN : 0 < N) :
    ∃ Δ₀ > 0, ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ C₀ > 0, ∃ C₁ > 0,
      ∀ n ≥ n₀, ∀ Δ, 0 ≤ Δ → Δ ≤ Δ₀ →
        ∀ y ∈ typicalOutputSet n Γ N Δ,
          |Real.log (qccDensity n (√((n : ℝ) * Γ)) N y / qStarDensity n Γ N y)| ≤
            C₀ * Real.log (n : ℝ) + C₁ * ((n : ℝ) * Δ ^ 2) := by
  obtain ⟨Δ₀, hΔ₀, n₀, hn₀, C₀, hC₀, C₁, hC₁, hbd⟩ :=
    exists_abs_log_qccDensity_div_qStar_le_on hΓ le_rfl hN
  exact ⟨Δ₀, hΔ₀, n₀, hn₀, C₀, hC₀, C₁, hC₁,
    fun n hn Δ hΔ0 hΔ y hy ↦ hbd Γ ⟨le_rfl, le_rfl⟩ n hn Δ hΔ0 hΔ y hy⟩

/-- Uniform `IsMultiBigO` log-ratio bound comparing sphere-induced output density `qccDensity` to
isotropic Gaussian `qStarDensity` on `typicalOutputSet n Γ N Δ`: the supremum of
`|log (qccDensity n (√(n * Γ)) N y / qStarDensity n Γ N y)|` is `O(log n, n * Δ ^ 2)`. -/
theorem isMultiBigO_sup_abs_log_qccDensity_div_qStar {Γ N : ℝ} (hΓ : 0 < Γ) (hN : 0 < N) :
    IsMultiBigO
      (fun _ Δ n ↦ if 0 ≤ Δ then
        sSup ((fun y ↦ |Real.log (qccDensity n (√((n : ℝ) * Γ)) N y /
          qStarDensity n Γ N y)|) '' typicalOutputSet n Γ N Δ)
        else 0)
      ![fun _ _ n ↦ Real.log (n : ℝ), fun _ Δ n ↦ (n : ℝ) * Δ ^ 2] := by
  obtain ⟨Δ₀, hΔ₀, n₀, hn₀, C₀, hC₀, C₁, hC₁, hbd⟩ :=
    exists_abs_log_qccDensity_div_qStar_le hΓ hN
  let C : Fin 2 → ℝ := ![C₀, C₁]
  let g : Fin 2 → ℝ → ℝ → ℕ → ℝ :=
    ![fun _ _ n ↦ Real.log (n : ℝ), fun _ Δ n ↦ (n : ℝ) * Δ ^ 2]
  refine ⟨1, zero_lt_one, Δ₀, hΔ₀, max 2 n₀, by positivity, C,
    fun i ↦ by fin_cases i <;> assumption, fun n hn ε Δ _ hΔ ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left 2 n₀).trans hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hsum_eq : ∑ i : Fin 2, C i * |g i ε Δ n| =
      C₀ * Real.log (n : ℝ) + C₁ * ((n : ℝ) * Δ ^ 2) := by
    rw [Fin.sum_univ_two]
    simp only [C, g, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_of_nonneg hlog_nn, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * Δ ^ 2)]
  rw [hsum_eq]
  dsimp only
  split_ifs with hΔ0
  · let S := (fun y ↦ |Real.log (qccDensity n (√((n : ℝ) * Γ)) N y /
      qStarDensity n Γ N y)|) '' typicalOutputSet n Γ N Δ
    have hS_ne : S.Nonempty := (typicalOutputSet_nonempty (by omega) (by linarith) hΔ0).image _
    rw [abs_of_nonneg (Real.sSup_nonneg (by rintro _ ⟨y, _, rfl⟩; exact abs_nonneg _))]
    exact csSup_le hS_ne (by
      rintro _ ⟨y, hy, rfl⟩
      exact hbd n ((le_max_right _ _).trans hn) Δ hΔ0 ((le_abs_self Δ).trans hΔ) y hy)
  · rw [abs_zero]; positivity

end Papers.arxiv_2501_10953

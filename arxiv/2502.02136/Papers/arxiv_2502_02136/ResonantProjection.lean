module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamad Al Sayed Ali, Stéphane Balac,
   Germain Bourcier, Gabriel Caloz, Monique Dauge, Arnaud Fernandez, Olivier Llopis, Fabrice
   Mahé, "Numerical simulation of Lugiato-Lefever equation for Kerr combs generation in
   Fabry-Perot resonators", arXiv:2502.02136 (v2), https://arxiv.org/abs/2502.02136v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02136.FourierEstimates
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Resonant Two-Mode Cubic Fourier Projection for the FP-LLE

This module isolates the explicit Fourier projections of the Kerr cubic nonlinearity
$|\psi_{\mathrm{res}}|^2 \psi_{\mathrm{res}}$ for a two-mode resonant ansatz
$\psi_{\mathrm{res}}(\theta) = a e^{i n_0 \theta} + b e^{-i n_0 \theta}$ with $n_0 \ge 2$ on
$[-\pi, \pi]$, extracting the $\pm n_0$ resonant modes needed for the side-2 triviality proof of
Proposition `prop:1443`.

## Main declarations

- `resonant_cubic_coeff_plus`: projection of $|\psi_{\mathrm{res}}|^2 \psi_{\mathrm{res}}$ onto
  mode $+n_0$, yielding $(|a|^2 + 2|b|^2) a$.
- `resonant_cubic_coeff_minus`: projection of $|\psi_{\mathrm{res}}|^2 \psi_{\mathrm{res}}$ onto
  mode $-n_0$, yielding $(2|a|^2 + |b|^2) b$.

## Source correspondence

- `article_1.tex` (`arXiv:2502.02136v2`), Section 2.4,
  Proposition `prop:1443`.
-/

public section

namespace Papers.arxiv_2502_02136

open Complex Real intervalIntegral MeasureTheory

private lemma resonant_cubic_alg_plus (a b e : ℂ) (he : e * star e = 1) :
    star e * ((a * e + b * star e) * (star a * star e + star b * e) * (a * e + b * star e)) =
      (a * star a + 2 * (b * star b)) * a +
      (2 * (a * star a) + b * star b) * b * star e ^ 2 +
      a ^ 2 * star b * e ^ 2 +
      star a * b ^ 2 * star e ^ 4 := by
  calc
    star e * ((a * e + b * star e) * (star a * star e + star b * e) * (a * e + b * star e))
      = (a * star a + 2 * (b * star b)) * a * (e * star e) ^ 2 +
        (2 * (a * star a) + b * star b) * b * (e * star e) * star e ^ 2 +
        a ^ 2 * star b * (e * star e) * e ^ 2 +
        star a * b ^ 2 * star e ^ 4 := by ring
    _ = (a * star a + 2 * (b * star b)) * a +
        (2 * (a * star a) + b * star b) * b * star e ^ 2 +
        a ^ 2 * star b * e ^ 2 +
        star a * b ^ 2 * star e ^ 4 := by rw [he]; ring

private lemma resonant_cubic_alg_minus (a b e : ℂ) (he : e * star e = 1) :
    e * ((a * e + b * star e) * (star a * star e + star b * e) * (a * e + b * star e)) =
      (2 * (a * star a) + b * star b) * b +
      (a * star a + 2 * (b * star b)) * a * e ^ 2 +
      a ^ 2 * star b * e ^ 4 +
      star a * b ^ 2 * star e ^ 2 := by
  calc
    e * ((a * e + b * star e) * (star a * star e + star b * e) * (a * e + b * star e))
      = (2 * (a * star a) + b * star b) * b * (e * star e) ^ 2 +
        (a * star a + 2 * (b * star b)) * a * (e * star e) * e ^ 2 +
        a ^ 2 * star b * e ^ 4 +
        star a * b ^ 2 * (e * star e) * star e ^ 2 := by ring
    _ = (2 * (a * star a) + b * star b) * b +
        (a * star a + 2 * (b * star b)) * a * e ^ 2 +
        a ^ 2 * star b * e ^ 4 +
        star a * b ^ 2 * star e ^ 2 := by rw [he]; ring

private lemma fourier_four_mode_avg (c₀ c₁ c₂ c₃ : ℂ) {k₁ k₂ k₃ : ℤ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ θ : ℝ in -Real.pi..Real.pi,
      (c₀ + c₁ * fourier k₁ (θ : AddCircle (Real.pi - -Real.pi)) +
        c₂ * fourier k₂ (θ : AddCircle (Real.pi - -Real.pi)) +
        c₃ * fourier k₃ (θ : AddCircle (Real.pi - -Real.pi))) = c₀ := by
  have hT : Real.pi - -Real.pi = 2 * Real.pi := by ring
  have h2pi_c : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hf_cont : ∀ k : ℤ, Continuous (fun θ : ℝ ↦
      fourier k (θ : AddCircle (Real.pi - -Real.pi))) :=
    fun k ↦ (map_continuous _).comp (AddCircle.continuous_mk' _)
  have hint_zero : ∀ k : ℤ, k ≠ 0 → ∀ c : ℂ,
      (∫ θ : ℝ in -Real.pi..Real.pi,
        c * fourier k (θ : AddCircle (Real.pi - -Real.pi))) = 0 := fun k hk c ↦ by
    rw [intervalIntegral.integral_const_mul, integral_fourier_eq_zero hk, mul_zero]
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ c₀) MeasureTheory.volume (-Real.pi) Real.pi :=
    continuous_const.intervalIntegrable _ _
  have hi1 : IntervalIntegrable
      (fun θ : ℝ ↦ c₁ * fourier k₁ (θ : AddCircle (Real.pi - -Real.pi)))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    (continuous_const.mul (hf_cont k₁)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ : ℝ ↦ c₂ * fourier k₂ (θ : AddCircle (Real.pi - -Real.pi)))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    (continuous_const.mul (hf_cont k₂)).intervalIntegrable _ _
  have hi3 : IntervalIntegrable
      (fun θ : ℝ ↦ c₃ * fourier k₃ (θ : AddCircle (Real.pi - -Real.pi)))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    (continuous_const.mul (hf_cont k₃)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
    intervalIntegral.integral_add (hi0.add hi1) hi2,
    intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const,
    hint_zero k₁ hk₁, hint_zero k₂ hk₂, hint_zero k₃ hk₃,
    hT, Complex.real_smul, add_zero, add_zero, add_zero]
  push_cast
  field_simp [h2pi_c]

/-- Explicit Fourier projection of $|\psi_{\mathrm{res}}|^2 \psi_{\mathrm{res}}$ onto the
positive resonant mode $+n_0$ ($n_0 \ge 2$) for the two-mode ansatz
$\psi_{\mathrm{res}}(\theta) = a e^{i n_0 \theta} + b e^{-i n_0 \theta}$, yielding
$(|a|^2 + 2|b|^2) a$. -/
lemma resonant_cubic_coeff_plus (a b : ℂ) {n₀ : ℤ} (hn₀ : 2 ≤ n₀) :
    let ψ_res : ℝ → ℂ := fun θ ↦
      a * fourier n₀ (θ : AddCircle (Real.pi - -Real.pi)) +
      b * fourier (-n₀) (θ : AddCircle (Real.pi - -Real.pi))
    fourierCoeffOnPeriodic (fun θ ↦ ((‖ψ_res θ‖ ^ 2 : ℝ) : ℂ) * ψ_res θ) n₀ =
      (((‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 : ℝ) : ℂ) * a) := by
  intro ψ_res
  rw [fourierCoeffOnPeriodic_eq_integral]
  have ha_star : ((‖a‖ ^ 2 : ℝ) : ℂ) = a * star a := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hb_star : ((‖b‖ ^ 2 : ℝ) : ℂ) = b * star b := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hpoint :
      (fun θ : ℝ ↦
        fourier (-n₀) (θ : AddCircle (Real.pi - -Real.pi)) *
          (((‖ψ_res θ‖ ^ 2 : ℝ) : ℂ) * ψ_res θ)) =
      fun θ : ℝ ↦
        (((‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 : ℝ) : ℂ) * a) +
        (((2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) * b) *
          fourier (-2 * n₀) (θ : AddCircle (Real.pi - -Real.pi)) +
        (a ^ 2 * star b) *
          fourier (2 * n₀) (θ : AddCircle (Real.pi - -Real.pi)) +
        (star a * b ^ 2) *
          fourier (-4 * n₀) (θ : AddCircle (Real.pi - -Real.pi)) := by
    ext θ
    set e : ℂ := fourier n₀ (θ : AddCircle (Real.pi - -Real.pi))
    have he_inv : fourier (-n₀) (θ : AddCircle (Real.pi - -Real.pi)) = star e := by
      dsimp only [e]; exact fourier_neg
    have he_mul : e * star e = 1 := by
      rw [← he_inv]; dsimp only [e]; rw [← fourier_add, add_neg_cancel, fourier_zero]
    have he_neg2 : fourier (-2 * n₀) (θ : AddCircle (Real.pi - -Real.pi)) = star e ^ 2 := by
      rw [show (-2 * n₀ : ℤ) = -n₀ + -n₀ by ring, fourier_add, he_inv]; ring
    have he_pos2 : fourier (2 * n₀) (θ : AddCircle (Real.pi - -Real.pi)) = e ^ 2 := by
      rw [show (2 * n₀ : ℤ) = n₀ + n₀ by ring, fourier_add]; dsimp only [e]; ring
    have he_neg4 : fourier (-4 * n₀) (θ : AddCircle (Real.pi - -Real.pi)) = star e ^ 4 := by
      rw [show (-4 * n₀ : ℤ) = (-2 * n₀) + (-2 * n₀) by ring, fourier_add, he_neg2]; ring
    have hnorm_sq : ((‖ψ_res θ‖ ^ 2 : ℝ) : ℂ) = ψ_res θ * star (ψ_res θ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hψ_eq : ψ_res θ = a * e + b * star e := by dsimp only [ψ_res, e]; rw [he_inv]
    have hψ_star : star (ψ_res θ) = star a * star e + star b * e := by
      rw [hψ_eq, star_add, star_mul, star_mul, star_star]; ring
    rw [he_inv, hnorm_sq, hψ_star, hψ_eq, he_neg2, he_pos2, he_neg4,
      resonant_cubic_alg_plus a b e he_mul]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, ha_star, hb_star]
  rw [hpoint]
  exact fourier_four_mode_avg _ _ _ _ (by omega) (by omega) (by omega)

/-- Explicit Fourier projection of $|\psi_{\mathrm{res}}|^2 \psi_{\mathrm{res}}$ onto the
negative resonant mode $-n_0$ ($n_0 \ge 2$) for the two-mode ansatz
$\psi_{\mathrm{res}}(\theta) = a e^{i n_0 \theta} + b e^{-i n_0 \theta}$, yielding
$(2|a|^2 + |b|^2) b$. -/
lemma resonant_cubic_coeff_minus (a b : ℂ) {n₀ : ℤ} (hn₀ : 2 ≤ n₀) :
    let ψ_res : ℝ → ℂ := fun θ ↦
      a * fourier n₀ (θ : AddCircle (Real.pi - -Real.pi)) +
      b * fourier (-n₀) (θ : AddCircle (Real.pi - -Real.pi))
    fourierCoeffOnPeriodic (fun θ ↦ ((‖ψ_res θ‖ ^ 2 : ℝ) : ℂ) * ψ_res θ) (-n₀) =
      (((2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) * b) := by
  intro ψ_res
  rw [fourierCoeffOnPeriodic_eq_integral]
  have ha_star : ((‖a‖ ^ 2 : ℝ) : ℂ) = a * star a := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hb_star : ((‖b‖ ^ 2 : ℝ) : ℂ) = b * star b := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hpoint :
      (fun θ : ℝ ↦
        fourier (-(-n₀)) (θ : AddCircle (Real.pi - -Real.pi)) *
          (((‖ψ_res θ‖ ^ 2 : ℝ) : ℂ) * ψ_res θ)) =
      fun θ : ℝ ↦
        (((2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) * b) +
        (((‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 : ℝ) : ℂ) * a) *
          fourier (2 * n₀) (θ : AddCircle (Real.pi - -Real.pi)) +
        (a ^ 2 * star b) *
          fourier (4 * n₀) (θ : AddCircle (Real.pi - -Real.pi)) +
        (star a * b ^ 2) *
          fourier (-2 * n₀) (θ : AddCircle (Real.pi - -Real.pi)) := by
    ext θ
    set e : ℂ := fourier n₀ (θ : AddCircle (Real.pi - -Real.pi))
    have he_inv : fourier (-n₀) (θ : AddCircle (Real.pi - -Real.pi)) = star e := by
      dsimp only [e]; exact fourier_neg
    have he_mul : e * star e = 1 := by
      rw [← he_inv]; dsimp only [e]; rw [← fourier_add, add_neg_cancel, fourier_zero]
    have he_neg2 : fourier (-2 * n₀) (θ : AddCircle (Real.pi - -Real.pi)) = star e ^ 2 := by
      rw [show (-2 * n₀ : ℤ) = -n₀ + -n₀ by ring, fourier_add, he_inv]; ring
    have he_pos2 : fourier (2 * n₀) (θ : AddCircle (Real.pi - -Real.pi)) = e ^ 2 := by
      rw [show (2 * n₀ : ℤ) = n₀ + n₀ by ring, fourier_add]; dsimp only [e]; ring
    have he_pos4 : fourier (4 * n₀) (θ : AddCircle (Real.pi - -Real.pi)) = e ^ 4 := by
      rw [show (4 * n₀ : ℤ) = (2 * n₀) + (2 * n₀) by ring, fourier_add, he_pos2]; ring
    have hnorm_sq : ((‖ψ_res θ‖ ^ 2 : ℝ) : ℂ) = ψ_res θ * star (ψ_res θ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hψ_eq : ψ_res θ = a * e + b * star e := by dsimp only [ψ_res, e]; rw [he_inv]
    have hψ_star : star (ψ_res θ) = star a * star e + star b * e := by
      rw [hψ_eq, star_add, star_mul, star_mul, star_star]; ring
    rw [neg_neg, hnorm_sq, hψ_star, hψ_eq, he_neg2, he_pos2, he_pos4,
      resonant_cubic_alg_minus a b e he_mul]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, ha_star, hb_star]
  rw [hpoint]
  exact fourier_four_mode_avg _ _ _ _ (by omega) (by omega) (by omega)

end Papers.arxiv_2502_02136

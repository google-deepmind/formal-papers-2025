module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramūnas Garunkštis, Athanasios Sourmelidis,
   Jörn Steuding, "The Lindelöf Hypothesis for Zeta Zero Ordinates", arXiv:2505.14228 (v1),
   https://arxiv.org/abs/2505.14228, DOI: https://doi.org/10.1007/s11139-025-01208-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2505_14228.PrimeAsymptotics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Chebyshev

/-!
# Unconditional Lower Bound on `shiftedZetaZeroPrimeMainTerm` and Sign Disproof

This module proves unconditionally under standard Lean axioms that the prime-power main term
`shiftedZetaZeroPrimeMainTerm x y τ` strictly dominates any constant multiple of
`shiftedZetaZeroErrorBound x y τ` within the parameter domain of Theorem 2, Part 2
(`arXiv:2505.14228v1`, Section 3), and deduces a complete refutation of the `+` sign printed in
Theorem 2, Part 2.

## Main declarations

* `Papers.arxiv_2505_14228.exists_large_primeMainTerm_div_errorBound`:
  unconditional $\Omega$-lower bound showing that for every `B : ℝ` there exist `(x, y, τ)` in the
  domain `2 ≤ x ≤ y ≤ K_y * x`, `c * x * log 2 ≤ τ ≤ K_τ * x * log x` satisfying
  `B * shiftedZetaZeroErrorBound x y τ < ‖shiftedZetaZeroPrimeMainTerm x y τ‖`.
* `Papers.arxiv_2505_14228.not_theorem2_part2_plus_sign`,
  `Papers.arxiv_2505_14228.not_theorem2_part2_plus_sign_concrete`:
  unconditional disproofs of the `‖shiftedZetaZeroSum x y τ - shiftedZetaZeroPrimeMainTerm x y τ‖ ≤`
  `C * shiftedZetaZeroErrorBound x y τ` statement printed in Theorem 2, Part 2 (in general and at
  concrete parameters `c = 1 / 2`, `K_y = 2`, `K_τ = 1`).

## Source correspondence

- `arXiv_version.tex` (`arXiv:2505.14228v1`):
  - Section 1 (lines 142–148) and Section 3 (Eq. (16), line 337;
    Eq. (17), lines 362–402): $\Omega$-lower bound on
    `shiftedZetaZeroPrimeMainTerm` and refutation of the positive sign in Theorem 2, Part 2.
-/

public section

namespace Papers.arxiv_2505_14228

open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators Interval

/-! ### 1. Fejér Kernel Integrals and $L^2$ Lower Bound -/

private lemma integral_fejer_real {L : ℝ} (hL : 0 < L) :
    ∫ u in (-L)..L, (1 - |u| / L) = L := by
  have hint : Continuous (fun u : ℝ ↦ 1 - |u| / L) :=
    continuous_const.sub (continuous_abs.div_const L)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.intervalIntegrable (μ := volume) (-L) 0) (hint.intervalIntegrable (μ := volume) 0 L)
  have hleft : ∫ u in (-L)..0, (1 - |u| / L) = L / 2 := by
    have hcongr : ∫ u in (-L)..0, (1 - |u| / L) = ∫ u in (-L)..0, (1 + u / L) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hu
      rw [abs_of_nonpos hu.2]; ring
    rw [hcongr]
    have hderiv : ∀ u ∈ Set.uIcc (-L) 0,
        HasDerivAt (fun t : ℝ ↦ t + t ^ 2 / (2 * L)) (1 + u / L) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * L)) (2 * u / (2 * L)) u := by
        simpa using (hasDerivAt_pow 2 u).div_const (2 * L)
      refine (h1.add h2).congr_deriv ?_
      field_simp [hL.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.add (continuous_id.div_const L)).intervalIntegrable (-L) 0)]
    field_simp [hL.ne']; ring
  have hright : ∫ u in 0..L, (1 - |u| / L) = L / 2 := by
    have hcongr : ∫ u in 0..L, (1 - |u| / L) = ∫ u in 0..L, (1 - u / L) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hL.le] at hu
      rw [abs_of_nonneg hu.1]
    rw [hcongr]
    have hderiv : ∀ u ∈ Set.uIcc 0 L,
        HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / (2 * L)) (1 - u / L) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * L)) (2 * u / (2 * L)) u := by
        simpa using (hasDerivAt_pow 2 u).div_const (2 * L)
      refine (h1.sub h2).congr_deriv ?_
      field_simp [hL.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub (continuous_id.div_const L)).intervalIntegrable 0 L)]
    field_simp [hL.ne']; ring
  linarith

private lemma norm_integral_fejer_exp_le {L θ : ℝ} (hL : 0 < L) (hθ : θ ≠ 0) :
    ‖∫ u in (-L)..L, ((1 - |u| / L : ℝ) : ℂ) * Complex.exp (I * (θ : ℂ) * (u : ℂ))‖ ≤
      4 / (L * θ ^ 2) := by
  have hint : Continuous (fun u : ℝ ↦
      ((1 - |u| / L : ℝ) : ℂ) * Complex.exp (I * (θ : ℂ) * (u : ℂ))) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_abs.div_const L))).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.intervalIntegrable (μ := volume) (-L) 0) (hint.intervalIntegrable (μ := volume) 0 L)
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  have hIθ : I * (θ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hθc
  have hLθ2 : (L : ℂ) * (θ : ℂ) ^ 2 ≠ 0 := mul_ne_zero hLc (pow_ne_zero 2 hθc)
  have hcexp : ∀ u : ℝ,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (I * (θ : ℂ) * (t : ℂ)))
        (Complex.exp (I * (θ : ℂ) * (u : ℂ)) * (I * (θ : ℂ))) u := fun u ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ I * (θ : ℂ) * (t : ℂ)) (I * (θ : ℂ)) u := by
      simpa using (hasDerivAt_id u).ofReal_comp.const_mul (I * (θ : ℂ))
    exact (Complex.hasDerivAt_exp _).comp u hlin
  have hleft : ∫ u in (-L)..0,
      ((1 - |u| / L : ℝ) : ℂ) * Complex.exp (I * (θ : ℂ) * (u : ℂ)) =
      (1 - Complex.exp (-(I * (θ : ℂ) * (L : ℂ)))) / ((L : ℂ) * (θ : ℂ) ^ 2) +
        1 / (I * (θ : ℂ)) := by
    have hcongr : ∫ u in (-L)..0,
          ((1 - |u| / L : ℝ) : ℂ) * Complex.exp (I * (θ : ℂ) * (u : ℂ)) =
        ∫ u in (-L)..0, ((1 + u / L : ℝ) : ℂ) * Complex.exp (I * (θ : ℂ) * (u : ℂ)) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hu
      rw [abs_of_nonpos hu.2, neg_div, sub_neg_eq_add]
    rw [hcongr]
    let F : ℝ → ℂ := fun t ↦
      (((1 + t / L : ℝ) : ℂ) / (I * (θ : ℂ)) + 1 / ((L : ℂ) * (θ : ℂ) ^ 2)) *
        Complex.exp (I * (θ : ℂ) * (t : ℂ))
    have hderiv : ∀ u ∈ Set.uIcc (-L) 0,
        HasDerivAt F (((1 + u / L : ℝ) : ℂ) * Complex.exp (I * (θ : ℂ) * (u : ℂ))) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ ↦
          ((1 + t / L : ℝ) : ℂ) / (I * (θ : ℂ)) + 1 / ((L : ℂ) * (θ : ℂ) ^ 2))
          (((L⁻¹ : ℝ) : ℂ) / (I * (θ : ℂ))) u := by
        have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t / L) L⁻¹ u :=
          ((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).div_const L)).congr_deriv
            (by ring)
        exact ((hlin.ofReal_comp).div_const (I * (θ : ℂ))).add_const _
      refine (h1.mul (hcexp u)).congr_deriv ?_
      have hsq : I ^ 2 = (-1 : ℂ) := Complex.I_sq
      simp only [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div]
      field_simp [hLc, hθc, hIθ]
      linear_combination hsq
    have hint_l : Continuous (fun t : ℝ ↦
        ((1 + t / L : ℝ) : ℂ) * Complex.exp (I * (θ : ℂ) * (t : ℂ))) :=
      (Complex.continuous_ofReal.comp (continuous_const.add (continuous_id.div_const L))).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_l.intervalIntegrable (-L) 0)]
    dsimp [F]
    have h0 : 1 + (0 : ℝ) / L = 1 := by ring
    have hL0 : 1 + (-L) / L = 0 := by field_simp [hL.ne']; ring
    rw [h0, hL0, Complex.ofReal_zero, Complex.ofReal_one, zero_div, zero_add,
      mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_neg, mul_neg]
    field_simp [hIθ, hLθ2]
    ring
  have hright : ∫ u in 0..L,
      ((1 - |u| / L : ℝ) : ℂ) * Complex.exp (I * (θ : ℂ) * (u : ℂ)) =
      (1 - Complex.exp (I * (θ : ℂ) * (L : ℂ))) / ((L : ℂ) * (θ : ℂ) ^ 2) -
        1 / (I * (θ : ℂ)) := by
    have hcongr : ∫ u in 0..L,
          ((1 - |u| / L : ℝ) : ℂ) * Complex.exp (I * (θ : ℂ) * (u : ℂ)) =
        ∫ u in 0..L, ((1 - u / L : ℝ) : ℂ) * Complex.exp (I * (θ : ℂ) * (u : ℂ)) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hL.le] at hu
      rw [abs_of_nonneg hu.1]
    rw [hcongr]
    let F : ℝ → ℂ := fun t ↦
      (((1 - t / L : ℝ) : ℂ) / (I * (θ : ℂ)) - 1 / ((L : ℂ) * (θ : ℂ) ^ 2)) *
        Complex.exp (I * (θ : ℂ) * (t : ℂ))
    have hderiv : ∀ u ∈ Set.uIcc 0 L,
        HasDerivAt F (((1 - u / L : ℝ) : ℂ) * Complex.exp (I * (θ : ℂ) * (u : ℂ))) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ ↦
          ((1 - t / L : ℝ) : ℂ) / (I * (θ : ℂ)) - 1 / ((L : ℂ) * (θ : ℂ) ^ 2))
          (((-(L⁻¹) : ℝ) : ℂ) / (I * (θ : ℂ))) u := by
        have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t / L) (-(L⁻¹)) u :=
          ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).div_const L)).congr_deriv
            (by ring)
        exact ((hlin.ofReal_comp).div_const (I * (θ : ℂ))).sub_const _
      refine (h1.mul (hcexp u)).congr_deriv ?_
      have hsq : I ^ 2 = (-1 : ℂ) := Complex.I_sq
      simp only [Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_div]
      field_simp [hLc, hθc, hIθ]
      linear_combination -hsq
    have hint_r : Continuous (fun t : ℝ ↦
        ((1 - t / L : ℝ) : ℂ) * Complex.exp (I * (θ : ℂ) * (t : ℂ))) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_id.div_const L))).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_r.intervalIntegrable 0 L)]
    dsimp [F]
    have h0 : 1 - (0 : ℝ) / L = 1 := by ring
    have hL0 : 1 - L / L = 0 := by field_simp [hL.ne']; ring
    rw [h0, hL0, Complex.ofReal_zero, Complex.ofReal_one, zero_div, zero_sub,
      mul_zero, Complex.exp_zero, mul_one]
    field_simp [hIθ, hLθ2]
    ring
  have heq : ∫ u in (-L)..L,
      ((1 - |u| / L : ℝ) : ℂ) * Complex.exp (I * (θ : ℂ) * (u : ℂ)) =
      (2 - Complex.exp (I * (θ : ℂ) * (L : ℂ)) -
        Complex.exp (-(I * (θ : ℂ) * (L : ℂ)))) / ((L : ℂ) * (θ : ℂ) ^ 2) := by
    rw [← hsplit, hleft, hright]
    ring
  rw [heq, norm_div]
  have hnum : ‖(2 : ℂ) - Complex.exp (I * (θ : ℂ) * (L : ℂ)) -
      Complex.exp (-(I * (θ : ℂ) * (L : ℂ)))‖ ≤ 4 := by
    have he1 : ‖Complex.exp (I * (θ : ℂ) * (L : ℂ))‖ = 1 := by
      rw [show I * (θ : ℂ) * (L : ℂ) = ((θ * L : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have he2 : ‖Complex.exp (-(I * (θ : ℂ) * (L : ℂ)))‖ = 1 := by
      rw [show -(I * (θ : ℂ) * (L : ℂ)) = ((-(θ * L) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    calc ‖(2 : ℂ) - Complex.exp (I * (θ : ℂ) * (L : ℂ)) -
          Complex.exp (-(I * (θ : ℂ) * (L : ℂ)))‖
        ≤ ‖(2 : ℂ) - Complex.exp (I * (θ : ℂ) * (L : ℂ))‖ +
            ‖Complex.exp (-(I * (θ : ℂ) * (L : ℂ)))‖ := norm_sub_le _ _
      _ ≤ (‖(2 : ℂ)‖ + ‖Complex.exp (I * (θ : ℂ) * (L : ℂ))‖) +
            ‖Complex.exp (-(I * (θ : ℂ) * (L : ℂ)))‖ :=
          add_le_add_left (norm_sub_le _ _) _
      _ = 4 := by rw [Complex.norm_ofNat, he1, he2]; norm_num
  have hden : ‖(L : ℂ) * (θ : ℂ) ^ 2‖ = L * θ ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hL, sq_abs]
  rw [hden]
  exact div_le_div_of_nonneg_right hnum (by positivity)

private lemma exists_sq_norm_sum_ge_of_fejer
    (S : Finset ℕ) (a ω : ℕ → ℝ) (τ_c L δ : ℝ)
    (ha : ∀ n ∈ S, 0 ≤ a n) (hL : 0 < L) (hδ : 0 < δ)
    (hsep : ∀ m ∈ S, ∀ n ∈ S, m ≠ n → δ ≤ |ω m - ω n|) :
    ∃ u ∈ Set.Icc (-L) L,
      (∑ n ∈ S, (a n) ^ 2) - (4 / (L ^ 2 * δ ^ 2)) * (∑ n ∈ S, a n) ^ 2 ≤
        ‖∑ n ∈ S, (a n : ℂ) * Complex.exp (I * ((τ_c + u : ℝ) : ℂ) * (ω n : ℂ))‖ ^ 2 := by
  let F : ℝ → ℂ := fun u ↦
    ∑ n ∈ S, (a n : ℂ) * Complex.exp (I * ((τ_c + u : ℝ) : ℂ) * (ω n : ℂ))
  let K : ℝ → ℝ := fun u ↦ 1 - |u| / L
  have hF_cont : Continuous fun u : ℝ ↦ ‖F u‖ ^ 2 := by
    have hFc : Continuous F := by
      dsimp [F]
      classical
      have hgen : ∀ s : Finset ℕ, Continuous (fun u : ℝ ↦
          ∑ n ∈ s, (a n : ℂ) * Complex.exp (I * ((τ_c + u : ℝ) : ℂ) * (ω n : ℂ))) := by
        intro s
        refine Finset.induction_on s (by simpa using continuous_const) fun k s hk ih ↦ ?_
        have hterm : Continuous (fun u : ℝ ↦
            (a k : ℂ) * Complex.exp (I * ((τ_c + u : ℝ) : ℂ) * (ω k : ℂ))) :=
          continuous_const.mul (Complex.continuous_exp.comp
            ((continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.add continuous_id))).mul continuous_const))
        have hsum_eq : (fun u : ℝ ↦
            ∑ n ∈ insert k s, (a n : ℂ) * Complex.exp (I * ((τ_c + u : ℝ) : ℂ) * (ω n : ℂ))) =
            (fun u : ℝ ↦ (a k : ℂ) * Complex.exp (I * ((τ_c + u : ℝ) : ℂ) * (ω k : ℂ))) +
              (fun u : ℝ ↦
                ∑ n ∈ s, (a n : ℂ) * Complex.exp (I * ((τ_c + u : ℝ) : ℂ) * (ω n : ℂ))) := by
          ext u; simp only [Pi.add_apply]; exact Finset.sum_insert hk
        rw [hsum_eq]
        exact hterm.add ih
      exact hgen S
    exact (hFc.norm).pow 2
  have hK_cont : Continuous K := continuous_const.sub (continuous_abs.div_const L)
  have hK_nn : ∀ u ∈ Set.Icc (-L) L, 0 ≤ K u := fun u hu ↦ by
    dsimp [K]
    have habs : |u| ≤ L := abs_le.mpr hu
    have : |u| / L ≤ 1 := (div_le_one hL).mpr habs
    linarith
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := (isCompact_Icc (a := -L) (b := L)).exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith)) hF_cont.continuousOn
  have hmax_int : ∫ u in (-L)..L, K u * ‖F u‖ ^ 2 ≤ L * ‖F u₀‖ ^ 2 := by
    have hint1 : IntervalIntegrable (fun u ↦ K u * ‖F u‖ ^ 2) volume (-L) L :=
      (hK_cont.mul hF_cont).intervalIntegrable (-L) L
    have hint2 : IntervalIntegrable (fun u ↦ K u * ‖F u₀‖ ^ 2) volume (-L) L :=
      (hK_cont.mul continuous_const).intervalIntegrable (-L) L
    have hmono : ∫ u in (-L)..L, K u * ‖F u‖ ^ 2 ≤ ∫ u in (-L)..L, K u * ‖F u₀‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith) hint1 hint2 fun u hu ↦ ?_
      exact mul_le_mul_of_nonneg_left (hu₀_max hu) (hK_nn u hu)
    have hconst : ∫ u in (-L)..L, K u * ‖F u₀‖ ^ 2 = L * ‖F u₀‖ ^ 2 := by
      rw [intervalIntegral.integral_mul_const, integral_fejer_real hL]
    linarith
  have hexpand : ∀ u : ℝ, ((K u * ‖F u‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ S, ∑ n ∈ S,
        ((a m * a n : ℝ) : ℂ) * Complex.exp (I * (τ_c : ℂ) * ((ω m - ω n : ℝ) : ℂ)) *
          (((K u : ℝ) : ℂ) * Complex.exp (I * ((ω m - ω n : ℝ) : ℂ) * (u : ℂ))) := by
    intro u
    rw [Complex.ofReal_mul]
    have hnormSq : ((‖F u‖ ^ 2 : ℝ) : ℂ) = F u * starRingEnd ℂ (F u) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rw [hnormSq]
    have hconj : starRingEnd ℂ (F u) =
        ∑ n ∈ S, (a n : ℂ) * Complex.exp (-(I * ((τ_c + u : ℝ) : ℂ) * (ω n : ℂ))) := by
      dsimp [F]
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hconj, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hexp_mn : Complex.exp (I * ((τ_c + u : ℝ) : ℂ) * (ω m : ℂ)) *
        Complex.exp (-(I * ((τ_c + u : ℝ) : ℂ) * (ω n : ℂ))) =
        Complex.exp (I * (τ_c : ℂ) * ((ω m - ω n : ℝ) : ℂ)) *
          Complex.exp (I * ((ω m - ω n : ℝ) : ℂ) * (u : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc (K u : ℂ) * (((a m : ℂ) * Complex.exp (I * ((τ_c + u : ℝ) : ℂ) * (ω m : ℂ))) *
            ((a n : ℂ) * Complex.exp (-(I * ((τ_c + u : ℝ) : ℂ) * (ω n : ℂ)))))
        = ((a m * a n : ℝ) : ℂ) * (K u : ℂ) *
            (Complex.exp (I * ((τ_c + u : ℝ) : ℂ) * (ω m : ℂ)) *
              Complex.exp (-(I * ((τ_c + u : ℝ) : ℂ) * (ω n : ℂ)))) := by push_cast; ring
      _ = ((a m * a n : ℝ) : ℂ) * Complex.exp (I * (τ_c : ℂ) * ((ω m - ω n : ℝ) : ℂ)) *
            ((K u : ℂ) * Complex.exp (I * ((ω m - ω n : ℝ) : ℂ) * (u : ℂ))) := by
          rw [hexp_mn]; ring
  let term : ℕ → ℕ → ℂ := fun m n ↦
    ((a m * a n : ℝ) : ℂ) * Complex.exp (I * (τ_c : ℂ) * ((ω m - ω n : ℝ) : ℂ)) *
      ∫ u in (-L)..L, ((K u : ℝ) : ℂ) * Complex.exp (I * ((ω m - ω n : ℝ) : ℂ) * (u : ℂ))
  have hint_eq : ((∫ u in (-L)..L, K u * ‖F u‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ S, ∑ n ∈ S, term m n := by
    rw [← intervalIntegral.integral_ofReal]
    let g : ℕ → ℕ → ℝ → ℂ := fun m n u ↦
      ((a m * a n : ℝ) : ℂ) * Complex.exp (I * (τ_c : ℂ) * ((ω m - ω n : ℝ) : ℂ)) *
        ((K u : ℂ) * Complex.exp (I * ((ω m - ω n : ℝ) : ℂ) * (u : ℂ)))
    have hint_term : ∀ m ∈ S, ∀ n ∈ S, IntervalIntegrable (g m n) volume (-L) L := by
      intro m _ n _
      exact (continuous_const.mul ((Complex.continuous_ofReal.comp hK_cont).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)))).intervalIntegrable (-L) L
    have hint_inner : ∀ m ∈ S,
        IntervalIntegrable (fun u ↦ ∑ n ∈ S, g m n u) volume (-L) L := by
      intro m hm
      have heq : (fun u ↦ ∑ n ∈ S, g m n u) = ∑ n ∈ S, g m n := by
        ext u; simp only [Finset.sum_apply]
      rw [heq]
      exact IntervalIntegrable.sum S fun n hn ↦ hint_term m hm n hn
    have hcongr_sum : ∫ u in (-L)..L, ((K u * ‖F u‖ ^ 2 : ℝ) : ℂ) =
        ∫ u in (-L)..L, ∑ m ∈ S, ∑ n ∈ S, g m n u :=
      intervalIntegral.integral_congr fun u _ ↦ hexpand u
    rw [hcongr_sum, intervalIntegral.integral_finsetSum hint_inner]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [intervalIntegral.integral_finsetSum (hint_term m hm)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact intervalIntegral.integral_const_mul _ _
  have hint_re : ∫ u in (-L)..L, K u * ‖F u‖ ^ 2 =
      ∑ m ∈ S, ∑ n ∈ S, (term m n).re := by
    have h := congrArg Complex.re hint_eq
    simpa only [Complex.ofReal_re, Complex.re_sum] using h
  have hdiag : ∀ m ∈ S, (term m m).re = (a m) ^ 2 * L := by
    intro m _
    dsimp [term]
    simp only [sub_self, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [intervalIntegral.integral_ofReal, integral_fejer_real hL, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    ring
  have hoff : ∀ m ∈ S, ∀ n ∈ S.erase m,
      -(a m * a n * (4 / (L * δ ^ 2))) ≤ (term m n).re := by
    intro m hm n hn
    have hmem := Finset.mem_erase.mp hn
    have hne : m ≠ n := hmem.1.symm
    have hnS : n ∈ S := hmem.2
    have hgap : δ ≤ |ω m - ω n| := hsep m hm n hnS hne
    have hθ_ne : ω m - ω n ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hgap; linarith
    have hint_bd := norm_integral_fejer_exp_le hL hθ_ne
    have hgap_sq : L * δ ^ 2 ≤ L * (ω m - ω n) ^ 2 := by
      have hsq : δ ^ 2 ≤ (ω m - ω n) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ hδ.le hgap 2
      exact mul_le_mul_of_nonneg_left hsq hL.le
    have hint_bd2 :
        ‖∫ u in (-L)..L, ((K u : ℝ) : ℂ) * Complex.exp (I * ((ω m - ω n : ℝ) : ℂ) * (u : ℂ))‖ ≤
          4 / (L * δ ^ 2) :=
      hint_bd.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hgap_sq)
    have hpref_norm :
        ‖((a m * a n : ℝ) : ℂ) * Complex.exp (I * (τ_c : ℂ) * ((ω m - ω n : ℝ) : ℂ))‖ =
          a m * a n := by
      have hexp1 : ‖Complex.exp (I * (τ_c : ℂ) * ((ω m - ω n : ℝ) : ℂ))‖ = 1 := by
        rw [show I * (τ_c : ℂ) * ((ω m - ω n : ℝ) : ℂ) =
          ((τ_c * (ω m - ω n) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp1, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (ha m hm) (ha n hnS))]
    have hnorm_term : ‖term m n‖ ≤ a m * a n * (4 / (L * δ ^ 2)) := by
      dsimp [term]
      rw [norm_mul, hpref_norm]
      exact mul_le_mul_of_nonneg_left hint_bd2 (mul_nonneg (ha m hm) (ha n hnS))
    have hre_abs : |(term m n).re| ≤ ‖term m n‖ := Complex.abs_re_le_norm (term m n)
    linarith [neg_abs_le (term m n).re]
  have hsum_lb : L * (∑ n ∈ S, (a n) ^ 2) - (4 / (L * δ ^ 2)) * (∑ n ∈ S, a n) ^ 2 ≤
      ∫ u in (-L)..L, K u * ‖F u‖ ^ 2 := by
    rw [hint_re]
    have hsplit_sum : ∑ m ∈ S, ∑ n ∈ S, (term m n).re =
        (∑ m ∈ S, (a m) ^ 2 * L) + ∑ m ∈ S, ∑ n ∈ S.erase m, (term m n).re := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [← Finset.add_sum_erase S (fun n ↦ (term m n).re) hm, hdiag m hm]
    have hoff_sum : -(4 / (L * δ ^ 2)) * (∑ n ∈ S, a n) ^ 2 ≤
        ∑ m ∈ S, ∑ n ∈ S.erase m, (term m n).re := by
      have h1 : -(4 / (L * δ ^ 2)) * (∑ m ∈ S, ∑ n ∈ S.erase m, a m * a n) ≤
          ∑ m ∈ S, ∑ n ∈ S.erase m, (term m n).re := by
        calc -(4 / (L * δ ^ 2)) * (∑ m ∈ S, ∑ n ∈ S.erase m, a m * a n)
            = ∑ m ∈ S, ∑ n ∈ S.erase m, -(a m * a n * (4 / (L * δ ^ 2))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ ↦ by ring
          _ ≤ ∑ m ∈ S, ∑ n ∈ S.erase m, (term m n).re :=
              Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦ hoff m hm n hn
      have h2 : ∑ m ∈ S, ∑ n ∈ S.erase m, a m * a n ≤ (∑ n ∈ S, a n) ^ 2 := by
        calc ∑ m ∈ S, ∑ n ∈ S.erase m, a m * a n
            ≤ ∑ m ∈ S, ∑ n ∈ S, a m * a n :=
              Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.erase_subset m S) fun n hn _ ↦ mul_nonneg (ha m hm) (ha n hn)
          _ = (∑ n ∈ S, a n) ^ 2 := by
              rw [sq, Finset.sum_mul_sum]
      nlinarith [show 0 ≤ 4 / (L * δ ^ 2) by positivity]
    rw [hsplit_sum, ← Finset.sum_mul, mul_comm _ L]
    linarith
  refine ⟨u₀, hu₀_mem, ?_⟩
  have hmul : L * ((∑ n ∈ S, (a n) ^ 2) - (4 / (L ^ 2 * δ ^ 2)) * (∑ n ∈ S, a n) ^ 2) ≤
      L * ‖F u₀‖ ^ 2 := by
    have heqL : L * ((∑ n ∈ S, (a n) ^ 2) - (4 / (L ^ 2 * δ ^ 2)) * (∑ n ∈ S, a n) ^ 2) =
        L * (∑ n ∈ S, (a n) ^ 2) - (4 / (L * δ ^ 2)) * (∑ n ∈ S, a n) ^ 2 := by
      field_simp [hL.ne', hδ.ne']
    linarith
  exact le_of_mul_le_mul_left hmul hL

/-! ### 2. Chebyshev Diagonal Lower Bound and Frequency Separation -/

private lemma chebyshev_theta_diff_ge {M : ℕ} (hM : 100 ≤ M) :
    (Real.log 2 / 2) * (M ^ 3 : ℝ) ≤
      Chebyshev.theta ((M ^ 3 : ℕ) : ℝ) - Chebyshev.theta ((M ^ 2 : ℕ) : ℝ) := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hM100 : (100 : ℝ) ≤ M := by exact_mod_cast hM
  have hge := Chebyshev.theta_ge (M ^ 3)
  have hle := Chebyshev.theta_le_log4_mul_x (x := ((M ^ 2 : ℕ) : ℝ)) (Nat.cast_nonneg _)
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : (Real.exp (1 / 2 : ℝ)) ^ (2 : ℕ) = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    exact (Real.lt_log_iff_exp_lt two_pos).mpr
      (by nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]) |>.le
  have hlog2_lt1 : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp two_pos).mpr (by linarith [Real.exp_one_gt_d9])
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog_add1 : Real.log (((M ^ 3 : ℕ) : ℝ) + 1) ≤ 3 * (M : ℝ) := by
    have hle1 : ((M ^ 3 : ℕ) : ℝ) + 1 ≤ ((M : ℝ) + 1) ^ 3 := by
      push_cast; nlinarith
    calc Real.log (((M ^ 3 : ℕ) : ℝ) + 1)
        ≤ Real.log (((M : ℝ) + 1) ^ 3) := Real.log_le_log (by positivity) hle1
      _ = 3 * Real.log ((M : ℝ) + 1) := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * (M : ℝ) := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < (M : ℝ) + 1)]
  have hsqrt_M3 : Real.sqrt ((M ^ 3 : ℕ) : ℝ) = (M : ℝ) * Real.sqrt (M : ℝ) := by
    push_cast
    rw [show (M : ℝ) ^ 3 = (M : ℝ) ^ 2 * (M : ℝ) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by linarith)]
  have hlog_M3 : Real.log ((M ^ 3 : ℕ) : ℝ) ≤ 6 * Real.sqrt (M : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hsq : (M : ℝ) = (Real.sqrt (M : ℝ)) ^ 2 := (Real.sq_sqrt (by linarith)).symm
    have h1 : Real.log (M : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
      calc Real.log (M : ℝ) = Real.log ((Real.sqrt (M : ℝ)) ^ 2) := by rw [← hsq]
        _ = 2 * Real.log (Real.sqrt (M : ℝ)) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * (Real.sqrt (M : ℝ) - 1) := by linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
        _ ≤ 2 * Real.sqrt (M : ℝ) := by linarith
    push_cast
    rw [Real.log_pow]; norm_num; linarith
  have hmid : 2 * Real.sqrt ((M ^ 3 : ℕ) : ℝ) * Real.log ((M ^ 3 : ℕ) : ℝ) ≤
      12 * (M : ℝ) ^ 2 := by
    rw [hsqrt_M3]
    calc 2 * ((M : ℝ) * Real.sqrt (M : ℝ)) * Real.log ((M ^ 3 : ℕ) : ℝ)
        ≤ 2 * ((M : ℝ) * Real.sqrt (M : ℝ)) * (6 * Real.sqrt (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_M3 (by positivity)
      _ = 12 * (M : ℝ) * (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) := by ring
      _ = 12 * (M : ℝ) ^ 2 := by rw [Real.mul_self_sqrt (by linarith)]; ring
  have hM_le_M2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hsub_le : Real.log (((M ^ 3 : ℕ) : ℝ) + 1) +
      2 * Real.sqrt ((M ^ 3 : ℕ) : ℝ) * Real.log ((M ^ 3 : ℕ) : ℝ) +
      Real.log 4 * ((M ^ 2 : ℕ) : ℝ) ≤ (Real.log 2 / 2) * (M : ℝ) ^ 3 := by
    have hlog2_pow : 2 * Real.log 2 * (M : ℝ) ^ 2 ≤ 2 * (M : ℝ) ^ 2 := by nlinarith
    have h17 : Real.log (((M ^ 3 : ℕ) : ℝ) + 1) +
        2 * Real.sqrt ((M ^ 3 : ℕ) : ℝ) * Real.log ((M ^ 3 : ℕ) : ℝ) +
        Real.log 4 * ((M ^ 2 : ℕ) : ℝ) ≤ 17 * (M : ℝ) ^ 2 := by
      push_cast at hmid hlog_add1 ⊢
      rw [hlog4_eq]
      linarith only [hlog_add1, hM_le_M2, hmid, hlog2_pow]
    have hdom : 17 * (M : ℝ) ^ 2 ≤ (Real.log 2 / 2) * (M : ℝ) ^ 3 := by
      have h17_le : (17 : ℝ) ≤ (Real.log 2 / 2) * (M : ℝ) := by nlinarith
      nlinarith [sq_nonneg (M : ℝ)]
    linarith
  push_cast at hge hle hsub_le ⊢
  linarith

private lemma sum_sq_prime_diag_ge {M : ℕ} (hM : 100 ≤ M) :
    let N := M ^ 3
    let S := Finset.Icc (M ^ 2 + 1) N
    let a : ℕ → ℝ := fun n ↦
      ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ))
    (Real.log 2 / 2) / Real.log (N : ℝ) ≤ ∑ n ∈ S, (a n) ^ 2 := by
  intro N S a
  have hM2_le_N : M ^ 2 ≤ N := by
    dsimp [N]
    calc M ^ 2 = M ^ 2 * 1 := by ring
      _ ≤ M ^ 2 * M := Nat.mul_le_mul_left _ (by omega)
      _ = M ^ 3 := by ring
  have hN2 : 2 ≤ N := by
    dsimp [N]; nlinarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have htheta_diff :
      Chebyshev.theta (N : ℝ) - Chebyshev.theta ((M ^ 2 : ℕ) : ℝ) =
        ∑ p ∈ S with p.Prime, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
      Nat.floor_natCast]
    have hdisj : Disjoint ((Finset.Icc 0 (M ^ 2)).filter Nat.Prime) (S.filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_filter, Finset.mem_Icc, S] at hn1 hn2
      omega
    have hunion : (Finset.Icc 0 N).filter Nat.Prime =
        (Finset.Icc 0 (M ^ 2)).filter Nat.Prime ∪ S.filter Nat.Prime := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, S]
      constructor
      · rintro ⟨⟨h0, hN⟩, hp⟩
        by_cases hm : n ≤ M ^ 2
        · exact Or.inl ⟨⟨h0, hm⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, hN⟩, hp⟩
      · rintro (⟨⟨h0, hm⟩, hp⟩ | ⟨⟨_, hN⟩, hp⟩)
        · exact ⟨⟨h0, hm.trans hM2_le_N⟩, hp⟩
        · exact ⟨⟨Nat.zero_le n, hN⟩, hp⟩
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  have hprime_sq : ∀ p ∈ S.filter Nat.Prime,
      Real.log (p : ℝ) / ((N : ℝ) * Real.log (N : ℝ)) ≤ (a p) ^ 2 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_prime : p.Prime := hp.2
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hp_pos : (0 : ℝ) < p := by positivity
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
    have hap : a p = ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      dsimp [a]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
      field_simp [hlogp_pos.ne']
    have hap_sq : (a p) ^ 2 = (p : ℝ)⁻¹ := by
      rw [hap, inv_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hp_pos.le]
    rw [hap_sq]
    have hpN : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hp.1.2
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hp_pos hpN
    have h1 : (N : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ := inv_anti₀ hp_pos hpN
    have h2 : Real.log (p : ℝ) / ((N : ℝ) * Real.log (N : ℝ)) ≤ (N : ℝ)⁻¹ := by
      rw [div_le_iff₀ (mul_pos (by positivity) hlogN_pos)]
      calc Real.log (p : ℝ) ≤ Real.log (N : ℝ) := hlogp_le
        _ = (N : ℝ)⁻¹ * ((N : ℝ) * Real.log (N : ℝ)) := by
            field_simp [(by positivity : (N : ℝ) ≠ 0)]
    exact h2.trans h1
  have hsum_ge : ∑ p ∈ S with p.Prime, Real.log (p : ℝ) / ((N : ℝ) * Real.log (N : ℝ)) ≤
      ∑ n ∈ S, (a n) ^ 2 := by
    calc ∑ p ∈ S with p.Prime, Real.log (p : ℝ) / ((N : ℝ) * Real.log (N : ℝ))
        ≤ ∑ p ∈ S with p.Prime, (a p) ^ 2 := Finset.sum_le_sum hprime_sq
      _ ≤ ∑ n ∈ S, (a n) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have htheta_lb := chebyshev_theta_diff_ge hM
  rw [show (M ^ 3 : ℝ) = ((N : ℕ) : ℝ) by dsimp [N]; push_cast; ring] at htheta_lb
  rw [htheta_diff] at htheta_lb
  calc (Real.log 2 / 2) / Real.log (N : ℝ)
      = ((Real.log 2 / 2) * (N : ℝ)) / ((N : ℝ) * Real.log (N : ℝ)) := by
        field_simp [(by positivity : (N : ℝ) ≠ 0), hlogN_pos.ne']
    _ ≤ (∑ p ∈ S with p.Prime, Real.log (p : ℝ)) / ((N : ℝ) * Real.log (N : ℝ)) :=
        div_le_div_of_nonneg_right htheta_lb (by positivity)
    _ = ∑ p ∈ S with p.Prime, Real.log (p : ℝ) / ((N : ℝ) * Real.log (N : ℝ)) := by
        rw [Finset.sum_div]
    _ ≤ ∑ n ∈ S, (a n) ^ 2 := hsum_ge

private lemma log_log_sep_ge {m n N : ℕ} (hm2 : 2 ≤ m) (hmn : m ≠ n) (hmN : m ≤ N) (hnN : n ≤ N)
    (hn2 : 2 ≤ n) :
    1 / ((N : ℝ) * Real.log (N : ℝ)) ≤
      |Real.log (Real.log (m : ℝ)) - Real.log (Real.log (n : ℝ))| := by
  suffices h : ∀ a b : ℕ, 2 ≤ a → a < b → b ≤ N →
      1 / ((N : ℝ) * Real.log (N : ℝ)) ≤
        Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) by
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ?_)]
      · exact h m n hm2 hlt hnN
      · exact Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < m)))
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < m))
            (by exact_mod_cast hlt.le : (m : ℝ) ≤ (n : ℝ)))
    · rw [abs_of_nonneg (sub_nonneg.mpr ?_)]
      · exact h n m hn2 hgt hmN
      · exact Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
            (by exact_mod_cast hgt.le : (n : ℝ) ≤ (m : ℝ)))
  intro a b ha2 hab hbN
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have h_log_step : 1 / (N : ℝ) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
    have ha1_le : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have ha1_N : ((a + 1 : ℕ) : ℝ) ≤ (N : ℝ) := ha1_le.trans (by exact_mod_cast hbN)
    have hlog_inv : 1 - (a : ℝ) / ((a + 1 : ℕ) : ℝ) ≤
        Real.log (((a + 1 : ℕ) : ℝ) / (a : ℝ)) := by
      have hu_pos : 0 < ((a + 1 : ℕ) : ℝ) / (a : ℝ) := by positivity
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
      rw [Real.log_inv, inv_div] at h1
      linarith
    have hdiv_eq : 1 - (a : ℝ) / ((a + 1 : ℕ) : ℝ) = 1 / ((a + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [(by positivity : (a : ℝ) + 1 ≠ 0)]; ring
    rw [hdiv_eq, Real.log_div (by positivity) ha_pos.ne'] at hlog_inv
    have h1N : 1 / (N : ℝ) ≤ 1 / ((a + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) ha1_N
    have hlogb_ge : Real.log ((a + 1 : ℕ) : ℝ) ≤ Real.log (b : ℝ) :=
      Real.log_le_log (by positivity) ha1_le
    linarith
  have h_outer : (Real.log (b : ℝ) - Real.log (a : ℝ)) / Real.log (b : ℝ) ≤
      Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) := by
    have hv_pos : 0 < Real.log (b : ℝ) / Real.log (a : ℝ) := div_pos hlogb_pos hloga_pos
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hv_pos)
    rw [Real.log_inv, inv_div, Real.log_div hlogb_pos.ne' hloga_pos.ne'] at h1
    have heq : 1 - Real.log (a : ℝ) / Real.log (b : ℝ) =
        (Real.log (b : ℝ) - Real.log (a : ℝ)) / Real.log (b : ℝ) := by
      field_simp [hlogb_pos.ne']
    linarith
  have hlogb_le : Real.log (b : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hb_pos (by exact_mod_cast hbN)
  calc 1 / ((N : ℝ) * Real.log (N : ℝ))
      = (1 / (N : ℝ)) / Real.log (N : ℝ) := by ring
    _ ≤ (Real.log (b : ℝ) - Real.log (a : ℝ)) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_right h_log_step hlogN_pos.le
    _ ≤ (Real.log (b : ℝ) - Real.log (a : ℝ)) / Real.log (b : ℝ) := by
        refine div_le_div_of_nonneg_left ?_ hlogb_pos hlogb_le
        exact sub_nonneg.mpr (Real.log_le_log ha_pos (by exact_mod_cast hab.le))
    _ ≤ Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) := h_outer

/-! ### 3. Main Theorem: Prime Main Term Dominates Error Bound -/

private lemma norm_shiftedZetaZeroPrimeMainTerm_of_range {x y τ : ℝ} {A B : ℕ}
    (hτ : 0 < τ) (hA : 2 ≤ A) (hceil : ⌈Real.exp (τ / y)⌉₊ = A)
    (hfloor : ⌊Real.exp (τ / x)⌋₊ = B) :
    ‖shiftedZetaZeroPrimeMainTerm x y τ‖ =
      (τ / (2 * π)) ^ (1 / 2 : ℝ) *
        ‖∑ n ∈ Finset.Icc A B,
          ((ArithmeticFunction.vonMangoldt n /
            ((n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)) : ℝ) : ℂ) *
            Complex.exp (I * (τ : ℂ) * (Real.log (Real.log (n : ℝ)) : ℂ))‖ := by
  rw [shiftedZetaZeroPrimeMainTerm_def, hceil, hfloor, norm_mul, norm_div, norm_mul]
  have hexp_n : ‖Complex.exp (I * ((τ : ℂ) + (π : ℂ) / 4))‖ = 1 := by
    rw [show I * ((τ : ℂ) + (π : ℂ) / 4) = ((τ + π / 4 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hτ_n : ‖(τ : ℂ) ^ ((1 / 2 : ℂ) - (τ : ℂ) * I)‖ = τ ^ (1 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hτ]; simp
  have h2pi_n : ‖(((2 * π) ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ = (2 * π) ^ (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  rw [hexp_n, one_mul, hτ_n, h2pi_n, ← Real.div_rpow hτ.le (by positivity)]
  congr 2
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn2 : 2 ≤ n := hA.trans (Finset.mem_Icc.mp hn).1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hcpow_eq : (Real.log (n : ℝ) : ℂ) ^ ((τ : ℂ) * I) =
      Complex.exp (I * (τ : ℂ) * (Real.log (Real.log (n : ℝ)) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hlogn_pos.ne'),
      ← Complex.ofReal_log hlogn_pos.le]
    congr 1; ring
  rw [hcpow_eq, Complex.ofReal_div, Complex.ofReal_mul]
  ring

/-- Unconditionally under standard Lean axioms, `‖shiftedZetaZeroPrimeMainTerm x y τ‖` strictly
dominates any constant multiple of `shiftedZetaZeroErrorBound x y τ` within the parameter domain
`2 ≤ x ≤ y ≤ K_y * x`, `c * x * log 2 ≤ τ ≤ K_τ * x * log x`. -/
theorem exists_large_primeMainTerm_div_errorBound
    {c K_y K_τ : ℝ} (_hc0 : 0 < c) (hKy : 3 / 2 ≤ K_y) (hKτ : 0 < K_τ) (B : ℝ) :
    ∃ x y τ : ℝ,
      2 ≤ x ∧ x ≤ y ∧ y ≤ K_y * x ∧
      c * x * Real.log 2 ≤ τ ∧ τ ≤ K_τ * x * Real.log x ∧
      B * shiftedZetaZeroErrorBound x y τ < ‖shiftedZetaZeroPrimeMainTerm x y τ‖ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : (Real.exp (1 / 2 : ℝ)) ^ (2 : ℕ) = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    exact (Real.lt_log_iff_exp_lt two_pos).mpr
      (by nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]) |>.le
  let k : ℕ := max 4 (⌈2 / K_τ⌉₊ + 1)
  have hk4 : 4 ≤ k := le_max_left 4 _
  have hk_Kτ : 2 ≤ K_τ * (k : ℝ) := by
    have h1 : 2 / K_τ ≤ (k : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right 4 (⌈2 / K_τ⌉₊ + 1))))
    exact (div_le_iff₀ hKτ).mp h1 |>.trans_eq (mul_comm _ _)
  let B' : ℝ := max B 1
  have hB'_pos : 0 < B' := by positivity
  have hB_le : B ≤ B' := le_max_left B 1
  let c₀ : ℝ := (Real.log 2 / (8 * π)) ^ (1 / 2 : ℝ)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) _
  let C_err : ℝ := 11664 * ((k : ℝ) ^ 2 + 4 * (k : ℝ)) + 1296
  have hC_err_pos : 0 < C_err := by dsimp [C_err]; positivity
  let m : ℕ := max 3 (max ⌈Real.exp (c * Real.log 2)⌉₊ (⌈B' * C_err / c₀⌉₊ + 1))
  have hm3 : 3 ≤ m := le_max_left 3 _
  have hm_exp : Real.exp (c * Real.log 2) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 3 _))
  have hm_err : B' * C_err / c₀ < (m : ℝ) := by
    have h1 : B' * C_err / c₀ < (⌈B' * C_err / c₀⌉₊ + 1 : ℕ) := by
      push_cast; linarith [Nat.le_ceil (B' * C_err / c₀)]
    exact h1.trans_le (by exact_mod_cast (le_max_right _ _).trans (le_max_right 3 _))
  let M : ℕ := m ^ 6
  have hM100 : 100 ≤ M := by
    dsimp [M]
    calc 100 ≤ 3 ^ 6 := by norm_num
      _ ≤ m ^ 6 := Nat.pow_le_pow_left hm3 6
  let N : ℕ := M ^ 3
  have hN_eq : N = m ^ 18 := by dsimp [N, M]; ring
  have hN3 : 3 ≤ N := by
    dsimp [N]
    calc 3 ≤ 100 := by norm_num
      _ ≤ M := hM100
      _ ≤ M ^ 3 := Nat.le_self_pow (by norm_num) M
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let x : ℝ := (N : ℝ) ^ k
  let y : ℝ := (3 / 2 : ℝ) * x
  have hx_ge : 2 ≤ x := by
    dsimp [x]
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
    calc (2 : ℝ) ≤ (2 : ℝ) ^ k := le_self_pow₀ (by norm_num) (by omega)
      _ ≤ (N : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hN2 k
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by positivity
  have hxy : x ≤ y := by dsimp [y]; linarith
  have hyKy : y ≤ K_y * x := by dsimp [y]; exact mul_le_mul_of_nonneg_right hKy hx0.le
  let T₀ : ℝ := x * Real.log (N : ℝ)
  let Δ : ℝ := x * Real.log (1 + 1 / (2 * (N : ℝ)))
  have hΔ_pos : 0 < Δ := by
    dsimp [Δ]
    exact mul_pos hx0 (Real.log_pos (by linarith [show 0 < 1 / (2 * (N : ℝ)) by positivity]))
  let τ_c : ℝ := T₀ + Δ / 2
  let L : ℝ := Δ / 4
  have hL_pos : 0 < L := by dsimp [L]; linarith
  let S : Finset ℕ := Finset.Icc (M ^ 2 + 1) N
  let a : ℕ → ℝ := fun n ↦
    ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ))
  let ω : ℕ → ℝ := fun n ↦ Real.log (Real.log (n : ℝ))
  have ha_nn : ∀ n ∈ S, 0 ≤ a n := fun n hn ↦ by
    have hn2 : 2 ≤ n := by
      have := (Finset.mem_Icc.mp hn).1
      have : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M (by omega)
      omega
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    dsimp [a]
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (mul_nonneg (by positivity) hlogn)
  let δ : ℝ := 1 / ((N : ℝ) * Real.log (N : ℝ))
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have hexp3 : Real.exp 1 ≤ (N : ℝ) :=
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3).trans (by exact_mod_cast hN3)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp3
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → δ ≤ |ω p - ω q| := fun p hp q hq hpq ↦ by
    have hp_mem := Finset.mem_Icc.mp hp
    have hq_mem := Finset.mem_Icc.mp hq
    have hM2_1 : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M (by omega)
    exact log_log_sep_ge (by omega) hpq hp_mem.2 hq_mem.2 (by omega)
  obtain ⟨u, hu_mem, hu_lb⟩ := exists_sq_norm_sum_ge_of_fejer S a ω τ_c L δ ha_nn hL_pos hδ_pos hsep
  let τ : ℝ := τ_c + u
  have hτ_lo : T₀ + Δ / 4 ≤ τ := by
    dsimp [τ, τ_c, L] at *; linarith [hu_mem.1]
  have hτ_hi : τ ≤ T₀ + 3 * Δ / 4 := by
    dsimp [τ, τ_c, L] at *; linarith [hu_mem.2]
  have hτ_gt : T₀ < τ := by linarith
  have hτ_lt : τ < T₀ + Δ := by linarith
  have hτ0 : 0 < τ := lt_of_lt_of_le (mul_pos hx0 hlogN_pos) hτ_gt.le
  have hcτ : c * x * Real.log 2 ≤ τ := by
    have h1 : Real.exp (c * Real.log 2) ≤ (N : ℝ) := by
      have hm_le_N : (m : ℝ) ≤ (N : ℝ) := by
        rw [hN_eq]; exact_mod_cast Nat.le_self_pow (by norm_num) m
      exact hm_exp.trans hm_le_N
    have h2 : c * Real.log 2 ≤ Real.log (N : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    calc c * x * Real.log 2 = x * (c * Real.log 2) := by ring
      _ ≤ x * Real.log (N : ℝ) := mul_le_mul_of_nonneg_left h2 hx0.le
      _ ≤ τ := hτ_gt.le
  have hτK : τ ≤ K_τ * x * Real.log x := by
    have hΔ_le : Δ ≤ T₀ := by
      dsimp [Δ, T₀]
      refine mul_le_mul_of_nonneg_left ?_ hx0.le
      have h1 : Real.log (1 + 1 / (2 * (N : ℝ))) ≤ 1 / (2 * (N : ℝ)) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (2 * (N : ℝ)))]
      have h2 : 1 / (2 * (N : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [show (3 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN3]
      linarith
    have hlogx_eq : Real.log x = (k : ℝ) * Real.log (N : ℝ) := by
      dsimp [x]; rw [Real.log_pow]
    calc τ ≤ 2 * (x * Real.log (N : ℝ)) := by linarith
      _ ≤ (K_τ * (k : ℝ)) * (x * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hk_Kτ (by positivity)
      _ = K_τ * x * Real.log x := by rw [hlogx_eq]; ring
  have hτ_div_x_lo : Real.log (N : ℝ) < τ / x :=
    (lt_div_iff₀ hx0).mpr (by dsimp [T₀] at hτ_gt; linarith)
  have hτ_div_x_hi : τ / x < Real.log ((N : ℝ) + 1 / 2) := by
    rw [div_lt_iff₀ hx0]
    have hsum_log : Real.log (N : ℝ) + Real.log (1 + 1 / (2 * (N : ℝ))) =
        Real.log ((N : ℝ) + 1 / 2) := by
      rw [← Real.log_mul hN_real_pos.ne' (by positivity)]
      congr 1; field_simp [hN_real_pos.ne']
    rw [← hsum_log]
    calc τ < T₀ + Δ := hτ_lt
      _ = (Real.log (N : ℝ) + Real.log (1 + 1 / (2 * (N : ℝ)))) * x := by
          dsimp [T₀, Δ]; ring
  have hfloor : ⌊Real.exp (τ / x)⌋₊ = N := by
    rw [Nat.floor_eq_iff (Real.exp_pos _).le]
    refine ⟨?_, ?_⟩
    · have h1 := Real.exp_lt_exp.mpr hτ_div_x_lo
      rw [Real.exp_log hN_real_pos] at h1
      exact h1.le
    · have h1 := Real.exp_lt_exp.mpr hτ_div_x_hi
      rw [Real.exp_log (by positivity)] at h1
      linarith
  have hceil : ⌈Real.exp (τ / y)⌉₊ = M ^ 2 + 1 := by
    have hM2_1_pos : 0 < M ^ 2 + 1 := by positivity
    rw [Nat.ceil_eq_iff hM2_1_pos.ne']
    have hτy_eq : τ / y = (2 / 3 : ℝ) * (τ / x) := by dsimp [y]; ring
    refine ⟨?_, ?_⟩
    · have hlogM2 : Real.log ((M ^ 2 : ℕ) : ℝ) < τ / y := by
        have hM3_eq : ((N : ℝ)) = ((M : ℝ)) ^ 3 := by dsimp [N]; push_cast; ring
        have heq : Real.log ((M ^ 2 : ℕ) : ℝ) = (2 / 3 : ℝ) * Real.log (N : ℝ) := by
          push_cast; rw [hM3_eq, Real.log_pow, Real.log_pow]; ring
        rw [heq, hτy_eq]
        linarith
      have h1 := Real.exp_lt_exp.mpr hlogM2
      rwa [Real.exp_log (by exact_mod_cast (by nlinarith : 0 < M ^ 2))] at h1
    · have hlog_ub : τ / y < Real.log ((M ^ 2 + 1 : ℕ) : ℝ) := by
        have hpoly : ((N : ℝ) + 1 / 2) ^ 2 ≤ ((M : ℝ) ^ 2 + 1) ^ 3 := by
          have hN_M : (N : ℝ) = (M : ℝ) ^ 3 := by dsimp [N]; push_cast; ring
          rw [hN_M]
          have h3M : (M : ℝ) ^ 3 ≤ 3 * (M : ℝ) ^ 4 := by
            have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
            calc (M : ℝ) ^ 3 = 1 * (M : ℝ) ^ 3 := (one_mul _).symm
              _ ≤ (3 * (M : ℝ)) * (M : ℝ) ^ 3 :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = 3 * (M : ℝ) ^ 4 := by ring
          linarith [show ((M : ℝ) ^ 2 + 1) ^ 3 - ((M : ℝ) ^ 3 + 1 / 2) ^ 2 =
            3 * (M : ℝ) ^ 4 - (M : ℝ) ^ 3 + 3 * (M : ℝ) ^ 2 + 3 / 4 by ring,
            sq_nonneg (M : ℝ)]
        have hlog_pow : 2 * Real.log ((N : ℝ) + 1 / 2) ≤ 3 * Real.log ((M : ℝ) ^ 2 + 1) := by
          rw [show (2 : ℝ) * Real.log ((N : ℝ) + 1 / 2) =
                Real.log (((N : ℝ) + 1 / 2) ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num,
              show (3 : ℝ) * Real.log ((M : ℝ) ^ 2 + 1) =
                Real.log (((M : ℝ) ^ 2 + 1) ^ (3 : ℕ)) by rw [Real.log_pow]; norm_num]
          exact Real.log_le_log (by positivity) hpoly
        push_cast
        rw [hτy_eq]
        linarith
      have h1 := Real.exp_lt_exp.mpr hlog_ub
      rw [Real.exp_log (by positivity)] at h1
      exact h1.le
  have hdiag_lb : (Real.log 2 / 2) / Real.log (N : ℝ) ≤ ∑ n ∈ S, (a n) ^ 2 :=
    sum_sq_prime_diag_ge hM100
  have hL_lb : (N : ℝ) ^ 3 / 16 ≤ L := by
    have hlog_step : 1 / (4 * (N : ℝ)) ≤ Real.log (1 + 1 / (2 * (N : ℝ))) := by
      have hu_pos : 0 < 1 + 1 / (2 * (N : ℝ)) := by positivity
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
      rw [Real.log_inv] at h1
      have h2 : 1 - (1 + 1 / (2 * (N : ℝ)))⁻¹ = 1 / (2 * (N : ℝ) + 1) := by
        field_simp [hN_real_pos.ne']; ring
      have h3 : 1 / (4 * (N : ℝ)) ≤ 1 / (2 * (N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by linarith [show (1 : ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N)])
      linarith
    have hΔ_lb : x / (4 * (N : ℝ)) ≤ Δ := by
      dsimp [Δ]
      calc x / (4 * (N : ℝ)) = x * (1 / (4 * (N : ℝ))) := by ring
        _ ≤ x * Real.log (1 + 1 / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_left hlog_step hx0.le
    have hx_ge_N4 : (N : ℝ) ^ 4 ≤ x := by
      dsimp [x]
      exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ N)) hk4
    calc (N : ℝ) ^ 3 / 16 = (N : ℝ) ^ 4 / (16 * (N : ℝ)) := by field_simp [hN_real_pos.ne']
      _ ≤ x / (16 * (N : ℝ)) := div_le_div_of_nonneg_right hx_ge_N4 (by positivity)
      _ = (x / (4 * (N : ℝ))) / 4 := by ring
      _ ≤ Δ / 4 := div_le_div_of_nonneg_right hΔ_lb (by norm_num)
  have hoff_ub : (4 / (L ^ 2 * δ ^ 2)) * (∑ n ∈ S, a n) ^ 2 ≤
      (Real.log 2 / 4) / Real.log (N : ℝ) := by
    have hsum_a_ub : ∑ n ∈ S, a n ≤ (N : ℝ) := by
      have hterm_le : ∀ n ∈ S, a n ≤ 1 := fun n hn ↦ by
        have hn2 : 2 ≤ n := by
          have := (Finset.mem_Icc.mp hn).1
          have : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M (by omega)
          omega
        have hn_pos : (0 : ℝ) < n := by positivity
        have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hnhalf_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
          Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        dsimp [a]
        have hvm : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log
        rw [div_le_one (mul_pos (by positivity) hlogn_pos)]
        calc ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) := hvm
          _ = 1 * Real.log (n : ℝ) := (one_mul _).symm
          _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_right hnhalf_ge1 hlogn_pos.le
      have hcard_le : (S.card : ℝ) ≤ (N : ℝ) := by
        have hsub : S ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc (by omega) le_rfl
        have := (Finset.card_le_card hsub).trans_eq (Nat.card_Icc 1 N)
        exact_mod_cast (by omega : S.card ≤ N)
      calc ∑ n ∈ S, a n ≤ ∑ _n ∈ S, (1 : ℝ) := Finset.sum_le_sum hterm_le
        _ = (S.card : ℝ) := by simp
        _ ≤ (N : ℝ) := hcard_le
    have hsum_a_nn : 0 ≤ ∑ n ∈ S, a n := Finset.sum_nonneg ha_nn
    have hL2_lb : (N : ℝ) ^ 6 / 256 ≤ L ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hL_lb 2
      linarith [show ((N : ℝ) ^ 3 / 16) ^ 2 = (N : ℝ) ^ 6 / 256 by ring]
    have hinv_L2 : 4 / (L ^ 2 * δ ^ 2) ≤
        1024 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ 4 := by
      have hmul : (N : ℝ) ^ 6 / 256 * δ ^ 2 ≤ L ^ 2 * δ ^ 2 :=
        mul_le_mul_of_nonneg_right hL2_lb (sq_nonneg δ)
      calc 4 / (L ^ 2 * δ ^ 2)
          ≤ 4 / ((N : ℝ) ^ 6 / 256 * δ ^ 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hmul
        _ = 1024 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ 4 := by
            dsimp [δ]; field_simp [hN_real_pos.ne', hlogN_pos.ne']; ring
    have hlogN_le : Real.log (N : ℝ) ≤ 18 * (m : ℝ) := by
      rw [hN_eq]; push_cast; rw [Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos hm_real_pos]
    have hlogN3 : 1024 * (Real.log (N : ℝ)) ^ 3 ≤ (Real.log 2 / 4) * (N : ℝ) ^ 2 := by
      have h1 : 1024 * (Real.log (N : ℝ)) ^ 3 ≤ 1024 * (18 * (m : ℝ)) ^ 3 := by
        gcongr
      have h2 : 1024 * (18 * (m : ℝ)) ^ 3 ≤ (1 / 8 : ℝ) * ((m : ℝ) ^ 18) ^ 2 := by
        have hm3r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        have hcoeff : (8 : ℝ) * 1024 * 18 ^ 3 ≤ (m : ℝ) ^ 33 := by
          have : (8 : ℝ) * 1024 * 18 ^ 3 ≤ (3 : ℝ) ^ 33 := by norm_num
          exact this.trans (pow_le_pow_left₀ (by norm_num) hm3r 33)
        have hm3_mul := mul_le_mul_of_nonneg_right hcoeff (pow_pos hm_real_pos 3).le
        have hlhs : ((8 : ℝ) * 1024 * 18 ^ 3) * (m : ℝ) ^ 3 = 8 * (1024 * (18 * (m : ℝ)) ^ 3) := by
          ring
        have hrhs : (m : ℝ) ^ 33 * (m : ℝ) ^ 3 = ((m : ℝ) ^ 18) ^ 2 := by ring
        rw [hlhs, hrhs] at hm3_mul
        linarith
      have h3 : (1 / 8 : ℝ) * ((m : ℝ) ^ 18) ^ 2 ≤ (Real.log 2 / 4) * (N : ℝ) ^ 2 := by
        rw [hN_eq]; push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    calc (4 / (L ^ 2 * δ ^ 2)) * (∑ n ∈ S, a n) ^ 2
        ≤ (1024 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ 4) * (N : ℝ) ^ 2 :=
          mul_le_mul hinv_L2 (pow_le_pow_left₀ hsum_a_nn hsum_a_ub 2)
            (by positivity) (by positivity)
      _ = (1024 * (Real.log (N : ℝ)) ^ 3) / ((N : ℝ) ^ 2 * Real.log (N : ℝ)) := by
          field_simp [hN_real_pos.ne', hlogN_pos.ne']
      _ ≤ ((Real.log 2 / 4) * (N : ℝ) ^ 2) / ((N : ℝ) ^ 2 * Real.log (N : ℝ)) :=
          div_le_div_of_nonneg_right hlogN3 (by positivity)
      _ = (Real.log 2 / 4) / Real.log (N : ℝ) := by
          field_simp [hN_real_pos.ne', hlogN_pos.ne']
  have hmain_lb : c₀ * x ^ (1 / 2 : ℝ) ≤ ‖shiftedZetaZeroPrimeMainTerm x y τ‖ := by
    have hM2_1 : 2 ≤ M ^ 2 + 1 := by
      have : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M (by omega); omega
    have hnorm_eq := norm_shiftedZetaZeroPrimeMainTerm_of_range hτ0 hM2_1 hceil hfloor
    have hsum_sq : (Real.log 2 / 4) / Real.log (N : ℝ) ≤
        ‖∑ n ∈ S, (a n : ℂ) * Complex.exp (I * (τ : ℂ) * (ω n : ℂ))‖ ^ 2 := by
      have hτ_eq : τ = τ_c + u := rfl
      rw [hτ_eq]
      change (Real.log 2 / 4) / Real.log (N : ℝ) ≤
        ‖∑ n ∈ S, (a n : ℂ) * Complex.exp (I * ((τ_c + u : ℝ) : ℂ) * (ω n : ℂ))‖ ^ 2
      have hdiff : (Real.log 2 / 4) / Real.log (N : ℝ) ≤
          (∑ n ∈ S, (a n) ^ 2) - (4 / (L ^ 2 * δ ^ 2)) * (∑ n ∈ S, a n) ^ 2 := by
        have h1 : (Real.log 2 / 4) / Real.log (N : ℝ) =
            (Real.log 2 / 2) / Real.log (N : ℝ) - (Real.log 2 / 4) / Real.log (N : ℝ) := by ring
        rw [h1]
        exact sub_le_sub hdiag_lb hoff_ub
      exact hdiff.trans hu_lb
    have hsq_lb : (c₀ * x ^ (1 / 2 : ℝ)) ^ 2 ≤ ‖shiftedZetaZeroPrimeMainTerm x y τ‖ ^ 2 := by
      rw [hnorm_eq, mul_pow, mul_pow]
      have h1 : ((τ / (2 * π)) ^ (1 / 2 : ℝ)) ^ 2 = τ / (2 * π) := by
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
      have h2 : c₀ ^ 2 = Real.log 2 / (8 * π) := by
        dsimp [c₀]; rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
      have h3 : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hx0.le]
      rw [h1, h2, h3]
      calc (Real.log 2 / (8 * π)) * x
          = ((x * Real.log (N : ℝ)) / (2 * π)) * ((Real.log 2 / 4) / Real.log (N : ℝ)) := by
            field_simp [Real.pi_pos.ne', hlogN_pos.ne']; ring
        _ ≤ (τ / (2 * π)) * ((Real.log 2 / 4) / Real.log (N : ℝ)) := by
            have hTτ : x * Real.log (N : ℝ) ≤ τ := hτ_gt.le
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hTτ (by positivity)) (by positivity)
        _ ≤ (τ / (2 * π)) *
            ‖∑ n ∈ S,
              ((ArithmeticFunction.vonMangoldt n /
                ((n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)) : ℝ) : ℂ) *
                Complex.exp (I * (τ : ℂ) * (Real.log (Real.log (n : ℝ)) : ℂ))‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_sq (by positivity)
    exact le_of_sq_le_sq hsq_lb (norm_nonneg _)
  have herr_ub : shiftedZetaZeroErrorBound x y τ ≤ (C_err / (m : ℝ)) * x ^ (1 / 2 : ℝ) := by
    have hlogN_le : Real.log (N : ℝ) ≤ 18 * (m : ℝ) := by
      rw [hN_eq]; push_cast; rw [Real.log_pow]; push_cast
      linarith only [Real.log_le_sub_one_of_pos hm_real_pos]
    have hτx_ub : τ / x ≤ 2 * Real.log (N : ℝ) := by
      have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      have h1 : (N : ℝ) + 1 / 2 ≤ (N : ℝ) ^ 2 := by nlinarith only [hN3r]
      have h2 : Real.log ((N : ℝ) + 1 / 2) ≤ 2 * Real.log (N : ℝ) := by
        calc Real.log ((N : ℝ) + 1 / 2) ≤ Real.log ((N : ℝ) ^ 2) :=
              Real.log_le_log (by positivity) h1
          _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
      linarith only [hτ_div_x_hi, h2]
    have hm12_le : (m : ℝ) ^ 12 ≤ x ^ (1 / 2 : ℝ) / (m : ℝ) := by
      have hx_sqrt_eq : x ^ (1 / 2 : ℝ) = (m : ℝ) ^ (9 * k) := by
        have hx_sq : x = ((m : ℝ) ^ (9 * k)) ^ 2 := by
          dsimp [x]; rw [hN_eq]; push_cast; rw [← pow_mul, ← pow_mul]
          congr 1; ring
        rw [hx_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
      rw [hx_sqrt_eq, le_div_iff₀ hm_real_pos]
      have hpow : (13 : ℕ) ≤ 9 * k := by omega
      calc (m : ℝ) ^ 12 * (m : ℝ) = (m : ℝ) ^ 13 := by ring
        _ ≤ (m : ℝ) ^ (9 * k) :=
          pow_le_pow_right₀ (by linarith only [show (3 : ℝ) ≤ m by exact_mod_cast hm3]) hpow
    have hterm1 : Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) ^ 2 * Real.log x) ≤
        ((11664 * ((k : ℝ) ^ 2 + 4 * (k : ℝ))) / (m : ℝ)) * x ^ (1 / 2 : ℝ) := by
      have hexp_half : Real.exp (τ / (2 * x)) ≤ 2 * (m : ℝ) ^ 9 := by
        have h1 : Real.exp (τ / x) ≤ (N : ℝ) + 1 / 2 :=
          (Real.exp_lt_exp.mpr hτ_div_x_hi).le.trans_eq (Real.exp_log (by positivity))
        have h2 : (Real.exp (τ / (2 * x))) ^ 2 ≤ (2 * (m : ℝ) ^ 9) ^ 2 := by
          rw [← Real.exp_nat_mul, show (2 : ℕ) * (τ / (2 * x)) = τ / x by push_cast; ring]
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
          have hm18 : (1 : ℝ) ≤ (m : ℝ) ^ 18 := one_le_pow₀ hm1
          have hN_cast : (N : ℝ) = (m : ℝ) ^ 18 := by rw [hN_eq]; push_cast; ring
          have hsq2 : (2 * (m : ℝ) ^ 9) ^ 2 = 4 * (m : ℝ) ^ 18 := by ring
          linarith only [h1, hm18, hN_cast, hsq2]
        exact le_of_sq_le_sq h2 (by positivity)
      have hlogx_eq : Real.log x = (k : ℝ) * Real.log (N : ℝ) := by dsimp [x]; rw [Real.log_pow]
      have hpoly_log : (Real.log x) ^ 2 + (τ / x) ^ 2 * Real.log x ≤
          5832 * ((k : ℝ) ^ 2 + 4 * (k : ℝ)) * (m : ℝ) ^ 3 := by
        have hlogN2_3 : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 3 := by
          nlinarith only [hlogN_ge1, sq_nonneg (Real.log (N : ℝ))]
        have hlogN3_ub : (Real.log (N : ℝ)) ^ 3 ≤ 5832 * (m : ℝ) ^ 3 := by
          calc (Real.log (N : ℝ)) ^ 3 ≤ (18 * (m : ℝ)) ^ 3 :=
                pow_le_pow_left₀ hlogN_pos.le hlogN_le 3
            _ = 5832 * (m : ℝ) ^ 3 := by ring
        calc (Real.log x) ^ 2 + (τ / x) ^ 2 * Real.log x
            ≤ ((k : ℝ) * Real.log (N : ℝ)) ^ 2 +
                (2 * Real.log (N : ℝ)) ^ 2 * ((k : ℝ) * Real.log (N : ℝ)) := by
              rw [hlogx_eq]; gcongr
          _ = (k : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2 + 4 * (k : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
              ring
          _ ≤ ((k : ℝ) ^ 2 + 4 * (k : ℝ)) * (Real.log (N : ℝ)) ^ 3 := by
              have h1 := mul_le_mul_of_nonneg_left hlogN2_3 (sq_nonneg (k : ℝ))
              linarith only [h1]
          _ ≤ ((k : ℝ) ^ 2 + 4 * (k : ℝ)) * (5832 * (m : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_left hlogN3_ub (by positivity)
          _ = 5832 * ((k : ℝ) ^ 2 + 4 * (k : ℝ)) * (m : ℝ) ^ 3 := by ring
      have hpoly_nn : 0 ≤ (Real.log x) ^ 2 + (τ / x) ^ 2 * Real.log x := by
        have : 0 ≤ Real.log x := Real.log_nonneg (by linarith only [hx_ge])
        positivity
      calc Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) ^ 2 * Real.log x)
          ≤ (2 * (m : ℝ) ^ 9) * (5832 * ((k : ℝ) ^ 2 + 4 * (k : ℝ)) * (m : ℝ) ^ 3) :=
            mul_le_mul hexp_half hpoly_log hpoly_nn (by positivity)
        _ = 11664 * ((k : ℝ) ^ 2 + 4 * (k : ℝ)) * (m : ℝ) ^ 12 := by ring
        _ ≤ 11664 * ((k : ℝ) ^ 2 + 4 * (k : ℝ)) * (x ^ (1 / 2 : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hm12_le (by positivity)
        _ = ((11664 * ((k : ℝ) ^ 2 + 4 * (k : ℝ))) / (m : ℝ)) * x ^ (1 / 2 : ℝ) := by ring
    have hterm2 : τ ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x) - τ / y) * (τ / x) ≤
        (1296 / (m : ℝ)) * x ^ (1 / 2 : ℝ) := by
      have hτ_half : τ ^ (1 / 2 : ℝ) ≤ (36 * (m : ℝ)) * x ^ (1 / 2 : ℝ) := by
        have hτ_le : τ ≤ (2 * Real.log (N : ℝ)) * x := (div_le_iff₀ hx0).mp hτx_ub
        have hlog2N_ge1 : 1 ≤ 2 * Real.log (N : ℝ) := by linarith only [hlogN_ge1]
        calc τ ^ (1 / 2 : ℝ) ≤ ((2 * Real.log (N : ℝ)) * x) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow hτ0.le hτ_le (by norm_num)
          _ = (2 * Real.log (N : ℝ)) ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
              Real.mul_rpow (by positivity) hx0.le
          _ ≤ (2 * Real.log (N : ℝ)) ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le hlog2N_ge1 (by norm_num)) (by positivity)
          _ = (2 * Real.log (N : ℝ)) * x ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
          _ ≤ (36 * (m : ℝ)) * x ^ (1 / 2 : ℝ) := by
              exact mul_le_mul_of_nonneg_right (by linarith only [hlogN_le]) (by positivity)
      have hexp_decay : Real.exp (τ / (2 * x) - τ / y) ≤ 1 / (m : ℝ) ^ 3 := by
        have hsub_eq : τ / (2 * x) - τ / y = -(τ / x) / 6 := by dsimp [y]; ring
        have hle_exp : τ / (2 * x) - τ / y ≤ Real.log ((1 / (m : ℝ) ^ 3)) := by
          rw [hsub_eq, Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
            Real.log_pow]
          push_cast
          have hlogN_m : Real.log (N : ℝ) = 18 * Real.log (m : ℝ) := by
            rw [hN_eq]; push_cast; rw [Real.log_pow]; norm_num
          linarith only [hτ_div_x_lo, hlogN_m]
        exact (Real.exp_le_exp.mpr hle_exp).trans_eq (Real.exp_log (by positivity))
      have hτx_36 : τ / x ≤ 36 * (m : ℝ) := by linarith only [hτx_ub, hlogN_le]
      calc τ ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x) - τ / y) * (τ / x)
          ≤ ((36 * (m : ℝ)) * x ^ (1 / 2 : ℝ)) * (1 / (m : ℝ) ^ 3) * (36 * (m : ℝ)) :=
            mul_le_mul (mul_le_mul hτ_half hexp_decay (by positivity) (by positivity))
              hτx_36 (by positivity) (by positivity)
        _ = (1296 / (m : ℝ)) * x ^ (1 / 2 : ℝ) := by
            field_simp [hm_real_pos.ne']; ring
    calc shiftedZetaZeroErrorBound x y τ
        = Real.exp (τ / (2 * x)) * ((Real.log x) ^ 2 + (τ / x) ^ 2 * Real.log x) +
            τ ^ (1 / 2 : ℝ) * Real.exp (τ / (2 * x) - τ / y) * (τ / x) :=
          shiftedZetaZeroErrorBound_def x y τ
      _ ≤ ((11664 * ((k : ℝ) ^ 2 + 4 * (k : ℝ))) / (m : ℝ)) * x ^ (1 / 2 : ℝ) +
            (1296 / (m : ℝ)) * x ^ (1 / 2 : ℝ) := add_le_add hterm1 hterm2
      _ = (C_err / (m : ℝ)) * x ^ (1 / 2 : ℝ) := by dsimp [C_err]; ring
  have herr_nn : 0 ≤ shiftedZetaZeroErrorBound x y τ := by
    rw [shiftedZetaZeroErrorBound_def]
    have hlogx_pos : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    positivity
  have hstrict : B' * (C_err / (m : ℝ)) < c₀ := by
    have := mul_lt_mul_of_pos_right hm_err hc₀_pos
    rw [div_mul_cancel₀ _ hc₀_pos.ne'] at this
    rw [mul_div_assoc', div_lt_iff₀ hm_real_pos]
    linarith
  have hfinal : B * shiftedZetaZeroErrorBound x y τ < ‖shiftedZetaZeroPrimeMainTerm x y τ‖ := by
    calc B * shiftedZetaZeroErrorBound x y τ
        ≤ B' * shiftedZetaZeroErrorBound x y τ := mul_le_mul_of_nonneg_right hB_le herr_nn
      _ ≤ B' * ((C_err / (m : ℝ)) * x ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left herr_ub hB'_pos.le
      _ = (B' * (C_err / (m : ℝ))) * x ^ (1 / 2 : ℝ) := by ring
      _ < c₀ * x ^ (1 / 2 : ℝ) :=
          mul_lt_mul_of_pos_right hstrict (Real.rpow_pos_of_pos hx0 _)
      _ ≤ ‖shiftedZetaZeroPrimeMainTerm x y τ‖ := hmain_lb
  exact ⟨x, y, τ, hx_ge, hxy, hyKy, hcτ, hτK, hfinal⟩

/-- Disproof of the `+` sign printed in Theorem 2, Part 2 (lines
142–148): for any `c > 0`, `K_y ≥ 3 / 2`, and `K_τ > 0`, no constant `C` can bound
`‖shiftedZetaZeroSum x y τ - shiftedZetaZeroPrimeMainTerm x y τ‖ ≤`
`C * shiftedZetaZeroErrorBound x y τ` uniformly on `2 ≤ x ≤ y ≤ K_y * x` and
`c * x * log 2 ≤ τ ≤ K_τ * x * log x`. -/
theorem not_theorem2_part2_plus_sign
    {c K_y K_τ : ℝ} (hc0 : 0 < c) (hKy : 3 / 2 ≤ K_y) (hKτ : 0 < K_τ) :
    ¬ ∃ C : ℝ, ∀ x y τ : ℝ,
      2 ≤ x → x ≤ y → y ≤ K_y * x →
      c * x * Real.log 2 ≤ τ → τ ≤ K_τ * x * Real.log x →
        ‖shiftedZetaZeroSum x y τ - shiftedZetaZeroPrimeMainTerm x y τ‖ ≤
          C * shiftedZetaZeroErrorBound x y τ := by
  rintro ⟨C, hC⟩
  obtain ⟨C₂, _, hC₂⟩ := exists_norm_shiftedZetaZeroSum_add_primeMainTerm_le
    hc0 (by linarith : 1 ≤ K_y) hKτ
  obtain ⟨x, y, τ, hx, hxy, hyKy, hcτ, hτK, hbig⟩ :=
    exists_large_primeMainTerm_div_errorBound hc0 hKy hKτ ((C + C₂) / 2)
  have h1 := hC x y τ hx hxy hyKy hcτ hτK
  have h2 := hC₂ x y τ hx hxy hyKy hcτ hτK
  have hid : (2 : ℂ) * shiftedZetaZeroPrimeMainTerm x y τ =
      (shiftedZetaZeroSum x y τ + shiftedZetaZeroPrimeMainTerm x y τ) -
      (shiftedZetaZeroSum x y τ - shiftedZetaZeroPrimeMainTerm x y τ) := by ring
  have hnorm2 : 2 * ‖shiftedZetaZeroPrimeMainTerm x y τ‖ ≤
      (C + C₂) * shiftedZetaZeroErrorBound x y τ := by
    calc 2 * ‖shiftedZetaZeroPrimeMainTerm x y τ‖
        = ‖(2 : ℂ) * shiftedZetaZeroPrimeMainTerm x y τ‖ := by
          rw [norm_mul, Complex.norm_ofNat]
      _ ≤ ‖shiftedZetaZeroSum x y τ + shiftedZetaZeroPrimeMainTerm x y τ‖ +
            ‖shiftedZetaZeroSum x y τ - shiftedZetaZeroPrimeMainTerm x y τ‖ := by
          rw [hid]; exact norm_sub_le _ _
      _ ≤ C₂ * shiftedZetaZeroErrorBound x y τ + C * shiftedZetaZeroErrorBound x y τ :=
          add_le_add h2 h1
      _ = (C + C₂) * shiftedZetaZeroErrorBound x y τ := by ring
  linarith

/-- Concrete instantiation of `not_theorem2_part2_plus_sign` at `c = 1 / 2`, `K_y = 2`,
and `K_τ = 1`. -/
theorem not_theorem2_part2_plus_sign_concrete :
    ¬ ∃ C : ℝ, ∀ x y τ : ℝ,
      2 ≤ x → x ≤ y → y ≤ 2 * x →
      (1 / 2 : ℝ) * x * Real.log 2 ≤ τ → τ ≤ x * Real.log x →
        ‖shiftedZetaZeroSum x y τ - shiftedZetaZeroPrimeMainTerm x y τ‖ ≤
          C * shiftedZetaZeroErrorBound x y τ := by
  simpa using not_theorem2_part2_plus_sign
    (c := 1 / 2) (K_y := 2) (K_τ := 1) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2505_14228

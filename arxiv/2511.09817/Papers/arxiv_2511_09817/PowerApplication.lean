module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelhay Benmoussa, "Normal Ordering and
   Bessel Numbers with Integral Operators", arXiv:2511.09817, https://arxiv.org/abs/2511.09817v2.
   Original paper copyright (c) 2025-2026 Abdelhay Benmoussa, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2511_09817.VolterraNormalOrder
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Applications of Volterra Normal Ordering to Power Functions

This module formalizes Section 3.1 (*Power functions*) of Abdelhay Benmoussa, *Normal Ordering and
Bessel Numbers with Integral Operators* (`arXiv:2511.09817`), strictly inside
`namespace Papers.arxiv_2511_09817`.

Because `t ↦ t ^ (α - 1)` has an integrable endpoint singularity at `t = 0` when `0 < α < 1`, we
work directly with the function-level definite Volterra integral operator `volterraIntegral` and
coordinate multiplication operator `mulCoord` defined in `Papers.arxiv_2511_09817.Defs`. For
`0 < α` and `0 ≤ x`, we evaluate both `I^{m+1}(t^{\alpha - 1})(x)` and
`(x I)^{n+1}(t^{\alpha - 1})(x)` in rising-product, Euler Gamma, Euler Beta, and polynomial-kernel
integral forms, expand `(x I)^{n+1}(t^{\alpha - 1})(x)` into its signed Bessel normal-ordered
series, and deduce the rational rising-factorial generating function identity
$$\frac{1}{\alpha(\alpha + 2)\cdots(\alpha + 2n)} =
  \sum_{k=0}^n \frac{(-1)^k a(n, k)}{\alpha(\alpha + 1)\cdots(\alpha + n + k)}.$$

## Main declarations

- `volterraIntegral_iterate_succ_rpow`, `volterraIntegral_iterate_succ_rpow_eq_Gamma`,
  `volterraIntegral_iterate_succ_rpow_eq_beta`, `volterraIntegral_iterate_succ_rpow_eq_cauchy`:
  rising-product, Euler Gamma, Euler Beta, and Cauchy kernel evaluations of
  `I^{m+1}(t^{\alpha - 1})(x)` for `0 < α` and `0 ≤ x`.
- `mulCoord_volterraIntegral_iterate_succ_rpow`,
  `mulCoord_volterraIntegral_iterate_succ_rpow_eq_Gamma`,
  `mulCoord_volterraIntegral_iterate_succ_rpow_eq_beta`,
  `mulCoord_volterraIntegral_iterate_succ_rpow_eq_kernel`: direct rising-product, Euler Gamma,
  Euler Beta, and `(x^2 - t^2)^n` kernel evaluations of `(x I)^{n+1}(t^{\alpha - 1})(x)` for
  `0 < α` and `0 ≤ x`.
- `mulCoord_volterraIntegral_iterate_succ_rpow_eq_sum_cauchy`,
  `mulCoord_volterraIntegral_iterate_succ_rpow_eq_sum`,
  `mulCoord_volterraIntegral_iterate_succ_rpow_eq_sum_beta`,
  `mulCoord_volterraIntegral_iterate_succ_rpow_eq_sum_Gamma`,
  `mulCoord_volterraIntegral_iterate_succ_rpow_eq_sum_prod`: signed Bessel series expansions of
  `(x I)^{n+1}(t^{\alpha - 1})(x)` in Cauchy-integral, operator, Beta, Gamma, and rising-product
  forms.
- `inv_prod_add_two_mul_eq_sum_besselNumber`: rational generating-function identity equating
  `1 / ∏_{j=0}^n (α + 2j)` with `∑_{k=0}^n (-1)^k a(n, k) / ∏_{j=0}^{n+k} (α + j)` for `0 < α`.

## Source correspondence

- `bnmssa3.tex`:
  - Section 3.1, direct kernel, Beta, Gamma, and rising-product chain (lines 120–131):
    `mulCoord_volterraIntegral_iterate_succ_rpow_eq_kernel`,
    `mulCoord_volterraIntegral_iterate_succ_rpow_eq_beta`,
    `mulCoord_volterraIntegral_iterate_succ_rpow_eq_Gamma`,
    `mulCoord_volterraIntegral_iterate_succ_rpow`.
  - Section 3.1, normal-ordered Bessel series chain (lines 133–151):
    `volterraIntegral_iterate_succ_rpow`,
    `volterraIntegral_iterate_succ_rpow_eq_cauchy`,
    `volterraIntegral_iterate_succ_rpow_eq_beta`,
    `volterraIntegral_iterate_succ_rpow_eq_Gamma`,
    `mulCoord_volterraIntegral_iterate_succ_rpow_eq_sum`,
    `mulCoord_volterraIntegral_iterate_succ_rpow_eq_sum_cauchy`,
    `mulCoord_volterraIntegral_iterate_succ_rpow_eq_sum_beta`,
    `mulCoord_volterraIntegral_iterate_succ_rpow_eq_sum_Gamma`,
    `mulCoord_volterraIntegral_iterate_succ_rpow_eq_sum_prod`.
  - Section 3.1, Equation (2) (lines 153–155):
    `inv_prod_add_two_mul_eq_sum_besselNumber`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2511_09817

open PaperLib

public section

private lemma Gamma_add_natCast_add_one {s : ℝ} (hs : 0 < s) (m : ℕ) :
    Real.Gamma (s + (m : ℝ) + 1) =
      Real.Gamma s * ∏ j ∈ Finset.range (m + 1), (s + (j : ℝ)) := by
  induction m with
  | zero =>
    simp [Real.Gamma_add_one hs.ne', mul_comm]
  | succ m ih =>
    have hsm : s + (m : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.cast_succ, show s + ((m : ℝ) + 1) + 1 = (s + (m : ℝ) + 1) + 1 by ring,
      Real.Gamma_add_one hsm, ih, Finset.prod_range_succ _ (m + 1), Nat.cast_succ]
    ring

private lemma prod_add_two_mul_eq (α : ℝ) (n : ℕ) :
    (∏ j ∈ Finset.range (n + 1), (α + 2 * (j : ℝ))) =
      2 ^ (n + 1) * ∏ j ∈ Finset.range (n + 1), (α / 2 + (j : ℝ)) := by
  have hfac :
      (∏ j ∈ Finset.range (n + 1), (α + 2 * (j : ℝ))) =
        ∏ j ∈ Finset.range (n + 1), (2 : ℝ) * (α / 2 + (j : ℝ)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

private lemma prod_add_pos {s : ℝ} (hs : 0 < s) (m : ℕ) :
    0 < ∏ j ∈ Finset.range (m + 1), (s + (j : ℝ)) :=
  Finset.prod_pos fun _ _ ↦ by positivity

private lemma pow_mul_rpow_eq_rpow {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) {n k : ℕ} (hk : k ≤ n) :
    x ^ (n + 1 - k) * x ^ (α + ((n + k : ℕ) : ℝ)) = x ^ (α + 2 * (n : ℝ) + 1) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [zero_pow (by omega), zero_mul, Real.zero_rpow (by positivity : (0 : ℝ) < _).ne']
  · rw [← Real.rpow_natCast, ← Real.rpow_add hx_pos]
    congr 1
    rw [Nat.cast_sub (by omega : k ≤ n + 1), Nat.cast_add, Nat.cast_add, Nat.cast_one]
    ring

private lemma choose_mul_two_pow_mul_factorial_real {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) * (2 : ℝ) ^ (n - k) * ((n + k).factorial : ℝ) =
      2 ^ n * (n.factorial : ℝ) * (Nat.besselNumber n k : ℝ) := by
  have hnat :
      n.choose k * 2 ^ (n - k) * (n + k).factorial =
        2 ^ n * n.factorial * Nat.besselNumber n k := by
    have hpos : 0 < k.factorial * (n - k).factorial := by positivity
    apply Nat.mul_left_cancel hpos
    calc
      k.factorial * (n - k).factorial * (n.choose k * 2 ^ (n - k) * (n + k).factorial)
        = (n.choose k * k.factorial * (n - k).factorial) *
            2 ^ (n - k) * (n + k).factorial := by ring
      _ = n.factorial * 2 ^ (n - k) * (n + k).factorial := by
            rw [Nat.choose_mul_factorial_mul_factorial hk]
      _ = n.factorial * 2 ^ (n - k) *
            (2 ^ k * k.factorial * (n - k).factorial * Nat.besselNumber n k) := by
            rw [Nat.two_pow_mul_factorial_mul_factorial_mul_besselNumber hk]
      _ = k.factorial * (n - k).factorial *
            ((2 ^ (n - k) * 2 ^ k) * n.factorial * Nat.besselNumber n k) := by ring
      _ = k.factorial * (n - k).factorial *
            (2 ^ n * n.factorial * Nat.besselNumber n k) := by
            rw [← pow_add, Nat.sub_add_cancel hk]
  exact_mod_cast hnat

private lemma integral_rpow_mul_one_sub_sq_pow {α : ℝ} (hα : 0 < α) (n : ℕ) :
    (∫ v in (0 : ℝ)..1, v ^ (α - 1) * (1 - v ^ 2) ^ n) =
      ProbabilityTheory.beta (α / 2) (n + 1) / 2 := by
  have hchart : (fun v : ℝ ↦ v ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨v, ⟨hv0, hv1⟩, rfl⟩
      exact ⟨sq_pos_of_pos hv0, by nlinarith⟩
    · rintro ⟨hy0, hy1⟩
      refine ⟨Real.sqrt y, ⟨Real.sqrt_pos.mpr hy0, ?_⟩, Real.sq_sqrt hy0.le⟩
      exact (Real.sqrt_lt_sqrt hy0.le hy1).trans_eq Real.sqrt_one
  have hinj : Set.InjOn (fun v : ℝ ↦ v ^ 2) (Set.Ioo (0 : ℝ) 1) := by
    intro u hu v hv huv
    exact (sq_eq_sq₀ hu.1.le hv.1.le).mp huv
  have hderiv : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * v) (Set.Ioo 0 1) v :=
    fun v _ ↦ by simpa using (hasDerivAt_pow 2 v).hasDerivWithinAt
  have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun u : ℝ ↦ u ^ (α / 2 - 1) * (1 - u) ^ (((n : ℝ) + 1) - 1))
  rw [hchart] at himg
  have hcongr :
      (∫ v in Set.Ioo (0 : ℝ) 1,
          |2 * v| • ((v ^ 2) ^ (α / 2 - 1) * (1 - v ^ 2) ^ (((n : ℝ) + 1) - 1))) =
        2 * ∫ v in Set.Ioo (0 : ℝ) 1, v ^ (α - 1) * (1 - v ^ 2) ^ n := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    have hv0 : 0 < v := hv.1
    rw [smul_eq_mul, abs_of_pos (by positivity), add_sub_cancel_right, Real.rpow_natCast,
      ← Real.rpow_two v, ← Real.rpow_mul hv0.le]
    have hexp : v * v ^ (2 * (α / 2 - 1)) = v ^ (α - 1) := by
      nth_rw 1 [← Real.rpow_one v]
      rw [← Real.rpow_add hv0]
      congr 1
      ring
    rw [Real.rpow_two, show 2 * v * (v ^ (2 * (α / 2 - 1)) * (1 - v ^ 2) ^ n) =
      2 * ((v * v ^ (2 * (α / 2 - 1))) * (1 - v ^ 2) ^ n) by ring, hexp]
  rw [hcongr, MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (half_pos hα) (by positivity)] at himg
  linarith

/-- Closed rising-product evaluation of the `(m + 1)`-fold definite Volterra integral of
`t ↦ t ^ (α - 1)` for `0 < α` and `0 ≤ x`. -/
theorem volterraIntegral_iterate_succ_rpow {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (m : ℕ) :
    ((volterraIntegral (𝕜 := ℝ))^[m + 1] (fun t ↦ t ^ (α - 1))) x =
      x ^ (α + (m : ℝ)) / ∏ j ∈ Finset.range (m + 1), (α + (j : ℝ)) := by
  induction m generalizing x with
  | zero =>
    simp only [zero_add, Function.iterate_one, volterraIntegral_def, Nat.cast_zero,
      add_zero, Finset.range_one, Finset.prod_singleton]
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hcongr :
        Set.EqOn ((volterraIntegral (𝕜 := ℝ))^[m + 1] (fun t ↦ t ^ (α - 1)))
          (fun y ↦ y ^ (α + (m : ℝ)) / ∏ j ∈ Finset.range (m + 1), (α + (j : ℝ)))
          (Set.uIcc 0 x) := by
      intro y hy
      rw [Set.uIcc_of_le hx] at hy
      exact ih hy.1
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [volterraIntegral_congr hcongr, volterraIntegral_def,
      intervalIntegral.integral_div, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by positivity : (0 : ℝ) < α + (m : ℝ) + 1).ne', sub_zero, div_div,
      Finset.prod_range_succ _ (m + 1), Nat.cast_succ,
      mul_comm (∏ j ∈ Finset.range (m + 1), (α + (j : ℝ))), add_assoc]

/-- Gamma-quotient evaluation of the `(m + 1)`-fold definite Volterra integral of `t ↦ t ^ (α - 1)`
for `0 < α` and `0 ≤ x`. -/
theorem volterraIntegral_iterate_succ_rpow_eq_Gamma {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (m : ℕ) :
    ((volterraIntegral (𝕜 := ℝ))^[m + 1] (fun t ↦ t ^ (α - 1))) x =
      x ^ (α + (m : ℝ)) * Real.Gamma α / Real.Gamma (α + (m : ℝ) + 1) := by
  rw [volterraIntegral_iterate_succ_rpow hα hx m, Gamma_add_natCast_add_one hα m]
  have hΓ : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hprod : (∏ j ∈ Finset.range (m + 1), (α + (j : ℝ))) ≠ 0 := (prod_add_pos hα m).ne'
  field_simp

/-- Euler Beta evaluation of the `(m + 1)`-fold definite Volterra integral of `t ↦ t ^ (α - 1)`
for `0 < α` and `0 ≤ x`. -/
theorem volterraIntegral_iterate_succ_rpow_eq_beta {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (m : ℕ) :
    ((volterraIntegral (𝕜 := ℝ))^[m + 1] (fun t ↦ t ^ (α - 1))) x =
      x ^ (α + (m : ℝ)) / (m.factorial : ℝ) * ProbabilityTheory.beta α (m + 1) := by
  rw [volterraIntegral_iterate_succ_rpow_eq_Gamma hα hx m, ProbabilityTheory.beta,
    Real.Gamma_nat_eq_factorial m, ← add_assoc]
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp

/-- Cauchy repeated-integral kernel representation of the `(m + 1)`-fold definite Volterra integral
of `t ↦ t ^ (α - 1)` for `0 < α` and `0 ≤ x`. -/
theorem volterraIntegral_iterate_succ_rpow_eq_cauchy {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (m : ℕ) :
    ((volterraIntegral (𝕜 := ℝ))^[m + 1] (fun t ↦ t ^ (α - 1))) x =
      ∫ t in (0 : ℝ)..x, (x - t) ^ m / (m.factorial : ℝ) * t ^ (α - 1) := by
  rw [volterraIntegral_iterate_succ_rpow_eq_beta hα hx m]
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [intervalIntegral.integral_same, Real.zero_rpow (by positivity : (0 : ℝ) < _).ne', zero_div,
      zero_mul]
  · symm
    have hcomp := intervalIntegral.integral_comp_mul_left
      (a := (0 : ℝ)) (b := 1) (c := x)
      (fun t ↦ (x - t) ^ m / (m.factorial : ℝ) * t ^ (α - 1)) hx_pos.ne'
    rw [mul_zero, mul_one, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hx_pos.ne'] at hcomp
    rw [← hcomp]
    have hcongr :
        (∫ u in (0 : ℝ)..1, (x - x * u) ^ m / (m.factorial : ℝ) * (x * u) ^ (α - 1)) =
          (x ^ m * x ^ (α - 1) / (m.factorial : ℝ)) *
            ∫ u in (0 : ℝ)..1, u ^ (α - 1) * (1 - u) ^ (((m : ℝ) + 1) - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      rw [show x - x * u = x * (1 - u) by ring, mul_pow, Real.mul_rpow hx_pos.le hu.1,
        add_sub_cancel_right, Real.rpow_natCast]
      ring
    rw [hcongr, TauCeti.integral_rpow_mul_one_sub_rpow hα (by positivity)]
    have hxpow : x * (x ^ m * x ^ (α - 1)) = x ^ (α + (m : ℝ)) := by
      rw [← Real.rpow_natCast x m]
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      congr 1
      ring
    calc
      x * (x ^ m * x ^ (α - 1) / (m.factorial : ℝ) * ProbabilityTheory.beta α ((m : ℝ) + 1))
        = (x * (x ^ m * x ^ (α - 1))) / (m.factorial : ℝ) *
            ProbabilityTheory.beta α ((m : ℝ) + 1) := by ring
      _ = x ^ (α + (m : ℝ)) / (m.factorial : ℝ) *
            ProbabilityTheory.beta α ((m : ℝ) + 1) := by rw [hxpow]

/-- Closed rising double-step product evaluation of `(x I)^{n+1}(t^{\alpha - 1})(x)` for `0 < α`
and `0 ≤ x`. -/
theorem mulCoord_volterraIntegral_iterate_succ_rpow {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (n : ℕ) :
    ((mulCoord (𝕜 := ℝ) ∘ volterraIntegral (𝕜 := ℝ))^[n + 1]
        (fun t ↦ t ^ (α - 1))) x =
      x ^ (α + 2 * (n : ℝ) + 1) / ∏ j ∈ Finset.range (n + 1), (α + 2 * (j : ℝ)) := by
  induction n generalizing x with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.comp_apply, mulCoord_apply,
      RCLike.ofReal_real_eq_id, id_eq, volterraIntegral_def, Nat.cast_zero, mul_zero,
      add_zero, Finset.range_one, Finset.prod_singleton]
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero,
      mul_div_assoc', mul_comm x, ← Real.rpow_add_one' hx (by positivity : (0 : ℝ) < α + 1).ne']
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.comp_apply, mulCoord_apply]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hcongr :
        Set.EqOn
          ((mulCoord (𝕜 := ℝ) ∘ volterraIntegral (𝕜 := ℝ))^[n + 1]
            (fun t ↦ t ^ (α - 1)))
          (fun y ↦ y ^ (α + 2 * (n : ℝ) + 1) / ∏ j ∈ Finset.range (n + 1), (α + 2 * (j : ℝ)))
          (Set.uIcc 0 x) := by
      intro y hy
      rw [Set.uIcc_of_le hx] at hy
      exact ih hy.1
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [volterraIntegral_congr hcongr, volterraIntegral_def,
      intervalIntegral.integral_div, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by positivity : (0 : ℝ) < α + 2 * (n : ℝ) + 1 + 1).ne', sub_zero, div_div,
      mul_div_assoc', mul_comm x,
      ← Real.rpow_add_one' hx (by positivity : (0 : ℝ) < α + 2 * (n : ℝ) + 1 + 1 + 1).ne',
      Finset.prod_range_succ _ (n + 1), Nat.cast_succ]
    congr 1
    · congr 1
      ring
    · ring

/-- Gamma-quotient evaluation of `(x I)^{n+1}(t^{\alpha - 1})(x)` for `0 < α` and `0 ≤ x`. -/
theorem mulCoord_volterraIntegral_iterate_succ_rpow_eq_Gamma {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x)
    (n : ℕ) :
    ((mulCoord (𝕜 := ℝ) ∘ volterraIntegral (𝕜 := ℝ))^[n + 1]
        (fun t ↦ t ^ (α - 1))) x =
      x ^ (α + 2 * (n : ℝ) + 1) * Real.Gamma (α / 2) /
        (2 ^ (n + 1) * Real.Gamma ((n : ℝ) + α / 2 + 1)) := by
  rw [mulCoord_volterraIntegral_iterate_succ_rpow hα hx n, prod_add_two_mul_eq α n,
    show (n : ℝ) + α / 2 + 1 = α / 2 + (n : ℝ) + 1 by ring,
    Gamma_add_natCast_add_one (half_pos hα) n]
  have hΓ : Real.Gamma (α / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hα)).ne'
  have hpow : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  have hprod : (∏ j ∈ Finset.range (n + 1), (α / 2 + (j : ℝ))) ≠ 0 :=
    (prod_add_pos (half_pos hα) n).ne'
  field_simp

/-- Euler Beta evaluation of `(x I)^{n+1}(t^{\alpha - 1})(x)` for `0 < α` and `0 ≤ x`. -/
theorem mulCoord_volterraIntegral_iterate_succ_rpow_eq_beta {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x)
    (n : ℕ) :
    ((mulCoord (𝕜 := ℝ) ∘ volterraIntegral (𝕜 := ℝ))^[n + 1]
        (fun t ↦ t ^ (α - 1))) x =
      x ^ (α + 2 * (n : ℝ) + 1) / (2 ^ (n + 1) * (n.factorial : ℝ)) *
        ProbabilityTheory.beta (α / 2) (n + 1) := by
  rw [mulCoord_volterraIntegral_iterate_succ_rpow_eq_Gamma hα hx n, ProbabilityTheory.beta,
    Real.Gamma_nat_eq_factorial n, show α / 2 + ((n : ℝ) + 1) = (n : ℝ) + α / 2 + 1 by ring]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- Polynomial-kernel integral evaluation of `(x I)^{n+1}(t^{\alpha - 1})(x)` for `0 < α` and
`0 ≤ x`. -/
theorem mulCoord_volterraIntegral_iterate_succ_rpow_eq_kernel {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x)
    (n : ℕ) :
    ((mulCoord (𝕜 := ℝ) ∘ volterraIntegral (𝕜 := ℝ))^[n + 1]
        (fun t ↦ t ^ (α - 1))) x =
      x * ∫ t in (0 : ℝ)..x, (x ^ 2 - t ^ 2) ^ n / (2 ^ n * (n.factorial : ℝ)) * t ^ (α - 1) := by
  rw [mulCoord_volterraIntegral_iterate_succ_rpow_eq_beta hα hx n]
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [zero_mul, Real.zero_rpow (by positivity : (0 : ℝ) < _).ne', zero_div, zero_mul]
  · symm
    have hcomp := intervalIntegral.integral_comp_mul_left
      (a := (0 : ℝ)) (b := 1) (c := x)
      (fun t ↦ (x ^ 2 - t ^ 2) ^ n / (2 ^ n * (n.factorial : ℝ)) * t ^ (α - 1)) hx_pos.ne'
    rw [mul_zero, mul_one, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hx_pos.ne'] at hcomp
    rw [← hcomp]
    have hcongr :
        (∫ v in (0 : ℝ)..1,
            (x ^ 2 - (x * v) ^ 2) ^ n / (2 ^ n * (n.factorial : ℝ)) * (x * v) ^ (α - 1)) =
          ((x ^ 2) ^ n * x ^ (α - 1) / (2 ^ n * (n.factorial : ℝ))) *
            ∫ v in (0 : ℝ)..1, v ^ (α - 1) * (1 - v ^ 2) ^ n := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hv
      rw [show x ^ 2 - (x * v) ^ 2 = x ^ 2 * (1 - v ^ 2) by ring, mul_pow,
        Real.mul_rpow hx_pos.le hv.1]
      ring
    rw [hcongr, integral_rpow_mul_one_sub_sq_pow hα n]
    have hxpow : x * (x * ((x ^ 2) ^ n * x ^ (α - 1))) = x ^ (α + 2 * (n : ℝ) + 1) := by
      rw [← pow_mul, ← Real.rpow_natCast x (2 * n)]
      nth_rw 1 [← Real.rpow_one x]
      nth_rw 2 [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      congr 1
      push_cast
      ring
    rw [pow_succ 2 n]
    calc
      x * (x * (((x ^ 2) ^ n * x ^ (α - 1) / (2 ^ n * (n.factorial : ℝ))) *
          (ProbabilityTheory.beta (α / 2) ((n : ℝ) + 1) / 2)))
        = (x * (x * ((x ^ 2) ^ n * x ^ (α - 1)))) / (2 ^ n * 2 * (n.factorial : ℝ)) *
            ProbabilityTheory.beta (α / 2) ((n : ℝ) + 1) := by ring
      _ = x ^ (α + 2 * (n : ℝ) + 1) / (2 ^ n * 2 * (n.factorial : ℝ)) *
            ProbabilityTheory.beta (α / 2) ((n : ℝ) + 1) := by rw [hxpow]

/-- Expansion of `(x I)^{n+1}(t^{\alpha - 1})(x)` as a signed Bessel sum of Cauchy repeated
integrals for `0 < α` and `0 ≤ x`. -/
theorem mulCoord_volterraIntegral_iterate_succ_rpow_eq_sum_cauchy {α x : ℝ} (hα : 0 < α)
    (hx : 0 ≤ x) (n : ℕ) :
    ((mulCoord (𝕜 := ℝ) ∘ volterraIntegral (𝕜 := ℝ))^[n + 1]
        (fun t ↦ t ^ (α - 1))) x =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) * x ^ (n + 1 - k) *
          ∫ t in (0 : ℝ)..x, (x - t) ^ (n + k) / ((n + k).factorial : ℝ) * t ^ (α - 1) := by
  rw [mulCoord_volterraIntegral_iterate_succ_rpow_eq_kernel hα hx n]
  have hfun :
      (fun t : ℝ ↦ (x ^ 2 - t ^ 2) ^ n / (2 ^ n * (n.factorial : ℝ)) * t ^ (α - 1)) =
        fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ k * (n.choose k : ℝ) * (2 * x) ^ (n - k) / (2 ^ n * (n.factorial : ℝ))) *
            ((x - t) ^ (n + k) * t ^ (α - 1)) := by
    ext t
    have hsq : (x ^ 2 - t ^ 2) ^ n = (x - t) ^ n * (x + t) ^ n := by
      rw [← mul_pow]
      congr 1
      ring
    rw [hsq, add_pow_eq_sum_sub n x t, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add]
    ring
  have hint : ∀ k ∈ Finset.range (n + 1),
      IntervalIntegrable
        (fun t : ℝ ↦
          ((-1 : ℝ) ^ k * (n.choose k : ℝ) * (2 * x) ^ (n - k) / (2 ^ n * (n.factorial : ℝ))) *
            ((x - t) ^ (n + k) * t ^ (α - 1)))
        MeasureTheory.volume 0 x := by
    intro k _
    have hrpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (α - 1)) MeasureTheory.volume 0 x :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hcont : ContinuousOn (fun t : ℝ ↦ (x - t) ^ (n + k)) (Set.uIcc 0 x) :=
      ((continuous_const.sub continuous_id).pow (n + k)).continuousOn
    have hprod := hrpow.continuousOn_mul hcont
    exact hprod.const_mul _
  rw [hfun, intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [intervalIntegral.integral_const_mul]
  have hpull :
      (∫ t in (0 : ℝ)..x, (x - t) ^ (n + k) / ((n + k).factorial : ℝ) * t ^ (α - 1)) =
        (1 / ((n + k).factorial : ℝ)) * ∫ t in (0 : ℝ)..x, (x - t) ^ (n + k) * t ^ (α - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  rw [hpull]
  have hbessel := choose_mul_two_pow_mul_factorial_real hkn
  have hfac_nk : ((n + k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))
  have hden : (2 ^ n * (n.factorial : ℝ)) ≠ 0 := by positivity
  have hxpow : x * (2 * x) ^ (n - k) = (2 : ℝ) ^ (n - k) * x ^ (n + 1 - k) := by
    rw [mul_pow, show n + 1 - k = 1 + (n - k) by omega, pow_add, pow_one]
    ring
  set J : ℝ := ∫ t in (0 : ℝ)..x, (x - t) ^ (n + k) * t ^ (α - 1)
  calc
    x * (((-1 : ℝ) ^ k * (n.choose k : ℝ) * (2 * x) ^ (n - k) / (2 ^ n * (n.factorial : ℝ))) * J)
      = ((-1 : ℝ) ^ k * (x * (2 * x) ^ (n - k)) *
          ((n.choose k : ℝ) * ((n + k).factorial : ℝ)) *
            ((1 / ((n + k).factorial : ℝ)) * J)) /
          (2 ^ n * (n.factorial : ℝ)) := by
          field_simp
    _ = ((-1 : ℝ) ^ k * x ^ (n + 1 - k) *
          ((n.choose k : ℝ) * (2 : ℝ) ^ (n - k) * ((n + k).factorial : ℝ)) *
            ((1 / ((n + k).factorial : ℝ)) * J)) /
          (2 ^ n * (n.factorial : ℝ)) := by
          rw [hxpow]
          ring
    _ = ((-1 : ℝ) ^ k * x ^ (n + 1 - k) *
          (2 ^ n * (n.factorial : ℝ) * (Nat.besselNumber n k : ℝ)) *
            ((1 / ((n + k).factorial : ℝ)) * J)) /
          (2 ^ n * (n.factorial : ℝ)) := by rw [hbessel]
    _ = (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) * x ^ (n + 1 - k) *
          ((1 / ((n + k).factorial : ℝ)) * J) := by
          field_simp

/-- Normal-ordered signed Bessel expansion of `(x I)^{n+1}(t^{\alpha - 1})(x)` in terms of
iterated Volterra integrals `I^{n+1+k}(t^{\alpha - 1})(x)` for `0 < α` and `0 ≤ x`. -/
theorem mulCoord_volterraIntegral_iterate_succ_rpow_eq_sum {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x)
    (n : ℕ) :
    ((mulCoord (𝕜 := ℝ) ∘ volterraIntegral (𝕜 := ℝ))^[n + 1]
        (fun t ↦ t ^ (α - 1))) x =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) * x ^ (n + 1 - k) *
          ((volterraIntegral (𝕜 := ℝ))^[n + 1 + k] (fun t ↦ t ^ (α - 1))) x := by
  rw [mulCoord_volterraIntegral_iterate_succ_rpow_eq_sum_cauchy hα hx n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show n + 1 + k = (n + k) + 1 by omega, volterraIntegral_iterate_succ_rpow_eq_cauchy hα hx]

/-- Signed Bessel–Euler Beta series expansion of `(x I)^{n+1}(t^{\alpha - 1})(x)` for `0 < α` and
`0 ≤ x`. -/
theorem mulCoord_volterraIntegral_iterate_succ_rpow_eq_sum_beta {α x : ℝ} (hα : 0 < α)
    (hx : 0 ≤ x) (n : ℕ) :
    ((mulCoord (𝕜 := ℝ) ∘ volterraIntegral (𝕜 := ℝ))^[n + 1]
        (fun t ↦ t ^ (α - 1))) x =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) / ((n + k).factorial : ℝ)) *
          x ^ (α + 2 * (n : ℝ) + 1) * ProbabilityTheory.beta α (n + k + 1) := by
  rw [mulCoord_volterraIntegral_iterate_succ_rpow_eq_sum hα hx n]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 + k = (n + k) + 1 by omega, volterraIntegral_iterate_succ_rpow_eq_beta hα hx]
  have hxpow := pow_mul_rpow_eq_rpow hα hx hkn
  have hbeta : ProbabilityTheory.beta α (((n + k : ℕ) : ℝ) + 1) =
      ProbabilityTheory.beta α ((n : ℝ) + (k : ℝ) + 1) := by
    rw [Nat.cast_add]
  rw [hbeta]
  linear_combination
    ((-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) / ((n + k).factorial : ℝ)) *
      ProbabilityTheory.beta α ((n : ℝ) + (k : ℝ) + 1) * hxpow

/-- Signed Bessel–Gamma series expansion of `(x I)^{n+1}(t^{\alpha - 1})(x)` for `0 < α` and
`0 ≤ x`. -/
theorem mulCoord_volterraIntegral_iterate_succ_rpow_eq_sum_Gamma {α x : ℝ} (hα : 0 < α)
    (hx : 0 ≤ x) (n : ℕ) :
    ((mulCoord (𝕜 := ℝ) ∘ volterraIntegral (𝕜 := ℝ))^[n + 1]
        (fun t ↦ t ^ (α - 1))) x =
      x ^ (α + 2 * (n : ℝ) + 1) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) * Real.Gamma α /
            Real.Gamma (α + (n : ℝ) + (k : ℝ) + 1) := by
  rw [mulCoord_volterraIntegral_iterate_succ_rpow_eq_sum hα hx n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 + k = (n + k) + 1 by omega, volterraIntegral_iterate_succ_rpow_eq_Gamma hα hx]
  have hxpow := pow_mul_rpow_eq_rpow hα hx hkn
  have hG : Real.Gamma (α + ((n + k : ℕ) : ℝ) + 1) =
      Real.Gamma (α + (n : ℝ) + (k : ℝ) + 1) := by
    rw [Nat.cast_add, ← add_assoc]
  rw [hG]
  linear_combination
    ((-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) * Real.Gamma α /
      Real.Gamma (α + (n : ℝ) + (k : ℝ) + 1)) * hxpow

/-- Signed Bessel rising-product series expansion of `(x I)^{n+1}(t^{\alpha - 1})(x)` for `0 < α`
and `0 ≤ x`. -/
theorem mulCoord_volterraIntegral_iterate_succ_rpow_eq_sum_prod {α x : ℝ} (hα : 0 < α)
    (hx : 0 ≤ x) (n : ℕ) :
    ((mulCoord (𝕜 := ℝ) ∘ volterraIntegral (𝕜 := ℝ))^[n + 1]
        (fun t ↦ t ^ (α - 1))) x =
      x ^ (α + 2 * (n : ℝ) + 1) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) /
            ∏ j ∈ Finset.range (n + k + 1), (α + (j : ℝ)) := by
  rw [mulCoord_volterraIntegral_iterate_succ_rpow_eq_sum hα hx n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 + k = (n + k) + 1 by omega, volterraIntegral_iterate_succ_rpow hα hx]
  have hxpow := pow_mul_rpow_eq_rpow hα hx hkn
  linear_combination
    ((-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) /
      ∏ j ∈ Finset.range (n + k + 1), (α + (j : ℝ))) * hxpow

/-- Rational rising-factorial generating function for the Bessel numbers of the second kind: for
`0 < α` and `n : ℕ`, the reciprocal double-step product `1 / ∏_{j=0}^n (α + 2j)` equals
`∑_{k=0}^n (-1)^k a(n, k) / ∏_{j=0}^{n+k} (α + j)`. -/
theorem inv_prod_add_two_mul_eq_sum_besselNumber {α : ℝ} (hα : 0 < α) (n : ℕ) :
    1 / (∏ j ∈ Finset.range (n + 1), (α + 2 * (j : ℝ))) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (Nat.besselNumber n k : ℝ) /
          ∏ j ∈ Finset.range (n + k + 1), (α + (j : ℝ)) := by
  have h1 := mulCoord_volterraIntegral_iterate_succ_rpow hα zero_le_one n
  have h2 := mulCoord_volterraIntegral_iterate_succ_rpow_eq_sum_prod hα zero_le_one n
  rw [Real.one_rpow] at h1
  rw [Real.one_rpow, one_mul] at h2
  exact h1.symm.trans h2

end

end Papers.arxiv_2511_09817

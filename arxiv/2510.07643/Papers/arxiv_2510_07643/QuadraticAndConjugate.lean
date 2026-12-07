module

public import Papers.arxiv_2510_07643.Defs

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery Asiryan, "On the Irreducibility of
   the Cuboid Polynomial $P_{a,u}(t)$", arXiv:2510.07643 (v2), https://arxiv.org/abs/2510.07643.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Conjugate Quartic Exclusion, Even Quadratic Criterion, and Discriminant Obstruction

This module formalizes the exclusion of conjugate $4+4$ factorizations $P_{a,u}(t) = F(t)F(-t)$,
the necessary and sufficient criterion for an even quadratic divisor $(t^2 + q) \mid P_{a,u}(t)$,
the $2$-adic discriminant obstruction preventing integer solutions $A_0 = a^2 u^2$, and the
resulting absence of even quadratic and linear divisors of $P_{a,u}(t)$ in $\mathbb{Z}[t]$.

## Main declarations

- `no_conjugate_quartic_factorization`: impossibility of $P_{a,u}(t) = F(t)F(-t)$ for monic
  quartic $F \in \mathbb{Z}[t]$ when $a, u \neq 0$ and $\Delta = u^2 - a^2 \neq 0$.
- `X_sq_add_dvd_cuboidPoly_iff`: equivalence $(t^2 + q) \mid P_{a,u}(t) \iff Q(-q) = 0$.
- `cuboidQuartic_eval_neg_eq_quadratic`: expansion of $Q(-q)$ as a quadratic in $A_0 = a^2 u^2$.
- `discriminant_A0_eq`: identity $\mathrm{Disc}_{A_0} = b^2 - 4c = 32\Delta^2 q^2$.
- `discriminant_A0_not_isSquare`: non-squareness of $32\Delta^2 q^2$ in $\mathbb{Z}$ via $2$-adic
  valuation parity.
- `no_int_solution_A0_quadratic`: non-existence of integer roots $A_0 \in \mathbb{Z}$ when
  $\Delta, q \neq 0$.
- `no_even_quadratic_dvd_cuboidPoly`, `no_linear_dvd_cuboidPoly`: non-divisibility of $P_{a,u}(t)$
  by $t^2 + q$ or $t - r$ in $\mathbb{Z}[t]$ for distinct positive integers $a, u$.

## Source correspondence

- `thm:caseC-impossible` (Section 2, Case (C)): `no_conjugate_quartic_factorization`,
  `no_conjugate_quartic_factorization_of_pos`.
- `lem:even-quadratic-criterion` (Section 6, Step 1): `X_sq_add_dvd_cuboidPoly_iff`.
- `prop:disc`, `cor:no-int-A0` (Section 6, Step 2): `cuboidQuartic_eval_neg_eq_quadratic`,
  `discriminant_A0_eq`, `discriminant_A0_not_isSquare`, `no_int_solution_A0_quadratic`.
- `thm:no-2-6`, `prop:others-to-26` (Sections 6–7): `no_even_quadratic_dvd_cuboidPoly`,
  `no_linear_dvd_cuboidPoly`.
- Source version: `arXiv:2510.07643v2`.
-/

public section

namespace Papers.arxiv_2510_07643

open Polynomial

/-! ### Case (C): Conjugate Quartic Factorization -/

private lemma conjugate_quartic_coeffs {a u α β γ δ : ℤ}
    (hfac : cuboidPoly a u =
      (X ^ 4 + C α * X ^ 3 + C β * X ^ 2 + C γ * X + C δ) *
        (X ^ 4 - C α * X ^ 3 + C β * X ^ 2 - C γ * X + C δ)) :
    2 * β - α ^ 2 = 6 * cuboidDelta a u ∧
      β ^ 2 + 2 * δ - 2 * α * γ = (cuboidDelta a u) ^ 2 - 2 * (a ^ 2 * u ^ 2) ∧
      2 * β * δ - γ ^ 2 = -6 * cuboidDelta a u * (a ^ 2 * u ^ 2) ∧
      δ ^ 2 = (a ^ 2 * u ^ 2) ^ 2 := by
  have hexp :
      (X ^ 4 + C α * X ^ 3 + C β * X ^ 2 + C γ * X + C δ) *
          (X ^ 4 - C α * X ^ 3 + C β * X ^ 2 - C γ * X + C δ) =
        X ^ 8 + C (2 * β - α ^ 2) * X ^ 6 + C (β ^ 2 + 2 * δ - 2 * α * γ) * X ^ 4 +
          C (2 * β * δ - γ ^ 2) * X ^ 2 + C (δ ^ 2) := by
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hexp] at hfac
  have hc6 := congr_arg (fun p : Polynomial ℤ ↦ p.coeff 6) hfac
  have hc4 := congr_arg (fun p : Polynomial ℤ ↦ p.coeff 4) hfac
  have hc2 := congr_arg (fun p : Polynomial ℤ ↦ p.coeff 2) hfac
  have hc0 := congr_arg (fun p : Polynomial ℤ ↦ p.coeff 0) hfac
  simp only [cuboidPoly_def, cuboidCoeffA_apply, cuboidCoeffB_apply, cuboidCoeffC_apply,
    cuboidCoeffD_apply, cuboidDelta_apply, coeff_add, coeff_X_pow, coeff_C_mul, coeff_C]
    at hc6 hc4 hc2 hc0
  norm_num at hc6 hc4 hc2 hc0
  rw [cuboidDelta_apply]
  refine ⟨hc6.symm, ?_, ?_, ?_⟩
  · linear_combination hc4.symm
  · linear_combination -hc2
  · linear_combination -hc0

private lemma conjugate_delta_eq {a u α β γ δ : ℤ} (hΔ : cuboidDelta a u ≠ 0)
    (hC1 : 2 * β - α ^ 2 = 6 * cuboidDelta a u)
    (hC2 : β ^ 2 + 2 * δ - 2 * α * γ = (cuboidDelta a u) ^ 2 - 2 * (a ^ 2 * u ^ 2))
    (hC3 : 2 * β * δ - γ ^ 2 = -6 * cuboidDelta a u * (a ^ 2 * u ^ 2))
    (hC4 : δ ^ 2 = (a ^ 2 * u ^ 2) ^ 2) :
    δ = a ^ 2 * u ^ 2 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hC4 with hpos | hneg
  · exact hpos
  · by_cases hA0 : a ^ 2 * u ^ 2 = 0
    · simp [hneg, hA0]
    · exfalso
      have hsqsum : γ ^ 2 + (a * u * α) ^ 2 = 0 := by
        linear_combination -hC3 - (a ^ 2 * u ^ 2) * hC1 + (2 * β) * hneg
      have hγ : γ = 0 := by
        have h1 : γ ^ 2 ≤ 0 := by linarith [sq_nonneg (a * u * α)]
        exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg γ))
      have hauα : a * u * α = 0 := by
        have h1 : (a * u * α) ^ 2 ≤ 0 := by linarith [sq_nonneg γ]
        exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg (a * u * α)))
      have hau : a * u ≠ 0 := by
        intro h
        apply hA0
        linear_combination (a * u) * h
      have hα : α = 0 := (mul_eq_zero.mp hauα).resolve_left hau
      have hΔsq : 32 * (cuboidDelta a u) ^ 2 = 0 := by
        linear_combination 4 * hC2 - (2 * β + 6 * cuboidDelta a u) * hC1 - 8 * hneg -
          (2 * β + 6 * cuboidDelta a u) * α * hα + 8 * α * hγ
      have hΔ0 : cuboidDelta a u = 0 := by
        have h1 : (cuboidDelta a u) ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp h1
      exact hΔ hΔ0

private lemma int_dvd_of_sq_dvd_sq {m γ : ℤ} (h : m ^ 2 ∣ γ ^ 2) : m ∣ γ := by
  rw [← Int.natAbs_dvd_natAbs] at h ⊢
  rw [Int.natAbs_pow, Int.natAbs_pow] at h
  exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h

private lemma conjugate_delta_zero {a u α β γ δ : ℤ} (ha : a ≠ 0) (hu : u ≠ 0)
    (hC1 : 2 * β - α ^ 2 = 6 * cuboidDelta a u)
    (hC2 : β ^ 2 + 2 * δ - 2 * α * γ = (cuboidDelta a u) ^ 2 - 2 * (a ^ 2 * u ^ 2))
    (hC3 : 2 * β * δ - γ ^ 2 = -6 * cuboidDelta a u * (a ^ 2 * u ^ 2))
    (hδ : δ = a ^ 2 * u ^ 2) :
    cuboidDelta a u = 0 := by
  set m : ℤ := a * u
  set Δ : ℤ := cuboidDelta a u
  have hm : m ≠ 0 := mul_ne_zero ha hu
  have hm2 : m ^ 2 = a ^ 2 * u ^ 2 := by dsimp [m]; ring
  have hγsq : γ ^ 2 = m ^ 2 * (α ^ 2 + 12 * Δ) := by
    linear_combination -hC3 + m ^ 2 * hC1 + (2 * β) * hδ + (2 * β + 6 * Δ) * hm2
  have hdvd : m ∣ γ := int_dvd_of_sq_dvd_sq ⟨α ^ 2 + 12 * Δ, hγsq⟩
  obtain ⟨κ, hγ⟩ := hdvd
  have hκsq : κ ^ 2 = α ^ 2 + 12 * Δ := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hm)
    linear_combination hγsq - (γ + m * κ) * hγ
  set s : ℤ := κ + α
  set t : ℤ := κ - α
  have hst : s * t = 12 * Δ := by
    dsimp [s, t]
    linear_combination hκsq
  have hβ8 : 8 * β = s ^ 2 + t ^ 2 := by
    dsimp [s, t]
    linear_combination 4 * hC1 - 2 * hκsq
  have hαγ4 : 4 * (α * γ) = m * (s ^ 2 - t ^ 2) := by
    dsimp [s, t]
    linear_combination 4 * α * hγ
  have h576 : 9 * (s ^ 2 + t ^ 2) ^ 2 - 288 * m * (s ^ 2 - t ^ 2) +
      2304 * m ^ 2 - 4 * (s * t) ^ 2 = 0 := by
    linear_combination 576 * hC2 - (9 * (8 * β + s ^ 2 + t ^ 2)) * hβ8 +
      288 * hαγ4 - 1152 * hδ - 2304 * hm2 - 4 * (s * t + 12 * Δ) * hst
  have hsos : (3 * s ^ 2 - 3 * t ^ 2 - 48 * m) ^ 2 + 32 * (s * t) ^ 2 = 0 := by
    linear_combination h576
  have hst_sq : (s * t) ^ 2 = 0 := by
    have hle : 32 * (s * t) ^ 2 ≤ 0 := by
      linarith [sq_nonneg (3 * s ^ 2 - 3 * t ^ 2 - 48 * m)]
    have hge : 0 ≤ (s * t) ^ 2 := sq_nonneg (s * t)
    linarith
  have hst0 : s * t = 0 := sq_eq_zero_iff.mp hst_sq
  have h12Δ : 12 * Δ = 0 := by linarith
  exact (mul_eq_zero.mp h12Δ).resolve_left (by decide)

/-- **Case (C) impossibility** (`thm:caseC-impossible`): for nonzero integers $a, u$ with
$\Delta = u^2 - a^2 \neq 0$, $P_{a,u}(t)$ does not factor in $\mathbb{Z}[t]$ as a conjugate
pair $F(t)\,F(-t)$ with $F(t) = t^4 + \alpha t^3 + \beta t^2 + \gamma t + \delta$. -/
theorem no_conjugate_quartic_factorization {a u : ℤ} (ha : a ≠ 0) (hu : u ≠ 0)
    (hΔ : cuboidDelta a u ≠ 0) (α β γ δ : ℤ) :
    cuboidPoly a u ≠
      (X ^ 4 + C α * X ^ 3 + C β * X ^ 2 + C γ * X + C δ) *
        (X ^ 4 - C α * X ^ 3 + C β * X ^ 2 - C γ * X + C δ) := by
  intro hfac
  obtain ⟨hC1, hC2, hC3, hC4⟩ := conjugate_quartic_coeffs hfac
  have hδ := conjugate_delta_eq hΔ hC1 hC2 hC3 hC4
  exact hΔ (conjugate_delta_zero ha hu hC1 hC2 hC3 hδ)

/-- Convenience specialization of `no_conjugate_quartic_factorization` for distinct positive
integers $a, u$ (in particular, coprime $a \neq u > 0$). -/
theorem no_conjugate_quartic_factorization_of_pos {a u : ℤ} (ha : 0 < a) (hu : 0 < u)
    (hne : a ≠ u) (α β γ δ : ℤ) :
    cuboidPoly a u ≠
      (X ^ 4 + C α * X ^ 3 + C β * X ^ 2 + C γ * X + C δ) *
        (X ^ 4 - C α * X ^ 3 + C β * X ^ 2 - C γ * X + C δ) :=
  no_conjugate_quartic_factorization ha.ne' hu.ne' (cuboidDelta_ne_zero ha hu hne) α β γ δ

/-! ### Even Quadratic Divisor Criterion (`lem:even-quadratic-criterion`) -/

/-- **Even quadratic divisor criterion** (`lem:even-quadratic-criterion`): for any
$a, u, q \in \mathbb{Z}$, $(t^2 + q) \mid P_{a,u}(t)$ in $\mathbb{Z}[t]$ if and only if
$Q(-q) = 0$. -/
theorem X_sq_add_dvd_cuboidPoly_iff (a u q : ℤ) :
    (X ^ 2 + C q) ∣ cuboidPoly a u ↔ (cuboidQuartic a u).eval (-q) = 0 := by
  have hdiv0 := modByMonic_add_div (cuboidQuartic a u) (X - C (-q))
  rw [modByMonic_X_sub_C_eq_C_eval, C_neg, sub_neg_eq_add] at hdiv0
  set R : Polynomial ℤ := (cuboidQuartic a u) /ₘ (X + C q)
  set s : ℤ := (cuboidQuartic a u).eval (-q)
  have hdiv : C s + (X + C q) * R = cuboidQuartic a u := hdiv0
  have hcomp : (X ^ 2 + C q) * (R.comp (X ^ 2)) + C s = cuboidPoly a u := by
    calc
      (X ^ 2 + C q) * (R.comp (X ^ 2)) + C s
          = (C s + (X + C q) * R).comp (X ^ 2) := by
            simp only [add_comp, C_comp, mul_comp, X_comp]
            ring
      _ = (cuboidQuartic a u).comp (X ^ 2) := by rw [hdiv]
      _ = cuboidPoly a u := (cuboidPoly_eq_comp_X_sq a u).symm
  constructor
  · intro hdvd
    have hdvdC : (X ^ 2 + C q) ∣ C s := by
      have hdvd' : (X ^ 2 + C q) ∣ ((X ^ 2 + C q) * (R.comp (X ^ 2)) + C s) := by
        rwa [hcomp]
      exact (dvd_add_right (dvd_mul_right _ _)).mp hdvd'
    by_contra hs
    have hdeg := Polynomial.natDegree_le_of_dvd hdvdC (C_ne_zero.mpr hs)
    have hdeg2 : (X ^ 2 + C q : Polynomial ℤ).natDegree = 2 := by compute_degree!
    rw [hdeg2, natDegree_C] at hdeg
    omega
  · intro hs
    rw [← hcomp]
    have hs0 : C s = 0 := by simp [s, hs]
    rw [hs0, add_zero]
    exact dvd_mul_right _ _

/-! ### Discriminant Obstruction (`prop:disc`, `cor:no-int-A0`) -/

/-- Rewriting $Q(-q)$ as a monic quadratic polynomial in $A_0 = a^2 u^2$ with coefficients
depending on $\Delta = u^2 - a^2$ and $q$. -/
theorem cuboidQuartic_eval_neg_eq_quadratic (a u q : ℤ) :
    (cuboidQuartic a u).eval (-q) =
      (a ^ 2 * u ^ 2) ^ 2 + (6 * cuboidDelta a u * q - 2 * q ^ 2) * (a ^ 2 * u ^ 2) +
        ((cuboidDelta a u) ^ 2 * q ^ 2 - 6 * cuboidDelta a u * q ^ 3 + q ^ 4) := by
  simp only [cuboidQuartic_eval, cuboidCoeffA_apply, cuboidCoeffB_apply, cuboidCoeffC_apply,
    cuboidCoeffD_apply]
  ring

/-- Discriminant identity $\mathrm{Disc}_{A_0} = b^2 - 4c = 32\Delta^2 q^2$ for the quadratic
$A_0^2 + (6\Delta q - 2q^2)A_0 + (\Delta^2 q^2 - 6\Delta q^3 + q^4)$. -/
theorem discriminant_A0_eq (Δ q : ℤ) :
    (6 * Δ * q - 2 * q ^ 2) ^ 2 - 4 * (Δ ^ 2 * q ^ 2 - 6 * Δ * q ^ 3 + q ^ 4) =
      32 * Δ ^ 2 * q ^ 2 := by
  ring

/-- **Irrationality of would-be roots** (`prop:disc`): when $\Delta \neq 0$ and $q \neq 0$,
$32\Delta^2 q^2$ has odd $2$-adic valuation $5 + 2\nu_2(\Delta q)$ and is therefore not a
perfect square in $\mathbb{Z}$. -/
theorem discriminant_A0_not_isSquare {Δ q : ℤ} (hΔ : Δ ≠ 0) (hq : q ≠ 0) :
    ¬ IsSquare (32 * Δ ^ 2 * q ^ 2) := by
  rintro ⟨r, hr⟩
  have hnat : 32 * (Δ * q).natAbs ^ 2 = r.natAbs ^ 2 := by
    have habs := congr_arg Int.natAbs hr
    have hrew : 32 * Δ ^ 2 * q ^ 2 = ((32 : ℕ) : ℤ) * (Δ * q) ^ 2 := by ring
    rw [hrew, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow, Int.natAbs_mul, ← sq] at habs
    rw [← Int.natAbs_mul, Int.natAbs_pow] at habs
    exact habs
  have hn0 : (Δ * q).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mul_ne_zero hΔ hq)
  have hr0 : r.natAbs ≠ 0 := by
    intro h
    rw [h] at hnat
    simp [hn0] at hnat
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hem := congr_arg (emultiplicity 2) hnat
  have h32 : (32 : ℕ) = 2 ^ 5 := by norm_num
  rw [h32, hp2.emultiplicity_mul, hp2.emultiplicity_pow_self, hp2.emultiplicity_pow,
    hp2.emultiplicity_pow] at hem
  have hfin_n : FiniteMultiplicity 2 (Δ * q).natAbs :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.pos_of_ne_zero hn0⟩
  have hfin_r : FiniteMultiplicity 2 r.natAbs :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.pos_of_ne_zero hr0⟩
  rw [hfin_n.emultiplicity_eq_multiplicity, hfin_r.emultiplicity_eq_multiplicity] at hem
  norm_cast at hem
  omega

/-- **No integer solution for $A_0$** (`cor:no-int-A0`): for $\Delta \neq 0$ and $q \neq 0$, the
quadratic equation $A_0^2 + (6\Delta q - 2q^2)A_0 + (\Delta^2 q^2 - 6\Delta q^3 + q^4) = 0$
has no solution $A_0 \in \mathbb{Z}$. -/
theorem no_int_solution_A0_quadratic {Δ q : ℤ} (hΔ : Δ ≠ 0) (hq : q ≠ 0) (A₀ : ℤ) :
    A₀ ^ 2 + (6 * Δ * q - 2 * q ^ 2) * A₀ +
      (Δ ^ 2 * q ^ 2 - 6 * Δ * q ^ 3 + q ^ 4) ≠ 0 := by
  intro h
  apply discriminant_A0_not_isSquare hΔ hq
  refine ⟨2 * A₀ + (6 * Δ * q - 2 * q ^ 2), ?_⟩
  linear_combination -4 * h - discriminant_A0_eq Δ q

/-! ### Exclusion of Even Quadratic and Linear Divisors -/

/-- For distinct positive integers $a, u$, no even quadratic polynomial $t^2 + q$ ($q \in
\mathbb{Z}$) divides $P_{a,u}(t)$ in $\mathbb{Z}[t]$. -/
theorem no_even_quadratic_dvd_cuboidPoly {a u : ℤ} (ha : 0 < a) (hu : 0 < u) (hne : a ≠ u)
    (q : ℤ) : ¬ ((X ^ 2 + C q) ∣ cuboidPoly a u) := by
  rw [X_sq_add_dvd_cuboidPoly_iff]
  by_cases hq : q = 0
  · subst hq
    simp only [neg_zero, cuboidQuartic_eval, cuboidCoeffD_apply, ne_eq, zero_pow,
      OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero, add_zero, zero_add]
    positivity
  · rw [cuboidQuartic_eval_neg_eq_quadratic]
    exact no_int_solution_A0_quadratic (cuboidDelta_ne_zero ha hu hne) hq (a ^ 2 * u ^ 2)

/-- For distinct positive integers $a, u$, no monic linear polynomial $t - r$ ($r \in
\mathbb{Z}$) divides $P_{a,u}(t)$ in $\mathbb{Z}[t]$ (in particular, $P_{a,u}$ has no
integer roots). -/
theorem no_linear_dvd_cuboidPoly {a u : ℤ} (ha : 0 < a) (hu : 0 < u) (hne : a ≠ u)
    (r : ℤ) : ¬ ((X - C r) ∣ cuboidPoly a u) := by
  intro hdvd
  have hroot : (cuboidPoly a u).eval r = 0 := (dvd_iff_isRoot.mp hdvd).eq_zero
  have hq : (cuboidQuartic a u).eval (-( -(r ^ 2))) = 0 := by
    rw [neg_neg, ← eval_X_pow, ← eval_comp, ← cuboidPoly_eq_comp_X_sq]
    exact hroot
  have hdvd2 : (X ^ 2 + C (-(r ^ 2))) ∣ cuboidPoly a u :=
    (X_sq_add_dvd_cuboidPoly_iff a u (-(r ^ 2))).mpr hq
  exact no_even_quadratic_dvd_cuboidPoly ha hu hne (-(r ^ 2)) hdvd2

end Papers.arxiv_2510_07643

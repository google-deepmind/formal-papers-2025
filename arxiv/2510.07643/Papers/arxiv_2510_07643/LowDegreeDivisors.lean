module

public import Papers.arxiv_2510_07643.Defs
public import Papers.arxiv_2510_07643.QuadraticAndConjugate
public import Papers.arxiv_2510_07643.StarEquation

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.GaussLemma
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
# Low-Degree Divisors and Even-Quartic Factorizations of $P_{a,u}(t)$

This module formalizes the polynomial helper lemmas and low-degree divisor exclusions for the
cuboid polynomial $P_{a,u}(t) \in \mathbb{Z}[t]$:

* Derivation of $(\star)$ for even-even $4+4$ factorizations
  (`even_quartic_factorization_starEquation`) and exclusion of even-even $4+4$ factorizations
  (`no_even_quartic_factorization`).
* Exclusion of quadratic divisors (`no_quadratic_dvd_cuboidPoly`) and $2+6$ factorizations
  (`no_two_plus_six_factorization`).
* Exclusion of cubic divisors (`no_cubic_dvd_cuboidPoly`).
-/

public section

namespace Papers.arxiv_2510_07643

open Polynomial

/-! ### Polynomial Helpers over $\mathbb{Z}$ and $\mathbb{Q}$ -/

/-- Expansion of a monic linear polynomial in $\mathbb{Z}[t]$ in terms of its constant term. -/
lemma monic_natDegree_one_eq {P : Polynomial ℤ} (hm : P.Monic) (hd : P.natDegree = 1) :
    P = X - C (-P.coeff 0) := by
  ext n
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
  · simp only [coeff_sub, coeff_X, coeff_C, one_ne_zero, ↓reduceIte, zero_sub, neg_neg]
  · have hlc : P.coeff 1 = 1 := by rw [← hd]; exact hm.leadingCoeff
    simp only [coeff_sub, coeff_X, coeff_C, ↓reduceIte, one_ne_zero, sub_zero, hlc]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp only [coeff_sub, coeff_X, coeff_C, show 1 ≠ n by omega, show n ≠ 0 by omega,
      ↓reduceIte, sub_zero]

/-- Expansion of a monic quadratic polynomial in $\mathbb{Z}[t]$ in terms of its coefficients. -/
lemma monic_natDegree_two_eq {P : Polynomial ℤ} (hm : P.Monic) (hd : P.natDegree = 2) :
    P = X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
  ext n
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | rfl | hn
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num
  · have hlc : P.coeff 2 = 1 := by rw [← hd]; exact hm.leadingCoeff
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, hlc]; norm_num
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
      show n ≠ 2 by omega, show 1 ≠ n by omega, show n ≠ 0 by omega, ↓reduceIte, mul_zero,
      add_zero]

/-- Expansion of a monic cubic polynomial in $\mathbb{Z}[t]$ in terms of its coefficients. -/
lemma monic_natDegree_three_eq {P : Polynomial ℤ} (hm : P.Monic) (hd : P.natDegree = 3) :
    P = X ^ 3 + C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
  ext n
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | rfl | hn
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num
  · have hlc : P.coeff 3 = 1 := by rw [← hd]; exact hm.leadingCoeff
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, hlc]; norm_num
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
      show n ≠ 3 by omega, show n ≠ 2 by omega, show 1 ≠ n by omega, show n ≠ 0 by omega,
      ↓reduceIte, mul_zero, add_zero]

/-- Expansion of a monic quartic polynomial in $\mathbb{Z}[t]$ in terms of its coefficients. -/
lemma monic_natDegree_four_eq {P : Polynomial ℤ} (hm : P.Monic) (hd : P.natDegree = 4) :
    P = X ^ 4 + C (P.coeff 3) * X ^ 3 + C (P.coeff 2) * X ^ 2 +
      C (P.coeff 1) * X + C (P.coeff 0) := by
  ext n
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n) with
    rfl | rfl | rfl | rfl | rfl | hn
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num
  · have hlc : P.coeff 4 = 1 := by rw [← hd]; exact hm.leadingCoeff
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, hlc]; norm_num
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
      show n ≠ 4 by omega, show n ≠ 3 by omega, show n ≠ 2 by omega, show 1 ≠ n by omega,
      show n ≠ 0 by omega, ↓reduceIte, mul_zero, add_zero]

/-- Any divisor in $\mathbb{Z}[t]$ of a monic polynomial has a monic associate of the same
degree dividing it. -/
lemma exists_monic_dvd_of_dvd {P Q : Polynomial ℤ} (hQ : Q.Monic) (hdvd : P ∣ Q) :
    ∃ P₀ : Polynomial ℤ, P₀.Monic ∧ P₀.natDegree = P.natDegree ∧ P₀ ∣ Q := by
  obtain ⟨R, hQR⟩ := hdvd
  have hP0 : P ≠ 0 := fun h => by rw [h] at hQR; simp only [zero_mul] at hQR; exact hQ.ne_zero hQR
  have hR0 : R ≠ 0 := fun h => by rw [h] at hQR; simp only [mul_zero] at hQR; exact hQ.ne_zero hQR
  have hlc : P.leadingCoeff * R.leadingCoeff = 1 := by
    have h := congr_arg Polynomial.leadingCoeff hQR
    rw [hQ.leadingCoeff, leadingCoeff_mul] at h
    exact h.symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hlc with hp1 | hp1
  · exact ⟨P, hp1, rfl, ⟨R, hQR⟩⟩
  · refine ⟨-P, ?_, natDegree_neg P, ⟨-R, by rw [neg_mul_neg]; exact hQR⟩⟩
    rw [Monic.def, leadingCoeff_neg, hp1, neg_neg]

/-- If a monic polynomial $M \in \mathbb{Z}[t]$ divides $P \in \mathbb{Z}[t]$ in $\mathbb{Q}[t]$,
then $M$ divides $P$ in $\mathbb{Z}[t]$. -/
lemma monic_dvd_of_map_rat_dvd {M P : Polynomial ℤ} (hM : M.Monic)
    (hdvd : M.map (Int.castRingHom ℚ) ∣ P.map (Int.castRingHom ℚ)) : M ∣ P := by
  set R : Polynomial ℤ := P %ₘ M
  set Q : Polynomial ℤ := P /ₘ M
  have hdiv : R + M * Q = P := modByMonic_add_div P M
  have hdegR : R.degree < M.degree := degree_modByMonic_lt P hM
  have hdivQ : R.map (Int.castRingHom ℚ) +
      M.map (Int.castRingHom ℚ) * Q.map (Int.castRingHom ℚ) = P.map (Int.castRingHom ℚ) := by
    rw [← Polynomial.map_mul, ← Polynomial.map_add, hdiv]
  have hdvdR : M.map (Int.castRingHom ℚ) ∣ R.map (Int.castRingHom ℚ) := by
    have : M.map (Int.castRingHom ℚ) ∣
        R.map (Int.castRingHom ℚ) + M.map (Int.castRingHom ℚ) * Q.map (Int.castRingHom ℚ) := by
      rwa [hdivQ]
    exact (dvd_add_left (dvd_mul_right _ _)).mp this
  by_cases hR0 : R = 0
  · refine ⟨Q, ?_⟩
    rw [hR0, zero_add] at hdiv
    exact hdiv.symm
  · exfalso
    have hRQ0 : R.map (Int.castRingHom ℚ) ≠ 0 :=
      Polynomial.map_ne_zero_iff (Int.cast_injective) |>.mpr hR0
    have hle := Polynomial.natDegree_le_of_dvd hdvdR hRQ0
    rw [hM.natDegree_map, natDegree_map_eq_of_injective Int.cast_injective] at hle
    rw [degree_eq_natDegree hM.ne_zero] at hdegR
    have hlt := (natDegree_lt_iff_degree_lt hR0).mpr hdegR
    omega

private lemma factor_even_of_even_monic_quartic {a u p q : ℤ} {H : Polynomial ℤ}
    (hH : H.Monic) (hdH : H.natDegree = 4)
    (hfac : cuboidPoly a u = (X ^ 4 + C p * X ^ 2 + C q) * H) :
    ∃ r s : ℤ, H = X ^ 4 + C r * X ^ 2 + C s := by
  have hHeq := monic_natDegree_four_eq hH hdH
  set d₃ : ℤ := H.coeff 3
  set d₂ : ℤ := H.coeff 2
  set d₁ : ℤ := H.coeff 1
  set d₀ : ℤ := H.coeff 0
  have hexp :
      (X ^ 4 + C p * X ^ 2 + C q) *
        (X ^ 4 + C d₃ * X ^ 3 + C d₂ * X ^ 2 + C d₁ * X + C d₀) =
      X ^ 8 + C d₃ * X ^ 7 + C (p + d₂) * X ^ 6 + C (p * d₃ + d₁) * X ^ 5 +
        C (p * d₂ + q + d₀) * X ^ 4 + C (p * d₁ + q * d₃) * X ^ 3 +
        C (p * d₀ + q * d₂) * X ^ 2 + C (q * d₁) * X + C (q * d₀) := by
    simp only [map_add, map_mul]; ring
  have hprod : cuboidPoly a u =
      X ^ 8 + C d₃ * X ^ 7 + C (p + d₂) * X ^ 6 + C (p * d₃ + d₁) * X ^ 5 +
        C (p * d₂ + q + d₀) * X ^ 4 + C (p * d₁ + q * d₃) * X ^ 3 +
        C (p * d₀ + q * d₂) * X ^ 2 + C (q * d₁) * X + C (q * d₀) := by
    rw [hfac, hHeq, hexp]
  have hc7 := congr_arg (fun f : Polynomial ℤ ↦ f.coeff 7) hprod
  have hc5 := congr_arg (fun f : Polynomial ℤ ↦ f.coeff 5) hprod
  simp only [cuboidPoly_def, cuboidCoeffA_apply, cuboidCoeffB_apply, cuboidCoeffC_apply,
    cuboidCoeffD_apply, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc7 hc5
  norm_num at hc7 hc5
  have hd3 : d₃ = 0 := by linarith only [hc7]
  have hd1 : d₁ = 0 := by rw [hd3] at hc5; linarith only [hc5]
  refine ⟨d₂, d₀, ?_⟩
  rw [hHeq, hd3, hd1]
  simp

private lemma not_isSquare_eight_mul_sq {Δ : ℤ} (hΔ : Δ ≠ 0) (X : ℤ) : X ^ 2 ≠ 8 * Δ ^ 2 := by
  intro h
  have hnat : X.natAbs ^ 2 = 8 * Δ.natAbs ^ 2 := by
    have habs := congr_arg Int.natAbs h
    have h8 : (8 * Δ ^ 2).natAbs = 8 * Δ.natAbs ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_pow]; norm_num
    rwa [Int.natAbs_pow, h8] at habs
  have hΔ0 : Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  have hX0 : X.natAbs ≠ 0 := by
    intro h0; rw [h0] at hnat; simp [hΔ0] at hnat
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hem := congr_arg (emultiplicity 2) hnat
  have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
  rw [h8, hp2.emultiplicity_mul, hp2.emultiplicity_pow_self, hp2.emultiplicity_pow,
    hp2.emultiplicity_pow] at hem
  have hfinX : FiniteMultiplicity 2 X.natAbs :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.pos_of_ne_zero hX0⟩
  have hfinΔ : FiniteMultiplicity 2 Δ.natAbs :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.pos_of_ne_zero hΔ0⟩
  rw [hfinX.emultiplicity_eq_multiplicity, hfinΔ.emultiplicity_eq_multiplicity] at hem
  norm_cast at hem
  omega

/-! ### Case (E): Even-Even $4+4$ Factorization -/

private lemma even_quartic_coeffs {a u p q r s : ℤ}
    (hfac : cuboidPoly a u = (X ^ 4 + C p * X ^ 2 + C q) * (X ^ 4 + C r * X ^ 2 + C s)) :
    p + r = 6 * cuboidDelta a u ∧
      p * r + q + s = (cuboidDelta a u) ^ 2 - 2 * a ^ 2 * u ^ 2 ∧
      p * s + r * q = -6 * cuboidDelta a u * a ^ 2 * u ^ 2 ∧
      q * s = a ^ 4 * u ^ 4 := by
  have hexp :
      (X ^ 4 + C p * X ^ 2 + C q) * (X ^ 4 + C r * X ^ 2 + C s) =
        X ^ 8 + C (p + r) * X ^ 6 + C (p * r + q + s) * X ^ 4 +
          C (p * s + r * q) * X ^ 2 + C (q * s) := by
    simp only [map_add, map_mul]
    ring
  rw [hexp] at hfac
  have hc6 := congr_arg (fun f : Polynomial ℤ ↦ f.coeff 6) hfac
  have hc4 := congr_arg (fun f : Polynomial ℤ ↦ f.coeff 4) hfac
  have hc2 := congr_arg (fun f : Polynomial ℤ ↦ f.coeff 2) hfac
  have hc0 := congr_arg (fun f : Polynomial ℤ ↦ f.coeff 0) hfac
  simp only [cuboidPoly_def, cuboidCoeffA_apply, cuboidCoeffB_apply, cuboidCoeffC_apply,
    cuboidCoeffD_apply, coeff_add, coeff_X_pow, coeff_C_mul, coeff_C] at hc6 hc4 hc2 hc0
  norm_num at hc6 hc4 hc2 hc0
  refine ⟨hc6.symm, ?_, ?_, ?_⟩
  · rw [cuboidDelta_apply]; linear_combination hc4.symm
  · rw [cuboidDelta_apply]; linear_combination -hc2
  · linear_combination -hc0

/-- **Case (E) elimination**: if $a, u > 0$ are distinct integers and
$P_{a,u}(t) = (t^4 + p t^2 + q)(t^4 + r t^2 + s)$ in $\mathbb{Z}[t]$, then $X := p - 3\Delta$
satisfies the Diophantine equation $(\star)$. -/
theorem even_quartic_factorization_starEquation {a u p q r s : ℤ}
    (ha : 0 < a) (hu : 0 < u) (hne : a ≠ u)
    (hfac : cuboidPoly a u = (X ^ 4 + C p * X ^ 2 + C q) * (X ^ 4 + C r * X ^ 2 + C s)) :
    starEquation a u (p - 3 * cuboidDelta a u) := by
  obtain ⟨hE1, hE2, hE3, hE4⟩ := even_quartic_coeffs hfac
  set Δ : ℤ := cuboidDelta a u
  set X₀ : ℤ := p - 3 * Δ
  set M : ℤ := (Δ ^ 2 - 2 * a ^ 2 * u ^ 2) + p ^ 2 - 6 * Δ * p
  set T : ℤ := q - s
  have hr : r = 6 * Δ - p := by linarith only [hE1]
  have hqs_add : q + s = M := by
    dsimp only [M]; rw [hr] at hE2; linear_combination hE2
  have hM_eq : M = X₀ ^ 2 - 8 * Δ ^ 2 - 2 * a ^ 2 * u ^ 2 := by
    dsimp only [M, X₀]; ring
  have hT_sq : T ^ 2 = (X₀ ^ 2 - 8 * Δ ^ 2) * (X₀ ^ 2 - 8 * Δ ^ 2 - 4 * a ^ 2 * u ^ 2) := by
    have h1 : T ^ 2 = M ^ 2 - 4 * a ^ 4 * u ^ 4 := by
      dsimp only [T]
      linear_combination (q + s + M) * hqs_add - 4 * hE4
    rw [h1, hM_eq]; ring
  have hTX : T * X₀ = 3 * Δ * (X₀ ^ 2 - 8 * Δ ^ 2) := by
    have h2q : 2 * q = M + T := by dsimp only [T]; linarith only [hqs_add]
    have h2s : 2 * s = M - T := by dsimp only [T]; linarith only [hqs_add]
    have hrel : -2 * T * X₀ = -6 * Δ * (X₀ ^ 2 - 8 * Δ ^ 2) := by
      calc -2 * T * X₀ = p * (M - T) + (6 * Δ - p) * (M + T) - 6 * Δ * M := by
              dsimp only [X₀]; ring
        _ = p * (2 * s) + r * (2 * q) - 6 * Δ * M := by rw [← h2s, ← h2q, ← hr]
        _ = 2 * (p * s + r * q) - 6 * Δ * M := by ring
        _ = 2 * (-6 * Δ * a ^ 2 * u ^ 2) - 6 * Δ * (X₀ ^ 2 - 8 * Δ ^ 2 - 2 * a ^ 2 * u ^ 2) := by
              rw [hE3, hM_eq]
        _ = -6 * Δ * (X₀ ^ 2 - 8 * Δ ^ 2) := by ring
    linarith only [hrel]
  have hprod : (X₀ ^ 2 - 8 * Δ ^ 2) *
      ((X₀ ^ 2 - 8 * Δ ^ 2) * (X₀ ^ 2 - 9 * Δ ^ 2) - 4 * a ^ 2 * u ^ 2 * X₀ ^ 2) = 0 := by
    calc (X₀ ^ 2 - 8 * Δ ^ 2) *
          ((X₀ ^ 2 - 8 * Δ ^ 2) * (X₀ ^ 2 - 9 * Δ ^ 2) - 4 * a ^ 2 * u ^ 2 * X₀ ^ 2)
        = ((X₀ ^ 2 - 8 * Δ ^ 2) * (X₀ ^ 2 - 8 * Δ ^ 2 - 4 * a ^ 2 * u ^ 2)) * X₀ ^ 2 -
            9 * Δ ^ 2 * (X₀ ^ 2 - 8 * Δ ^ 2) ^ 2 := by ring
      _ = T ^ 2 * X₀ ^ 2 - 9 * Δ ^ 2 * (X₀ ^ 2 - 8 * Δ ^ 2) ^ 2 := by rw [← hT_sq]
      _ = (T * X₀ + 3 * Δ * (X₀ ^ 2 - 8 * Δ ^ 2)) *
            (T * X₀ - 3 * Δ * (X₀ ^ 2 - 8 * Δ ^ 2)) := by ring
      _ = 0 := by rw [hTX]; ring
  have hne8 : X₀ ^ 2 - 8 * Δ ^ 2 ≠ 0 :=
    sub_ne_zero.mpr (not_isSquare_eight_mul_sq (cuboidDelta_ne_zero ha hu hne) X₀)
  have hstar_sub : (X₀ ^ 2 - 8 * Δ ^ 2) * (X₀ ^ 2 - 9 * Δ ^ 2) - 4 * a ^ 2 * u ^ 2 * X₀ ^ 2 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left hne8
  rw [starEquation_iff]
  linarith only [hstar_sub]

/-- For distinct coprime positive integers $a, u$, $P_{a,u}(t)$ does not factor in $\mathbb{Z}[t]$
as a product of two even monic quartics (Case (E) is impossible). -/
theorem no_even_quartic_factorization {a u : ℤ} (ha : 0 < a) (hu : 0 < u) (hne : a ≠ u)
    (hcop : Int.gcd a u = 1) (p q r s : ℤ) :
    cuboidPoly a u ≠ (X ^ 4 + C p * X ^ 2 + C q) * (X ^ 4 + C r * X ^ 2 + C s) := by
  intro hfac
  exact not_starEquation ha hu hne hcop (p - 3 * cuboidDelta a u)
    (even_quartic_factorization_starEquation ha hu hne hfac)

/-! ### Exclusion of Quadratic Divisors and $2+6$ Factorizations -/

/-- For distinct coprime positive integers $a, u$, no quadratic polynomial $Q_2 \in \mathbb{Z}[t]$
divides $P_{a,u}(t)$ in $\mathbb{Z}[t]$. -/
theorem no_quadratic_dvd_cuboidPoly {a u : ℤ} (ha : 0 < a) (hu : 0 < u) (hne : a ≠ u)
    (hcop : Int.gcd a u = 1) {Q₂ : Polynomial ℤ} (hdQ : Q₂.natDegree = 2) :
    ¬ (Q₂ ∣ cuboidPoly a u) := by
  intro hdvd
  obtain ⟨Q₀, hmQ₀, hdQ₀, hdvd₀⟩ := exists_monic_dvd_of_dvd (cuboidPoly_monic a u) hdvd
  rw [hdQ] at hdQ₀
  set b : ℤ := Q₀.coeff 1
  set c : ℤ := Q₀.coeff 0
  have hQ₀eq : Q₀ = X ^ 2 + C b * X + C c := monic_natDegree_two_eq hmQ₀ hdQ₀
  by_cases hb : b = 0
  · apply no_even_quadratic_dvd_cuboidPoly ha hu hne c
    have hev : Q₀ = X ^ 2 + C c := by rw [hQ₀eq, hb]; simp
    rwa [← hev]
  · obtain ⟨H₆, hfac6⟩ := hdvd₀
    have hfac6_neg : cuboidPoly a u = (Q₀.comp (-X)) * (H₆.comp (-X)) := by
      calc cuboidPoly a u = (cuboidPoly a u).comp (-X) := (cuboidPoly_comp_neg_X a u).symm
        _ = (Q₀ * H₆).comp (-X) := by rw [hfac6]
        _ = (Q₀.comp (-X)) * (H₆.comp (-X)) := mul_comp Q₀ H₆ (-X)
    have hQ₀_neg_eq : Q₀.comp (-X) = X ^ 2 - C b * X + C c := by
      rw [hQ₀eq]
      simp only [add_comp, X_pow_comp, mul_comp, C_comp, X_comp]
      ring
    set E₄ : Polynomial ℤ := Q₀ * (Q₀.comp (-X))
    have hE₄_eq : E₄ = X ^ 4 + C (2 * c - b ^ 2) * X ^ 2 + C (c ^ 2) := by
      dsimp only [E₄]
      rw [hQ₀_neg_eq, hQ₀eq]
      simp only [map_sub, map_mul, map_pow, map_ofNat]
      ring
    have hmE₄ : E₄.Monic := by rw [hE₄_eq]; monicity!
    have hcopQ : IsCoprime (Q₀.map (Int.castRingHom ℚ))
        ((Q₀.comp (-X)).map (Int.castRingHom ℚ)) := by
      have hpX : Prime (X : Polynomial ℚ) := prime_X
      have hndvdX : ¬ ((X : Polynomial ℚ) ∣ Q₀.map (Int.castRingHom ℚ)) := by
        intro hXdvd
        have hXdvd0 : (X - C 0 : Polynomial ℚ) ∣ Q₀.map (Int.castRingHom ℚ) := by
          simpa using hXdvd
        have hev0 : (Q₀.map (Int.castRingHom ℚ)).eval 0 = 0 :=
          (dvd_iff_isRoot.mp hXdvd0).eq_zero
        rw [hQ₀eq] at hev0
        simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, map_X,
          map_C, eval_add, eval_pow, eval_X, eval_mul, eval_C,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at hev0
        simp only [eq_intCast] at hev0
        have hc0 : c = 0 := by exact_mod_cast hev0
        have hXdvdZ : (X - C 0 : Polynomial ℤ) ∣ cuboidPoly a u := by
          refine dvd_trans ⟨X + C b, ?_⟩ ⟨H₆, hfac6⟩
          rw [hQ₀eq, hc0]; simp; ring
        exact no_linear_dvd_cuboidPoly ha hu hne 0 hXdvdZ
      have hcopX : IsCoprime (X : Polynomial ℚ) (Q₀.map (Int.castRingHom ℚ)) :=
        hpX.coprime_iff_not_dvd.mpr hndvdX
      have hdiff : Q₀.map (Int.castRingHom ℚ) - (Q₀.comp (-X)).map (Int.castRingHom ℚ) =
          C (2 * (b : ℚ)) * X := by
        rw [hQ₀_neg_eq, hQ₀eq]
        simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
          map_X, map_C]
        simp only [eq_intCast, map_mul, map_ofNat]
        ring
      have hbQ : (2 * (b : ℚ)) ≠ 0 := by exact_mod_cast (mul_ne_zero (by decide) hb)
      obtain ⟨u₀, v₀, huv₀⟩ := hcopX
      refine ⟨u₀ * C ((2 * (b : ℚ))⁻¹) + v₀, -(u₀ * C ((2 * (b : ℚ))⁻¹)), ?_⟩
      have hCinv : C (2 * (b : ℚ)) * C ((2 * (b : ℚ))⁻¹) = 1 := by
        rw [← C_mul, mul_inv_cancel₀ hbQ, C_1]
      calc (u₀ * C ((2 * (b : ℚ))⁻¹) + v₀) * Q₀.map (Int.castRingHom ℚ) +
              -(u₀ * C ((2 * (b : ℚ))⁻¹)) * (Q₀.comp (-X)).map (Int.castRingHom ℚ)
          = u₀ * C ((2 * (b : ℚ))⁻¹) *
              (Q₀.map (Int.castRingHom ℚ) - (Q₀.comp (-X)).map (Int.castRingHom ℚ)) +
              v₀ * Q₀.map (Int.castRingHom ℚ) := by ring
        _ = u₀ * (C (2 * (b : ℚ)) * C ((2 * (b : ℚ))⁻¹)) * X +
              v₀ * Q₀.map (Int.castRingHom ℚ) := by rw [hdiff]; ring
        _ = u₀ * X + v₀ * Q₀.map (Int.castRingHom ℚ) := by rw [hCinv, mul_one]
        _ = 1 := huv₀
    have hdvdE₄_rat : E₄.map (Int.castRingHom ℚ) ∣ (cuboidPoly a u).map (Int.castRingHom ℚ) := by
      dsimp only [E₄]
      rw [Polynomial.map_mul]
      refine hcopQ.mul_dvd ?_ ?_
      · exact Polynomial.map_dvd (Int.castRingHom ℚ) ⟨H₆, hfac6⟩
      · exact Polynomial.map_dvd (Int.castRingHom ℚ) ⟨H₆.comp (-X), hfac6_neg⟩
    obtain ⟨H₄, hfac4⟩ := monic_dvd_of_map_rat_dvd hmE₄ hdvdE₄_rat
    have hH₄_ne : H₄ ≠ 0 := fun h0 => by
      rw [h0] at hfac4; simp only [mul_zero] at hfac4; exact (cuboidPoly_monic a u).ne_zero hfac4
    have hmH₄ : H₄.Monic := by
      have hlc := congr_arg Polynomial.leadingCoeff hfac4
      rw [(cuboidPoly_monic a u).leadingCoeff, leadingCoeff_mul, hmE₄.leadingCoeff, one_mul]
        at hlc
      exact hlc.symm
    have hdE₄ : E₄.natDegree = 4 := by rw [hE₄_eq]; compute_degree!
    have hdH₄ : H₄.natDegree = 4 := by
      have hdeg := congr_arg Polynomial.natDegree hfac4
      rw [cuboidPoly_natDegree, natDegree_mul hmE₄.ne_zero hH₄_ne, hdE₄] at hdeg
      omega
    have hfac4' : cuboidPoly a u =
        (X ^ 4 + C (2 * c - b ^ 2) * X ^ 2 + C (c ^ 2)) * H₄ := by
      rwa [← hE₄_eq]
    obtain ⟨r, s, hH₄_eq⟩ := factor_even_of_even_monic_quartic hmH₄ hdH₄ hfac4'
    rw [hH₄_eq] at hfac4'
    exact no_even_quartic_factorization ha hu hne hcop (2 * c - b ^ 2) (c ^ 2) r s hfac4'

/-- For distinct coprime positive integers $a, u$, $P_{a,u}(t)$ does not factor in $\mathbb{Z}[t]$
as a product of a quadratic and a sextic polynomial. -/
theorem no_two_plus_six_factorization {a u : ℤ} (ha : 0 < a) (hu : 0 < u) (hne : a ≠ u)
    (hcop : Int.gcd a u = 1) :
    ¬ ∃ Q₂ H₆ : Polynomial ℤ, Q₂.natDegree = 2 ∧ H₆.natDegree = 6 ∧
      cuboidPoly a u = Q₂ * H₆ := by
  rintro ⟨Q₂, H₆, hdQ, _, hfac⟩
  exact no_quadratic_dvd_cuboidPoly ha hu hne hcop hdQ ⟨H₆, hfac⟩

/-! ### Exclusion of Cubic Divisors (`3 + 5` Factorizations) -/

/-- For distinct coprime positive integers $a, u$, no cubic polynomial $F_3 \in \mathbb{Z}[t]$
divides $P_{a,u}(t)$ in $\mathbb{Z}[t]$. -/
theorem no_cubic_dvd_cuboidPoly {a u : ℤ} (ha : 0 < a) (hu : 0 < u) (hne : a ≠ u)
    (hcop : Int.gcd a u = 1) {F₃ : Polynomial ℤ} (hdF : F₃.natDegree = 3) :
    ¬ (F₃ ∣ cuboidPoly a u) := by
  intro hdvd
  obtain ⟨F₀, hmF₀, hdF₀, hdvd₀⟩ := exists_monic_dvd_of_dvd (cuboidPoly_monic a u) hdvd
  rw [hdF] at hdF₀
  have hF₀_irr : Irreducible F₀ := by
    refine ⟨?_, ?_⟩
    · intro huF
      have := natDegree_eq_zero_of_isUnit huF
      omega
    · intro A B hAB
      have hA0 : A ≠ 0 := fun h => by
        rw [h] at hAB; simp only [zero_mul] at hAB; exact hmF₀.ne_zero hAB
      have hB0 : B ≠ 0 := fun h => by
        rw [h] at hAB; simp only [mul_zero] at hAB; exact hmF₀.ne_zero hAB
      have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
        have h := congr_arg Polynomial.leadingCoeff hAB
        rw [hmF₀.leadingCoeff, leadingCoeff_mul] at h
        exact h.symm
      have hdeg := congr_arg Polynomial.natDegree hAB
      rw [hdF₀, natDegree_mul hA0 hB0] at hdeg
      rcases (by omega : A.natDegree = 0 ∨ A.natDegree = 1 ∨ A.natDegree = 2 ∨ A.natDegree = 3)
        with hdA0 | hdA1 | hdA2 | hdA3
      · left
        rcases Int.eq_one_or_neg_one_of_mul_eq_one hlc with ha1 | ha1
        · have hA1 : A = 1 := eq_one_of_monic_natDegree_zero ha1 hdA0
          rw [hA1]; exact isUnit_one
        · have hAm1 : -A = 1 := by
            refine eq_one_of_monic_natDegree_zero ?_ (by rw [natDegree_neg]; exact hdA0)
            rw [Monic.def, leadingCoeff_neg, ha1, neg_neg]
          have hAeq : A = -1 := by linear_combination -hAm1
          rw [hAeq]; exact isUnit_neg_one
      · exfalso
        obtain ⟨A₀, hmA₀, hdA₀, hdvdA⟩ := exists_monic_dvd_of_dvd hmF₀ ⟨B, hAB⟩
        rw [hdA1] at hdA₀
        rw [monic_natDegree_one_eq hmA₀ hdA₀] at hdvdA
        exact no_linear_dvd_cuboidPoly ha hu hne (-A₀.coeff 0) (dvd_trans hdvdA hdvd₀)
      · exfalso
        exact no_quadratic_dvd_cuboidPoly ha hu hne hcop hdA2 (dvd_trans ⟨B, hAB⟩ hdvd₀)
      · right
        have hdB0 : B.natDegree = 0 := by omega
        rcases Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact hlc) with hb1 | hb1
        · have hB1 : B = 1 := eq_one_of_monic_natDegree_zero hb1 hdB0
          rw [hB1]; exact isUnit_one
        · have hBm1 : -B = 1 := by
            refine eq_one_of_monic_natDegree_zero ?_ (by rw [natDegree_neg]; exact hdB0)
            rw [Monic.def, leadingCoeff_neg, hb1, neg_neg]
          have hBeq : B = -1 := by linear_combination -hBm1
          rw [hBeq]; exact isUnit_neg_one
  have hF₀_rat_irr : Irreducible (F₀.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmF₀.isPrimitive).mp hF₀_irr
  obtain ⟨G₅, hfac5⟩ := hdvd₀
  have hfac5_neg : cuboidPoly a u = (F₀.comp (-X)) * (G₅.comp (-X)) := by
    calc cuboidPoly a u = (cuboidPoly a u).comp (-X) := (cuboidPoly_comp_neg_X a u).symm
      _ = (F₀ * G₅).comp (-X) := by rw [hfac5]
      _ = (F₀.comp (-X)) * (G₅.comp (-X)) := mul_comp F₀ G₅ (-X)
  set c₂ : ℤ := F₀.coeff 2
  set c₁ : ℤ := F₀.coeff 1
  set c₀ : ℤ := F₀.coeff 0
  have hF₀_eq : F₀ = X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀ := monic_natDegree_three_eq hmF₀ hdF₀
  have hF₀_neg_eq : F₀.comp (-X) = -X ^ 3 + C c₂ * X ^ 2 - C c₁ * X + C c₀ := by
    rw [hF₀_eq]
    simp only [add_comp, X_pow_comp, mul_comp, C_comp, X_comp]
    ring
  have hcopF : IsCoprime (F₀.map (Int.castRingHom ℚ))
      ((F₀.comp (-X)).map (Int.castRingHom ℚ)) := by
    refine hF₀_rat_irr.prime.coprime_iff_not_dvd.mpr ?_
    intro hdvd_neg
    have hdvd_sum : F₀.map (Int.castRingHom ℚ) ∣
        F₀.map (Int.castRingHom ℚ) + (F₀.comp (-X)).map (Int.castRingHom ℚ) :=
      dvd_add dvd_rfl hdvd_neg
    have hsum : F₀.map (Int.castRingHom ℚ) + (F₀.comp (-X)).map (Int.castRingHom ℚ) =
        C (2 * (c₂ : ℚ)) * X ^ 2 + C (2 * (c₀ : ℚ)) := by
      rw [hF₀_neg_eq, hF₀_eq]
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_pow,
        Polynomial.map_mul, map_X, map_C]
      simp only [eq_intCast, map_mul, map_ofNat]
      ring
    rw [hsum] at hdvd_sum
    by_cases hsum0 : (C (2 * (c₂ : ℚ)) * X ^ 2 + C (2 * (c₀ : ℚ)) : Polynomial ℚ) = 0
    · have h0 := congr_arg (fun f : Polynomial ℚ ↦ f.eval 0) hsum0
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_add, eval_zero] at h0
      have h2c0 : 2 * c₀ = 0 := by exact_mod_cast h0
      have hc0_zero : c₀ = 0 := by omega
      have hXdvd : (X - C 0 : Polynomial ℤ) ∣ cuboidPoly a u := by
        refine dvd_trans ⟨X ^ 2 + C c₂ * X + C c₁, ?_⟩ ⟨G₅, hfac5⟩
        rw [hF₀_eq, hc0_zero]; simp; ring
      exact no_linear_dvd_cuboidPoly ha hu hne 0 hXdvd
    · have hle := Polynomial.natDegree_le_of_dvd hdvd_sum hsum0
      have hdegF : (F₀.map (Int.castRingHom ℚ)).natDegree = 3 := by
        rw [hmF₀.natDegree_map, hdF₀]
      have hdegS : (C (2 * (c₂ : ℚ)) * X ^ 2 + C (2 * (c₀ : ℚ)) : Polynomial ℚ).natDegree ≤ 2 := by
        compute_degree!
      omega
  set M₆ : Polynomial ℤ := F₀ * (F₀.comp (-X))
  have hneg_monic : (-F₀.comp (-X)).Monic := by
    rw [hF₀_neg_eq]
    have : -(-X ^ 3 + C c₂ * X ^ 2 - C c₁ * X + C c₀) =
        X ^ 3 + C (-c₂) * X ^ 2 + C c₁ * X + C (-c₀) := by
      simp only [map_neg]; ring
    rw [this]; monicity!
  have hmM₆ : (-M₆).Monic := by
    dsimp only [M₆]
    rw [← mul_neg]
    exact hmF₀.mul hneg_monic
  have hdvdM₆_rat :
      (-M₆).map (Int.castRingHom ℚ) ∣ (cuboidPoly a u).map (Int.castRingHom ℚ) := by
    rw [Polynomial.map_neg, neg_dvd]
    dsimp only [M₆]
    rw [Polynomial.map_mul]
    refine hcopF.mul_dvd ?_ ?_
    · exact Polynomial.map_dvd (Int.castRingHom ℚ) ⟨G₅, hfac5⟩
    · exact Polynomial.map_dvd (Int.castRingHom ℚ) ⟨G₅.comp (-X), hfac5_neg⟩
  obtain ⟨Q₂, hfac2⟩ := monic_dvd_of_map_rat_dvd hmM₆ hdvdM₆_rat
  have hQ₂_ne : Q₂ ≠ 0 := fun h0 => by
    rw [h0] at hfac2; simp only [mul_zero] at hfac2
    exact (cuboidPoly_monic a u).ne_zero hfac2
  have hdM₆ : M₆.natDegree = 6 := by
    dsimp only [M₆]
    have hneg_ne : F₀.comp (-X) ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hfac5_neg
      exact (cuboidPoly_monic a u).ne_zero hfac5_neg
    have hdneg : (F₀.comp (-X)).natDegree = 3 := by
      rw [hF₀_neg_eq]
      have hlc : (-X ^ 3 + C c₂ * X ^ 2 - C c₁ * X + C c₀ : Polynomial ℤ).coeff 3 = -1 := by
        simp only [coeff_add, coeff_sub, coeff_neg, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
        norm_num
      have hle : (-X ^ 3 + C c₂ * X ^ 2 - C c₁ * X + C c₀ : Polynomial ℤ).natDegree ≤ 3 := by
        compute_degree!
      have hge : 3 ≤ (-X ^ 3 + C c₂ * X ^ 2 - C c₁ * X + C c₀ : Polynomial ℤ).natDegree :=
        le_natDegree_of_ne_zero (by rw [hlc]; decide)
      omega
    rw [natDegree_mul hmF₀.ne_zero hneg_ne, hdF₀, hdneg]
  have hdQ₂ : Q₂.natDegree = 2 := by
    have hdeg := congr_arg Polynomial.natDegree hfac2
    rw [cuboidPoly_natDegree, natDegree_mul hmM₆.ne_zero hQ₂_ne,
      natDegree_neg, hdM₆] at hdeg
    omega
  exact no_quadratic_dvd_cuboidPoly ha hu hne hcop hdQ₂
    ⟨-M₆, by rw [mul_comm]; exact hfac2⟩

end Papers.arxiv_2510_07643

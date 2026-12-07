module

public import Papers.arxiv_2510_07643.Defs
public import Papers.arxiv_2510_07643.ArithmeticHelpers
public import Papers.arxiv_2510_07643.EllipticCurveE0
public import Papers.arxiv_2510_07643.StarEquationPrime2

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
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
# Coprimality $\gcd(X, \Delta) = 1$ and Residual Odd-Prime Closure for $(\star)$

This module formalizes Key Lemma (`lem:gcd`), Corollary (`cor:coprime`), and Theorem
(`thm:residual-closed`) in Section 3 of Valery Asiryan,
*On the Irreducibility of the Cuboid Polynomial $P_{a,u}(t)$* (`arXiv:2510.07643v2`), proving that
for distinct coprime positive integers $a, u$, any integer solution $X$ to
$$(\star)\quad (X^2 - 8\Delta^2)(X^2 - 9\Delta^2) = 4 a^2 u^2 X^2, \qquad \Delta = u^2 - a^2,$$
satisfies $\gcd(X, \Delta) = 1$, and in particular $2 \nmid X$ when $2 \mid \Delta$ and
$3 \nmid X$ when $3 \mid \Delta$.

## Main declarations

* `residual_system_no_nontrivial_sol`: Theorem (`thm:residual-closed`, explicit residual system),
  impossibility of $m^2 = p^{2d}\xi^2 - 8\Delta_1^2$, $n^2 = p^{2d}\xi^2 - 9\Delta_1^2$ with
  $\Delta_1 \neq 0$ and $n \neq 0$, proved via `cuboidEllipticCurve_no_square_x`.
* `starEquation_residual_odd_prime_no_sol`: Theorem (`thm:residual-closed`), unconditional closure
  of the residual odd-prime branch ($p \ge 5$, $x = 2d > d \ge 1$).
* `starEquation_coprime_delta`: Key Lemma (`lem:gcd`), $\gcd(X, \Delta) = 1$ for any integer
  solution $X$ to $(\star)$.
* `starEquation_not_two_dvd`, `starEquation_not_three_dvd`: Corollary (`cor:coprime`).
-/

public section

namespace Papers.arxiv_2510_07643

/-! ### Residual Odd-Prime System Closure (`thm:residual-closed`) -/

/-- **Theorem (`thm:residual-closed`, explicit residual system)**: The system
$m^2 = p^{2d}\xi^2 - 8\Delta_1^2$, $n^2 = p^{2d}\xi^2 - 9\Delta_1^2$ with $\Delta_1 \neq 0$
has no integer solutions with $n \neq 0$. -/
theorem residual_system_no_nontrivial_sol {p d : ℕ} {m n ξ Δ₁ : ℤ}
    (hΔ₁ : Δ₁ ≠ 0) (hn : n ≠ 0)
    (hm_eq : m ^ 2 = (p : ℤ) ^ (2 * d) * ξ ^ 2 - 8 * Δ₁ ^ 2)
    (hn_eq : n ^ 2 = (p : ℤ) ^ (2 * d) * ξ ^ 2 - 9 * Δ₁ ^ 2) : False := by
  have hΔ₁_rat : (Δ₁ : ℚ) ≠ 0 := by exact_mod_cast hΔ₁
  set r : ℚ := (n : ℚ) / (Δ₁ : ℚ)
  set y : ℚ := (n : ℚ) * ((p : ℚ) ^ d) * (ξ : ℚ) * (m : ℚ) / (Δ₁ : ℚ) ^ 3
  have heq_E0 : cuboidEllipticCurve.toAffine.Equation (r ^ 2) y := by
    rw [cuboidEllipticCurve_equation_iff]
    have hm2 : (m : ℚ) ^ 2 = ((p : ℚ) ^ d) ^ 2 * (ξ : ℚ) ^ 2 - 8 * (Δ₁ : ℚ) ^ 2 := by
      have : m ^ 2 = ((p : ℤ) ^ d) ^ 2 * ξ ^ 2 - 8 * Δ₁ ^ 2 := by
        rw [hm_eq, show (2 * d : ℕ) = d * 2 by omega, pow_mul]
      exact_mod_cast this
    have hn2 : (n : ℚ) ^ 2 = ((p : ℚ) ^ d) ^ 2 * (ξ : ℚ) ^ 2 - 9 * (Δ₁ : ℚ) ^ 2 := by
      have : n ^ 2 = ((p : ℤ) ^ d) ^ 2 * ξ ^ 2 - 9 * Δ₁ ^ 2 := by
        rw [hn_eq, show (2 * d : ℕ) = d * 2 by omega, pow_mul]
      exact_mod_cast this
    dsimp only [r, y]
    field_simp
    linear_combination (((p : ℚ) ^ d) ^ 2 * (ξ : ℚ) ^ 2) * hm2 -
      ((n : ℚ) ^ 2 + (Δ₁ : ℚ) ^ 2 + ((p : ℚ) ^ d) ^ 2 * (ξ : ℚ) ^ 2) * hn2
  have hr_zero : r ^ 2 = 0 := (cuboidEllipticCurve_no_square_x (r ^ 2) y r heq_E0 rfl).1
  have hn_rat : (n : ℚ) = 0 := by
    have : r = 0 := sq_eq_zero_iff.mp hr_zero
    dsimp only [r] at this
    exact (div_eq_zero_iff.mp this).resolve_right hΔ₁_rat
  have hn_zero : n = 0 := by exact_mod_cast hn_rat
  exact hn hn_zero

private lemma no_residual_odd_prime_sol {p d : ℕ} {a u X₀ Δ₀ : ℤ} (hp : Nat.Prime p)
    (hp3 : p ≠ 3) (ha : 0 < a) (hu : 0 < u)
    (hΔ₀_ndvd : ¬ ((p : ℤ) ∣ Δ₀)) (hX₀_ne : X₀ ≠ 0)
    (heq : ((p : ℤ) ^ (2 * d) * X₀ ^ 2 - 8 * Δ₀ ^ 2) *
      ((p : ℤ) ^ (2 * d) * X₀ ^ 2 - 9 * Δ₀ ^ 2) = 4 * a ^ 2 * u ^ 2 * X₀ ^ 2) : False := by
  set h : ℤ := (Int.gcd X₀ Δ₀ : ℤ)
  have hh_pos : 0 < h := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left Δ₀ hX₀_ne)
  obtain ⟨ξ, hξ⟩ := Int.gcd_dvd_left X₀ Δ₀
  obtain ⟨Δ₁, hΔ₁⟩ := Int.gcd_dvd_right X₀ Δ₀
  have hξ_ne : ξ ≠ 0 := fun h0 => by simp [h0, hX₀_ne] at hξ
  have hΔ₁_ne : Δ₁ ≠ 0 := fun h0 => by
    simp only [h0, mul_zero] at hΔ₁
    exact hΔ₀_ndvd (hΔ₁ ▸ dvd_zero _)
  have hΔ₁_ndvd : ¬ ((p : ℤ) ∣ Δ₁) := fun hd =>
    hΔ₀_ndvd (hΔ₁ ▸ dvd_mul_of_dvd_right hd h)
  have hcop_ξΔ₁ : IsCoprime ξ Δ₁ := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hg_eq : Int.gcd (h * ξ) (h * Δ₁) = Int.gcd X₀ Δ₀ := by
      dsimp only [h]; rw [← hξ, ← hΔ₁]
    rw [Int.gcd_mul_left, Int.natAbs_natCast] at hg_eq
    exact Nat.eq_of_mul_eq_mul_left (Int.gcd_pos_of_ne_zero_left Δ₀ hX₀_ne)
      (hg_eq.trans (mul_one _).symm)
  set A' : ℤ := (p : ℤ) ^ (2 * d) * ξ ^ 2 - 8 * Δ₁ ^ 2
  set B' : ℤ := (p : ℤ) ^ (2 * d) * ξ ^ 2 - 9 * Δ₁ ^ 2
  have hcancel : h ^ 2 * (A' * B') = (2 * a * u * ξ) ^ 2 := by
    have h4 : h ^ 4 * (A' * B') = h ^ 2 * (2 * a * u * ξ) ^ 2 := by
      calc h ^ 4 * (A' * B')
          = ((p : ℤ) ^ (2 * d) * (h * ξ) ^ 2 - 8 * (h * Δ₁) ^ 2) *
              ((p : ℤ) ^ (2 * d) * (h * ξ) ^ 2 - 9 * (h * Δ₁) ^ 2) := by
            dsimp only [A', B']; ring
        _ = 4 * a ^ 2 * u ^ 2 * (h * ξ) ^ 2 := by rw [← hξ, ← hΔ₁]; exact heq
        _ = h ^ 2 * (2 * a * u * ξ) ^ 2 := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hh_pos.ne') (by linear_combination h4)
  obtain ⟨K, hK⟩ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (⟨A' * B', hcancel.symm⟩ : h ^ 2 ∣ (2 * a * u * ξ) ^ 2)
  have hAB_sq : A' * B' = K ^ 2 := by
    have : h ^ 2 * (A' * B') = h ^ 2 * K ^ 2 := by rw [hcancel, hK]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hh_pos.ne') this
  have hK_ne : K ≠ 0 := fun hK0 => by
    have hprod0 : 2 * a * u * ξ = 0 := by rw [hK, hK0, mul_zero]
    have : 2 * a * u * ξ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) ha.ne') hu.ne') hξ_ne
    exact this hprod0
  have hA'_ne : A' ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hAB_sq; exact pow_ne_zero 2 hK_ne hAB_sq.symm
  have hB'_ne : B' ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hAB_sq; exact pow_ne_zero 2 hK_ne hAB_sq.symm
  have hcop_pd_Δ₁ : IsCoprime ((p : ℤ) ^ d) Δ₁ :=
    (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hΔ₁_ndvd |>.pow_left
  have hcop_A'B' : IsCoprime A' B' := by
    have hA'_eq : A' = ((p : ℤ) ^ d * ξ) ^ 2 - 8 * Δ₁ ^ 2 := by
      dsimp only [A']; rw [pow_mul]; ring
    have hB'_eq : B' = ((p : ℤ) ^ d * ξ) ^ 2 - 9 * Δ₁ ^ 2 := by
      dsimp only [B']; rw [pow_mul]; ring
    rw [hA'_eq, hB'_eq]
    exact isCoprime_sq_sub_eight_nine (hcop_pd_Δ₁.mul_left hcop_ξΔ₁)
  obtain ⟨ε, m, n, hε, _, hn, hA'_sq, hB'_sq⟩ :=
    int_coprime_mul_eq_sq hA'_ne hB'_ne hcop_A'B' hAB_sq
  have hp_not3 : ¬ ((3 : ℤ) ∣ (p : ℤ)) := fun h3p => by
    have : (3 : ℕ) ∣ p := by exact_mod_cast h3p
    rcases hp.eq_one_or_self_of_dvd 3 this with h1 | h3
    · omega
    · exact hp3 h3.symm
  have hp2d_mod3 : ((p : ℤ) ^ (2 * d)) % 3 = 1 := by
    have hp2_3 : ((p : ℤ) ^ 2) % 3 = 1 :=
      (sq_mod3_cases p).resolve_left (fun ⟨h0, _⟩ => hp_not3 (Int.dvd_of_emod_eq_zero h0)) |>.2
    have hpow : ∀ k : ℕ, (((p : ℤ) ^ 2) ^ k) % 3 = 1 := by
      intro k; induction k with
      | zero => norm_num
      | succ k ih => rw [pow_succ, Int.mul_emod, ih, hp2_3]; norm_num
    rw [pow_mul]; exact hpow d
  have hε1 : ε = 1 := by
    rcases hε with rfl | rfl
    · rfl
    · exfalso
      have hξ3 : ξ % 3 = 0 := by
        rcases sq_mod3_cases ξ with ⟨h0, _⟩ | ⟨_, _⟩
        · exact h0
        · exfalso
          obtain ⟨kp, hkp⟩ : ∃ kp, (p : ℤ) ^ (2 * d) = 3 * kp + 1 :=
            ⟨(p : ℤ) ^ (2 * d) / 3, (by omega)⟩
          obtain ⟨kξ, hkξ⟩ : ∃ kξ, ξ ^ 2 = 3 * kξ + 1 := ⟨ξ ^ 2 / 3, (by omega)⟩
          obtain ⟨kn, hkn⟩ : ∃ kn, n ^ 2 = 3 * kn + n ^ 2 % 3 := ⟨n ^ 2 / 3, (by omega)⟩
          have hB_eq : B' = -1 * n ^ 2 := hB'_sq
          dsimp only [B'] at hB_eq
          rcases sq_mod3_cases n with ⟨_, hn0⟩ | ⟨_, hn1⟩ <;>
            { rw [hkp, hkξ, hkn] at hB_eq; ring_nf at hB_eq; omega }
      have hΔ₁3 : Δ₁ % 3 = 0 := by
        rcases sq_mod3_cases Δ₁ with ⟨h0, _⟩ | ⟨_, _⟩
        · exact h0
        · exfalso
          obtain ⟨kξ, hkξ⟩ : ∃ kξ, ξ = 3 * kξ := ⟨ξ / 3, (by omega)⟩
          obtain ⟨kΔ, hkΔ⟩ : ∃ kΔ, Δ₁ ^ 2 = 3 * kΔ + 1 := ⟨Δ₁ ^ 2 / 3, (by omega)⟩
          obtain ⟨km, hkm⟩ : ∃ km, m ^ 2 = 3 * km + m ^ 2 % 3 := ⟨m ^ 2 / 3, (by omega)⟩
          have hA_eq : A' = -1 * m ^ 2 := hA'_sq
          dsimp only [A'] at hA_eq
          rcases sq_mod3_cases m with ⟨_, hm0⟩ | ⟨_, hm1⟩ <;>
            { rw [hkξ, hkΔ, hkm] at hA_eq; ring_nf at hA_eq; omega }
      rcases Int.isUnit_iff.mp (hcop_ξΔ₁.isUnit_of_dvd'
        (Int.dvd_of_emod_eq_zero hξ3) (Int.dvd_of_emod_eq_zero hΔ₁3)) with hu1 | hu2 <;> omega
  subst hε1; rw [one_mul] at hA'_sq hB'_sq
  exact residual_system_no_nontrivial_sol hΔ₁_ne hn.ne' hA'_sq.symm hB'_sq.symm

/-- **Theorem (`thm:residual-closed`)**: In the residual odd-prime configuration ($p \ge 5$,
$p \mid \Delta$, $x = 2d > d \ge 1$), the reduced system
$(p^{2d} X_0^2 - 8\Delta_0^2)(p^{2d} X_0^2 - 9\Delta_0^2) = 4 a^2 u^2 X_0^2$
has no nontrivial integer solutions ($X_0 \neq 0$). -/
theorem starEquation_residual_odd_prime_no_sol {p d : ℕ} {a u X₀ Δ₀ : ℤ} (hp : Nat.Prime p)
    (hp5 : 5 ≤ p) (ha : 0 < a) (hu : 0 < u)
    (hΔ₀_ndvd : ¬ ((p : ℤ) ∣ Δ₀)) (hX₀_ne : X₀ ≠ 0)
    (heq : ((p : ℤ) ^ (2 * d) * X₀ ^ 2 - 8 * Δ₀ ^ 2) *
      ((p : ℤ) ^ (2 * d) * X₀ ^ 2 - 9 * Δ₀ ^ 2) = 4 * a ^ 2 * u ^ 2 * X₀ ^ 2) : False :=
  no_residual_odd_prime_sol hp (by omega) ha hu hΔ₀_ndvd hX₀_ne heq

/-! ### Odd-Prime Valuation Analysis for $\gcd(X, \Delta)$ -/

private lemma no_three_dvd_X_delta_of_lt {x d : ℕ} {a u X Δ X₀ Δ₀ : ℤ}
    (hd_pos : 1 ≤ d) (hdx : d < x)
    (hX_fac : X = (3 : ℤ) ^ x * X₀) (hΔ_fac : Δ = (3 : ℤ) ^ d * Δ₀)
    (hX₀_ndvd : ¬ ((3 : ℤ) ∣ X₀)) (hΔ₀_ndvd : ¬ ((3 : ℤ) ∣ Δ₀))
    (hpa_ndvd : ¬ ((3 : ℤ) ∣ a)) (hpu_ndvd : ¬ ((3 : ℤ) ∣ u))
    (hrhs_ndvd : ¬ ((3 : ℤ) ∣ 4 * a ^ 2 * u ^ 2 * X₀ ^ 2))
    (hstar : (X ^ 2 - 8 * Δ ^ 2) * (X ^ 2 - 9 * Δ ^ 2) =
      (3 : ℤ) ^ (2 * x) * (4 * a ^ 2 * u ^ 2 * X₀ ^ 2)) : False := by
  have h3Z : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have h4d2_le : 4 * d + 2 ≤ 2 * x := by
    have hdvd_lhs : (3 : ℤ) ^ (4 * d + 2) ∣ (X ^ 2 - 8 * Δ ^ 2) * (X ^ 2 - 9 * Δ ^ 2) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hdx
      have h1 : (3 : ℤ) ^ (2 * d) ∣ X ^ 2 - 8 * Δ ^ 2 := by
        refine ⟨(3 : ℤ) ^ (2 * (k + 1)) * X₀ ^ 2 - 8 * Δ₀ ^ 2, ?_⟩
        rw [hX_fac, hΔ_fac]
        have hpow_x : ((3 : ℤ) ^ (d + k + 1)) ^ 2 =
            (3 : ℤ) ^ (2 * d) * (3 : ℤ) ^ (2 * (k + 1)) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        calc ((3 : ℤ) ^ (d + k + 1) * X₀) ^ 2 - 8 * ((3 : ℤ) ^ d * Δ₀) ^ 2
            = ((3 : ℤ) ^ (d + k + 1)) ^ 2 * X₀ ^ 2 - 8 * (3 : ℤ) ^ (2 * d) * Δ₀ ^ 2 := by
              rw [mul_pow, mul_pow, ← pow_mul]; ring
          _ = _ := by rw [hpow_x]; ring
      have h2 : (3 : ℤ) ^ (d + 1) ∣ X - 3 * Δ := by
        refine ⟨(3 : ℤ) ^ k * X₀ - Δ₀, ?_⟩
        rw [hX_fac, hΔ_fac, show d + k + 1 = (d + 1) + k by omega, pow_add]; ring
      have h3 : (3 : ℤ) ^ (d + 1) ∣ X + 3 * Δ := by
        refine ⟨(3 : ℤ) ^ k * X₀ + Δ₀, ?_⟩
        rw [hX_fac, hΔ_fac, show d + k + 1 = (d + 1) + k by omega, pow_add]; ring
      have h23 : (3 : ℤ) ^ (2 * d + 2) ∣ X ^ 2 - 9 * Δ ^ 2 := by
        have : X ^ 2 - 9 * Δ ^ 2 = (X - 3 * Δ) * (X + 3 * Δ) := by ring
        rw [this, show 2 * d + 2 = (d + 1) + (d + 1) by omega, pow_add]
        exact mul_dvd_mul h2 h3
      rw [show 4 * d + 2 = 2 * d + (2 * d + 2) by omega, pow_add]
      exact mul_dvd_mul h1 h23
    by_contra hlt
    push Not at hlt
    have hdvd_rhs : (3 : ℤ) ^ (2 * x + 1) ∣
        (3 : ℤ) ^ (2 * x) * (4 * a ^ 2 * u ^ 2 * X₀ ^ 2) := by
      rw [← hstar]
      exact dvd_trans (pow_dvd_pow (3 : ℤ) (by omega)) hdvd_lhs
    exact not_prime_pow_dvd_of_exact Nat.prime_three hrhs_ndvd hdvd_rhs
  have hx_ge : d + 2 ≤ x := by omega
  obtain ⟨r, hr⟩ : ∃ r, x = d + 1 + (r + 1) := ⟨x - d - 2, by omega⟩
  have hB1 : ¬ ((3 : ℤ) ∣ (3 : ℤ) ^ (2 * (x - d)) * X₀ ^ 2 - 8 * Δ₀ ^ 2) := by
    intro hd; apply hΔ₀_ndvd
    have h3_pow : (3 : ℤ) ∣ (3 : ℤ) ^ (2 * (x - d)) * X₀ ^ 2 :=
      dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    have h3_8Δ : (3 : ℤ) ∣ 8 * Δ₀ ^ 2 := by simpa using dvd_sub h3_pow hd
    have : (3 : ℤ) ∣ Δ₀ ^ 2 := by omega
    exact h3Z.dvd_of_dvd_pow this
  have hB2 : ¬ ((3 : ℤ) ∣ (3 : ℤ) ^ (r + 1) * X₀ - Δ₀) := by
    intro hd; apply hΔ₀_ndvd
    have h3_pow : (3 : ℤ) ∣ (3 : ℤ) ^ (r + 1) * X₀ :=
      dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    simpa using dvd_sub h3_pow hd
  have hB3 : ¬ ((3 : ℤ) ∣ (3 : ℤ) ^ (r + 1) * X₀ + Δ₀) := by
    intro hd; apply hΔ₀_ndvd
    have h3_pow : (3 : ℤ) ∣ (3 : ℤ) ^ (r + 1) * X₀ :=
      dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    simpa using dvd_sub hd h3_pow
  have hlhs_fac : (X ^ 2 - 8 * Δ ^ 2) * (X ^ 2 - 9 * Δ ^ 2) =
      (3 : ℤ) ^ (4 * d + 2) * (((3 : ℤ) ^ (2 * (x - d)) * X₀ ^ 2 - 8 * Δ₀ ^ 2) *
        ((3 : ℤ) ^ (r + 1) * X₀ - Δ₀) * ((3 : ℤ) ^ (r + 1) * X₀ + Δ₀)) := by
    rw [hX_fac, hΔ_fac, hr]
    have hx_sub : d + 1 + (r + 1) - d = r + 2 := by omega
    rw [hx_sub]
    have hp1 : ((3 : ℤ) ^ (d + 1 + (r + 1))) ^ 2 =
        (3 : ℤ) ^ (2 * d) * (3 : ℤ) ^ (2 * (r + 2)) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hp3' : (3 : ℤ) ^ (2 * d) * ((3 : ℤ) ^ (d + 1) * (3 : ℤ) ^ (d + 1)) =
        (3 : ℤ) ^ (4 * d + 2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc (((3 : ℤ) ^ (d + 1 + (r + 1)) * X₀) ^ 2 - 8 * ((3 : ℤ) ^ d * Δ₀) ^ 2) *
          (((3 : ℤ) ^ (d + 1 + (r + 1)) * X₀) ^ 2 - 9 * ((3 : ℤ) ^ d * Δ₀) ^ 2)
        = ((3 : ℤ) ^ (2 * d) * ((3 : ℤ) ^ (2 * (r + 2)) * X₀ ^ 2 - 8 * Δ₀ ^ 2)) *
            (((3 : ℤ) ^ (d + 1) * ((3 : ℤ) ^ (r + 1) * X₀ - Δ₀)) *
              ((3 : ℤ) ^ (d + 1) * ((3 : ℤ) ^ (r + 1) * X₀ + Δ₀))) := by
          rw [mul_pow, mul_pow, hp1, ← pow_mul]; ring
      _ = _ := by rw [← hp3']; ring
  rw [hlhs_fac] at hstar
  have hndvd_lhs : ¬ ((3 : ℤ) ∣ ((3 : ℤ) ^ (2 * (x - d)) * X₀ ^ 2 - 8 * Δ₀ ^ 2) *
      ((3 : ℤ) ^ (r + 1) * X₀ - Δ₀) * ((3 : ℤ) ^ (r + 1) * X₀ + Δ₀)) := by
    intro hd
    rcases h3Z.dvd_mul.mp hd with h12 | h3
    · rcases h3Z.dvd_mul.mp h12 with h1 | h2
      · exact hB1 h1
      · exact hB2 h2
    · exact hB3 h3
  have hpart := (prime_pow_mul_eq_inj Nat.prime_three hndvd_lhs hrhs_ndvd hstar).2
  have h3_pow1 : (3 : ℤ) ∣ (3 : ℤ) ^ (2 * (x - d)) * X₀ ^ 2 :=
    dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have h3_pow2 : (3 : ℤ) ∣ (3 : ℤ) ^ (r + 1) * X₀ :=
    dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  obtain ⟨c1, hc1⟩ := h3_pow1; obtain ⟨c2, hc2⟩ := h3_pow2
  rw [hc1, hc2] at hpart
  have ha3 : a ^ 2 % 3 = 1 :=
    (sq_mod3_cases a).resolve_left (fun ⟨h0, _⟩ => hpa_ndvd (Int.dvd_of_emod_eq_zero h0)) |>.2
  have hu3 : u ^ 2 % 3 = 1 :=
    (sq_mod3_cases u).resolve_left (fun ⟨h0, _⟩ => hpu_ndvd (Int.dvd_of_emod_eq_zero h0)) |>.2
  have hX03 : X₀ ^ 2 % 3 = 1 :=
    (sq_mod3_cases X₀).resolve_left (fun ⟨h0, _⟩ => hX₀_ndvd (Int.dvd_of_emod_eq_zero h0)) |>.2
  have hΔ03 : Δ₀ ^ 2 % 3 = 1 :=
    (sq_mod3_cases Δ₀).resolve_left (fun ⟨h0, _⟩ => hΔ₀_ndvd (Int.dvd_of_emod_eq_zero h0)) |>.2
  have hΔ04 : Δ₀ ^ 4 % 3 = 1 := by
    rw [show Δ₀ ^ 4 = (Δ₀ ^ 2) * (Δ₀ ^ 2) by ring, Int.mul_emod, hΔ03]; norm_num
  have hlhs3 : ((3 * c1 - 8 * Δ₀ ^ 2) * (3 * c2 - Δ₀) * (3 * c2 + Δ₀)) % 3 = 2 := by
    have : (3 * c1 - 8 * Δ₀ ^ 2) * (3 * c2 - Δ₀) * (3 * c2 + Δ₀) =
        8 * Δ₀ ^ 4 + 3 * (9 * c1 * c2 ^ 2 - c1 * Δ₀ ^ 2 - 24 * Δ₀ ^ 2 * c2 ^ 2) := by ring
    omega
  have hrhs3 : (4 * a ^ 2 * u ^ 2 * X₀ ^ 2) % 3 = 1 := by
    have h1 : (a ^ 2 * u ^ 2) % 3 = 1 := by rw [Int.mul_emod, ha3, hu3]; norm_num
    have h2 : (a ^ 2 * u ^ 2 * X₀ ^ 2) % 3 = 1 := by rw [Int.mul_emod, h1, hX03]; norm_num
    rw [show 4 * a ^ 2 * u ^ 2 * X₀ ^ 2 = 4 * (a ^ 2 * u ^ 2 * X₀ ^ 2) by ring,
      Int.mul_emod, h2]; norm_num
  rw [hpart, hrhs3] at hlhs3
  omega

private lemma no_odd_prime_dvd_X_delta {p : ℕ} {a u X : ℤ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (ha : 0 < a) (hu : 0 < u) (hne : a ≠ u) (hcop : Int.gcd a u = 1)
    (hstar : starEquation a u X)
    (hpX : (p : ℤ) ∣ X) (hpΔ : (p : ℤ) ∣ cuboidDelta a u) : False := by
  set Δ := cuboidDelta a u
  have hΔ_ne : Δ ≠ 0 := cuboidDelta_ne_zero ha hu hne
  have hX_ne : X ≠ 0 := starEquation_X_ne_zero hΔ_ne hstar
  obtain ⟨x, X₀, hX_fac, hX₀_ndvd⟩ := exists_prime_pow_factor hp hX_ne
  obtain ⟨d, Δ₀, hΔ_fac, hΔ₀_ndvd⟩ := exists_prime_pow_factor hp hΔ_ne
  have hx_pos : 1 ≤ x := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp only [pow_zero, one_mul] at hX_fac; exact absurd (hX_fac ▸ hpX) hX₀_ndvd
    · omega
  have hd_pos : 1 ≤ d := by
    rcases eq_or_ne d 0 with rfl | hd0
    · simp only [pow_zero, one_mul] at hΔ_fac; exact absurd (hΔ_fac ▸ hpΔ) hΔ₀_ndvd
    · omega
  obtain ⟨hpa_ndvd, hpu_ndvd⟩ := prime_not_dvd_a_u_of_dvd_delta hp hcop hpΔ
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_ndvd2 : ¬ ((p : ℤ) ∣ 2) := fun h2 => by
    have : p ∣ 2 := by exact_mod_cast h2
    rcases Nat.prime_two.eq_one_or_self_of_dvd p this with rfl | rfl <;> omega
  have hrhs_ndvd : ¬ ((p : ℤ) ∣ 4 * a ^ 2 * u ^ 2 * X₀ ^ 2) := by
    rw [show 4 * a ^ 2 * u ^ 2 * X₀ ^ 2 = (2 * a * u * X₀) ^ 2 by ring]
    intro hd
    have hd1 : (p : ℤ) ∣ 2 * a * u * X₀ := hpZ.dvd_of_dvd_pow hd
    rcases hpZ.dvd_mul.mp hd1 with h1 | hX0
    · rcases hpZ.dvd_mul.mp h1 with h2 | hu'
      · rcases hpZ.dvd_mul.mp h2 with h2' | ha'
        · exact hp_ndvd2 h2'
        · exact hpa_ndvd ha'
      · exact hpu_ndvd hu'
    · exact hX₀_ndvd hX0
  have hrhs_fac : 4 * a ^ 2 * u ^ 2 * X ^ 2 =
      (p : ℤ) ^ (2 * x) * (4 * a ^ 2 * u ^ 2 * X₀ ^ 2) := by
    rw [hX_fac, pow_mul]; ring
  rw [starEquation_iff, hrhs_fac] at hstar
  rcases lt_trichotomy x d with hxd | rfl | hdx
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hxd
    have hk_pos : 1 ≤ 2 * (k + 1) := by omega
    have hB1 : ¬ ((p : ℤ) ∣ X₀ ^ 2 - 8 * (p : ℤ) ^ (2 * (k + 1)) * Δ₀ ^ 2) := by
      intro hd; apply hX₀_ndvd; refine hpZ.dvd_of_dvd_pow (n := 2) ?_
      have hpow : (p : ℤ) ∣ 8 * (p : ℤ) ^ (2 * (k + 1)) * Δ₀ ^ 2 :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) 8) _
      simpa using dvd_add hd hpow
    have hB2 : ¬ ((p : ℤ) ∣ X₀ ^ 2 - 9 * (p : ℤ) ^ (2 * (k + 1)) * Δ₀ ^ 2) := by
      intro hd; apply hX₀_ndvd; refine hpZ.dvd_of_dvd_pow (n := 2) ?_
      have hpow : (p : ℤ) ∣ 9 * (p : ℤ) ^ (2 * (k + 1)) * Δ₀ ^ 2 :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) 9) _
      simpa using dvd_add hd hpow
    have hlhs_fac : (X ^ 2 - 8 * Δ ^ 2) * (X ^ 2 - 9 * Δ ^ 2) =
        (p : ℤ) ^ (4 * x) * ((X₀ ^ 2 - 8 * (p : ℤ) ^ (2 * (k + 1)) * Δ₀ ^ 2) *
          (X₀ ^ 2 - 9 * (p : ℤ) ^ (2 * (k + 1)) * Δ₀ ^ 2)) := by
      rw [hX_fac, hΔ_fac]
      have hpow_d : ((p : ℤ) ^ (x + k + 1)) ^ 2 =
          (p : ℤ) ^ (2 * x) * (p : ℤ) ^ (2 * (k + 1)) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      calc (((p : ℤ) ^ x * X₀) ^ 2 - 8 * ((p : ℤ) ^ (x + k + 1) * Δ₀) ^ 2) *
            (((p : ℤ) ^ x * X₀) ^ 2 - 9 * ((p : ℤ) ^ (x + k + 1) * Δ₀) ^ 2)
          = ((p : ℤ) ^ (2 * x) * X₀ ^ 2 - 8 * ((p : ℤ) ^ (x + k + 1)) ^ 2 * Δ₀ ^ 2) *
              ((p : ℤ) ^ (2 * x) * X₀ ^ 2 - 9 * ((p : ℤ) ^ (x + k + 1)) ^ 2 * Δ₀ ^ 2) := by
            rw [mul_pow, mul_pow, ← pow_mul]; ring
        _ = _ := by rw [hpow_d]; ring
    rw [hlhs_fac] at hstar
    have heq_exp := (prime_pow_mul_eq_inj hp (fun hd => (hpZ.dvd_mul.mp hd).elim hB1 hB2)
      hrhs_ndvd hstar).1
    omega
  · have hlhs_fac : (X ^ 2 - 8 * Δ ^ 2) * (X ^ 2 - 9 * Δ ^ 2) =
        (p : ℤ) ^ (4 * x) * ((X₀ ^ 2 - 8 * Δ₀ ^ 2) * (X₀ ^ 2 - 9 * Δ₀ ^ 2)) := by
      rw [hX_fac, hΔ_fac, mul_pow, mul_pow, ← pow_mul]; ring
    rw [hlhs_fac] at hstar
    apply not_prime_pow_dvd_of_exact hp hrhs_ndvd
    rw [← hstar]
    refine dvd_mul_of_dvd_left ?_ _
    rw [show 4 * x = (2 * x + 1) + (2 * x - 1) by omega, pow_add _ (2 * x + 1)]
    exact dvd_mul_right _ _
  · by_cases hp3 : p = 3
    · subst hp3
      norm_num at hX_fac hΔ_fac hX₀_ndvd hΔ₀_ndvd hpa_ndvd hpu_ndvd hrhs_ndvd hstar
      exact no_three_dvd_X_delta_of_lt hd_pos hdx hX_fac hΔ_fac hX₀_ndvd hΔ₀_ndvd
        hpa_ndvd hpu_ndvd hrhs_ndvd hstar
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hdx
      have hk_pos : 1 ≤ 2 * (k + 1) := by omega
      have hB1 : ¬ ((p : ℤ) ∣ (p : ℤ) ^ (2 * (k + 1)) * X₀ ^ 2 - 8 * Δ₀ ^ 2) := by
        intro hd; apply hΔ₀_ndvd; refine hpZ.dvd_of_dvd_pow (n := 2) ?_
        have hpow : (p : ℤ) ∣ (p : ℤ) ^ (2 * (k + 1)) * X₀ ^ 2 :=
          dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
        have h8 : (p : ℤ) ∣ 8 * Δ₀ ^ 2 := by simpa using dvd_sub hpow hd
        rcases hpZ.dvd_mul.mp h8 with h8' | hΔ2
        · exfalso
          have hp8 : p ∣ 2 ^ 3 := by exact_mod_cast h8'
          rcases Nat.prime_two.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hp8) with
            rfl | rfl <;> omega
        · exact hΔ2
      have hB2 : ¬ ((p : ℤ) ∣ (p : ℤ) ^ (2 * (k + 1)) * X₀ ^ 2 - 9 * Δ₀ ^ 2) := by
        intro hd; apply hΔ₀_ndvd; refine hpZ.dvd_of_dvd_pow (n := 2) ?_
        have hpow : (p : ℤ) ∣ (p : ℤ) ^ (2 * (k + 1)) * X₀ ^ 2 :=
          dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
        have h9 : (p : ℤ) ∣ 9 * Δ₀ ^ 2 := by simpa using dvd_sub hpow hd
        rcases hpZ.dvd_mul.mp h9 with h9' | hΔ2
        · exfalso
          have hp9 : p ∣ 3 ^ 2 := by exact_mod_cast h9'
          rcases Nat.prime_three.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hp9) with
            rfl | rfl <;> omega
        · exact hΔ2
      have hlhs_fac : (X ^ 2 - 8 * Δ ^ 2) * (X ^ 2 - 9 * Δ ^ 2) =
          (p : ℤ) ^ (4 * d) * (((p : ℤ) ^ (2 * (k + 1)) * X₀ ^ 2 - 8 * Δ₀ ^ 2) *
            ((p : ℤ) ^ (2 * (k + 1)) * X₀ ^ 2 - 9 * Δ₀ ^ 2)) := by
        rw [hX_fac, hΔ_fac]
        have hpow_x : ((p : ℤ) ^ (d + k + 1)) ^ 2 =
            (p : ℤ) ^ (2 * d) * (p : ℤ) ^ (2 * (k + 1)) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        calc (((p : ℤ) ^ (d + k + 1) * X₀) ^ 2 - 8 * ((p : ℤ) ^ d * Δ₀) ^ 2) *
              (((p : ℤ) ^ (d + k + 1) * X₀) ^ 2 - 9 * ((p : ℤ) ^ d * Δ₀) ^ 2)
            = (((p : ℤ) ^ (d + k + 1)) ^ 2 * X₀ ^ 2 - 8 * (p : ℤ) ^ (2 * d) * Δ₀ ^ 2) *
                (((p : ℤ) ^ (d + k + 1)) ^ 2 * X₀ ^ 2 - 9 * (p : ℤ) ^ (2 * d) * Δ₀ ^ 2) := by
              rw [mul_pow, mul_pow, ← pow_mul]; ring
          _ = _ := by rw [hpow_x]; ring
      rw [hlhs_fac] at hstar
      obtain ⟨hexp, hpart⟩ := prime_pow_mul_eq_inj hp
        (fun hd => (hpZ.dvd_mul.mp hd).elim hB1 hB2) hrhs_ndvd hstar
      have hk_eq : k + 1 = d := by omega
      rw [hk_eq] at hpart
      exact no_residual_odd_prime_sol hp hp3 ha hu hΔ₀_ndvd
        (fun h0 => hX₀_ndvd (by rw [h0]; exact dvd_zero _)) hpart

/-! ### Key Lemma (`lem:gcd`) and Corollary (`cor:coprime`) -/

/-- **Key Lemma (`lem:gcd`)**: If $a, u > 0$ are distinct coprime integers and $X \in \mathbb{Z}$
satisfies $(\star)$, then $\gcd(X, \Delta) = 1$ where $\Delta = u^2 - a^2$. -/
theorem starEquation_coprime_delta {a u X : ℤ} (ha : 0 < a) (hu : 0 < u) (hne : a ≠ u)
    (hcop : Int.gcd a u = 1) (hstar : starEquation a u X) :
    Int.gcd X (cuboidDelta a u) = 1 := by
  by_contra hne1
  have hΔ_ne : cuboidDelta a u ≠ 0 := cuboidDelta_ne_zero ha hu hne
  set p : ℕ := (Int.gcd X (cuboidDelta a u)).minFac
  have hp : Nat.Prime p := Nat.minFac_prime hne1
  have hp_dvd_g : (p : ℤ) ∣ (Int.gcd X (cuboidDelta a u) : ℤ) := by
    exact_mod_cast Nat.minFac_dvd (Int.gcd X (cuboidDelta a u))
  have hpX : (p : ℤ) ∣ X := dvd_trans hp_dvd_g (Int.gcd_dvd_left X (cuboidDelta a u))
  have hpΔ : (p : ℤ) ∣ cuboidDelta a u :=
    dvd_trans hp_dvd_g (Int.gcd_dvd_right X (cuboidDelta a u))
  by_cases hp2 : p = 2
  · rw [hp2] at hpX hpΔ
    exact starEquation_not_two_dvd_gcd_delta ha hu hne hcop hstar hpX hpΔ
  · exact no_odd_prime_dvd_X_delta hp hp2 ha hu hne hcop hstar hpX hpΔ

/-- **Corollary (`cor:coprime`, part 1)**: If $2 \mid \Delta$, then $2 \nmid X$. -/
theorem starEquation_not_two_dvd {a u X : ℤ} (ha : 0 < a) (hu : 0 < u) (hne : a ≠ u)
    (hcop : Int.gcd a u = 1) (hstar : starEquation a u X) (h2Δ : (2 : ℤ) ∣ cuboidDelta a u) :
    ¬ ((2 : ℤ) ∣ X) := by
  intro h2X
  have hg := starEquation_coprime_delta ha hu hne hcop hstar
  have h2g : (2 : ℤ) ∣ (Int.gcd X (cuboidDelta a u) : ℤ) := Int.dvd_coe_gcd h2X h2Δ
  rw [hg] at h2g; omega

/-- **Corollary (`cor:coprime`, part 2)**: If $3 \mid \Delta$, then $3 \nmid X$. -/
theorem starEquation_not_three_dvd {a u X : ℤ} (ha : 0 < a) (hu : 0 < u) (hne : a ≠ u)
    (hcop : Int.gcd a u = 1) (hstar : starEquation a u X) (h3Δ : (3 : ℤ) ∣ cuboidDelta a u) :
    ¬ ((3 : ℤ) ∣ X) := by
  intro h3X
  have hg := starEquation_coprime_delta ha hu hne hcop hstar
  have h3g : (3 : ℤ) ∣ (Int.gcd X (cuboidDelta a u) : ℤ) := Int.dvd_coe_gcd h3X h3Δ
  rw [hg] at h3g; omega

end Papers.arxiv_2510_07643

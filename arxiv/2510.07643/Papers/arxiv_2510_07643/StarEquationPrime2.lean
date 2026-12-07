module

public import Papers.arxiv_2510_07643.ArithmeticHelpers
public import Papers.arxiv_2510_07643.Defs
public import Papers.arxiv_2510_07643.StarEquationPrime2Descent

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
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
# Even-Prime ($p = 2$) Valuation Analysis for the Diophantine Equation $(\star)$

This module formalizes the $p = 2$ part of Key Lemma (`lem:gcd`) in Section 3 of Valery Asiryan,
*On the Irreducibility of the Cuboid Polynomial $P_{a,u}(t)$* (`arXiv:2510.07643v2`), showing
that for coprime positive integers $a, u$ and any integer solution $X$ to $(\star)$, $2$ cannot
divide both $X$ and $\Delta = u^2 - a^2$.

## Main declarations

* `starEquation_not_two_dvd_gcd_delta`: impossibility of $2 \mid X$ and $2 \mid \Delta$ for an
  integer solution $X$ to $(\star)$.
-/

public section

namespace Papers.arxiv_2510_07643

/-! ### Key Lemma (`lem:gcd`): Even-Prime ($p = 2$) Case -/

private lemma no_two_dvd_X_delta {a u X : ℤ} (ha : 0 < a) (hu : 0 < u) (hne : a ≠ u)
    (hcop : Int.gcd a u = 1) (hstar : starEquation a u X)
    (h2X : (2 : ℤ) ∣ X) (h2Δ : (2 : ℤ) ∣ cuboidDelta a u) : False := by
  set Δ := cuboidDelta a u
  have hΔ_ne : Δ ≠ 0 := cuboidDelta_ne_zero ha hu hne
  have hX_ne : X ≠ 0 := starEquation_X_ne_zero hΔ_ne hstar
  obtain ⟨x, X₀, hX_fac, hX₀_ndvd⟩ := exists_prime_pow_factor Nat.prime_two hX_ne
  obtain ⟨d, Δ₀, hΔ_fac, hΔ₀_ndvd⟩ := exists_prime_pow_factor Nat.prime_two hΔ_ne
  push_cast at hX_fac hΔ_fac hX₀_ndvd hΔ₀_ndvd
  have hx_pos : 1 ≤ x := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp only [pow_zero, one_mul] at hX_fac; exact absurd (hX_fac ▸ h2X) hX₀_ndvd
    · omega
  have hd_pos : 1 ≤ d := by
    rcases eq_or_ne d 0 with rfl | hd0
    · simp only [pow_zero, one_mul] at hΔ_fac; exact absurd (hΔ_fac ▸ h2Δ) hΔ₀_ndvd
    · omega
  have hX₀_odd : X₀ % 2 = 1 := by omega
  have hΔ₀_odd : Δ₀ % 2 = 1 := by omega
  obtain ⟨ha_ndvd, hu_ndvd⟩ := prime_not_dvd_a_u_of_dvd_delta Nat.prime_two hcop h2Δ
  have ha_odd : a % 2 = 1 := by omega
  have hu_odd : u % 2 = 1 := by omega
  have hrhs_odd : (a ^ 2 * u ^ 2 * X₀ ^ 2) % 2 = 1 := by
    have ha8 := odd_sq_mod8 ha_odd; have hu8 := odd_sq_mod8 hu_odd; have hX8 := odd_sq_mod8 hX₀_odd
    obtain ⟨ka, hka⟩ : ∃ ka, a ^ 2 = 8 * ka + 1 := ⟨a ^ 2 / 8, by omega⟩
    obtain ⟨ku, hku⟩ : ∃ ku, u ^ 2 = 8 * ku + 1 := ⟨u ^ 2 / 8, by omega⟩
    obtain ⟨kx, hkx⟩ : ∃ kx, X₀ ^ 2 = 8 * kx + 1 := ⟨X₀ ^ 2 / 8, by omega⟩
    rw [hka, hku, hkx]; ring_nf; omega
  have hrhs_ndvd : ¬ ((2 : ℤ) ∣ a ^ 2 * u ^ 2 * X₀ ^ 2) := by omega
  have hrhs_fac : 4 * a ^ 2 * u ^ 2 * X ^ 2 =
      (2 : ℤ) ^ (2 * x + 2) * (a ^ 2 * u ^ 2 * X₀ ^ 2) := by
    have hp : ((2 : ℤ) ^ x) ^ 2 = (2 : ℤ) ^ (2 * x) := by rw [← pow_mul]; congr 1; omega
    calc 4 * a ^ 2 * u ^ 2 * X ^ 2 = 4 * a ^ 2 * u ^ 2 * ((2 : ℤ) ^ x * X₀) ^ 2 := by rw [hX_fac]
      _ = 4 * (((2 : ℤ) ^ x) ^ 2) * (a ^ 2 * u ^ 2 * X₀ ^ 2) := by ring
      _ = (2 : ℤ) ^ 2 * (2 : ℤ) ^ (2 * x) * (a ^ 2 * u ^ 2 * X₀ ^ 2) := by rw [hp]; norm_num
      _ = (2 : ℤ) ^ (2 * x + 2) * (a ^ 2 * u ^ 2 * X₀ ^ 2) := by rw [← pow_add]; congr 2; omega
  rw [starEquation_iff, hrhs_fac] at hstar
  by_cases hge2 : d + 2 ≤ x
  · obtain ⟨k, rfl⟩ : ∃ k, x = d + 2 + k := ⟨x - d - 2, (by omega)⟩
    have hpow_8 : 8 * ((2 : ℤ) ^ d * Δ₀) ^ 2 = (2 : ℤ) ^ (2 * d + 3) * Δ₀ ^ 2 := by
      have hp : ((2 : ℤ) ^ d) ^ 2 = (2 : ℤ) ^ (2 * d) := by rw [← pow_mul]; congr 1; omega
      calc 8 * ((2 : ℤ) ^ d * Δ₀) ^ 2 = 8 * (((2 : ℤ) ^ d) ^ 2) * Δ₀ ^ 2 := by ring
        _ = (2 : ℤ) ^ 3 * (2 : ℤ) ^ (2 * d) * Δ₀ ^ 2 := by rw [hp]; norm_num
        _ = (2 : ℤ) ^ (2 * d + 3) * Δ₀ ^ 2 := by rw [← pow_add]; congr 2; omega
    have hpow_x1 : ((2 : ℤ) ^ (d + 2 + k) * X₀) ^ 2 =
        (2 : ℤ) ^ (2 * d + 3) * ((2 : ℤ) ^ (2 * k + 1) * X₀ ^ 2) := by
      have hp : ((2 : ℤ) ^ (d + 2 + k)) ^ 2 =
          (2 : ℤ) ^ (2 * d + 3) * (2 : ℤ) ^ (2 * k + 1) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      calc ((2 : ℤ) ^ (d + 2 + k) * X₀) ^ 2 = (((2 : ℤ) ^ (d + 2 + k)) ^ 2) * X₀ ^ 2 := by ring
        _ = _ := by rw [hp]; ring
    have hpow_x2 : ((2 : ℤ) ^ (d + 2 + k) * X₀) ^ 2 =
        (2 : ℤ) ^ (2 * d) * ((2 : ℤ) ^ (2 * k + 4) * X₀ ^ 2) := by
      have hp : ((2 : ℤ) ^ (d + 2 + k)) ^ 2 =
          (2 : ℤ) ^ (2 * d) * (2 : ℤ) ^ (2 * k + 4) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      calc ((2 : ℤ) ^ (d + 2 + k) * X₀) ^ 2 = (((2 : ℤ) ^ (d + 2 + k)) ^ 2) * X₀ ^ 2 := by ring
        _ = _ := by rw [hp]; ring
    have hB1_odd : ((2 : ℤ) ^ (2 * k + 1) * X₀ ^ 2 - Δ₀ ^ 2) % 2 = 1 := by
      have h2p : (2 : ℤ) ∣ (2 : ℤ) ^ (2 * k + 1) * X₀ ^ 2 :=
        dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
      have hΔ2 := sq_mod2_eq (x := Δ₀); omega
    have hB2_odd : ((2 : ℤ) ^ (2 * k + 4) * X₀ ^ 2 - 9 * Δ₀ ^ 2) % 2 = 1 := by
      have h2p : (2 : ℤ) ∣ (2 : ℤ) ^ (2 * k + 4) * X₀ ^ 2 :=
        dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
      have hΔ2 := sq_mod2_eq (x := Δ₀); omega
    have hlhs_odd : (((2 : ℤ) ^ (2 * k + 1) * X₀ ^ 2 - Δ₀ ^ 2) *
        ((2 : ℤ) ^ (2 * k + 4) * X₀ ^ 2 - 9 * Δ₀ ^ 2)) % 2 = 1 := by
      obtain ⟨c1, hc1⟩ : ∃ c1, (2 : ℤ) ^ (2 * k + 1) * X₀ ^ 2 - Δ₀ ^ 2 = 2 * c1 + 1 :=
        ⟨((2 : ℤ) ^ (2 * k + 1) * X₀ ^ 2 - Δ₀ ^ 2) / 2, (by omega)⟩
      obtain ⟨c2, hc2⟩ : ∃ c2, (2 : ℤ) ^ (2 * k + 4) * X₀ ^ 2 - 9 * Δ₀ ^ 2 = 2 * c2 + 1 :=
        ⟨((2 : ℤ) ^ (2 * k + 4) * X₀ ^ 2 - 9 * Δ₀ ^ 2) / 2, (by omega)⟩
      rw [hc1, hc2]; ring_nf; omega
    have hlhs_fac : (X ^ 2 - 8 * Δ ^ 2) * (X ^ 2 - 9 * Δ ^ 2) =
        (2 : ℤ) ^ (4 * d + 3) * (((2 : ℤ) ^ (2 * k + 1) * X₀ ^ 2 - Δ₀ ^ 2) *
          ((2 : ℤ) ^ (2 * k + 4) * X₀ ^ 2 - 9 * Δ₀ ^ 2)) := by
      have h4d3 : (2 : ℤ) ^ (2 * d + 3) * (2 : ℤ) ^ (2 * d) = (2 : ℤ) ^ (4 * d + 3) := by
        rw [← pow_add]; congr 1; omega
      calc (X ^ 2 - 8 * Δ ^ 2) * (X ^ 2 - 9 * Δ ^ 2)
          = (((2 : ℤ) ^ (d + 2 + k) * X₀) ^ 2 - 8 * ((2 : ℤ) ^ d * Δ₀) ^ 2) *
              (((2 : ℤ) ^ (d + 2 + k) * X₀) ^ 2 - 9 * ((2 : ℤ) ^ d * Δ₀) ^ 2) := by
            rw [hX_fac, hΔ_fac]
        _ = ((2 : ℤ) ^ (2 * d + 3) * ((2 : ℤ) ^ (2 * k + 1) * X₀ ^ 2) -
              (2 : ℤ) ^ (2 * d + 3) * Δ₀ ^ 2) *
            ((2 : ℤ) ^ (2 * d) * ((2 : ℤ) ^ (2 * k + 4) * X₀ ^ 2) -
              9 * ((2 : ℤ) ^ (2 * d) * Δ₀ ^ 2)) := by
            rw [hpow_8]
            congr 1
            · rw [hpow_x1]
            · rw [hpow_x2]; ring
        _ = ((2 : ℤ) ^ (2 * d + 3) * (2 : ℤ) ^ (2 * d)) *
              (((2 : ℤ) ^ (2 * k + 1) * X₀ ^ 2 - Δ₀ ^ 2) *
                ((2 : ℤ) ^ (2 * k + 4) * X₀ ^ 2 - 9 * Δ₀ ^ 2)) := by ring
        _ = _ := by rw [h4d3]
    rw [hlhs_fac] at hstar
    have hexp := (prime_pow_mul_eq_inj Nat.prime_two (by omega) hrhs_ndvd hstar).1
    omega
  · by_cases heq1 : x = d + 1
    · subst heq1
      have hB1_odd : (X₀ ^ 2 - 2 * Δ₀ ^ 2) % 2 = 1 := by
        have hX2 := sq_mod2_eq (x := X₀); omega
      have hB2_odd : (4 * X₀ ^ 2 - 9 * Δ₀ ^ 2) % 2 = 1 := by
        have hΔ2 := sq_mod2_eq (x := Δ₀); omega
      have hlhs_odd : ((X₀ ^ 2 - 2 * Δ₀ ^ 2) * (4 * X₀ ^ 2 - 9 * Δ₀ ^ 2)) % 2 = 1 := by
        obtain ⟨c1, hc1⟩ : ∃ c1, X₀ ^ 2 - 2 * Δ₀ ^ 2 = 2 * c1 + 1 :=
          ⟨(X₀ ^ 2 - 2 * Δ₀ ^ 2) / 2, (by omega)⟩
        obtain ⟨c2, hc2⟩ : ∃ c2, 4 * X₀ ^ 2 - 9 * Δ₀ ^ 2 = 2 * c2 + 1 :=
          ⟨(4 * X₀ ^ 2 - 9 * Δ₀ ^ 2) / 2, (by omega)⟩
        rw [hc1, hc2]; ring_nf; omega
      have hlhs_fac : (X ^ 2 - 8 * Δ ^ 2) * (X ^ 2 - 9 * Δ ^ 2) =
          (2 : ℤ) ^ (4 * d + 2) * ((X₀ ^ 2 - 2 * Δ₀ ^ 2) * (4 * X₀ ^ 2 - 9 * Δ₀ ^ 2)) := by
        have hp1 : ((2 : ℤ) ^ (d + 1)) ^ 2 = (2 : ℤ) ^ (2 * d) * 4 := by
          have : ((2 : ℤ) ^ (d + 1)) ^ 2 = (2 : ℤ) ^ (2 * d + 2) := by
            rw [← pow_mul]; congr 1; omega
          rw [this, pow_add]; norm_num
        have hp2 : ((2 : ℤ) ^ d) ^ 2 = (2 : ℤ) ^ (2 * d) := by rw [← pow_mul]; congr 1; omega
        have hp3 : (2 : ℤ) ^ (2 * d) * 4 * (2 : ℤ) ^ (2 * d) = (2 : ℤ) ^ (4 * d + 2) := by
          have : (2 : ℤ) ^ (2 * d) * (2 : ℤ) ^ (2 * d) * (2 : ℤ) ^ 2 = (2 : ℤ) ^ (4 * d + 2) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          linarith only [this]
        calc (X ^ 2 - 8 * Δ ^ 2) * (X ^ 2 - 9 * Δ ^ 2)
            = (((2 : ℤ) ^ (d + 1) * X₀) ^ 2 - 8 * ((2 : ℤ) ^ d * Δ₀) ^ 2) *
                (((2 : ℤ) ^ (d + 1) * X₀) ^ 2 - 9 * ((2 : ℤ) ^ d * Δ₀) ^ 2) := by
              rw [hX_fac, hΔ_fac]
          _ = (((2 : ℤ) ^ (d + 1)) ^ 2 * X₀ ^ 2 - 8 * (((2 : ℤ) ^ d) ^ 2) * Δ₀ ^ 2) *
                (((2 : ℤ) ^ (d + 1)) ^ 2 * X₀ ^ 2 - 9 * (((2 : ℤ) ^ d) ^ 2) * Δ₀ ^ 2) := by
              ring
          _ = ((2 : ℤ) ^ (2 * d) * 4 * (X₀ ^ 2 - 2 * Δ₀ ^ 2)) *
                ((2 : ℤ) ^ (2 * d) * (4 * X₀ ^ 2 - 9 * Δ₀ ^ 2)) := by
              rw [hp1, hp2]; ring
          _ = ((2 : ℤ) ^ (2 * d) * 4 * (2 : ℤ) ^ (2 * d)) *
                ((X₀ ^ 2 - 2 * Δ₀ ^ 2) * (4 * X₀ ^ 2 - 9 * Δ₀ ^ 2)) := by ring
          _ = _ := by rw [hp3]
      rw [hlhs_fac] at hstar
      obtain ⟨_, hpart⟩ := prime_pow_mul_eq_inj Nat.prime_two (by omega) hrhs_ndvd hstar
      have ha8 := odd_sq_mod8 ha_odd; have hu8 := odd_sq_mod8 hu_odd
      have hX8 := odd_sq_mod8 hX₀_odd; have hΔ8 := odd_sq_mod8 hΔ₀_odd
      obtain ⟨ka, hka⟩ : ∃ ka, a ^ 2 = 8 * ka + 1 := ⟨a ^ 2 / 8, (by omega)⟩
      obtain ⟨ku, hku⟩ : ∃ ku, u ^ 2 = 8 * ku + 1 := ⟨u ^ 2 / 8, (by omega)⟩
      obtain ⟨kx, hkx⟩ : ∃ kx, X₀ ^ 2 = 8 * kx + 1 := ⟨X₀ ^ 2 / 8, (by omega)⟩
      obtain ⟨kΔ, hkΔ⟩ : ∃ kΔ, Δ₀ ^ 2 = 8 * kΔ + 1 := ⟨Δ₀ ^ 2 / 8, (by omega)⟩
      rw [hka, hku, hkx, hkΔ] at hpart; ring_nf at hpart; omega
    · by_cases heq0 : x = d
      · subst heq0
        have hX8 := odd_sq_mod8 hX₀_odd; have hΔ8 := odd_sq_mod8 hΔ₀_odd
        obtain ⟨q, hq⟩ : ∃ q, X₀ ^ 2 - 9 * Δ₀ ^ 2 = 8 * q := ⟨(X₀ ^ 2 - 9 * Δ₀ ^ 2) / 8, (by omega)⟩
        have hlhs_fac : (X ^ 2 - 8 * Δ ^ 2) * (X ^ 2 - 9 * Δ ^ 2) =
            (2 : ℤ) ^ (2 * x + 3) * ((2 : ℤ) ^ (2 * x) * (X₀ ^ 2 - 8 * Δ₀ ^ 2) * q) := by
          have hp : ((2 : ℤ) ^ x) ^ 2 = (2 : ℤ) ^ (2 * x) := by rw [← pow_mul]; congr 1; omega
          have h23 : (2 : ℤ) ^ (2 * x + 3) = (2 : ℤ) ^ (2 * x) * 8 := by rw [pow_add]; norm_num
          calc (X ^ 2 - 8 * Δ ^ 2) * (X ^ 2 - 9 * Δ ^ 2)
              = (((2 : ℤ) ^ x * X₀) ^ 2 - 8 * ((2 : ℤ) ^ x * Δ₀) ^ 2) *
                  (((2 : ℤ) ^ x * X₀) ^ 2 - 9 * ((2 : ℤ) ^ x * Δ₀) ^ 2) := by
                rw [hX_fac, hΔ_fac]
            _ = (((2 : ℤ) ^ x) ^ 2 * (X₀ ^ 2 - 8 * Δ₀ ^ 2)) *
                  (((2 : ℤ) ^ x) ^ 2 * (X₀ ^ 2 - 9 * Δ₀ ^ 2)) := by ring
            _ = (2 : ℤ) ^ (2 * x) * (X₀ ^ 2 - 8 * Δ₀ ^ 2) *
                  ((2 : ℤ) ^ (2 * x) * (8 * q)) := by rw [hp, ← hq]
            _ = _ := by rw [h23]; ring
        rw [hlhs_fac] at hstar
        exact not_prime_pow_dvd_of_exact Nat.prime_two hrhs_ndvd
          ⟨(2 : ℤ) ^ (2 * x) * (X₀ ^ 2 - 8 * Δ₀ ^ 2) * q, hstar.symm⟩
      · have hxd : x < d := by omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hxd
        have h2k_even : (2 : ℤ) ∣ (2 : ℤ) ^ (2 * (k + 1)) := dvd_pow_self _ (by omega)
        have hB1_odd : (X₀ ^ 2 - 8 * (2 : ℤ) ^ (2 * (k + 1)) * Δ₀ ^ 2) % 2 = 1 := by
          obtain ⟨r, hr⟩ := h2k_even
          have hX2 := sq_mod2_eq (x := X₀); rw [hr]; ring_nf; omega
        have hB2_odd : (X₀ ^ 2 - 9 * (2 : ℤ) ^ (2 * (k + 1)) * Δ₀ ^ 2) % 2 = 1 := by
          obtain ⟨r, hr⟩ := h2k_even
          have hX2 := sq_mod2_eq (x := X₀); rw [hr]; ring_nf; omega
        have hlhs_odd : ((X₀ ^ 2 - 8 * (2 : ℤ) ^ (2 * (k + 1)) * Δ₀ ^ 2) *
            (X₀ ^ 2 - 9 * (2 : ℤ) ^ (2 * (k + 1)) * Δ₀ ^ 2)) % 2 = 1 := by
          obtain ⟨c1, hc1⟩ : ∃ c1, X₀ ^ 2 - 8 * (2 : ℤ) ^ (2 * (k + 1)) * Δ₀ ^ 2 = 2 * c1 + 1 :=
            ⟨(X₀ ^ 2 - 8 * (2 : ℤ) ^ (2 * (k + 1)) * Δ₀ ^ 2) / 2, (by omega)⟩
          obtain ⟨c2, hc2⟩ : ∃ c2, X₀ ^ 2 - 9 * (2 : ℤ) ^ (2 * (k + 1)) * Δ₀ ^ 2 = 2 * c2 + 1 :=
            ⟨(X₀ ^ 2 - 9 * (2 : ℤ) ^ (2 * (k + 1)) * Δ₀ ^ 2) / 2, (by omega)⟩
          rw [hc1, hc2]; ring_nf; omega
        have hlhs_fac : (X ^ 2 - 8 * Δ ^ 2) * (X ^ 2 - 9 * Δ ^ 2) =
            (2 : ℤ) ^ (4 * x) * ((X₀ ^ 2 - 8 * (2 : ℤ) ^ (2 * (k + 1)) * Δ₀ ^ 2) *
              (X₀ ^ 2 - 9 * (2 : ℤ) ^ (2 * (k + 1)) * Δ₀ ^ 2)) := by
          have hp_x : ((2 : ℤ) ^ x) ^ 2 = (2 : ℤ) ^ (2 * x) := by rw [← pow_mul]; congr 1; omega
          have hpow_d : ((2 : ℤ) ^ (x + k + 1)) ^ 2 =
              (2 : ℤ) ^ (2 * x) * (2 : ℤ) ^ (2 * (k + 1)) := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
          have h4x : (2 : ℤ) ^ (2 * x) * (2 : ℤ) ^ (2 * x) = (2 : ℤ) ^ (4 * x) := by
            rw [← pow_add]; congr 1; omega
          calc (X ^ 2 - 8 * Δ ^ 2) * (X ^ 2 - 9 * Δ ^ 2)
              = (((2 : ℤ) ^ x * X₀) ^ 2 - 8 * ((2 : ℤ) ^ (x + k + 1) * Δ₀) ^ 2) *
                  (((2 : ℤ) ^ x * X₀) ^ 2 - 9 * ((2 : ℤ) ^ (x + k + 1) * Δ₀) ^ 2) := by
                rw [hX_fac, hΔ_fac]
            _ = (((2 : ℤ) ^ x) ^ 2 * X₀ ^ 2 - 8 * (((2 : ℤ) ^ (x + k + 1)) ^ 2) * Δ₀ ^ 2) *
                  (((2 : ℤ) ^ x) ^ 2 * X₀ ^ 2 - 9 * (((2 : ℤ) ^ (x + k + 1)) ^ 2) * Δ₀ ^ 2) := by
                ring
            _ = ((2 : ℤ) ^ (2 * x) * X₀ ^ 2 -
                  8 * ((2 : ℤ) ^ (2 * x) * (2 : ℤ) ^ (2 * (k + 1))) * Δ₀ ^ 2) *
                ((2 : ℤ) ^ (2 * x) * X₀ ^ 2 -
                  9 * ((2 : ℤ) ^ (2 * x) * (2 : ℤ) ^ (2 * (k + 1))) * Δ₀ ^ 2) := by
                rw [hp_x, hpow_d]
            _ = ((2 : ℤ) ^ (2 * x) * (2 : ℤ) ^ (2 * x)) *
                  ((X₀ ^ 2 - 8 * (2 : ℤ) ^ (2 * (k + 1)) * Δ₀ ^ 2) *
                    (X₀ ^ 2 - 9 * (2 : ℤ) ^ (2 * (k + 1)) * Δ₀ ^ 2)) := by ring
            _ = _ := by rw [h4x]
        rw [hlhs_fac] at hstar
        obtain ⟨hexp, hpart⟩ := prime_pow_mul_eq_inj Nat.prime_two (by omega) hrhs_ndvd hstar
        have hx1 : x = 1 := by omega
        subst hx1
        have hsub_d : 2 * (1 + k + 1) - 2 = 2 * (k + 1) := by omega
        set M : ℤ := (2 : ℤ) ^ (2 * (k + 1)) * Δ₀ ^ 2
        set A : ℤ := X₀ ^ 2 - 8 * M
        set B : ℤ := X₀ ^ 2 - 9 * M
        have hAB_sq : A * B = (a * u * X₀) ^ 2 := by
          dsimp only [A, B, M]
          linear_combination hpart
        have hX₀_ne : X₀ ≠ 0 := fun h0 => by simp [h0] at hX₀_odd
        have hΔ₀_ne : Δ₀ ≠ 0 := fun h0 => by simp [h0] at hΔ₀_odd
        have hauX_ne : a * u * X₀ ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' hu.ne') hX₀_ne
        have hA_ne : A ≠ 0 := fun h0 => by
          rw [h0, zero_mul] at hAB_sq; exact pow_ne_zero 2 hauX_ne hAB_sq.symm
        have hB_ne : B ≠ 0 := fun h0 => by
          rw [h0, mul_zero] at hAB_sq; exact pow_ne_zero 2 hauX_ne hAB_sq.symm
        obtain ⟨ε, m, n, hε, hm, hn, hA_eq, hB_eq⟩ := int_mul_eq_sq_gcd hA_ne hB_ne hAB_sq
        set g : ℤ := (Int.gcd A B : ℤ)
        have hg_pos : 0 < g := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left B hA_ne)
        have hg_dvd_M : g ∣ M := by
          convert dvd_sub (Int.gcd_dvd_left A B) (Int.gcd_dvd_right A B) using 1
          dsimp only [A, B]; ring
        have hg_dvd_X₀2 : g ∣ X₀ ^ 2 := by
          convert dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left A B) 9)
            (dvd_mul_of_dvd_right (Int.gcd_dvd_right A B) 8) using 1
          dsimp only [A, B]; ring
        have hg_odd : g % 2 = 1 := by
          obtain ⟨q, hq⟩ := hg_dvd_X₀2
          have hX2 := sq_mod2_eq (x := X₀)
          rcases (by omega : g % 2 = 0 ∨ g % 2 = 1) with hg0 | hg1
          · obtain ⟨r, hr⟩ : ∃ r, g = 2 * r := ⟨g / 2, (by omega)⟩
            rw [hr] at hq; ring_nf at hq; omega
          · exact hg1
        have hcop_g2 : IsCoprime g ((2 : ℤ) ^ (2 * (k + 1))) := by
          refine IsCoprime.pow_right (Int.isCoprime_iff_gcd_eq_one.mpr ?_)
          have hle2 : Int.gcd g 2 ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
          interval_cases hgcd : Int.gcd g 2
          · exact absurd (Nat.gcd_eq_zero_iff.mp hgcd).2 (by decide)
          · rfl
          · exfalso; have h2g : (2 : ℤ) ∣ g := by exact_mod_cast (hgcd ▸ Int.gcd_dvd_left g 2)
            omega
        have hg_dvd_Δ₀2 : g ∣ Δ₀ ^ 2 := hcop_g2.dvd_of_dvd_mul_left hg_dvd_M
        set h : ℤ := (Int.gcd X₀ Δ₀ : ℤ)
        have hh_pos : 0 < h := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left Δ₀ hX₀_ne)
        have hg_eq_h2 : g = h ^ 2 := by
          have hnat : (Int.gcd A B) = (Int.gcd X₀ Δ₀) ^ 2 := by
            apply Nat.dvd_antisymm
            · dsimp only [g] at hg_dvd_X₀2 hg_dvd_Δ₀2
              have hd1 : Int.gcd A B ∣ X₀.natAbs ^ 2 := by
                simpa only [Int.natAbs_pow, Int.natAbs_natCast] using
                  Int.natAbs_dvd_natAbs.mpr hg_dvd_X₀2
              have hd2 : Int.gcd A B ∣ Δ₀.natAbs ^ 2 := by
                simpa only [Int.natAbs_pow, Int.natAbs_natCast] using
                  Int.natAbs_dvd_natAbs.mpr hg_dvd_Δ₀2
              have hd12 : Nat.gcd A.natAbs B.natAbs ∣ Nat.gcd (X₀.natAbs ^ 2) (Δ₀.natAbs ^ 2) :=
                Nat.dvd_gcd hd1 hd2
              rwa [← nat_gcd_sq] at hd12
            · have hh2_X : h ^ 2 ∣ X₀ ^ 2 := pow_dvd_pow_of_dvd (Int.gcd_dvd_left X₀ Δ₀) 2
              have hh2_Δ : h ^ 2 ∣ Δ₀ ^ 2 := pow_dvd_pow_of_dvd (Int.gcd_dvd_right X₀ Δ₀) 2
              have hh2_A : h ^ 2 ∣ A := dvd_sub hh2_X (dvd_mul_of_dvd_right
                (dvd_mul_of_dvd_right hh2_Δ _) 8)
              have hh2_B : h ^ 2 ∣ B := dvd_sub hh2_X (dvd_mul_of_dvd_right
                (dvd_mul_of_dvd_right hh2_Δ _) 9)
              have hcast : ((Int.gcd X₀ Δ₀ : ℤ) ^ 2) ∣ (Int.gcd A B : ℤ) :=
                Int.dvd_coe_gcd hh2_A hh2_B
              exact_mod_cast hcast
          dsimp only [g, h]; exact_mod_cast hnat
        have hh_odd : h % 2 = 1 := by
          rw [hg_eq_h2] at hg_odd
          have := sq_mod2_eq (x := h); omega
        have hh8 := odd_sq_mod8 hh_odd
        have hA_mod8 : A % 8 = 1 := by
          have hX8 := odd_sq_mod8 hX₀_odd; dsimp only [A]; omega
        have hε1 : ε = 1 := by
          rcases hε with hε_pos | hε_neg
          · exact hε_pos
          · exfalso
            rw [hA_eq, hε_neg, hg_eq_h2] at hA_mod8
            obtain ⟨kh, hkh⟩ : ∃ kh, h ^ 2 = 8 * kh + 1 := ⟨h ^ 2 / 8, (by omega)⟩
            rcases sq_mod8_cases m with hm8 | hm8 | hm8 <;>
              { obtain ⟨km, hkm⟩ : ∃ km, m ^ 2 = 8 * km + m ^ 2 % 8 := ⟨m ^ 2 / 8, (by omega)⟩
                rw [hkh, hkm] at hA_mod8; ring_nf at hA_mod8; omega }
        rw [hε1, one_mul, hg_eq_h2] at hA_eq hB_eq
        have hm_odd : m % 2 = 1 := by
          rw [hA_eq] at hA_mod8
          have := sq_mod2_eq (x := m)
          rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with hm0 | hm1
          · obtain ⟨km, rfl⟩ : ∃ km, m = 2 * km := ⟨m / 2, (by omega)⟩; ring_nf at hA_mod8; omega
          · exact hm1
        have hB_odd : B % 2 = 1 := by
          obtain ⟨r, hr⟩ := h2k_even
          have hX2 := sq_mod2_eq (x := X₀); dsimp only [B, M]; rw [hr]; ring_nf; omega
        have hn_odd : n % 2 = 1 := by
          rw [hB_eq] at hB_odd
          rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hn0 | hn1
          · obtain ⟨kn, rfl⟩ : ∃ kn, n = 2 * kn := ⟨n / 2, (by omega)⟩; ring_nf at hB_odd; omega
          · exact hn1
        have hB_mod8 : B % 8 = 1 := by
          rw [hB_eq]
          have hn8 := odd_sq_mod8 hn_odd
          obtain ⟨kh, hkh⟩ : ∃ kh, h ^ 2 = 8 * kh + 1 := ⟨h ^ 2 / 8, (by omega)⟩
          obtain ⟨kn, hkn⟩ : ∃ kn, n ^ 2 = 8 * kn + 1 := ⟨n ^ 2 / 8, (by omega)⟩
          rw [hkh, hkn]; ring_nf; omega
        have hk_pos : 1 ≤ k := by
          rcases eq_or_ne k 0 with rfl | hk0
          · exfalso
            have hX8 := odd_sq_mod8 hX₀_odd; have hΔ8 := odd_sq_mod8 hΔ₀_odd
            dsimp only [B, M] at hB_mod8; norm_num at hB_mod8; omega
          · omega
        have hd3 : 3 ≤ 1 + k + 1 := by omega
        obtain ⟨Δ₁, hΔ₁⟩ := Int.gcd_dvd_right X₀ Δ₀
        obtain ⟨X₁, hX₁⟩ := Int.gcd_dvd_left X₀ Δ₀
        have hΔ₁_ne : Δ₁ ≠ 0 := fun h0 => by simp [h0, hΔ₀_ne] at hΔ₁
        have hcop_mn : IsCoprime m n := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          have hgcd1 : Int.gcd A B = (Int.gcd X₀ Δ₀) ^ 2 := by
            have : (Int.gcd A B : ℤ) = (Int.gcd X₀ Δ₀ : ℤ) ^ 2 := by
              dsimp only [g, h] at hg_eq_h2; exact_mod_cast hg_eq_h2
            exact_mod_cast this
          have hgcd_eq : Int.gcd (h ^ 2 * m ^ 2) (h ^ 2 * n ^ 2) = Int.gcd A B := by
            rw [← hA_eq, ← hB_eq]
          rw [Int.gcd_mul_left, Int.natAbs_pow, Int.natAbs_natCast, hgcd1] at hgcd_eq
          have hmn2 : Int.gcd (m ^ 2) (n ^ 2) = 1 :=
            Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (Int.gcd_pos_of_ne_zero_left Δ₀ hX₀_ne))
              (hgcd_eq.trans (mul_one _).symm)
          have hmn_nat : Nat.Coprime (m.natAbs ^ 2) (n.natAbs ^ 2) := by
            rwa [Nat.coprime_iff_gcd_eq_one, ← Int.natAbs_pow, ← Int.natAbs_pow]
          exact Nat.coprime_iff_gcd_eq_one.mp
            ((Nat.coprime_pow_left_iff (by decide) _ _).mp
              ((Nat.coprime_pow_right_iff (by decide) _ _).mp hmn_nat))
        have hmn_sub : m ^ 2 - n ^ 2 = (2 : ℤ) ^ (2 * (1 + k + 1) - 2) * Δ₁ ^ 2 := by
          rw [hsub_d]
          have : h ^ 2 * (m ^ 2 - n ^ 2) = h ^ 2 * ((2 : ℤ) ^ (2 * (k + 1)) * Δ₁ ^ 2) := by
            calc h ^ 2 * (m ^ 2 - n ^ 2) = A - B := by rw [hA_eq, hB_eq]; ring
              _ = M := by dsimp only [A, B]; ring
              _ = (2 : ℤ) ^ (2 * (k + 1)) * (h * Δ₁) ^ 2 := by dsimp only [M]; rw [← hΔ₁]
              _ = h ^ 2 * ((2 : ℤ) ^ (2 * (k + 1)) * Δ₁ ^ 2) := by ring
          exact mul_left_cancel₀ (pow_ne_zero 2 hh_pos.ne') this
        have h9m_8n : 9 * m ^ 2 - 8 * n ^ 2 = X₁ ^ 2 := by
          have : h ^ 2 * (9 * m ^ 2 - 8 * n ^ 2) = h ^ 2 * X₁ ^ 2 := by
            calc h ^ 2 * (9 * m ^ 2 - 8 * n ^ 2) = 9 * A - 8 * B := by rw [hA_eq, hB_eq]; ring
              _ = X₀ ^ 2 := by dsimp only [A, B]; ring
              _ = (h * X₁) ^ 2 := by rw [← hX₁]
              _ = h ^ 2 * X₁ ^ 2 := by ring
          exact mul_left_cancel₀ (pow_ne_zero 2 hh_pos.ne') this
        set k₀ : ℤ := (X₁.natAbs : ℤ)
        have hk₀_pos : 0 < k₀ := Nat.cast_pos.mpr (Int.natAbs_pos.mpr
          (fun h0 => by simp [h0, hX₀_ne] at hX₁))
        have hk₀_sq : (3 * m) ^ 2 = k₀ ^ 2 + 8 * n ^ 2 := by
          have hk02 : k₀ ^ 2 = X₁ ^ 2 := Int.natAbs_sq X₁
          linarith only [h9m_8n, hk02]
        have hk₀_odd : k₀ % 2 = 1 := by
          have hk02 := sq_mod2_eq (x := k₀); have hm2 := sq_mod2_eq (x := m)
          have hsq : k₀ ^ 2 = 9 * m ^ 2 - 8 * n ^ 2 := by linear_combination -hk₀_sq
          omega
        set D : ℤ := (Int.gcd k₀ n : ℤ)
        have hD_pos : 0 < D := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left n hk₀_pos.ne')
        have hD_dvd_3m : D ∣ 3 * m := by
          have hD2 : D ^ 2 ∣ (3 * m) ^ 2 := by
            rw [hk₀_sq]
            exact dvd_add (pow_dvd_pow_of_dvd (Int.gcd_dvd_left k₀ n) 2)
              (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Int.gcd_dvd_right k₀ n) 2) 8)
          exact (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hD2
        have hD_dvd_3 : D ∣ 3 :=
          (hcop_mn.symm.of_isCoprime_of_dvd_left (Int.gcd_dvd_right k₀ n)).dvd_of_dvd_mul_right
            hD_dvd_3m
        have hD_cases : D = 1 ∨ D = 3 := by
          have hle3 : D ≤ 3 := Int.le_of_dvd (by decide) hD_dvd_3
          interval_cases hD_val : D
          · exact Or.inl rfl
          · exfalso; omega
          · exact Or.inr rfl
        rcases hD_cases with hD1 | hD3
        · have hcop_k₀n : IsCoprime k₀ n := Int.isCoprime_iff_gcd_eq_one.mpr (by omega)
          obtain ⟨s, t, hs, ht, hs_odd, ht_odd, hcop_st, h3m_eq, hn_eq⟩ :=
            ternary_sq_eq_k2_add_eight_n2_param (by positivity) hk₀_pos hn
              (by omega) hk₀_odd hn_odd hcop_k₀n hk₀_sq
          have hfac : (s - t) * (s + t) * (s - 2 * t) * (s + 2 * t) =
              9 * (2 : ℤ) ^ (2 * (1 + k + 1) - 2) * Δ₁ ^ 2 := by
            have : (s - t) * (s + t) * (s - 2 * t) * (s + 2 * t) =
                (3 * m) ^ 2 - 9 * n ^ 2 := by rw [h3m_eq, hn_eq]; ring
            rw [this]; linear_combination 9 * hmn_sub
          exact no_st_odd_even_factor hd3 (Or.inr rfl) hs_odd ht_odd hcop_st hΔ₁_ne hfac
        · obtain ⟨k₁, hk₁⟩ : ∃ k₁, k₀ = 3 * k₁ :=
            (show (3 : ℤ) ∣ k₀ from hD3 ▸ Int.gcd_dvd_left k₀ n)
          obtain ⟨n₁, hn₁⟩ : ∃ n₁, n = 3 * n₁ :=
            (show (3 : ℤ) ∣ n from hD3 ▸ Int.gcd_dvd_right k₀ n)
          have hk₁_pos : 0 < k₁ := by linarith only [hk₁, hk₀_pos]
          have hn₁_pos : 0 < n₁ := by linarith only [hn₁, hn]
          have hcop_k₁n₁ : IsCoprime k₁ n₁ := by
            rw [Int.isCoprime_iff_gcd_eq_one]
            have hgcd_eq : Int.gcd (3 * k₁) (3 * n₁) = Int.gcd k₀ n := by rw [← hk₁, ← hn₁]
            rw [Int.gcd_mul_left, show (3 : ℤ).natAbs = 3 by decide] at hgcd_eq
            have : Int.gcd k₀ n = 3 := by dsimp only [D] at hD3; exact_mod_cast hD3
            omega
          have hm_sq : m ^ 2 = k₁ ^ 2 + 8 * n₁ ^ 2 := by
            have : 9 * m ^ 2 = 9 * (k₁ ^ 2 + 8 * n₁ ^ 2) := by
              rw [hk₁, hn₁] at hk₀_sq; linear_combination hk₀_sq
            linarith only [this]
          obtain ⟨s, t, hs, ht, hs_odd, ht_odd, hcop_st, hm_eq, hn₁_eq⟩ :=
            ternary_sq_eq_k2_add_eight_n2_param hm hk₁_pos hn₁_pos
              hm_odd (by omega) (by omega) hcop_k₁n₁ hm_sq
          have hn_eq : n = 3 * s * t := by rw [hn₁, hn₁_eq]; ring
          have hfac : (s - t) * (s + t) * (s - 2 * t) * (s + 2 * t) =
              1 * (2 : ℤ) ^ (2 * (1 + k + 1) - 2) * Δ₁ ^ 2 := by
            have : (s - t) * (s + t) * (s - 2 * t) * (s + 2 * t) =
                m ^ 2 - n ^ 2 := by rw [hm_eq, hn_eq]; ring
            rw [this, one_mul]; exact hmn_sub
          exact no_st_odd_even_factor hd3 (Or.inl rfl) hs_odd ht_odd hcop_st hΔ₁_ne hfac

/-- **Key Lemma (`lem:gcd`, even-prime case $p = 2$)**: If $a, u > 0$ are coprime integers and
$X \in \mathbb{Z}$ satisfies $(\star)$, then $2$ cannot divide both $X$ and
$\Delta = u^2 - a^2$. -/
theorem starEquation_not_two_dvd_gcd_delta {a u X : ℤ} (ha : 0 < a) (hu : 0 < u) (hne : a ≠ u)
    (hcop : Int.gcd a u = 1) (hstar : starEquation a u X)
    (h2X : (2 : ℤ) ∣ X) (h2Δ : (2 : ℤ) ∣ cuboidDelta a u) : False :=
  no_two_dvd_X_delta ha hu hne hcop hstar h2X h2Δ

end Papers.arxiv_2510_07643

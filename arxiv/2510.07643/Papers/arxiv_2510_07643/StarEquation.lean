module

public import Papers.arxiv_2510_07643.Defs
public import Papers.arxiv_2510_07643.ArithmeticHelpers
public import Papers.arxiv_2510_07643.StarEquationGcd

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
# Unconditional Insolubility of the Diophantine Equation $(\star)$

This module formalizes Section 4 of Valery Asiryan,
*On the Irreducibility of the Cuboid Polynomial $P_{a,u}(t)$* (`arXiv:2510.07643v2`), proving
unconditionally that for distinct coprime positive integers $a, u$, the Diophantine equation
$$(\star)\quad (X^2 - 8\Delta^2)(X^2 - 9\Delta^2) = 4 a^2 u^2 X^2, \qquad \Delta = u^2 - a^2,$$
has no integer solutions $X \in \mathbb{Z}$, and records concrete witness theorems for
intermediate valuation steps in Key Lemma `lem:gcd`.

## Main declarations

* `starEquation_edge_x1_not_sol`: Lemma (`lem:edge-x1-r2k`) ruling out the edge case
  $\nu_3(X) = 1$.
* `starEquation_no_solution_of_three_dvd_au`: Branch I ($3 \mid au$) has no solutions.
* `starEquation_no_solution_of_not_three_dvd_au`: Branch II ($3 \nmid au$) has no solutions.
* `not_starEquation`: combined theorem that $\neg\,\text{starEquation } a\, u\, X$ for all $X$.
* `lem_gcd_odd_eq_valuation_counterexample`, `lem_gcd_p2_eq_valuation_counterexample`,
  `lem_gcd_p2_st_gcd3_counterexample`: concrete witness theorems for intermediate valuation
  steps in Key Lemma `lem:gcd` (`cuboid_conjecture_1.tex:379`, `628–631`, `741–778`).
-/

public section

namespace Papers.arxiv_2510_07643

/-! ### Section 4: Complete Case Split on $3 \mid au$ and Parity -/

/-- **Lemma (`lem:edge-x1-r2k`)**: When $3 \mid au$ and $\nu_3(X) = 1$ (i.e. $3 \mid X$ and
$9 \nmid X$), equation $(\star)$ has no integer solutions. -/
theorem starEquation_edge_x1_not_sol {a u X : ℤ} (ha : 0 < a) (hu : 0 < u) (hne : a ≠ u)
    (hcop : Int.gcd a u = 1) (h3X : (3 : ℤ) ∣ X) (h9X : ¬ ((9 : ℤ) ∣ X)) :
    ¬ starEquation a u X := by
  intro hstar
  set Δ := cuboidDelta a u
  have hΔ_ne : Δ ≠ 0 := cuboidDelta_ne_zero ha hu hne
  have hgcd : Int.gcd X Δ = 1 := starEquation_coprime_delta ha hu hne hcop hstar
  have hX_dvd_72 : X ∣ 72 := dvd_72_of_starEquation hgcd hstar
  by_cases hboth_odd : a % 2 = 1 ∧ u % 2 = 1
  · have h8Δ : (8 : ℤ) ∣ Δ := eight_dvd_delta_of_odd_a_u hboth_odd.1 hboth_odd.2
    have h2Δ : (2 : ℤ) ∣ Δ := dvd_trans (by decide) h8Δ
    have hX_not2 : ¬ ((2 : ℤ) ∣ X) := starEquation_not_two_dvd ha hu hne hcop hstar h2Δ
    have hX_odd : X % 2 = 1 := by omega
    have hX2 := sq_mod2_eq (x := X)
    obtain ⟨kΔ, hkΔ⟩ := h2Δ
    rw [starEquation_iff] at hstar
    have hlhs_odd : ((X ^ 2 - 8 * Δ ^ 2) * (X ^ 2 - 9 * Δ ^ 2)) % 2 = 1 := by
      obtain ⟨kX, hkX⟩ : ∃ kX, X ^ 2 = 2 * kX + 1 := ⟨X ^ 2 / 2, by omega⟩
      rw [hkX, hkΔ]; ring_nf; omega
    rw [hstar] at hlhs_odd
    have h0 : (4 * a ^ 2 * u ^ 2 * X ^ 2) % 2 = 0 := by
      rw [show 4 * a ^ 2 * u ^ 2 * X ^ 2 = 2 * (2 * a ^ 2 * u ^ 2 * X ^ 2) by ring]; omega
    omega
  · have hpar : a % 2 ≠ u % 2 := by
      intro hsame
      have hnot_even : ¬ (a % 2 = 0 ∧ u % 2 = 0) := by
        rintro ⟨ha0, hu0⟩
        have h2g : (2 : ℤ) ∣ (Int.gcd a u : ℤ) :=
          Int.dvd_coe_gcd ⟨a / 2, (by omega)⟩ ⟨u / 2, (by omega)⟩
        rw [hcop] at h2g; omega
      omega
    have hX_odd : X % 2 = 1 := by
      rcases (by omega : X % 2 = 0 ∨ X % 2 = 1) with hX0 | hX1
      · exact absurd hstar (no_starEquation_of_odd_delta_even_X hpar ⟨X / 2, by omega⟩)
      · exact hX1
    have hX_nat_dvd : X.natAbs ∣ 72 := Int.natAbs_dvd_natAbs.mpr hX_dvd_72
    have hX_nat_odd : X.natAbs % 2 = 1 := by omega
    have h3_nat : 3 ∣ X.natAbs := Int.ofNat_dvd_left.mp h3X
    have h9_nat : ¬ (9 ∣ X.natAbs) := fun h9 => h9X (Int.ofNat_dvd_left.mpr h9)
    have hX_dvd9 : X.natAbs ∣ 9 := by
      have hcop8 : Nat.Coprime X.natAbs 8 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.pow_right 3
      exact hcop8.dvd_of_dvd_mul_left (by simpa [mul_comm] using hX_nat_dvd)
    have hX_abs3 : X.natAbs = 3 := by
      have hle : X.natAbs ≤ 9 := Nat.le_of_dvd (by decide) hX_dvd9
      interval_cases hn : X.natAbs <;>
        first
        | exact absurd hX_dvd9 (by decide)
        | exact absurd h3_nat (by decide)
        | exact absurd h9_nat (by decide)
        | rfl
    have hX_sq9 : X ^ 2 = 9 := by
      have := Int.natAbs_sq X; rw [hX_abs3] at this; exact this.symm
    rw [starEquation_iff, hX_sq9] at hstar
    have hfac9 : (1 - Δ ^ 2) * (9 - 8 * Δ ^ 2) = (2 * a * u) ^ 2 := by
      have : 9 * ((1 - Δ ^ 2) * (9 - 8 * Δ ^ 2)) = 9 * (2 * a * u) ^ 2 := by
        linear_combination hstar
      linarith only [this]
    have hΔ_sq_gt1 : 1 < Δ ^ 2 := by
      rcases (by omega : Δ ≤ -2 ∨ Δ = -1 ∨ Δ = 0 ∨ Δ = 1 ∨ 2 ≤ Δ) with h | h | h | h | h
      · nlinarith only [h]
      · exfalso; rw [h] at hfac9; norm_num at hfac9
        have : 0 < (2 * a * u) ^ 2 := by positivity
        linarith only [hfac9, this]
      · exact absurd h hΔ_ne
      · exfalso; rw [h] at hfac9; norm_num at hfac9
        have : 0 < (2 * a * u) ^ 2 := by positivity
        linarith only [hfac9, this]
      · nlinarith only [h]
    have hZ_neg : 1 - Δ ^ 2 < 0 := by linarith only [hΔ_sq_gt1]
    have hW_neg : 9 - 8 * Δ ^ 2 < 0 := by linarith only [hΔ_sq_gt1]
    have hcop_ZW : IsCoprime (1 - Δ ^ 2) (9 - 8 * Δ ^ 2) :=
      ⟨-8, 1, by ring⟩
    obtain ⟨ε, s, t, hε, hs, _, hZ_eq, _⟩ :=
      int_coprime_mul_eq_sq hZ_neg.ne hW_neg.ne hcop_ZW hfac9
    have hε_neg : ε = -1 := by
      rcases hε with rfl | rfl
      · exfalso; nlinarith only [hZ_eq, hZ_neg, hs]
      · rfl
    subst hε_neg
    have hdiff1 : (Δ - s) * (Δ + s) = 1 := by linear_combination -hZ_eq
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdiff1 with h1 | h1 <;> { rw [h1] at hdiff1; omega }

/-- **Branch I ($3 \mid au$)**: If $a, u > 0$ are distinct coprime integers with $3 \mid au$,
then $(\star)$ has no integer solutions $X$. -/
theorem starEquation_no_solution_of_three_dvd_au {a u X : ℤ} (ha : 0 < a) (hu : 0 < u)
    (hne : a ≠ u) (hcop : Int.gcd a u = 1) (h3au : (3 : ℤ) ∣ a * u) :
    ¬ starEquation a u X := by
  intro hstar
  set Δ := cuboidDelta a u
  have h3Z : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  have hΔ_not3 : ¬ ((3 : ℤ) ∣ Δ) := by
    intro h3Δ
    rcases h3Z.dvd_mul.mp h3au with h3a | h3u
    · have h3u2 : (3 : ℤ) ∣ u ^ 2 := by
        have : (3 : ℤ) ∣ Δ + a ^ 2 := dvd_add h3Δ (dvd_pow h3a (by decide))
        simpa [Δ, cuboidDelta_apply] using this
      have h3u := h3Z.dvd_of_dvd_pow h3u2
      have h3g : (3 : ℤ) ∣ (Int.gcd a u : ℤ) := Int.dvd_coe_gcd h3a h3u
      rw [hcop] at h3g; omega
    · have h3a2 : (3 : ℤ) ∣ a ^ 2 := by
        have : (3 : ℤ) ∣ u ^ 2 - Δ := dvd_sub (dvd_pow h3u (by decide)) h3Δ
        simpa [Δ, cuboidDelta_apply] using this
      have h3a := h3Z.dvd_of_dvd_pow h3a2
      have h3g : (3 : ℤ) ∣ (Int.gcd a u : ℤ) := Int.dvd_coe_gcd h3a h3u
      rw [hcop] at h3g; omega
  have hΔ3 : Δ ^ 2 % 3 = 1 :=
    (sq_mod3_cases Δ).resolve_left (fun ⟨h0, _⟩ => hΔ_not3 (Int.dvd_of_emod_eq_zero h0)) |>.2
  obtain ⟨q, hq⟩ := h3au
  by_cases h3X : (3 : ℤ) ∣ X
  · by_cases h9X : (9 : ℤ) ∣ X
    · obtain ⟨X₂, rfl⟩ := h9X
      rw [starEquation_iff] at hstar
      have h27_rhs : (27 : ℤ) ∣ 4 * a ^ 2 * u ^ 2 * (9 * X₂) ^ 2 :=
        ⟨108 * q ^ 2 * X₂ ^ 2, by
          calc 4 * a ^ 2 * u ^ 2 * (9 * X₂) ^ 2 = 324 * (a * u) ^ 2 * X₂ ^ 2 := by ring
            _ = 324 * (3 * q) ^ 2 * X₂ ^ 2 := by rw [hq]
            _ = 27 * (108 * q ^ 2 * X₂ ^ 2) := by ring⟩
      have h27_lhs : (27 : ℤ) ∣ 9 * ((81 * X₂ ^ 2 - 8 * Δ ^ 2) * (9 * X₂ ^ 2 - Δ ^ 2)) := by
        convert hstar ▸ h27_rhs using 1; ring
      obtain ⟨w, hw⟩ := h27_lhs
      have h3_dvd : (3 : ℤ) ∣ (81 * X₂ ^ 2 - 8 * Δ ^ 2) * (9 * X₂ ^ 2 - Δ ^ 2) :=
        ⟨w, by linarith only [hw]⟩
      obtain ⟨kΔ, hkΔ⟩ : ∃ kΔ, Δ ^ 2 = 3 * kΔ + 1 := ⟨Δ ^ 2 / 3, (by omega)⟩
      rw [hkΔ] at h3_dvd; ring_nf at h3_dvd; omega
    · exact starEquation_edge_x1_not_sol ha hu hne hcop h3X h9X hstar
  · have hX3 : X ^ 2 % 3 = 1 :=
      (sq_mod3_cases X).resolve_left (fun ⟨h0, _⟩ => h3X (Int.dvd_of_emod_eq_zero h0)) |>.2
    rw [starEquation_iff] at hstar
    have h3_rhs : (3 : ℤ) ∣ 4 * a ^ 2 * u ^ 2 * X ^ 2 :=
      ⟨12 * q ^ 2 * X ^ 2, by
        calc 4 * a ^ 2 * u ^ 2 * X ^ 2 = 4 * (a * u) ^ 2 * X ^ 2 := by ring
          _ = 4 * (3 * q) ^ 2 * X ^ 2 := by rw [hq]
          _ = 3 * (12 * q ^ 2 * X ^ 2) := by ring⟩
    have h3_lhs : (3 : ℤ) ∣ (X ^ 2 - 8 * Δ ^ 2) * (X ^ 2 - 9 * Δ ^ 2) := hstar ▸ h3_rhs
    obtain ⟨kX, hkX⟩ : ∃ kX, X ^ 2 = 3 * kX + 1 := ⟨X ^ 2 / 3, (by omega)⟩
    obtain ⟨kΔ, hkΔ⟩ : ∃ kΔ, Δ ^ 2 = 3 * kΔ + 1 := ⟨Δ ^ 2 / 3, (by omega)⟩
    rw [hkX, hkΔ] at h3_lhs; ring_nf at h3_lhs; omega

/-- **Branch II ($3 \nmid au$)**: If $a, u > 0$ are distinct coprime integers with $3 \nmid au$,
then $(\star)$ has no integer solutions $X$. -/
theorem starEquation_no_solution_of_not_three_dvd_au {a u X : ℤ} (ha : 0 < a) (hu : 0 < u)
    (hne : a ≠ u) (hcop : Int.gcd a u = 1) (h3au : ¬ ((3 : ℤ) ∣ a * u)) :
    ¬ starEquation a u X := by
  intro hstar
  set Δ := cuboidDelta a u
  have hΔ_ne : Δ ≠ 0 := cuboidDelta_ne_zero ha hu hne
  have ha_not3 : ¬ ((3 : ℤ) ∣ a) := fun h3a => h3au (dvd_mul_of_dvd_left h3a u)
  have hu_not3 : ¬ ((3 : ℤ) ∣ u) := fun h3u => h3au (dvd_mul_of_dvd_right h3u a)
  have ha3 : a ^ 2 % 3 = 1 :=
    (sq_mod3_cases a).resolve_left (fun ⟨h0, _⟩ => ha_not3 (Int.dvd_of_emod_eq_zero h0)) |>.2
  have hu3 : u ^ 2 % 3 = 1 :=
    (sq_mod3_cases u).resolve_left (fun ⟨h0, _⟩ => hu_not3 (Int.dvd_of_emod_eq_zero h0)) |>.2
  have h3Δ : (3 : ℤ) ∣ Δ := by dsimp only [Δ]; rw [cuboidDelta_apply]; omega
  have hgcd : Int.gcd X Δ = 1 := starEquation_coprime_delta ha hu hne hcop hstar
  have hX_not3 : ¬ ((3 : ℤ) ∣ X) := starEquation_not_three_dvd ha hu hne hcop hstar h3Δ
  have hX_dvd_72 : X ∣ 72 := dvd_72_of_starEquation hgcd hstar
  by_cases hboth_odd : a % 2 = 1 ∧ u % 2 = 1
  · have h8Δ : (8 : ℤ) ∣ Δ := eight_dvd_delta_of_odd_a_u hboth_odd.1 hboth_odd.2
    have h2Δ : (2 : ℤ) ∣ Δ := dvd_trans (by decide) h8Δ
    have hX_not2 : ¬ ((2 : ℤ) ∣ X) := starEquation_not_two_dvd ha hu hne hcop hstar h2Δ
    have hX_odd : X % 2 = 1 := by omega
    obtain ⟨kΔ, hkΔ⟩ := h8Δ
    have ha8 := odd_sq_mod8 hboth_odd.1; have hu8 := odd_sq_mod8 hboth_odd.2
    have hX8 := odd_sq_mod8 hX_odd
    obtain ⟨ka, hka⟩ : ∃ ka, a ^ 2 = 8 * ka + 1 := ⟨a ^ 2 / 8, by omega⟩
    obtain ⟨ku, hku⟩ : ∃ ku, u ^ 2 = 8 * ku + 1 := ⟨u ^ 2 / 8, by omega⟩
    obtain ⟨kX, hkX⟩ : ∃ kX, X ^ 2 = 8 * kX + 1 := ⟨X ^ 2 / 8, by omega⟩
    rw [starEquation_iff] at hstar
    have hlhs16 : ((X ^ 2 - 8 * Δ ^ 2) * (X ^ 2 - 9 * Δ ^ 2)) % 16 = 1 := by
      rcases odd_sq_mod16_cases hX_odd with h16 | h16 <;>
        { obtain ⟨q16, hq16⟩ : ∃ q16, X ^ 2 = 16 * q16 + X ^ 2 % 16 := ⟨X ^ 2 / 16, by omega⟩
          rw [hq16, hkΔ, h16]; ring_nf; omega }
    have hrhs16 : (4 * a ^ 2 * u ^ 2 * X ^ 2) % 16 = 4 := by
      rw [hka, hku, hkX]; ring_nf; omega
    rw [hstar, hrhs16] at hlhs16
    omega
  · have hpar : a % 2 ≠ u % 2 := by
      intro hsame
      have hnot_even : ¬ (a % 2 = 0 ∧ u % 2 = 0) := by
        rintro ⟨ha0, hu0⟩
        have h2g : (2 : ℤ) ∣ (Int.gcd a u : ℤ) :=
          Int.dvd_coe_gcd ⟨a / 2, (by omega)⟩ ⟨u / 2, (by omega)⟩
        rw [hcop] at h2g; omega
      omega
    have hX_odd : X % 2 = 1 := by
      rcases (by omega : X % 2 = 0 ∨ X % 2 = 1) with hX0 | hX1
      · exact absurd hstar (no_starEquation_of_odd_delta_even_X hpar ⟨X / 2, by omega⟩)
      · exact hX1
    have hX_nat_dvd : X.natAbs ∣ 72 := Int.natAbs_dvd_natAbs.mpr hX_dvd_72
    have hX_nat_odd : X.natAbs % 2 = 1 := by omega
    have h3_nat : ¬ (3 ∣ X.natAbs) := fun h3 => hX_not3 (Int.ofNat_dvd_left.mpr h3)
    have hX_dvd9 : X.natAbs ∣ 9 := by
      have hcop8 : Nat.Coprime X.natAbs 8 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.pow_right 3
      exact hcop8.dvd_of_dvd_mul_left (by simpa [mul_comm] using hX_nat_dvd)
    have hX_abs1 : X.natAbs = 1 := by
      have hle : X.natAbs ≤ 9 := Nat.le_of_dvd (by decide) hX_dvd9
      interval_cases hn : X.natAbs <;>
        first
        | exact absurd hX_dvd9 (by decide)
        | exact absurd h3_nat (by decide)
        | rfl
    have hX_sq1 : X ^ 2 = 1 := by
      have := Int.natAbs_sq X; rw [hX_abs1] at this; exact this.symm
    rw [starEquation_iff, hX_sq1] at hstar
    have hfac1 : (1 - 8 * Δ ^ 2) * (1 - 9 * Δ ^ 2) = (2 * a * u) ^ 2 := by
      linear_combination hstar
    have hΔ_sq_pos : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ_ne
    have hZ_neg : 1 - 8 * Δ ^ 2 < 0 := by linarith only [hΔ_sq_pos]
    have hW_neg : 1 - 9 * Δ ^ 2 < 0 := by linarith only [hΔ_sq_pos]
    have hcop_ZW : IsCoprime (1 - 8 * Δ ^ 2) (1 - 9 * Δ ^ 2) :=
      ⟨9, -8, by ring⟩
    obtain ⟨ε, m, n, hε, _, hn, _, hW_eq⟩ :=
      int_coprime_mul_eq_sq hZ_neg.ne hW_neg.ne hcop_ZW hfac1
    have hε_neg : ε = -1 := by
      rcases hε with rfl | rfl
      · exfalso; nlinarith only [hW_eq, hW_neg, hn]
      · rfl
    subst hε_neg
    have hdiff1 : (3 * Δ - n) * (3 * Δ + n) = 1 := by linear_combination -hW_eq
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdiff1 with h1 | h1 <;> { rw [h1] at hdiff1; omega }

/-- **Combined Unconditional Insolubility of $(\star)$**: For any distinct coprime positive
integers $a, u$ and any integer $X$, the Diophantine equation $(\star)$ has no solution. -/
theorem not_starEquation {a u : ℤ} (ha : 0 < a) (hu : 0 < u) (hne : a ≠ u)
    (hcop : Int.gcd a u = 1) (X : ℤ) : ¬ starEquation a u X := by
  by_cases h3 : (3 : ℤ) ∣ a * u
  · exact starEquation_no_solution_of_three_dvd_au ha hu hne hcop h3
  · exact starEquation_no_solution_of_not_three_dvd_au ha hu hne hcop h3

/-! ### Witness Theorems for Intermediate Valuation Steps in Key Lemma `lem:gcd` -/

/-- **Valuation witness (`lem:gcd`, odd prime $p \ge 3$ with $d = x$,
`cuboid_conjecture_1.tex:379`)**:
At $p = 5$, $X_0 = \Delta_0 = 1$, $x = d = 1$ ($X = \Delta = 5$), neither
$X_0^2 - 8\Delta_0^2 = -7$ nor $X_0^2 - 9\Delta_0^2 = -8$ is divisible by $5$, so
$\nu_5(\mathrm{LHS}) = 4x = 4$ rather than $\ge 4x + 1 = 5$. -/
theorem lem_gcd_odd_eq_valuation_counterexample :
    let X₀ : ℤ := 1
    let Δ₀ : ℤ := 1
    let x : ℕ := 1
    let X : ℤ := 5 * 1
    let Δ : ℤ := 5 * 1
    ¬ ((5 : ℤ) ∣ X₀ ^ 2 - 8 * Δ₀ ^ 2) ∧ ¬ ((5 : ℤ) ∣ X₀ ^ 2 - 9 * Δ₀ ^ 2) ∧
      ¬ ((5 : ℤ) ^ (4 * x + 1) ∣ (X ^ 2 - 8 * Δ ^ 2) * (X ^ 2 - 9 * Δ ^ 2)) := by
  dsimp only
  norm_num

/-- **Valuation witness (`lem:gcd`, prime $p = 2$ with $2x = 2d$,
`cuboid_conjecture_1.tex:628–631`)**:
At $X_0 = 5$, $\Delta_0 = 1$, $d = 1$ ($X = 2^d X_0 = 10$, $\Delta = 2^d \Delta_0 = 2$),
$\mathrm{LHS} = (X^2 - 8\Delta^2)(X^2 - 9\Delta^2) = 2^{4d+4} \cdot 17$, so $\nu_2(\mathrm{LHS}) =
4d + 4 = 8$ is even even though $\nu_2(\mathrm{LHS}) \ge 4d + 3$. -/
theorem lem_gcd_p2_eq_valuation_counterexample :
    let X₀ : ℤ := 5
    let Δ₀ : ℤ := 1
    let d : ℕ := 1
    let X : ℤ := 2 ^ d * X₀
    let Δ : ℤ := 2 ^ d * Δ₀
    (X ^ 2 - 8 * Δ ^ 2) * (X ^ 2 - 9 * Δ ^ 2) = 2 ^ (4 * d + 4) * 17 ∧
      (4 * d + 4) % 2 = 0 := by
  dsimp only
  norm_num

/-- **Valuation witness (`lem:gcd`, prime $p = 2$, Case (A) $x < d$, Step 5,
`cuboid_conjecture_1.tex:741–778`)**:
For coprime odd $s = 143$ and $t = 73$, $\gcd((s - t)(s + t), (s - 2t)(s + 2t)) = 3$ (not $1$),
$(s - 2t)(s + 2t) = -3 \cdot 17^2$, and $8 \nmid 4t$ (so $\nu_2(4t) = 2$ alone does not rule
out the $\gcd = 3$ branch). -/
theorem lem_gcd_p2_st_gcd3_counterexample :
    let s : ℤ := 143
    let t : ℤ := 73
    s % 2 = 1 ∧ t % 2 = 1 ∧ Int.gcd s t = 1 ∧
      Int.gcd ((s - t) * (s + t)) ((s - 2 * t) * (s + 2 * t)) = 3 ∧
      (s - 2 * t) * (s + 2 * t) = -3 * 17 ^ 2 ∧ ¬ ((8 : ℤ) ∣ 4 * t) := by
  dsimp only
  decide

end Papers.arxiv_2510_07643

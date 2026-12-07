module

public import Papers.arxiv_2510_07643.ArithmeticHelpers
public import Papers.arxiv_2510_07643.Defs
public import Papers.arxiv_2510_07643.EllipticCurveE0

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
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
# Binary Quadratic Parametrization and $E_0$-Descent for the $p = 2$ Valuation Case

This module provides the ternary square parametrization $M^2 = k^2 + 8n^2$ and the $2$-adic
descent reduction to $E_0 : y^2 = x(x+1)(x+9)$ used in the $p = 2$ case of Key Lemma (`lem:gcd`)
in Section 3 of Valery Asiryan, *On the Irreducibility of the Cuboid Polynomial $P_{a,u}(t)$*
(`arXiv:2510.07643v2`), under standard Lean axioms.

## Main declarations

* `ternary_sq_eq_k2_add_eight_n2_param`: coprime odd positive solutions to $M^2 = k^2 + 8n^2$
  parametrize as $M = s^2 + 2t^2$ and $n = st$ with coprime odd positive $s, t$.
* `no_st_odd_even_factor`: impossibility of $(s - t)(s + t)(s - 2t)(s + 2t) = c \cdot 2^{2d - 2}
  \Delta_1^2$ for coprime odd $s, t$, $c \in \{1, 9\}$, $d \ge 3$, and $\Delta_1 \neq 0$, via
  reduction to a rational point on $E_0$ with square $x$-coordinate.
-/

public section

namespace Papers.arxiv_2510_07643

/-- Any coprime odd positive solution to $M^2 = k^2 + 8n^2$ parametrizes as $M = s^2 + 2t^2$ and
$n = st$ for coprime odd positive integers $s, t$. -/
theorem ternary_sq_eq_k2_add_eight_n2_param {M k n : ℤ} (hM : 0 < M) (hk : 0 < k) (hn : 0 < n)
    (hM_odd : M % 2 = 1) (hk_odd : k % 2 = 1) (hn_odd : n % 2 = 1) (hcop : IsCoprime k n)
    (heq : M ^ 2 = k ^ 2 + 8 * n ^ 2) :
    ∃ s t : ℤ, 0 < s ∧ 0 < t ∧ s % 2 = 1 ∧ t % 2 = 1 ∧ IsCoprime s t ∧
      M = s ^ 2 + 2 * t ^ 2 ∧ n = s * t := by
  set u : ℤ := (M - k) / 2; set v : ℤ := (M + k) / 2
  have h2u : 2 * u = M - k := by omega
  have h2v : 2 * v = M + k := by omega
  have huv_add : u + v = M := by linarith only [h2u, h2v]
  have hvu_sub : v - u = k := by linarith only [h2u, h2v]
  have huv_mul : u * v = 2 * n ^ 2 := by
    have : (2 * u) * (2 * v) = 4 * (2 * n ^ 2) := by rw [h2u, h2v]; linear_combination heq
    linarith only [this]
  have hv_pos : 0 < v := by linarith only [h2v, hM, hk]
  have hu_pos : 0 < u := by nlinarith only [huv_mul, hn, hv_pos]
  have huv_cop : IsCoprime u v := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    set g : ℤ := (Int.gcd u v : ℤ)
    have hg_pos : 0 < g := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left v hu_pos.ne')
    have hg_k : g ∣ k := hvu_sub ▸ dvd_sub (Int.gcd_dvd_right u v) (Int.gcd_dvd_left u v)
    have hg_odd : g % 2 = 1 := by
      obtain ⟨c, hc⟩ := hg_k
      rcases (by omega : g % 2 = 0 ∨ g % 2 = 1) with hg0 | hg1
      · obtain ⟨r, hr⟩ : ∃ r, g = 2 * r := ⟨g / 2, (by omega)⟩; rw [hr] at hc; ring_nf at hc; omega
      · exact hg1
    have hg_2n2 : g ∣ 2 * n ^ 2 := huv_mul ▸ dvd_mul_of_dvd_left (Int.gcd_dvd_left u v) v
    have hcop_g2 : IsCoprime g 2 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hle2 : Int.gcd g 2 ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
      interval_cases hgcd : Int.gcd g 2
      · exact absurd (Nat.gcd_eq_zero_iff.mp hgcd).2 (by decide)
      · rfl
      · exfalso; have h2g : (2 : ℤ) ∣ g := by
          exact_mod_cast (hgcd ▸ Int.gcd_dvd_left g 2)
        omega
    have hg_n2 : g ∣ n ^ 2 := hcop_g2.dvd_of_dvd_mul_left hg_2n2
    rcases Int.isUnit_iff.mp ((hcop.pow_right (n := 2)).isUnit_of_dvd' hg_k hg_n2) with h | h
    · dsimp only [g] at h; exact_mod_cast h
    · omega
  have h2_dvd_uv : ((2 : ℕ) : ℤ) ∣ u * v := ⟨n ^ 2, huv_mul⟩
  rcases (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_mul.mp h2_dvd_uv with h2u' | h2v'
  · obtain ⟨t₀, ht₀⟩ := h2u'; push_cast at ht₀
    have hcop' : IsCoprime t₀ v := by rw [ht₀] at huv_cop; exact huv_cop.of_mul_left_right
    have hmul' : t₀ * v = n ^ 2 := by
      have : 2 * (t₀ * v) = 2 * n ^ 2 := by rw [← mul_assoc, ← ht₀, huv_mul]
      linarith only [this]
    obtain ⟨ε, t, s, hε, ht, hs, ht₀_eq, hv_eq⟩ :=
      int_coprime_mul_eq_sq (by nlinarith only [ht₀, hu_pos]) hv_pos.ne' hcop' hmul'
    have hε1 : ε = 1 := by rcases hε with rfl | rfl <;> [rfl; nlinarith only [hv_eq, hv_pos, hs]]
    subst hε1; rw [one_mul] at ht₀_eq hv_eq
    have hst_n : s * t = n := by
      have hsq : (s * t) ^ 2 = n ^ 2 := by rw [mul_pow, ← hv_eq, ← ht₀_eq]; linarith only [hmul']
      nlinarith only [hsq, mul_pos hs ht, hn]
    have hst_odd : s % 2 = 1 ∧ t % 2 = 1 := by
      rw [← hst_n] at hn_odd
      obtain ⟨ks, hks⟩ : ∃ ks, s = 2 * ks + s % 2 := ⟨s / 2, (by omega)⟩
      obtain ⟨kt, hkt⟩ : ∃ kt, t = 2 * kt + t % 2 := ⟨t / 2, (by omega)⟩
      rcases (by omega : s % 2 = 0 ∨ s % 2 = 1) with hs0 | hs1 <;>
        rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with ht0 | ht1
      · rw [hks, hkt, hs0, ht0] at hn_odd; ring_nf at hn_odd; omega
      · rw [hks, hkt, hs0, ht1] at hn_odd; ring_nf at hn_odd; omega
      · rw [hks, hkt, hs1, ht0] at hn_odd; ring_nf at hn_odd; omega
      · exact ⟨hs1, ht1⟩
    have hcop_st : IsCoprime s t := by
      have h2 := huv_cop.of_isCoprime_of_dvd_left ⟨2 * t, by rw [ht₀, ht₀_eq]; ring⟩
        |>.of_isCoprime_of_dvd_right ⟨s, by rw [hv_eq]; ring⟩
      exact h2.symm
    exact ⟨s, t, hs, ht, hst_odd.1, hst_odd.2, hcop_st,
      by rw [← huv_add, ht₀, ht₀_eq, hv_eq]; ring, hst_n.symm⟩
  · obtain ⟨t₀, ht₀⟩ := h2v'; push_cast at ht₀
    have hcop' : IsCoprime u t₀ := by rw [ht₀] at huv_cop; exact huv_cop.of_mul_right_right
    have hmul' : u * t₀ = n ^ 2 := by
      have : 2 * (u * t₀) = 2 * n ^ 2 := by
        have h2 : u * (2 * t₀) = 2 * n ^ 2 := by rw [← ht₀, huv_mul]
        linarith only [h2]
      linarith only [this]
    obtain ⟨ε, s, t, hε, hs, ht, hu_eq, ht₀_eq⟩ :=
      int_coprime_mul_eq_sq hu_pos.ne' (by nlinarith only [ht₀, hv_pos]) hcop' hmul'
    have hε1 : ε = 1 := by rcases hε with rfl | rfl <;> [rfl; nlinarith only [hu_eq, hu_pos, hs]]
    subst hε1; rw [one_mul] at hu_eq ht₀_eq
    have hst_n : s * t = n := by
      have hsq : (s * t) ^ 2 = n ^ 2 := by rw [mul_pow, ← hu_eq, ← ht₀_eq]; exact hmul'
      nlinarith only [hsq, mul_pos hs ht, hn]
    have hst_odd : s % 2 = 1 ∧ t % 2 = 1 := by
      rw [← hst_n] at hn_odd
      obtain ⟨ks, hks⟩ : ∃ ks, s = 2 * ks + s % 2 := ⟨s / 2, (by omega)⟩
      obtain ⟨kt, hkt⟩ : ∃ kt, t = 2 * kt + t % 2 := ⟨t / 2, (by omega)⟩
      rcases (by omega : s % 2 = 0 ∨ s % 2 = 1) with hs0 | hs1 <;>
        rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with ht0 | ht1
      · rw [hks, hkt, hs0, ht0] at hn_odd; ring_nf at hn_odd; omega
      · rw [hks, hkt, hs0, ht1] at hn_odd; ring_nf at hn_odd; omega
      · rw [hks, hkt, hs1, ht0] at hn_odd; ring_nf at hn_odd; omega
      · exact ⟨hs1, ht1⟩
    have hcop_st : IsCoprime s t :=
      ((huv_cop.of_isCoprime_of_dvd_left ⟨s, by rw [hu_eq]; ring⟩).of_isCoprime_of_dvd_right
        ⟨2, by rw [ht₀, ht₀_eq]; ring⟩).of_mul_right_right
    exact ⟨s, t, hs, ht, hst_odd.1, hst_odd.2, hcop_st,
      by rw [← huv_add, ht₀, hu_eq, ht₀_eq], hst_n.symm⟩

private lemma no_st_odd_even_factor_gcd1 {s t v₀ ε : ℤ}
    (hs_odd : s % 2 = 1) (ht_odd : t % 2 = 1) (hu_odd : (s - 2 * t) % 2 = 1)
    (hv_odd : (s + 2 * t) % 2 = 1) (hu_ne : s - 2 * t ≠ 0) (hv_ne : s + 2 * t ≠ 0)
    (hcop_uv : IsCoprime (s - 2 * t) (s + 2 * t)) (hε : ε = 1 ∨ ε = -1)
    (huv_eq : (s - 2 * t) * (s + 2 * t) = ε * 1 * v₀ ^ 2) : False := by
  obtain ⟨g₁, g₂, a₀, b₀, ε₁, ε₂, hg₁, hg₂, hε₁, hε₂, hg₁₂, hu_eq, hv_eq⟩ :=
    coprime_mul_eq_pm_sq_mul_sq hu_ne hv_ne hcop_uv zero_lt_one hε huv_eq
  have hg₁1 : g₁ = 1 := by nlinarith only [hg₁, hg₂, hg₁₂]
  have hg₂1 : g₂ = 1 := by nlinarith only [hg₁, hg₂, hg₁₂]
  have ha₀_odd : a₀ % 2 = 1 := by
    rw [hu_eq, hg₁1, mul_one] at hu_odd
    rcases hε₁ with rfl | rfl <;>
      { rcases (by omega : a₀ % 2 = 0 ∨ a₀ % 2 = 1) with ha0 | ha1
        · obtain ⟨k, rfl⟩ : ∃ k, a₀ = 2 * k := ⟨a₀ / 2, by omega⟩; ring_nf at hu_odd; omega
        · exact ha1 }
  have hb₀_odd : b₀ % 2 = 1 := by
    rw [hv_eq, hg₂1, mul_one] at hv_odd
    rcases hε₂ with rfl | rfl <;>
      { rcases (by omega : b₀ % 2 = 0 ∨ b₀ % 2 = 1) with hb0 | hb1
        · obtain ⟨k, rfl⟩ : ∃ k, b₀ = 2 * k := ⟨b₀ / 2, by omega⟩; ring_nf at hv_odd; omega
        · exact hb1 }
  have ha8 := odd_sq_mod8 ha₀_odd; have hb8 := odd_sq_mod8 hb₀_odd
  have hs8 := odd_sq_mod8 hs_odd; have ht8 := odd_sq_mod8 ht_odd
  have huv_mod8 : ((s - 2 * t) * (s + 2 * t)) % 8 = 5 := by
    have : (s - 2 * t) * (s + 2 * t) = s ^ 2 - 4 * t ^ 2 := by ring
    omega
  rw [hu_eq, hv_eq, hg₁1, hg₂1] at huv_mod8
  rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;>
    { obtain ⟨ka, hka⟩ : ∃ ka, a₀ ^ 2 = 8 * ka + 1 := ⟨a₀ ^ 2 / 8, by omega⟩
      obtain ⟨kb, hkb⟩ : ∃ kb, b₀ ^ 2 = 8 * kb + 1 := ⟨b₀ ^ 2 / 8, by omega⟩
      rw [hka, hkb] at huv_mod8; ring_nf at huv_mod8; omega }

private lemma no_st_odd_even_factor_gcd3 {s t E u₀ v₀ ε : ℤ} {d : ℕ} (hd3 : 3 ≤ d)
    (hu₀ : 0 < u₀)
    (hu_odd : (s - 2 * t) % 2 = 1) (hv_odd : (s + 2 * t) % 2 = 1)
    (hu_ne : s - 2 * t ≠ 0) (hv_ne : s + 2 * t ≠ 0)
    (hcop_uv : IsCoprime (s - 2 * t) (s + 2 * t))
    (hE : (s - t) * (s + t) = (2 : ℤ) ^ (2 * d - 2) * E)
    (hε : ε = 1 ∨ ε = -1) (hE_eq : E = ε * 3 * u₀ ^ 2)
    (huv_eq : (s - 2 * t) * (s + 2 * t) = ε * 3 * v₀ ^ 2) : False := by
  obtain ⟨g₁, g₂, a₀, b₀, ε₁, ε₂, hg₁, hg₂, hε₁, hε₂, hg₁₂, hu_eq, hv_eq⟩ :=
    coprime_mul_eq_pm_sq_mul_sq hu_ne hv_ne hcop_uv (by decide : (0 : ℤ) < 3) hε huv_eq
  have hg_cases' : (g₁ = 1 ∧ g₂ = 3) ∨ (g₁ = 3 ∧ g₂ = 1) := by
    have hg₁_le : g₁ ≤ 3 := by nlinarith only [hg₁, hg₂, hg₁₂]
    have hg₂_le : g₂ ≤ 3 := by nlinarith only [hg₁, hg₂, hg₁₂]
    interval_cases g₁ <;> interval_cases g₂ <;> simp_all
  have ha₀_odd : a₀ % 2 = 1 := by
    rw [hu_eq] at hu_odd
    rcases (by omega : a₀ % 2 = 0 ∨ a₀ % 2 = 1) with ha0 | ha1
    · obtain ⟨k, rfl⟩ : ∃ k, a₀ = 2 * k := ⟨a₀ / 2, by omega⟩; ring_nf at hu_odd; omega
    · exact ha1
  have hb₀_odd : b₀ % 2 = 1 := by
    rw [hv_eq] at hv_odd
    rcases (by omega : b₀ % 2 = 0 ∨ b₀ % 2 = 1) with hb0 | hb1
    · obtain ⟨k, rfl⟩ : ∃ k, b₀ = 2 * k := ⟨b₀ / 2, by omega⟩; ring_nf at hv_odd; omega
    · exact hb1
  obtain ⟨a₁, b₁, ha₁_odd, hb₁_odd, hcop_ab₁, h16_st⟩ :
      ∃ (a₁ b₁ : ℤ), a₁ % 2 = 1 ∧ b₁ % 2 = 1 ∧ IsCoprime a₁ b₁ ∧
        16 * (s ^ 2 - t ^ 2) = 3 * (a₁ ^ 2 + ε * b₁ ^ 2) * (a₁ ^ 2 + 9 * ε * b₁ ^ 2) := by
    have hε12 : ε₁ * ε₂ = ε := by
      have hv₀_ne : v₀ ≠ 0 := fun h0 => mul_ne_zero hu_ne hv_ne (by rw [huv_eq, h0]; ring)
      have h1 : (ε₁ * ε₂) * (3 * (a₀ * b₀) ^ 2) = ε * (3 * v₀ ^ 2) := by
        calc (ε₁ * ε₂) * (3 * (a₀ * b₀) ^ 2)
            = (ε₁ * ε₂) * ((g₁ * g₂) * (a₀ * b₀) ^ 2) := by rw [hg₁₂]
          _ = (ε₁ * g₁ * a₀ ^ 2) * (ε₂ * g₂ * b₀ ^ 2) := by ring
          _ = (s - 2 * t) * (s + 2 * t) := by rw [← hu_eq, ← hv_eq]
          _ = ε * (3 * v₀ ^ 2) := by rw [huv_eq]; ring
      have hpos_rhs : 0 < 3 * v₀ ^ 2 := by positivity
      have hpos_lhs : 0 < 3 * (a₀ * b₀) ^ 2 := by
        have ha₀_ne : a₀ ≠ 0 := fun h0 => by simp [h0] at ha₀_odd
        have hb₀_ne : b₀ ≠ 0 := fun h0 => by simp [h0] at hb₀_odd
        positivity
      rcases hε with rfl | rfl <;> rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;>
        first | rfl | { exfalso; nlinarith only [h1, hpos_rhs, hpos_lhs] }
    have hst_uv : 16 * (s ^ 2 - t ^ 2) =
        3 * (s - 2 * t) ^ 2 + 10 * ((s - 2 * t) * (s + 2 * t)) + 3 * (s + 2 * t) ^ 2 := by ring
    have he : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have he1 : ε₁ ^ 2 = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
    have he2 : ε₂ ^ 2 = 1 := by rcases hε₂ with rfl | rfl <;> norm_num
    rcases hg_cases' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hcop0 : IsCoprime a₀ b₀ :=
        (IsCoprime.pow_iff (by decide : 0 < 2) (by decide : 0 < 2)).mp
          ((hcop_uv.of_isCoprime_of_dvd_left ⟨ε₁ * 1, by rw [hu_eq]; ring⟩)
            |>.of_isCoprime_of_dvd_right ⟨ε₂ * 3, by rw [hv_eq]; ring⟩)
      refine ⟨a₀, b₀, ha₀_odd, hb₀_odd, hcop0, ?_⟩
      rw [hst_uv, hu_eq, hv_eq]
      linear_combination (3 * a₀ ^ 4) * he1 + (27 * b₀ ^ 4) * he2 -
        (27 * b₀ ^ 4) * he + (30 * a₀ ^ 2 * b₀ ^ 2) * hε12
    · have hcop0 : IsCoprime b₀ a₀ :=
        ((IsCoprime.pow_iff (by decide : 0 < 2) (by decide : 0 < 2)).mp
          ((hcop_uv.of_isCoprime_of_dvd_left ⟨ε₁ * 3, by rw [hu_eq]; ring⟩)
            |>.of_isCoprime_of_dvd_right ⟨ε₂ * 1, by rw [hv_eq]; ring⟩)).symm
      refine ⟨b₀, a₀, hb₀_odd, ha₀_odd, hcop0, ?_⟩
      rw [hst_uv, hu_eq, hv_eq]
      linear_combination (27 * a₀ ^ 4) * he1 + (3 * b₀ ^ 4) * he2 -
        (27 * a₀ ^ 4) * he + (30 * a₀ ^ 2 * b₀ ^ 2) * hε12
  have h16_E : 16 * (s ^ 2 - t ^ 2) = 3 * (ε * (2 : ℤ) ^ (2 * d + 2) * u₀ ^ 2) := by
    have hst_E : s ^ 2 - t ^ 2 = (2 : ℤ) ^ (2 * d - 2) * E := by
      calc s ^ 2 - t ^ 2 = (s - t) * (s + t) := by ring
        _ = (2 : ℤ) ^ (2 * d - 2) * E := hE
    have hp4 : (16 : ℤ) * (2 : ℤ) ^ (2 * d - 2) = (2 : ℤ) ^ (2 * d + 2) := by
      rw [show (16 : ℤ) = (2 : ℤ) ^ 4 by norm_num, ← pow_add]; congr 1; omega
    rw [hst_E, hE_eq]; linear_combination (3 * ε * u₀ ^ 2) * hp4
  have hprod_u₀ : (a₁ ^ 2 + ε * b₁ ^ 2) * (a₁ ^ 2 + 9 * ε * b₁ ^ 2) =
      ε * (2 : ℤ) ^ (2 * d + 2) * u₀ ^ 2 := by
    linarith only [h16_st, h16_E]
  rcases hε with rfl | rfl
  · have ha8 := odd_sq_mod8 ha₁_odd; have hb8 := odd_sq_mod8 hb₁_odd
    obtain ⟨ka, hka⟩ : ∃ ka, a₁ ^ 2 = 8 * ka + 1 := ⟨a₁ ^ 2 / 8, by omega⟩
    obtain ⟨kb, hkb⟩ : ∃ kb, b₁ ^ 2 = 8 * kb + 1 := ⟨b₁ ^ 2 / 8, by omega⟩
    have h16_dvd : (16 : ℤ) ∣ 1 * (2 : ℤ) ^ (2 * d + 2) * u₀ ^ 2 := by
      have : (4 : ℕ) ≤ 2 * d + 2 := by omega
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by
        rw [show (16 : ℤ) = (2 : ℤ) ^ 4 by norm_num]; exact pow_dvd_pow 2 this) 1) _
    rw [← hprod_u₀, hka, hkb] at h16_dvd
    obtain ⟨w, hw⟩ := h16_dvd; ring_nf at hw; omega
  · have hprod_pos : (a₁ ^ 2 - b₁ ^ 2) * (9 * b₁ ^ 2 - a₁ ^ 2) =
        ((2 : ℤ) ^ (d + 1) * u₀) ^ 2 := by
      have hp2 : ((2 : ℤ) ^ (d + 1)) ^ 2 = (2 : ℤ) ^ (2 * d + 2) := by
        rw [← pow_mul]; congr 1; omega
      calc (a₁ ^ 2 - b₁ ^ 2) * (9 * b₁ ^ 2 - a₁ ^ 2)
          = -((a₁ ^ 2 + (-1) * b₁ ^ 2) * (a₁ ^ 2 + 9 * (-1) * b₁ ^ 2)) := by ring
        _ = -((-1) * (2 : ℤ) ^ (2 * d + 2) * u₀ ^ 2) := by rw [hprod_u₀]
        _ = ((2 : ℤ) ^ (d + 1) * u₀) ^ 2 := by rw [← hp2]; ring
    have ha8 := odd_sq_mod8 ha₁_odd; have hb8 := odd_sq_mod8 hb₁_odd
    set P : ℤ := (a₁ ^ 2 - b₁ ^ 2) / 8; set Q : ℤ := (9 * b₁ ^ 2 - a₁ ^ 2) / 8
    have h8P : 8 * P = a₁ ^ 2 - b₁ ^ 2 := by omega
    have h8Q : 8 * Q = 9 * b₁ ^ 2 - a₁ ^ 2 := by omega
    have hPQ_add : P + Q = b₁ ^ 2 := by linarith only [h8P, h8Q]
    have h9PQ_add : 9 * P + Q = a₁ ^ 2 := by linarith only [h8P, h8Q]
    have hPQ_mul : P * Q = ((2 : ℤ) ^ (d - 2) * u₀) ^ 2 := by
      have hp3 : (8 : ℤ) * (2 : ℤ) ^ (d - 2) = (2 : ℤ) ^ (d + 1) := by
        rw [show (8 : ℤ) = (2 : ℤ) ^ 3 by norm_num, ← pow_add]; congr 1; omega
      have : 64 * (P * Q) = 64 * ((2 : ℤ) ^ (d - 2) * u₀) ^ 2 := by
        calc 64 * (P * Q) = (8 * P) * (8 * Q) := by ring
          _ = (a₁ ^ 2 - b₁ ^ 2) * (9 * b₁ ^ 2 - a₁ ^ 2) := by rw [h8P, h8Q]
          _ = ((2 : ℤ) ^ (d + 1) * u₀) ^ 2 := hprod_pos
          _ = 64 * ((2 : ℤ) ^ (d - 2) * u₀) ^ 2 := by rw [← hp3]; ring
      linarith only [this]
    have hPQ_ne : P ≠ 0 ∧ Q ≠ 0 := by
      have hrhs_pos : 0 < ((2 : ℤ) ^ (d - 2) * u₀) ^ 2 := by positivity
      exact ⟨fun h0 => by simp [h0] at hPQ_mul; linarith only [hPQ_mul, hrhs_pos],
        fun h0 => by simp [h0] at hPQ_mul; linarith only [hPQ_mul, hrhs_pos]⟩
    have hcop_PQ : IsCoprime P Q := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      set w : ℤ := (Int.gcd P Q : ℤ)
      have hw_b : w ∣ b₁ ^ 2 := hPQ_add ▸ dvd_add (Int.gcd_dvd_left P Q) (Int.gcd_dvd_right P Q)
      have hw_a : w ∣ a₁ ^ 2 := h9PQ_add ▸ dvd_add
        (dvd_mul_of_dvd_right (Int.gcd_dvd_left P Q) 9) (Int.gcd_dvd_right P Q)
      rcases Int.isUnit_iff.mp ((hcop_ab₁.pow (m := 2) (n := 2)).isUnit_of_dvd' hw_a hw_b) with
        h1 | h2
      · dsimp only [w] at h1; exact_mod_cast h1
      · have : 0 ≤ w := Nat.cast_nonneg _; omega
    obtain ⟨εp, x₀, y₀, hεp, hx₀, hy₀, hP_sq, hQ_sq⟩ :=
      int_coprime_mul_eq_sq hPQ_ne.1 hPQ_ne.2 hcop_PQ hPQ_mul
    have hεp1 : εp = 1 := by
      rcases hεp with rfl | rfl
      · rfl
      · exfalso; rw [hP_sq, hQ_sq] at hPQ_add; nlinarith only [hPQ_add, sq_nonneg b₁, hx₀, hy₀]
    subst hεp1; rw [one_mul] at hP_sq hQ_sq
    have hx₀_rat : (x₀ : ℚ) ≠ 0 := by exact_mod_cast hx₀.ne'
    set r : ℚ := (y₀ : ℚ) / (x₀ : ℚ)
    set y : ℚ := (y₀ : ℚ) * (b₁ : ℚ) * (a₁ : ℚ) / (x₀ : ℚ) ^ 3
    have heq_E0 : cuboidEllipticCurve.toAffine.Equation (r ^ 2) y := by
      rw [cuboidEllipticCurve_equation_iff]
      have hb1_rat : (b₁ : ℚ) ^ 2 = (x₀ : ℚ) ^ 2 + (y₀ : ℚ) ^ 2 := by
        exact_mod_cast (by linarith only [hPQ_add, hP_sq, hQ_sq] : b₁ ^ 2 = x₀ ^ 2 + y₀ ^ 2)
      have ha1_rat : (a₁ : ℚ) ^ 2 = 9 * (x₀ : ℚ) ^ 2 + (y₀ : ℚ) ^ 2 := by
        exact_mod_cast (by linarith only [h9PQ_add, hP_sq, hQ_sq] :
          a₁ ^ 2 = 9 * x₀ ^ 2 + y₀ ^ 2)
      dsimp only [r, y]; field_simp
      rw [hb1_rat, ha1_rat]; ring
    have hr0 : r ^ 2 = 0 := (cuboidEllipticCurve_no_square_x (r ^ 2) y r heq_E0 rfl).1
    have hy₀0 : y₀ = 0 := by
      have : r = 0 := sq_eq_zero_iff.mp hr0
      dsimp only [r] at this
      exact_mod_cast (div_eq_zero_iff.mp this).resolve_right hx₀_rat
    simp only [hy₀0] at hy₀; omega

private lemma no_st_odd_even_factor_gcd9 {s t v₀ ε : ℤ}
    (hs_odd : s % 2 = 1) (ht_odd : t % 2 = 1) (hu_odd : (s - 2 * t) % 2 = 1)
    (hv_odd : (s + 2 * t) % 2 = 1) (hu_ne : s - 2 * t ≠ 0) (hv_ne : s + 2 * t ≠ 0)
    (hcop_uv : IsCoprime (s - 2 * t) (s + 2 * t)) (hε : ε = 1 ∨ ε = -1)
    (huv_eq : (s - 2 * t) * (s + 2 * t) = ε * 9 * v₀ ^ 2) : False := by
  obtain ⟨g₁, g₂, a₀, b₀, ε₁, ε₂, hg₁, hg₂, hε₁, hε₂, hg₁₂, hu_eq, hv_eq⟩ :=
    coprime_mul_eq_pm_sq_mul_sq hu_ne hv_ne hcop_uv (by decide : (0 : ℤ) < 9) hε huv_eq
  have hg_cases' : (g₁ = 1 ∧ g₂ = 9) ∨ (g₁ = 9 ∧ g₂ = 1) ∨ (g₁ = 3 ∧ g₂ = 3) := by
    have hg₁_le : g₁ ≤ 9 := by nlinarith only [hg₁, hg₂, hg₁₂]
    have hg₂_le : g₂ ≤ 9 := by nlinarith only [hg₁, hg₂, hg₁₂]
    interval_cases g₁ <;> interval_cases g₂ <;> first | exact absurd hg₁₂ (by decide) | simp_all
  have ha₀_odd : a₀ % 2 = 1 := by
    rw [hu_eq] at hu_odd
    rcases (by omega : a₀ % 2 = 0 ∨ a₀ % 2 = 1) with ha0 | ha1
    · obtain ⟨k, rfl⟩ : ∃ k, a₀ = 2 * k := ⟨a₀ / 2, by omega⟩; ring_nf at hu_odd; omega
    · exact ha1
  have hb₀_odd : b₀ % 2 = 1 := by
    rw [hv_eq] at hv_odd
    rcases (by omega : b₀ % 2 = 0 ∨ b₀ % 2 = 1) with hb0 | hb1
    · obtain ⟨k, rfl⟩ : ∃ k, b₀ = 2 * k := ⟨b₀ / 2, by omega⟩; ring_nf at hv_odd; omega
    · exact hb1
  have ha8 := odd_sq_mod8 ha₀_odd; have hb8 := odd_sq_mod8 hb₀_odd
  have hs8 := odd_sq_mod8 hs_odd; have ht8 := odd_sq_mod8 ht_odd
  have huv_mod8 : ((s - 2 * t) * (s + 2 * t)) % 8 = 5 := by
    have : (s - 2 * t) * (s + 2 * t) = s ^ 2 - 4 * t ^ 2 := by ring
    omega
  rw [hu_eq, hv_eq] at huv_mod8
  rcases hg_cases' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;>
    { obtain ⟨ka, hka⟩ : ∃ ka, a₀ ^ 2 = 8 * ka + 1 := ⟨a₀ ^ 2 / 8, by omega⟩
      obtain ⟨kb, hkb⟩ : ∃ kb, b₀ ^ 2 = 8 * kb + 1 := ⟨b₀ ^ 2 / 8, by omega⟩
      rw [hka, hkb] at huv_mod8; ring_nf at huv_mod8; omega }

/-- Impossibility of the Diophantine relation
$(s - t)(s + t)(s - 2t)(s + 2t) = c \cdot 2^{2d - 2} \Delta_1^2$ for coprime odd integers $s, t$,
$c \in \{1, 9\}$, $d \ge 3$, and $\Delta_1 \neq 0$. -/
theorem no_st_odd_even_factor {s t Δ₁ c : ℤ} {d : ℕ} (hd3 : 3 ≤ d)
    (hc : c = 1 ∨ c = 9)
    (hs_odd : s % 2 = 1) (ht_odd : t % 2 = 1) (hcop_st : IsCoprime s t)
    (hΔ₁ : Δ₁ ≠ 0)
    (hfac : (s - t) * (s + t) * (s - 2 * t) * (s + 2 * t) =
      c * (2 : ℤ) ^ (2 * d - 2) * Δ₁ ^ 2) : False := by
  have hu_odd : (s - 2 * t) % 2 = 1 := by omega
  have hv_odd : (s + 2 * t) % 2 = 1 := by omega
  have huv_prod_odd : ((s - 2 * t) * (s + 2 * t)) % 2 = 1 := by
    obtain ⟨ku, hku⟩ : ∃ ku, s - 2 * t = 2 * ku + 1 := ⟨(s - 2 * t) / 2, by omega⟩
    obtain ⟨kv, hkv⟩ : ∃ kv, s + 2 * t = 2 * kv + 1 := ⟨(s + 2 * t) / 2, by omega⟩
    rw [hku, hkv]; ring_nf; omega
  have hcop_2_uv : IsCoprime ((2 : ℤ) ^ (2 * d - 2)) ((s - 2 * t) * (s + 2 * t)) := by
    refine IsCoprime.pow_left (Int.isCoprime_iff_gcd_eq_one.mpr ?_)
    have hle2 : Int.gcd 2 ((s - 2 * t) * (s + 2 * t)) ≤ 2 :=
      Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left _ _)
    interval_cases hgcd : Int.gcd 2 ((s - 2 * t) * (s + 2 * t))
    · exact absurd (Nat.gcd_eq_zero_iff.mp hgcd).1 (by decide)
    · rfl
    · exfalso; have h2d : (2 : ℤ) ∣ (s - 2 * t) * (s + 2 * t) := by
        exact_mod_cast (hgcd ▸ Int.gcd_dvd_right 2 ((s - 2 * t) * (s + 2 * t)))
      omega
  have h2_dvd_st : (2 : ℤ) ^ (2 * d - 2) ∣ (s - t) * (s + t) := by
    refine hcop_2_uv.dvd_of_dvd_mul_right ⟨c * Δ₁ ^ 2, ?_⟩
    calc ((s - t) * (s + t)) * ((s - 2 * t) * (s + 2 * t))
        = (s - t) * (s + t) * (s - 2 * t) * (s + 2 * t) := by ring
      _ = c * (2 : ℤ) ^ (2 * d - 2) * Δ₁ ^ 2 := hfac
      _ = (2 : ℤ) ^ (2 * d - 2) * (c * Δ₁ ^ 2) := by ring
  obtain ⟨E, hE⟩ := h2_dvd_st
  have hpow2_ne : (2 : ℤ) ^ (2 * d - 2) ≠ 0 := pow_ne_zero _ (by decide)
  have hEuv : E * ((s - 2 * t) * (s + 2 * t)) = c * Δ₁ ^ 2 := by
    have : (2 : ℤ) ^ (2 * d - 2) * (E * ((s - 2 * t) * (s + 2 * t))) =
        (2 : ℤ) ^ (2 * d - 2) * (c * Δ₁ ^ 2) := by
      calc (2 : ℤ) ^ (2 * d - 2) * (E * ((s - 2 * t) * (s + 2 * t)))
          = ((2 : ℤ) ^ (2 * d - 2) * E) * ((s - 2 * t) * (s + 2 * t)) := by ring
        _ = ((s - t) * (s + t)) * ((s - 2 * t) * (s + 2 * t)) := by rw [← hE]
        _ = (s - t) * (s + t) * (s - 2 * t) * (s + 2 * t) := by ring
        _ = c * (2 : ℤ) ^ (2 * d - 2) * Δ₁ ^ 2 := hfac
        _ = (2 : ℤ) ^ (2 * d - 2) * (c * Δ₁ ^ 2) := by ring
    exact mul_left_cancel₀ hpow2_ne this
  have hE_ne : E ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hEuv
    rcases hc with rfl | rfl <;>
      { have : Δ₁ ^ 2 = 0 := by linarith only [hEuv]
        exact hΔ₁ (eq_zero_of_pow_eq_zero this) }
  have hu_ne : s - 2 * t ≠ 0 := fun h0 => by omega
  have hv_ne : s + 2 * t ≠ 0 := fun h0 => by omega
  have hcop_uv : IsCoprime (s - 2 * t) (s + 2 * t) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    set g : ℤ := (Int.gcd (s - 2 * t) (s + 2 * t) : ℤ)
    have hg_pos : 0 < g := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ hu_ne)
    have hg_4t : g ∣ 4 * t := by
      convert dvd_sub (Int.gcd_dvd_right (s - 2 * t) (s + 2 * t))
        (Int.gcd_dvd_left _ _) using 1; ring
    have hg_2s : g ∣ 2 * s := by
      convert dvd_add (Int.gcd_dvd_right (s - 2 * t) (s + 2 * t))
        (Int.gcd_dvd_left _ _) using 1; ring
    have hg_odd : g % 2 = 1 := by
      obtain ⟨q, hq⟩ := Int.gcd_dvd_left (s - 2 * t) (s + 2 * t)
      rcases (by omega : g % 2 = 0 ∨ g % 2 = 1) with hg0 | hg1
      · obtain ⟨r, hr⟩ : ∃ r, g = 2 * r := ⟨g / 2, (by omega)⟩
        dsimp only [g] at hr; rw [hr] at hq; ring_nf at hq; omega
      · exact hg1
    have hcop_g4 : IsCoprime g 4 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hle4 : Int.gcd g 4 ≤ 4 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
      interval_cases hgcd : Int.gcd g 4
      · exact absurd (Nat.gcd_eq_zero_iff.mp hgcd).2 (by decide)
      · rfl
      · exfalso; have h2g : (2 : ℤ) ∣ g := by exact_mod_cast (hgcd ▸ Int.gcd_dvd_left g 4)
        omega
      · exfalso; have h34 : (3 : ℤ) ∣ 4 := by exact_mod_cast (hgcd ▸ Int.gcd_dvd_right g 4)
        omega
      · exfalso; have h4g : (4 : ℤ) ∣ g := by exact_mod_cast (hgcd ▸ Int.gcd_dvd_left g 4)
        omega
    have hg_t : g ∣ t := hcop_g4.dvd_of_dvd_mul_left hg_4t
    have hg_s : g ∣ s :=
      (hcop_g4.of_isCoprime_of_dvd_right (by decide : (2 : ℤ) ∣ 4)).dvd_of_dvd_mul_left hg_2s
    rcases Int.isUnit_iff.mp (hcop_st.isUnit_of_dvd' hg_s hg_t) with h | h
    · dsimp only [g] at h; exact_mod_cast h
    · omega
  have hEuv_sq : E * ((s - 2 * t) * (s + 2 * t)) = (if c = 1 then Δ₁ else 3 * Δ₁) ^ 2 := by
    rw [hEuv]
    rcases hc with rfl | rfl <;> simp; ring
  obtain ⟨ε, u₀, v₀, hε, hu₀, _, hE_eq, huv_eq⟩ :=
    int_mul_eq_sq_gcd hE_ne (mul_ne_zero hu_ne hv_ne) hEuv_sq
  set g : ℤ := (Int.gcd E ((s - 2 * t) * (s + 2 * t)) : ℤ)
  have hg_pos : 0 < g := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ hE_ne)
  have hg_dvd_9 : g ∣ 9 := by
    have hg_st : g ∣ (s - t) * (s + t) := hE ▸ dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _
    have hg_uv : g ∣ (s - 2 * t) * (s + 2 * t) := Int.gcd_dvd_right _ _
    have hg_3t2 : g ∣ 3 * t ^ 2 := by
      convert dvd_sub hg_st hg_uv using 1; ring
    have hg_3s2 : g ∣ 3 * s ^ 2 := by
      convert dvd_sub (dvd_mul_of_dvd_right hg_st 4) hg_uv using 1; ring
    obtain ⟨r, q, hrq⟩ := hcop_st.pow (m := 2) (n := 2)
    have : g ∣ r * (3 * s ^ 2) + q * (3 * t ^ 2) :=
      dvd_add (dvd_mul_of_dvd_right hg_3s2 r) (dvd_mul_of_dvd_right hg_3t2 q)
    have hg_3 : g ∣ 3 := by convert this using 1; linear_combination -3 * hrq
    exact dvd_trans hg_3 (by decide)
  have hg_cases : g = 1 ∨ g = 3 ∨ g = 9 := by
    have hle9 : g ≤ 9 := Int.le_of_dvd (by decide) hg_dvd_9
    interval_cases hg : g <;> simp_all
  rcases hg_cases with hg1 | hg3 | hg9
  · exact no_st_odd_even_factor_gcd1 hs_odd ht_odd hu_odd hv_odd hu_ne hv_ne hcop_uv hε
      (by rwa [hg1] at huv_eq)
  · exact no_st_odd_even_factor_gcd3 hd3 hu₀ hu_odd hv_odd hu_ne hv_ne hcop_uv hE hε
      (by rwa [hg3] at hE_eq) (by rwa [hg3] at huv_eq)
  · exact no_st_odd_even_factor_gcd9 hs_odd ht_odd hu_odd hv_odd hu_ne hv_ne hcop_uv hε
      (by rwa [hg9] at huv_eq)

end Papers.arxiv_2510_07643

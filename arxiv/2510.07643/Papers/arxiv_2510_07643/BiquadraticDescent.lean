module

public import Papers.arxiv_2510_07643.ArithmeticHelpers

import Mathlib.Data.Nat.Prime.Int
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
# Biquadratic Infinite Descent and Selmer Coset Obstructions for $E_0$

This module establishes the elementary infinite-descent obstructions used in the $2$-descent
rank-$0$ proof for $E_0 : y^2 = x(x+1)(x+9)$ from Valery Asiryan, *On the Irreducibility of the
Cuboid Polynomial $P_{a,u}(t)$* (`arXiv:2510.07643v2`, Section 3):

* `no_pos_biquadratic_111`: $p^4 + p^2 q^2 + q^4 = C^2$ has no solutions in positive integers.
* `no_pos_trivial_coset`, `no_rat_trivial_coset`: the trivial Selmer coset system
  $X^2 + Y^2 = Z^2$, $X^2 + 9Y^2 = W^2$ has no positive integer (or nonzero rational) solutions.
* `no_pos_coset_110`: the coset system $z_1^2 + b^2 = 2 z_2^2$, $z_1^2 + 9 b^2 = 2 z_3^2$ has no
  positive coprime integer solutions.
-/

public section

namespace Papers.arxiv_2510_07643

/-! ### Infinite Descent for $p^4 + p^2 q^2 + q^4 = C^2$ -/

private lemma no_pos_biquadratic_111_step {p q C : ℤ} (hp : 0 < p) (hq : 0 < q) (hC : 0 < C)
    (hcop : IsCoprime p q) (hp_odd : p % 2 = 1) (hq_even : q % 2 = 0)
    (heq : p ^ 4 + p ^ 2 * q ^ 2 + q ^ 4 = C ^ 2) :
    ∃ (m n r : ℤ), 0 < m ∧ 0 < n ∧ 0 < r ∧ r < C ∧ m ^ 4 + m ^ 2 * n ^ 2 + n ^ 4 = r ^ 2 := by
  obtain ⟨q₁, hq₁_eq⟩ : ∃ q₁, q = 2 * q₁ := ⟨q / 2, by omega⟩
  have hq₁ : 0 < q₁ := by omega
  have hcop₁ : IsCoprime p q₁ := by rw [hq₁_eq] at hcop; exact hcop.of_mul_right_right
  have heq₁ : p ^ 4 + 4 * p ^ 2 * q₁ ^ 2 + 16 * q₁ ^ 4 = C ^ 2 := by
    rw [hq₁_eq] at heq; linarith only [heq]
  have hp2_odd : p ^ 2 % 2 = 1 := by rw [sq_mod2_eq]; exact hp_odd
  have hp4_odd : p ^ 4 % 2 = 1 := by
    rw [show p ^ 4 = (p ^ 2) ^ 2 by ring, sq_mod2_eq]; exact hp2_odd
  have hC_odd : C % 2 = 1 := by
    have h3 := sq_mod2_eq (x := C)
    have h4 : (p ^ 4 + 4 * p ^ 2 * q₁ ^ 2 + 16 * q₁ ^ 4) % 2 = p ^ 4 % 2 := by
      rw [show p ^ 4 + 4 * p ^ 2 * q₁ ^ 2 + 16 * q₁ ^ 4 =
        p ^ 4 + 2 * (2 * p ^ 2 * q₁ ^ 2 + 8 * q₁ ^ 4) by ring]
      exact Int.add_mul_emod_self_left _ _ _
    omega
  have hodd_sum : (p ^ 2 + 2 * q₁ ^ 2) % 2 = 1 := by
    have hmod2 : (p ^ 2 + 2 * q₁ ^ 2) % 2 = p ^ 2 % 2 :=
      Int.add_mul_emod_self_left (p ^ 2) 2 (q₁ ^ 2)
    omega
  set M₁ : ℤ := (C - (p ^ 2 + 2 * q₁ ^ 2)) / 2
  set M₂ : ℤ := (C + (p ^ 2 + 2 * q₁ ^ 2)) / 2
  have h2M₁ : 2 * M₁ = C - (p ^ 2 + 2 * q₁ ^ 2) := by omega
  have h2M₂ : 2 * M₂ = C + (p ^ 2 + 2 * q₁ ^ 2) := by omega
  have hM_sub : M₂ - M₁ = p ^ 2 + 2 * q₁ ^ 2 := by linarith only [h2M₁, h2M₂]
  have hM_add : M₁ + M₂ = C := by linarith only [h2M₁, h2M₂]
  have hM_mul : M₁ * M₂ = 3 * q₁ ^ 4 := by
    have : (2 * M₁) * (2 * M₂) = 4 * (3 * q₁ ^ 4) := by
      rw [h2M₁, h2M₂]; linear_combination -heq₁
    linarith only [this]
  have hM₂_pos : 0 < M₂ := by linarith only [h2M₂, hC, sq_nonneg p, sq_nonneg q₁]
  have hM₁_pos : 0 < M₁ := by
    have hprod : 0 < M₁ * M₂ := by rw [hM_mul]; positivity
    nlinarith only [hprod, hM₂_pos]
  set d : ℤ := (Int.gcd M₁ M₂ : ℤ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left M₂ hM₁_pos.ne')
  have hd_dvd_sub : d ∣ p ^ 2 + 2 * q₁ ^ 2 := by
    rw [← hM_sub]; exact dvd_sub (Int.gcd_dvd_right M₁ M₂) (Int.gcd_dvd_left M₁ M₂)
  have hd_dvd_mul : d ∣ 3 * q₁ ^ 4 := by
    rw [← hM_mul]; exact dvd_mul_of_dvd_left (Int.gcd_dvd_left M₁ M₂) M₂
  have hcop_sum : IsCoprime (p ^ 2 + 2 * q₁ ^ 2) q₁ := by
    convert IsCoprime.add_mul_right_left (hcop₁.pow_left (m := 2)) (2 * q₁) using 1; ring
  have hd_cop_q : IsCoprime d q₁ := hcop_sum.of_isCoprime_of_dvd_left hd_dvd_sub
  have hd_dvd_3 : d ∣ 3 := (hd_cop_q.pow_right (n := 4)).dvd_of_dvd_mul_right hd_dvd_mul
  have hd_cases : d = 1 ∨ d = 3 := by
    have hle3 : d ≤ 3 := Int.le_of_dvd (by decide) hd_dvd_3
    interval_cases d <;> simp_all
  rcases hd_cases with hd1 | hd3
  · have hM_cop : IsCoprime M₁ M₂ := Int.isCoprime_iff_gcd_eq_one.mpr (by omega)
    have h3_dvd : (3 : ℤ) ∣ M₁ * M₂ := ⟨q₁ ^ 4, hM_mul⟩
    rcases (Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_or_dvd h3_dvd with h3M₁ | h3M₂
    · obtain ⟨M₁', hM₁'⟩ := h3M₁; push_cast at hM₁'
      have hcop'₁ : IsCoprime M₁' M₂ := by rw [hM₁'] at hM_cop; exact hM_cop.of_mul_left_right
      have hmul'₁ : M₁' * M₂ = (q₁ ^ 2) ^ 2 := by
        have : 3 * (M₁' * M₂) = 3 * (q₁ ^ 2) ^ 2 := by rw [← mul_assoc, ← hM₁', hM_mul]; ring
        linarith only [this]
      obtain ⟨s, r, hs, hr, hrs_cop', hsr_q₁, hM₁'_eq, hM₂_eq⟩ :=
        pos_coprime_mul_eq_fourth (by nlinarith only [hM₁', hM₁_pos]) hM₂_pos hq₁ hcop'₁ hmul'₁
      have hrs_q₁ : r * s = q₁ := mul_comm s r ▸ hsr_q₁
      have hp_eq : p ^ 2 = (r ^ 2 - 3 * s ^ 2) * (r ^ 2 + s ^ 2) := by
        have : p ^ 2 + 2 * (r * s) ^ 2 = M₂ - M₁ := by rw [hrs_q₁, hM_sub]
        rw [hM₂_eq, hM₁', hM₁'_eq] at this; linarith only [this]
      have hfac1_pos : 0 < r ^ 2 - 3 * s ^ 2 := by
        have hpos : 0 < (r ^ 2 - 3 * s ^ 2) * (r ^ 2 + s ^ 2) := hp_eq ▸ by positivity
        nlinarith only [hpos, show (0 : ℤ) < r ^ 2 + s ^ 2 by positivity]
      have hfac_cop : IsCoprime (r ^ 2 - 3 * s ^ 2) (r ^ 2 + s ^ 2) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        set k : ℤ := (Int.gcd (r ^ 2 - 3 * s ^ 2) (r ^ 2 + s ^ 2) : ℤ)
        have hk_pos : 0 < k := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ hfac1_pos.ne')
        have hk_s : k ∣ 4 * s ^ 2 := by
          convert dvd_sub (Int.gcd_dvd_right (r ^ 2 - 3 * s ^ 2) (r ^ 2 + s ^ 2))
            (Int.gcd_dvd_left _ _) using 1; ring
        have hk_r : k ∣ 4 * r ^ 2 := by
          convert dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_right (r ^ 2 - 3 * s ^ 2)
            (r ^ 2 + s ^ 2)) 3) (Int.gcd_dvd_left _ _) using 1; ring
        have hk_4 : k ∣ 4 := by
          obtain ⟨u, v, huv⟩ := hrs_cop'.symm.pow (m := 2) (n := 2)
          have : k ∣ u * (4 * r ^ 2) + v * (4 * s ^ 2) :=
            dvd_add (dvd_mul_of_dvd_right hk_r u) (dvd_mul_of_dvd_right hk_s v)
          convert this using 1; linear_combination -4 * huv
        have hk_odd : k % 2 = 1 := by
          obtain ⟨c, hc⟩ : k ∣ p ^ 2 :=
            hp_eq.symm ▸ dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _
          exact (mul_mod2_eq_one (by rw [← hc]; exact hp2_odd)).1
        have hk1 : k = 1 := by
          have hle4 : k ≤ 4 := Int.le_of_dvd (by decide) hk_4
          interval_cases k <;> simp_all
        dsimp only [k] at hk1; exact_mod_cast hk1
      obtain ⟨ε₂, v, u, hε₂, hv, hu, hfac1_eq, hfac2_eq⟩ :=
        int_coprime_mul_eq_sq hfac1_pos.ne' (by positivity) hfac_cop hp_eq.symm
      have hε₂1 : ε₂ = 1 := by
        rcases hε₂ with rfl | rfl <;> [rfl; nlinarith only [hfac1_eq, hfac1_pos, hv]]
      subst hε₂1; rw [one_mul] at hfac1_eq hfac2_eq
      have huv_prod : (u - v) * (u + v) = 4 * s ^ 2 := by
        have : u ^ 2 - v ^ 2 = 4 * s ^ 2 := by linarith only [hfac1_eq, hfac2_eq]
        linarith only [this]
      have huv_par : (u - v) % 2 = 0 ∧ (u + v) % 2 = 0 := by
        have h1 := sq_mod2_eq (x := u); have h2 := sq_mod2_eq (x := v)
        have h3 : (u ^ 2 - v ^ 2) % 2 = 0 := by
          rw [show u ^ 2 - v ^ 2 = 4 * s ^ 2 by linarith only [hfac1_eq, hfac2_eq]]; omega
        omega
      set m₁ : ℤ := (u - v) / 2; set n₁ : ℤ := (u + v) / 2
      have h2m₁ : 2 * m₁ = u - v := by omega
      have h2n₁ : 2 * n₁ = u + v := by omega
      have hmn_mul : m₁ * n₁ = s ^ 2 := by
        have : (2 * m₁) * (2 * n₁) = 4 * s ^ 2 := by rw [h2m₁, h2n₁]; exact huv_prod
        linarith only [this]
      have hn₁_pos : 0 < n₁ := by linarith only [h2n₁, hu, hv]
      have hm₁_pos : 0 < m₁ := by nlinarith only [hmn_mul, hn₁_pos, hs]
      have hmn_cop : IsCoprime m₁ n₁ := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        set t : ℤ := (Int.gcd m₁ n₁ : ℤ)
        have ht_pos : 0 < t := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left n₁ hm₁_pos.ne')
        have ht_u : t ∣ u := by
          rw [← show m₁ + n₁ = u by linarith only [h2m₁, h2n₁]]
          exact dvd_add (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
        have ht_s2 : t ∣ s ^ 2 := hmn_mul ▸ dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) n₁
        have ht_r2 : t ∣ r ^ 2 := by
          rw [show r ^ 2 = u ^ 2 - s ^ 2 by linarith only [hfac2_eq]]
          exact dvd_sub (dvd_pow ht_u (by decide)) ht_s2
        rcases Int.isUnit_iff.mp (hrs_cop'.symm.pow.isUnit_of_dvd' ht_r2 ht_s2) with h | h
        · dsimp only [t] at h; exact_mod_cast h
        · omega
      obtain ⟨ε₃, m, n, hε₃, hm, hn, hm₁_eq, hn₁_eq⟩ :=
        int_coprime_mul_eq_sq hm₁_pos.ne' hn₁_pos.ne' hmn_cop hmn_mul
      have hε₃1 : ε₃ = 1 := by
        rcases hε₃ with rfl | rfl <;> [rfl; nlinarith only [hm₁_eq, hm₁_pos, hm]]
      subst hε₃1; rw [one_mul] at hm₁_eq hn₁_eq
      have hmn_s : m * n = s := pos_mul_eq_sq_of_sq hm hs hm₁_eq hmn_mul hn₁_eq hn
      have hv_eq : v = n ^ 2 - m ^ 2 := by linarith only [h2m₁, h2n₁, hm₁_eq, hn₁_eq]
      have hr_biquad : m ^ 4 + m ^ 2 * n ^ 2 + n ^ 4 = r ^ 2 := by
        have : r ^ 2 = v ^ 2 + 3 * s ^ 2 := by linarith only [hfac1_eq]
        rw [this, hv_eq, ← hmn_s]; ring
      have hr_lt_C : r < C := by
        have hr_le_r2 : r ≤ r ^ 2 := by nlinarith only [hr]
        have hr_le_r4 : r ≤ r ^ 4 := by nlinarith only [hr_le_r2, hr]
        linarith only [hr_le_r4, hM₂_eq, hM₁_pos, hM_add]
      exact ⟨m, n, r, hm, hn, hr, hr_lt_C, hr_biquad⟩
    · obtain ⟨M₂', hM₂'⟩ := h3M₂; push_cast at hM₂'
      have hcop'₂ : IsCoprime M₁ M₂' := by rw [hM₂'] at hM_cop; exact hM_cop.of_mul_right_right
      have hmul'₂ : M₁ * M₂' = (q₁ ^ 2) ^ 2 := by
        have : 3 * (M₁ * M₂') = 3 * (q₁ ^ 2) ^ 2 := by
          have h3 : M₁ * (3 * M₂') = 3 * q₁ ^ 4 := by rw [← hM₂', hM_mul]
          linarith only [h3]
        linarith only [this]
      obtain ⟨r, s, hr, hs, _, hrs_q₁, hM₁_eq, hM₂'_eq⟩ :=
        pos_coprime_mul_eq_fourth hM₁_pos (by nlinarith only [hM₂', hM₂_pos]) hq₁ hcop'₂ hmul'₂
      have hp_eq : p ^ 2 = 3 * (s ^ 2) ^ 2 - 2 * r ^ 2 * s ^ 2 - (r ^ 2) ^ 2 := by
        have : p ^ 2 + 2 * (r * s) ^ 2 = M₂ - M₁ := by rw [hrs_q₁, hM_sub]
        rw [hM₂', hM₂'_eq, hM₁_eq] at this; linarith only [this]
      exfalso
      have hp4 := (sq_mod4_cases p).resolve_left (by omega) |>.2
      rcases sq_mod4_cases (r ^ 2) with ⟨hr2_0, hr4'⟩ | ⟨hr2_1, hr4'⟩ <;>
        rcases sq_mod4_cases (s ^ 2) with ⟨hs2_0, hs4'⟩ | ⟨hs2_1, hs4'⟩
      · obtain ⟨kr, hkr⟩ : ∃ kr, r ^ 2 = 2 * kr := ⟨r ^ 2 / 2, by omega⟩
        obtain ⟨ks, hks⟩ : ∃ ks, s ^ 2 = 2 * ks := ⟨s ^ 2 / 2, by omega⟩
        rw [hkr, hks] at hp_eq; ring_nf at hp_eq; omega
      · obtain ⟨kr, hkr⟩ : ∃ kr, r ^ 2 = 2 * kr := ⟨r ^ 2 / 2, by omega⟩
        obtain ⟨ks, hks⟩ : ∃ ks, s ^ 2 = 2 * ks + 1 := ⟨s ^ 2 / 2, by omega⟩
        rw [hkr, hks] at hp_eq; ring_nf at hp_eq; omega
      · obtain ⟨kr, hkr⟩ : ∃ kr, r ^ 2 = 2 * kr + 1 := ⟨r ^ 2 / 2, by omega⟩
        obtain ⟨ks, hks⟩ : ∃ ks, s ^ 2 = 2 * ks := ⟨s ^ 2 / 2, by omega⟩
        rw [hkr, hks] at hp_eq; ring_nf at hp_eq; omega
      · obtain ⟨kr, hkr⟩ : ∃ kr, r ^ 2 = 2 * kr + 1 := ⟨r ^ 2 / 2, by omega⟩
        obtain ⟨ks, hks⟩ : ∃ ks, s ^ 2 = 2 * ks + 1 := ⟨s ^ 2 / 2, by omega⟩
        rw [hkr, hks] at hp_eq; ring_nf at hp_eq; omega
  · exfalso
    have h3_dvd_C : (3 : ℤ) ∣ C :=
      hM_add ▸ dvd_add (hd3 ▸ Int.gcd_dvd_left M₁ M₂) (hd3 ▸ Int.gcd_dvd_right M₁ M₂)
    have h3_dvd_sum : (3 : ℤ) ∣ p ^ 2 + 2 * q₁ ^ 2 := hd3 ▸ hd_dvd_sub
    have hq₁_not3 : ¬((3 : ℤ) ∣ q₁) := by
      intro h3q
      have h3p2 : (3 : ℤ) ∣ p ^ 2 := by
        rw [show p ^ 2 = (p ^ 2 + 2 * q₁ ^ 2) - 2 * q₁ ^ 2 by ring]
        exact dvd_sub h3_dvd_sum (dvd_mul_of_dvd_right (dvd_pow h3q (by decide : 2 ≠ 0)) 2)
      rcases Int.isUnit_iff.mp ((hcop₁.pow (m := 2) (n := 2)).isUnit_of_dvd' h3p2
        (dvd_pow h3q (by decide : 2 ≠ 0))) with h | h <;> norm_num at h
    have hp_not3 : ¬((3 : ℤ) ∣ p) := by
      intro h3p
      have h3_2q : (3 : ℤ) ∣ 2 * q₁ ^ 2 := by
        rw [show 2 * q₁ ^ 2 = (p ^ 2 + 2 * q₁ ^ 2) - p ^ 2 by ring]
        exact dvd_sub h3_dvd_sum (dvd_pow h3p (by decide : 2 ≠ 0))
      rcases (Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_or_dvd h3_2q with h32 | h3q2
      · omega
      · rcases Int.isUnit_iff.mp ((hcop₁.pow (m := 2) (n := 2)).isUnit_of_dvd'
          (dvd_pow h3p (by decide : 2 ≠ 0)) h3q2) with h | h <;> norm_num at h
    obtain ⟨kp, hkp⟩ : ∃ kp, p = 3 * kp + p % 3 := ⟨p / 3, by omega⟩
    obtain ⟨kq, hkq⟩ : ∃ kq, q₁ = 3 * kq + q₁ % 3 := ⟨q₁ / 3, by omega⟩
    obtain ⟨kC, hkC⟩ := h3_dvd_C
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with hp1 | hp2 <;>
      rcases (by omega : q₁ % 3 = 1 ∨ q₁ % 3 = 2) with hq1' | hq2' <;>
      { first | rw [hp1] at hkp | rw [hp2] at hkp
        first | rw [hq1'] at hkq | rw [hq2'] at hkq
        rw [hkp, hkq, hkC] at heq₁; ring_nf at heq₁; omega }

private lemma no_pos_biquadratic_111_aux :
    ∀ (n : ℕ) {p q C : ℤ}, C.natAbs ≤ n → 0 < p → 0 < q → 0 < C →
      p ^ 4 + p ^ 2 * q ^ 2 + q ^ 4 = C ^ 2 → False := by
  intro n
  induction n with
  | zero => intro p q C hle _ _ hC _; omega
  | succ n ih =>
      intro p q C hle hp hq hC heq
      set g : ℤ := (Int.gcd p q : ℤ)
      have hg_pos : 0 < g := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left q hp.ne')
      by_cases hg1 : g = 1
      · have hcop : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.mpr (by omega)
        have hnot_both_odd : ¬(p % 2 = 1 ∧ q % 2 = 1) := by
          rintro ⟨hp2, hq2⟩
          have hp4 :=
            (sq_mod4_cases (p ^ 2)).resolve_left (by have := sq_mod2_eq (x := p); omega) |>.2
          have hq4 :=
            (sq_mod4_cases (q ^ 2)).resolve_left (by have := sq_mod2_eq (x := q); omega) |>.2
          have hp2' := (sq_mod4_cases p).resolve_left (by omega) |>.2
          have hq2' := (sq_mod4_cases q).resolve_left (by omega) |>.2
          obtain ⟨kp, hkp⟩ : ∃ kp, p ^ 2 = 4 * kp + 1 := ⟨p ^ 2 / 4, by omega⟩
          obtain ⟨kq, hkq⟩ : ∃ kq, q ^ 2 = 4 * kq + 1 := ⟨q ^ 2 / 4, by omega⟩
          have hpq4 : (p ^ 2 * q ^ 2) % 4 = 1 := by rw [hkp, hkq]; ring_nf; omega
          rw [show p ^ 4 = (p ^ 2) ^ 2 by ring, show q ^ 4 = (q ^ 2) ^ 2 by ring] at heq
          rcases sq_mod4_cases C with ⟨_, hc2⟩ | ⟨_, hc2⟩ <;> omega
        have hnot_both_even : ¬(p % 2 = 0 ∧ q % 2 = 0) := by
          rintro ⟨hp2, hq2⟩
          have h2dvd : (2 : ℤ) ∣ g := Int.dvd_coe_gcd ⟨p / 2, by omega⟩ ⟨q / 2, by omega⟩
          rcases h2dvd with ⟨k, hk⟩; omega
        by_cases hp_odd : p % 2 = 1
        · obtain ⟨m, n', r, hm, hn', hr, hr_lt, hrec⟩ :=
            no_pos_biquadratic_111_step hp hq hC hcop hp_odd (by omega) heq
          have hr_abs : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg hr.le
          have hC_abs : (C.natAbs : ℤ) = C := Int.natAbs_of_nonneg hC.le
          exact ih (by omega) hm hn' hr hrec
        · have hq_odd : q % 2 = 1 := by
            rcases not_and_or.mp hnot_both_even with h | h <;> omega
          obtain ⟨m, n', r, hm, hn', hr, hr_lt, hrec⟩ :=
            no_pos_biquadratic_111_step hq hp hC hcop.symm hq_odd (by omega)
              (by linear_combination heq)
          have hr_abs : (r.natAbs : ℤ) = r := Int.natAbs_of_nonneg hr.le
          have hC_abs : (C.natAbs : ℤ) = C := Int.natAbs_of_nonneg hC.le
          exact ih (by omega) hm hn' hr hrec
      · obtain ⟨p', hp'⟩ := Int.gcd_dvd_left p q
        obtain ⟨q', hq'⟩ := Int.gcd_dvd_right p q
        have hp'_pos : 0 < p' := by nlinarith only [hp', hp, hg_pos]
        have hq'_pos : 0 < q' := by nlinarith only [hq', hq, hg_pos]
        have hg4_dvd : (g ^ 2) ^ 2 ∣ C ^ 2 := ⟨p' ^ 4 + p' ^ 2 * q' ^ 2 + q' ^ 4, by
          have h1 : (g * p') ^ 4 + (g * p') ^ 2 * (g * q') ^ 2 + (g * q') ^ 4 = C ^ 2 := by
            rw [← hp', ← hq', heq]
          linear_combination -h1⟩
        obtain ⟨C', hC'⟩ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hg4_dvd
        have hC'_pos : 0 < C' := by nlinarith only [hC', hC, show (0 : ℤ) < g ^ 2 by positivity]
        have heq' : p' ^ 4 + p' ^ 2 * q' ^ 2 + q' ^ 4 = C' ^ 2 := by
          have : g ^ 4 * (p' ^ 4 + p' ^ 2 * q' ^ 2 + q' ^ 4) = g ^ 4 * C' ^ 2 := by
            have h1 : (g * p') ^ 4 + (g * p') ^ 2 * (g * q') ^ 2 + (g * q') ^ 4 =
                (g ^ 2 * C') ^ 2 := by rw [← hp', ← hq', heq, hC']
            linear_combination h1
          exact mul_left_cancel₀ (pow_ne_zero 4 hg_pos.ne') this
        have hC'_lt : C' < C := by
          have hg2_ge : 2 ≤ g := by omega
          have hg2 : 4 ≤ g ^ 2 := by nlinarith only [hg2_ge]
          nlinarith only [hC', hC'_pos, hg2]
        have hC'_abs : (C'.natAbs : ℤ) = C' := Int.natAbs_of_nonneg hC'_pos.le
        have hC_abs : (C.natAbs : ℤ) = C := Int.natAbs_of_nonneg hC.le
        exact ih (by omega) hp'_pos hq'_pos hC'_pos heq'

/-- Euler's biquadratic impossibility theorem: the equation $p^4 + p^2 q^2 + q^4 = C^2$ has no
solutions in positive integers $p, q, C > 0$. -/
theorem no_pos_biquadratic_111 {p q C : ℤ} (hp : 0 < p) (hq : 0 < q) (hC : 0 < C)
    (heq : p ^ 4 + p ^ 2 * q ^ 2 + q ^ 4 = C ^ 2) : False :=
  no_pos_biquadratic_111_aux C.natAbs le_rfl hp hq hC heq

/-! ### Trivial Selmer Coset Obstruction -/

private lemma trivial_coset_factor_AB {X Y Z W : ℤ} (hY : 0 < Y) (hZ : 0 < Z)
    (hW : 0 < W) (hcop : IsCoprime X Y) (h1 : X ^ 2 + Y ^ 2 = Z ^ 2)
    (h2 : X ^ 2 + 9 * Y ^ 2 = W ^ 2) :
    ∃ (A B : ℤ), 0 < A ∧ 0 < B ∧ A % 2 = 1 ∧ IsCoprime A B ∧
      A * B = Y ∧ Z ^ 2 = (A ^ 2 - 2 * B ^ 2) ^ 2 := by
  have hWZ_diff : W ^ 2 - Z ^ 2 = 8 * Y ^ 2 := by linarith only [h1, h2]
  have hZ_odd : Z % 2 = 1 := by
    rcases sq_mod4_cases X with ⟨hx0, _⟩ | ⟨hx1, _⟩ <;>
      rcases sq_mod4_cases Y with ⟨hy0, _⟩ | ⟨hy1, _⟩ <;>
      rcases sq_mod4_cases Z with ⟨hz0, _⟩ | ⟨hz1, _⟩
    · exfalso
      have h2dvd : (2 : ℤ) ∣ (Int.gcd X Y : ℤ) :=
        Int.dvd_coe_gcd ⟨X / 2, by omega⟩ ⟨Y / 2, by omega⟩
      have hgcd1 : (Int.gcd X Y : ℤ) = 1 := by exact_mod_cast Int.isCoprime_iff_gcd_eq_one.mp hcop
      omega
    all_goals omega
  have hW_odd : W % 2 = 1 := by
    have hz := sq_mod2_eq (x := Z); have hw := sq_mod2_eq (x := W); omega
  set U : ℤ := (W - Z) / 2; set V : ℤ := (W + Z) / 2
  have h2U : 2 * U = W - Z := by omega
  have h2V : 2 * V = W + Z := by omega
  have hVU_sub : V - U = Z := by linarith only [h2U, h2V]
  have hUV_mul : U * V = 2 * Y ^ 2 := by
    have : (2 * U) * (2 * V) = 4 * (2 * Y ^ 2) := by rw [h2U, h2V]; linear_combination hWZ_diff
    linarith only [this]
  have hV_pos : 0 < V := by linarith only [h2V, hW, hZ]
  have hU_pos : 0 < U := by nlinarith only [hUV_mul, show (0 : ℤ) < 2 * Y ^ 2 by positivity, hV_pos]
  have hcop_ZY : IsCoprime Z Y := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    set t : ℤ := (Int.gcd Z Y : ℤ)
    have ht_pos : 0 < t := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left Y hZ.ne')
    have ht_X2 : t ∣ X ^ 2 := by
      rw [show X ^ 2 = Z ^ 2 - Y ^ 2 by linarith only [h1]]
      exact dvd_sub (dvd_pow (Int.gcd_dvd_left Z Y) (by decide : 2 ≠ 0))
        (dvd_pow (Int.gcd_dvd_right Z Y) (by decide : 2 ≠ 0))
    rcases Int.isUnit_iff.mp ((hcop.pow (m := 2) (n := 2)).isUnit_of_dvd' ht_X2
      (dvd_pow (Int.gcd_dvd_right Z Y) (by decide : 2 ≠ 0))) with h | h
    · dsimp only [t] at h; exact_mod_cast h
    · omega
  have hUV_cop : IsCoprime U V := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    set d : ℤ := (Int.gcd U V : ℤ)
    have hd_pos : 0 < d := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left V hU_pos.ne')
    have hd_Z : d ∣ Z := hVU_sub ▸ dvd_sub (Int.gcd_dvd_right U V) (Int.gcd_dvd_left U V)
    have hd_odd : d % 2 = 1 := by
      obtain ⟨k, hk⟩ := hd_Z; exact (mul_mod2_eq_one (by rw [← hk]; exact hZ_odd)).1
    have hd2_dvd : d ^ 2 ∣ 2 * Y ^ 2 := by
      dsimp only [d]; rw [← hUV_mul, sq]
      exact mul_dvd_mul (Int.gcd_dvd_left U V) (Int.gcd_dvd_right U V)
    have hd2_cop2 : IsCoprime (d ^ 2) 2 :=
      (Int.isCoprime_iff_gcd_eq_one.mpr (by
        have hle2 : Int.gcd d 2 ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
        interval_cases hgcd : Int.gcd d 2
        · exact absurd (Nat.gcd_eq_zero_iff.mp hgcd).2 (by decide)
        · rfl
        · exfalso; have h2d : (2 : ℤ) ∣ d := by exact_mod_cast (hgcd ▸ Int.gcd_dvd_left d 2)
          obtain ⟨k, hk⟩ := h2d; omega)).pow_left (m := 2)
    have hd_unit : IsUnit d := (hcop_ZY.pow_right (n := 2)).isUnit_of_dvd' hd_Z
      (dvd_trans (dvd_pow_self d (by decide : 2 ≠ 0)) (hd2_cop2.dvd_of_dvd_mul_left hd2_dvd))
    rcases Int.isUnit_iff.mp hd_unit with h | h
    · dsimp only [d] at h; exact_mod_cast h
    · omega
  have hgcdUV1 : (Int.gcd U V : ℤ) = 1 := by
    exact_mod_cast Int.isCoprime_iff_gcd_eq_one.mp hUV_cop
  have h2_dvd_UV : (2 : ℤ) ∣ U * V := ⟨Y ^ 2, hUV_mul⟩
  rcases (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_or_dvd h2_dvd_UV with h2U | h2V
  · obtain ⟨U', hU'⟩ := h2U; push_cast at hU'
    have hcop' : IsCoprime U' V := by rw [hU'] at hUV_cop; exact hUV_cop.of_mul_left_right
    have hmul' : U' * V = Y ^ 2 := by
      have : 2 * (U' * V) = 2 * Y ^ 2 := by rw [← mul_assoc, ← hU', hUV_mul]
      linarith only [this]
    obtain ⟨ε, B, A, hε, hB, hA, hU'_eq, hV_eq⟩ :=
      int_coprime_mul_eq_sq (by nlinarith only [hU', hU_pos]) hV_pos.ne' hcop' hmul'
    have hε1 : ε = 1 := by rcases hε with rfl | rfl <;> [rfl; nlinarith only [hV_eq, hV_pos, hA]]
    subst hε1; rw [one_mul] at hU'_eq hV_eq
    have hA_odd : A % 2 = 1 := by
      have hV_odd : V % 2 = 1 := by
        rcases (by omega : V % 2 = 0 ∨ V % 2 = 1) with hv0 | hv1
        · exfalso; have := Int.dvd_coe_gcd (a := U) (b := V) ⟨U', hU'⟩ ⟨V / 2, by omega⟩; omega
        · exact hv1
      have := sq_mod2_eq (x := A); omega
    refine ⟨A, B, hA, hB, hA_odd, (isCoprime_of_pow (m := 2) (n := 2) (by decide) (by decide)
        (by rwa [← hU'_eq, ← hV_eq])).symm,
      pos_mul_eq_sq_of_sq hA hY hV_eq (mul_comm U' V ▸ hmul') hU'_eq hB, ?_⟩
    rw [show Z = A ^ 2 - 2 * B ^ 2 by linarith only [hVU_sub, hV_eq, hU', hU'_eq]]
  · obtain ⟨V', hV'⟩ := h2V; push_cast at hV'
    have hcop' : IsCoprime U V' := by rw [hV'] at hUV_cop; exact hUV_cop.of_mul_right_right
    have hmul' : U * V' = Y ^ 2 := by
      have : 2 * (U * V') = 2 * Y ^ 2 := by
        have h2 : U * (2 * V') = 2 * Y ^ 2 := by rw [← hV', hUV_mul]
        linarith only [h2]
      linarith only [this]
    obtain ⟨ε, A, B, hε, hA, hB, hU_eq, hV'_eq⟩ :=
      int_coprime_mul_eq_sq hU_pos.ne' (by nlinarith only [hV', hV_pos]) hcop' hmul'
    have hε1 : ε = 1 := by rcases hε with rfl | rfl <;> [rfl; nlinarith only [hU_eq, hU_pos, hA]]
    subst hε1; rw [one_mul] at hU_eq hV'_eq
    have hA_odd : A % 2 = 1 := by
      have hU_odd : U % 2 = 1 := by
        rcases (by omega : U % 2 = 0 ∨ U % 2 = 1) with hu0 | hu1
        · exfalso; have := Int.dvd_coe_gcd (a := U) (b := V) ⟨U / 2, by omega⟩ ⟨V', hV'⟩; omega
        · exact hu1
      have := sq_mod2_eq (x := A); omega
    refine ⟨A, B, hA, hB, hA_odd,
      isCoprime_of_pow (m := 2) (n := 2) (by decide) (by decide) (by rwa [← hU_eq, ← hV'_eq]),
      pos_mul_eq_sq_of_sq hA hY hU_eq hmul' hV'_eq hB, ?_⟩
    rw [show Z = 2 * B ^ 2 - A ^ 2 by linarith only [hVU_sub, hV', hV'_eq, hU_eq]]; ring

/-- The trivial Selmer coset system $X^2 + Y^2 = Z^2$, $X^2 + 9Y^2 = W^2$ has no solutions in
coprime positive integers $X, Y, Z, W > 0$. -/
theorem no_pos_trivial_coset {X Y Z W : ℤ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hW : 0 < W)
    (hcop : IsCoprime X Y) (h1 : X ^ 2 + Y ^ 2 = Z ^ 2) (h2 : X ^ 2 + 9 * Y ^ 2 = W ^ 2) :
    False := by
  obtain ⟨A, B, hA, hB, hA_odd, hAB_cop, hAB_Y, hZ2_eq⟩ :=
    trivial_coset_factor_AB hY hZ hW hcop h1 h2
  have hX2_fac : (A ^ 2 - B ^ 2) * (A ^ 2 - 4 * B ^ 2) = X ^ 2 := by
    rw [show X ^ 2 = Z ^ 2 - Y ^ 2 by linarith only [h1], hZ2_eq, ← hAB_Y]; ring
  have hf1_ne : A ^ 2 - B ^ 2 ≠ 0 := fun h => by
    rw [h, zero_mul] at hX2_fac; exact pow_ne_zero 2 hX.ne' hX2_fac.symm
  have hf2_ne : A ^ 2 - 4 * B ^ 2 ≠ 0 := fun h => by
    rw [h, mul_zero] at hX2_fac; exact pow_ne_zero 2 hX.ne' hX2_fac.symm
  obtain ⟨ε, C, D, hε, hC, hD, hf1_eq, hf2_eq⟩ := int_mul_eq_sq_gcd hf1_ne hf2_ne hX2_fac
  set g : ℤ := (Int.gcd (A ^ 2 - B ^ 2) (A ^ 2 - 4 * B ^ 2) : ℤ)
  have hg_pos : 0 < g := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ hf1_ne)
  have hg_dvd_3 : g ∣ 3 := by
    obtain ⟨u, v, huv⟩ := hAB_cop.pow (m := 2) (n := 2)
    have hg3B : g ∣ 3 * B ^ 2 := by
      convert dvd_sub (Int.gcd_dvd_left (A ^ 2 - B ^ 2) (A ^ 2 - 4 * B ^ 2))
        (Int.gcd_dvd_right _ _) using 1; ring
    have hg3A : g ∣ 3 * A ^ 2 := by
      convert dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left (A ^ 2 - B ^ 2)
        (A ^ 2 - 4 * B ^ 2)) 4) (Int.gcd_dvd_right _ _) using 1; ring
    convert dvd_add (dvd_mul_of_dvd_right hg3A u) (dvd_mul_of_dvd_right hg3B v) using 1
    linear_combination -3 * huv
  have hg_cases : g = 1 ∨ g = 3 := by
    have hle3 : g ≤ 3 := Int.le_of_dvd (by decide) hg_dvd_3
    interval_cases g <;> simp_all
  rcases hε with rfl | rfl <;> rcases hg_cases with hg1 | hg3
  · rw [hg1, one_mul, one_mul] at hf1_eq hf2_eq
    have hD_odd : D % 2 = 1 := by
      have := sq_mod2_eq (x := A); have := sq_mod2_eq (x := D); omega
    set u₁ : ℤ := (A - D) / 2; set v₁ : ℤ := (A + D) / 2
    have h2u₁ : 2 * u₁ = A - D := (by omega); have h2v₁ : 2 * v₁ = A + D := (by omega)
    have huv₁_mul : u₁ * v₁ = B ^ 2 := by
      have : (2 * u₁) * (2 * v₁) = 4 * B ^ 2 := by
        rw [h2u₁, h2v₁]; have : A ^ 2 - D ^ 2 = 4 * B ^ 2 := by linarith only [hf2_eq]
        linarith only [this]
      linarith only [this]
    have hv₁_pos : 0 < v₁ := by linarith only [h2v₁, hA, hD]
    have hu₁_pos : 0 < u₁ := by nlinarith only [huv₁_mul, hB, hv₁_pos]
    have huv₁_cop : IsCoprime u₁ v₁ := by
      rw [Int.isCoprime_iff_gcd_eq_one]; set t : ℤ := (Int.gcd u₁ v₁ : ℤ)
      have ht_pos : 0 < t := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left v₁ hu₁_pos.ne')
      have ht_A : t ∣ A := by
        rw [← show u₁ + v₁ = A by linarith only [h2u₁, h2v₁]]
        exact dvd_add (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
      rcases Int.isUnit_iff.mp (hAB_cop.pow_right.isUnit_of_dvd' ht_A
        (huv₁_mul ▸ dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) v₁)) with h | h
      · dsimp only [t] at h; exact_mod_cast h
      · omega
    obtain ⟨ε₁, p, q, hε₁, hp, hq, hu₁_eq, hv₁_eq⟩ :=
      int_coprime_mul_eq_sq hu₁_pos.ne' hv₁_pos.ne' huv₁_cop huv₁_mul
    have hε₁1 : ε₁ = 1 := by
      rcases hε₁ with rfl | rfl <;> [rfl; nlinarith only [hu₁_eq, hu₁_pos, hp]]
    subst hε₁1; rw [one_mul] at hu₁_eq hv₁_eq
    have hpq_B : p * q = B := pos_mul_eq_sq_of_sq hp hB hu₁_eq huv₁_mul hv₁_eq hq
    have hA_pq : A = p ^ 2 + q ^ 2 := by linarith only [h2u₁, h2v₁, hu₁_eq, hv₁_eq]
    exact no_pos_biquadratic_111 hp hq hC (by
      rw [show C ^ 2 = A ^ 2 - B ^ 2 by linarith only [hf1_eq], hA_pq, ← hpq_B]; ring)
  · rw [hg3] at hf1_eq hf2_eq; have hA4 := (sq_mod4_cases A).resolve_left (by omega) |>.2
    rcases sq_mod4_cases B with ⟨_, hb2⟩ | ⟨_, hb2⟩ <;>
      rcases sq_mod4_cases C with ⟨_, hc2⟩ | ⟨_, hc2⟩ <;>
      rcases sq_mod4_cases D with ⟨_, hd2⟩ | ⟨_, hd2⟩ <;> omega
  · rw [hg1] at hf2_eq; have hA4 := (sq_mod4_cases A).resolve_left (by omega) |>.2
    rcases sq_mod4_cases D with ⟨_, hd2⟩ | ⟨_, hd2⟩ <;> omega
  · rw [hg3] at hf1_eq hf2_eq
    have hf1' : B ^ 2 - A ^ 2 = 3 * C ^ 2 := by linarith only [hf1_eq]
    have hf2' : 4 * B ^ 2 - A ^ 2 = 3 * D ^ 2 := by linarith only [hf2_eq]
    have hD_odd : D % 2 = 1 := by
      have := sq_mod2_eq (x := A); have := sq_mod2_eq (x := D); omega
    set u₂ : ℤ := (D - A) / 2; set v₂ : ℤ := (D + A) / 2
    have h2u₂ : 2 * u₂ = D - A := (by omega); have h2v₂ : 2 * v₂ = D + A := (by omega)
    have huv₂_mul : u₂ * v₂ = C ^ 2 := by
      have : (2 * u₂) * (2 * v₂) = 4 * C ^ 2 := by
        rw [h2u₂, h2v₂]; have : 3 * (D ^ 2 - A ^ 2) = 3 * (4 * C ^ 2) := by
          linear_combination 4 * hf1' - hf2'
        linarith only [this]
      linarith only [this]
    have hv₂_pos : 0 < v₂ := by linarith only [h2v₂, hD, hA]
    have hu₂_pos : 0 < u₂ := by nlinarith only [huv₂_mul, hC, hv₂_pos]
    have hDB2C2 : D ^ 2 = B ^ 2 + C ^ 2 := by
      have : 3 * D ^ 2 = 3 * (B ^ 2 + C ^ 2) := by linarith only [hf1', hf2']
      linarith only [this]
    have huv₂_cop : IsCoprime u₂ v₂ := by
      rw [Int.isCoprime_iff_gcd_eq_one]; set t : ℤ := (Int.gcd u₂ v₂ : ℤ)
      have ht_pos : 0 < t := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left v₂ hu₂_pos.ne')
      have ht_D : t ∣ D := by
        rw [← show u₂ + v₂ = D by linarith only [h2u₂, h2v₂]]
        exact dvd_add (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
      have ht_A : t ∣ A := by
        rw [← show v₂ - u₂ = A by linarith only [h2u₂, h2v₂]]
        exact dvd_sub (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
      have ht_B2 : t ∣ B ^ 2 := by
        rw [show B ^ 2 = D ^ 2 - C ^ 2 by linarith only [hDB2C2]]
        exact dvd_sub (dvd_pow ht_D (by decide : 2 ≠ 0))
          (huv₂_mul ▸ dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) v₂)
      rcases Int.isUnit_iff.mp (hAB_cop.pow_right.isUnit_of_dvd' ht_A ht_B2) with h | h
      · dsimp only [t] at h; exact_mod_cast h
      · omega
    obtain ⟨ε₂, p, q, hε₂, hp, hq, hu₂_eq, hv₂_eq⟩ :=
      int_coprime_mul_eq_sq hu₂_pos.ne' hv₂_pos.ne' huv₂_cop huv₂_mul
    have hε₂1 : ε₂ = 1 := by
      rcases hε₂ with rfl | rfl <;> [rfl; nlinarith only [hu₂_eq, hu₂_pos, hp]]
    subst hε₂1; rw [one_mul] at hu₂_eq hv₂_eq
    have hpq_C : p * q = C := pos_mul_eq_sq_of_sq hp hC hu₂_eq huv₂_mul hv₂_eq hq
    have hD_pq : D = p ^ 2 + q ^ 2 := by linarith only [h2u₂, h2v₂, hu₂_eq, hv₂_eq]
    exact no_pos_biquadratic_111 hp hq hB (by
      rw [show B ^ 2 = D ^ 2 - C ^ 2 by linarith only [hDB2C2], hD_pq, ← hpq_C]; ring)

/-- Rational form of the trivial Selmer coset obstruction: there are no rationals
$q_1, q_2, q_3 \in \mathbb{Q}$ with $q_1 \neq 0$, $q_1^2 + 1 = q_2^2$, and $q_1^2 + 9 = q_3^2$. -/
theorem no_rat_trivial_coset {q₁ q₂ q₃ : ℚ} (hq₁ : q₁ ≠ 0)
    (h12 : q₁ ^ 2 + 1 = q₂ ^ 2) (h13 : q₁ ^ 2 + 9 = q₃ ^ 2) : False := by
  set a : ℤ := q₁.num; set b : ℤ := (q₁.den : ℤ)
  have hb_pos : 0 < b := Nat.cast_pos.mpr q₁.pos
  have hq₁_eq : q₁ = (a : ℚ) / (b : ℚ) := (Rat.num_div_den q₁).symm
  obtain ⟨Z₀, hZ₀⟩ := int_exists_sq_of_rat_sq (by
    push_cast; rw [mul_pow, ← h12, hq₁_eq]; field_simp :
      (q₂ * (b : ℚ)) ^ 2 = ((a ^ 2 + b ^ 2 : ℤ) : ℚ))
  obtain ⟨W₀, hW₀⟩ := int_exists_sq_of_rat_sq (by
    push_cast; rw [mul_pow, ← h13, hq₁_eq]; field_simp :
      (q₃ * (b : ℚ)) ^ 2 = ((a ^ 2 + 9 * b ^ 2 : ℤ) : ℚ))
  have hZ_pos : 0 < Z₀.natAbs := Int.natAbs_pos.mpr fun h => by
    simp [h] at hZ₀; nlinarith only [hZ₀, hb_pos, sq_nonneg a]
  have hW_pos : 0 < W₀.natAbs := Int.natAbs_pos.mpr fun h => by
    simp [h] at hW₀; nlinarith only [hW₀, hb_pos, sq_nonneg a]
  refine no_pos_trivial_coset (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq₁)))
    hb_pos (Nat.cast_pos.mpr hZ_pos) (Nat.cast_pos.mpr hW_pos)
    (Int.isCoprime_iff_gcd_eq_one.mpr q₁.reduced) ?_ ?_
  · have ha2 := Int.natAbs_sq a; have hz2 := Int.natAbs_sq Z₀; linarith only [ha2, hz2, hZ₀]
  · have ha2 := Int.natAbs_sq a; have hw2 := Int.natAbs_sq W₀; linarith only [ha2, hw2, hW₀]

/-! ### Non-Trivial Selmer Coset Obstruction $(\varepsilon, \alpha, \beta) = (1, 1, 0)$ -/

/-- The Selmer coset system $z_1^2 + b^2 = 2 z_2^2$, $z_1^2 + 9 b^2 = 2 z_3^2$ has no solutions
in positive integers $b, z_1, z_2, z_3 > 0$ with $\gcd(z_1, b) = 1$. -/
theorem no_pos_coset_110 {b z₁ z₂ z₃ : ℤ} (hb : 0 < b) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hz₃ : 0 < z₃) (hcop_zb : IsCoprime z₁ b)
    (heq1 : z₁ ^ 2 + b ^ 2 = 2 * z₂ ^ 2) (heq9 : z₁ ^ 2 + 9 * b ^ 2 = 2 * z₃ ^ 2) : False := by
  have hbz₁_odd : b % 2 = 1 ∧ z₁ % 2 = 1 := by
    rcases sq_mod4_cases b with ⟨hb0, _⟩ | ⟨hb1, _⟩ <;>
      rcases sq_mod4_cases z₁ with ⟨hz10, _⟩ | ⟨hz11, _⟩
    · have h2dvd : (2 : ℤ) ∣ (Int.gcd z₁ b : ℤ) :=
        Int.dvd_coe_gcd ⟨z₁ / 2, by omega⟩ ⟨b / 2, by omega⟩
      have hgcd1 : (Int.gcd z₁ b : ℤ) = 1 := by
        exact_mod_cast Int.isCoprime_iff_gcd_eq_one.mp hcop_zb
      omega
    all_goals omega
  have hz₂_odd : z₂ % 2 = 1 := by
    have := (sq_mod4_cases b).resolve_left (by omega)
    have := (sq_mod4_cases z₁).resolve_left (by omega)
    rcases sq_mod4_cases z₂ with ⟨_, h0⟩ | ⟨h1, _⟩ <;> omega
  have hz₃_odd : z₃ % 2 = 1 := by
    have := (sq_mod4_cases b).resolve_left (by omega)
    have := (sq_mod4_cases z₁).resolve_left (by omega)
    rcases sq_mod4_cases z₃ with ⟨_, h0⟩ | ⟨h1, _⟩ <;> omega
  set u : ℤ := (z₃ - z₂) / 2; set v : ℤ := (z₃ + z₂) / 2
  have h2u : 2 * u = z₃ - z₂ := by omega
  have h2v : 2 * v = z₃ + z₂ := by omega
  have huv_mul : u * v = b ^ 2 := by
    have : (2 * u) * (2 * v) = 4 * b ^ 2 := by rw [h2u, h2v]; linarith only [heq1, heq9]
    linarith only [this]
  have hv_pos : 0 < v := by linarith only [h2v, hz₂, hz₃]
  have hu_pos : 0 < u := by nlinarith only [huv_mul, hb, hv_pos]
  have huv_cop : IsCoprime u v := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    set d : ℤ := (Int.gcd u v : ℤ)
    have hd_pos : 0 < d := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left v hu_pos.ne')
    have hd_z2 : d ∣ z₂ := by
      rw [← show v - u = z₂ by linarith only [h2u, h2v]]
      exact dvd_sub (Int.gcd_dvd_right u v) (Int.gcd_dvd_left u v)
    have hd_z3 : d ∣ z₃ := by
      rw [← show v + u = z₃ by linarith only [h2u, h2v]]
      exact dvd_add (Int.gcd_dvd_right u v) (Int.gcd_dvd_left u v)
    have hd_8b2 : d ∣ 8 * b ^ 2 := by
      rw [show 8 * b ^ 2 = 2 * z₃ ^ 2 - 2 * z₂ ^ 2 by linarith only [heq1, heq9]]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow hd_z3 (by decide : 2 ≠ 0)) 2)
        (dvd_mul_of_dvd_right (dvd_pow hd_z2 (by decide : 2 ≠ 0)) 2)
    have hd_8z1 : d ∣ 8 * z₁ ^ 2 := by
      rw [show 8 * z₁ ^ 2 = 9 * (2 * z₂ ^ 2) - 2 * z₃ ^ 2 by linarith only [heq1, heq9]]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_pow hd_z2 (by decide : 2 ≠ 0)) 2) 9)
        (dvd_mul_of_dvd_right (dvd_pow hd_z3 (by decide : 2 ≠ 0)) 2)
    have hd_8 : d ∣ 8 := by
      obtain ⟨r, s, hrs⟩ := hcop_zb.pow (m := 2) (n := 2)
      have : d ∣ r * (8 * z₁ ^ 2) + s * (8 * b ^ 2) :=
        dvd_add (dvd_mul_of_dvd_right hd_8z1 r) (dvd_mul_of_dvd_right hd_8b2 s)
      convert this using 1; linear_combination -8 * hrs
    have hd_odd : d % 2 = 1 := by
      obtain ⟨k, hk⟩ := hd_z2; exact (mul_mod2_eq_one (by rw [← hk]; exact hz₂_odd)).1
    have hle8 : d ≤ 8 := Int.le_of_dvd (by decide) hd_8
    interval_cases hd : d
    · exact_mod_cast (show ((Int.gcd u v : ℕ) : ℤ) = 1 from hd)
    all_goals omega
  obtain ⟨ε, p, q, hε, hp, hq, hu_eq, hv_eq⟩ :=
    int_coprime_mul_eq_sq hu_pos.ne' hv_pos.ne' huv_cop huv_mul
  have hε1 : ε = 1 := by rcases hε with rfl | rfl <;> [rfl; nlinarith only [hu_eq, hu_pos, hp]]
  subst hε1; rw [one_mul] at hu_eq hv_eq
  have hpq_b : p * q = b := pos_mul_eq_sq_of_sq hp hb hu_eq huv_mul hv_eq hq
  have hpq_cop : IsCoprime p q :=
    isCoprime_of_pow (m := 2) (n := 2) (by decide) (by decide) (by rwa [← hu_eq, ← hv_eq])
  have hpq_odd : p % 2 = 1 ∧ q % 2 = 1 := mul_mod2_eq_one (hpq_b ▸ hbz₁_odd.1)
  have hz₂_eq : z₂ = q ^ 2 - p ^ 2 := by linarith only [h2u, h2v, hu_eq, hv_eq]
  have hfac_z1 : (2 * q ^ 2 - p ^ 2) * (q ^ 2 - 2 * p ^ 2) = z₁ ^ 2 := by
    have : z₁ ^ 2 = 2 * (q ^ 2 - p ^ 2) ^ 2 - (p * q) ^ 2 := by
      rw [← hz₂_eq, hpq_b]; linarith only [heq1]
    linear_combination -this
  have hA_ne : 2 * q ^ 2 - p ^ 2 ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hfac_z1; exact hz₁.ne' (sq_eq_zero_iff.mp hfac_z1.symm)
  have hB_ne : q ^ 2 - 2 * p ^ 2 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hfac_z1; exact hz₁.ne' (sq_eq_zero_iff.mp hfac_z1.symm)
  have hAB_cop : IsCoprime (2 * q ^ 2 - p ^ 2) (q ^ 2 - 2 * p ^ 2) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    set k : ℤ := (Int.gcd (2 * q ^ 2 - p ^ 2) (q ^ 2 - 2 * p ^ 2) : ℤ)
    have hk_pos : 0 < k := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left _ hA_ne)
    have hk_3q : k ∣ 3 * q ^ 2 := by
      convert dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left (2 * q ^ 2 - p ^ 2)
        (q ^ 2 - 2 * p ^ 2)) 2) (Int.gcd_dvd_right _ _) using 1; ring
    have hk_3p : k ∣ 3 * p ^ 2 := by
      convert dvd_sub (Int.gcd_dvd_left (2 * q ^ 2 - p ^ 2) (q ^ 2 - 2 * p ^ 2))
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) 2) using 1; ring
    have hk_3 : k ∣ 3 := by
      obtain ⟨r, s, hrs⟩ := hpq_cop.pow (m := 2) (n := 2)
      have : k ∣ r * (3 * p ^ 2) + s * (3 * q ^ 2) :=
        dvd_add (dvd_mul_of_dvd_right hk_3p r) (dvd_mul_of_dvd_right hk_3q s)
      convert this using 1; linear_combination -3 * hrs
    have hle3 : k ≤ 3 := Int.le_of_dvd (by decide) hk_3
    interval_cases hk : k
    · exact_mod_cast (show ((Int.gcd (2 * q ^ 2 - p ^ 2) (q ^ 2 - 2 * p ^ 2) : ℕ) : ℤ) = 1 from hk)
    · omega
    · exfalso
      have h3B : (3 : ℤ) ∣ q ^ 2 - 2 * p ^ 2 :=
        (show ((Int.gcd (2 * q ^ 2 - p ^ 2) (q ^ 2 - 2 * p ^ 2) : ℕ) : ℤ) = 3 from hk) ▸
          Int.gcd_dvd_right _ _
      obtain ⟨c, hc⟩ := h3B
      rcases sq_mod3_cases p with ⟨hp0, hp3⟩ | ⟨_, hp3⟩ <;>
        rcases sq_mod3_cases q with ⟨hq0, hq3⟩ | ⟨_, hq3⟩
      · have hunit3 : IsUnit (3 : ℤ) :=
          hpq_cop.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hp0) (Int.dvd_of_emod_eq_zero hq0)
        rcases Int.isUnit_iff.mp hunit3 with h | h <;> omega
      all_goals omega
  obtain ⟨ε', m, n, hε', hm, hn, hA_eq, hB_eq⟩ :=
    int_coprime_mul_eq_sq hA_ne hB_ne hAB_cop hfac_z1
  have hp4 := (sq_mod4_cases p).resolve_left (by omega) |>.2
  have hq4 := (sq_mod4_cases q).resolve_left (by omega) |>.2
  rcases hε' with rfl | rfl
  · rcases sq_mod4_cases n with ⟨_, hn4⟩ | ⟨_, hn4⟩ <;> omega
  · rcases sq_mod4_cases m with ⟨_, hm4⟩ | ⟨_, hm4⟩ <;> omega

end Papers.arxiv_2510_07643

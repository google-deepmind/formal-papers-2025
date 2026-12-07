module

public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2510_07643.Defs

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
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
# Elementary Arithmetic, Modular, and Valuation Helpers

This module collects shared modular arithmetic, square/GCD factorization, prime-power valuation,
and basic $(\star)$-equation divisibility lemmas used across the formalization of Valery Asiryan,
*On the Irreducibility of the Cuboid Polynomial $P_{a,u}(t)$* (`arXiv:2510.07643v2`), under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_07643

/-! ### Modular Arithmetic Helpers -/

/-- For any integer $x$, $x^2 \equiv x \pmod{2}$. -/
lemma sq_mod2_eq {x : ℤ} : x ^ 2 % 2 = x % 2 := by
  obtain ⟨k, hk⟩ : ∃ k, x = 2 * k + x % 2 := ⟨x / 2, by omega⟩
  rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h | h <;> { rw [hk, h]; ring_nf; omega }

/-- If $ab \equiv 1 \pmod{2}$, then both $a$ and $b$ are odd. -/
lemma mul_mod2_eq_one {a b : ℤ} (h : (a * b) % 2 = 1) : a % 2 = 1 ∧ b % 2 = 1 := by
  obtain ⟨ka, hka⟩ : ∃ ka, a = 2 * ka + a % 2 := ⟨a / 2, by omega⟩
  obtain ⟨kb, hkb⟩ : ∃ kb, b = 2 * kb + b % 2 := ⟨b / 2, by omega⟩
  rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha | ha <;>
    rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb | hb <;>
    { rw [hka, hkb, ha, hb] at h; ring_nf at h; omega }

/-- Dichotomy for $x^2 \bmod 4$ according to the parity of $x$. -/
lemma sq_mod4_cases (x : ℤ) :
    (x % 2 = 0 ∧ x ^ 2 % 4 = 0) ∨ (x % 2 = 1 ∧ x ^ 2 % 4 = 1) := by
  obtain ⟨k, hk⟩ : ∃ k, x = 2 * k + x % 2 := ⟨x / 2, by omega⟩
  rcases (by omega : x % 2 = 0 ∨ x % 2 = 1) with h | h
  · left; exact ⟨h, by rw [hk, h]; ring_nf; omega⟩
  · right; exact ⟨h, by rw [hk, h]; ring_nf; omega⟩

/-- Every odd integer satisfies $x^2 \equiv 1 \pmod{8}$. -/
lemma odd_sq_mod8 {x : ℤ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + k % 2 := ⟨k / 2, by omega⟩
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h <;> { rw [hk, hm, h]; ring_nf; omega }

/-- Possible residues of an integer square modulo $8$. -/
lemma sq_mod8_cases (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  obtain ⟨k, hk⟩ : ∃ k, x = 4 * k + x % 4 := ⟨x / 4, by omega⟩
  rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h
  · left; rw [hk, h]; ring_nf; omega
  · right; left; rw [hk, h]; ring_nf; omega
  · right; right; rw [hk, h]; ring_nf; omega
  · right; left; rw [hk, h]; ring_nf; omega

/-- Every odd integer satisfies $x^2 \equiv 1 \text{ or } 9 \pmod{16}$. -/
lemma odd_sq_mod16_cases {x : ℤ} (hx : x % 2 = 1) : x ^ 2 % 16 = 1 ∨ x ^ 2 % 16 = 9 := by
  obtain ⟨k, hk⟩ : ∃ k, x = 8 * k + x % 8 := ⟨x / 8, by omega⟩
  rcases (by omega : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7) with h | h | h | h
  · left; rw [hk, h]; ring_nf; omega
  · right; rw [hk, h]; ring_nf; omega
  · right; rw [hk, h]; ring_nf; omega
  · left; rw [hk, h]; ring_nf; omega

/-- Dichotomy for $x^2 \bmod 3$ according to divisibility of $x$ by $3$. -/
lemma sq_mod3_cases (x : ℤ) :
    (x % 3 = 0 ∧ x ^ 2 % 3 = 0) ∨ (x % 3 ≠ 0 ∧ x ^ 2 % 3 = 1) := by
  obtain ⟨k, hk⟩ : ∃ k, x = 3 * k + x % 3 := ⟨x / 3, by omega⟩
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h | h | h
  · left; exact ⟨h, by rw [hk, h]; ring_nf; omega⟩
  · right; exact ⟨by omega, by rw [hk, h]; ring_nf; omega⟩
  · right; exact ⟨by omega, by rw [hk, h]; ring_nf; omega⟩

/-! ### Rational and Integer Square/GCD Factorization Helpers -/

/-- If a rational square $q^2$ equals an integer $N$, then $N$ is an integer square. -/
lemma int_exists_sq_of_rat_sq {q : ℚ} {N : ℤ} (hq : q ^ 2 = (N : ℚ)) : ∃ M : ℤ, M ^ 2 = N := by
  set a : ℤ := q.num; set b : ℤ := (q.den : ℤ)
  have hb_pos : 0 < b := Nat.cast_pos.mpr q.pos
  have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast hb_pos.ne'
  have hq_eq : q = (a : ℚ) / (b : ℚ) := (Rat.num_div_den q).symm
  have hrat : (a : ℚ) ^ 2 = (N * b ^ 2 : ℤ) := by
    rw [hq_eq, div_pow] at hq
    have h1 : (a : ℚ) ^ 2 = (N : ℚ) * (b : ℚ) ^ 2 := (div_eq_iff (pow_ne_zero 2 hb_ne)).mp hq
    push_cast; exact h1
  have hint : a ^ 2 = N * b ^ 2 := by exact_mod_cast hrat
  have hcop : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr q.reduced
  have hunit : IsUnit (b ^ 2) :=
    (hcop.pow (m := 2) (n := 2)).isUnit_of_dvd' ⟨N, by linarith only [hint]⟩ dvd_rfl
  have hb1 : b = 1 := by rcases Int.isUnit_iff.mp hunit with h | h <;> nlinarith only [h, hb_pos]
  exact ⟨a, by rw [hb1, one_pow, mul_one] at hint; exact hint⟩

/-- Commutativity of $\gcd$ with squaring on $\mathbb{N}$. -/
lemma nat_gcd_sq (x y : ℕ) : (Nat.gcd x y) ^ 2 = Nat.gcd (x ^ 2) (y ^ 2) := by
  set g := Nat.gcd x y
  rcases eq_or_ne g 0 with hg0 | hg
  · simp [g, Nat.eq_zero_of_gcd_eq_zero_left hg0, Nat.eq_zero_of_gcd_eq_zero_right hg0]
  · obtain ⟨x₁, hx₁⟩ := Nat.gcd_dvd_left x y; obtain ⟨y₁, hy₁⟩ := Nat.gcd_dvd_right x y
    have hcop1 : Nat.Coprime x₁ y₁ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hmul_eq : g * Nat.gcd x₁ y₁ = g * 1 := by
        rw [← Nat.gcd_mul_left, ← hx₁, ← hy₁, mul_one]
      exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hg) hmul_eq
    have hcop2 : Nat.Coprime (x₁ ^ 2) (y₁ ^ 2) := hcop1.pow 2 2
    rw [show x ^ 2 = g ^ 2 * x₁ ^ 2 by rw [hx₁]; ring,
      show y ^ 2 = g ^ 2 * y₁ ^ 2 by rw [hy₁]; ring, Nat.gcd_mul_left, hcop2.gcd_eq_one, mul_one]

/-- Coprime natural numbers whose product is a square are individually squares. -/
lemma nat_coprime_mul_eq_sq {a b c : ℕ} (hcop : Nat.Coprime a b) (hmul : a * b = c ^ 2) :
    (∃ r : ℕ, a = r ^ 2) ∧ (∃ s : ℕ, b = s ^ 2) := by
  refine ⟨⟨Nat.gcd a c, ?_⟩, ⟨Nat.gcd b c, ?_⟩⟩
  · apply Nat.dvd_antisymm
    · have h1 : a ∣ Nat.gcd (a ^ 2) (c ^ 2) :=
        Nat.dvd_gcd (dvd_pow_self a (by decide)) ⟨b, hmul.symm⟩
      rwa [← nat_gcd_sq] at h1
    · have h1 : (Nat.gcd a c) ^ 2 ∣ Nat.gcd (a * a) (a * b) := by rw [← sq a, hmul, nat_gcd_sq]
      rwa [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at h1
  · apply Nat.dvd_antisymm
    · have h1 : b ∣ Nat.gcd (b ^ 2) (c ^ 2) :=
        Nat.dvd_gcd (dvd_pow_self b (by decide)) ⟨a, by rw [mul_comm, hmul]⟩
      rwa [← nat_gcd_sq] at h1
    · have h1 : (Nat.gcd b c) ^ 2 ∣ Nat.gcd (b * b) (b * a) := by
        rw [← sq b, mul_comm b a, hmul, nat_gcd_sq]
      rwa [Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one] at h1

/-- If positive powers $x^m$ and $y^n$ are coprime in $\mathbb{Z}$, then $x$ and $y$ are
coprime. -/
lemma isCoprime_of_pow {x y : ℤ} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : IsCoprime (x ^ m) (y ^ n)) : IsCoprime x y := by
  rcases Nat.exists_eq_succ_of_ne_zero hm with ⟨m', rfl⟩
  rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨n', rfl⟩
  obtain ⟨a, b, hab⟩ := h; rw [pow_succ', pow_succ'] at hab
  exact ⟨a * x ^ m', b * y ^ n', by linear_combination hab⟩

/-- Coprime nonzero integers $A, B$ with $AB = C^2$ factor as $\varepsilon z_1^2, \varepsilon z_2^2$
for a shared sign $\varepsilon \in \{\pm 1\}$ and positive integers $z_1, z_2$. -/
lemma int_coprime_mul_eq_sq {A B C : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (hcop : IsCoprime A B)
    (hmul : A * B = C ^ 2) :
    ∃ (ε z₁ z₂ : ℤ), (ε = 1 ∨ ε = -1) ∧ 0 < z₁ ∧ 0 < z₂ ∧ A = ε * z₁ ^ 2 ∧ B = ε * z₂ ^ 2 := by
  have hncop : Nat.Coprime A.natAbs B.natAbs :=
    Nat.coprime_iff_gcd_eq_one.mpr (Int.isCoprime_iff_gcd_eq_one.mp hcop)
  have hnmul : A.natAbs * B.natAbs = C.natAbs ^ 2 := by rw [← Int.natAbs_mul, hmul, Int.natAbs_pow]
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := nat_coprime_mul_eq_sq hncop hnmul
  have hr_pos : 0 < (r : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h => by simp [h, hA] at hr)
  have hs_pos : 0 < (s : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h => by simp [h, hB] at hs)
  have hAabs : (A.natAbs : ℤ) = (r : ℤ) ^ 2 := by exact_mod_cast hr
  have hBabs : (B.natAbs : ℤ) = (s : ℤ) ^ 2 := by exact_mod_cast hs
  have hC_ne : C ≠ 0 := fun hC => by simp [hC, hA, hB] at hmul
  have hAB_pos : 0 < A * B := by rw [hmul]; exact sq_pos_of_ne_zero hC_ne
  by_cases hA_pos : 0 < A
  · have hB_pos : 0 < B := by nlinarith only [hAB_pos, hA_pos]
    refine ⟨1, r, s, Or.inl rfl, hr_pos, hs_pos, ?_, ?_⟩
    · rw [one_mul, ← hAabs, Int.natAbs_of_nonneg hA_pos.le]
    · rw [one_mul, ← hBabs, Int.natAbs_of_nonneg hB_pos.le]
  · have hA_neg : A < 0 := lt_of_le_of_ne (not_lt.mp hA_pos) hA
    have hB_neg : B < 0 := by nlinarith only [hAB_pos, hA_neg]
    refine ⟨-1, r, s, Or.inr rfl, hr_pos, hs_pos, ?_, ?_⟩
    · have := Int.ofNat_natAbs_of_nonpos hA_neg.le; linarith only [this, hAabs]
    · have := Int.ofNat_natAbs_of_nonpos hB_neg.le; linarith only [this, hBabs]

/-- Nonzero integers $A, B$ with $AB = C^2$ factor as $\varepsilon g z_1^2, \varepsilon g z_2^2$
where $g = \gcd(A, B)$. -/
lemma int_mul_eq_sq_gcd {A B C : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (hmul : A * B = C ^ 2) :
    ∃ (ε z₁ z₂ : ℤ), (ε = 1 ∨ ε = -1) ∧ 0 < z₁ ∧ 0 < z₂ ∧
      A = ε * (Int.gcd A B : ℤ) * z₁ ^ 2 ∧ B = ε * (Int.gcd A B : ℤ) * z₂ ^ 2 := by
  set g : ℤ := (Int.gcd A B : ℤ)
  have hg_pos : 0 < g := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left B hA)
  obtain ⟨A₁, hA₁⟩ := Int.gcd_dvd_left A B; obtain ⟨B₁, hB₁⟩ := Int.gcd_dvd_right A B
  have hA₁_ne : A₁ ≠ 0 := fun h => by simp [h, hA] at hA₁
  have hB₁_ne : B₁ ≠ 0 := fun h => by simp [h, hB] at hB₁
  have hcop₁ : IsCoprime A₁ B₁ := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hg_eq : Int.gcd (g * A₁) (g * B₁) = Int.gcd A B := by dsimp only [g]; rw [← hA₁, ← hB₁]
    rw [Int.gcd_mul_left, Int.natAbs_natCast] at hg_eq
    exact Nat.eq_of_mul_eq_mul_left (Int.gcd_pos_of_ne_zero_left B hA)
      (hg_eq.trans (mul_one _).symm)
  have hg2_dvd : g ^ 2 ∣ C ^ 2 := ⟨A₁ * B₁, by
    have h1 : (g * A₁) * (g * B₁) = C ^ 2 := by rw [← hA₁, ← hB₁, hmul]
    linear_combination -h1⟩
  obtain ⟨C₁, hC₁⟩ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hg2_dvd
  have hmul₁ : A₁ * B₁ = C₁ ^ 2 := by
    have : g ^ 2 * (A₁ * B₁) = g ^ 2 * C₁ ^ 2 := by
      calc g ^ 2 * (A₁ * B₁) = (g * A₁) * (g * B₁) := by ring
        _ = A * B := by rw [← hA₁, ← hB₁]
        _ = C ^ 2 := hmul
        _ = (g * C₁) ^ 2 := by rw [hC₁]
        _ = g ^ 2 * C₁ ^ 2 := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hg_pos.ne') this
  obtain ⟨ε, z₁, z₂, hε, hz₁, hz₂, hA₁_eq, hB₁_eq⟩ :=
    int_coprime_mul_eq_sq hA₁_ne hB₁_ne hcop₁ hmul₁
  exact ⟨ε, z₁, z₂, hε, hz₁, hz₂, by rw [hA₁, hA₁_eq]; ring, by rw [hB₁, hB₁_eq]; ring⟩

/-- Positive square-root cancellation: if $A = B^2$, $B' = C^2$, and $AB' = Y^2$ with
$B, C, Y > 0$, then $BC = Y$. -/
lemma pos_mul_eq_sq_of_sq {A B B' C Y : ℤ} (hB : 0 < B) (hY : 0 < Y)
    (h1 : A = B ^ 2) (h2 : A * B' = Y ^ 2) (h3 : B' = C ^ 2) (hC : 0 < C) : B * C = Y := by
  have hsq : (B * C) ^ 2 = Y ^ 2 := by
    calc (B * C) ^ 2 = B ^ 2 * C ^ 2 := by ring
      _ = A * B' := by rw [← h1, ← h3]
      _ = Y ^ 2 := h2
  nlinarith only [hsq, mul_pos hB hC, hY]

/-- Coprime positive integers $A, B$ with $AB = q^4$ are fourth powers $r^4, s^4$ of coprime
positive integers $r, s$ satisfying $rs = q$. -/
lemma pos_coprime_mul_eq_fourth {A B q : ℤ} (hA : 0 < A) (hB : 0 < B) (hq : 0 < q)
    (hcop : IsCoprime A B) (hmul : A * B = (q ^ 2) ^ 2) :
    ∃ r s : ℤ, 0 < r ∧ 0 < s ∧ IsCoprime r s ∧ r * s = q ∧ A = r ^ 4 ∧ B = s ^ 4 := by
  obtain ⟨ε, r₂, s₂, hε, hr₂, hs₂, hA_eq, hB_eq⟩ := int_coprime_mul_eq_sq hA.ne' hB.ne' hcop hmul
  have hε1 : ε = 1 := by rcases hε with rfl | rfl <;> [rfl; nlinarith only [hA_eq, hA, hr₂]]
  subst hε1; rw [one_mul] at hA_eq hB_eq
  have hrs_eq : r₂ * s₂ = q ^ 2 := pos_mul_eq_sq_of_sq hr₂ (by positivity) hA_eq hmul hB_eq hs₂
  have hcop_rs : IsCoprime r₂ s₂ :=
    isCoprime_of_pow (m := 2) (n := 2) (by decide) (by decide) (by rwa [← hA_eq, ← hB_eq])
  obtain ⟨ε', r, s, hε', hr, hs, hr₂_eq, hs₂_eq⟩ :=
    int_coprime_mul_eq_sq hr₂.ne' hs₂.ne' hcop_rs hrs_eq
  have hε'1 : ε' = 1 := by rcases hε' with rfl | rfl <;> [rfl; nlinarith only [hr₂_eq, hr₂, hr]]
  subst hε'1; rw [one_mul] at hr₂_eq hs₂_eq
  refine ⟨r, s, hr, hs,
    isCoprime_of_pow (m := 2) (n := 2) (by decide) (by decide) (by rwa [← hr₂_eq, ← hs₂_eq]),
    pos_mul_eq_sq_of_sq hr hq hr₂_eq hrs_eq hs₂_eq hs,
    by rw [hA_eq, hr₂_eq]; ring, by rw [hB_eq, hs₂_eq]; ring⟩

/-- Coprime nonzero integers $X, Y$ satisfying $XY = \varepsilon g Z^2$ ($g > 0$,
$\varepsilon \in \{\pm 1\}$) factor into signed square multiples of complementary positive divisors
$g_1 g_2 = g$. -/
lemma coprime_mul_eq_pm_sq_mul_sq {X Y Z g ε : ℤ} (hX : X ≠ 0) (hY : Y ≠ 0)
    (hcop : IsCoprime X Y) (hg : 0 < g) (hε : ε = 1 ∨ ε = -1) (hmul : X * Y = ε * g * Z ^ 2) :
    ∃ (g₁ g₂ a₀ b₀ : ℤ) (ε₁ ε₂ : ℤ),
      0 < g₁ ∧ 0 < g₂ ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
      g₁ * g₂ = g ∧ X = ε₁ * g₁ * a₀ ^ 2 ∧ Y = ε₂ * g₂ * b₀ ^ 2 := by
  set g₁ : ℤ := (Int.gcd X g : ℤ); set g₂ : ℤ := (Int.gcd Y g : ℤ)
  have hg₁_pos : 0 < g₁ := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left g hX)
  have hg₂_pos : 0 < g₂ := Nat.cast_pos.mpr (Int.gcd_pos_of_ne_zero_left g hY)
  have hg₁₂_cop : IsCoprime g₁ g₂ :=
    (hcop.of_isCoprime_of_dvd_left (Int.gcd_dvd_left X g)).of_isCoprime_of_dvd_right
      (Int.gcd_dvd_left Y g)
  have hg_dvd_XY : g ∣ X * Y := ⟨ε * Z ^ 2, by linear_combination hmul⟩
  have hg₁₂_dvd_g : g₁ * g₂ ∣ g := hg₁₂_cop.mul_dvd (Int.gcd_dvd_right X g) (Int.gcd_dvd_right Y g)
  obtain ⟨X', hX'⟩ := Int.gcd_dvd_left X g; obtain ⟨Y', hY'⟩ := Int.gcd_dvd_left Y g
  have hX'_ne : X' ≠ 0 := fun h => by simp [h, hX] at hX'
  have hY'_ne : Y' ≠ 0 := fun h => by simp [h, hY] at hY'
  have hcop_X'Y' : IsCoprime X' Y' :=
    (hcop.of_isCoprime_of_dvd_left ⟨g₁, by rw [mul_comm]; exact hX'⟩).of_isCoprime_of_dvd_right
      ⟨g₂, by rw [mul_comm]; exact hY'⟩
  have hg_dvd_g₁₂ : g ∣ g₁ * g₂ := by
    have hb1 : g₁ = X * Int.gcdA X g + g * Int.gcdB X g := Int.gcd_eq_gcd_ab X g
    have hb2 : g₂ = Y * Int.gcdA Y g + g * Int.gcdB Y g := Int.gcd_eq_gcd_ab Y g
    obtain ⟨qxy, hqxy⟩ := hg_dvd_XY
    refine ⟨qxy * Int.gcdA X g * Int.gcdA Y g + X * Int.gcdA X g * Int.gcdB Y g +
      Int.gcdB X g * Y * Int.gcdA Y g + g * Int.gcdB X g * Int.gcdB Y g, ?_⟩
    calc g₁ * g₂ = (X * Int.gcdA X g + g * Int.gcdB X g) *
          (Y * Int.gcdA Y g + g * Int.gcdB Y g) := by rw [hb1, hb2]
      _ = (X * Y) * (Int.gcdA X g * Int.gcdA Y g) +
          g * (X * Int.gcdA X g * Int.gcdB Y g + Int.gcdB X g * Y * Int.gcdA Y g +
            g * Int.gcdB X g * Int.gcdB Y g) := by ring
      _ = g * (qxy * Int.gcdA X g * Int.gcdA Y g + X * Int.gcdA X g * Int.gcdB Y g +
            Int.gcdB X g * Y * Int.gcdA Y g + g * Int.gcdB X g * Int.gcdB Y g) := by
          rw [hqxy]; ring
  have hg₁₂_eq : g₁ * g₂ = g :=
    Int.dvd_antisymm (mul_pos hg₁_pos hg₂_pos).le hg.le hg₁₂_dvd_g hg_dvd_g₁₂
  have hXY'_mul : X' * Y' = ε * Z ^ 2 := by
    have : g * (X' * Y') = g * (ε * Z ^ 2) := by
      calc g * (X' * Y') = (g₁ * g₂) * (X' * Y') := by rw [hg₁₂_eq]
        _ = (g₁ * X') * (g₂ * Y') := by ring
        _ = X * Y := by dsimp only [g₁, g₂]; rw [← hX', ← hY']
        _ = g * (ε * Z ^ 2) := by linear_combination hmul
    exact mul_left_cancel₀ hg.ne' this
  have hncop : Nat.Coprime X'.natAbs Y'.natAbs :=
    Nat.coprime_iff_gcd_eq_one.mpr (Int.isCoprime_iff_gcd_eq_one.mp hcop_X'Y')
  have hnmul : X'.natAbs * Y'.natAbs = Z.natAbs ^ 2 := by
    rw [← Int.natAbs_mul, hXY'_mul, Int.natAbs_mul, Int.natAbs_pow]
    have hε_abs : ε.natAbs = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [hε_abs, one_mul]
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := nat_coprime_mul_eq_sq hncop hnmul
  have ha₀_abs : (X'.natAbs : ℤ) = (a₀ : ℤ) ^ 2 := by exact_mod_cast ha₀
  have hb₀_abs : (Y'.natAbs : ℤ) = (b₀ : ℤ) ^ 2 := by exact_mod_cast hb₀
  obtain ⟨ε₁, hε₁, hX'_eq⟩ : ∃ ε₁, (ε₁ = 1 ∨ ε₁ = -1) ∧ X' = ε₁ * (a₀ : ℤ) ^ 2 := by
    by_cases h0 : 0 ≤ X'
    · exact ⟨1, Or.inl rfl, by rw [one_mul, ← ha₀_abs, Int.natAbs_of_nonneg h0]⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have := Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0); linarith only [this, ha₀_abs]
  obtain ⟨ε₂, hε₂, hY'_eq⟩ : ∃ ε₂, (ε₂ = 1 ∨ ε₂ = -1) ∧ Y' = ε₂ * (b₀ : ℤ) ^ 2 := by
    by_cases h0 : 0 ≤ Y'
    · exact ⟨1, Or.inl rfl, by rw [one_mul, ← hb₀_abs, Int.natAbs_of_nonneg h0]⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have := Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0); linarith only [this, hb₀_abs]
  exact ⟨g₁, g₂, a₀, b₀, ε₁, ε₂, hg₁_pos, hg₂_pos, hε₁, hε₂, hg₁₂_eq,
    by rw [hX', hX'_eq]; ring, by rw [hY', hY'_eq]; ring⟩

/-! ### Prime-Power Valuation Helpers -/

private lemma exists_prime_pow_factor_aux :
    ∀ (n : ℕ) {p : ℕ} {N : ℤ}, Nat.Prime p → N ≠ 0 → N.natAbs ≤ n →
      ∃ (k : ℕ) (N₀ : ℤ), N = (p : ℤ) ^ k * N₀ ∧ ¬ ((p : ℤ) ∣ N₀) := by
  intro n
  induction n with
  | zero => intro p N _ hN hle; have := Int.natAbs_pos.mpr hN; omega
  | succ n ih =>
      intro p N hp hN hle
      by_cases hdvd : (p : ℤ) ∣ N
      · obtain ⟨M, rfl⟩ := hdvd
        have hM : M ≠ 0 := right_ne_zero_of_mul hN
        have hlt : M.natAbs < ((p : ℤ) * M).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          have hp2 : 2 ≤ p := hp.two_le
          have hMpos : 0 < M.natAbs := Int.natAbs_pos.mpr hM
          nlinarith only [hp2, hMpos]
        obtain ⟨k, N₀, hMeq, hndvd⟩ := ih hp hM (by omega)
        exact ⟨k + 1, N₀, by rw [hMeq, pow_succ']; ring, hndvd⟩
      · exact ⟨0, N, by simp, hdvd⟩

/-- Prime-power extraction: any nonzero integer $N$ factors as $p^k N_0$ with $p \nmid N_0$. -/
lemma exists_prime_pow_factor {p : ℕ} {N : ℤ} (hp : Nat.Prime p) (hN : N ≠ 0) :
    ∃ (k : ℕ) (N₀ : ℤ), N = (p : ℤ) ^ k * N₀ ∧ ¬ ((p : ℤ) ∣ N₀) :=
  exists_prime_pow_factor_aux N.natAbs hp hN le_rfl

/-- Uniqueness of prime-power factorization $p^m A = p^n B$ when $p \nmid A, B$. -/
lemma prime_pow_mul_eq_inj {p m n : ℕ} {A B : ℤ} (hp : Nat.Prime p)
    (hA : ¬ ((p : ℤ) ∣ A)) (hB : ¬ ((p : ℤ) ∣ B))
    (heq : (p : ℤ) ^ m * A = (p : ℤ) ^ n * B) : m = n ∧ A = B := by
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    exfalso; apply hA
    have : (p : ℤ) ^ m * A = (p : ℤ) ^ m * ((p : ℤ) * ((p : ℤ) ^ k * B)) := by
      calc (p : ℤ) ^ m * A = (p : ℤ) ^ (m + k + 1) * B := heq
        _ = (p : ℤ) ^ m * ((p : ℤ) * ((p : ℤ) ^ k * B)) := by
          rw [pow_add, pow_add, pow_one]; ring
    exact ⟨(p : ℤ) ^ k * B, mul_left_cancel₀ (pow_ne_zero m hp_ne) this⟩
  · exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero m hp_ne) heq⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    exfalso; apply hB
    have : (p : ℤ) ^ n * B = (p : ℤ) ^ n * ((p : ℤ) * ((p : ℤ) ^ k * A)) := by
      calc (p : ℤ) ^ n * B = (p : ℤ) ^ (n + k + 1) * A := heq.symm
        _ = (p : ℤ) ^ n * ((p : ℤ) * ((p : ℤ) ^ k * A)) := by
          rw [pow_add, pow_add, pow_one]; ring
    exact ⟨(p : ℤ) ^ k * A, mul_left_cancel₀ (pow_ne_zero n hp_ne) this⟩

/-- If $p \nmid A$, then $p^{m+1} \nmid p^m A$. -/
lemma not_prime_pow_dvd_of_exact {p m : ℕ} {A : ℤ} (hp : Nat.Prime p)
    (hA : ¬ ((p : ℤ) ∣ A)) : ¬ ((p : ℤ) ^ (m + 1) ∣ (p : ℤ) ^ m * A) := by
  rintro ⟨C, hC⟩
  apply hA
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have : (p : ℤ) ^ m * A = (p : ℤ) ^ m * ((p : ℤ) * C) := by
    calc (p : ℤ) ^ m * A = (p : ℤ) ^ (m + 1) * C := hC
      _ = (p : ℤ) ^ m * ((p : ℤ) * C) := by rw [pow_succ']; ring
  exact ⟨C, mul_left_cancel₀ (pow_ne_zero m hp_ne) this⟩

/-! ### Basic $(\star)$-Equation Arithmetic Helpers -/

/-- When $\Delta \neq 0$, any integer solution $X$ to $(\star)$ is nonzero. -/
lemma starEquation_X_ne_zero {a u X : ℤ} (hΔ : cuboidDelta a u ≠ 0)
    (hstar : starEquation a u X) : X ≠ 0 := by
  intro hX
  rw [starEquation_iff, hX] at hstar
  have hzero : 72 * (cuboidDelta a u) ^ 4 = 0 := by linear_combination hstar
  exact hΔ (eq_zero_of_pow_eq_zero (by omega : (cuboidDelta a u) ^ 4 = 0))

/-- If $\gcd(a, u) = 1$ and $p \mid \Delta = u^2 - a^2$, then $p \nmid a$ and $p \nmid u$. -/
lemma prime_not_dvd_a_u_of_dvd_delta {p : ℕ} {a u : ℤ} (hp : Nat.Prime p)
    (hcop : Int.gcd a u = 1) (hdvd : (p : ℤ) ∣ cuboidDelta a u) :
    ¬ ((p : ℤ) ∣ a) ∧ ¬ ((p : ℤ) ∣ u) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  constructor
  · intro hpa
    have hpu2 : (p : ℤ) ∣ u ^ 2 := by
      have : (p : ℤ) ∣ cuboidDelta a u + a ^ 2 := dvd_add hdvd (dvd_pow hpa (by decide))
      simpa [cuboidDelta_apply] using this
    have hpu : (p : ℤ) ∣ u := hpZ.dvd_of_dvd_pow hpu2
    have hpg : (p : ℤ) ∣ (Int.gcd a u : ℤ) := Int.dvd_coe_gcd hpa hpu
    rw [hcop] at hpg
    have := Int.le_of_dvd (by decide) hpg
    have := hp.two_le; omega
  · intro hpu
    have hpa2 : (p : ℤ) ∣ a ^ 2 := by
      have : (p : ℤ) ∣ u ^ 2 - cuboidDelta a u := dvd_sub (dvd_pow hpu (by decide)) hdvd
      simpa [cuboidDelta_apply] using this
    have hpa : (p : ℤ) ∣ a := hpZ.dvd_of_dvd_pow hpa2
    have hpg : (p : ℤ) ∣ (Int.gcd a u : ℤ) := Int.dvd_coe_gcd hpa hpu
    rw [hcop] at hpg
    have := Int.le_of_dvd (by decide) hpg
    have := hp.two_le; omega

/-- If $a$ and $u$ are both odd, then $8 \mid \Delta = u^2 - a^2$. -/
lemma eight_dvd_delta_of_odd_a_u {a u : ℤ} (ha : a % 2 = 1) (hu : u % 2 = 1) :
    (8 : ℤ) ∣ cuboidDelta a u := by
  have ha8 := odd_sq_mod8 ha
  have hu8 := odd_sq_mod8 hu
  rw [cuboidDelta_apply]
  omega

/-- If $\gcd(X, \Delta) = 1$, then $X^2 - 8\Delta^2$ and $X^2 - 9\Delta^2$ are coprime. -/
lemma isCoprime_sq_sub_eight_nine {X Δ : ℤ} (hcop : IsCoprime X Δ) :
    IsCoprime (X ^ 2 - 8 * Δ ^ 2) (X ^ 2 - 9 * Δ ^ 2) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  set g : ℤ := (Int.gcd (X ^ 2 - 8 * Δ ^ 2) (X ^ 2 - 9 * Δ ^ 2) : ℤ)
  have hg_Δ2 : g ∣ Δ ^ 2 := by
    convert dvd_sub (Int.gcd_dvd_left (X ^ 2 - 8 * Δ ^ 2) (X ^ 2 - 9 * Δ ^ 2))
      (Int.gcd_dvd_right _ _) using 1; ring
  have hg_X2 : g ∣ X ^ 2 := by
    convert dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left (X ^ 2 - 8 * Δ ^ 2)
      (X ^ 2 - 9 * Δ ^ 2)) 9) (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) 8) using 1; ring
  rcases Int.isUnit_iff.mp ((hcop.pow (m := 2) (n := 2)).isUnit_of_dvd' hg_X2 hg_Δ2) with h | h
  · dsimp only [g] at h; exact_mod_cast h
  · have : 0 ≤ g := Nat.cast_nonneg _; omega

/-- Any integer solution $X$ to $(\star)$ with $\gcd(X, \Delta) = 1$ divides $72$. -/
lemma dvd_72_of_starEquation {a u X : ℤ} (hcop : Int.gcd X (cuboidDelta a u) = 1)
    (hstar : starEquation a u X) : X ∣ 72 := by
  set Δ := cuboidDelta a u
  have hX_dvd : X ∣ 72 * Δ ^ 4 := ⟨4 * a ^ 2 * u ^ 2 * X - X ^ 3 + 17 * Δ ^ 2 * X, by
    rw [starEquation_iff] at hstar; linear_combination hstar⟩
  have hcop_Δ4 : IsCoprime X (Δ ^ 4) := (Int.isCoprime_iff_gcd_eq_one.mpr hcop).pow_right
  exact hcop_Δ4.dvd_of_dvd_mul_right hX_dvd

/-- If $a \not\equiv u \pmod{2}$ (so $\Delta$ is odd) and $2 \mid X$, then $(\star)$ has no
solution. -/
lemma no_starEquation_of_odd_delta_even_X {a u X : ℤ} (hpar : a % 2 ≠ u % 2)
    (hX_even : (2 : ℤ) ∣ X) : ¬ starEquation a u X := by
  intro hstar
  set Δ := cuboidDelta a u
  have hΔ_odd : Δ % 2 = 1 := by
    have ha2 := sq_mod2_eq (x := a); have hu2 := sq_mod2_eq (x := u)
    dsimp only [Δ]; rw [cuboidDelta_apply]; omega
  have hau_even : (2 : ℤ) ∣ a * u := by
    rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha0 | ha1
    · exact dvd_mul_of_dvd_left ⟨a / 2, (by omega)⟩ u
    · exact dvd_mul_of_dvd_right ⟨u / 2, (by omega)⟩ a
  obtain ⟨k, hk⟩ := hau_even
  obtain ⟨X₁, rfl⟩ := hX_even
  rw [starEquation_iff] at hstar
  have h64_rhs : (64 : ℤ) ∣ 4 * a ^ 2 * u ^ 2 * (2 * X₁) ^ 2 :=
    ⟨k ^ 2 * X₁ ^ 2, by
      calc 4 * a ^ 2 * u ^ 2 * (2 * X₁) ^ 2 = 16 * (a * u) ^ 2 * X₁ ^ 2 := by ring
        _ = 16 * (2 * k) ^ 2 * X₁ ^ 2 := by rw [hk]
        _ = 64 * (k ^ 2 * X₁ ^ 2) := by ring⟩
  have h64_lhs : (64 : ℤ) ∣ 4 * (X₁ ^ 2 - 2 * Δ ^ 2) * (4 * X₁ ^ 2 - 9 * Δ ^ 2) := by
    convert hstar ▸ h64_rhs using 1; ring
  obtain ⟨q, hq⟩ := h64_lhs
  have h16_dvd : (16 : ℤ) ∣ (X₁ ^ 2 - 2 * Δ ^ 2) * (4 * X₁ ^ 2 - 9 * Δ ^ 2) :=
    ⟨q, by linarith only [hq]⟩
  have hcop16 : IsCoprime (16 : ℤ) (4 * X₁ ^ 2 - 9 * Δ ^ 2) := by
    rw [show (16 : ℤ) = (2 : ℤ) ^ 4 by norm_num]
    refine IsCoprime.pow_left (Int.isCoprime_iff_gcd_eq_one.mpr ?_)
    have hle2 : Int.gcd 2 (4 * X₁ ^ 2 - 9 * Δ ^ 2) ≤ 2 :=
      Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left _ _)
    interval_cases hgcd : Int.gcd 2 (4 * X₁ ^ 2 - 9 * Δ ^ 2)
    · exact absurd (Nat.gcd_eq_zero_iff.mp hgcd).1 (by decide)
    · rfl
    · exfalso; have h2d : (2 : ℤ) ∣ 4 * X₁ ^ 2 - 9 * Δ ^ 2 := by
        exact_mod_cast (hgcd ▸ Int.gcd_dvd_right 2 (4 * X₁ ^ 2 - 9 * Δ ^ 2))
      obtain ⟨kΔ, hkΔ⟩ : ∃ kΔ, Δ = 2 * kΔ + 1 := ⟨Δ / 2, (by omega)⟩
      rw [hkΔ] at h2d; ring_nf at h2d; omega
  obtain ⟨r, hr⟩ := hcop16.dvd_of_dvd_mul_right h16_dvd
  have hΔ8 := odd_sq_mod8 hΔ_odd
  obtain ⟨kΔ, hkΔ⟩ : ∃ kΔ, Δ ^ 2 = 8 * kΔ + 1 := ⟨Δ ^ 2 / 8, (by omega)⟩
  obtain ⟨kx, hkx⟩ : ∃ kx, X₁ ^ 2 = 8 * kx + X₁ ^ 2 % 8 := ⟨X₁ ^ 2 / 8, (by omega)⟩
  rcases sq_mod8_cases X₁ with hX8 | hX8 | hX8 <;>
    { rw [hkx, hkΔ] at hr; ring_nf at hr; omega }

end Papers.arxiv_2510_07643

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "The
   Discriminant of the Characteristic Polynomial of the $k$th Fibonacci sequence is not a member
   of the $k$th Lucas sequence", arXiv:2504.02514, https://arxiv.org/abs/2504.02514. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_02514.Defs
public import Papers.arxiv_2504_02514.GrowthBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bounding $k$ and $n$ via $3^b - 2^a = \pm 1$, Matveev's Bound, and Quotient Range

This module formalizes the remaining arguments of Section 6.2 of Batte and Luca
(`arXiv:2504.02514v1`): the elementary bound on $\lvert 2^a - 3^b
\rvert = 1$, nonvanishing of $\Gamma$, the absolute bounds $k < 7 \cdot 10^{16}$ and
$n < 4 \cdot 10^{18}$ via Matveev's theorem, the sharp quotient bounds
$8 \le \lfloor n / (k + 1) \rfloor \le 56$, and the two boundary witnesses for the Section 6.2
quotient-range discrepancy.

## Main declarations

- `Papers.arxiv_2504_02514.two_pow_sub_three_pow_abs_eq_one_le`: elementary bound
  $2^a \le 8 \land 3^b \le 9$ whenever $\lvert 2^a - 3^b \rvert = 1$.
- `Papers.arxiv_2504_02514.gamma_ne_zero`: nonvanishing of $\Gamma$ for $k > 200$.
- `Papers.arxiv_2504_02514.lemma_k_n_abs_bounds`: absolute bounds $k < 7 \cdot 10^{16}$ and
  $n < 4 \cdot 10^{18}$.
- `Papers.arxiv_2504_02514.quotient_bounds`: sharp quotient bounds
  $8 \le n / (k + 1) \le 56$.
- `Papers.arxiv_2504_02514.errata_m_lower_bound_counterexample` and
  `Papers.arxiv_2504_02514.errata_m_upper_bound_counterexample`: boundary witnesses for
  $\lfloor n / (k + 1) \rfloor = 8$ and $\lfloor n / (k + 1) \rfloor = 56$.

## Source correspondence

Formalizes Section 6.2 of Batte and Luca (`arXiv:2504.02514v1`,
`main.tex`):
- Nonvanishing of $\Gamma$ (lines 456--458): `two_pow_sub_three_pow_abs_eq_one_le`,
  `gamma_ne_zero`.
- Lemma 6.2 (lines 418--486): `lemma_k_n_abs_bounds`.
- Quotient bounds (lines 489--497): `quotient_bounds`.

## Formalization notes

At `main.tex:497`, the paper deduces $9 \le m \le 55$ for $m = \lfloor n / (k + 1) \rfloor$
directly from $200 < k < 7 \cdot 10^{16}$ and the interval for $n$. The endpoints actually admit
$m = 8$ (e.g. $k = 201$, $n = 1724$) and $m = 56$ (e.g. $k = 3 \cdot 2^{54} < 7 \cdot 10^{16}$).
`quotient_bounds` proves the sharp range $8 \le m \le 56$, and the two boundary witnesses verify
both endpoints.
-/

public section

namespace Papers.arxiv_2504_02514

/-! ### Nonvanishing of $\Gamma$ via $3^b - 2^a = \pm 1$ and Matveev Bounds -/

private lemma odd_prime_pow_sub_one_eq_two {c b : ℕ}
    (h : (2 ^ c - 1) * (2 ^ c + 1) = 3 ^ b) : c = 1 ∧ b = 1 := by
  have hc_pos : 1 ≤ c := by
    by_contra h0; obtain rfl : c = 0 := by omega
    simp at h; exact (by positivity : 0 < 3 ^ b).ne' h.symm
  obtain ⟨b1, -, hb1⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp ⟨2 ^ c + 1, h.symm⟩
  obtain ⟨b2, -, hb2⟩ :=
    (Nat.dvd_prime_pow Nat.prime_three).mp ⟨2 ^ c - 1, by rw [mul_comm, h]⟩
  have hdiff : 3 ^ b2 - 3 ^ b1 = 2 := by
    have : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide); omega
  have hb1_zero : b1 = 0 := by
    by_contra hne
    have hb2_ne : b2 ≠ 0 := fun h0 ↦ by subst h0; simp at hdiff; omega
    have h3 := Nat.dvd_sub (dvd_pow_self 3 hb2_ne) (dvd_pow_self 3 hne)
    rw [hdiff] at h3; omega
  subst hb1_zero; simp only [pow_zero] at hb1 hdiff
  have hc1 : c = 1 :=
    Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2 ^ c = 2 ^ 1 by omega)
  subst hc1
  exact ⟨rfl, Nat.pow_right_injective (by decide : 2 ≤ 3) (by norm_num at h; exact h.symm)⟩

private lemma two_pow_sub_one_eq_two {d a : ℕ}
    (h : (3 ^ d - 1) * (3 ^ d + 1) = 2 ^ a) : d = 1 ∧ a = 3 := by
  have hd_pos : 1 ≤ d := by
    by_contra h0; obtain rfl : d = 0 := by omega
    simp at h; exact (by positivity : 0 < 2 ^ a).ne' h.symm
  obtain ⟨a1, -, ha1⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨3 ^ d + 1, h.symm⟩
  obtain ⟨a2, -, ha2⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).mp ⟨3 ^ d - 1, by rw [mul_comm, h]⟩
  have hge : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by decide)
  have hdiff : 2 ^ a2 - 2 ^ a1 = 2 := by omega
  have ha1_le : a1 ≤ 1 := by
    by_contra hgt
    have ha2_ge : 2 ≤ a2 := by
      by_contra hlt
      have h1 : 2 ^ a2 ≤ 2 := by interval_cases a2 <;> decide
      have h2 : 4 ≤ 2 ^ a1 :=
        (show 4 = 2 ^ 2 by rfl) ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    have h4 : ∀ m, 2 ≤ m → 4 ∣ 2 ^ m := fun m hm ↦ by
      rw [show 2 ^ m = 4 * 2 ^ (m - 2) by
        rw [show m = 2 + (m - 2) by omega, pow_add]; norm_num]
      exact Nat.dvd_mul_right 4 _
    have h4_diff := Nat.dvd_sub (h4 a2 ha2_ge) (h4 a1 (by omega))
    rw [hdiff] at h4_diff; omega
  have ha1_eq : a1 = 1 := by
    by_contra hne; obtain rfl : a1 = 0 := by omega
    have h3 : 3 ≤ 3 ^ d :=
      (show 3 = 3 ^ 1 by rfl) ▸ Nat.pow_le_pow_right (by decide) hd_pos
    simp at ha1; omega
  subst ha1_eq
  have hd1 : d = 1 :=
    Nat.pow_right_injective (by decide : 2 ≤ 3) (by norm_num at ha1 ⊢; omega)
  subst hd1
  exact ⟨rfl,
    Nat.pow_right_injective (by decide : 2 ≤ 2) (by norm_num at h ⊢; exact h.symm)⟩

/-- **Elementary Catalan case $3^b - 2^a = \pm 1$**: Any $a, b \in \mathbb{N}$ satisfying
$\lvert 2^a - 3^b \rvert = 1$ obey $2^a \le 8$ and $3^b \le 9$. -/
theorem two_pow_sub_three_pow_abs_eq_one_le {a b : ℕ}
    (h : Int.natAbs ((2 : ℤ) ^ a - (3 : ℤ) ^ b) = 1) : 2 ^ a ≤ 8 ∧ 3 ^ b ≤ 9 := by
  have hcases : (2 : ℤ) ^ a - (3 : ℤ) ^ b = 1 ∨ (3 : ℤ) ^ b - (2 : ℤ) ^ a = 1 := by
    rcases Int.natAbs_eq ((2 : ℤ) ^ a - (3 : ℤ) ^ b) with h1 | h2 <;>
      [left; right] <;> omega
  rcases hcases with h1 | h2
  · by_cases hb0 : b = 0
    · subst hb0
      have ha : 2 ^ a = 2 := by
        exact_mod_cast (by norm_num at h1; omega : (2 : ℤ) ^ a = 2)
      omega
    · have ha_even : Even a := by
        by_contra hodd
        obtain ⟨c, rfl⟩ := Nat.not_even_iff_odd.mp hodd
        have hnat : 2 ^ (2 * c + 1) = 3 ^ b + 1 := by
          have : (2 : ℤ) ^ (2 * c + 1) = (3 : ℤ) ^ b + 1 := eq_add_of_sub_eq' (by linarith)
          exact_mod_cast this
        have hmod2 : 2 ^ (2 * c + 1) % 3 = 2 := by
          rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
        have hmod3 : 3 ^ b % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 hb0)
        omega
      obtain ⟨c, rfl⟩ := ha_even
      have hfac : (2 ^ c - 1) * (2 ^ c + 1) = 3 ^ b := by
        zify [Nat.one_le_pow c 2 (by decide)]
        have : ((2 : ℤ) ^ c - 1) * ((2 : ℤ) ^ c + 1) = (2 : ℤ) ^ (c + c) - 1 := by
          rw [pow_add]; ring
        rw [this]; omega
      obtain ⟨rfl, rfl⟩ := odd_prime_pow_sub_one_eq_two hfac
      decide
  · by_cases ha3 : a < 3
    · interval_cases a
      · have hb : 3 ^ b = 2 := by
          exact_mod_cast (by norm_num at h2; omega : (3 : ℤ) ^ b = 2)
        cases b with
        | zero => omega
        | succ b' =>
          have := (show 3 = 3 ^ 1 by rfl) ▸
            Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ b' + 1 by omega)
          omega
      · have hb : 3 ^ b = 3 := by
          exact_mod_cast (by norm_num at h2; omega : (3 : ℤ) ^ b = 3)
        omega
      · have hb : 3 ^ b = 5 := by
          exact_mod_cast (by norm_num at h2; omega : (3 : ℤ) ^ b = 5)
        cases b with
        | zero => omega
        | succ b' =>
          have : 3 ∣ 3 ^ (b' + 1) := dvd_pow_self 3 (Nat.succ_ne_zero _)
          omega
    · have hb_even : Even b := by
        by_contra hodd
        obtain ⟨d, rfl⟩ := Nat.not_even_iff_odd.mp hodd
        have hnat : 3 ^ (2 * d + 1) = 2 ^ a + 1 := by
          have : (3 : ℤ) ^ (2 * d + 1) = (2 : ℤ) ^ a + 1 := eq_add_of_sub_eq' (by linarith)
          exact_mod_cast this
        have hmod3 : 3 ^ (2 * d + 1) % 8 = 3 := by
          rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
        have h8 : 8 ∣ 2 ^ a := by
          rw [show 2 ^ a = 8 * 2 ^ (a - 3) by
            rw [show a = 3 + (a - 3) by omega, pow_add]; norm_num]
          exact Nat.dvd_mul_right 8 _
        have hmod2 : 2 ^ a % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
        omega
      obtain ⟨d, rfl⟩ := hb_even
      have hfac : (3 ^ d - 1) * (3 ^ d + 1) = 2 ^ a := by
        zify [Nat.one_le_pow d 3 (by decide)]
        have : ((3 : ℤ) ^ d - 1) * ((3 : ℤ) ^ d + 1) = (3 : ℤ) ^ (d + d) - 1 := by
          rw [pow_add]; ring
        rw [this]; omega
      obtain ⟨rfl, rfl⟩ := two_pow_sub_one_eq_two hfac
      decide

private lemma eq_two_pow_mul_three_pow_of_prime_dvd {m : ℕ} (hm : 0 < m)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p = 3) : ∃ a b : ℕ, m = 2 ^ a * 3 ^ b := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm1 : m = 1
    · exact ⟨0, 0, by simp [hm1]⟩
    · obtain ⟨p, hpp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      obtain ⟨a, b, hab⟩ := ih (m / p) (Nat.div_lt_self hm hpp.one_lt)
        (Nat.div_pos (Nat.le_of_dvd hm hpm) hpp.pos)
        (fun q hqp hqd ↦ hp q hqp (hqd.trans (Nat.div_dvd_of_dvd hpm)))
      have hmul : p * (m / p) = m := Nat.mul_div_cancel' hpm
      rcases hp p hpp hpm with rfl | rfl
      · exact ⟨a + 1, b, by rw [← hmul, hab, pow_succ']; ring⟩
      · exact ⟨a, b + 1, by rw [← hmul, hab, pow_succ']; ring⟩

/-- **Nonvanishing of $\Gamma$**: For all $k > 200$, $n \in \mathbb{N}$, and
$\varepsilon \in \{1, -1\}$,
\[
  \left( (3(k-1)^2)^{-1} \cdot 2^{k - n + 3} \cdot k^k \right)^\varepsilon - 1 \ne 0.
\] -/
theorem gamma_ne_zero {k n : ℕ} (hk : 200 < k) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    (((3 * ((k : ℝ) - 1) ^ 2)⁻¹ * (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 3) *
      (k : ℝ) ^ k) ^ ε) - 1 ≠ 0 := by
  intro h0
  set X : ℝ :=
    (3 * ((k : ℝ) - 1) ^ 2)⁻¹ * (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 3) * (k : ℝ) ^ k
  have hX1 : X = 1 := by
    have hXε : X ^ ε = 1 := sub_eq_zero.mp h0
    rcases hε with rfl | rfl
    · simpa using hXε
    · exact inv_eq_one.mp (by simpa using hXε)
  have hkr : (201 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hpow_eq : (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 3) * (k : ℝ) ^ k = 3 * ((k : ℝ) - 1) ^ 2 := by
    have hne : 3 * ((k : ℝ) - 1) ^ 2 ≠ 0 := by positivity
    calc (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 3) * (k : ℝ) ^ k
        = (3 * ((k : ℝ) - 1) ^ 2) * X := by dsimp only [X]; field_simp [hne]
      _ = 3 * ((k : ℝ) - 1) ^ 2 := by rw [hX1, mul_one]
  have hcop : Nat.Coprime k (k - 1) := by
    rw [show k = (k - 1) + 1 by omega]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hex_prime : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∣ k * (k - 1) := by
    by_contra hall; push Not at hall
    have h23 : ∀ p : ℕ, p.Prime → p ∣ k * (k - 1) → p = 2 ∨ p = 3 := fun p hpp hpd ↦ by
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · by_cases hp3 : p = 3
        · exact Or.inr hp3
        · exact False.elim (hall p hpp hp2 hp3 hpd)
    obtain ⟨a1, b1, hk_eq⟩ := eq_two_pow_mul_three_pow_of_prime_dvd (by omega)
      (fun p hpp hpk ↦ h23 p hpp (hpk.trans (dvd_mul_right _ _)))
    obtain ⟨a2, b2, hkm1_eq⟩ := eq_two_pow_mul_three_pow_of_prime_dvd (by omega)
      (fun p hpp hpk ↦ h23 p hpp (hpk.trans (dvd_mul_left _ _)))
    have ha0 : a1 = 0 ∨ a2 = 0 := by
      by_contra hne; push Not at hne
      have hd := Nat.dvd_gcd
        (hk_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 hne.1) _)
        (hkm1_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 hne.2) _)
      rw [hcop.gcd_eq_one] at hd; omega
    have hb0 : b1 = 0 ∨ b2 = 0 := by
      by_contra hne; push Not at hne
      have hd := Nat.dvd_gcd
        (hk_eq ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 hne.1) _)
        (hkm1_eq ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 hne.2) _)
      rw [hcop.gcd_eq_one] at hd; omega
    rcases ha0 with rfl | rfl <;> rcases hb0 with rfl | rfl
    · simp at hk_eq; omega
    · simp only [pow_zero, one_mul, mul_one] at hk_eq hkm1_eq
      have hdiff : Int.natAbs ((2 : ℤ) ^ a2 - (3 : ℤ) ^ b1) = 1 := by
        have : (k : ℤ) = (3 : ℤ) ^ b1 := by exact_mod_cast hk_eq
        have : ((k - 1 : ℕ) : ℤ) = (2 : ℤ) ^ a2 := by exact_mod_cast hkm1_eq
        omega
      have ⟨_, h3b⟩ := two_pow_sub_three_pow_abs_eq_one_le hdiff; omega
    · simp only [pow_zero, one_mul, mul_one] at hk_eq hkm1_eq
      have hdiff : Int.natAbs ((2 : ℤ) ^ a1 - (3 : ℤ) ^ b2) = 1 := by
        have : (k : ℤ) = (2 : ℤ) ^ a1 := by exact_mod_cast hk_eq
        have : ((k - 1 : ℕ) : ℤ) = (3 : ℤ) ^ b2 := by exact_mod_cast hkm1_eq
        omega
      have ⟨h2a, _⟩ := two_pow_sub_three_pow_abs_eq_one_le hdiff; omega
    · simp at hkm1_eq; omega
  obtain ⟨p, hpp, hp2, hp3, hpdvd⟩ := hex_prime
  have hnat_eq : 2 ^ (k + 3) * k ^ k = 2 ^ n * (3 * (k - 1) ^ 2) := by
    have hreal :
        (2 : ℝ) ^ (k + 3) * (k : ℝ) ^ k = (2 : ℝ) ^ n * (3 * ((k : ℝ) - 1) ^ 2) := by
      have hmul := congrArg ((2 : ℝ) ^ (n : ℤ) * ·) hpow_eq
      rw [← mul_assoc, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0),
        show (n : ℤ) + ((k : ℤ) - (n : ℤ) + 3) = ((k + 3 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, zpow_natCast] at hmul
      exact hmul
    rw [show (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega), Nat.cast_one]] at hreal
    exact_mod_cast hreal
  rcases hpp.dvd_mul.mp hpdvd with hpk | hpkm1
  · have hplhs : p ∣ 2 ^ (k + 3) * k ^ k :=
      dvd_mul_of_dvd_right (dvd_pow hpk (by omega)) _
    rw [hnat_eq] at hplhs
    rcases hpp.dvd_mul.mp hplhs with hp2n | hp3km1
    · exact hp2
        ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow hp2n))
    · rcases hpp.dvd_mul.mp hp3km1 with hp3' | hpkm1'
      · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp hp3')
      · exact hpp.not_dvd_one
          (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpk (hpp.dvd_of_dvd_pow hpkm1'))
  · have hprhs : p ∣ 2 ^ n * (3 * (k - 1) ^ 2) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow hpkm1 (by decide)) _) _
    rw [← hnat_eq] at hprhs
    rcases hpp.dvd_mul.mp hprhs with hp2k | hpkk
    · exact hp2
        ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow hp2k))
    · exact hpp.not_dvd_one
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd (hpp.dvd_of_dvd_pow hpkk) hpkm1)

private lemma log_201_div_log_2_gt : (7.6 : ℝ) < Real.log 201 / Real.log 2 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [lt_div_iff₀ hlog2_pos]
  have hlog :=
    Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ 38 < (201 : ℝ) ^ 5)
  rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith

private lemma matveev_main_ineq_impossible {k : ℕ} (hk_ge : 7 * 10 ^ 16 ≤ k)
    (hineq : ((k : ℝ) / 2) * Real.log 2 <
      3.5e11 * (Real.log (k : ℝ)) ^ 2 * Real.log (3 * (k : ℝ) * Real.log (k : ℝ))) : False := by
  set k₀ : ℝ := 7 * (10 : ℝ) ^ 16
  have hk₀_pos : 0 < k₀ := by norm_num [k₀]
  have hkr : k₀ ≤ (k : ℝ) := by dsimp only [k₀]; exact_mod_cast hk_ge
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by dsimp only [k₀] at hkr; linarith
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlogk₀_hi : Real.log k₀ < 56 * Real.log 2 := by
    simpa [Real.log_pow] using
      Real.log_lt_log hk₀_pos (by norm_num [k₀] : k₀ < (2 : ℝ) ^ 56)
  have hlogk₀_lo : 55 * Real.log 2 < Real.log k₀ := by
    simpa [Real.log_pow] using
      Real.log_lt_log (by positivity) (by norm_num [k₀] : (2 : ℝ) ^ 55 < k₀)
  have h3k₀log_hi : Real.log (3 * k₀ * Real.log k₀) < 63 * Real.log 2 := by
    have hlt : 3 * k₀ * Real.log k₀ < (2 : ℝ) ^ 63 := by
      have : (3 : ℝ) * k₀ * 39 < (2 : ℝ) ^ 63 := by norm_num [k₀]
      nlinarith
    simpa [Real.log_pow] using Real.log_lt_log (by positivity) hlt
  have h3k₀log_gt40 : 40 < Real.log (3 * k₀ * Real.log k₀) := by
    have hlt : (2 : ℝ) ^ 58 < 3 * k₀ * Real.log k₀ := by
      have : (2 : ℝ) ^ 58 < 3 * k₀ * 38 := by norm_num [k₀]
      nlinarith
    have hlog := Real.log_lt_log (by positivity) hlt
    rw [Real.log_pow] at hlog; push_cast at hlog; linarith
  set t : ℝ := (k : ℝ) / k₀
  have ht1 : 1 ≤ t := (one_le_div hk₀_pos).mpr hkr
  set u : ℝ := Real.sqrt (Real.sqrt t)
  have hu1 : 1 ≤ u := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr ht1)
  have hu4 : u ^ 4 = t := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt t) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg t)]
      _ = t := Real.sq_sqrt (by linarith)
  have hlogt : Real.log t ≤ 4 * (u - 1) := by
    rw [← hu4, Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos (show 0 < u by linarith)]
  have hlogk_eq : Real.log (k : ℝ) = Real.log k₀ + Real.log t := by
    rw [← Real.log_mul hk₀_pos.ne' (by linarith : t ≠ 0)]
    congr 1; dsimp only [t]; field_simp [hk₀_pos.ne']
  have hlogk_le : Real.log (k : ℝ) ≤ u * Real.log k₀ := by nlinarith
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
  have hlog_ratio : Real.log (Real.log (k : ℝ) / Real.log k₀) ≤ u - 1 := by
    have hle := Real.log_le_sub_one_of_pos (div_pos hlogk_pos (by linarith : 0 < Real.log k₀))
    linarith [(div_le_iff₀ (by linarith : 0 < Real.log k₀)).mpr hlogk_le]
  have h3klog_eq : Real.log (3 * (k : ℝ) * Real.log (k : ℝ)) =
      Real.log (3 * k₀ * Real.log k₀) + Real.log t +
        Real.log (Real.log (k : ℝ) / Real.log k₀) := by
    have hne1 : 3 * k₀ * Real.log k₀ ≠ 0 := by positivity
    have hne2 : t ≠ 0 := by linarith
    have hne3 : Real.log (k : ℝ) / Real.log k₀ ≠ 0 := (div_pos hlogk_pos (by linarith)).ne'
    rw [← Real.log_mul hne1 hne2, ← Real.log_mul (mul_ne_zero hne1 hne2) hne3]
    congr 1; dsimp only [t]; field_simp [hk₀_pos.ne', (show Real.log k₀ ≠ 0 by linarith)]
  have h3klog_le : Real.log (3 * (k : ℝ) * Real.log (k : ℝ)) ≤
      Real.log (3 * k₀ * Real.log k₀) * u := by
    have h5 : 5 * (u - 1) ≤ Real.log (3 * k₀ * Real.log k₀) * (u - 1) := by nlinarith
    have hrew : Real.log (3 * k₀ * Real.log k₀) * (u - 1) =
        Real.log (3 * k₀ * Real.log k₀) * u - Real.log (3 * k₀ * Real.log k₀) := by ring
    rw [h3klog_eq]
    calc Real.log (3 * k₀ * Real.log k₀) + Real.log t +
          Real.log (Real.log (k : ℝ) / Real.log k₀)
        ≤ Real.log (3 * k₀ * Real.log k₀) + 4 * (u - 1) + (u - 1) := by linarith
      _ = Real.log (3 * k₀ * Real.log k₀) + 5 * (u - 1) := by ring
      _ ≤ Real.log (3 * k₀ * Real.log k₀) +
          Real.log (3 * k₀ * Real.log k₀) * (u - 1) := by linarith
      _ = Real.log (3 * k₀ * Real.log k₀) * u := by rw [hrew]; ring
  have hprod_le : (Real.log (k : ℝ)) ^ 2 * Real.log (3 * (k : ℝ) * Real.log (k : ℝ)) ≤
      (Real.log k₀) ^ 2 * Real.log (3 * k₀ * Real.log k₀) * t := by
    have h3_pos : 0 < Real.log (3 * (k : ℝ) * Real.log (k : ℝ)) := by
      have : 38 < Real.log (k : ℝ) := by linarith [Real.log_le_log hk₀_pos hkr]
      exact Real.log_pos (by nlinarith)
    have hu3_le : u ^ 3 ≤ t := by rw [← hu4]; nlinarith [sq_nonneg u]
    calc (Real.log (k : ℝ)) ^ 2 * Real.log (3 * (k : ℝ) * Real.log (k : ℝ))
        ≤ (u * Real.log k₀) ^ 2 * (Real.log (3 * k₀ * Real.log k₀) * u) :=
          mul_le_mul (pow_le_pow_left₀ hlogk_pos.le hlogk_le 2) h3klog_le
            h3_pos.le (by positivity)
      _ = (Real.log k₀) ^ 2 * Real.log (3 * k₀ * Real.log k₀) * u ^ 3 := by ring
      _ ≤ (Real.log k₀) ^ 2 * Real.log (3 * k₀ * Real.log k₀) * t :=
          mul_le_mul_of_nonneg_left hu3_le (by positivity)
  have hbase_lt : 3.5e11 * (Real.log k₀) ^ 2 * Real.log (3 * k₀ * Real.log k₀) <
      (k₀ / 2) * Real.log 2 := by
    have hmul : (Real.log k₀) ^ 2 * Real.log (3 * k₀ * Real.log k₀) <
        (56 * Real.log 2) ^ 2 * (63 * Real.log 2) :=
      mul_lt_mul'' (pow_lt_pow_left₀ hlogk₀_hi (by linarith) (by decide)) h3k₀log_hi
        (by positivity) (by linarith)
    have hlog2_sq := pow_lt_pow_left₀ hlog2_hi (by linarith) (by decide : 2 ≠ 0)
    have hnum : 3.5e11 * 56 ^ 2 * 63 * (0.6931471808 : ℝ) ^ 2 < k₀ / 2 := by norm_num [k₀]
    have h1 := mul_lt_mul_of_pos_left hmul (by norm_num : (0 : ℝ) < 3.5e11)
    have h2 : 3.5e11 * ((56 * Real.log 2) ^ 2 * (63 * Real.log 2)) =
        (3.5e11 * 56 ^ 2 * 63 * (Real.log 2) ^ 2) * Real.log 2 := by ring
    have h3 : (3.5e11 * 56 ^ 2 * 63 * (Real.log 2) ^ 2) * Real.log 2 <
        (k₀ / 2) * Real.log 2 :=
      mul_lt_mul_of_pos_right (by nlinarith) (by linarith)
    have h4 : 3.5e11 * (Real.log k₀) ^ 2 * Real.log (3 * k₀ * Real.log k₀) =
        3.5e11 * ((Real.log k₀) ^ 2 * Real.log (3 * k₀ * Real.log k₀)) := by ring
    linarith
  have hfinal1 :
      3.5e11 * (Real.log (k : ℝ)) ^ 2 * Real.log (3 * (k : ℝ) * Real.log (k : ℝ)) ≤
        (3.5e11 * (Real.log k₀) ^ 2 * Real.log (3 * k₀ * Real.log k₀)) * t := by
    have := mul_le_mul_of_nonneg_left hprod_le (by norm_num : (0 : ℝ) ≤ 3.5e11)
    have hrew : 3.5e11 * ((Real.log k₀) ^ 2 * Real.log (3 * k₀ * Real.log k₀) * t) =
        (3.5e11 * (Real.log k₀) ^ 2 * Real.log (3 * k₀ * Real.log k₀)) * t := by ring
    linarith
  have hfinal2 := mul_lt_mul_of_pos_right hbase_lt (by linarith : 0 < t)
  have hfinal3 : (k₀ / 2) * Real.log 2 * t = ((k : ℝ) / 2) * Real.log 2 := by
    dsimp only [t]; field_simp [hk₀_pos.ne']
  linarith

private lemma matveev_reduce_ineq {k n : ℕ} (hk : 200 < k) (h1700 : (1700 : ℝ) < (n : ℝ))
    (hn3 : (n : ℝ) < 3 * (k : ℝ) * Real.log (k : ℝ))
    (hlogk_gt5 : (5 : ℝ) < Real.log (k : ℝ))
    (hraw : ((k : ℝ) / 2) * Real.log 2 - Real.log 73 <
      1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (1 + Real.log (n : ℝ)) *
        (Real.log (3 * ((k : ℝ) - 1) ^ 2) * Real.log 2 * Real.log (k : ℝ))) :
    ((k : ℝ) / 2) * Real.log 2 <
      3.5e11 * (Real.log (k : ℝ)) ^ 2 * Real.log (3 * (k : ℝ) * Real.log (k : ℝ)) := by
  have hkr : (201 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2_lo : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hlog3km1 : Real.log (3 * ((k : ℝ) - 1) ^ 2) < 3 * Real.log (k : ℝ) := by
    have hpos : (0 : ℝ) < 3 * ((k : ℝ) - 1) ^ 2 := by nlinarith
    have hlt : 3 * ((k : ℝ) - 1) ^ 2 < (k : ℝ) ^ 3 := by nlinarith
    simpa [Real.log_pow] using Real.log_lt_log hpos hlt
  have hconst_lt :
      1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * 3 * Real.log 2 < 3e11 := by
    have h45 : (3 : ℝ) ^ (4.5 : ℝ) < 140.3 := by
      rw [show (3 : ℝ) ^ (4.5 : ℝ) = Real.sqrt ((3 : ℝ) ^ 9) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; norm_num]
      exact (Real.sqrt_lt_sqrt (by positivity)
        (by norm_num : (3 : ℝ) ^ 9 < (140.3 : ℝ) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
    have h1 : 1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * 3 <
        1.4 * (30 : ℝ) ^ (3 + 3) * 140.3 * 3 := by nlinarith
    have h2 : (1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * 3) * Real.log 2 <
        (1.4 * (30 : ℝ) ^ (3 + 3) * 140.3 * 3) * 0.6931471808 :=
      (mul_lt_mul_of_pos_right h1 hlog2_pos).trans
        (mul_lt_mul_of_pos_left hlog2_hi (by norm_num))
    norm_num at h2 ⊢; linarith
  have hlogn_gt : (6.93 : ℝ) < Real.log (n : ℝ) := by
    have hlog := Real.log_lt_log (by positivity)
      (by linarith [show (2 : ℝ) ^ 10 = 1024 by norm_num] : (2 : ℝ) ^ 10 < (n : ℝ))
    rw [Real.log_pow] at hlog; push_cast at hlog; linarith
  have hlogn_lt := Real.log_lt_log (by linarith) hn3
  have h1add : 1 + Real.log (n : ℝ) <
      (1 + 1 / 6.93) * Real.log (3 * (k : ℝ) * Real.log (k : ℝ)) := by
    have : 1 < (1 / 6.93) * Real.log (n : ℝ) := by linarith
    nlinarith
  have hlog73 : Real.log 73 < 5 := by
    have hlog := Real.log_lt_log (by norm_num) (by norm_num : (73 : ℝ) < (2 : ℝ) ^ 7)
    rw [Real.log_pow] at hlog; push_cast at hlog; linarith
  have hprod_lt : Real.log (3 * ((k : ℝ) - 1) ^ 2) * Real.log 2 * Real.log (k : ℝ) <
      3 * Real.log 2 * (Real.log (k : ℝ)) ^ 2 := by
    have h1 := mul_lt_mul_of_pos_right hlog3km1
      (mul_pos hlog2_pos (show 0 < Real.log (k : ℝ) by linarith))
    linarith [show 3 * Real.log (k : ℝ) * (Real.log 2 * Real.log (k : ℝ)) =
      3 * Real.log 2 * (Real.log (k : ℝ)) ^ 2 by ring,
      show Real.log (3 * ((k : ℝ) - 1) ^ 2) * (Real.log 2 * Real.log (k : ℝ)) =
        Real.log (3 * ((k : ℝ) - 1) ^ 2) * Real.log 2 * Real.log (k : ℝ) by ring]
  have h1n_pos : 0 < 1 + Real.log (n : ℝ) := by linarith
  have hlogk_sq_pos : 0 < (Real.log (k : ℝ)) ^ 2 := by positivity
  have hstep1 : 1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (1 + Real.log (n : ℝ)) *
      (Real.log (3 * ((k : ℝ) - 1) ^ 2) * Real.log 2 * Real.log (k : ℝ)) <
      3e11 * ((1 + Real.log (n : ℝ)) * (Real.log (k : ℝ)) ^ 2) := by
    have hpos_pre :
        0 < 1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (1 + Real.log (n : ℝ)) := by
      positivity
    have ha := mul_lt_mul_of_pos_left hprod_lt hpos_pre
    have hc := mul_lt_mul_of_pos_right hconst_lt (mul_pos h1n_pos hlogk_sq_pos)
    linarith [show 1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (1 + Real.log (n : ℝ)) *
      (3 * Real.log 2 * (Real.log (k : ℝ)) ^ 2) =
      (1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * 3 * Real.log 2) *
        ((1 + Real.log (n : ℝ)) * (Real.log (k : ℝ)) ^ 2) by ring]
  set P : ℝ := (Real.log (k : ℝ)) ^ 2 * Real.log (3 * (k : ℝ) * Real.log (k : ℝ))
  have hstep2 : 3e11 * ((1 + Real.log (n : ℝ)) * (Real.log (k : ℝ)) ^ 2) < 3.45e11 * P := by
    have h1 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h1add hlogk_sq_pos)
      (by norm_num : (0 : ℝ) < 3e11)
    have hP_pos : 0 < P := mul_pos hlogk_sq_pos (by linarith)
    have hrew : 3e11 * ((1 + 1 / 6.93) * Real.log (3 * (k : ℝ) * Real.log (k : ℝ)) *
        (Real.log (k : ℝ)) ^ 2) = (3e11 * (1 + 1 / 6.93)) * P := by dsimp only [P]; ring
    nlinarith [show (3e11 : ℝ) * (1 + 1 / 6.93) < 3.45e11 by norm_num]
  have hstep3 : Real.log 73 < 0.05e11 * P := by
    have hP_gt : 150 < P := by
      have hsq : (25 : ℝ) < (Real.log (k : ℝ)) ^ 2 := by nlinarith
      nlinarith [show (6 : ℝ) < Real.log (3 * (k : ℝ) * Real.log (k : ℝ)) by linarith]
    linarith
  linarith [show (3.45e11 : ℝ) * P + 0.05e11 * P = 3.5e11 * P by ring,
    show 3.5e11 * (Real.log (k : ℝ)) ^ 2 * Real.log (3 * (k : ℝ) * Real.log (k : ℝ)) =
      3.5e11 * P by dsimp only [P]; ring]

/-- **Absolute upper bounds on $k$ and $n$**: Every solution $(k, n)$ to
$L_n^{(k)} = \lvert\mathrm{Disc}(g_k)\rvert$ with $k > 200$ satisfies
$k < 7 \cdot 10^{16}$ and $n < 4 \cdot 10^{18}$. -/
theorem lemma_k_n_abs_bounds {k n : ℕ} (hsol : IsMainSolution k n) (hk : 200 < k) :
    k < 7 * 10 ^ 16 ∧ n < 4 * 10 ^ 18 := by
  have ⟨_, hn_lo, hn_hi⟩ := lemma_n_bounds hsol
  have hkr : (201 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog2_lo : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hlogk_div : (7.6 : ℝ) < Real.log (k : ℝ) / Real.log 2 :=
    log_201_div_log_2_gt.trans_le
      (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) hkr) hlog2_pos.le)
  have hmul76 : ((k : ℝ) - 2) * 7.6 < ((k : ℝ) - 2) * Real.log (k : ℝ) / Real.log 2 := by
    rw [mul_div_assoc]; exact mul_lt_mul_of_pos_left hlogk_div (by linarith)
  have h1700_lt_n : (1700 : ℝ) < (n : ℝ) := by linarith
  have hlogk_gt5 : (5 : ℝ) < Real.log (k : ℝ) := by
    linarith [(lt_div_iff₀ hlog2_pos).mp hlogk_div]
  have hn_lt_3klogk : (n : ℝ) < 3 * (k : ℝ) * Real.log (k : ℝ) := by
    have hdiv : ((k : ℝ) - 2) * Real.log (k : ℝ) / Real.log 2 <
        1.5 * (k : ℝ) * Real.log (k : ℝ) := by
      rw [div_lt_iff₀ hlog2_pos]
      have : (k : ℝ) - 2 < 1.5 * Real.log 2 * (k : ℝ) := by nlinarith
      nlinarith [mul_lt_mul_of_pos_right this (show 0 < Real.log (k : ℝ) by linarith)]
    nlinarith
  have hnk : (k : ℝ) + 3 < (n : ℝ) := by linarith
  obtain ⟨ε, hε, hΓ⟩ := exists_sign_abs_gamma_lt hsol hk
  have hΓ_ne := gamma_ne_zero (n := n) hk ε hε
  let γ : Fin 3 → ℕ := ![3 * (k - 1) ^ 2, 2, k]
  let b : Fin 3 → ℤ := ![-ε, ((k : ℤ) - (n : ℤ) + 3) * ε, (k : ℤ) * ε]
  have hγ_gt1 : ∀ i : Fin 3, 1 < γ i := fun i ↦ by
    fin_cases i <;> dsimp [γ]
    · have : 200 ≤ k - 1 := by omega
      nlinarith
    · decide
    · omega
  have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hprod_eq : (∏ i : Fin 3, (γ i : ℝ) ^ b i) =
      ((3 * ((k : ℝ) - 1) ^ 2)⁻¹ * (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 3) * (k : ℝ) ^ k) ^ ε := by
    rw [Fin.prod_univ_three]; dsimp [γ, b]; push_cast
    rw [hkm1, zpow_neg, zpow_mul, zpow_mul, zpow_natCast]
    rcases hε with rfl | rfl
    · simp
    · simp; ring
  have hB_le : ∀ i : Fin 3, |(b i : ℝ)| ≤ (n : ℝ) := fun i ↦ by
    have habsε : |(ε : ℝ)| = 1 := by rcases hε with rfl | rfl <;> norm_num
    fin_cases i <;> dsimp [b]
    · rw [Int.cast_neg, abs_neg, habsε]; linarith
    · rw [Int.cast_mul, abs_mul, habsε, mul_one]; push_cast
      rw [abs_of_neg (by linarith)]; linarith
    · rw [Int.cast_mul, abs_mul, habsε, mul_one]; push_cast
      rw [abs_of_pos hk_pos]; linarith
  have hmat :=
    theorem_matveev_pos_int γ b (n : ℝ) hγ_gt1 (hprod_eq.symm ▸ hΓ_ne) hB_le
  rw [hprod_eq, Fin.prod_univ_three] at hmat; dsimp [γ] at hmat; push_cast at hmat
  rw [hkm1] at hmat
  have hlogΓ_lt := Real.log_lt_log (abs_pos.mpr hΓ_ne) hΓ
  rw [Real.log_div (by norm_num) (Real.rpow_pos_of_pos two_pos _).ne',
    Real.log_rpow two_pos] at hlogΓ_lt
  have hraw : ((k : ℝ) / 2) * Real.log 2 - Real.log 73 <
      1.4 * (30 : ℝ) ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (1 + Real.log (n : ℝ)) *
        (Real.log (3 * ((k : ℝ) - 1) ^ 2) * Real.log 2 * Real.log (k : ℝ)) := by
    have h36 : (30 : ℝ) ^ (3 + 3) = (30 : ℝ) ^ 6 := rfl; linarith
  have hmain := matveev_reduce_ineq hk h1700_lt_n hn_lt_3klogk hlogk_gt5 hraw
  have hk_lt : k < 7 * 10 ^ 16 := by
    by_contra hge; exact matveev_main_ineq_impossible (by omega) hmain
  have hn_lt : n < 4 * 10 ^ 18 := by
    have hk_lt256 : (k : ℝ) < (2 : ℝ) ^ 56 := by
      exact_mod_cast (lt_of_lt_of_le hk_lt (by decide : 7 * 10 ^ 16 ≤ 2 ^ 56))
    have hlogk_lt56 : Real.log (k : ℝ) / Real.log 2 < 56 := by
      rw [div_lt_iff₀ hlog2_pos]
      simpa [Real.log_pow] using Real.log_lt_log hk_pos hk_lt256
    have hkR : (k : ℝ) < 7 * (10 : ℝ) ^ 16 := by exact_mod_cast hk_lt
    have hnR : (n : ℝ) < 4 * (10 : ℝ) ^ 18 := by
      have h1 : ((k : ℝ) - 2) * Real.log (k : ℝ) / Real.log 2 < ((k : ℝ) - 2) * 56 := by
        rw [mul_div_assoc]; exact mul_lt_mul_of_pos_left hlogk_lt56 (by linarith)
      linarith
    exact_mod_cast hnR
  exact ⟨hk_lt, hn_lt⟩

/-! ### Quotient Bounds ($8 \le \lfloor n / (k + 1) \rfloor \le 56$) and Boundary Witnesses -/

/-- **Sharp quotient bounds**: For every solution $(k, n)$ to
$L_n^{(k)} = \lvert\mathrm{Disc}(g_k)\rvert$, the quotient $m = \lfloor n / (k + 1) \rfloor$
satisfies $8 \le m \le 56$. -/
theorem quotient_bounds {k n : ℕ} (hsol : IsMainSolution k n) :
    8 ≤ n / (k + 1) ∧ n / (k + 1) ≤ 56 := by
  have ⟨hk200, hn_lo, hn_hi⟩ := lemma_n_bounds hsol
  have ⟨hk_lt, _⟩ := lemma_k_n_abs_bounds hsol hk200
  have hkr : (201 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk200
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogk_lo : (7.6 : ℝ) < Real.log (k : ℝ) / Real.log 2 :=
    log_201_div_log_2_gt.trans_le
      (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) hkr) hlog2_pos.le)
  have hm_lo : 8 ≤ n / (k + 1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos k)]
    have h1 : ((k : ℝ) - 2) * 7.6 < ((k : ℝ) - 2) * Real.log (k : ℝ) / Real.log 2 := by
      rw [mul_div_assoc]; exact mul_lt_mul_of_pos_left hlogk_lo (by linarith)
    have hltR : ((8 * (k + 1) : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
    exact le_of_lt (by exact_mod_cast hltR)
  have hm_hi : n / (k + 1) ≤ 56 := by
    have hlt57 : n / (k + 1) < 57 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos k)]
      have hk_lt256 : (k : ℝ) < (2 : ℝ) ^ 56 := by
        exact_mod_cast (lt_of_lt_of_le hk_lt (by decide : 7 * 10 ^ 16 ≤ 2 ^ 56))
      have hlogk_hi : Real.log (k : ℝ) / Real.log 2 < 56 := by
        rw [div_lt_iff₀ hlog2_pos]
        simpa [Real.log_pow] using Real.log_lt_log (by linarith) hk_lt256
      have h1 : ((k : ℝ) - 2) * Real.log (k : ℝ) / Real.log 2 < ((k : ℝ) - 2) * 56 := by
        rw [mul_div_assoc]; exact mul_lt_mul_of_pos_left hlogk_hi (by linarith)
      have hltR : (n : ℝ) < ((57 * (k + 1) : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast hltR
    omega
  exact ⟨hm_lo, hm_hi⟩

/-- **Boundary witness for $m = 8$**: At $k = 201$ and $n = 1724$, we have
$200 < k < 7 \cdot 10^{16}$ and $n$ lies strictly inside the interval
$(k + (k-2)\log k / \log 2 - 0.1,\; k + (k-2)\log k / \log 2 + 2.3)$, yet
$\lfloor n / (k + 1) \rfloor = 8 < 9$. -/
theorem errata_m_lower_bound_counterexample :
    let k : ℕ := 201
    let n : ℕ := 1724
    200 < k ∧ k < 7 * 10 ^ 16 ∧
      (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 - 0.1 < (n : ℝ) ∧
      (n : ℝ) < (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 + 2.3 ∧
      n / (k + 1) = 8 := by
  dsimp only
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlo : (107 / 14 : ℝ) < Real.log 201 / Real.log 2 := by
    rw [lt_div_iff₀ hlog2_pos]
    have hlog :=
      Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ 107 < (201 : ℝ) ^ 14)
    rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith
  have hhi : Real.log 201 / Real.log 2 < (176 / 23 : ℝ) := by
    rw [div_lt_iff₀ hlog2_pos]
    have hlog :=
      Real.log_lt_log (by positivity) (by norm_num : (201 : ℝ) ^ 23 < (2 : ℝ) ^ 176)
    rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith
  refine ⟨by decide, by decide, ?_, ?_, by decide⟩
  · norm_num; rw [mul_div_assoc]; linarith
  · norm_num; rw [mul_div_assoc]; linarith

/-- **Boundary witness for $m = 56$**: At $k = 3 \cdot 2^{54} < 7 \cdot 10^{16}$, there exists
$n \in \mathbb{N}$ lying strictly inside the interval
$(k + (k-2)\log k / \log 2 - 0.1,\; k + (k-2)\log k / \log 2 + 2.3)$ with
$\lfloor n / (k + 1) \rfloor = 56 > 55$. -/
theorem errata_m_upper_bound_counterexample :
    ∃ k n : ℕ, 200 < k ∧ k < 7 * 10 ^ 16 ∧
      (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 - 0.1 < (n : ℝ) ∧
      (n : ℝ) < (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 + 2.3 ∧
      n / (k + 1) = 56 := by
  let k : ℕ := 3 * 2 ^ 54
  set L : ℝ := (k : ℝ) + ((k : ℝ) - 2) * Real.log (k : ℝ) / Real.log 2 - 0.1
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog3_lo : (3 / 2 : ℝ) < Real.log 3 / Real.log 2 := by
    rw [lt_div_iff₀ hlog2_pos]
    have hlog :=
      Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ 3 < (3 : ℝ) ^ 2)
    rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith
  have hlog3_hi : Real.log 3 / Real.log 2 < (8 / 5 : ℝ) := by
    rw [div_lt_iff₀ hlog2_pos]
    have hlog :=
      Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ 5 < (2 : ℝ) ^ 8)
    rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith
  have hkval : (k : ℝ) = 3 * (2 : ℝ) ^ 54 := by dsimp [k]; norm_num
  have hlogk : Real.log (k : ℝ) / Real.log 2 = 54 + Real.log 3 / Real.log 2 := by
    rw [hkval, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; field_simp [hlog2_pos.ne']; ring
  have hL_ge : ((56 * (k + 1) : ℕ) : ℝ) ≤ L := by
    dsimp only [L]; rw [mul_div_assoc, hlogk]; push_cast; nlinarith
  have hL_hi : L + 1 < ((57 * (k + 1) : ℕ) : ℝ) := by
    dsimp only [L]; rw [mul_div_assoc, hlogk]; push_cast; nlinarith
  let n : ℕ := Nat.floor L + 1
  have hn_gt : L < (n : ℝ) := by dsimp only [n]; push_cast; exact Nat.lt_floor_add_one L
  have hn_le : (n : ℝ) ≤ L + 1 := by
    dsimp only [n]; push_cast
    linarith [Nat.floor_le (le_trans (Nat.cast_nonneg _) hL_ge)]
  have hn_div : n / (k + 1) = 56 := by
    have hlt56 : 56 * (k + 1) < n := by exact_mod_cast lt_of_le_of_lt hL_ge hn_gt
    have h1 := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr (le_of_lt hlt56)
    have h2 := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr
      (by exact_mod_cast lt_of_le_of_lt hn_le hL_hi : n < 57 * (k + 1))
    exact le_antisymm (Nat.le_of_lt_succ h2) h1
  refine ⟨k, n, by decide, by decide, hn_gt, ?_, hn_div⟩
  dsimp only [L] at hn_le; linarith

end Papers.arxiv_2504_02514

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, "On the Largest Prime factor
   of the k-generalized Pell numbers", arXiv:2504.19052 (v1), https://arxiv.org/abs/2504.19052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.LehmerSequence.PrimitiveDivisor
public import Papers.arxiv_2504_19052.KPellIdentities

import PaperLib.NumberTheory.LehmerSequence.Archimedean
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Carmichael's Primitive Divisor Theorem, Smooth Fibonacci Numbers, and Initial $k$-Pell Elimination

This module formalizes Subsection 4.1 (*The case $4 \le n \le k + 1$*) of Herbert Batte,
*"On the Largest Prime factor of the $k$-generalized Pell numbers"* (`arXiv:2504.19052v1`),
proving in Lean under standard Lean axioms all cited Fibonacci results (Carmichael's
primitive divisor theorem, the Fibonacci power-of-two classification, and the Bravo–Luca
$\{2, 3, 5, 7\}$-smooth Fibonacci classification) and deducing that no $k$-generalized Pell number
$P_n^{(k)}$ with $4 \le n \le k + 1$ has all prime factors at most $7$.

## Main declarations

- **Bridge between `fib` and `lehmerSeqInt 1 (-1)` and Fibonacci ranks of appearance**:
  - `lehmerSeqInt_fib_eq`: identification `lehmerSeqInt 1 (-1) m = (Nat.fib m : ℤ)` for all
    `m : ℕ`.
  - `dvd_fib_iff_lehmerRank_dvd`: divisibility equivalence
    `d ∣ Nat.fib m ↔ lehmerRank 1 (-1) d ∣ m` for every `d ≥ 1` and `m : ℕ`.
  - `lehmerRank_fib_two`, `lehmerRank_fib_three`, `lehmerRank_fib_five`,
    `lehmerRank_fib_seven`: explicit ranks of appearance `3`, `4`, `5`, and `8` of `2`, `3`,
    `5`, and `7` in the Fibonacci sequence.
- **Carmichael's primitive divisor theorem for Fibonacci numbers**:
  - `one_lt_lehmerIntrinsicPart_fib`: strict nontriviality `1 < lehmerIntrinsicPart 1 (-1) m`
    for all `m ≥ 13`.
  - `exists_prime_lehmerRank_fib_eq`: existence of a prime `p` with `lehmerRank 1 (-1) p = m`
    for all `m ≥ 13`.
  - `exists_primitive_prime_dvd_fib`: Carmichael's theorem asserting that for every `m ≥ 13`,
    `Nat.fib m` has a prime divisor `p` dividing no `Nat.fib j` with `1 ≤ j < m`.
- **Powers of two and $\{2, 3, 5, 7\}$-smooth numbers in the Fibonacci sequence**:
  - `maxPrimeFac_le_seven_iff_exists_sevenSmooth`: characterization of positive natural numbers
    with `maxPrimeFac ≤ 7` as products `2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d`.
  - `fib_eq_two_pow_iff`, `exists_two_pow_fib_iff`: complete classification of Fibonacci
    powers of two (`F_1 = F_2 = 1`, `F_3 = 2`, `F_6 = 8`).
  - `fib_eq_sevenSmooth_iff`, `exists_sevenSmooth_fib_iff`,
    `maxPrimeFac_fib_le_seven_iff`: complete classification of $\{2, 3, 5, 7\}$-smooth
    Fibonacci numbers (`m ∈ {1, 2, 3, 4, 5, 6, 8, 12}`).
- **Elimination of initial $k$-generalized Pell indices `4 ≤ n ≤ k + 1`**:
  - `maxPrimeFacConv_le_seven_iff_exists_sevenSmooth`: equivalence between
    `maxPrimeFacConv m ≤ 7` and `∃ a b c d, m = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d` for `m ≥ 1`.
  - `kPellStdSeq_not_sevenSmooth_of_le_add_one`,
    `lt_maxPrimeFacConv_kPellStdSeq_of_le_add_one`: for `4 ≤ n ≤ k + 1`,
    `P_n^{(k)} ≠ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d` and `7 < (P_n^{(k)}).maxPrimeFacConv`.
  - `add_one_lt_of_maxPrimeFacConv_le_seven`,
    `add_one_lt_of_kPellStdSeq_eq_sevenSmooth`: whenever `4 ≤ n` and `P_n^{(k)}` is
    `7`-smooth, necessarily `k + 1 < n`.

## Source correspondence

From `main.tex` (`arXiv:2504.19052v1`), Subsection 4.1
(*The case $4 \le n \le k + 1$*, lines 567–588):
- Fibonacci Lehmer bridge and small-prime ranks of appearance: `lehmerSeqInt_fib_eq`,
  `dvd_fib_iff_lehmerRank_dvd`, `lehmerRank_fib_two`, `lehmerRank_fib_three`,
  `lehmerRank_fib_five`, `lehmerRank_fib_seven`.
- Carmichael's primitive divisor theorem for $F_m$ ($m \ge 13$, line 585):
  `one_lt_lehmerIntrinsicPart_fib`, `exists_prime_lehmerRank_fib_eq`,
  `exists_primitive_prime_dvd_fib`.
- Fibonacci powers of two ($1, 2, 8$, line 585): `fib_eq_two_pow_iff`,
  `exists_two_pow_fib_iff`.
- $\{2, 3, 5, 7\}$-smooth Fibonacci classification (`\eqref{fm}`, lines 573–583):
  `maxPrimeFac_le_seven_iff_exists_sevenSmooth`, `fib_eq_sevenSmooth_iff`,
  `exists_sevenSmooth_fib_iff`, `maxPrimeFac_fib_le_seven_iff`.
- Elimination of $4 \le n \le k + 1$ for $P_n^{(k)}$ (`main.tex` lines 571–587):
  `maxPrimeFacConv_le_seven_iff_exists_sevenSmooth`,
  `kPellStdSeq_not_sevenSmooth_of_le_add_one`,
  `lt_maxPrimeFacConv_kPellStdSeq_of_le_add_one`,
  `add_one_lt_of_maxPrimeFacConv_le_seven`,
  `add_one_lt_of_kPellStdSeq_eq_sevenSmooth`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_19052

open Nat Int

section FibonacciLehmerBridge

/-- Identification of the integer Lehmer sequence at the Fibonacci parameters `(1, -1)` with the
cast of `fib`. -/
theorem lehmerSeqInt_fib_eq (m : ℕ) : lehmerSeqInt 1 (-1) m = (m.fib : ℤ) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lehmerSeqInt_add_two, ite_self, one_mul, ih1, ih0, Nat.fib_add_two]
    push_cast
    ring

/-- For every `d ≥ 1` and `m : ℕ`, `d` divides `Nat.fib m` if and only if the Fibonacci rank of
appearance `lehmerRank 1 (-1) d` divides `m`. -/
theorem dvd_fib_iff_lehmerRank_dvd {d m : ℕ} (hd : 1 ≤ d) :
    d ∣ m.fib ↔ lehmerRank 1 (-1) d ∣ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [← Int.natCast_dvd_natCast, ← lehmerSeqInt_fib_eq,
      IsLehmerPair.dvd_lehmerSeqInt_iff fibLehmerZeta fibLehmerEta hd hm]
    exact and_iff_right (Nat.coprime_one_right d)

private lemma lehmerRank_fib_eq_of_dvd {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hdvd : d ∣ r.fib) (hmin : ∀ k ∈ Finset.Icc 1 (r - 1), ¬ d ∣ k.fib) :
    lehmerRank 1 (-1) d = r := by
  have hcop : Nat.Coprime d (-1 : ℤ).natAbs := Nat.coprime_one_right d
  have hpos : 1 ≤ lehmerRank 1 (-1) d := lehmerRank_pos 1 hd hcop
  have hle : lehmerRank 1 (-1) d ≤ r :=
    lehmerRank_le_of_dvd hd hcop hr (lehmerSeqInt_fib_eq r ▸ Int.natCast_dvd_natCast.mpr hdvd)
  have hrdvd : d ∣ (lehmerRank 1 (-1) d).fib := by
    have h := dvd_lehmerSeqInt_lehmerRank 1 hd hcop
    rwa [lehmerSeqInt_fib_eq, Int.natCast_dvd_natCast] at h
  by_contra hne
  exact hmin (lehmerRank 1 (-1) d) (Finset.mem_Icc.mpr ⟨hpos, by omega⟩) hrdvd

/-- The rank of appearance of `2` in the Fibonacci sequence is `3`. -/
@[simp, grind =]
theorem lehmerRank_fib_two : lehmerRank 1 (-1) 2 = 3 :=
  lehmerRank_fib_eq_of_dvd (by decide) (by decide) (by decide) (by decide)

/-- The rank of appearance of `3` in the Fibonacci sequence is `4`. -/
@[simp, grind =]
theorem lehmerRank_fib_three : lehmerRank 1 (-1) 3 = 4 :=
  lehmerRank_fib_eq_of_dvd (by decide) (by decide) (by decide) (by decide)

/-- The rank of appearance of `5` in the Fibonacci sequence is `5`. -/
@[simp, grind =]
theorem lehmerRank_fib_five : lehmerRank 1 (-1) 5 = 5 :=
  lehmerRank_fib_eq_of_dvd (by decide) (by decide) (by decide) (by decide)

/-- The rank of appearance of `7` in the Fibonacci sequence is `8`. -/
@[simp, grind =]
theorem lehmerRank_fib_seven : lehmerRank 1 (-1) 7 = 8 :=
  lehmerRank_fib_eq_of_dvd (by decide) (by decide) (by decide) (by decide)

end FibonacciLehmerBridge

section CarmichaelPrimitiveDivisor

private lemma le_two_mul_totient_sq (m : ℕ) : m ≤ 2 * m.totient ^ 2 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | n
    · simp
    · decide
    · by_cases hodd : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ (n + 2)
      · obtain ⟨p, hp, hp2, hpk⟩ := hodd
        set a := (n + 2).factorization p
        have ha_pos : 1 ≤ a := hp.factorization_pos_of_dvd (by omega) hpk
        have hdvd : p ^ a ∣ (n + 2) := Nat.ordProj_dvd (n + 2) p
        set q := (n + 2) / p ^ a
        have hmul : p ^ a * q = n + 2 := Nat.mul_div_cancel' hdvd
        have hnpq : ¬ p ∣ q := fun ⟨r, hr⟩ ↦ by
          have hdvd_succ : p ^ (a + 1) ∣ (n + 2) :=
            ⟨r, by rw [← hmul, hr, pow_succ]; ring⟩
          have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hdvd_succ
          omega
        have hcop : Nat.Coprime (p ^ a) q := (hp.coprime_iff_not_dvd.mpr hnpq).pow_left a
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hpa_gt : 1 < p ^ a := one_lt_pow₀ (by omega) (by omega)
        have hq_lt : q < n + 2 := Nat.div_lt_self (by omega) hpa_gt
        have hq_le : q ≤ 2 * q.totient ^ 2 := ih q hq_lt
        have hpa_le : p ^ a ≤ (p ^ a).totient ^ 2 := by
          rw [Nat.totient_prime_pow hp (by omega), mul_pow, ← pow_mul]
          have h1 : p ^ (a - 1) ≤ p ^ ((a - 1) * 2) :=
            Nat.pow_le_pow_right hp.pos (by omega)
          have h2 : p ≤ (p - 1) ^ 2 := by
            have hp_eq : p = (p - 1) + 1 := by omega
            have hp1_ge : 2 ≤ p - 1 := by omega
            nlinarith
          calc
            p ^ a = p ^ (a - 1) * p := by rw [← pow_succ, show a - 1 + 1 = a by omega]
            _ ≤ p ^ ((a - 1) * 2) * (p - 1) ^ 2 := Nat.mul_le_mul h1 h2
        calc
          n + 2 = p ^ a * q := hmul.symm
          _ ≤ (p ^ a).totient ^ 2 * (2 * q.totient ^ 2) := Nat.mul_le_mul hpa_le hq_le
          _ = 2 * ((p ^ a).totient * q.totient) ^ 2 := by ring
          _ = 2 * (n + 2).totient ^ 2 := by rw [← hmul, Nat.totient_mul hcop]
      · push Not at hodd
        set a := (n + 2).factorization 2
        have hk_eq : n + 2 = 2 ^ a := by
          refine Nat.eq_of_factorization_eq (by omega) (pow_ne_zero a two_ne_zero) fun p ↦ ?_
          by_cases hp : p.Prime
          · rcases eq_or_ne p 2 with rfl | hp2
            · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                Nat.prime_two.factorization_self, mul_one]
            · have hndvd : ¬ p ∣ (n + 2) := hodd p hp hp2
              have h2p : (2 : ℕ).factorization p = 0 := by
                by_contra hpos
                exact hp2 (Nat.prime_two.eq_of_factorization_pos hpos).symm
              rw [Nat.factorization_eq_zero_of_not_dvd hndvd, Nat.factorization_pow,
                Finsupp.smul_apply, smul_eq_mul, h2p, mul_zero]
          · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
        have ha_pos : 1 ≤ a := by
          by_contra! ha0
          have ha_eq : a = 0 := by omega
          rw [ha_eq, pow_zero] at hk_eq
          omega
        rw [hk_eq, Nat.totient_prime_pow Nat.prime_two (by omega)]
        simp only [show 2 - 1 = 1 from rfl, mul_one, ← pow_mul]
        calc
          2 ^ a ≤ 2 ^ (1 + (a - 1) * 2) := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 2 * 2 ^ ((a - 1) * 2) := by rw [pow_add, pow_one]

private lemma eight_mul_sq_mul_five_pow_lt_eight_pow {t : ℕ} (ht : 17 ≤ t) :
    8 * t ^ 2 * 5 ^ t < 8 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have hstep : 40 * (t + 1) ^ 2 ≤ 64 * t ^ 2 := by nlinarith
    calc
      8 * (t + 1) ^ 2 * 5 ^ (t + 1)
        = (40 * (t + 1) ^ 2) * 5 ^ t := by rw [pow_succ]; ring
      _ ≤ (64 * t ^ 2) * 5 ^ t := Nat.mul_le_mul_right _ hstep
      _ = 8 * (8 * t ^ 2 * 5 ^ t) := by ring
      _ < 8 * 8 ^ t := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 8 ^ (t + 1) := by rw [pow_succ']

private lemma seventeen_le_totient_of_sixty_one_le {m : ℕ} (hm : 61 ≤ m) :
    17 ≤ m.totient := by
  have htot_pos : 0 < m.totient := Nat.totient_pos.mpr (by omega)
  by_cases htwo : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 ≤ p ∧ p < q ∧ p ∣ m ∧ q ∣ m
  · obtain ⟨p, q, hp, hq, hp5, hpq, hpm, hqm⟩ := htwo
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq.ne
    have hdvd_tot : (p * q).totient ∣ m.totient :=
      Nat.totient_dvd_of_dvd (hcop.mul_dvd_of_dvd_of_dvd hpm hqm)
    have hle : (p * q).totient ≤ m.totient := Nat.le_of_dvd htot_pos hdvd_tot
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq] at hle
    have hq7 : 7 ≤ q := by
      by_contra! hq6
      have hq_eq : q = 6 := by omega
      subst hq_eq
      exact absurd hq (by decide)
    have hp4 : 4 ≤ p - 1 := by omega
    have hq6 : 6 ≤ q - 1 := by omega
    nlinarith
  · push Not at htwo
    have hdiv := Nat.div_totient_eq_prod_primeFactors (by omega : m ≠ 0)
    rw [← Finset.prod_filter_mul_prod_filter_not m.primeFactors (· < 5)] at hdiv
    have hlt5_sub : m.primeFactors.filter (· < 5) ⊆ ({2, 3} : Finset ℕ) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpf, hlt5⟩
      have hprime := Nat.prime_of_mem_primeFactors hpf
      have hp2 := hprime.two_le
      interval_cases p
      · decide
      · decide
      · exact absurd hprime (by decide)
    have hprod_lt5 : ∏ p ∈ m.primeFactors.filter (· < 5), (p : ℝ) / ((p : ℝ) - 1) ≤ 3 := by
      calc
        ∏ p ∈ m.primeFactors.filter (· < 5), (p : ℝ) / ((p : ℝ) - 1)
          ≤ ∏ p ∈ ({2, 3} : Finset ℕ), (p : ℝ) / ((p : ℝ) - 1) := by
            refine Finset.prod_le_prod_of_subset_of_one_le₀ hlt5_sub (fun p hp ↦ ?_)
              (fun p hp _ ↦ ?_)
            · have hcases : p = 2 ∨ p = 3 := by simpa using hlt5_sub hp
              rcases hcases with rfl | rfl <;> norm_num
            · have hcases : p = 2 ∨ p = 3 := by simpa using hp
              rcases hcases with rfl | rfl <;> norm_num
        _ = 3 := by rw [Finset.prod_pair (by decide)]; norm_num
    set L := m.primeFactors.filter (fun p ↦ ¬ p < 5)
    have hcard_L : L.card ≤ 1 := by
      refine Finset.card_le_one_iff.mpr fun {p q} hp hq ↦ ?_
      rcases Finset.mem_filter.mp hp with ⟨hpf, hp5⟩
      rcases Finset.mem_filter.mp hq with ⟨hqf, hq5⟩
      have hp_pr := Nat.prime_of_mem_primeFactors hpf
      have hq_pr := Nat.prime_of_mem_primeFactors hqf
      rcases lt_trichotomy p q with hlt | heq | hgt
      · exact absurd (Nat.dvd_of_mem_primeFactors hqf)
          (htwo p q hp_pr hq_pr (by omega) hlt (Nat.dvd_of_mem_primeFactors hpf))
      · exact heq
      · exact absurd (Nat.dvd_of_mem_primeFactors hpf)
          (htwo q p hq_pr hp_pr (by omega) hgt (Nat.dvd_of_mem_primeFactors hqf))
    have hprod_ge5 : ∏ p ∈ L, (p : ℝ) / ((p : ℝ) - 1) ≤ 5 / 4 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_L with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty]; norm_num
      · obtain ⟨p, hpL⟩ := Finset.card_eq_one.mp h1
        have hp_mem : p ∈ L := hpL ▸ Finset.mem_singleton_self p
        have hp5 : 5 ≤ (p : ℝ) := by exact_mod_cast not_lt.mp (Finset.mem_filter.mp hp_mem).2
        rw [hpL, Finset.prod_singleton, div_le_iff₀ (by linarith)]
        linarith
    have hratio : (m : ℝ) / (m.totient : ℝ) ≤ 15 / 4 := by
      rw [hdiv]
      nlinarith [mul_le_mul hprod_lt5 hprod_ge5
        (Finset.prod_nonneg fun p hp ↦ by
          have hp2 : (2 : ℝ) ≤ p := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)).two_le
          exact div_nonneg (by linarith) (by linarith))
        (by norm_num : (0 : ℝ) ≤ 3)]
    have htot_r : 0 < (m.totient : ℝ) := by exact_mod_cast htot_pos
    have hm_r : (61 : ℝ) ≤ m := by exact_mod_cast hm
    have htot_ge : (244 / 15 : ℝ) ≤ m.totient := by
      have hmul := (div_le_iff₀ htot_r).mp hratio
      linarith
    have h16 : ¬ m.totient ≤ 16 := by
      intro hle16
      have hle_r : (m.totient : ℝ) ≤ 16 := by exact_mod_cast hle16
      linarith
    omega

private lemma four_mul_mul_five_pow_totient_lt {m : ℕ} (hm : 13 ≤ m)
    (hne : m ∉ ({14, 15, 16, 18, 20, 24, 30} : Finset ℕ)) :
    4 * m * 5 ^ m.totient < 8 ^ m.totient := by
  by_cases hm60 : m ≤ 60
  · have hcheck : ∀ k ∈ (Finset.Icc 13 60).filter
        (fun k ↦ k ∉ ({14, 15, 16, 18, 20, 24, 30} : Finset ℕ)),
        4 * k * 5 ^ k.totient < 8 ^ k.totient := by decide
    exact hcheck m (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, hm60⟩, hne⟩)
  · have ht : 17 ≤ m.totient := seventeen_le_totient_of_sixty_one_le (by omega)
    calc
      4 * m * 5 ^ m.totient
        ≤ 4 * (2 * m.totient ^ 2) * 5 ^ m.totient :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (le_two_mul_totient_sq m))
      _ = 8 * m.totient ^ 2 * 5 ^ m.totient := by ring
      _ < 8 ^ m.totient := eight_mul_sq_mul_five_pow_lt_eight_pow ht

private lemma eight_fifths_lt_norm_fibLehmerZeta : (8 / 5 : ℝ) < ‖fibLehmerZeta‖ := by
  have hs5 : (11 / 5 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [fibLehmerZeta_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  linarith

private lemma norm_fibLehmerEta_div_lt_two_fifths :
    ‖fibLehmerEta / fibLehmerZeta‖ < 2 / 5 := by
  have hs5_lo : (11 / 5 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs5_hi : Real.sqrt 5 < 9 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hzeta : (8 / 5 : ℝ) < ‖fibLehmerZeta‖ := eight_fifths_lt_norm_fibLehmerZeta
  have heta : ‖fibLehmerEta‖ < 5 / 8 := by
    rw [fibLehmerEta_def, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  rw [norm_div, div_lt_iff₀ (by linarith)]
  linarith

private lemma abs_log_norm_one_sub_fib_pow_le {d : ℕ} (hd : 1 ≤ d) :
    |Real.log ‖1 - (fibLehmerEta / fibLehmerZeta) ^ d‖| ≤ (5 / 3 : ℝ) * (2 / 5 : ℝ) ^ d := by
  set z : ℂ := (fibLehmerEta / fibLehmerZeta) ^ d
  set r : ℝ := (2 / 5 : ℝ) ^ d
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 2 / 5 := by
    simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2 / 5)
      (by norm_num) hd
  have hz_le : ‖z‖ ≤ r := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) norm_fibLehmerEta_div_lt_two_fifths.le d
  have hlb : 1 - r ≤ ‖(1 : ℂ) - z‖ := by
    have htri : (1 : ℝ) - ‖z‖ ≤ ‖(1 : ℂ) - z‖ := by simpa using norm_sub_norm_le (1 : ℂ) z
    linarith
  have hub : ‖(1 : ℂ) - z‖ ≤ 1 + r := by
    have htri : ‖(1 : ℂ) - z‖ ≤ 1 + ‖z‖ := by simpa using norm_sub_le (1 : ℂ) z
    linarith
  have h1r_pos : 0 < 1 - r := by linarith
  have hnorm_pos : 0 < ‖(1 : ℂ) - z‖ := h1r_pos.trans_le hlb
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hinv : Real.log ((1 - r)⁻¹) ≤ (1 - r)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1r_pos)
    rw [Real.log_inv] at hinv
    have hdiv : (1 - r)⁻¹ - 1 ≤ (5 / 3 : ℝ) * r := by
      have heq : (1 - r)⁻¹ - 1 = r / (1 - r) := by field_simp [h1r_pos.ne']; ring
      rw [heq, div_le_iff₀ h1r_pos]
      nlinarith
    linarith [Real.log_le_log h1r_pos hlb]
  · calc
      Real.log ‖(1 : ℂ) - z‖ ≤ Real.log (1 + r) := Real.log_le_log hnorm_pos hub
      _ ≤ (1 + r) - 1 := Real.log_le_sub_one_of_pos (by linarith)
      _ ≤ (5 / 3 : ℝ) * r := by linarith

private lemma sum_Icc_geom_two_fifths_lt (m : ℕ) :
    ∑ d ∈ Finset.Icc 1 m, (5 / 3 : ℝ) * (2 / 5 : ℝ) ^ d < 10 / 9 := by
  have htele : ∑ k ∈ Finset.range m, (5 / 3 : ℝ) * (2 / 5 : ℝ) ^ (k + 1) =
      (10 / 9 : ℝ) - (10 / 9 : ℝ) * (2 / 5 : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hsub : Finset.Icc 1 m ⊆ (Finset.range m).map ⟨(· + 1), add_left_injective 1⟩ := by
    intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨hd1, hdm⟩
    exact Finset.mem_map.mpr ⟨d - 1, Finset.mem_range.mpr (by omega), by dsimp; omega⟩
  have hle := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
    (Finset.sum_map _ _ (fun d : ℕ ↦ (5 / 3 : ℝ) * (2 / 5 : ℝ) ^ d))
  dsimp only [Function.Embedding.coeFn_mk] at hle
  have hpos : 0 < (10 / 9 : ℝ) * (2 / 5 : ℝ) ^ m := by positivity
  linarith

private lemma ten_ninths_lt_log_four : (10 / 9 : ℝ) < Real.log 4 := by
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_hi : Real.sqrt 2 < 17 / 12 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hinv_le : Real.log ((Real.sqrt 2)⁻¹) ≤ (Real.sqrt 2)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hs2_pos)
  have hinv_eq : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp [hs2_pos.ne']
    rw [sq, Real.mul_self_sqrt (by norm_num)]
  rw [Real.log_inv, hinv_eq] at hinv_le
  have h4 : (4 : ℝ) = (Real.sqrt 2) ^ 4 := by
    calc
      (4 : ℝ) = ((Real.sqrt 2) ^ 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      _ = (Real.sqrt 2) ^ 4 := by ring
  rw [h4, Real.log_pow]
  push_cast
  linarith

private lemma lt_natAbs_lehmerCyclotomicInt_of_pow_lt {m : ℕ} (hm : 3 ≤ m)
    (hpow : 4 * m * 5 ^ m.totient < 8 ^ m.totient) :
    m < (lehmerCyclotomicInt 1 (-1) m).natAbs := by
  have hm1 : 1 ≤ m := by omega
  have hcast : ((lehmerCyclotomicInt 1 (-1) m).natAbs : ℝ) =
      ‖lehmerCyclotomicComplex fibLehmerZeta fibLehmerEta m‖ := by
    rw [← IsLehmerPair.cast_lehmerCyclotomicInt fibLehmerZeta fibLehmerEta 1 (-1) hm,
      Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hcyc_ne : lehmerCyclotomicInt 1 (-1) m ≠ 0 :=
    IsLehmerPair.lehmerCyclotomicInt_ne_zero fibLehmerZeta fibLehmerEta m
  have hphi_pos : 0 < ((lehmerCyclotomicInt 1 (-1) m).natAbs : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hcyc_ne)
  have herr : ∑ d ∈ m.divisors, |Real.log ‖1 - (fibLehmerEta / fibLehmerZeta) ^ d‖| <
      Real.log 4 := by
    have hdiv_sub : m.divisors ⊆ Finset.Icc 1 m := fun d hd ↦
      Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (by omega)
        (Nat.dvd_of_mem_divisors hd)⟩
    calc
      ∑ d ∈ m.divisors, |Real.log ‖1 - (fibLehmerEta / fibLehmerZeta) ^ d‖|
        ≤ ∑ d ∈ m.divisors, (5 / 3 : ℝ) * (2 / 5 : ℝ) ^ d :=
          Finset.sum_le_sum fun d hd ↦ abs_log_norm_one_sub_fib_pow_le (Nat.pos_of_mem_divisors hd)
      _ ≤ ∑ d ∈ Finset.Icc 1 m, (5 / 3 : ℝ) * (2 / 5 : ℝ) ^ d :=
          Finset.sum_le_sum_of_subset_of_nonneg hdiv_sub fun _ _ _ ↦ by positivity
      _ < 10 / 9 := sum_Icc_geom_two_fifths_lt m
      _ < Real.log 4 := ten_ninths_lt_log_four
  have htot_pos : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hzeta_log : Real.log (8 / 5 : ℝ) < Real.log ‖fibLehmerZeta‖ :=
    Real.log_lt_log (by norm_num) eight_fifths_lt_norm_fibLehmerZeta
  have habs := IsLehmerPair.abs_log_norm_lehmerCyclotomicComplex_sub_le
    (ζ := fibLehmerZeta) (η := fibLehmerEta) 1 (-1) hm1
  rw [← hcast] at habs
  have hlog_gt : Real.log ((8 / 5 : ℝ) ^ m.totient / 4) <
      Real.log ((lehmerCyclotomicInt 1 (-1) m).natAbs : ℝ) := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
    linarith [(abs_le.mp habs).1, mul_lt_mul_of_pos_left hzeta_log htot_pos]
  have hm_lt_div : (m : ℝ) < (8 / 5 : ℝ) ^ m.totient / 4 := by
    have hpow_r : (4 : ℝ) * (m : ℝ) * (5 : ℝ) ^ m.totient < (8 : ℝ) ^ m.totient := by
      exact_mod_cast hpow
    rw [div_pow, lt_div_iff₀ (by norm_num), lt_div_iff₀ (by positivity)]
    linarith
  have hlog_m : Real.log (m : ℝ) < Real.log ((lehmerCyclotomicInt 1 (-1) m).natAbs : ℝ) :=
    (Real.log_lt_log (by positivity) hm_lt_div).trans hlog_gt
  exact_mod_cast (Real.log_lt_log_iff (by positivity) hphi_pos).mp hlog_m

private lemma prime_dvd_lehmerIntrinsicPart_fib_of_lehmerRank_eq {m p : ℕ} (hm : 1 ≤ m)
    (hp : p.Prime) (hr : lehmerRank 1 (-1) p = m) :
    p ∣ lehmerIntrinsicPart 1 (-1) m := by
  have : Fact p.Prime := ⟨hp⟩
  have hdvd : (p : ℤ) ∣ lehmerSeqInt 1 (-1) m :=
    hr ▸ dvd_lehmerSeqInt_lehmerRank 1 hp.one_lt.le (Nat.coprime_one_right p)
  have hu_ne : lehmerSeqInt 1 (-1) m ≠ 0 :=
    IsLehmerPair.lehmerSeqInt_ne_zero fibLehmerZeta fibLehmerEta hm
  have hκ_pos : 1 ≤ lehmerEntryVal 1 (-1) p := by
    rw [lehmerEntryVal_def, hr]
    exact ((padicValInt_dvd_iff 1 _).mp (by simpa using hdvd)).resolve_left hu_ne
  have hfac : 0 < (lehmerIntrinsicPart 1 (-1) m).factorization p := by
    rw [IsLehmerPair.factorization_lehmerIntrinsicPart fibLehmerZeta fibLehmerEta hm hp]
    simp only [hr, ↓reduceIte]
    omega
  exact Nat.dvd_of_factorization_pos (by omega)

/-- For every integer `m ≥ 13`, the intrinsic primitive part `lehmerIntrinsicPart 1 (-1) m` of the
`m`-th Fibonacci number is strictly greater than `1`. -/
theorem one_lt_lehmerIntrinsicPart_fib {m : ℕ} (hm : 13 ≤ m) :
    1 < lehmerIntrinsicPart 1 (-1) m := by
  by_cases hmem : m ∈ ({14, 15, 16, 18, 20, 24, 30} : Finset ℕ)
  · have hcases : m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 18 ∨ m = 20 ∨ m = 24 ∨ m = 30 := by
      simpa using hmem
    have hex : ∃ p : ℕ, p.Prime ∧ lehmerRank 1 (-1) p = m := by
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨29, by decide,
          lehmerRank_fib_eq_of_dvd (by decide) (by decide) (by decide) (by decide)⟩
      · exact ⟨61, by decide,
          lehmerRank_fib_eq_of_dvd (by decide) (by decide) (by decide) (by decide)⟩
      · exact ⟨47, by decide,
          lehmerRank_fib_eq_of_dvd (by decide) (by decide) (by decide) (by decide)⟩
      · exact ⟨19, by decide,
          lehmerRank_fib_eq_of_dvd (by decide) (by decide) (by decide) (by decide)⟩
      · exact ⟨41, by decide,
          lehmerRank_fib_eq_of_dvd (by decide) (by decide) (by decide) (by decide)⟩
      · exact ⟨23, by decide,
          lehmerRank_fib_eq_of_dvd (by decide) (by decide) (by decide) (by decide)⟩
      · exact ⟨31, by decide,
          lehmerRank_fib_eq_of_dvd (by decide) (by decide) (by decide) (by decide)⟩
    obtain ⟨p, hp, hr⟩ := hex
    exact hp.one_lt.trans_le (Nat.le_of_dvd (lehmerIntrinsicPart_pos 1 (-1) m)
      (prime_dvd_lehmerIntrinsicPart_fib_of_lehmerRank_eq (by omega) hp hr))
  · have hlt : m < (lehmerCyclotomicInt 1 (-1) m).natAbs :=
      lt_natAbs_lehmerCyclotomicInt_of_pow_lt (by omega)
        (four_mul_mul_five_pow_totient_lt hm hmem)
    rw [IsLehmerPair.natAbs_lehmerCyclotomicInt_eq_mul_lehmerIntrinsicPart
      fibLehmerZeta fibLehmerEta m] at hlt
    have hext : lehmerExtrinsicFactor 1 (-1) m ≤ m :=
      IsLehmerPair.lehmerExtrinsicFactor_le fibLehmerZeta fibLehmerEta hm
    have hpos : 1 ≤ lehmerIntrinsicPart 1 (-1) m := lehmerIntrinsicPart_pos 1 (-1) m
    by_contra! hle1
    have heq1 : lehmerIntrinsicPart 1 (-1) m = 1 := by omega
    rw [heq1, mul_one] at hlt
    omega

/-- For every integer `m ≥ 13`, there exists a prime `p` whose rank of appearance in the Fibonacci
sequence equals `m`. -/
theorem exists_prime_lehmerRank_fib_eq {m : ℕ} (hm : 13 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ lehmerRank 1 (-1) p = m := by
  have hgt := one_lt_lehmerIntrinsicPart_fib hm
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : lehmerIntrinsicPart 1 (-1) m ≠ 1)
  have hne0 : lehmerIntrinsicPart 1 (-1) m ≠ 0 := by omega
  have hfac_pos : 0 < (lehmerIntrinsicPart 1 (-1) m).factorization p :=
    hp.factorization_pos_of_dvd hne0 hdvd
  rw [IsLehmerPair.factorization_lehmerIntrinsicPart fibLehmerZeta fibLehmerEta (by omega) hp]
    at hfac_pos
  by_cases hr : lehmerRank 1 (-1) p = m
  · exact ⟨p, hp, hr⟩
  · simp [hr] at hfac_pos

/-- Carmichael's primitive divisor theorem for Fibonacci numbers: for every `m ≥ 13`, `Nat.fib m`
has a prime factor `p` that divides no earlier positive-index Fibonacci number `Nat.fib j`
(`1 ≤ j < m`). -/
theorem exists_primitive_prime_dvd_fib {m : ℕ} (hm : 13 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m.fib ∧ ∀ j : ℕ, 1 ≤ j → j < m → ¬ p ∣ j.fib := by
  obtain ⟨p, hp, hr⟩ := exists_prime_lehmerRank_fib_eq hm
  refine ⟨p, hp, (dvd_fib_iff_lehmerRank_dvd hp.one_lt.le).mpr (hr ▸ dvd_rfl), fun j hj1 hjm h ↦ ?_⟩
  have hrdvd : m ∣ j := hr ▸ (dvd_fib_iff_lehmerRank_dvd hp.one_lt.le).mp h
  have hle : m ≤ j := Nat.le_of_dvd hj1 hrdvd
  omega

end CarmichaelPrimitiveDivisor

section SmoothFibonacciClassification

private lemma sevenSmooth_ne_zero (a b c d : ℕ) : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d ≠ 0 := by
  positivity

private lemma prime_mem_of_dvd_sevenSmooth {p a b c d : ℕ} (hp : p.Prime)
    (hdvd : p ∣ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  rcases hp.dvd_mul.mp hdvd with h123 | h7
  · rcases hp.dvd_mul.mp h123 with h12 | h5
    · rcases hp.dvd_mul.mp h12 with h2 | h3
      · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
          |>.resolve_left hp.ne_one)
      · exact Or.inr (Or.inl ((Nat.dvd_prime Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
          |>.resolve_left hp.ne_one))
    · exact Or.inr (Or.inr (Or.inl ((Nat.dvd_prime Nat.prime_five).mp (hp.dvd_of_dvd_pow h5)
        |>.resolve_left hp.ne_one)))
  · exact Or.inr (Or.inr (Or.inr ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp
      (hp.dvd_of_dvd_pow h7) |>.resolve_left hp.ne_one)))

private lemma factorization_sevenSmooth (a b c d : ℕ) :
    (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d).factorization 2 = a ∧
      (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d).factorization 3 = b ∧
      (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d).factorization 5 = c ∧
      (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d).factorization 7 = d := by
  have h2 : (2 : ℕ) ^ a ≠ 0 := by positivity
  have h3 : (3 : ℕ) ^ b ≠ 0 := by positivity
  have h5 : (5 : ℕ) ^ c ≠ 0 := by positivity
  have h7 : (7 : ℕ) ^ d ≠ 0 := by positivity
  have hmul : ∀ p : ℕ, (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d).factorization p =
      a * (2 : ℕ).factorization p + b * (3 : ℕ).factorization p +
        c * (5 : ℕ).factorization p + d * (7 : ℕ).factorization p := fun p ↦ by
    rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero h2 h3) h5) h7,
      Nat.factorization_mul (mul_ne_zero h2 h3) h5, Nat.factorization_mul h2 h3]
    simp [Nat.factorization_pow]
  have hf : ∀ {p q : ℕ}, p.Prime → p ≠ q → p.factorization q = 0 := fun {p q} hp hne ↦ by
    by_contra hpos
    exact hne (hp.eq_of_factorization_pos hpos)
  have hp7 : Nat.Prime 7 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmul 2, Nat.prime_two.factorization_self, hf Nat.prime_three (by decide),
      hf Nat.prime_five (by decide), hf hp7 (by decide)]; omega
  · rw [hmul 3, hf Nat.prime_two (by decide), Nat.prime_three.factorization_self,
      hf Nat.prime_five (by decide), hf hp7 (by decide)]; omega
  · rw [hmul 5, hf Nat.prime_two (by decide), hf Nat.prime_three (by decide),
      Nat.prime_five.factorization_self, hf hp7 (by decide)]; omega
  · rw [hmul 7, hf Nat.prime_two (by decide), hf Nat.prime_three (by decide),
      hf Nat.prime_five (by decide), hp7.factorization_self]; omega

private lemma sevenSmooth_inj {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ}
    (h : 2 ^ a₁ * 3 ^ b₁ * 5 ^ c₁ * 7 ^ d₁ = 2 ^ a₂ * 3 ^ b₂ * 5 ^ c₂ * 7 ^ d₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  obtain ⟨ha₁, hb₁, hc₁, hd₁⟩ := factorization_sevenSmooth a₁ b₁ c₁ d₁
  obtain ⟨ha₂, hb₂, hc₂, hd₂⟩ := factorization_sevenSmooth a₂ b₂ c₂ d₂
  exact ⟨ha₁.symm.trans (by rw [h, ha₂]), hb₁.symm.trans (by rw [h, hb₂]),
    hc₁.symm.trans (by rw [h, hc₂]), hd₁.symm.trans (by rw [h, hd₂])⟩

/-- A positive natural number `k ≥ 1` satisfies `k.maxPrimeFac ≤ 7` if and only if it can be
written in the form `2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d`. -/
theorem maxPrimeFac_le_seven_iff_exists_sevenSmooth {k : ℕ} (hk : 1 ≤ k) :
    k.maxPrimeFac ≤ 7 ↔ ∃ a b c d : ℕ, k = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  constructor
  · intro hle
    refine ⟨k.factorization 2, k.factorization 3, k.factorization 5, k.factorization 7, ?_⟩
    obtain ⟨f2, f3, f5, f7⟩ :=
      factorization_sevenSmooth (k.factorization 2) (k.factorization 3)
        (k.factorization 5) (k.factorization 7)
    refine Nat.eq_of_factorization_eq (by omega) (sevenSmooth_ne_zero _ _ _ _) fun p ↦ ?_
    by_cases hp : p.Prime
    · by_cases hpk : p ∣ k
      · have hp7 : p ≤ 7 := (Nat.le_maxPrimeFac (by omega) hp hpk).trans hle
        have hp2 : 2 ≤ p := hp.two_le
        interval_cases p
        · exact f2.symm
        · exact f3.symm
        · exact absurd hp (by decide)
        · exact f5.symm
        · exact absurd hp (by decide)
        · exact f7.symm
      · have hk0 : k.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpk
        have hrhs0 : (2 ^ k.factorization 2 * 3 ^ k.factorization 3 *
            5 ^ k.factorization 5 * 7 ^ k.factorization 7).factorization p = 0 := by
          by_contra hpos
          rcases prime_mem_of_dvd_sevenSmooth hp (Nat.dvd_of_factorization_pos hpos) with
              rfl | rfl | rfl | rfl
          · rw [f2, hk0] at hpos; exact hpos rfl
          · rw [f3, hk0] at hpos; exact hpos rfl
          · rw [f5, hk0] at hpos; exact hpos rfl
          · rw [f7, hk0] at hpos; exact hpos rfl
        rw [hk0, hrhs0]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · rintro ⟨a, b, c, d, rfl⟩
    by_cases hk1 : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d = 1
    · rw [hk1, Nat.maxPrimeFac_one]; decide
    · have hgt : 1 < 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
        have := sevenSmooth_ne_zero a b c d; omega
      rw [Nat.maxPrimeFac_le_iff hgt]
      intro p hp hdvd
      rcases prime_mem_of_dvd_sevenSmooth hp hdvd with rfl | rfl | rfl | rfl <;> decide

private lemma not_sevenSmooth_of_prime_dvd {n p : ℕ} (hp : p.Prime) (hp7 : 7 < p) (hdvd : p ∣ n)
    (a b c d : ℕ) :
    n ≠ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  intro heq
  rw [heq] at hdvd
  rcases prime_mem_of_dvd_sevenSmooth hp hdvd with rfl | rfl | rfl | rfl <;> omega

private lemma not_two_pow_of_odd_prime_dvd {n p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hdvd : p ∣ n)
    (a : ℕ) :
    n ≠ 2 ^ a := by
  intro heq
  rw [heq] at hdvd
  have hp_dvd_2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hp_dvd_2 with rfl | rfl <;> omega

/-- Complete classification of powers of two in the Fibonacci sequence: `Nat.fib m = 2 ^ a` holds if
and only if `(m, a)` is `(1, 0)`, `(2, 0)`, `(3, 1)`, or `(6, 3)` (corresponding to `F_1 = F_2 = 1`,
`F_3 = 2`, and `F_6 = 8`). -/
theorem fib_eq_two_pow_iff {m a : ℕ} :
    m.fib = 2 ^ a ↔
      (m = 1 ∧ a = 0) ∨ (m = 2 ∧ a = 0) ∨ (m = 3 ∧ a = 1) ∨ (m = 6 ∧ a = 3) := by
  constructor
  · intro h
    by_cases hm13 : 13 ≤ m
    · obtain ⟨p, hp, hpm, hprim⟩ := exists_primitive_prime_dvd_fib hm13
      rw [h] at hpm
      have hp2 : p = 2 :=
        ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hpm)).resolve_left hp.ne_one
      subst hp2
      exact absurd (by decide : 2 ∣ Nat.fib 3) (hprim 3 (by decide) (by omega))
    · interval_cases m
      · exfalso; have : 0 < 2 ^ a := by positivity
        rw [Nat.fib_zero] at h; omega
      · left
        exact ⟨rfl, Nat.pow_right_injective (a := 2) (by decide)
          (by simpa [show Nat.fib 1 = 2 ^ 0 by decide] using h.symm)⟩
      · right; left
        exact ⟨rfl, Nat.pow_right_injective (a := 2) (by decide)
          (by simpa [show Nat.fib 2 = 2 ^ 0 by decide] using h.symm)⟩
      · right; right; left
        exact ⟨rfl, Nat.pow_right_injective (a := 2) (by decide)
          (by simpa [show Nat.fib 3 = 2 ^ 1 by decide] using h.symm)⟩
      · exact absurd h (not_two_pow_of_odd_prime_dvd (p := 3) (by decide) (by decide) (by decide) a)
      · exact absurd h (not_two_pow_of_odd_prime_dvd (p := 5) (by decide) (by decide) (by decide) a)
      · right; right; right
        exact ⟨rfl, Nat.pow_right_injective (a := 2) (by decide)
          (by simpa [show Nat.fib 6 = 2 ^ 3 by decide] using h.symm)⟩
      · exact absurd h
          (not_two_pow_of_odd_prime_dvd (p := 13) (by decide) (by decide) (by decide) a)
      · exact absurd h (not_two_pow_of_odd_prime_dvd (p := 3) (by decide) (by decide) (by decide) a)
      · exact absurd h
          (not_two_pow_of_odd_prime_dvd (p := 17) (by decide) (by decide) (by decide) a)
      · exact absurd h (not_two_pow_of_odd_prime_dvd (p := 5) (by decide) (by decide) (by decide) a)
      · exact absurd h
          (not_two_pow_of_odd_prime_dvd (p := 89) (by decide) (by decide) (by decide) a)
      · exact absurd h (not_two_pow_of_odd_prime_dvd (p := 3) (by decide) (by decide) (by decide) a)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- Index classification of Fibonacci powers of two: `Nat.fib m` is a power of two if and only if
`m ∈ {1, 2, 3, 6}`. -/
theorem exists_two_pow_fib_iff {m : ℕ} :
    (∃ a : ℕ, m.fib = 2 ^ a) ↔ m ∈ ({1, 2, 3, 6} : Finset ℕ) := by
  constructor
  · rintro ⟨a, ha⟩
    rcases fib_eq_two_pow_iff.mp ha with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  · intro hm
    have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6 := by simpa using hm
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩

/-- Complete classification of `{2, 3, 5, 7}`-smooth Fibonacci numbers and their prime exponents:
`Nat.fib m = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d` holds if and only if `(m, a, b, c, d)` is one of the
eight solutions corresponding to `F_1 = F_2 = 1`, `F_3 = 2`, `F_4 = 3`, `F_5 = 5`, `F_6 = 8`,
`F_8 = 21`, and `F_{12} = 144`. -/
theorem fib_eq_sevenSmooth_iff {m a b c d : ℕ} :
    m.fib = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d ↔
      (m = 1 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
      (m = 2 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
      (m = 3 ∧ a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
      (m = 4 ∧ a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
      (m = 5 ∧ a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨
      (m = 6 ∧ a = 3 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
      (m = 8 ∧ a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨
      (m = 12 ∧ a = 4 ∧ b = 2 ∧ c = 0 ∧ d = 0) := by
  constructor
  · intro h
    by_cases hm13 : 13 ≤ m
    · obtain ⟨p, hp, hpm, hprim⟩ := exists_primitive_prime_dvd_fib hm13
      rw [h] at hpm
      rcases prime_mem_of_dvd_sevenSmooth hp hpm with rfl | rfl | rfl | rfl
      · exact absurd (by decide : 2 ∣ Nat.fib 3) (hprim 3 (by decide) (by omega))
      · exact absurd (by decide : 3 ∣ Nat.fib 4) (hprim 4 (by decide) (by omega))
      · exact absurd (by decide : 5 ∣ Nat.fib 5) (hprim 5 (by decide) (by omega))
      · exact absurd (by decide : 7 ∣ Nat.fib 8) (hprim 8 (by decide) (by omega))
    · interval_cases m
      · exfalso
        exact sevenSmooth_ne_zero a b c d (by simpa using h.symm)
      · exact Or.inl ⟨rfl, sevenSmooth_inj (by simpa using h.symm)⟩
      · exact Or.inr (Or.inl ⟨rfl, sevenSmooth_inj (by simpa using h.symm)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl,
          sevenSmooth_inj (by simpa [show Nat.fib 3 = 2 ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 by decide]
            using h.symm)⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
          sevenSmooth_inj (by simpa [show Nat.fib 4 = 2 ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 by decide]
            using h.symm)⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
          sevenSmooth_inj (by simpa [show Nat.fib 5 = 2 ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 by decide]
            using h.symm)⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
          sevenSmooth_inj (by simpa [show Nat.fib 6 = 2 ^ 3 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 by decide]
            using h.symm)⟩)))))
      · exact absurd h
          (not_sevenSmooth_of_prime_dvd (p := 13) (by decide) (by decide) (by decide) a b c d)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
          sevenSmooth_inj (by simpa [show Nat.fib 8 = 2 ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 by decide]
            using h.symm)⟩))))))
      · exact absurd h
          (not_sevenSmooth_of_prime_dvd (p := 17) (by decide) (by decide) (by decide) a b c d)
      · exact absurd h
          (not_sevenSmooth_of_prime_dvd (p := 11) (by decide) (by decide) (by decide) a b c d)
      · exact absurd h
          (not_sevenSmooth_of_prime_dvd (p := 89) (by decide) (by decide) (by decide) a b c d)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,
          sevenSmooth_inj (by simpa [show Nat.fib 12 = 2 ^ 4 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 by decide]
            using h.symm)⟩))))))
  · rintro (⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩) <;> decide

/-- Index classification of `{2, 3, 5, 7}`-smooth Fibonacci numbers: `Nat.fib m` can be written as
`2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d` if and only if `m ∈ {1, 2, 3, 4, 5, 6, 8, 12}`. -/
theorem exists_sevenSmooth_fib_iff {m : ℕ} :
    (∃ a b c d : ℕ, m.fib = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) ↔
      m ∈ ({1, 2, 3, 4, 5, 6, 8, 12} : Finset ℕ) := by
  constructor
  · rintro ⟨a, b, c, d, h⟩
    rcases fib_eq_sevenSmooth_iff.mp h with
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  · intro hm
    have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 8 ∨ m = 12 := by
      simpa using hm
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 0, 0, 0, by decide⟩
    · exact ⟨0, 0, 0, 0, by decide⟩
    · exact ⟨1, 0, 0, 0, by decide⟩
    · exact ⟨0, 1, 0, 0, by decide⟩
    · exact ⟨0, 0, 1, 0, by decide⟩
    · exact ⟨3, 0, 0, 0, by decide⟩
    · exact ⟨0, 1, 0, 1, by decide⟩
    · exact ⟨4, 2, 0, 0, by decide⟩

/-- Greatest-prime-factor classification of `7`-smooth Fibonacci numbers:
`(Nat.fib m).maxPrimeFac ≤ 7` holds if and only if `m ∈ {0, 1, 2, 3, 4, 5, 6, 8, 12}`. -/
theorem maxPrimeFac_fib_le_seven_iff {m : ℕ} :
    m.fib.maxPrimeFac ≤ 7 ↔ m ∈ ({0, 1, 2, 3, 4, 5, 6, 8, 12} : Finset ℕ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [maxPrimeFac_le_seven_iff_exists_sevenSmooth (Nat.fib_pos.mpr hm),
      exists_sevenSmooth_fib_iff]
    simp [show m ≠ 0 by omega]

end SmoothFibonacciClassification



section InitialKPellElimination

/-- A positive integer `m ≥ 1` satisfies `maxPrimeFacConv m ≤ 7` if and only if it can be written
as `2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d` for natural numbers `a, b, c, d`. -/
theorem maxPrimeFacConv_le_seven_iff_exists_sevenSmooth {m : ℤ} (hm : 1 ≤ m) :
    maxPrimeFacConv m ≤ 7 ↔ ∃ a b c d : ℕ, m = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, by omega⟩
  have hk1 : 1 ≤ k := by omega
  rw [maxPrimeFacConv_natCast (by omega), maxPrimeFac_le_seven_iff_exists_sevenSmooth hk1]
  refine exists_congr fun a ↦ exists_congr fun b ↦ exists_congr fun c ↦ exists_congr fun d ↦ ?_
  exact_mod_cast Iff.rfl

/-- For `4 ≤ n ≤ k + 1`, the `k`-generalized Pell number `kPellStdSeq k n` is never of the
`{2, 3, 5, 7}`-smooth form `2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d`. -/
theorem kPellStdSeq_not_sevenSmooth_of_le_add_one {k n : ℕ} (hn4 : 4 ≤ n) (hnk : n ≤ k + 1)
    (a b c d : ℕ) :
    kPellStdSeq k n ≠ (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  rw [kPellStdSeq_eq_fib (by omega) hnk]
  intro h
  have hnat : (2 * n - 1).fib = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by exact_mod_cast h
  have hmem := exists_sevenSmooth_fib_iff.mp ⟨a, b, c, d, hnat⟩
  have hcases :
      2 * n - 1 = 1 ∨ 2 * n - 1 = 2 ∨ 2 * n - 1 = 3 ∨ 2 * n - 1 = 4 ∨
      2 * n - 1 = 5 ∨ 2 * n - 1 = 6 ∨ 2 * n - 1 = 8 ∨ 2 * n - 1 = 12 := by
    simpa using hmem
  omega

/-- For `4 ≤ n ≤ k + 1`, the greatest prime divisor of `kPellStdSeq k n` is strictly greater
than `7`. -/
theorem lt_maxPrimeFacConv_kPellStdSeq_of_le_add_one {k n : ℕ} (hn4 : 4 ≤ n) (hnk : n ≤ k + 1) :
    7 < maxPrimeFacConv (kPellStdSeq k n) := by
  by_contra! hle
  have hpos : 1 ≤ kPellStdSeq k n := kPellStdSeq_pos (by omega)
  obtain ⟨a, b, c, d, heq⟩ := (maxPrimeFacConv_le_seven_iff_exists_sevenSmooth hpos).mp hle
  exact kPellStdSeq_not_sevenSmooth_of_le_add_one hn4 hnk a b c d heq

/-- Whenever `4 ≤ n` and `maxPrimeFacConv (kPellStdSeq k n) ≤ 7`, necessarily `k + 1 < n`. -/
theorem add_one_lt_of_maxPrimeFacConv_le_seven {k n : ℕ} (hn4 : 4 ≤ n)
    (hP : maxPrimeFacConv (kPellStdSeq k n) ≤ 7) :
    k + 1 < n := by
  by_contra! hle
  exact (lt_maxPrimeFacConv_kPellStdSeq_of_le_add_one hn4 hle).not_ge hP

/-- Whenever `4 ≤ n` and `kPellStdSeq k n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d`, necessarily
`k + 1 < n`. -/
theorem add_one_lt_of_kPellStdSeq_eq_sevenSmooth {k n a b c d : ℕ} (hn4 : 4 ≤ n)
    (h : kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    k + 1 < n := by
  by_contra! hle
  exact kPellStdSeq_not_sevenSmooth_of_le_add_one hn4 hle a b c d h

end InitialKPellElimination

end Papers.arxiv_2504_19052

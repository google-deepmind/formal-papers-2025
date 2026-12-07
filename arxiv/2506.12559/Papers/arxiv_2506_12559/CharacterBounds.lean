module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runfeng Liu, Qi Wang, "On the
   cross-correlation properties of large-size families of Costas arrays", arXiv:2506.12559,
   https://arxiv.org/abs/2506.12559. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Runfeng Liu and Qi Wang,
"On the cross-correlation properties of large-size families of Costas arrays",
arXiv:2506.12559 (v2), https://arxiv.org/abs/2506.12559.
Original paper copyright (c) 2025 Runfeng Liu and Qi Wang, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12559.WeilBound
public import Papers.arxiv_2506_12559.WelchFamilies

import PaperLib.NumberTheory.ExponentialSum.KummerCount
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Safe Primes, Multiplicative Character Orthogonality, and Exponential Welch Cross-Correlation

This module establishes the shared number-theoretic and character-sum foundations for Sections 3
and 4 of Runfeng Liu and Qi Wang, *On the cross-correlation properties of large-size families of
Costas arrays* (`arXiv:2506.12559v2`, `fca-rev.tex`):
* `IsSafePrime`, `minPrimeDivHalfPred`: safe prime predicate ($p$ and $(p - 1)/2$ both prime) and
  the least prime divisor $t$ of $(p - 1)/2$, together with divisor bounds and existence of
  coprime exponents $1 < d < p - 1$ attaining $\gcd(d - 1, p - 1) = (p - 1)/t$.
* `card_filter_add_mul_pow_eq_le`: multiplicative character orthogonality and the Weil bound
  applied to $(x + a) x^{p - 1 - d} = c$ in $\mathbb{F}_p^\times$, incorporating the quadratic
  character cancellation to obtain the upper bound $1 + (1 - \frac{2}{p - 1})\sqrt{p}$.
* `maxCrossCorrAtV_expWelchFamily_zero`, `crossCorr_expWelchFamily_ne_zero_le`,
  `maxCrossCorr_expWelchFamily_le_of_isSafePrime`,
  `maxCrossCorr_expWelchFamily_eq_of_not_isSafePrime`: settled cross-correlation bounds for the
  exponential Welch family $\mathcal{W}_p$ at $v = 0$ (Drakakis et al. 2011, Theorem 1) and
  $v \ne 0$ (Gómez-Pérez and Winterhof 2020, Theorem 1).

## Main declarations

* `Papers.«arxiv-2506.12559».IsSafePrime`
* `Papers.«arxiv-2506.12559».minPrimeDivHalfPred`
* `Papers.«arxiv-2506.12559».div_minPrimeDivHalfPred_eq_two_of_isSafePrime`
* `Papers.«arxiv-2506.12559».two_mul_pred_le_sq_div_minPrimeDivHalfPred_of_not_isSafePrime`
* `Papers.«arxiv-2506.12559».gcd_sub_one_le_div_minPrimeDivHalfPred`
* `Papers.«arxiv-2506.12559».exists_coprime_gcd_sub_one_eq`
* `Papers.«arxiv-2506.12559».card_filter_add_mul_pow_eq_le`
* `Papers.«arxiv-2506.12559».maxCrossCorrAtV_expWelchFamily_zero`
* `Papers.«arxiv-2506.12559».crossCorr_expWelchFamily_ne_zero_le`
* `Papers.«arxiv-2506.12559».maxCrossCorr_expWelchFamily_le_of_isSafePrime`
* `Papers.«arxiv-2506.12559».maxCrossCorr_expWelchFamily_eq_of_not_isSafePrime`

## Source correspondence

Sections `\label{sec-wp}` and `\label{sec-pwp}` of `fca-rev.tex`
(`arXiv:2506.12559v2`):
* Safe primes and $t = \min\{q \text{ prime} : q \mid (p - 1)/2\}$ (lines 326–329):
  `IsSafePrime`, `minPrimeDivHalfPred`.
* Cross-correlation of $\mathcal{W}_p$ at $v = 0$ and $v \ne 0$ (lines 326, 697–705):
  `maxCrossCorrAtV_expWelchFamily_zero`, `crossCorr_expWelchFamily_ne_zero_le`,
  `maxCrossCorr_expWelchFamily_le_of_isSafePrime`,
  `maxCrossCorr_expWelchFamily_eq_of_not_isSafePrime`.
* Multiplicative character sum bound for $(x + a) x^{p - 1 - d} = c$ (lines 326, 712–718):
  `card_filter_add_mul_pow_eq_le`.
-/

@[expose] public section

namespace Papers.arxiv_2506_12559

open Polynomial Finset

attribute [local instance 10] Classical.decEq Classical.propDecidable

/-! ### 1. Safe primes and the least prime divisor of $(p - 1) / 2$ -/

section SafePrimeAndDivisor

/-- A natural number `p` is a *safe prime* if both `p` and `(p - 1) / 2` are prime. -/
def IsSafePrime (p : ℕ) : Prop :=
  p.Prime ∧ ((p - 1) / 2).Prime

/-- Definitional equality unfolding `IsSafePrime`. -/
theorem isSafePrime_def (p : ℕ) :
    IsSafePrime p = (p.Prime ∧ ((p - 1) / 2).Prime) :=
  rfl

/-- Logical characterization of `IsSafePrime`. -/
@[simp, grind =]
theorem isSafePrime_iff {p : ℕ} :
    IsSafePrime p ↔ p.Prime ∧ ((p - 1) / 2).Prime :=
  Iff.rfl

/-- The smallest prime divisor $t$ of $(p - 1) / 2$, defined via `Nat.minFac`. -/
def minPrimeDivHalfPred (p : ℕ) : ℕ :=
  ((p - 1) / 2).minFac

/-- Definitional equality unfolding `minPrimeDivHalfPred`. -/
theorem minPrimeDivHalfPred_def (p : ℕ) :
    minPrimeDivHalfPred p = ((p - 1) / 2).minFac :=
  rfl

/-- For any prime `p ≥ 5`, `2 * ((p - 1) / 2) = p - 1`. -/
theorem two_mul_half_pred {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    2 * ((p - 1) / 2) = p - 1 := by
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rcases hodd with ⟨k, rfl⟩
  omega

/-- For any prime `p ≥ 5`, `minPrimeDivHalfPred p` is prime. -/
theorem prime_minPrimeDivHalfPred {p : ℕ} (hp : 5 ≤ p) :
    (minPrimeDivHalfPred p).Prime :=
  Nat.minFac_prime (by omega)

/-- `minPrimeDivHalfPred p` divides `(p - 1) / 2`. -/
theorem minPrimeDivHalfPred_dvd_half_pred (p : ℕ) :
    minPrimeDivHalfPred p ∣ (p - 1) / 2 :=
  Nat.minFac_dvd _

/-- For any prime `p ≥ 5`, `minPrimeDivHalfPred p` divides `p - 1`. -/
theorem minPrimeDivHalfPred_dvd_pred {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    minPrimeDivHalfPred p ∣ p - 1 := by
  rw [← two_mul_half_pred hp]
  exact dvd_mul_of_dvd_right (minPrimeDivHalfPred_dvd_half_pred p) 2

/-- For any prime `p ≥ 5`,
`(p - 1) / minPrimeDivHalfPred p = 2 * (((p - 1) / 2) / minPrimeDivHalfPred p)`. -/
theorem div_minPrimeDivHalfPred_eq_two_mul {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (p - 1) / minPrimeDivHalfPred p = 2 * (((p - 1) / 2) / minPrimeDivHalfPred p) := by
  obtain ⟨q, hq⟩ := minPrimeDivHalfPred_dvd_half_pred p
  have ht_pos : 0 < minPrimeDivHalfPred p := (prime_minPrimeDivHalfPred hp).pos
  have hp1 : p - 1 = minPrimeDivHalfPred p * (2 * q) := by
    have h2 := two_mul_half_pred hp
    rw [hq] at h2
    linarith
  conv_lhs => rw [hp1]
  conv_rhs => rw [hq]
  rw [Nat.mul_div_cancel_left _ ht_pos, Nat.mul_div_cancel_left _ ht_pos]

/-- When `p ≥ 5` is a safe prime, `(p - 1) / minPrimeDivHalfPred p = 2`. -/
theorem div_minPrimeDivHalfPred_eq_two_of_isSafePrime {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hs : IsSafePrime p) :
    (p - 1) / minPrimeDivHalfPred p = 2 := by
  rw [div_minPrimeDivHalfPred_eq_two_mul hp, minPrimeDivHalfPred, hs.2.minFac_eq,
    Nat.div_self (by omega), mul_one]

/-- Every prime `p ≥ 5` that is not a safe prime satisfies `13 ≤ p`. -/
theorem thirteen_le_of_not_isSafePrime {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hns : ¬ IsSafePrime p) : 13 ≤ p := by
  by_contra! hlt
  have hprime : p.Prime := Fact.out
  interval_cases p
  · exact hns ⟨by decide, by decide⟩
  · exact absurd hprime (by decide)
  · exact hns ⟨by decide, by decide⟩
  · exact absurd hprime (by decide)
  · exact absurd hprime (by decide)
  · exact absurd hprime (by decide)
  · exact hns ⟨by decide, by decide⟩
  · exact absurd hprime (by decide)

/-- When `p ≥ 5` is prime and not a safe prime,
`2 * (p - 1) ≤ ((p - 1) / minPrimeDivHalfPred p) ^ 2`. -/
theorem two_mul_pred_le_sq_div_minPrimeDivHalfPred_of_not_isSafePrime {p : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (hns : ¬ IsSafePrime p) :
    2 * (p - 1) ≤ ((p - 1) / minPrimeDivHalfPred p) ^ 2 := by
  let r := (p - 1) / 2
  have hr_ge2 : 2 ≤ r := by dsimp [r]; omega
  let t := minPrimeDivHalfPred p
  let q := r / t
  have hr_eq : r = t * q := (Nat.mul_div_cancel' (minPrimeDivHalfPred_dvd_half_pred p)).symm
  have ht_prime : t.Prime := prime_minPrimeDivHalfPred hp
  have hr_not_prime : ¬ r.Prime := fun hrp ↦ hns ⟨Fact.out, hrp⟩
  have hq_gt_one : 1 < q := by
    by_contra! hq1
    have hq0 : q ≠ 0 := fun h0 ↦ by
      have hr0 : r = 0 := by rw [hr_eq, h0, mul_zero]
      omega
    have hq_eq : q = 1 := le_antisymm hq1 (Nat.pos_of_ne_zero hq0)
    rw [hq_eq, mul_one] at hr_eq
    exact hr_not_prime (hr_eq ▸ ht_prime)
  have hqm_prime : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hqm_dvd_r : q.minFac ∣ r := by
    rw [hr_eq]
    exact dvd_mul_of_dvd_right (Nat.minFac_dvd q) t
  have ht_le_q : t ≤ q :=
    (Nat.minFac_le_of_dvd hqm_prime.two_le hqm_dvd_r).trans (Nat.minFac_le (by omega))
  have hr_le : r ≤ q * q := by
    rw [hr_eq]
    exact Nat.mul_le_mul_right q ht_le_q
  have hdiv : (p - 1) / t = 2 * q := div_minPrimeDivHalfPred_eq_two_mul hp
  have hp1 : p - 1 = 2 * r := (two_mul_half_pred hp).symm
  rw [hdiv, hp1]
  nlinarith

/-- For any prime `p ≥ 5` and any exponent `1 < d < p - 1` coprime to `p - 1`,
`Nat.gcd (d - 1) (p - 1) ≤ (p - 1) / minPrimeDivHalfPred p`. -/
theorem gcd_sub_one_le_div_minPrimeDivHalfPred {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {d : ℕ} (hd1 : 1 < d) (hd2 : d < p - 1) (hdc : Nat.Coprime d (p - 1)) :
    Nat.gcd (d - 1) (p - 1) ≤ (p - 1) / minPrimeDivHalfPred p := by
  let g := Nat.gcd (d - 1) (p - 1)
  let r := (p - 1) / 2
  have hp1 : p - 1 = 2 * r := (two_mul_half_pred hp).symm
  have hd_odd : ¬ (2 ∣ d) := fun h2d ↦ by
    have h2p : 2 ∣ p - 1 := ⟨r, hp1⟩
    have h21 : 2 ∣ 1 := hdc.gcd_eq_one ▸ Nat.dvd_gcd h2d h2p
    omega
  have h2_d1 : 2 ∣ d - 1 := by omega
  have h2_g : 2 ∣ g := Nat.dvd_gcd h2_d1 ⟨r, hp1⟩
  obtain ⟨k, hk⟩ := h2_g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hk_pos : 0 < k := by omega
  have hg_dvd : g ∣ p - 1 := Nat.gcd_dvd_right (d - 1) (p - 1)
  obtain ⟨m, hm⟩ := hg_dvd
  have hr_eq : r = k * m := by
    have h : 2 * r = 2 * (k * m) := by
      calc
        2 * r = p - 1 := hp1.symm
        _ = g * m := hm
        _ = 2 * (k * m) := by rw [hk]; ring
    omega
  have hg_lt : g < p - 1 :=
    (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left (d - 1) (p - 1))).trans_lt (by omega)
  have hm_gt : 1 < m := by
    by_contra! hm1
    have hm0 : m ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hm; omega
    have hm_eq : m = 1 := by omega
    rw [hm_eq, mul_one] at hm
    omega
  have hmm_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hmm_dvd_r : m.minFac ∣ r := by
    rw [hr_eq]
    exact dvd_mul_of_dvd_right (Nat.minFac_dvd m) k
  have ht_le_m : minPrimeDivHalfPred p ≤ m :=
    (Nat.minFac_le_of_dvd hmm_prime.two_le hmm_dvd_r).trans (Nat.minFac_le (by omega))
  have hgt : g * minPrimeDivHalfPred p ≤ p - 1 := by
    calc
      g * minPrimeDivHalfPred p ≤ g * m := Nat.mul_le_mul_left g ht_le_m
      _ = p - 1 := hm.symm
  exact (Nat.le_div_iff_mul_le (prime_minPrimeDivHalfPred hp).pos).mpr hgt

/-- For any prime `p ≥ 5`, there exists an exponent `d ∈ Finset.Ioo 1 (p - 1)` coprime to `p - 1`
such that `Nat.gcd (d - 1) (p - 1) = (p - 1) / minPrimeDivHalfPred p`. -/
theorem exists_coprime_gcd_sub_one_eq (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ d ∈ Finset.Ioo 1 (p - 1),
      Nat.Coprime d (p - 1) ∧ Nat.gcd (d - 1) (p - 1) = (p - 1) / minPrimeDivHalfPred p := by
  let t := minPrimeDivHalfPred p
  let r := (p - 1) / 2
  let q := r / t
  let g := (p - 1) / t
  have ht_prime : t.Prime := prime_minPrimeDivHalfPred hp
  have ht_ge2 : 2 ≤ t := ht_prime.two_le
  have hg_eq : g = 2 * q := div_minPrimeDivHalfPred_eq_two_mul hp
  have htg : t * g = p - 1 := Nat.mul_div_cancel' (minPrimeDivHalfPred_dvd_pred hp)
  have hq_pos : 0 < q :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (minPrimeDivHalfPred_dvd_half_pred p)) ht_prime.pos
  have hg_ge2 : 2 ≤ g := by omega
  by_cases htd : t ∣ 1 + g
  · have ht_ne2 : t ≠ 2 := fun h2 ↦ by
      rw [h2, hg_eq] at htd
      omega
    have ht_ge3 : 3 ≤ t := by omega
    have h3g : 3 * g ≤ p - 1 := by
      rw [← htg]
      exact Nat.mul_le_mul_right g ht_ge3
    refine ⟨1 + 2 * g, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · rw [← htg]
      have hcop_g : Nat.Coprime (1 + 2 * g) g := by
        simp
      have hnot_dvd : ¬ (t ∣ 1 + 2 * g) := fun htd2 ↦ by
        have hsub : t ∣ (1 + 2 * g) - (1 + g) := Nat.dvd_sub htd2 htd
        have hsub_eq : (1 + 2 * g) - (1 + g) = g := by omega
        rw [hsub_eq] at hsub
        have h1_dvd : t ∣ (1 + g) - g := Nat.dvd_sub htd hsub
        rw [Nat.add_sub_cancel] at h1_dvd
        have : t ≤ 1 := Nat.le_of_dvd (by decide) h1_dvd
        omega
      have hcop_t : Nat.Coprime (1 + 2 * g) t :=
        (ht_prime.coprime_iff_not_dvd.mpr hnot_dvd).symm
      exact hcop_t.mul_right hcop_g
    · change Nat.gcd (1 + 2 * g - 1) (p - 1) = g
      rw [← htg, Nat.add_sub_cancel_left, Nat.gcd_mul_right]
      have hcop2t : Nat.Coprime 2 t :=
        Nat.prime_two.coprime_iff_not_dvd.mpr fun h2t ↦
          ht_ne2 ((Nat.dvd_prime ht_prime).mp h2t |>.resolve_left (by decide)).symm
      rw [hcop2t.gcd_eq_one, one_mul]
  · have h2g : 2 * g ≤ p - 1 := by
      rw [← htg]
      exact Nat.mul_le_mul_right g ht_ge2
    refine ⟨1 + g, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · rw [← htg]
      have hcop_g : Nat.Coprime (1 + g) g := by simp
      have hcop_t : Nat.Coprime (1 + g) t := (ht_prime.coprime_iff_not_dvd.mpr htd).symm
      exact hcop_t.mul_right hcop_g
    · change Nat.gcd (1 + g - 1) (p - 1) = g
      rw [← htg, Nat.add_sub_cancel_left]
      exact Nat.gcd_eq_left ⟨t, mul_comm t g⟩

end SafePrimeAndDivisor

/-! ### 2. Linear congruences and cyclic group root bounds -/

section ModularSolutions

/-- The number of solutions `j ∈ Finset.range n` to `k * j ≡ m₀ [MOD n]` for `n > 0` is at most
`Nat.gcd k n`. -/
theorem card_filter_mul_modEq_le {n : ℕ} (hn : 0 < n) (k m₀ : ℕ) :
    ((Finset.range n).filter fun j ↦ k * j ≡ m₀ [MOD n]).card ≤ Nat.gcd k n := by
  let g := Nat.gcd k n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k hn
  have hgn : g ∣ n := Nat.gcd_dvd_right k n
  let q := n / g
  have hnq : n = g * q := (Nat.mul_div_cancel' hgn).symm
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn hgn) hg_pos
  let S := (Finset.range n).filter fun j ↦ k * j ≡ m₀ [MOD n]
  have hmaps : Set.MapsTo (fun j ↦ j / q) (S : Set ℕ) (Finset.range g : Set ℕ) := by
    intro j hj
    have hj_lt : j < g * q := hnq ▸ (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith)))
  have hrem_aux : ∀ {a b : ℕ}, a ≤ b → k * a ≡ k * b [MOD n] → a % q = b % q := by
    intro a b hle hmod_ab
    have hcop : Nat.Coprime (k / g) q := Nat.coprime_div_gcd_div_gcd hg_pos
    have hdvd_n : n ∣ k * (b - a) := by
      rw [Nat.mul_sub]
      exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left k hle)).mp hmod_ab
    have hkg : k = g * (k / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k n)).symm
    have hdvd_g : g * q ∣ g * ((k / g) * (b - a)) := by
      rw [← hnq, ← mul_assoc, ← hkg]
      exact hdvd_n
    have hdvd_q : q ∣ (k / g) * (b - a) := (Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd_g
    have hq_dvd : q ∣ b - a := hcop.symm.dvd_of_dvd_mul_left hdvd_q
    exact (Nat.modEq_iff_dvd' hle).mpr hq_dvd
  have hinj : (S : Set ℕ).InjOn (fun j ↦ j / q) := by
    intro j₁ hj₁ j₂ hj₂ hdiv
    dsimp only at hdiv
    have hmod₁ : k * j₁ ≡ m₀ [MOD n] := (Finset.mem_filter.mp hj₁).2
    have hmod₂ : k * j₂ ≡ m₀ [MOD n] := (Finset.mem_filter.mp hj₂).2
    have hmod₁₂ : k * j₁ ≡ k * j₂ [MOD n] := hmod₁.trans hmod₂.symm
    have hrem : j₁ % q = j₂ % q := by
      rcases le_total j₁ j₂ with hle | hle
      · exact hrem_aux hle hmod₁₂
      · exact (hrem_aux hle hmod₁₂.symm).symm
    rw [← Nat.div_add_mod j₁ q, ← Nat.div_add_mod j₂ q, hdiv, hrem]
  exact (Finset.card_le_card_of_injOn (fun j ↦ j / q) hmaps hinj).trans_eq (Finset.card_range g)

/-- The number of solutions `j ∈ Finset.range n` to `k * j ≡ 0 [MOD n]` for `n > 0` equals
`Nat.gcd k n`. -/
theorem card_filter_mul_modEq_zero_eq {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ((Finset.range n).filter fun j ↦ k * j ≡ 0 [MOD n]).card = Nat.gcd k n := by
  let g := Nat.gcd k n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k hn
  have hgn : g ∣ n := Nat.gcd_dvd_right k n
  let q := n / g
  have hnq : n = g * q := (Nat.mul_div_cancel' hgn).symm
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn hgn) hg_pos
  have hcop : Nat.Coprime (k / g) q := Nat.coprime_div_gcd_div_gcd hg_pos
  have hkg : k = g * (k / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k n)).symm
  have heq :
      ((Finset.range n).filter fun j ↦ k * j ≡ 0 [MOD n]) =
        (Finset.range g).image (fun m ↦ q * m) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj_lt, hmod⟩
      have hdvd_n : n ∣ k * j := by
        simpa [Nat.ModEq, Nat.zero_mod] using Nat.dvd_of_mod_eq_zero hmod
      have hdvd_g : g * q ∣ g * ((k / g) * j) := by
        rw [← hnq, ← mul_assoc, ← hkg]
        exact hdvd_n
      have hdvd_q : q ∣ (k / g) * j := (Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd_g
      obtain ⟨m, rfl⟩ := hcop.symm.dvd_of_dvd_mul_left hdvd_q
      refine ⟨m, ?_, rfl⟩
      rw [hnq, mul_comm g q] at hj_lt
      exact (Nat.mul_lt_mul_left hq_pos).mp hj_lt
    · rintro ⟨m, hm_lt, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hnq, mul_comm g q]
        exact (Nat.mul_lt_mul_left hq_pos).mpr hm_lt
      · change (k * (q * m)) % n = 0 % n
        rw [Nat.zero_mod]
        apply Nat.mod_eq_zero_of_dvd
        rw [hnq, hkg]
        exact ⟨(k / g) * m, by ring⟩
  rw [heq, Finset.card_image_of_injective _ (fun m₁ m₂ h ↦ mul_left_cancel₀ hq_pos.ne' h),
    Finset.card_range]

end ModularSolutions

/-! ### 3. Trinomial multiplicative character sum bound with quadratic character cancellation -/

section CharacterSumTrinomial

private lemma not_exists_C_mul_pow_add_mul_pow {p : ℕ} [Fact p.Prime] {d m : ℕ}
    (hm : 1 < m) {a : ZMod p} (ha : a ≠ 0) :
    ¬ ∃ (c : ZMod p) (g : (ZMod p)[X]),
      ((X + C a) * X ^ (p - 1 - d) : (ZMod p)[X]) = C c * g ^ m := by
  rintro ⟨c, g, hP⟩
  let P : (ZMod p)[X] := (X + C a) * X ^ (p - 1 - d)
  have hP_eval : P.eval (-a) = 0 := by simp [P]
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, map_zero, zero_mul] at hP
    have hmon : P.Monic := (monic_X_add_C a).mul (monic_X_pow (p - 1 - d))
    exact hmon.ne_zero hP
  have hg_eval : g.eval (-a) = 0 := by
    have h1 := congrArg (Polynomial.eval (-a)) hP
    change P.eval (-a) = (C c * g ^ m).eval (-a) at h1
    rw [hP_eval, eval_mul, eval_C, eval_pow] at h1
    rcases mul_eq_zero.mp h1.symm with hc0 | hpow0
    · exact absurd hc0 hc_ne
    · exact (pow_eq_zero_iff (by omega : m ≠ 0)).mp hpow0
  have hP_deriv : (Polynomial.derivative P).eval (-a) = (-a) ^ (p - 1 - d) := by
    dsimp [P]
    rw [derivative_mul, eval_add, eval_mul, eval_mul, derivative_add, derivative_X, derivative_C,
      add_zero, eval_one, one_mul, eval_pow, eval_X, eval_add, eval_X, eval_C, neg_add_cancel,
      zero_mul, add_zero]
  have hRHS_deriv : (Polynomial.derivative (C c * g ^ m)).eval (-a) = 0 := by
    rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow, eval_mul, eval_C,
      eval_mul, eval_mul, eval_C, eval_pow, hg_eval, zero_pow (by omega : m - 1 ≠ 0)]
    ring
  have heq := (congrArg (fun q : (ZMod p)[X] ↦ (Polynomial.derivative q).eval (-a)) hP).symm
  rw [hRHS_deriv, hP_deriv] at heq
  exact pow_ne_zero (p - 1 - d) (neg_ne_zero.mpr ha) heq.symm

private lemma card_roots_splittingField_add_mul_pow_le_two {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd2 : d < p - 1) (a : ZMod p) :
    ((((X + C a) * X ^ (p - 1 - d) : (ZMod p)[X]).map
      (algebraMap (ZMod p)
        ((X + C a) * X ^ (p - 1 - d) : (ZMod p)[X]).SplittingField)).roots.toFinset.card) ≤ 2 := by
  let P : (ZMod p)[X] := (X + C a) * X ^ (p - 1 - d)
  let K := P.SplittingField
  let ι := algebraMap (ZMod p) K
  have hne : P.map ι ≠ 0 :=
    ((monic_X_add_C a).mul (monic_X_pow (p - 1 - d))).map ι |>.ne_zero
  have hsub : (P.map ι).roots.toFinset ⊆ ({-ι a, 0} : Finset K) := by
    intro y hy
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def] at hy
    dsimp [P] at hy
    rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, eval_mul, eval_add, eval_X, eval_C,
      eval_pow, eval_X, mul_eq_zero, pow_eq_zero_iff (by omega : p - 1 - d ≠ 0)] at hy
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hy with h1 | h2
    · exact Or.inl (add_eq_zero_iff_eq_neg.mp h1)
    · exact Or.inr h2
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

/-- **Trinomial character-sum bound**: for any prime $p \ge 5$, exponent $1 < d < p - 1$ coprime to
$p - 1$, and nonzero $a, c \in \mathbb{F}_p^\times$, the number of $x \in \mathbb{F}_p$ with
$x \ne 0$, $x + a \ne 0$, and $(x + a) x^{p - 1 - d} = c$ is at most
$1 + \left(1 - \frac{2}{p - 1}\right)\sqrt{p}$. -/
theorem card_filter_add_mul_pow_eq_le (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    {d : ℕ} (hd1 : 1 < d) (hd2 : d < p - 1) (hdc : Nat.Coprime d (p - 1))
    {a c : ZMod p} (ha : a ≠ 0) (hc : c ≠ 0) :
    (((Finset.univ : Finset (ZMod p)).filter fun x ↦
        x ≠ 0 ∧ x + a ≠ 0 ∧ (x + a) * x ^ (p - 1 - d) = c).card : ℝ) ≤
      1 + (1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ) := by
  classical
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g₀ : orderOf g₀ = p - 1 := by
    rw [← ZMod.card_units p, ← Nat.card_eq_fintype_card,
      ← orderOf_eq_card_of_forall_mem_zpowers hg₀]
  have hα_prim : IsPrimitiveElement (g₀ : ZMod p) := by
    rw [isPrimitiveElement_iff, orderOf_units]
    exact hord_g₀
  let e : Fin (p - 1) ≃ (ZMod p)ˣ :=
    Equiv.ofBijective _ (isPrimitiveElement_pow_bijective hα_prim)
  let dlog : (ZMod p)ˣ ≃ Fin (p - 1) := e.symm
  have he_apply : ∀ j : Fin (p - 1), e j = g₀ ^ (j : ℕ) := fun j ↦ by
    ext
    rfl
  have hdlog_spec : ∀ u : (ZMod p)ˣ, g₀ ^ (dlog u : ℕ) = u := fun u ↦ by
    rw [← he_apply (dlog u)]
    exact e.apply_symm_apply u
  have hdlog_one : (dlog 1 : ℕ) = 0 := by
    have h1 : g₀ ^ (dlog 1 : ℕ) = g₀ ^ 0 := by rw [hdlog_spec 1, pow_zero]
    rw [pow_inj_mod, hord_g₀, Nat.mod_eq_of_lt (dlog 1).isLt,
      Nat.mod_eq_of_lt (by omega : 0 < p - 1)] at h1
    exact h1
  have hdlog_g₀ : (dlog g₀ : ℕ) = 1 := by
    have h1 : g₀ ^ (dlog g₀ : ℕ) = g₀ ^ 1 := by rw [hdlog_spec g₀, pow_one]
    rw [pow_inj_mod, hord_g₀, Nat.mod_eq_of_lt (dlog g₀).isLt,
      Nat.mod_eq_of_lt (by omega : 1 < p - 1)] at h1
    exact h1
  have hdlog_mul_mod : ∀ u₁ u₂ : (ZMod p)ˣ,
      (dlog (u₁ * u₂) : ℕ) % (p - 1) = ((dlog u₁ : ℕ) + (dlog u₂ : ℕ)) % (p - 1) :=
    fun u₁ u₂ ↦ by
      have hpow : g₀ ^ (dlog (u₁ * u₂) : ℕ) = g₀ ^ ((dlog u₁ : ℕ) + (dlog u₂ : ℕ)) := by
        rw [pow_add, hdlog_spec, hdlog_spec, hdlog_spec]
      rw [pow_inj_mod, hord_g₀] at hpow
      exact hpow
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((p - 1 : ℕ) : ℂ))
  have hζ : IsPrimitiveRoot ζ (p - 1) := Complex.isPrimitiveRoot_exp (p - 1) (by omega)
  have hζ_ne0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hζ_norm : ‖ζ‖ = 1 := hζ.norm'_eq_one (by omega)
  have hζ_pow_mod : ∀ (k m : ℕ), (ζ ^ k) ^ m = (ζ ^ k) ^ (m % (p - 1)) := fun k m ↦ by
    have h1 : (ζ ^ k) ^ (p - 1) = 1 := by
      rw [← pow_mul, mul_comm k (p - 1), pow_mul, hζ.pow_eq_one, one_pow]
    conv_lhs => rw [← Nat.div_add_mod m (p - 1)]
    rw [pow_add, pow_mul, h1, one_pow, one_mul]
  let χ : ℕ → MulChar (ZMod p) ℂ := fun k ↦
    { toFun := fun x ↦ if hx : x = 0 then 0 else (ζ ^ k) ^ (dlog (Units.mk0 x hx) : ℕ)
      map_one' := by simp [hdlog_one]
      map_mul' := fun x y ↦ by
        by_cases hx : x = 0
        · simp [hx]
        · by_cases hy : y = 0
          · simp [hy]
          · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
            simp only [hx, hy, hxy, ↓reduceDIte, ← pow_add]
            rw [hζ_pow_mod k (dlog (Units.mk0 (x * y) hxy) : ℕ),
              hζ_pow_mod k ((dlog (Units.mk0 x hx) : ℕ) + (dlog (Units.mk0 y hy) : ℕ))]
            have hmk : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := by ext; rfl
            rw [hmk, hdlog_mul_mod]
      map_nonunit' := fun x hx ↦ by
        have hx0 : x = 0 := by
          by_contra hne
          exact hx (isUnit_iff_ne_zero.mpr hne)
        simp [hx0] }
  have hχ_apply_ne : ∀ (k : ℕ) {x : ZMod p} (hx : x ≠ 0),
      χ k x = (ζ ^ k) ^ (dlog (Units.mk0 x hx) : ℕ) := fun k {x} hx ↦ by
    change (if h : x = 0 then 0 else (ζ ^ k) ^ (dlog (Units.mk0 x h) : ℕ)) = _
    simp [hx]
  have hχ_norm_one : ∀ (k : ℕ) {x : ZMod p} (hx : x ≠ 0), ‖χ k x‖ = 1 := fun k {x} hx ↦ by
    rw [hχ_apply_ne k hx, norm_pow, norm_pow, hζ_norm, one_pow, one_pow]
  have hχ_zero_apply : ∀ {x : ZMod p} (hx : x ≠ 0), χ 0 x = 1 := fun {x} hx ↦ by
    rw [hχ_apply_ne 0 hx, pow_zero, one_pow]
  have hχ_ord_gt_one : ∀ {k : ℕ}, 0 < k → k < p - 1 → 1 < orderOf (χ k) :=
    fun {k} hk0 hk_lt ↦ by
      have hpos : 0 < orderOf (χ k) := ExponentialSum.orderOf_mulChar_pos (χ k)
      have hne1 : orderOf (χ k) ≠ 1 := by
        rw [Ne, orderOf_eq_one_iff]
        intro h1
        have hev := congrArg (fun ψ : MulChar (ZMod p) ℂ ↦ ψ (g₀ : ZMod p)) h1
        simp only [MulChar.one_apply (isUnit_iff_ne_zero.mpr g₀.ne_zero)] at hev
        have hg₀_ne : (g₀ : ZMod p) ≠ 0 := g₀.ne_zero
        have hmk_g₀ : Units.mk0 (g₀ : ZMod p) hg₀_ne = g₀ := Units.ext rfl
        rw [hχ_apply_ne k hg₀_ne, hmk_g₀, hdlog_g₀, pow_one] at hev
        exact hζ.pow_ne_one_of_pos_of_lt hk0.ne' hk_lt hev
      omega
  let P : (ZMod p)[X] := (X + C a) * X ^ (p - 1 - d)
  let S := (Finset.univ : Finset (ZMod p)).filter fun x ↦
    x ≠ 0 ∧ x + a ≠ 0 ∧ (x + a) * x ^ (p - 1 - d) = c
  have hP_eval_zero_iff : ∀ x : ZMod p, P.eval x = 0 ↔ x = 0 ∨ x + a = 0 := fun x ↦ by
    simp only [P, eval_mul, eval_add, eval_X, eval_C, eval_pow, mul_eq_zero,
      pow_eq_zero_iff (by omega : p - 1 - d ≠ 0), or_comm]
  have horth :
      ∑ k ∈ Finset.range (p - 1), (χ k c)⁻¹ * (∑ x : ZMod p, χ k (P.eval x)) =
        ((p - 1 : ℕ) : ℂ) * (S.card : ℂ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ x : ZMod p,
        (∑ k ∈ Finset.range (p - 1), (χ k c)⁻¹ * χ k (P.eval x)) =
          if x ∈ S then ((p - 1 : ℕ) : ℂ) else 0 := fun x ↦ by
      by_cases hxP : P.eval x = 0
      · have hxnot : x ∉ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          intro hx0 hxa0
          have hne : P.eval x ≠ 0 := (hP_eval_zero_iff x).not.mpr (by tauto)
          exact absurd hxP hne
        simp only [hxnot, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [hxP, MulChar.map_zero, mul_zero]
      · have hx0 : x ≠ 0 := fun h ↦ hxP ((hP_eval_zero_iff x).mpr (Or.inl h))
        have hxa0 : x + a ≠ 0 := fun h ↦ hxP ((hP_eval_zero_iff x).mpr (Or.inr h))
        by_cases hxc : P.eval x = c
        · have hxS : x ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hx0, hxa0, by simpa [P] using hxc⟩
          simp only [hxS, ↓reduceIte]
          have h1 : ∀ k ∈ Finset.range (p - 1), (χ k c)⁻¹ * χ k (P.eval x) = 1 :=
            fun k _ ↦ by
              rw [hxc, inv_mul_cancel₀]
              intro h0
              have hn := hχ_norm_one k hc
              rw [h0, norm_zero] at hn
              norm_num at hn
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        · have hxnot : x ∉ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
            intro _ _ heq
            exact hxc (by simpa [P] using heq)
          simp only [hxnot, ↓reduceIte]
          let m₁ := (dlog (Units.mk0 (P.eval x) hxP) : ℕ)
          let m₂ := (dlog (Units.mk0 c hc) : ℕ)
          let w : ℂ := ζ ^ m₁ * (ζ ^ m₂)⁻¹
          have hterm : ∀ k : ℕ, (χ k c)⁻¹ * χ k (P.eval x) = w ^ k := fun k ↦ by
            rw [hχ_apply_ne k hc, hχ_apply_ne k hxP, ← pow_mul, ← pow_mul,
              mul_comm k m₁, mul_comm k m₂, pow_mul, pow_mul, ← inv_pow, ← mul_pow, mul_comm]
          simp_rw [hterm]
          have hpow_inj : ∀ {a₁ a₂ : ℕ}, a₁ < p - 1 → a₂ < p - 1 → a₂ ≤ a₁ →
              ζ ^ a₁ = ζ ^ a₂ → a₁ = a₂ := by
            intro a₁ a₂ ha₁ ha₂ hle hpow_eq
            by_contra hne
            have hlt_sub : a₁ - a₂ < p - 1 := by omega
            have hne_sub : a₁ - a₂ ≠ 0 := by omega
            have hpow_sub : ζ ^ (a₁ - a₂) = 1 := by
              have hmul : ζ ^ (a₁ - a₂) * ζ ^ a₂ = 1 * ζ ^ a₂ := by
                rw [← pow_add, Nat.sub_add_cancel hle, one_mul, hpow_eq]
              exact mul_right_cancel₀ (pow_ne_zero a₂ hζ_ne0) hmul
            exact hζ.pow_ne_one_of_pos_of_lt hne_sub hlt_sub hpow_sub
          have hw_ne1 : w ≠ 1 := by
            intro hw1
            have hpow_eq : ζ ^ m₁ = ζ ^ m₂ :=
              mul_inv_eq_one₀ (pow_ne_zero m₂ hζ_ne0) |>.mp hw1
            have hm₁_lt : m₁ < p - 1 := (dlog (Units.mk0 (P.eval x) hxP)).isLt
            have hm₂_lt : m₂ < p - 1 := (dlog (Units.mk0 c hc)).isLt
            have hm_eq : m₁ = m₂ := by
              rcases le_total m₂ m₁ with hle | hle
              · exact hpow_inj hm₁_lt hm₂_lt hle hpow_eq
              · exact (hpow_inj hm₂_lt hm₁_lt hle hpow_eq.symm).symm
            have hu_eq : Units.mk0 (P.eval x) hxP = Units.mk0 c hc :=
              dlog.injective (Fin.ext hm_eq)
            exact hxc (congrArg Units.val hu_eq)
          have hw_pow : w ^ (p - 1) = 1 := by
            have h1 : (ζ ^ m₁) ^ (p - 1) = 1 := by
              rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
            have h2 : (ζ ^ m₂) ^ (p - 1) = 1 := by
              rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
            dsimp [w]
            rw [mul_pow, inv_pow, h1, h2, inv_one, mul_one]
          rw [geom_sum_eq hw_ne1, hw_pow, sub_self, zero_div]
    simp_rw [hinner]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_k0 :
      ‖(χ 0 c)⁻¹ * (∑ x : ZMod p, χ 0 (P.eval x))‖ = ((p - 2 : ℕ) : ℝ) := by
    have h0_sum : (∑ x : ZMod p, χ 0 (P.eval x)) = ((p - 2 : ℕ) : ℂ) := by
      have h0_ne_na : (-a : ZMod p) ≠ 0 := neg_ne_zero.mpr ha
      have hna_mem : (-a : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
        Finset.mem_erase.mpr ⟨h0_ne_na, Finset.mem_univ _⟩
      have hsplit1 := (Finset.add_sum_erase Finset.univ
        (fun x : ZMod p ↦ χ 0 (P.eval x)) (Finset.mem_univ (0 : ZMod p))).symm
      have hsplit2 := (Finset.add_sum_erase (Finset.univ.erase (0 : ZMod p))
        (fun x : ZMod p ↦ χ 0 (P.eval x)) hna_mem).symm
      have hP0 : P.eval 0 = 0 := (hP_eval_zero_iff 0).mpr (Or.inl rfl)
      have hPna : P.eval (-a) = 0 := (hP_eval_zero_iff (-a)).mpr (Or.inr (neg_add_cancel a))
      rw [hsplit1, hsplit2, hP0, hPna, MulChar.map_zero, zero_add, zero_add]
      have hones : ∀ x ∈ (Finset.univ.erase (0 : ZMod p)).erase (-a), χ 0 (P.eval x) = 1 :=
        fun x hx ↦ by
          have hx_na : x ≠ -a := (Finset.mem_erase.mp hx).1
          have hx_0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hxP : P.eval x ≠ 0 := by
            intro h0
            rcases (hP_eval_zero_iff x).mp h0 with rfl | hxa
            · exact hx_0 rfl
            · exact hx_na (add_eq_zero_iff_eq_neg.mp hxa)
          exact hχ_zero_apply hxP
      rw [Finset.sum_congr rfl hones, Finset.sum_const,
        Finset.card_erase_of_mem hna_mem, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, ZMod.card p, nsmul_eq_mul, mul_one]
      rfl
    rw [norm_mul, norm_inv, hχ_norm_one 0 hc, inv_one, one_mul, h0_sum, Complex.norm_natCast]
  let k₂ := (p - 1) / 2
  have hk₂_pos : 0 < k₂ := by dsimp [k₂]; omega
  have hk₂_lt : k₂ < p - 1 := by dsimp [k₂]; omega
  have hζ_k₂ : ζ ^ k₂ = -1 := by
    have hsq : (ζ ^ k₂) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k₂ 2, two_mul_half_pred hp, hζ.pow_eq_one]
    exact (sq_eq_one_iff.mp hsq).resolve_left
      (hζ.pow_ne_one_of_pos_of_lt hk₂_pos.ne' hk₂_lt)
  have hχ_k₂_apply : ∀ {x : ZMod p} (hx : x ≠ 0),
      χ k₂ x = (-1 : ℂ) ^ (dlog (Units.mk0 x hx) : ℕ) := fun {x} hx ↦ by
    rw [hχ_apply_ne k₂ hx, hζ_k₂]
  have hχ_k₂_sq : ∀ {x : ZMod p} (hx : x ≠ 0), (χ k₂ x) ^ 2 = 1 := fun {x} hx ↦ by
    rw [hχ_k₂_apply hx, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
  have hχ_k₂_inv : ∀ {x : ZMod p} (hx : x ≠ 0), χ k₂ x⁻¹ = χ k₂ x := fun {x} hx ↦ by
    have hmul : χ k₂ x * χ k₂ x⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx, map_one]
    have hsq := hχ_k₂_sq hx
    rw [sq] at hsq
    have hne : χ k₂ x ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hsq; norm_num at hsq
    exact mul_left_cancel₀ hne (hmul.trans hsq.symm)
  have hd_odd : ¬ (2 ∣ d) := fun h2d ↦ by
    have h2p : 2 ∣ p - 1 := ⟨k₂, (two_mul_half_pred hp).symm⟩
    have h21 : 2 ∣ 1 := hdc.gcd_eq_one ▸ Nat.dvd_gcd h2d h2p
    omega
  have hp1d_odd : ∃ md : ℕ, p - 1 - d = 2 * md + 1 := by
    have hp1_even : 2 * k₂ = p - 1 := two_mul_half_pred hp
    refine ⟨(p - 1 - d) / 2, ?_⟩
    omega
  have hsum_k₂ :
      ‖(χ k₂ c)⁻¹ * (∑ x : ZMod p, χ k₂ (P.eval x))‖ = 1 := by
    obtain ⟨md, hmd⟩ := hp1d_odd
    let τ : Equiv.Perm (ZMod p) :=
      { toFun := fun x ↦ 1 + a * x⁻¹
        invFun := fun y ↦ a * (y - 1)⁻¹
        left_inv := fun x ↦ by
          dsimp only
          by_cases hx0 : x = 0
          · simp [hx0]
          · rw [add_sub_cancel_left, mul_inv_rev, inv_inv, ← mul_assoc, mul_comm a x,
              mul_assoc, mul_inv_cancel₀ ha, mul_one]
        right_inv := fun y ↦ by
          dsimp only
          by_cases hy1 : y = 1
          · simp [hy1]
          · rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_comm a (y - 1),
              mul_assoc, mul_inv_cancel₀ ha, mul_one, add_sub_cancel] }
    have hP_k₂ : ∀ x : ZMod p,
        χ k₂ (P.eval x) = if x = 0 then 0 else χ k₂ (τ x) := fun x ↦ by
      by_cases hx0 : x = 0
      · subst hx0
        have hP0 : P.eval 0 = 0 := (hP_eval_zero_iff 0).mpr (Or.inl rfl)
        simp [hP0, MulChar.map_zero]
      · simp only [hx0, ↓reduceIte]
        dsimp [P, τ]
        rw [eval_mul, eval_add, eval_X, eval_C, eval_pow, eval_X, map_mul, map_pow, hmd,
          pow_add, pow_mul, hχ_k₂_sq hx0, one_pow, pow_one, one_mul,
          ← hχ_k₂_inv hx0, ← map_mul, add_mul, mul_inv_cancel₀ hx0]
    have htotal_k₂ : (∑ y : ZMod p, χ k₂ y) = 0 := by
      have h0_split :
          (∑ y : ZMod p, χ k₂ y) = χ k₂ 0 + ∑ y ∈ Finset.univ.erase 0, χ k₂ y :=
        (Finset.add_sum_erase Finset.univ (fun y ↦ χ k₂ y) (Finset.mem_univ 0)).symm
      rw [h0_split, MulChar.map_zero, zero_add]
      have hbij :
          (∑ y ∈ Finset.univ.erase (0 : ZMod p), χ k₂ y) =
            ∑ j : Fin (p - 1), (-1 : ℂ) ^ (j : ℕ) := by
        refine Finset.sum_bij (fun y hy ↦ dlog (Units.mk0 y (Finset.mem_erase.mp hy).1))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun y₁ hy₁ y₂ hy₂ h ↦ by
            have hu := dlog.injective h
            exact congrArg Units.val hu)
          (fun j _ ↦ ⟨(e j : ZMod p),
            Finset.mem_erase.mpr ⟨(e j).ne_zero, Finset.mem_univ _⟩,
            by
              have hmk : Units.mk0 (e j : ZMod p) (e j).ne_zero = e j := Units.ext rfl
              rw [hmk]
              exact e.symm_apply_apply j⟩)
          (fun y hy ↦ hχ_k₂_apply (Finset.mem_erase.mp hy).1)
      rw [hbij, Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ (-1 : ℂ) ^ n) (p - 1),
        geom_sum_eq (by norm_num : (-1 : ℂ) ≠ 1),
        ← two_mul_half_pred hp, pow_mul, neg_one_sq, one_pow, sub_self, zero_div]
    have hshift : (∑ x : ZMod p, χ k₂ (τ x)) = 0 := by
      rw [Equiv.sum_comp τ (fun y ↦ χ k₂ y)]
      exact htotal_k₂
    have herase :
        (∑ x : ZMod p, χ k₂ (P.eval x)) = -1 := by
      simp_rw [hP_k₂]
      have hsplit := (Finset.add_sum_erase Finset.univ
        (fun x : ZMod p ↦ if x = 0 then (0 : ℂ) else χ k₂ (τ x)) (Finset.mem_univ 0)).symm
      simp only [↓reduceIte, zero_add] at hsplit
      rw [hsplit]
      have hcongr :
          (∑ x ∈ Finset.univ.erase (0 : ZMod p), if x = 0 then (0 : ℂ) else χ k₂ (τ x)) =
            ∑ x ∈ Finset.univ.erase (0 : ZMod p), χ k₂ (τ x) :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hne : x ≠ 0 := (Finset.mem_erase.mp hx).1
          simp [hne]
      rw [hcongr]
      have hsplit2 := (Finset.add_sum_erase Finset.univ
        (fun x : ZMod p ↦ χ k₂ (τ x)) (Finset.mem_univ 0)).symm
      have hτ0 : χ k₂ (τ 0) = 1 := by
        dsimp [τ]
        rw [inv_zero, mul_zero, add_zero, map_one]
      rw [hτ0, hshift] at hsplit2
      exact eq_neg_of_add_eq_zero_right hsplit2.symm
    rw [norm_mul, norm_inv, hχ_norm_one k₂ hc, inv_one, one_mul, herase, norm_neg, norm_one]
  let R := ((Finset.range (p - 1)).erase 0).erase k₂
  have h0_mem : 0 ∈ Finset.range (p - 1) := Finset.mem_range.mpr (by omega)
  have hk₂_mem : k₂ ∈ (Finset.range (p - 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨hk₂_pos.ne', Finset.mem_range.mpr hk₂_lt⟩
  have hR_card : R.card = p - 3 := by
    dsimp [R]
    rw [Finset.card_erase_of_mem hk₂_mem, Finset.card_erase_of_mem h0_mem, Finset.card_range]
    omega
  have hweil_R : ∀ k ∈ R,
      ‖(χ k c)⁻¹ * (∑ x : ZMod p, χ k (P.eval x))‖ ≤ Real.sqrt (p : ℝ) := fun k hk ↦ by
    have hk_er0 := (Finset.mem_erase.mp hk).2
    have hk0 : 0 < k := Nat.pos_of_ne_zero (Finset.mem_erase.mp hk_er0).1
    have hk_lt : k < p - 1 := Finset.mem_range.mp (Finset.mem_erase.mp hk_er0).2
    have hord_k : 1 < orderOf (χ k) := hχ_ord_gt_one hk0 hk_lt
    have hnot_pow := not_exists_C_mul_pow_add_mul_pow (p := p) (d := d) hord_k ha
    have hbound := norm_sum_mulChar_eval_poly_le_of_not_exists_C_mul_pow hord_k hnot_pow 1
    simp only [one_mul] at hbound
    have hroots :
        (((P.map (algebraMap (ZMod p) P.SplittingField)).roots.toFinset.card : ℝ) - 1) ≤ 1 := by
      have h2 := card_roots_splittingField_add_mul_pow_le_two (p := p) hd2 a
      have hcast :
          ((P.map (algebraMap (ZMod p) P.SplittingField)).roots.toFinset.card : ℝ) ≤ 2 := by
        exact_mod_cast h2
      linarith
    rw [norm_mul, norm_inv, hχ_norm_one k hc, inv_one, one_mul]
    exact hbound.trans (by nlinarith [Real.sqrt_nonneg (p : ℝ)])
  have hsplit_sum :
      (∑ k ∈ Finset.range (p - 1), (χ k c)⁻¹ * (∑ x : ZMod p, χ k (P.eval x))) =
        (χ 0 c)⁻¹ * (∑ x : ZMod p, χ 0 (P.eval x)) +
          ((χ k₂ c)⁻¹ * (∑ x : ZMod p, χ k₂ (P.eval x)) +
            ∑ k ∈ R, (χ k c)⁻¹ * (∑ x : ZMod p, χ k (P.eval x))) := by
    rw [← Finset.add_sum_erase (Finset.range (p - 1)) _ h0_mem,
      ← Finset.add_sum_erase ((Finset.range (p - 1)).erase 0) _ hk₂_mem]
  have hnorm_lhs :
      ((p - 1 : ℕ) : ℝ) * (S.card : ℝ) =
        ‖∑ k ∈ Finset.range (p - 1), (χ k c)⁻¹ * (∑ x : ZMod p, χ k (P.eval x))‖ := by
    rw [horth, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hnorm_rhs :
      ‖∑ k ∈ Finset.range (p - 1), (χ k c)⁻¹ * (∑ x : ZMod p, χ k (P.eval x))‖ ≤
        ((p - 2 : ℕ) : ℝ) + 1 + ((p - 3 : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
    rw [hsplit_sum]
    refine (norm_add_le _ _).trans ?_
    rw [hsum_k0]
    have h2 :
        ‖(χ k₂ c)⁻¹ * (∑ x : ZMod p, χ k₂ (P.eval x)) +
            ∑ k ∈ R, (χ k c)⁻¹ * (∑ x : ZMod p, χ k (P.eval x))‖ ≤
          1 + ((p - 3 : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
      refine (norm_add_le _ _).trans ?_
      rw [hsum_k₂]
      have h3 : ‖∑ k ∈ R, (χ k c)⁻¹ * (∑ x : ZMod p, χ k (P.eval x))‖ ≤
          ((p - 3 : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
        refine (norm_sum_le R _).trans ?_
        calc
          ∑ k ∈ R, ‖(χ k c)⁻¹ * (∑ x : ZMod p, χ k (P.eval x))‖
            ≤ ∑ _k ∈ R, Real.sqrt (p : ℝ) := Finset.sum_le_sum hweil_R
          _ = (R.card : ℝ) * Real.sqrt (p : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((p - 3 : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by rw [hR_card]
      linarith
    linarith
  have hcomb : ((p - 1 : ℕ) : ℝ) * (S.card : ℝ) ≤
      ((p - 1 : ℕ) : ℝ) + (((p - 1 : ℕ) : ℝ) - 2) * Real.sqrt (p : ℝ) := by
    have hp2_cast : ((p - 2 : ℕ) : ℝ) + 1 = ((p - 1 : ℕ) : ℝ) := by
      have : p - 2 + 1 = p - 1 := by omega
      exact_mod_cast this
    have hp3_cast : ((p - 3 : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) - 2 := by
      have : (p - 3 : ℕ) + 2 = p - 1 := by omega
      have hcast : ((p - 3 : ℕ) : ℝ) + 2 = ((p - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    rw [hp2_cast, hp3_cast] at hnorm_rhs
    linarith [hnorm_lhs, hnorm_rhs]
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    have : 0 < p - 1 := by omega
    exact_mod_cast this
  have hdiv :
      (1 + (1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ)) * ((p - 1 : ℕ) : ℝ) =
        ((p - 1 : ℕ) : ℝ) + (((p - 1 : ℕ) : ℝ) - 2) * Real.sqrt (p : ℝ) := by
    field_simp [hp1_pos.ne']
  nlinarith

end CharacterSumTrinomial

/-! ### 4. Settled cross-correlation bounds for $\mathcal{W}_p$ and $\mathcal{W}_p^l$ -/

section SettledWelchBounds

/-- For any two distinct primitive elements `α ≠ β` of `ZMod p` (with `p ≥ 5`), there exists an
exponent `d ∈ Finset.Ioo 1 (p - 1)` coprime to `p - 1` such that `α = β ^ d`. -/
theorem exists_coprime_pow_eq_of_isPrimitiveElement {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {α β : ZMod p} (hα : IsPrimitiveElement α) (hβ : IsPrimitiveElement β) (hαβ : α ≠ β) :
    ∃ d ∈ Finset.Ioo 1 (p - 1), Nat.Coprime d (p - 1) ∧ β ^ d = α := by
  let uα := Units.mk0 α hα.ne_zero
  let uβ := Units.mk0 β hβ.ne_zero
  obtain ⟨j, hj⟩ := (isPrimitiveElement_pow_bijective hβ).2 uα
  let d := (j : ℕ)
  have huj : uβ ^ d = uα := hj
  have hβd : β ^ d = α := by
    simpa [uα, uβ, d] using congrArg (Units.val : (ZMod p)ˣ → ZMod p) huj
  have hd_lt : d < p - 1 := j.isLt
  have hd_ne0 : d ≠ 0 := fun h0 ↦ by
    rw [h0, pow_zero] at hβd
    have hord := hα
    rw [isPrimitiveElement_iff, ← hβd, orderOf_one] at hord
    omega
  have hd_ne1 : d ≠ 1 := fun h1 ↦ by
    rw [h1, pow_one] at hβd
    exact hαβ hβd.symm
  have huβ_ord : orderOf uβ = p - 1 := by
    rw [← orderOf_units, Units.val_mk0]; exact hβ
  have huα_ord : orderOf uα = p - 1 := by
    rw [← orderOf_units, Units.val_mk0]; exact hα
  have hcop : Nat.Coprime d (p - 1) := by
    have hord_pow : orderOf (uβ ^ d) = (p - 1) / Nat.gcd (p - 1) d := by
      rw [orderOf_pow' uβ hd_ne0, huβ_ord]
    rw [huj, huα_ord] at hord_pow
    have hgcd1 : Nat.gcd (p - 1) d = 1 := by
      have hdiv := Nat.div_mul_cancel (Nat.gcd_dvd_left (p - 1) d)
      rw [← hord_pow] at hdiv
      exact (Nat.mul_right_inj (by omega : p - 1 ≠ 0)).mp (by linarith)
    exact Nat.Coprime.symm hgcd1
  exact ⟨d, Finset.mem_Ioo.mpr ⟨by omega, hd_lt⟩, hcop, hβd⟩

/-- At vertical shift `v = 0` and horizontal shift `u = 0`, the cross-correlation between
`expWelchPerm hα 0` and `expWelchPerm (hα.pow hd) 0` equals `Nat.gcd (d - 1) (p - 1)`. -/
theorem crossCorr_expWelchPerm_pow_zero_zero {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {α : ZMod p} (hα : IsPrimitiveElement α) {d : ℕ} (hd1 : 1 < d)
    (hdc : Nat.Coprime d (p - 1)) :
    crossCorr (expWelchPerm hα 0) (expWelchPerm (hα.pow hdc) 0) 0 0 =
      Nat.gcd (d - 1) (p - 1) := by
  let f := expWelchPerm hα 0
  let g := expWelchPerm (hα.pow hdc) 0
  have huα_ord : orderOf (Units.mk0 α hα.ne_zero) = p - 1 := by
    rw [← orderOf_units, Units.val_mk0]; exact hα
  rw [crossCorr_eq_card_filter]
  have hfilter :
      ((Finset.univ : Finset (Fin (p - 1))).filter fun i : Fin (p - 1) ↦
        ∃ j : Fin (p - 1), (j : ℤ) = (i : ℤ) + 0 ∧ (g j : ℤ) = (f i : ℤ) + 0) =
      (Finset.univ : Finset (Fin (p - 1))).filter fun i : Fin (p - 1) ↦
        (d - 1) * (i : ℕ) ≡ 0 [MOD p - 1] := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero]
    constructor
    · rintro ⟨j, hj, hgf⟩
      have hji : j = i := Fin.ext (by exact_mod_cast hj)
      subst hji
      have hval : (((expWelchPerm (hα.pow hdc) 0 j : ℕ) + 1 : ℕ) : ZMod p) =
          (((expWelchPerm hα 0 j : ℕ) + 1 : ℕ) : ZMod p) := by
        have hnat : (g j : ℕ) + 1 = (f j : ℕ) + 1 := by omega
        exact congrArg Nat.cast hnat
      rw [natCast_val_expWelchPerm_add_one (hα.pow hdc) 0 j,
        natCast_val_expWelchPerm_add_one hα 0 j] at hval
      simp only [add_zero, zpow_natCast, ← pow_mul] at hval
      have hu_eq :
          (Units.mk0 α hα.ne_zero) ^ (d * (j : ℕ)) =
            (Units.mk0 α hα.ne_zero) ^ (1 * (j : ℕ)) := by
        ext; simpa using hval
      rw [pow_inj_mod, huα_ord] at hu_eq
      have hsub : (d - 1) * (j : ℕ) + 1 * (j : ℕ) = d * (j : ℕ) := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have hmod : (d - 1) * (j : ℕ) + 1 * (j : ℕ) ≡ 0 + 1 * (j : ℕ) [MOD p - 1] := by
        rw [hsub, zero_add]; exact hu_eq
      exact Nat.ModEq.add_right_cancel' (1 * (j : ℕ)) hmod
    · intro hmod
      refine ⟨i, rfl, ?_⟩
      have hsub : (d - 1) * (i : ℕ) + 1 * (i : ℕ) = d * (i : ℕ) := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have hmod' : d * (i : ℕ) ≡ (i : ℕ) [MOD p - 1] := by
        have h1 := hmod.add_right (1 * (i : ℕ))
        rwa [hsub, zero_add, one_mul] at h1
      have hu_eq :
          (Units.mk0 α hα.ne_zero) ^ (d * (i : ℕ)) =
            (Units.mk0 α hα.ne_zero) ^ (i : ℕ) := by
        rw [pow_inj_mod, huα_ord]; exact hmod'
      have hpow_eq : (α ^ d) ^ ((i : ℤ) + 0) = α ^ ((i : ℤ) + 0) := by
        simp only [add_zero, zpow_natCast, ← pow_mul]
        exact congrArg Units.val hu_eq
      have hfi := natCast_val_expWelchPerm_add_one hα 0 i
      have hgi' := (expWelchPerm_eq_iff (hα.pow hdc) 0 i (f i)).mpr (hfi.trans hpow_eq.symm)
      exact congrArg (fun x : Fin (p - 1) ↦ (x : ℤ)) hgi'
  rw [hfilter, ← card_filter_mul_modEq_zero_eq (by omega : 0 < p - 1) (d - 1)]
  refine Finset.card_bij (fun i _ ↦ (i : ℕ))
    (fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2⟩)
    (fun i₁ _ i₂ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)

/-- For any distinct `f, g ∈ expWelchFamily p` (`p ≥ 5`) and any horizontal shift `u : ℤ`,
`crossCorr f g u 0 ≤ (p - 1) / minPrimeDivHalfPred p`. -/
theorem crossCorr_expWelchFamily_zero_le {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {f g : Equiv.Perm (Fin (p - 1))} (hf : f ∈ expWelchFamily p) (hg : g ∈ expWelchFamily p)
    (hfg : f ≠ g) (u : ℤ) :
    crossCorr f g u 0 ≤ (p - 1) / minPrimeDivHalfPred p := by
  rcases mem_expWelchFamily_iff.mp hf with ⟨α, hα, rfl⟩
  rcases mem_expWelchFamily_iff.mp hg with ⟨β, hβ, rfl⟩
  have hαβ : β ≠ α := fun h ↦ hfg (by subst h; rfl)
  obtain ⟨d, hd_mem, hdc, hαd⟩ := exists_coprime_pow_eq_of_isPrimitiveElement hp hβ hα hαβ
  rcases Finset.mem_Ioo.mp hd_mem with ⟨hd1, hd2⟩
  let uα := Units.mk0 α hα.ne_zero
  have huα_ord : orderOf uα = p - 1 := by
    rw [← orderOf_units, Units.val_mk0]; exact hα
  obtain ⟨m₀, hm₀⟩ := (isPrimitiveElement_pow_bijective hα).2 ((uα ^ d) ^ (-u))
  have hm₀_eq : uα ^ (m₀ : ℕ) = (uα ^ d) ^ (-u) := hm₀
  rw [crossCorr_eq_card_filter]
  let S := (Finset.univ : Finset (Fin (p - 1))).filter fun i : Fin (p - 1) ↦
    ∃ j : Fin (p - 1), (j : ℤ) = (i : ℤ) + u ∧
      (expWelchPerm hβ 0 j : ℤ) = (expWelchPerm hα 0 i : ℤ) + 0
  have hmaps : Set.MapsTo (fun i : Fin (p - 1) ↦ (i : ℕ)) (S : Set (Fin (p - 1)))
      (((Finset.range (p - 1)).filter fun k ↦ (d - 1) * k ≡ (m₀ : ℕ) [MOD p - 1]) : Set ℕ) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨j, hj, hgf⟩
    have hval : (((expWelchPerm hβ 0 j : ℕ) + 1 : ℕ) : ZMod p) =
        (((expWelchPerm hα 0 i : ℕ) + 1 : ℕ) : ZMod p) := by
      have hnat : (expWelchPerm hβ 0 j : ℕ) + 1 = (expWelchPerm hα 0 i : ℕ) + 1 := by omega
      exact congrArg Nat.cast hnat
    rw [natCast_val_expWelchPerm_add_one hβ 0 j,
      natCast_val_expWelchPerm_add_one hα 0 i, ← hαd] at hval
    simp only [add_zero] at hval
    have hu_eq : (uα ^ d) ^ (j : ℤ) = uα ^ (i : ℤ) := by
      ext; simpa [uα] using hval
    rw [hj, zpow_add] at hu_eq
    have hu_eq2 : (uα ^ d) ^ (i : ℤ) = uα ^ (i : ℤ) * (uα ^ d) ^ (-u) := by
      calc
        (uα ^ d) ^ (i : ℤ) = (uα ^ d) ^ (i : ℤ) * (uα ^ d) ^ u * (uα ^ d) ^ (-u) := by
          rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
        _ = uα ^ (i : ℤ) * (uα ^ d) ^ (-u) := by rw [hu_eq]
    rw [← hm₀_eq] at hu_eq2
    simp only [zpow_natCast, ← pow_mul] at hu_eq2
    have hsub : d * (i : ℕ) = (d - 1) * (i : ℕ) + (i : ℕ) := by
      have : (d - 1) * (i : ℕ) + 1 * (i : ℕ) = d * (i : ℕ) := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      linarith
    have hu_eq' : uα ^ ((d - 1) * (i : ℕ) + (i : ℕ)) = uα ^ ((m₀ : ℕ) + (i : ℕ)) := by
      rw [← hsub, hu_eq2, mul_comm (uα ^ (i : ℕ)) (uα ^ (m₀ : ℕ)), ← pow_add]
    rw [pow_inj_mod, huα_ord] at hu_eq'
    have hmod : (d - 1) * (i : ℕ) ≡ (m₀ : ℕ) [MOD p - 1] :=
      Nat.ModEq.add_right_cancel' (i : ℕ) hu_eq'
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, hmod⟩)
  have hle1 : S.card ≤
      ((Finset.range (p - 1)).filter fun k ↦ (d - 1) * k ≡ (m₀ : ℕ) [MOD p - 1]).card :=
    Finset.card_le_card_of_injOn (fun i : Fin (p - 1) ↦ (i : ℕ)) hmaps
      (fun _ _ _ _ h ↦ Fin.ext h)
  exact hle1.trans ((card_filter_mul_modEq_le (by omega) (d - 1) (m₀ : ℕ)).trans
    (gcd_sub_one_le_div_minPrimeDivHalfPred hp hd1 hd2 hdc))

/-- **Drakakis et al. (2011, Theorem 1)**: at vertical shift `v = 0`, the maximal
cross-correlation of `expWelchFamily p` (for prime `p ≥ 5`) equals
`(p - 1) / minPrimeDivHalfPred p`. -/
theorem maxCrossCorrAtV_expWelchFamily_zero (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    maxCrossCorrAtV (expWelchFamily p) 0 = (p - 1) / minPrimeDivHalfPred p := by
  apply le_antisymm
  · rw [maxCrossCorrAtV_le_iff]
    intro f hf g hg hfg u
    exact crossCorr_expWelchFamily_zero_le hp hf hg hfg u
  · obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hα : IsPrimitiveElement (g₀ : ZMod p) := by
      rw [isPrimitiveElement_iff, orderOf_units, ← ZMod.card_units p,
        ← Nat.card_eq_fintype_card, ← orderOf_eq_card_of_forall_mem_zpowers hg₀]
    obtain ⟨d, hd_mem, hdc, hgcd⟩ := exists_coprime_gcd_sub_one_eq p hp
    rcases Finset.mem_Ioo.mp hd_mem with ⟨hd1, hd2⟩
    let f := expWelchPerm hα 0
    let g := expWelchPerm (hα.pow hdc) 0
    have hf : f ∈ expWelchFamily p := mem_expWelchFamily_iff.mpr ⟨(g₀ : ZMod p), hα, rfl⟩
    have hg : g ∈ expWelchFamily p :=
      mem_expWelchFamily_iff.mpr ⟨(g₀ : ZMod p) ^ d, hα.pow hdc, rfl⟩
    have hfg : f ≠ g := by
      intro heq
      have hα_eq := expWelchPerm_zero_injective (by omega) hα (hα.pow hdc) heq
      have hu_eq : g₀ ^ 1 = g₀ ^ d := by
        ext; simpa using hα_eq
      have hord : orderOf g₀ = p - 1 := by
        rw [← orderOf_units]; exact hα
      rw [pow_inj_mod, hord, Nat.mod_eq_of_lt (by omega : 1 < p - 1),
        Nat.mod_eq_of_lt hd2] at hu_eq
      omega
    rw [← hgcd, ← crossCorr_expWelchPerm_pow_zero_zero hp hα hd1 hdc]
    exact crossCorr_le_maxCrossCorrAtV hf hg hfg 0 0

/-- **Gómez-Pérez and Winterhof (2020, Theorem 1)**: for any distinct `f, g ∈ expWelchFamily p`
(`p ≥ 5`), arbitrary horizontal shift `u : ℤ`, and nonzero vertical shift `v ≠ 0`,
`crossCorr f g u v ≤ 1 + Nat.floor ((1 - 2 / (p - 1)) * Real.sqrt p)`. -/
theorem crossCorr_expWelchFamily_ne_zero_le {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {f g : Equiv.Perm (Fin (p - 1))} (hf : f ∈ expWelchFamily p) (hg : g ∈ expWelchFamily p)
    (hfg : f ≠ g) (u : ℤ) {v : ℤ} (hv : v ≠ 0) :
    crossCorr f g u v ≤
      1 + Nat.floor ((1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ)) := by
  by_cases hv_abs : p - 1 ≤ v.natAbs
  · rw [crossCorr_eq_zero_of_le_natAbs_right f g u hv_abs]
    exact Nat.zero_le _
  · rcases mem_expWelchFamily_iff.mp hf with ⟨α, hα, rfl⟩
    rcases mem_expWelchFamily_iff.mp hg with ⟨β, hβ, rfl⟩
    have hαβ : α ≠ β := fun h ↦ hfg (by subst h; rfl)
    obtain ⟨r, hr_mem, hrc, hβr⟩ := exists_coprime_pow_eq_of_isPrimitiveElement hp hα hβ hαβ
    rcases Finset.mem_Ioo.mp hr_mem with ⟨hr1, hr2⟩
    have : NeZero (p - 1) := ⟨by omega⟩
    let u_inv : (ZMod (p - 1))ˣ := (ZMod.unitOfCoprime r hrc)⁻¹
    let d : ℕ := (u_inv : ZMod (p - 1)).val
    have hd_lt : d < p - 1 := ZMod.val_lt _
    have hdc : Nat.Coprime d (p - 1) := ZMod.val_coe_unit_coprime u_inv
    have hrd_mod : r * d ≡ 1 [MOD p - 1] := by
      have hmul : ((r : ZMod (p - 1)) * (d : ZMod (p - 1))) = 1 := by
        dsimp [d, u_inv]
        rw [ZMod.natCast_zmod_val]
        exact Units.mul_inv (ZMod.unitOfCoprime r hrc)
      have hcast : (((r * d : ℕ) : ZMod (p - 1))) = ((1 : ℕ) : ZMod (p - 1)) := by
        simpa using hmul
      exact (ZMod.natCast_eq_natCast_iff (r * d) 1 (p - 1)).mp hcast
    have hd_ne0 : d ≠ 0 := fun h0 ↦ by
      rw [h0, Nat.coprime_zero_left] at hdc; omega
    have hd_ne1 : d ≠ 1 := fun h1 ↦ by
      rw [h1, mul_one] at hrd_mod
      rw [Nat.ModEq, Nat.mod_eq_of_lt hr2, Nat.mod_eq_of_lt (by omega : 1 < p - 1)] at hrd_mod
      omega
    have hd1 : 1 < d := by omega
    have hαd : α ^ d = β := by
      have huβ_ord : orderOf (Units.mk0 β hβ.ne_zero) = p - 1 := by
        rw [← orderOf_units, Units.val_mk0]; exact hβ
      have hu_eq : (Units.mk0 β hβ.ne_zero) ^ (r * d) = (Units.mk0 β hβ.ne_zero) ^ 1 := by
        rw [pow_inj_mod, huβ_ord]; exact hrd_mod
      have hval : β ^ (r * d) = β := by
        simpa using congrArg (Units.val : (ZMod p)ˣ → ZMod p) hu_eq
      rw [pow_mul, hβr] at hval
      exact hval
    have hv_zmod : (v : ZMod p) ≠ 0 := by
      intro hv0
      have hdvd : (p : ℤ) ∣ v := (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hv0
      have hdvd_nat : p ∣ v.natAbs := Int.natCast_dvd.mp hdvd
      have hle : p ≤ v.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hv) hdvd_nat
      omega
    let c : ZMod p := β ^ u
    have hc : c ≠ 0 := zpow_ne_zero u hβ.ne_zero
    rw [crossCorr_eq_card_filter]
    let S := (Finset.univ : Finset (Fin (p - 1))).filter fun i : Fin (p - 1) ↦
      ∃ j : Fin (p - 1), (j : ℤ) = (i : ℤ) + u ∧
        (expWelchPerm hβ 0 j : ℤ) = (expWelchPerm hα 0 i : ℤ) + v
    let T := (Finset.univ : Finset (ZMod p)).filter fun x : ZMod p ↦
      x ≠ 0 ∧ x + (v : ZMod p) ≠ 0 ∧ (x + (v : ZMod p)) * x ^ (p - 1 - d) = c
    have hmaps : Set.MapsTo (fun i : Fin (p - 1) ↦ α ^ (i : ℕ))
        (S : Set (Fin (p - 1))) (T : Set (ZMod p)) := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨j, hj, hgf⟩
      let x : ZMod p := α ^ (i : ℕ)
      have hx0 : x ≠ 0 := pow_ne_zero (i : ℕ) hα.ne_zero
      have hcast_eq : (((expWelchPerm hβ 0 j : ℕ) + 1 : ℕ) : ZMod p) =
          (((expWelchPerm hα 0 i : ℕ) + 1 : ℕ) : ZMod p) + (v : ZMod p) := by
        have hZ : (((expWelchPerm hβ 0 j : ℕ) + 1 : ℕ) : ℤ) =
            (((expWelchPerm hα 0 i : ℕ) + 1 : ℕ) : ℤ) + v := by
          push_cast; omega
        have h := congrArg (Int.cast : ℤ → ZMod p) hZ
        simpa only [Int.cast_add, Int.cast_natCast] using h
      rw [natCast_val_expWelchPerm_add_one hβ 0 j,
        natCast_val_expWelchPerm_add_one hα 0 i] at hcast_eq
      simp only [add_zero] at hcast_eq
      have hxv : x + (v : ZMod p) = β ^ (j : ℤ) := by
        dsimp [x]
        rw [← zpow_natCast α (i : ℕ)]
        exact hcast_eq.symm
      have hxv0 : x + (v : ZMod p) ≠ 0 := by
        rw [hxv]; exact zpow_ne_zero (j : ℤ) hβ.ne_zero
      have hxd : x ^ d = β ^ (i : ℕ) := by
        dsimp [x]; rw [← pow_mul, mul_comm, pow_mul, hαd]
      have hx_pow_p1 : x ^ (p - 1) = 1 := by
        simpa [ZMod.card] using FiniteField.pow_card_sub_one_eq_one x hx0
      have hmul_eq : (x + (v : ZMod p)) * x ^ (p - 1 - d) = c := by
        have h1 : (x + (v : ZMod p)) * x ^ (p - 1 - d) * x ^ d = c * x ^ d := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega), hx_pow_p1, mul_one,
            hxv, hj, zpow_add₀ hβ.ne_zero, zpow_natCast, hxd, mul_comm]
        exact mul_right_cancel₀ (pow_ne_zero d hx0) h1
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, hxv0, hmul_eq⟩)
    have hinj : (S : Set (Fin (p - 1))).InjOn (fun i : Fin (p - 1) ↦ α ^ (i : ℕ)) := by
      intro i₁ _ i₂ _ h
      have hu_eq : (Units.mk0 α hα.ne_zero) ^ (i₁ : ℕ) = (Units.mk0 α hα.ne_zero) ^ (i₂ : ℕ) := by
        ext; simpa using h
      exact (isPrimitiveElement_pow_bijective hα).1 hu_eq
    have hle_T : S.card ≤ T.card := Finset.card_le_card_of_injOn _ hmaps hinj
    have hT_real := card_filter_add_mul_pow_eq_le p hp hd1 hd_lt hdc hv_zmod hc
    have hS_real : (S.card : ℝ) ≤ 1 + (1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ) :=
      (Nat.cast_le.mpr hle_T).trans hT_real
    have hpos : 0 ≤ (1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ) := by
      have hp1 : (4 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
        have : 4 ≤ p - 1 := by omega
        exact_mod_cast this
      have h1 : 0 ≤ 1 - 2 / ((p - 1 : ℕ) : ℝ) := by
        rw [sub_nonneg, div_le_one (by linarith)]
        linarith
      exact mul_nonneg h1 (Real.sqrt_nonneg _)
    have hsub : ((S.card - 1 : ℕ) : ℝ) ≤ (1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ) := by
      by_cases hS0 : S.card = 0
      · simp [hS0, hpos]
      · rw [Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]
        linarith
    have hfl : S.card - 1 ≤ Nat.floor ((1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ)) :=
      Nat.le_floor hsub
    change S.card ≤ 1 + Nat.floor ((1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ))
    omega

/-- When `p ≥ 5` is a safe prime, the maximal cross-correlation of `expWelchFamily p` satisfies
`maxCrossCorr (expWelchFamily p) ≤ 1 + Nat.floor ((1 - 2 / (p - 1)) * Real.sqrt p)`. -/
theorem maxCrossCorr_expWelchFamily_le_of_isSafePrime {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hs : IsSafePrime p) :
    maxCrossCorr (expWelchFamily p) ≤
      1 + Nat.floor ((1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ)) := by
  rw [maxCrossCorr_le_iff]
  intro f hf g hg hfg u v
  by_cases hv : v = 0
  · subst hv
    have hle := crossCorr_expWelchFamily_zero_le hp hf hg hfg u
    rw [div_minPrimeDivHalfPred_eq_two_of_isSafePrime hp hs] at hle
    have hfl_ge1 : 1 ≤ Nat.floor ((1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ)) := by
      apply Nat.le_floor
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hp1 : (4 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
        have : 4 ≤ p - 1 := by omega
        exact_mod_cast this
      have hhalf : (1 / 2 : ℝ) ≤ 1 - 2 / ((p - 1 : ℕ) : ℝ) := by
        have : 2 / ((p - 1 : ℕ) : ℝ) ≤ 2 / 4 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp1
        linarith
      have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    omega
  · exact crossCorr_expWelchFamily_ne_zero_le hp hf hg hfg u hv

/-- When `p ≥ 5` is prime and not a safe prime, the maximal cross-correlation of
`expWelchFamily p` equals `(p - 1) / minPrimeDivHalfPred p`. -/
theorem maxCrossCorr_expWelchFamily_eq_of_not_isSafePrime {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (hns : ¬ IsSafePrime p) :
    maxCrossCorr (expWelchFamily p) = (p - 1) / minPrimeDivHalfPred p := by
  apply le_antisymm
  · rw [maxCrossCorr_le_iff]
    intro f hf g hg hfg u v
    by_cases hv : v = 0
    · subst hv
      exact crossCorr_expWelchFamily_zero_le hp hf hg hfg u
    · refine (crossCorr_expWelchFamily_ne_zero_le hp hf hg hfg u hv).trans ?_
      have hp13 : 13 ≤ p := thirteen_le_of_not_isSafePrime hp hns
      have hsq_div := two_mul_pred_le_sq_div_minPrimeDivHalfPred_of_not_isSafePrime hp hns
      have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
        have : 0 < p - 1 := by omega
        exact_mod_cast this
      have hfl_le :
          Nat.floor ((1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ)) <
            (p - 1) / minPrimeDivHalfPred p := by
        by_contra! hge
        have hreal_ge :
            (((p - 1) / minPrimeDivHalfPred p : ℕ) : ℝ) ≤
              (1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ) := by
          have h1 : (((p - 1) / minPrimeDivHalfPred p : ℕ) : ℝ) ≤
              (Nat.floor ((1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ)) : ℝ) := by
            exact_mod_cast hge
          have hpos : 0 ≤ (1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ) := by
            have : (4 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
              have : 4 ≤ p - 1 := by omega
              exact_mod_cast this
            exact mul_nonneg (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)
              (Real.sqrt_nonneg _)
          exact h1.trans (Nat.floor_le hpos)
        have hlt_sqrt :
            (1 - 2 / ((p - 1 : ℕ) : ℝ)) * Real.sqrt (p : ℝ) < Real.sqrt (p : ℝ) := by
          have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by positivity)
          have hlt1 : 1 - 2 / ((p - 1 : ℕ) : ℝ) < 1 :=
            sub_lt_self 1 (div_pos (by norm_num) hp1_pos)
          nlinarith
        have hdiv_lt_sqrt : (((p - 1) / minPrimeDivHalfPred p : ℕ) : ℝ) < Real.sqrt (p : ℝ) :=
          hreal_ge.trans_lt hlt_sqrt
        have hsq_lt : ((((p - 1) / minPrimeDivHalfPred p : ℕ) : ℝ)) ^ 2 < (p : ℝ) := by
          have hsq := sq_lt_sq' (by
            have := Real.sqrt_nonneg (p : ℝ)
            have : (0 : ℝ) ≤ (((p - 1) / minPrimeDivHalfPred p : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith) hdiv_lt_sqrt
          rwa [Real.sq_sqrt (Nat.cast_nonneg p)] at hsq
        have hsq_ge :
            (2 : ℝ) * ((p - 1 : ℕ) : ℝ) ≤ ((((p - 1) / minPrimeDivHalfPred p : ℕ) : ℝ)) ^ 2 := by
          exact_mod_cast hsq_div
        have hp_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        have hp13_real : (13 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp13
        linarith
      omega
  · rw [← maxCrossCorrAtV_expWelchFamily_zero p hp, maxCrossCorrAtV_le_iff]
    intro f hf g hg hfg u
    exact crossCorr_le_maxCrossCorr hf hg hfg u 0

end SettledWelchBounds

end Papers.arxiv_2506_12559

module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie and Wouter van Doorn,
"Resolution of two conjectures by Erdős and Hall concerning separable numbers",
arXiv:2510.19727 (v1), https://arxiv.org/abs/2510.19727.
Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import Papers.arxiv_2510_19727.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Positive Lower Density of Non-Separable Powers of Two

This module proves that $2 ^ k$ is not separable for every integer $k > 2$ satisfying
$k \equiv 1, 2, 9, 10 \pmod{12}$, refuting the conjecture of Erdős and Hall (1978) that $2 ^ k$ is
separable for almost all $k$. Consequently, the set of positive integers $k$ for which $2 ^ k$ is
not separable has lower asymptotic natural density at least $1 / 3 > 0$. We also record the
small-exponent sharpness witnesses showing that $2 ^ 1 = 2$ and $2 ^ 2 = 4$ are separable.

## Main declarations

* `Papers.arxiv_2510_19727.AreInterlocking.not_dvd_and_dvd_in_dyadic`:
  an integer interlocking with `2 ^ k` cannot have two distinct divisors strictly inside the same
  open dyadic interval `(2 ^ j, 2 ^ (j + 1))`.
* `Papers.arxiv_2510_19727.not_isSeparable_two_pow_of_mod_twelve`: for `k > 2` with
  `k % 12 ∈ {1, 2, 9, 10}`, `2 ^ k` is not separable.
* `Papers.arxiv_2510_19727.isSeparable_two_pow_one`,
  `Papers.arxiv_2510_19727.isSeparable_two_pow_two`: sharpness of the `2 < k` bound at
  `k = 1` and `k = 2`.
* `Papers.arxiv_2510_19727.one_third_le_lowerAsymptoticDensity_not_isSeparable_two_pow`,
  `Papers.arxiv_2510_19727.one_third_le_lowerAsymptoticDensity_not_isSeparable_two_pow'`,
  `Papers.arxiv_2510_19727.lowerAsymptoticDensity_not_isSeparable_two_pow_pos`: the set of
  exponents `k` for which `2 ^ k` is not separable has lower asymptotic density at least
  `1 / 3 > 0`.

## Source correspondence

* Abstract (`arXiv:2510.19727v1`, line 73) and Section 2 (line 105):
  `one_third_le_lowerAsymptoticDensity_not_isSeparable_two_pow`,
  `lowerAsymptoticDensity_not_isSeparable_two_pow_pos`.
* Section 2, Theorem 2 (`\label{thm:2^k_separable}`, lines 107–119):
  `not_isSeparable_two_pow_of_mod_twelve`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_19727

open scoped symmDiff

/-! ### Dyadic divisor-exclusion and basic properties of interlocking with `2 ^ k` -/

/-- An integer `m` interlocking with `2 ^ k` cannot have two distinct divisors strictly inside
the same open dyadic interval `(2 ^ j, 2 ^ (j + 1))`. -/
theorem AreInterlocking.not_dvd_and_dvd_in_dyadic {m k j a b : ℕ}
    (h : AreInterlocking m (2 ^ k)) (ha_lo : 2 ^ j < a) (hab : a < b)
    (hb_hi : b < 2 ^ (j + 1)) (ham : a ∣ m) (hbm : b ∣ m) : False := by
  have h1a : 1 < a := lt_of_le_of_lt Nat.one_le_two_pow ha_lo
  obtain ⟨d, hd_dvd, had, hdb⟩ := h.exists_dvd_right ham hbm h1a hab
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd_dvd
  have hji : j < i := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_trans ha_lo had)
  have hij : i < j + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_trans hdb hb_hi)
  omega

private lemma not_dvd_of_dyadic_pair {m k j a b c : ℕ} (h : AreInterlocking m (2 ^ k))
    (ha_lo : 2 ^ j < a) (hab : a < b) (hb_hi : b < 2 ^ (j + 1))
    (hac : a ∣ c) (hbc : b ∣ c) (hcm : c ∣ m) : False :=
  h.not_dvd_and_dvd_in_dyadic ha_lo hab hb_hi (dvd_trans hac hcm) (dvd_trans hbc hcm)

private lemma three_dvd_and_not_two_dvd_of_interlocking_two_pow {m k : ℕ}
    (h : AreInterlocking m (2 ^ k)) (hk : 2 ≤ k) :
    3 ∣ m ∧ ¬ 2 ∣ m ∧ 1 < m ∧ (2 ^ k).minFac < m.minFac := by
  have h2_dvd : 2 ∣ 2 ^ k := by
    simpa using Nat.pow_dvd_pow 2 (by omega : 1 ≤ k)
  have h4_dvd : 4 ∣ 2 ^ k := by
    simpa using Nat.pow_dvd_pow 2 hk
  obtain ⟨d, hdm, hd2, hd4⟩ := h.exists_dvd_left h2_dvd h4_dvd (by decide) (by decide)
  have hd3 : d = 3 := by omega
  have h3m : 3 ∣ m := hd3 ▸ hdm
  have hm_gt1 : 1 < m := by
    have h3_le : 3 ≤ m := Nat.le_of_dvd h.pos_left h3m
    omega
  have hm_ne : m ≠ 2 ^ k := by
    intro heq
    have h3_pow : 3 ∣ 2 ^ k := heq ▸ h3m
    have h3_two : 3 ∣ 2 := (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) h3_pow)
    omega
  have hnot2 : ¬ 2 ∣ m := fun h2m ↦
    h.not_dvd_and_dvd_of_ne hm_ne (by decide : 1 < 2) h2m h2_dvd
  have h2k_gt1 : 1 < 2 ^ k := by
    calc 1 < 4 := by decide
      _ ≤ 2 ^ k := Nat.le_of_dvd h.pos_right h4_dvd
  have hmin_2k : (2 ^ k).minFac = 2 := by
    have hge : 2 ≤ (2 ^ k).minFac := (Nat.minFac_prime h2k_gt1.ne').two_le
    have hle : (2 ^ k).minFac ≤ 2 := Nat.minFac_le_of_dvd (by decide) h2_dvd
    omega
  have hmin_m : 2 < m.minFac := by
    have hp_m : m.minFac.Prime := Nat.minFac_prime hm_gt1.ne'
    have hne2 : m.minFac ≠ 2 := fun heq ↦ hnot2 (heq ▸ Nat.minFac_dvd m)
    exact lt_of_le_of_ne hp_m.two_le hne2.symm
  exact ⟨h3m, hnot2, hm_gt1, by rwa [hmin_2k]⟩

private lemma five_or_seven_dvd_of_interlocking_two_pow {m k : ℕ}
    (h : AreInterlocking m (2 ^ k)) (hk : 3 ≤ k) (hnot2 : ¬ 2 ∣ m) :
    5 ∣ m ∨ 7 ∣ m := by
  have h4_dvd : 4 ∣ 2 ^ k := by
    simpa using Nat.pow_dvd_pow 2 (by omega : 2 ≤ k)
  have h8_dvd : 8 ∣ 2 ^ k := by
    simpa using Nat.pow_dvd_pow 2 hk
  obtain ⟨d, hdm, hd4, hd8⟩ := h.exists_dvd_left h4_dvd h8_dvd (by decide) (by decide)
  have hnot2d : ¬ 2 ∣ d := fun h2d ↦ hnot2 (dvd_trans h2d hdm)
  have hd_cases : d = 5 ∨ d = 7 := by omega
  rcases hd_cases with rfl | rfl
  · exact Or.inl hdm
  · exact Or.inr hdm

private lemma odd_divisor_between_8_and_16 {m k : ℕ}
    (h : AreInterlocking m (2 ^ k)) (hk : 4 ≤ k) (hnot2 : ¬ 2 ∣ m) :
    9 ∣ m ∨ 11 ∣ m ∨ 13 ∣ m ∨ 15 ∣ m := by
  have h8_dvd : 8 ∣ 2 ^ k := by
    simpa using Nat.pow_dvd_pow 2 (by omega : 3 ≤ k)
  have h16_dvd : 16 ∣ 2 ^ k := by
    simpa using Nat.pow_dvd_pow 2 hk
  obtain ⟨d, hdm, hd8, hd16⟩ := h.exists_dvd_left h8_dvd h16_dvd (by decide) (by decide)
  have hnot2d : ¬ 2 ∣ d := fun h2d ↦ hnot2 (dvd_trans h2d hdm)
  have hd_cases : d = 9 ∨ d = 11 ∨ d = 13 ∨ d = 15 := by omega
  rcases hd_cases with rfl | rfl | rfl | rfl
  · exact Or.inl hdm
  · exact Or.inr (Or.inl hdm)
  · exact Or.inr (Or.inr (Or.inl hdm))
  · exact Or.inr (Or.inr (Or.inr hdm))

/-! ### Multiplicative structure of `τ(m)` in the odd and `2, 10 (mod 12)` cases -/

private lemma sq_dvd_of_not_two_dvd_card_divisors {m p : ℕ} (hm0 : m ≠ 0)
    (hodd : ¬ 2 ∣ m.divisors.card) (hp : p.Prime) (hpm : p ∣ m) : p ^ 2 ∣ m := by
  have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm0⟩
  have hpos : 1 ≤ m.factorization p := hp.factorization_pos_of_dvd hm0 hpm
  have hdvd_card : m.factorization p + 1 ∣ m.divisors.card := by
    rw [Nat.card_divisors hm0]
    exact Finset.dvd_prod_of_mem _ hp_mem
  have hnot_even : ¬ 2 ∣ m.factorization p + 1 := fun h2 ↦ hodd (dvd_trans h2 hdvd_card)
  have hge2 : 2 ≤ m.factorization p := by omega
  exact dvd_trans (Nat.pow_dvd_pow p hge2) (Nat.ordProj_dvd m p)

private lemma pow_four_dvd_or_pow_four_dvd_of_card_divisors_mod_twelve {m p q : ℕ} (hm0 : m ≠ 0)
    (hmod : m.divisors.card % 12 = 2 ∨ m.divisors.card % 12 = 10)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpm : p ∣ m) (hqm : q ∣ m) :
    p ^ 4 ∣ m ∨ q ^ 4 ∣ m := by
  let f : ℕ → ℕ := fun r ↦ m.factorization r + 1
  have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm0⟩
  have hq_erase : q ∈ m.primeFactors.erase p :=
    Finset.mem_erase.mpr ⟨hpq.symm, Nat.mem_primeFactors.mpr ⟨hq, hqm, hm0⟩⟩
  have hmul_dvd : f p * f q ∣ m.divisors.card := by
    rw [Nat.card_divisors hm0]
    change f p * f q ∣ ∏ r ∈ m.primeFactors, f r
    rw [← Finset.mul_prod_erase m.primeFactors f hp_mem,
      ← Finset.mul_prod_erase (m.primeFactors.erase p) f hq_erase, ← mul_assoc]
    exact dvd_mul_right (f p * f q) _
  have hfp_ge : 2 ≤ f p := by
    have hpos : 1 ≤ m.factorization p := hp.factorization_pos_of_dvd hm0 hpm
    dsimp [f]; omega
  have hfq_ge : 2 ≤ f q := by
    have hpos : 1 ≤ m.factorization q := hq.factorization_pos_of_dvd hm0 hqm
    dsimp [f]; omega
  have hnot4_card : ¬ 4 ∣ m.divisors.card := by omega
  have hnot3_card : ¬ 3 ∣ m.divisors.card := by omega
  have hnot4_prod : ¬ 4 ∣ f p * f q := fun h4 ↦ hnot4_card (dvd_trans h4 hmul_dvd)
  have hnot3_p : ¬ 3 ∣ f p := fun h3 ↦
    hnot3_card (dvd_trans (dvd_mul_of_dvd_left h3 (f q)) hmul_dvd)
  have hnot3_q : ¬ 3 ∣ f q := fun h3 ↦
    hnot3_card (dvd_trans (dvd_mul_of_dvd_right h3 (f p)) hmul_dvd)
  have hnot_both_even : ¬ (2 ∣ f p ∧ 2 ∣ f q) := by
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    exact hnot4_prod ⟨u * v, by rw [hu, hv]; ring⟩
  have hge5 : 5 ≤ f p ∨ 5 ≤ f q := by omega
  rcases hge5 with hfp5 | hfq5
  · have he : 4 ≤ m.factorization p := by dsimp [f] at hfp5; omega
    exact Or.inl (dvd_trans (Nat.pow_dvd_pow p he) (Nat.ordProj_dvd m p))
  · have he : 4 ≤ m.factorization q := by dsimp [f] at hfq5; omega
    exact Or.inr (dvd_trans (Nat.pow_dvd_pow q he) (Nat.ordProj_dvd m q))

/-! ### Non-separability of `2 ^ k` for `k ≡ 1, 2, 9, 10 (mod 12)` (`k > 2`) -/

/-- For every `k > 2` with `k % 12 ∈ {1, 2, 9, 10}`, the power of two `2 ^ k` is not separable. -/
theorem not_isSeparable_two_pow_of_mod_twelve {k : ℕ} (hk : 2 < k)
    (hmod : k % 12 = 1 ∨ k % 12 = 2 ∨ k % 12 = 9 ∨ k % 12 = 10) :
    ¬ IsSeparable (2 ^ k) := by
  intro hsep
  obtain ⟨m, h⟩ := isSeparable_iff.mp hsep
  have hk9 : 9 ≤ k := by omega
  obtain ⟨h3m, hnot2, -, hmin_lt⟩ :=
    three_dvd_and_not_two_dvd_of_interlocking_two_pow h (by omega)
  have h57 : 5 ∣ m ∨ 7 ∣ m :=
    five_or_seven_dvd_of_interlocking_two_pow h (by omega) hnot2
  have hnot35 : ¬ 35 ∣ m :=
    not_dvd_of_dyadic_pair (j := 2) (a := 5) (b := 7) h
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnot45 : ¬ 45 ∣ m :=
    not_dvd_of_dyadic_pair (j := 3) (a := 9) (b := 15) h
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnot189 : ¬ 189 ∣ m :=
    not_dvd_of_dyadic_pair (j := 4) (a := 21) (b := 27) h
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnot441 : ¬ 441 ∣ m :=
    not_dvd_of_dyadic_pair (j := 5) (a := 49) (b := 63) h
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnot375 : ¬ 375 ∣ m :=
    not_dvd_of_dyadic_pair (j := 6) (a := 75) (b := 125) h
      (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h2_card : 2 ∣ m.divisors.card
  · have h2k_gt1 : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
    have hcard_2k : (2 ^ k).divisors.card = k + 1 := by
      simp [Nat.divisors_prime_pow Nat.prime_two]
    have htau_pair : m.divisors.card = k + 1 ∨ m.divisors.card + 1 = k + 1 := by
      simpa [hcard_2k] using h.card_divisors_mem_pair_of_minFac_lt h2k_gt1 hmin_lt
    have htau_mod : m.divisors.card % 12 = 2 ∨ m.divisors.card % 12 = 10 := by omega
    rcases h57 with h5m | h7m
    · rcases pow_four_dvd_or_pow_four_dvd_of_card_divisors_mod_twelve h.ne_zero_left htau_mod
          (by decide : Nat.Prime 3) (by decide : Nat.Prime 5) (by decide) h3m h5m with h81 | h625
      · have h9m : 9 ∣ m := dvd_trans (by decide : 9 ∣ 3 ^ 4) h81
        exact hnot45 ((by decide : Nat.Coprime 9 5).mul_dvd_of_dvd_of_dvd h9m h5m)
      · have h125m : 125 ∣ m := dvd_trans (by decide : 125 ∣ 5 ^ 4) h625
        exact hnot375 ((by decide : Nat.Coprime 3 125).mul_dvd_of_dvd_of_dvd h3m h125m)
    · rcases pow_four_dvd_or_pow_four_dvd_of_card_divisors_mod_twelve h.ne_zero_left htau_mod
          (by decide : Nat.Prime 3) (by decide : Nat.Prime 7) (by decide) h3m h7m with h81 | h2401
      · have h27m : 27 ∣ m := dvd_trans (by decide : 27 ∣ 3 ^ 4) h81
        exact hnot189 ((by decide : Nat.Coprime 27 7).mul_dvd_of_dvd_of_dvd h27m h7m)
      · have h49m : 49 ∣ m := dvd_trans (by decide : 49 ∣ 7 ^ 4) h2401
        rcases odd_divisor_between_8_and_16 h (by omega) hnot2 with h9m | h11m | h13m | h15m
        · exact hnot441 ((by decide : Nat.Coprime 9 49).mul_dvd_of_dvd_of_dvd h9m h49m)
        · have h33m : 33 ∣ m := (by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd h3m h11m
          exact h.not_dvd_and_dvd_in_dyadic (j := 5) (by decide) (by decide) (by decide) h33m h49m
        · have h39m : 39 ∣ m := (by decide : Nat.Coprime 3 13).mul_dvd_of_dvd_of_dvd h3m h13m
          exact h.not_dvd_and_dvd_in_dyadic (j := 5) (by decide) (by decide) (by decide) h39m h49m
        · have h5m : 5 ∣ m := dvd_trans (by decide : 5 ∣ 15) h15m
          exact hnot35 ((by decide : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd h5m h7m)
  · have h9m : 9 ∣ m :=
      sq_dvd_of_not_two_dvd_card_divisors h.ne_zero_left h2_card (by decide : Nat.Prime 3) h3m
    rcases h57 with h5m | h7m
    · have h25m : 25 ∣ m :=
        sq_dvd_of_not_two_dvd_card_divisors h.ne_zero_left h2_card (by decide : Nat.Prime 5) h5m
      have h225m : 225 ∣ m := (by decide : Nat.Coprime 9 25).mul_dvd_of_dvd_of_dvd h9m h25m
      exact hnot45 (dvd_trans (by decide : 45 ∣ 225) h225m)
    · have h49m : 49 ∣ m :=
        sq_dvd_of_not_two_dvd_card_divisors h.ne_zero_left h2_card (by decide : Nat.Prime 7) h7m
      exact hnot441 ((by decide : Nat.Coprime 9 49).mul_dvd_of_dvd_of_dvd h9m h49m)

/-! ### Sharpness of `2 < k` and positive lower asymptotic density -/

/-- Sharpness at `k = 1` (`1 ≡ 1 (mod 12)`): `2 ^ 1 = 2` is separable, witnessed by `(3, 2)`. -/
theorem isSeparable_two_pow_one : IsSeparable (2 ^ 1) :=
  (by decide : AreInterlocking 3 (2 ^ 1)).isSeparable_right

/-- Sharpness at `k = 2` (`2 ≡ 2 (mod 12)`): `2 ^ 2 = 4` is separable, witnessed by `(3, 4)`. -/
theorem isSeparable_two_pow_two : IsSeparable (2 ^ 2) :=
  areInterlocking_3_4.isSeparable_right

private lemma mod_twelve_of_natCast_mem {k : ℕ}
    (hk : (k : ZMod 12) ∈ ({1, 2, 9, 10} : Finset (ZMod 12))) :
    k % 12 = 1 ∨ k % 12 = 2 ∨ k % 12 = 9 ∨ k % 12 = 10 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with h1 | h2 | h9 | h10
  · left
    have hval := congrArg ZMod.val h1
    rwa [ZMod.val_natCast, show (1 : ZMod 12).val = 1 by decide] at hval
  · right; left
    have hval := congrArg ZMod.val h2
    rwa [ZMod.val_natCast, show (2 : ZMod 12).val = 2 by decide] at hval
  · right; right; left
    have hval := congrArg ZMod.val h9
    rwa [ZMod.val_natCast, show (9 : ZMod 12).val = 9 by decide] at hval
  · right; right; right
    have hval := congrArg ZMod.val h10
    rwa [ZMod.val_natCast, show (10 : ZMod 12).val = 10 by decide] at hval

/-- The set of positive integers `k ≥ 1` for which `2 ^ k` is not separable has lower asymptotic
natural density at least `1 / 3`. -/
theorem one_third_le_lowerAsymptoticDensity_not_isSeparable_two_pow :
    (1 / 3 : ℝ) ≤
      ProbabilityTheory.lowerAsymptoticDensity {k : ℕ | 1 ≤ k ∧ ¬ IsSeparable (2 ^ k)} := by
  let R : Finset (ZMod 12) := {1, 2, 9, 10}
  let P : Set ℕ := {k : ℕ | (k : ZMod 12) ∈ R}
  let U : Set ℕ := {k : ℕ | 2 < k ∧ (k : ZMod 12) ∈ R}
  have hP : ProbabilityTheory.HasAsymptoticDensity P ((R.card : ℝ) / (12 : ℝ)) :=
    ProbabilityTheory.hasAsymptoticDensity_setOf_natCast_mem (by decide : (12 : ℕ) ≠ 0) R
  have hcard : (R.card : ℝ) / (12 : ℝ) = (1 / 3 : ℝ) := by
    rw [show R.card = 4 by decide]
    norm_num
  have hsymm : (P ∆ U).Finite := by
    refine (Set.finite_Iic 2).subset fun k hk ↦ ?_
    rcases Set.mem_symmDiff.mp hk with ⟨hkP, hkU⟩ | ⟨⟨_, hkR⟩, hkP⟩
    · rw [Set.mem_Iic]
      by_contra! hgt
      exact hkU ⟨hgt, hkP⟩
    · exact False.elim (hkP hkR)
  have hU : ProbabilityTheory.HasAsymptoticDensity U (1 / 3 : ℝ) :=
    (hcard ▸ hP).congr_symmDiff hsymm
  have hsub : U ⊆ {k : ℕ | 1 ≤ k ∧ ¬ IsSeparable (2 ^ k)} := fun k ⟨hk2, hkR⟩ ↦
    ⟨by omega, not_isSeparable_two_pow_of_mod_twelve hk2 (mod_twelve_of_natCast_mem hkR)⟩
  exact hU.le_lowerAsymptoticDensity_of_subset hsub

/-- Unconditional-index variant: the set of all natural numbers `k` for which `2 ^ k` is not
separable has lower asymptotic natural density at least `1 / 3`. -/
theorem one_third_le_lowerAsymptoticDensity_not_isSeparable_two_pow' :
    (1 / 3 : ℝ) ≤ ProbabilityTheory.lowerAsymptoticDensity {k : ℕ | ¬ IsSeparable (2 ^ k)} :=
  one_third_le_lowerAsymptoticDensity_not_isSeparable_two_pow.trans
    (ProbabilityTheory.lowerAsymptoticDensity_mono fun _ hk ↦ hk.2)

/-- The lower asymptotic natural density of positive integers `k` for which `2 ^ k` is not
separable is strictly positive. -/
theorem lowerAsymptoticDensity_not_isSeparable_two_pow_pos :
    0 < ProbabilityTheory.lowerAsymptoticDensity {k : ℕ | 1 ≤ k ∧ ¬ IsSeparable (2 ^ k)} :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3)
    one_third_le_lowerAsymptoticDensity_not_isSeparable_two_pow

end Papers.arxiv_2510_19727

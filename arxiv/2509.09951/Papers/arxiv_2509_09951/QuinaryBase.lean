module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengen Fang, Lanqiang Li, Fuyin Tian, Li
   Liu, "Several new classes of optimal p-ary cyclic codes", arXiv:2509.09951 (v1),
   https://arxiv.org/abs/2509.09951. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09951.Defs
public import Mathlib.Algebra.Polynomial.Basic

import Papers.arxiv_2509_09951.BaseCode
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Base Quinary Cyclic Code Characterization (Section 4)

Formalizes the foundational results of Section 4 of `arXiv:2509.09951v1` (*Several new classes of
optimal $p$-ary cyclic codes* by Mengen Fang, Lanqiang Li, Fuyin Tian, and Li Liu):

1. `charP_five_of_card_five_pow`, `five_pow_mod_four`,
   `quadraticChar_neg_one_of_card_five_pow`, `quadraticChar_two_eq`, `quadraticChar_neg_two_eq`,
   `aeval_pow_five_pow`: characteristic-`5` finite-field arithmetic and Eq. `(4.2)` evaluating
   $\mu(\pm 2)$ over $\mathbb{F}_{5^m}$.
2. `lemma_4_1_not_mem_coset_s`: Lemma 4.1 giving sufficient parity and modulo-4 conditions for
   $t \notin C_s$ where $s = (5^m + 1) / 2$.
3. `theorem_4_2_quinary_optimal_iff`: Theorem 4.2 (`[20, Theorem 1]`), the full necessary and
   sufficient characterization of distance optimality for $\mathcal{C}_5(0, s, t)$ via Conditions
   C1, C2, and C3.

## Main declarations

* `Papers.«arxiv-2509.09951».charP_five_of_card_five_pow`
* `Papers.«arxiv-2509.09951».five_pow_mod_four`
* `Papers.«arxiv-2509.09951».quadraticChar_neg_one_of_card_five_pow`
* `Papers.«arxiv-2509.09951».quadraticChar_two_eq`
* `Papers.«arxiv-2509.09951».quadraticChar_neg_two_eq`
* `Papers.«arxiv-2509.09951».aeval_pow_five_pow`
* `Papers.«arxiv-2509.09951».lemma_4_1_not_mem_coset_s`
* `Papers.«arxiv-2509.09951».theorem_4_2_quinary_optimal_iff`

## Source correspondence

* `Fang_Mengen.tex` (`arXiv:2509.09951v1`), Section 4,
  $\mu(\pm 2)$ display (`Fang_Mengen.tex:420–426`), Lemma 4.1, and Theorem 4.2.

## Formalization notes

* In Lemma 4.1 (proof, odd-$m$ case, line 439), the source writes
  $5^l \cdot \frac{5^m - 1}{2} + 5^l - t \equiv 1 \cdot 2 + 0 \equiv 0 \pmod{4}$, a typographical
  slip for $\equiv 2 \not\equiv 0 \pmod{4}$ (as stated immediately afterward in the text).
-/

public section

namespace Papers.arxiv_2509_09951

open Finset Polynomial TauCeti ZMod

/-! ### Finite-Field Arithmetic in Characteristic 5 and Eq. `(4.2)` -/

section CharFiveHelpers

/-- Any finite field `E` of cardinality `5 ^ m` has characteristic `5`. -/
theorem charP_five_of_card_five_pow {E : Type*} [Field E] [Fintype E] {m : ℕ}
    (hcard : Fintype.card E = 5 ^ m) : CharP E 5 := by
  have h5m : ((5 ^ m : ℕ) : E) = 0 := by
    rw [← hcard]
    exact Nat.cast_card_eq_zero E
  have h5 : (5 : E) = 0 := eq_zero_of_pow_eq_zero (by simpa using h5m)
  refine ⟨fun n ↦ ⟨fun hn ↦ ?_, fun hdvd ↦ ?_⟩⟩
  · by_contra hndvd
    have hcop : Nat.Coprime 5 n := Nat.prime_five.coprime_iff_not_dvd.mpr hndvd
    have h1 : (1 : E) = 0 := by
      have hg := Nat.gcd_eq_gcd_ab 5 n
      rw [hcop] at hg
      have hcast := congrArg (fun z : ℤ ↦ (z : E)) hg
      simp [h5, hn] at hcast
    exact one_ne_zero h1
  · rcases hdvd with ⟨k, rfl⟩
    simp [h5]

/-- For every `m : ℕ`, `5 ^ m % 4 = 1`. -/
theorem five_pow_mod_four (m : ℕ) : 5 ^ m % 4 = 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma ringChar_eq_five_of_card {E : Type*} [Field E] [Fintype E] {m : ℕ}
    (hcard : Fintype.card E = 5 ^ m) : ringChar E = 5 := by
  have _ : CharP E 5 := charP_five_of_card_five_pow hcard
  exact ringChar.eq E 5

private lemma twenty_five_pow_mod_eight (k : ℕ) : 25 ^ k % 8 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

/-- In a finite field `E` of order `5 ^ m`, `-1` is a square: `quadraticChar E (-1) = 1`. -/
theorem quadraticChar_neg_one_of_card_five_pow {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] {m : ℕ} (hcard : Fintype.card E = 5 ^ m) :
    quadraticChar E (-1 : E) = 1 := by
  have hrc : ringChar E ≠ 2 := by rw [ringChar_eq_five_of_card hcard]; omega
  rw [quadraticChar_eq_pow_of_char_ne_two hrc (neg_ne_zero.mpr one_ne_zero)]
  have h5m4 : 5 ^ m % 4 = 1 := five_pow_mod_four m
  have hP1 : 1 ≤ 5 ^ m := Nat.one_le_pow m 5 (by omega)
  have heven : Even (Fintype.card E / 2) := ⟨(5 ^ m - 1) / 4, by rw [hcard]; omega⟩
  simp [heven.neg_pow]

private lemma quadraticChar_neg_of_card_five_pow {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {m : ℕ} (hcard : Fintype.card E = 5 ^ m) (x : E) :
    quadraticChar E (-x) = quadraticChar E x := by
  rw [neg_eq_neg_one_mul, map_mul, quadraticChar_neg_one_of_card_five_pow hcard, one_mul]

/-- Eq. `(4.2)` (for `+2`): in a finite field `E` of order `5 ^ m`,
`quadraticChar E (2 : E) = if Even m then 1 else -1`. -/
theorem quadraticChar_two_eq {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {m : ℕ} (hcard : Fintype.card E = 5 ^ m) :
    quadraticChar E (2 : E) = if Even m then 1 else -1 := by
  have _ : CharP E 5 := charP_five_of_card_five_pow hcard
  have hrc : ringChar E ≠ 2 := by rw [ringChar.eq E 5]; omega
  have h5_zero : (5 : E) = 0 := by simpa using CharP.cast_eq_zero E 5
  have h2_ne0 : (2 : E) ≠ 0 := by
    intro h0
    have hdvd : 5 ∣ 2 := (CharP.cast_eq_zero_iff E 5 2).mp (by simpa using h0)
    omega
  have hneg1_ne1 : (-1 : E) ≠ 1 := fun h ↦ h2_ne0 (by linear_combination -h)
  have h2_sq : (2 : E) ^ 2 = -1 := by linear_combination h5_zero
  have h2_four : (2 : E) ^ 4 = 1 := by
    calc
      (2 : E) ^ 4 = ((2 : E) ^ 2) ^ 2 := by ring
      _ = (-1 : E) ^ 2 := by rw [h2_sq]
      _ = 1 := by ring
  rw [quadraticChar_eq_pow_of_char_ne_two hrc h2_ne0]
  by_cases hev : Even m
  · obtain ⟨k, rfl⟩ := hev
    have h25 : 25 ^ k % 8 = 1 := twenty_five_pow_mod_eight k
    have h5pow : 5 ^ (k + k) = 25 ^ k := by
      rw [← two_mul, pow_mul]
      norm_num
    have hdiv4 : Fintype.card E / 2 = 4 * (25 ^ k / 8) := by
      rw [hcard, h5pow]; omega
    have hpow_val : (2 : E) ^ (Fintype.card E / 2) = 1 := by
      rw [hdiv4, pow_mul, h2_four, one_pow]
    simp [show Even (k + k) from ⟨k, rfl⟩, hpow_val]
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hev
    rcases hodd with ⟨k, rfl⟩
    have h25 : 25 ^ k % 8 = 1 := twenty_five_pow_mod_eight k
    have h5pow : 5 ^ (2 * k + 1) = 25 ^ k * 5 := by
      rw [pow_succ, pow_mul]
      norm_num
    have hdiv4 : Fintype.card E / 2 = 4 * ((25 ^ k * 5) / 8) + 2 := by
      rw [hcard, h5pow]; omega
    have hpow_val : (2 : E) ^ (Fintype.card E / 2) = -1 := by
      rw [hdiv4, pow_add, pow_mul, h2_four, one_pow, one_mul, h2_sq]
    simp [hev, hpow_val, hneg1_ne1]

/-- Eq. `(4.2)` (for `-2`): in a finite field `E` of order `5 ^ m`,
`quadraticChar E (-2 : E) = if Even m then 1 else -1`. -/
theorem quadraticChar_neg_two_eq {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {m : ℕ} (hcard : Fintype.card E = 5 ^ m) :
    quadraticChar E (-2 : E) = if Even m then 1 else -1 := by
  rw [quadraticChar_neg_of_card_five_pow hcard, quadraticChar_two_eq hcard]

/-- Raising a polynomial evaluation over `ZMod 5` to the `5 ^ k`-th power commutes with `aeval`. -/
theorem aeval_pow_five_pow {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 5) E]
    {m : ℕ} (hcard : Fintype.card E = 5 ^ m) (k : ℕ) (P : (ZMod 5)[X]) (x : E) :
    (aeval x P) ^ (5 ^ k) = aeval (x ^ (5 ^ k)) P := by
  have _ : CharP E 5 := charP_five_of_card_five_pow hcard
  have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  induction k generalizing P x with
  | zero => simp
  | succ k ih =>
    have hstep : ∀ z : E, z ^ (5 ^ (k + 1)) = (z ^ (5 ^ k)) ^ 5 := fun z ↦ by
      rw [pow_succ, pow_mul]
    rw [hstep (aeval x P), ih]
    refine Polynomial.induction_on' P (fun p q hp hq ↦ ?_) (fun n c ↦ ?_)
    · rw [map_add, map_add, add_pow_char, hp, hq]
    · simp only [aeval_monomial, mul_pow, ← pow_mul]
      have hexp : 5 ^ k * n * 5 = 5 ^ (k + 1) * n := by
        rw [pow_succ]; ring
      have hc5 : c ^ 5 = c := by fin_cases c <;> rfl
      rw [hexp, ← map_pow, hc5]

end CharFiveHelpers

/-! ### Lemma 4.1 and Theorem 4.2 -/

section Lemma41Theorem42

/-- Lemma 4.1: for `m ≥ 1` and `s = (5 ^ m + 1) / 2`, we have
`(t : ZMod (5 ^ m - 1)) ∉ cyclotomicCoset (5 ^ m - 1) 5 s` whenever `t` is even, or `t % 4 = 3` with
`m` even, or `t % 4 = 1` with `m` odd. -/
theorem lemma_4_1_not_mem_coset_s {m t : ℕ} (hm : 1 ≤ m)
    (hcond : Even t ∨ (t % 4 = 3 ∧ Even m) ∨ (t % 4 = 1 ∧ Odd m)) :
    (t : ZMod (5 ^ m - 1)) ∉
      cyclotomicCoset (5 ^ m - 1) 5 (((5 ^ m + 1) / 2 : ℕ) : ZMod (5 ^ m - 1)) := by
  have hP5 : 5 ≤ 5 ^ m := le_trans (by omega) (Nat.le_self_pow (by omega) 5)
  have hne0 : NeZero (5 ^ m - 1) := ⟨by omega⟩
  intro hmem
  obtain ⟨i, hi⟩ := ZMod.mem_cyclotomicCoset.mp hmem
  have hcast : (((5 ^ m + 1) / 2 * 5 ^ i : ℕ) : ZMod (5 ^ m - 1)) =
      ((t : ℕ) : ZMod (5 ^ m - 1)) := by
    simpa [Nat.cast_mul, Nat.cast_pow] using hi.symm
  have hmod : (5 ^ m + 1) / 2 * 5 ^ i ≡ t [MOD 5 ^ m - 1] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  have h5m4 : 5 ^ m % 4 = 1 := five_pow_mod_four m
  have h4_dvd : 4 ∣ 5 ^ m - 1 := by omega
  have hmod4 : ((5 ^ m + 1) / 2 * 5 ^ i) % 4 = t % 4 := hmod.of_dvd h4_dvd
  have h5i4 : 5 ^ i % 4 = 1 := five_pow_mod_four i
  rcases hcond with heven | ⟨ht3, hevm⟩ | ⟨ht1, hoddm⟩
  · have hs_odd : (5 ^ m + 1) / 2 % 2 = 1 := by omega
    have h5i_odd : 5 ^ i % 2 = 1 := by omega
    have hprod_odd : ((5 ^ m + 1) / 2 * 5 ^ i) % 2 = 1 := by
      rw [Nat.mul_mod, hs_odd, h5i_odd]
    rcases heven with ⟨k, rfl⟩
    omega
  · rcases hevm with ⟨k, rfl⟩
    have h25 : 25 ^ k % 8 = 1 := twenty_five_pow_mod_eight k
    have h5pow : 5 ^ (k + k) = 25 ^ k := by rw [← two_mul, pow_mul]; norm_num
    have hs4 : (5 ^ (k + k) + 1) / 2 % 4 = 1 := by rw [h5pow]; omega
    rw [Nat.mul_mod, hs4, h5i4] at hmod4
    omega
  · rcases hoddm with ⟨k, rfl⟩
    have h25 : 25 ^ k % 8 = 1 := twenty_five_pow_mod_eight k
    have h5pow : 5 ^ (2 * k + 1) = 25 ^ k * 5 := by rw [pow_succ, pow_mul]; norm_num
    have hs4 : (5 ^ (2 * k + 1) + 1) / 2 % 4 = 3 := by rw [h5pow]; omega
    rw [Nat.mul_mod, hs4, h5i4] at hmod4
    omega

private lemma zmod5_three_nonzero_sum_eq_zero (c₁ c₂ c₃ : ZMod 5)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) (hsum : c₁ + c₂ + c₃ = 0) :
    c₁ = c₂ ∨ c₁ = c₃ ∨ c₂ = c₃ := by
  revert c₁ c₂ c₃ hc₁ hc₂ hc₃ hsum
  decide

private lemma pow_zmod_val_eq_pow_of_ne_zero {E : Type*} [Field E] [Fintype E] {n t : ℕ}
    (hcard : Fintype.card E = n + 1) {x : E} (hx : x ≠ 0) :
    x ^ ((t : ZMod n).val) = x ^ t := by
  have hx_pow : x ^ n = 1 := by
    have h1 := FiniteField.pow_card_sub_one_eq_one x hx
    rwa [hcard, Nat.add_sub_cancel] at h1
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod t n, pow_add, pow_mul, hx_pow, one_pow, one_mul]

private lemma two_mul_add_two_lt_five_pow {m : ℕ} (hm : 1 ≤ m) : 2 * m + 2 < 5 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have ihk := ih hk
      have h5k : 1 ≤ 5 ^ k := Nat.one_le_pow k 5 (by omega)
      calc
        2 * (k + 1) + 2 = 2 * k + 2 + 2 := by ring
        _ < 5 ^ k + 2 := by omega
        _ < 5 ^ k * 5 := by omega
        _ = 5 ^ (k + 1) := (pow_succ 5 k).symm

/-- Theorem 4.2 (`[20, Theorem 1]`): for `m ≥ 1`, `t % 4 ∈ {1, 2, 3}`, `t ∉ C_s`, and `|C_t| = m`,
the quinary cyclic code `C_5(0, s, t)` (`s = (5 ^ m + 1) / 2`) has parameters
`[5 ^ m - 1, 5 ^ m - 2 * m - 2, 4]` and is distance-optimal if and only if Conditions C1, C2,
and C3 hold. -/
theorem theorem_4_2_quinary_optimal_iff {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 5) E] [Algebra.IsAlgebraic (ZMod 5) E]
    {m t : ℕ} (hm : 1 ≤ m) (hcard : Fintype.card E = 5 ^ m)
    {β : E} (hβ : IsPrimitiveRoot β (5 ^ m - 1))
    (ht_mod : t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3)
    (ht_not_cs : (t : ZMod (5 ^ m - 1)) ∉
      cyclotomicCoset (5 ^ m - 1) 5 (((5 ^ m + 1) / 2 : ℕ) : ZMod (5 ^ m - 1)))
    (hct_card : #(cyclotomicCoset (5 ^ m - 1) 5 (t : ZMod (5 ^ m - 1))) = m) :
    (let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let s : ZMod (5 ^ m - 1) := (((5 ^ m + 1) / 2 : ℕ) : ZMod (5 ^ m - 1))
    let C := cyclicCodeOfZeroSet (p := 5) β {0, s, (t : ZMod (5 ^ m - 1))}
    (Module.finrank (ZMod 5) C = 5 ^ m - 2 * m - 2 ∧
      (C : Set (Fin (5 ^ m - 1) → ZMod 5)).hammingMinDist = 4 ∧
      IsDistanceOptimal C) ↔
    (∀ x : E, x ≠ 0 → quadraticChar E x = 1 → quadraticChar E (x + 3) = 1 →
      x ^ t + (-1 : E) ^ t * (x + 3) ^ t + 3 = 0 → x = 1) ∧
    (∀ x : E, x ≠ 0 → quadraticChar E x = 1 → quadraticChar E (x + 3) = -1 →
      x ^ t + (x + 3) ^ t + 3 ≠ 0) ∧
    (∀ x : E, x ≠ 0 → quadraticChar E x = -1 → quadraticChar E (x - 3) = -1 →
      x ^ t + (-1 : E) ^ t * (x - 3) ^ t + 3 ≠ 0)) := by
  classical
  intro _ s C
  have hP5 : 5 ≤ 5 ^ m := le_trans (by omega) (Nat.le_self_pow (by omega) 5)
  have hne0 : NeZero (5 ^ m - 1) := ⟨by omega⟩
  have hcard1 : Fintype.card E = (5 ^ m - 1) + 1 := by omega
  have _ : CharP E 5 := charP_five_of_card_five_pow hcard
  have hrc : ringChar E ≠ 2 := by rw [ringChar.eq E 5]; omega
  have h5_zero : (5 : E) = 0 := by simpa using CharP.cast_eq_zero E 5
  have h2_ne0 : (2 : E) ≠ 0 := by
    intro h0
    have hdvd : 5 ∣ 2 := (CharP.cast_eq_zero_iff E 5 2).mp (by simpa using h0)
    omega
  set s_nat := (5 ^ m + 1) / 2
  have hs_lt : s_nat < 5 ^ m - 1 := by omega
  have hs_val : s.val = s_nat := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hs_lt]
  have hs_ne0 : s ≠ 0 := by
    intro h0
    have := congrArg ZMod.val h0
    rw [hs_val, ZMod.val_zero] at this
    omega
  have h5m4 : 5 ^ m % 4 = 1 := five_pow_mod_four m
  have ht_ne0 : (t : ZMod (5 ^ m - 1)) ≠ 0 := by
    intro h0
    have hdvd : (5 ^ m - 1) ∣ t := (ZMod.natCast_eq_zero_iff t (5 ^ m - 1)).mp h0
    have h4 : 4 ∣ t := dvd_trans (by omega) hdvd
    omega
  have hcs_card : #(cyclotomicCoset (5 ^ m - 1) 5 s) = m :=
    lemma_3_1_card_coset_s Nat.prime_five (by omega) hm
  have hdim : Module.finrank (ZMod 5) C = 5 ^ m - 2 * m - 2 := by
    rw [finrank_cyclicCodeOfZeroSet_three hm hβ hs_ne0 ht_ne0 ht_not_cs, hcs_card, hct_card]
    omega
  have hC_ne_bot : C ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank (ZMod 5) C = 0 := by rw [hbot]; simp
    have hlt2 := two_mul_add_two_lt_five_pow hm
    omega
  have hcop5 : Nat.Coprime 5 (5 ^ m - 1) := coprime_prime_pow_sub_one' Nat.prime_five hm
  have hcoset0 : cyclotomicCoset (5 ^ m - 1) 5 0 = {0} := by simp
  have h0s : (0 : ZMod (5 ^ m - 1)) ∉ cyclotomicCoset (5 ^ m - 1) 5 s := fun h ↦ by
    have h1 := (ZMod.mem_cyclotomicCoset_comm hcop5).mp h
    rw [hcoset0, Finset.mem_singleton] at h1
    exact hs_ne0 h1
  have h0t : (0 : ZMod (5 ^ m - 1)) ∉ cyclotomicCoset (5 ^ m - 1) 5 (t : ZMod (5 ^ m - 1)) :=
    fun h ↦ by
      have h1 := (ZMod.mem_cyclotomicCoset_comm hcop5).mp h
      rw [hcoset0, Finset.mem_singleton] at h1
      exact ht_ne0 h1
  have hst : s ∉ cyclotomicCoset (5 ^ m - 1) 5 (t : ZMod (5 ^ m - 1)) := fun h ↦
    ht_not_cs ((ZMod.mem_cyclotomicCoset_comm hcop5).mp h)
  have hdisj3 : (({0, s, (t : ZMod (5 ^ m - 1))} : Finset (ZMod (5 ^ m - 1))) : Set _).Pairwise
      fun i j ↦ i ∉ cyclotomicCoset (5 ^ m - 1) 5 j := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first | exact absurd rfl hab | exact h0s | exact h0t | exact hst |
      exact ht_not_cs | (rw [hcoset0, Finset.mem_singleton]; assumption)
  have hdisj2 : (({0, s} : Finset (ZMod (5 ^ m - 1))) : Set _).Pairwise
      fun i j ↦ i ∉ cyclotomicCoset (5 ^ m - 1) 5 j := fun _ ha _ hb hab ↦
    hdisj3 (by simp at ha ⊢; tauto) (by simp at hb ⊢; tauto) hab
  have hge3_all : ∀ v ∈ C, v ≠ 0 → 3 ≤ hammingNorm v := by
    intro v hv hv0
    have hv_sub : v ∈ cyclicCodeOfZeroSet (p := 5) β {0, s} := by
      rw [mem_cyclicCodeOfZeroSet_iff hm hβ hdisj2]
      have hv3 := (mem_cyclicCodeOfZeroSet_iff hm hβ hdisj3).mp hv
      intro j hj
      exact hv3 j (by simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto)
    have hbase := (lemma_3_2_base_code_minDist (p := 5) (by omega) hm hcard hβ).2.1 h5m4
    have hbase_sub : (cyclicCodeOfZeroSet (p := 5) β {0, s}).toAddSubgroup ≠ ⊥ := by
      intro hbot
      have hbot' : cyclicCodeOfZeroSet (p := 5) β {0, s} = ⊥ :=
        Submodule.toAddSubgroup_injective hbot
      have hdim0 : Module.finrank (ZMod 5) (cyclicCodeOfZeroSet (p := 5) β {0, s}) = 0 := by
        rw [hbot']; simp
      have hdim_base := (lemma_3_2_base_code_minDist (p := 5) (by omega) hm hcard hβ).1
      rw [hdim_base] at hdim0
      have hlt2 := two_mul_add_two_lt_five_pow hm
      omega
    exact (Set.le_hammingMinDist_iff_hammingNorm hbase_sub).mp hbase v hv_sub hv0
  have hno_wt3_iff : (Module.finrank (ZMod 5) C = 5 ^ m - 2 * m - 2 ∧
      (C : Set (Fin (5 ^ m - 1) → ZMod 5)).hammingMinDist = 4 ∧
      IsDistanceOptimal C) ↔ ¬ ∃ v ∈ C, hammingNorm v = 3 := by
    constructor
    · rintro ⟨_, hdist4, _⟩ ⟨v, hv, hwt3⟩
      have hv0 : v ≠ 0 := hammingNorm_pos_iff.mp (by omega)
      have hle := Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hv hv0
      omega
    · intro hno3
      have hC_sub : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC_ne_bot (Submodule.toAddSubgroup_injective h)
      have hge4 : 4 ≤ (C : Set (Fin (5 ^ m - 1) → ZMod 5)).hammingMinDist := by
        change 4 ≤ (C.toAddSubgroup : Set (Fin (5 ^ m - 1) → ZMod 5)).hammingMinDist
        refine (Set.le_hammingMinDist_iff_hammingNorm hC_sub).mpr fun v hv hv0 ↦ ?_
        have h3 := hge3_all v hv hv0
        have hne3 : hammingNorm v ≠ 3 := fun h ↦ hno3 ⟨v, hv, h⟩
        omega
      have hle4 : (C : Set (Fin (5 ^ m - 1) → ZMod 5)).hammingMinDist ≤ 4 :=
        hammingMinDist_le_four_of_finrank_eq (by omega) hm hdim
      have hdist4 : (C : Set (Fin (5 ^ m - 1) → ZMod 5)).hammingMinDist = 4 := by omega
      exact ⟨hdim, hdist4, optimal_of_hammingMinDist_eq_four (by omega) hm hdim hdist4⟩
  rw [hno_wt3_iff, exists_weight_three_cyclicCodeOfZeroSet_iff hm hcard hβ hdisj3]
  constructor
  · intro hno3
    refine ⟨?_, ?_, ?_⟩
    · intro x hx0 hqx hqx3 heq
      by_contra hx1
      refine hno3 ⟨1, 1, 3, x, -(x + 3), 1, by decide, by decide, by decide,
        hx0, neg_ne_zero.mpr (quadraticChar_eq_zero_iff.not.mp (by rw [hqx3]; decide)),
        one_ne_zero, ?_, hx1, ?_, fun j hj ↦ ?_⟩
      · intro hxeq
        have : (2 : E) * x = 2 := by linear_combination hxeq - h5_zero
        exact hx1 (mul_left_cancel₀ h2_ne0 (by linear_combination this))
      · intro hxeq
        exact hx1 (by linear_combination -hxeq - h5_zero)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | hj
        · simp only [ZMod.val_zero, pow_zero, mul_one, map_one, map_ofNat]
          linear_combination h5_zero
        · rw [hs_val, pow_add_one_div_two_eq_quadraticChar_mul hrc hcard,
            pow_add_one_div_two_eq_quadraticChar_mul hrc hcard, one_pow, mul_one,
            quadraticChar_neg_of_card_five_pow hcard, hqx, hqx3]
          simp only [map_one, map_ofNat, Int.cast_one, one_mul]
          ring
        · rw [hj, pow_zmod_val_eq_pow_of_ne_zero hcard1 hx0,
            pow_zmod_val_eq_pow_of_ne_zero hcard1
              (neg_ne_zero.mpr (quadraticChar_eq_zero_iff.not.mp (by rw [hqx3]; decide))),
            one_pow, mul_one, neg_eq_neg_one_mul (x + 3), mul_pow]
          simp only [map_one, map_ofNat, one_mul]
          exact heq
    · intro x hx0 hqx hqx3 heq
      have hx1 : x ≠ 1 := by
        intro h1
        rw [h1] at hqx3
        have h4 : (1 + 3 : E) = -1 := by linear_combination h5_zero
        rw [h4, quadraticChar_neg_one_of_card_five_pow hcard] at hqx3
        omega
      have hx3_ne1 : x + 3 ≠ 1 := by
        intro h1
        rw [h1, map_one] at hqx3
        omega
      refine hno3 ⟨1, 1, 3, x, x + 3, 1, by decide, by decide, by decide,
        hx0, quadraticChar_eq_zero_iff.not.mp (by rw [hqx3]; decide),
        one_ne_zero, ?_, hx1, hx3_ne1, fun j hj ↦ ?_⟩
      · intro hxeq
        have : (3 : E) = 0 := by linear_combination -hxeq
        exact h2_ne0 (by linear_combination h5_zero - this)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | hj
        · simp only [ZMod.val_zero, pow_zero, mul_one, map_one, map_ofNat]
          linear_combination h5_zero
        · rw [hs_val, pow_add_one_div_two_eq_quadraticChar_mul hrc hcard,
            pow_add_one_div_two_eq_quadraticChar_mul hrc hcard, one_pow, mul_one, hqx, hqx3]
          simp only [map_one, map_ofNat, Int.cast_one, Int.cast_neg, one_mul, neg_mul]
          ring
        · rw [hj, pow_zmod_val_eq_pow_of_ne_zero hcard1 hx0,
            pow_zmod_val_eq_pow_of_ne_zero hcard1
              (quadraticChar_eq_zero_iff.not.mp (by rw [hqx3]; decide)),
            one_pow, mul_one]
          simp only [map_one, map_ofNat, one_mul]
          exact heq
    · intro x hx0 hqx hqx3 heq
      have hx1 : x ≠ 1 := by
        intro h1
        rw [h1, map_one] at hqx
        omega
      have hxm3_ne_neg1 : -(x - 3) ≠ 1 := by
        intro h1
        have : x - 3 = -1 := by linear_combination -h1
        rw [this, quadraticChar_neg_one_of_card_five_pow hcard] at hqx3
        omega
      have hx_ne : x ≠ -(x - 3) := by
        intro hxeq
        have : (2 : E) * x = -2 := by linear_combination hxeq + h5_zero
        have hx_neg1 : x = -1 := mul_left_cancel₀ h2_ne0 (by linear_combination this)
        rw [hx_neg1, quadraticChar_neg_one_of_card_five_pow hcard] at hqx
        omega
      refine hno3 ⟨1, 1, 3, x, -(x - 3), 1, by decide, by decide, by decide,
        hx0, neg_ne_zero.mpr (quadraticChar_eq_zero_iff.not.mp (by rw [hqx3]; decide)),
        one_ne_zero, hx_ne, hx1, hxm3_ne_neg1, fun j hj ↦ ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | hj
        · simp only [ZMod.val_zero, pow_zero, mul_one, map_one, map_ofNat]
          linear_combination h5_zero
        · rw [hs_val, pow_add_one_div_two_eq_quadraticChar_mul hrc hcard,
            pow_add_one_div_two_eq_quadraticChar_mul hrc hcard, one_pow, mul_one,
            quadraticChar_neg_of_card_five_pow hcard, hqx, hqx3]
          simp only [map_one, map_ofNat, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
          ring
        · rw [hj, pow_zmod_val_eq_pow_of_ne_zero hcard1 hx0,
            pow_zmod_val_eq_pow_of_ne_zero hcard1
              (neg_ne_zero.mpr (quadraticChar_eq_zero_iff.not.mp (by rw [hqx3]; decide))),
            one_pow, mul_one, neg_eq_neg_one_mul (x - 3), mul_pow]
          simp only [map_one, map_ofNat, one_mul]
          exact heq
  · rintro ⟨hc1, hc2, hc3⟩ ⟨c₁, c₂, c₃, x₁, x₂, x₃, hc₁, hc₂, hc₃,
      hx₁, hx₂, hx₃, hx₁₂, hx₁₃, hx₂₃, heq⟩
    have heq0 := heq 0 (by simp)
    simp only [ZMod.val_zero, pow_zero, mul_one] at heq0
    have hsum_z : c₁ + c₂ + c₃ = 0 := by
      refine (RingHom.injective (algebraMap (ZMod 5) E)).eq_iff.mp ?_
      simpa [map_add, map_zero] using heq0
    have hpair_eq : ∀ (a b c : ZMod 5) (u v w : E),
        a ≠ 0 → a = b → a + b + c = 0 →
        u ≠ 0 → v ≠ 0 → w ≠ 0 → u ≠ v → u ≠ w → v ≠ w →
        algebraMap (ZMod 5) E a * u ^ s_nat + algebraMap (ZMod 5) E b * v ^ s_nat +
          algebraMap (ZMod 5) E c * w ^ s_nat = 0 →
        algebraMap (ZMod 5) E a * u ^ t + algebraMap (ZMod 5) E b * v ^ t +
          algebraMap (ZMod 5) E c * w ^ t = 0 → False := by
      intro a b c u v w ha hab hsum hu hv hw huv huw hvw eqs eqt
      have hc_eq : c = 3 * a := by
        subst hab
        exact (by decide : ∀ a c : ZMod 5, a + a + c = 0 → c = 3 * a) a c hsum
      have ha_E : algebraMap (ZMod 5) E a ≠ 0 := fun h ↦
        ha ((RingHom.injective (algebraMap (ZMod 5) E)).eq_iff.mp (by simpa using h))
      have heqs' : u ^ s_nat + v ^ s_nat + 3 * w ^ s_nat = 0 := by
        rw [← hab, hc_eq, map_mul, map_ofNat] at eqs
        exact mul_left_cancel₀ ha_E (by linear_combination eqs)
      have heqt' : u ^ t + v ^ t + 3 * w ^ t = 0 := by
        rw [← hab, hc_eq, map_mul, map_ofNat] at eqt
        exact mul_left_cancel₀ ha_E (by linear_combination eqt)
      set y₁ := u / w
      set y₂ := v / w
      have hy₁ : y₁ ≠ 0 := div_ne_zero hu hw
      have hy₂ : y₂ ≠ 0 := div_ne_zero hv hw
      have hy₁_ne1 : y₁ ≠ 1 := fun h ↦ huw (div_eq_one_iff_eq hw |>.mp h)
      have hy₁₂ : y₁ ≠ y₂ := fun h ↦ huv (div_left_inj₀ hw |>.mp h)
      have hws_ne0 : w ^ s_nat ≠ 0 := pow_ne_zero _ hw
      have hwt_ne0 : w ^ t ≠ 0 := pow_ne_zero _ hw
      have hy_s : y₁ ^ s_nat + y₂ ^ s_nat + 3 = 0 := by
        apply mul_right_cancel₀ hws_ne0
        have h1 : (y₁ ^ s_nat + y₂ ^ s_nat + 3) * w ^ s_nat =
            u ^ s_nat + v ^ s_nat + 3 * w ^ s_nat := by
          simp only [y₁, y₂, div_pow, add_mul, div_mul_cancel₀ _ hws_ne0]
        rw [h1, heqs', zero_mul]
      have hy_t : y₁ ^ t + y₂ ^ t + 3 = 0 := by
        apply mul_right_cancel₀ hwt_ne0
        have h1 : (y₁ ^ t + y₂ ^ t + 3) * w ^ t = u ^ t + v ^ t + 3 * w ^ t := by
          simp only [y₁, y₂, div_pow, add_mul, div_mul_cancel₀ _ hwt_ne0]
        rw [h1, heqt', zero_mul]
      rw [pow_add_one_div_two_eq_quadraticChar_mul hrc hcard y₁,
        pow_add_one_div_two_eq_quadraticChar_mul hrc hcard y₂] at hy_s
      rcases quadraticChar_dichotomy hy₁ with hq1 | hq1 <;>
        rcases quadraticChar_dichotomy hy₂ with hq2 | hq2
      · rw [hq1, hq2] at hy_s
        simp only [Int.cast_one, one_mul] at hy_s
        have hy₂_eq : y₂ = -(y₁ + 3) := by
          calc
            y₂ = y₂ - (y₁ + y₂ + 3) := by rw [hy_s, sub_zero]
            _ = -(y₁ + 3) := by ring
        have hq_y13 : quadraticChar E (y₁ + 3) = 1 := by
          have : y₁ + 3 = -y₂ := by rw [hy₂_eq, neg_neg]
          rw [this, quadraticChar_neg_of_card_five_pow hcard, hq2]
        have heq_c1 : y₁ ^ t + (-1 : E) ^ t * (y₁ + 3) ^ t + 3 = 0 := by
          have hpow : y₂ ^ t = (-1 : E) ^ t * (y₁ + 3) ^ t := by
            rw [hy₂_eq, neg_eq_neg_one_mul, mul_pow]
          rw [← hpow]
          exact hy_t
        exact hy₁_ne1 (hc1 y₁ hy₁ hq1 hq_y13 heq_c1)
      · rw [hq1, hq2] at hy_s
        simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul] at hy_s
        have hy₂_eq : y₂ = y₁ + 3 := by linear_combination -hy_s
        rw [hy₂_eq] at hq2 hy_t
        exact hc2 y₁ hy₁ hq1 hq2 hy_t
      · rw [hq1, hq2] at hy_s
        simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul] at hy_s
        have hy₁_eq : y₁ = y₂ + 3 := by linear_combination -hy_s
        rw [hy₁_eq] at hq1 hy_t
        exact hc2 y₂ hy₂ hq2 hq1 (by linear_combination hy_t)
      · rw [hq1, hq2] at hy_s
        simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hy_s
        have hy₂_eq : y₂ = -(y₁ - 3) := by
          calc
            y₂ = y₂ + (-y₁ + -y₂ + 3) := by rw [hy_s, add_zero]
            _ = -(y₁ - 3) := by ring
        have hq_y1m3 : quadraticChar E (y₁ - 3) = -1 := by
          have : y₁ - 3 = -y₂ := by rw [hy₂_eq, neg_neg]
          rw [this, quadraticChar_neg_of_card_five_pow hcard, hq2]
        have heq_c3 : y₁ ^ t + (-1 : E) ^ t * (y₁ - 3) ^ t + 3 = 0 := by
          have hpow : y₂ ^ t = (-1 : E) ^ t * (y₁ - 3) ^ t := by
            rw [hy₂_eq, neg_eq_neg_one_mul, mul_pow]
          rw [← hpow]
          exact hy_t
        exact hc3 y₁ hy₁ hq1 hq_y1m3 heq_c3
    have heqs_raw := heq s (by simp)
    have heqt_raw := heq (t : ZMod (5 ^ m - 1)) (by simp)
    rw [hs_val] at heqs_raw
    rw [pow_zmod_val_eq_pow_of_ne_zero hcard1 hx₁, pow_zmod_val_eq_pow_of_ne_zero hcard1 hx₂,
      pow_zmod_val_eq_pow_of_ne_zero hcard1 hx₃] at heqt_raw
    rcases zmod5_three_nonzero_sum_eq_zero c₁ c₂ c₃ hc₁ hc₂ hc₃ hsum_z with h12 | h13 | h23
    · exact hpair_eq c₁ c₂ c₃ x₁ x₂ x₃ hc₁ h12 hsum_z hx₁ hx₂ hx₃ hx₁₂ hx₁₃ hx₂₃
        heqs_raw heqt_raw
    · exact hpair_eq c₁ c₃ c₂ x₁ x₃ x₂ hc₁ h13 (by linear_combination hsum_z)
        hx₁ hx₃ hx₂ hx₁₃ hx₁₂ hx₂₃.symm
        (by linear_combination heqs_raw) (by linear_combination heqt_raw)
    · exact hpair_eq c₂ c₃ c₁ x₂ x₃ x₁ hc₂ h23 (by linear_combination hsum_z)
        hx₂ hx₃ hx₁ hx₂₃ hx₁₂.symm hx₁₃.symm
        (by linear_combination heqs_raw) (by linear_combination heqt_raw)

end Lemma41Theorem42

end Papers.arxiv_2509_09951

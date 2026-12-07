module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Viglietta, Yasuyuki Kachi,
   "Efficient Lifting of Discrete Logarithms Modulo Prime Powers", arXiv:2505.07434,
   https://arxiv.org/abs/2505.07434v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Giovanni Viglietta and Yasuyuki Kachi,
"Efficient Lifting of Discrete Logarithms Modulo Prime Powers", arXiv:2505.07434 (v2),
https://arxiv.org/abs/2505.07434v2. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements, algorithms, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07434.LiftLoop

import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Correctness of the Prime-Power Discrete-Logarithm Lifting Algorithms

Complete correctness proof for the discrete-logarithm lifting algorithms of Giovanni Viglietta and
Yasuyuki Kachi, *Efficient Lifting of Discrete Logarithms Modulo Prime Powers*
(`arXiv:2505.07434v2`), formalized in Lean under standard Lean axioms.

This module proves the unified correctness specification of `discreteLogLiftCore` (equivalence
between `opt = true` and `opt = false`, soundness of `some x`, completeness of `none` when no
discrete logarithm exists, and base-`p` digit bounds), proves uniqueness of the base-`p` quotient
$y < p^{k - r}$ for odd primes, deduces Theorem 4 and its optimized and Section 5
minimal-solution variants, and verifies concrete intended-domain witnesses.

## Main declarations

- **Core correctness and uniqueness**:
  - `discreteLogLiftCore_spec`: full soundness, completeness (`none` implies unsolvable), digit
    bound `y < (if p = 2 then 2 else 1) * p ^ (k - r)`, and `opt` invariance for
    `discreteLogLiftCore`.
  - `existsUnique_lift_quotient_odd`: unique `y < p ^ (k - r)` solving
    `a ^ (s * y + z % s) ≡ b [ZMOD p ^ k]` for an odd prime `p` whenever `a ^ (z % s) ≡ b` modulo
    `p ^ r`.
- **Headline Theorem 4 and optimized / Section 5 variants**:
  - `discreteLogLiftOpt_eq_discreteLogLift`, `discreteLogLiftOptOrder_eq_discreteLogLiftOrder`.
  - `discreteLogLift_correct`, `discreteLogLift_sound`, `discreteLogLift_eq_none_iff`,
    `discreteLogLift_isSome_iff`.
  - `discreteLogLiftOpt_correct`, `discreteLogLiftOrder_correct`,
    `discreteLogLiftOptOrder_correct`.
- **Concrete intended-domain witnesses**:
  - `discreteLogLift_examples`: verified odd-prime solvable, `p = 2` solvable, `p = 2` unsolvable,
    and odd-prime unsolvable instances satisfying all Theorem 4 hypotheses.

## Source correspondence

- Section 3, Theorem 4 (`\label{t:1}`, `lines 267–337`): `discreteLogLiftCore_spec`,
  `existsUnique_lift_quotient_odd`, `discreteLogLift_correct`, `discreteLogLift_sound`,
  `discreteLogLift_eq_none_iff`, `discreteLogLift_isSome_iff`.
- Section 4, Listing 3 (`\label{alg:3}`, `lines 425–442`):
  `discreteLogLiftOpt_eq_discreteLogLift`, `discreteLogLiftOpt_correct`.
- Section 5 (`\label{s:5}`, `line 458`): `discreteLogLiftOrder_correct`,
  `discreteLogLiftOptOrder_correct`, `discreteLogLiftOptOrder_eq_discreteLogLiftOrder`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_07434

open ZMod

/-! ### Preliminary unsolvability and modular-inverse lemmas -/

private lemma mod_inv_of_not_dvd {p : ℕ} {h b' : ℤ}
    (hp : p.Prime) (hh : ¬ (p : ℤ) ∣ h) (hb' : ¬ (p : ℤ) ∣ b') :
    (((h * b') ^ (p - 2)) % (p : ℤ)) * (h * b') ≡ 1 [ZMOD (p : ℤ)] := by
  have hhb : ¬ (p : ℤ) ∣ h * b' := by
    intro hd
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h1 | h2
    · exact hh h1
    · exact hb' h2
  have hflt := pow_prime_sub_one_modEq_one hp hhb
  have hexp : p - 2 + 1 = p - 1 := by
    have := hp.two_le
    omega
  calc
    (((h * b') ^ (p - 2)) % (p : ℤ)) * (h * b')
        ≡ (h * b') ^ (p - 2) * (h * b') [ZMOD (p : ℤ)] := (Int.mod_modEq _ _).mul_right _
    _ = (h * b') ^ (p - 1) := by rw [← pow_succ, hexp]
    _ ≡ 1 [ZMOD (p : ℤ)] := hflt

private lemma not_dvd_of_pow_modEq {p z : ℕ} {a b : ℤ}
    (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) (hz : a ^ z ≡ b [ZMOD (p : ℤ)]) :
    ¬ (p : ℤ) ∣ b := by
  intro hpb
  have haz : ¬ (p : ℤ) ∣ a ^ z :=
    fun hd ↦ ha ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd)
  exact haz (by simpa only [sub_add_cancel] using dvd_add hz.symm.dvd hpb)

private lemma odd_prime_unsolvable_of_not_dvd {p k s z r : ℕ} {a b : ℤ}
    (hp : p.Prime) (hr1 : 1 ≤ r) (hrk : r ≤ k) (ha : ¬ (p : ℤ) ∣ a)
    (hs_pos : 0 < s) (hd_dvd : orderOf (a : ZMod p) ∣ s) (hps : ¬ p ∣ s)
    (hz : a ^ z ≡ b [ZMOD (p : ℤ)])
    (has_r : a ^ s ≡ 1 [ZMOD (p : ℤ) ^ r])
    (hndvd : ¬ (p : ℤ) ^ r ∣ b - a ^ (z % s)) :
    ¬ ∃ x : ℕ, a ^ x ≡ b [ZMOD (p : ℤ) ^ k] := by
  rintro ⟨x, hx⟩
  have hcop_ap : IsCoprime a (p : ℤ) :=
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ha).symm
  have hcop_apr : IsCoprime a ((p ^ r : ℕ) : ℤ) := by
    rw [Nat.cast_pow]
    exact (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ha).pow_left).symm
  have hord_eq : orderOf (a : ZMod (p ^ r)) = orderOf (a : ZMod p) :=
    orderOf_intCast_prime_pow_eq_of_pow_modEq_one hp hr1 ha hs_pos hps has_r
  have hax_p : a ^ x ≡ a ^ (z % s) [ZMOD (p : ℤ)] := by
    have hax_b : a ^ x ≡ b [ZMOD (p : ℤ)] :=
      hx.of_dvd (by simpa only [pow_one] using pow_dvd_pow (p : ℤ) (hr1.trans hrk))
    have hz_mod : z % s ≡ z [MOD orderOf (a : ZMod p)] :=
      (Nat.mod_modEq z s).of_dvd hd_dvd
    have haz_mod : a ^ (z % s) ≡ a ^ z [ZMOD (p : ℤ)] :=
      (pow_modEq_pow_iff_modEq_orderOf hp.one_le hcop_ap (z % s) z).mpr hz_mod
    exact (hax_b.trans hz.symm).trans haz_mod.symm
  have hx_ord_p : x ≡ z % s [MOD orderOf (a : ZMod p)] :=
    (pow_modEq_pow_iff_modEq_orderOf hp.one_le hcop_ap x (z % s)).mp hax_p
  have hx_ord_pr : x ≡ z % s [MOD orderOf (a : ZMod (p ^ r))] := hord_eq.symm ▸ hx_ord_p
  have hax_pr : a ^ x ≡ a ^ (z % s) [ZMOD (p : ℤ) ^ r] := by
    have h := (pow_modEq_pow_iff_modEq_orderOf (Nat.one_le_pow r p hp.pos)
      hcop_apr x (z % s)).mpr hx_ord_pr
    simpa only [Nat.cast_pow] using h
  have hb_pr : a ^ (z % s) ≡ b [ZMOD (p : ℤ) ^ r] :=
    hax_pr.symm.trans (hx.of_dvd (pow_dvd_pow (p : ℤ) hrk))
  exact hndvd hb_pr.dvd

private lemma two_unsolvable_of_not_dvd {k r : ℕ} {a b : ℤ}
    (hrk : r ≤ k) (ha2 : a ^ 2 ≡ 1 [ZMOD (2 : ℤ) ^ r])
    (hnd0 : ¬ (2 : ℤ) ^ r ∣ b - 1) (hnd1 : ¬ (2 : ℤ) ^ r ∣ b - a) :
    ¬ ∃ x : ℕ, a ^ x ≡ b [ZMOD (2 : ℤ) ^ k] := by
  rintro ⟨x, hx⟩
  have hxr : a ^ x ≡ b [ZMOD (2 : ℤ) ^ r] := hx.of_dvd (pow_dvd_pow (2 : ℤ) hrk)
  have hsplit : a ^ x = (a ^ 2) ^ (x / 2) * a ^ (x % 2) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod x 2]
  have hred : a ^ x ≡ a ^ (x % 2) [ZMOD (2 : ℤ) ^ r] := by
    rw [hsplit]
    simpa only [one_pow, one_mul] using (ha2.pow (x / 2)).mul_right (a ^ (x % 2))
  rcases Nat.mod_two_eq_zero_or_one x with hm | hm
  · rw [hm, pow_zero] at hred
    exact hnd0 (hred.symm.trans hxr).dvd
  · rw [hm, pow_one] at hred
    exact hnd1 (hred.symm.trans hxr).dvd

/-! ### Complete specification of `discreteLogLiftCore` -/

/-- Complete specification of `discreteLogLiftCore`: for any prime `p`, `¬ (p : ℤ) ∣ a`,
`a ^ z ≡ b [ZMOD (p : ℤ)]`, and exponent modulus `s` satisfying `0 < s`, `orderOf (a : ZMod p) ∣ s`,
`¬ p ∣ s`, and `(p = 2 → s = 1)`:
1. `discreteLogLiftCore true` and `discreteLogLiftCore false` produce identical results;
2. `discreteLogLiftCore opt` returns `none` when no `x : ℕ` satisfies `a ^ x ≡ b [ZMOD p ^ k]`;
3. if it returns `some x`, then `a ^ x ≡ b [ZMOD p ^ k]`, `x = s * y + z % s` for some `y`, and
   `y < (if p = 2 then 2 else 1) * p ^ (k - r)`. -/
theorem discreteLogLiftCore_spec (opt : Bool) (k : ℕ) {p s z : ℕ} {a b : ℤ}
    (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) (hz : a ^ z ≡ b [ZMOD (p : ℤ)])
    (hs_pos : 0 < s) (hd_dvd : orderOf (a : ZMod p) ∣ s) (hps : ¬ p ∣ s)
    (hp2_s : p = 2 → s = 1) :
    discreteLogLiftCore true s a z b p k = discreteLogLiftCore false s a z b p k ∧
    (discreteLogLiftCore opt s a z b p k = none →
      ¬ ∃ x : ℕ, a ^ x ≡ b [ZMOD (p : ℤ) ^ k]) ∧
    (∀ x, discreteLogLiftCore opt s a z b p k = some x →
      a ^ x ≡ b [ZMOD (p : ℤ) ^ k] ∧
      ∃ y : ℕ, x = s * y + z % s ∧
        let m : ℤ := (p : ℤ) ^ k
        let a' : ℤ := a % m
        let e0 : ℤ := if p = 2 then (a' ^ 2) % m else (a' ^ s) % m
        let r : ℕ := (valuationLoop p k (e0 - 1) 0).2
        y < (if p = 2 then 2 else 1) * p ^ (k - r)) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · have hm : (p : ℤ) ^ 0 = 1 := pow_zero (p : ℤ)
    have hval : valuationLoop p 0 ((if p = 2 then (a % 1) ^ 2 % 1 else (a % 1) ^ s % 1) - 1) 0 =
        ((if p = 2 then (a % 1) ^ 2 % 1 else (a % 1) ^ s % 1) - 1, 0) :=
      valuationLoop_of_ge p _ le_rfl
    have hcore : ∀ opt' : Bool, discreteLogLiftCore opt' s a z b p 0 = some (z % s) := by
      intro opt'
      rw [discreteLogLiftCore_def]
      dsimp only
      rw [hm, hval]
      simp only [Int.emod_one, sub_self, pow_zero, ne_eq, not_true_eq_false, ↓reduceIte]
      cases opt'
      · rw [ite_eq_right Bool.false_ne_true, liftLoop_stop p 0 1 0 _ 0 _ 1 0 0 _ (by omega),
          mul_zero, zero_add]
      · rw [ite_eq_left rfl, liftLoopOpt_stop p 0 1 0 _ 0 _ 1 0 0 _ (by omega),
          mul_zero, zero_add]
    refine ⟨by rw [hcore true, hcore false], ?_, ?_⟩
    · intro hnone
      rw [hcore opt] at hnone
      exact absurd hnone (by simp)
    · intro x hx
      rw [hcore opt, Option.some.injEq] at hx
      refine ⟨by rw [pow_zero]; exact Int.modEq_one, 0, by rw [mul_zero, zero_add, hx], ?_⟩
      dsimp only
      rw [Nat.zero_sub, pow_zero]
      split_ifs <;> omega
  · set m : ℤ := (p : ℤ) ^ k
    set z' : ℕ := z % s
    set a' : ℤ := a % m
    set b' : ℤ := b % m
    set c0 : ℤ := (a' ^ z') % m
    set u0 : ℕ := if p = 2 then 2 else 1
    set e0 : ℤ := if p = 2 then (a' ^ 2) % m else (a' ^ s) % m
    set hr := valuationLoop p k (e0 - 1) 0
    set h : ℤ := hr.1
    set r : ℕ := hr.2
    set v : ℤ := (p : ℤ) ^ r
    have hm_pos : (0 : ℤ) < m := pow_pos (Int.natCast_pos.mpr hp.pos) k
    have ha'_lo : 0 ≤ a' := Int.emod_nonneg a hm_pos.ne'
    have ha'_hi : a' < m := Int.emod_lt_of_pos a hm_pos
    have hb'_lo : 0 ≤ b' := Int.emod_nonneg b hm_pos.ne'
    have hb'_hi : b' < m := Int.emod_lt_of_pos b hm_pos
    have hc0_lo : 0 ≤ c0 := Int.emod_nonneg _ hm_pos.ne'
    have hc0_hi : c0 < m := Int.emod_lt_of_pos _ hm_pos
    have ha'_mod : a' ≡ a [ZMOD m] := Int.mod_modEq a m
    have hb'_mod : b' ≡ b [ZMOD m] := Int.mod_modEq b m
    have hc0_pow : c0 ≡ a ^ (s * 0 + z') [ZMOD m] := by
      rw [mul_zero, zero_add]
      exact (Int.mod_modEq _ m).trans (ha'_mod.pow z')
    have hb_not_dvd : ¬ (p : ℤ) ∣ b := not_dvd_of_pow_modEq hp ha hz
    have hb'_not_dvd : ¬ (p : ℤ) ∣ b' := by
      intro hpb'
      have hb_p : b' ≡ b [ZMOD (p : ℤ)] :=
        hb'_mod.of_dvd (by simpa only [pow_one] using pow_dvd_pow (p : ℤ) hk)
      exact hb_not_dvd (by simpa only [sub_add_cancel] using dvd_add hb_p.dvd hpb')
    have hr_le : r ≤ k := valuationLoop_r_le p k (e0 - 1) (Nat.zero_le k)
    have hmul_hr : (p : ℤ) ^ r * h = e0 - 1 := by
      simpa only [Nat.sub_zero] using valuationLoop_mul p k (e0 - 1) 0
    have he0_dvd_r : (p : ℤ) ^ r ∣ e0 - 1 := ⟨h, hmul_hr.symm⟩
    have hh_eq : h = (e0 - 1) / (p : ℤ) ^ r := valuationLoop_fst_eq_ediv hp k (e0 - 1)
    have he0_pow : e0 ≡ a ^ (s * u0) [ZMOD m] := by
      by_cases hp2 : p = 2
      · have hs1 : s = 1 := hp2_s hp2
        have hu0_eq : u0 = 2 := ite_eq_left hp2
        have he0_eq : e0 = (a' ^ 2) % m := ite_eq_left hp2
        rw [he0_eq, hs1, hu0_eq, one_mul]
        exact (Int.mod_modEq _ m).trans (ha'_mod.pow 2)
      · have hu0_eq : u0 = 1 := ite_eq_right hp2
        have he0_eq : e0 = (a' ^ s) % m := ite_eq_right hp2
        rw [he0_eq, hu0_eq, mul_one]
        exact (Int.mod_modEq _ m).trans (ha'_mod.pow s)
    have hp_dvd_e0 : (p : ℤ) ∣ e0 - 1 := by
      have he0_p : e0 ≡ a ^ (s * u0) [ZMOD (p : ℤ)] :=
        he0_pow.of_dvd (by simpa only [pow_one] using pow_dvd_pow (p : ℤ) hk)
      have hasu_1 : a ^ (s * u0) ≡ 1 [ZMOD (p : ℤ)] := by
        have had_1 : a ^ s ≡ 1 [ZMOD (p : ℤ)] := (orderOf_intCast_dvd_iff_modEq a).mp hd_dvd
        rw [pow_mul]
        simpa only [one_pow] using had_1.pow u0
      exact (he0_p.trans hasu_1).symm.dvd
    have hr1 : 1 ≤ r := by
      have h1_le : ((1 : ℕ) : ℕ∞) ≤ emultiplicity (p : ℤ) (e0 - 1) :=
        pow_dvd_iff_le_emultiplicity.mp (by simpa only [pow_one] using hp_dvd_e0)
      have hmin := valuationLoop_r_eq_min_emultiplicity hp k (e0 - 1)
      change (r : ℕ∞) = min (emultiplicity (p : ℤ) (e0 - 1)) (k : ℕ∞) at hmin
      have h1_le_r : ((1 : ℕ) : ℕ∞) ≤ (r : ℕ∞) := by
        rw [hmin]
        exact le_min h1_le (Nat.cast_le.mpr hk)
      exact Nat.cast_le.mp h1_le_r
    set g : ℤ := ((h * b') ^ (p - 2)) % (p : ℤ)
    have hg_inv : r < k → g * (h * b') ≡ 1 [ZMOD (p : ℤ)] := fun hr_lt ↦
      mod_inv_of_not_dvd hp (valuationLoop_not_dvd_of_lt p k (e0 - 1) 0 hr_lt) hb'_not_dvd
    have he_step : ∀ j, r + j < k →
        e0 ^ (p ^ j) ≡ 1 + h * (p : ℤ) ^ (r + j) [ZMOD (p : ℤ) ^ (r + j + 1)] := by
      intro j hj
      by_cases hp2 : p = 2
      · have he0_eq : e0 = (a' ^ 2) % m := ite_eq_left hp2
        have hm_eq2 : m = (2 : ℤ) ^ k := by change (p : ℤ) ^ k = (2 : ℤ) ^ k; rw [hp2]; norm_num
        have hdiff_2k : (2 : ℤ) ^ k ∣ a' ^ 2 - e0 := by
          rw [he0_eq, ← hm_eq2]
          exact (Int.mod_modEq (a' ^ 2) m).dvd
        have he0_dvd_2r : (2 : ℤ) ^ r ∣ e0 - 1 := by
          simpa only [hp2, Nat.cast_ofNat] using he0_dvd_r
        have h2r_dvd_a2 : (2 : ℤ) ^ r ∣ a' ^ 2 - 1 := by
          have hd1 : (2 : ℤ) ^ r ∣ a' ^ 2 - e0 :=
            dvd_trans (pow_dvd_pow (2 : ℤ) hr_le) hdiff_2k
          simpa only [sub_add_sub_cancel] using dvd_add hd1 he0_dvd_2r
        have hrv : (r : ℕ∞) ≤ emultiplicity (2 : ℤ) (a' ^ 2 - 1) :=
          pow_dvd_iff_le_emultiplicity.mp h2r_dvd_a2
        have hlem3 := pow_two_pow_succ_modEq_one_add_div a' hr1 hrv j
        have he0_pow_j : e0 ^ (2 ^ j) ≡ a' ^ (2 ^ (j + 1)) [ZMOD (2 : ℤ) ^ (r + j + 1)] := by
          have h1 : e0 ^ (2 ^ j) ≡ (a' ^ 2) ^ (2 ^ j) [ZMOD (2 : ℤ) ^ k] := by
            rw [he0_eq, ← hm_eq2]
            exact (Int.mod_modEq (a' ^ 2) m).pow (2 ^ j)
          rw [← pow_mul, ← pow_succ'] at h1
          exact h1.of_dvd (pow_dvd_pow (2 : ℤ) (Nat.succ_le_of_lt hj))
        have hh_eq2 : h = (e0 - 1) / (2 : ℤ) ^ r := by
          simpa only [hp2, Nat.cast_ofNat] using hh_eq
        have hq_mod : (a' ^ 2 - 1) / (2 : ℤ) ^ r ≡ h [ZMOD (2 : ℤ)] := by
          rw [hh_eq2, Int.modEq_iff_dvd]
          have h2r1_dvd : (2 : ℤ) ^ (r + 1) ∣ a' ^ 2 - e0 :=
            dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : r + 1 ≤ k)) hdiff_2k
          obtain ⟨t, ht⟩ := h2r1_dvd
          refine ⟨-t, ?_⟩
          have hm1 : (2 : ℤ) ^ r * ((a' ^ 2 - 1) / (2 : ℤ) ^ r) = a' ^ 2 - 1 :=
            Int.mul_ediv_cancel' h2r_dvd_a2
          have hm2 : (2 : ℤ) ^ r * ((e0 - 1) / (2 : ℤ) ^ r) = e0 - 1 :=
            Int.mul_ediv_cancel' he0_dvd_2r
          have hne : (2 : ℤ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
          have hmul_eq :
              (2 : ℤ) ^ r * ((e0 - 1) / (2 : ℤ) ^ r - (a' ^ 2 - 1) / (2 : ℤ) ^ r) =
                (2 : ℤ) ^ r * (2 * (-t)) := by
            have ht' : a' ^ 2 - e0 = (2 : ℤ) ^ r * 2 * t := by
              rw [ht, pow_succ]
            calc
              (2 : ℤ) ^ r * ((e0 - 1) / (2 : ℤ) ^ r - (a' ^ 2 - 1) / (2 : ℤ) ^ r)
                  = (2 : ℤ) ^ r * ((e0 - 1) / (2 : ℤ) ^ r) -
                      (2 : ℤ) ^ r * ((a' ^ 2 - 1) / (2 : ℤ) ^ r) := by ring
              _ = (e0 - 1) - (a' ^ 2 - 1) := by rw [hm2, hm1]
              _ = -(a' ^ 2 - e0) := by ring
              _ = -((2 : ℤ) ^ r * 2 * t) := by rw [ht']
              _ = (2 : ℤ) ^ r * (2 * (-t)) := by ring
          exact mul_left_cancel₀ hne hmul_eq
        have hgoal2 :
            e0 ^ (2 ^ j) ≡ 1 + h * (2 : ℤ) ^ (r + j) [ZMOD (2 : ℤ) ^ (r + j + 1)] := by
          refine (he0_pow_j.trans hlem3).trans ?_
          obtain ⟨t, ht⟩ := hq_mod.dvd
          rw [Int.modEq_iff_dvd, pow_succ']
          refine ⟨t, ?_⟩
          calc
            1 + h * (2 : ℤ) ^ (r + j) -
                (1 + (a' ^ 2 - 1) / (2 : ℤ) ^ r * (2 : ℤ) ^ (r + j))
                = (h - (a' ^ 2 - 1) / (2 : ℤ) ^ r) * (2 : ℤ) ^ (r + j) := by ring
            _ = (2 * t) * (2 : ℤ) ^ (r + j) := by rw [ht]
            _ = 2 * (2 : ℤ) ^ (r + j) * t := by ring
        simpa only [hp2, Nat.cast_ofNat] using hgoal2
      · have hp_odd : Odd p := hp.odd_of_ne_two hp2
        have hrv : (r : ℕ∞) ≤ emultiplicity (p : ℤ) (e0 - 1) :=
          pow_dvd_iff_le_emultiplicity.mp he0_dvd_r
        rw [hh_eq]
        exact pow_prime_pow_modEq_one_add_div hp hp_odd e0 hr1 hrv j
    have he0_one_r : e0 ≡ 1 [ZMOD (p : ℤ) ^ r] := Int.modEq_iff_dvd.mpr (by
      obtain ⟨t, ht⟩ := he0_dvd_r
      exact ⟨-t, by linarith⟩)
    by_cases hbc0 : (b' - c0) % v ≠ 0
    · by_cases hfail : 2 < p ∨ (b' - a') % v ≠ 0
      · have hcore : ∀ opt' : Bool, discreteLogLiftCore opt' s a z b p k = none := by
          intro opt'
          rw [discreteLogLiftCore_def]
          dsimp only
          rw [ite_eq_left hbc0, ite_eq_left hfail]
        refine ⟨by rw [hcore true, hcore false], ?_, ?_⟩
        · intro _
          by_cases hp2 : p = 2
          · rcases hfail with hp_gt2 | hba'
            · omega
            · have ha2_r : a ^ 2 ≡ 1 [ZMOD (2 : ℤ) ^ r] := by
                have h1 : e0 ≡ a ^ 2 [ZMOD (p : ℤ) ^ r] := by
                  have h0 := he0_pow.of_dvd (pow_dvd_pow (p : ℤ) hr_le)
                  have hu2 : u0 = 2 := ite_eq_left hp2
                  rw [hp2_s hp2, hu2, one_mul] at h0
                  exact h0
                simpa only [hp2, Nat.cast_ofNat] using h1.symm.trans he0_one_r
              have hnd0 : ¬ (2 : ℤ) ^ r ∣ b - 1 := by
                intro hd
                apply hbc0
                refine Int.emod_eq_zero_of_dvd ?_
                have hb_r : b' ≡ b [ZMOD (p : ℤ) ^ r] :=
                  hb'_mod.of_dvd (pow_dvd_pow (p : ℤ) hr_le)
                have hz0 : z' = 0 := by
                  change z % s = 0
                  rw [hp2_s hp2, Nat.mod_one]
                have hc_r : c0 ≡ 1 [ZMOD (p : ℤ) ^ r] := by
                  have := hc0_pow.of_dvd (pow_dvd_pow (p : ℤ) hr_le)
                  simpa only [mul_zero, zero_add, hz0, pow_zero] using this
                have hd_p : (p : ℤ) ^ r ∣ b - 1 := by simpa only [hp2, Nat.cast_ofNat] using hd
                have hsub : b' - c0 = (b' - b) + (b - 1) + (1 - c0) := by ring
                change (p : ℤ) ^ r ∣ b' - c0
                rw [hsub]
                exact dvd_add (dvd_add hb_r.symm.dvd hd_p) hc_r.dvd
              have hnd1 : ¬ (2 : ℤ) ^ r ∣ b - a := by
                intro hd
                apply hba'
                refine Int.emod_eq_zero_of_dvd ?_
                have hb_r : b' ≡ b [ZMOD (p : ℤ) ^ r] :=
                  hb'_mod.of_dvd (pow_dvd_pow (p : ℤ) hr_le)
                have ha_r : a' ≡ a [ZMOD (p : ℤ) ^ r] :=
                  ha'_mod.of_dvd (pow_dvd_pow (p : ℤ) hr_le)
                have hd_p : (p : ℤ) ^ r ∣ b - a := by simpa only [hp2, Nat.cast_ofNat] using hd
                have hsub : b' - a' = (b' - b) + (b - a) + (a - a') := by ring
                change (p : ℤ) ^ r ∣ b' - a'
                rw [hsub]
                exact dvd_add (dvd_add hb_r.symm.dvd hd_p) ha_r.dvd
              have huns := two_unsolvable_of_not_dvd hr_le ha2_r hnd0 hnd1
              change ¬ ∃ x : ℕ, a ^ x ≡ b [ZMOD (p : ℤ) ^ k]
              simpa only [hp2, Nat.cast_ofNat] using huns
          · have hu0_eq : u0 = 1 := ite_eq_right hp2
            have has_r : a ^ s ≡ 1 [ZMOD (p : ℤ) ^ r] := by
              have h1 : e0 ≡ a ^ s [ZMOD (p : ℤ) ^ r] := by
                have := he0_pow.of_dvd (pow_dvd_pow (p : ℤ) hr_le)
                rwa [hu0_eq, mul_one] at this
              exact h1.symm.trans he0_one_r
            have hndvd : ¬ (p : ℤ) ^ r ∣ b - a ^ z' := by
              intro hd
              apply hbc0
              refine Int.emod_eq_zero_of_dvd ?_
              have hb_r : b' ≡ b [ZMOD (p : ℤ) ^ r] :=
                hb'_mod.of_dvd (pow_dvd_pow (p : ℤ) hr_le)
              have hc_r : c0 ≡ a ^ z' [ZMOD (p : ℤ) ^ r] := by
                have := hc0_pow.of_dvd (pow_dvd_pow (p : ℤ) hr_le)
                simpa only [mul_zero, zero_add] using this
              have hsub : b' - c0 = (b' - b) + (b - a ^ z') + (a ^ z' - c0) := by ring
              change (p : ℤ) ^ r ∣ b' - c0
              rw [hsub]
              exact dvd_add (dvd_add hb_r.symm.dvd hd) hc_r.dvd
            exact odd_prime_unsolvable_of_not_dvd hp hr1 hr_le ha hs_pos hd_dvd hps hz has_r hndvd
        · intro x hx
          rw [hcore opt] at hx
          exact absurd hx (by simp)
      · push Not at hfail
        rcases hfail with ⟨hp_le2, hba'_mod0⟩
        have hp2 : p = 2 := le_antisymm hp_le2 hp.two_le
        have hs1 : s = 1 := hp2_s hp2
        have hz'0 : z' = 0 := by
          change z % s = 0
          rw [hs1, Nat.mod_one]
        have hu0_eq : u0 = 2 := ite_eq_left hp2
        have ha'_pow : a' ≡ a ^ (s * 1 + z') [ZMOD m] := by
          rw [hs1, mul_one, hz'0, add_zero, pow_one]
          exact ha'_mod
        have hba'_dvd : (p : ℤ) ^ r ∣ b' - a' := Int.dvd_of_emod_eq_zero hba'_mod0
        have hy1_lt : 1 < u0 := by omega
        have hspec := liftLoop_spec hp hk hb'_lo hb'_hi a' e0 1 r u0
          hr1 hr_le hg_inv ha'_lo ha'_hi ha'_pow hba'_dvd he0_pow he_step hy1_lt
        rcases hspec with ⟨heq_opt, hsound, hbound, -⟩
        have hcore_f :
            discreteLogLiftCore false s a z b p k =
              some (s * liftLoop p k m b' g a' e0 v 1 r u0 + z') := by
          rw [discreteLogLiftCore_def]
          dsimp only
          rw [ite_eq_left hbc0, ite_eq_right (by push Not; exact ⟨hp_le2, hba'_mod0⟩)]
          rfl
        have hcore_t :
            discreteLogLiftCore true s a z b p k =
              some (s * liftLoopOpt p k m b' g a' e0 v 1 r u0 + z') := by
          rw [discreteLogLiftCore_def]
          dsimp only
          rw [ite_eq_left hbc0, ite_eq_right (by push Not; exact ⟨hp_le2, hba'_mod0⟩)]
          rfl
        have hcore_eq :
            discreteLogLiftCore true s a z b p k = discreteLogLiftCore false s a z b p k := by
          rw [hcore_t, hcore_f, heq_opt]
        refine ⟨hcore_eq, ?_, ?_⟩
        · intro hnone
          cases opt
          · rw [hcore_f] at hnone
            exact absurd hnone (by simp)
          · rw [hcore_eq, hcore_f] at hnone
            exact absurd hnone (by simp)
        · intro x hx
          have hx_eq : x = s * liftLoop p k m b' g a' e0 v 1 r u0 + z' := by
            cases opt
            · rw [hcore_f, Option.some.injEq] at hx
              exact hx.symm
            · rw [hcore_eq, hcore_f, Option.some.injEq] at hx
              exact hx.symm
          rw [hx_eq]
          exact ⟨hsound.trans hb'_mod, liftLoop p k m b' g a' e0 v 1 r u0, rfl, hbound⟩
    · push Not at hbc0
      have hbc0_dvd : (p : ℤ) ^ r ∣ b' - c0 := Int.dvd_of_emod_eq_zero hbc0
      have hu0_pos : 0 < u0 := by
        dsimp only [u0]
        split_ifs <;> omega
      have hspec := liftLoop_spec hp hk hb'_lo hb'_hi c0 e0 0 r u0
        hr1 hr_le hg_inv hc0_lo hc0_hi hc0_pow hbc0_dvd he0_pow he_step hu0_pos
      rcases hspec with ⟨heq_opt, hsound, hbound, -⟩
      have hcore_f :
          discreteLogLiftCore false s a z b p k =
            some (s * liftLoop p k m b' g c0 e0 v 0 r u0 + z') := by
        rw [discreteLogLiftCore_def]
        dsimp only
        rw [ite_eq_right (by push Not; exact hbc0)]
        rfl
      have hcore_t :
          discreteLogLiftCore true s a z b p k =
            some (s * liftLoopOpt p k m b' g c0 e0 v 0 r u0 + z') := by
        rw [discreteLogLiftCore_def]
        dsimp only
        rw [ite_eq_right (by push Not; exact hbc0)]
        rfl
      have hcore_eq :
          discreteLogLiftCore true s a z b p k = discreteLogLiftCore false s a z b p k := by
        rw [hcore_t, hcore_f, heq_opt]
      refine ⟨hcore_eq, ?_, ?_⟩
      · intro hnone
        cases opt
        · rw [hcore_f] at hnone
          exact absurd hnone (by simp)
        · rw [hcore_eq, hcore_f] at hnone
          exact absurd hnone (by simp)
      · intro x hx
        have hx_eq : x = s * liftLoop p k m b' g c0 e0 v 0 r u0 + z' := by
          cases opt
          · rw [hcore_f, Option.some.injEq] at hx
            exact hx.symm
          · rw [hcore_eq, hcore_f, Option.some.injEq] at hx
            exact hx.symm
        rw [hx_eq]
        exact ⟨hsound.trans hb'_mod, liftLoop p k m b' g c0 e0 v 0 r u0, rfl, hbound⟩

/-- Uniqueness of the base-`p` quotient `y < p ^ (k - r)` for an odd prime `p`: if
`a ^ (z % s) ≡ b [ZMOD p ^ r]`, then there is a unique `y < p ^ (k - r)` with
`a ^ (s * y + z % s) ≡ b [ZMOD p ^ k]`. -/
theorem existsUnique_lift_quotient_odd {p k s z : ℕ} {a b : ℤ}
    (hp : p.Prime) (hp_odd : Odd p) (ha : ¬ (p : ℤ) ∣ a)
    (hz : a ^ z ≡ b [ZMOD (p : ℤ)])
    (hs_pos : 0 < s) (hd_dvd : orderOf (a : ZMod p) ∣ s) (hps : ¬ p ∣ s)
    (hsolv : a ^ (z % s) ≡ b [ZMOD (p : ℤ) ^
      (valuationLoop p k (((a % (p : ℤ) ^ k) ^ s % (p : ℤ) ^ k) - 1) 0).2]) :
    ∃! y : ℕ,
      y < p ^ (k - (valuationLoop p k (((a % (p : ℤ) ^ k) ^ s % (p : ℤ) ^ k) - 1) 0).2) ∧
        a ^ (s * y + z % s) ≡ b [ZMOD (p : ℤ) ^ k] := by
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    exact Nat.not_even_iff_odd.mpr hp_odd even_two
  set m : ℤ := (p : ℤ) ^ k
  set e0 : ℤ := ((a % m) ^ s) % m
  set r : ℕ := (valuationLoop p k (e0 - 1) 0).2
  have hspec := discreteLogLiftCore_spec false k hp ha hz hs_pos hd_dvd hps
    (fun h ↦ absurd h hp_ne2)
  have hnot_none : discreteLogLiftCore false s a z b p k ≠ none := by
    rw [discreteLogLiftCore_def]
    dsimp only
    have he0_eq : (if p = 2 then (a % m) ^ 2 % m else (a % m) ^ s % m) = e0 := ite_eq_right hp_ne2
    rw [he0_eq]
    have hr_le : r ≤ k := valuationLoop_r_le p k (e0 - 1) (Nat.zero_le k)
    have hdiv0 : (b % m - (a % m) ^ (z % s) % m) % (p : ℤ) ^ r = 0 := by
      refine Int.emod_eq_zero_of_dvd ?_
      have hb_r : b % m ≡ b [ZMOD (p : ℤ) ^ r] :=
        (Int.mod_modEq b m).of_dvd (pow_dvd_pow (p : ℤ) hr_le)
      have hc_r : (a % m) ^ (z % s) % m ≡ a ^ (z % s) [ZMOD (p : ℤ) ^ r] :=
        ((Int.mod_modEq _ m).trans ((Int.mod_modEq a m).pow (z % s))).of_dvd
          (pow_dvd_pow (p : ℤ) hr_le)
      exact ((hc_r.trans hsolv).trans hb_r.symm).dvd
    rw [ite_eq_right (by push Not; exact hdiv0)]
    simp
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hnot_none
  obtain ⟨hsound, y0, rfl, hy0_lt⟩ := hspec.2.2 x hx
  have hy0_bound : y0 < p ^ (k - r) := by
    dsimp only at hy0_lt
    rwa [ite_eq_right hp_ne2, ite_eq_right hp_ne2, one_mul] at hy0_lt
  refine ⟨y0, ⟨hy0_bound, hsound⟩, ?_⟩
  rintro y ⟨hy_lt, hy_mod⟩
  have hr_le : r ≤ k := valuationLoop_r_le p k (e0 - 1) (Nat.zero_le k)
  rcases eq_or_lt_of_le hr_le with hrk | hr_lt
  · rw [hrk, Nat.sub_self, pow_zero] at hy_lt hy0_bound
    omega
  · have hval_e0 : emultiplicity (p : ℤ) (e0 - 1) = (r : ℕ∞) := by
      have hmin := valuationLoop_r_eq_min_emultiplicity hp k (e0 - 1)
      change (r : ℕ∞) = min (emultiplicity (p : ℤ) (e0 - 1)) (k : ℕ∞) at hmin
      by_contra hne
      have hlt_min : (r : ℕ∞) < (k : ℕ∞) := Nat.cast_lt.mpr hr_lt
      rcases le_total (emultiplicity (p : ℤ) (e0 - 1)) (k : ℕ∞) with hle | hge
      · rw [min_eq_left hle] at hmin
        exact hne hmin.symm
      · rw [min_eq_right hge] at hmin
        exact hlt_min.ne hmin
    have hval_as : emultiplicity (p : ℤ) (a ^ s - 1) = (r : ℕ∞) := by
      obtain ⟨hdvd_e0, hndvd_e0⟩ := emultiplicity_eq_coe.mp hval_e0
      have he0_as : e0 ≡ a ^ s [ZMOD (p : ℤ) ^ k] :=
        (Int.mod_modEq _ m).trans ((Int.mod_modEq a m).pow s)
      have hdvd_as : (p : ℤ) ^ r ∣ a ^ s - 1 := by
        have hdiff : (p : ℤ) ^ r ∣ a ^ s - e0 :=
          (he0_as.of_dvd (pow_dvd_pow (p : ℤ) hr_le)).dvd
        simpa only [sub_add_sub_cancel] using dvd_add hdiff hdvd_e0
      have hndvd_as : ¬ (p : ℤ) ^ (r + 1) ∣ a ^ s - 1 := by
        intro hd
        have hdiff : (p : ℤ) ^ (r + 1) ∣ e0 - a ^ s :=
          (he0_as.of_dvd (pow_dvd_pow (p : ℤ) (Nat.succ_le_of_lt hr_lt))).symm.dvd
        exact hndvd_e0 (by simpa only [sub_add_sub_cancel] using dvd_add hdiff hd)
      exact emultiplicity_eq_coe.mpr ⟨hdvd_as, hndvd_as⟩
    have hval_ad : emultiplicity (p : ℤ) (a ^ orderOf (a : ZMod p) - 1) = (r : ℕ∞) := by
      rw [← emultiplicity_pow_sub_one_eq hp hd_dvd hps, hval_as]
    obtain ⟨hdvd_ad, hndvd_ad⟩ := emultiplicity_eq_coe.mp hval_ad
    have hr1 : 1 ≤ r := by
      have h1 : (p : ℤ) ^ 1 ∣ a ^ orderOf (a : ZMod p) - 1 := by
        rw [pow_one]
        exact ((orderOf_intCast_dvd_iff_modEq a).mp dvd_rfl).symm.dvd
      have hle : ((1 : ℕ) : ℕ∞) ≤ (r : ℕ∞) := by
        rw [← hval_ad]
        exact pow_dvd_iff_le_emultiplicity.mp h1
      exact Nat.cast_le.mp hle
    have hord_pk : orderOf (a : ZMod (p ^ k)) = orderOf (a : ZMod p) * p ^ (k - r) :=
      orderOf_intCast_odd_prime_pow_eq hp hp_odd ha hr1 hr_lt hdvd_ad hndvd_ad
    have hcop_apk : IsCoprime a ((p ^ k : ℕ) : ℤ) := by
      rw [Nat.cast_pow]
      exact (((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ha).pow_left).symm
    have hmod_ord : s * y + z % s ≡ s * y0 + z % s [MOD orderOf (a : ZMod (p ^ k))] :=
      (pow_modEq_pow_iff_modEq_orderOf (Nat.one_le_pow k p hp.pos) hcop_apk _ _).mp
        (by simpa only [Nat.cast_pow] using hy_mod.trans hsound.symm)
    have hmod_pk : s * y + z % s ≡ s * y0 + z % s [MOD p ^ (k - r)] := by
      rw [hord_pk] at hmod_ord
      exact hmod_ord.of_dvd (dvd_mul_left _ _)
    have hsy : s * y ≡ s * y0 [MOD p ^ (k - r)] := Nat.ModEq.add_right_cancel' (z % s) hmod_pk
    have hcop_sp : Nat.Coprime s (p ^ (k - r)) :=
      ((hp.coprime_iff_not_dvd.mpr hps).symm).pow_right (k - r)
    have hy_eq_mod : y ≡ y0 [MOD p ^ (k - r)] :=
      Nat.ModEq.cancel_left_of_coprime hcop_sp.symm hsy
    rw [Nat.ModEq, Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt hy0_bound] at hy_eq_mod
    exact hy_eq_mod

/-! ### Headline Theorem 4 and variants -/

private lemma sub_one_params {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    0 < p - 1 ∧ orderOf (a : ZMod p) ∣ p - 1 ∧ ¬ p ∣ p - 1 ∧ (p = 2 → p - 1 = 1) := by
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  refine ⟨hpos, orderOf_intCast_prime_dvd_sub_one hp ha, ?_, fun h ↦ by omega⟩
  intro hd
  exact absurd (Nat.le_of_dvd hpos hd) (by omega)

private lemma orderOf_params {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    0 < orderOf (a : ZMod p) ∧
      orderOf (a : ZMod p) ∣ orderOf (a : ZMod p) ∧
      ¬ p ∣ orderOf (a : ZMod p) ∧
      (p = 2 → orderOf (a : ZMod p) = 1) := by
  have hpos := orderOf_intCast_prime_pos hp ha
  have hle := orderOf_intCast_prime_le_sub_one hp ha
  refine ⟨hpos, dvd_rfl, ?_, fun hp2 ↦ by omega⟩
  intro hd
  exact absurd (Nat.le_of_dvd hpos hd) (by omega)

/-- Exact equivalence between the optimized (`discreteLogLiftOpt`) and basic (`discreteLogLift`)
lifting algorithms on all valid inputs. -/
theorem discreteLogLiftOpt_eq_discreteLogLift {p k z : ℕ} {a b : ℤ}
    (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) (hz : a ^ z ≡ b [ZMOD (p : ℤ)]) :
    discreteLogLiftOpt a z b p k = discreteLogLift a z b p k := by
  obtain ⟨h1, h2, h3, h4⟩ := sub_one_params hp ha
  rw [discreteLogLiftOpt_def, discreteLogLift_def]
  exact (discreteLogLiftCore_spec false k hp ha hz h1 h2 h3 h4).1

/-- Exact equivalence between the optimized (`discreteLogLiftOptOrder`) and basic
(`discreteLogLiftOrder`) order-parameterized lifting algorithms. -/
theorem discreteLogLiftOptOrder_eq_discreteLogLiftOrder {p k z : ℕ} {a b : ℤ}
    (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) (hz : a ^ z ≡ b [ZMOD (p : ℤ)]) :
    discreteLogLiftOptOrder a z b p k = discreteLogLiftOrder a z b p k := by
  obtain ⟨h1, h2, h3, h4⟩ := orderOf_params hp ha
  rw [discreteLogLiftOptOrder_def, discreteLogLiftOrder_def]
  exact (discreteLogLiftCore_spec false k hp ha hz h1 h2 h3 h4).1

/-- Correctness of `discreteLogLift`: if `p` is prime, `¬ (p : ℤ) ∣ a`, and
`a ^ z ≡ b [ZMOD (p : ℤ)]`, then `discreteLogLift a z b p k` returns `none` when no natural
discrete logarithm modulo `p ^ k` exists, and otherwise returns `some x` with
`a ^ x ≡ b [ZMOD (p : ℤ) ^ k]`. -/
theorem discreteLogLift_correct {p k z : ℕ} {a b : ℤ}
    (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) (hz : a ^ z ≡ b [ZMOD (p : ℤ)]) :
    (discreteLogLift a z b p k = none → ¬ ∃ x : ℕ, a ^ x ≡ b [ZMOD (p : ℤ) ^ k]) ∧
      ∀ x, discreteLogLift a z b p k = some x → a ^ x ≡ b [ZMOD (p : ℤ) ^ k] := by
  obtain ⟨h1, h2, h3, h4⟩ := sub_one_params hp ha
  have hspec := discreteLogLiftCore_spec false k hp ha hz h1 h2 h3 h4
  rw [discreteLogLift_def]
  exact ⟨hspec.2.1, fun x hx ↦ (hspec.2.2 x hx).1⟩

/-- Soundness of `discreteLogLift`: any `some x` returned by `discreteLogLift` solves
`a ^ x ≡ b [ZMOD (p : ℤ) ^ k]`. -/
theorem discreteLogLift_sound {p k z x : ℕ} {a b : ℤ}
    (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) (hz : a ^ z ≡ b [ZMOD (p : ℤ)])
    (hx : discreteLogLift a z b p k = some x) :
    a ^ x ≡ b [ZMOD (p : ℤ) ^ k] :=
  (discreteLogLift_correct hp ha hz).2 x hx

/-- Exact characterization of when `discreteLogLift` returns `none`. -/
theorem discreteLogLift_eq_none_iff {p k z : ℕ} {a b : ℤ}
    (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) (hz : a ^ z ≡ b [ZMOD (p : ℤ)]) :
    discreteLogLift a z b p k = none ↔ ¬ ∃ x : ℕ, a ^ x ≡ b [ZMOD (p : ℤ) ^ k] := by
  have hcorr := discreteLogLift_correct (k := k) hp ha hz
  constructor
  · exact hcorr.1
  · intro hns
    cases hres : discreteLogLift a z b p k with
    | none => rfl
    | some x => exact absurd ⟨x, hcorr.2 x hres⟩ hns

/-- Exact characterization of when `discreteLogLift` succeeds (`isSome`). -/
theorem discreteLogLift_isSome_iff {p k z : ℕ} {a b : ℤ}
    (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) (hz : a ^ z ≡ b [ZMOD (p : ℤ)]) :
    (discreteLogLift a z b p k).isSome ↔ ∃ x : ℕ, a ^ x ≡ b [ZMOD (p : ℤ) ^ k] := by
  rw [Option.isSome_iff_ne_none, ne_eq, discreteLogLift_eq_none_iff hp ha hz, not_not]

/-- Correctness of the optimized lifting algorithm `discreteLogLiftOpt`. -/
theorem discreteLogLiftOpt_correct {p k z : ℕ} {a b : ℤ}
    (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) (hz : a ^ z ≡ b [ZMOD (p : ℤ)]) :
    (discreteLogLiftOpt a z b p k = none → ¬ ∃ x : ℕ, a ^ x ≡ b [ZMOD (p : ℤ) ^ k]) ∧
      ∀ x, discreteLogLiftOpt a z b p k = some x → a ^ x ≡ b [ZMOD (p : ℤ) ^ k] := by
  rw [discreteLogLiftOpt_eq_discreteLogLift hp ha hz]
  exact discreteLogLift_correct hp ha hz

/-- Correctness of the order-parameterized basic lifting algorithm `discreteLogLiftOrder`. -/
theorem discreteLogLiftOrder_correct {p k z : ℕ} {a b : ℤ}
    (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) (hz : a ^ z ≡ b [ZMOD (p : ℤ)]) :
    (discreteLogLiftOrder a z b p k = none → ¬ ∃ x : ℕ, a ^ x ≡ b [ZMOD (p : ℤ) ^ k]) ∧
      ∀ x, discreteLogLiftOrder a z b p k = some x → a ^ x ≡ b [ZMOD (p : ℤ) ^ k] := by
  obtain ⟨h1, h2, h3, h4⟩ := orderOf_params hp ha
  have hspec := discreteLogLiftCore_spec false k hp ha hz h1 h2 h3 h4
  rw [discreteLogLiftOrder_def]
  exact ⟨hspec.2.1, fun x hx ↦ (hspec.2.2 x hx).1⟩

/-- Correctness of the order-parameterized optimized lifting algorithm
`discreteLogLiftOptOrder`. -/
theorem discreteLogLiftOptOrder_correct {p k z : ℕ} {a b : ℤ}
    (hp : p.Prime) (ha : ¬ (p : ℤ) ∣ a) (hz : a ^ z ≡ b [ZMOD (p : ℤ)]) :
    (discreteLogLiftOptOrder a z b p k = none → ¬ ∃ x : ℕ, a ^ x ≡ b [ZMOD (p : ℤ) ^ k]) ∧
      ∀ x, discreteLogLiftOptOrder a z b p k = some x → a ^ x ≡ b [ZMOD (p : ℤ) ^ k] := by
  rw [discreteLogLiftOptOrder_eq_discreteLogLiftOrder hp ha hz]
  exact discreteLogLiftOrder_correct hp ha hz

/-! ### Concrete intended-domain witnesses -/

/-- Joint intended-domain non-vacuity and concrete evaluation witnesses for `discreteLogLift` and
`discreteLogLiftOpt`, covering:
1. odd prime `p = 3`, `k = 2`, primitive root `a = 2`, `z = 1`, `b = 5` (`some 5`);
2. `p = 2`, `k = 4`, `a = 3`, `z = 0`, `b = 11` (`some 3`);
3. `p = 2`, `k = 4`, `a = 3`, `z = 0`, `b = 5` (`none`, since `3 ^ x ≡ 1` or `3 [ZMOD 8]`);
4. odd prime `p = 3`, `k = 2`, `a = 10`, `z = 0`, `b = 4` (`none`, since `10 ≡ 1 [ZMOD 9]`). -/
theorem discreteLogLift_examples :
    discreteLogLift 2 1 5 3 2 = some 5 ∧
      discreteLogLiftOpt 2 1 5 3 2 = some 5 ∧
      discreteLogLift 3 0 11 2 4 = some 3 ∧
      discreteLogLiftOpt 3 0 11 2 4 = some 3 ∧
      discreteLogLift 3 0 5 2 4 = none ∧
      discreteLogLift 10 0 4 3 2 = none := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have h2_nd : ¬ (3 : ℤ) ∣ 2 := by norm_num
  have h2_z : (2 : ℤ) ^ 1 ≡ 5 [ZMOD (3 : ℤ)] := by norm_num [Int.ModEq]
  have h3_nd : ¬ (2 : ℤ) ∣ 3 := by norm_num
  have h3_11 : (3 : ℤ) ^ 0 ≡ 11 [ZMOD (2 : ℤ)] := by norm_num [Int.ModEq]
  have h3_5 : (3 : ℤ) ^ 0 ≡ 5 [ZMOD (2 : ℤ)] := by norm_num [Int.ModEq]
  have h10_nd : ¬ (3 : ℤ) ∣ 10 := by norm_num
  have h10_4 : (10 : ℤ) ^ 0 ≡ 4 [ZMOD (3 : ℤ)] := by norm_num [Int.ModEq]
  have hex1 : discreteLogLift 2 1 5 3 2 = some 5 := by
    have hval1 : valuationLoop 3 2 3 0 = (1, 1) := by
      rw [valuationLoop_step 3 2 (by norm_num) (by omega)]
      exact valuationLoop_of_not_dvd 3 2 1 (by norm_num)
    rw [discreteLogLift_def, discreteLogLiftCore_def]
    norm_num [hval1]
    rw [liftLoop_step 3 2 9 5 2 2 4 3 0 1 1 (by norm_num) (by omega)]
    norm_num [liftDigit_def, liftStepPair_def]
    rw [liftLoop_stop 3 2 9 5 2 5 1 9 2 2 3 (by omega)]
  have hex2 : discreteLogLift 3 0 11 2 4 = some 3 := by
    have hval2 : valuationLoop 2 4 8 0 = (1, 3) := by
      rw [valuationLoop_step 2 4 (by norm_num) (by omega)]
      norm_num
      rw [valuationLoop_step 2 4 (by norm_num) (by omega)]
      norm_num
      rw [valuationLoop_step 2 4 (by norm_num) (by omega)]
      norm_num
      exact valuationLoop_of_not_dvd 2 4 3 (by norm_num)
    rw [discreteLogLift_def, discreteLogLiftCore_def]
    norm_num [hval2]
    rw [liftLoop_step 2 4 16 11 1 3 9 8 1 3 2 (by norm_num) (by omega)]
    norm_num [liftDigit_def, liftStepPair_def]
    rw [liftLoop_stop 2 4 16 11 1 11 1 16 3 4 4 (by omega)]
  have hex3 : discreteLogLift 3 0 5 2 4 = none := by
    rw [discreteLogLift_eq_none_iff hp2 h3_nd h3_5]
    rintro ⟨x, hx⟩
    have hx8 : (3 : ℤ) ^ x ≡ 5 [ZMOD 8] := hx.of_dvd ⟨2, by ring⟩
    have hsq : (3 : ℤ) ^ 2 ≡ 1 [ZMOD 8] := by norm_num [Int.ModEq]
    have hsplit : (3 : ℤ) ^ x = ((3 : ℤ) ^ 2) ^ (x / 2) * (3 : ℤ) ^ (x % 2) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod x 2]
    have hred : (3 : ℤ) ^ x ≡ (3 : ℤ) ^ (x % 2) [ZMOD 8] := by
      rw [hsplit]
      simpa only [one_pow, one_mul] using (hsq.pow (x / 2)).mul_right _
    have hrem := hred.symm.trans hx8
    rcases Nat.mod_two_eq_zero_or_one x with hm | hm <;>
      · rw [hm] at hrem
        norm_num [Int.ModEq] at hrem
  have hex4 : discreteLogLift 10 0 4 3 2 = none := by
    rw [discreteLogLift_eq_none_iff hp3 h10_nd h10_4]
    rintro ⟨x, hx⟩
    have h1 : (10 : ℤ) ^ x ≡ 1 [ZMOD 9] := by
      have h10 : (10 : ℤ) ≡ 1 [ZMOD 9] := by norm_num [Int.ModEq]
      simpa only [one_pow] using h10.pow x
    have h14 := h1.symm.trans hx
    norm_num [Int.ModEq] at h14
  refine ⟨hex1, ?_, hex2, ?_, hex3, hex4⟩
  · rw [discreteLogLiftOpt_eq_discreteLogLift hp3 h2_nd h2_z, hex1]
  · rw [discreteLogLiftOpt_eq_discreteLogLift hp2 h3_nd h3_11, hex2]

end Papers.arxiv_2505_07434

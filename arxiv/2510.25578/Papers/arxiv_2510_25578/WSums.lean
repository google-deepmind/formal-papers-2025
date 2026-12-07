module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Bose, Abhay Kumar Singh,
   "Weight distributions of two classes of linear codes with few weights derived from Weil
   sums", arXiv:2510.25578 (v2), https://arxiv.org/abs/2510.25578. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25578.Partitions

import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2510_25578.RootTrace
import Papers.arxiv_2510_25578.WeilSumIdentities

/-!
# Evaluation of the Character Sum `w(u, b)` (Lemma `Le5`)

This module formalizes Lemma `Le5(a)–(d)` from `main.tex`
(Section 2.1), evaluating
$$w(u, b) = \sum_{z \in \mathbb{F}_p^*} \zeta_p^{-u z} S_{2\ell^k}(z, b)$$
across all cases $(u = 0, b = 0)$, $(u = 0, b \neq 0)$, $(u \neq 0, b = 0)$, and
$(u \neq 0, b \neq 0)$, in both denominator-free (`expN` / `sParam`) and rational / $\sqrt{q}$
division forms (`*_div`):

* `wSum_zero_zero`, `wSum_zero_zero_div`: `Le5(a)` for $u = b = 0$.
* `wSum_zero_ne_zero`, `wSum_zero_ne_zero_div`: `Le5(b)` for $u = 0, b \in \mathbb{F}_q^*$.
* `wSum_ne_zero_zero`, `wSum_ne_zero_zero_div`: `Le5(c)` for $u \in \mathbb{F}_p^*, b = 0$.
* `wSum_ne_zero_ne_zero`, `wSum_ne_zero_ne_zero_of_even_sParam`,
  `wSum_ne_zero_ne_zero_div`, `wSum_ne_zero_ne_zero_div_of_even_sParam`: `Le5(d)` for
  $u \in \mathbb{F}_p^*, b \in \mathbb{F}_q^*$, repaired with $u' = (-1)^s u$ together with
  verbatim companions when $s = (p^{e/2} + 1)/(2\ell^k)$ is even.

## Source correspondence

* `main.tex`:
  * Section 2.1: Lemma 6 (`wSum_zero_zero`, `wSum_zero_ne_zero`,
    `wSum_ne_zero_zero`, `wSum_ne_zero_ne_zero`, and their `*_div` / `*_of_even_sParam` forms).

## Formalization notes

* In `Le5(d)` for $u \neq 0$ and $b \neq 0$, the conditions on $u$ depend on $u' = (-1)^s u$
  where $s = (p^{e/2} + 1)/(2\ell^k)$, swapping `(i) ↔ (ii)`, `(iii) ↔ (iv)`, and `(v) ↔ (vi)`
  whenever $s$ is odd.
-/

public section

namespace Papers.arxiv_2510_25578

open Finset

/-! ### Lemma `Le5`: Evaluation of `w(u, b)` -/

section LemmaLe5

private lemma pow_pred_eq_mul {ℓ k : ℕ} (hk : 0 < k) : ℓ ^ k = ℓ * ℓ ^ (k - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel hk]

private lemma sum_erase_zero_zmod_stdAddChar_mul {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    (∑ z ∈ Finset.univ.erase (0 : ZMod p), ZMod.stdAddChar (c * z)) =
      if c = 0 then ((p - 1 : ℕ) : ℂ) else -1 := by
  split_ifs with hc
  · subst hc
    simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · simp_rw [mul_comm c]
    exact AddChar.sum_mulShift_erase_zero_of_ne_zero (ZMod.isPrimitive_stdAddChar p) hc

private lemma pow_cast_zmod_ne_zero {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ)
    (m : ℕ) : ((ℓ ^ m : ℕ) : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp (hp.dvd_of_dvd_pow h))

private lemma eTot_cast_zmod_eq_zero_iff {p ℓ k : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hpℓ : p ≠ ℓ) (hk : 0 < k) :
    (eTot ℓ k : ZMod p) = 0 ↔ ℓ % p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [eTot_eq hℓ hk, Nat.cast_mul, mul_eq_zero]
  have ht2 : ((ℓ ^ (k - 1) : ℕ) : ZMod p) ≠ 0 := pow_cast_zmod_ne_zero hp hℓ hpℓ (k - 1)
  simp only [ht2, or_false]
  rw [Nat.cast_sub hℓ.one_lt.le, Nat.cast_one, sub_eq_zero, ← Nat.cast_one (R := ZMod p),
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp.one_lt]

private lemma eTot_cast_zmod_add_pow_ne_zero {p ℓ k : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hpℓ : p ≠ ℓ) (hk : 0 < k) :
    (eTot ℓ k : ZMod p) + ((ℓ ^ (k - 1) : ℕ) : ZMod p) ≠ 0 := by
  have hsum : eTot ℓ k + ℓ ^ (k - 1) = ℓ ^ k := by
    rw [eTot_eq hℓ hk, Nat.sub_mul, one_mul, ← pow_pred_eq_mul hk]
    have hle : ℓ ^ (k - 1) ≤ ℓ ^ k := by
      rw [pow_pred_eq_mul hk]; exact Nat.le_mul_of_pos_left _ hℓ.pos
    omega
  rw [← Nat.cast_add, hsum]
  exact pow_cast_zmod_ne_zero hp hℓ hpℓ k

private noncomputable def xiTraceSum (p ℓ k : ℕ) [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [Algebra (ZMod p) Fq] (α : Fqˣ) (u : ZMod p) : ℂ :=
  ∑ z ∈ Finset.univ.erase (0 : ZMod p),
    ZMod.stdAddChar (-u * z) * xiSum p ℓ k α (algebraMap (ZMod p) Fq z)

private lemma xiTraceSum_eq {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [CharP Fq p] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) (u : ZMod p) :
    xiTraceSum p ℓ k α u =
      (if (eTot ℓ k : ZMod p) - u = 0 then ((p - 1 : ℕ) : ℂ) else -1) +
        (if -(eTot ℓ k : ZMod p) - u = 0 then ((p - 1 : ℕ) : ℂ) else -1) +
        ((ℓ - 1 : ℕ) : ℂ) *
          ((if ((ℓ ^ (k - 1) : ℕ) : ZMod p) - u = 0 then ((p - 1 : ℕ) : ℂ) else -1) +
            (if -((ℓ ^ (k - 1) : ℕ) : ZMod p) - u = 0 then ((p - 1 : ℕ) : ℂ) else -1)) +
        ((2 * ℓ ^ k - 2 * ℓ : ℕ) : ℂ) *
          (if -u = 0 then ((p - 1 : ℕ) : ℂ) else -1) := by
  have ht1 : (((ℓ ^ (k - 1) * (ℓ - 1) : ℕ) : ZMod p)) = (eTot ℓ k : ZMod p) := by
    rw [eTot_eq hℓ hk, mul_comm]
  rw [xiTraceSum]
  have hterm : ∀ z ∈ Finset.univ.erase (0 : ZMod p),
      ZMod.stdAddChar (-u * z) * xiSum p ℓ k α (algebraMap (ZMod p) Fq z) =
        ZMod.stdAddChar (((eTot ℓ k : ZMod p) - u) * z) +
          ZMod.stdAddChar ((-(eTot ℓ k : ZMod p) - u) * z) +
          ((ℓ - 1 : ℕ) : ℂ) *
            (ZMod.stdAddChar ((((ℓ ^ (k - 1) : ℕ) : ZMod p) - u) * z) +
              ZMod.stdAddChar ((-((ℓ ^ (k - 1) : ℕ) : ZMod p) - u) * z)) +
          ((2 * ℓ ^ k - 2 * ℓ : ℕ) : ℂ) * ZMod.stdAddChar (-u * z) := by
    intro z _
    rw [xiSum_algebraMap hp2 hℓ hℓ2 hpℓ hk hord hcard hα z, ht1]
    have hmul : ∀ c : ZMod p,
        ZMod.stdAddChar (-u * z) * ZMod.stdAddChar (c * z) = ZMod.stdAddChar ((c - u) * z) := by
      intro c
      rw [← AddChar.map_add_eq_mul]
      congr 1; ring
    simp only [mul_add, mul_left_comm (ZMod.stdAddChar (-u * z)) ((ℓ - 1 : ℕ) : ℂ),
      mul_comm (ZMod.stdAddChar (-u * z)) ((2 * ℓ ^ k - 2 * ℓ : ℕ) : ℂ), hmul]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_erase_zero_zmod_stdAddChar_mul]

private lemma xiTraceSum_zero {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [CharP Fq p] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) :
    xiTraceSum p ℓ k α 0 =
      if ℓ % p = 1 then
        (2 : ℂ) * (((p : ℂ) - 1) * (ℓ : ℂ) ^ k - (p : ℂ) * (ℓ : ℂ) + (p : ℂ))
      else
        (2 : ℂ) * (ℓ : ℂ) * (((p : ℂ) - 1) * (ℓ : ℂ) ^ (k - 1) - (p : ℂ)) := by
  have hp : p.Prime := Fact.out
  rw [xiTraceSum_eq hp2 hℓ hℓ2 hpℓ hk hord hcard hα 0]
  have ht2 : ((ℓ ^ (k - 1) : ℕ) : ZMod p) ≠ 0 := pow_cast_zmod_ne_zero hp hℓ hpℓ (k - 1)
  have ht2n : -((ℓ ^ (k - 1) : ℕ) : ZMod p) ≠ 0 := neg_ne_zero.mpr ht2
  have ht1_iff := eTot_cast_zmod_eq_zero_iff hp hℓ hpℓ hk
  simp only [sub_zero, neg_zero, ht2, ht2n, ↓reduceIte]
  have hℓpow : ℓ ≤ ℓ ^ k := by
    calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ k := Nat.pow_le_pow_right hℓ.pos hk
  have hc_p : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hc_ℓ : ((ℓ - 1 : ℕ) : ℂ) = (ℓ : ℂ) - 1 := by rw [Nat.cast_sub hℓ.one_lt.le, Nat.cast_one]
  have hc_diff : ((2 * ℓ ^ k - 2 * ℓ : ℕ) : ℂ) = 2 * (ℓ : ℂ) ^ k - 2 * (ℓ : ℂ) := by
    rw [Nat.cast_sub (by omega : 2 * ℓ ≤ 2 * ℓ ^ k)]; push_cast; ring
  have hc_pow : (ℓ : ℂ) ^ k = (ℓ : ℂ) * (ℓ : ℂ) ^ (k - 1) := by exact_mod_cast pow_pred_eq_mul hk
  by_cases hmod : ℓ % p = 1
  · have ht1 : (eTot ℓ k : ZMod p) = 0 := ht1_iff.mpr hmod
    have ht1n : -(eTot ℓ k : ZMod p) = 0 := by rw [ht1, neg_zero]
    rw [ite_eq_left hmod, ite_eq_left ht1, ite_eq_left ht1n, hc_p, hc_ℓ, hc_diff]
    ring
  · have ht1 : (eTot ℓ k : ZMod p) ≠ 0 := mt ht1_iff.mp hmod
    have ht1n : -(eTot ℓ k : ZMod p) ≠ 0 := neg_ne_zero.mpr ht1
    rw [ite_eq_right hmod, ite_eq_right ht1, ite_eq_right ht1n, hc_p, hc_ℓ, hc_diff, hc_pow]
    ring

private lemma zmod_two_ne_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')

private lemma sum_pair_zmod_sub_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u : ZMod p} (hu : u ≠ 0)
    (t : ZMod p) :
    (if t - u = 0 then ((p - 1 : ℕ) : ℂ) else -1) +
        (if -t - u = 0 then ((p - 1 : ℕ) : ℂ) else -1) =
      if u ^ 2 = t ^ 2 then (p : ℂ) - 2 else -2 := by
  have hp : p.Prime := Fact.out
  have hc_p : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hsq_iff : u ^ 2 = t ^ 2 ↔ u = t ∨ u = -t := sq_eq_sq_iff_eq_or_eq_neg
  have h1_iff : t - u = 0 ↔ u = t := by rw [sub_eq_zero, eq_comm]
  have h2_iff : -t - u = 0 ↔ u = -t := by rw [sub_eq_zero, eq_comm]
  have hdisj : ¬ (u = t ∧ u = -t) := by
    rintro ⟨h1, h2⟩
    have h2u : (2 : ZMod p) * u = 0 := by linear_combination h1 + h2
    exact (mul_eq_zero.mp h2u).elim (zmod_two_ne_zero hp hp2) hu
  by_cases hus : u ^ 2 = t ^ 2
  · rw [ite_eq_left hus]
    rcases hsq_iff.mp hus with rfl | rfl
    · have hne : -u - u ≠ 0 := fun h ↦ hdisj ⟨rfl, h2_iff.mp h⟩
      rw [ite_eq_left (sub_self u), ite_eq_right hne, hc_p]
      ring
    · have hne : t - -t ≠ 0 := fun h ↦ hdisj ⟨h1_iff.mp h, rfl⟩
      rw [ite_eq_right hne, ite_eq_left (sub_self (-t)), hc_p]
      ring
  · rw [ite_eq_right hus]
    have hne1 : t - u ≠ 0 := fun h ↦ hus (hsq_iff.mpr (Or.inl (h1_iff.mp h)))
    have hne2 : -t - u ≠ 0 := fun h ↦ hus (hsq_iff.mpr (Or.inr (h2_iff.mp h)))
    rw [ite_eq_right hne1, ite_eq_right hne2]
    ring

private lemma xiTraceSum_ne_zero {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [CharP Fq p] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) {u : ZMod p} (hu : u ≠ 0) :
    xiTraceSum p ℓ k α u =
      if u ^ 2 = (eTot ℓ k : ZMod p) ^ 2 ∧
          u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        -2 * (ℓ : ℂ) ^ k + (p : ℂ)
      else if u ^ 2 = (eTot ℓ k : ZMod p) ^ 2 ∧
          u ^ 2 = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        (ℓ : ℂ) * (-2 * (ℓ : ℂ) ^ (k - 1) + (p : ℂ))
      else if u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 ∧
          u ^ 2 = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        -2 * (ℓ : ℂ) ^ k + (ℓ : ℂ) * (p : ℂ) - (p : ℂ)
      else
        -2 * (ℓ : ℂ) ^ k := by
  rw [xiTraceSum_eq hp2 hℓ hℓ2 hpℓ hk hord hcard hα u,
    sum_pair_zmod_sub_eq hp2 hu (eTot ℓ k : ZMod p),
    sum_pair_zmod_sub_eq hp2 hu ((ℓ ^ (k - 1) : ℕ) : ZMod p),
    ite_eq_right (neg_ne_zero.mpr hu)]
  have hc_ℓ : ((ℓ - 1 : ℕ) : ℂ) = (ℓ : ℂ) - 1 := by rw [Nat.cast_sub hℓ.one_lt.le, Nat.cast_one]
  have hc_diff : ((2 * ℓ ^ k - 2 * ℓ : ℕ) : ℂ) = 2 * (ℓ : ℂ) ^ k - 2 * (ℓ : ℂ) := by
    have hℓpow : ℓ ≤ ℓ ^ k := by
      calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
        _ ≤ ℓ ^ k := Nat.pow_le_pow_right hℓ.pos hk
    rw [Nat.cast_sub (by omega : 2 * ℓ ≤ 2 * ℓ ^ k)]; push_cast; ring
  have hc_pow : (ℓ : ℂ) ^ k = (ℓ : ℂ) * (ℓ : ℂ) ^ (k - 1) := by exact_mod_cast pow_pred_eq_mul hk
  rw [hc_ℓ, hc_diff]
  by_cases h1 : u ^ 2 = (eTot ℓ k : ZMod p) ^ 2
  · by_cases h2 : u ^ 2 = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right (fun h ↦ h.2 h2),
        ite_eq_left (And.intro h1 h2), hc_pow]
      ring
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (And.intro h1 h2)]
      ring
  · by_cases h2 : u ^ 2 = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (not_and_of_not_left _ h1),
        ite_eq_right (not_and_of_not_left _ h1), ite_eq_left (And.intro h1 h2)]
      ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_and_of_not_left _ h1),
        ite_eq_right (not_and_of_not_left _ h1), ite_eq_right (not_and_of_not_right _ h2)]
      ring

private lemma sq_eq_eTot_and_pow_iff {p ℓ k : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ)
    (hk : 0 < k) (u : ZMod p) :
    (u ^ 2 = (eTot ℓ k : ZMod p) ^ 2 ∧ u ^ 2 = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2) ↔
      (u = (eTot ℓ k : ZMod p) ∧ (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
        (u = -(eTot ℓ k : ZMod p) ∧
          -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p)) := by
  have hp : p.Prime := Fact.out
  have hne : (eTot ℓ k : ZMod p) ≠ -((ℓ ^ (k - 1) : ℕ) : ZMod p) := by
    intro h
    apply eTot_cast_zmod_add_pow_ne_zero hp hℓ hpℓ hk
    rw [h, neg_add_cancel]
  constructor
  · rintro ⟨h1, h2⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with hu1 | hu1 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with hu2 | hu2
    · exact Or.inl ⟨hu1, hu1.symm.trans hu2⟩
    · exact False.elim (hne (hu1.symm.trans hu2))
    · exact False.elim (hne (by linear_combination -(hu1.symm.trans hu2)))
    · exact Or.inr ⟨hu1, hu1.symm.trans hu2⟩
  · rintro (⟨rfl, he⟩ | ⟨rfl, he⟩)
    · exact ⟨rfl, by rw [he]⟩
    · refine ⟨by ring, ?_⟩
      have he' : (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p) := by linear_combination -he
      rw [he']; ring

private lemma wSum_zero_eq_expN_mul_xiTraceSum {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) (u : ZMod p) :
    wSum p ℓ k (Fq := Fq) u 0 = (expN p ℓ k : ℂ) * xiTraceSum p ℓ k α u := by
  rw [wSum_def, xiTraceSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [weilSum_zero_right hp2 hℓ hℓ2 hpℓ hk hord hcard _ hα]
  ring

private lemma wSum_ne_zero_eq_xiTraceSum {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) (u : ZMod p) {b : Fq} (hb : b ≠ 0) :
    wSum p ℓ k u b =
      (p : ℂ) ^ eHalf ℓ k *
          (if (-1 : ZMod p) ^ sParam p ℓ k *
              Algebra.trace (ZMod p) Fq ((xiElem p ℓ k α : Fq) ^ negIndMod ℓ k α b) = u
          then ((p - 1 : ℕ) : ℂ) else -1) -
        (sParam p ℓ k : ℂ) * xiTraceSum p ℓ k α u := by
  have hp : p.Prime := Fact.out
  set s := sParam p ℓ k
  set ib := negIndMod ℓ k α b
  set Tb := Algebra.trace (ZMod p) Fq ((xiElem p ℓ k α : Fq) ^ ib)
  have hinv : b⁻¹ ^ expN p ℓ k = (xiElem p ℓ k α : Fq) ^ ib :=
    inv_pow_expN_eq_xiElem_pow_negIndMod hp hp2 hℓ hℓ2 hpℓ hk hord hcard hα hb
  have hterm : ∀ z ∈ Finset.univ.erase (0 : ZMod p),
      ZMod.stdAddChar (-u * z) * weilSum p ℓ k (algebraMap (ZMod p) Fq z) b =
        (p : ℂ) ^ eHalf ℓ k * ZMod.stdAddChar (((-1 : ZMod p) ^ s * Tb - u) * z) -
          (s : ℂ) * (ZMod.stdAddChar (-u * z) * xiSum p ℓ k α (algebraMap (ZMod p) Fq z)) := by
    intro z _
    rw [weilSum_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα _ hb, hinv]
    have hcz : (-1 : Fq) ^ s * (algebraMap (ZMod p) Fq z * (xiElem p ℓ k α : Fq) ^ ib) =
        algebraMap (ZMod p) Fq ((-1 : ZMod p) ^ s * z) * (xiElem p ℓ k α : Fq) ^ ib := by
      rw [map_mul, map_pow, map_neg, map_one, mul_assoc]
    have hxi : xiSum p ℓ k α
        ((-1 : Fq) ^ s * (algebraMap (ZMod p) Fq z * (xiElem p ℓ k α : Fq) ^ ib)) =
        xiSum p ℓ k α (algebraMap (ZMod p) Fq z) := by
      rw [← mul_assoc, xiSum_mul_xiElem_pow hp2 hℓ hℓ2 hpℓ hk hord hcard _ ib,
        xiSum_neg_one_pow_mul hp2 hℓ hℓ2 hpℓ hk hord hcard hα s]
    have hchi : AddChar.FiniteField.stdAddChar Fq
        ((-1 : Fq) ^ s * (algebraMap (ZMod p) Fq z * (xiElem p ℓ k α : Fq) ^ ib)) =
        ZMod.stdAddChar (((-1 : ZMod p) ^ s * Tb) * z) := by
      rw [hcz, stdAddChar_eq_zmod_trace, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
      congr 1
      change ((-1 : ZMod p) ^ s * z) * Tb = ((-1 : ZMod p) ^ s * Tb) * z
      ring
    rw [hxi, hchi, mul_sub, mul_left_comm (ZMod.stdAddChar (-u * z)) ((p : ℂ) ^ eHalf ℓ k),
      ← AddChar.map_add_eq_mul, mul_left_comm (ZMod.stdAddChar (-u * z)) (s : ℂ)]
    congr 2; congr 1; ring
  rw [wSum_def, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_erase_zero_zmod_stdAddChar_mul, ← xiTraceSum]
  simp only [sub_eq_zero]

private lemma zmod_neg_one_pow_mul_sq {p : ℕ} (s : ℕ) (u : ZMod p) :
    ((-1 : ZMod p) ^ s * u) ^ 2 = u ^ 2 := by
  rw [mul_pow, ← pow_mul, mul_comm s 2, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma sParam_half_bridge {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    (p : ℂ) ^ eHalf ℓ k = 2 * (ℓ : ℂ) ^ k * (sParam p ℓ k : ℂ) - 1 := by
  have hmul : (2 : ℂ) * (ℓ : ℂ) ^ k * (sParam p ℓ k : ℂ) = (p : ℂ) ^ eHalf ℓ k + 1 := by
    exact_mod_cast two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord
  linear_combination -hmul

private lemma tb_eq_iff_cases {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [CharP Fq p] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) (b : Fq) {v : ZMod p} (hv : v ≠ 0) :
    Algebra.trace (ZMod p) Fq ((xiElem p ℓ k α : Fq) ^ negIndMod ℓ k α b) = v ↔
      (negIndMod ℓ k α b = 0 ∧ v = (eTot ℓ k : ZMod p)) ∨
        (negIndMod ℓ k α b = ℓ ^ k ∧ v = -(eTot ℓ k : ZMod p)) ∨
        (negIndMod ℓ k α b ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k ∧
          v = -((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
        (negIndMod ℓ k α b ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k ∧
          v = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) := by
  rw [trace_xiElem_pow hp2 hℓ hℓ2 hpℓ hk hord hcard hα (negIndMod_mem_PSet hℓ α b)]
  have ht1 : (((ℓ - 1) * ℓ ^ (k - 1) : ℕ) : ZMod p) = (eTot ℓ k : ZMod p) := by
    rw [eTot_eq hℓ hk]
  by_cases h0 : negIndMod ℓ k α b = 0
  · have hlk : negIndMod ℓ k α b ≠ ℓ ^ k := by
      rw [h0]; exact (Nat.pow_pos (n := k) hℓ.pos).ne'.symm
    have hn3 : negIndMod ℓ k α b ∉ P1Part3 ℓ k ∪ P3Part3 ℓ k := by
      rw [P1Part3_union_P3Part3_iff hℓ hℓ2 hk]; simp [h0]
    have hn2 : negIndMod ℓ k α b ∉ P1Part2 ℓ k ∪ P3Part2 ℓ k := by
      rw [P1Part2_union_P3Part2_iff hℓ hℓ2 hk]; simp [h0]
    rw [ite_eq_left h0, ht1]
    simp only [eq_true h0, eq_false hlk, eq_false hn3, eq_false hn2,
      true_and, false_and, or_false, eq_comm]
  · by_cases hlk : negIndMod ℓ k α b = ℓ ^ k
    · have hn3 : negIndMod ℓ k α b ∉ P1Part3 ℓ k ∪ P3Part3 ℓ k := by
        rw [P1Part3_union_P3Part3_iff hℓ hℓ2 hk]; simp [hlk]
      have hn2 : negIndMod ℓ k α b ∉ P1Part2 ℓ k ∪ P3Part2 ℓ k := by
        rw [P1Part2_union_P3Part2_iff hℓ hℓ2 hk]; simp [hlk]
      rw [ite_eq_right h0, ite_eq_left hlk, ht1]
      simp only [eq_false h0, eq_true hlk, eq_false hn3, eq_false hn2,
        true_and, false_and, or_false, false_or, eq_comm]
    · by_cases h3 : negIndMod ℓ k α b ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k
      · have hn2 : negIndMod ℓ k α b ∉ P1Part2 ℓ k ∪ P3Part2 ℓ k :=
          Finset.disjoint_right.mp (disjoint_P23_P33 hℓ hℓ2 hk) h3
        rw [ite_eq_right h0, ite_eq_right hlk, ite_eq_left h3]
        simp only [eq_false h0, eq_false hlk, eq_true h3, eq_false hn2,
          true_and, false_and, or_false, false_or, eq_comm]
      · by_cases h2 : negIndMod ℓ k α b ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k
        · rw [ite_eq_right h0, ite_eq_right hlk, ite_eq_right h3, ite_eq_left h2]
          simp only [eq_false h0, eq_false hlk, eq_false h3, eq_true h2,
            true_and, false_and, false_or, eq_comm]
        · rw [ite_eq_right h0, ite_eq_right hlk, ite_eq_right h3, ite_eq_right h2]
          simp only [eq_false h0, eq_false hlk, eq_false h3, eq_false h2,
            false_and, or_false, iff_false]
          exact hv.symm

/-- Lemma `Le5(a)`, denominator-free `expN` form: evaluation of $w(0, 0)$. -/
theorem wSum_zero_zero {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) :
    wSum p ℓ k (Fq := Fq) 0 0 =
      if ℓ % p = 1 then
        (2 : ℂ) * (expN p ℓ k : ℂ) *
          (((p : ℂ) - 1) * (ℓ : ℂ) ^ k - (p : ℂ) * (ℓ : ℂ) + (p : ℂ))
      else
        (2 : ℂ) * (ℓ : ℂ) * (expN p ℓ k : ℂ) *
          (((p : ℂ) - 1) * (ℓ : ℂ) ^ (k - 1) - (p : ℂ)) := by
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have hα : Subgroup.zpowers α = ⊤ := eq_top_iff.mpr fun x _ ↦ hα_gen x
  rw [wSum_zero_eq_expN_mul_xiTraceSum hp2 hℓ hℓ2 hpℓ hk hord hcard hα 0,
    xiTraceSum_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα]
  split_ifs <;> ring

/-- Lemma `Le5(a)`, rational division form matching the paper verbatim. -/
theorem wSum_zero_zero_div {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) :
    wSum p ℓ k (Fq := Fq) 0 0 =
      if ℓ % p = 1 then
        (((p : ℂ) ^ eTot ℓ k - 1) / (ℓ : ℂ) ^ k) *
          (((p : ℂ) - 1) * (ℓ : ℂ) ^ k - (p : ℂ) * (ℓ : ℂ) + (p : ℂ))
      else
        (((p : ℂ) ^ eTot ℓ k - 1) / (ℓ : ℂ) ^ (k - 1)) *
          (((p : ℂ) - 1) * (ℓ : ℂ) ^ (k - 1) - (p : ℂ)) := by
  rw [wSum_zero_zero hp2 hℓ hℓ2 hpℓ hk hord hcard,
    two_mul_expN_eq_div Fact.out hp2 hℓ hℓ2 hpℓ hk hord,
    two_mul_ell_mul_expN_eq_div Fact.out hp2 hℓ hℓ2 hpℓ hk hord]

/-- Lemma `Le5(b)`, denominator-free `sParam` form: evaluation of $w(0, b)$ for
$b \in \mathbb{F}_q^*$. -/
theorem wSum_zero_ne_zero {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    {b : Fq} (hb : b ≠ 0) :
    wSum p ℓ k 0 b =
      if ℓ % p = 1 then
        if negIndMod ℓ k α b ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          (2 : ℂ) * (sParam p ℓ k : ℂ) *
              (-(p : ℂ) * (ℓ : ℂ) ^ k + (p : ℂ) * (ℓ : ℂ) - (p : ℂ)) + 1
        else
          (2 : ℂ) * (sParam p ℓ k : ℂ) * ((p : ℂ) * (ℓ : ℂ) - (p : ℂ)) - (p : ℂ) + 1
      else
        if negIndMod ℓ k α b ∈
            {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          (2 : ℂ) * (ℓ : ℂ) * (sParam p ℓ k : ℂ) *
              (-(p : ℂ) * (ℓ : ℂ) ^ (k - 1) + (p : ℂ)) + 1
        else
          (2 : ℂ) * (p : ℂ) * (ℓ : ℂ) * (sParam p ℓ k : ℂ) - (p : ℂ) + 1 := by
  have hp : p.Prime := Fact.out
  rw [wSum_ne_zero_eq_xiTraceSum hp2 hℓ hℓ2 hpℓ hk hord hcard hα 0 hb,
    xiTraceSum_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα]
  have hbridge := sParam_half_bridge hp hp2 hℓ hℓ2 hpℓ hk hord
  have hc_p : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hc_pow : (ℓ : ℂ) ^ k = (ℓ : ℂ) * (ℓ : ℂ) ^ (k - 1) := by exact_mod_cast pow_pred_eq_mul hk
  have hsign_ne : (-1 : ZMod p) ^ sParam p ℓ k ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hmul0 : ∀ t : ZMod p, ((-1 : ZMod p) ^ sParam p ℓ k * t = 0) ↔ t = 0 := fun t ↦ by
    simp only [mul_eq_zero, hsign_ne, false_or]
  simp only [hmul0]
  rw [trace_xiElem_pow hp2 hℓ hℓ2 hpℓ hk hord hcard hα (negIndMod_mem_PSet hℓ α b)]
  have ht1_cast : (((ℓ - 1) * ℓ ^ (k - 1) : ℕ) : ZMod p) = (eTot ℓ k : ZMod p) := by
    rw [eTot_eq hℓ hk]
  have ht2_ne : ((ℓ ^ (k - 1) : ℕ) : ZMod p) ≠ 0 := pow_cast_zmod_ne_zero hp hℓ hpℓ (k - 1)
  have ht2n_ne : -((ℓ ^ (k - 1) : ℕ) : ZMod p) ≠ 0 := neg_ne_zero.mpr ht2_ne
  have hU_mem : ∀ i : ℕ, (i ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k) ↔
      (i ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k ∨ i ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k) := fun i ↦ by
    simp only [Finset.mem_union]; tauto
  have hU2_mem : ∀ i : ℕ,
      (i ∈ {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k) ↔
      (i = 0 ∨ i = ℓ ^ k ∨ i ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k ∨ i ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k) :=
    fun i ↦ by simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  by_cases hmod : ℓ % p = 1
  · have ht1_0 : (((ℓ - 1) * ℓ ^ (k - 1) : ℕ) : ZMod p) = 0 := by
      rw [ht1_cast]; exact (eTot_cast_zmod_eq_zero_iff hp hℓ hpℓ hk).mpr hmod
    have ht1n_0 : -(((ℓ - 1) * ℓ ^ (k - 1) : ℕ) : ZMod p) = 0 := by rw [ht1_0, neg_zero]
    rw [ite_eq_left hmod, ite_eq_left hmod]
    simp only [hU_mem]
    by_cases hi0 : negIndMod ℓ k α b = 0
    · have hn3 : negIndMod ℓ k α b ∉ P1Part3 ℓ k ∪ P3Part3 ℓ k := by
        rw [P1Part3_union_P3Part3_iff hℓ hℓ2 hk]; simp [hi0]
      have hn2 : negIndMod ℓ k α b ∉ P1Part2 ℓ k ∪ P3Part2 ℓ k := by
        rw [P1Part2_union_P3Part2_iff hℓ hℓ2 hk]; simp [hi0]
      rw [ite_eq_left hi0, ite_eq_left ht1_0, ite_eq_right (not_or.mpr ⟨hn3, hn2⟩), hc_p, hbridge]
      ring
    · by_cases hilk : negIndMod ℓ k α b = ℓ ^ k
      · have hn3 : negIndMod ℓ k α b ∉ P1Part3 ℓ k ∪ P3Part3 ℓ k := by
          rw [P1Part3_union_P3Part3_iff hℓ hℓ2 hk]; simp [hilk]
        have hn2 : negIndMod ℓ k α b ∉ P1Part2 ℓ k ∪ P3Part2 ℓ k := by
          rw [P1Part2_union_P3Part2_iff hℓ hℓ2 hk]; simp [hilk]
        rw [ite_eq_right hi0, ite_eq_left hilk, ite_eq_left ht1n_0,
          ite_eq_right (not_or.mpr ⟨hn3, hn2⟩), hc_p, hbridge]
        ring
      · by_cases hi3 : negIndMod ℓ k α b ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k
        · rw [ite_eq_right hi0, ite_eq_right hilk, ite_eq_left hi3, ite_eq_right ht2n_ne,
            ite_eq_left (Or.inl hi3), hbridge]
          ring
        · by_cases hi2 : negIndMod ℓ k α b ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k
          · rw [ite_eq_right hi0, ite_eq_right hilk, ite_eq_right hi3, ite_eq_left hi2,
              ite_eq_right ht2_ne, ite_eq_left (Or.inr hi2), hbridge]
            ring
          · rw [ite_eq_right hi0, ite_eq_right hilk, ite_eq_right hi3, ite_eq_right hi2,
              ite_eq_left (rfl : (0 : ZMod p) = 0), ite_eq_right (not_or.mpr ⟨hi3, hi2⟩),
              hc_p, hbridge]
            ring
  · have ht1_ne : (((ℓ - 1) * ℓ ^ (k - 1) : ℕ) : ZMod p) ≠ 0 := by
      rw [ht1_cast]; exact mt (eTot_cast_zmod_eq_zero_iff hp hℓ hpℓ hk).mp hmod
    have ht1n_ne : -(((ℓ - 1) * ℓ ^ (k - 1) : ℕ) : ZMod p) ≠ 0 := neg_ne_zero.mpr ht1_ne
    rw [ite_eq_right hmod, ite_eq_right hmod]
    simp only [hU2_mem]
    by_cases hi0 : negIndMod ℓ k α b = 0
    · rw [ite_eq_left hi0, ite_eq_right ht1_ne, ite_eq_left (Or.inl hi0), hbridge, hc_pow]
      ring
    · by_cases hilk : negIndMod ℓ k α b = ℓ ^ k
      · rw [ite_eq_right hi0, ite_eq_left hilk, ite_eq_right ht1n_ne,
          ite_eq_left (Or.inr (Or.inl hilk)), hbridge, hc_pow]
        ring
      · by_cases hi3 : negIndMod ℓ k α b ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k
        · rw [ite_eq_right hi0, ite_eq_right hilk, ite_eq_left hi3, ite_eq_right ht2n_ne,
            ite_eq_left (Or.inr (Or.inr (Or.inl hi3))), hbridge, hc_pow]
          ring
        · by_cases hi2 : negIndMod ℓ k α b ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k
          · rw [ite_eq_right hi0, ite_eq_right hilk, ite_eq_right hi3, ite_eq_left hi2,
              ite_eq_right ht2_ne, ite_eq_left (Or.inr (Or.inr (Or.inr hi2))), hbridge, hc_pow]
            ring
          · rw [ite_eq_right hi0, ite_eq_right hilk, ite_eq_right hi3, ite_eq_right hi2,
              ite_eq_left (rfl : (0 : ZMod p) = 0),
              ite_eq_right (not_or.mpr ⟨hi0, not_or.mpr ⟨hilk, not_or.mpr ⟨hi3, hi2⟩⟩⟩),
              hc_p, hbridge, hc_pow]
            ring

/-- Lemma `Le5(b)`, $\sqrt{q}$ division form matching the paper verbatim. -/
theorem wSum_zero_ne_zero_div {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    {b : Fq} (hb : b ≠ 0) :
    wSum p ℓ k 0 b =
      if ℓ % p = 1 then
        if negIndMod ℓ k α b ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (ℓ : ℂ) ^ k) *
              (-(p : ℂ) * (ℓ : ℂ) ^ k + (p : ℂ) * (ℓ : ℂ) - (p : ℂ)) + 1
        else
          (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (ℓ : ℂ) ^ k) *
              ((p : ℂ) * (ℓ : ℂ) - (p : ℂ)) - (p : ℂ) + 1
      else
        if negIndMod ℓ k α b ∈
            {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (ℓ : ℂ) ^ (k - 1)) *
              (-(p : ℂ) * (ℓ : ℂ) ^ (k - 1) + (p : ℂ)) + 1
        else
          (p : ℂ) * (((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (ℓ : ℂ) ^ (k - 1)) -
            (p : ℂ) + 1 := by
  have hne1 : (ℓ : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne_zero)
  have hne2 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hpow : (ℓ : ℂ) ^ k = (ℓ : ℂ) * (ℓ : ℂ) ^ (k - 1) := by exact_mod_cast pow_pred_eq_mul hk
  rw [wSum_zero_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hb,
    sParam_eq_sqrt_div Fact.out hp2 hℓ hℓ2 hpℓ hk hord]
  split_ifs <;> · rw [hpow]; field_simp [hne1, hne2]

/-- Lemma `Le5(c)`, denominator-free `expN` form: evaluation of $w(u, 0)$ for
$u \in \mathbb{F}_p^*$. -/
theorem wSum_ne_zero_zero {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p} (hu : u ≠ 0) :
    wSum p ℓ k (Fq := Fq) u 0 =
      if u ^ 2 = (eTot ℓ k : ZMod p) ^ 2 ∧
          u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        (expN p ℓ k : ℂ) * (-2 * (ℓ : ℂ) ^ k + (p : ℂ))
      else if (u = (eTot ℓ k : ZMod p) ∧
          (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
          (u = -(eTot ℓ k : ZMod p) ∧
            -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p)) then
        (ℓ : ℂ) * (expN p ℓ k : ℂ) * (-2 * (ℓ : ℂ) ^ (k - 1) + (p : ℂ))
      else if u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 ∧
          u ^ 2 = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        (expN p ℓ k : ℂ) * (-2 * (ℓ : ℂ) ^ k + (ℓ : ℂ) * (p : ℂ) - (p : ℂ))
      else
        1 - (p : ℂ) ^ eTot ℓ k := by
  have hp : p.Prime := Fact.out
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have hα : Subgroup.zpowers α = ⊤ := eq_top_iff.mpr fun x _ ↦ hα_gen x
  rw [wSum_zero_eq_expN_mul_xiTraceSum hp2 hℓ hℓ2 hpℓ hk hord hcard hα u,
    xiTraceSum_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hu]
  have hmul : (2 : ℂ) * (ℓ : ℂ) ^ k * (expN p ℓ k : ℂ) = (p : ℂ) ^ eTot ℓ k - 1 := by
    have h1 := two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord
    have hle : 1 ≤ p ^ eTot ℓ k := Nat.one_le_pow _ _ hp.pos
    exact_mod_cast (by
      rw [h1, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one] :
      ((2 * ℓ ^ k * expN p ℓ k : ℕ) : ℂ) = (p : ℂ) ^ eTot ℓ k - 1)
  have heq := sq_eq_eTot_and_pow_iff hℓ hpℓ hk u
  by_cases h1 : u ^ 2 = (eTot ℓ k : ZMod p) ^ 2
  · by_cases h2 : u ^ 2 = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2
    · have h2' : (u = (eTot ℓ k : ZMod p) ∧
          (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
          (u = -(eTot ℓ k : ZMod p) ∧
            -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p)) := heq.mp ⟨h1, h2⟩
      rw [ite_eq_right (fun h ↦ h.2 h2), ite_eq_left (And.intro h1 h2),
        ite_eq_right (fun h ↦ h.2 h2), ite_eq_left h2']
      ring
    · rw [ite_eq_left (And.intro h1 h2), ite_eq_left (And.intro h1 h2)]
  · by_cases h2 : u ^ 2 = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2
    · have hn2' : ¬ ((u = (eTot ℓ k : ZMod p) ∧
          (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
          (u = -(eTot ℓ k : ZMod p) ∧
            -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p))) :=
        fun h ↦ h1 (heq.mpr h).1
      rw [ite_eq_right (not_and_of_not_left _ h1), ite_eq_right (not_and_of_not_left _ h1),
        ite_eq_left (And.intro h1 h2), ite_eq_right (not_and_of_not_left _ h1), ite_eq_right hn2',
        ite_eq_left (And.intro h1 h2)]
    · have hn2' : ¬ ((u = (eTot ℓ k : ZMod p) ∧
          (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
          (u = -(eTot ℓ k : ZMod p) ∧
            -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p))) :=
        fun h ↦ h1 (heq.mpr h).1
      rw [ite_eq_right (not_and_of_not_left _ h1), ite_eq_right (not_and_of_not_left _ h1),
        ite_eq_right (not_and_of_not_right _ h2),
        ite_eq_right (not_and_of_not_left _ h1), ite_eq_right hn2',
        ite_eq_right (not_and_of_not_right _ h2)]
      linear_combination -hmul

/-- Lemma `Le5(c)`, rational division form matching the paper verbatim. -/
theorem wSum_ne_zero_zero_div {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p} (hu : u ≠ 0) :
    wSum p ℓ k (Fq := Fq) u 0 =
      if u ^ 2 = (eTot ℓ k : ZMod p) ^ 2 ∧
          u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        (((p : ℂ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℂ) ^ k)) * (-2 * (ℓ : ℂ) ^ k + (p : ℂ))
      else if (u = (eTot ℓ k : ZMod p) ∧
          (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p)) ∨
          (u = -(eTot ℓ k : ZMod p) ∧
            -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p)) then
        (((p : ℂ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℂ) ^ (k - 1))) *
          (-2 * (ℓ : ℂ) ^ (k - 1) + (p : ℂ))
      else if u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 ∧
          u ^ 2 = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        (((p : ℂ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℂ) ^ k)) *
          (-2 * (ℓ : ℂ) ^ k + (ℓ : ℂ) * (p : ℂ) - (p : ℂ))
      else
        1 - (p : ℂ) ^ eTot ℓ k := by
  rw [wSum_ne_zero_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hu,
    ell_mul_expN_eq_div Fact.out hp2 hℓ hℓ2 hpℓ hk hord,
    expN_eq_div Fact.out hp2 hℓ hℓ2 hpℓ hk hord]

/-- Unified Lemma `Le5(d)`, repaired with $u' = (-1)^s u$, in denominator-free
`sParam` form. -/
theorem wSum_ne_zero_ne_zero {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    {u : ZMod p} (hu : u ≠ 0) {b : Fq} (hb : b ≠ 0) :
    let u' := (-1 : ZMod p) ^ sParam p ℓ k * u
    wSum p ℓ k u b =
      if u' = (eTot ℓ k : ZMod p) ∧ u' ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        if negIndMod ℓ k α b = 0 then
          1 + (p : ℂ) * (p : ℂ) ^ eHalf ℓ k - (p : ℂ) * (sParam p ℓ k : ℂ)
        else 1 - (p : ℂ) * (sParam p ℓ k : ℂ)
      else if u' = -(eTot ℓ k : ZMod p) ∧ u' ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        if negIndMod ℓ k α b = ℓ ^ k then
          1 + (p : ℂ) * (p : ℂ) ^ eHalf ℓ k - (p : ℂ) * (sParam p ℓ k : ℂ)
        else 1 - (p : ℂ) * (sParam p ℓ k : ℂ)
      else if u' = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u' ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
        if negIndMod ℓ k α b ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
          1 + (p : ℂ) * (p : ℂ) ^ eHalf ℓ k - (p : ℂ) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
        else 1 - (p : ℂ) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
      else if u' = -((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u' ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
        if negIndMod ℓ k α b ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
          1 + (p : ℂ) * (p : ℂ) ^ eHalf ℓ k - (p : ℂ) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
        else 1 - (p : ℂ) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
      else if u' = (eTot ℓ k : ZMod p) ∧
          (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p) then
        if negIndMod ℓ k α b ∈ ({0} : Finset ℕ) ∪ P1Part2 ℓ k ∪ P3Part2 ℓ k then
          1 + (p : ℂ) * (p : ℂ) ^ eHalf ℓ k - (p : ℂ) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
        else 1 - (p : ℂ) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
      else if u' = -(eTot ℓ k : ZMod p) ∧
          -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p) then
        if negIndMod ℓ k α b ∈ ({ℓ ^ k} : Finset ℕ) ∪ P1Part3 ℓ k ∪ P3Part3 ℓ k then
          1 + (p : ℂ) * (p : ℂ) ^ eHalf ℓ k - (p : ℂ) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
        else 1 - (p : ℂ) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
      else 1 := by
  have hp : p.Prime := Fact.out
  intro u'
  have hu'sq : u' ^ 2 = u ^ 2 := zmod_neg_one_pow_mul_sq _ _
  have hu'0 : u' ≠ 0 := by
    intro h0; apply hu
    rw [← sq_eq_zero_iff, ← hu'sq, h0, zero_pow two_ne_zero]
  set t1 : ZMod p := (eTot ℓ k : ZMod p)
  set t2 : ZMod p := ((ℓ ^ (k - 1) : ℕ) : ZMod p)
  have ht2_0 : t2 ≠ 0 := pow_cast_zmod_ne_zero hp hℓ hpℓ (k - 1)
  have ht2_neg : t2 ≠ -t2 := by
    intro h
    have h2 : (2 : ZMod p) * t2 = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).elim (zmod_two_ne_zero hp hp2) ht2_0
  have hc_p : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hc_pow : (ℓ : ℂ) ^ k = (ℓ : ℂ) * (ℓ : ℂ) ^ (k - 1) := by exact_mod_cast pow_pred_eq_mul hk
  have hbridge := sParam_half_bridge hp hp2 hℓ hℓ2 hpℓ hk hord
  have htb := tb_eq_iff_cases hp2 hℓ hℓ2 hpℓ hk hord hcard hα b hu'0
  have hsign_sq : ((-1 : ZMod p) ^ sParam p ℓ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
  have heq_u' : ∀ Tb : ZMod p, (-1 : ZMod p) ^ sParam p ℓ k * Tb = u ↔ Tb = u' := fun Tb ↦ by
    constructor <;> intro h
    · calc Tb = ((-1 : ZMod p) ^ sParam p ℓ k) ^ 2 * Tb := by rw [hsign_sq, one_mul]
        _ = (-1 : ZMod p) ^ sParam p ℓ k * ((-1 : ZMod p) ^ sParam p ℓ k * Tb) := by ring
        _ = u' := by rw [h]
    · calc (-1 : ZMod p) ^ sParam p ℓ k * Tb = ((-1 : ZMod p) ^ sParam p ℓ k) ^ 2 * u := by
            rw [h]; dsimp only [u']; ring
        _ = u := by rw [hsign_sq, one_mul]
  rw [wSum_ne_zero_eq_xiTraceSum hp2 hℓ hℓ2 hpℓ hk hord hcard hα u hb,
    xiTraceSum_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hu]
  simp only [heq_u']
  by_cases hu1 : u' ^ 2 = t1 ^ 2 <;> by_cases hu2 : u' ^ 2 = t2 ^ 2
  · have hxi1 : u ^ 2 = t1 ^ 2 := hu'sq.symm.trans hu1
    have hxi2 : u ^ 2 = t2 ^ 2 := hu'sq.symm.trans hu2
    rw [ite_eq_right (fun (h : u ^ 2 = t1 ^ 2 ∧ u ^ 2 ≠ t2 ^ 2) ↦ h.2 hxi2),
      ite_eq_left (And.intro hxi1 hxi2)]
    rw [ite_eq_right (fun (h : u' = t1 ∧ u' ^ 2 ≠ t2 ^ 2) ↦ h.2 hu2),
      ite_eq_right (fun (h : u' = -t1 ∧ u' ^ 2 ≠ t2 ^ 2) ↦ h.2 hu2),
      ite_eq_right (fun (h : u' = t2 ∧ u' ^ 2 ≠ t1 ^ 2) ↦ h.2 hu1),
      ite_eq_right (fun (h : u' = -t2 ∧ u' ^ 2 ≠ t1 ^ 2) ↦ h.2 hu1)]
    rcases (sq_eq_eTot_and_pow_iff hℓ hpℓ hk u').mp ⟨hu1, hu2⟩ with ⟨hu', ht12⟩ | ⟨hu', ht12⟩
    · rw [ite_eq_left (And.intro hu' ht12)]
      dsimp only [t1, t2] at ht2_neg
      have hnt : (eTot ℓ k : ZMod p) ≠ -(eTot ℓ k : ZMod p) := fun h ↦ by
        rw [← ht12] at ht2_neg
        exact ht2_neg h
      have hnt2 : (eTot ℓ k : ZMod p) ≠ -((ℓ ^ (k - 1) : ℕ) : ZMod p) := fun h ↦
        ht2_neg (ht12.symm.trans h)
      have htr : Algebra.trace (ZMod p) Fq ((xiElem p ℓ k α : Fq) ^ negIndMod ℓ k α b) = u' ↔
          negIndMod ℓ k α b ∈ ({0} : Finset ℕ) ∪ P1Part2 ℓ k ∪ P3Part2 ℓ k := by
        rw [htb, hu']
        simp only [Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro (⟨h0, _⟩ | ⟨_, h_eq⟩ | ⟨_, h_eq⟩ | ⟨h2, _⟩)
          · exact Or.inl (Or.inl h0)
          · exact False.elim (hnt h_eq)
          · exact False.elim (hnt2 h_eq)
          · rcases h2 with h2' | h2'
            · exact Or.inl (Or.inr h2')
            · exact Or.inr h2'
        · rintro ((h0 | h2) | h2')
          · exact Or.inl ⟨h0, trivial⟩
          · exact Or.inr (Or.inr (Or.inr ⟨Or.inl h2, ht12⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨Or.inr h2', ht12⟩))
      by_cases hmem : negIndMod ℓ k α b ∈ ({0} : Finset ℕ) ∪ P1Part2 ℓ k ∪ P3Part2 ℓ k
      · have htr1 := htr.mpr hmem
        simp only [htr1, hmem, ↓reduceIte, hc_p, hbridge, hc_pow]
        ring
      · have htr1 := mt htr.mp hmem
        simp only [htr1, hmem, ↓reduceIte, hbridge, hc_pow]
        ring
    · have ht12' : t1 = t2 := neg_inj.mp ht12
      have hne5 : ¬ (u' = t1 ∧ t1 = t2) := fun h ↦ ht2_neg (by
        rw [← h.2]; exact h.1.symm.trans hu')
      rw [ite_eq_right hne5, ite_eq_left (And.intro hu' ht12)]
      dsimp only [t1, t2] at ht2_neg ht12'
      have hnt : -(eTot ℓ k : ZMod p) ≠ (eTot ℓ k : ZMod p) := fun h ↦
        ht2_neg (by rw [← ht12']; exact h.symm)
      have hnt2 : -(eTot ℓ k : ZMod p) ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) := fun h ↦
        ht2_neg (h.symm.trans ht12)
      have htr : Algebra.trace (ZMod p) Fq ((xiElem p ℓ k α : Fq) ^ negIndMod ℓ k α b) = u' ↔
          negIndMod ℓ k α b ∈ ({ℓ ^ k} : Finset ℕ) ∪ P1Part3 ℓ k ∪ P3Part3 ℓ k := by
        rw [htb, hu']
        simp only [Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro (⟨_, h_eq⟩ | ⟨hlk, _⟩ | ⟨h3, _⟩ | ⟨_, h_eq⟩)
          · exact False.elim (hnt h_eq)
          · exact Or.inl (Or.inl hlk)
          · rcases h3 with h3' | h3'
            · exact Or.inl (Or.inr h3')
            · exact Or.inr h3'
          · exact False.elim (hnt2 h_eq)
        · rintro ((hlk | h3) | h3')
          · exact Or.inr (Or.inl ⟨hlk, trivial⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨Or.inl h3, ht12⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨Or.inr h3', ht12⟩))
      by_cases hmem : negIndMod ℓ k α b ∈ ({ℓ ^ k} : Finset ℕ) ∪ P1Part3 ℓ k ∪ P3Part3 ℓ k
      · have htr1 := htr.mpr hmem
        simp only [htr1, hmem, ↓reduceIte, hc_p, hbridge, hc_pow]
        ring
      · have htr1 := mt htr.mp hmem
        simp only [htr1, hmem, ↓reduceIte, hbridge, hc_pow]
        ring
  · have hxi1 : u ^ 2 = t1 ^ 2 := hu'sq.symm.trans hu1
    have hxi2 : u ^ 2 ≠ t2 ^ 2 := fun h ↦ hu2 (hu'sq.trans h)
    rw [ite_eq_left (And.intro hxi1 hxi2)]
    have ht1_0 : t1 ≠ 0 := fun h ↦ hu'0 (by rw [← sq_eq_zero_iff, hu1, h, zero_pow two_ne_zero])
    have ht1_neg : t1 ≠ -t1 := fun h ↦
      (mul_eq_zero.mp (by linear_combination h : (2 : ZMod p) * t1 = 0)).elim
        (zmod_two_ne_zero hp hp2) ht1_0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu1 with hu' | hu'
    · rw [ite_eq_left (And.intro hu' hu2)]
      have hnt2 : t1 ≠ t2 := fun h ↦ hu2 (by rw [hu', h])
      have hnt2' : t1 ≠ -t2 := fun h ↦ hu2 (by rw [hu', h]; ring)
      have htr : Algebra.trace (ZMod p) Fq ((xiElem p ℓ k α : Fq) ^ negIndMod ℓ k α b) = u' ↔
          negIndMod ℓ k α b = 0 := by
        rw [htb, hu']
        dsimp only [t1, t2] at ht1_neg hnt2 hnt2' ⊢
        simp only [eq_false ht1_neg, eq_false hnt2, eq_false hnt2', and_true, and_false, or_false]
      by_cases h0 : negIndMod ℓ k α b = 0
      · have htr1 := htr.mpr h0
        simp only [htr1, ↓reduceIte]
        simp only [h0, ↓reduceIte, hc_p, hbridge]
        ring
      · have htr1 := mt htr.mp h0
        simp only [htr1, ↓reduceIte]
        simp only [h0, ↓reduceIte, hbridge]
        ring
    · rw [ite_eq_right (fun (h : u' = t1 ∧ u' ^ 2 ≠ t2 ^ 2) ↦
          ht1_neg (hu'.symm.trans h.1).symm),
        ite_eq_left (And.intro hu' hu2)]
      have hnt2 : -t1 ≠ t2 := fun h ↦ hu2 (by rw [hu', h])
      have hnt2' : -t1 ≠ -t2 := fun h ↦ hu2 (by rw [hu', h]; ring)
      have htr : Algebra.trace (ZMod p) Fq ((xiElem p ℓ k α : Fq) ^ negIndMod ℓ k α b) = u' ↔
          negIndMod ℓ k α b = ℓ ^ k := by
        rw [htb, hu']
        dsimp only [t1, t2] at ht1_neg hnt2 hnt2' ⊢
        simp only [eq_false ht1_neg.symm, eq_false hnt2, eq_false hnt2', and_true, and_false,
          or_false, false_or]
      by_cases hlk : negIndMod ℓ k α b = ℓ ^ k
      · have htr1 := htr.mpr hlk
        simp only [htr1, ↓reduceIte]
        simp only [hlk, ↓reduceIte, hc_p, hbridge]
        ring
      · have htr1 := mt htr.mp hlk
        simp only [htr1, ↓reduceIte]
        simp only [hlk, ↓reduceIte, hbridge]
        ring
  · have hxi1 : u ^ 2 ≠ t1 ^ 2 := fun h ↦ hu1 (hu'sq.trans h)
    have hxi2 : u ^ 2 = t2 ^ 2 := hu'sq.symm.trans hu2
    rw [ite_eq_right (not_and_of_not_left _ hxi1), ite_eq_right (not_and_of_not_left _ hxi1),
      ite_eq_left (And.intro hxi1 hxi2)]
    rw [ite_eq_right (fun (h : u' = t1 ∧ u' ^ 2 ≠ t2 ^ 2) ↦ hu1 (by rw [h.1])),
      ite_eq_right (fun (h : u' = -t1 ∧ u' ^ 2 ≠ t2 ^ 2) ↦ hu1 (by rw [h.1]; ring))]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu2 with hu' | hu'
    · rw [ite_eq_left (And.intro hu' hu1)]
      have hnt1 : t2 ≠ t1 := fun h ↦ hu1 (by rw [hu', h])
      have hnt1' : t2 ≠ -t1 := fun h ↦ hu1 (by rw [hu', h]; ring)
      have htr : Algebra.trace (ZMod p) Fq ((xiElem p ℓ k α : Fq) ^ negIndMod ℓ k α b) = u' ↔
          negIndMod ℓ k α b ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k := by
        rw [htb, hu']
        dsimp only [t1, t2] at hnt1 hnt1' ht2_neg ⊢
        simp only [eq_false hnt1, eq_false hnt1', eq_false ht2_neg, and_true, and_false, false_or]
      by_cases h2 : negIndMod ℓ k α b ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k
      · have htr1 := htr.mpr h2
        simp only [htr1, h2, ↓reduceIte, hc_p, hbridge]
        ring
      · have htr1 := mt htr.mp h2
        simp only [htr1, h2, ↓reduceIte, hbridge]
        ring
    · rw [ite_eq_right (fun (h : u' = t2 ∧ u' ^ 2 ≠ t1 ^ 2) ↦
          ht2_neg (hu'.symm.trans h.1).symm),
        ite_eq_left (And.intro hu' hu1)]
      have hnt1 : -t2 ≠ t1 := fun h ↦ hu1 (by rw [hu', h])
      have hnt1' : -t2 ≠ -t1 := fun h ↦ hu1 (by rw [hu', h]; ring)
      have htr : Algebra.trace (ZMod p) Fq ((xiElem p ℓ k α : Fq) ^ negIndMod ℓ k α b) = u' ↔
          negIndMod ℓ k α b ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k := by
        rw [htb, hu']
        dsimp only [t1, t2] at hnt1 hnt1' ht2_neg ⊢
        simp only [eq_false hnt1, eq_false hnt1', eq_false ht2_neg.symm, and_true, and_false,
          or_false, false_or]
      by_cases h3 : negIndMod ℓ k α b ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k
      · have htr1 := htr.mpr h3
        simp only [htr1, h3, ↓reduceIte, hc_p, hbridge]
        ring
      · have htr1 := mt htr.mp h3
        simp only [htr1, h3, ↓reduceIte, hbridge]
        ring
  · have hxi1 : u ^ 2 ≠ t1 ^ 2 := fun h ↦ hu1 (hu'sq.trans h)
    have hxi2 : u ^ 2 ≠ t2 ^ 2 := fun h ↦ hu2 (hu'sq.trans h)
    rw [ite_eq_right (not_and_of_not_left _ hxi1), ite_eq_right (not_and_of_not_left _ hxi1),
      ite_eq_right (not_and_of_not_right _ hxi2)]
    have htr_false :
        Algebra.trace (ZMod p) Fq ((xiElem p ℓ k α : Fq) ^ negIndMod ℓ k α b) ≠ u' := by
      intro h
      rw [htb] at h
      rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact hu1 (by rw [h])
      · exact hu1 (by rw [h]; ring)
      · exact hu2 (by rw [h]; ring)
      · exact hu2 (by rw [h])
    rw [ite_eq_right htr_false]
    rw [ite_eq_right (fun (h : u' = t1 ∧ u' ^ 2 ≠ t2 ^ 2) ↦ hu1 (by rw [h.1])),
      ite_eq_right (fun (h : u' = -t1 ∧ u' ^ 2 ≠ t2 ^ 2) ↦ hu1 (by rw [h.1]; ring)),
      ite_eq_right (fun (h : u' = t2 ∧ u' ^ 2 ≠ t1 ^ 2) ↦ hu2 (by rw [h.1])),
      ite_eq_right (fun (h : u' = -t2 ∧ u' ^ 2 ≠ t1 ^ 2) ↦ hu2 (by rw [h.1]; ring)),
      ite_eq_right (fun (h : u' = t1 ∧ t1 = t2) ↦ hu1 (by rw [h.1])),
      ite_eq_right (fun (h : u' = -t1 ∧ -t1 = -t2) ↦ hu1 (by rw [h.1]; ring)),
      hbridge]
    ring

/-- Verbatim Lemma `Le5(d)` in denominator-free `sParam` form when
$s = (p^{e/2} + 1)/(2\ell^k)$ is even. -/
theorem wSum_ne_zero_ne_zero_of_even_sParam {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    (hs : Even (sParam p ℓ k)) {u : ZMod p} (hu : u ≠ 0) {b : Fq} (hb : b ≠ 0) :
    wSum p ℓ k u b =
      if u = (eTot ℓ k : ZMod p) ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        if negIndMod ℓ k α b = 0 then
          1 + (p : ℂ) * (p : ℂ) ^ eHalf ℓ k - (p : ℂ) * (sParam p ℓ k : ℂ)
        else 1 - (p : ℂ) * (sParam p ℓ k : ℂ)
      else if u = -(eTot ℓ k : ZMod p) ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        if negIndMod ℓ k α b = ℓ ^ k then
          1 + (p : ℂ) * (p : ℂ) ^ eHalf ℓ k - (p : ℂ) * (sParam p ℓ k : ℂ)
        else 1 - (p : ℂ) * (sParam p ℓ k : ℂ)
      else if u = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
        if negIndMod ℓ k α b ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
          1 + (p : ℂ) * (p : ℂ) ^ eHalf ℓ k - (p : ℂ) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
        else 1 - (p : ℂ) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
      else if u = -((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
        if negIndMod ℓ k α b ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
          1 + (p : ℂ) * (p : ℂ) ^ eHalf ℓ k - (p : ℂ) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
        else 1 - (p : ℂ) * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ)
      else if u = (eTot ℓ k : ZMod p) ∧
          (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p) then
        if negIndMod ℓ k α b ∈ ({0} : Finset ℕ) ∪ P1Part2 ℓ k ∪ P3Part2 ℓ k then
          1 + (p : ℂ) * (p : ℂ) ^ eHalf ℓ k - (p : ℂ) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
        else 1 - (p : ℂ) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
      else if u = -(eTot ℓ k : ZMod p) ∧
          -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p) then
        if negIndMod ℓ k α b ∈ ({ℓ ^ k} : Finset ℕ) ∪ P1Part3 ℓ k ∪ P3Part3 ℓ k then
          1 + (p : ℂ) * (p : ℂ) ^ eHalf ℓ k - (p : ℂ) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
        else 1 - (p : ℂ) * (ℓ : ℂ) * (sParam p ℓ k : ℂ)
      else 1 := by
  have h := wSum_ne_zero_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hu hb
  dsimp only at h
  rwa [hs.neg_one_pow, one_mul] at h

/-- Unified Lemma `Le5(d)` in $\sqrt{q}$ division form, repaired with
$u' = (-1)^s u$. -/
theorem wSum_ne_zero_ne_zero_div {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    {u : ZMod p} (hu : u ≠ 0) {b : Fq} (hb : b ≠ 0) :
    let u' := (-1 : ZMod p) ^ sParam p ℓ k * u
    let sqq : ℂ := (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ)
    wSum p ℓ k u b =
      if u' = (eTot ℓ k : ZMod p) ∧ u' ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        if negIndMod ℓ k α b = 0 then
          1 + (p : ℂ) * sqq - (p : ℂ) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ k))
        else 1 - (p : ℂ) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ k))
      else if u' = -(eTot ℓ k : ZMod p) ∧ u' ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        if negIndMod ℓ k α b = ℓ ^ k then
          1 + (p : ℂ) * sqq - (p : ℂ) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ k))
        else 1 - (p : ℂ) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ k))
      else if u' = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u' ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
        if negIndMod ℓ k α b ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
          1 + (p : ℂ) * sqq - (p : ℂ) * ((ℓ : ℂ) - 1) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ k))
        else 1 - (p : ℂ) * ((ℓ : ℂ) - 1) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ k))
      else if u' = -((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u' ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
        if negIndMod ℓ k α b ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
          1 + (p : ℂ) * sqq - (p : ℂ) * ((ℓ : ℂ) - 1) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ k))
        else 1 - (p : ℂ) * ((ℓ : ℂ) - 1) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ k))
      else if u' = (eTot ℓ k : ZMod p) ∧
          (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p) then
        if negIndMod ℓ k α b ∈ ({0} : Finset ℕ) ∪ P1Part2 ℓ k ∪ P3Part2 ℓ k then
          1 + (p : ℂ) * sqq - (p : ℂ) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
        else 1 - (p : ℂ) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
      else if u' = -(eTot ℓ k : ZMod p) ∧
          -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p) then
        if negIndMod ℓ k α b ∈ ({ℓ ^ k} : Finset ℕ) ∪ P1Part3 ℓ k ∪ P3Part3 ℓ k then
          1 + (p : ℂ) * sqq - (p : ℂ) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
        else 1 - (p : ℂ) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
      else 1 := by
  intro u' sqq
  dsimp only [u', sqq]
  rw [wSum_ne_zero_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hu hb,
    ← real_sqrt_pow_eTot hℓ hℓ2 hk, mul_assoc (p : ℂ) (ℓ : ℂ) (sParam p ℓ k : ℂ),
    ell_mul_sParam_eq_sqrt_div Fact.out hp2 hℓ hℓ2 hpℓ hk hord,
    sParam_eq_sqrt_div Fact.out hp2 hℓ hℓ2 hpℓ hk hord]

/-- Verbatim Lemma `Le5(d)` in $\sqrt{q}$ division form when
$s = (p^{e/2} + 1)/(2\ell^k)$ is even. -/
theorem wSum_ne_zero_ne_zero_div_of_even_sParam {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    (hs : Even (sParam p ℓ k)) {u : ZMod p} (hu : u ≠ 0) {b : Fq} (hb : b ≠ 0) :
    let sqq : ℂ := (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ)
    wSum p ℓ k u b =
      if u = (eTot ℓ k : ZMod p) ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        if negIndMod ℓ k α b = 0 then
          1 + (p : ℂ) * sqq - (p : ℂ) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ k))
        else 1 - (p : ℂ) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ k))
      else if u = -(eTot ℓ k : ZMod p) ∧ u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2 then
        if negIndMod ℓ k α b = ℓ ^ k then
          1 + (p : ℂ) * sqq - (p : ℂ) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ k))
        else 1 - (p : ℂ) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ k))
      else if u = ((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
        if negIndMod ℓ k α b ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
          1 + (p : ℂ) * sqq - (p : ℂ) * ((ℓ : ℂ) - 1) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ k))
        else 1 - (p : ℂ) * ((ℓ : ℂ) - 1) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ k))
      else if u = -((ℓ ^ (k - 1) : ℕ) : ZMod p) ∧ u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2 then
        if negIndMod ℓ k α b ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
          1 + (p : ℂ) * sqq - (p : ℂ) * ((ℓ : ℂ) - 1) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ k))
        else 1 - (p : ℂ) * ((ℓ : ℂ) - 1) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ k))
      else if u = (eTot ℓ k : ZMod p) ∧
          (eTot ℓ k : ZMod p) = ((ℓ ^ (k - 1) : ℕ) : ZMod p) then
        if negIndMod ℓ k α b ∈ ({0} : Finset ℕ) ∪ P1Part2 ℓ k ∪ P3Part2 ℓ k then
          1 + (p : ℂ) * sqq - (p : ℂ) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
        else 1 - (p : ℂ) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
      else if u = -(eTot ℓ k : ZMod p) ∧
          -(eTot ℓ k : ZMod p) = -((ℓ ^ (k - 1) : ℕ) : ZMod p) then
        if negIndMod ℓ k α b ∈ ({ℓ ^ k} : Finset ℕ) ∪ P1Part3 ℓ k ∪ P3Part3 ℓ k then
          1 + (p : ℂ) * sqq - (p : ℂ) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
        else 1 - (p : ℂ) * ((sqq + 1) / (2 * (ℓ : ℂ) ^ (k - 1)))
      else 1 := by
  intro sqq
  have h := wSum_ne_zero_ne_zero_div hp2 hℓ hℓ2 hpℓ hk hord hcard hα hu hb
  dsimp only at h
  rwa [hs.neg_one_pow, one_mul] at h

end LemmaLe5

end Papers.arxiv_2510_25578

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

import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Primitive Roots of Unity, Arithmetic Bridges, and Traces of Powers of `ξ`

This module provides shared arithmetic, order-theoretic, and complex/square-root conversion
lemmas together with Lemma `Le3` from `main.tex` (Section 2.1):

* **Shared helpers**: order-of-element injectivity, modular power reduction, primitive-root
  order `2\ell^k N`, positivity of `N`, and exact division/square-root identities for `N` and `s`.
* **Lemma `Le3`** (`xiElem_orderOf`, `xiElem_pow_lk`, `trace_xiElem_pow`): order $2\ell^k$ of
  $\xi = \alpha^N$, the sign $\xi^{\ell^k} = -1$, and the five-case evaluation of
  $\mathrm{Tr}_1^e(\xi^i)$ for $i \in P = \{0, \dots, 2\ell^k - 1\}$ via inclusion–exclusion
  over the divisors $1, 2, \ell, 2\ell$ of $2\ell^k$.

## Source correspondence

* `main.tex`:
  * Section 2.1: Lemma 5 (`xiElem_orderOf`, `xiElem_pow_lk`,
    `trace_xiElem_pow`).
-/

public section

namespace Papers.arxiv_2510_25578

open Finset

/-! ### 1. Shared Arithmetic, Order, and Complex Conversion Bridges -/

section Helpers

/-- Powers of a group element are injective on exponents strictly below its multiplicative
order. -/
theorem pow_inj_on_lt_orderOf {G : Type*} [Group G] {g : G} {m n : ℕ}
    (hm : m < orderOf g) (hn : n < orderOf g) (h : g ^ m = g ^ n) : m = n := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have h1 : g ^ (n - m) = 1 := by
      have hm' : g ^ m * g ^ (n - m) = g ^ m * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, h, mul_one]
      exact mul_left_cancel hm'
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (orderOf_dvd_of_pow_eq_one h1)
    omega
  · rfl
  · have h1 : g ^ (m - n) = 1 := by
      have hm' : g ^ n * g ^ (m - n) = g ^ n * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hgt.le, h, mul_one]
      exact mul_left_cancel hm'
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) (orderOf_dvd_of_pow_eq_one h1)
    omega

/-- Modular reduction of exponents for a monoid element satisfying $x^d = 1$. -/
theorem pow_eq_pow_mod {M : Type*} [Monoid M] {x : M} {d : ℕ}
    (hx : x ^ d = 1) (n : ℕ) : x ^ n = x ^ (n % d) := by
  conv_lhs =>
    rw [← Nat.div_add_mod n d, pow_add, pow_mul, hx, one_pow, one_mul]

/-- Coercion of `xiElem p ℓ k α` to the ambient finite field `Fq`. -/
theorem xiElem_coe (p ℓ k : ℕ) {Fq : Type*} [Field Fq] (α : Fqˣ) :
    (xiElem p ℓ k α : Fq) = (α : Fq) ^ expN p ℓ k := by
  rw [xiElem_def, Units.val_pow_eq_pow_val]

/-- The element $\xi = \alpha^N$ satisfies $\xi^{2\ell^k} = 1$ in $\mathbb{F}_q$. -/
theorem xiElem_val_pow_two_mul_pow {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) (α : Fqˣ) :
    (xiElem p ℓ k α : Fq) ^ (2 * ℓ ^ k) = 1 := by
  rw [← Units.val_pow_eq_pow_val,
    xiElem_pow_two_mul_pow hp hp2 hℓ hℓ2 hpℓ hk hord hcard α, Units.val_one]

/-- Coprimality of $p$ and $2\ell^k$ for distinct odd primes $p, \ell$. -/
theorem coprime_p_two_mul_pow {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ) : Nat.Coprime p (2 * ℓ ^ k) := by
  refine Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.mpr ?_)
    (Nat.Coprime.pow_right k (hp.coprime_iff_not_dvd.mpr ?_))
  · intro h; exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  · intro h; exact hpℓ ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp h)

/-- Multiplicative order $2\ell^k N$ of a primitive element $\alpha \in \mathbb{F}_q^*$. -/
theorem orderOf_primitive_eq {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) :
    orderOf α = 2 * ℓ ^ k * expN p ℓ k := by
  classical
  have h1 : Nat.card (Subgroup.zpowers α) = orderOf α := Nat.card_zpowers α
  have h2 : Nat.card (Subgroup.zpowers α) = Nat.card Fqˣ := by
    rw [hα]; exact Nat.card_congr (Equiv.Set.univ _)
  rw [← h1, h2, Nat.card_eq_fintype_card, Fintype.card_units, hcard,
    two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord]

/-- Positivity of $N = (p^e - 1) / (2\ell^k)$. -/
theorem expN_pos {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) : 0 < expN p ℓ k := by
  have hmul := two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord
  have hlt : 1 < p ^ eTot ℓ k := one_lt_pow₀ hp.one_lt (eTot_pos hℓ hk).ne'
  by_contra! h0
  have h0' : expN p ℓ k = 0 := by omega
  rw [h0', mul_zero] at hmul
  omega

/-- Factorization $\ell^k = \ell \cdot \ell^{k - 1}$ for $k > 0$. -/
private lemma pow_pred_eq_mul {ℓ k : ℕ} (hk : 0 < k) : ℓ ^ k = ℓ * ℓ ^ (k - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel hk]

/-- Complex division form $2 N = (p^e - 1) / \ell^k$. -/
theorem two_mul_expN_eq_div {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    (2 : ℂ) * (expN p ℓ k : ℂ) = ((p : ℂ) ^ eTot ℓ k - 1) / (ℓ : ℂ) ^ k := by
  have hne : (ℓ : ℂ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hℓ.ne_zero)
  have hmul := two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord
  have hle : 1 ≤ p ^ eTot ℓ k := Nat.one_le_pow _ _ hp.pos
  have hcast : (2 : ℂ) * (ℓ : ℂ) ^ k * (expN p ℓ k : ℂ) = (p : ℂ) ^ eTot ℓ k - 1 := by
    exact_mod_cast (by
      rw [hmul, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one] :
      ((2 * ℓ ^ k * expN p ℓ k : ℕ) : ℂ) = (p : ℂ) ^ eTot ℓ k - 1)
  rw [eq_div_iff hne]
  linear_combination hcast

/-- Complex division form $2 \ell N = (p^e - 1) / \ell^{k - 1}$. -/
theorem two_mul_ell_mul_expN_eq_div {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    (2 : ℂ) * (ℓ : ℂ) * (expN p ℓ k : ℂ) = ((p : ℂ) ^ eTot ℓ k - 1) / (ℓ : ℂ) ^ (k - 1) := by
  have hne : (ℓ : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne_zero)
  have hneℓ : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hpow : (ℓ : ℂ) ^ k = (ℓ : ℂ) * (ℓ : ℂ) ^ (k - 1) := by
    exact_mod_cast pow_pred_eq_mul hk
  rw [show (2 : ℂ) * (ℓ : ℂ) * (expN p ℓ k : ℂ) = (ℓ : ℂ) * ((2 : ℂ) * (expN p ℓ k : ℂ)) by
      ring,
    two_mul_expN_eq_div hp hp2 hℓ hℓ2 hpℓ hk hord, hpow]
  field_simp [hne, hneℓ]

/-- Complex division form $N = (p^e - 1) / (2 \ell^k)$. -/
theorem expN_eq_div {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    (expN p ℓ k : ℂ) = ((p : ℂ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℂ) ^ k) := by
  have h2 := two_mul_expN_eq_div hp hp2 hℓ hℓ2 hpℓ hk hord
  have hne : (ℓ : ℂ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hℓ.ne_zero)
  calc (expN p ℓ k : ℂ) = ((2 : ℂ) * (expN p ℓ k : ℂ)) / 2 := by ring
    _ = (((p : ℂ) ^ eTot ℓ k - 1) / (ℓ : ℂ) ^ k) / 2 := by rw [h2]
    _ = ((p : ℂ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℂ) ^ k) := by field_simp [hne]

/-- Complex division form $\ell N = (p^e - 1) / (2 \ell^{k - 1})$. -/
theorem ell_mul_expN_eq_div {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    (ℓ : ℂ) * (expN p ℓ k : ℂ) = ((p : ℂ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℂ) ^ (k - 1)) := by
  have h2 := two_mul_ell_mul_expN_eq_div hp hp2 hℓ hℓ2 hpℓ hk hord
  have hne : (ℓ : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne_zero)
  calc (ℓ : ℂ) * (expN p ℓ k : ℂ) = ((2 : ℂ) * (ℓ : ℂ) * (expN p ℓ k : ℂ)) / 2 := by ring
    _ = (((p : ℂ) ^ eTot ℓ k - 1) / (ℓ : ℂ) ^ (k - 1)) / 2 := by rw [h2]
    _ = ((p : ℂ) ^ eTot ℓ k - 1) / (2 * (ℓ : ℂ) ^ (k - 1)) := by field_simp [hne]

/-- Complex square-root identity $\sqrt{p^e} = p^{e/2}$ for even $e = \phi(\ell^k)$. -/
theorem real_sqrt_pow_eTot {p ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) = (p : ℂ) ^ eHalf ℓ k := by
  have hsq : (p : ℝ) ^ eTot ℓ k = ((p : ℝ) ^ eHalf ℓ k) ^ 2 := by
    rw [← pow_mul, mul_comm, two_mul_eHalf hℓ hℓ2 hk]
  rw [hsq, Real.sqrt_sq (by positivity)]
  push_cast
  rfl

/-- Complex division form $s = (\sqrt{p^e} + 1) / (2 \ell^k)$. -/
theorem sParam_eq_sqrt_div {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    (sParam p ℓ k : ℂ) = ((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k) := by
  rw [real_sqrt_pow_eTot hℓ hℓ2 hk]
  have hne : (2 : ℂ) * (ℓ : ℂ) ^ k ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero k (Nat.cast_ne_zero.mpr hℓ.ne_zero))
  have hcast : (2 : ℂ) * (ℓ : ℂ) ^ k * (sParam p ℓ k : ℂ) = (p : ℂ) ^ eHalf ℓ k + 1 := by
    exact_mod_cast two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord
  rw [eq_div_iff hne]
  linear_combination hcast

/-- Complex division form $\ell s = (\sqrt{p^e} + 1) / (2 \ell^{k - 1})$. -/
theorem ell_mul_sParam_eq_sqrt_div {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    (ℓ : ℂ) * (sParam p ℓ k : ℂ) =
      ((Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) + 1) / (2 * (ℓ : ℂ) ^ (k - 1)) := by
  rw [sParam_eq_sqrt_div hp hp2 hℓ hℓ2 hpℓ hk hord]
  have hpow : (ℓ : ℂ) ^ k = (ℓ : ℂ) * (ℓ : ℂ) ^ (k - 1) := by
    exact_mod_cast pow_pred_eq_mul hk
  have hne1 : (ℓ : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne_zero)
  have hne2 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  rw [hpow]
  field_simp [hne1, hne2]

end Helpers

/-! ### 2. Order, Half-Power Sign, and Trace of `ξ^i` -/

section RootTrace

/-- Exact multiplicative order $\mathrm{ord}(\xi) = 2\ell^k$ for $\xi = \alpha^N$. -/
theorem xiElem_orderOf {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) :
    orderOf (xiElem p ℓ k α) = 2 * ℓ ^ k := by
  have hp : p.Prime := Fact.out
  have hord_α := orderOf_primitive_eq hp hp2 hℓ hℓ2 hpℓ hk hord hcard hα
  have hNpos := expN_pos hp hp2 hℓ hℓ2 hpℓ hk hord
  rw [xiElem_def, orderOf_pow, hord_α,
    Nat.gcd_eq_right (dvd_mul_left (expN p ℓ k) (2 * ℓ ^ k)),
    Nat.mul_div_cancel _ hNpos]

/-- Half-order identity $\xi^{\ell^k} = -1$ in $\mathbb{F}_q$. -/
theorem xiElem_pow_lk {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) :
    (xiElem p ℓ k α : Fq) ^ (ℓ ^ k) = -1 := by
  have hp : p.Prime := Fact.out
  have hsq : ((xiElem p ℓ k α : Fq) ^ (ℓ ^ k)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm (ℓ ^ k) 2,
      xiElem_val_pow_two_mul_pow hp hp2 hℓ hℓ2 hpℓ hk hord hcard α]
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exfalso
    have hunit : xiElem p ℓ k α ^ (ℓ ^ k) = 1 :=
      Units.ext (by simpa [Units.val_pow_eq_pow_val] using h1)
    have hdvd : orderOf (xiElem p ℓ k α) ∣ ℓ ^ k := orderOf_dvd_of_pow_eq_one hunit
    rw [xiElem_orderOf hp2 hℓ hℓ2 hpℓ hk hord hcard hα] at hdvd
    have hle := Nat.le_of_dvd (Nat.pow_pos hℓ.pos) hdvd
    have hpos : 0 < ℓ ^ k := Nat.pow_pos hℓ.pos
    omega
  · exact hm1

private lemma xi_geom_sum {Fq : Type*} [Field Fq] {ξ : Fq} {M d m i : ℕ}
    (hord : orderOf ξ = M) (hd : 0 < d) (hm : d * m = M) :
    (∑ s ∈ range m, ξ ^ (i * (d * s))) = if m ∣ i then (m : Fq) else 0 := by
  have hpow_M : ξ ^ M = 1 := by rw [← hord]; exact pow_orderOf_eq_one ξ
  let r : Fq := ξ ^ (i * d)
  have hrewrite : (∑ s ∈ range m, ξ ^ (i * (d * s))) = ∑ s ∈ range m, r ^ s := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← mul_assoc, pow_mul]
  rw [hrewrite]
  have hrm : r ^ m = 1 := by
    dsimp [r]
    rw [← pow_mul, mul_assoc, hm, mul_comm, pow_mul, hpow_M, one_pow]
  have hr_iff : r = 1 ↔ m ∣ i := by
    dsimp [r]
    rw [orderOf_dvd_iff_pow_eq_one.symm, hord, ← hm]
    constructor
    · intro h
      exact Nat.dvd_of_mul_dvd_mul_left hd (by simpa [mul_comm d m, mul_comm i d] using h)
    · intro h
      rw [mul_comm i d]
      exact Nat.mul_dvd_mul_left d h
  split_ifs with hdiv
  · rw [hr_iff.mpr hdiv]
    simp
  · have hr1 : r ≠ 1 := fun h ↦ hdiv (hr_iff.mp h)
    have hgeom := mul_geom_sum r m
    rw [hrm, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hr1)

private lemma coprime_two_mul_pow_iff {ℓ k t : ℕ} (hℓ : ℓ.Prime) (hk : 0 < k) :
    Nat.Coprime t (2 * ℓ ^ k) ↔ ¬ 2 ∣ t ∧ ¬ ℓ ∣ t := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro h2
      have h2' : 2 ∣ Nat.gcd t (2 * ℓ ^ k) := Nat.dvd_gcd h2 (dvd_mul_right 2 _)
      rw [h] at h2'
      omega
    · intro hℓd
      have hℓ' : ℓ ∣ Nat.gcd t (2 * ℓ ^ k) :=
        Nat.dvd_gcd hℓd (dvd_mul_of_dvd_right (dvd_pow_self ℓ hk.ne') 2)
      rw [h] at hℓ'
      exact hℓ.not_dvd_one hℓ'
  · rintro ⟨h2, hℓd⟩
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.mul_right
      ((hℓ.coprime_iff_not_dvd.mpr hℓd).symm.pow_right k)

private lemma sum_filter_dvd_range_eq {Fq : Type*} [AddCommMonoid Fq]
    {M d m : ℕ} (hd : 0 < d) (hm : d * m = M) (g : ℕ → Fq) :
    (∑ t ∈ (range M).filter (fun t ↦ d ∣ t), g t) = ∑ s ∈ range m, g (d * s) := by
  refine Finset.sum_bij (fun t _ ↦ t / d) (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
    (fun s hs ↦ ?_) (fun t ht ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at ht
    rw [Finset.mem_range]
    exact Nat.div_lt_of_lt_mul (by rw [hm]; exact ht.1)
  · simp only [Finset.mem_filter] at ht₁ ht₂
    rw [← Nat.mul_div_cancel' ht₁.2, ← Nat.mul_div_cancel' ht₂.2, h]
  · simp only [Finset.mem_range] at hs
    refine ⟨d * s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right d s⟩,
      Nat.mul_div_cancel_left s hd⟩
    rw [← hm]
    exact Nat.mul_lt_mul_of_pos_left hs hd
  · simp only [Finset.mem_filter] at ht
    rw [Nat.mul_div_cancel' ht.2]

private lemma sum_coprime_incl_excl {Fq : Type*} [AddCommGroup Fq]
    {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (g : ℕ → Fq) :
    (∑ t ∈ (range (2 * ℓ ^ k)).filter (fun t ↦ Nat.Coprime t (2 * ℓ ^ k)), g t) =
      (∑ t ∈ range (2 * ℓ ^ k), g t) +
        (∑ t ∈ (range (2 * ℓ ^ k)).filter (fun t ↦ 2 * ℓ ∣ t), g t) -
        (∑ t ∈ (range (2 * ℓ ^ k)).filter (fun t ↦ 2 ∣ t), g t) -
        (∑ t ∈ (range (2 * ℓ ^ k)).filter (fun t ↦ ℓ ∣ t), g t) := by
  have hcop2ℓ : Nat.Coprime 2 ℓ := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    intro h; exact hℓ2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hℓ).mp h).symm
  have h1 : ∀ t, Nat.Coprime t (2 * ℓ ^ k) ↔ ¬ 2 ∣ t ∧ ¬ ℓ ∣ t :=
    fun _ ↦ coprime_two_mul_pow_iff hℓ hk
  have h2 : ∀ t, 2 * ℓ ∣ t ↔ 2 ∣ t ∧ ℓ ∣ t := fun _ ↦
    ⟨fun h ↦ ⟨dvd_trans (dvd_mul_right 2 ℓ) h, dvd_trans (dvd_mul_left ℓ 2) h⟩,
      fun ⟨h2d, hℓd⟩ ↦ hcop2ℓ.mul_dvd_of_dvd_of_dvd h2d hℓd⟩
  have hpw : ∀ t ∈ range (2 * ℓ ^ k),
      (if Nat.Coprime t (2 * ℓ ^ k) then g t else 0) +
        (if 2 ∣ t then g t else 0) + (if ℓ ∣ t then g t else 0) =
      g t + (if 2 * ℓ ∣ t then g t else 0) := by
    intro t _
    by_cases hd2 : 2 ∣ t <;> by_cases hdℓ : ℓ ∣ t <;>
      simp [h1, h2, hd2, hdℓ]
  have hsum := Finset.sum_congr rfl hpw
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum
  rw [add_right_comm (∑ t ∈ (range (2 * ℓ ^ k)).filter (fun t ↦ Nat.Coprime t (2 * ℓ ^ k)), g t)]
    at hsum
  exact eq_sub_of_add_eq (eq_sub_of_add_eq hsum)

private lemma algebraMap_trace_zmod_eq_sum_pow_inst {p ℓ k : ℕ} [Fact p.Prime] {Fq : Type*}
    [Field Fq] [Fintype Fq] [CharP Fq p] [instA : Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) (x : Fq) :
    algebraMap (ZMod p) Fq (Algebra.trace (ZMod p) Fq x) =
      ∑ j ∈ range (eTot ℓ k), x ^ (p ^ j) := by
  have hfin := finrank_zmod_eq_eTot (p := p) (ℓ := ℓ) (k := k) hcard
  have hsub : instA = ZMod.algebra Fq p := Subsingleton.elim _ _
  subst hsub
  rw [← hfin]
  exact FiniteField.algebraMap_trace_zmod_eq_sum_pow p x

/-- Explicit evaluation of the trace $\mathrm{Tr}_1^e(\xi^i)$ over $\mathbb{F}_p$ for
$i \in P = \{0, \dots, 2\ell^k - 1\}$. -/
theorem trace_xiElem_pow {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [CharP Fq p] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) {i : ℕ} (hi : i ∈ PSet ℓ k) :
    Algebra.trace (ZMod p) Fq ((xiElem p ℓ k α : Fq) ^ i) =
      if i = 0 then (((ℓ - 1) * ℓ ^ (k - 1) : ℕ) : ZMod p)
      else if i = ℓ ^ k then -(((ℓ - 1) * ℓ ^ (k - 1) : ℕ) : ZMod p)
      else if i ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then -((ℓ ^ (k - 1) : ℕ) : ZMod p)
      else if i ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then ((ℓ ^ (k - 1) : ℕ) : ZMod p)
      else 0 := by
  have hp : p.Prime := Fact.out
  apply (algebraMap (ZMod p) Fq).injective
  rw [algebraMap_trace_zmod_eq_sum_pow_inst hcard ((xiElem p ℓ k α : Fq) ^ i)]
  set M := 2 * ℓ ^ k
  have hMpos : 0 < M := Nat.mul_pos two_pos (Nat.pow_pos hℓ.pos)
  have : NeZero M := ⟨hMpos.ne'⟩
  have hξ_ord_u : orderOf (xiElem p ℓ k α) = M :=
    xiElem_orderOf hp2 hℓ hℓ2 hpℓ hk hord hcard hα
  have hξ_ord : orderOf (xiElem p ℓ k α : Fq) = M := by rw [orderOf_units, hξ_ord_u]
  have hξ_powM : (xiElem p ℓ k α : Fq) ^ M = 1 :=
    xiElem_val_pow_two_mul_pow hp hp2 hℓ hℓ2 hpℓ hk hord hcard α
  have hcop : Nat.Coprime p M := coprime_p_two_mul_pow hp hp2 hℓ hpℓ
  let u₀ : (ZMod M)ˣ := ZMod.unitOfCoprime p hcop
  have hu₀_ord : orderOf u₀ = eTot ℓ k := by
    rw [← orderOf_units]; simpa [u₀] using hord
  have hinj : Set.InjOn (fun j ↦ u₀ ^ j) (range (eTot ℓ k)) := fun j₁ hj₁ j₂ hj₂ heq ↦
    pow_inj_on_lt_orderOf (hu₀_ord ▸ Finset.mem_range.mp hj₁)
      (hu₀_ord ▸ Finset.mem_range.mp hj₂) heq
  have hS_univ : (range (eTot ℓ k)).image (fun j ↦ u₀ ^ j) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, ZMod.card_units_eq_totient,
      totient_two_mul_pow hℓ hℓ2]
  have hsum_u : (∑ j ∈ range (eTot ℓ k), ((xiElem p ℓ k α : Fq) ^ i) ^ (p ^ j)) =
      ∑ u : (ZMod M)ˣ, (xiElem p ℓ k α : Fq) ^ (i * (u : ZMod M).val) := by
    have hterm : ∀ j ∈ range (eTot ℓ k),
        ((xiElem p ℓ k α : Fq) ^ i) ^ (p ^ j) =
          (xiElem p ℓ k α : Fq) ^ (i * ((u₀ ^ j : (ZMod M)ˣ) : ZMod M).val) := by
      intro j _
      have hmod : (i * ((u₀ ^ j : (ZMod M)ˣ) : ZMod M).val) % M = (i * p ^ j) % M := by
        rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]
        dsimp only [u₀]
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val,
          ZMod.coe_unitOfCoprime, Nat.cast_mul, Nat.cast_pow]
      rw [← pow_mul, pow_eq_pow_mod hξ_powM (i * p ^ j),
        pow_eq_pow_mod hξ_powM (i * ((u₀ ^ j : (ZMod M)ˣ) : ZMod M).val), hmod]
    rw [Finset.sum_congr rfl hterm]
    symm
    rw [← hS_univ]
    exact Finset.sum_image (fun x hx y hy hxy ↦ hinj hx hy hxy)
  have hsum_cop : (∑ u : (ZMod M)ˣ, (xiElem p ℓ k α : Fq) ^ (i * (u : ZMod M).val)) =
      ∑ t ∈ (range M).filter (fun t ↦ Nat.Coprime t M), (xiElem p ℓ k α : Fq) ^ (i * t) := by
    refine Finset.sum_bij (fun u _ ↦ (u : ZMod M).val) (fun u _ ↦ ?_)
      (fun u₁ _ u₂ _ h ↦ Units.ext (ZMod.val_injective M h)) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at ht
      refine ⟨ZMod.unitOfCoprime t ht.2, Finset.mem_univ _, ?_⟩
      change ((t : ZMod M)).val = t
      exact ZMod.val_natCast_of_lt ht.1
  rw [hsum_u, hsum_cop, sum_coprime_incl_excl hℓ hℓ2 hk]
  have hM1 : 1 * M = M := one_mul M
  have hM2 : 2 * ℓ ^ k = M := rfl
  have hMℓ : ℓ * (2 * ℓ ^ (k - 1)) = M := by dsimp [M]; rw [pow_pred_eq_mul hk]; ring
  have hM2ℓ : (2 * ℓ) * ℓ ^ (k - 1) = M := by dsimp [M]; rw [pow_pred_eq_mul hk]; ring
  have hS1 : (∑ t ∈ range M, (xiElem p ℓ k α : Fq) ^ (i * t)) =
      if M ∣ i then (M : Fq) else 0 := by
    have h1 := sum_filter_dvd_range_eq (hd := one_pos) (hm := hM1)
      (fun t ↦ (xiElem p ℓ k α : Fq) ^ (i * t))
    simp only [one_dvd, Finset.filter_true] at h1
    rw [h1]
    exact xi_geom_sum hξ_ord one_pos hM1
  have hS2 : (∑ t ∈ (range M).filter (fun t ↦ 2 ∣ t), (xiElem p ℓ k α : Fq) ^ (i * t)) =
      if ℓ ^ k ∣ i then ((ℓ ^ k : ℕ) : Fq) else 0 := by
    rw [sum_filter_dvd_range_eq (hd := two_pos) (hm := hM2)]
    exact xi_geom_sum hξ_ord two_pos hM2
  have hSℓ : (∑ t ∈ (range M).filter (fun t ↦ ℓ ∣ t), (xiElem p ℓ k α : Fq) ^ (i * t)) =
      if 2 * ℓ ^ (k - 1) ∣ i then ((2 * ℓ ^ (k - 1) : ℕ) : Fq) else 0 := by
    rw [sum_filter_dvd_range_eq (hd := hℓ.pos) (hm := hMℓ)]
    exact xi_geom_sum hξ_ord hℓ.pos hMℓ
  have hS2ℓ :
      (∑ t ∈ (range M).filter (fun t ↦ 2 * ℓ ∣ t), (xiElem p ℓ k α : Fq) ^ (i * t)) =
      if ℓ ^ (k - 1) ∣ i then ((ℓ ^ (k - 1) : ℕ) : Fq) else 0 := by
    rw [sum_filter_dvd_range_eq (hd := Nat.mul_pos two_pos hℓ.pos) (hm := hM2ℓ)]
    exact xi_geom_sum hξ_ord (Nat.mul_pos two_pos hℓ.pos) hM2ℓ
  rw [hS1, hS2, hSℓ, hS2ℓ]
  have hilt : i < 2 * ℓ ^ k := mem_PSet_iff.mp hi
  have hpow_pos : 0 < ℓ ^ k := Nat.pow_pos hℓ.pos
  have hkpos : 0 < ℓ ^ (k - 1) := Nat.pow_pos hℓ.pos
  by_cases hi0 : i = 0
  · subst hi0
    simp only [dvd_zero, ↓reduceIte, map_natCast]
    have hle1 : ℓ ^ (k - 1) ≤ ℓ ^ k := by
      rw [pow_pred_eq_mul hk]; exact Nat.le_mul_of_pos_left _ hℓ.pos
    have heq_nat : 2 * ℓ ^ k + ℓ ^ (k - 1) =
        (ℓ - 1) * ℓ ^ (k - 1) + ℓ ^ k + 2 * ℓ ^ (k - 1) := by
      rw [Nat.sub_mul, one_mul, ← pow_pred_eq_mul hk]; omega
    have heq_fq : ((2 * ℓ ^ k + ℓ ^ (k - 1) : ℕ) : Fq) =
        (((ℓ - 1) * ℓ ^ (k - 1) + ℓ ^ k + 2 * ℓ ^ (k - 1) : ℕ) : Fq) :=
      congrArg Nat.cast heq_nat
    dsimp only [M]
    push_cast at heq_fq ⊢
    linear_combination heq_fq
  · have hnM : ¬ M ∣ i := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi0) hilt
    by_cases hilk : i = ℓ ^ k
    · subst hilk
      have hndvd : ¬ 2 * ℓ ^ (k - 1) ∣ ℓ ^ k := by
        rw [pow_pred_eq_mul hk]
        intro h
        have h2d : 2 ∣ ℓ * ℓ ^ (k - 1) := dvd_trans (dvd_mul_right 2 _) h
        rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h2d with h2ℓ | h2pow
        · exact hℓ2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hℓ).mp h2ℓ).symm
        · exact hℓ2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hℓ).mp
            (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2pow)).symm
      have hdvd_k : ℓ ^ (k - 1) ∣ ℓ ^ k := by rw [pow_pred_eq_mul hk]; exact dvd_mul_left _ _
      simp only [hi0, ↓reduceIte, hnM, dvd_refl, hndvd, hdvd_k, zero_add, sub_zero,
        map_neg, map_natCast]
      have heq_nat : (ℓ - 1) * ℓ ^ (k - 1) + ℓ ^ (k - 1) = ℓ ^ k := by
        calc (ℓ - 1) * ℓ ^ (k - 1) + ℓ ^ (k - 1)
            = ((ℓ - 1) + 1) * ℓ ^ (k - 1) := by ring
          _ = ℓ * ℓ ^ (k - 1) := by rw [Nat.sub_add_cancel hℓ.one_lt.le]
          _ = ℓ ^ k := (pow_pred_eq_mul hk).symm
      have heq_fq : (((ℓ - 1) * ℓ ^ (k - 1) + ℓ ^ (k - 1) : ℕ) : Fq) = ((ℓ ^ k : ℕ) : Fq) :=
        congrArg Nat.cast heq_nat
      push_cast at heq_fq ⊢
      linear_combination heq_fq
    · have hnlk : ¬ ℓ ^ k ∣ i := by
        rintro ⟨q, rfl⟩
        have hq0 : q ≠ 0 := by intro h; subst h; simp at hi0
        have hq2 : q < 2 := by nlinarith
        have : q = 1 := by omega
        subst this; simp at hilk
      by_cases hi3 : i ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k
      · have h2k : 2 * ℓ ^ (k - 1) ∣ i :=
          ((P1Part3_union_P3Part3_iff hℓ hℓ2 hk).mp hi3).2.2.2
        have hkdiv : ℓ ^ (k - 1) ∣ i := dvd_trans (dvd_mul_left _ 2) h2k
        simp only [hi0, hilk, hi3, hnM, hnlk, h2k, hkdiv, ↓reduceIte, map_neg, map_natCast]
        push_cast; ring
      · have hn2k : ¬ 2 * ℓ ^ (k - 1) ∣ i := fun h ↦
          hi3 ((P1Part3_union_P3Part3_iff hℓ hℓ2 hk).mpr ⟨hilt, hi0, hilk, h⟩)
        by_cases hi2 : i ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k
        · have hkdiv : ℓ ^ (k - 1) ∣ i :=
            ((P1Part2_union_P3Part2_iff hℓ hℓ2 hk).mp hi2).2.2.2.1
          simp only [hi0, hilk, hi3, hi2, hnM, hnlk, hn2k, hkdiv, ↓reduceIte, map_natCast]
          ring
        · have hk_odd : Nat.Coprime 2 (ℓ ^ (k - 1)) :=
            Nat.Coprime.pow_right _ (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
              hℓ2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hℓ).mp h).symm)
          have hnkdiv : ¬ ℓ ^ (k - 1) ∣ i := fun hkdiv ↦
            hi2 ((P1Part2_union_P3Part2_iff hℓ hℓ2 hk).mpr ⟨hilt, hi0, hilk, hkdiv,
              fun h2 ↦ hn2k (hk_odd.mul_dvd_of_dvd_of_dvd h2 hkdiv)⟩)
          simp only [hi0, hilk, hi3, hi2, hnM, hnlk, hn2k, hnkdiv, ↓reduceIte, map_zero]
          ring

end RootTrace

end Papers.arxiv_2510_25578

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

public import Papers.arxiv_2510_25578.Bent
public import Papers.arxiv_2510_25578.Partitions

import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2510_25578.Cyclotomic
import Papers.arxiv_2510_25578.RootTrace
import Papers.arxiv_2510_25578.WeilSumIdentities
import Papers.arxiv_2510_25578.WSums

/-!
# Defining Set Size and Zero-Coordinate Counts for `D'` (Lemmas `LX1` and `LX2`)

Formalizes `card_definingSetD2` (`LX1`), `countCodewordZero2_eq_wSum_bridge` (`EQ17`),
quadratic-character Weil sums (`EQ18`, `EQ21`), and all four parts of Lemma `LX2`
(`countCodewordZero2_*`) from `main.tex` (Section 4, L988–1198).

## Main declarations

* `sum_erase_zero_stdAddChar_sq_mul`, `sum_erase_zero_quadraticChar_mul_stdAddChar_mul`,
  `sum_erase_zero_quadraticChar_mul_xiSum`, `sum_erase_zero_quadraticChar_mul_weilSum_zero`,
  `sum_erase_zero_quadraticChar_mul_weilSum_ne_zero`: character sums (`EQ18`, `EQ21`).
* `card_definingSetD2`, `card_definingSetD2_div`, `card_definingSetD2_pos`: `|D'|` (`LX1`).
* `countCodewordZero2_eq_wSum_bridge`: shared bridge (`EQ17`).
* `countCodewordZero2_fStar_zero_delta_zero`, `countCodewordZero2_fStar_zero_delta_ne_zero`,
  `countCodewordZero2_fStar_ne_zero_delta_zero`,
  `countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_one_mod_four_one`,
  `countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_ne_one_mod_four_one`,
  `countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_one_mod_four_three`,
  `countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_ne_one_mod_four_three` (`*_div`,
  `*_of_even_sParam`): all four parts of `LX2`, including the exact `(-1)^s` sign repair.

## Source correspondence & formalization notes

* `main.tex` Section 4: Lemma 11 (`EQ13`),
  Lemma 12 (`EQ17`, `EQ20`, `EQ16`, `EQ18`, `EQ19`, `EQ21`).
* In `LX2(4)` ($p \equiv 3 \pmod 4$, $\ell \not\equiv 1 \pmod p$), the true signs carry
  $(-1)^s$ where $s = (p^{e/2} + 1)/(2\ell^k)$; `*_of_even_sParam` gives the even-$s$ case.
* In `LX2(3)` and `LX2(4)` ($\ell \equiv 1 \pmod p, p \equiv 1 \pmod 4$), the text prints
  $f^*(a)$ for $f^*(\gamma)$.
-/

public section

namespace Papers.arxiv_2510_25578

open Finset

/-! ### 1. Private Arithmetic, Character, and Partition Helpers -/

section PrivateHelpers

private lemma quadraticChar_neg_one_eq_pow {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (quadraticChar (ZMod p) (-1) : ℤ) = (-1 : ℤ) ^ ((p - 1) / 2) := by
  rw [quadraticChar_neg_one (by simpa [ZMod.ringChar_zmod_n] using hp2), ZMod.card]
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
  · rw [show (p : ZMod 4) = 1 by rw [← ZMod.natCast_mod, h1, Nat.cast_one],
      show ZMod.χ₄ 1 = 1 by decide, (Nat.even_iff.mpr (by omega)).neg_one_pow]
  · rw [show (p : ZMod 4) = 3 by rw [← ZMod.natCast_mod, h3]; rfl,
      show ZMod.χ₄ 3 = -1 by decide, (Nat.odd_iff.mpr (by omega)).neg_one_pow]

private lemma qChar_neg_one_mod4_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    quadraticChar (ZMod p) (-1) = 1 := by
  rw [quadraticChar_neg_one_eq_pow (fun h ↦ by omega)]
  exact (Nat.even_iff.mpr (by omega : ((p - 1) / 2) % 2 = 0)).neg_one_pow

private lemma qChar_neg_one_mod4_three {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    quadraticChar (ZMod p) (-1) = -1 := by
  rw [quadraticChar_neg_one_eq_pow (fun h ↦ by omega)]
  exact (Nat.odd_iff.mpr (by omega : ((p - 1) / 2) % 2 = 1)).neg_one_pow

private lemma sqrtPStar_sq_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    sqrtPStar p ^ 2 = (quadraticChar (ZMod p) (-1) : ℂ) * (p : ℂ) := by
  rw [sqrtPStar_sq, pStar_def, ← quadraticChar_neg_one_eq_pow hp2]; push_cast; rfl

private lemma sqrtPStar_pow_eTot_eq {p ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    sqrtPStar p ^ eTot ℓ k = (p : ℂ) * (spsDivP p ℓ k : ℂ) := by
  rw [sqrtPStar_even_pow (even_eTot hℓ hℓ2 hk), ← eHalf_def, ← p_mul_spsDivP hℓ hℓ2 hk,
    Int.cast_mul, Int.cast_natCast]

private lemma zmod_eTot_eq_zero_of_mod_eq_one {p ℓ k : ℕ} (hℓ : ℓ.Prime) (hk : 0 < k)
    (hmod : ℓ % p = 1) : (eTot ℓ k : ZMod p) = 0 := by
  rw [eTot_eq hℓ hk, Nat.cast_mul, Nat.cast_sub hℓ.one_lt.le, Nat.cast_one,
    show (ℓ : ZMod p) = 1 by rw [← ZMod.natCast_mod, hmod, Nat.cast_one], sub_self, zero_mul]

private lemma zmod_pow_pred_eq_one_of_mod_eq_one {p ℓ k : ℕ} (hmod : ℓ % p = 1) :
    ((ℓ ^ (k - 1) : ℕ) : ZMod p) = 1 := by
  rw [Nat.cast_pow, show (ℓ : ZMod p) = 1 by rw [← ZMod.natCast_mod, hmod, Nat.cast_one], one_pow]

private lemma zmod_ell_pow_cast {p ℓ k : ℕ} :
    ((ℓ : ZMod p) ^ (k - 1)) = ((ℓ ^ (k - 1) : ℕ) : ZMod p) := (Nat.cast_pow _ _).symm

private lemma sum_erase_zero_quadraticChar {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ z ∈ Finset.univ.erase (0 : ZMod p), (quadraticChar (ZMod p) z : ℂ) = 0 := by
  have h0 := quadraticChar_sum_zero (by simpa [ZMod.ringChar_zmod_n] using hp2 :
    ringChar (ZMod p) ≠ 2)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), quadraticChar_zero, zero_add]
    at h0
  exact_mod_cast (by simpa [← Int.cast_sum] using congrArg (Int.cast (R := ℂ)) h0 :
    (∑ z ∈ Finset.univ.erase (0 : ZMod p), (quadraticChar (ZMod p) z : ℂ)) = 0)

private lemma sum_stdAddChar_trace_mul {p : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq] (a : Fq) :
    ∑ x : Fq, ZMod.stdAddChar (Algebra.trace (ZMod p) Fq (a * x)) =
      if a = 0 then (Fintype.card Fq : ℂ) else 0 := by
  simp_rw [← stdAddChar_eq_zmod_trace, mul_comm a]
  simpa using AddChar.sum_mulShift a (AddChar.FiniteField.isPrimitive_stdAddChar Fq)

private lemma sum_zmod_stdAddChar_mul {p : ℕ} [Fact p.Prime] (u : ZMod p) :
    ∑ z : ZMod p, ZMod.stdAddChar (z * u) = if u = 0 then (p : ℂ) else 0 := by
  simpa [ZMod.card, AddChar.mulShift_apply] using
    AddChar.sum_mulShift u (ZMod.isPrimitive_stdAddChar p)

private lemma ell_pow_pred_c {ℓ k : ℕ} (hk : 0 < k) :
    (ℓ : ℂ) ^ k = (ℓ : ℂ) * (ℓ : ℂ) ^ (k - 1) := by
  exact_mod_cast (show ℓ ^ k = ℓ * ℓ ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk])

private lemma eTot_ge_two {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) : 2 ≤ eTot ℓ k := by
  have := two_mul_eHalf hℓ hℓ2 hk; have := eHalf_pos hℓ hℓ2 hk; omega

private lemma p_sq_mul_sub_two {p ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    (p : ℂ) ^ (2 * eTot ℓ k) = (p : ℂ) ^ 2 * (p : ℂ) ^ (2 * eTot ℓ k - 2) := by
  have he2 : 2 ≤ 2 * eTot ℓ k := by have := eTot_ge_two hℓ hℓ2 hk; omega
  rw [← pow_add, Nat.add_sub_cancel' he2]

private lemma p_pow_eTot_eq_sq {p ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    (p : ℂ) ^ eTot ℓ k = ((p : ℂ) ^ eHalf ℓ k) ^ 2 := by
  rw [← pow_mul, mul_comm, two_mul_eHalf hℓ hℓ2 hk]

private lemma q_sq_div_p {p ℓ k : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    ((p : ℂ) ^ eTot ℓ k) ^ 2 / (p : ℂ) = (p : ℂ) ^ (2 * eTot ℓ k - 1) := by
  have he1 : 1 ≤ 2 * eTot ℓ k := by have := eTot_ge_two hℓ hℓ2 hk; omega
  rw [← pow_mul, mul_comm (eTot ℓ k) 2]; nth_rw 1 [← Nat.sub_add_cancel he1, pow_succ]
  field_simp [Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero]

private lemma q_sq_div_p_sq {p ℓ k : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    ((p : ℂ) ^ eTot ℓ k) ^ 2 / (p : ℂ) ^ 2 = (p : ℂ) ^ (2 * eTot ℓ k - 2) := by
  rw [← pow_mul, mul_comm (eTot ℓ k) 2, p_sq_mul_sub_two hℓ hℓ2 hk]
  field_simp [Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero]

private lemma q_div_p {p ℓ k : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    (p : ℂ) ^ eTot ℓ k / (p : ℂ) = (p : ℂ) ^ (eTot ℓ k - 1) := by
  have he1 : 1 ≤ eTot ℓ k := by have := eTot_ge_two hℓ hℓ2 hk; omega
  nth_rw 1 [← Nat.sub_add_cancel he1, pow_succ]
  field_simp [Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero]

private lemma sqq_div_p {p ℓ k : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) / (p : ℂ) = (p : ℂ) ^ (eHalf ℓ k - 1) := by
  rw [real_sqrt_pow_eTot hℓ hℓ2 hk]
  nth_rw 1 [← Nat.sub_add_cancel (eHalf_pos hℓ hℓ2 hk), pow_succ]
  field_simp [Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero]

private lemma card_erase_zero_c {p : ℕ} [Fact p.Prime] :
    (#(Finset.univ.erase (0 : ZMod p)) : ℂ) = (p : ℂ) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card,
    Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one]

private lemma two_mul_pow_mul_expN_c {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    (2 : ℂ) * (ℓ : ℂ) ^ k * (expN p ℓ k : ℂ) = (p : ℂ) ^ eTot ℓ k - 1 := by
  exact_mod_cast (by
    rw [two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord,
      Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_pow, Nat.cast_one] :
    ((2 * ℓ ^ k * expN p ℓ k : ℕ) : ℂ) = (p : ℂ) ^ eTot ℓ k - 1)

private lemma pow_eHalf_eq_sParam_c {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    (p : ℂ) ^ eHalf ℓ k = 2 * (ℓ : ℂ) ^ k * (sParam p ℓ k : ℂ) - 1 := by
  have h1 : (2 : ℂ) * (ℓ : ℂ) ^ k * (sParam p ℓ k : ℂ) = (p : ℂ) ^ eHalf ℓ k + 1 := by
    exact_mod_cast two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord
  linear_combination -h1

private lemma mem_Q1_iff {ℓ k i : ℕ} :
    i ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k ↔
      i ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k ∨ i ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k := by
  simp only [Finset.mem_union]; tauto

private lemma mem_Q2_iff {ℓ k i : ℕ} :
    i ∈ ({0, ℓ ^ k} : Finset ℕ) ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k ↔
      i ∈ ({0, ℓ ^ k} : Finset ℕ) ∨ i ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k ∨
        i ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k := by
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

end PrivateHelpers

/-! ### 2. Helper Exponential Sums over `ZMod p` -/

section ZModSums

/-- Punctured quadratic Gauss sum over $\mathbb{F}_p^*$:
$\sum_{w \in \mathbb{F}_p^*} \zeta_p^{w^2 c} = \eta_1(c) \sqrt{p^*} - 1$ for $c \neq 0$. -/
theorem sum_erase_zero_stdAddChar_sq_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {c : ZMod p} (hc : c ≠ 0) :
    ∑ w ∈ Finset.univ.erase (0 : ZMod p), ZMod.stdAddChar (w ^ 2 * c) =
      (quadraticChar (ZMod p) c : ℂ) * sqrtPStar p - 1 := by
  have hfull := sum_quadratic_eq_paper (Fq := ZMod p) hp2 hc 0 0
  rw [show AddChar.FiniteField.stdAddChar (ZMod p) = ZMod.stdAddChar from
    AddChar.ext _ _ AddChar.FiniteField.stdAddChar_zmod_apply] at hfull
  have h0 : ∑ w : ZMod p, ZMod.stdAddChar (w ^ 2 * c) =
      (quadraticChar (ZMod p) c : ℂ) * sqrtPStar p := by
    rw [show ∑ w : ZMod p, ZMod.stdAddChar (w ^ 2 * c) =
        ∑ w : ZMod p, ZMod.stdAddChar (c * w ^ 2 + 0 * w + 0) from
      Finset.sum_congr rfl fun w _ ↦ by congr 1; ring, hfull, zero_pow two_ne_zero, zero_mul,
      sub_zero, AddChar.map_zero_eq_one, one_mul, gaussSum_quadraticChar_zmod_eq_sqrtPStar p hp2]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), zero_pow two_ne_zero, zero_mul,
    AddChar.map_zero_eq_one] at h0
  linear_combination h0

/-- Punctured Legendre-weighted additive character sum over $\mathbb{F}_p^*$:
$\sum_{z \in \mathbb{F}_p^*} \eta_1(z) \zeta_p^{a z} = \eta_1(a)\sqrt{p^*}$
(vanishing at $a = 0$). -/
theorem sum_erase_zero_quadraticChar_mul_stdAddChar_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a : ZMod p) :
    ∑ z ∈ Finset.univ.erase (0 : ZMod p),
        (quadraticChar (ZMod p) z : ℂ) * ZMod.stdAddChar (a * z) =
      if a = 0 then 0 else (quadraticChar (ZMod p) a : ℂ) * sqrtPStar p := by
  by_cases ha : a = 0
  · subst ha; simpa using sum_erase_zero_quadraticChar hp2
  · rw [ite_eq_right ha]
    have h1 : ∑ z ∈ Finset.univ.erase (0 : ZMod p),
          (quadraticChar (ZMod p) z : ℂ) * ZMod.stdAddChar (a * z) =
        (quadraticChar (ZMod p) a⁻¹ : ℂ) * ∑ y ∈ Finset.univ.erase (0 : ZMod p),
          (quadraticChar (ZMod p) y : ℂ) * ZMod.stdAddChar y := by
      rw [Finset.mul_sum]; refine Finset.sum_bij (fun z _ ↦ a * z)
        (fun z hz ↦ Finset.mem_erase.mpr ⟨mul_ne_zero ha (Finset.mem_erase.mp hz).1,
          Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ mul_left_cancel₀ ha h)
        (fun y hy ↦ ⟨a⁻¹ * y, Finset.mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero ha)
          (Finset.mem_erase.mp hy).1, Finset.mem_univ _⟩,
          by rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]⟩) (fun z _ ↦ by
          rw [← mul_assoc, ← Int.cast_mul, ← map_mul (quadraticChar (ZMod p)),
            ← mul_assoc a⁻¹, inv_mul_cancel₀ ha, one_mul])
    have hgs : ∑ y ∈ Finset.univ.erase (0 : ZMod p),
          (quadraticChar (ZMod p) y : ℂ) * ZMod.stdAddChar y = sqrtPStar p := by
      rw [← gaussSum_quadraticChar_zmod_eq_sqrtPStar p hp2, gaussSum,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]; simp
    have hinv : quadraticChar (ZMod p) a⁻¹ = quadraticChar (ZMod p) a := by
      have hm1 : quadraticChar (ZMod p) a⁻¹ * quadraticChar (ZMod p) a = 1 := by
        rw [← map_mul, inv_mul_cancel₀ ha, map_one]
      rcases quadraticChar_dichotomy (inv_ne_zero ha) with h | h <;>
        rcases quadraticChar_dichotomy ha with h' | h' <;> rw [h, h'] at hm1 ⊢ <;> omega
    rw [h1, hgs, hinv]

private lemma sum_erase_zero_qChar_mul_stdAddChar' {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a : ZMod p) :
    ∑ z ∈ Finset.univ.erase (0 : ZMod p),
        (quadraticChar (ZMod p) z : ℂ) * ZMod.stdAddChar (a * z) =
      (quadraticChar (ZMod p) a : ℂ) * sqrtPStar p := by
  rw [sum_erase_zero_quadraticChar_mul_stdAddChar_mul hp2 a]; by_cases ha : a = 0 <;> simp [ha]

/-- Legendre-weighted sum of $S_{2\ell^k}(z)$ over $z \in \mathbb{F}_p^*$. -/
theorem sum_erase_zero_quadraticChar_mul_xiSum {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [CharP Fq p] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) :
    ∑ z ∈ Finset.univ.erase (0 : ZMod p),
        (quadraticChar (ZMod p) z : ℂ) * xiSum p ℓ k α (algebraMap (ZMod p) Fq z) =
      (1 + (quadraticChar (ZMod p) (-1) : ℂ)) * sqrtPStar p *
        ((quadraticChar (ZMod p) (eTot ℓ k : ZMod p) : ℂ) +
          ((ℓ : ℂ) - 1) * (quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p) : ℂ)) := by
  have ht1 : (((ℓ ^ (k - 1) * (ℓ - 1) : ℕ) : ZMod p)) = (eTot ℓ k : ZMod p) := by
    rw [eTot_eq hℓ hk, mul_comm]
  rw [Finset.sum_congr rfl fun z _ ↦ show (quadraticChar (ZMod p) z : ℂ) *
        xiSum p ℓ k α (algebraMap (ZMod p) Fq z) =
      (quadraticChar (ZMod p) z : ℂ) * ZMod.stdAddChar ((eTot ℓ k : ZMod p) * z) +
        (quadraticChar (ZMod p) z : ℂ) * ZMod.stdAddChar (-(eTot ℓ k : ZMod p) * z) +
        ((ℓ - 1 : ℕ) : ℂ) * ((quadraticChar (ZMod p) z : ℂ) *
            ZMod.stdAddChar (((ℓ ^ (k - 1) : ℕ) : ZMod p) * z) +
          (quadraticChar (ZMod p) z : ℂ) *
            ZMod.stdAddChar (-((ℓ ^ (k - 1) : ℕ) : ZMod p) * z)) +
        ((2 * ℓ ^ k - 2 * ℓ : ℕ) : ℂ) * (quadraticChar (ZMod p) z : ℂ) by
    rw [xiSum_algebraMap hp2 hℓ hℓ2 hpℓ hk hord hcard hα z, ht1]; ring]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_erase_zero_qChar_mul_stdAddChar' hp2,
    sum_erase_zero_quadraticChar hp2, mul_zero, add_zero]
  have hneg : ∀ c : ZMod p, (quadraticChar (ZMod p) (-c) : ℂ) =
      (quadraticChar (ZMod p) (-1) : ℂ) * (quadraticChar (ZMod p) c : ℂ) := fun c ↦ by
    rw [show -c = (-1) * c by ring, map_mul (quadraticChar (ZMod p)), Int.cast_mul]
  rw [hneg (eTot ℓ k : ZMod p), hneg ((ℓ ^ (k - 1) : ℕ) : ZMod p),
    show ((ℓ - 1 : ℕ) : ℂ) = (ℓ : ℂ) - 1 by rw [Nat.cast_sub hℓ.one_lt.le, Nat.cast_one]]; ring

/-- Legendre-weighted sum of $S_{2\ell^k}(z, 0)$ over $z \in \mathbb{F}_p^*$ (`EQ18`). -/
theorem sum_erase_zero_quadraticChar_mul_weilSum_zero {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) :
    ∑ z ∈ Finset.univ.erase (0 : ZMod p),
        (quadraticChar (ZMod p) z : ℂ) * weilSum p ℓ k (algebraMap (ZMod p) Fq z) 0 =
      (expN p ℓ k : ℂ) * (1 + (quadraticChar (ZMod p) (-1) : ℂ)) * sqrtPStar p *
        ((quadraticChar (ZMod p) (eTot ℓ k : ZMod p) : ℂ) +
          ((ℓ : ℂ) - 1) * (quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p) : ℂ)) := by
  simp_rw [weilSum_zero_right hp2 hℓ hℓ2 hpℓ hk hord hcard _ hα, ← mul_assoc,
    mul_comm (quadraticChar (ZMod p) _ : ℂ) (expN p ℓ k : ℂ), mul_assoc, ← Finset.mul_sum,
    sum_erase_zero_quadraticChar_mul_xiSum hp2 hℓ hℓ2 hpℓ hk hord hcard hα]; ring

/-- Legendre-weighted sum of $S_{2\ell^k}(z, \delta)$ over $z \in \mathbb{F}_p^*$ for
$\delta \neq 0$ (`EQ21`), preserving the exact `(-1)^s` sign through `η₁(-1)^s`. -/
theorem sum_erase_zero_quadraticChar_mul_weilSum_ne_zero {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    {δ : Fq} (hδ : δ ≠ 0) :
    ∑ z ∈ Finset.univ.erase (0 : ZMod p),
        (quadraticChar (ZMod p) z : ℂ) * weilSum p ℓ k (algebraMap (ZMod p) Fq z) δ =
      (p : ℂ) ^ eHalf ℓ k * sqrtPStar p * (quadraticChar (ZMod p) (-1) : ℂ) ^ sParam p ℓ k *
          (quadraticChar (ZMod p)
            (Algebra.trace (ZMod p) Fq ((xiElem p ℓ k α : Fq) ^ negIndMod ℓ k α δ)) : ℂ) -
        (sParam p ℓ k : ℂ) * (1 + (quadraticChar (ZMod p) (-1) : ℂ)) * sqrtPStar p *
          ((quadraticChar (ZMod p) (eTot ℓ k : ZMod p) : ℂ) +
            ((ℓ : ℂ) - 1) * (quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p) : ℂ)) := by
  set s := sParam p ℓ k; set iδ := negIndMod ℓ k α δ
  set Tδ := Algebra.trace (ZMod p) Fq ((xiElem p ℓ k α : Fq) ^ iδ)
  have hinv := inv_pow_expN_eq_xiElem_pow_negIndMod Fact.out hp2 hℓ hℓ2 hpℓ hk hord hcard hα hδ
  rw [Finset.sum_congr rfl fun z _ ↦ show (quadraticChar (ZMod p) z : ℂ) *
        weilSum p ℓ k (algebraMap (ZMod p) Fq z) δ =
      (p : ℂ) ^ eHalf ℓ k *
          ((quadraticChar (ZMod p) z : ℂ) * ZMod.stdAddChar (((-1 : ZMod p) ^ s * Tδ) * z)) -
        (s : ℂ) * ((quadraticChar (ZMod p) z : ℂ) *
          xiSum p ℓ k α (algebraMap (ZMod p) Fq z)) by
    rw [weilSum_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα _ hδ, hinv, ← mul_assoc,
      xiSum_mul_xiElem_pow hp2 hℓ hℓ2 hpℓ hk hord hcard _ iδ,
      xiSum_neg_one_pow_mul hp2 hℓ hℓ2 hpℓ hk hord hcard hα s]
    have hchi : AddChar.FiniteField.stdAddChar Fq
        ((-1 : Fq) ^ s * algebraMap (ZMod p) Fq z * (xiElem p ℓ k α : Fq) ^ iδ) =
        ZMod.stdAddChar (((-1 : ZMod p) ^ s * Tδ) * z) := by
      rw [show (-1 : Fq) ^ s * algebraMap (ZMod p) Fq z * (xiElem p ℓ k α : Fq) ^ iδ =
          algebraMap (ZMod p) Fq ((-1 : ZMod p) ^ s * z) * (xiElem p ℓ k α : Fq) ^ iδ by
          rw [map_mul, map_pow, map_neg, map_one],
        stdAddChar_eq_zmod_trace, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
      congr 1; change ((-1 : ZMod p) ^ s * z) * Tδ = ((-1 : ZMod p) ^ s * Tδ) * z; ring
    rw [hchi]; ring]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_erase_zero_qChar_mul_stdAddChar' hp2,
    sum_erase_zero_quadraticChar_mul_xiSum hp2 hℓ hℓ2 hpℓ hk hord hcard hα,
    show (quadraticChar (ZMod p) ((-1 : ZMod p) ^ s * Tδ) : ℂ) =
      (quadraticChar (ZMod p) (-1) : ℂ) ^ s * (quadraticChar (ZMod p) Tδ : ℂ) by
      rw [map_mul (quadraticChar (ZMod p)), map_pow, Int.cast_mul, Int.cast_pow]]
  ring

end ZModSums

/-! ### 3. Defining Set Cardinality `|D'|` (Lemma `LX1`) -/

section LemmaLX1

variable {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ)
  (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq]
  [Fintype Fq] [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
  (hcard : Fintype.card Fq = p ^ eTot ℓ k)
include hp2 hℓ hℓ2 hpℓ hk hord hcard

private lemma wSum_zero_zero_add_p_sub_one :
    wSum p ℓ k (Fq := Fq) 0 0 + (p : ℂ) - 1 =
      if ℓ % p = 1 then
        (p : ℂ) ^ eTot ℓ k * ((p : ℂ) - 1) - 2 * (p : ℂ) * ((ℓ : ℂ) - 1) * (expN p ℓ k : ℂ)
      else (p : ℂ) ^ eTot ℓ k * ((p : ℂ) - 1) - 2 * (p : ℂ) * (ℓ : ℂ) * (expN p ℓ k : ℂ) := by
  have hmul := two_mul_pow_mul_expN_c Fact.out hp2 hℓ hℓ2 hpℓ hk hord
  rw [wSum_zero_zero hp2 hℓ hℓ2 hpℓ hk hord hcard]
  by_cases hmod : ℓ % p = 1
  · rw [ite_eq_left hmod, ite_eq_left hmod]; linear_combination ((p : ℂ) - 1) * hmul
  · rw [ite_eq_right hmod, ite_eq_right hmod]; rw [ell_pow_pred_c hk] at hmul
    linear_combination ((p : ℂ) - 1) * hmul

private lemma sum_zmod_definingSetD2_const {f fStar : Fq → ZMod p} {ε : ℤ}
    (hf : IsRF p f fStar ε) {z : ZMod p} (hz : z ≠ 0) :
    ∑ xy : Fq × Fq,
        ZMod.stdAddChar (z * (f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k))) =
      (ε : ℂ) * sqrtPStar p ^ eTot ℓ k * (weilSum p ℓ k (algebraMap (ZMod p) Fq z) 0 + 1) := by
  have hNpos := expN_pos Fact.out hp2 hℓ hℓ2 hpℓ hk hord
  have hsplit : ∑ xy : Fq × Fq,
        ZMod.stdAddChar (z * (f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k))) =
      (∑ x : Fq, ZMod.stdAddChar (z * f x)) *
        (∑ y : Fq, ZMod.stdAddChar (z * Algebra.trace (ZMod p) Fq (y ^ expN p ℓ k))) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [mul_add, AddChar.map_add_eq_mul]
  have hxsum : ∑ x : Fq, ZMod.stdAddChar (z * f x) = (ε : ℂ) * sqrtPStar p ^ eTot ℓ k := by
    have hm := finrank_zmod_eq_eTot hcard
    simpa [fStar_zero_eq_zero hp2 hf, hm] using sum_stdAddChar_mul_walsh_of_even hp2
      hf.isWeaklyRegularBent (hm ▸ even_eTot hℓ hℓ2 hk) hz 0
  have hysum : ∑ y : Fq, ZMod.stdAddChar (z * Algebra.trace (ZMod p) Fq (y ^ expN p ℓ k)) =
      weilSum p ℓ k (algebraMap (ZMod p) Fq z) 0 + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fq)), zero_pow hNpos.ne', map_zero,
      mul_zero, AddChar.map_zero_eq_one, weilSum_eq_sum_erase_zero, add_comm]
    congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [zero_mul, add_zero, stdAddChar_eq_zmod_trace, ← Algebra.smul_def, LinearMap.map_smul,
      smul_eq_mul]
  rw [hsplit, hxsum, hysum]

/-- Lemma `LX1`, integer form: exact cardinality of $D'$ in `ℤ`. -/
theorem card_definingSetD2 {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) :
    ((definingSetD2 p ℓ k (Fq := Fq) f).card : ℤ) =
      (p : ℤ) ^ (2 * eTot ℓ k - 1) - 1 + ε * spsDivP p ℓ k *
        (if ℓ % p = 1 then
          (p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) - 2 * (p : ℤ) * ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ)
        else (p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) - 2 * (p : ℤ) * (ℓ : ℤ) * (expN p ℓ k : ℤ)) := by
  have hp : p.Prime := Fact.out; have hNpos := expN_pos hp hp2 hℓ hℓ2 hpℓ hk hord
  have h00 : f 0 + Algebra.trace (ZMod p) Fq ((0 : Fq) ^ expN p ℓ k) = 0 := by
    rw [hf.map_zero, zero_pow hNpos.ne', map_zero, add_zero]
  have hcard_eq : ((definingSetD2 p ℓ k (Fq := Fq) f).card + 1 : ℂ) =
      (#{xy : Fq × Fq | f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k) = 0} : ℂ) := by
    norm_cast; rw [← Finset.card_insert_of_notMem (by simp [mem_definingSetD2_iff] :
      ((0 : Fq), (0 : Fq)) ∉ definingSetD2 p ℓ k (Fq := Fq) f)]
    congr 1; ext xy; simp only [Finset.mem_insert, mem_definingSetD2_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨by rintro (rfl | ⟨_, h⟩); exacts [h00, h],
      fun h ↦ if hxy : xy = (0, 0) then Or.inl hxy else Or.inr ⟨hxy, h⟩⟩
  have hsum_orth : (p : ℂ) * ((definingSetD2 p ℓ k (Fq := Fq) f).card + 1 : ℂ) =
      ∑ xy : Fq × Fq, ∑ z : ZMod p,
        ZMod.stdAddChar (z * (f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k))) := by
    rw [hcard_eq]; simp_rw [sum_zmod_stdAddChar_mul, Finset.sum_ite, Finset.sum_const, smul_zero,
      add_zero, nsmul_eq_mul, mul_comm _ (p : ℂ)]
  have hz0 : (∑ xy : Fq × Fq, ZMod.stdAddChar
      ((0 : ZMod p) * (f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k)))) =
      (p : ℂ) ^ (2 * eTot ℓ k) := by simp [Fintype.card_prod, hcard, ← pow_add, ← two_mul]
  have hsum_z : (∑ z ∈ Finset.univ.erase (0 : ZMod p), ∑ xy : Fq × Fq,
      ZMod.stdAddChar (z * (f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k)))) =
      (ε : ℂ) * sqrtPStar p ^ eTot ℓ k * (wSum p ℓ k (Fq := Fq) 0 0 + (p : ℂ) - 1) := by
    rw [Finset.sum_congr rfl fun z hz ↦ sum_zmod_definingSetD2_const hp2 hℓ hℓ2 hpℓ hk hord
        hcard hf (Finset.mem_erase.mp hz).1, ← Finset.mul_sum, Finset.sum_add_distrib,
      show ∑ z ∈ Finset.univ.erase (0 : ZMod p),
        weilSum p ℓ k (algebraMap (ZMod p) Fq z) 0 = wSum p ℓ k (Fq := Fq) 0 0 by simp [wSum_def],
      Finset.sum_const, nsmul_eq_mul, mul_one, card_erase_zero_c]; ring
  have he_ge : 1 ≤ 2 * eTot ℓ k := by have := eTot_ge_two hℓ hℓ2 hk; omega
  have hp_pow : (p : ℂ) ^ (2 * eTot ℓ k) = (p : ℂ) * (p : ℂ) ^ (2 * eTot ℓ k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel he_ge]
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), hz0, hsum_z,
    wSum_zero_zero_add_p_sub_one hp2 hℓ hℓ2 hpℓ hk hord hcard,
    sqrtPStar_pow_eTot_eq hℓ hℓ2 hk, hp_pow] at hsum_orth
  have hC := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℂ) ≠ 0)
    (by linear_combination hsum_orth :
      (p : ℂ) * ((definingSetD2 p ℓ k (Fq := Fq) f).card : ℂ) =
        (p : ℂ) * ((p : ℂ) ^ (2 * eTot ℓ k - 1) - 1 + (ε : ℂ) * (spsDivP p ℓ k : ℂ) *
          (if ℓ % p = 1 then
            (p : ℂ) ^ eTot ℓ k * ((p : ℂ) - 1) - 2 * (p : ℂ) * ((ℓ : ℂ) - 1) * (expN p ℓ k : ℂ)
          else (p : ℂ) ^ eTot ℓ k * ((p : ℂ) - 1) - 2 * (p : ℂ) * (ℓ : ℂ) * (expN p ℓ k : ℂ))))
  apply Int.cast_injective (α := ℂ); push_cast; simpa using hC

/-- Lemma `LX1`, rational division form matching the paper verbatim. -/
theorem card_definingSetD2_div {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k
    ((definingSetD2 p ℓ k (Fq := Fq) f).card : ℂ) =
      if ℓ % p = 1 then
        q ^ 2 / p - 1 + (ε : ℂ) * sqrtPStar p ^ eTot ℓ k / p *
          (q * ((p : ℂ) - 1) - (p : ℂ) * ((ℓ : ℂ) - 1) * ((q - 1) / (ℓ : ℂ) ^ k))
      else q ^ 2 / p - 1 + (ε : ℂ) * sqrtPStar p ^ eTot ℓ k / p *
          (q * ((p : ℂ) - 1) - (p : ℂ) * ((q - 1) / (ℓ : ℂ) ^ (k - 1))) := by
  intro q; have hp : p.Prime := Fact.out
  have hZ := congrArg (Int.cast (R := ℂ)) (card_definingSetD2 hp2 hℓ hℓ2 hpℓ hk hord hcard hf)
  push_cast at hZ
  rw [hZ, sqrtPStar_pow_eTot_eq hℓ hℓ2 hk, ← q_sq_div_p hℓ hℓ2 hk,
    ← two_mul_expN_eq_div hp hp2 hℓ hℓ2 hpℓ hk hord,
    ← two_mul_ell_mul_expN_eq_div hp hp2 hℓ hℓ2 hpℓ hk hord]
  dsimp only [q]; split_ifs <;> field_simp [Nat.cast_ne_zero.mpr hp.ne_zero]

/-- Nonemptiness of $D'$: $0 < |D'|$ under the standing Section 4 hypotheses. -/
theorem card_definingSetD2_pos {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) :
    0 < (definingSetD2 p ℓ k (Fq := Fq) f).card := by
  have hp : p.Prime := Fact.out; have hr := eHalf_pos hℓ hℓ2 hk
  have he := (two_mul_eHalf hℓ hℓ2 hk).symm; have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  have hsps : |spsDivP p ℓ k| = (p : ℤ) ^ (eHalf ℓ k - 1) := by
    rw [spsDivP_def, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity)]
  have hε : |ε| = 1 := by
    rcases ((isWeaklyRegularBent_def p f fStar ε).mp hf.isWeaklyRegularBent).1 with rfl | rfl <;>
      decide
  have hN_mul : 2 * (ℓ : ℤ) ^ k * (expN p ℓ k : ℤ) = (p : ℤ) ^ eTot ℓ k - 1 := by
    exact_mod_cast (by
      rw [two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord,
        Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_pow, Nat.cast_one] :
      ((2 * ℓ ^ k * expN p ℓ k : ℕ) : ℤ) = (p : ℤ) ^ eTot ℓ k - 1)
  have hB : ∀ m : ℤ, 0 ≤ m → m ≤ (ℓ : ℤ) ^ k →
      |(p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) - 2 * (p : ℤ) * m * (expN p ℓ k : ℤ)| ≤
        (p : ℤ) ^ (eTot ℓ k + 1) - p := fun m hm0 hm_le ↦ by
    have hN0 : (0 : ℤ) ≤ expN p ℓ k := Int.natCast_nonneg _
    have hm1 : 2 * m * (expN p ℓ k : ℤ) ≤ (p : ℤ) ^ eTot ℓ k - 1 := by nlinarith
    have hm2 : 0 ≤ 2 * m * (expN p ℓ k : ℤ) := by nlinarith
    have hpe : (p : ℤ) ≤ (p : ℤ) ^ eTot ℓ k :=
      (pow_one (p : ℤ)).symm.le.trans (pow_le_pow_right₀ (by omega) (by omega))
    rw [abs_le]; constructor <;>
      nlinarith [show (p : ℤ) ^ (eTot ℓ k + 1) = (p : ℤ) ^ eTot ℓ k * p by ring]
  have hℓk : (ℓ : ℤ) ≤ (ℓ : ℤ) ^ k :=
    by exact_mod_cast (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right hℓ.pos hk)
  have hZ := card_definingSetD2 hp2 hℓ hℓ2 hpℓ hk hord hcard hf
  set B := if ℓ % p = 1 then
      (p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) - 2 * (p : ℤ) * ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ)
    else (p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) - 2 * (p : ℤ) * (ℓ : ℤ) * (expN p ℓ k : ℤ)
  have hB_abs : |B| ≤ (p : ℤ) ^ (eTot ℓ k + 1) - p := by
    have hℓ0 : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.pos
    dsimp only [B]; split_ifs
    · exact hB ((ℓ : ℤ) - 1) (by omega) (by omega)
    · exact hB (ℓ : ℤ) (by omega) hℓk
  have hprod :
      |ε * spsDivP p ℓ k * B| ≤ (p : ℤ) ^ (eHalf ℓ k + eTot ℓ k) - (p : ℤ) ^ eHalf ℓ k := by
    rw [abs_mul, abs_mul, hε, one_mul, hsps]
    refine (mul_le_mul_of_nonneg_left hB_abs (by positivity)).trans_eq ?_
    rw [mul_sub, ← pow_add, ← pow_succ,
      show (eHalf ℓ k - 1) + (eTot ℓ k + 1) = eHalf ℓ k + eTot ℓ k by omega,
      Nat.sub_add_cancel hr]
  have hpow_le : (p : ℤ) ^ (eHalf ℓ k + eTot ℓ k) ≤ (p : ℤ) ^ (2 * eTot ℓ k - 1) :=
    pow_le_pow_right₀ (by omega) (by omega)
  have hge := neg_abs_le (ε * spsDivP p ℓ k * B); have hpr : (3 : ℤ) ≤ (p : ℤ) ^ eHalf ℓ k :=
    hp3.trans ((pow_one (p : ℤ)).symm.le.trans (pow_le_pow_right₀ (by omega) hr))
  exact_mod_cast (by change ((definingSetD2 p ℓ k (Fq := Fq) f).card : ℤ) =
    (p : ℤ) ^ (2 * eTot ℓ k - 1) - 1 + ε * spsDivP p ℓ k * B at hZ; omega :
    (0 : ℤ) < ((definingSetD2 p ℓ k (Fq := Fq) f).card : ℤ))

end LemmaLX1

/-! ### 4. Shared Bridge for `N_{\gamma,\delta}^{(2)}` (`EQ17`) -/

section SharedBridge

private lemma sum_zmod_zero_ne_zero_vanish {p : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [Fintype Fq] [CharP Fq p] [Algebra (ZMod p) Fq] {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
    ∑ w ∈ Finset.univ.erase (0 : ZMod p),
      ∑ xy : Fq × Fq, ZMod.stdAddChar (w * Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2)) =
        0 := by
  classical
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  have hw0 := (Finset.mem_erase.mp hw).1
  have hsplit : (∑ xy : Fq × Fq,
        ZMod.stdAddChar (w * Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2))) =
      (∑ x : Fq, ZMod.stdAddChar (Algebra.trace (ZMod p) Fq ((w • γ) * x))) *
        (∑ y : Fq, ZMod.stdAddChar (Algebra.trace (ZMod p) Fq ((w • δ) * y))) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [map_add, mul_add, AddChar.map_add_eq_mul]
    congr 2 <;> rw [smul_mul_assoc, LinearMap.map_smul, smul_eq_mul]
  rw [hsplit, sum_stdAddChar_trace_mul, sum_stdAddChar_trace_mul]
  rcases (by by_contra! h; exact hgd (Prod.ext h.1 h.2) : γ ≠ 0 ∨ δ ≠ 0) with hγ | hδ
  · rw [ite_eq_right (smul_ne_zero hw0 hγ), zero_mul]
  · rw [ite_eq_right (smul_ne_zero hw0 hδ), mul_zero]

private lemma sum_zmod_ne_zero_ne_zero_term {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (γ δ : Fq) {z : ZMod p} (hz : z ≠ 0) :
    (∑ w ∈ Finset.univ.erase (0 : ZMod p), ∑ xy : Fq × Fq, ZMod.stdAddChar
        (z * (f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k)) +
          w * Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2))) =
      (ε : ℂ) * sqrtPStar p ^ eTot ℓ k *
        ((weilSum p ℓ k (algebraMap (ZMod p) Fq z) δ + 1) *
          ∑ w ∈ Finset.univ.erase (0 : ZMod p), ZMod.stdAddChar (w ^ 2 * z * fStar γ)) := by
  have hNpos := expN_pos Fact.out hp2 hℓ hℓ2 hpℓ hk hord
  have hm := finrank_zmod_eq_eTot hcard; have hev := hm ▸ even_eTot hℓ hℓ2 hk
  have hbij : (∑ w ∈ Finset.univ.erase (0 : ZMod p), ∑ xy : Fq × Fq, ZMod.stdAddChar
          (z * (f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k)) +
            w * Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2))) =
      ∑ w ∈ Finset.univ.erase (0 : ZMod p), ∑ xy : Fq × Fq, ZMod.stdAddChar
          (z * (f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k)) +
            (z * w) * Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2)) := by
    symm; refine Finset.sum_bij (fun w _ ↦ z * w)
      (fun w hw ↦ Finset.mem_erase.mpr ⟨mul_ne_zero hz (Finset.mem_erase.mp hw).1,
        Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ mul_left_cancel₀ hz h)
      (fun w hw ↦ ⟨z⁻¹ * w, Finset.mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hz)
        (Finset.mem_erase.mp hw).1, Finset.mem_univ _⟩,
        by rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]⟩) (fun _ _ ↦ rfl)
  rw [hbij, Finset.sum_congr rfl fun w hw ↦ show (∑ xy : Fq × Fq, ZMod.stdAddChar
          (z * (f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k)) +
            (z * w) * Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2))) =
        (ε : ℂ) * sqrtPStar p ^ eTot ℓ k *
          ((weilSum p ℓ k (algebraMap (ZMod p) Fq z) δ + 1) *
            ZMod.stdAddChar (w ^ 2 * z * fStar γ)) by
    have hw0 := (Finset.mem_erase.mp hw).1
    have hsplit : (∑ xy : Fq × Fq, ZMod.stdAddChar
          (z * (f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k)) +
            (z * w) * Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2))) =
        (∑ x : Fq, ZMod.stdAddChar (z * (f x - Algebra.trace (ZMod p) Fq (((-w) • γ) * x)))) *
          (∑ y : Fq, ZMod.stdAddChar
            (z * Algebra.trace (ZMod p) Fq (y ^ expN p ℓ k + (w • δ) * y))) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← AddChar.map_add_eq_mul]; congr 1
      rw [smul_mul_assoc (-w) γ x, smul_mul_assoc w δ y, map_add, map_add,
        LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul]; ring
    have hxsum : (∑ x : Fq,
          ZMod.stdAddChar (z * (f x - Algebra.trace (ZMod p) Fq (((-w) • γ) * x)))) =
        (ε : ℂ) * sqrtPStar p ^ eTot ℓ k * ZMod.stdAddChar (w ^ 2 * z * fStar γ) := by
      rw [sum_stdAddChar_mul_walsh_of_even hp2 hf.isWeaklyRegularBent hev hz ((-w) • γ), hm,
        (isQuadraticDual_def p fStar).mp hfq (-w) (neg_ne_zero.mpr hw0) γ]; congr 2; ring
    have hysum : (∑ y : Fq,
          ZMod.stdAddChar (z * Algebra.trace (ZMod p) Fq (y ^ expN p ℓ k + (w • δ) * y))) =
        weilSum p ℓ k (algebraMap (ZMod p) Fq z) δ + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fq)), zero_pow hNpos.ne', mul_zero,
        add_zero, map_zero, mul_zero, AddChar.map_zero_eq_one, add_comm]
      have hyw : (∑ y ∈ Finset.univ.erase (0 : Fq),
            ZMod.stdAddChar (z * Algebra.trace (ZMod p) Fq (y ^ expN p ℓ k + (w • δ) * y))) =
          weilSum p ℓ k (algebraMap (ZMod p) Fq z) (algebraMap (ZMod p) Fq (z * w) * δ) := by
        rw [weilSum_eq_sum_erase_zero]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [stdAddChar_eq_zmod_trace, ← smul_eq_mul z, ← LinearMap.map_smul]
        congr 2; simp only [Algebra.smul_def, map_mul]; ring
      rw [hyw, weilSum_zmod_smul_right hp2 hℓ hℓ2 hpℓ hk hord _ δ (mul_ne_zero hz hw0)]
    rw [hsplit, hxsum, hysum]; ring, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Shared bridge (`EQ17`): expresses `p^2 N_{\gamma,\delta}^{(2)}` in terms of `w(0, 0)` and
`∑ z ∈ Fp*, (S_{2\ell^k}(z, \delta) + 1) ∑ w ∈ Fp*, ζ_p^{w^2 z f*(\gamma)}`. -/
theorem countCodewordZero2_eq_wSum_bridge {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
    (p : ℂ) ^ 2 * (countCodewordZero2 p ℓ k f γ δ : ℂ) =
      (p : ℂ) ^ (2 * eTot ℓ k) - (p : ℂ) ^ 2 +
        (ε : ℂ) * sqrtPStar p ^ eTot ℓ k * (wSum p ℓ k (Fq := Fq) 0 0 + (p : ℂ) - 1) +
        (ε : ℂ) * sqrtPStar p ^ eTot ℓ k *
          (∑ z ∈ Finset.univ.erase (0 : ZMod p),
            (weilSum p ℓ k (algebraMap (ZMod p) Fq z) δ + 1) *
              ∑ w ∈ Finset.univ.erase (0 : ZMod p), ZMod.stdAddChar (w ^ 2 * z * fStar γ)) := by
  have hNpos := expN_pos Fact.out hp2 hℓ hℓ2 hpℓ hk hord
  have h00 : (f 0 + Algebra.trace (ZMod p) Fq ((0 : Fq) ^ expN p ℓ k) = 0) ∧
      Algebra.trace (ZMod p) Fq (γ * 0 + δ * 0) = 0 :=
    ⟨by rw [hf.map_zero, zero_pow hNpos.ne', map_zero, add_zero], by simp⟩
  have hcard_eq : ((countCodewordZero2 p ℓ k f γ δ : ℂ) + 1) =
      (#{xy : Fq × Fq | f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k) = 0 ∧
          Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2) = 0} : ℂ) := by
    norm_cast; rw [countCodewordZero2_def, ← Finset.card_insert_of_notMem
      (by simp [mem_definingSetD2_iff] : ((0 : Fq), (0 : Fq)) ∉
        (definingSetD2 p ℓ k (Fq := Fq) f).filter
          (fun xy ↦ Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2) = 0))]
    congr 1; ext xy; simp only [Finset.mem_insert, Finset.mem_filter, mem_definingSetD2_iff,
      Finset.mem_univ, true_and]
    exact ⟨by rintro (rfl | ⟨⟨_, h1⟩, h2⟩); exacts [h00, ⟨h1, h2⟩],
      fun h ↦ if hxy : xy = (0, 0) then Or.inl hxy else Or.inr ⟨⟨hxy, h.1⟩, h.2⟩⟩
  have hsum_orth : (p : ℂ) ^ 2 * ((countCodewordZero2 p ℓ k f γ δ : ℂ) + 1) =
      ∑ xy : Fq × Fq,
        (∑ z : ZMod p,
          ZMod.stdAddChar (z * (f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k)))) *
        (∑ w : ZMod p, ZMod.stdAddChar (w * Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2))) := by
    rw [hcard_eq]; simp_rw [sum_zmod_stdAddChar_mul]
    have hprod : ∀ xy : Fq × Fq,
        (if f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k) = 0 then (p : ℂ) else 0) *
          (if Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2) = 0 then (p : ℂ) else 0) =
        if f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k) = 0 ∧
            Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2) = 0 then (p : ℂ) ^ 2 else 0 :=
      fun xy ↦ by
        by_cases h1 : f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k) = 0 <;>
          by_cases h2 : Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2) = 0 <;> simp [h1, h2, sq]
    simp_rw [hprod, Finset.sum_ite, Finset.sum_const, smul_zero, add_zero, nsmul_eq_mul,
      mul_comm _ ((p : ℂ) ^ 2)]
  have hreorg : (∑ xy : Fq × Fq,
        (∑ z : ZMod p,
          ZMod.stdAddChar (z * (f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k)))) *
        (∑ w : ZMod p, ZMod.stdAddChar (w * Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2)))) =
      (p : ℂ) ^ (2 * eTot ℓ k) +
        (∑ w ∈ Finset.univ.erase (0 : ZMod p), ∑ xy : Fq × Fq,
          ZMod.stdAddChar (w * Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2))) +
        (∑ z ∈ Finset.univ.erase (0 : ZMod p), ∑ xy : Fq × Fq,
          ZMod.stdAddChar (z * (f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k)))) +
        (∑ z ∈ Finset.univ.erase (0 : ZMod p), ∑ w ∈ Finset.univ.erase (0 : ZMod p),
          ∑ xy : Fq × Fq, ZMod.stdAddChar
            (z * (f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k)) +
              w * Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2))) := by
    have hinner : ∀ xy : Fq × Fq,
        (∑ z : ZMod p,
          ZMod.stdAddChar (z * (f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k)))) *
        (∑ w : ZMod p, ZMod.stdAddChar (w * Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2))) =
        1 + (∑ w ∈ Finset.univ.erase (0 : ZMod p),
            ZMod.stdAddChar (w * Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2))) +
          (∑ z ∈ Finset.univ.erase (0 : ZMod p),
            ZMod.stdAddChar (z * (f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k)))) +
          (∑ z ∈ Finset.univ.erase (0 : ZMod p), ∑ w ∈ Finset.univ.erase (0 : ZMod p),
            ZMod.stdAddChar (z * (f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k)) +
              w * Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2))) := fun xy ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      simp only [zero_mul, AddChar.map_zero_eq_one]
      rw [add_mul, mul_add, mul_add, one_mul, mul_one, Finset.sum_mul_sum]
      simp_rw [← AddChar.map_add_eq_mul]; ring
    simp_rw [hinner, Finset.sum_add_distrib]
    rw [show (∑ _xy : Fq × Fq, (1 : ℂ)) = (p : ℂ) ^ (2 * eTot ℓ k) by
        simp [Fintype.card_prod, hcard, ← pow_add, ← two_mul],
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ.erase (0 : ZMod p)),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ.erase (0 : ZMod p))]
    congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hsum_z : (∑ z ∈ Finset.univ.erase (0 : ZMod p), ∑ xy : Fq × Fq,
      ZMod.stdAddChar (z * (f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k)))) =
      (ε : ℂ) * sqrtPStar p ^ eTot ℓ k * (wSum p ℓ k (Fq := Fq) 0 0 + (p : ℂ) - 1) := by
    rw [Finset.sum_congr rfl fun z hz ↦ sum_zmod_definingSetD2_const hp2 hℓ hℓ2 hpℓ hk hord
        hcard hf (Finset.mem_erase.mp hz).1, ← Finset.mul_sum, Finset.sum_add_distrib,
      show ∑ z ∈ Finset.univ.erase (0 : ZMod p),
        weilSum p ℓ k (algebraMap (ZMod p) Fq z) 0 = wSum p ℓ k (Fq := Fq) 0 0 by simp [wSum_def],
      Finset.sum_const, nsmul_eq_mul, mul_one, card_erase_zero_c]; ring
  have hzw_sum : (∑ z ∈ Finset.univ.erase (0 : ZMod p), ∑ w ∈ Finset.univ.erase (0 : ZMod p),
        ∑ xy : Fq × Fq, ZMod.stdAddChar
          (z * (f xy.1 + Algebra.trace (ZMod p) Fq (xy.2 ^ expN p ℓ k)) +
            w * Algebra.trace (ZMod p) Fq (γ * xy.1 + δ * xy.2))) =
      (ε : ℂ) * sqrtPStar p ^ eTot ℓ k *
        (∑ z ∈ Finset.univ.erase (0 : ZMod p),
          (weilSum p ℓ k (algebraMap (ZMod p) Fq z) δ + 1) *
            ∑ w ∈ Finset.univ.erase (0 : ZMod p), ZMod.stdAddChar (w ^ 2 * z * fStar γ)) := by
    rw [Finset.sum_congr rfl (fun z hz ↦ sum_zmod_ne_zero_ne_zero_term hp2 hℓ hℓ2 hpℓ hk hord
      hcard hf hfq γ δ (Finset.mem_erase.mp hz).1), ← Finset.mul_sum]
  rw [hreorg, sum_zmod_zero_ne_zero_vanish hgd, add_zero, hsum_z, hzw_sum] at hsum_orth
  linear_combination hsum_orth

end SharedBridge

/-! ### 5. Lemma `LX2`: Explicit Zero-Coordinate Counts `N_{\gamma,\delta}^{(2)}` -/

section LemmaLX2

private lemma qChar_trace_mod_one {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [CharP Fq p] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) (δ : Fq) (hmod : ℓ % p = 1) :
    quadraticChar (ZMod p)
        (Algebra.trace (ZMod p) Fq ((xiElem p ℓ k α : Fq) ^ negIndMod ℓ k α δ)) =
      if negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then quadraticChar (ZMod p) (-1)
      else if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then 1 else 0 := by
  have htr := trace_xiElem_pow hp2 hℓ hℓ2 hpℓ hk hord hcard hα (negIndMod_mem_PSet hℓ α δ)
  rw [← eTot_eq hℓ hk, zmod_eTot_eq_zero_of_mod_eq_one hℓ hk hmod,
    zmod_pow_pred_eq_one_of_mod_eq_one hmod] at htr; rw [htr]
  have h23 : ∀ m : ℕ, m = 0 ∨ m = ℓ ^ k →
      m ∉ P1Part2 ℓ k ∪ P3Part2 ℓ k ∧ m ∉ P1Part3 ℓ k ∪ P3Part3 ℓ k := fun m hm ↦ by
    rw [P1Part2_union_P3Part2_iff hℓ hℓ2 hk, P1Part3_union_P3Part3_iff hℓ hℓ2 hk]
    rcases hm with rfl | rfl <;> simp
  by_cases h0 : negIndMod ℓ k α δ = 0
  · obtain ⟨h2, h3⟩ := h23 _ (.inl h0)
    rw [ite_eq_left h0, ite_eq_right h3, ite_eq_right h2, quadraticChar_zero]
  · by_cases hlk : negIndMod ℓ k α δ = ℓ ^ k
    · obtain ⟨h2, h3⟩ := h23 _ (.inr hlk)
      rw [ite_eq_right h0, ite_eq_left hlk, ite_eq_right h3, ite_eq_right h2, neg_zero,
        quadraticChar_zero]
    · rw [ite_eq_right h0, ite_eq_right hlk]; split_ifs <;> simp

private lemma qChar_trace_mod_ne_one {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [CharP Fq p] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) (δ : Fq) :
    let t₁ : ZMod p := (eTot ℓ k : ZMod p); let t₂ : ZMod p := ((ℓ ^ (k - 1) : ℕ) : ZMod p)
    let η := quadraticChar (ZMod p) (-1)
    quadraticChar (ZMod p)
        (Algebra.trace (ZMod p) Fq ((xiElem p ℓ k α : Fq) ^ negIndMod ℓ k α δ)) =
      if negIndMod ℓ k α δ = 0 then quadraticChar (ZMod p) t₁
      else if negIndMod ℓ k α δ = ℓ ^ k then η * quadraticChar (ZMod p) t₁
      else if negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then η * quadraticChar (ZMod p) t₂
      else if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then quadraticChar (ZMod p) t₂
      else 0 := by
  intro t₁ t₂ η
  have htr := trace_xiElem_pow hp2 hℓ hℓ2 hpℓ hk hord hcard hα (negIndMod_mem_PSet hℓ α δ)
  rw [← eTot_eq hℓ hk] at htr
  have hneg : ∀ x : ZMod p, quadraticChar (ZMod p) (-x) = η * quadraticChar (ZMod p) x :=
    fun x ↦ by rw [show -x = (-1) * x by ring, map_mul]
  dsimp only [t₁, t₂, η]; rw [htr]
  split_ifs <;> [rfl; exact hneg _; exact hneg _; rfl; exact quadraticChar_zero]

section LemmaLX2Body

variable {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ)
  (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq]
  [Fintype Fq] [DecidableEq Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
  (hcard : Fintype.card Fq = p ^ eTot ℓ k)
include hp2 hℓ hℓ2 hpℓ hk hord hcard

private lemma fStar_zero_bridge {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hfq : IsQuadraticDual p fStar) {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) (hfγ : fStar γ = 0) :
    (p : ℂ) ^ 2 * (countCodewordZero2 p ℓ k f γ δ : ℂ) =
      (p : ℂ) ^ (2 * eTot ℓ k) - (p : ℂ) ^ 2 + (ε : ℂ) * sqrtPStar p ^ eTot ℓ k *
        (wSum p ℓ k (Fq := Fq) 0 0 + (p : ℂ) * wSum p ℓ k (Fq := Fq) 0 δ +
          (p : ℂ) * ((p : ℂ) - 1) - wSum p ℓ k (Fq := Fq) 0 δ) := by
  have hbridge := countCodewordZero2_eq_wSum_bridge hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hgd
  rw [Finset.sum_congr rfl fun z _ ↦ show (weilSum p ℓ k (algebraMap (ZMod p) Fq z) δ + 1) *
        (∑ w ∈ Finset.univ.erase (0 : ZMod p), ZMod.stdAddChar (w ^ 2 * z * fStar γ)) =
      ((p : ℂ) - 1) * (weilSum p ℓ k (algebraMap (ZMod p) Fq z) δ + 1) by
      simp only [hfγ, mul_zero, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_erase_zero_c]; ring,
    ← Finset.mul_sum, Finset.sum_add_distrib,
    show ∑ z ∈ Finset.univ.erase (0 : ZMod p),
      weilSum p ℓ k (algebraMap (ZMod p) Fq z) δ = wSum p ℓ k (Fq := Fq) 0 δ by simp [wSum_def],
    Finset.sum_const, nsmul_eq_mul, mul_one, card_erase_zero_c] at hbridge
  linear_combination hbridge

private lemma fStar_ne_zero_bridge {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hfq : IsQuadraticDual p fStar) {γ : Fq} (hfγ : fStar γ ≠ 0) (δ : Fq) :
    (p : ℂ) ^ 2 * (countCodewordZero2 p ℓ k f γ δ : ℂ) =
      (p : ℂ) ^ (2 * eTot ℓ k) - (p : ℂ) ^ 2 + (ε : ℂ) * sqrtPStar p ^ eTot ℓ k *
        (wSum p ℓ k (Fq := Fq) 0 0 - wSum p ℓ k (Fq := Fq) 0 δ +
          (quadraticChar (ZMod p) (fStar γ) : ℂ) * sqrtPStar p *
            ∑ z ∈ Finset.univ.erase (0 : ZMod p),
              (quadraticChar (ZMod p) z : ℂ) * weilSum p ℓ k (algebraMap (ZMod p) Fq z) δ) := by
  have hγ : γ ≠ 0 := fun h0 ↦ hfγ (h0 ▸ fStar_zero_eq_zero hp2 hf)
  have hbridge := countCodewordZero2_eq_wSum_bridge hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq (δ := δ)
    (fun h ↦ hγ (congrArg Prod.fst h))
  rw [Finset.sum_congr rfl fun z hz ↦ show (weilSum p ℓ k (algebraMap (ZMod p) Fq z) δ + 1) *
        (∑ w ∈ Finset.univ.erase (0 : ZMod p), ZMod.stdAddChar (w ^ 2 * z * fStar γ)) =
      (quadraticChar (ZMod p) (fStar γ) : ℂ) * sqrtPStar p *
          ((quadraticChar (ZMod p) z : ℂ) * weilSum p ℓ k (algebraMap (ZMod p) Fq z) δ) -
        weilSum p ℓ k (algebraMap (ZMod p) Fq z) δ +
        (quadraticChar (ZMod p) (fStar γ) : ℂ) * sqrtPStar p *
          (quadraticChar (ZMod p) z : ℂ) - 1 by
    rw [show (∑ w ∈ Finset.univ.erase (0 : ZMod p), ZMod.stdAddChar (w ^ 2 * z * fStar γ)) =
        ∑ w ∈ Finset.univ.erase (0 : ZMod p), ZMod.stdAddChar (w ^ 2 * (z * fStar γ)) from
        Finset.sum_congr rfl fun w _ ↦ by congr 1; ring,
      sum_erase_zero_stdAddChar_sq_mul hp2 (mul_ne_zero (Finset.mem_erase.mp hz).1 hfγ),
      map_mul (quadraticChar (ZMod p)), Int.cast_mul]; ring] at hbridge
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_erase_zero_quadraticChar hp2, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one, card_erase_zero_c,
    show ∑ z ∈ Finset.univ.erase (0 : ZMod p),
      weilSum p ℓ k (algebraMap (ZMod p) Fq z) δ = wSum p ℓ k (Fq := Fq) 0 δ by simp [wSum_def]]
    at hbridge
  linear_combination hbridge

private lemma wSum_zero_zero_sub_wSum_zero_ne_zero {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    {δ : Fq} (hδ : δ ≠ 0) :
    wSum p ℓ k (Fq := Fq) 0 0 - wSum p ℓ k (Fq := Fq) 0 δ = (p : ℂ) *
      (if ℓ % p = 1 then
        if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          (p : ℂ) ^ (eTot ℓ k - 1) * ((p : ℂ) - 1) + (p : ℂ) ^ eHalf ℓ k -
            2 * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ) * (p : ℂ) ^ eHalf ℓ k
        else (p : ℂ) ^ (eTot ℓ k - 1) * ((p : ℂ) - 1) -
            2 * ((ℓ : ℂ) - 1) * (sParam p ℓ k : ℂ) * (p : ℂ) ^ eHalf ℓ k
      else
        if negIndMod ℓ k α δ ∈
            {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          (p : ℂ) ^ (eTot ℓ k - 1) * ((p : ℂ) - 1) + (p : ℂ) ^ eHalf ℓ k -
            2 * (ℓ : ℂ) * (sParam p ℓ k : ℂ) * (p : ℂ) ^ eHalf ℓ k
        else (p : ℂ) ^ (eTot ℓ k - 1) * ((p : ℂ) - 1) -
            2 * (ℓ : ℂ) * (sParam p ℓ k : ℂ) * (p : ℂ) ^ eHalf ℓ k) := by
  have hp : p.Prime := Fact.out; have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hN_eq : (expN p ℓ k : ℂ) = ((p : ℂ) ^ eHalf ℓ k - 1) * (sParam p ℓ k : ℂ) := by
    exact_mod_cast (by
      rw [expN_eq_sub_one_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord, Nat.cast_mul,
        Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_pow, Nat.cast_one] :
      (expN p ℓ k : ℂ) = ((p : ℂ) ^ eHalf ℓ k - 1) * (sParam p ℓ k : ℂ))
  rw [wSum_zero_zero hp2 hℓ hℓ2 hpℓ hk hord hcard,
    wSum_zero_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hδ, hN_eq, ← q_div_p hℓ hℓ2 hk,
    p_pow_eTot_eq_sq hℓ hℓ2 hk, pow_eHalf_eq_sParam_c hp hp2 hℓ hℓ2 hpℓ hk hord, ell_pow_pred_c hk]
  by_cases hmod : ℓ % p = 1
  · rw [ite_eq_left hmod, ite_eq_left hmod, ite_eq_left hmod]
    split_ifs <;> (field_simp [hp_ne]; ring)
  · rw [ite_eq_right hmod, ite_eq_right hmod, ite_eq_right hmod]
    split_ifs <;> (field_simp [hp_ne]; ring)

/-- Lemma `LX2(1)`, integer form: $N_{\gamma, 0}^{(2)}$ when $f^*(\gamma) = 0$
and $\gamma \neq 0$. -/
theorem countCodewordZero2_fStar_zero_delta_zero {f fStar : Fq → ZMod p} {ε : ℤ}
    (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar) {γ : Fq} (hγ : γ ≠ 0)
    (hfγ : fStar γ = 0) :
    (countCodewordZero2 p ℓ k f γ 0 : ℤ) =
      (p : ℤ) ^ (2 * eTot ℓ k - 2) + ε * spsDivP p ℓ k *
        (if ℓ % p = 1 then
          (p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) - 2 * (p : ℤ) * ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ)
        else
          (p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) -
            2 * (p : ℤ) * (ℓ : ℤ) * (expN p ℓ k : ℤ)) - 1 := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  apply Int.cast_injective (α := ℂ); push_cast; apply mul_left_cancel₀ (pow_ne_zero 2 hp_ne)
  have hb := fStar_zero_bridge hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq (δ := 0)
    (fun h ↦ hγ (congrArg Prod.fst h)) hfγ
  rw [show wSum p ℓ k (Fq := Fq) 0 0 + (p : ℂ) * wSum p ℓ k (Fq := Fq) 0 0 +
      (p : ℂ) * ((p : ℂ) - 1) - wSum p ℓ k (Fq := Fq) 0 0 =
      (p : ℂ) * (wSum p ℓ k (Fq := Fq) 0 0 + (p : ℂ) - 1) by ring,
    wSum_zero_zero_add_p_sub_one hp2 hℓ hℓ2 hpℓ hk hord hcard,
    sqrtPStar_pow_eTot_eq hℓ hℓ2 hk, p_sq_mul_sub_two hℓ hℓ2 hk] at hb
  rw [hb]; split_ifs <;> ring

/-- Lemma `LX2(1)`, rational division form matching the paper verbatim. -/
theorem countCodewordZero2_fStar_zero_delta_zero_div {f fStar : Fq → ZMod p} {ε : ℤ}
    (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar) {γ : Fq} (hγ : γ ≠ 0)
    (hfγ : fStar γ = 0) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k
    (countCodewordZero2 p ℓ k f γ 0 : ℂ) =
      if ℓ % p = 1 then
        q ^ 2 / (p : ℂ) ^ 2 + (ε : ℂ) * sqrtPStar p ^ eTot ℓ k *
          (q / p * ((p : ℂ) - 1) - (q - 1) * ((ℓ : ℂ) - 1) / (ℓ : ℂ) ^ k) - 1
      else q ^ 2 / (p : ℂ) ^ 2 + (ε : ℂ) * sqrtPStar p ^ eTot ℓ k *
          (q / p * ((p : ℂ) - 1) - (q - 1) / (ℓ : ℂ) ^ (k - 1)) - 1 := by
  intro q; have hp : p.Prime := Fact.out
  have hZ := congrArg (Int.cast (R := ℂ))
    (countCodewordZero2_fStar_zero_delta_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hγ hfγ)
  push_cast at hZ; rw [hZ, sqrtPStar_pow_eTot_eq hℓ hℓ2 hk, ← q_sq_div_p_sq hℓ hℓ2 hk,
    expN_eq_div hp hp2 hℓ hℓ2 hpℓ hk hord]
  dsimp only [q]; rw [ell_pow_pred_c hk]
  split_ifs <;> field_simp [Nat.cast_ne_zero.mpr hp.ne_zero, Nat.cast_ne_zero.mpr hℓ.ne_zero]

/-- Lemma `LX2(2)`, integer form: $N_{\gamma,\delta}^{(2)}$ when $f^*(\gamma) = 0$
and $\delta \neq 0$. -/
theorem countCodewordZero2_fStar_zero_delta_ne_zero {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    {γ δ : Fq} (hfγ : fStar γ = 0) (hδ : δ ≠ 0) :
    (countCodewordZero2 p ℓ k f γ δ : ℤ) =
      (p : ℤ) ^ (2 * eTot ℓ k - 2) + ε * spsDivP p ℓ k *
        (if ℓ % p = 1 then
          if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
            (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) ^ eHalf ℓ k - (p : ℤ)) * ((p : ℤ) - 1) -
              2 * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ) * ((p : ℤ) ^ eHalf ℓ k - (p : ℤ))
          else (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) -
              2 * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ) * ((p : ℤ) ^ eHalf ℓ k - (p : ℤ))
        else
          if negIndMod ℓ k α δ ∈
              {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
            (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) ^ eHalf ℓ k - (p : ℤ)) * ((p : ℤ) - 1) -
              2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * ((p : ℤ) ^ eHalf ℓ k - (p : ℤ))
          else (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) -
              2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * ((p : ℤ) ^ eHalf ℓ k - (p : ℤ))) - 1 := by
  have hp : p.Prime := Fact.out; have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  apply Int.cast_injective (α := ℂ); push_cast; apply mul_left_cancel₀ (pow_ne_zero 2 hp_ne)
  have hb := fStar_zero_bridge hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq
    (fun h ↦ hδ (congrArg Prod.snd h)) hfγ
  have hpeh_div : (p : ℂ) ^ (eHalf ℓ k - 1) = (p : ℂ) ^ eHalf ℓ k / (p : ℂ) := by
    rw [← sqq_div_p hℓ hℓ2 hk, real_sqrt_pow_eTot hℓ hℓ2 hk]
  rw [show wSum p ℓ k (Fq := Fq) 0 0 + (p : ℂ) * wSum p ℓ k (Fq := Fq) 0 δ +
      (p : ℂ) * ((p : ℂ) - 1) - wSum p ℓ k (Fq := Fq) 0 δ =
      (wSum p ℓ k (Fq := Fq) 0 0 - wSum p ℓ k (Fq := Fq) 0 δ) +
        (p : ℂ) * (wSum p ℓ k (Fq := Fq) 0 δ + (p : ℂ) - 1) by ring,
    wSum_zero_zero_sub_wSum_zero_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hδ,
    wSum_zero_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hδ, sqrtPStar_pow_eTot_eq hℓ hℓ2 hk,
    p_sq_mul_sub_two hℓ hℓ2 hk] at hb
  rw [hb, ← q_div_p hℓ hℓ2 hk, hpeh_div, p_pow_eTot_eq_sq hℓ hℓ2 hk,
    pow_eHalf_eq_sParam_c hp hp2 hℓ hℓ2 hpℓ hk hord, ell_pow_pred_c hk]
  by_cases hmod : ℓ % p = 1
  · rw [ite_eq_left hmod, ite_eq_left hmod, ite_eq_left hmod]
    split_ifs <;> (field_simp [hp_ne]; ring)
  · rw [ite_eq_right hmod, ite_eq_right hmod, ite_eq_right hmod]
    split_ifs <;> (field_simp [hp_ne]; ring)

/-- Lemma `LX2(2)`, rational division form matching the paper verbatim. -/
theorem countCodewordZero2_fStar_zero_delta_ne_zero_div {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    {γ δ : Fq} (hfγ : fStar γ = 0) (hδ : δ ≠ 0) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k; let sqq : ℂ := (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ)
    (countCodewordZero2 p ℓ k f γ δ : ℂ) =
      if ℓ % p = 1 then
        if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          q ^ 2 / (p : ℂ) ^ 2 + (ε : ℂ) * sqrtPStar p ^ eTot ℓ k *
            (sqq * (sqq - p) * ((p : ℂ) - 1) / (p : ℂ) ^ 2 -
              ((ℓ : ℂ) - 1) * (sqq + 1) * (sqq - p) / ((p : ℂ) * (ℓ : ℂ) ^ k)) - 1
        else q ^ 2 / (p : ℂ) ^ 2 + (ε : ℂ) * sqrtPStar p ^ eTot ℓ k *
            (q * ((p : ℂ) - 1) / (p : ℂ) ^ 2 -
              ((ℓ : ℂ) - 1) * (sqq + 1) * (sqq - p) / ((p : ℂ) * (ℓ : ℂ) ^ k)) - 1
      else
        if negIndMod ℓ k α δ ∈
            {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          q ^ 2 / (p : ℂ) ^ 2 + (ε : ℂ) * sqrtPStar p ^ eTot ℓ k *
            (sqq * ((p : ℂ) - 1) * (sqq - p) / (p : ℂ) ^ 2 -
              (sqq + 1) * (sqq - p) / ((p : ℂ) * (ℓ : ℂ) ^ (k - 1))) - 1
        else q ^ 2 / (p : ℂ) ^ 2 + (ε : ℂ) * sqrtPStar p ^ eTot ℓ k *
            (q * ((p : ℂ) - 1) / (p : ℂ) ^ 2 -
              (sqq + 1) * (sqq - p) / ((p : ℂ) * (ℓ : ℂ) ^ (k - 1))) - 1 := by
  intro q sqq; have hp : p.Prime := Fact.out
  have hZ := congrArg (Int.cast (R := ℂ))
    (countCodewordZero2_fStar_zero_delta_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hf hfq hfγ hδ)
  push_cast at hZ; rw [hZ, sqrtPStar_pow_eTot_eq hℓ hℓ2 hk, ← q_sq_div_p_sq hℓ hℓ2 hk,
    ← q_div_p hℓ hℓ2 hk, ← sqq_div_p hℓ hℓ2 hk, sParam_eq_sqrt_div hp hp2 hℓ hℓ2 hpℓ hk hord]
  dsimp only [q, sqq]; rw [real_sqrt_pow_eTot hℓ hℓ2 hk, ell_pow_pred_c hk]
  split_ifs <;> field_simp [Nat.cast_ne_zero.mpr hp.ne_zero, Nat.cast_ne_zero.mpr hℓ.ne_zero]

/-- Lemma `LX2(3)`, integer form: $N_{\gamma, 0}^{(2)}$ when
$f^*(\gamma) \neq 0$. -/
theorem countCodewordZero2_fStar_ne_zero_delta_zero {f fStar : Fq → ZMod p} {ε : ℤ}
    (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar) {γ : Fq} (hfγ : fStar γ ≠ 0) :
    (countCodewordZero2 p ℓ k f γ 0 : ℤ) =
      if ℓ % p = 1 ∧ p % 4 = 1 then
        (p : ℤ) ^ (2 * eTot ℓ k - 2) + ε * spsDivP p ℓ k * (quadraticChar (ZMod p) (fStar γ)) *
          (2 * ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ)) - 1
      else if ℓ % p ≠ 1 ∧ p % 4 = 1 then
        (p : ℤ) ^ (2 * eTot ℓ k - 2) + ε * spsDivP p ℓ k * (quadraticChar (ZMod p) (fStar γ)) *
          (quadraticChar (ZMod p) (eTot ℓ k : ZMod p) +
            ((ℓ : ℤ) - 1) * quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)) *
          (2 * (expN p ℓ k : ℤ)) - 1
      else (p : ℤ) ^ (2 * eTot ℓ k - 2) - 1 := by
  have hp : p.Prime := Fact.out; have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  apply Int.cast_injective (α := ℂ); push_cast; apply mul_left_cancel₀ (pow_ne_zero 2 hp_ne)
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have hα : Subgroup.zpowers α = ⊤ := eq_top_iff.mpr fun x _ ↦ hα_gen x
  have hb := fStar_ne_zero_bridge hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hfγ 0
  have hsq : sqrtPStar p * ((expN p ℓ k : ℂ) * (1 + (quadraticChar (ZMod p) (-1) : ℂ)) *
        sqrtPStar p * ((quadraticChar (ZMod p) (eTot ℓ k : ZMod p) : ℂ) +
          ((ℓ : ℂ) - 1) * (quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p) : ℂ))) =
      (p : ℂ) * ((quadraticChar (ZMod p) (-1) : ℂ) * (1 + (quadraticChar (ZMod p) (-1) : ℂ)) *
        (expN p ℓ k : ℂ) * ((quadraticChar (ZMod p) (eTot ℓ k : ZMod p) : ℂ) +
          ((ℓ : ℂ) - 1) * (quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p) : ℂ))) := by
    linear_combination ((expN p ℓ k : ℂ) * (1 + (quadraticChar (ZMod p) (-1) : ℂ)) *
      ((quadraticChar (ZMod p) (eTot ℓ k : ZMod p) : ℂ) +
        ((ℓ : ℂ) - 1) * (quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p) : ℂ))) *
      sqrtPStar_sq_eq hp2
  rw [sub_self, zero_add,
    sum_erase_zero_quadraticChar_mul_weilSum_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα,
    mul_assoc ((quadraticChar (ZMod p) (fStar γ) : ℂ)) (sqrtPStar p), hsq,
    sqrtPStar_pow_eTot_eq hℓ hℓ2 hk, p_sq_mul_sub_two hℓ hℓ2 hk] at hb
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  rw [hb]; rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp4 | hp4
  · have hη := qChar_neg_one_mod4_one hp4
    by_cases hmod : ℓ % p = 1
    · rw [ite_eq_left ⟨hmod, hp4⟩, hη, zmod_eTot_eq_zero_of_mod_eq_one hℓ hk hmod,
        zmod_pow_pred_eq_one_of_mod_eq_one hmod, quadraticChar_zero, map_one]; push_cast; ring
    · rw [ite_eq_right (fun h : ℓ % p = 1 ∧ p % 4 = 1 ↦ hmod h.1),
        ite_eq_left ⟨hmod, hp4⟩, hη]; push_cast; ring
  · rw [ite_eq_right (fun h : ℓ % p = 1 ∧ p % 4 = 1 ↦ by omega),
      ite_eq_right (fun h : ℓ % p ≠ 1 ∧ p % 4 = 1 ↦ by omega),
      qChar_neg_one_mod4_three hp4]; push_cast; ring

/-- Lemma `LX2(3)`, rational division form matching the paper verbatim. -/
theorem countCodewordZero2_fStar_ne_zero_delta_zero_div {f fStar : Fq → ZMod p} {ε : ℤ}
    (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar) {γ : Fq} (hfγ : fStar γ ≠ 0) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k
    (countCodewordZero2 p ℓ k f γ 0 : ℂ) =
      if ℓ % p = 1 ∧ p % 4 = 1 then
        q ^ 2 / (p : ℂ) ^ 2 +
          (ε : ℂ) * sqrtPStar p ^ eTot ℓ k * (quadraticChar (ZMod p) (fStar γ) : ℂ) *
            (((ℓ : ℂ) - 1) * (q - 1) / ((p : ℂ) * (ℓ : ℂ) ^ k)) - 1
      else if ℓ % p ≠ 1 ∧ p % 4 = 1 then
        q ^ 2 / (p : ℂ) ^ 2 +
          (ε : ℂ) * sqrtPStar p ^ eTot ℓ k * (quadraticChar (ZMod p) (fStar γ) : ℂ) *
            ((quadraticChar (ZMod p) (eTot ℓ k : ZMod p) : ℂ) +
              ((ℓ : ℂ) - 1) * (quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p) : ℂ)) *
            ((q - 1) / ((p : ℂ) * (ℓ : ℂ) ^ k)) - 1
      else q ^ 2 / (p : ℂ) ^ 2 - 1 := by
  intro q; have hp : p.Prime := Fact.out
  have hZ := congrArg (Int.cast (R := ℂ))
    (countCodewordZero2_fStar_ne_zero_delta_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hfγ)
  push_cast at hZ; rw [zmod_ell_pow_cast] at hZ
  rw [hZ, sqrtPStar_pow_eTot_eq hℓ hℓ2 hk, ← q_sq_div_p_sq hℓ hℓ2 hk,
    expN_eq_div hp hp2 hℓ hℓ2 hpℓ hk hord]
  dsimp only [q]; split_ifs <;>
    field_simp [Nat.cast_ne_zero.mpr hp.ne_zero, Nat.cast_ne_zero.mpr hℓ.ne_zero]

private lemma master_delta_ne_zero {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) {f fStar : Fq → ZMod p}
    {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar) {γ δ : Fq} (hfγ : fStar γ ≠ 0)
    (hδ : δ ≠ 0) :
    let t₁ : ZMod p := (eTot ℓ k : ZMod p); let t₂ : ZMod p := ((ℓ ^ (k - 1) : ℕ) : ZMod p)
    let Tδ := Algebra.trace (ZMod p) Fq ((xiElem p ℓ k α : Fq) ^ negIndMod ℓ k α δ)
    let s := sParam p ℓ k
    (countCodewordZero2 p ℓ k f γ δ : ℤ) =
      (p : ℤ) ^ (2 * eTot ℓ k - 2) + ε * spsDivP p ℓ k *
        ((if ℓ % p = 1 then
            if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
              (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) + (p : ℤ) ^ eHalf ℓ k -
                2 * ((ℓ : ℤ) - 1) * (s : ℤ) * (p : ℤ) ^ eHalf ℓ k
            else (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) -
                2 * ((ℓ : ℤ) - 1) * (s : ℤ) * (p : ℤ) ^ eHalf ℓ k
          else
            if negIndMod ℓ k α δ ∈
                {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
              (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) + (p : ℤ) ^ eHalf ℓ k -
                2 * (ℓ : ℤ) * (s : ℤ) * (p : ℤ) ^ eHalf ℓ k
            else (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) -
                2 * (ℓ : ℤ) * (s : ℤ) * (p : ℤ) ^ eHalf ℓ k) +
          quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) (fStar γ) *
            ((p : ℤ) ^ eHalf ℓ k * quadraticChar (ZMod p) (-1) ^ s * quadraticChar (ZMod p) Tδ -
              (s : ℤ) * (1 + quadraticChar (ZMod p) (-1)) *
                (quadraticChar (ZMod p) t₁ + ((ℓ : ℤ) - 1) * quadraticChar (ZMod p) t₂))) - 1 := by
  intro t₁ t₂ Tδ s
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  apply Int.cast_injective (α := ℂ); push_cast; apply mul_left_cancel₀ (pow_ne_zero 2 hp_ne)
  have hb := fStar_ne_zero_bridge hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hfγ δ
  have hsq : sqrtPStar p * ((p : ℂ) ^ eHalf ℓ k * sqrtPStar p *
          (quadraticChar (ZMod p) (-1) : ℂ) ^ s * (quadraticChar (ZMod p) Tδ : ℂ) -
        (s : ℂ) * (1 + (quadraticChar (ZMod p) (-1) : ℂ)) * sqrtPStar p *
          ((quadraticChar (ZMod p) t₁ : ℂ) + ((ℓ : ℂ) - 1) * (quadraticChar (ZMod p) t₂ : ℂ))) =
      (p : ℂ) * ((quadraticChar (ZMod p) (-1) : ℂ) *
        ((p : ℂ) ^ eHalf ℓ k * (quadraticChar (ZMod p) (-1) : ℂ) ^ s *
            (quadraticChar (ZMod p) Tδ : ℂ) -
          (s : ℂ) * (1 + (quadraticChar (ZMod p) (-1) : ℂ)) *
            ((quadraticChar (ZMod p) t₁ : ℂ) +
              ((ℓ : ℂ) - 1) * (quadraticChar (ZMod p) t₂ : ℂ)))) := by
    linear_combination ((p : ℂ) ^ eHalf ℓ k * (quadraticChar (ZMod p) (-1) : ℂ) ^ s *
        (quadraticChar (ZMod p) Tδ : ℂ) - (s : ℂ) * (1 + (quadraticChar (ZMod p) (-1) : ℂ)) *
      ((quadraticChar (ZMod p) t₁ : ℂ) + ((ℓ : ℂ) - 1) * (quadraticChar (ZMod p) t₂ : ℂ))) *
      sqrtPStar_sq_eq hp2
  rw [wSum_zero_zero_sub_wSum_zero_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hδ,
    sum_erase_zero_quadraticChar_mul_weilSum_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hδ,
    mul_assoc ((quadraticChar (ZMod p) (fStar γ) : ℂ)) (sqrtPStar p), hsq,
    sqrtPStar_pow_eTot_eq hℓ hℓ2 hk, p_sq_mul_sub_two hℓ hℓ2 hk] at hb
  rw [hb]; split_ifs <;> ring

/-- Lemma `LX2(4)`, integer form: $\ell \equiv 1 \pmod p$ and
$p \equiv 1 \pmod 4$. -/
theorem countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_one_mod_four_one {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hfq : IsQuadraticDual p fStar) {γ δ : Fq} (hfγ : fStar γ ≠ 0) (hδ : δ ≠ 0)
    (hmod : ℓ % p = 1) (hp4 : p % 4 = 1) :
    (countCodewordZero2 p ℓ k f γ δ : ℤ) =
      (p : ℤ) ^ (2 * eTot ℓ k - 2) + ε * spsDivP p ℓ k *
        (if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) +
            (p : ℤ) ^ eHalf ℓ k * (1 + quadraticChar (ZMod p) (fStar γ)) -
            2 * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ) *
              ((p : ℤ) ^ eHalf ℓ k + quadraticChar (ZMod p) (fStar γ))
        else (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) -
            2 * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ) *
              ((p : ℤ) ^ eHalf ℓ k + quadraticChar (ZMod p) (fStar γ))) - 1 := by
  have hm := master_delta_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hf hfq hfγ hδ
  dsimp only at hm
  rw [ite_eq_left hmod, qChar_trace_mod_one hp2 hℓ hℓ2 hpℓ hk hord hcard hα δ hmod,
    qChar_neg_one_mod4_one hp4, zmod_eTot_eq_zero_of_mod_eq_one hℓ hk hmod,
    zmod_pow_pred_eq_one_of_mod_eq_one hmod, quadraticChar_zero, map_one] at hm
  by_cases hmem : negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k
  · rcases mem_Q1_iff.mp hmem with h2 | h3
    · rw [ite_eq_left hmem,
        ite_eq_right (Finset.disjoint_left.mp (disjoint_P23_P33 hℓ hℓ2 hk) h2),
        ite_eq_left h2] at hm; rw [ite_eq_left hmem, hm]; ring
    · rw [ite_eq_left hmem, ite_eq_left h3] at hm; rw [ite_eq_left hmem, hm]; ring
  · rw [ite_eq_right hmem, ite_eq_right (fun h ↦ hmem (mem_Q1_iff.mpr (.inr h))),
      ite_eq_right (fun h ↦ hmem (mem_Q1_iff.mpr (.inl h)))] at hm
    rw [ite_eq_right hmem, hm]; ring

/-- Lemma `LX2(4)`, rational division form: $\ell \equiv 1 \pmod p$ and
$p \equiv 1 \pmod 4$. -/
theorem countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_one_mod_four_one_div {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hfq : IsQuadraticDual p fStar) {γ δ : Fq} (hfγ : fStar γ ≠ 0) (hδ : δ ≠ 0)
    (hmod : ℓ % p = 1) (hp4 : p % 4 = 1) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k; let sqq : ℂ := (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ)
    let hfγc : ℂ := (quadraticChar (ZMod p) (fStar γ) : ℂ)
    (countCodewordZero2 p ℓ k f γ δ : ℂ) =
      q ^ 2 / (p : ℂ) ^ 2 + (ε : ℂ) * sqrtPStar p ^ eTot ℓ k *
        (if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          q * ((p : ℂ) - 1) / (p : ℂ) ^ 2 + sqq / p * (1 + hfγc) -
            ((ℓ : ℂ) - 1) * (sqq + 1) / ((p : ℂ) * (ℓ : ℂ) ^ k) * (sqq + hfγc)
        else q * ((p : ℂ) - 1) / (p : ℂ) ^ 2 -
            ((ℓ : ℂ) - 1) * (sqq + 1) / ((p : ℂ) * (ℓ : ℂ) ^ k) * (sqq + hfγc)) - 1 := by
  intro q sqq hfγc; have hp : p.Prime := Fact.out
  have hZ := congrArg (Int.cast (R := ℂ))
    (countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_one_mod_four_one hp2 hℓ hℓ2 hpℓ hk hord
      hcard hα hf hfq hfγ hδ hmod hp4)
  push_cast at hZ; rw [hZ, sqrtPStar_pow_eTot_eq hℓ hℓ2 hk, ← q_sq_div_p_sq hℓ hℓ2 hk,
    ← q_div_p hℓ hℓ2 hk, sParam_eq_sqrt_div hp hp2 hℓ hℓ2 hpℓ hk hord]
  dsimp only [q, sqq, hfγc]; rw [real_sqrt_pow_eTot hℓ hℓ2 hk]
  split_ifs <;> field_simp [Nat.cast_ne_zero.mpr hp.ne_zero, Nat.cast_ne_zero.mpr hℓ.ne_zero]

/-- Lemma `LX2(4)`, integer form: $\ell \not\equiv 1 \pmod p$ and
$p \equiv 1 \pmod 4$. -/
theorem countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_ne_one_mod_four_one {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hfq : IsQuadraticDual p fStar) {γ δ : Fq} (hfγ : fStar γ ≠ 0) (hδ : δ ≠ 0)
    (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 1) :
    (countCodewordZero2 p ℓ k f γ δ : ℤ) =
      (p : ℤ) ^ (2 * eTot ℓ k - 2) + ε * spsDivP p ℓ k *
        (if negIndMod ℓ k α δ ∈ ({0, ℓ ^ k} : Finset ℕ) then
          (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) + (p : ℤ) ^ eHalf ℓ k *
            (1 + quadraticChar (ZMod p) (fStar γ) * quadraticChar (ZMod p) (eTot ℓ k : ZMod p)) -
            2 * (sParam p ℓ k : ℤ) * ((ℓ : ℤ) * (p : ℤ) ^ eHalf ℓ k +
              quadraticChar (ZMod p) (fStar γ) * (quadraticChar (ZMod p) (eTot ℓ k : ZMod p) +
                ((ℓ : ℤ) - 1) * quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)))
        else if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) + (p : ℤ) ^ eHalf ℓ k *
            (1 + quadraticChar (ZMod p) (fStar γ) *
              quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)) -
            2 * (sParam p ℓ k : ℤ) * ((ℓ : ℤ) * (p : ℤ) ^ eHalf ℓ k +
              quadraticChar (ZMod p) (fStar γ) * (quadraticChar (ZMod p) (eTot ℓ k : ZMod p) +
                ((ℓ : ℤ) - 1) * quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)))
        else (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) -
            2 * (sParam p ℓ k : ℤ) * ((ℓ : ℤ) * (p : ℤ) ^ eHalf ℓ k +
              quadraticChar (ZMod p) (fStar γ) * (quadraticChar (ZMod p) (eTot ℓ k : ZMod p) +
                ((ℓ : ℤ) - 1) * quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)))) - 1 := by
  have hm := master_delta_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hf hfq hfγ hδ
  dsimp only at hm; rw [ite_eq_right hmod, qChar_trace_mod_ne_one hp2 hℓ hℓ2 hpℓ hk hord hcard
    hα δ, qChar_neg_one_mod4_one hp4] at hm
  by_cases h0 : negIndMod ℓ k α δ = 0
  · rw [ite_eq_left (mem_Q2_iff.mpr (.inl (by simp [h0]))), ite_eq_left h0] at hm
    rw [ite_eq_left (by simp [h0]), hm]; ring
  · by_cases hlk : negIndMod ℓ k α δ = ℓ ^ k
    · rw [ite_eq_left (mem_Q2_iff.mpr (.inl (by simp [hlk]))), ite_eq_right h0,
        ite_eq_left hlk] at hm; rw [ite_eq_left (by simp [hlk]), hm]; ring
    · have h0lk : negIndMod ℓ k α δ ∉ ({0, ℓ ^ k} : Finset ℕ) := by simp [h0, hlk]
      rw [ite_eq_right h0lk]
      by_cases hmem : negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k
      · rw [ite_eq_left (mem_Q2_iff.mpr (.inr (mem_Q1_iff.mp hmem))), ite_eq_right h0,
          ite_eq_right hlk] at hm; rw [ite_eq_left hmem]
        rcases mem_Q1_iff.mp hmem with h2 | h3
        · rw [ite_eq_right (Finset.disjoint_left.mp (disjoint_P23_P33 hℓ hℓ2 hk) h2),
            ite_eq_left h2] at hm; rw [hm]; ring
        · rw [ite_eq_left h3] at hm; rw [hm]; ring
      · have hn2 : negIndMod ℓ k α δ ∉ P1Part2 ℓ k ∪ P3Part2 ℓ k :=
          fun h ↦ hmem (mem_Q1_iff.mpr (.inl h))
        have hn3 : negIndMod ℓ k α δ ∉ P1Part3 ℓ k ∪ P3Part3 ℓ k :=
          fun h ↦ hmem (mem_Q1_iff.mpr (.inr h))
        rw [ite_eq_right (by rw [mem_Q2_iff]; simp [h0, hlk, hn2, hn3]), ite_eq_right h0,
          ite_eq_right hlk, ite_eq_right hn3, ite_eq_right hn2] at hm
        rw [ite_eq_right hmem, hm]; ring

/-- Lemma `LX2(4)`, rational division form: $\ell \not\equiv 1 \pmod p$ and
$p \equiv 1 \pmod 4$. -/
theorem countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_ne_one_mod_four_one_div {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hfq : IsQuadraticDual p fStar) {γ δ : Fq} (hfγ : fStar γ ≠ 0) (hδ : δ ≠ 0)
    (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 1) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k; let sqq : ℂ := (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ)
    let hfγc : ℂ := (quadraticChar (ZMod p) (fStar γ) : ℂ)
    let χt₁ : ℂ := (quadraticChar (ZMod p) (eTot ℓ k : ZMod p) : ℂ)
    let χt₂ : ℂ := (quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p) : ℂ)
    (countCodewordZero2 p ℓ k f γ δ : ℂ) =
      q ^ 2 / (p : ℂ) ^ 2 + (ε : ℂ) * sqrtPStar p ^ eTot ℓ k *
        (if negIndMod ℓ k α δ ∈ ({0, ℓ ^ k} : Finset ℕ) then
          q * ((p : ℂ) - 1) / (p : ℂ) ^ 2 + sqq / p * (1 + hfγc * χt₁) -
            (sqq + 1) / ((p : ℂ) * (ℓ : ℂ) ^ k) *
              ((ℓ : ℂ) * sqq + hfγc * (χt₁ + ((ℓ : ℂ) - 1) * χt₂))
        else if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          q * ((p : ℂ) - 1) / (p : ℂ) ^ 2 + sqq / p * (1 + hfγc * χt₂) -
            (sqq + 1) / ((p : ℂ) * (ℓ : ℂ) ^ k) *
              ((ℓ : ℂ) * sqq + hfγc * (χt₁ + ((ℓ : ℂ) - 1) * χt₂))
        else q * ((p : ℂ) - 1) / (p : ℂ) ^ 2 - (sqq + 1) / ((p : ℂ) * (ℓ : ℂ) ^ k) *
              ((ℓ : ℂ) * sqq + hfγc * (χt₁ + ((ℓ : ℂ) - 1) * χt₂))) - 1 := by
  intro q sqq hfγc χt₁ χt₂; have hp : p.Prime := Fact.out
  have hZ := congrArg (Int.cast (R := ℂ))
    (countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_ne_one_mod_four_one hp2 hℓ hℓ2 hpℓ hk
      hord hcard hα hf hfq hfγ hδ hmod hp4)
  push_cast at hZ; rw [zmod_ell_pow_cast] at hZ
  rw [hZ, sqrtPStar_pow_eTot_eq hℓ hℓ2 hk, ← q_sq_div_p_sq hℓ hℓ2 hk, ← q_div_p hℓ hℓ2 hk,
    sParam_eq_sqrt_div hp hp2 hℓ hℓ2 hpℓ hk hord]
  dsimp only [q, sqq, hfγc, χt₁, χt₂]; rw [real_sqrt_pow_eTot hℓ hℓ2 hk]
  split_ifs <;> field_simp [Nat.cast_ne_zero.mpr hp.ne_zero, Nat.cast_ne_zero.mpr hℓ.ne_zero]

/-- Lemma `LX2(4)`, integer form: $\ell \equiv 1 \pmod p$ and
$p \equiv 3 \pmod 4$. Here $s = (p^{e/2} + 1)/(2\ell^k)$ is necessarily even. -/
theorem countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_one_mod_four_three {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hfq : IsQuadraticDual p fStar) {γ δ : Fq} (hfγ : fStar γ ≠ 0) (hδ : δ ≠ 0)
    (hmod : ℓ % p = 1) (hp4 : p % 4 = 3) :
    (countCodewordZero2 p ℓ k f γ δ : ℤ) =
      (p : ℤ) ^ (2 * eTot ℓ k - 2) + ε * spsDivP p ℓ k *
        (if negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
          (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) +
            (p : ℤ) ^ eHalf ℓ k * (1 + quadraticChar (ZMod p) (fStar γ)) -
            2 * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ) * (p : ℤ) ^ eHalf ℓ k
        else if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
          (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) +
            (p : ℤ) ^ eHalf ℓ k * (1 - quadraticChar (ZMod p) (fStar γ)) -
            2 * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ) * (p : ℤ) ^ eHalf ℓ k
        else (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) -
            2 * ((ℓ : ℤ) - 1) * (sParam p ℓ k : ℤ) * (p : ℤ) ^ eHalf ℓ k) - 1 := by
  have hp : p.Prime := Fact.out
  have hm := master_delta_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hf hfq hfγ hδ
  dsimp only at hm
  have hs := even_sParam_of_mod_four_eq_three_of_mod_eq_one hp hp2 hp4 hℓ hℓ2 hpℓ hk hord hmod
  rw [ite_eq_left hmod, qChar_trace_mod_one hp2 hℓ hℓ2 hpℓ hk hord hcard hα δ hmod,
    qChar_neg_one_mod4_three hp4, hs.neg_one_pow, zmod_eTot_eq_zero_of_mod_eq_one hℓ hk hmod,
    zmod_pow_pred_eq_one_of_mod_eq_one hmod, quadraticChar_zero, map_one] at hm
  by_cases h3 : negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k
  · rw [ite_eq_left (mem_Q1_iff.mpr (.inr h3)), ite_eq_left h3] at hm
    rw [ite_eq_left h3, hm]; ring
  · by_cases h2 : negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k
    · rw [ite_eq_left (mem_Q1_iff.mpr (.inl h2)), ite_eq_right h3, ite_eq_left h2] at hm
      rw [ite_eq_right h3, ite_eq_left h2, hm]; ring
    · rw [ite_eq_right (fun h ↦ (mem_Q1_iff.mp h).elim h2 h3), ite_eq_right h3,
        ite_eq_right h2] at hm; rw [ite_eq_right h3, ite_eq_right h2, hm]; ring

/-- Lemma `LX2(4)`, rational division form: $\ell \equiv 1 \pmod p$ and
$p \equiv 3 \pmod 4$. -/
theorem countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_one_mod_four_three_div {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hfq : IsQuadraticDual p fStar) {γ δ : Fq} (hfγ : fStar γ ≠ 0) (hδ : δ ≠ 0)
    (hmod : ℓ % p = 1) (hp4 : p % 4 = 3) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k; let sqq : ℂ := (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ)
    let hfγc : ℂ := (quadraticChar (ZMod p) (fStar γ) : ℂ)
    (countCodewordZero2 p ℓ k f γ δ : ℂ) =
      q ^ 2 / (p : ℂ) ^ 2 + (ε : ℂ) * sqrtPStar p ^ eTot ℓ k *
        (if negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
          q * ((p : ℂ) - 1) / (p : ℂ) ^ 2 + sqq / p * (1 + hfγc) -
            ((ℓ : ℂ) - 1) * (q + sqq) / ((p : ℂ) * (ℓ : ℂ) ^ k)
        else if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
          q * ((p : ℂ) - 1) / (p : ℂ) ^ 2 + sqq / p * (1 - hfγc) -
            ((ℓ : ℂ) - 1) * (q + sqq) / ((p : ℂ) * (ℓ : ℂ) ^ k)
        else q * ((p : ℂ) - 1) / (p : ℂ) ^ 2 -
            ((ℓ : ℂ) - 1) * (q + sqq) / ((p : ℂ) * (ℓ : ℂ) ^ k)) - 1 := by
  intro q sqq hfγc; have hp : p.Prime := Fact.out
  have hZ := congrArg (Int.cast (R := ℂ))
    (countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_one_mod_four_three hp2 hℓ hℓ2 hpℓ hk hord
      hcard hα hf hfq hfγ hδ hmod hp4)
  push_cast at hZ; rw [hZ, sqrtPStar_pow_eTot_eq hℓ hℓ2 hk, ← q_sq_div_p_sq hℓ hℓ2 hk,
    ← q_div_p hℓ hℓ2 hk, sParam_eq_sqrt_div hp hp2 hℓ hℓ2 hpℓ hk hord]
  dsimp only [q, sqq, hfγc]; rw [real_sqrt_pow_eTot hℓ hℓ2 hk, p_pow_eTot_eq_sq hℓ hℓ2 hk]
  split_ifs <;> field_simp [Nat.cast_ne_zero.mpr hp.ne_zero, Nat.cast_ne_zero.mpr hℓ.ne_zero]

/-- Lemma `LX2(4)`, repaired integer form with $(-1)^s$ when
$\ell \not\equiv 1 \pmod p$ and $p \equiv 3 \pmod 4$. -/
theorem countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_ne_one_mod_four_three {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hfq : IsQuadraticDual p fStar) {γ δ : Fq} (hfγ : fStar γ ≠ 0) (hδ : δ ≠ 0)
    (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 3) :
    (countCodewordZero2 p ℓ k f γ δ : ℤ) =
      (p : ℤ) ^ (2 * eTot ℓ k - 2) + ε * spsDivP p ℓ k *
        (if negIndMod ℓ k α δ = 0 then
          (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) + (p : ℤ) ^ eHalf ℓ k *
            (1 - (-1 : ℤ) ^ sParam p ℓ k * quadraticChar (ZMod p) (fStar γ) *
              quadraticChar (ZMod p) (eTot ℓ k : ZMod p)) -
            2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * (p : ℤ) ^ eHalf ℓ k
        else if negIndMod ℓ k α δ = ℓ ^ k then
          (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) + (p : ℤ) ^ eHalf ℓ k *
            (1 + (-1 : ℤ) ^ sParam p ℓ k * quadraticChar (ZMod p) (fStar γ) *
              quadraticChar (ZMod p) (eTot ℓ k : ZMod p)) -
            2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * (p : ℤ) ^ eHalf ℓ k
        else if negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
          (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) + (p : ℤ) ^ eHalf ℓ k *
            (1 + (-1 : ℤ) ^ sParam p ℓ k * quadraticChar (ZMod p) (fStar γ) *
              quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)) -
            2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * (p : ℤ) ^ eHalf ℓ k
        else if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
          (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) + (p : ℤ) ^ eHalf ℓ k *
            (1 - (-1 : ℤ) ^ sParam p ℓ k * quadraticChar (ZMod p) (fStar γ) *
              quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)) -
            2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * (p : ℤ) ^ eHalf ℓ k
        else (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) -
            2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * (p : ℤ) ^ eHalf ℓ k) - 1 := by
  have hm := master_delta_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hf hfq hfγ hδ
  dsimp only at hm; rw [ite_eq_right hmod, qChar_trace_mod_ne_one hp2 hℓ hℓ2 hpℓ hk hord hcard
    hα δ, qChar_neg_one_mod4_three hp4] at hm
  by_cases h0 : negIndMod ℓ k α δ = 0
  · rw [ite_eq_left (mem_Q2_iff.mpr (.inl (by simp [h0]))), ite_eq_left h0] at hm
    rw [ite_eq_left h0, hm]; ring
  · by_cases hlk : negIndMod ℓ k α δ = ℓ ^ k
    · rw [ite_eq_left (mem_Q2_iff.mpr (.inl (by simp [hlk]))), ite_eq_right h0,
        ite_eq_left hlk] at hm; rw [ite_eq_right h0, ite_eq_left hlk, hm]; ring
    · by_cases h3 : negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k
      · rw [ite_eq_left (mem_Q2_iff.mpr (.inr (.inr h3))), ite_eq_right h0, ite_eq_right hlk,
          ite_eq_left h3] at hm; rw [ite_eq_right h0, ite_eq_right hlk, ite_eq_left h3, hm]; ring
      · by_cases h2 : negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k
        · rw [ite_eq_left (mem_Q2_iff.mpr (.inr (.inl h2))), ite_eq_right h0, ite_eq_right hlk,
            ite_eq_right h3, ite_eq_left h2] at hm
          rw [ite_eq_right h0, ite_eq_right hlk, ite_eq_right h3, ite_eq_left h2, hm]; ring
        · rw [ite_eq_right (by rw [mem_Q2_iff]; simp [h0, hlk, h2, h3]), ite_eq_right h0,
            ite_eq_right hlk, ite_eq_right h3, ite_eq_right h2] at hm
          rw [ite_eq_right h0, ite_eq_right hlk, ite_eq_right h3, ite_eq_right h2, hm]; ring

/-- Lemma `LX2(4)`, repaired rational division form with $(-1)^s$ when
$\ell \not\equiv 1 \pmod p$ and $p \equiv 3 \pmod 4$. -/
theorem countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_ne_one_mod_four_three_div {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hfq : IsQuadraticDual p fStar) {γ δ : Fq} (hfγ : fStar γ ≠ 0) (hδ : δ ≠ 0)
    (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 3) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k; let sqq : ℂ := (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ)
    let hfγc : ℂ := (quadraticChar (ZMod p) (fStar γ) : ℂ)
    let χt₁ : ℂ := (quadraticChar (ZMod p) (eTot ℓ k : ZMod p) : ℂ)
    let χt₂ : ℂ := (quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p) : ℂ)
    let σs : ℂ := ((-1 : ℂ) ^ sParam p ℓ k)
    (countCodewordZero2 p ℓ k f γ δ : ℂ) =
      q ^ 2 / (p : ℂ) ^ 2 + (ε : ℂ) * sqrtPStar p ^ eTot ℓ k *
        (if negIndMod ℓ k α δ = 0 then
          q * ((p : ℂ) - 1) / (p : ℂ) ^ 2 + sqq / p * (1 - σs * hfγc * χt₁) -
            (q + sqq) / ((p : ℂ) * (ℓ : ℂ) ^ (k - 1))
        else if negIndMod ℓ k α δ = ℓ ^ k then
          q * ((p : ℂ) - 1) / (p : ℂ) ^ 2 + sqq / p * (1 + σs * hfγc * χt₁) -
            (q + sqq) / ((p : ℂ) * (ℓ : ℂ) ^ (k - 1))
        else if negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
          q * ((p : ℂ) - 1) / (p : ℂ) ^ 2 + sqq / p * (1 + σs * hfγc * χt₂) -
            (q + sqq) / ((p : ℂ) * (ℓ : ℂ) ^ (k - 1))
        else if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
          q * ((p : ℂ) - 1) / (p : ℂ) ^ 2 + sqq / p * (1 - σs * hfγc * χt₂) -
            (q + sqq) / ((p : ℂ) * (ℓ : ℂ) ^ (k - 1))
        else q * ((p : ℂ) - 1) / (p : ℂ) ^ 2 - (q + sqq) / ((p : ℂ) * (ℓ : ℂ) ^ (k - 1))) - 1 := by
  intro q sqq hfγc χt₁ χt₂ σs; have hp : p.Prime := Fact.out
  have hZ := congrArg (Int.cast (R := ℂ))
    (countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_ne_one_mod_four_three hp2 hℓ hℓ2 hpℓ hk
      hord hcard hα hf hfq hfγ hδ hmod hp4)
  push_cast at hZ; rw [zmod_ell_pow_cast] at hZ
  rw [hZ, sqrtPStar_pow_eTot_eq hℓ hℓ2 hk, ← q_sq_div_p_sq hℓ hℓ2 hk, ← q_div_p hℓ hℓ2 hk,
    sParam_eq_sqrt_div hp hp2 hℓ hℓ2 hpℓ hk hord]
  dsimp only [q, sqq, hfγc, χt₁, χt₂, σs]
  rw [real_sqrt_pow_eTot hℓ hℓ2 hk, p_pow_eTot_eq_sq hℓ hℓ2 hk, ell_pow_pred_c hk]
  split_ifs <;> field_simp [Nat.cast_ne_zero.mpr hp.ne_zero, Nat.cast_ne_zero.mpr hℓ.ne_zero]

/-- Verbatim Lemma `LX2(4)` in integer form when
$\ell \not\equiv 1 \pmod p$, $p \equiv 3 \pmod 4$, and $s = (p^{e/2} + 1)/(2\ell^k)$ is even. -/
theorem countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_ne_one_mod_four_three_of_even_sParam
    {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) (hs : Even (sParam p ℓ k)) {f fStar : Fq → ZMod p}
    {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar) {γ δ : Fq}
    (hfγ : fStar γ ≠ 0) (hδ : δ ≠ 0) (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 3) :
    (countCodewordZero2 p ℓ k f γ δ : ℤ) =
      (p : ℤ) ^ (2 * eTot ℓ k - 2) + ε * spsDivP p ℓ k *
        (if negIndMod ℓ k α δ = 0 then
          (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) + (p : ℤ) ^ eHalf ℓ k *
            (1 - quadraticChar (ZMod p) (fStar γ) * quadraticChar (ZMod p) (eTot ℓ k : ZMod p)) -
            2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * (p : ℤ) ^ eHalf ℓ k
        else if negIndMod ℓ k α δ = ℓ ^ k then
          (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) + (p : ℤ) ^ eHalf ℓ k *
            (1 + quadraticChar (ZMod p) (fStar γ) * quadraticChar (ZMod p) (eTot ℓ k : ZMod p)) -
            2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * (p : ℤ) ^ eHalf ℓ k
        else if negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
          (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) + (p : ℤ) ^ eHalf ℓ k *
            (1 + quadraticChar (ZMod p) (fStar γ) *
              quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)) -
            2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * (p : ℤ) ^ eHalf ℓ k
        else if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
          (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) + (p : ℤ) ^ eHalf ℓ k *
            (1 - quadraticChar (ZMod p) (fStar γ) *
              quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)) -
            2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * (p : ℤ) ^ eHalf ℓ k
        else (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) -
            2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * (p : ℤ) ^ eHalf ℓ k) - 1 := by
  simpa [hs.neg_one_pow] using
    countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_ne_one_mod_four_three
      hp2 hℓ hℓ2 hpℓ hk hord hcard hα hf hfq hfγ hδ hmod hp4

/-- Verbatim Lemma `LX2(4)` in rational division form matching the paper when
$\ell \not\equiv 1 \pmod p$, $p \equiv 3 \pmod 4$, and $s = (p^{e/2} + 1)/(2\ell^k)$ is even. -/
theorem countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_ne_one_mod_four_three_div_of_even_sParam
    {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) (hs : Even (sParam p ℓ k)) {f fStar : Fq → ZMod p}
    {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar) {γ δ : Fq}
    (hfγ : fStar γ ≠ 0) (hδ : δ ≠ 0) (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 3) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k; let sqq : ℂ := (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ)
    let hfγc : ℂ := (quadraticChar (ZMod p) (fStar γ) : ℂ)
    let χt₁ : ℂ := (quadraticChar (ZMod p) (eTot ℓ k : ZMod p) : ℂ)
    let χt₂ : ℂ := (quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p) : ℂ)
    (countCodewordZero2 p ℓ k f γ δ : ℂ) =
      q ^ 2 / (p : ℂ) ^ 2 + (ε : ℂ) * sqrtPStar p ^ eTot ℓ k *
        (if negIndMod ℓ k α δ = 0 then
          q * ((p : ℂ) - 1) / (p : ℂ) ^ 2 + sqq / p * (1 - hfγc * χt₁) -
            (q + sqq) / ((p : ℂ) * (ℓ : ℂ) ^ (k - 1))
        else if negIndMod ℓ k α δ = ℓ ^ k then
          q * ((p : ℂ) - 1) / (p : ℂ) ^ 2 + sqq / p * (1 + hfγc * χt₁) -
            (q + sqq) / ((p : ℂ) * (ℓ : ℂ) ^ (k - 1))
        else if negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then
          q * ((p : ℂ) - 1) / (p : ℂ) ^ 2 + sqq / p * (1 + hfγc * χt₂) -
            (q + sqq) / ((p : ℂ) * (ℓ : ℂ) ^ (k - 1))
        else if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k then
          q * ((p : ℂ) - 1) / (p : ℂ) ^ 2 + sqq / p * (1 - hfγc * χt₂) -
            (q + sqq) / ((p : ℂ) * (ℓ : ℂ) ^ (k - 1))
        else q * ((p : ℂ) - 1) / (p : ℂ) ^ 2 - (q + sqq) / ((p : ℂ) * (ℓ : ℂ) ^ (k - 1))) - 1 := by
  intro q sqq hfγc χt₁ χt₂
  have h := countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_ne_one_mod_four_three_div
    hp2 hℓ hℓ2 hpℓ hk hord hcard hα hf hfq hfγ hδ hmod hp4
  dsimp only at h ⊢; rwa [hs.neg_one_pow, one_mul] at h

end LemmaLX2Body

end LemmaLX2

end Papers.arxiv_2510_25578

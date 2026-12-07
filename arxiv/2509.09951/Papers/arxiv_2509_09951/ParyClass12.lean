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

import Papers.arxiv_2509_09951.Preliminaries
import Papers.arxiv_2509_09951.BaseCode
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# First and Second Classes of Optimal $p$-ary Cyclic Codes

Formalizes Subsections 3.1 and 3.2 (`Lemmas 3.3, 3.6`, `Theorems 3.4, 3.7`, and `Remarks 1–2`) of
`arXiv:2509.09951v1` (*Several new classes of optimal $p$-ary cyclic codes*), establishing the
first two families of distance-optimal $[p^m - 1, p^m - 2m - 2, 4]$ cyclic codes over
$\mathbb{F}_p$ ($p \ge 5$ prime) with $s = (p^m + 1) / 2$, using standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.09951».lemma_3_3_coset_t`
* `Papers.«arxiv-2509.09951».theorem_3_4_optimal_code`
* `Papers.«arxiv-2509.09951».remark_1_p_eq_five_special_case`
* `Papers.«arxiv-2509.09951».lemma_3_6_coset_t`
* `Papers.«arxiv-2509.09951».theorem_3_7_optimal_code`
* `Papers.«arxiv-2509.09951».remark_2_equivalent_to_p_pow_sub_two`

## Source correspondence

* `Fang_Mengen.tex` (`arXiv:2509.09951v1`), Subsection 3.1
  (Lemma 3.3, Theorem 3.4, Remark 1) and Subsection 3.2 (Lemma 3.6, Theorem 3.7, Remark 2).

## Formalization notes

* **Theorem 3.7, Case (ii) (`Fang_Mengen.tex`, line 295, `arXiv:2509.09951v1`)**: from
  $1 + d_2 + d_3 = 0$, the identity reads $d_2^2 - d_3^2 - 1 = 2d_3$ (not $-2d_3$), yielding
  $d_2 z^2 + 2z - d_2 = 0$ rather than $d_2 z^2 - 2z - d_2 = 0$. The proof here uses the
  corrected quadratic identity to apply Lemmas 2.5 and 2.6.
-/

public section

namespace Papers.arxiv_2509_09951

open Finset Polynomial TauCeti ZMod

/-! ### Subsection 3.1: First Class of Optimal $p$-ary Cyclic Codes -/

section Class1

/-- **Lemma 3.3**: for an odd prime `p ≥ 5`, even `m > 2`, and `0 ≤ r ≤ m - 1` with
`r = 0` or `Nat.Coprime r m`, letting `s = (p^m + 1)/2` and `t = (p^m - 1)/2 + p^r + 1`,
we have `t ∉ C_s` and `#(C_t) = m`. -/
theorem lemma_3_3_coset_t {p m r : ℕ} (hp_prime : Nat.Prime p) (hp : 5 ≤ p) (hm2 : 2 < m)
    (hm_even : Even m) (hr : r ≤ m - 1) (hr_cond : r = 0 ∨ Nat.Coprime r m) :
    let s : ZMod (p ^ m - 1) := (((p ^ m + 1) / 2 : ℕ) : ZMod (p ^ m - 1))
    let t : ZMod (p ^ m - 1) := (((p ^ m - 1) / 2 + p ^ r + 1 : ℕ) : ZMod (p ^ m - 1))
    t ∉ cyclotomicCoset (p ^ m - 1) p s ∧ #(cyclotomicCoset (p ^ m - 1) p t) = m := by
  have hm4 : 4 ≤ m := by rcases hm_even with ⟨k, rfl⟩; omega
  have hp_odd : Odd p := prime_odd_of_ge_five hp_prime hp
  have hP_odd : Odd (p ^ m) := hp_odd.pow
  have hP_ge : 5 ^ 4 ≤ p ^ m :=
    le_trans (Nat.pow_le_pow_left hp 4) (Nat.pow_le_pow_right (by omega) hm4)
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  set s_nat := (p ^ m + 1) / 2; set t_nat := (p ^ m - 1) / 2 + p ^ r + 1
  have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp_prime.pos
  have hpr_le : p ^ r ≤ p ^ (m - 1) := Nat.pow_le_pow_right hp_prime.pos hr
  have hpm1_mul := pow_pred_mul_five_le hp (by omega : 1 ≤ m)
  have h2_half : p ^ m - 1 = 2 * ((p ^ m - 1) / 2) := by rcases hP_odd with ⟨u, hu⟩; omega
  have ht_bounds : 1 ≤ t_nat ∧ t_nat ≤ p ^ m - 2 := ⟨by omega, by omega⟩
  have hnot_mem : (t_nat : ZMod (p ^ m - 1)) ∉
      cyclotomicCoset (p ^ m - 1) p (s_nat : ZMod (p ^ m - 1)) := by
    intro hmem; obtain ⟨k, hk⟩ := ZMod.mem_cyclotomicCoset.mp hmem
    set j := k % m; have hj_lt : j < m := Nat.mod_lt k (by omega)
    have hkj : (t_nat : ZMod (p ^ m - 1)) =
        (s_nat : ZMod (p ^ m - 1)) * (p : ZMod (p ^ m - 1)) ^ j := by
      rw [hk, ← Nat.div_add_mod k m, pow_add, pow_mul,
        zmod_prime_pow_m_eq_one hp_prime.one_lt (by omega), one_pow, one_mul]
    rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
    · simp only [hj0, pow_zero, mul_one] at hkj
      have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp
        (by rw [Nat.cast_sub (by omega), hkj, sub_self] :
          ((t_nat - s_nat : ℕ) : ZMod (p ^ m - 1)) = 0)
      have hle := Nat.le_of_dvd hpr_pos ((show t_nat - s_nat = p ^ r by omega) ▸ hdvd); omega
    · have hpj_gt : 5 ≤ p ^ j := le_trans hp (Nat.le_self_pow hj_pos.ne' p)
      have hs_eq_half : s_nat = (p ^ m - 1) / 2 + 1 := by omega
      have hge_t : t_nat ≤ s_nat * p ^ j := by
        have : s_nat * 5 ≤ s_nat * p ^ j := Nat.mul_le_mul_left _ hpj_gt
        omega
      have hdvd_full : (p ^ m - 1) ∣ s_nat * p ^ j - t_nat :=
        (ZMod.natCast_eq_zero_iff _ _).mp
          (by rw [Nat.cast_sub hge_t, Nat.cast_mul, Nat.cast_pow, ← hkj, sub_self])
      have hdvd_term : (p ^ m - 1) ∣ ((p ^ m - 1) / 2) * (p ^ j - 1) := by
        rcases hp_odd.pow (n := j) with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        calc (p ^ m - 1) / 2 * (p ^ j - 1) = (p ^ m - 1) / 2 * (2 * u) := by
              rw [show p ^ j - 1 = 2 * u by omega]
          _ = 2 * ((p ^ m - 1) / 2) * u := by ring
          _ = (p ^ m - 1) * u := by rw [← h2_half]
      have hdecomp : ∀ i : ℕ, 1 ≤ i →
          s_nat * p ^ i = ((p ^ m - 1) / 2) * (p ^ i - 1) + (p ^ m - 1) / 2 + p ^ i := by
        intro i hi; calc s_nat * p ^ i = ((p ^ m - 1) / 2 + 1) * p ^ i := by rw [hs_eq_half]
          _ = ((p ^ m - 1) / 2) * ((p ^ i - 1) + 1) + p ^ i := by
              rw [Nat.sub_add_cancel (Nat.one_le_pow i p hp_prime.pos)]; ring
          _ = ((p ^ m - 1) / 2) * (p ^ i - 1) + (p ^ m - 1) / 2 + p ^ i := by ring
      rcases eq_or_lt_of_le (Nat.zero_le r) with hr0 | hr_pos
      · have hid : s_nat * p ^ j - t_nat = ((p ^ m - 1) / 2) * (p ^ j - 1) + (p ^ j - 2) := by
          have hd := hdecomp j hj_pos
          have ht0 : t_nat = (p ^ m - 1) / 2 + 2 := by simp [t_nat, hr0]
          omega
        have hpj_le : p ^ j ≤ p ^ (m - 1) := Nat.pow_le_pow_right hp_prime.pos (by omega)
        have hle := Nat.le_of_dvd (by omega)
          ((Nat.dvd_add_right hdvd_term).mp (hid ▸ hdvd_full)); omega
      · have hp1_dvd_pm : p - 1 ∣ p ^ m - 1 := by simpa using Nat.sub_dvd_pow_sub_pow p 1 m
        rcases lt_trichotomy r j with hrj | rfl | hjr
        · have hpr_lt_pj : p ^ r < p ^ j := Nat.pow_lt_pow_right hp_prime.one_lt hrj
          have hid : s_nat * p ^ j - t_nat =
              ((p ^ m - 1) / 2) * (p ^ j - 1) + (p ^ j - p ^ r - 1) := by
            have hd := hdecomp j hj_pos; omega
          have hdvd_rem : p - 1 ∣ p ^ j - p ^ r - 1 :=
            hp1_dvd_pm.trans ((Nat.dvd_add_right hdvd_term).mp (hid ▸ hdvd_full))
          have hdvd_diff : p - 1 ∣ p ^ j - p ^ r := by
            rw [show p ^ j - p ^ r = p ^ r * (p ^ (j - r) - 1) by
              rw [Nat.mul_sub_left_distrib, ← pow_add, Nat.add_sub_cancel' hrj.le, mul_one]]
            exact dvd_mul_of_dvd_right (by simpa using Nat.sub_dvd_pow_sub_pow p 1 (j - r)) _
          have hdvd1 : p - 1 ∣ 1 := by
            conv_rhs => rw [← show (p ^ j - p ^ r) - (p ^ j - p ^ r - 1) = 1 by omega]
            exact Nat.dvd_sub hdvd_diff hdvd_rem
          exact absurd (Nat.le_of_dvd Nat.one_pos hdvd1) (by omega)
        · have hid : (s_nat * p ^ j - t_nat) + 1 = ((p ^ m - 1) / 2) * (p ^ j - 1) := by
            have hd := hdecomp j hj_pos; omega
          exact absurd (Nat.le_of_dvd Nat.one_pos
            ((Nat.dvd_add_right hdvd_full).mp (hid ▸ hdvd_term))) (by omega)
        · have hpj_lt_pr : p ^ j < p ^ r := Nat.pow_lt_pow_right hp_prime.one_lt hjr
          have hid : (s_nat * p ^ j - t_nat) + (p ^ r + 1 - p ^ j) =
              ((p ^ m - 1) / 2) * (p ^ j - 1) := by
            have hd := hdecomp j hj_pos; omega
          have hdvd_rem : p - 1 ∣ p ^ r + 1 - p ^ j :=
            hp1_dvd_pm.trans ((Nat.dvd_add_right hdvd_full).mp (hid ▸ hdvd_term))
          have hdvd_diff : p - 1 ∣ p ^ r - p ^ j := by
            rw [show p ^ r - p ^ j = p ^ j * (p ^ (r - j) - 1) by
              rw [Nat.mul_sub_left_distrib, ← pow_add, Nat.add_sub_cancel' hjr.le, mul_one]]
            exact dvd_mul_of_dvd_right (by simpa using Nat.sub_dvd_pow_sub_pow p 1 (r - j)) _
          have hdvd1 : p - 1 ∣ 1 := by
            conv_rhs => rw [← show (p ^ r + 1 - p ^ j) - (p ^ r - p ^ j) = 1 by omega]
            exact Nat.dvd_sub hdvd_rem hdvd_diff
          exact absurd (Nat.le_of_dvd Nat.one_pos hdvd1) (by omega)
  refine ⟨hnot_mem, ?_⟩
  rcases hr_cond with hr0 | hcop_rm
  · have hdvd4 : Nat.gcd t_nat (p ^ m - 1) ∣ 4 := by
      rw [← show 2 * t_nat - (p ^ m - 1) = 4 by simp [t_nat, hr0]; omega]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2) (Nat.gcd_dvd_right _ _)
    have hle4 := Nat.le_of_dvd (by decide) hdvd4
    exact lemma_2_2_card_cyclotomicCoset_of_lt hp_prime (by omega)
      ht_bounds.1 ht_bounds.2 (by omega)
  · refine lemma_2_2_card_cyclotomicCoset_of_not_dvd hp_prime (by omega) ht_bounds.1 ht_bounds.2 ?_
    intro h hh_pos hh_lt hdvd
    set g₁ := Nat.gcd t_nat (p ^ m - 1); set g₂ := Nat.gcd (p ^ h - 1) (p ^ m - 1)
    have hg₁_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left _ (by omega)
    have hg₂_pos : 0 < g₂ := Nat.gcd_pos_of_pos_left _
      (Nat.sub_pos_of_lt (Nat.one_lt_pow hh_pos.ne' hp_prime.one_lt))
    have hg₁_dvd : g₁ ∣ 2 * (p ^ r + 1) := by
      rw [← show 2 * t_nat - (p ^ m - 1) = 2 * (p ^ r + 1) by omega]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2) (Nat.gcd_dvd_right _ _)
    have hg_mr : Nat.gcd m r = 1 := hcop_rm.symm.gcd_eq_one
    have hg₁_le : g₁ ≤ 2 * (p + 1) := by
      have hdvd2 : g₁ ∣ 2 * Nat.gcd (p ^ m - 1) (p ^ r + 1) := by
        rw [← Nat.gcd_mul_left]
        exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2) hg₁_dvd
      rw [lemma_2_1_gcd_pow_sub_one_pow_add_one_of_even p (by simpa [hg_mr] using hm_even),
        hg_mr, pow_one] at hdvd2
      exact Nat.le_of_dvd (by omega) hdvd2
    have hghm_le : Nat.gcd h m ≤ m / 2 := by
      have hlt_m : Nat.gcd h m < m :=
        lt_of_le_of_lt (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h m)) hh_lt
      rcases Nat.gcd_dvd_right h m with ⟨q, hq⟩
      have hq2 : 2 ≤ q := by
        rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hq0
        · simp at hq; omega
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq0) with rfl | hq1
          · simp at hq; omega
          · omega
      have hmul2 : Nat.gcd h m * 2 ≤ Nat.gcd h m * q := Nat.mul_le_mul_left _ hq2
      omega
    have hg₂_le : g₂ ≤ p ^ (m / 2) - 1 := by
      dsimp [g₂]
      rw [lemma_2_1_gcd_pow_sub_one p h m]
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right hp_prime.pos hghm_le) 1
    have hprod_lt : g₁ * g₂ < p ^ m - 1 := by
      rcases hm_even with ⟨k, rfl⟩
      have hpk_ge : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp_prime.pos (by omega)
      have hpk_pos : 1 < p ^ k := Nat.one_lt_pow (by omega) hp_prime.one_lt
      rw [show (k + k) / 2 = k by omega] at hg₂_le
      have hfac : p ^ (k + k) - 1 = (p ^ k - 1) * (p ^ k + 1) := by
        rw [← two_mul, mul_comm 2 k, pow_mul, mul_comm (p ^ k - 1)]
        simpa only [one_pow] using Nat.sq_sub_sq (p ^ k) 1
      have h5p : 5 * p ≤ p ^ 2 := by nlinarith
      have hlt2 : 2 * (p + 1) < p ^ k + 1 := by omega
      have hmul_lt : 2 * (p + 1) * (p ^ k - 1) < (p ^ k - 1) * (p ^ k + 1) := by
        rw [mul_comm (p ^ k - 1) (p ^ k + 1)]; exact Nat.mul_lt_mul_of_pos_right hlt2 (by omega)
      have hprod1 := Nat.mul_le_mul hg₁_le hg₂_le; omega
    exact absurd (Nat.le_of_dvd (Nat.mul_pos hg₁_pos hg₂_pos) hdvd) (by omega)

private lemma thm_3_4_case_111 {p r : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p)
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
    {d₂ d₃ : ZMod p} (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0) {x₁ x₂ x₃ : E} (hx₂₃ : x₂ ≠ x₃)
    (h1d : 1 + algebraMap (ZMod p) E d₂ + algebraMap (ZMod p) E d₃ = 0)
    (hs_eq : (quadraticChar E x₁ : E) * x₁ +
      algebraMap (ZMod p) E d₂ * ((quadraticChar E x₂ : E) * x₂) +
      algebraMap (ZMod p) E d₃ * ((quadraticChar E x₃ : E) * x₃) = 0)
    (ht_eq : (quadraticChar E x₁ : E) * x₁ ^ (p ^ r + 1) +
      algebraMap (ZMod p) E d₂ * ((quadraticChar E x₂ : E) * x₂ ^ (p ^ r + 1)) +
      algebraMap (ZMod p) E d₃ * ((quadraticChar E x₃ : E) * x₃ ^ (p ^ r + 1)) = 0)
    (hμ₁ : quadraticChar E x₁ = 1) (hμ₂ : quadraticChar E x₂ = 1)
    (hμ₃ : quadraticChar E x₃ = 1) : False := by
  have hcharE : CharP E p := charP_of_algebra_zmod
  set D₂ := algebraMap (ZMod p) E d₂; set D₃ := algebraMap (ZMod p) E d₃
  rw [hμ₁, hμ₂, hμ₃] at hs_eq ht_eq; simp only [Int.cast_one, one_mul] at hs_eq ht_eq
  have hx₁_pow : x₁ ^ (p ^ r + 1) =
      (-D₂ * x₂ ^ (p ^ r) - D₃ * x₃ ^ (p ^ r)) * (-D₂ * x₂ - D₃ * x₃) := by
    rw [show x₁ = -D₂ * x₂ - D₃ * x₃ by linear_combination hs_eq, pow_succ,
      show -D₂ * x₂ - D₃ * x₃ = (-1 : E) * (D₂ * x₂) + (-1 : E) * (D₃ * x₃) by ring,
      add_pow_char_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      ((prime_odd_of_ge_five Fact.out hp).pow (n := r)).neg_one_pow,
      algebraMap_zmod_pow_prime_pow, algebraMap_zmod_pow_prime_pow]; ring
  rw [hx₁_pow] at ht_eq
  have hfac : (-D₂ * x₂ ^ (p ^ r) - D₃ * x₃ ^ (p ^ r)) * (-D₂ * x₂ - D₃ * x₃) +
      D₂ * x₂ ^ (p ^ r + 1) + D₃ * x₃ ^ (p ^ r + 1) =
      -D₂ * D₃ * (x₂ ^ (p ^ r) - x₃ ^ (p ^ r)) * (x₂ - x₃) := by
    rw [pow_succ', pow_succ', show D₃ = -1 - D₂ by linear_combination h1d]; ring
  rw [hfac] at ht_eq
  have hzero1 := (mul_eq_zero.mp (by linear_combination ht_eq :
    (-D₂ * D₃) * ((x₂ ^ (p ^ r) - x₃ ^ (p ^ r)) * (x₂ - x₃)) = 0)).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr (algebraMap_zmod_ne_zero hd₂)) (algebraMap_zmod_ne_zero hd₃))
  rcases mul_eq_zero.mp hzero1 with hpow_eq | hlin_eq
  · exact hx₂₃ (frobenius_pow_injective r (sub_eq_zero.mp hpow_eq))
  · exact hx₂₃ (sub_eq_zero.mp hlin_eq)

private lemma thm_3_4_case_11m1 {p m r : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) (hm : 1 ≤ m)
    (hm4 : 4 ∣ m) (hr_cond : r = 0 ∨ Nat.Coprime r m)
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
    (hcard : Fintype.card E = p ^ m) {d₂ d₃ : ZMod p} (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0)
    {x₁ x₂ x₃ : E} (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0)
    (h1d : 1 + algebraMap (ZMod p) E d₂ + algebraMap (ZMod p) E d₃ = 0)
    (hs_eq : (quadraticChar E x₁ : E) * x₁ +
      algebraMap (ZMod p) E d₂ * ((quadraticChar E x₂ : E) * x₂) +
      algebraMap (ZMod p) E d₃ * ((quadraticChar E x₃ : E) * x₃) = 0)
    (ht_eq : (quadraticChar E x₁ : E) * x₁ ^ (p ^ r + 1) +
      algebraMap (ZMod p) E d₂ * ((quadraticChar E x₂ : E) * x₂ ^ (p ^ r + 1)) +
      algebraMap (ZMod p) E d₃ * ((quadraticChar E x₃ : E) * x₃ ^ (p ^ r + 1)) = 0)
    (hμ₁ : quadraticChar E x₁ = 1) (hμ₂ : quadraticChar E x₂ = 1)
    (hμ₃ : quadraticChar E x₃ = -1) : False := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  have hp_odd : Odd p := prime_odd_of_ge_five hp_prime hp
  have hcharE : CharP E p := charP_of_algebra_zmod
  have hring : ringChar E ≠ 2 := ringChar_ne_two_of_ge_five hp
  have h2ne0 : (2 : E) ≠ 0 := two_ne_zero_of_ge_five hp
  set D₂ := algebraMap (ZMod p) E d₂; set D₃ := algebraMap (ZMod p) E d₃
  have hD₂ : D₂ ≠ 0 := algebraMap_zmod_ne_zero hd₂; have hD₃ : D₃ ≠ 0 := algebraMap_zmod_ne_zero hd₃
  rw [hμ₁, hμ₂, hμ₃] at hs_eq ht_eq
  simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul] at hs_eq ht_eq
  have hx₁_pow : x₁ ^ (p ^ r + 1) =
      (-D₂ * x₂ ^ (p ^ r) + D₃ * x₃ ^ (p ^ r)) * (-D₂ * x₂ + D₃ * x₃) := by
    rw [show x₁ = -D₂ * x₂ + D₃ * x₃ by linear_combination hs_eq, pow_succ,
      show -D₂ * x₂ + D₃ * x₃ = (-1 : E) * (D₂ * x₂) + D₃ * x₃ by ring,
      add_pow_char_pow, mul_pow, mul_pow, mul_pow, (hp_odd.pow (n := r)).neg_one_pow,
      algebraMap_zmod_pow_prime_pow, algebraMap_zmod_pow_prime_pow]; ring
  rw [hx₁_pow] at ht_eq
  have hrel : D₂ * (x₂ + x₃) ^ (p ^ r + 1) + 2 * x₃ ^ (p ^ r + 1) = 0 := by
    have hfac : -D₃ * (D₂ * (x₂ + x₃) ^ (p ^ r + 1) + 2 * x₃ ^ (p ^ r + 1)) = 0 := by
      rw [pow_succ, add_pow_char_pow]
      calc -D₃ * (D₂ * ((x₂ ^ (p ^ r) + x₃ ^ (p ^ r)) * (x₂ + x₃)) + 2 * x₃ ^ (p ^ r + 1))
          = (-D₂ * x₂ ^ (p ^ r) + D₃ * x₃ ^ (p ^ r)) * (-D₂ * x₂ + D₃ * x₃) +
              D₂ * x₂ ^ (p ^ r + 1) + D₃ * -x₃ ^ (p ^ r + 1) := by
                rw [pow_succ', pow_succ', show D₃ = -1 - D₂ by linear_combination h1d]; ring
        _ = 0 := ht_eq
    exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr hD₃)
  set θ : E := (x₂ + x₃) / x₃
  have hθ_sub : θ - 1 = x₂ / x₃ := by dsimp [θ]; rw [div_sub_one hx₃, add_sub_cancel_right]
  have hθ1 : θ ≠ 1 := by rw [ne_eq, sub_eq_zero.symm, hθ_sub]; exact div_ne_zero hx₂ hx₃
  have hθ0 : θ ≠ 0 := fun h0 ↦ by
    have hx23 : x₂ + x₃ = 0 := (div_eq_zero_iff.mp h0).resolve_right hx₃
    rw [hx23, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_add] at hrel
    exact mul_ne_zero h2ne0 (pow_ne_zero _ hx₃) hrel
  have hθ_pow : θ ^ (p ^ r + 1) = algebraMap (ZMod p) E (-2 * d₂⁻¹) := by
    have hmul : D₂ * θ ^ (p ^ r + 1) + 2 = 0 := by
      have h1 : (D₂ * (x₂ + x₃) ^ (p ^ r + 1) + 2 * x₃ ^ (p ^ r + 1)) / x₃ ^ (p ^ r + 1) = 0 := by
        rw [hrel, zero_div]
      rwa [add_div, mul_div_assoc, ← div_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hx₃)] at h1
    have hinv : D₂ * algebraMap (ZMod p) E d₂⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hd₂, map_one]
    have h2 : D₂ * (θ ^ (p ^ r + 1) - algebraMap (ZMod p) E (-2 * d₂⁻¹)) = 0 := by
      rw [map_mul, map_neg, map_ofNat]
      calc D₂ * (θ ^ (p ^ r + 1) - -2 * algebraMap (ZMod p) E d₂⁻¹)
          = (D₂ * θ ^ (p ^ r + 1) + 2) - 2 * (1 - D₂ * algebraMap (ZMod p) E d₂⁻¹) := by ring
        _ = 0 := by rw [hmul, hinv]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hD₂)
  have h2zmod : (-2 * d₂⁻¹ : ZMod p) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr fun h0 ↦
    absurd (Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa using h0)))
      (by omega)) (inv_ne_zero hd₂)
  have hθ_ord1 : θ ^ ((p ^ r + 1) * (p - 1)) = 1 := by
    rw [pow_mul, hθ_pow, ← map_pow, ZMod.pow_card_sub_one_eq_one h2zmod, map_one]
  have hgcd_dvd : Nat.gcd ((p ^ r + 1) * (p - 1)) (p ^ m - 1) ∣ p ^ 2 - 1 := by
    have hadd_dvd : Nat.gcd (p ^ r + 1) (p ^ m - 1) ∣ p + 1 := by
      rcases hr_cond with rfl | hcop_rm
      · simp only [pow_zero]
        exact (Nat.gcd_dvd_left _ _).trans (by rcases hp_odd with ⟨u, rfl⟩; exact ⟨u + 1, by ring⟩)
      · have hg_mr : Nat.gcd m r = 1 := hcop_rm.symm.gcd_eq_one
        rw [Nat.gcd_comm, lemma_2_1_gcd_pow_sub_one_pow_add_one_of_even p
          (by simpa [hg_mr] using hm4.even (by decide)), hg_mr, pow_one]
    rcases (by simpa using Nat.sub_dvd_pow_sub_pow p 1 m : p - 1 ∣ p ^ m - 1) with ⟨q, hq⟩
    rw [hq, show Nat.gcd ((p ^ r + 1) * (p - 1)) ((p - 1) * q) =
        (p - 1) * Nat.gcd (p ^ r + 1) q by rw [mul_comm (p ^ r + 1), Nat.gcd_mul_left],
      show p ^ 2 - 1 = (p - 1) * (p + 1) by
        rw [mul_comm]; simpa only [one_pow] using Nat.sq_sub_sq p 1]
    have hq_dvd : Nat.gcd (p ^ r + 1) q ∣ Nat.gcd (p ^ r + 1) (p ^ m - 1) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((Nat.gcd_dvd_right _ _).trans ⟨p - 1, by rw [hq, mul_comm]⟩)
    exact Nat.mul_dvd_mul_left _ (hq_dvd.trans hadd_dvd)
  have hθ_sq : θ ^ (p ^ 2 - 1) = 1 := by
    rcases hgcd_dvd with ⟨k, hk⟩
    rw [hk, pow_mul, pow_gcd_eq_one.mpr ⟨hθ_ord1,
      hcard ▸ FiniteField.pow_card_sub_one_eq_one θ hθ0⟩, one_pow]
  have hθ_frob : (θ - 1) ^ (p ^ 2) = θ - 1 := by
    have hθ_p2 : θ ^ (p ^ 2) = θ := by
      rw [← Nat.sub_add_cancel (Nat.one_le_pow 2 p hp_prime.pos), pow_succ, hθ_sq, one_mul]
    rw [sub_eq_add_neg, add_pow_char_pow, hθ_p2, (hp_odd.pow (n := 2)).neg_one_pow]
  have hθ_half : (θ - 1) ^ ((p ^ m - 1) / 2) = 1 := by
    rcases hm4 with ⟨k, rfl⟩
    have hlem := lemma_2_6_pow_sub_one_div_two_eq_one hp_odd.pow
      (Nat.one_lt_pow (by decide) hp_prime.one_lt) (even_two_mul k)
      (sub_ne_zero.mpr hθ1) hθ_frob
    rwa [← pow_mul, show 2 * (2 * k) = 4 * k by ring] at hlem
  have hθ_s : (θ - 1) ^ ((p ^ m + 1) / 2) = θ - 1 := by
    have hexp : (p ^ m + 1) / 2 = (p ^ m - 1) / 2 + 1 := by
      rcases hp_odd.pow (n := m) with ⟨u, hu⟩; omega
    rw [hexp, pow_succ, hθ_half, one_mul]
  have hx2_eq : x₂ = (θ - 1) * x₃ := by rw [hθ_sub, div_mul_cancel₀ _ hx₃]
  have hx2_neg : x₂ = -x₂ := by
    calc x₂ = x₂ ^ ((p ^ m + 1) / 2) := by
          rw [pow_add_one_div_two_eq_quadraticChar_mul hring hcard x₂, hμ₂, Int.cast_one, one_mul]
      _ = (θ - 1) ^ ((p ^ m + 1) / 2) * x₃ ^ ((p ^ m + 1) / 2) := by rw [hx2_eq, mul_pow]
      _ = (θ - 1) * (-x₃) := by
          rw [hθ_s, pow_add_one_div_two_eq_quadraticChar_mul hring hcard x₃, hμ₃,
            Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      _ = -((θ - 1) * x₃) := by ring
      _ = -x₂ := by rw [← hx2_eq]
  exact mul_ne_zero h2ne0 hx₂ (by linear_combination hx2_neg)

/-- **Theorem 3.4**: for an odd prime `p ≥ 5`, `m ≥ 1` with `4 ∣ m`, and `0 ≤ r ≤ m - 1` with
`r = 0` or `Nat.Coprime r m`, letting `s = (p^m + 1)/2` and `t = (p^m - 1)/2 + p^r + 1`, the
cyclic code `C_p(0, s, t)` has parameters `[p^m - 1, p^m - 2m - 2, 4]` and is distance-optimal.
-/
theorem theorem_3_4_optimal_code {p m r : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) (hm : 1 ≤ m)
    (hm4 : 4 ∣ m) (hr : r ≤ m - 1) (hr_cond : r = 0 ∨ Nat.Coprime r m)
    {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
    (hcard : Fintype.card E = p ^ m) {β : E} (hβ : IsPrimitiveRoot β (p ^ m - 1)) :
    (let s : ZMod (p ^ m - 1) := (((p ^ m + 1) / 2 : ℕ) : ZMod (p ^ m - 1))
    let t : ZMod (p ^ m - 1) := (((p ^ m - 1) / 2 + p ^ r + 1 : ℕ) : ZMod (p ^ m - 1))
    let C := cyclicCodeOfZeroSet (p := p) β {0, s, t}
    Module.finrank (ZMod p) C = p ^ m - 2 * m - 2 ∧
      (C : Set (Fin (p ^ m - 1) → ZMod p)).hammingMinDist = 4 ∧
      IsDistanceOptimal C) := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  have hp_odd : Odd p := prime_odd_of_ge_five hp_prime hp
  have hm_even : Even m := hm4.even (by decide)
  have hm_ge4 : 4 ≤ m := by rcases hm4 with ⟨k, rfl⟩; omega
  have hP_ge : 5 ^ 4 ≤ p ^ m :=
    le_trans (Nat.pow_le_pow_left hp 4) (Nat.pow_le_pow_right (by omega) hm_ge4)
  have hmod1 : p ^ m % 4 = 1 := by
    have hdvd4 := four_dvd_pow_sub_one_of_even hp_odd hm_even; omega
  have hring : ringChar E ≠ 2 := ringChar_ne_two_of_ge_five hp
  set s_nat := (p ^ m + 1) / 2; set t_nat := (p ^ m - 1) / 2 + p ^ r + 1
  set t : ZMod (p ^ m - 1) := (t_nat : ZMod (p ^ m - 1))
  have hpr_le : p ^ r ≤ p ^ (m - 1) := Nat.pow_le_pow_right hp_prime.pos hr
  have hpm1_mul := pow_pred_mul_five_le hp hm
  have ht_val : t.val = t_nat := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have ht0 : t ≠ 0 := fun h0 ↦ by
    have := congrArg ZMod.val h0; rw [ht_val, ZMod.val_zero] at this; omega
  obtain ⟨hts, ht_card⟩ := lemma_3_3_coset_t hp_prime hp (by omega) hm_even hr hr_cond
  refine optimal_three_zero_of_no_weight_three hp hm hmod1 hcard hβ ht0 hts ht_card ?_
  intro d₂ d₃ x₁ x₂ x₃ hd₂ hd₃ hx₁ hx₂ hx₃ hx₁₂ hx₁₃ hx₂₃ h1d hsd htd
  have hpow_t : ∀ y : E, y ^ t.val = (quadraticChar E y : E) * y ^ (p ^ r + 1) := fun y ↦ by
    rw [ht_val, show t_nat = s_nat + p ^ r by omega, pow_add,
      pow_add_one_div_two_eq_quadraticChar_mul hring hcard y, pow_succ]; ring
  refine wlog_quadraticChar_three (f := fun y ↦ y)
    (g := fun y ↦ (quadraticChar E y : E) * y ^ (p ^ r + 1))
    hd₂ hd₃ hx₁ hx₂ hx₃ hx₂₃ h1d ?_ ?_ ?_
    (fun hd₂' hd₃' _ hy₂ hy₃ hy₂₃ h1d' hs' ht' hq₁ hq₂ hq₃ ↦
      thm_3_4_case_111 hp hd₂' hd₃' hy₂₃ h1d' hs' ht' hq₁ hq₂ hq₃)
    (fun hd₂' hd₃' _ hy₂ hy₃ h1d' hs' ht' hq₁ hq₂ hq₃ ↦
      thm_3_4_case_11m1 hp hm hm4 hr_cond hcard hd₂' hd₃' hy₂ hy₃ h1d' hs' ht' hq₁ hq₂ hq₃)
  · rwa [pow_add_one_div_two_eq_quadraticChar_mul hring hcard x₁,
      pow_add_one_div_two_eq_quadraticChar_mul hring hcard x₂,
      pow_add_one_div_two_eq_quadraticChar_mul hring hcard x₃] at hsd
  · rwa [hpow_t x₁, hpow_t x₂, hpow_t x₃] at htd
  · intro e₂ e₃ y₁ y₂ y₃ u _ hyf hyg
    refine ⟨?_, ?_⟩
    · simp only [map_mul, Int.cast_mul]
      linear_combination ((quadraticChar E u : E) * u) * hyf
    · simp only [map_mul, Int.cast_mul, mul_pow]
      linear_combination ((quadraticChar E u : E) * u ^ (p ^ r + 1)) * hyg

/-- **Remark 1**: specialization of `theorem_3_4_optimal_code` to `p = 5` and `Nat.Coprime r m`
(recovering Fan–Zeng 2025). -/
theorem remark_1_p_eq_five_special_case {m r : ℕ} (hm : 1 ≤ m) (hm4 : 4 ∣ m)
    (hr : r ≤ m - 1) (hcop : Nat.Coprime r m)
    {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 5) E]
    (hcard : Fintype.card E = 5 ^ m) {β : E} (hβ : IsPrimitiveRoot β (5 ^ m - 1)) :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let s : ZMod (5 ^ m - 1) := (((5 ^ m + 1) / 2 : ℕ) : ZMod (5 ^ m - 1))
    let t : ZMod (5 ^ m - 1) := (((5 ^ m - 1) / 2 + 5 ^ r + 1 : ℕ) : ZMod (5 ^ m - 1))
    let C := cyclicCodeOfZeroSet (p := 5) β {0, s, t}
    Module.finrank (ZMod 5) C = 5 ^ m - 2 * m - 2 ∧
      (C : Set (Fin (5 ^ m - 1) → ZMod 5)).hammingMinDist = 4 ∧
      IsDistanceOptimal C := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact theorem_3_4_optimal_code (by decide) hm hm4 hr (Or.inr hcop) hcard hβ

end Class1

/-! ### Subsection 3.2: Second Class of Optimal $p$-ary Cyclic Codes -/

section Class2

/-- **Lemma 3.6**: for an odd prime `p ≥ 5`, even `m ≥ 2`, `0 ≤ r ≤ m - 1`, and `t` satisfying
`(p^m - 2) * t ≡ p^r [MOD p^m - 1]`, we have `#(C_t) = m` and `t ∉ C_s`. -/
theorem lemma_3_6_coset_t {p m r t : ℕ} (hp_prime : Nat.Prime p) (hp : 5 ≤ p) (hm : 2 ≤ m)
    (hm_even : Even m) (hr : r ≤ m - 1) (ht : (p ^ m - 2) * t ≡ p ^ r [MOD p ^ m - 1]) :
    #(cyclotomicCoset (p ^ m - 1) p (t : ZMod (p ^ m - 1))) = m ∧
      (t : ZMod (p ^ m - 1)) ∉ cyclotomicCoset (p ^ m - 1) p
        (((p ^ m + 1) / 2 : ℕ) : ZMod (p ^ m - 1)) := by
  have hp_odd : Odd p := prime_odd_of_ge_five hp_prime hp
  have hP_ge : 5 ^ 2 ≤ p ^ m :=
    le_trans (Nat.pow_le_pow_left hp 2) (Nat.pow_le_pow_right (by omega) hm)
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  have hcop : Nat.Coprime p (p ^ m - 1) := coprime_prime_pow_sub_one' hp_prime (by omega)
  have hpm2 := zmod_pow_sub_two_eq_neg_one hp (by omega : 1 ≤ m)
  have ht_zmod : (t : ZMod (p ^ m - 1)) = -((p : ZMod (p ^ m - 1)) ^ r) := by
    have hcongr := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
    rw [Nat.cast_mul, hpm2, Nat.cast_pow] at hcongr; linear_combination -hcongr
  set t₀ := p ^ m - 1 - p ^ r
  have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp_prime.pos
  have hpr_le : p ^ r ≤ p ^ (m - 1) := Nat.pow_le_pow_right hp_prime.pos hr
  have hpm1_mul := pow_pred_mul_five_le hp (by omega : 1 ≤ m)
  have hg_t₀ : Nat.gcd t₀ (p ^ m - 1) = 1 := by
    have heq : t₀ + p ^ r = p ^ m - 1 := Nat.sub_add_cancel (by omega)
    have hgcd_eq : Nat.gcd t₀ (p ^ m - 1) = Nat.gcd (p ^ r) (p ^ m - 1) :=
      Nat.dvd_antisymm
        (Nat.dvd_gcd ((Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp
          (heq ▸ Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _))
        (Nat.dvd_gcd ((Nat.dvd_add_left (Nat.gcd_dvd_left _ _)).mp
          (heq ▸ Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _))
    rw [hgcd_eq, (hcop.pow_left r).gcd_eq_one]
  refine ⟨?_, ?_⟩
  · rw [show (t : ZMod (p ^ m - 1)) = (t₀ : ZMod (p ^ m - 1)) by
      rw [ht_zmod, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_pow]]
    exact lemma_2_2_card_cyclotomicCoset_of_lt hp_prime (by omega) (by omega) (by omega) (by omega)
  · intro hmem; obtain ⟨k, hk⟩ := ZMod.mem_cyclotomicCoset.mp hmem
    have h2s : ((2 * ((p ^ m + 1) / 2) : ℕ) : ZMod (p ^ m - 1)) = 2 := by
      have hs2 : 2 * ((p ^ m + 1) / 2) = (p ^ m - 1) + 2 := by
        rcases hp_odd.pow (n := m) with ⟨u, hu⟩; omega
      rw [hs2, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_ofNat]
    have h2eq : ((2 * (p ^ r + p ^ k) : ℕ) : ZMod (p ^ m - 1)) = 0 := by
      have h1 : (2 : ZMod (p ^ m - 1)) * (t : ZMod (p ^ m - 1)) =
          (2 : ZMod (p ^ m - 1)) * (p : ZMod (p ^ m - 1)) ^ k := by
        rw [hk, ← mul_assoc, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, h2s]
        simp only [Nat.cast_ofNat]
      rw [ht_zmod] at h1; push_cast; linear_combination -h1
    have hdvd_2p1 : 2 * (p - 1) ∣ p ^ m - 1 := by
      rcases hm_even with ⟨u, rfl⟩
      have hsq : p ^ 2 - 1 ∣ (p ^ 2) ^ u - 1 := by simpa using Nat.sub_dvd_pow_sub_pow (p ^ 2) 1 u
      rw [← pow_mul, two_mul] at hsq
      rcases hp_odd with ⟨v, rfl⟩
      have hfac : (2 * v + 1) ^ 2 - 1 = (2 * (2 * v)) * (v + 1) :=
        Nat.sub_eq_of_eq_add (by ring)
      rw [hfac] at hsq
      refine Nat.dvd_trans ?_ hsq
      rw [show 2 * (2 * v + 1 - 1) = 2 * (2 * v) by omega]
      exact dvd_mul_right _ _
    have hdvd_p1 : p - 1 ∣ p ^ r + p ^ k :=
      Nat.dvd_of_mul_dvd_mul_left (by decide)
        (hdvd_2p1.trans ((ZMod.natCast_eq_zero_iff _ _).mp h2eq))
    have hdvd2 : p - 1 ∣ 2 := by
      have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp_prime.pos
      rw [← show (p ^ r - 1) + (p ^ k - 1) + 2 = p ^ r + p ^ k by omega] at hdvd_p1
      exact (Nat.dvd_add_right (Nat.dvd_add
        (by simpa using Nat.sub_dvd_pow_sub_pow p 1 r)
        (by simpa using Nat.sub_dvd_pow_sub_pow p 1 k))).mp hdvd_p1
    exact absurd (Nat.le_of_dvd (by decide) hdvd2) (by omega)

private lemma thm_3_7_clear_denom {p r : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p)
    {E : Type*} [Field E] [Algebra (ZMod p) E] {d₂ d₃ : ZMod p}
    {y₁ y₂ y₃ : E} (hy₁ : y₁ ≠ 0) (_hy₂ : y₂ ≠ 0) (_hy₃ : y₃ ≠ 0)
    {μ₃ : E} (hμ₃_sq : μ₃ ^ 2 = 1)
    (hs_eq : y₁⁻¹ + algebraMap (ZMod p) E d₂ * y₂⁻¹ +
      algebraMap (ZMod p) E d₃ * (μ₃ * y₃⁻¹) = 0)
    (ht_eq : y₁ ^ (p ^ r) + algebraMap (ZMod p) E d₂ * y₂ ^ (p ^ r) +
      algebraMap (ZMod p) E d₃ * y₃ ^ (p ^ r) = 0) :
    ((-algebraMap (ZMod p) E d₂ * y₂ ^ (p ^ r) - algebraMap (ZMod p) E d₃ * y₃ ^ (p ^ r)) *
      (-algebraMap (ZMod p) E d₂ * (y₂ ^ (p ^ r))⁻¹ -
        μ₃ * algebraMap (ZMod p) E d₃ * (y₃ ^ (p ^ r))⁻¹) - 1) *
      (y₂ ^ (p ^ r) * y₃ ^ (p ^ r)) = 0 := by
  have hcharE : CharP E p := charP_of_algebra_zmod
  set D₂ := algebraMap (ZMod p) E d₂; set D₃ := algebraMap (ZMod p) E d₃
  set u₁ := y₁ ^ (p ^ r); set u₂ := y₂ ^ (p ^ r); set u₃ := y₃ ^ (p ^ r)
  have hu₁_inv : u₁⁻¹ = -D₂ * u₂⁻¹ - μ₃ * D₃ * u₃⁻¹ := by
    have hpow := congrArg (· ^ (p ^ r)) (by linear_combination hs_eq :
      y₁⁻¹ = -D₂ * y₂⁻¹ - μ₃ * D₃ * y₃⁻¹)
    have hμ₃_pow : μ₃ ^ (p ^ r) = μ₃ := by
      rcases ((prime_odd_of_ge_five Fact.out hp).pow (n := r)) with ⟨k, hk⟩
      rw [hk, pow_add, pow_mul, hμ₃_sq, one_pow, one_mul, pow_one]
    rw [show -D₂ * y₂⁻¹ - μ₃ * D₃ * y₃⁻¹ = (-1 : E) * (D₂ * y₂⁻¹) + (-1 : E) * (μ₃ * (D₃ * y₃⁻¹))
      by ring, add_pow_char_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      ((prime_odd_of_ge_five Fact.out hp).pow (n := r)).neg_one_pow, hμ₃_pow,
      algebraMap_zmod_pow_prime_pow, algebraMap_zmod_pow_prime_pow] at hpow
    simp only [inv_pow] at hpow
    calc u₁⁻¹ = (-1 : E) * (D₂ * u₂⁻¹) + (-1 : E) * (μ₃ * (D₃ * u₃⁻¹)) := hpow
      _ = -D₂ * u₂⁻¹ - μ₃ * D₃ * u₃⁻¹ := by ring
  have hprod1 : u₁ * u₁⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hy₁)
  have hu₁_eq : u₁ = -D₂ * u₂ - D₃ * u₃ := by
    dsimp [u₁, u₂, u₃]; linear_combination ht_eq
  nth_rw 1 [hu₁_eq] at hprod1
  rw [hu₁_inv] at hprod1
  change ((-D₂ * u₂ - D₃ * u₃) * (-D₂ * u₂⁻¹ - μ₃ * D₃ * u₃⁻¹) - 1) * (u₂ * u₃) = 0
  rw [hprod1, sub_self, zero_mul]

private lemma thm_3_7_case_11m1 {p m r : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) (hm : 1 ≤ m)
    (hm4 : 4 ∣ m) {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
    (hcard : Fintype.card E = p ^ m) {d₂ d₃ : ZMod p} (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0)
    {y₁ y₂ y₃ : E} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0)
    (h1d : 1 + algebraMap (ZMod p) E d₂ + algebraMap (ZMod p) E d₃ = 0)
    (hs_eq : (quadraticChar E y₁ : E) * y₁⁻¹ +
      algebraMap (ZMod p) E d₂ * ((quadraticChar E y₂ : E) * y₂⁻¹) +
      algebraMap (ZMod p) E d₃ * ((quadraticChar E y₃ : E) * y₃⁻¹) = 0)
    (ht_eq : y₁ ^ (p ^ r) + algebraMap (ZMod p) E d₂ * y₂ ^ (p ^ r) +
      algebraMap (ZMod p) E d₃ * y₃ ^ (p ^ r) = 0)
    (hμ₁ : quadraticChar E y₁ = 1) (hμ₂ : quadraticChar E y₂ = 1)
    (hμ₃ : quadraticChar E y₃ = -1) : False := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  have hp_odd : Odd p := prime_odd_of_ge_five hp_prime hp
  have hring : ringChar E ≠ 2 := ringChar_ne_two_of_ge_five hp
  set D₂ := algebraMap (ZMod p) E d₂; set D₃ := algebraMap (ZMod p) E d₃
  rw [hμ₁, hμ₂, hμ₃] at hs_eq; simp only [Int.cast_one, Int.cast_neg, one_mul] at hs_eq
  set u₂ := y₂ ^ (p ^ r); set u₃ := y₃ ^ (p ^ r)
  have hu₂ : u₂ ≠ 0 := pow_ne_zero _ hy₂; have hu₃ : u₃ ≠ 0 := pow_ne_zero _ hy₃
  have hmul_u := thm_3_7_clear_denom hp hy₁ hy₂ hy₃ (by ring : (-1 : E) ^ 2 = 1) hs_eq ht_eq
  have hfac : ((-D₂ * u₂ - D₃ * u₃) * (-D₂ * u₂⁻¹ - (-1 : E) * D₃ * u₃⁻¹) - 1) * (u₂ * u₃) =
      -D₃ * (D₂ * u₂ ^ 2 - 2 * u₂ * u₃ - D₂ * u₃ ^ 2) := by
    have hsimp : (-D₂ * u₂ - D₃ * u₃) * (-D₂ * u₂⁻¹ - (-1 : E) * D₃ * u₃⁻¹) * (u₂ * u₃) =
        (-D₂ * u₂ - D₃ * u₃) * (-D₂ * (u₂⁻¹ * u₂) * u₃ + D₃ * (u₃⁻¹ * u₃) * u₂) := by ring
    rw [sub_mul, one_mul, hsimp, inv_mul_cancel₀ hu₂, inv_mul_cancel₀ hu₃,
      show D₃ = -1 - D₂ by linear_combination h1d]; ring
  rw [hfac] at hmul_u
  have hquad_u := (mul_eq_zero.mp hmul_u).resolve_left
    (neg_ne_zero.mpr (algebraMap_zmod_ne_zero hd₃))
  set z : E := u₃ / u₂
  have hz0 : z ≠ 0 := div_ne_zero hu₃ hu₂
  have hquad_z : algebraMap (ZMod p) E d₂ * z ^ 2 +
      algebraMap (ZMod p) E 2 * z + algebraMap (ZMod p) E (-d₂) = 0 := by
    have hdiv : (D₂ * u₂ ^ 2 - 2 * u₂ * u₃ - D₂ * u₃ ^ 2) / u₂ ^ 2 = 0 := by rw [hquad_u, zero_div]
    rw [map_neg, map_ofNat]
    have halg : D₂ * z ^ 2 + (2 : E) * z + -D₂ =
        -((D₂ * u₂ ^ 2 - 2 * u₂ * u₃ - D₂ * u₃ ^ 2) / u₂ ^ 2) := by
      dsimp [z]; field_simp [hu₂]; ring
    rw [halg, hdiv, neg_zero]
  have hz_frob : z ^ (p ^ 2) = z := by
    have hfin : Finite E := Fintype.finite ‹Fintype E›
    have halg_ext : Algebra.IsAlgebraic (ZMod p) E := Algebra.IsAlgebraic.of_finite (ZMod p) E
    simpa [ZMod.card] using lemma_2_5_root_quadratic_pow_sq (Or.inl hd₂) hquad_z
  have hz_half : z ^ ((p ^ m - 1) / 2) = 1 := by
    rcases hm4 with ⟨k, rfl⟩
    have hlem := lemma_2_6_pow_sub_one_div_two_eq_one hp_odd.pow
      (Nat.one_lt_pow (by decide) hp_prime.one_lt) (even_two_mul k) hz0 hz_frob
    rwa [← pow_mul, show 2 * (2 * k) = 4 * k by ring] at hlem
  have hq_z_one : quadraticChar E z = 1 := by
    have hqc := quadraticChar_eq_pow_of_char_ne_two' hring z
    have hdiv_eq : Fintype.card E / 2 = (p ^ m - 1) / 2 := by
      rw [hcard]; rcases hp_odd.pow (n := m) with ⟨u, hu⟩; omega
    rw [hdiv_eq, hz_half] at hqc
    rcases quadraticChar_dichotomy hz0 with h1 | hm1
    · exact h1
    · rw [hm1, Int.cast_neg, Int.cast_one] at hqc
      exact absurd (by linear_combination -hqc : (2 : E) = 0) (two_ne_zero_of_ge_five hp)
  have hq_z_neg : quadraticChar E z = -1 := by
    have hy₂_inv : quadraticChar E y₂⁻¹ = 1 := by
      have hm1 : quadraticChar E y₂ * quadraticChar E y₂⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hy₂, map_one]
      rw [hμ₂] at hm1; omega
    rw [show z = (y₃ * y₂⁻¹) ^ (p ^ r) by
        dsimp [z, u₃, u₂]; rw [div_eq_mul_inv, ← inv_pow, ← mul_pow],
      map_pow, map_mul, hμ₃, hy₂_inv, mul_one]
    exact (hp_odd.pow (n := r)).neg_one_pow
  rw [hq_z_one] at hq_z_neg; omega

/-- **Theorem 3.7**: for an odd prime `p ≥ 5`, `m ≥ 1` with `4 ∣ m`, `0 ≤ r ≤ m - 1`, and `t`
satisfying `(p^m - 2) * t ≡ p^r [MOD p^m - 1]`, letting `s = (p^m + 1)/2`, the cyclic code
`C_p(0, s, t)` has parameters `[p^m - 1, p^m - 2m - 2, 4]` and is distance-optimal. -/
theorem theorem_3_7_optimal_code {p m r t : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) (hm : 1 ≤ m)
    (hm4 : 4 ∣ m) (hr : r ≤ m - 1) (ht : (p ^ m - 2) * t ≡ p ^ r [MOD p ^ m - 1])
    {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
    (hcard : Fintype.card E = p ^ m) {β : E} (hβ : IsPrimitiveRoot β (p ^ m - 1)) :
    let s : ZMod (p ^ m - 1) := (((p ^ m + 1) / 2 : ℕ) : ZMod (p ^ m - 1))
    let C := cyclicCodeOfZeroSet (p := p) β {0, s, (t : ZMod (p ^ m - 1))}
    Module.finrank (ZMod p) C = p ^ m - 2 * m - 2 ∧
      (C : Set (Fin (p ^ m - 1) → ZMod p)).hammingMinDist = 4 ∧
      IsDistanceOptimal C := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  have hp_odd : Odd p := prime_odd_of_ge_five hp_prime hp
  have hm_even : Even m := hm4.even (by decide)
  have hm_ge4 : 4 ≤ m := by rcases hm4 with ⟨k, rfl⟩; omega
  have hP_ge : 5 ^ 4 ≤ p ^ m :=
    le_trans (Nat.pow_le_pow_left hp 4) (Nat.pow_le_pow_right (by omega) hm_ge4)
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  have hmod1 : p ^ m % 4 = 1 := by
    have hdvd4 := four_dvd_pow_sub_one_of_even hp_odd hm_even; omega
  have hring : ringChar E ≠ 2 := ringChar_ne_two_of_ge_five hp
  obtain ⟨ht_card, hts⟩ := lemma_3_6_coset_t hp_prime hp (by omega) hm_even hr ht
  have ht0 : (t : ZMod (p ^ m - 1)) ≠ 0 := fun h0 ↦ by
    rw [h0, ZMod.cyclotomicCoset_zero, Finset.card_singleton] at ht_card; omega
  refine optimal_three_zero_of_no_weight_three hp hm hmod1 hcard hβ ht0 hts ht_card ?_
  intro d₂ d₃ x₁ x₂ x₃ hd₂ hd₃ hx₁ hx₂ hx₃ hx₁₂ hx₁₃ hx₂₃ h1d hsd htd
  have ht_zmod : (t : ZMod (p ^ m - 1)) + ((p ^ r : ℕ) : ZMod (p ^ m - 1)) = 0 := by
    have hcongr := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
    rw [Nat.cast_mul, zmod_pow_sub_two_eq_neg_one hp hm] at hcongr; linear_combination -hcongr
  have hdvd_t : p ^ m - 1 ∣ (t : ZMod (p ^ m - 1)).val + p ^ r :=
    (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_add, ZMod.natCast_zmod_val, ht_zmod])
  have hpow_t : ∀ x : E, x ≠ 0 → x ^ (t : ZMod (p ^ m - 1)).val = (x⁻¹) ^ (p ^ r) := by
    intro x hx0
    have hpm1 : x ^ (p ^ m - 1) = 1 := by
      rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one x hx0
    rcases hdvd_t with ⟨q, hq⟩
    have hmul1 : x ^ (t : ZMod (p ^ m - 1)).val * x ^ (p ^ r) = 1 := by
      rw [← pow_add, hq, pow_mul, hpm1, one_pow]
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_left hmul1
  set y₁ := x₁⁻¹; set y₂ := x₂⁻¹; set y₃ := x₃⁻¹
  have hy₁ : y₁ ≠ 0 := inv_ne_zero hx₁; have hy₂ : y₂ ≠ 0 := inv_ne_zero hx₂
  have hy₃ : y₃ ≠ 0 := inv_ne_zero hx₃
  have hy₂₃ : y₂ ≠ y₃ := fun h ↦ hx₂₃ (inv_injective h)
  have hq_inv : ∀ x : E, quadraticChar E x⁻¹ = quadraticChar E x := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hmul : quadraticChar E x * quadraticChar E x⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hx, map_one]
      rcases quadraticChar_dichotomy hx with h | h <;> rw [h] at hmul <;> omega
  refine wlog_quadraticChar_three (f := fun y ↦ y⁻¹) (g := fun y ↦ y ^ (p ^ r))
    hd₂ hd₃ hy₁ hy₂ hy₃ hy₂₃ h1d ?_ ?_ ?_
    (fun {e₂ e₃ z₁ z₂ z₃} hd₂' hd₃' hz₁ hz₂ hz₃ hz₂₃ h1d' hs' ht' hq₁ hq₂ hq₃ ↦ by
      rw [hq₁, hq₂, hq₃] at hs'; simp only [Int.cast_one, one_mul] at hs'
      set D₂ := algebraMap (ZMod p) E e₂; set D₃ := algebraMap (ZMod p) E e₃
      set u₂ := z₂ ^ (p ^ r); set u₃ := z₃ ^ (p ^ r)
      have hmul := thm_3_7_clear_denom hp hz₁ hz₂ hz₃ (one_pow 2)
        (by simpa only [one_mul] using hs') ht'
      have hfac : ((-D₂ * u₂ - D₃ * u₃) * (-D₂ * u₂⁻¹ - 1 * D₃ * u₃⁻¹) - 1) * (u₂ * u₃) =
          D₂ * D₃ * (u₂ - u₃) ^ 2 := by
        have hsimp : (-D₂ * u₂ - D₃ * u₃) * (-D₂ * u₂⁻¹ - 1 * D₃ * u₃⁻¹) * (u₂ * u₃) =
            (-D₂ * u₂ - D₃ * u₃) * (-D₂ * (u₂⁻¹ * u₂) * u₃ - D₃ * (u₃⁻¹ * u₃) * u₂) := by ring
        rw [sub_mul, hsimp, one_mul, inv_mul_cancel₀ (pow_ne_zero _ hz₂),
          inv_mul_cancel₀ (pow_ne_zero _ hz₃), show D₃ = -1 - D₂ by linear_combination h1d']; ring
      rw [hfac] at hmul
      have hsq0 := (mul_eq_zero.mp hmul).resolve_left
        (mul_ne_zero (algebraMap_zmod_ne_zero hd₂') (algebraMap_zmod_ne_zero hd₃'))
      exact hz₂₃ (frobenius_pow_injective r (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq0))))
    (fun {e₂ e₃ z₁ z₂ z₃} hd₂' hd₃' hz₁ hz₂ hz₃ h1d' hs' ht' hq₁ hq₂ hq₃ ↦
      thm_3_7_case_11m1 hp hm hm4 hcard hd₂' hd₃' hz₁ hz₂ hz₃ h1d' hs' ht' hq₁ hq₂ hq₃)
  · rw [pow_add_one_div_two_eq_quadraticChar_mul hring hcard x₁,
      pow_add_one_div_two_eq_quadraticChar_mul hring hcard x₂,
      pow_add_one_div_two_eq_quadraticChar_mul hring hcard x₃] at hsd
    simpa [y₁, y₂, y₃, hq_inv] using hsd
  · rwa [hpow_t x₁ hx₁, hpow_t x₂ hx₂, hpow_t x₃ hx₃] at htd
  · intro e₂ e₃ y₁' y₂' y₃' u _ hyf hyg
    refine ⟨?_, ?_⟩
    · simp only [map_mul, Int.cast_mul, mul_inv]
      linear_combination ((quadraticChar E u : E) * u⁻¹) * hyf
    · simp only [mul_pow]
      linear_combination u ^ (p ^ r) * hyg

/-- **Remark 2**: `t = p^m - 2` solves `(p^m - 2) * t ≡ p^0 [MOD p^m - 1]`, and every solution
`t` to `(p^m - 2) * t ≡ p^r [MOD p^m - 1]` belongs to `C_{p^m - 2}`, so
`C_p(0, s, t) = C_p(0, s, p^m - 2)`. -/
theorem remark_2_equivalent_to_p_pow_sub_two {p m r t : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p)
    (hm : 1 ≤ m) (hm_even : Even m) (ht : (p ^ m - 2) * t ≡ p ^ r [MOD p ^ m - 1])
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod p) E]
    {β : E} (hβ : IsPrimitiveRoot β (p ^ m - 1)) :
    let s : ZMod (p ^ m - 1) := (((p ^ m + 1) / 2 : ℕ) : ZMod (p ^ m - 1))
    let t_can : ZMod (p ^ m - 1) := ((p ^ m - 2 : ℕ) : ZMod (p ^ m - 1))
    (p ^ m - 2) * (p ^ m - 2) ≡ p ^ 0 [MOD p ^ m - 1] ∧
      (t : ZMod (p ^ m - 1)) ∈ cyclotomicCoset (p ^ m - 1) p t_can ∧
      cyclicCodeOfZeroSet (p := p) β {0, s, (t : ZMod (p ^ m - 1))} =
        cyclicCodeOfZeroSet (p := p) β {0, s, t_can} := by
  have hp_prime : Nat.Prime p := Fact.out
  have hm2 : 2 ≤ m := by rcases hm_even with ⟨k, rfl⟩; omega
  have hP_ge : 5 ^ 2 ≤ p ^ m :=
    le_trans (Nat.pow_le_pow_left hp 2) (Nat.pow_le_pow_right (by omega) hm2)
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  have hpm2 := zmod_pow_sub_two_eq_neg_one hp hm
  have hself : (p ^ m - 2) * (p ^ m - 2) ≡ p ^ 0 [MOD p ^ m - 1] := by
    rw [← ZMod.natCast_eq_natCast_iff]; push_cast; rw [hpm2]; ring
  have hmem : (t : ZMod (p ^ m - 1)) ∈
      cyclotomicCoset (p ^ m - 1) p ((p ^ m - 2 : ℕ) : ZMod (p ^ m - 1)) := by
    have hcongr := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
    rw [Nat.cast_mul, hpm2, Nat.cast_pow] at hcongr
    refine ZMod.mem_cyclotomicCoset.mpr ⟨r, ?_⟩
    rw [hpm2]; linear_combination -hcongr
  refine ⟨hself, hmem, ?_⟩
  have halg : Algebra.IsAlgebraic (ZMod p) E := Algebra.IsAlgebraic.of_finite (ZMod p) E
  have hmp : minpoly (ZMod p) (β ^ (t : ZMod (p ^ m - 1)).val) =
      minpoly (ZMod p) (β ^ ((p ^ m - 2 : ℕ) : ZMod (p ^ m - 1)).val) := by
    rw [ZMod.minpoly_pow_val_eq_iff_mem_cyclotomicCoset (ZMod p) hβ, ZMod.card]; exact hmem
  set s : ZMod (p ^ m - 1) := (((p ^ m + 1) / 2 : ℕ) : ZMod (p ^ m - 1))
  set t_can : ZMod (p ^ m - 1) := ((p ^ m - 2 : ℕ) : ZMod (p ^ m - 1))
  have hs_lt : (p ^ m + 1) / 2 < p ^ m - 1 := by omega
  have hs0 : s ≠ 0 := fun h0 ↦ by
    have := congrArg ZMod.val h0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hs_lt, ZMod.val_zero] at this; omega
  set r' := r % m
  have hr'_le : r' ≤ m - 1 := by have := Nat.mod_lt r (by omega : 0 < m); omega
  have ht' : (p ^ m - 2) * t ≡ p ^ r' [MOD p ^ m - 1] := by
    rw [← ZMod.natCast_eq_natCast_iff] at ht ⊢
    have hpow_r : ((p ^ r : ℕ) : ZMod (p ^ m - 1)) = ((p ^ r' : ℕ) : ZMod (p ^ m - 1)) := by
      rw [Nat.cast_pow, Nat.cast_pow, ← Nat.div_add_mod r m, pow_add, pow_mul,
        zmod_prime_pow_m_eq_one hp_prime.one_lt hm, one_pow, one_mul]
    exact ht.trans hpow_r
  obtain ⟨ht_card, hts_not⟩ := lemma_3_6_coset_t hp_prime hp hm2 hm_even hr'_le ht'
  obtain ⟨hcan_card, hcan_not⟩ :=
    lemma_3_6_coset_t hp_prime hp hm2 hm_even (Nat.zero_le _) hself
  have ht0 : (t : ZMod (p ^ m - 1)) ≠ 0 := fun h0 ↦ by
    rw [h0, ZMod.cyclotomicCoset_zero, Finset.card_singleton] at ht_card; omega
  have ht_can0 : t_can ≠ 0 := fun h0 ↦ by
    dsimp [t_can] at h0
    rw [h0, ZMod.cyclotomicCoset_zero, Finset.card_singleton] at hcan_card; omega
  have hs_nmem_t : s ∉ ({(t : ZMod (p ^ m - 1))} : Finset _) := by
    rw [Finset.mem_singleton]; intro hst
    exact hts_not (hst ▸ ZMod.self_mem_cyclotomicCoset _ _ _)
  have hs_nmem_can : s ∉ ({t_can} : Finset _) := by
    rw [Finset.mem_singleton]; intro hst
    dsimp [t_can] at hst
    exact hcan_not (hst ▸ ZMod.self_mem_cyclotomicCoset _ _ _)
  have hgen : zeroSetGenPoly (p := p) β {0, s, (t : ZMod (p ^ m - 1))} =
      zeroSetGenPoly (p := p) β {0, s, t_can} := by
    rw [zeroSetGenPoly_def, zeroSetGenPoly_def,
      Finset.prod_insert (by simp [hs0.symm, ht0.symm]), Finset.prod_insert hs_nmem_t,
      Finset.prod_singleton,
      Finset.prod_insert (by simp [hs0.symm, ht_can0.symm]), Finset.prod_insert hs_nmem_can,
      Finset.prod_singleton, hmp]
  rw [cyclicCodeOfZeroSet_def, cyclicCodeOfZeroSet_def, hgen]

end Class2

end Papers.arxiv_2509_09951

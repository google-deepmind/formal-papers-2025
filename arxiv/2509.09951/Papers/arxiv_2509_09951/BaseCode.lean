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
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Base Two-Zero Code and Shared Three-Zero Optimality Infrastructure

Formalizes Lemmas 3.1–3.2 and shared arithmetic, Frobenius, quadratic-character symmetry,
three-zero optimality reduction, and cyclic-multiplier code equivalence lemmas for
`arXiv:2509.09951v1` (*Several new classes of optimal $p$-ary cyclic codes* by Mengen Fang,
Lanqiang Li, Fuyin Tian, and Li Liu).

## Main declarations

* `Papers.«arxiv-2509.09951».lemma_3_1_card_coset_s`
* `Papers.«arxiv-2509.09951».lemma_3_2_base_code_minDist`
* `Papers.«arxiv-2509.09951».prime_odd_of_ge_five`
* `Papers.«arxiv-2509.09951».coprime_prime_pow_sub_one'`
* `Papers.«arxiv-2509.09951».four_dvd_pow_sub_one_of_even`
* `Papers.«arxiv-2509.09951».eight_dvd_pow_sub_one_of_even`
* `Papers.«arxiv-2509.09951».pow_pred_mul_five_le`
* `Papers.«arxiv-2509.09951».zmod_prime_pow_m_eq_one`
* `Papers.«arxiv-2509.09951».zmod_pow_sub_two_eq_neg_one`
* `Papers.«arxiv-2509.09951».charP_of_algebra_zmod`
* `Papers.«arxiv-2509.09951».ringChar_ne_two_of_ge_five`
* `Papers.«arxiv-2509.09951».frobenius_pow_injective`
* `Papers.«arxiv-2509.09951».algebraMap_zmod_pow_prime_pow`
* `Papers.«arxiv-2509.09951».algebraMap_zmod_ne_zero`
* `Papers.«arxiv-2509.09951».two_ne_zero_of_ge_five`
* `Papers.«arxiv-2509.09951».div_first_three_term`
* `Papers.«arxiv-2509.09951».rotate_three_term_eq`
* `Papers.«arxiv-2509.09951».wlog_quadraticChar_three`
* `Papers.«arxiv-2509.09951».optimal_three_zero_of_no_weight_three`
* `Papers.«arxiv-2509.09951».cyclicCode_equiv_mul_unit`

## Source correspondence

* `Fang_Mengen.tex` (`arXiv:2509.09951v1`), Section 3,
  Lemmas 3.1–3.2, Eq. (1), Eq. (3) (`Fang_Mengen.tex:135, 205`), and Remarks 4–5.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_09951

open Finset Polynomial TauCeti ZMod

/-! ### Elementary Prime-Power Divisibility and Modular Identities -/

section ArithmeticHelpers

/-- Any prime `p ≥ 5` is odd. -/
theorem prime_odd_of_ge_five {p : ℕ} (hp_prime : Nat.Prime p) (hp : 5 ≤ p) : Odd p :=
  Nat.odd_iff.mpr (hp_prime.eq_two_or_odd.resolve_left (by omega))

/-- A prime `p` is coprime to `p ^ m - 1` for `m ≥ 1`. -/
theorem coprime_prime_pow_sub_one' {p m : ℕ} (hp : Nat.Prime p) (hm : 1 ≤ m) :
    Nat.Coprime p (p ^ m - 1) :=
  hp.coprime_iff_not_dvd.mpr fun hdvd ↦
    hp.not_dvd_one ((Nat.dvd_sub_iff_right (Nat.one_le_pow m p hp.pos)
      (dvd_pow_self p (by omega))).mp hdvd)

/-- If `p` is odd and `m` is even, then `4 ∣ p ^ m - 1`. -/
theorem four_dvd_pow_sub_one_of_even {p m : ℕ} (hp_odd : Odd p) (hm_even : Even m) :
    4 ∣ p ^ m - 1 := by
  rcases hm_even with ⟨k, rfl⟩
  have hsq : p ^ 2 - 1 ∣ (p ^ 2) ^ k - 1 := by simpa using Nat.sub_dvd_pow_sub_pow (p ^ 2) 1 k
  rw [← pow_mul, two_mul] at hsq
  rcases hp_odd with ⟨u, rfl⟩
  have h1 : (2 * u + 1) ^ 2 - 1 = 4 * (u * (u + 1)) := Nat.sub_eq_of_eq_add (by ring)
  rw [h1] at hsq
  exact Nat.dvd_trans ⟨u * (u + 1), by ring⟩ hsq

/-- If `p` is odd and `m` is even, then `8 ∣ p ^ m - 1`. -/
theorem eight_dvd_pow_sub_one_of_even {p m : ℕ} (hp_odd : Odd p) (hm_even : Even m) :
    8 ∣ p ^ m - 1 := by
  rcases hm_even with ⟨k, rfl⟩
  have hsq : p ^ 2 - 1 ∣ (p ^ 2) ^ k - 1 := by simpa using Nat.sub_dvd_pow_sub_pow (p ^ 2) 1 k
  rw [← pow_mul, two_mul] at hsq
  rcases hp_odd with ⟨u, rfl⟩
  rcases Nat.even_or_odd u with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · have h1 : (2 * (v + v) + 1) ^ 2 - 1 = 8 * (v * (2 * v + 1)) :=
      Nat.sub_eq_of_eq_add (by ring)
    rw [h1] at hsq
    exact Nat.dvd_trans ⟨v * (2 * v + 1), by ring⟩ hsq
  · have h1 : (2 * (2 * v + 1) + 1) ^ 2 - 1 = 8 * ((2 * v + 1) * (v + 1)) :=
      Nat.sub_eq_of_eq_add (by ring)
    rw [h1] at hsq
    exact Nat.dvd_trans ⟨(2 * v + 1) * (v + 1), by ring⟩ hsq

/-- For `p ≥ 5` and `m ≥ 1`, `p ^ (m - 1) * 5 ≤ p ^ m`. -/
theorem pow_pred_mul_five_le {p m : ℕ} (hp : 5 ≤ p) (hm : 1 ≤ m) :
    p ^ (m - 1) * 5 ≤ p ^ m := by
  calc p ^ (m - 1) * 5 ≤ p ^ (m - 1) * p := Nat.mul_le_mul_left _ hp
    _ = p ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]

/-- In `ZMod (p ^ m - 1)` (`p ≥ 2`, `m ≥ 1`), `(p : ZMod (p ^ m - 1)) ^ m = 1`. -/
theorem zmod_prime_pow_m_eq_one {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    (p : ZMod (p ^ m - 1)) ^ m = 1 := by
  have hP1 : 1 < p ^ m := Nat.one_lt_pow (by omega) hp
  rw [← Nat.cast_pow, show p ^ m = (p ^ m - 1) + 1 by omega, Nat.cast_add,
    ZMod.natCast_self, zero_add, Nat.cast_one]

/-- In `ZMod (p ^ m - 1)` (`p ≥ 5`, `m ≥ 1`), `((p ^ m - 2 : ℕ) : ZMod (p ^ m - 1)) = -1`. -/
theorem zmod_pow_sub_two_eq_neg_one {p m : ℕ} (hp : 5 ≤ p) (hm : 1 ≤ m) :
    ((p ^ m - 2 : ℕ) : ZMod (p ^ m - 1)) = -1 := by
  have hP5 : 5 ≤ p ^ m := le_trans hp (Nat.le_self_pow (by omega) p)
  have hsub : ((p ^ m - 2 + 1 : ℕ) : ZMod (p ^ m - 1)) = 0 := by
    rw [show p ^ m - 2 + 1 = p ^ m - 1 by omega, ZMod.natCast_self]
  push_cast at hsub
  exact eq_neg_of_add_eq_zero_left hsub

end ArithmeticHelpers

/-! ### Lemmas 3.1 and 3.2: Base Two-Zero Code `C_p(0, s)` -/

section Lemma3132

/-- Lemma 3.1: for an odd prime `p ≥ 5` and `m ≥ 1`, letting `s = (p ^ m + 1) / 2`, the
`p`-cyclotomic coset `C_s` modulo `p ^ m - 1` has cardinality `m`. -/
theorem lemma_3_1_card_coset_s {p m : ℕ} (hp_prime : Nat.Prime p) (hp : 5 ≤ p) (hm : 1 ≤ m) :
    #(cyclotomicCoset (p ^ m - 1) p (((p ^ m + 1) / 2 : ℕ) : ZMod (p ^ m - 1))) = m := by
  have hp_odd : Odd p := prime_odd_of_ge_five hp_prime hp
  have hP_odd : Odd (p ^ m) := hp_odd.pow
  set s := (p ^ m + 1) / 2
  have hP5 : 5 ≤ p ^ m := le_trans hp (Nat.le_self_pow (by omega) p)
  have hs1 : 1 ≤ s := by omega
  have hs2 : s ≤ p ^ m - 2 := by omega
  have hgcd_le2 : Nat.gcd s (p ^ m - 1) ≤ 2 := by
    have hdvd : Nat.gcd s (p ^ m - 1) ∣ 2 := by
      have hs_eq : 2 * s - (p ^ m - 1) = 2 := by
        rcases hP_odd with ⟨r, hr⟩
        omega
      have h1 : Nat.gcd s (p ^ m - 1) ∣ 2 * s :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
      have h2 : Nat.gcd s (p ^ m - 1) ∣ p ^ m - 1 := Nat.gcd_dvd_right _ _
      rw [← hs_eq]
      exact Nat.dvd_sub h1 h2
    exact Nat.le_of_dvd (by omega) hdvd
  exact lemma_2_2_card_cyclotomicCoset_of_lt hp_prime hm hs1 hs2 (by omega)

private lemma two_mul_add_two_lt_pow {p m : ℕ} (hp : 5 ≤ p) (hm : 1 ≤ m) :
    2 * m + 2 < p ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp; omega
    · have hk1 := ih hk
      have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
      calc
        2 * (k + 1) + 2 = 2 * k + 2 + 2 := by ring
        _ < p ^ k + 2 := Nat.add_lt_add_right hk1 2
        _ < 5 * p ^ k := by omega
        _ ≤ p * p ^ k := Nat.mul_le_mul_right _ hp
        _ = p ^ (k + 1) := (pow_succ' p k).symm

/-- Lemma 3.2: for an odd prime `p ≥ 5` and `m ≥ 1`, let `s = (p ^ m + 1) / 2`. Then the code
`C_p(0, s)` has parameters `[p ^ m - 1, p ^ m - m - 2, d]` with:
* `3 ≤ d` if `p ^ m ≡ 1 [MOD 4]`, and
* `d = 2` if `p ^ m ≡ 3 [MOD 4]`. -/
theorem lemma_3_2_base_code_minDist {p m : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) (hm : 1 ≤ m)
    {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
    (hcard : Fintype.card E = p ^ m) {β : E} (hβ : IsPrimitiveRoot β (p ^ m - 1)) :
    let s : ZMod (p ^ m - 1) := (((p ^ m + 1) / 2 : ℕ) : ZMod (p ^ m - 1))
    let C := cyclicCodeOfZeroSet (p := p) β {0, s}
    Module.finrank (ZMod p) C = p ^ m - m - 2 ∧
      (p ^ m % 4 = 1 → 3 ≤ (C : Set (Fin (p ^ m - 1) → ZMod p)).hammingMinDist) ∧
      (p ^ m % 4 = 3 → (C : Set (Fin (p ^ m - 1) → ZMod p)).hammingMinDist = 2) := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  have hP5 : 5 ≤ p ^ m := le_trans hp (Nat.le_self_pow (by omega) p)
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  have hp_odd : Odd p := prime_odd_of_ge_five hp_prime hp
  have hP_odd : Odd (p ^ m) := hp_odd.pow
  set s_nat := (p ^ m + 1) / 2
  set s : ZMod (p ^ m - 1) := (s_nat : ZMod (p ^ m - 1))
  have hs_lt : s_nat < p ^ m - 1 := by omega
  have hs_val : s.val = s_nat := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hs_lt]
  have hs_ne0 : s ≠ 0 := by
    intro h0
    have := congrArg ZMod.val h0
    rw [hs_val, ZMod.val_zero] at this
    omega
  have hcop : Nat.Coprime p (p ^ m - 1) := coprime_prime_pow_sub_one' hp_prime hm
  have hcoset0 : cyclotomicCoset (p ^ m - 1) p 0 = {0} := by simp
  have h0s : (0 : ZMod (p ^ m - 1)) ∉ cyclotomicCoset (p ^ m - 1) p s := fun h ↦ by
    have h1 := (ZMod.mem_cyclotomicCoset_comm hcop).mp h
    rw [hcoset0, Finset.mem_singleton] at h1
    exact hs_ne0 h1
  have hs0 : s ∉ cyclotomicCoset (p ^ m - 1) p 0 := by rwa [hcoset0, Finset.mem_singleton]
  have hdisj : (({0, s} : Finset (ZMod (p ^ m - 1))) : Set _).Pairwise
      fun i j ↦ i ∉ cyclotomicCoset (p ^ m - 1) p j := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact h0s
    · exact hs0
    · exact absurd rfl hab
  have hcs_card : #(cyclotomicCoset (p ^ m - 1) p s) = m := lemma_3_1_card_coset_s hp_prime hp hm
  have hdim : Module.finrank (ZMod p) (cyclicCodeOfZeroSet (p := p) β {0, s}) = p ^ m - m - 2 := by
    rw [finrank_cyclicCodeOfZeroSet hm hβ hdisj]
    have h0_nmem : (0 : ZMod (p ^ m - 1)) ∉ ({s} : Finset _) :=
      Finset.notMem_singleton.mpr hs_ne0.symm
    rw [Finset.sum_insert h0_nmem, Finset.sum_singleton, hcoset0, Finset.card_singleton, hcs_card]
    omega
  have hC_ne_bot : cyclicCodeOfZeroSet (p := p) β {0, s} ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank (ZMod p) (cyclicCodeOfZeroSet (p := p) β {0, s}) = 0 := by
      rw [hbot]; simp
    have hm_lt : m + 2 < p ^ m := by
      have := two_mul_add_two_lt_pow hp hm
      omega
    omega
  have hcharE : CharP E p := ⟨fun n ↦ by
    rw [← map_natCast (algebraMap (ZMod p) E), ← map_zero (algebraMap (ZMod p) E),
      (RingHom.injective (algebraMap (ZMod p) E)).eq_iff, CharP.cast_eq_zero_iff (ZMod p) p n]⟩
  have hring : ringChar E ≠ 2 := by
    intro h2
    have hrc2 : CharP E 2 := ringChar.of_eq h2
    exact absurd (CharP.eq E hcharE hrc2) (by omega)
  have hno_wt1 : ∀ v ∈ cyclicCodeOfZeroSet (p := p) β {0, s}, v ≠ 0 → 2 ≤ hammingNorm v := by
    intro v hv hv0
    by_contra hlt1
    have hv_norm1 : hammingNorm v = 1 := by
      have hpos : 0 < hammingNorm v := hammingNorm_pos_iff.mpr hv0
      omega
    have hsupp_card : (Finset.univ.filter fun i : Fin (p ^ m - 1) ↦ v i ≠ 0).card = 1 := by
      simpa [hammingNorm] using hv_norm1
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hsupp_card
    have hv0_mem := (mem_cyclicCodeOfZeroSet_iff hm hβ hdisj).mp hv 0 (by simp)
    rw [ZMod.val_zero, pow_zero, aeval_codewordToPoly] at hv0_mem
    have hsum1 : ∑ i : Fin (p ^ m - 1), algebraMap (ZMod p) E (v i) * (1 : E) ^ (i : ℕ) =
        algebraMap (ZMod p) E (v i₀) := by
      have hsub : ∑ i : Fin (p ^ m - 1), algebraMap (ZMod p) E (v i) * (1 : E) ^ (i : ℕ) =
          ∑ i ∈ ({i₀} : Finset _), algebraMap (ZMod p) E (v i) * (1 : E) ^ (i : ℕ) := by
        rw [← hi₀]
        refine (Finset.sum_filter_of_ne ?_).symm
        intro i _ hne
        by_contra hne0'
        exact hne (by rw [hne0', map_zero, zero_mul])
      rw [hsub, Finset.sum_singleton, one_pow, mul_one]
    rw [hsum1] at hv0_mem
    have hvi₀ : v i₀ = 0 := (RingHom.injective (algebraMap (ZMod p) E)).eq_iff.mp
      (by simpa using hv0_mem)
    have hmem : i₀ ∈ Finset.univ.filter fun i : Fin (p ^ m - 1) ↦ v i ≠ 0 := by
      rw [hi₀]; exact Finset.mem_singleton_self i₀
    exact (Finset.mem_filter.mp hmem).2 hvi₀
  refine ⟨hdim, ?_, ?_⟩
  · intro hmod1
    have hC_sub : (cyclicCodeOfZeroSet (p := p) β {0, s}).toAddSubgroup ≠ ⊥ := fun h ↦
      hC_ne_bot (Submodule.toAddSubgroup_injective h)
    have hle3 : 3 ≤ ((cyclicCodeOfZeroSet (p := p) β {0, s}).toAddSubgroup :
        Set (Fin (p ^ m - 1) → ZMod p)).hammingMinDist := by
      rw [Set.le_hammingMinDist_iff_hammingNorm hC_sub]
      intro v hv hv0
      have hv_ge2 := hno_wt1 v hv hv0
      by_contra hlt3
      have hwt2 : hammingNorm v = 2 := by omega
      obtain ⟨c₁, c₂, x₁, x₂, hc₁, hc₂, hx₁, hx₂, hx₁₂, heq⟩ :=
        (exists_weight_two_cyclicCodeOfZeroSet_iff hm hcard hβ hdisj).mp ⟨v, hv, hwt2⟩
      have heq0 := heq 0 (by simp)
      have heqs := heq s (by simp)
      simp only [ZMod.val_zero, pow_zero, mul_one, hs_val] at heq0 heqs
      have hc_rel : algebraMap (ZMod p) E c₁ = -algebraMap (ZMod p) E c₂ :=
        eq_neg_of_add_eq_zero_left heq0
      have hc₂_E : algebraMap (ZMod p) E c₂ ≠ 0 :=
        fun h ↦ hc₂ ((RingHom.injective (algebraMap (ZMod p) E)).eq_iff.mp (by simpa using h))
      have hxs : x₁ ^ s_nat = x₂ ^ s_nat := by
        rw [hc_rel, neg_mul, neg_add_eq_zero] at heqs
        exact mul_left_cancel₀ hc₂_E heqs
      have hxs1 : x₁ ^ s_nat = (quadraticChar E x₁ : E) * x₁ :=
        pow_add_one_div_two_eq_quadraticChar_mul hring hcard x₁
      have hxs2 : x₂ ^ s_nat = (quadraticChar E x₂ : E) * x₂ :=
        pow_add_one_div_two_eq_quadraticChar_mul hring hcard x₂
      have hq1 := quadraticChar_dichotomy hx₁
      have hq2 := quadraticChar_dichotomy hx₂
      rw [hxs1, hxs2] at hxs
      rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2
      · rw [h1, h2] at hxs; simp only [Int.cast_one, one_mul] at hxs; exact hx₁₂ hxs
      · rw [h1, h2] at hxs; simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul] at hxs
        have hs_odd : Odd s_nat := ⟨p ^ m / 4, by omega⟩
        have hpow_neg : (-x₂) ^ s_nat = -(x₂ ^ s_nat) := hs_odd.neg_pow x₂
        have heq_neg : x₁ = -x₂ := hxs
        have hpow1 : x₁ ^ s_nat = x₁ := by rw [hxs1, h1]; simp
        have hpow2 : x₂ ^ s_nat = -x₂ := by rw [hxs2, h2]; simp
        have hcon : x₁ = x₂ := by
          calc
            x₁ = x₁ ^ s_nat := hpow1.symm
            _ = (-x₂) ^ s_nat := by rw [heq_neg]
            _ = -(x₂ ^ s_nat) := hpow_neg
            _ = -(-x₂) := by rw [hpow2]
            _ = x₂ := neg_neg x₂
        exact hx₁₂ hcon
      · rw [h1, h2] at hxs; simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul] at hxs
        have hs_odd : Odd s_nat := ⟨p ^ m / 4, by omega⟩
        have hpow1 : x₁ ^ s_nat = -x₁ := by rw [hxs1, h1]; simp
        have hpow2 : x₂ ^ s_nat = x₂ := by rw [hxs2, h2]; simp
        have heq_neg : x₂ = -x₁ := by linear_combination -hxs
        have hcon : x₂ = x₁ := by
          calc
            x₂ = x₂ ^ s_nat := hpow2.symm
            _ = (-x₁) ^ s_nat := by rw [heq_neg]
            _ = -(x₁ ^ s_nat) := hs_odd.neg_pow x₁
            _ = -(-x₁) := by rw [hpow1]
            _ = x₁ := neg_neg x₁
        exact hx₁₂ hcon.symm
      · rw [h1, h2] at hxs; simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hxs
        exact hx₁₂ (neg_inj.mp hxs)
    exact hle3
  · intro hmod3
    have hge2 : 2 ≤ (cyclicCodeOfZeroSet (p := p) β {0, s} :
        Set (Fin (p ^ m - 1) → ZMod p)).hammingMinDist := by
      have hC_sub : (cyclicCodeOfZeroSet (p := p) β {0, s}).toAddSubgroup ≠ ⊥ := fun h ↦
        hC_ne_bot (Submodule.toAddSubgroup_injective h)
      change 2 ≤ ((cyclicCodeOfZeroSet (p := p) β {0, s}).toAddSubgroup :
        Set (Fin (p ^ m - 1) → ZMod p)).hammingMinDist
      rw [Set.le_hammingMinDist_iff_hammingNorm hC_sub]
      exact hno_wt1
    have hle2 : (cyclicCodeOfZeroSet (p := p) β {0, s} :
        Set (Fin (p ^ m - 1) → ZMod p)).hammingMinDist ≤ 2 := by
      have htwo : ∃ v ∈ cyclicCodeOfZeroSet (p := p) β {0, s}, hammingNorm v = 2 := by
        refine (exists_weight_two_cyclicCodeOfZeroSet_iff hm hcard hβ hdisj).mpr ?_
        have h1ne0 : (1 : ZMod p) ≠ 0 := one_ne_zero
        have hneg1ne0 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
        have h2ne0_E : (2 : E) ≠ 0 := by
          intro h0
          have := (CharP.cast_eq_zero_iff E p 2).mp (by simpa using h0)
          exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
        have h1ne_neg1 : (1 : E) ≠ -1 := fun h ↦ h2ne0_E (by linear_combination h)
        have hs_even : Even s_nat := ⟨(p ^ m + 1) / 4, by omega⟩
        refine ⟨1, -1, 1, -1, h1ne0, hneg1ne0, one_ne_zero, neg_ne_zero.mpr one_ne_zero,
          h1ne_neg1, fun j hj ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · simp [ZMod.val_zero]
        · rw [hs_val, hs_even.neg_pow]
          simp
      obtain ⟨v, hv, hwt⟩ := htwo
      have hv0 : v ≠ 0 := hammingNorm_pos_iff.mp (by omega)
      calc
        (cyclicCodeOfZeroSet (p := p) β {0, s} : Set (Fin (p ^ m - 1) → ZMod p)).hammingMinDist
            ≤ hammingNorm v := Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hv hv0
        _ = 2 := hwt
    omega

end Lemma3132

/-! ### Finite-Field Frobenius and Scalar Algebra Helpers -/

section FieldHelpers

/-- Any `ZMod p`-algebra field `E` has characteristic `p`. -/
theorem charP_of_algebra_zmod {p : ℕ} [Fact (Nat.Prime p)] {E : Type*} [Field E]
    [Algebra (ZMod p) E] : CharP E p :=
  ⟨fun n ↦ by
    rw [← map_natCast (algebraMap (ZMod p) E), ← map_zero (algebraMap (ZMod p) E),
      (RingHom.injective (algebraMap (ZMod p) E)).eq_iff, CharP.cast_eq_zero_iff (ZMod p) p n]⟩

/-- A `ZMod p`-algebra field with `p ≥ 5` has `ringChar E ≠ 2`. -/
theorem ringChar_ne_two_of_ge_five {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p)
    {E : Type*} [Field E] [Algebra (ZMod p) E] : ringChar E ≠ 2 := by
  have hcharE : CharP E p := charP_of_algebra_zmod
  exact fun h2 ↦ absurd (CharP.eq E hcharE (ringChar.of_eq h2)) (by omega)

/-- Iterated Frobenius `x ↦ x ^ (p ^ r)` is injective on a `ZMod p`-algebra field. -/
theorem frobenius_pow_injective {p : ℕ} [Fact (Nat.Prime p)] {E : Type*} [Field E]
    [Algebra (ZMod p) E] (r : ℕ) : Function.Injective (fun x : E ↦ x ^ (p ^ r)) := by
  have hcharE : CharP E p := charP_of_algebra_zmod
  have hfun : (fun x : E ↦ x ^ p)^[r] = fun x : E ↦ x ^ (p ^ r) := by
    ext x
    induction r generalizing x with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]
  rw [← hfun]
  exact (frobenius_inj E p).iterate r

/-- Elements of `ZMod p` embedded in `E` are fixed by `· ^ (p ^ r)`. -/
theorem algebraMap_zmod_pow_prime_pow {p : ℕ} [Fact (Nat.Prime p)] {E : Type*} [Field E]
    [Algebra (ZMod p) E] (d : ZMod p) (r : ℕ) :
    (algebraMap (ZMod p) E d) ^ (p ^ r) = algebraMap (ZMod p) E d := by
  rw [← map_pow]
  congr 1
  induction r with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

/-- `algebraMap (ZMod p) E` preserves nonzeroness. -/
theorem algebraMap_zmod_ne_zero {p : ℕ} [Fact (Nat.Prime p)] {E : Type*} [Field E]
    [Algebra (ZMod p) E] {d : ZMod p} (hd : d ≠ 0) : algebraMap (ZMod p) E d ≠ 0 :=
  fun h ↦ hd ((RingHom.injective (algebraMap (ZMod p) E)).eq_iff.mp (by simpa using h))

/-- `(2 : E) ≠ 0` in any `ZMod p`-algebra field with `p ≥ 5`. -/
theorem two_ne_zero_of_ge_five {p : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p)
    {E : Type*} [Field E] [Algebra (ZMod p) E] : (2 : E) ≠ 0 := by
  have hcharE : CharP E p := charP_of_algebra_zmod
  exact fun h0 ↦ absurd
    (Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff E p 2).mp (by simpa using h0))) (by omega)

end FieldHelpers

/-! ### Three-Term Scaling, Quadratic-Character Symmetry, and Weight-3 Optimality Bridge -/

section WeightThreeBridge

/-- Normalize a three-term linear relation by dividing by the nonzero first scalar `c₁`. -/
theorem div_first_three_term {p : ℕ} [Fact (Nat.Prime p)] {E : Type*} [Field E]
    [Algebra (ZMod p) E] {c₁ c₂ c₃ : ZMod p} (hc₁ : c₁ ≠ 0) {a₁ a₂ a₃ : E}
    (h : algebraMap (ZMod p) E c₁ * a₁ + algebraMap (ZMod p) E c₂ * a₂ +
      algebraMap (ZMod p) E c₃ * a₃ = 0) :
    a₁ + algebraMap (ZMod p) E (c₂ * c₁⁻¹) * a₂ + algebraMap (ZMod p) E (c₃ * c₁⁻¹) * a₃ = 0 := by
  set C₁ := algebraMap (ZMod p) E c₁
  have hinv : C₁ * algebraMap (ZMod p) E c₁⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc₁, map_one]
  have hmul : C₁ * (a₁ + algebraMap (ZMod p) E (c₂ * c₁⁻¹) * a₂ +
      algebraMap (ZMod p) E (c₃ * c₁⁻¹) * a₃) = 0 := by
    rw [map_mul, map_mul]
    calc C₁ * (a₁ + (algebraMap (ZMod p) E c₂ * algebraMap (ZMod p) E c₁⁻¹) * a₂ +
            (algebraMap (ZMod p) E c₃ * algebraMap (ZMod p) E c₁⁻¹) * a₃)
        = (C₁ * algebraMap (ZMod p) E c₁⁻¹) * (algebraMap (ZMod p) E c₂ * a₂ +
            algebraMap (ZMod p) E c₃ * a₃) + C₁ * a₁ := by ring
      _ = algebraMap (ZMod p) E c₁ * a₁ + algebraMap (ZMod p) E c₂ * a₂ +
            algebraMap (ZMod p) E c₃ * a₃ := by rw [hinv]; ring
      _ = 0 := h
  exact (mul_eq_zero.mp hmul).resolve_left (algebraMap_zmod_ne_zero hc₁)

/-- Cyclically rotate a normalized three-term relation `a₁ + d₂ a₂ + d₃ a₃ = 0` by `d₂⁻¹`. -/
theorem rotate_three_term_eq {p : ℕ} [Fact (Nat.Prime p)] {E : Type*} [Field E]
    [Algebra (ZMod p) E] {d₂ d₃ : ZMod p} (hd₂ : d₂ ≠ 0) {a₁ a₂ a₃ : E}
    (h : a₁ + algebraMap (ZMod p) E d₂ * a₂ + algebraMap (ZMod p) E d₃ * a₃ = 0) :
    a₂ + algebraMap (ZMod p) E (d₃ * d₂⁻¹) * a₃ + algebraMap (ZMod p) E d₂⁻¹ * a₁ = 0 := by
  have h1 := div_first_three_term hd₂ (by
    rw [map_one]
    linear_combination h :
      algebraMap (ZMod p) E d₂ * a₂ + algebraMap (ZMod p) E d₃ * a₃ +
        algebraMap (ZMod p) E 1 * a₁ = 0)
  simpa only [one_mul] using h1

/-- Full symmetry reduction for `(\mu(x₁), \mu(x₂), \mu(x₃))` in homogeneous three-zero
systems (Eq. (3), `Fang_Mengen.tex:205`): using coordinate permutations and homogeneous scaling
by a nonsquare element `u`, all `8` sign patterns reduce to `(1, 1, 1)` and `(1, 1, -1)`. -/
theorem wlog_quadraticChar_three {p : ℕ} [Fact (Nat.Prime p)]
    {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
    {d₂ d₃ : ZMod p} (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0)
    {x₁ x₂ x₃ : E} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hx₂₃ : x₂ ≠ x₃)
    {f g : E → E}
    (h1d : 1 + algebraMap (ZMod p) E d₂ + algebraMap (ZMod p) E d₃ = 0)
    (hf : (quadraticChar E x₁ : E) * f x₁ +
      algebraMap (ZMod p) E d₂ * ((quadraticChar E x₂ : E) * f x₂) +
      algebraMap (ZMod p) E d₃ * ((quadraticChar E x₃ : E) * f x₃) = 0)
    (hg : g x₁ + algebraMap (ZMod p) E d₂ * g x₂ + algebraMap (ZMod p) E d₃ * g x₃ = 0)
    (hscale : ∀ {e₂ e₃ : ZMod p} {y₁ y₂ y₃ u : E}, u ≠ 0 →
      (quadraticChar E y₁ : E) * f y₁ +
        algebraMap (ZMod p) E e₂ * ((quadraticChar E y₂ : E) * f y₂) +
        algebraMap (ZMod p) E e₃ * ((quadraticChar E y₃ : E) * f y₃) = 0 →
      g y₁ + algebraMap (ZMod p) E e₂ * g y₂ + algebraMap (ZMod p) E e₃ * g y₃ = 0 →
      ((quadraticChar E (u * y₁) : E) * f (u * y₁) +
          algebraMap (ZMod p) E e₂ * ((quadraticChar E (u * y₂) : E) * f (u * y₂)) +
          algebraMap (ZMod p) E e₃ * ((quadraticChar E (u * y₃) : E) * f (u * y₃)) = 0) ∧
        (g (u * y₁) + algebraMap (ZMod p) E e₂ * g (u * y₂) +
          algebraMap (ZMod p) E e₃ * g (u * y₃) = 0))
    (h111 : ∀ {e₂ e₃ : ZMod p} {y₁ y₂ y₃ : E}, e₂ ≠ 0 → e₃ ≠ 0 →
      y₁ ≠ 0 → y₂ ≠ 0 → y₃ ≠ 0 → y₂ ≠ y₃ →
      1 + algebraMap (ZMod p) E e₂ + algebraMap (ZMod p) E e₃ = 0 →
      (quadraticChar E y₁ : E) * f y₁ +
        algebraMap (ZMod p) E e₂ * ((quadraticChar E y₂ : E) * f y₂) +
        algebraMap (ZMod p) E e₃ * ((quadraticChar E y₃ : E) * f y₃) = 0 →
      g y₁ + algebraMap (ZMod p) E e₂ * g y₂ + algebraMap (ZMod p) E e₃ * g y₃ = 0 →
      quadraticChar E y₁ = 1 → quadraticChar E y₂ = 1 → quadraticChar E y₃ = 1 → False)
    (h11m1 : ∀ {e₂ e₃ : ZMod p} {y₁ y₂ y₃ : E}, e₂ ≠ 0 → e₃ ≠ 0 →
      y₁ ≠ 0 → y₂ ≠ 0 → y₃ ≠ 0 →
      1 + algebraMap (ZMod p) E e₂ + algebraMap (ZMod p) E e₃ = 0 →
      (quadraticChar E y₁ : E) * f y₁ +
        algebraMap (ZMod p) E e₂ * ((quadraticChar E y₂ : E) * f y₂) +
        algebraMap (ZMod p) E e₃ * ((quadraticChar E y₃ : E) * f y₃) = 0 →
      g y₁ + algebraMap (ZMod p) E e₂ * g y₂ + algebraMap (ZMod p) E e₃ * g y₃ = 0 →
      quadraticChar E y₁ = 1 → quadraticChar E y₂ = 1 → quadraticChar E y₃ = -1 → False) :
    False := by
  have hrot1 : 1 + algebraMap (ZMod p) E (d₃ * d₂⁻¹) + algebraMap (ZMod p) E d₂⁻¹ = 0 := by
    have h1d' : 1 + algebraMap (ZMod p) E d₂ * 1 + algebraMap (ZMod p) E d₃ * 1 = 0 := by
      simpa only [mul_one] using h1d
    simpa only [mul_one] using rotate_three_term_eq hd₂ h1d'
  rcases quadraticChar_dichotomy hx₁ with hq₁ | hq₁ <;>
    rcases quadraticChar_dichotomy hx₂ with hq₂ | hq₂ <;>
    rcases quadraticChar_dichotomy hx₃ with hq₃ | hq₃
  · exact h111 hd₂ hd₃ hx₁ hx₂ hx₃ hx₂₃ h1d hf hg hq₁ hq₂ hq₃
  · exact h11m1 hd₂ hd₃ hx₁ hx₂ hx₃ h1d hf hg hq₁ hq₂ hq₃
  · exact h11m1 hd₃ hd₂ hx₁ hx₃ hx₂ (by linear_combination h1d)
      (by linear_combination hf) (by linear_combination hg) hq₁ hq₃ hq₂
  · obtain ⟨hf', hg'⟩ := hscale hx₂ hf hg
    exact h11m1 (mul_ne_zero hd₃ (inv_ne_zero hd₂)) (inv_ne_zero hd₂)
      (mul_ne_zero hx₂ hx₂) (mul_ne_zero hx₂ hx₃) (mul_ne_zero hx₂ hx₁) hrot1
      (rotate_three_term_eq hd₂ hf') (rotate_three_term_eq hd₂ hg')
      (by simp only [map_mul, hq₂]; norm_num)
      (by simp only [map_mul, hq₂, hq₃]; norm_num)
      (by simp only [map_mul, hq₂, hq₁]; norm_num)
  · exact h11m1 (mul_ne_zero hd₃ (inv_ne_zero hd₂)) (inv_ne_zero hd₂) hx₂ hx₃ hx₁
      hrot1 (rotate_three_term_eq hd₂ hf) (rotate_three_term_eq hd₂ hg) hq₂ hq₃ hq₁
  · obtain ⟨hf', hg'⟩ := hscale hx₁ hf hg
    exact h11m1 hd₃ hd₂ (mul_ne_zero hx₁ hx₁) (mul_ne_zero hx₁ hx₃) (mul_ne_zero hx₁ hx₂)
      (by linear_combination h1d) (by linear_combination hf') (by linear_combination hg')
      (by simp only [map_mul, hq₁]; norm_num)
      (by simp only [map_mul, hq₁, hq₃]; norm_num)
      (by simp only [map_mul, hq₁, hq₂]; norm_num)
  · obtain ⟨hf', hg'⟩ := hscale hx₁ hf hg
    exact h11m1 hd₂ hd₃ (mul_ne_zero hx₁ hx₁) (mul_ne_zero hx₁ hx₂) (mul_ne_zero hx₁ hx₃)
      h1d hf' hg'
      (by simp only [map_mul, hq₁]; norm_num)
      (by simp only [map_mul, hq₁, hq₂]; norm_num)
      (by simp only [map_mul, hq₁, hq₃]; norm_num)
  · obtain ⟨hf', hg'⟩ := hscale hx₁ hf hg
    exact h111 hd₂ hd₃ (mul_ne_zero hx₁ hx₁) (mul_ne_zero hx₁ hx₂) (mul_ne_zero hx₁ hx₃)
      (fun h ↦ hx₂₃ (mul_left_cancel₀ hx₁ h)) h1d hf' hg'
      (by simp only [map_mul, hq₁]; norm_num)
      (by simp only [map_mul, hq₁, hq₂]; norm_num)
      (by simp only [map_mul, hq₁, hq₃]; norm_num)

/-- Master three-zero optimality bridge: if `p ≥ 5` is prime, `m ≥ 1`, `p ^ m % 4 = 1`, `t ≠ 0`,
`t ∉ C_s`, `#(C_t) = m`, and Eq. (3) (`Fang_Mengen.tex:205`) has no solution
`(d₂, d₃, x₁, x₂, x₃)` with distinct nonzero `xᵢ`, then `C_p(0, s, t)` has parameters
`[p ^ m - 1, p ^ m - 2 * m - 2, 4]` and is distance-optimal. -/
theorem optimal_three_zero_of_no_weight_three {p m : ℕ} [Fact (Nat.Prime p)]
    (hp : 5 ≤ p) (hm : 1 ≤ m) (hmod1 : p ^ m % 4 = 1)
    {E : Type*} [Field E] [Fintype E] [Algebra (ZMod p) E]
    (hcard : Fintype.card E = p ^ m) {β : E} (hβ : IsPrimitiveRoot β (p ^ m - 1))
    {t : ZMod (p ^ m - 1)} (ht0 : t ≠ 0)
    (hts : t ∉ cyclotomicCoset (p ^ m - 1) p (((p ^ m + 1) / 2 : ℕ) : ZMod (p ^ m - 1)))
    (ht_card : #(cyclotomicCoset (p ^ m - 1) p t) = m)
    (hno3 : ∀ (d₂ d₃ : ZMod p) (x₁ x₂ x₃ : E),
      d₂ ≠ 0 → d₃ ≠ 0 → x₁ ≠ 0 → x₂ ≠ 0 → x₃ ≠ 0 →
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      1 + algebraMap (ZMod p) E d₂ + algebraMap (ZMod p) E d₃ = 0 →
      x₁ ^ ((p ^ m + 1) / 2) + algebraMap (ZMod p) E d₂ * x₂ ^ ((p ^ m + 1) / 2) +
        algebraMap (ZMod p) E d₃ * x₃ ^ ((p ^ m + 1) / 2) = 0 →
      x₁ ^ t.val + algebraMap (ZMod p) E d₂ * x₂ ^ t.val +
        algebraMap (ZMod p) E d₃ * x₃ ^ t.val = 0 → False) :
    let s : ZMod (p ^ m - 1) := (((p ^ m + 1) / 2 : ℕ) : ZMod (p ^ m - 1))
    let C := cyclicCodeOfZeroSet (p := p) β {0, s, t}
    Module.finrank (ZMod p) C = p ^ m - 2 * m - 2 ∧
      (C : Set (Fin (p ^ m - 1) → ZMod p)).hammingMinDist = 4 ∧
      IsDistanceOptimal C := by
  classical
  have hp_prime : Nat.Prime p := Fact.out
  have hP5 : 5 ≤ p ^ m := le_trans hp (Nat.le_self_pow (by omega) p)
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  have hcop : Nat.Coprime p (p ^ m - 1) := coprime_prime_pow_sub_one' hp_prime hm
  set s_nat := (p ^ m + 1) / 2
  set s : ZMod (p ^ m - 1) := (s_nat : ZMod (p ^ m - 1))
  have hs_val : s.val = s_nat := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hs0 : s ≠ 0 := fun h0 ↦ by
    have := congrArg ZMod.val h0
    rw [hs_val, ZMod.val_zero] at this
    omega
  have hdim : Module.finrank (ZMod p) (cyclicCodeOfZeroSet (p := p) β {0, s, t}) =
      p ^ m - 2 * m - 2 := by
    rw [finrank_cyclicCodeOfZeroSet_three hm hβ hs0 ht0 hts,
      lemma_3_1_card_coset_s hp_prime hp hm, ht_card]
    omega
  have hcoset0 : cyclotomicCoset (p ^ m - 1) p 0 = {0} := by simp
  have hdisj3 : (({0, s, t} : Finset (ZMod (p ^ m - 1))) : Set _).Pairwise
      fun i j ↦ i ∉ cyclotomicCoset (p ^ m - 1) p j := by
    have h0s : (0 : ZMod (p ^ m - 1)) ∉ cyclotomicCoset (p ^ m - 1) p s := fun h ↦ by
      have h1 := (ZMod.mem_cyclotomicCoset_comm hcop).mp h
      rw [hcoset0, Finset.mem_singleton] at h1
      exact hs0 h1
    have h0t : (0 : ZMod (p ^ m - 1)) ∉ cyclotomicCoset (p ^ m - 1) p t := fun h ↦ by
      have h1 := (ZMod.mem_cyclotomicCoset_comm hcop).mp h
      rw [hcoset0, Finset.mem_singleton] at h1
      exact ht0 h1
    have hst : s ∉ cyclotomicCoset (p ^ m - 1) p t := fun h ↦
      hts ((ZMod.mem_cyclotomicCoset_comm hcop).mp h)
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first | exact absurd rfl hab | exact h0s | exact h0t | exact hst | exact hts |
      rwa [hcoset0, Finset.mem_singleton]
  have hdisj2 : (({0, s} : Finset (ZMod (p ^ m - 1))) : Set _).Pairwise
      fun i j ↦ i ∉ cyclotomicCoset (p ^ m - 1) p j := fun _ ha _ hb hab ↦
    hdisj3 (by simp at ha ⊢; tauto) (by simp at hb ⊢; tauto) hab
  have hbase_ge3 := (lemma_3_2_base_code_minDist hp hm hcard hβ).2.1 hmod1
  have hsub_base : cyclicCodeOfZeroSet (p := p) β {0, s, t} ≤
      cyclicCodeOfZeroSet (p := p) β {0, s} := fun _ hv ↦
    (mem_cyclicCodeOfZeroSet_iff hm hβ hdisj2).mpr fun j hj ↦
      (mem_cyclicCodeOfZeroSet_iff hm hβ hdisj3).mp hv j (by simp at hj ⊢; tauto)
  have hC_ne_bot : cyclicCodeOfZeroSet (p := p) β {0, s, t} ≠ ⊥ := by
    intro hbot
    have h0 : Module.finrank (ZMod p) (cyclicCodeOfZeroSet (p := p) β {0, s, t}) = 0 := by
      rw [hbot]; simp
    have hlt := two_mul_add_two_lt_pow hp hm
    omega
  have hge4 : 4 ≤ (cyclicCodeOfZeroSet (p := p) β {0, s, t} :
      Set (Fin (p ^ m - 1) → ZMod p)).hammingMinDist := by
    change 4 ≤ ((cyclicCodeOfZeroSet (p := p) β {0, s, t}).toAddSubgroup :
      Set (Fin (p ^ m - 1) → ZMod p)).hammingMinDist
    rw [Set.le_hammingMinDist_iff_hammingNorm
      (fun h ↦ hC_ne_bot (Submodule.toAddSubgroup_injective h))]
    intro v hv hv0
    have hv_ge3 := le_trans hbase_ge3
      (Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) (hsub_base hv) hv0)
    by_contra hlt4
    obtain ⟨c₁, c₂, c₃, x₁, x₂, x₃, hc₁, hc₂, hc₃, hx₁, hx₂, hx₃, hx₁₂, hx₁₃, hx₂₃, heq⟩ :=
      (exists_weight_three_cyclicCodeOfZeroSet_iff hm hcard hβ hdisj3).mp ⟨v, hv, by omega⟩
    have heq0 := heq 0 (by simp)
    have heqs := heq s (by simp)
    have heqt := heq t (by simp)
    simp only [ZMod.val_zero, pow_zero] at heq0
    simp only [hs_val] at heqs
    exact hno3 (c₂ * c₁⁻¹) (c₃ * c₁⁻¹) x₁ x₂ x₃ (mul_ne_zero hc₂ (inv_ne_zero hc₁))
      (mul_ne_zero hc₃ (inv_ne_zero hc₁)) hx₁ hx₂ hx₃ hx₁₂ hx₁₃ hx₂₃
      (by simpa only [mul_one] using div_first_three_term hc₁ heq0)
      (div_first_three_term hc₁ heqs)
      (div_first_three_term hc₁ heqt)
  have hdist : (cyclicCodeOfZeroSet (p := p) β {0, s, t} :
      Set (Fin (p ^ m - 1) → ZMod p)).hammingMinDist = 4 :=
    le_antisymm (hammingMinDist_le_four_of_finrank_eq hp hm hdim) hge4
  exact ⟨hdim, hdist, optimal_of_hammingMinDist_eq_four hp hm hdim hdist⟩

/-- Coordinate-permutation equivalence for cyclic codes: whenever `u : ZMod (p ^ m - 1)` is a
unit, permuting codeword coordinates by multiplication by `u⁻¹` induces a Hamming-norm-preserving
`LinearEquiv` mapping `cyclicCodeOfZeroSet β {0, u, t}` onto
`cyclicCodeOfZeroSet β {0, 1, t * u⁻¹}` (for pairwise non-conjugate zero indices). -/
theorem cyclicCode_equiv_mul_unit {p m : ℕ} [Fact (Nat.Prime p)] (hp : 5 ≤ p) (hm : 1 ≤ m)
    {E : Type*} [Field E] [Algebra (ZMod p) E] [Algebra.IsAlgebraic (ZMod p) E]
    {β : E} (hβ : IsPrimitiveRoot β (p ^ m - 1))
    {u t : ZMod (p ^ m - 1)} (hu : IsUnit u)
    (hdisj1 : (({0, u, t} : Finset (ZMod (p ^ m - 1))) : Set _).Pairwise
      fun i j ↦ i ∉ cyclotomicCoset (p ^ m - 1) p j)
    (hdisj2 : (({0, 1, t * u⁻¹} : Finset (ZMod (p ^ m - 1))) : Set _).Pairwise
      fun i j ↦ i ∉ cyclotomicCoset (p ^ m - 1) p j) :
    ∃ e : (cyclicCodeOfZeroSet (p := p) β {0, u, t}) ≃ₗ[ZMod p]
        (cyclicCodeOfZeroSet (p := p) β {0, 1, t * u⁻¹}),
      ∀ v, hammingNorm (e v).1 = hammingNorm v.1 := by
  have hp_prime : Nat.Prime p := Fact.out
  have hP5 : 5 ≤ p ^ m := le_trans hp (Nat.le_self_pow (by omega) p)
  have hne0 : NeZero (p ^ m - 1) := ⟨by omega⟩
  obtain ⟨uUnit, rfl⟩ := hu
  let mulPerm : Equiv.Perm (Fin (p ^ m - 1)) :=
    { toFun := fun i ↦ ⟨((uUnit : ZMod (p ^ m - 1)) * (i : ℕ)).val, ZMod.val_lt _⟩
      invFun := fun i ↦
        ⟨(((uUnit⁻¹ : (ZMod (p ^ m - 1))ˣ) : ZMod (p ^ m - 1)) * (i : ℕ)).val, ZMod.val_lt _⟩
      left_inv := fun i ↦ Fin.ext (by
        simp only [ZMod.natCast_zmod_val, ← mul_assoc, Units.inv_mul, one_mul,
          ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt])
      right_inv := fun i ↦ Fin.ext (by
        simp only [ZMod.natCast_zmod_val, ← mul_assoc, Units.mul_inv, one_mul,
          ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]) }
  have hperm_cast : ∀ i : Fin (p ^ m - 1),
      ((mulPerm i : ℕ) : ZMod (p ^ m - 1)) = (uUnit : ZMod (p ^ m - 1)) * (i : ℕ) :=
    fun i ↦ ZMod.natCast_zmod_val _
  let ambientEquiv :
      (Fin (p ^ m - 1) → ZMod p) ≃ₗ[ZMod p] (Fin (p ^ m - 1) → ZMod p) :=
    LinearEquiv.funCongrLeft (ZMod p) (ZMod p) mulPerm.symm
  have haeval_perm : ∀ (v : Fin (p ^ m - 1) → ZMod p) (k : ZMod (p ^ m - 1)),
      aeval (β ^ k.val) (codewordToPoly (ambientEquiv v)) =
        aeval (β ^ ((uUnit : ZMod (p ^ m - 1)) * k).val) (codewordToPoly v) := by
    intro v k
    rw [aeval_codewordToPoly, aeval_codewordToPoly]
    calc
      ∑ x : Fin (p ^ m - 1),
          algebraMap (ZMod p) E (ambientEquiv v x) * (β ^ k.val) ^ (x : ℕ)
          = ∑ x : Fin (p ^ m - 1),
              algebraMap (ZMod p) E (v (mulPerm.symm x)) * (β ^ k.val) ^ (x : ℕ) := rfl
      _ = ∑ i : Fin (p ^ m - 1),
            algebraMap (ZMod p) E (v i) * (β ^ k.val) ^ (mulPerm i : ℕ) := by
            rw [← Equiv.sum_comp mulPerm.symm (fun i ↦
              algebraMap (ZMod p) E (v i) * (β ^ k.val) ^ (mulPerm i : ℕ))]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp
      _ = ∑ i : Fin (p ^ m - 1),
            algebraMap (ZMod p) E (v i) *
              (β ^ ((uUnit : ZMod (p ^ m - 1)) * k).val) ^ (i : ℕ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1
            rw [← pow_mul, ← pow_mul]
            have hmod : k.val * (mulPerm i : ℕ) ≡
                ((uUnit : ZMod (p ^ m - 1)) * k).val * (i : ℕ) [MOD p ^ m - 1] := by
              rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul, hperm_cast i,
                ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
              ring
            rw [← Nat.div_add_mod (k.val * (mulPerm i : ℕ)) (p ^ m - 1),
              ← Nat.div_add_mod (((uUnit : ZMod (p ^ m - 1)) * k).val * (i : ℕ)) (p ^ m - 1),
              pow_add, pow_mul, hβ.pow_eq_one, one_pow, one_mul,
              pow_add, pow_mul, hβ.pow_eq_one, one_pow, one_mul]
            exact congrArg (β ^ ·) hmod
  have hmem_iff : ∀ v : Fin (p ^ m - 1) → ZMod p,
      ambientEquiv v ∈ cyclicCodeOfZeroSet (p := p) β {0, 1, t * (uUnit : ZMod (p ^ m - 1))⁻¹} ↔
        v ∈ cyclicCodeOfZeroSet (p := p) β {0, (uUnit : ZMod (p ^ m - 1)), t} := by
    intro v
    rw [mem_cyclicCodeOfZeroSet_iff hm hβ hdisj2, mem_cyclicCodeOfZeroSet_iff hm hβ hdisj1]
    have hut : (uUnit : ZMod (p ^ m - 1)) * (t * (uUnit : ZMod (p ^ m - 1))⁻¹) = t := by
      rw [mul_left_comm, ZMod.mul_inv_of_unit _ uUnit.isUnit, mul_one]
    constructor
    · intro h j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | hj
      · simpa using (haeval_perm v 0).symm.trans (h 0 (by simp))
      · simpa using (haeval_perm v 1).symm.trans (h 1 (by simp))
      · rw [hj]
        have h1 := h (t * (uUnit : ZMod (p ^ m - 1))⁻¹) (by simp)
        rw [haeval_perm, hut] at h1
        exact h1
    · intro h j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [haeval_perm]
      rcases hj with rfl | rfl | hj
      · simpa using h 0 (by simp)
      · simpa using h (uUnit : ZMod (p ^ m - 1)) (by simp)
      · rw [hj, hut]
        exact h t (by simp)
  refine ⟨{
    toFun := fun ⟨v, hv⟩ ↦ ⟨ambientEquiv v, (hmem_iff v).mpr hv⟩
    invFun := fun ⟨w, hw⟩ ↦ ⟨ambientEquiv.symm w, (hmem_iff _).mp (by simpa using hw)⟩
    left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (ambientEquiv.symm_apply_apply v)
    right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (ambientEquiv.apply_symm_apply w)
    map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Subtype.ext (ambientEquiv.map_add _ _)
    map_smul' := fun _ ⟨_, _⟩ ↦ Subtype.ext (ambientEquiv.map_smul _ _) }, ?_⟩
  intro ⟨v, _⟩
  change (Finset.univ.filter fun j : Fin (p ^ m - 1) ↦ ambientEquiv v j ≠ 0).card =
    (Finset.univ.filter fun i : Fin (p ^ m - 1) ↦ v i ≠ 0).card
  refine Finset.card_bij (fun j _ ↦ mulPerm.symm j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h
    exact mulPerm.symm.injective h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨mulPerm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ambientEquiv] using hi⟩,
      by simp⟩

end WeightThreeBridge

end Papers.arxiv_2509_09951

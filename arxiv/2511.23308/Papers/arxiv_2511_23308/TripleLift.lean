module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Wang, Rong Ma, "On a kind of
   generalized multi-harmonic sums", arXiv:2511.23308v2, https://arxiv.org/abs/2511.23308.
   Copyright (c) 2025 Jiaqi Wang, Rong Ma, licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23308.Floor

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Divisibility-Restricted Triple Sums and Prime-Power Lifting

Defines divisibility-restricted triple reciprocal sums (`divZTriples`, `divZSum`), proves their
$p_1$-integrality (`isModIntegral_divZSum`), and establishes the prime-power lifting congruences
$\mathrm{divZSum}(p_1^{\alpha + 1} K, p_1, d_1, d_2, d_3) \equiv
p_1^\alpha \mathrm{divZSum}(p_1 K, p_1, d_1, d_2, d_3) \pmod{p_1^{\alpha + 1}}$
for all odd primes $p_1 \ge 3$ and $d_1, d_2, d_3 \mid K$, from Jiaqi Wang and Rong Ma, *On a kind
of generalized multiharmonic sums* (`arXiv:2511.23308v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_23308.divZTriples`
* `Papers.arxiv_2511_23308.divZSum`
* `Papers.arxiv_2511_23308.isModIntegral_divZSum`
* `Papers.arxiv_2511_23308.sumEqTriples`
* `Papers.arxiv_2511_23308.divZSum_prime_pow_lift`
* `Papers.arxiv_2511_23308.divZSum_prime_pow_eq_mul_base`

## Source correspondence

* `main__3_.tex` Section 1, Eq. (1.3) (`\label{PNT:RH}`, lines 229–233) and Corollary 1
  (lines 274–281): prime-power scaling of coprime triple sums ($d_1 = d_2 = d_3 = 1$).
* `main__3_.tex` Section 3 (lines 527–591): prime-power lifting of each divisibility-restricted
  inclusion-exclusion summand (`divZSum_prime_pow_lift`, `divZSum_prime_pow_eq_mul_base`).
-/

@[expose] public section

namespace Papers.arxiv_2511_23308

/-- Triples $(i, j, k)$ summing to $M$ with entries coprime to $p_1$ and $d_1 \mid i$,
$d_2 \mid j$, $d_3 \mid k$. -/
def divZTriples (M p₁ d₁ d₂ d₃ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (restrictedZTriples M p₁).filter fun t ↦ d₁ ∣ t.1 ∧ d₂ ∣ t.2.1 ∧ d₃ ∣ t.2.2

/-- Definitional unfolding of `divZTriples`. -/
theorem divZTriples_def (M p₁ d₁ d₂ d₃ : ℕ) :
    divZTriples M p₁ d₁ d₂ d₃ =
      (restrictedZTriples M p₁).filter fun t ↦ d₁ ∣ t.1 ∧ d₂ ∣ t.2.1 ∧ d₃ ∣ t.2.2 := rfl

/-- Membership characterization for `divZTriples`. -/
@[simp, grind =] theorem mem_divZTriples {M p₁ d₁ d₂ d₃ : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ divZTriples M p₁ d₁ d₂ d₃ ↔
      0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1 + t.2.1 + t.2.2 = M ∧
      t.1.Coprime p₁ ∧ t.2.1.Coprime p₁ ∧ t.2.2.Coprime p₁ ∧
      d₁ ∣ t.1 ∧ d₂ ∣ t.2.1 ∧ d₃ ∣ t.2.2 := by
  simp [divZTriples, mem_restrictedZTriples, and_assoc]

/-- The divisibility-restricted triple reciprocal sum
$\sum_{i+j+k=M,\, (ijk, p_1)=1,\, d_1 \mid i,\, d_2 \mid j,\, d_3 \mid k} (ijk)^{-1}$. -/
def divZSum (M p₁ d₁ d₂ d₃ : ℕ) : ℚ :=
  ∑ t ∈ divZTriples M p₁ d₁ d₂ d₃, ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹

/-- Definitional unfolding of `divZSum`. -/
theorem divZSum_def (M p₁ d₁ d₂ d₃ : ℕ) :
    divZSum M p₁ d₁ d₂ d₃ =
      ∑ t ∈ divZTriples M p₁ d₁ d₂ d₃, ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹ := rfl

/-- When $d_1 = d_2 = d_3 = 1$, `divZSum M p₁ 1 1 1` equals `restrictedZSum M p₁`. -/
theorem divZSum_one_one_one (M p₁ : ℕ) : divZSum M p₁ 1 1 1 = restrictedZSum M p₁ := by
  simp [divZSum_def, divZTriples_def, restrictedZSum_def]

/-- `divZSum M p₁ d₁ d₂ d₃` is $p_1^e$-integral for every $e \in \mathbb{N}$. -/
theorem isModIntegral_divZSum (M p₁ d₁ d₂ d₃ e : ℕ) :
    Rat.IsModIntegral (p₁ ^ e) (divZSum M p₁ d₁ d₂ d₃) := by
  rw [divZSum_def]
  refine Rat.isModIntegral_sum _ _ fun t ht ↦ ?_
  obtain ⟨h1, h2, h3, _, c1, c2, c3, _⟩ := mem_divZTriples.mp ht
  have hNe : t.1 * t.2.1 * t.2.2 ≠ 0 := mul_ne_zero (mul_ne_zero h1.ne' h2.ne') h3.ne'
  have hCop : (t.1 * t.2.1 * t.2.2).Coprime (p₁ ^ e) := ((c1.mul_left c2).mul_left c3).pow_right e
  have hInv : Rat.IsModIntegral (p₁ ^ e) (((t.1 * t.2.1 * t.2.2 : ℕ) : ℚ)⁻¹) := by
    simpa using (Rat.isModIntegral_one (p₁ ^ e)).div_natCast hNe hCop
  simpa [Nat.cast_mul] using hInv

private lemma zmodOf_divZSum (M p₁ d₁ d₂ d₃ e : ℕ) :
    Rat.zmodOf (p₁ ^ e) (divZSum M p₁ d₁ d₂ d₃) =
      ∑ t ∈ divZTriples M p₁ d₁ d₂ d₃,
        (t.1 : ZMod (p₁ ^ e))⁻¹ * (t.2.1 : ZMod (p₁ ^ e))⁻¹ * (t.2.2 : ZMod (p₁ ^ e))⁻¹ := by
  rw [divZSum_def, Rat.zmodOf_sum]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨h1, h2, h3, _, c1, c2, c3, _⟩ := mem_divZTriples.mp ht
    have hNe : t.1 * t.2.1 * t.2.2 ≠ 0 := mul_ne_zero (mul_ne_zero h1.ne' h2.ne') h3.ne'
    have hCop : (t.1 * t.2.1 * t.2.2).Coprime (p₁ ^ e) := ((c1.mul_left c2).mul_left c3).pow_right e
    rw [show ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹ =
        (((t.1 * t.2.1 * t.2.2 : ℕ) : ℚ)⁻¹) by push_cast; rfl,
      Rat.zmodOf_natCast_inv hNe hCop]
    have u1 := isUnit_zmod_of_coprime (c1.pow_right e)
    have u2 := isUnit_zmod_of_coprime (c2.pow_right e)
    have u3 := isUnit_zmod_of_coprime (c3.pow_right e)
    refine ZMod.inv_eq_of_mul_eq_one (p₁ ^ e) _ _ ?_
    push_cast
    calc (t.1 : ZMod (p₁ ^ e)) * (t.2.1 : ZMod (p₁ ^ e)) * (t.2.2 : ZMod (p₁ ^ e)) *
          ((t.1 : ZMod (p₁ ^ e))⁻¹ * (t.2.1 : ZMod (p₁ ^ e))⁻¹ * (t.2.2 : ZMod (p₁ ^ e))⁻¹)
        = ((t.1 : ZMod (p₁ ^ e)) * (t.1 : ZMod (p₁ ^ e))⁻¹) *
          ((t.2.1 : ZMod (p₁ ^ e)) * (t.2.1 : ZMod (p₁ ^ e))⁻¹) *
          ((t.2.2 : ZMod (p₁ ^ e)) * (t.2.2 : ZMod (p₁ ^ e))⁻¹) := by ring
      _ = 1 := by
          rw [ZMod.mul_inv_of_unit _ u1, ZMod.mul_inv_of_unit _ u2, ZMod.mul_inv_of_unit _ u3,
            one_mul, one_mul]
  · intro t ht
    obtain ⟨h1, h2, h3, _, c1, c2, c3, _⟩ := mem_divZTriples.mp ht
    have hNe : t.1 * t.2.1 * t.2.2 ≠ 0 := mul_ne_zero (mul_ne_zero h1.ne' h2.ne') h3.ne'
    have hCop : (t.1 * t.2.1 * t.2.2).Coprime (p₁ ^ e) := ((c1.mul_left c2).mul_left c3).pow_right e
    simpa [Nat.cast_mul] using (Rat.isModIntegral_one (p₁ ^ e)).div_natCast hNe hCop

/-- Nonnegative integer triples $(a, b, c) \in \mathbb{N}^3$ summing to $m$. -/
def sumEqTriples (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter fun t ↦
    t.1 + t.2.1 + t.2.2 = m

/-- Definitional unfolding of `sumEqTriples`. -/
theorem sumEqTriples_def (m : ℕ) :
    sumEqTriples m =
      (Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter fun t ↦
        t.1 + t.2.1 + t.2.2 = m := rfl

/-- Membership characterization for `sumEqTriples`. -/
@[simp, grind =] theorem mem_sumEqTriples {m : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ sumEqTriples m ↔ t.1 + t.2.1 + t.2.2 = m := by
  simp only [sumEqTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega, by omega⟩, h⟩⟩

/-- Twice the cardinality of `sumEqTriples m` equals $(m + 1)(m + 2)$. -/
theorem two_mul_card_sumEqTriples (m : ℕ) :
    2 * (sumEqTriples m).card = (m + 1) * (m + 2) := by
  have hSplit : ∀ n : ℕ, sumEqTriples n =
      (Finset.range (n + 1)).biUnion fun a ↦
        (Finset.range (n + 1 - a)).image fun b ↦ (a, b, n - a - b) := by
    intro n; ext ⟨a, b, c⟩
    simp only [mem_sumEqTriples, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Prod.ext_iff]
    constructor
    · intro h; exact ⟨a, by omega, b, by omega, rfl, rfl, by omega⟩
    · rintro ⟨a', _, b', _, rfl, rfl, rfl⟩; omega
  have hDisj : ∀ n : ℕ, Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ) fun a ↦
      (Finset.range (n + 1 - a)).image fun b ↦ (a, b, n - a - b) := by
    intro n a₁ _ a₂ _ hne s h₁ h₂ x hx
    obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp (h₁ hx)
    obtain ⟨b₂, _, hEq⟩ := Finset.mem_image.mp (h₂ hx)
    exfalso; exact hne (congrArg Prod.fst hEq).symm
  have hCard : ∀ n : ℕ, (sumEqTriples n).card = ∑ k ∈ Finset.range (n + 1), (k + 1) := by
    intro n
    rw [hSplit n, Finset.card_biUnion (hDisj n)]
    trans ∑ a ∈ Finset.range (n + 1), (n + 1 - a)
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl), Finset.card_range]
    · rw [← Finset.sum_range_reflect (fun k ↦ k + 1) (n + 1)]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have := Finset.mem_range.mp ha; omega
  induction m with
  | zero => rw [hCard 0]; decide
  | succ m ih =>
    rw [hCard (m + 1), Finset.sum_range_succ, ← hCard m]
    linarith

private lemma six_mul_sum_fst_sumEqTriples (m : ℕ) :
    6 * (∑ t ∈ sumEqTriples m, t.1) = m * (m + 1) * (m + 2) := by
  have hSym12 : ∑ t ∈ sumEqTriples m, t.1 = ∑ t ∈ sumEqTriples m, t.2.1 :=
    Finset.sum_bij' (fun t _ ↦ (t.2.1, t.1, t.2.2)) (fun t _ ↦ (t.2.1, t.1, t.2.2))
      (fun _ ht ↦ mem_sumEqTriples.mpr (by have := mem_sumEqTriples.mp ht; dsimp only; omega))
      (fun _ ht ↦ mem_sumEqTriples.mpr (by have := mem_sumEqTriples.mp ht; dsimp only; omega))
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hSym13 : ∑ t ∈ sumEqTriples m, t.1 = ∑ t ∈ sumEqTriples m, t.2.2 :=
    Finset.sum_bij' (fun t _ ↦ (t.2.2, t.2.1, t.1)) (fun t _ ↦ (t.2.2, t.2.1, t.1))
      (fun _ ht ↦ mem_sumEqTriples.mpr (by have := mem_sumEqTriples.mp ht; dsimp only; omega))
      (fun _ ht ↦ mem_sumEqTriples.mpr (by have := mem_sumEqTriples.mp ht; dsimp only; omega))
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hSum3 : 3 * ∑ t ∈ sumEqTriples m, t.1 = m * (sumEqTriples m).card := by
    have hAdd : ∑ t ∈ sumEqTriples m, (t.1 + t.2.1 + t.2.2) =
        ∑ _t ∈ sumEqTriples m, m := Finset.sum_congr rfl fun _ ht ↦ mem_sumEqTriples.mp ht
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hSym12, ← hSym13,
      Finset.sum_const, smul_eq_mul, mul_comm] at hAdd
    omega
  have hCard := two_mul_card_sumEqTriples m
  calc 6 * (∑ t ∈ sumEqTriples m, t.1) = 2 * (3 * ∑ t ∈ sumEqTriples m, t.1) := by ring
    _ = m * (2 * (sumEqTriples m).card) := by rw [hSum3]; ring
    _ = m * (m + 1) * (m + 2) := by rw [hCard]; ring

private lemma sum_snd_sumEqTriples (m : ℕ) :
    ∑ t ∈ sumEqTriples m, t.2.1 = ∑ t ∈ sumEqTriples m, t.1 :=
  Finset.sum_bij' (fun t _ ↦ (t.2.1, t.1, t.2.2)) (fun t _ ↦ (t.2.1, t.1, t.2.2))
    (fun _ ht ↦ mem_sumEqTriples.mpr (by have := mem_sumEqTriples.mp ht; dsimp only; omega))
    (fun _ ht ↦ mem_sumEqTriples.mpr (by have := mem_sumEqTriples.mp ht; dsimp only; omega))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma sum_thd_sumEqTriples (m : ℕ) :
    ∑ t ∈ sumEqTriples m, t.2.2 = ∑ t ∈ sumEqTriples m, t.1 :=
  Finset.sum_bij' (fun t _ ↦ (t.2.2, t.2.1, t.1)) (fun t _ ↦ (t.2.2, t.2.1, t.1))
    (fun _ ht ↦ mem_sumEqTriples.mpr (by have := mem_sumEqTriples.mp ht; dsimp only; omega))
    (fun _ ht ↦ mem_sumEqTriples.mpr (by have := mem_sumEqTriples.mp ht; dsimp only; omega))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma sumEqTriples_card_le {p₁ : ℕ} (hp3 : 3 ≤ p₁) :
    (sumEqTriples (p₁ - 2)).card ≤ (sumEqTriples (p₁ - 1)).card := by
  have h1 := two_mul_card_sumEqTriples (p₁ - 1)
  have h2 := two_mul_card_sumEqTriples (p₁ - 2)
  rw [show p₁ - 1 + 1 = p₁ by omega, show p₁ - 1 + 2 = p₁ + 1 by omega] at h1
  rw [show p₁ - 2 + 1 = p₁ - 1 by omega, show p₁ - 2 + 2 = p₁ by omega] at h2
  have hCmp : (p₁ - 1) * p₁ ≤ p₁ * (p₁ + 1) := by
    zify [show 1 ≤ p₁ by omega]; nlinarith [show (3 : ℤ) ≤ p₁ by exact_mod_cast hp3]
  omega

private lemma sumEqTriples_card_diff {p₁ : ℕ} (hp3 : 3 ≤ p₁) :
    (sumEqTriples (p₁ - 1)).card - (sumEqTriples (p₁ - 2)).card = p₁ := by
  have h1 := two_mul_card_sumEqTriples (p₁ - 1)
  have h2 := two_mul_card_sumEqTriples (p₁ - 2)
  rw [show p₁ - 1 + 1 = p₁ by omega, show p₁ - 1 + 2 = p₁ + 1 by omega] at h1
  rw [show p₁ - 2 + 1 = p₁ - 1 by omega, show p₁ - 2 + 2 = p₁ by omega] at h2
  have hLe := sumEqTriples_card_le hp3
  have hCmp : (p₁ - 1) * p₁ ≤ p₁ * (p₁ + 1) := by
    zify [show 1 ≤ p₁ by omega]; nlinarith [show (3 : ℤ) ≤ p₁ by exact_mod_cast hp3]
  have hId : p₁ * (p₁ + 1) - (p₁ - 1) * p₁ = 2 * p₁ := by
    zify [hCmp, show 1 ≤ p₁ by omega]; ring
  omega

private lemma sumEqTriples_coeff_L_mul_three {p₁ : ℕ} (hp3 : 3 ≤ p₁) :
    3 * ((sumEqTriples (p₁ - 2)).card + (∑ u ∈ sumEqTriples (p₁ - 1), u.1) +
      (∑ u ∈ sumEqTriples (p₁ - 2), u.1)) = p₁ * (p₁ - 1) * (p₁ + 1) := by
  have hC2 := two_mul_card_sumEqTriples (p₁ - 2)
  have hS1 := six_mul_sum_fst_sumEqTriples (p₁ - 1)
  have hS2 := six_mul_sum_fst_sumEqTriples (p₁ - 2)
  rw [show p₁ - 2 + 1 = p₁ - 1 by omega, show p₁ - 2 + 2 = p₁ by omega] at hC2 hS2
  rw [show p₁ - 1 + 1 = p₁ by omega, show p₁ - 1 + 2 = p₁ + 1 by omega] at hS1
  have hId : 3 * ((p₁ - 1) * p₁) + (p₁ - 1) * p₁ * (p₁ + 1) + (p₁ - 2) * (p₁ - 1) * p₁ =
      2 * (p₁ * (p₁ - 1) * (p₁ + 1)) := by
    zify [show 1 ≤ p₁ by omega, show 2 ≤ p₁ by omega]; ring
  omega

private lemma dvd_sumEqTriples_coeff_L {p₁ : ℕ} (hp : p₁.Prime) (hp5 : 5 ≤ p₁) :
    p₁ ∣ (sumEqTriples (p₁ - 2)).card + (∑ u ∈ sumEqTriples (p₁ - 1), u.1) +
      (∑ u ∈ sumEqTriples (p₁ - 2), u.1) := by
  have hMul := sumEqTriples_coeff_L_mul_three (by omega : 3 ≤ p₁)
  have hpNe3 : p₁ ≠ 3 := by omega
  have hCop3 : p₁.Coprime 3 := (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
    have := Nat.le_of_dvd (by decide) hd; omega)
  exact hCop3.dvd_of_dvd_mul_right
    ⟨(p₁ - 1) * (p₁ + 1), by rw [mul_comm _ 3, hMul, mul_assoc]⟩

private def divZTriples2 (L p₁ d₁ d₂ d₃ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (coprimeIoo L p₁ ×ˢ coprimeIoo L p₁ ×ˢ coprimeIoo L p₁).filter fun t ↦
    t.1 + t.2.1 + t.2.2 = 2 * L ∧ d₁ ∣ t.1 ∧ d₂ ∣ t.2.1 ∧ d₃ ∣ t.2.2

private lemma mem_divZTriples2 {L p₁ d₁ d₂ d₃ : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ divZTriples2 L p₁ d₁ d₂ d₃ ↔
      0 < t.1 ∧ t.1 < L ∧ t.1.Coprime p₁ ∧
      0 < t.2.1 ∧ t.2.1 < L ∧ t.2.1.Coprime p₁ ∧
      0 < t.2.2 ∧ t.2.2 < L ∧ t.2.2.Coprime p₁ ∧
      t.1 + t.2.1 + t.2.2 = 2 * L ∧ d₁ ∣ t.1 ∧ d₂ ∣ t.2.1 ∧ d₃ ∣ t.2.2 := by
  simp only [divZTriples2, Finset.mem_filter, Finset.mem_product, mem_coprimeIoo]
  tauto

private lemma lift_term_shift {p₁ α L : ℕ}
    (hLsq : (L : ZMod (p₁ ^ (α + 1))) ^ 2 = 0)
    {i₀ j₀ k₀ : ℕ} (ci : i₀.Coprime p₁) (cj : j₀.Coprime p₁) (ck : k₀.Coprime p₁)
    (a b c : ℕ) :
    ((a * L + i₀ : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
      ((b * L + j₀ : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
      ((c * L + k₀ : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ =
    (i₀ : ZMod (p₁ ^ (α + 1)))⁻¹ * (j₀ : ZMod (p₁ ^ (α + 1)))⁻¹ *
        (k₀ : ZMod (p₁ ^ (α + 1)))⁻¹ -
      (L : ZMod (p₁ ^ (α + 1))) *
        ((a : ZMod (p₁ ^ (α + 1))) * (i₀ : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
            (j₀ : ZMod (p₁ ^ (α + 1)))⁻¹ * (k₀ : ZMod (p₁ ^ (α + 1)))⁻¹ +
          (b : ZMod (p₁ ^ (α + 1))) * (i₀ : ZMod (p₁ ^ (α + 1)))⁻¹ *
            (j₀ : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 * (k₀ : ZMod (p₁ ^ (α + 1)))⁻¹ +
          (c : ZMod (p₁ ^ (α + 1))) * (i₀ : ZMod (p₁ ^ (α + 1)))⁻¹ *
            (j₀ : ZMod (p₁ ^ (α + 1)))⁻¹ * (k₀ : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2) := by
  have ui := isUnit_zmod_of_coprime (ci.pow_right (α + 1))
  have uj := isUnit_zmod_of_coprime (cj.pow_right (α + 1))
  have uk := isUnit_zmod_of_coprime (ck.pow_right (α + 1))
  have hInv : ∀ {x₀ : ℕ}, IsUnit (x₀ : ZMod (p₁ ^ (α + 1))) → ∀ (d : ℕ),
      ((d * L + x₀ : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ =
        (x₀ : ZMod (p₁ ^ (α + 1)))⁻¹ -
          (d : ZMod (p₁ ^ (α + 1))) * (L : ZMod (p₁ ^ (α + 1))) *
            (x₀ : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 := by
    intro x₀ ux d
    have hSq : ((d : ZMod (p₁ ^ (α + 1))) * (L : ZMod (p₁ ^ (α + 1)))) ^ 2 = 0 := by
      calc ((d : ZMod (p₁ ^ (α + 1))) * (L : ZMod (p₁ ^ (α + 1)))) ^ 2
          = (d : ZMod (p₁ ^ (α + 1))) ^ 2 * (L : ZMod (p₁ ^ (α + 1))) ^ 2 := by ring
        _ = 0 := by rw [hLsq, mul_zero]
    rw [Nat.cast_add, Nat.cast_mul,
      add_comm ((d : ZMod (p₁ ^ (α + 1))) * (L : ZMod (p₁ ^ (α + 1)))) (x₀ : ZMod (p₁ ^ (α + 1)))]
    exact inv_add_mul_sq_zero ux hSq
  rw [hInv ui a, hInv uj b, hInv uk c]
  have hL3 : (L : ZMod (p₁ ^ (α + 1))) ^ 3 = 0 := by
    calc (L : ZMod (p₁ ^ (α + 1))) ^ 3
        = (L : ZMod (p₁ ^ (α + 1))) ^ 2 * (L : ZMod (p₁ ^ (α + 1))) := by ring
      _ = 0 := by rw [hLsq, zero_mul]
  set iI : ZMod (p₁ ^ (α + 1)) := (i₀ : ZMod (p₁ ^ (α + 1)))⁻¹
  set jI : ZMod (p₁ ^ (α + 1)) := (j₀ : ZMod (p₁ ^ (α + 1)))⁻¹
  set kI : ZMod (p₁ ^ (α + 1)) := (k₀ : ZMod (p₁ ^ (α + 1)))⁻¹
  linear_combination ((a : ZMod (p₁ ^ (α + 1))) * (b : ZMod (p₁ ^ (α + 1))) *
      iI ^ 2 * jI ^ 2 * kI +
    (a : ZMod (p₁ ^ (α + 1))) * (c : ZMod (p₁ ^ (α + 1))) * iI ^ 2 * jI * kI ^ 2 +
    (b : ZMod (p₁ ^ (α + 1))) * (c : ZMod (p₁ ^ (α + 1))) * iI * jI ^ 2 * kI ^ 2) * hLsq -
    ((a : ZMod (p₁ ^ (α + 1))) * (b : ZMod (p₁ ^ (α + 1))) * (c : ZMod (p₁ ^ (α + 1))) *
      iI ^ 2 * jI ^ 2 * kI ^ 2) * hL3

private lemma sum_sumEqTriples_lin {M m : ℕ} (c₁ c₂ c₃ : ZMod M) :
    ∑ u ∈ sumEqTriples m, ((u.1 : ZMod M) * c₁ + (u.2.1 : ZMod M) * c₂ + (u.2.2 : ZMod M) * c₃) =
      ((∑ u ∈ sumEqTriples m, u.1 : ℕ) : ZMod M) * (c₁ + c₂ + c₃) := by
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum,
    sum_snd_sumEqTriples, sum_thd_sumEqTriples]
  ring

private lemma three_dvd_sum_inv_of_sum_eq {α L t₁ t₂ t₃ : ℕ}
    (hpL : 3 ^ α ∣ L) (hα : 1 ≤ α) (hS : t₁ + t₂ + t₃ = L)
    (c₁ : t₁.Coprime 3) (c₂ : t₂.Coprime 3) (c₃ : t₃.Coprime 3) :
    (L : ZMod (3 ^ (α + 1))) *
      ((t₁ : ZMod (3 ^ (α + 1)))⁻¹ ^ 2 * (t₂ : ZMod (3 ^ (α + 1)))⁻¹ *
          (t₃ : ZMod (3 ^ (α + 1)))⁻¹ +
        (t₁ : ZMod (3 ^ (α + 1)))⁻¹ * (t₂ : ZMod (3 ^ (α + 1)))⁻¹ ^ 2 *
          (t₃ : ZMod (3 ^ (α + 1)))⁻¹ +
        (t₁ : ZMod (3 ^ (α + 1)))⁻¹ * (t₂ : ZMod (3 ^ (α + 1)))⁻¹ *
          (t₃ : ZMod (3 ^ (α + 1)))⁻¹ ^ 2) = 0 := by
  have u₁ := isUnit_zmod_of_coprime (c₁.pow_right (α + 1))
  have u₂ := isUnit_zmod_of_coprime (c₂.pow_right (α + 1))
  have u₃ := isUnit_zmod_of_coprime (c₃.pow_right (α + 1))
  have h3L : 3 ∣ L := (pow_one 3 ▸ Nat.pow_dvd_pow 3 hα).trans hpL
  have h3S : 3 ∣ t₁ + t₂ + t₃ := hS ▸ h3L
  have h31 : 3 ∣ t₂ * t₃ + t₁ * t₃ + t₁ * t₂ := by
    have hm1 : t₁ % 3 = 1 ∨ t₁ % 3 = 2 := by
      have : ¬ 3 ∣ t₁ := (Nat.prime_three.coprime_iff_not_dvd.mp c₁.symm)
      omega
    have hm2 : t₂ % 3 = 1 ∨ t₂ % 3 = 2 := by
      have : ¬ 3 ∣ t₂ := (Nat.prime_three.coprime_iff_not_dvd.mp c₂.symm)
      omega
    have hm3 : t₃ % 3 = 1 ∨ t₃ % 3 = 2 := by
      have : ¬ 3 ∣ t₃ := (Nat.prime_three.coprime_iff_not_dvd.mp c₃.symm)
      omega
    have hModS : (t₁ + t₂ + t₃) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3S
    rw [Nat.add_mod (t₁ + t₂) t₃ 3, Nat.add_mod t₁ t₂ 3] at hModS
    have hModEq : (t₂ * t₃ + t₁ * t₃ + t₁ * t₂) % 3 = 0 := by
      rw [Nat.add_mod (t₂ * t₃ + t₁ * t₃) (t₁ * t₂) 3, Nat.add_mod (t₂ * t₃) (t₁ * t₃) 3,
        Nat.mul_mod t₂ t₃ 3, Nat.mul_mod t₁ t₃ 3, Nat.mul_mod t₁ t₂ 3]
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> rcases hm3 with h3 | h3 <;>
        simp [h1, h2, h3] at *
    exact Nat.dvd_of_mod_eq_zero hModEq
  have hSumInv : (t₁ : ZMod (3 ^ (α + 1)))⁻¹ + (t₂ : ZMod (3 ^ (α + 1)))⁻¹ +
      (t₃ : ZMod (3 ^ (α + 1)))⁻¹ =
      ((t₂ * t₃ + t₁ * t₃ + t₁ * t₂ : ℕ) : ZMod (3 ^ (α + 1))) *
        ((t₁ : ZMod (3 ^ (α + 1)))⁻¹ * (t₂ : ZMod (3 ^ (α + 1)))⁻¹ *
          (t₃ : ZMod (3 ^ (α + 1)))⁻¹) := by
    push_cast
    calc (t₁ : ZMod (3 ^ (α + 1)))⁻¹ + (t₂ : ZMod (3 ^ (α + 1)))⁻¹ +
          (t₃ : ZMod (3 ^ (α + 1)))⁻¹
        = (t₁ : ZMod (3 ^ (α + 1)))⁻¹ *
            ((t₂ : ZMod (3 ^ (α + 1))) * (t₂ : ZMod (3 ^ (α + 1)))⁻¹) *
            ((t₃ : ZMod (3 ^ (α + 1))) * (t₃ : ZMod (3 ^ (α + 1)))⁻¹) +
          ((t₁ : ZMod (3 ^ (α + 1))) * (t₁ : ZMod (3 ^ (α + 1)))⁻¹) *
            (t₂ : ZMod (3 ^ (α + 1)))⁻¹ *
            ((t₃ : ZMod (3 ^ (α + 1))) * (t₃ : ZMod (3 ^ (α + 1)))⁻¹) +
          ((t₁ : ZMod (3 ^ (α + 1))) * (t₁ : ZMod (3 ^ (α + 1)))⁻¹) *
            ((t₂ : ZMod (3 ^ (α + 1))) * (t₂ : ZMod (3 ^ (α + 1)))⁻¹) *
            (t₃ : ZMod (3 ^ (α + 1)))⁻¹ := by
          rw [ZMod.mul_inv_of_unit _ u₁, ZMod.mul_inv_of_unit _ u₂,
            ZMod.mul_inv_of_unit _ u₃]; ring
      _ = _ := by ring
  obtain ⟨q, hq⟩ := h31
  have hFactor : (t₁ : ZMod (3 ^ (α + 1)))⁻¹ ^ 2 * (t₂ : ZMod (3 ^ (α + 1)))⁻¹ *
        (t₃ : ZMod (3 ^ (α + 1)))⁻¹ +
      (t₁ : ZMod (3 ^ (α + 1)))⁻¹ * (t₂ : ZMod (3 ^ (α + 1)))⁻¹ ^ 2 *
        (t₃ : ZMod (3 ^ (α + 1)))⁻¹ +
      (t₁ : ZMod (3 ^ (α + 1)))⁻¹ * (t₂ : ZMod (3 ^ (α + 1)))⁻¹ *
        (t₃ : ZMod (3 ^ (α + 1)))⁻¹ ^ 2 =
      ((t₁ : ZMod (3 ^ (α + 1)))⁻¹ + (t₂ : ZMod (3 ^ (α + 1)))⁻¹ +
        (t₃ : ZMod (3 ^ (α + 1)))⁻¹) *
        ((t₁ : ZMod (3 ^ (α + 1)))⁻¹ * (t₂ : ZMod (3 ^ (α + 1)))⁻¹ *
          (t₃ : ZMod (3 ^ (α + 1)))⁻¹) := by ring
  rw [hFactor, hSumInv, hq]
  have hL3Zero : (L : ZMod (3 ^ (α + 1))) * ((3 : ℕ) : ZMod (3 ^ (α + 1))) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    calc 3 ^ (α + 1) = 3 * 3 ^ α := by rw [pow_succ']
      _ ∣ 3 * L := Nat.mul_dvd_mul_left 3 hpL
      _ = L * 3 := Nat.mul_comm 3 L
  push_cast
  linear_combination ((q : ZMod (3 ^ (α + 1))) *
    ((t₁ : ZMod (3 ^ (α + 1)))⁻¹ * (t₂ : ZMod (3 ^ (α + 1)))⁻¹ *
      (t₃ : ZMod (3 ^ (α + 1)))⁻¹) ^ 2) * hL3Zero

private lemma lift_inner_term_eq {p₁ α L : ℕ} (hp : p₁.Prime) (hp3 : 3 ≤ p₁)
    (hpL : p₁ ^ α ∣ L) (hα : 1 ≤ α)
    (hLsq : (L : ZMod (p₁ ^ (α + 1))) ^ 2 = 0)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ divZTriples L p₁ 1 1 1) :
    (∑ u ∈ sumEqTriples (p₁ - 1),
        ((u.1 * L + t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
          ((u.2.1 * L + t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
          ((u.2.2 * L + t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹) +
      (∑ u ∈ sumEqTriples (p₁ - 2),
        ((u.1 * L + (L - t.1) : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
          ((u.2.1 * L + (L - t.2.1) : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
          ((u.2.2 * L + (L - t.2.2) : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹) =
      (p₁ : ZMod (p₁ ^ (α + 1))) *
        ((t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
          (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹) := by
  have hp1 : p₁ ∣ L := (pow_one p₁ ▸ Nat.pow_dvd_pow p₁ hα).trans hpL
  obtain ⟨h1, h2, h3, hS, c1, c2, c3, _⟩ := mem_divZTriples.mp ht
  have h1Lt : t.1 < L := by omega
  have h2Lt : t.2.1 < L := by omega
  have h3Lt : t.2.2 < L := by omega
  have hSubCop : ∀ {x : ℕ}, x < L → x.Coprime p₁ → (L - x).Coprime p₁ := fun {x} hxL cx ↦
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ hp.coprime_iff_not_dvd.mp cx.symm
      ((show L - (L - x) = x by omega) ▸ Nat.dvd_sub hp1 hd)).symm
  have cs1 := hSubCop h1Lt c1
  have cs2 := hSubCop h2Lt c2
  have cs3 := hSubCop h3Lt c3
  have hSum1 : (∑ u ∈ sumEqTriples (p₁ - 1),
        ((u.1 * L + t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
          ((u.2.1 * L + t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
          ((u.2.2 * L + t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹) =
      ((sumEqTriples (p₁ - 1)).card : ZMod (p₁ ^ (α + 1))) *
        ((t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
          (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹) -
      (L : ZMod (p₁ ^ (α + 1))) *
        ((∑ u ∈ sumEqTriples (p₁ - 1), u.1 : ℕ) : ZMod (p₁ ^ (α + 1))) *
        ((t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
            (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ +
          (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
            (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ +
          (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
            (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2) := by
    rw [Finset.sum_congr rfl fun u _ ↦ lift_term_shift hLsq c1 c2 c3 u.1 u.2.1 u.2.2,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hBase := sum_sumEqTriples_lin (M := p₁ ^ (α + 1)) (m := p₁ - 1)
      ((t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
        (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹)
      ((t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
        (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹)
      ((t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
        (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2)
    have hR : ∑ u ∈ sumEqTriples (p₁ - 1),
        ((u.1 : ZMod (p₁ ^ (α + 1))) * (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
            (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ +
          (u.2.1 : ZMod (p₁ ^ (α + 1))) * (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
            (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 * (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ +
          (u.2.2 : ZMod (p₁ ^ (α + 1))) * (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
            (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2) =
        ((∑ u ∈ sumEqTriples (p₁ - 1), u.1 : ℕ) : ZMod (p₁ ^ (α + 1))) *
          ((t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
              (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ +
            (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
              (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ +
            (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
              (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2) := by
      calc _ = ∑ u ∈ sumEqTriples (p₁ - 1),
            ((u.1 : ZMod (p₁ ^ (α + 1))) * ((t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
                (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹) +
              (u.2.1 : ZMod (p₁ ^ (α + 1))) * ((t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
                (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 * (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹) +
              (u.2.2 : ZMod (p₁ ^ (α + 1))) * ((t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
                (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := hBase
    rw [hR]; ring
  have hInvSub : ∀ {x : ℕ}, x < L → x.Coprime p₁ →
      ((L - x : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ =
        -(x : ZMod (p₁ ^ (α + 1)))⁻¹ -
          (L : ZMod (p₁ ^ (α + 1))) * (x : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 := by
    intro x hxL cx
    have hEq : ((L - x : ℕ) : ZMod (p₁ ^ (α + 1))) =
        -((x : ZMod (p₁ ^ (α + 1))) + -(L : ZMod (p₁ ^ (α + 1)))) := by
      rw [Nat.cast_sub hxL.le]; ring
    have ux := isUnit_zmod_of_coprime (cx.pow_right (α + 1))
    have us := isUnit_zmod_of_coprime ((hSubCop hxL cx).pow_right (α + 1))
    have uNeg : IsUnit ((x : ZMod (p₁ ^ (α + 1))) + -(L : ZMod (p₁ ^ (α + 1)))) := by
      rw [show (x : ZMod (p₁ ^ (α + 1))) + -(L : ZMod (p₁ ^ (α + 1))) =
        -((L - x : ℕ) : ZMod (p₁ ^ (α + 1))) by rw [Nat.cast_sub hxL.le]; ring]
      exact us.neg
    have hInvNeg : (-((x : ZMod (p₁ ^ (α + 1))) + -(L : ZMod (p₁ ^ (α + 1)))))⁻¹ =
        -(((x : ZMod (p₁ ^ (α + 1))) + -(L : ZMod (p₁ ^ (α + 1))))⁻¹) :=
      ZMod.inv_eq_of_mul_eq_one (p₁ ^ (α + 1)) _ _
        (by linear_combination ZMod.mul_inv_of_unit _ uNeg)
    rw [hEq, hInvNeg, inv_add_mul_sq_zero ux (by rw [neg_sq, hLsq])]
    ring
  have hL3 : (L : ZMod (p₁ ^ (α + 1))) ^ 3 = 0 := by
    calc (L : ZMod (p₁ ^ (α + 1))) ^ 3
        = (L : ZMod (p₁ ^ (α + 1))) ^ 2 * (L : ZMod (p₁ ^ (α + 1))) := by ring
      _ = 0 := by rw [hLsq, zero_mul]
  have hSubProd : ((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
        ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
        ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ =
      -((t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
          (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹) -
      (L : ZMod (p₁ ^ (α + 1))) *
        ((t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
            (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ +
          (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
            (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ +
          (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
            (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2) := by
    rw [hInvSub h1Lt c1, hInvSub h2Lt c2, hInvSub h3Lt c3]
    linear_combination (-(t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
        (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 * (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ -
      (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
        (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 -
      (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
        (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2) * hLsq -
      ((t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
        (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2) * hL3
  have hLinL : (L : ZMod (p₁ ^ (α + 1))) *
      (((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 * ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
          ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ +
        ((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ * ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
          ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ +
        ((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ * ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
          ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2) =
      (L : ZMod (p₁ ^ (α + 1))) *
      ((t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
          (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ +
        (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
          (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ +
        (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
          (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2) := by
    have hSubSq : ∀ {x : ℕ}, x < L → x.Coprime p₁ →
        (L : ZMod (p₁ ^ (α + 1))) * ((L - x : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 =
          (L : ZMod (p₁ ^ (α + 1))) * (x : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 := by
      intro x hxL cx; rw [hInvSub hxL cx]
      linear_combination (2 * (x : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 3 +
        (L : ZMod (p₁ ^ (α + 1))) * (x : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 4) * hLsq
    have hRem : ∀ {a b : ℕ}, a < L → a.Coprime p₁ → b < L → b.Coprime p₁ →
        (L : ZMod (p₁ ^ (α + 1))) *
          (((L - a : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ * ((L - b : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹) =
          (L : ZMod (p₁ ^ (α + 1))) *
            ((a : ZMod (p₁ ^ (α + 1)))⁻¹ * (b : ZMod (p₁ ^ (α + 1)))⁻¹) := by
      intro a b haL ca hbL cb; rw [hInvSub haL ca, hInvSub hbL cb]
      linear_combination ((a : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 * (b : ZMod (p₁ ^ (α + 1)))⁻¹ +
        (a : ZMod (p₁ ^ (α + 1)))⁻¹ * (b : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 +
        (L : ZMod (p₁ ^ (α + 1))) * (a : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
          (b : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2) * hLsq
    have hTri1 : (L : ZMod (p₁ ^ (α + 1))) * ((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
        ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
        ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ =
        (L : ZMod (p₁ ^ (α + 1))) * (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
          (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ := by
      calc _ = ((L : ZMod (p₁ ^ (α + 1))) * ((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2) *
            ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
            ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ := by ring
        _ = (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
            ((L : ZMod (p₁ ^ (α + 1))) * (((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
              ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹)) := by rw [hSubSq h1Lt c1]; ring
        _ = _ := by rw [hRem h2Lt c2 h3Lt c3]; ring
    have hTri2 : (L : ZMod (p₁ ^ (α + 1))) * ((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
        ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
        ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ =
        (L : ZMod (p₁ ^ (α + 1))) * (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
          (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 * (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ := by
      calc _ = ((L : ZMod (p₁ ^ (α + 1))) * ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2) *
            ((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
            ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ := by ring
        _ = (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
            ((L : ZMod (p₁ ^ (α + 1))) * (((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
              ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹)) := by rw [hSubSq h2Lt c2]; ring
        _ = _ := by rw [hRem h1Lt c1 h3Lt c3]; ring
    have hTri3 : (L : ZMod (p₁ ^ (α + 1))) * ((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
        ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
        ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 =
        (L : ZMod (p₁ ^ (α + 1))) * (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
          (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 := by
      calc _ = ((L : ZMod (p₁ ^ (α + 1))) * ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2) *
            ((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
            ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ := by ring
        _ = (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
            ((L : ZMod (p₁ ^ (α + 1))) * (((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
              ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹)) := by rw [hSubSq h3Lt c3]; ring
        _ = _ := by rw [hRem h1Lt c1 h2Lt c2]; ring
    calc _ = (L : ZMod (p₁ ^ (α + 1))) * ((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
            ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
            ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ +
          (L : ZMod (p₁ ^ (α + 1))) * ((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
            ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
            ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ +
          (L : ZMod (p₁ ^ (α + 1))) * ((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
            ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
            ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 := by ring
      _ = _ := by rw [hTri1, hTri2, hTri3]; ring
  have hSum2 : (∑ u ∈ sumEqTriples (p₁ - 2),
        ((u.1 * L + (L - t.1) : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
          ((u.2.1 * L + (L - t.2.1) : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
          ((u.2.2 * L + (L - t.2.2) : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹) =
      -((sumEqTriples (p₁ - 2)).card : ZMod (p₁ ^ (α + 1))) *
        ((t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
          (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹) -
      (L : ZMod (p₁ ^ (α + 1))) * ((sumEqTriples (p₁ - 2)).card : ZMod (p₁ ^ (α + 1))) *
        ((t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
            (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ +
          (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
            (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ +
          (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
            (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2) -
      (L : ZMod (p₁ ^ (α + 1))) *
        ((∑ u ∈ sumEqTriples (p₁ - 2), u.1 : ℕ) : ZMod (p₁ ^ (α + 1))) *
        ((t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
            (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ +
          (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
            (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ +
          (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
            (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2) := by
    rw [Finset.sum_congr rfl fun u _ ↦ lift_term_shift hLsq cs1 cs2 cs3 u.1 u.2.1 u.2.2,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hSubProd, ← Finset.mul_sum]
    have hBase := sum_sumEqTriples_lin (M := p₁ ^ (α + 1)) (m := p₁ - 2)
      (((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
        ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
        ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹)
      (((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
        ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
        ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹)
      (((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
        ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
        ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2)
    have hR : ∑ u ∈ sumEqTriples (p₁ - 2),
        ((u.1 : ZMod (p₁ ^ (α + 1))) * ((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
            ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
            ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ +
          (u.2.1 : ZMod (p₁ ^ (α + 1))) * ((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
            ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
            ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ +
          (u.2.2 : ZMod (p₁ ^ (α + 1))) * ((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
            ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
            ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2) =
        ((∑ u ∈ sumEqTriples (p₁ - 2), u.1 : ℕ) : ZMod (p₁ ^ (α + 1))) *
          (((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
              ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
              ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ +
            ((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
              ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
              ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ +
            ((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
              ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
              ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2) := by
      calc _ = ∑ u ∈ sumEqTriples (p₁ - 2),
            ((u.1 : ZMod (p₁ ^ (α + 1))) * (((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
                ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
                ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹) +
              (u.2.1 : ZMod (p₁ ^ (α + 1))) * (((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
                ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
                ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹) +
              (u.2.2 : ZMod (p₁ ^ (α + 1))) * (((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
                ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
                ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := hBase
    rw [hR]
    calc _ = ((sumEqTriples (p₁ - 2)).card : ZMod (p₁ ^ (α + 1))) *
          (-((t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
              (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹) -
            (L : ZMod (p₁ ^ (α + 1))) * ((t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
              (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ +
              (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
                (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ +
              (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
                (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2)) -
          ((∑ u ∈ sumEqTriples (p₁ - 2), u.1 : ℕ) : ZMod (p₁ ^ (α + 1))) *
            ((L : ZMod (p₁ ^ (α + 1))) *
              (((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
                  ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
                  ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ +
                ((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
                  ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
                  ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ +
                ((L - t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
                  ((L - t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
                  ((L - t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2)) := by ring
      _ = _ := by rw [hLinL]; ring
  have hConstZ : ((sumEqTriples (p₁ - 1)).card : ZMod (p₁ ^ (α + 1))) -
      ((sumEqTriples (p₁ - 2)).card : ZMod (p₁ ^ (α + 1))) = (p₁ : ZMod (p₁ ^ (α + 1))) := by
    rw [← Nat.cast_sub (sumEqTriples_card_le hp3), sumEqTriples_card_diff hp3]
  have hErrZero : (L : ZMod (p₁ ^ (α + 1))) *
      (((sumEqTriples (p₁ - 2)).card : ZMod (p₁ ^ (α + 1))) +
        ((∑ u ∈ sumEqTriples (p₁ - 1), u.1 : ℕ) : ZMod (p₁ ^ (α + 1))) +
        ((∑ u ∈ sumEqTriples (p₁ - 2), u.1 : ℕ) : ZMod (p₁ ^ (α + 1)))) *
      ((t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
          (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ +
        (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2 *
          (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ +
        (t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
          (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹ ^ 2) = 0 := by
    rcases eq_or_lt_of_le hp3 with rfl | hp3Lt
    · have hVan := three_dvd_sum_inv_of_sum_eq hpL hα hS c1 c2 c3
      calc _ = (((sumEqTriples (3 - 2)).card : ZMod (3 ^ (α + 1))) +
              ((∑ u ∈ sumEqTriples (3 - 1), u.1 : ℕ) : ZMod (3 ^ (α + 1))) +
              ((∑ u ∈ sumEqTriples (3 - 2), u.1 : ℕ) : ZMod (3 ^ (α + 1)))) *
            ((L : ZMod (3 ^ (α + 1))) *
              ((t.1 : ZMod (3 ^ (α + 1)))⁻¹ ^ 2 * (t.2.1 : ZMod (3 ^ (α + 1)))⁻¹ *
                  (t.2.2 : ZMod (3 ^ (α + 1)))⁻¹ +
                (t.1 : ZMod (3 ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (3 ^ (α + 1)))⁻¹ ^ 2 *
                  (t.2.2 : ZMod (3 ^ (α + 1)))⁻¹ +
                (t.1 : ZMod (3 ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (3 ^ (α + 1)))⁻¹ *
                  (t.2.2 : ZMod (3 ^ (α + 1)))⁻¹ ^ 2)) := by ring
        _ = 0 := by rw [hVan, mul_zero]
    · have hp5 : 5 ≤ p₁ := by
        have : p₁ ≠ 4 := fun h4 ↦ by subst h4; exact (by decide : ¬ Nat.Prime 4) hp
        omega
      obtain ⟨q, hq⟩ := dvd_sumEqTriples_coeff_L hp hp5
      have hLZero : (L : ZMod (p₁ ^ (α + 1))) *
          (((sumEqTriples (p₁ - 2)).card : ZMod (p₁ ^ (α + 1))) +
            ((∑ u ∈ sumEqTriples (p₁ - 1), u.1 : ℕ) : ZMod (p₁ ^ (α + 1))) +
            ((∑ u ∈ sumEqTriples (p₁ - 2), u.1 : ℕ) : ZMod (p₁ ^ (α + 1)))) = 0 := by
        rw [← Nat.cast_add, ← Nat.cast_add, hq, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        have hDvd : p₁ ^ (α + 1) ∣ L * p₁ := by
          calc p₁ ^ (α + 1) = p₁ * p₁ ^ α := by rw [pow_succ']
            _ ∣ p₁ * L := Nat.mul_dvd_mul_left p₁ hpL
            _ = L * p₁ := Nat.mul_comm p₁ L
        exact hDvd.trans (by rw [← mul_assoc]; exact dvd_mul_right (L * p₁) q)
      rw [hLZero, zero_mul]
  rw [hSum1, hSum2]
  linear_combination
    ((t.1 : ZMod (p₁ ^ (α + 1)))⁻¹ * (t.2.1 : ZMod (p₁ ^ (α + 1)))⁻¹ *
      (t.2.2 : ZMod (p₁ ^ (α + 1)))⁻¹) * hConstZ - hErrZero

/-- **Prime-power lifting for `divZSum`**: for any odd prime $p_1 \ge 3$, $\alpha \ge 1$, and
$L \in \mathbb{N}$ divisible by $p_1^\alpha, d_1, d_2, d_3$,
$\mathrm{divZSum}(p_1 L, p_1, d_1, d_2, d_3) \equiv
  p_1 \cdot \mathrm{divZSum}(L, p_1, d_1, d_2, d_3)$
modulo $p_1^{\alpha + 1}$. -/
theorem divZSum_prime_pow_lift {p₁ α L d₁ d₂ d₃ : ℕ} (hp : p₁.Prime) (hodd : Odd p₁)
    (hα : 1 ≤ α) (hpL : p₁ ^ α ∣ L) (hd₁ : d₁ ∣ L) (hd₂ : d₂ ∣ L) (hd₃ : d₃ ∣ L) :
    Rat.QModEq (p₁ ^ (α + 1)) (divZSum (p₁ * L) p₁ d₁ d₂ d₃)
      ((p₁ : ℚ) * divZSum L p₁ d₁ d₂ d₃) := by
  have hp3 : 3 ≤ p₁ := three_le_of_prime_of_odd hp hodd
  have hp1 : p₁ ∣ L := (pow_one p₁ ▸ Nat.pow_dvd_pow p₁ hα).trans hpL
  have hIntL := isModIntegral_divZSum (p₁ * L) p₁ d₁ d₂ d₃ (α + 1)
  have hIntR : Rat.IsModIntegral (p₁ ^ (α + 1)) ((p₁ : ℚ) * divZSum L p₁ d₁ d₂ d₃) :=
    (Rat.isModIntegral_natCast _ p₁).mul (isModIntegral_divZSum L p₁ d₁ d₂ d₃ (α + 1))
  rw [Rat.qModEq_iff_zmodOf_eq hIntL hIntR, zmodOf_divZSum,
    zmodOf_mul (Rat.isModIntegral_natCast _ p₁) (isModIntegral_divZSum L p₁ d₁ d₂ d₃ (α + 1)),
    Rat.zmodOf_natCast, zmodOf_divZSum]
  have hLsq : (L : ZMod (p₁ ^ (α + 1))) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    refine (Nat.pow_dvd_pow p₁ (by omega : α + 1 ≤ α * 2)).trans ?_
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hpL 2
  have hDivModCop : ∀ x : ℕ, x.Coprime p₁ → (x % L).Coprime p₁ ∧ 0 < x % L := fun x hx ↦ by
    have hndvd : ¬ p₁ ∣ x % L := fun hd ↦ by
      apply hp.coprime_iff_not_dvd.mp hx.symm
      exact Nat.mod_add_div x L ▸ dvd_add hd (dvd_mul_of_dvd_left hp1 _)
    exact ⟨(hp.coprime_iff_not_dvd.mpr hndvd).symm,
      Nat.pos_of_ne_zero fun h0 ↦ hndvd (h0 ▸ dvd_zero p₁)⟩
  have hPartition :
      divZTriples (p₁ * L) p₁ d₁ d₂ d₃ =
        ((sumEqTriples (p₁ - 1) ×ˢ divZTriples L p₁ d₁ d₂ d₃).image
          (fun x ↦ (x.1.1 * L + x.2.1, x.1.2.1 * L + x.2.2.1, x.1.2.2 * L + x.2.2.2))) ∪
        ((sumEqTriples (p₁ - 2) ×ˢ divZTriples2 L p₁ d₁ d₂ d₃).image
          (fun x ↦ (x.1.1 * L + x.2.1, x.1.2.1 * L + x.2.2.1, x.1.2.2 * L + x.2.2.2))) := by
    ext ⟨i, j, k⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, mem_sumEqTriples,
      mem_divZTriples, mem_divZTriples2, Prod.ext_iff]
    constructor
    · rintro ⟨hi0, hj0, hk0, hSum, ci, cj, ck, di, dj, dk⟩
      have hLPos : 0 < L := by
        rcases eq_or_ne L 0 with rfl | hne; · simp at hSum; omega
        exact Nat.pos_of_ne_zero hne
      obtain ⟨ci0, hi0Pos⟩ := hDivModCop i ci
      obtain ⟨cj0, hj0Pos⟩ := hDivModCop j cj
      obtain ⟨ck0, hk0Pos⟩ := hDivModCop k ck
      have hi0Lt : i % L < L := Nat.mod_lt _ hLPos
      have hj0Lt : j % L < L := Nat.mod_lt _ hLPos
      have hk0Lt : k % L < L := Nat.mod_lt _ hLPos
      have hModDvd : L ∣ i % L + j % L + k % L := by
        have hEq : (i / L + j / L + k / L) * L + (i % L + j % L + k % L) = p₁ * L := by
          have h1 := Nat.div_add_mod i L
          have h2 := Nat.div_add_mod j L
          have h3 := Nat.div_add_mod k L
          linarith
        refine (Nat.dvd_add_right (dvd_mul_left L (i / L + j / L + k / L))).mp ?_
        rw [hEq]; exact dvd_mul_left L p₁
      obtain ⟨m, hm⟩ := hModDvd
      have hmCases : m = 1 ∨ m = 2 := by
        have h1 : 0 < L * m := by rw [← hm]; omega
        have h2 : L * m < L * 3 := by rw [← hm]; omega
        have hm1 : 0 < m := Nat.pos_of_mul_pos_left h1
        have hm3 : m < 3 := Nat.lt_of_mul_lt_mul_left h2
        omega
      have hdvdMod : ∀ {d x : ℕ}, d ∣ x → d ∣ L → d ∣ x % L := fun {d x} dx dL ↦
        (Nat.dvd_add_right (dvd_mul_of_dvd_left dL (x / L))).mp
          (by rw [add_comm, Nat.mod_add_div]; exact dx)
      have hdi0 : d₁ ∣ i % L := hdvdMod di hd₁
      have hdj0 : d₂ ∣ j % L := hdvdMod dj hd₂
      have hdk0 : d₃ ∣ k % L := hdvdMod dk hd₃
      have hDivSum : (i / L + j / L + k / L) + m = p₁ := by
        have h1 := Nat.div_add_mod i L
        have h2 := Nat.div_add_mod j L
        have h3 := Nat.div_add_mod k L
        have hEq : (i / L + j / L + k / L + m) * L = p₁ * L := by
          calc (i / L + j / L + k / L + m) * L
              = L * (i / L) + L * (j / L) + L * (k / L) + L * m := by ring
            _ = (L * (i / L) + i % L) + (L * (j / L) + j % L) + (L * (k / L) + k % L) := by
                rw [← hm]; ring
            _ = i + j + k := by rw [h1, h2, h3]
            _ = p₁ * L := hSum
        exact Nat.eq_of_mul_eq_mul_right hLPos hEq
      have hiEq : i / L * L + i % L = i := by rw [mul_comm, Nat.div_add_mod]
      have hjEq : j / L * L + j % L = j := by rw [mul_comm, Nat.div_add_mod]
      have hkEq : k / L * L + k % L = k := by rw [mul_comm, Nat.div_add_mod]
      rcases hmCases with rfl | rfl
      · left
        refine ⟨((i / L, j / L, k / L), (i % L, j % L, k % L)),
          ⟨show i / L + j / L + k / L = p₁ - 1 by omega,
            hi0Pos, hj0Pos, hk0Pos, show i % L + j % L + k % L = L by linarith,
            ci0, cj0, ck0, hdi0, hdj0, hdk0⟩,
          hiEq, hjEq, hkEq⟩
      · right
        refine ⟨((i / L, j / L, k / L), (i % L, j % L, k % L)),
          ⟨show i / L + j / L + k / L = p₁ - 2 by omega,
            hi0Pos, hi0Lt, ci0, hj0Pos, hj0Lt, cj0, hk0Pos, hk0Lt, ck0,
            show i % L + j % L + k % L = 2 * L by linarith,
            hdi0, hdj0, hdk0⟩,
          hiEq, hjEq, hkEq⟩
    · rintro (⟨⟨⟨a, b, c⟩, ⟨i₀, j₀, k₀⟩⟩, ⟨habc, hi0, hj0, hk0, hs0, ci0, cj0, ck0, di0, dj0, dk0⟩,
          rfl, rfl, rfl⟩ |
        ⟨⟨⟨a, b, c⟩, ⟨i₀, j₀, k₀⟩⟩,
          ⟨habc, hi0, hiLt, ci0, hj0, hjLt, cj0, hk0, hkLt, ck0, hs0, di0, dj0, dk0⟩,
          rfl, rfl, rfl⟩)
      · refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_,
          dvd_add (dvd_mul_of_dvd_right hd₁ a) di0, dvd_add (dvd_mul_of_dvd_right hd₂ b) dj0,
          dvd_add (dvd_mul_of_dvd_right hd₃ c) dk0⟩
        · calc a * L + i₀ + (b * L + j₀) + (c * L + k₀)
              = (a + b + c) * L + (i₀ + j₀ + k₀) := by ring
            _ = (p₁ - 1) * L + L := by rw [habc, hs0]
            _ = p₁ * L := by rw [← Nat.succ_mul]; congr 1; omega
        · exact (hp.coprime_iff_not_dvd.mpr fun hd ↦ hp.coprime_iff_not_dvd.mp ci0.symm
            ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hp1 a)).mpr hd)).symm
        · exact (hp.coprime_iff_not_dvd.mpr fun hd ↦ hp.coprime_iff_not_dvd.mp cj0.symm
            ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hp1 b)).mpr hd)).symm
        · exact (hp.coprime_iff_not_dvd.mpr fun hd ↦ hp.coprime_iff_not_dvd.mp ck0.symm
            ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hp1 c)).mpr hd)).symm
      · refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_,
          dvd_add (dvd_mul_of_dvd_right hd₁ a) di0, dvd_add (dvd_mul_of_dvd_right hd₂ b) dj0,
          dvd_add (dvd_mul_of_dvd_right hd₃ c) dk0⟩
        · calc a * L + i₀ + (b * L + j₀) + (c * L + k₀)
              = (a + b + c) * L + (i₀ + j₀ + k₀) := by ring
            _ = (p₁ - 2) * L + 2 * L := by rw [habc, hs0]
            _ = p₁ * L := by rw [← add_mul, show p₁ - 2 + 2 = p₁ by omega]
        · exact (hp.coprime_iff_not_dvd.mpr fun hd ↦ hp.coprime_iff_not_dvd.mp ci0.symm
            ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hp1 a)).mpr hd)).symm
        · exact (hp.coprime_iff_not_dvd.mpr fun hd ↦ hp.coprime_iff_not_dvd.mp cj0.symm
            ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hp1 b)).mpr hd)).symm
        · exact (hp.coprime_iff_not_dvd.mpr fun hd ↦ hp.coprime_iff_not_dvd.mp ck0.symm
            ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hp1 c)).mpr hd)).symm
  have hDisj : Disjoint
      ((sumEqTriples (p₁ - 1) ×ˢ divZTriples L p₁ d₁ d₂ d₃).image
        (fun x ↦ (x.1.1 * L + x.2.1, x.1.2.1 * L + x.2.2.1, x.1.2.2 * L + x.2.2.2)))
      ((sumEqTriples (p₁ - 2) ×ˢ divZTriples2 L p₁ d₁ d₂ d₃).image
        (fun x ↦ (x.1.1 * L + x.2.1, x.1.2.1 * L + x.2.2.1, x.1.2.2 * L + x.2.2.2))) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j, k⟩ h₁ h₂
    obtain ⟨⟨a₁, t₁⟩, ht₁, hEq₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨⟨a₂, t₂⟩, ht₂, hEq₂⟩ := Finset.mem_image.mp h₂
    rw [Finset.mem_product] at ht₁ ht₂
    dsimp only at ht₁ ht₂
    obtain ⟨hi1, hj1, hk1, hS1, _⟩ := mem_divZTriples.mp ht₁.2
    obtain ⟨_, hi2Lt, _, _, hj2Lt, _, _, hk2Lt, _, hS2, _⟩ := mem_divZTriples2.mp ht₂.2
    obtain ⟨ei1, hjk1⟩ := Prod.ext_iff.mp hEq₁
    obtain ⟨ej1, ek1⟩ := Prod.ext_iff.mp hjk1
    obtain ⟨ei2, hjk2⟩ := Prod.ext_iff.mp hEq₂
    obtain ⟨ej2, ek2⟩ := Prod.ext_iff.mp hjk2
    dsimp only at ei1 ej1 ek1 ei2 ej2 ek2
    have hMod1 : i % L + j % L + k % L = L := by
      have h1Lt : t₁.1 < L := by omega
      have h2Lt : t₁.2.1 < L := by omega
      have h3Lt : t₁.2.2 < L := by omega
      rw [← ei1, ← ej1, ← ek1, add_comm (a₁.1 * L), add_comm (a₁.2.1 * L), add_comm (a₁.2.2 * L),
        Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt h1Lt, Nat.mod_eq_of_lt h2Lt, Nat.mod_eq_of_lt h3Lt, hS1]
    have hMod2 : i % L + j % L + k % L = 2 * L := by
      rw [← ei2, ← ej2, ← ek2, add_comm (a₂.1 * L), add_comm (a₂.2.1 * L), add_comm (a₂.2.2 * L),
        Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hi2Lt, Nat.mod_eq_of_lt hj2Lt, Nat.mod_eq_of_lt hk2Lt, hS2]
    omega
  have hInj1 : Set.InjOn
      (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) ↦
        (x.1.1 * L + x.2.1, x.1.2.1 * L + x.2.2.1, x.1.2.2 * L + x.2.2.2))
      (sumEqTriples (p₁ - 1) ×ˢ divZTriples L p₁ d₁ d₂ d₃ :
        Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) := by
    intro x hx y hy hxy
    obtain ⟨_, hx2⟩ := Finset.mem_product.mp hx
    obtain ⟨_, hy2⟩ := Finset.mem_product.mp hy
    obtain ⟨hx1, hx2', hx3, hxS, _⟩ := mem_divZTriples.mp hx2
    obtain ⟨hy1, hy2', hy3, hyS, _⟩ := mem_divZTriples.mp hy2
    obtain ⟨e1, e23⟩ := Prod.ext_iff.mp hxy
    obtain ⟨e2, e3⟩ := Prod.ext_iff.mp e23
    dsimp only at e1 e2 e3
    have hLPos : 0 < L := by omega
    have hR1 : x.2.1 = y.2.1 := by
      have hm1 := congrArg (· % L) e1
      simpa [add_comm (x.1.1 * L), add_comm (y.1.1 * L), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega : x.2.1 < L),
        Nat.mod_eq_of_lt (by omega : y.2.1 < L)] using hm1
    have hR2 : x.2.2.1 = y.2.2.1 := by
      have hm2 := congrArg (· % L) e2
      simpa [add_comm (x.1.2.1 * L), add_comm (y.1.2.1 * L), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega : x.2.2.1 < L),
        Nat.mod_eq_of_lt (by omega : y.2.2.1 < L)] using hm2
    have hR3 : x.2.2.2 = y.2.2.2 := by
      have hm3 := congrArg (· % L) e3
      simpa [add_comm (x.1.2.2 * L), add_comm (y.1.2.2 * L), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega : x.2.2.2 < L),
        Nat.mod_eq_of_lt (by omega : y.2.2.2 < L)] using hm3
    have hQ1 : x.1.1 = y.1.1 := Nat.eq_of_mul_eq_mul_right hLPos (by omega)
    have hQ2 : x.1.2.1 = y.1.2.1 := Nat.eq_of_mul_eq_mul_right hLPos (by omega)
    have hQ3 : x.1.2.2 = y.1.2.2 := Nat.eq_of_mul_eq_mul_right hLPos (by omega)
    exact Prod.ext (Prod.ext hQ1 (Prod.ext hQ2 hQ3)) (Prod.ext hR1 (Prod.ext hR2 hR3))
  have hInj2 : Set.InjOn
      (fun x : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) ↦
        (x.1.1 * L + x.2.1, x.1.2.1 * L + x.2.2.1, x.1.2.2 * L + x.2.2.2))
      (sumEqTriples (p₁ - 2) ×ˢ divZTriples2 L p₁ d₁ d₂ d₃ :
        Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) := by
    intro x hx y hy hxy
    obtain ⟨_, hx2⟩ := Finset.mem_product.mp hx
    obtain ⟨_, hy2⟩ := Finset.mem_product.mp hy
    obtain ⟨_, hx1Lt, _, _, hx2Lt, _, _, hx3Lt, _, hxS, _⟩ := mem_divZTriples2.mp hx2
    obtain ⟨_, hy1Lt, _, _, hy2Lt, _, _, hy3Lt, _, hyS, _⟩ := mem_divZTriples2.mp hy2
    obtain ⟨e1, e23⟩ := Prod.ext_iff.mp hxy
    obtain ⟨e2, e3⟩ := Prod.ext_iff.mp e23
    dsimp only at e1 e2 e3
    have hLPos : 0 < L := by omega
    have hR1 : x.2.1 = y.2.1 := by
      have hm1 := congrArg (· % L) e1
      simpa [add_comm (x.1.1 * L), add_comm (y.1.1 * L), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hx1Lt, Nat.mod_eq_of_lt hy1Lt] using hm1
    have hR2 : x.2.2.1 = y.2.2.1 := by
      have hm2 := congrArg (· % L) e2
      simpa [add_comm (x.1.2.1 * L), add_comm (y.1.2.1 * L), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hx2Lt, Nat.mod_eq_of_lt hy2Lt] using hm2
    have hR3 : x.2.2.2 = y.2.2.2 := by
      have hm3 := congrArg (· % L) e3
      simpa [add_comm (x.1.2.2 * L), add_comm (y.1.2.2 * L), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hx3Lt, Nat.mod_eq_of_lt hy3Lt] using hm3
    have hQ1 : x.1.1 = y.1.1 := Nat.eq_of_mul_eq_mul_right hLPos (by omega)
    have hQ2 : x.1.2.1 = y.1.2.1 := Nat.eq_of_mul_eq_mul_right hLPos (by omega)
    have hQ3 : x.1.2.2 = y.1.2.2 := Nat.eq_of_mul_eq_mul_right hLPos (by omega)
    exact Prod.ext (Prod.ext hQ1 (Prod.ext hQ2 hQ3)) (Prod.ext hR1 (Prod.ext hR2 hR3))
  rw [hPartition, Finset.sum_union hDisj, Finset.sum_image hInj1,
    Finset.sum_image hInj2, Finset.sum_product, Finset.sum_product]
  have hRefl : (∑ x ∈ sumEqTriples (p₁ - 2), ∑ t ∈ divZTriples2 L p₁ d₁ d₂ d₃,
        ((x.1 * L + t.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
          ((x.2.1 * L + t.2.1 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
          ((x.2.2 * L + t.2.2 : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹) =
      ∑ x ∈ sumEqTriples (p₁ - 2), ∑ t ∈ divZTriples L p₁ d₁ d₂ d₃,
        ((x.1 * L + (L - t.1) : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
          ((x.2.1 * L + (L - t.2.1) : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ *
          ((x.2.2 * L + (L - t.2.2) : ℕ) : ZMod (p₁ ^ (α + 1)))⁻¹ := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    refine Finset.sum_bij' (fun t _ ↦ (L - t.1, L - t.2.1, L - t.2.2))
      (fun t _ ↦ (L - t.1, L - t.2.1, L - t.2.2))
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · obtain ⟨h1, h1L, c1, h2, h2L, c2, h3, h3L, c3, hS, d1', d2', d3'⟩ := mem_divZTriples2.mp ht
      have hSubCop : ∀ {x : ℕ}, x < L → x.Coprime p₁ → (L - x).Coprime p₁ := fun {x} hxL cx ↦
        (hp.coprime_iff_not_dvd.mpr fun hd ↦ hp.coprime_iff_not_dvd.mp cx.symm
          ((show L - (L - x) = x by omega) ▸ Nat.dvd_sub hp1 hd)).symm
      rw [mem_divZTriples]; dsimp only
      exact ⟨by omega, by omega, by omega, by omega,
        hSubCop h1L c1, hSubCop h2L c2, hSubCop h3L c3,
        Nat.dvd_sub hd₁ d1', Nat.dvd_sub hd₂ d2', Nat.dvd_sub hd₃ d3'⟩
    · obtain ⟨h1, h2, h3, hS, c1, c2, c3, d1', d2', d3'⟩ := mem_divZTriples.mp ht
      have hSubCop : ∀ {x : ℕ}, x < L → x.Coprime p₁ → (L - x).Coprime p₁ := fun {x} hxL cx ↦
        (hp.coprime_iff_not_dvd.mpr fun hd ↦ hp.coprime_iff_not_dvd.mp cx.symm
          ((show L - (L - x) = x by omega) ▸ Nat.dvd_sub hp1 hd)).symm
      have h1Lt : t.1 < L := by omega
      have h2Lt : t.2.1 < L := by omega
      have h3Lt : t.2.2 < L := by omega
      rw [mem_divZTriples2]; dsimp only
      exact ⟨by omega, by omega, hSubCop h1Lt c1,
        by omega, by omega, hSubCop h2Lt c2,
        by omega, by omega, hSubCop h3Lt c3, by omega,
        Nat.dvd_sub hd₁ d1', Nat.dvd_sub hd₂ d2', Nat.dvd_sub hd₃ d3'⟩
    · obtain ⟨_, h1L, _, _, h2L, _, _, h3L, _⟩ := mem_divZTriples2.mp ht
      ext <;> dsimp only <;> omega
    · obtain ⟨h1, h2, h3, hS, _⟩ := mem_divZTriples.mp ht
      ext <;> dsimp only <;> omega
    · obtain ⟨_, h1L, _, _, h2L, _, _, h3L, _⟩ := mem_divZTriples2.mp ht
      dsimp only
      rw [show L - (L - t.1) = t.1 by omega, show L - (L - t.2.1) = t.2.1 by omega,
        show L - (L - t.2.2) = t.2.2 by omega]
  dsimp only at hRefl ⊢
  rw [hRefl, Finset.sum_comm]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht1 : t ∈ divZTriples L p₁ 1 1 1 := by
    obtain ⟨h1, h2, h3, hS, c1, c2, c3, _⟩ := mem_divZTriples.mp ht
    exact mem_divZTriples.mpr ⟨h1, h2, h3, hS, c1, c2, c3, one_dvd _, one_dvd _, one_dvd _⟩
  exact lift_inner_term_eq hp hp3 hpL hα hLsq ht1

/-- Inductive prime-power lifting: if $p_1 \ge 3$ is an odd prime, $r_1 \ge 1$, and
$d_1, d_2, d_3 \mid K$, then
$$\mathrm{divZSum}(p_1^{r_1} K, p_1, d_1, d_2, d_3) \equiv
  p_1^{r_1 - 1} \mathrm{divZSum}(p_1 K, p_1, d_1, d_2, d_3) \pmod{p_1^{r_1}}.$$ -/
theorem divZSum_prime_pow_eq_mul_base {p₁ r₁ K d₁ d₂ d₃ : ℕ} (hp : p₁.Prime) (hodd : Odd p₁)
    (hr₁ : 1 ≤ r₁) (hd₁ : d₁ ∣ K) (hd₂ : d₂ ∣ K) (hd₃ : d₃ ∣ K) :
    Rat.QModEq (p₁ ^ r₁) (divZSum (p₁ ^ r₁ * K) p₁ d₁ d₂ d₃)
      ((p₁ : ℚ) ^ (r₁ - 1) * divZSum (p₁ * K) p₁ d₁ d₂ d₃) := by
  induction r₁, hr₁ using Nat.le_induction with
  | base => simp
  | succ r hrl ih =>
    have hLift := divZSum_prime_pow_lift (L := p₁ ^ r * K) hp hodd hrl
      (dvd_mul_right (p₁ ^ r) K) (dvd_mul_of_dvd_right hd₁ _)
      (dvd_mul_of_dvd_right hd₂ _) (dvd_mul_of_dvd_right hd₃ _)
    rw [show p₁ * (p₁ ^ r * K) = p₁ ^ (r + 1) * K by rw [pow_succ']; ring] at hLift
    have hDen : (divZSum (p₁ ^ r * K) p₁ d₁ d₂ d₃ -
        (p₁ : ℚ) ^ (r - 1) * divZSum (p₁ * K) p₁ d₁ d₂ d₃).den.Coprime p₁ :=
      ((((isModIntegral_divZSum (p₁ ^ r * K) p₁ d₁ d₂ d₃ r).sub
        ((Rat.isModIntegral_natCast _ p₁ |>.pow (r - 1)).mul
          (isModIntegral_divZSum (p₁ * K) p₁ d₁ d₂ d₃ r))).symm.coprime_dvd_left
        (dvd_pow_self p₁ (by omega))).symm)
    have hScaled := ih.mul_natCast_modulus hDen
    rw [show p₁ * p₁ ^ r = p₁ ^ (r + 1) by rw [pow_succ']] at hScaled
    refine hLift.trans (hScaled.trans ?_)
    have hEq : (p₁ : ℚ) * ((p₁ : ℚ) ^ (r - 1) * divZSum (p₁ * K) p₁ d₁ d₂ d₃) =
        (p₁ : ℚ) ^ (r + 1 - 1) * divZSum (p₁ * K) p₁ d₁ d₂ d₃ := by
      calc (p₁ : ℚ) * ((p₁ : ℚ) ^ (r - 1) * divZSum (p₁ * K) p₁ d₁ d₂ d₃)
          = (p₁ : ℚ) ^ ((r - 1) + 1) * divZSum (p₁ * K) p₁ d₁ d₂ d₃ := by
            rw [pow_succ']; ring
        _ = (p₁ : ℚ) ^ (r + 1 - 1) * divZSum (p₁ * K) p₁ d₁ d₂ d₃ := by
            congr 2; omega
    rw [hEq]

end Papers.arxiv_2511_23308

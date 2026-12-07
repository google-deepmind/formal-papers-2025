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

public import Papers.arxiv_2511_23308.DiophantineCount

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mod-$p_1$ and Prime-Power Evaluation of Pairwise-Coprime Weighted Triple Sums

Evaluates `divZSum (p₁ * K) p₁ d₁ d₂ d₃` modulo $p_1$ for pairwise coprime
$d_1, d_2, d_3 \ge 1$ coprime to $p_1$ with $d_1 d_2 d_3 \mid K$
(`divZSum_prime_modEq_bernoulli`) via the counting identities of `DiophantineCount`,
`coprimeFloorHarmonic_three_modEq`, and `zSum_prime_modEq_bernoulli`, and lifts the congruence
modulo $p_1^{r_1}$ (`divZSum_pow_modEq_bernoulli`) via `TripleLift`, for Jiaqi Wang and Rong Ma,
*On a kind of generalized multiharmonic sums* (`arXiv:2511.23308v2`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2511_23308.divZSum_prime_modEq_bernoulli`
* `Papers.arxiv_2511_23308.divZSum_pow_modEq_bernoulli`

## Source correspondence

* `main__3_.tex` Section 3 (lines 527–591): mod-$p_1$ and mod-$p_1^{r_1}$ evaluation of the
  multi-prime divisibility intersections $d_1 \mid i, d_2 \mid j, d_3 \mid k$ in the
  inclusion-exclusion sieve for $Z(p_1^{r_1} \cdots p_n^{r_n})$.
-/

@[expose] public section

namespace Papers.arxiv_2511_23308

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

private lemma zmod_sum_pair_sum_eq {p₁ : ℕ} (hp : p₁.Prime) {x : ZMod p₁} (hx : x ≠ 0) :
    ∑ y ∈ (Finset.Ioo 0 p₁).filter (fun y : ℕ ↦ (y : ZMod p₁) ≠ -x),
      (y : ZMod p₁)⁻¹ * (-x - (y : ZMod p₁))⁻¹ = -2 * x⁻¹ ^ 2 := by
  have : Fact p₁.Prime := ⟨hp⟩
  have hTerm : ∀ y ∈ (Finset.Ioo 0 p₁).filter (fun y : ℕ ↦ (y : ZMod p₁) ≠ -x),
      (y : ZMod p₁)⁻¹ * (-x - (y : ZMod p₁))⁻¹ =
        -x⁻¹ * ((y : ZMod p₁)⁻¹ - ((y : ZMod p₁) + x)⁻¹) := by
    intro y hy
    have hy0 : (y : ZMod p₁) ≠ 0 := fun h0 ↦ by
      have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hy).1).1
      have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hy).1).2
      have := (ZMod.natCast_eq_zero_iff y p₁).mp h0
      have := Nat.le_of_dvd (by omega) this; omega
    have hyx : (y : ZMod p₁) + x ≠ 0 := by
      intro h0; apply (Finset.mem_filter.mp hy).2
      linear_combination h0
    have hNeg : -x - (y : ZMod p₁) = -((y : ZMod p₁) + x) := by ring
    rw [hNeg, inv_neg]
    field_simp [hx, hy0, hyx]; ring
  rw [Finset.sum_congr rfl hTerm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  set S₀ : ZMod p₁ := ∑ y ∈ Finset.Ioo 0 p₁, (y : ZMod p₁)⁻¹
  have h1 : ∑ y ∈ (Finset.Ioo 0 p₁).filter (fun y : ℕ ↦ (y : ZMod p₁) ≠ -x), (y : ZMod p₁)⁻¹ =
      S₀ - (-x)⁻¹ := by
    have hxMem : (-x).val ∈ Finset.Ioo 0 p₁ := Finset.mem_Ioo.mpr
      ⟨ZMod.val_pos.mpr (neg_ne_zero.mpr hx), ZMod.val_lt _⟩
    have hFilter : (Finset.Ioo 0 p₁).filter (fun y : ℕ ↦ (y : ZMod p₁) ≠ -x) =
        (Finset.Ioo 0 p₁).erase (-x).val := by
      ext y; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Ioo]
      constructor
      · rintro ⟨⟨hy0, hyp⟩, hne⟩
        refine ⟨fun hEq ↦ hne ?_, hy0, hyp⟩
        rw [hEq, ZMod.natCast_zmod_val]
      · rintro ⟨hne, hy0, hyp⟩
        refine ⟨⟨hy0, hyp⟩, fun hEq ↦ hne ?_⟩
        rw [← hEq, ZMod.val_natCast_of_lt hyp]
    rw [hFilter]; dsimp only [S₀]
    rw [← Finset.add_sum_erase _ _ hxMem, ZMod.natCast_zmod_val]; ring
  have h2 : ∑ y ∈ (Finset.Ioo 0 p₁).filter (fun y : ℕ ↦ (y : ZMod p₁) ≠ -x),
        ((y : ZMod p₁) + x)⁻¹ = S₀ - x⁻¹ := by
    have hxMem : x.val ∈ Finset.Ioo 0 p₁ := Finset.mem_Ioo.mpr ⟨ZMod.val_pos.mpr hx, ZMod.val_lt _⟩
    have hBij : ∑ y ∈ (Finset.Ioo 0 p₁).filter (fun y : ℕ ↦ (y : ZMod p₁) ≠ -x),
          ((y : ZMod p₁) + x)⁻¹ =
        ∑ z ∈ (Finset.Ioo 0 p₁).erase x.val, (z : ZMod p₁)⁻¹ := by
      refine Finset.sum_bij' (fun y _ ↦ ((y : ZMod p₁) + x).val)
        (fun z _ ↦ ((z : ZMod p₁) - x).val)
        (fun y hy ↦ ?_) (fun z hz ↦ ?_) (fun y hy ↦ ?_) (fun z hz ↦ ?_) (fun y _ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_erase] at hy ⊢
        have hyx : (y : ZMod p₁) + x ≠ 0 := fun h0 ↦ hy.2 (by linear_combination h0)
        have hy0 : (y : ZMod p₁) ≠ 0 := fun h0 ↦ by
          have := (ZMod.natCast_eq_zero_iff y p₁).mp h0
          have := Nat.le_of_dvd hy.1.1 this; omega
        refine ⟨fun hEq ↦ hy0 ?_, ZMod.val_pos.mpr hyx, ZMod.val_lt _⟩
        have hZ := congrArg (fun n : ℕ ↦ (n : ZMod p₁)) hEq
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hZ
        linear_combination hZ
      · simp only [Finset.mem_erase, Finset.mem_Ioo, Finset.mem_filter] at hz ⊢
        have hzx : (z : ZMod p₁) - x ≠ 0 := fun h0 ↦ hz.1 (by
          have hZ : (z : ZMod p₁) = x := by linear_combination h0
          have := congrArg ZMod.val hZ
          rwa [ZMod.val_natCast_of_lt hz.2.2] at this)
        refine ⟨⟨ZMod.val_pos.mpr hzx, ZMod.val_lt _⟩, fun hEq ↦ ?_⟩
        rw [ZMod.natCast_zmod_val] at hEq
        have hZ : (z : ZMod p₁) = 0 := by linear_combination hEq
        have := (ZMod.natCast_eq_zero_iff z p₁).mp hZ
        have := Nat.le_of_dvd hz.2.1 this; omega
      · have hyLt := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hy).1).2
        have hZ : ((((y : ZMod p₁) + x).val : ZMod p₁) - x).val = y := by
          rw [ZMod.natCast_zmod_val, add_sub_cancel_right, ZMod.val_natCast_of_lt hyLt]
        exact hZ
      · have hzLt := (Finset.mem_Ioo.mp (Finset.mem_erase.mp hz).2).2
        have hZ : ((((z : ZMod p₁) - x).val : ZMod p₁) + x).val = z := by
          rw [ZMod.natCast_zmod_val, sub_add_cancel, ZMod.val_natCast_of_lt hzLt]
        exact hZ
      · rw [ZMod.natCast_zmod_val]
    rw [hBij]; dsimp only [S₀]; rw [← Finset.add_sum_erase _ _ hxMem, ZMod.natCast_zmod_val]; ring
  rw [h1, h2, inv_neg]; ring

private lemma divZSum_three_dvd_sum_sq {p₁ d₁ d₂ d₃ : ℕ} (hp : p₁ = 3)
    (hc₁ : d₁.Coprime p₁) (hc₂ : d₂.Coprime p₁) (hc₃ : d₃.Coprime p₁) :
    3 ∣ d₁ ^ 2 * d₂ ^ 2 + d₂ ^ 2 * d₃ ^ 2 + d₃ ^ 2 * d₁ ^ 2 := by
  subst hp
  have hSq : ∀ x : ℕ, x.Coprime 3 → (x ^ 2 : ZMod 3) = 1 := fun x hx ↦ by
    have hndvd : ¬ 3 ∣ x := fun hd ↦ by
      have := (Nat.Prime.coprime_iff_not_dvd (by decide)).mp hx.symm hd; exact this
    have hMod : x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hMod with h | h
    · have : (x : ZMod 3) = 1 := by
        rw [← ZMod.natCast_mod, h]; decide
      rw [this]; decide
    · have : (x : ZMod 3) = 2 := by
        rw [← ZMod.natCast_mod, h]; decide
      rw [this]; decide
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [hSq d₁ hc₁, hSq d₂ hc₂, hSq d₃ hc₃]
  decide

private lemma isModIntegral_cube_sub_div_three {p₁ a : ℕ} (hp : p₁.Prime) (hodd : Odd p₁)
    (ha : 0 < a) (hca : a.Coprime p₁) :
    Rat.IsModIntegral p₁ (((a : ℚ) ^ 3 - (a : ℚ)) / 3) := by
  have hp3 : 3 ≤ p₁ := three_le_of_prime_of_odd hp hodd
  rcases eq_or_ne p₁ 3 with rfl | hpNe3
  · have hDvd3 : 3 ∣ a ^ 3 - a := by
      have hndvd : ¬ 3 ∣ a := fun hd ↦ (Nat.Prime.coprime_iff_not_dvd (by decide)).mp hca.symm hd
      have hMod : a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hLe : a ≤ a ^ 3 := Nat.le_self_pow (by decide) a
      have hMul : a ^ 3 - a = (a - 1) * a * (a + 1) := by zify [hLe, ha]; ring
      rcases hMod with h1 | h2
      · rw [hMul]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨a / 3, by omega⟩ a) (a + 1)
      · rw [hMul]; exact dvd_mul_of_dvd_right ⟨a / 3 + 1, by omega⟩ ((a - 1) * a)
    obtain ⟨q, hq⟩ := hDvd3
    have hLe : a ≤ a ^ 3 := Nat.le_self_pow (by decide) a
    have hEq : ((a : ℚ) ^ 3 - (a : ℚ)) / 3 = (q : ℚ) := by
      have : (a ^ 3 - a : ℕ) = 3 * q := hq
      zify [hLe] at this
      have hQ : (a : ℚ) ^ 3 - (a : ℚ) = 3 * (q : ℚ) := by exact_mod_cast this
      rw [hQ]; ring
    rw [hEq]; exact Rat.isModIntegral_natCast 3 q
  · have hp5 : 5 ≤ p₁ := by obtain ⟨k, rfl⟩ := hodd; omega
    have h3C : (3 : ℕ).Coprime p₁ := natCast_coprime_of_lt (k := 3) hp (by decide) (by omega)
    exact (((Rat.isModIntegral_natCast p₁ a).pow 3).sub
      (Rat.isModIntegral_natCast p₁ a)).div_natCast (by decide) h3C

private lemma isModIntegral_weighted_piece {p₁ a₁ a₂ a₃ : ℕ} (hp : p₁.Prime) (hodd : Odd p₁)
    (ha₁ : 0 < a₁) (ca₁ : a₁.Coprime p₁) :
    Rat.IsModIntegral p₁ (-2 * ((a₂ : ℚ) * (a₃ : ℚ) / (a₁ : ℚ) ^ 2) *
      (((a₁ : ℚ) ^ 3 - (a₁ : ℚ)) / 3) * bernoulli (p₁ - 3)) := by
  have ha₁2 : (a₁ ^ 2 : ℕ).Coprime p₁ := ca₁.pow_left 2
  have hFrac : Rat.IsModIntegral p₁ ((a₂ : ℚ) * (a₃ : ℚ) / (a₁ : ℚ) ^ 2) := by
    rw [show (a₂ : ℚ) * (a₃ : ℚ) / (a₁ : ℚ) ^ 2 =
        ((a₂ * a₃ : ℕ) : ℚ) / ((a₁ ^ 2 : ℕ) : ℚ) by push_cast; rfl]
    exact (Rat.isModIntegral_natCast p₁ (a₂ * a₃)).div_natCast (pow_ne_zero 2 ha₁.ne') ha₁2
  exact (((Rat.isModIntegral_natCast p₁ 2).neg.mul hFrac).mul
    (isModIntegral_cube_sub_div_three hp hodd ha₁ ca₁)).mul
      (isModIntegral_bernoulli_sub_three hp hodd)

private lemma isModIntegral_weighted_triple_rhs {p₁ K d₁ d₂ d₃ : ℕ} (hp : p₁.Prime)
    (hodd : Odd p₁) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hc₁ : d₁.Coprime p₁) (hc₂ : d₂.Coprime p₁) (hc₃ : d₃.Coprime p₁) :
    Rat.IsModIntegral p₁ (-2 * (K : ℚ) *
      (((d₁ : ℚ) ^ 2 * (d₂ : ℚ) ^ 2 + (d₂ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2 +
        (d₃ : ℚ) ^ 2 * (d₁ : ℚ) ^ 2) / (3 * ((d₁ : ℚ) * (d₂ : ℚ) * (d₃ : ℚ)) ^ 3)) *
      bernoulli (p₁ - 3)) := by
  have hp3 : 3 ≤ p₁ := three_le_of_prime_of_odd hp hodd
  have hDenNe : d₁ * d₂ * d₃ ≠ 0 := mul_ne_zero (mul_ne_zero hd₁.ne' hd₂.ne') hd₃.ne'
  have hDenCop : ((d₁ * d₂ * d₃) ^ 3).Coprime p₁ :=
    ((hc₁.mul_left hc₂).mul_left hc₃).pow_left 3
  have hFracInt : Rat.IsModIntegral p₁
      (((d₁ : ℚ) ^ 2 * (d₂ : ℚ) ^ 2 + (d₂ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2 +
        (d₃ : ℚ) ^ 2 * (d₁ : ℚ) ^ 2) / (3 * ((d₁ : ℚ) * (d₂ : ℚ) * (d₃ : ℚ)) ^ 3)) := by
    rcases eq_or_ne p₁ 3 with rfl | hpNe3
    · obtain ⟨q, hq⟩ := divZSum_three_dvd_sum_sq rfl hc₁ hc₂ hc₃
      have hEq : ((d₁ : ℚ) ^ 2 * (d₂ : ℚ) ^ 2 + (d₂ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2 +
          (d₃ : ℚ) ^ 2 * (d₁ : ℚ) ^ 2) / (3 * ((d₁ : ℚ) * (d₂ : ℚ) * (d₃ : ℚ)) ^ 3) =
          (q : ℚ) / (((d₁ * d₂ * d₃) ^ 3 : ℕ) : ℚ) := by
        have hqQ : (d₁ : ℚ) ^ 2 * (d₂ : ℚ) ^ 2 + (d₂ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2 +
            (d₃ : ℚ) ^ 2 * (d₁ : ℚ) ^ 2 = 3 * (q : ℚ) := by exact_mod_cast hq
        rw [hqQ]; push_cast; ring
      rw [hEq]
      exact (Rat.isModIntegral_natCast 3 q).div_natCast (pow_ne_zero 3 hDenNe) hDenCop
    · have hp5 : 5 ≤ p₁ := by obtain ⟨k, rfl⟩ := hodd; omega
      have h3Cop : (3 : ℕ).Coprime p₁ := natCast_coprime_of_lt (k := 3) hp (by decide) (by omega)
      have hNumInt : Rat.IsModIntegral p₁
          ((d₁ : ℚ) ^ 2 * (d₂ : ℚ) ^ 2 + (d₂ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2 +
            (d₃ : ℚ) ^ 2 * (d₁ : ℚ) ^ 2) :=
        (((Rat.isModIntegral_natCast p₁ d₁).pow 2).mul
          ((Rat.isModIntegral_natCast p₁ d₂).pow 2)).add
          (((Rat.isModIntegral_natCast p₁ d₂).pow 2).mul
            ((Rat.isModIntegral_natCast p₁ d₃).pow 2)) |>.add
          (((Rat.isModIntegral_natCast p₁ d₃).pow 2).mul
            ((Rat.isModIntegral_natCast p₁ d₁).pow 2))
      have hDen3Cop : (3 * (d₁ * d₂ * d₃) ^ 3).Coprime p₁ := h3Cop.mul_left hDenCop
      simpa [Nat.cast_mul, Nat.cast_pow] using
        hNumInt.div_natCast (mul_ne_zero (by decide) (pow_ne_zero 3 hDenNe)) hDen3Cop
  exact (((Rat.isModIntegral_natCast p₁ 2).neg.mul (Rat.isModIntegral_natCast p₁ K)).mul
    hFracInt).mul (isModIntegral_bernoulli_sub_three hp hodd)

private lemma zmod_weighted_floor_piece {p₁ a₁ a₂ a₃ : ℕ} (hp : p₁.Prime) (hodd : Odd p₁)
    (ha₁ : 0 < a₁) (ca₁ : a₁.Coprime p₁) (ca₂ : a₂.Coprime p₁) (ca₃ : a₃.Coprime p₁) :
    (∑ r ∈ (Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁).filter
        (fun r ↦ p₁ ∣ a₁ * r.1 + a₂ * r.2.1 + a₃ * r.2.2),
      ((a₁ * r.1 / p₁ : ℕ) : ZMod p₁) *
        ((r.1 : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹)) =
      Rat.zmodOf p₁ (-2 * ((a₂ : ℚ) * (a₃ : ℚ) / (a₁ : ℚ) ^ 2) *
        (((a₁ : ℚ) ^ 3 - (a₁ : ℚ)) / 3) * bernoulli (p₁ - 3)) := by
  have : Fact p₁.Prime := ⟨hp⟩
  set U' := (Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁).filter
    fun r ↦ p₁ ∣ a₁ * r.1 + a₂ * r.2.1 + a₃ * r.2.2
  have hSplit1 : U' = (Finset.Ioo 0 p₁).biUnion fun r1 ↦
      ((Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁).filter fun yz ↦
        p₁ ∣ a₁ * r1 + a₂ * yz.1 + a₃ * yz.2).image fun yz ↦ (r1, yz.1, yz.2) := by
    ext ⟨r1, r2, r3⟩
    simp [U', Finset.mem_filter, Finset.mem_product, Finset.mem_Ioo, Finset.mem_biUnion,
      Finset.mem_image, Prod.ext_iff]
    tauto
  have hDisj1 : Set.PairwiseDisjoint (Finset.Ioo 0 p₁ : Set ℕ) fun r1 ↦
      ((Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁).filter fun yz ↦
        p₁ ∣ a₁ * r1 + a₂ * yz.1 + a₃ * yz.2).image fun yz ↦ (r1, yz.1, yz.2) := by
    intro x₁ _ x₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨y₂, _, hEq⟩ := Finset.mem_image.mp hx₂
    exact hne (congrArg Prod.fst hEq).symm
  rw [hSplit1, Finset.sum_biUnion hDisj1]
  have hInner1 : ∀ r1 ∈ Finset.Ioo 0 p₁,
      (∑ r ∈ ((Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁).filter fun yz ↦
          p₁ ∣ a₁ * r1 + a₂ * yz.1 + a₃ * yz.2).image (fun yz ↦ (r1, yz.1, yz.2)),
        ((a₁ * r.1 / p₁ : ℕ) : ZMod p₁) *
          ((r.1 : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹)) =
      ((a₁ * r1 / p₁ : ℕ) : ZMod p₁) * (r1 : ZMod p₁)⁻¹ *
        (-2 * (a₂ : ZMod p₁) * (a₃ : ZMod p₁) * (a₁ : ZMod p₁)⁻¹ ^ 2 * (r1 : ZMod p₁)⁻¹ ^ 2) := by
    intro r1 hr1
    rw [Finset.sum_image (fun x hx y hy h ↦ (Prod.ext_iff.mp h).2)]
    have hr10 := (Finset.mem_Ioo.mp hr1).1
    have hr1p := (Finset.mem_Ioo.mp hr1).2
    have cr1 := natCast_coprime_of_lt hp hr10 hr1p
    have xNe : (a₁ : ZMod p₁) * (r1 : ZMod p₁) ≠ 0 :=
      mul_ne_zero (isUnit_zmod_of_coprime ca₁).ne_zero (isUnit_zmod_of_coprime cr1).ne_zero
    have hPairBij :
        (∑ yz ∈ (Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁).filter
            (fun yz ↦ p₁ ∣ a₁ * r1 + a₂ * yz.1 + a₃ * yz.2),
          ((a₁ * r1 / p₁ : ℕ) : ZMod p₁) *
            ((r1 : ZMod p₁)⁻¹ * (yz.1 : ZMod p₁)⁻¹ * (yz.2 : ZMod p₁)⁻¹)) =
        ((a₁ * r1 / p₁ : ℕ) : ZMod p₁) * (r1 : ZMod p₁)⁻¹ * ((a₂ : ZMod p₁) * (a₃ : ZMod p₁)) *
          ∑ y ∈ (Finset.Ioo 0 p₁).filter
              (fun y : ℕ ↦ (y : ZMod p₁) ≠ -((a₁ : ZMod p₁) * (r1 : ZMod p₁))),
            (y : ZMod p₁)⁻¹ * (-((a₁ : ZMod p₁) * (r1 : ZMod p₁)) - (y : ZMod p₁))⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij'
        (fun yz _ ↦ (a₂ * yz.1) % p₁)
        (fun y _ ↦ (((a₂ : ZMod p₁)⁻¹ * (y : ZMod p₁)).val,
          ((a₃ : ZMod p₁)⁻¹ * (-((a₁ : ZMod p₁) * (r1 : ZMod p₁)) - (y : ZMod p₁))).val))
        (fun yz hyz ↦ ?_) (fun y hy ↦ ?_) (fun yz hyz ↦ ?_) (fun y hy ↦ ?_) (fun yz hyz ↦ ?_)
      · obtain ⟨hBox, hd⟩ := Finset.mem_filter.mp hyz
        obtain ⟨h2, h3⟩ := Finset.mem_product.mp hBox
        rw [Finset.mem_Ioo] at h2 h3
        have hndvd : ¬ p₁ ∣ a₂ * yz.1 := fun hd2 ↦ by
          rcases hp.dvd_mul.mp hd2 with hpd | hpy
          · exact hp.coprime_iff_not_dvd.mp ca₂.symm hpd
          · have := Nat.le_of_dvd h2.1 hpy; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr
          ⟨Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0), Nat.mod_lt _ hp.pos⟩,
          fun hEq ↦ ?_⟩
        rw [ZMod.natCast_mod, Nat.cast_mul] at hEq
        have hdZ : (a₁ : ZMod p₁) * (r1 : ZMod p₁) + (a₂ : ZMod p₁) * (yz.1 : ZMod p₁) +
            (a₃ : ZMod p₁) * (yz.2 : ZMod p₁) = 0 := by
          rw [← ZMod.natCast_eq_zero_iff] at hd; push_cast at hd; exact hd
        have h30 : (a₃ : ZMod p₁) * (yz.2 : ZMod p₁) = 0 := by linear_combination hdZ - hEq
        have := mul_ne_zero (isUnit_zmod_of_coprime ca₃).ne_zero
          (isUnit_zmod_of_coprime (natCast_coprime_of_lt hp h3.1 h3.2)).ne_zero
        exact this h30
      · obtain ⟨h1, hne⟩ := Finset.mem_filter.mp hy
        rw [Finset.mem_Ioo] at h1
        have hy0 : (y : ZMod p₁) ≠ 0 :=
          (isUnit_zmod_of_coprime (natCast_coprime_of_lt hp h1.1 h1.2)).ne_zero
        have hz0 : -((a₁ : ZMod p₁) * (r1 : ZMod p₁)) - (y : ZMod p₁) ≠ 0 := fun h0 ↦
          hne (by linear_combination -h0)
        have u2 := isUnit_zmod_of_coprime ca₂
        have u3 := isUnit_zmod_of_coprime ca₃
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Ioo.mpr ⟨ZMod.val_pos.mpr (mul_ne_zero u2.inv.ne_zero hy0), ZMod.val_lt _⟩,
           Finset.mem_Ioo.mpr ⟨ZMod.val_pos.mpr (mul_ne_zero u3.inv.ne_zero hz0), ZMod.val_lt _⟩⟩,
          ?_⟩
        rw [← ZMod.natCast_eq_zero_iff]; push_cast
        simp only [ZMod.natCast_zmod_val]
        have h2' : (a₂ : ZMod p₁) * ((a₂ : ZMod p₁)⁻¹ * (y : ZMod p₁)) = (y : ZMod p₁) := by
          rw [← mul_assoc, ZMod.mul_inv_of_unit _ u2, one_mul]
        have h3' : (a₃ : ZMod p₁) * ((a₃ : ZMod p₁)⁻¹ *
            (-((a₁ : ZMod p₁) * (r1 : ZMod p₁)) - (y : ZMod p₁))) =
            -((a₁ : ZMod p₁) * (r1 : ZMod p₁)) - (y : ZMod p₁) := by
          rw [← mul_assoc, ZMod.mul_inv_of_unit _ u3, one_mul]
        rw [h2', h3']; ring
      · obtain ⟨hBox, hd⟩ := Finset.mem_filter.mp hyz
        obtain ⟨h2, h3⟩ := Finset.mem_product.mp hBox
        rw [Finset.mem_Ioo] at h2 h3
        have u2 := isUnit_zmod_of_coprime ca₂
        have u3 := isUnit_zmod_of_coprime ca₃
        have hdZ : (a₁ : ZMod p₁) * (r1 : ZMod p₁) + (a₂ : ZMod p₁) * (yz.1 : ZMod p₁) +
            (a₃ : ZMod p₁) * (yz.2 : ZMod p₁) = 0 := by
          rw [← ZMod.natCast_eq_zero_iff] at hd; push_cast at hd; exact hd
        have h1 : ((a₂ : ZMod p₁)⁻¹ * (((a₂ * yz.1) % p₁ : ℕ) : ZMod p₁)).val = yz.1 := by
          rw [ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc, ZMod.inv_mul_of_unit _ u2, one_mul,
            ZMod.val_natCast_of_lt h2.2]
        have h2' : ((a₃ : ZMod p₁)⁻¹ * (-((a₁ : ZMod p₁) * (r1 : ZMod p₁)) -
            (((a₂ * yz.1) % p₁ : ℕ) : ZMod p₁))).val = yz.2 := by
          rw [ZMod.natCast_mod, Nat.cast_mul]
          have hSub : -((a₁ : ZMod p₁) * (r1 : ZMod p₁)) - (a₂ : ZMod p₁) * (yz.1 : ZMod p₁) =
              (a₃ : ZMod p₁) * (yz.2 : ZMod p₁) := by linear_combination -hdZ
          rw [hSub, ← mul_assoc, ZMod.inv_mul_of_unit _ u3, one_mul, ZMod.val_natCast_of_lt h3.2]
        exact Prod.ext h1 h2'
      · obtain ⟨h1, _⟩ := Finset.mem_filter.mp hy
        have hyLt := (Finset.mem_Ioo.mp h1).2
        have u2 := isUnit_zmod_of_coprime ca₂
        have hZ : ((a₂ * ((a₂ : ZMod p₁)⁻¹ * (y : ZMod p₁)).val : ℕ) : ZMod p₁) =
            (y : ZMod p₁) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc, ZMod.mul_inv_of_unit _ u2, one_mul]
        have hVal := congrArg ZMod.val hZ
        rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hyLt] at hVal
      · obtain ⟨hBox, hd⟩ := Finset.mem_filter.mp hyz
        obtain ⟨h2, h3⟩ := Finset.mem_product.mp hBox
        rw [Finset.mem_Ioo] at h2 h3
        have u2 := isUnit_zmod_of_coprime ca₂
        have u3 := isUnit_zmod_of_coprime ca₃
        have hdZ : (a₁ : ZMod p₁) * (r1 : ZMod p₁) + (a₂ : ZMod p₁) * (yz.1 : ZMod p₁) +
            (a₃ : ZMod p₁) * (yz.2 : ZMod p₁) = 0 := by
          rw [← ZMod.natCast_eq_zero_iff] at hd; push_cast at hd; exact hd
        have hInv2 : (a₂ : ZMod p₁) * (((a₂ * yz.1) % p₁ : ℕ) : ZMod p₁)⁻¹ =
            (yz.1 : ZMod p₁)⁻¹ := by
          have ur := isUnit_zmod_of_coprime (natCast_coprime_of_lt hp h2.1 h2.2)
          rw [ZMod.natCast_mod, Nat.cast_mul,
            show ((a₂ : ZMod p₁) * (yz.1 : ZMod p₁))⁻¹ = (a₂ : ZMod p₁)⁻¹ * (yz.1 : ZMod p₁)⁻¹ from
              ZMod.inv_eq_of_mul_eq_one p₁ _ _ (by
                calc (a₂ : ZMod p₁) * (yz.1 : ZMod p₁) * ((a₂ : ZMod p₁)⁻¹ * (yz.1 : ZMod p₁)⁻¹)
                    = ((a₂ : ZMod p₁) * (a₂ : ZMod p₁)⁻¹) *
                      ((yz.1 : ZMod p₁) * (yz.1 : ZMod p₁)⁻¹) := by ring
                  _ = 1 := by rw [ZMod.mul_inv_of_unit _ u2, ZMod.mul_inv_of_unit _ ur, one_mul])]
          rw [← mul_assoc, ZMod.mul_inv_of_unit _ u2, one_mul]
        have hInv3 : (a₃ : ZMod p₁) * (-((a₁ : ZMod p₁) * (r1 : ZMod p₁)) -
            (((a₂ * yz.1) % p₁ : ℕ) : ZMod p₁))⁻¹ = (yz.2 : ZMod p₁)⁻¹ := by
          have ur := isUnit_zmod_of_coprime (natCast_coprime_of_lt hp h3.1 h3.2)
          rw [ZMod.natCast_mod, Nat.cast_mul,
            show -((a₁ : ZMod p₁) * (r1 : ZMod p₁)) - (a₂ : ZMod p₁) * (yz.1 : ZMod p₁) =
              (a₃ : ZMod p₁) * (yz.2 : ZMod p₁) from by linear_combination -hdZ,
            show ((a₃ : ZMod p₁) * (yz.2 : ZMod p₁))⁻¹ = (a₃ : ZMod p₁)⁻¹ * (yz.2 : ZMod p₁)⁻¹ from
              ZMod.inv_eq_of_mul_eq_one p₁ _ _ (by
                calc (a₃ : ZMod p₁) * (yz.2 : ZMod p₁) * ((a₃ : ZMod p₁)⁻¹ * (yz.2 : ZMod p₁)⁻¹)
                    = ((a₃ : ZMod p₁) * (a₃ : ZMod p₁)⁻¹) *
                      ((yz.2 : ZMod p₁) * (yz.2 : ZMod p₁)⁻¹) := by ring
                  _ = 1 := by rw [ZMod.mul_inv_of_unit _ u3, ZMod.mul_inv_of_unit _ ur, one_mul])]
          rw [← mul_assoc, ZMod.mul_inv_of_unit _ u3, one_mul]
        calc ((a₁ * r1 / p₁ : ℕ) : ZMod p₁) *
              ((r1 : ZMod p₁)⁻¹ * (yz.1 : ZMod p₁)⁻¹ * (yz.2 : ZMod p₁)⁻¹)
            = ((a₁ * r1 / p₁ : ℕ) : ZMod p₁) * (r1 : ZMod p₁)⁻¹ *
              ((a₂ : ZMod p₁) * (((a₂ * yz.1) % p₁ : ℕ) : ZMod p₁)⁻¹) *
              ((a₃ : ZMod p₁) * (-((a₁ : ZMod p₁) * (r1 : ZMod p₁)) -
                (((a₂ * yz.1) % p₁ : ℕ) : ZMod p₁))⁻¹) := by rw [hInv2, hInv3]; ring
          _ = _ := by ring
    rw [hPairBij, zmod_sum_pair_sum_eq hp xNe]
    have hInvMul : ((a₁ : ZMod p₁) * (r1 : ZMod p₁))⁻¹ = (a₁ : ZMod p₁)⁻¹ * (r1 : ZMod p₁)⁻¹ :=
      ZMod.inv_eq_of_mul_eq_one p₁ _ _ (by
        calc (a₁ : ZMod p₁) * (r1 : ZMod p₁) * ((a₁ : ZMod p₁)⁻¹ * (r1 : ZMod p₁)⁻¹)
            = ((a₁ : ZMod p₁) * (a₁ : ZMod p₁)⁻¹) * ((r1 : ZMod p₁) * (r1 : ZMod p₁)⁻¹) := by ring
          _ = 1 := by rw [ZMod.mul_inv_of_unit _ (isUnit_zmod_of_coprime ca₁),
              ZMod.mul_inv_of_unit _ (isUnit_zmod_of_coprime cr1), one_mul])
    rw [hInvMul]; ring
  rw [Finset.sum_congr rfl hInner1]
  have hFactor : (∑ r1 ∈ Finset.Ioo 0 p₁,
      ((a₁ * r1 / p₁ : ℕ) : ZMod p₁) * (r1 : ZMod p₁)⁻¹ *
        (-2 * (a₂ : ZMod p₁) * (a₃ : ZMod p₁) * (a₁ : ZMod p₁)⁻¹ ^ 2 * (r1 : ZMod p₁)⁻¹ ^ 2)) =
      (-2 * (a₂ : ZMod p₁) * (a₃ : ZMod p₁) * (a₁ : ZMod p₁)⁻¹ ^ 2) *
        ∑ r1 ∈ Finset.Ioo 0 p₁, (r1 : ZMod p₁)⁻¹ ^ 3 * ((r1 * a₁ / p₁ : ℕ) : ZMod p₁) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r1 _ ↦ by rw [mul_comm r1 a₁]; ring
  rw [hFactor]
  have hFloor := coprimeFloorHarmonic_three_modEq hp hodd 1 a₁ ca₁
  have hIntL1 := isModIntegral_coprimeFloorHarmonic 1 a₁ p₁ 3
  have hIntR1 : Rat.IsModIntegral p₁
      (((1 : ℕ) : ℚ) * (((a₁ : ℚ) ^ 3 - (a₁ : ℚ)) / 3) * bernoulli (p₁ - 3)) := by
    simpa using (isModIntegral_cube_sub_div_three hp hodd ha₁ ca₁).mul
      (isModIntegral_bernoulli_sub_three hp hodd)
  rw [Rat.qModEq_iff_zmodOf_eq hIntL1 hIntR1] at hFloor
  have hLZ1 : Rat.zmodOf p₁ (coprimeFloorHarmonic 1 a₁ p₁ 3) =
      ∑ r1 ∈ Finset.Ioo 0 p₁, (r1 : ZMod p₁)⁻¹ ^ 3 * ((r1 * a₁ / p₁ : ℕ) : ZMod p₁) := by
    rw [coprimeFloorHarmonic_def, one_mul, coprimeIoo_prime_eq_Ioo p₁ hp, Rat.zmodOf_sum]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha0 := (Finset.mem_Ioo.mp ha).1
      have haC := natCast_coprime_of_lt hp ha0 (Finset.mem_Ioo.mp ha).2
      have huA := isUnit_zmod_of_coprime haC
      have hInv : (((a : ℚ) ^ 3)⁻¹) = 1 / ((a ^ 3 : ℕ) : ℚ) := by push_cast; ring
      have hAInt : Rat.IsModIntegral p₁ (((a : ℚ) ^ 3)⁻¹) := by
        rw [hInv]
        exact (Rat.isModIntegral_one p₁).div_natCast (pow_ne_zero 3 ha0.ne') (haC.pow_left 3)
      rw [zmodOf_mul hAInt (Rat.isModIntegral_natCast p₁ _), Rat.zmodOf_natCast, hInv, one_div,
        Rat.zmodOf_natCast_inv (pow_ne_zero 3 ha0.ne') (haC.pow_left 3), Nat.cast_pow]
      congr 1
      exact ZMod.inv_eq_of_mul_eq_one p₁ _ _
        (by rw [← mul_pow, ZMod.mul_inv_of_unit _ huA, one_pow])
    · intro a ha
      have ha0 := (Finset.mem_Ioo.mp ha).1
      have haC := natCast_coprime_of_lt hp ha0 (Finset.mem_Ioo.mp ha).2
      exact (((Rat.isModIntegral_one p₁).div_natCast ha0.ne' haC).pow 3 |>.congr (by ring)).mul
        (Rat.isModIntegral_natCast p₁ _)
  have hSumEq : ∑ r1 ∈ Finset.Ioo 0 p₁, (r1 : ZMod p₁)⁻¹ ^ 3 * ((r1 * a₁ / p₁ : ℕ) : ZMod p₁) =
      Rat.zmodOf p₁ ((((a₁ : ℚ) ^ 3 - (a₁ : ℚ)) / 3) * bernoulli (p₁ - 3)) := by
    simpa [Nat.cast_one, one_mul] using hLZ1.symm.trans hFloor
  rw [hSumEq]
  have hFracInt : Rat.IsModIntegral p₁ (-2 * ((a₂ : ℚ) * (a₃ : ℚ) / (a₁ : ℚ) ^ 2)) := by
    rw [show -2 * ((a₂ : ℚ) * (a₃ : ℚ) / (a₁ : ℚ) ^ 2) =
        -((2 * (a₂ * a₃) : ℕ) : ℚ) / ((a₁ ^ 2 : ℕ) : ℚ) by push_cast; ring]
    exact (Rat.isModIntegral_natCast p₁ (2 * (a₂ * a₃))).neg.div_natCast (pow_ne_zero 2 ha₁.ne')
      (ca₁.pow_left 2)
  have hBInt : Rat.IsModIntegral p₁ ((((a₁ : ℚ) ^ 3 - (a₁ : ℚ)) / 3) * bernoulli (p₁ - 3)) :=
    (isModIntegral_cube_sub_div_three hp hodd ha₁ ca₁).mul
      (isModIntegral_bernoulli_sub_three hp hodd)
  have hZFrac : Rat.zmodOf p₁ (-2 * ((a₂ : ℚ) * (a₃ : ℚ) / (a₁ : ℚ) ^ 2)) =
      -2 * (a₂ : ZMod p₁) * (a₃ : ZMod p₁) * (a₁ : ZMod p₁)⁻¹ ^ 2 := by
    rw [show -2 * ((a₂ : ℚ) * (a₃ : ℚ) / (a₁ : ℚ) ^ 2) =
        (((-2 * (a₂ * a₃ : ℕ) : ℤ) : ℚ) / ((a₁ ^ 2 : ℕ) : ℚ)) by push_cast; ring,
      Rat.zmodOf_eq_intCast_mul_inv_of_eq_div (pow_ne_zero 2 ha₁.ne') (ca₁.pow_left 2) rfl]
    push_cast
    have hu := isUnit_zmod_of_coprime ca₁
    have hInv2 : ((a₁ : ZMod p₁) ^ 2)⁻¹ = (a₁ : ZMod p₁)⁻¹ ^ 2 :=
      ZMod.inv_eq_of_mul_eq_one p₁ _ _ (by rw [← mul_pow, ZMod.mul_inv_of_unit _ hu, one_pow])
    rw [hInv2]; ring
  rw [← hZFrac, ← zmodOf_mul hFracInt hBInt]
  congr 1; ring

private lemma zmodOf_divZSum_group {p₁ K d₁ d₂ d₃ : ℕ} (hp : p₁.Prime)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hc₁ : d₁.Coprime p₁) (hc₂ : d₂.Coprime p₁) (hc₃ : d₃.Coprime p₁) :
    ∑ t ∈ divZTriples (p₁ * K) p₁ d₁ d₂ d₃,
        (t.1 : ZMod p₁)⁻¹ * (t.2.1 : ZMod p₁)⁻¹ * (t.2.2 : ZMod p₁)⁻¹ =
      (((d₁ * d₂ * d₃ : ℕ) : ZMod p₁)⁻¹) *
        ∑ r ∈ (Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁).filter
            (fun r ↦ p₁ ∣ d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2),
          (countAbcZ d₁ d₂ d₃ ((K : ℤ) -
            ((d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2) / p₁ : ℕ)) : ZMod p₁) *
            ((r.1 : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹) := by
  have : Fact p₁.Prime := ⟨hp⟩
  set D := d₁ * d₂ * d₃
  set U := (Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁).filter fun r ↦
    p₁ ∣ d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2
  set inner : ℕ × ℕ × ℕ → Finset (ℕ × ℕ × ℕ) := fun r ↦
    ((Finset.range (K / d₁ + 1) ×ˢ Finset.range (K / d₂ + 1) ×ˢ
      Finset.range (K / d₃ + 1)).filter fun x ↦
        d₁ * x.1 + d₂ * x.2.1 + d₃ * x.2.2 =
          K - (d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2) / p₁ ∧
        (d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2) / p₁ ≤ K).image
      fun x ↦ (d₁ * (r.1 + p₁ * x.1), d₂ * (r.2.1 + p₁ * x.2.1), d₃ * (r.2.2 + p₁ * x.2.2))
  have hBij : divZTriples (p₁ * K) p₁ d₁ d₂ d₃ = U.biUnion inner := by
    ext ⟨i, j, k⟩
    rw [mem_divZTriples, Finset.mem_biUnion]
    constructor
    · rintro ⟨hi0, hj0, hk0, hSum, ci, cj, ck, di, dj, dk⟩
      obtain ⟨u, rfl⟩ := di
      obtain ⟨v, rfl⟩ := dj
      obtain ⟨w, rfl⟩ := dk
      have cu : u.Coprime p₁ := ci.coprime_dvd_left (dvd_mul_left u d₁)
      have cv : v.Coprime p₁ := cj.coprime_dvd_left (dvd_mul_left v d₂)
      have cw : w.Coprime p₁ := ck.coprime_dvd_left (dvd_mul_left w d₃)
      have huModPos : 0 < u % p₁ := Nat.pos_of_ne_zero fun h0 ↦
        hp.coprime_iff_not_dvd.mp cu.symm (Nat.dvd_of_mod_eq_zero h0)
      have hvModPos : 0 < v % p₁ := Nat.pos_of_ne_zero fun h0 ↦
        hp.coprime_iff_not_dvd.mp cv.symm (Nat.dvd_of_mod_eq_zero h0)
      have hwModPos : 0 < w % p₁ := Nat.pos_of_ne_zero fun h0 ↦
        hp.coprime_iff_not_dvd.mp cw.symm (Nat.dvd_of_mod_eq_zero h0)
      have huModLt : u % p₁ < p₁ := Nat.mod_lt _ hp.pos
      have hvModLt : v % p₁ < p₁ := Nat.mod_lt _ hp.pos
      have hwModLt : w % p₁ < p₁ := Nat.mod_lt _ hp.pos
      have hSplitEq : d₁ * (u % p₁) + d₂ * (v % p₁) + d₃ * (w % p₁) +
          p₁ * (d₁ * (u / p₁) + d₂ * (v / p₁) + d₃ * (w / p₁)) = p₁ * K := by
        calc d₁ * (u % p₁) + d₂ * (v % p₁) + d₃ * (w % p₁) +
              p₁ * (d₁ * (u / p₁) + d₂ * (v / p₁) + d₃ * (w / p₁))
            = d₁ * (p₁ * (u / p₁) + u % p₁) + d₂ * (p₁ * (v / p₁) + v % p₁) +
              d₃ * (p₁ * (w / p₁) + w % p₁) := by ring
          _ = d₁ * u + d₂ * v + d₃ * w := by
              rw [Nat.div_add_mod, Nat.div_add_mod, Nat.div_add_mod]
          _ = p₁ * K := hSum
      have hdvdSum : p₁ ∣ d₁ * (u % p₁) + d₂ * (v % p₁) + d₃ * (w % p₁) :=
        (Nat.dvd_add_left (dvd_mul_right p₁ _)).mp (hSplitEq.symm ▸ dvd_mul_right p₁ K)
      set m := (d₁ * (u % p₁) + d₂ * (v % p₁) + d₃ * (w % p₁)) / p₁
      have hmMul : p₁ * m = d₁ * (u % p₁) + d₂ * (v % p₁) + d₃ * (w % p₁) :=
        Nat.mul_div_cancel' hdvdSum
      have hEqMul : p₁ * (d₁ * (u / p₁) + d₂ * (v / p₁) + d₃ * (w / p₁) + m) = p₁ * K := by
        calc p₁ * (d₁ * (u / p₁) + d₂ * (v / p₁) + d₃ * (w / p₁) + m)
            = p₁ * m + p₁ * (d₁ * (u / p₁) + d₂ * (v / p₁) + d₃ * (w / p₁)) := by ring
          _ = p₁ * K := by rw [hmMul]; exact hSplitEq
      have hEqDiv := Nat.eq_of_mul_eq_mul_left hp.pos hEqMul
      have hSum' : d₁ * (u / p₁) + d₂ * (v / p₁) + d₃ * (w / p₁) ≤ K :=
        Nat.le_of_add_right_le hEqDiv.le
      have hmLe : m ≤ K := Nat.le_of_add_left_le hEqDiv.le
      have hSumDiv : d₁ * (u / p₁) + d₂ * (v / p₁) + d₃ * (w / p₁) = K - m :=
        Nat.eq_sub_of_add_eq hEqDiv
      have hU1 : (u / p₁) * d₁ ≤ K := by
        rw [mul_comm]
        exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hSum')
      have hU2 : (v / p₁) * d₂ ≤ K := by
        rw [mul_comm]
        exact le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) hSum')
      have hU3 : (w / p₁) * d₃ ≤ K := by
        rw [mul_comm]
        exact le_trans (Nat.le_add_left _ _) hSum'
      refine ⟨(u % p₁, v % p₁, w % p₁), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Ioo.mpr ⟨huModPos, huModLt⟩,
          Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr ⟨hvModPos, hvModLt⟩,
            Finset.mem_Ioo.mpr ⟨hwModPos, hwModLt⟩⟩⟩, hdvdSum⟩
      · dsimp only [inner]; rw [Finset.mem_image]
        refine ⟨(u / p₁, v / p₁, w / p₁), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd₁).mpr hU1)),
          Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd₂).mpr hU2)),
             Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd₃).mpr hU3))⟩⟩,
          hSumDiv, hmLe⟩, ?_⟩
        ext <;> dsimp only <;> rw [Nat.mod_add_div]
    · rintro ⟨⟨r1, r2, r3⟩, hrU, hMemImg⟩
      obtain ⟨hBox, hdvd⟩ := Finset.mem_filter.mp hrU
      obtain ⟨h1, h23'⟩ := Finset.mem_product.mp hBox
      obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23'
      obtain ⟨hr1, _⟩ := Finset.mem_Ioo.mp h1
      obtain ⟨hr2, _⟩ := Finset.mem_Ioo.mp h2
      obtain ⟨hr3, _⟩ := Finset.mem_Ioo.mp h3
      dsimp only [inner] at hMemImg
      obtain ⟨⟨a, b, c⟩, hMemF, hEq⟩ := Finset.mem_image.mp hMemImg
      obtain ⟨_, hSumDiv, hmLe⟩ := Finset.mem_filter.mp hMemF
      dsimp only at hSumDiv hmLe
      obtain ⟨e1, e23⟩ := Prod.ext_iff.mp hEq
      obtain ⟨e2, e3⟩ := Prod.ext_iff.mp e23
      dsimp only at e1 e2 e3
      subst e1; subst e2; subst e3
      have hmMul : p₁ * ((d₁ * r1 + d₂ * r2 + d₃ * r3) / p₁) = d₁ * r1 + d₂ * r2 + d₃ * r3 :=
        Nat.mul_div_cancel' hdvd
      refine ⟨Nat.mul_pos hd₁ (Nat.add_pos_left hr1 _), Nat.mul_pos hd₂ (Nat.add_pos_left hr2 _),
        Nat.mul_pos hd₃ (Nat.add_pos_left hr3 _), ?_, ?_, ?_, ?_,
        dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩
      · calc d₁ * (r1 + p₁ * a) + d₂ * (r2 + p₁ * b) + d₃ * (r3 + p₁ * c)
            = (d₁ * r1 + d₂ * r2 + d₃ * r3) + p₁ * (d₁ * a + d₂ * b + d₃ * c) := by ring
          _ = p₁ * ((d₁ * r1 + d₂ * r2 + d₃ * r3) / p₁) +
              p₁ * (K - (d₁ * r1 + d₂ * r2 + d₃ * r3) / p₁) := by rw [hmMul, hSumDiv]
          _ = p₁ * K := by rw [← mul_add, Nat.add_sub_cancel' hmLe]
      · exact hc₁.mul_left ((hp.coprime_iff_not_dvd.mpr fun hd ↦ by
          have := (Nat.dvd_add_left (dvd_mul_right p₁ a)).mp hd
          have := Nat.le_of_dvd hr1 this; omega).symm)
      · exact hc₂.mul_left ((hp.coprime_iff_not_dvd.mpr fun hd ↦ by
          have := (Nat.dvd_add_left (dvd_mul_right p₁ b)).mp hd
          have := Nat.le_of_dvd hr2 this; omega).symm)
      · exact hc₃.mul_left ((hp.coprime_iff_not_dvd.mpr fun hd ↦ by
          have := (Nat.dvd_add_left (dvd_mul_right p₁ c)).mp hd
          have := Nat.le_of_dvd hr3 this; omega).symm)
  have hDisj : Set.PairwiseDisjoint (U : Set (ℕ × ℕ × ℕ)) inner := by
    intro r₁ hr₁ r₂ hr₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨i, j, k⟩ hMem1 hMem2
    obtain ⟨x₁, _, hEq1⟩ := Finset.mem_image.mp hMem1
    obtain ⟨x₂, _, hEq2⟩ := Finset.mem_image.mp hMem2
    obtain ⟨e1, e23⟩ := Prod.ext_iff.mp (hEq1.trans hEq2.symm)
    obtain ⟨e2, e3⟩ := Prod.ext_iff.mp e23
    have hB1 := Finset.mem_product.mp (Finset.mem_filter.mp hr₁).1
    have hB2 := Finset.mem_product.mp (Finset.mem_filter.mp hr₂).1
    have hB1' := Finset.mem_product.mp hB1.2
    have hB2' := Finset.mem_product.mp hB2.2
    have hr₁Lt := (Finset.mem_Ioo.mp hB1.1).2
    have hr₂Lt := (Finset.mem_Ioo.mp hB2.1).2
    have hr₁Lt2 := (Finset.mem_Ioo.mp hB1'.1).2
    have hr₂Lt2 := (Finset.mem_Ioo.mp hB2'.1).2
    have hr₁Lt3 := (Finset.mem_Ioo.mp hB1'.2).2
    have hr₂Lt3 := (Finset.mem_Ioo.mp hB2'.2).2
    have hu1 : r₁.1 + p₁ * x₁.1 = r₂.1 + p₁ * x₂.1 := Nat.eq_of_mul_eq_mul_left hd₁ e1
    have hu2 : r₁.2.1 + p₁ * x₁.2.1 = r₂.2.1 + p₁ * x₂.2.1 := Nat.eq_of_mul_eq_mul_left hd₂ e2
    have hu3 : r₁.2.2 + p₁ * x₁.2.2 = r₂.2.2 + p₁ * x₂.2.2 := Nat.eq_of_mul_eq_mul_left hd₃ e3
    have hq1 : r₁.1 = r₂.1 := by
      have := congrArg (· % p₁) hu1
      simpa [mul_comm p₁, Nat.mul_add_mod_of_lt hr₁Lt, Nat.mul_add_mod_of_lt hr₂Lt,
        Nat.mod_eq_of_lt hr₁Lt, Nat.mod_eq_of_lt hr₂Lt] using this
    have hq2 : r₁.2.1 = r₂.2.1 := by
      have := congrArg (· % p₁) hu2
      simpa [mul_comm p₁, Nat.mul_add_mod_of_lt hr₁Lt2, Nat.mul_add_mod_of_lt hr₂Lt2,
        Nat.mod_eq_of_lt hr₁Lt2, Nat.mod_eq_of_lt hr₂Lt2] using this
    have hq3 : r₁.2.2 = r₂.2.2 := by
      have := congrArg (· % p₁) hu3
      simpa [mul_comm p₁, Nat.mul_add_mod_of_lt hr₁Lt3, Nat.mul_add_mod_of_lt hr₂Lt3,
        Nat.mod_eq_of_lt hr₁Lt3, Nat.mod_eq_of_lt hr₂Lt3] using this
    exact hne (Prod.ext hq1 (Prod.ext hq2 hq3))
  rw [hBij, Finset.sum_biUnion hDisj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hInj : Set.InjOn
      (fun x : ℕ × ℕ × ℕ ↦ (d₁ * (r.1 + p₁ * x.1), d₂ * (r.2.1 + p₁ * x.2.1),
        d₃ * (r.2.2 + p₁ * x.2.2)))
      ((Finset.range (K / d₁ + 1) ×ˢ Finset.range (K / d₂ + 1) ×ˢ
        Finset.range (K / d₃ + 1)).filter fun x ↦
          d₁ * x.1 + d₂ * x.2.1 + d₃ * x.2.2 = K - (d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2) / p₁ ∧
          (d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2) / p₁ ≤ K) := by
    intro x hx y hy hxy
    obtain ⟨e1, e23⟩ := Prod.ext_iff.mp hxy
    obtain ⟨e2, e3⟩ := Prod.ext_iff.mp e23
    have a1 : x.1 = y.1 := Nat.eq_of_mul_eq_mul_left hp.pos
      (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hd₁ e1))
    have a2 : x.2.1 = y.2.1 := Nat.eq_of_mul_eq_mul_left hp.pos
      (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hd₂ e2))
    have a3 : x.2.2 = y.2.2 := Nat.eq_of_mul_eq_mul_left hp.pos
      (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hd₃ e3))
    exact Prod.ext a1 (Prod.ext a2 a3)
  rw [Finset.sum_image (fun x hx y hy h ↦ hInj hx hy h)]
  have hTerm : ∀ x : ℕ × ℕ × ℕ,
      ((d₁ * (r.1 + p₁ * x.1) : ℕ) : ZMod p₁)⁻¹ *
        ((d₂ * (r.2.1 + p₁ * x.2.1) : ℕ) : ZMod p₁)⁻¹ *
        ((d₃ * (r.2.2 + p₁ * x.2.2) : ℕ) : ZMod p₁)⁻¹ =
      (D : ZMod p₁)⁻¹ * ((r.1 : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹) := by
    intro x
    obtain ⟨h1, h23'⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hr).1
    obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23'
    have cr1 := natCast_coprime_of_lt hp (Finset.mem_Ioo.mp h1).1 (Finset.mem_Ioo.mp h1).2
    have cr2 := natCast_coprime_of_lt hp (Finset.mem_Ioo.mp h2).1 (Finset.mem_Ioo.mp h2).2
    have cr3 := natCast_coprime_of_lt hp (Finset.mem_Ioo.mp h3).1 (Finset.mem_Ioo.mp h3).2
    have ur1 := isUnit_zmod_of_coprime cr1
    have ur2 := isUnit_zmod_of_coprime cr2
    have ur3 := isUnit_zmod_of_coprime cr3
    have hModCast : ∀ (d r₀ x₀ : ℕ),
        ((d * (r₀ + p₁ * x₀) : ℕ) : ZMod p₁) = (d : ZMod p₁) * (r₀ : ZMod p₁) := by
      intro d r₀ x₀
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    rw [hModCast d₁ r.1 x.1, hModCast d₂ r.2.1 x.2.1, hModCast d₃ r.2.2 x.2.2]
    have h1' : ((d₁ : ZMod p₁) * (r.1 : ZMod p₁))⁻¹ = (d₁ : ZMod p₁)⁻¹ * (r.1 : ZMod p₁)⁻¹ :=
      ZMod.inv_eq_of_mul_eq_one p₁ _ _ (by
        calc (d₁ : ZMod p₁) * (r.1 : ZMod p₁) * ((d₁ : ZMod p₁)⁻¹ * (r.1 : ZMod p₁)⁻¹)
            = ((d₁ : ZMod p₁) * (d₁ : ZMod p₁)⁻¹) * ((r.1 : ZMod p₁) * (r.1 : ZMod p₁)⁻¹) := by ring
          _ = 1 := by rw [ZMod.mul_inv_of_unit _ (isUnit_zmod_of_coprime hc₁),
              ZMod.mul_inv_of_unit _ ur1, one_mul])
    have h2' : ((d₂ : ZMod p₁) * (r.2.1 : ZMod p₁))⁻¹ = (d₂ : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ :=
      ZMod.inv_eq_of_mul_eq_one p₁ _ _ (by
        calc (d₂ : ZMod p₁) * (r.2.1 : ZMod p₁) * ((d₂ : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹)
            = ((d₂ : ZMod p₁) * (d₂ : ZMod p₁)⁻¹) *
              ((r.2.1 : ZMod p₁) * (r.2.1 : ZMod p₁)⁻¹) := by ring
          _ = 1 := by rw [ZMod.mul_inv_of_unit _ (isUnit_zmod_of_coprime hc₂),
              ZMod.mul_inv_of_unit _ ur2, one_mul])
    have h3' : ((d₃ : ZMod p₁) * (r.2.2 : ZMod p₁))⁻¹ = (d₃ : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹ :=
      ZMod.inv_eq_of_mul_eq_one p₁ _ _ (by
        calc (d₃ : ZMod p₁) * (r.2.2 : ZMod p₁) * ((d₃ : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹)
            = ((d₃ : ZMod p₁) * (d₃ : ZMod p₁)⁻¹) *
              ((r.2.2 : ZMod p₁) * (r.2.2 : ZMod p₁)⁻¹) := by ring
          _ = 1 := by rw [ZMod.mul_inv_of_unit _ (isUnit_zmod_of_coprime hc₃),
              ZMod.mul_inv_of_unit _ ur3, one_mul])
    have hDInv : (D : ZMod p₁)⁻¹ = (d₁ : ZMod p₁)⁻¹ * (d₂ : ZMod p₁)⁻¹ * (d₃ : ZMod p₁)⁻¹ :=
      ZMod.inv_eq_of_mul_eq_one p₁ _ _ (by
        dsimp only [D]; push_cast
        calc (d₁ : ZMod p₁) * (d₂ : ZMod p₁) * (d₃ : ZMod p₁) *
              ((d₁ : ZMod p₁)⁻¹ * (d₂ : ZMod p₁)⁻¹ * (d₃ : ZMod p₁)⁻¹)
            = ((d₁ : ZMod p₁) * (d₁ : ZMod p₁)⁻¹) * ((d₂ : ZMod p₁) * (d₂ : ZMod p₁)⁻¹) *
              ((d₃ : ZMod p₁) * (d₃ : ZMod p₁)⁻¹) := by ring
          _ = 1 := by rw [ZMod.mul_inv_of_unit _ (isUnit_zmod_of_coprime hc₁),
              ZMod.mul_inv_of_unit _ (isUnit_zmod_of_coprime hc₂),
              ZMod.mul_inv_of_unit _ (isUnit_zmod_of_coprime hc₃), one_mul, one_mul])
    rw [h1', h2', h3', hDInv]; ring
  rw [Finset.sum_congr rfl fun x _ ↦ hTerm x, Finset.sum_const, nsmul_eq_mul,
    ← mul_assoc, mul_comm (_ : ZMod p₁) (D : ZMod p₁)⁻¹, mul_assoc]
  congr 2
  set m := (d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2) / p₁
  by_cases hmK : m ≤ K
  · have hFilter : (Finset.range (K / d₁ + 1) ×ˢ Finset.range (K / d₂ + 1) ×ˢ
        Finset.range (K / d₃ + 1)).filter (fun x ↦
          d₁ * x.1 + d₂ * x.2.1 + d₃ * x.2.2 = K - m ∧ m ≤ K) =
        (Finset.range ((K - m) / d₁ + 1) ×ˢ Finset.range ((K - m) / d₂ + 1) ×ˢ
          Finset.range ((K - m) / d₃ + 1)).filter (fun x ↦
            d₁ * x.1 + d₂ * x.2.1 + d₃ * x.2.2 = K - m) := by
      ext ⟨a, b, c⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ⟨_, hEq, _⟩
        have ha : a * d₁ ≤ K - m := by
          rw [mul_comm]
          exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hEq.le)
        have hb : b * d₂ ≤ K - m := by
          rw [mul_comm]
          exact le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) hEq.le)
        have hc : c * d₃ ≤ K - m := by
          rw [mul_comm]; exact le_trans (Nat.le_add_left _ _) hEq.le
        exact ⟨⟨Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd₁).mpr ha),
          Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd₂).mpr hb),
          Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd₃).mpr hc)⟩, hEq⟩
      · rintro ⟨_, hEq⟩
        have hSub : K - m ≤ K := Nat.sub_le K m
        have ha : a * d₁ ≤ K := by
          rw [mul_comm]
          exact le_trans (Nat.le_add_right _ _)
            (le_trans (Nat.le_add_right _ _) (le_trans hEq.le hSub))
        have hb : b * d₂ ≤ K := by
          rw [mul_comm]
          exact le_trans (Nat.le_add_left _ _)
            (le_trans (Nat.le_add_right _ _) (le_trans hEq.le hSub))
        have hc : c * d₃ ≤ K := by
          rw [mul_comm]; exact le_trans (Nat.le_add_left _ _) (le_trans hEq.le hSub)
        exact ⟨⟨Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd₁).mpr ha),
          Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd₂).mpr hb),
          Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd₃).mpr hc)⟩, hEq, hmK⟩
    rw [hFilter]
    have hCnt : countAbcZ d₁ d₂ d₃ ((K : ℤ) - m) = countAbc d₁ d₂ d₃ (K - m) := by
      rw [countAbcZ_def]; split_ifs with hlt
      · omega
      · congr 1; omega
    rw [hCnt, countAbc_def]
  · have hEmpty : (Finset.range (K / d₁ + 1) ×ˢ Finset.range (K / d₂ + 1) ×ˢ
        Finset.range (K / d₃ + 1)).filter (fun x ↦
          d₁ * x.1 + d₂ * x.2.1 + d₃ * x.2.2 = K - m ∧ m ≤ K) = ∅ := by
      ext x; simp [hmK]
    have hCnt0 : countAbcZ d₁ d₂ d₃ ((K : ℤ) - m) = 0 := by
      rw [countAbcZ_def]; split_ifs with hlt
      · rfl
      · omega
    rw [hEmpty, Finset.card_empty, hCnt0]

private lemma zmod_sum_inv_refl_zero {p₁ d₁ d₂ d₃ : ℕ} (hp : p₁.Prime) (hodd : Odd p₁) :
    ∑ r ∈ (Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁).filter
        (fun r ↦ p₁ ∣ d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2),
      ((r.1 : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹) = 0 := by
  have hp3 : 3 ≤ p₁ := three_le_of_prime_of_odd hp hodd
  set U := (Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁).filter
    fun r ↦ p₁ ∣ d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2
  have hNeg : (∑ r ∈ U, ((r.1 : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹)) =
      -∑ r ∈ U, ((r.1 : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij' (fun r _ ↦ (p₁ - r.1, p₁ - r.2.1, p₁ - r.2.2))
      (fun r _ ↦ (p₁ - r.1, p₁ - r.2.1, p₁ - r.2.2))
      (fun r hr ↦ ?_) (fun r hr ↦ ?_) (fun r hr ↦ ?_) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · obtain ⟨hBox, hd⟩ := Finset.mem_filter.mp hr
      obtain ⟨h1, h23'⟩ := Finset.mem_product.mp hBox
      obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23'
      rw [Finset.mem_Ioo] at h1 h2 h3
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr
          ⟨by dsimp only; omega, by dsimp only; omega⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩,
          Finset.mem_Ioo.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
      dsimp only
      push_cast [h1.2.le, h2.2.le, h3.2.le] at hd ⊢
      rw [ZMod.natCast_self]
      linear_combination -hd
    · obtain ⟨hBox, hd⟩ := Finset.mem_filter.mp hr
      obtain ⟨h1, h23'⟩ := Finset.mem_product.mp hBox
      obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23'
      rw [Finset.mem_Ioo] at h1 h2 h3
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr
          ⟨by dsimp only; omega, by dsimp only; omega⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩,
          Finset.mem_Ioo.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
      dsimp only
      push_cast [h1.2.le, h2.2.le, h3.2.le] at hd ⊢
      rw [ZMod.natCast_self]
      linear_combination -hd
    · obtain ⟨hBox, _⟩ := Finset.mem_filter.mp hr
      obtain ⟨h1, h23'⟩ := Finset.mem_product.mp hBox
      obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23'
      rw [Finset.mem_Ioo] at h1 h2 h3
      ext <;> dsimp only <;> omega
    · obtain ⟨hBox, _⟩ := Finset.mem_filter.mp hr
      obtain ⟨h1, h23'⟩ := Finset.mem_product.mp hBox
      obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23'
      rw [Finset.mem_Ioo] at h1 h2 h3
      ext <;> dsimp only <;> omega
    · obtain ⟨hBox, _⟩ := Finset.mem_filter.mp hr
      obtain ⟨h1, h23'⟩ := Finset.mem_product.mp hBox
      obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23'
      rw [Finset.mem_Ioo] at h1 h2 h3
      have hSub : ∀ {x : ℕ}, 0 < x → x < p₁ → ((p₁ - x : ℕ) : ZMod p₁)⁻¹ = -(x : ZMod p₁)⁻¹ := by
        intro x hx0 hxp
        have hxC := natCast_coprime_of_lt hp hx0 hxp
        refine ZMod.inv_eq_of_mul_eq_one p₁ _ _ ?_
        rw [Nat.cast_sub hxp.le, ZMod.natCast_self, zero_sub, neg_mul_neg,
          ZMod.mul_inv_of_unit _ (isUnit_zmod_of_coprime hxC)]
      rw [hSub h1.1 h1.2, hSub h2.1 h2.2, hSub h3.1 h3.2]; ring
  have hu2 := isUnit_zmod_of_coprime (natCast_coprime_of_lt (k := 2) hp (by decide) (by omega))
  exact hu2.mul_left_cancel (by
    rw [mul_zero, Nat.cast_ofNat, show (2 : ZMod p₁) = 1 + 1 by ring, add_mul, one_mul]
    conv_lhs => rhs; rw [hNeg]
    ring)

private lemma zmod_sum_mod_carry_eq {p₁ d₁ d₂ d₃ : ℕ} (hp : p₁.Prime) (hodd : Odd p₁)
    (hc₁ : d₁.Coprime p₁) (hc₂ : d₂.Coprime p₁) (hc₃ : d₃.Coprime p₁) :
    (∑ r ∈ (Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁).filter
        (fun r ↦ p₁ ∣ d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2),
      ((((d₁ * r.1) % p₁ + (d₂ * r.2.1) % p₁ + (d₃ * r.2.2) % p₁) / p₁ : ℕ) : ZMod p₁) *
        ((r.1 : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹)) =
      Rat.zmodOf p₁ (2 * ((d₁ * d₂ * d₃ : ℕ) : ℚ) * bernoulli (p₁ - 3)) := by
  have : Fact p₁.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p₁ := three_le_of_prime_of_odd hp hodd
  set D := d₁ * d₂ * d₃
  set U := (Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁).filter
    fun r ↦ p₁ ∣ d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2
  set V := (Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁).filter fun x ↦
    p₁ ∣ x.1 + x.2.1 + x.2.2
  have hModCop : ∀ {d r₀ : ℕ}, d.Coprime p₁ → 0 < r₀ → r₀ < p₁ →
      0 < (d * r₀) % p₁ ∧ (d * r₀) % p₁ < p₁ := fun {d r₀} cd hr0 hrp ↦ by
    have hndvd : ¬ p₁ ∣ d * r₀ := fun hd ↦ by
      rcases hp.dvd_mul.mp hd with hpd | hpr
      · exact hp.coprime_iff_not_dvd.mp cd.symm hpd
      · have := Nat.le_of_dvd hr0 hpr; omega
    exact ⟨Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0), Nat.mod_lt _ hp.pos⟩
  have hBijUV : ∑ r ∈ U,
      ((((d₁ * r.1) % p₁ + (d₂ * r.2.1) % p₁ + (d₃ * r.2.2) % p₁) / p₁ : ℕ) : ZMod p₁) *
        ((r.1 : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹) =
      (D : ZMod p₁) * ∑ x ∈ V, (((x.1 + x.2.1 + x.2.2) / p₁ : ℕ) : ZMod p₁) *
        ((x.1 : ZMod p₁)⁻¹ * (x.2.1 : ZMod p₁)⁻¹ * (x.2.2 : ZMod p₁)⁻¹) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij'
      (fun r _ ↦ ((d₁ * r.1) % p₁, (d₂ * r.2.1) % p₁, (d₃ * r.2.2) % p₁))
      (fun x _ ↦ (((d₁ : ZMod p₁)⁻¹ * (x.1 : ZMod p₁)).val,
        ((d₂ : ZMod p₁)⁻¹ * (x.2.1 : ZMod p₁)).val,
        ((d₃ : ZMod p₁)⁻¹ * (x.2.2 : ZMod p₁)).val))
      (fun r hr ↦ ?_) (fun x hx ↦ ?_) (fun r hr ↦ ?_) (fun x hx ↦ ?_) (fun r hr ↦ ?_)
    · obtain ⟨hBox, hd⟩ := Finset.mem_filter.mp hr
      obtain ⟨h1, h23'⟩ := Finset.mem_product.mp hBox
      obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23'
      rw [Finset.mem_Ioo] at h1 h2 h3
      obtain ⟨m1, m1p⟩ := hModCop hc₁ h1.1 h1.2
      obtain ⟨m2, m2p⟩ := hModCop hc₂ h2.1 h2.2
      obtain ⟨m3, m3p⟩ := hModCop hc₃ h3.1 h3.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr ⟨m1, m1p⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr ⟨m2, m2p⟩,
          Finset.mem_Ioo.mpr ⟨m3, m3p⟩⟩⟩, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
      push_cast at hd ⊢
      simpa only [ZMod.natCast_mod, Nat.cast_mul] using hd
    · obtain ⟨hBox, hd⟩ := Finset.mem_filter.mp hx
      obtain ⟨h1, h23'⟩ := Finset.mem_product.mp hBox
      obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23'
      rw [Finset.mem_Ioo] at h1 h2 h3
      have u1 := isUnit_zmod_of_coprime hc₁
      have u2 := isUnit_zmod_of_coprime hc₂
      have u3 := isUnit_zmod_of_coprime hc₃
      have hx1 : (x.1 : ZMod p₁) ≠ 0 := fun h0 ↦ by
        have := (ZMod.natCast_eq_zero_iff x.1 p₁).mp h0
        have := Nat.le_of_dvd h1.1 this; omega
      have hx2 : (x.2.1 : ZMod p₁) ≠ 0 := fun h0 ↦ by
        have := (ZMod.natCast_eq_zero_iff x.2.1 p₁).mp h0
        have := Nat.le_of_dvd h2.1 this; omega
      have hx3 : (x.2.2 : ZMod p₁) ≠ 0 := fun h0 ↦ by
        have := (ZMod.natCast_eq_zero_iff x.2.2 p₁).mp h0
        have := Nat.le_of_dvd h3.1 this; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Ioo.mpr ⟨ZMod.val_pos.mpr (mul_ne_zero u1.inv.ne_zero hx1), ZMod.val_lt _⟩,
        Finset.mem_product.mpr
          ⟨Finset.mem_Ioo.mpr ⟨ZMod.val_pos.mpr (mul_ne_zero u2.inv.ne_zero hx2), ZMod.val_lt _⟩,
           Finset.mem_Ioo.mpr ⟨ZMod.val_pos.mpr (mul_ne_zero u3.inv.ne_zero hx3), ZMod.val_lt _⟩⟩⟩,
        ?_⟩
      rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
      push_cast; simp only [ZMod.natCast_zmod_val]
      calc (d₁ : ZMod p₁) * ((d₁ : ZMod p₁)⁻¹ * (x.1 : ZMod p₁)) +
            (d₂ : ZMod p₁) * ((d₂ : ZMod p₁)⁻¹ * (x.2.1 : ZMod p₁)) +
            (d₃ : ZMod p₁) * ((d₃ : ZMod p₁)⁻¹ * (x.2.2 : ZMod p₁))
          = ((d₁ : ZMod p₁) * (d₁ : ZMod p₁)⁻¹) * (x.1 : ZMod p₁) +
            ((d₂ : ZMod p₁) * (d₂ : ZMod p₁)⁻¹) * (x.2.1 : ZMod p₁) +
            ((d₃ : ZMod p₁) * (d₃ : ZMod p₁)⁻¹) * (x.2.2 : ZMod p₁) := by ring
        _ = (x.1 : ZMod p₁) + (x.2.1 : ZMod p₁) + (x.2.2 : ZMod p₁) := by
            rw [ZMod.mul_inv_of_unit _ u1, ZMod.mul_inv_of_unit _ u2, ZMod.mul_inv_of_unit _ u3]
            ring
        _ = 0 := by simpa using hd
    · obtain ⟨hBox, _⟩ := Finset.mem_filter.mp hr
      obtain ⟨h1, h23'⟩ := Finset.mem_product.mp hBox
      obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23'
      rw [Finset.mem_Ioo] at h1 h2 h3
      have u1 := isUnit_zmod_of_coprime hc₁
      have u2 := isUnit_zmod_of_coprime hc₂
      have u3 := isUnit_zmod_of_coprime hc₃
      have hEq : ∀ (d r₀ : ℕ), IsUnit (d : ZMod p₁) → r₀ < p₁ →
          ((d : ZMod p₁)⁻¹ * (((d * r₀) % p₁ : ℕ) : ZMod p₁)).val = r₀ := fun d r₀ ud hrp ↦ by
        have hZ : (d : ZMod p₁)⁻¹ * (((d * r₀) % p₁ : ℕ) : ZMod p₁) = (r₀ : ZMod p₁) := by
          rw [ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc, ZMod.inv_mul_of_unit _ ud, one_mul]
        rw [hZ, ZMod.val_natCast_of_lt hrp]
      exact Prod.ext (hEq d₁ r.1 u1 h1.2) (Prod.ext (hEq d₂ r.2.1 u2 h2.2) (hEq d₃ r.2.2 u3 h3.2))
    · obtain ⟨hBox, _⟩ := Finset.mem_filter.mp hx
      obtain ⟨h1, h23'⟩ := Finset.mem_product.mp hBox
      obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23'
      rw [Finset.mem_Ioo] at h1 h2 h3
      have u1 := isUnit_zmod_of_coprime hc₁
      have u2 := isUnit_zmod_of_coprime hc₂
      have u3 := isUnit_zmod_of_coprime hc₃
      have hEq : ∀ (d x₀ : ℕ), IsUnit (d : ZMod p₁) → x₀ < p₁ →
          (d * ((d : ZMod p₁)⁻¹ * (x₀ : ZMod p₁)).val) % p₁ = x₀ := fun d x₀ ud hxp ↦ by
        have hZ : ((d * ((d : ZMod p₁)⁻¹ * (x₀ : ZMod p₁)).val : ℕ) : ZMod p₁) =
            (x₀ : ZMod p₁) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc, ZMod.mul_inv_of_unit _ ud, one_mul]
        have hVal := congrArg ZMod.val hZ
        rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hxp] at hVal
      exact Prod.ext (hEq d₁ x.1 u1 h1.2) (Prod.ext (hEq d₂ x.2.1 u2 h2.2) (hEq d₃ x.2.2 u3 h3.2))
    · obtain ⟨hBox, _⟩ := Finset.mem_filter.mp hr
      obtain ⟨h1, h23'⟩ := Finset.mem_product.mp hBox
      obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23'
      rw [Finset.mem_Ioo] at h1 h2 h3
      have u1 := isUnit_zmod_of_coprime hc₁
      have u2 := isUnit_zmod_of_coprime hc₂
      have u3 := isUnit_zmod_of_coprime hc₃
      have hInv : ∀ (d r₀ : ℕ), IsUnit (d : ZMod p₁) → 0 < r₀ → r₀ < p₁ →
          (d : ZMod p₁) * (((d * r₀) % p₁ : ℕ) : ZMod p₁)⁻¹ = (r₀ : ZMod p₁)⁻¹ :=
        fun d r₀ ud hr0 hrp ↦ by
          have ur := isUnit_zmod_of_coprime (natCast_coprime_of_lt hp hr0 hrp)
          rw [ZMod.natCast_mod, Nat.cast_mul]
          have hEq : ((d : ZMod p₁) * (r₀ : ZMod p₁))⁻¹ = (d : ZMod p₁)⁻¹ * (r₀ : ZMod p₁)⁻¹ :=
            ZMod.inv_eq_of_mul_eq_one p₁ _ _ (by
              calc (d : ZMod p₁) * (r₀ : ZMod p₁) * ((d : ZMod p₁)⁻¹ * (r₀ : ZMod p₁)⁻¹)
                  = ((d : ZMod p₁) * (d : ZMod p₁)⁻¹) *
                    ((r₀ : ZMod p₁) * (r₀ : ZMod p₁)⁻¹) := by ring
                _ = 1 := by rw [ZMod.mul_inv_of_unit _ ud, ZMod.mul_inv_of_unit _ ur, one_mul])
          rw [hEq, ← mul_assoc, ZMod.mul_inv_of_unit _ ud, one_mul]
      dsimp only [D]; push_cast
      calc ((((d₁ * r.1) % p₁ + (d₂ * r.2.1) % p₁ + (d₃ * r.2.2) % p₁) / p₁ : ℕ) : ZMod p₁) *
            ((r.1 : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹)
          = ((((d₁ * r.1) % p₁ + (d₂ * r.2.1) % p₁ + (d₃ * r.2.2) % p₁) / p₁ : ℕ) : ZMod p₁) *
            (((d₁ : ZMod p₁) * (((d₁ * r.1) % p₁ : ℕ) : ZMod p₁)⁻¹) *
              ((d₂ : ZMod p₁) * (((d₂ * r.2.1) % p₁ : ℕ) : ZMod p₁)⁻¹) *
              ((d₃ : ZMod p₁) * (((d₃ * r.2.2) % p₁ : ℕ) : ZMod p₁)⁻¹)) := by
            rw [hInv d₁ r.1 u1 h1.1 h1.2, hInv d₂ r.2.1 u2 h2.1 h2.2,
              hInv d₃ r.2.2 u3 h3.1 h3.2]
        _ = _ := by ring
  rw [hBijUV]
  have hVPart : V = zTriples p₁ ∪
      ((zTriples p₁).image fun x ↦ (p₁ - x.1, p₁ - x.2.1, p₁ - x.2.2)) := by
    ext ⟨x1, x2, x3⟩
    simp only [V, mem_zTriples, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Ioo, Finset.mem_image, Prod.ext_iff]
    constructor
    · rintro ⟨⟨⟨h1, h1p⟩, ⟨h2, h2p⟩, ⟨h3, h3p⟩⟩, hd⟩
      obtain ⟨k, hk⟩ := hd
      rw [mul_comm p₁ k] at hk
      have hkCases : k = 1 ∨ k = 2 := by
        have hk0 : 0 < k * p₁ := by rw [← hk]; omega
        have hkLt : k * p₁ < 3 * p₁ := by rw [← hk]; omega
        have hkPos : 0 < k := Nat.pos_of_mul_pos_right hk0
        have hk3 : k < 3 := Nat.lt_of_mul_lt_mul_right hkLt
        omega
      rcases hkCases with rfl | rfl
      · left
        refine ⟨h1, h2, h3, by omega, natCast_coprime_of_lt hp h1 h1p,
          natCast_coprime_of_lt hp h2 h2p, natCast_coprime_of_lt hp h3 h3p⟩
      · right
        let y1 := p₁ - x1
        let y2 := p₁ - x2
        let y3 := p₁ - x3
        have hy1 : 0 < y1 := by omega
        have hy2 : 0 < y2 := by omega
        have hy3 : 0 < y3 := by omega
        have hy1p : y1 < p₁ := by omega
        have hy2p : y2 < p₁ := by omega
        have hy3p : y3 < p₁ := by omega
        have hySum : y1 + y2 + y3 = p₁ := by dsimp only [y1, y2, y3]; omega
        refine ⟨(y1, y2, y3), ⟨hy1, hy2, hy3, hySum,
          natCast_coprime_of_lt hp hy1 hy1p,
          natCast_coprime_of_lt hp hy2 hy2p,
          natCast_coprime_of_lt hp hy3 hy3p⟩, ?_⟩
        exact ⟨by dsimp only [y1]; omega, by dsimp only [y2]; omega, by dsimp only [y3]; omega⟩
    · rintro (⟨h1, h2, h3, hS, c1, c2, c3⟩ | ⟨y, ⟨hy1, hy2, hy3, hSy, _⟩, e1, e2, e3⟩)
      · exact ⟨⟨⟨h1, by omega⟩, ⟨h2, by omega⟩, ⟨h3, by omega⟩⟩, ⟨1, by omega⟩⟩
      · obtain ⟨y1, y2, y3⟩ := y
        dsimp only at hy1 hy2 hy3 hSy e1 e2 e3
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨2, by omega⟩⟩
  have hVDisj : Disjoint (zTriples p₁)
      ((zTriples p₁).image fun x ↦ (p₁ - x.1, p₁ - x.2.1, p₁ - x.2.2)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨y, hy, hEq⟩ := Finset.mem_image.mp hx2
    have hS1 := (mem_zTriples.mp hx1).2.2.2.1
    have hS2 := (mem_zTriples.mp hy).2.2.2.1
    have hy1 := (mem_zTriples.mp hy).1
    have hy2 := (mem_zTriples.mp hy).2.1
    have hy3 := (mem_zTriples.mp hy).2.2.1
    obtain ⟨e1, e23'⟩ := Prod.ext_iff.mp hEq
    obtain ⟨e2, e3⟩ := Prod.ext_iff.mp e23'
    dsimp only at e1 e2 e3
    omega
  have hInjRefl : Set.InjOn (fun x : ℕ × ℕ × ℕ ↦ (p₁ - x.1, p₁ - x.2.1, p₁ - x.2.2))
      (zTriples p₁) := by
    intro x hx y hy hEq
    have hxS := (mem_zTriples.mp hx).2.2.2.1
    have hyS := (mem_zTriples.mp hy).2.2.2.1
    obtain ⟨e1, e23'⟩ := Prod.ext_iff.mp hEq
    obtain ⟨e2, e3⟩ := Prod.ext_iff.mp e23'
    dsimp only at e1 e2 e3
    ext <;> omega
  rw [hVPart, Finset.sum_union hVDisj, Finset.sum_image (fun x hx y hy h ↦ hInjRefl hx hy h)]
  have hTriples : divZTriples p₁ p₁ 1 1 1 = zTriples p₁ := by
    ext ⟨i, j, k⟩; simp [mem_divZTriples, mem_zTriples]
  have hZSum1 : ∑ x ∈ zTriples p₁, (((x.1 + x.2.1 + x.2.2) / p₁ : ℕ) : ZMod p₁) *
        ((x.1 : ZMod p₁)⁻¹ * (x.2.1 : ZMod p₁)⁻¹ * (x.2.2 : ZMod p₁)⁻¹) =
      Rat.zmodOf p₁ (zSum p₁) := by
    have hZ : Rat.zmodOf p₁ (zSum p₁) = ∑ x ∈ zTriples p₁,
        (x.1 : ZMod p₁)⁻¹ * (x.2.1 : ZMod p₁)⁻¹ * (x.2.2 : ZMod p₁)⁻¹ := by
      have h1 := zmodOf_divZSum p₁ p₁ 1 1 1 1
      rwa [pow_one, divZSum_one_one_one, ← zSum_eq_restrictedZSum, hTriples] at h1
    rw [hZ]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hS := (mem_zTriples.mp hx).2.2.2.1
    rw [hS, Nat.div_self hp.pos, Nat.cast_one, one_mul]
  have hZSum2 : ∑ x ∈ zTriples p₁,
        (((p₁ - x.1 + (p₁ - x.2.1) + (p₁ - x.2.2)) / p₁ : ℕ) : ZMod p₁) *
          (((p₁ - x.1 : ℕ) : ZMod p₁)⁻¹ * ((p₁ - x.2.1 : ℕ) : ZMod p₁)⁻¹ *
            ((p₁ - x.2.2 : ℕ) : ZMod p₁)⁻¹) =
      -2 * Rat.zmodOf p₁ (zSum p₁) := by
    have hZ : Rat.zmodOf p₁ (zSum p₁) = ∑ x ∈ zTriples p₁,
        (x.1 : ZMod p₁)⁻¹ * (x.2.1 : ZMod p₁)⁻¹ * (x.2.2 : ZMod p₁)⁻¹ := by
      have h1 := zmodOf_divZSum p₁ p₁ 1 1 1 1
      rwa [pow_one, divZSum_one_one_one, ← zSum_eq_restrictedZSum, hTriples] at h1
    rw [hZ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨hx1, hx2, hx3, hS, c1, c2, c3⟩ := mem_zTriples.mp hx
    have h2p : p₁ - x.1 + (p₁ - x.2.1) + (p₁ - x.2.2) = 2 * p₁ := by omega
    rw [h2p, Nat.mul_div_left 2 hp.pos]
    have hSubInv : ∀ {y : ℕ}, 0 < y → y < p₁ → ((p₁ - y : ℕ) : ZMod p₁)⁻¹ = -(y : ZMod p₁)⁻¹ := by
      intro y hy0 hyp
      have hxC := natCast_coprime_of_lt hp hy0 hyp
      refine ZMod.inv_eq_of_mul_eq_one p₁ _ _ ?_
      rw [Nat.cast_sub hyp.le, ZMod.natCast_self, zero_sub, neg_mul_neg,
        ZMod.mul_inv_of_unit _ (isUnit_zmod_of_coprime hxC)]
    rw [hSubInv hx1 (by omega), hSubInv hx2 (by omega), hSubInv hx3 (by omega)]
    push_cast; ring
  have hZhao : Rat.zmodOf p₁ (zSum p₁) = -2 * Rat.zmodOf p₁ (bernoulli (p₁ - 3)) := by
    have hz := zSum_prime_modEq_bernoulli hp hp3
    have hInt1 := isModIntegral_zSum (dvd_refl p₁)
    have hInt2 : Rat.IsModIntegral p₁ (-2 * bernoulli (p₁ - 3)) :=
      (Rat.isModIntegral_natCast p₁ 2).neg.mul (isModIntegral_bernoulli_sub_three hp hodd)
    rw [Rat.qModEq_iff_zmodOf_eq hInt1 hInt2] at hz
    rw [hz, show (-2 : ℚ) = ((-2 : ℤ) : ℚ) by rfl,
      zmodOf_mul (Rat.isModIntegral_intCast p₁ (-2)) (isModIntegral_bernoulli_sub_three hp hodd),
      Rat.zmodOf_intCast]
    push_cast; rfl
  rw [hZSum1, hZSum2, hZhao]
  have h2D : Rat.zmodOf p₁ (2 * (D : ℚ) * bernoulli (p₁ - 3)) =
      2 * (D : ZMod p₁) * Rat.zmodOf p₁ (bernoulli (p₁ - 3)) := by
    rw [show (2 : ℚ) * (D : ℚ) = (((2 * D : ℕ) : ℚ)) by push_cast; rfl,
      zmodOf_mul (Rat.isModIntegral_natCast p₁ (2 * D))
        (isModIntegral_bernoulli_sub_three hp hodd),
      Rat.zmodOf_natCast]
    push_cast; rfl
  rw [h2D]; ring

/-- **Mod-$p_1$ weighted triple sum congruence**: for any odd prime $p_1 \ge 3$, positive
pairwise coprime $d_1, d_2, d_3$ coprime to $p_1$, and $K$ divisible by $d_1 d_2 d_3$,
$$\mathrm{divZSum}(p_1 K, p_1, d_1, d_2, d_3) \equiv
  -2 K \frac{d_1^2 d_2^2 + d_2^2 d_3^2 + d_3^2 d_1^2}{3 d_1^3 d_2^3 d_3^3} B_{p_1 - 3}
  \pmod{p_1}.$$ -/
theorem divZSum_prime_modEq_bernoulli {p₁ K d₁ d₂ d₃ : ℕ} (hp : p₁.Prime) (hodd : Odd p₁)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (h12 : d₁.Coprime d₂) (h23 : d₂.Coprime d₃) (h13 : d₁.Coprime d₃)
    (hc₁ : d₁.Coprime p₁) (hc₂ : d₂.Coprime p₁) (hc₃ : d₃.Coprime p₁)
    (hKdvd : d₁ * d₂ * d₃ ∣ K) :
    Rat.QModEq p₁ (divZSum (p₁ * K) p₁ d₁ d₂ d₃)
      (-2 * (K : ℚ) *
        (((d₁ : ℚ) ^ 2 * (d₂ : ℚ) ^ 2 + (d₂ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2 +
          (d₃ : ℚ) ^ 2 * (d₁ : ℚ) ^ 2) / (3 * ((d₁ : ℚ) * (d₂ : ℚ) * (d₃ : ℚ)) ^ 3)) *
        bernoulli (p₁ - 3)) := by
  have : Fact p₁.Prime := ⟨hp⟩
  set D := d₁ * d₂ * d₃
  have hDPos : 0 < D := mul_pos (mul_pos hd₁ hd₂) hd₃
  rcases eq_or_ne K 0 with rfl | hK0
  · simp [divZSum_def, divZTriples_def, restrictedZTriples_def]
  obtain ⟨Q, hKQ⟩ := hKdvd
  have hQPos : 1 ≤ Q := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hKQ
    exact hK0 hKQ
  have hIntL : Rat.IsModIntegral p₁ (divZSum (p₁ * K) p₁ d₁ d₂ d₃) := by
    simpa [pow_one] using isModIntegral_divZSum (p₁ * K) p₁ d₁ d₂ d₃ 1
  have hIntR := isModIntegral_weighted_triple_rhs (K := K) hp hodd hd₁ hd₂ hd₃ hc₁ hc₂ hc₃
  rw [Rat.qModEq_iff_zmodOf_eq hIntL hIntR]
  have hLZ : Rat.zmodOf p₁ (divZSum (p₁ * K) p₁ d₁ d₂ d₃) =
      ∑ t ∈ divZTriples (p₁ * K) p₁ d₁ d₂ d₃,
        (t.1 : ZMod p₁)⁻¹ * (t.2.1 : ZMod p₁)⁻¹ * (t.2.2 : ZMod p₁)⁻¹ := by
    have h1 := zmodOf_divZSum (p₁ * K) p₁ d₁ d₂ d₃ 1
    rw [pow_one] at h1
    exact h1
  rw [hLZ, zmodOf_divZSum_group hp hd₁ hd₂ hd₃ hc₁ hc₂ hc₃]
  set U := (Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁).filter fun r ↦
    p₁ ∣ d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2
  have hdvdU : ∀ r ∈ U, 1 ≤ (d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2) / p₁ ∧
      (d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2) / p₁ ≤ d₁ + d₂ + d₃ - 1 := fun r hr ↦ by
    obtain ⟨hBox, hd⟩ := Finset.mem_filter.mp hr
    obtain ⟨h1, h23'⟩ := Finset.mem_product.mp hBox
    obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23'
    rw [Finset.mem_Ioo] at h1 h2 h3
    have hPos : 0 < d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2 := by nlinarith
    have hMax : d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2 + (d₁ + d₂ + d₃) ≤ p₁ * (d₁ + d₂ + d₃) := by
      have h1' : r.1 + 1 ≤ p₁ := by omega
      have h2' : r.2.1 + 1 ≤ p₁ := by omega
      have h3' : r.2.2 + 1 ≤ p₁ := by omega
      calc d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2 + (d₁ + d₂ + d₃)
          = d₁ * (r.1 + 1) + d₂ * (r.2.1 + 1) + d₃ * (r.2.2 + 1) := by ring
        _ ≤ d₁ * p₁ + d₂ * p₁ + d₃ * p₁ := by nlinarith
        _ = p₁ * (d₁ + d₂ + d₃) := by ring
    have hMul : p₁ * ((d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2) / p₁) =
        d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2 := Nat.mul_div_cancel' hd
    have h1' : 1 ≤ (d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2) / p₁ := by nlinarith
    have h3' : p₁ * ((d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2) / p₁) < p₁ * (d₁ + d₂ + d₃) := by
      have : 0 < d₁ + d₂ + d₃ := by omega
      omega
    have := Nat.lt_of_mul_lt_mul_left h3'
    omega
  have hLinear : ∀ r ∈ U,
      (countAbcZ d₁ d₂ d₃ ((K : ℤ) - ((d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2) / p₁ : ℕ)) : ZMod p₁) =
        ((Q.choose 2 * D : ℕ) : ZMod p₁) +
          ((Q : ZMod p₁) * ((D + (d₁ + d₂ + d₃) : ℕ) : ZMod p₁)) * (2 : ZMod p₁)⁻¹ -
          (Q : ZMod p₁) * (((d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2) / p₁ : ℕ) : ZMod p₁) := by
    intro r hr
    obtain ⟨hm1, hmLt⟩ := hdvdU r hr
    set m := (d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2) / p₁
    have hMul := countAbcZ_mul_sub_eq hd₁ hd₂ hd₃ h23 h13 hQPos hm1 hmLt
    have hTwo := two_mul_countAbcZ_sub_eq hd₁ hd₂ hd₃ h12 h23 h13 hm1 hmLt
    have h2C : (2 : ℕ).Coprime p₁ :=
      natCast_coprime_of_lt (k := 2) hp (by decide)
        (by have := three_le_of_prime_of_odd hp hodd; omega)
    have hZ : (2 : ZMod p₁) * (countAbcZ d₁ d₂ d₃ ((K : ℤ) - m) : ZMod p₁) =
        (2 : ZMod p₁) * (((Q.choose 2 * D : ℕ) : ZMod p₁) +
          ((Q : ZMod p₁) * ((D + (d₁ + d₂ + d₃) : ℕ) : ZMod p₁)) * (2 : ZMod p₁)⁻¹ -
          (Q : ZMod p₁) * (m : ZMod p₁)) := by
      have h1 : ((countAbcZ d₁ d₂ d₃ ((Q * D : ℤ) - m) : ℤ) : ZMod p₁) =
          ((Q.choose 2 * D : ℕ) : ZMod p₁) +
            (Q : ZMod p₁) * ((countAbcZ d₁ d₂ d₃ ((D : ℤ) - m) : ℤ) : ZMod p₁) := by
        have := congrArg (fun x : ℤ ↦ (x : ZMod p₁)) hMul
        dsimp only [D]; push_cast at this ⊢; exact this
      have h2 : (2 : ZMod p₁) * ((countAbcZ d₁ d₂ d₃ ((D : ℤ) - m) : ℤ) : ZMod p₁) =
          ((D + (d₁ + d₂ + d₃) : ℕ) : ZMod p₁) - 2 * (m : ZMod p₁) := by
        have := congrArg (fun x : ℤ ↦ (x : ZMod p₁)) hTwo
        dsimp only [D]; push_cast at this ⊢; exact this
      have hKQZ : (K : ℤ) = (Q : ℤ) * (D : ℤ) := by
        exact_mod_cast hKQ.trans (mul_comm D Q)
      rw [hKQZ]
      have hZ1 : (2 : ZMod p₁) * ((countAbcZ d₁ d₂ d₃ ((Q : ℤ) * (D : ℤ) - m) : ℤ) : ZMod p₁) =
          (2 : ZMod p₁) * ((Q.choose 2 * D : ℕ) : ZMod p₁) +
            (Q : ZMod p₁) * (2 * ((countAbcZ d₁ d₂ d₃ ((D : ℤ) - m) : ℤ) : ZMod p₁)) := by
        rw [h1]; ring
      rw [h2] at hZ1
      have hCast : ((countAbcZ d₁ d₂ d₃ ((Q : ℤ) * (D : ℤ) - m) : ℕ) : ZMod p₁) =
          ((countAbcZ d₁ d₂ d₃ ((Q : ℤ) * (D : ℤ) - m) : ℤ) : ZMod p₁) := by simp
      rw [hCast, hZ1]
      have h2Inv : (2 : ZMod p₁) * (2 : ZMod p₁)⁻¹ = 1 :=
        ZMod.mul_inv_of_unit 2 (isUnit_zmod_of_coprime h2C)
      calc (2 : ZMod p₁) * ((Q.choose 2 * D : ℕ) : ZMod p₁) +
            (Q : ZMod p₁) * (((D + (d₁ + d₂ + d₃) : ℕ) : ZMod p₁) - 2 * (m : ZMod p₁))
          = (2 : ZMod p₁) * ((Q.choose 2 * D : ℕ) : ZMod p₁) +
              (Q : ZMod p₁) * ((D + (d₁ + d₂ + d₃) : ℕ) : ZMod p₁) *
                ((2 : ZMod p₁) * (2 : ZMod p₁)⁻¹) -
              (2 : ZMod p₁) * ((Q : ZMod p₁) * (m : ZMod p₁)) := by rw [h2Inv]; ring
        _ = _ := by ring
    exact (isUnit_zmod_of_coprime h2C).mul_left_cancel hZ
  have hReflZero : ∑ r ∈ U, ((r.1 : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹) = 0 :=
    zmod_sum_inv_refl_zero hp hodd
  have hConstDrop : (∑ r ∈ U,
      (countAbcZ d₁ d₂ d₃ ((K : ℤ) - ((d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2) / p₁ : ℕ)) : ZMod p₁) *
        ((r.1 : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹)) =
      -(Q : ZMod p₁) * ∑ r ∈ U,
        (((d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2) / p₁ : ℕ) : ZMod p₁) *
          ((r.1 : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹) := by
    rw [Finset.sum_congr rfl fun r hr ↦ by rw [hLinear r hr]]
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hReflZero, mul_zero, add_zero, zero_sub]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hConstDrop]
  have hSmDecomp : ∀ r ∈ U,
      (((d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2) / p₁ : ℕ) : ZMod p₁) =
        ((d₁ * r.1 / p₁ : ℕ) : ZMod p₁) + ((d₂ * r.2.1 / p₁ : ℕ) : ZMod p₁) +
          ((d₃ * r.2.2 / p₁ : ℕ) : ZMod p₁) +
          ((((d₁ * r.1) % p₁ + (d₂ * r.2.1) % p₁ + (d₃ * r.2.2) % p₁) / p₁ : ℕ) : ZMod p₁) := by
    intro r hr
    obtain ⟨_, hd⟩ := Finset.mem_filter.mp hr
    have h1 := Nat.div_add_mod (d₁ * r.1) p₁
    have h2 := Nat.div_add_mod (d₂ * r.2.1) p₁
    have h3 := Nat.div_add_mod (d₃ * r.2.2) p₁
    have hRemDvd : p₁ ∣ (d₁ * r.1) % p₁ + (d₂ * r.2.1) % p₁ + (d₃ * r.2.2) % p₁ := by
      have hEq : p₁ * (d₁ * r.1 / p₁ + d₂ * r.2.1 / p₁ + d₃ * r.2.2 / p₁) +
          ((d₁ * r.1) % p₁ + (d₂ * r.2.1) % p₁ + (d₃ * r.2.2) % p₁) =
          d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2 := by linarith
      exact (Nat.dvd_add_right (dvd_mul_right p₁ _)).mp (hEq.symm ▸ hd)
    have hNat : (d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2) / p₁ =
        d₁ * r.1 / p₁ + d₂ * r.2.1 / p₁ + d₃ * r.2.2 / p₁ +
          ((d₁ * r.1) % p₁ + (d₂ * r.2.1) % p₁ + (d₃ * r.2.2) % p₁) / p₁ := by
      have hMul : p₁ * ((d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2) / p₁) =
          p₁ * (d₁ * r.1 / p₁ + d₂ * r.2.1 / p₁ + d₃ * r.2.2 / p₁ +
            ((d₁ * r.1) % p₁ + (d₂ * r.2.1) % p₁ + (d₃ * r.2.2) % p₁) / p₁) := by
        rw [Nat.mul_div_cancel' hd, mul_add, Nat.mul_div_cancel' hRemDvd]; linarith
      exact Nat.eq_of_mul_eq_mul_left hp.pos hMul
    rw [hNat]; push_cast; rfl
  rw [Finset.sum_congr rfl fun r hr ↦ by rw [hSmDecomp r hr]]
  simp only [add_mul, Finset.sum_add_distrib]
  have hPiece2 : (∑ r ∈ U,
      ((((d₁ * r.1) % p₁ + (d₂ * r.2.1) % p₁ + (d₃ * r.2.2) % p₁) / p₁ : ℕ) : ZMod p₁) *
        ((r.1 : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹)) =
      Rat.zmodOf p₁ (2 * (D : ℚ) * bernoulli (p₁ - 3)) :=
    zmod_sum_mod_carry_eq hp hodd hc₁ hc₂ hc₃
  have hPiece1_fst : (∑ r ∈ U, ((d₁ * r.1 / p₁ : ℕ) : ZMod p₁) *
        ((r.1 : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹)) =
      Rat.zmodOf p₁ (-2 * ((d₂ : ℚ) * (d₃ : ℚ) / (d₁ : ℚ) ^ 2) *
        (((d₁ : ℚ) ^ 3 - (d₁ : ℚ)) / 3) * bernoulli (p₁ - 3)) :=
    zmod_weighted_floor_piece hp hodd hd₁ hc₁ hc₂ hc₃
  have hPerm12 : (∑ r ∈ U, ((d₂ * r.2.1 / p₁ : ℕ) : ZMod p₁) *
        ((r.1 : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹)) =
      Rat.zmodOf p₁ (-2 * ((d₁ : ℚ) * (d₃ : ℚ) / (d₂ : ℚ) ^ 2) *
        (((d₂ : ℚ) ^ 3 - (d₂ : ℚ)) / 3) * bernoulli (p₁ - 3)) := by
    have hSwap : (∑ r ∈ U, ((d₂ * r.2.1 / p₁ : ℕ) : ZMod p₁) *
          ((r.1 : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹)) =
        ∑ r ∈ ((Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁).filter fun r ↦
            p₁ ∣ d₂ * r.1 + d₁ * r.2.1 + d₃ * r.2.2),
          ((d₂ * r.1 / p₁ : ℕ) : ZMod p₁) *
            ((r.1 : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹) :=
      Finset.sum_bij' (fun r _ ↦ (r.2.1, r.1, r.2.2)) (fun r _ ↦ (r.2.1, r.1, r.2.2))
        (fun r hr ↦ by
          obtain ⟨hB, hd⟩ := Finset.mem_filter.mp hr
          obtain ⟨h1, h23'⟩ := Finset.mem_product.mp hB
          obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23'
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨h2, Finset.mem_product.mpr ⟨h1, h3⟩⟩, ?_⟩
          rwa [show d₂ * r.2.1 + d₁ * r.1 + d₃ * r.2.2 =
              d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2 by ring])
        (fun r hr ↦ by
          obtain ⟨hB, hd⟩ := Finset.mem_filter.mp hr
          obtain ⟨h1, h23'⟩ := Finset.mem_product.mp hB
          obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23'
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨h2, Finset.mem_product.mpr ⟨h1, h3⟩⟩, ?_⟩
          rwa [show d₁ * r.2.1 + d₂ * r.1 + d₃ * r.2.2 =
              d₂ * r.1 + d₁ * r.2.1 + d₃ * r.2.2 by ring])
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ by ring)
    rw [hSwap]
    exact zmod_weighted_floor_piece hp hodd hd₂ hc₂ hc₁ hc₃
  have hPerm13 : (∑ r ∈ U, ((d₃ * r.2.2 / p₁ : ℕ) : ZMod p₁) *
        ((r.1 : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹)) =
      Rat.zmodOf p₁ (-2 * ((d₂ : ℚ) * (d₁ : ℚ) / (d₃ : ℚ) ^ 2) *
        (((d₃ : ℚ) ^ 3 - (d₃ : ℚ)) / 3) * bernoulli (p₁ - 3)) := by
    have hSwap : (∑ r ∈ U, ((d₃ * r.2.2 / p₁ : ℕ) : ZMod p₁) *
          ((r.1 : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹)) =
        ∑ r ∈ ((Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁ ×ˢ Finset.Ioo 0 p₁).filter fun r ↦
            p₁ ∣ d₃ * r.1 + d₂ * r.2.1 + d₁ * r.2.2),
          ((d₃ * r.1 / p₁ : ℕ) : ZMod p₁) *
            ((r.1 : ZMod p₁)⁻¹ * (r.2.1 : ZMod p₁)⁻¹ * (r.2.2 : ZMod p₁)⁻¹) :=
      Finset.sum_bij' (fun r _ ↦ (r.2.2, r.2.1, r.1)) (fun r _ ↦ (r.2.2, r.2.1, r.1))
        (fun r hr ↦ by
          obtain ⟨hB, hd⟩ := Finset.mem_filter.mp hr
          obtain ⟨h1, h23'⟩ := Finset.mem_product.mp hB
          obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23'
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨h3, Finset.mem_product.mpr ⟨h2, h1⟩⟩, ?_⟩
          rwa [show d₃ * r.2.2 + d₂ * r.2.1 + d₁ * r.1 =
              d₁ * r.1 + d₂ * r.2.1 + d₃ * r.2.2 by ring])
        (fun r hr ↦ by
          obtain ⟨hB, hd⟩ := Finset.mem_filter.mp hr
          obtain ⟨h1, h23'⟩ := Finset.mem_product.mp hB
          obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23'
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨h3, Finset.mem_product.mpr ⟨h2, h1⟩⟩, ?_⟩
          rwa [show d₁ * r.2.2 + d₂ * r.2.1 + d₃ * r.1 =
              d₃ * r.1 + d₂ * r.2.1 + d₁ * r.2.2 by ring])
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ by ring)
    rw [hSwap]
    exact zmod_weighted_floor_piece hp hodd hd₃ hc₃ hc₂ hc₁
  rw [hPiece1_fst, hPerm12, hPerm13, hPiece2]
  have hI1 := isModIntegral_weighted_piece (a₂ := d₂) (a₃ := d₃) hp hodd hd₁ hc₁
  have hI2 := isModIntegral_weighted_piece (a₂ := d₁) (a₃ := d₃) hp hodd hd₂ hc₂
  have hI3 := isModIntegral_weighted_piece (a₂ := d₂) (a₃ := d₁) hp hodd hd₃ hc₃
  have hI4 : Rat.IsModIntegral p₁ (2 * (D : ℚ) * bernoulli (p₁ - 3)) :=
    ((Rat.isModIntegral_natCast p₁ 2).mul (Rat.isModIntegral_natCast p₁ D)).mul
      (isModIntegral_bernoulli_sub_three hp hodd)
  have hISum : Rat.IsModIntegral p₁
      (-2 * ((d₂ : ℚ) * (d₃ : ℚ) / (d₁ : ℚ) ^ 2) * (((d₁ : ℚ) ^ 3 - (d₁ : ℚ)) / 3) *
        bernoulli (p₁ - 3) +
      -2 * ((d₁ : ℚ) * (d₃ : ℚ) / (d₂ : ℚ) ^ 2) * (((d₂ : ℚ) ^ 3 - (d₂ : ℚ)) / 3) *
        bernoulli (p₁ - 3) +
      -2 * ((d₂ : ℚ) * (d₁ : ℚ) / (d₃ : ℚ) ^ 2) * (((d₃ : ℚ) ^ 3 - (d₃ : ℚ)) / 3) *
        bernoulli (p₁ - 3) +
      2 * (D : ℚ) * bernoulli (p₁ - 3)) := ((hI1.add hI2).add hI3).add hI4
  rw [← Rat.zmodOf_add hI1 hI2, ← Rat.zmodOf_add (hI1.add hI2) hI3,
    ← Rat.zmodOf_add ((hI1.add hI2).add hI3) hI4]
  have hQDFact : (D : ZMod p₁)⁻¹ * -(Q : ZMod p₁) = Rat.zmodOf p₁ (-(Q : ℚ) / (D : ℚ)) := by
    have hQDInt : Rat.IsModIntegral p₁ (-(Q : ℚ) / (D : ℚ)) :=
      (Rat.isModIntegral_natCast p₁ Q).neg.div_natCast hDPos.ne'
        ((hc₁.mul_left hc₂).mul_left hc₃)
    rw [show -(Q : ℚ) / (D : ℚ) = ((-Q : ℤ) : ℚ) / (D : ℚ) by push_cast; rfl,
      Rat.zmodOf_eq_intCast_mul_inv_of_eq_div hDPos.ne' ((hc₁.mul_left hc₂).mul_left hc₃) rfl]
    push_cast; ring
  have hQDInt : Rat.IsModIntegral p₁ (-(Q : ℚ) / (D : ℚ)) :=
    (Rat.isModIntegral_natCast p₁ Q).neg.div_natCast hDPos.ne'
      ((hc₁.mul_left hc₂).mul_left hc₃)
  rw [← mul_assoc, hQDFact, ← zmodOf_mul hQDInt hISum]
  congr 1
  have hd₁Q : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁.ne'
  have hd₂Q : (d₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₂.ne'
  have hd₃Q : (d₃ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₃.ne'
  have hKQ' : (K : ℚ) = (Q : ℚ) * (D : ℚ) := by exact_mod_cast hKQ.trans (mul_comm D Q)
  have hDQ : (D : ℚ) = (d₁ : ℚ) * (d₂ : ℚ) * (d₃ : ℚ) := by dsimp only [D]; push_cast; rfl
  rw [hKQ', hDQ]
  field_simp [hd₁Q, hd₂Q, hd₃Q]; ring

/-- **Mod-$p_1^{r_1}$ weighted triple sum congruence**: for any odd prime $p_1 \ge 3$, $r_1 \ge 1$,
positive pairwise coprime $d_1, d_2, d_3$ coprime to $p_1$, and $K$ divisible by $d_1 d_2 d_3$,
$$\mathrm{divZSum}(p_1^{r_1} K, p_1, d_1, d_2, d_3) \equiv
  -2 p_1^{r_1 - 1} K \frac{d_1^2 d_2^2 + d_2^2 d_3^2 + d_3^2 d_1^2}{3 d_1^3 d_2^3 d_3^3}
    B_{p_1 - 3} \pmod{p_1^{r_1}}.$$ -/
theorem divZSum_pow_modEq_bernoulli {p₁ r₁ K d₁ d₂ d₃ : ℕ} (hp : p₁.Prime) (hodd : Odd p₁)
    (hr₁ : 1 ≤ r₁) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (h12 : d₁.Coprime d₂) (h23 : d₂.Coprime d₃) (h13 : d₁.Coprime d₃)
    (hc₁ : d₁.Coprime p₁) (hc₂ : d₂.Coprime p₁) (hc₃ : d₃.Coprime p₁)
    (hKdvd : d₁ * d₂ * d₃ ∣ K) :
    Rat.QModEq (p₁ ^ r₁) (divZSum (p₁ ^ r₁ * K) p₁ d₁ d₂ d₃)
      (-2 * (p₁ : ℚ) ^ (r₁ - 1) * (K : ℚ) *
        (((d₁ : ℚ) ^ 2 * (d₂ : ℚ) ^ 2 + (d₂ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2 +
          (d₃ : ℚ) ^ 2 * (d₁ : ℚ) ^ 2) / (3 * ((d₁ : ℚ) * (d₂ : ℚ) * (d₃ : ℚ)) ^ 3)) *
        bernoulli (p₁ - 3)) := by
  have hd₁K : d₁ ∣ K := dvd_trans (dvd_trans (dvd_mul_right d₁ d₂) (dvd_mul_right _ d₃)) hKdvd
  have hd₂K : d₂ ∣ K := dvd_trans (dvd_trans (dvd_mul_left d₂ d₁) (dvd_mul_right _ d₃)) hKdvd
  have hd₃K : d₃ ∣ K := dvd_trans (dvd_mul_left d₃ (d₁ * d₂)) hKdvd
  have hLift := divZSum_prime_pow_eq_mul_base hp hodd hr₁ hd₁K hd₂K hd₃K
  have hBase := divZSum_prime_modEq_bernoulli hp hodd hd₁ hd₂ hd₃ h12 h23 h13 hc₁ hc₂ hc₃ hKdvd
  set rhs0 := -2 * (K : ℚ) *
    (((d₁ : ℚ) ^ 2 * (d₂ : ℚ) ^ 2 + (d₂ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2 +
      (d₃ : ℚ) ^ 2 * (d₁ : ℚ) ^ 2) / (3 * ((d₁ : ℚ) * (d₂ : ℚ) * (d₃ : ℚ)) ^ 3)) *
    bernoulli (p₁ - 3)
  have hIntL : Rat.IsModIntegral p₁ (divZSum (p₁ * K) p₁ d₁ d₂ d₃) := by
    simpa [pow_one] using isModIntegral_divZSum (p₁ * K) p₁ d₁ d₂ d₃ 1
  have hIntR : Rat.IsModIntegral p₁ rhs0 :=
    isModIntegral_weighted_triple_rhs hp hodd hd₁ hd₂ hd₃ hc₁ hc₂ hc₃
  have hDen : (divZSum (p₁ * K) p₁ d₁ d₂ d₃ - rhs0).den.Coprime (p₁ ^ (r₁ - 1)) :=
    (hIntL.sub hIntR).pow_right (r₁ - 1)
  have hScaled := hBase.mul_natCast_modulus hDen
  rw [show p₁ ^ (r₁ - 1) * p₁ = p₁ ^ r₁ by
    conv_rhs => rw [← Nat.sub_add_cancel hr₁, pow_succ]] at hScaled
  push_cast at hScaled
  refine hLift.trans (hScaled.trans ?_)
  have hEq : (p₁ : ℚ) ^ (r₁ - 1) * rhs0 =
      -2 * (p₁ : ℚ) ^ (r₁ - 1) * (K : ℚ) *
        (((d₁ : ℚ) ^ 2 * (d₂ : ℚ) ^ 2 + (d₂ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2 +
          (d₃ : ℚ) ^ 2 * (d₁ : ℚ) ^ 2) / (3 * ((d₁ : ℚ) * (d₂ : ℚ) * (d₃ : ℚ)) ^ 3)) *
        bernoulli (p₁ - 3) := by
    dsimp only [rhs0]; ring
  rw [hEq]

end Papers.arxiv_2511_23308

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Zheng, Nung-Sing Sze, Zejun Huang, "The
   dimension and Bose distance of some BCH codes of length $\frac{q^{m}-1}λ$", arXiv:2510.02020
   (v2), https://arxiv.org/abs/2510.02020. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02020.DimensionDefs

import Mathlib.Tactic

/-!
# Dimension Counting Assertions for Narrow-Sense BCH Codes

Interval and block counting identities for multiples of $\lambda$ in $\mathcal{S}$,
$\mathcal{S} \cup \mathcal{H}$, $\mathcal{H}$, $\mathcal{A}_k(i)$, and $\mathcal{B}_k(i)$ from
Run Zheng, Nung-Sing Sze, and Zejun Huang (`arXiv:2510.02020v2`), under standard Lean axioms.

* **Source correspondence**: Section 5, Assertions `as1` (Appendix I), `as4` (Appendix J),
  `as2` (Appendix K), `as3` (Appendix L), and `as3.5` (Appendix M) of `arXiv:2510.02020v2`.
* **Source notes**: None.
-/

public section

namespace Papers.arxiv_2510_02020

open Finset

private lemma mul_add_inj {Q t₁ r₁ t₂ r₂ : ℕ} (h₁ : r₁ < Q) (h₂ : r₂ < Q)
    (heq : t₁ * Q + r₁ = t₂ * Q + r₂) : t₁ = t₂ ∧ r₁ = r₂ := by
  rcases lt_trichotomy t₁ t₂ with h | rfl | h
  · have := Nat.mul_le_mul_right Q (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega
  · exact ⟨rfl, by omega⟩
  · have := Nat.mul_le_mul_right Q (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega

private lemma delta_mul_bounds {m q lam δ : ℕ} (hm4 : 4 ≤ m) (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) (hδ_lo : (q ^ (m - m / 2) - 1) / lam + 1 < δ)
    (hδ_hi : δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1) :
    q ^ (m - m / 2) ≤ lam * (δ - 1) ∧ lam * (δ - 1) < q ^ ((2 * m - 1) / 3 + 1) ∧
      q ^ (m / 2) ≤ lam * (δ - 1) ∧ m % 2 ≤ kDelta m q lam δ ∧
      kDelta m q lam δ ≤ (2 * m - 1) / 3 - m / 2 := by
  have hδ1 : 1 ≤ δ := (lt_of_le_of_lt (Nat.le_add_left 1 _) hδ_lo).le
  have hx_lo : q ^ (m - m / 2) ≤ lam * (δ - 1) := by_contra fun hlt ↦ by
    have := (le_div_add_one_iff_mul_pred_lt_pow hq hlam (dvd_pow_sub_one_of_dvd hdvd _) hδ1).mpr
      (not_le.mp hlt); omega
  have hx_hi := (le_div_add_one_iff_mul_pred_lt_pow hq hlam
    (dvd_pow_sub_one_of_dvd hdvd _) hδ1).mp hδ_hi
  have hx_half := le_trans (Nat.pow_le_pow_right (by omega) (by omega : m / 2 ≤ m - m / 2)) hx_lo
  exact ⟨hx_lo, hx_hi, hx_half,
    by rw [kDelta_def]; have := sub_le_logOffset_of_pow_le (m := m) hq hx_lo; omega,
    by rw [kDelta_def]; have := add_logOffset_lt_of_lt_pow hq hx_half hx_hi; omega⟩

private lemma dvd_mul_pow_sub_self {q lam : ℕ} (hq : 2 ≤ q) (hdvd : lam ∣ q - 1) (c e : ℕ) :
    (lam : ℤ) ∣ (c : ℤ) * (q : ℤ) ^ e - (c : ℤ) := by
  have h1 : lam ∣ q ^ e - 1 := dvd_pow_sub_one_of_dvd hdvd e
  have hz : (lam : ℤ) ∣ (q : ℤ) ^ e - 1 := by zify [Nat.one_le_pow e q (by omega)] at h1; exact h1
  rw [show (c : ℤ) * (q : ℤ) ^ e - c = c * ((q : ℤ) ^ e - 1) by ring]
  exact dvd_mul_of_dvd_right hz _

private lemma dvd_mul_pow_add_iff {q lam c e b : ℕ} (hq : 2 ≤ q) (hdvd : lam ∣ q - 1) :
    lam ∣ c * q ^ e + b ↔ lam ∣ c + b := by
  rw [← Int.natCast_dvd_natCast, ← Int.natCast_dvd_natCast]; push_cast
  rw [show (c : ℤ) * (q : ℤ) ^ e + b = ((c : ℤ) * (q : ℤ) ^ e - c) + (c + b) by ring]
  exact Int.dvd_add_right (dvd_mul_pow_sub_self hq hdvd c e)

private lemma dvd_two_mul_sum_pow_iff {q lam : ℕ} (hq : 2 ≤ q) (hdvd : lam ∣ q - 1)
    (S : Finset ℕ) (f e : ℕ → ℕ) :
    lam ∣ 2 * ∑ ℓ ∈ S, f ℓ * q ^ e ℓ ↔ lam ∣ 2 * ∑ ℓ ∈ S, f ℓ := by
  rw [← Int.natCast_dvd_natCast, ← Int.natCast_dvd_natCast]; push_cast
  have hdiff : (lam : ℤ) ∣ 2 * (∑ ℓ ∈ S, (f ℓ : ℤ) * (q : ℤ) ^ e ℓ - ∑ ℓ ∈ S, (f ℓ : ℤ)) := by
    rw [← sum_sub_distrib]; exact dvd_mul_of_dvd_right
      (dvd_sum fun ℓ _ ↦ dvd_mul_pow_sub_self hq hdvd _ _) 2
  rw [show 2 * ∑ x ∈ S, (f x : ℤ) * (q : ℤ) ^ e x =
    2 * (∑ ℓ ∈ S, (f ℓ : ℤ) * (q : ℤ) ^ e ℓ - ∑ ℓ ∈ S, (f ℓ : ℤ)) +
      2 * ∑ x ∈ S, (f x : ℤ) by ring]; exact Int.dvd_add_right hdiff

private def cosetTarget (m q : ℕ) : Finset ℕ := if Odd m then S_set m q else S_set m q ∪ H_set m q
private def cosetBlock (m q k : ℕ) : ℤ → Finset ℕ := if Odd m then AkSet m q k else BkSet m q k

private lemma cosetTarget_inter_Ico {m q k : ℕ} (hm4 : 4 ≤ m) (hq : 2 ≤ q) (hk_lo : m % 2 ≤ k)
    (hk_hi : k ≤ (2 * m - 1) / 3 - m / 2) :
    cosetTarget m q ∩ Ico (q ^ (m / 2 + k)) (q ^ (m / 2 + k + 1)) =
      (Icc (-(k : ℤ) + (m % 2 : ℕ)) k).biUnion (cosetBlock m q k) := by
  rcases Nat.even_or_odd m with hE | hO
  · simpa [cosetTarget, cosetBlock, Nat.not_odd_iff_even.mpr hE, Nat.even_iff.mp hE] using
      SH_inter_Ico_eq_biUnion_BkSet hE hm4 hq hk_hi
  · have hp := Nat.odd_iff.mp hO; simpa [cosetTarget, cosetBlock, hO, hp] using
      S_inter_Ico_eq_biUnion_AkSet hO (by omega) hq (by omega) hk_hi

private lemma pairwiseDisjoint_cosetBlock {m q k : ℕ} (hm4 : 4 ≤ m) (hk_lo : m % 2 ≤ k)
    (hk_hi : k ≤ (2 * m - 1) / 3 - m / 2) :
    (↑(Icc (-(k : ℤ) + (m % 2 : ℕ)) k) : Set ℤ).PairwiseDisjoint (cosetBlock m q k) := by
  rcases Nat.even_or_odd m with hE | hO
  · simpa [cosetBlock, Nat.not_odd_iff_even.mpr hE, Nat.even_iff.mp hE] using
      pairwiseDisjoint_BkSet (q := q) hE hm4 hk_hi
  · have hp := Nat.odd_iff.mp hO; simpa [cosetBlock, hO, hp] using
      pairwiseDisjoint_AkSet (q := q) (by omega) (by omega) hk_hi

private lemma digit_pos_of_mem_cosetBlock {m q k a : ℕ} {i : ℤ} (ha : a ∈ cosetBlock m q k i) :
    0 < digit q a (((m / 2 : ℕ) : ℤ) + i).toNat := by
  unfold cosetBlock at ha; split_ifs at ha <;> exact (mem_filter.mp ha).2.1

private lemma mem_cosetBlock_min_index {m q k a : ℕ} {i j : ℤ} (hm4 : 4 ≤ m)
    (hk_hi : k ≤ (2 * m - 1) / 3 - m / 2) (hi1 : -(k : ℤ) + (m % 2 : ℕ) ≤ i) (hi2 : i ≤ k)
    (ha : a ∈ cosetBlock m q k i) (hj1 : -(k : ℤ) + (m % 2 : ℕ) ≤ j) (hj2 : j < i) :
    digit q a (((m / 2 : ℕ) : ℤ) + j).toNat = 0 := by
  rcases Nat.even_or_odd m with hE | hO
  · have hp := Nat.even_iff.mp hE; simp only [cosetBlock, Nat.not_odd_iff_even.mpr hE, ↓reduceIte]
      at ha; exact mem_BkSet_min_index hE hm4 hk_hi (by simpa [hp] using hi1) hi2 ha
      (by simpa [hp] using hj1) hj2
  · have hp := Nat.odd_iff.mp hO; simp only [cosetBlock, hO, ↓reduceIte] at ha
    exact mem_AkSet_min_index (by omega) (by omega) hk_hi (by simpa [hp] using hi1) hi2 ha
      (by simpa [hp] using hj1) hj2

private lemma mem_cosetBlock_iff {m q k a : ℕ} {i : ℤ} (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hk_hi : k ≤ (2 * m - 1) / 3 - m / 2) (hi1 : -(k : ℤ) + (m % 2 : ℕ) ≤ i) (hi2 : i ≤ k) :
    a ∈ cosetBlock m q k i ↔ ∃ t α, a = t * q ^ (((m / 2 : ℕ) : ℤ) + i).toNat + α ∧
      q ^ ((k : ℤ) - i).toNat ≤ t ∧ t < q ^ ((k : ℤ) - i + 1).toNat ∧ ¬ q ∣ t ∧
      1 ≤ α ∧ α ≤ mulPowFloor q t (2 * i - (m % 2 : ℕ)) ∧ ¬ q ∣ α := by
  rcases Nat.even_or_odd m with hE | hO
  · have hp := Nat.even_iff.mp hE; simpa [cosetBlock, Nat.not_odd_iff_even.mpr hE, hp] using
      mem_BkSet_iff_t_alpha hE hm4 hq hk_hi (by simpa [hp] using hi1) hi2 (a := a)
  · have hp := Nat.odd_iff.mp hO; simpa [cosetBlock, hO, hp] using
      mem_AkSet_iff_t_alpha (by omega) hq hk_hi (by simpa [hp] using hi1) hi2 (a := a)

private lemma mpf_lt_pow_lowLen {q k t : ℕ} {i : ℤ} {p : ℕ} (hq : 2 ≤ q) (hp : p ≤ 1)
    (hi1 : -(k : ℤ) + p ≤ i) (hi2 : i ≤ k) (ht_hi : t < q ^ ((k : ℤ) - i + 1).toNat) {α : ℕ}
    (hα_mpf : α ≤ mulPowFloor q t (2 * i - p)) : α < q ^ ((k : ℤ) + i + 1 - p).toNat := by
  have hq0 : 0 < q := by omega
  rcases le_or_gt (0 : ℤ) (2 * i - p) with hs_nn | hs_neg
  · rw [mulPowFloor_of_nonneg q t hs_nn] at hα_mpf
    have h1 := Nat.mul_lt_mul_of_pos_right ht_hi (pow_pos hq0 (2 * i - p).toNat)
    rw [← pow_add, show ((k : ℤ) - i + 1).toNat + (2 * i - p).toNat =
      ((k : ℤ) + i + 1 - p).toNat by omega] at h1; exact lt_of_le_of_lt hα_mpf h1
  · rw [mulPowFloor_of_neg q t hs_neg] at hα_mpf
    refine lt_of_le_of_lt hα_mpf ((Nat.div_lt_iff_lt_mul (pow_pos hq0 _)).mpr ?_)
    rwa [← pow_add, show ((k : ℤ) + i + 1 - p).toNat + (-(2 * i - p)).toNat =
      ((k : ℤ) - i + 1).toNat by omega]

private lemma card_Ico_H_dvd {m q lam k A B : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hdvd : lam ∣ q - 1) (hk : k ≤ (2 * m - 1) / 3 - m / 2)
    (hA : q ^ (m / 2 + k) ≤ A) (hB : B ≤ q ^ (m / 2 + k + 1)) :
    #(((Ico A B) ∩ H_set m q).filter (fun a ↦ lam ∣ a)) = #((Ico (q ^ k) (q ^ (k + 1))).filter
      (fun c ↦ ¬ q ∣ c ∧ lam ∣ 2 * c ∧ A ≤ c * q ^ (m / 2) + c ∧ c * q ^ (m / 2) + c < B)) := by
  have hp : m % 2 = 0 := Nat.even_iff.mp hm; have hq0 : 0 < q := by omega
  let h := m / 2; have h3k : 3 * k ≤ h - 1 := by omega
  symm; refine card_bij (fun c _ ↦ c * q ^ h + c) (fun c hc ↦ ?_)
    (fun c₁ _ c₂ _ heq ↦ by have := pow_pos hq0 h; nlinarith) (fun a ha ↦ ?_)
  · rw [mem_filter, mem_Ico] at hc; rcases hc with ⟨⟨hc_lo, hc_hi⟩, hnd, hdvd_2c, hAc, hcB⟩
    have hc_qh : c < q ^ h := lt_of_lt_of_le hc_hi (Nat.pow_le_pow_right hq0 (by omega))
    have ha_ico := mem_Ico.mpr ⟨le_trans hA hAc, lt_of_lt_of_le hcB hB⟩
    have haH : c * q ^ h + c ∈ H_set m q := by
      rw [mem_H_set_iff hm hm4 hq hk ha_ico]
      have hdig := fun ℓ ↦ digit_add_mul_pow hq0 c c h ℓ hc_qh
      refine ⟨?_, ?_, fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ ?_⟩
      · rw [hdig 0, ite_eq_left_iff.mpr (by omega), ← not_dvd_iff_digit_zero_pos]; exact hnd
      · rw [hdig k, ite_eq_left_iff.mpr (by omega)]; exact digit_top_pos_of_mem_Ico hq hc_lo hc_hi
      · rw [mem_Ico] at hℓ; rw [hdig ℓ, ite_eq_left_iff.mpr fun hc' ↦ absurd hℓ.2 hc']
        exact digit_eq_zero_of_lt (lt_of_lt_of_le hc_hi (Nat.pow_le_pow_right hq0 hℓ.1))
      · rw [mem_range] at hℓ; rw [hdig (h + ℓ), ite_eq_right_iff.mpr (by omega),
          Nat.add_sub_cancel_left, hdig ℓ, ite_eq_left_iff.mpr (by omega)]
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_Ico.mpr ⟨hAc, hcB⟩, haH⟩,
      (dvd_mul_pow_add_iff hq hdvd).mpr (two_mul c ▸ hdvd_2c)⟩
  · rw [mem_filter, mem_inter, mem_Ico] at ha; rcases ha with ⟨⟨⟨haA, haB⟩, haH⟩, hdvd_a⟩
    have ha_ico := mem_Ico.mpr ⟨le_trans hA haA, lt_of_lt_of_le haB hB⟩
    have ha_rep := eq_mul_pow_add_of_mem_H_set hm hm4 hq hk ha_ico haH
    let c := a % q ^ h; have hc_lt : c < q ^ h := Nat.mod_lt a (pow_pos hq0 h)
    have hdiv : a / q ^ h = c := by
      rw [ha_rep, mul_comm c _, Nat.mul_add_div (pow_pos hq0 h), Nat.div_eq_of_lt hc_lt, add_zero]
    have hc_lo : q ^ k ≤ c := by
      rw [← hdiv, Nat.le_div_iff_mul_le (pow_pos hq0 h), ← pow_add, add_comm]
      exact le_trans hA haA
    have hc_hi : c < q ^ (k + 1) := by
      rw [← hdiv, Nat.div_lt_iff_lt_mul (pow_pos hq0 h), ← pow_add,
        show k + 1 + h = h + k + 1 by omega]; exact lt_of_lt_of_le haB hB
    have hd0 := ((mem_H_set_iff hm hm4 hq hk ha_ico).mp haH).1
    rw [ha_rep, digit_add_mul_pow hq0 c c h 0 hc_lt, ite_eq_left_iff.mpr (by omega),
      ← not_dvd_iff_digit_zero_pos] at hd0
    refine ⟨c, mem_filter.mpr ⟨mem_Ico.mpr ⟨hc_lo, hc_hi⟩, hd0, ?_, ha_rep ▸ haA, ha_rep ▸ haB⟩,
      ha_rep.symm⟩; rw [two_mul, ← dvd_mul_pow_add_iff (e := h) hq hdvd]; exact ha_rep ▸ hdvd_a

private lemma highSum_spec {m q lam δ : ℕ} (hq : 2 ≤ q) (hx_half : q ^ (m / 2) ≤ lam * (δ - 1))
    (hk_lo : m % 2 ≤ kDelta m q lam δ) :
    let h := m / 2; let k := kDelta m q lam δ; let x := lam * (δ - 1)
    let T := ∑ ℓ ∈ Ico h (h + k + 1), digit q x ℓ * q ^ (ℓ - h)
    (∑ ℓ ∈ Ico h (h + k + 1), digit q x ℓ * q ^ ℓ) = T * q ^ h ∧
      T = x / q ^ h ∧ q ^ k ≤ T ∧ T < q ^ (k + 1) := by
  dsimp only; obtain ⟨hlo, hhi, _, _, _, _⟩ := kDelta_sDelta_bounds hq hx_half hk_lo
  have hq0 : 0 < q := by omega
  have hhigh : (∑ ℓ ∈ Ico (m / 2) (m / 2 + kDelta m q lam δ + 1), digit q (lam * (δ - 1)) ℓ *
      q ^ ℓ) = (∑ ℓ ∈ Ico (m / 2) (m / 2 + kDelta m q lam δ + 1),
        digit q (lam * (δ - 1)) ℓ * q ^ (ℓ - m / 2)) * q ^ (m / 2) := by
    rw [sum_mul]; exact sum_congr rfl fun ℓ hℓ ↦ by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (mem_Ico.mp hℓ).1]
  have hdiv := sum_digit_Ico_eq_div hq (r := m / 2) (by omega) hhi; refine ⟨hhigh, hdiv, ?_, ?_⟩
  · rw [hdiv, Nat.le_div_iff_mul_le (pow_pos hq0 _), ← pow_add, add_comm]; exact hlo
  · rw [hdiv, Nat.div_lt_iff_lt_mul (pow_pos hq0 _), ← pow_add,
      show kDelta m q lam δ + 1 + m / 2 = m / 2 + kDelta m q lam δ + 1 by omega]; exact hhi

private def muUnified (m q lam δ : ℕ) : ℕ := if Odd m then muOdd m q lam δ else muEven m q lam δ
private lemma card_Icc_wDelta_aux {m q lam δ : ℕ} (hm4 : 4 ≤ m) (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) (hx_half : q ^ (m / 2) ≤ lam * (δ - 1))
    (hk_lo : m % 2 ≤ kDelta m q lam δ) (hk_hi : kDelta m q lam δ ≤ (2 * m - 1) / 3 - m / 2) :
    #(((Icc (wDelta m q lam δ) (lam * (δ - 1))) ∩ cosetTarget m q).filter (fun a ↦ lam ∣ a)) =
      (muUnified m q lam δ + wDelta m q lam δ) / lam -
        (muUnified m q lam δ / q + wDelta m q lam δ) / lam := by
  let h := m / 2; let k := kDelta m q lam δ; let s := sDelta m q lam δ
  let p := m % 2; let c := h - k + p; let w := wDelta m q lam δ; let x := lam * (δ - 1)
  let hiStart := ((h : ℤ) + s).toNat; let mirStart := ((h : ℤ) - s + p).toNat
  let tw := w / q ^ hiStart; let low := ∑ ℓ ∈ range c, digit q x ℓ * q ^ ℓ
  obtain ⟨hlo, hhi, hs1_raw, hs2, hs_pos, hs_zero⟩ := kDelta_sDelta_bounds hq hx_half hk_lo
  have hq0 : 0 < q := Nat.zero_lt_of_lt hq
  have h3k : 3 * k ≤ h + 2 * p - 1 := by omega
  have hs1 : -(k : ℤ) + (p : ℕ) ≤ s := by omega
  have hc_hi : c ≤ hiStart := by omega
  have hc_mir : c ≤ mirStart := by omega
  have hw_dvd : q ^ hiStart ∣ w := by
    dsimp only [w]; rw [wDelta_def]; exact dvd_sum fun ℓ hℓ ↦
      dvd_mul_of_dvd_right (Nat.pow_dvd_pow q (mem_Ico.mp hℓ).1) _
  have hw_eq : w = tw * q ^ hiStart := (Nat.div_mul_cancel hw_dvd).symm
  obtain ⟨u_c, hwc_eq⟩ : q ^ c ∣ w := (Nat.pow_dvd_pow q hc_hi).trans hw_dvd
  have hzero_mid : ∑ ℓ ∈ Ico c hiStart, digit q x ℓ * q ^ ℓ = 0 := sum_eq_zero fun ℓ hℓ ↦ by
    rw [mem_Ico] at hℓ; have hz := hs_zero ((ℓ : ℤ) - (h : ℤ)) (by omega) (by omega)
    rw [show ((h : ℤ) + ((ℓ : ℤ) - (h : ℤ))).toNat = ℓ by omega] at hz; rw [hz, zero_mul]
  have hx_eq : x = w + low := by
    dsimp only [x, w, low]; conv_lhs => rw [mul_pred_eq_wDelta_add_low hm4 hq hx_half hk_lo hk_hi]
    rw [← sum_range_add_sum_Ico _ hc_hi, hzero_mid, add_zero]
  have hlow_lt : low < q ^ c :=
    (sum_digit_coeff_lt hq c (digit q x) (fun _ _ ↦ digit_lt hq0 _ _)).1
  have hx_div_hi : x / q ^ hiStart = tw := by
    rw [hx_eq, hw_eq, mul_comm tw _, Nat.mul_add_div (pow_pos hq0 _),
      Nat.div_eq_of_lt (lt_of_lt_of_le hlow_lt (Nat.pow_le_pow_right hq0 hc_hi)), add_zero]
  have htw_lo : q ^ ((k : ℤ) - s).toNat ≤ tw := by
    rw [← hx_div_hi, Nat.le_div_iff_mul_le (pow_pos hq0 _), ← pow_add,
      show ((k : ℤ) - s).toNat + hiStart = h + k by omega]; exact hlo
  have htw_hi : tw < q ^ ((k : ℤ) - s + 1).toNat := by
    rw [← hx_div_hi, Nat.div_lt_iff_lt_mul (pow_pos hq0 _), ← pow_add,
      show ((k : ℤ) - s + 1).toNat + hiStart = h + k + 1 by omega]; exact hhi
  have htw_nd : ¬ q ∣ tw := by
    rw [not_dvd_iff_digit_zero_pos, digit_zero_eq, ← hx_div_hi, ← digit_def]; exact hs_pos
  have hmu_eq : muUnified m q lam δ = min low (mulPowFloor q tw (2 * s - p)) := by
    have hmir : ∑ ℓ ∈ Ico mirStart (h + k + 1), digit q x ℓ * q ^ (ℓ - mirStart) =
        mulPowFloor q tw (2 * s - p) := by
      rw [sum_digit_Ico_eq_div hq (by omega : mirStart ≤ h + k + 1) hhi]
      rcases le_or_gt (0 : ℤ) (2 * s - p) with hs_nn | hs_neg
      · dsimp only [x] at hx_eq ⊢; rw [mulPowFloor_of_nonneg q tw hs_nn, hx_eq, hw_eq,
          show hiStart = (2 * s - p).toNat + mirStart by omega, pow_add, ← mul_assoc,
          mul_comm (tw * _) (q ^ mirStart), Nat.mul_add_div (pow_pos hq0 _),
          Nat.div_eq_of_lt (lt_of_lt_of_le hlow_lt (Nat.pow_le_pow_right hq0 hc_mir)), add_zero]
      · dsimp only [x] at hx_div_hi ⊢; rw [mulPowFloor_of_neg q tw hs_neg,
          show mirStart = hiStart + (-(2 * s - p)).toNat by omega, pow_add,
          ← Nat.div_div_eq_div_mul, hx_div_hi]
    rcases Nat.even_or_odd m with hE | hO
    · simp only [muUnified, Nat.not_odd_iff_even.mpr hE, ↓reduceIte, muEven_def]
      simpa [low, mirStart, c, h, k, s, x, p, Nat.even_iff.mp hE] using congrArg (min low) hmir
    · simp only [muUnified, hO, ↓reduceIte, muOdd_def]
      simpa [low, mirStart, c, h, k, s, x, p, Nat.odd_iff.mp hO] using congrArg (min low) hmir
  have hw_lo : q ^ (h + k) ≤ w := pow_le_wDelta hq hx_half hk_lo
  have hbi := cosetTarget_inter_Ico hm4 hq hk_lo hk_hi
  rw [← le1 q lam (muUnified m q lam δ) w hq0 (by omega) hdvd]
  refine card_bij (fun a _ ↦ a - w) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_) (fun α hα ↦ ?_)
  · rw [mem_filter, mem_inter, mem_Icc] at ha; rcases ha with ⟨⟨⟨haw, hax⟩, haX⟩, hdvd_a⟩
    have hmem_bi : a ∈ (Icc (-(k : ℤ) + (p : ℕ)) k).biUnion (cosetBlock m q k) :=
      hbi ▸ mem_inter.mpr ⟨haX, mem_Ico.mpr ⟨le_trans hw_lo haw, lt_of_le_of_lt hax hhi⟩⟩
    rcases mem_biUnion.mp hmem_bi with ⟨i, hi_icc, haF⟩; rw [mem_Icc] at hi_icc
    have hα_low : a - w ≤ low := by omega
    have hα_lt_c : a - w < q ^ c := lt_of_le_of_lt hα_low hlow_lt
    have hdig_ge : ∀ j : ℤ, -(k : ℤ) + (p : ℕ) ≤ j →
        digit q a (((h : ℤ) + j).toNat) = digit q x (((h : ℤ) + j).toNat) := fun j hj ↦ by
      have h1 := digit_add_mul_pow hq0 u_c (a - w) c (((h : ℤ) + j).toNat) hα_lt_c
      have h2 := digit_add_mul_pow hq0 u_c low c (((h : ℤ) + j).toNat) hlow_lt
      rw [mul_comm u_c _, ← hwc_eq, Nat.add_sub_of_le haw, ite_eq_right_iff.mpr (by omega)] at h1
      rw [mul_comm u_c _, ← hwc_eq, ← hx_eq, ite_eq_right_iff.mpr (by omega)] at h2
      exact h1.trans h2.symm
    have his : i = s := by
      rcases lt_trichotomy i s with hlt | heq | hgt
      · have hpi := digit_pos_of_mem_cosetBlock haF
        rw [hdig_ge i hi_icc.1, hs_zero i (by have := hi_icc.1; omega) hlt] at hpi; omega
      · exact heq
      · have hzs := mem_cosetBlock_min_index hm4 hk_hi hi_icc.1 hi_icc.2 haF hs1 hgt
        rw [hdig_ge s hs1] at hzs; dsimp only [h, s, x] at hzs; omega
    subst his; rcases (mem_cosetBlock_iff hm4 hq hk_hi hs1 hs2).mp haF with
      ⟨t, α, ha_eq, _, ht_hi, _, hα1, hα_mpf, hnd_α⟩; change a = t * q ^ hiStart + α at ha_eq
    have hα_lt_hi : α < q ^ hiStart := lt_of_lt_of_le
      (mpf_lt_pow_lowLen hq (by omega) hs1 hs2 ht_hi hα_mpf) (Nat.pow_le_pow_right hq0 (by omega))
    have hlt2 : a - w < q ^ hiStart := lt_of_lt_of_le hα_lt_c (Nat.pow_le_pow_right hq0 hc_hi)
    obtain ⟨rfl, hα_eq⟩ := mul_add_inj hα_lt_hi hlt2
      (by rw [← ha_eq, ← hw_eq]; exact (Nat.add_sub_of_le haw).symm)
    rw [mem_filter, mem_Icc, ← hα_eq, hmu_eq]
    exact ⟨⟨hα1, le_min (hα_eq ▸ hα_low) hα_mpf⟩, hnd_α, by rwa [add_comm, hw_eq, ← ha_eq]⟩
  · have := (mem_Icc.mp (mem_inter.mp (mem_filter.mp ha₁).1).1).1
    have := (mem_Icc.mp (mem_inter.mp (mem_filter.mp ha₂).1).1).1; omega
  · rw [mem_filter, mem_Icc, hmu_eq] at hα; rcases hα with ⟨⟨hα1, hα_min⟩, hnd_α, hdvd_αw⟩
    have haF : w + α ∈ cosetBlock m q k s := (mem_cosetBlock_iff hm4 hq hk_hi hs1 hs2).mpr ⟨tw, α,
      by rw [hw_eq], htw_lo, htw_hi, htw_nd, hα1, le_trans hα_min (min_le_right _ _), hnd_α⟩
    have haX : w + α ∈ cosetTarget m q ∩ Ico (q ^ (h + k)) (q ^ (h + k + 1)) :=
      hbi ▸ mem_biUnion.mpr ⟨s, mem_Icc.mpr ⟨hs1, hs2⟩, haF⟩
    refine ⟨w + α, mem_filter.mpr ⟨mem_inter.mpr ⟨mem_Icc.mpr ⟨Nat.le_add_right w α, ?_⟩,
      (mem_inter.mp haX).1⟩, by rwa [add_comm]⟩, Nat.add_sub_cancel_left w α⟩
    have := le_trans hα_min (min_le_left _ _); omega

/-- Counts multiples of `lam` in `[wDelta m q lam δ, lam * (δ - 1)] ∩ S_set m q` for odd `m`. -/
theorem card_Icc_wDelta_inter_S_odd {m q lam δ : ℕ} (hm : Odd m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hδ_lo : (q ^ (m - m / 2) - 1) / lam + 1 < δ)
    (hδ_hi : δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1) :
    #(((Finset.Icc (wDelta m q lam δ) (lam * (δ - 1))) ∩ S_set m q).filter (fun a ↦ lam ∣ a)) =
      (muOdd m q lam δ + wDelta m q lam δ) / lam -
        (muOdd m q lam δ / q + wDelta m q lam δ) / lam := by
  obtain ⟨_, _, hx_half, hk_lo, hk_hi⟩ := delta_mul_bounds hm4 hq hlam hdvd hδ_lo hδ_hi
  simpa [cosetTarget, muUnified, hm] using
    card_Icc_wDelta_aux hm4 hq hlam hdvd hx_half hk_lo hk_hi

/-- Counts multiples of `lam` in `[wDelta, lam * (δ - 1)] ∩ (S_set ∪ H_set)` for even `m`. -/
theorem card_Icc_wDelta_inter_SH_even {m q lam δ : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hδ_lo : (q ^ (m - m / 2) - 1) / lam + 1 < δ)
    (hδ_hi : δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1) :
    #(((Finset.Icc (wDelta m q lam δ) (lam * (δ - 1))) ∩ (S_set m q ∪ H_set m q)).filter
      (fun a ↦ lam ∣ a)) = (muEven m q lam δ + wDelta m q lam δ) / lam -
        (muEven m q lam δ / q + wDelta m q lam δ) / lam := by
  obtain ⟨_, _, hx_half, hk_lo, hk_hi⟩ := delta_mul_bounds hm4 hq hlam hdvd hδ_lo hδ_hi
  simpa [cosetTarget, muUnified, Nat.not_odd_iff_even.mpr hm] using
    card_Icc_wDelta_aux hm4 hq hlam hdvd hx_half hk_lo hk_hi

/-- Counts multiples of `lam` in the top half-order block of `H_set m q` for even `m ≥ 4`. -/
theorem card_Icc_high_inter_H_even {m q lam δ : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hδ_lo : (q ^ (m - m / 2) - 1) / lam + 1 < δ)
    (hδ_hi : δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1) :
    #(((Finset.Icc (∑ ℓ ∈ Finset.Ico (m / 2) (m / 2 + kDelta m q lam δ + 1),
      digit q (lam * (δ - 1)) ℓ * q ^ ℓ) (lam * (δ - 1))) ∩ H_set m q).filter
        (fun a ↦ lam ∣ a)) = tauDelta m q lam δ := by
  have hp : m % 2 = 0 := Nat.even_iff.mp hm; have hq0 : 0 < q := Nat.zero_lt_of_lt hq
  obtain ⟨_, _, hx_half, hk_lo, hk_hi⟩ := delta_mul_bounds hm4 hq hlam hdvd hδ_lo hδ_hi
  obtain ⟨_, hhi, _, _, _, _⟩ := kDelta_sDelta_bounds hq hx_half hk_lo
  obtain ⟨hhigh_eq, hT_div, hT_lo, hT_hi⟩ := highSum_spec hq hx_half hk_lo
  let h := m / 2; let k := kDelta m q lam δ; let x := lam * (δ - 1)
  have h3k : 3 * k ≤ h - 1 := by omega
  let T := ∑ ℓ ∈ Ico h (h + k + 1), digit q x ℓ * q ^ (ℓ - h)
  let L := ∑ ℓ ∈ range h, digit q x ℓ * q ^ ℓ
  change _ = T * q ^ h at hhigh_eq; change T = x / q ^ h at hT_div
  change q ^ k ≤ T at hT_lo; change T < q ^ (k + 1) at hT_hi
  have hx_decomp : x = T * q ^ h + L := by
    rw [← hhigh_eq, add_comm, sum_range_add_sum_Ico _ (by omega),
      sum_digit_mul_pow_eq_self hq hhi]
  have hL_lt : L < q ^ h := (sum_digit_coeff_lt hq h (digit q x) (fun _ _ ↦ digit_lt hq0 x _)).1
  have hIcc : Icc (T * q ^ h) x = Ico (T * q ^ h) (x + 1) := by ext; simp
  have hA : q ^ (h + k) ≤ T * q ^ h :=
    (add_comm h k ▸ pow_add q k h).symm ▸ Nat.mul_le_mul_right _ hT_lo
  rw [hhigh_eq, hIcc, card_Ico_H_dvd hm hm4 hq hdvd hk_hi hA hhi, tauDelta_def]
  have hiff_c : ∀ c ∈ Ico (q ^ k) (q ^ (k + 1)),
      (T * q ^ h ≤ c * q ^ h + c ∧ c * q ^ h + c < x + 1) ↔ c = T ∧ T ≤ L := fun c hc ↦ by
    have hc_qh : c < q ^ h :=
      lt_of_lt_of_le (mem_Ico.mp hc).2 (Nat.pow_le_pow_right hq0 (by omega))
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨rfl, hTL⟩ ↦ ⟨Nat.le_add_right _ _, by rw [hx_decomp]; omega⟩⟩
    rw [hx_decomp] at h2
    have hct : T ≤ c := Nat.le_of_lt_succ ((Nat.mul_lt_mul_right (pow_pos hq0 h)).mp
      (by rw [Nat.succ_mul]; omega))
    have htc : c ≤ T := Nat.le_of_lt_succ ((Nat.mul_lt_mul_right (pow_pos hq0 h)).mp
      (by rw [Nat.succ_mul]; omega))
    have hc_eq : c = T := le_antisymm htc hct; subst hc_eq; exact ⟨rfl, by omega⟩
  have hdvd_T : lam ∣ 2 * T ↔ lam ∣ 2 * ∑ ℓ ∈ Ico h (h + k + 1), digit q x ℓ :=
    dvd_two_mul_sum_pow_iff hq hdvd (Ico h (h + k + 1)) (digit q x) (fun ℓ ↦ ℓ - h)
  have hnd_T : ¬ q ∣ T ↔ 0 < digit q x h := by
    rw [not_dvd_iff_digit_zero_pos, digit_zero_eq, hT_div, ← digit_def]
  change #((Ico (q ^ k) (q ^ (k + 1))).filter _) =
    if T ≤ L ∧ 0 < digit q x h ∧ lam ∣ 2 * ∑ ℓ ∈ Ico h (h + k + 1), digit q x ℓ then 1 else 0
  split_ifs with hcond
  · suffices ((Ico (q ^ k) (q ^ (k + 1))).filter fun c ↦
      ¬ q ∣ c ∧ lam ∣ 2 * c ∧ T * q ^ h ≤ c * q ^ h + c ∧ c * q ^ h + c < x + 1) = {T} by
      rw [this, card_singleton]
    ext c; rw [mem_filter, mem_singleton]
    exact ⟨fun ⟨hc, _, _, hb⟩ ↦ ((hiff_c c hc).mp hb).1, fun h ↦ by
      subst h; exact ⟨mem_Ico.mpr ⟨hT_lo, hT_hi⟩, hnd_T.mpr hcond.2.1,
        hdvd_T.mpr hcond.2.2, (hiff_c T (mem_Ico.mpr ⟨hT_lo, hT_hi⟩)).mpr ⟨rfl, hcond.1⟩⟩⟩
  · rw [card_eq_zero, filter_eq_empty_iff]; rintro c hc ⟨hnd, hd2, hb⟩
    obtain ⟨rfl, hTL⟩ := (hiff_c c hc).mp hb; exact hcond ⟨hTL, hnd_T.mp hnd, hdvd_T.mp hd2⟩

private lemma lt_wDelta_iff {m q lam δ t α : ℕ} {i : ℤ} (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hx_half : q ^ (m / 2) ≤ lam * (δ - 1)) (hk_lo : m % 2 ≤ kDelta m q lam δ)
    (hk_hi : kDelta m q lam δ ≤ (2 * m - 1) / 3 - m / 2)
    (hi1 : -(kDelta m q lam δ : ℤ) + (m % 2 : ℕ) ≤ i) (hi2 : i ≤ kDelta m q lam δ)
    (hα : α < q ^ ((kDelta m q lam δ : ℤ) + i + 1 - (m % 2 : ℕ)).toNat) :
    t * q ^ (((m / 2 : ℕ) : ℤ) + i).toNat + α < wDelta m q lam δ ↔
      t * q ^ (((m / 2 : ℕ) : ℤ) + i).toNat < wDelta m q lam δ := by
  refine ⟨fun h ↦ lt_of_le_of_lt (Nat.le_add_right _ _) h, fun htw ↦ ?_⟩
  obtain ⟨_, _, hs1, hs2, hs_pos, _⟩ := kDelta_sDelta_bounds hq hx_half hk_lo
  have hq0 : 0 < q := Nat.zero_lt_of_lt hq
  have h3k : 3 * kDelta m q lam δ ≤ m / 2 + 2 * (m % 2) - 1 := by omega
  let hiStart := (((m / 2 : ℕ) : ℤ) + i).toNat
  let sStart := (((m / 2 : ℕ) : ℤ) + sDelta m q lam δ).toNat
  change t * q ^ hiStart < wDelta m q lam δ at htw; change t * q ^ hiStart + α < wDelta m q lam δ
  have hα_hi : α < q ^ hiStart := lt_of_lt_of_le hα (Nat.pow_le_pow_right hq0 (by omega))
  have hα_s : α < q ^ sStart := lt_of_lt_of_le hα (Nat.pow_le_pow_right hq0 (by omega))
  rcases le_or_gt i (sDelta m q lam δ) with his | hsi
  · have hdvd_w : q ^ hiStart ∣ wDelta m q lam δ := by
      rw [wDelta_def]; refine dvd_sum fun ℓ hℓ ↦
        dvd_mul_of_dvd_right (Nat.pow_dvd_pow q (by have := (mem_Ico.mp hℓ).1; omega)) _
    rcases hdvd_w with ⟨u, hw⟩; rw [hw, mul_comm (q ^ hiStart) u] at htw ⊢
    have htu : t + 1 ≤ u := Nat.succ_le_of_lt ((Nat.mul_lt_mul_right (pow_pos hq0 _)).mp htw)
    exact lt_of_lt_of_le (by rw [add_one_mul]; omega) (Nat.mul_le_mul_right _ htu)
  · let loSum := ∑ ℓ ∈ Ico sStart hiStart, digit q (lam * (δ - 1)) ℓ * q ^ ℓ
    let hiSum := ∑ ℓ ∈ Ico hiStart (m / 2 + kDelta m q lam δ + 1),
      digit q (lam * (δ - 1)) ℓ * q ^ ℓ
    have hsplit : wDelta m q lam δ = loSum + hiSum := by
      rw [wDelta_def, ← sum_Ico_consecutive _ (by omega : sStart ≤ hiStart) (by omega)]
    have hlo_ge : q ^ sStart ≤ loSum := le_trans (Nat.le_mul_of_pos_left _ hs_pos)
      (single_le_sum (f := fun ℓ ↦ digit q (lam * (δ - 1)) ℓ * q ^ ℓ)
        (fun _ _ ↦ Nat.zero_le _) (mem_Ico.mpr ⟨le_rfl, by omega⟩))
    have hlo_lt : loSum < q ^ hiStart := lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg
      (fun ℓ hℓ ↦ mem_range.mpr (mem_Ico.mp hℓ).2) (fun _ _ _ ↦ Nat.zero_le _))
      (sum_digit_coeff_lt hq hiStart (digit q (lam * (δ - 1))) (fun _ _ ↦ digit_lt hq0 _ _)).1
    have hdvd_hi : q ^ hiStart ∣ hiSum := dvd_sum fun ℓ hℓ ↦
      dvd_mul_of_dvd_right (Nat.pow_dvd_pow q (mem_Ico.mp hℓ).1) _
    rcases hdvd_hi with ⟨u, hhi_eq⟩; rw [hsplit, hhi_eq, mul_comm (q ^ hiStart) u] at htw ⊢
    have htu : t ≤ u := Nat.le_of_lt_succ ((Nat.mul_lt_mul_right (pow_pos hq0 hiStart)).mp
      (by rw [Nat.succ_mul]; omega))
    have := Nat.mul_le_mul_right (q ^ hiStart) htu; omega

private lemma card_t_alpha_fiber {q lam : ℕ} {s : ℤ} (hiStart : ℕ) (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) (G TSet : Finset ℕ) (hb : ∀ t ∈ TSet, mulPowFloor q t s < q ^ hiStart)
    (hiff : ∀ a, a ∈ G ↔ ∃ t ∈ TSet, ∃ α, a = t * q ^ hiStart + α ∧
      1 ≤ α ∧ α ≤ mulPowFloor q t s ∧ ¬ q ∣ α ∧ lam ∣ a) :
    #G = ∑ t ∈ TSet, ((mulPowFloor q t s + t) / lam - (mulPowFloor q t (s - 1) + t) / lam) := by
  have hq0 : 0 < q := Nat.zero_lt_of_lt hq
  let S := TSet.sigma fun t ↦ (Icc 1 (mulPowFloor q t s)).filter (fun α ↦ ¬ q ∣ α ∧ lam ∣ α + t)
  have hbij : #S = #G := card_bij (fun p _ ↦ p.1 * q ^ hiStart + p.2)
    (fun ⟨t, α⟩ hp ↦ by
      rcases mem_filter.mp (mem_sigma.mp hp).2 with ⟨hα, hnd_α, hdvd_αt⟩
      exact (hiff _).mpr ⟨t, (mem_sigma.mp hp).1, α, rfl, (mem_Icc.mp hα).1, (mem_Icc.mp hα).2,
        hnd_α, (dvd_mul_pow_add_iff hq hdvd).mpr (add_comm α t ▸ hdvd_αt)⟩)
    (fun ⟨t₁, α₁⟩ h₁ ⟨t₂, α₂⟩ h₂ heq ↦ by
      have h1a := (mem_Icc.mp (mem_filter.mp (mem_sigma.mp h₁).2).1).2
      have h2a := (mem_Icc.mp (mem_filter.mp (mem_sigma.mp h₂).2).1).2
      obtain ⟨rfl, rfl⟩ := mul_add_inj (lt_of_le_of_lt h1a (hb t₁ (mem_sigma.mp h₁).1))
        (lt_of_le_of_lt h2a (hb t₂ (mem_sigma.mp h₂).1)) heq; rfl)
    (fun a ha ↦ by
      rcases (hiff a).mp ha with ⟨t, ht, α, rfl, hα1, hα_mpf, hnd_α, hdvd_a⟩
      exact ⟨⟨t, α⟩, mem_sigma.mpr ⟨ht, mem_filter.mpr ⟨mem_Icc.mpr ⟨hα1, hα_mpf⟩, hnd_α,
        add_comm t α ▸ (dvd_mul_pow_add_iff hq hdvd).mp hdvd_a⟩⟩, rfl⟩)
  rw [← hbij, card_sigma]; exact sum_congr rfl fun t _ ↦ by
    rw [le1 q lam _ t hq0 (by omega) hdvd, ← mulPowFloor_pred_eq_div hq0 t]

private lemma card_Ico_wDelta_aux {m q lam δ : ℕ} (hm4 : 4 ≤ m) (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) (hx_half : q ^ (m / 2) ≤ lam * (δ - 1))
    (hk_lo : m % 2 ≤ kDelta m q lam δ) (hk_hi : kDelta m q lam δ ≤ (2 * m - 1) / 3 - m / 2) :
    #(((Ico (q ^ (m / 2 + kDelta m q lam δ)) (wDelta m q lam δ)) ∩ cosetTarget m q).filter
      (fun a ↦ lam ∣ a)) =
      ∑ i ∈ Icc (-(kDelta m q lam δ : ℤ) + (m % 2 : ℕ)) (kDelta m q lam δ),
        ∑ t ∈ TiSet m q lam δ i, ((mulPowFloor q t (2 * i - (m % 2 : ℕ)) + t) / lam -
          (mulPowFloor q t (2 * i - (m % 2 : ℕ) - 1) + t) / lam) := by
  obtain ⟨_, hhi, _, _, _, _⟩ := kDelta_sDelta_bounds hq hx_half hk_lo
  have hq0 : 0 < q := Nat.zero_lt_of_lt hq
  have h3k : 3 * kDelta m q lam δ ≤ m / 2 + 2 * (m % 2) - 1 := by omega
  have hw_lt := lt_of_le_of_lt (wDelta_le_self hq hhi) hhi
  have hbi := cosetTarget_inter_Ico hm4 hq hk_lo hk_hi
  have hdisj := pairwiseDisjoint_cosetBlock (q := q) hm4 hk_lo hk_hi
  let idx := Icc (-(kDelta m q lam δ : ℤ) + (m % 2 : ℕ)) (kDelta m q lam δ)
  let G := fun i ↦ (cosetBlock m q (kDelta m q lam δ) i).filter fun a ↦
    a < wDelta m q lam δ ∧ lam ∣ a
  have hpart : (((Ico (q ^ (m / 2 + kDelta m q lam δ)) (wDelta m q lam δ)) ∩
      cosetTarget m q).filter (fun a ↦ lam ∣ a)) = idx.biUnion G := by
    ext a; simp only [G, mem_filter, mem_inter, mem_biUnion, mem_Ico]
    refine ⟨fun ⟨⟨⟨ha1, ha2⟩, haX⟩, hd⟩ ↦ ?_, fun ⟨i, hi, haF, ha2, hd⟩ ↦ ?_⟩
    · rcases mem_biUnion.mp (hbi ▸ mem_inter.mpr ⟨haX, mem_Ico.mpr ⟨ha1, lt_trans ha2 hw_lt⟩⟩)
        with ⟨i, hi, haF⟩; exact ⟨i, hi, haF, ha2, hd⟩
    · have hmem := hbi.symm ▸ mem_biUnion.mpr ⟨i, hi, haF⟩
      exact ⟨⟨⟨(mem_Ico.mp (mem_inter.mp hmem).2).1, ha2⟩, (mem_inter.mp hmem).1⟩, hd⟩
  have hdisjG : (↑idx : Set ℤ).PairwiseDisjoint G := fun i hi j hj hij ↦
    disjoint_left.mpr fun a hai haj ↦ disjoint_left.mp (hdisj hi hj hij)
      (mem_filter.mp hai).1 (mem_filter.mp haj).1
  rw [hpart, card_biUnion hdisjG]; refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_Icc] at hi; let hiStart := (((m / 2 : ℕ) : ℤ) + i).toNat
  have ht_hi_of_Ti : ∀ t ∈ TiSet m q lam δ i, t < q ^ ((kDelta m q lam δ : ℤ) - i + 1).toNat := by
    intro t ht; refine (Nat.mul_lt_mul_right (pow_pos hq0 hiStart)).mp ?_
    rw [← pow_add, show ((kDelta m q lam δ : ℤ) - i + 1).toNat + hiStart =
      m / 2 + kDelta m q lam δ + 1 by omega]; exact lt_trans ((mem_TiSet hq0).mp ht).2.1 hw_lt
  refine card_t_alpha_fiber hiStart hq hlam hdvd (G i) (TiSet m q lam δ i)
    (fun t ht ↦ lt_of_lt_of_le (mpf_lt_pow_lowLen hq (by omega) hi.1 hi.2
      (ht_hi_of_Ti t ht) le_rfl) (Nat.pow_le_pow_right hq0 (by omega))) (fun a ↦ ?_)
  simp only [G, mem_filter, mem_cosetBlock_iff hm4 hq hk_hi hi.1 hi.2, mem_TiSet hq0]
  refine ⟨fun ⟨⟨t, α, ha_eq, ht_lo, ht_hi, hnd_t, hα1, hα_mpf, hnd_α⟩, haw, hd⟩ ↦ ?_,
    fun ⟨t, ⟨ht_lo, htw, hnd_t⟩, α, ha_eq, hα1, hα_mpf, hnd_α, hd⟩ ↦ ?_⟩
  · exact ⟨t, ⟨ht_lo, (lt_wDelta_iff hm4 hq hx_half hk_lo hk_hi hi.1 hi.2
      (mpf_lt_pow_lowLen hq (by omega) hi.1 hi.2 ht_hi hα_mpf)).mp (ha_eq ▸ haw), hnd_t⟩,
      α, ha_eq, hα1, hα_mpf, hnd_α, hd⟩
  · have ht_hi := ht_hi_of_Ti t ((mem_TiSet hq0).mpr ⟨ht_lo, htw, hnd_t⟩)
    exact ⟨⟨t, α, ha_eq, ht_lo, ht_hi, hnd_t, hα1, hα_mpf, hnd_α⟩, ha_eq ▸ (lt_wDelta_iff hm4 hq
      hx_half hk_lo hk_hi hi.1 hi.2 (mpf_lt_pow_lowLen hq (by omega) hi.1 hi.2 ht_hi hα_mpf)).mpr
      htw, hd⟩

/-- Natural-number double-sum formula for `[q ^ (m / 2 + kDelta), wDelta) ∩ S_set` (odd `m`). -/
theorem card_Ico_wDelta_inter_S_odd_nat {m q lam δ : ℕ} (hm : Odd m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hδ_lo : (q ^ (m - m / 2) - 1) / lam + 1 < δ)
    (hδ_hi : δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1) :
    #(((Finset.Ico (q ^ (m / 2 + kDelta m q lam δ)) (wDelta m q lam δ)) ∩ S_set m q).filter
      (fun a ↦ lam ∣ a)) = ∑ i ∈ Finset.Icc (-(kDelta m q lam δ : ℤ) + 1) (kDelta m q lam δ),
        ∑ t ∈ TiSet m q lam δ i, ((mulPowFloor q t (2 * i - 1) + t) / lam -
          (mulPowFloor q t (2 * i - 2) + t) / lam) := by
  obtain ⟨_, _, hx_half, hk_lo, hk_hi⟩ := delta_mul_bounds hm4 hq hlam hdvd hδ_lo hδ_hi
  simpa only [cosetTarget, hm, ↓reduceIte, Nat.odd_iff.mp hm, Nat.cast_one,
    show ∀ i : ℤ, 2 * i - 1 - 1 = 2 * i - 2 from fun _ ↦ by ring] using
    card_Ico_wDelta_aux hm4 hq hlam hdvd hx_half hk_lo hk_hi

/-- Rational double-sum formula for `[q ^ (m / 2 + kDelta), wDelta) ∩ S_set` (odd `m`). -/
theorem card_Ico_wDelta_inter_S_odd {m q lam δ : ℕ} (hm : Odd m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hδ_lo : (q ^ (m - m / 2) - 1) / lam + 1 < δ)
    (hδ_hi : δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1) :
    (#(((Finset.Ico (q ^ (m / 2 + kDelta m q lam δ)) (wDelta m q lam δ)) ∩ S_set m q).filter
      (fun a ↦ lam ∣ a)) : ℚ) = ∑ i ∈ Finset.Icc (-(kDelta m q lam δ : ℤ) + 1) (kDelta m q lam δ),
        ∑ t ∈ TiSet m q lam δ i, ((((mulPowFloor q t (2 * i - 1) + t) / lam : ℕ) : ℚ) -
          (((mulPowFloor q t (2 * i - 2) + t) / lam : ℕ) : ℚ)) := by
  rw [card_Ico_wDelta_inter_S_odd_nat hm hm4 hq hlam hdvd hδ_lo hδ_hi]; push_cast
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun t _ ↦ Nat.cast_sub
    (Nat.div_le_div_right (Nat.add_le_add_right ?_ t))
  simpa [show 2 * i - 2 + 1 = 2 * i - 1 by ring] using
    mulPowFloor_le_succ (Nat.zero_lt_of_lt hq) t (2 * i - 2)

/-- Natural-number double-sum formula for `[q ^ (m / 2 + kDelta), wDelta) ∩ (S_set ∪ H_set)`. -/
theorem card_Ico_wDelta_inter_SH_even_nat {m q lam δ : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hδ_lo : (q ^ (m - m / 2) - 1) / lam + 1 < δ)
    (hδ_hi : δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1) :
    #(((Finset.Ico (q ^ (m / 2 + kDelta m q lam δ)) (wDelta m q lam δ)) ∩
      (S_set m q ∪ H_set m q)).filter (fun a ↦ lam ∣ a)) =
      ∑ i ∈ Finset.Icc (-(kDelta m q lam δ : ℤ)) (kDelta m q lam δ),
        ∑ t ∈ TiSet m q lam δ i, ((mulPowFloor q t (2 * i) + t) / lam -
          (mulPowFloor q t (2 * i - 1) + t) / lam) := by
  obtain ⟨_, _, hx_half, hk_lo, hk_hi⟩ := delta_mul_bounds hm4 hq hlam hdvd hδ_lo hδ_hi
  simpa only [cosetTarget, Nat.not_odd_iff_even.mpr hm, ↓reduceIte, Nat.even_iff.mp hm,
    Nat.cast_zero, add_zero, sub_zero] using
    card_Ico_wDelta_aux hm4 hq hlam hdvd hx_half hk_lo hk_hi

/-- Rational double-sum formula for `[q ^ (m / 2 + kDelta), wDelta) ∩ (S_set ∪ H_set)`. -/
theorem card_Ico_wDelta_inter_SH_even {m q lam δ : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hδ_lo : (q ^ (m - m / 2) - 1) / lam + 1 < δ)
    (hδ_hi : δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1) :
    (#(((Finset.Ico (q ^ (m / 2 + kDelta m q lam δ)) (wDelta m q lam δ)) ∩
      (S_set m q ∪ H_set m q)).filter (fun a ↦ lam ∣ a)) : ℚ) =
      ∑ i ∈ Finset.Icc (-(kDelta m q lam δ : ℤ)) (kDelta m q lam δ),
        ∑ t ∈ TiSet m q lam δ i, ((((mulPowFloor q t (2 * i) + t) / lam : ℕ) : ℚ) -
          (((mulPowFloor q t (2 * i - 1) + t) / lam : ℕ) : ℚ)) := by
  rw [card_Ico_wDelta_inter_SH_even_nat hm hm4 hq hlam hdvd hδ_lo hδ_hi]; push_cast
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun t _ ↦ Nat.cast_sub
    (Nat.div_le_div_right (Nat.add_le_add_right ?_ t))
  simpa [show 2 * i - 1 + 1 = 2 * i by ring] using
    mulPowFloor_le_succ (Nat.zero_lt_of_lt hq) t (2 * i - 1)

private lemma card_Ico_H_eq_Icc {m q lam k T : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hdvd : lam ∣ q - 1) (hk : k ≤ (2 * m - 1) / 3 - m / 2) (hT_lo : q ^ k ≤ T)
    (hT_hi : T ≤ q ^ (k + 1)) :
    #(((Ico (q ^ (m / 2 + k)) (T * q ^ (m / 2))) ∩ H_set m q).filter (fun a ↦ lam ∣ a)) =
      #((Icc (q ^ k) (T - 1)).filter (fun c ↦ lam ∣ 2 * c ∧ ¬ q ∣ c)) := by
  have hp : m % 2 = 0 := Nat.even_iff.mp hm; have hq0 : 0 < q := Nat.zero_lt_of_lt hq
  have hT_pow : T * q ^ (m / 2) ≤ q ^ (m / 2 + k + 1) := by
    rw [show m / 2 + k + 1 = (k + 1) + m / 2 by omega, pow_add]
    exact Nat.mul_le_mul_right _ hT_hi
  rw [card_Ico_H_dvd hm hm4 hq hdvd hk le_rfl hT_pow]
  congr 1; ext c; rw [mem_filter, mem_filter, mem_Ico, mem_Icc]
  have hT1 : 1 ≤ T := le_trans (Nat.one_le_pow k q hq0) hT_lo
  refine ⟨fun ⟨⟨hc_lo, _⟩, hnd, hd2, _, hcB⟩ ↦ ⟨⟨hc_lo, ?_⟩, hd2, hnd⟩,
    fun ⟨⟨hc_lo, hc_hi⟩, hd2, hnd⟩ ↦ ?_⟩
  · have hcT : c < T := (Nat.mul_lt_mul_right (pow_pos hq0 _)).mp
      (lt_of_le_of_lt (Nat.le_add_right _ _) hcB); omega
  · have hcT : c < T := by omega
    have hc_k1 : c < q ^ (k + 1) := lt_of_lt_of_le hcT hT_hi
    have hc_qh : c < q ^ (m / 2) := lt_of_lt_of_le hc_k1 (Nat.pow_le_pow_right hq0 (by omega))
    refine ⟨⟨hc_lo, hc_k1⟩, hnd, hd2, ?_,
      lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right _ hcT)⟩
    rw [add_comm (m / 2) k, pow_add]
    exact le_trans (Nat.mul_le_mul_right _ hc_lo) (Nat.le_add_right _ _)

private lemma pow_sub_one_div_self {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (q ^ k - 1) / q = q ^ (k - 1) - 1 := by
  have heq : q ^ k - 1 = (q ^ (k - 1) - 1) * q + (q - 1) := by
    have hp : q ^ k = q ^ (k - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hk]
    zify [Nat.one_le_pow (k - 1) q (by omega), Nat.one_le_pow k q (by omega),
      show 1 ≤ q by omega] at hp ⊢; linarith
  rw [heq, mul_comm _ q, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]

private lemma cast_mul_pow_sub_div {q lam c j : ℕ} (hq : 2 ≤ q) (hlam : 1 ≤ lam)
    (hdvd : lam ∣ q - 1) :
    (((c * (q ^ j - 1)) / lam : ℕ) : ℚ) = (c : ℚ) * ((q : ℚ) ^ j - 1) / (lam : ℚ) := by
  have hmul := congrArg (Nat.cast (R := ℚ))
    (Nat.div_mul_cancel (dvd_mul_of_dvd_right (dvd_pow_sub_one_of_dvd hdvd j) c))
  push_cast [Nat.one_le_pow j q (by omega)] at hmul
  exact eq_div_of_mul_eq (by exact_mod_cast (by omega : lam ≠ 0)) hmul

private lemma lll8_rat {q lam a b : ℕ} (hq : 0 < q) (hlam : 0 < lam) (hdvd : lam ∣ q - 1)
    (ha : 1 ≤ a) (hab : a - 1 ≤ b) :
    (#((Icc a b).filter (fun α ↦ lam ∣ 2 * α ∧ ¬ q ∣ α)) : ℚ) =
      let c : ℕ := if Odd lam then 1 else 2
      ((c * b / lam : ℕ) : ℚ) - ((c * (a - 1) / lam : ℕ) : ℚ) -
        ((c * (b / q) / lam : ℕ) : ℚ) + ((c * ((a - 1) / q) / lam : ℕ) : ℚ) := by
  have h := congrArg (Int.cast (R := ℚ)) (lll8_nat q lam a b hq hlam hdvd ha hab)
  rw [Int.cast_natCast] at h; rw [h]; dsimp only
  split_ifs <;> simp only [one_mul, Int.cast_sub, Int.cast_add, Int.cast_natCast]

/-- Rational formula for multiples of `lam` in the lower half-order slice of `H_set m q`. -/
theorem card_Ico_high_inter_H_even {m q lam δ : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hδ_lo : (q ^ (m - m / 2) - 1) / lam + 1 < δ)
    (hδ_hi : δ ≤ (q ^ ((2 * m - 1) / 3 + 1) - 1) / lam + 1) :
    (#(((Finset.Ico (q ^ (m / 2 + kDelta m q lam δ))
      (∑ ℓ ∈ Finset.Ico (m / 2) (m / 2 + kDelta m q lam δ + 1),
        digit q (lam * (δ - 1)) ℓ * q ^ ℓ)) ∩ H_set m q).filter (fun a ↦ lam ∣ a)) : ℚ) =
      if kDelta m q lam δ = 0 then (⌊(((digit q (lam * (δ - 1)) (m / 2) : ℤ) - 1 : ℤ) : ℚ) *
        (3 + (-1 : ℚ) ^ lam) / (2 * (lam : ℚ))⌋ : ℚ)
      else (⌊(phiDelta m q lam δ : ℚ) * (3 + (-1 : ℚ) ^ lam) / (2 * (lam : ℚ))⌋ : ℚ) -
        (⌊((phiDelta m q lam δ / q : ℕ) : ℚ) * (3 + (-1 : ℚ) ^ lam) / (2 * (lam : ℚ))⌋ : ℚ) -
        (q : ℚ) ^ (kDelta m q lam δ - 1) * ((q : ℚ) - 1) *
          (3 + (-1 : ℚ) ^ lam) / (2 * (lam : ℚ)) := by
  obtain ⟨_, _, hx_half, hk_lo, hk_hi⟩ := delta_mul_bounds hm4 hq hlam hdvd hδ_lo hδ_hi
  have hq0 : 0 < q := Nat.zero_lt_of_lt hq; split_ifs with hk0
  · obtain ⟨hlo, hhi, _, _, _, _⟩ := kDelta_sDelta_bounds hq hx_half hk_lo
    rw [hk0, add_zero] at hlo hhi; rw [hk0, add_zero, sum_Ico_succ_top le_rfl,
      Ico_self, sum_empty, zero_add]; set d := digit q (lam * (δ - 1)) (m / 2)
    have hd_pos : 1 ≤ d := digit_top_pos_of_mem_Ico hq hlo hhi
    have hd_lt : d < q := digit_lt hq0 _ _
    have hcard := card_Ico_H_eq_Icc (k := 0) (T := d) hm hm4 hq hdvd (by omega)
      (by simpa using hd_pos) (by simpa using hd_lt.le); rw [add_zero, pow_zero] at hcard
    have hz : (#(((Ico (q ^ (m / 2)) (d * q ^ (m / 2))) ∩ H_set m q).filter
        (fun a ↦ lam ∣ a)) : ℤ) =
        ⌊(((d : ℤ) - 1 : ℤ) : ℚ) * (3 + (-1 : ℚ) ^ lam) / (2 * (lam : ℚ))⌋ := by
      rw [hcard, lll8_nat q lam 1 (d - 1) hq0 (by omega) hdvd le_rfl (by omega), Nat.sub_self,
        Nat.div_eq_of_lt (by omega : d - 1 < q), show (((d : ℤ) - 1 : ℤ) : ℚ) = ((d - 1 : ℕ) : ℚ)
          by rw [show (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) by omega]; norm_cast,
        floor_mul_three_add_neg_one_pow (d - 1) lam lam]; split_ifs <;> simp
    exact_mod_cast hz
  · have hk1 : 1 ≤ kDelta m q lam δ := Nat.pos_of_ne_zero hk0
    obtain ⟨hhigh_eq, _, hT_lo, hT_hi⟩ := highSum_spec hq hx_half hk_lo; let k := kDelta m q lam δ
    let T := ∑ ℓ ∈ Ico (m / 2) (m / 2 + k + 1), digit q (lam * (δ - 1)) ℓ * q ^ (ℓ - m / 2)
    change _ = T * q ^ (m / 2) at hhigh_eq; change q ^ k ≤ T at hT_lo; change T < q ^ (k + 1)
      at hT_hi
    have hphi_eq : T - 1 = phiDelta m q lam δ := by rw [phiDelta_def]
    have hcard := hphi_eq ▸ card_Ico_H_eq_Icc hm hm4 hq hdvd hk_hi hT_lo hT_hi.le
    rw [hhigh_eq, hcard, lll8_rat hq0 (by omega) hdvd (Nat.one_le_pow k q hq0)
      (hphi_eq ▸ Nat.sub_le_sub_right hT_lo 1), pow_sub_one_div_self hq hk1,
      floor_mul_three_add_neg_one_pow (phiDelta m q lam δ) lam lam,
      floor_mul_three_add_neg_one_pow (phiDelta m q lam δ / q) lam lam]; dsimp only
    have hqk : (q : ℚ) ^ k = (q : ℚ) ^ (k - 1) * (q : ℚ) := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]
    have hlamQ : (lam : ℚ) ≠ 0 := by exact_mod_cast (by omega : lam ≠ 0)
    rcases Nat.even_or_odd lam with hE | hO
    · simp only [Nat.not_odd_iff_even.mpr hE, ↓reduceIte, hE.neg_one_pow, Int.cast_natCast]
      rw [cast_mul_pow_sub_div hq hlam hdvd (c := 2) (j := k),
        cast_mul_pow_sub_div hq hlam hdvd (c := 2) (j := k - 1), hqk]; field_simp [hlamQ]; ring
    · simp only [hO, ↓reduceIte, hO.neg_one_pow, Int.cast_natCast, one_mul]
      have h1a := cast_mul_pow_sub_div hq hlam hdvd (c := 1) (j := k)
      have h1b := cast_mul_pow_sub_div hq hlam hdvd (c := 1) (j := k - 1)
      simp only [one_mul, Nat.cast_one] at h1a h1b; rw [h1a, h1b, hqk]; field_simp [hlamQ]; ring

private lemma card_cosetBlock_dvd {m q lam k : ℕ} {i : ℤ} (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hk_hi : k ≤ (2 * m - 1) / 3 - m / 2)
    (hi1 : -(k : ℤ) + (m % 2 : ℕ) ≤ i) (hi2 : i ≤ k) :
    #((cosetBlock m q k i).filter (fun a ↦ lam ∣ a)) =
      ∑ t ∈ (Ico (q ^ ((k : ℤ) - i).toNat) (q * q ^ ((k : ℤ) - i).toNat)).filter
        (fun t ↦ ¬ q ∣ t), ((mulPowFloor q t (2 * i - (m % 2 : ℕ)) + t) / lam -
          (mulPowFloor q t (2 * i - (m % 2 : ℕ) - 1) + t) / lam) := by
  have hq0 : 0 < q := Nat.zero_lt_of_lt hq
  have h3k : 3 * k ≤ m / 2 + 2 * (m % 2) - 1 := by omega
  have hpow_succ : q * q ^ ((k : ℤ) - i).toNat = q ^ ((k : ℤ) - i + 1).toNat := by
    rw [← pow_succ', show ((k : ℤ) - i).toNat + 1 = ((k : ℤ) - i + 1).toNat by omega]
  refine card_t_alpha_fiber (((m / 2 : ℕ) : ℤ) + i).toNat hq hlam hdvd _ _ (fun t ht ↦
    lt_of_lt_of_le (mpf_lt_pow_lowLen hq (by omega) hi1 hi2
      (hpow_succ ▸ (mem_Ico.mp (mem_filter.mp ht).1).2) le_rfl)
      (Nat.pow_le_pow_right hq0 (by omega))) (fun a ↦ ?_)
  simp only [mem_filter, mem_Ico, hpow_succ, mem_cosetBlock_iff hm4 hq hk_hi hi1 hi2]
  exact ⟨fun ⟨⟨t, α, ha, h1, h2, h3, h4, h5, h6⟩, hd⟩ ↦
    ⟨t, ⟨⟨h1, h2⟩, h3⟩, α, ha, h4, h5, h6, hd⟩,
    fun ⟨t, ⟨⟨h1, h2⟩, h3⟩, α, ha, h4, h5, h6, hd⟩ ↦ ⟨⟨t, α, ha, h1, h2, h3, h4, h5, h6⟩, hd⟩⟩

/-- Counts multiples of `lam` in `AkSet m q k i` for odd `m ≥ 4` and `1 ≤ k`. -/
theorem card_AkSet_dvd_odd {m q lam k : ℕ} {i : ℤ} (hm : Odd m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hk1 : 1 ≤ k) (hk2 : k ≤ (2 * m - 1) / 3 - m / 2)
    (hi1 : -(k : ℤ) + 1 ≤ i) (hi2 : i ≤ k) :
    (#((AkSet m q k i).filter (fun a ↦ lam ∣ a)) : ℚ) =
      if -(k : ℤ) + 2 ≤ i ∧ i ≤ (k : ℤ) - 1 then
        ((q : ℚ) - 1) ^ 3 * ((q : ℚ) + 1) * (q : ℚ) ^ (2 * k - 3) / (2 * (lam : ℚ))
      else ((q : ℚ) - 1) ^ 2 * (q : ℚ) ^ (2 * k - 1) / (2 * (lam : ℚ)) := by
  have hp : m % 2 = 1 := Nat.odd_iff.mp hm
  have hcard := card_cosetBlock_dvd (lam := lam) hm4 hq hlam hdvd hk2
    (by simpa [hp] using hi1) hi2
  simp only [cosetBlock, hm, ↓reduceIte, hp, Nat.cast_one,
    show 2 * i - 1 - 1 = 2 * i - 2 by ring] at hcard
  rw [hcard, Nat.cast_sum, le5_eq1 q lam k q i hq (by omega) hdvd hk1 (by omega) le_rfl hi1 hi2]
  split_ifs
  · ring
  · rw [show (q : ℚ) ^ (2 * k - 1) = (q : ℚ) ^ (2 * k - 2) * (q : ℚ) by
      rw [← pow_succ, show 2 * k - 2 + 1 = 2 * k - 1 by omega]]; ring

/-- Counts multiples of `lam` in `BkSet m q k i` for even `m ≥ 4`, `1 ≤ k`, and `i ≠ 0`. -/
theorem card_BkSet_dvd_even {m q lam k : ℕ} {i : ℤ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hk1 : 1 ≤ k) (hk2 : k ≤ (2 * m - 1) / 3 - m / 2)
    (hi1 : -(k : ℤ) ≤ i) (hi2 : i ≤ k) (hi0 : i ≠ 0) :
    (#((BkSet m q k i).filter (fun a ↦ lam ∣ a)) : ℚ) =
      if -(k : ℤ) + 1 ≤ i ∧ i ≤ (k : ℤ) - 1 then
        ((q : ℚ) - 1) ^ 3 * ((q : ℚ) + 1) * (q : ℚ) ^ (2 * k - 2) / (2 * (lam : ℚ))
      else ((q : ℚ) - 1) ^ 2 * (q : ℚ) ^ (2 * k) / (2 * (lam : ℚ)) := by
  have hp : m % 2 = 0 := Nat.even_iff.mp hm
  have hcard := card_cosetBlock_dvd (lam := lam) hm4 hq hlam hdvd hk2
    (by simpa [hp] using hi1) hi2
  simp only [cosetBlock, Nat.not_odd_iff_even.mpr hm, ↓reduceIte, hp, Nat.cast_zero, sub_zero]
    at hcard
  rw [hcard, Nat.cast_sum,
    le5_eq15 q lam k q i hq (by omega) hdvd hk1 (by omega) le_rfl hi1 hi2 hi0]; split_ifs
  · ring
  · rw [show (q : ℚ) ^ (2 * k) = (q : ℚ) ^ (2 * k - 1) * (q : ℚ) by
      rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]]; ring

/-- Counts multiples of `lam` in `BkSet m q k 0` for even `m ≥ 4` by `k = 0` vs `k ≥ 1`. -/
theorem card_BkSet_zero_dvd_even {m q lam k : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hk : k ≤ (2 * m - 1) / 3 - m / 2) :
    (#((BkSet m q k 0).filter (fun a ↦ lam ∣ a)) : ℚ) =
      if Odd lam then if k = 0 then (q : ℚ) * ((q : ℚ) - 1) / (2 * (lam : ℚ))
        else ((q : ℚ) - 1) ^ 2 / (2 * (lam : ℚ)) *
          ((q : ℚ) ^ (2 * k) - (q : ℚ) ^ (2 * k - 2) + (q : ℚ) ^ (k - 1))
      else if k = 0 then ((q : ℚ) + 1) * ((q : ℚ) - 1) / (2 * (lam : ℚ))
        else ((q : ℚ) - 1) ^ 2 / (2 * (lam : ℚ)) *
          ((q : ℚ) ^ (2 * k) - (q : ℚ) ^ (2 * k - 2) + 2 * (q : ℚ) ^ (k - 1)) := by
  have hp : m % 2 = 0 := Nat.even_iff.mp hm
  have hcard := card_cosetBlock_dvd (lam := lam) (i := 0) hm4 hq hlam hdvd hk (by simp [hp])
    (by omega)
  simp only [cosetBlock, Nat.not_odd_iff_even.mpr hm, ↓reduceIte, hp, Nat.cast_zero, mul_zero,
    sub_zero, zero_sub, mulPowFloor_of_nonneg q _ le_rfl, Int.toNat_zero, pow_zero, mul_one,
    mulPowFloor_of_neg q _ (by omega : (-1 : ℤ) < 0), show (- -1 : ℤ).toNat = 1 by rfl,
    pow_one, ← two_mul] at hcard
  have hden : (2 * (lam : ℚ)) ≠ 0 := by positivity
  have hlamQ : (lam : ℚ) ≠ 0 := by exact_mod_cast (by omega : lam ≠ 0)
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp only [Int.ofNat_zero, Int.toNat_zero, pow_zero, mul_one, ↓reduceIte] at hcard ⊢
    have hfilt : (Ico 1 q).filter (fun t ↦ ¬ q ∣ t) = Ico 1 q :=
      filter_eq_self.mpr fun t ht hd ↦ by
        have := Nat.le_of_dvd (mem_Ico.mp ht).1 hd; have := (mem_Ico.mp ht).2; omega
    have hsum0 : ∑ t ∈ Ico 1 q, (2 * t / lam - (t / q + t) / lam) =
        ∑ t ∈ Ico 1 q, ((2 * t + 0) / lam - (t + 0) / lam) := sum_congr rfl fun t ht ↦ by
      rw [Nat.div_eq_of_lt (mem_Ico.mp ht).2, zero_add, add_zero, add_zero]
    rw [hfilt, hsum0] at hcard; have hll := hcard ▸ congrArg (Nat.cast (R := ℚ))
      (ll9_nat q lam 0 (Nat.zero_lt_of_lt hq) (by omega) hdvd ⟨0, rfl⟩)
    have hq1 : 1 ≤ q := by omega
    split_ifs at hll ⊢ <;> · push_cast [hq1] at hll; exact eq_div_of_mul_eq hden (by linarith)
  · simp only [hk1.ne', ↓reduceIte, Int.toNat_natCast] at hcard ⊢
    rw [hcard, Nat.cast_sum, lema12 q lam k q hq (by omega) hdvd hk1 (by omega)]
    have hq2k : (q : ℚ) ^ (2 * k) = (q : ℚ) ^ (2 * k - 2) * (q : ℚ) ^ 2 := by
      rw [← pow_add, show 2 * k - 2 + 2 = 2 * k by omega]
    rcases Nat.even_or_odd lam with hE | hO
    · simp only [Nat.not_odd_iff_even.mpr hE, ↓reduceIte, hE.neg_one_pow]
      rw [hq2k]; field_simp [hlamQ]; ring
    · simp only [hO, ↓reduceIte, hO.neg_one_pow]; rw [hq2k]; field_simp [hlamQ]; ring

/-- Counts multiples of `lam` in `[q ^ (m / 2 + k), q ^ (m / 2 + k + 1)) ∩ H_set` for even `m`. -/
theorem card_Ico_pow_inter_H_dvd_even {m q lam k : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hlam : 1 ≤ lam) (hdvd : lam ∣ q - 1) (hk : k ≤ (2 * m - 1) / 3 - m / 2) :
    (#(((Finset.Ico (q ^ (m / 2 + k)) (q ^ (m / 2 + k + 1))) ∩ H_set m q).filter
      (fun a ↦ lam ∣ a)) : ℚ) =
      if Odd lam then if k = 0 then ((q : ℚ) - 1) / (lam : ℚ)
        else ((q : ℚ) - 1) ^ 2 * (q : ℚ) ^ (k - 1) / (lam : ℚ)
      else if k = 0 then 2 * ((q : ℚ) - 1) / (lam : ℚ)
        else 2 * ((q : ℚ) - 1) ^ 2 * (q : ℚ) ^ (k - 1) / (lam : ℚ) := by
  have hq0 : 0 < q := Nat.zero_lt_of_lt hq
  have hpow_top : q ^ (m / 2 + k + 1) = q ^ (k + 1) * q ^ (m / 2) := by
    rw [← pow_add, show k + 1 + m / 2 = m / 2 + k + 1 by omega]
  have hcard := hpow_top ▸ card_Ico_H_eq_Icc (T := q ^ (k + 1)) hm hm4 hq hdvd hk
    (Nat.pow_le_pow_right hq0 (Nat.le_succ k)) le_rfl
  rw [hcard, lll8_rat hq0 (by omega) hdvd (Nat.one_le_pow k q hq0)
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right hq0 (Nat.le_succ k)) 1)]
  dsimp only; set c : ℕ := if Odd lam then 1 else 2
  have hlamQ : (lam : ℚ) ≠ 0 := by exact_mod_cast (by omega : lam ≠ 0)
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp only [pow_zero, Nat.sub_self, mul_zero, Nat.zero_div, Nat.cast_zero, sub_zero, add_zero,
      ↓reduceIte]; rw [cast_mul_pow_sub_div hq hlam hdvd (c := c) (j := 1)]
    simp only [pow_one, Nat.div_eq_of_lt (by omega : q - 1 < q), mul_zero, Nat.zero_div,
      Nat.cast_zero, sub_zero]; dsimp only [c]; split_ifs <;> simp [one_mul]
  · simp only [hk1.ne', ↓reduceIte, pow_sub_one_div_self hq (Nat.succ_pos k),
      Nat.succ_sub_one, pow_sub_one_div_self hq hk1]
    rw [cast_mul_pow_sub_div hq hlam hdvd (c := c) (j := k + 1),
      cast_mul_pow_sub_div hq hlam hdvd (c := c) (j := k),
      cast_mul_pow_sub_div hq hlam hdvd (c := c) (j := k - 1),
      show (q : ℚ) ^ (k + 1) = (q : ℚ) ^ (k - 1) * (q : ℚ) ^ 2 by
        rw [← pow_add, show k - 1 + 2 = k + 1 by omega],
      show (q : ℚ) ^ k = (q : ℚ) ^ (k - 1) * (q : ℚ) by rw [← pow_succ, Nat.sub_add_cancel hk1]]
    dsimp only [c]; split_ifs
    · simp only [Nat.cast_one]; field_simp [hlamQ]; ring
    · simp only [Nat.cast_ofNat]; field_simp [hlamQ]; ring

end Papers.arxiv_2510_02020

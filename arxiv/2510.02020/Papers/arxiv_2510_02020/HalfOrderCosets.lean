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

public import Papers.arxiv_2510_02020.CyclotomicShifts

import Mathlib.Tactic

/-!
# Half-Order Cyclotomic Cosets and Sets `S_set`, `H_set`

Formalizes the Section 3 sets $\mathcal{S}$ (`S_set`) and $\mathcal{H}$ (`H_set`), together
with the half-order coset characterization Lemma `corr` (`[zheng2025, Cor 2]`) from Run Zheng,
Nung-Sing Sze, and Zejun Huang, *The dimension and Bose distance of some BCH codes of length
$\frac{q^m-1}{\lambda}$* (`arXiv:2510.02020v2`), under standard Lean axioms.

* **Main declarations**: `S_set`, `H_set`, `disjoint_S_set_H_set`,
  `not_isCosetLeader_of_mem_S_set`, `isCosetLeader_of_not_mem_S_set`,
  `isCosetLeader_and_card_of_not_mem_SH_odd`, `isCosetLeader_and_card_of_not_mem_SH_even`,
  `mem_H_set_iff`, `eq_mul_pow_add_of_mem_H_set`.
* **Source correspondence**: Section 3 sets $\mathcal{S}$, $\mathcal{H}$, and Lemma `corr`
  (`[zheng2025, Cor 2]`).
* **Source notes**: None.
-/

@[expose] public section

namespace Papers.arxiv_2510_02020

open Finset

/-- `q ∤ a` holds iff the units base-`q` digit `digit q a 0` is positive. -/
theorem not_dvd_iff_digit_zero_pos {q a : ℕ} : ¬ q ∣ a ↔ 0 < digit q a 0 := by
  rw [digit_zero_eq, Nat.dvd_iff_mod_eq_zero]; exact Nat.pos_iff_ne_zero.symm

/-- For `a ∈ [q ^ k, q ^ (k + 1))` with `2 ≤ q`, `0 < digit q a k`. -/
theorem digit_top_pos_of_mem_Ico {q k a : ℕ} (hq : 2 ≤ q) (ha1 : q ^ k ≤ a)
    (ha2 : a < q ^ (k + 1)) : 0 < digit q a k := by
  have hqk : 0 < q ^ k := pow_pos (by omega) k
  rw [digit_def, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hqk).mpr (by rwa [← pow_succ']))]
  exact (Nat.le_div_iff_mul_le hqk).mpr (by simpa using ha1)

/-- If all base-`q` digits of `a < q ^ m` in `[k, m)` vanish, then `a < q ^ k`. -/
theorem lt_pow_of_digits_zero {q k m a : ℕ} (hq : 2 ≤ q) (hm : k ≤ m) (ha : a < q ^ m)
    (hz : ∀ ℓ ∈ Finset.Ico k m, digit q a ℓ = 0) : a < q ^ k := by
  have hico : ∑ ℓ ∈ Finset.Ico k m, digit q a ℓ * q ^ ℓ = 0 :=
    Finset.sum_eq_zero fun ℓ hℓ ↦ by rw [hz ℓ hℓ, zero_mul]
  rw [← sum_digit_mul_pow_eq_self hq ha, ← Finset.sum_range_add_sum_Ico _ hm, hico, add_zero]
  exact (sum_digit_coeff_lt hq k (digit q a) (fun _ _ ↦ digit_lt (by omega) a _)).1

/-- Truncating a base-`q` digit sum at `n ≤ m` when digits in `[n, m)` vanish. -/
theorem sum_digit_range_eq_of_zero {q n m a : ℕ} (hnm : n ≤ m)
    (hz : ∀ ℓ ∈ Finset.Ico n m, digit q a ℓ = 0) :
    ∑ ℓ ∈ Finset.range m, digit q a ℓ * q ^ ℓ = ∑ ℓ ∈ Finset.range n, digit q a ℓ * q ^ ℓ := by
  have h0 : ∑ ℓ ∈ Finset.Ico n m, digit q a ℓ * q ^ ℓ = 0 :=
    Finset.sum_eq_zero fun ℓ hℓ ↦ by rw [hz ℓ hℓ, zero_mul]
  rw [← Finset.sum_range_add_sum_Ico (fun ℓ ↦ digit q a ℓ * q ^ ℓ) hnm, h0, add_zero]

/-- Evaluating the upper base-`q` digit slice `[r, m)` as `a / q ^ r`. -/
theorem sum_digit_Ico_eq_div {q r m a : ℕ} (hq : 2 ≤ q) (hr : r ≤ m) (ha : a < q ^ m) :
    ∑ ℓ ∈ Finset.Ico r m, digit q a ℓ * q ^ (ℓ - r) = a / q ^ r := by
  rw [sum_digit_Ico hq r m a, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (pow_pos (by omega) r)).mpr
    (by rwa [← pow_add, Nat.sub_add_cancel hr]))]

/-- Shifted upper base-`q` digit sum equals `a / q ^ r`. -/
theorem sum_digit_shift_eq_div {q r m a : ℕ} (hq : 2 ≤ q) (hr : r ≤ m) (ha : a < q ^ m) :
    ∑ ℓ ∈ Finset.range (m - r), digit q a (r + ℓ) * q ^ ℓ = a / q ^ r := by
  rw [← sum_digit_Ico_eq_div hq hr ha, Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Nat.add_sub_cancel_left]

/-- Digit `j + r` of the cyclic shift `(a * q ^ r) % (q ^ m - 1)` equals `digit q a j`. -/
theorem digit_mul_pow_mod_add {m q a r j : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q)
    (ha : a < q ^ m - 1) (hr : r < m) (hj : j + r < m) :
    digit q ((a * q ^ r) % (q ^ m - 1)) (j + r) = digit q a j := by
  rw [digit_mul_pow_mod hm hq ha hj, Nat.mod_eq_of_lt hr,
    show j + r + m - r = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Low digit `j < r` of `(a * q ^ r) % (q ^ m - 1)` wraps around to `j + m - r`. -/
theorem digit_mul_pow_mod_sub {m q a r j : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q)
    (ha : a < q ^ m - 1) (hr : r < m) (hj : j < r) :
    digit q ((a * q ^ r) % (q ^ m - 1)) j = digit q a (j + m - r) := by
  rw [digit_mul_pow_mod hm hq ha (hj.trans hr), Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (by omega)]

/-- A positive `j`-th base-`q` digit (`j < m`) forces `q ^ j ≤ a`. -/
theorem pow_le_of_digit_pos {q m a j : ℕ} (hq : 2 ≤ q) (ha : a < q ^ m) (hj : j < m)
    (hd : 0 < digit q a j) : q ^ j ≤ a := by
  rw [← sum_digit_mul_pow_eq_self hq ha]
  exact le_trans (Nat.le_mul_of_pos_left _ hd) (Finset.single_le_sum
    (f := fun ℓ ↦ digit q a ℓ * q ^ ℓ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hj))

/-- Base-`q` digit expressions for `(a * q ^ r % (q ^ m - 1)) / q ^ r` and `a / q ^ r`. -/
theorem div_shift_eq {m q a r N : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q) (ha_lt : a < q ^ m - 1)
    (hr : r < m) (hrN : r ≤ N) (hNm : N ≤ m) (haN : a < q ^ N)
    (hbN : (a * q ^ r) % (q ^ m - 1) < q ^ N) :
    ((a * q ^ r) % (q ^ m - 1)) / q ^ r = ∑ ℓ ∈ Finset.range (N - r), digit q a ℓ * q ^ ℓ ∧
      a / q ^ r = ∑ ℓ ∈ Finset.range (N - r), digit q a (r + ℓ) * q ^ ℓ := by
  refine ⟨?_, (sum_digit_shift_eq_div hq hrN haN).symm⟩
  rw [← sum_digit_shift_eq_div hq hrN hbN]
  exact Finset.sum_congr rfl fun ℓ hℓ ↦ by
    rw [Finset.mem_range] at hℓ
    rw [add_comm r ℓ, digit_mul_pow_mod_add hm hq ha_lt hr (by omega)]

/-- `S_set m q` ($\mathcal{S}$): integers `a ∈ [1, q^m - 2]` with `q ∤ a` that are not coset
leaders modulo `q^m - 1`. -/
def S_set (m q : ℕ) : Finset ℕ :=
  if h : 0 < q ^ m - 1 then
    let _ : NeZero (q ^ m - 1) := ⟨h.ne'⟩
    (Finset.Ico 1 (q ^ m - 1)).filter (fun a ↦ ¬ q ∣ a ∧ ¬ IsCosetLeader (q ^ m - 1) q a)
  else ∅

/-- `H_set m q` ($\mathcal{H}$): coset leaders `a ∈ [1, q^m - 2]` modulo `q^m - 1` whose
cyclotomic coset has cardinality `m / 2`. -/
def H_set (m q : ℕ) : Finset ℕ :=
  if h : 0 < q ^ m - 1 then
    let _ : NeZero (q ^ m - 1) := ⟨h.ne'⟩
    (Finset.Ico 1 (q ^ m - 1)).filter (fun a ↦ IsCosetLeader (q ^ m - 1) q a ∧
      #(ZMod.cyclotomicCoset (q ^ m - 1) q (a : ZMod (q ^ m - 1))) = m / 2)
  else ∅

/-- Membership characterization for `S_set`. -/
@[simp] theorem mem_S_set {m q a : ℕ} [NeZero (q ^ m - 1)] :
    a ∈ S_set m q ↔ 1 ≤ a ∧ a < q ^ m - 1 ∧ ¬ q ∣ a ∧ ¬ IsCosetLeader (q ^ m - 1) q a := by
  simp [S_set, NeZero.pos (q ^ m - 1), and_assoc]

/-- Membership characterization for `H_set`. -/
@[simp] theorem mem_H_set {m q a : ℕ} [NeZero (q ^ m - 1)] :
    a ∈ H_set m q ↔ 1 ≤ a ∧ a < q ^ m - 1 ∧ IsCosetLeader (q ^ m - 1) q a ∧
      #(ZMod.cyclotomicCoset (q ^ m - 1) q (a : ZMod (q ^ m - 1))) = m / 2 := by
  simp [H_set, NeZero.pos (q ^ m - 1), and_assoc]

/-- `S_set m q` and `H_set m q` are disjoint. -/
theorem disjoint_S_set_H_set (m q : ℕ) : Disjoint (S_set m q) (H_set m q) := by
  by_cases h : 0 < q ^ m - 1
  · let _ : NeZero (q ^ m - 1) := ⟨h.ne'⟩
    rw [Finset.disjoint_left]; intro a haS haH
    rw [mem_S_set] at haS; rw [mem_H_set] at haH; exact haS.2.2.2 haH.2.2.1
  · simp [S_set, h]

/-- Every element of `S_set m q` fails `IsCosetLeader (q ^ m - 1) q`. -/
theorem not_isCosetLeader_of_mem_S_set {m q a : ℕ} [NeZero (q ^ m - 1)] (ha : a ∈ S_set m q) :
    ¬ IsCosetLeader (q ^ m - 1) q a := (mem_S_set.mp ha).2.2.2

/-- If `1 ≤ a < q ^ m - 1`, `q ∤ a`, and `a ∉ S_set m q`, then `a` is a coset leader. -/
theorem isCosetLeader_of_not_mem_S_set {m q a : ℕ} [NeZero (q ^ m - 1)] (ha1 : 1 ≤ a)
    (ha_lt : a < q ^ m - 1) (hnd : ¬ q ∣ a) (haS : a ∉ S_set m q) :
    IsCosetLeader (q ^ m - 1) q a := by
  by_contra hlead; exact haS (mem_S_set.mpr ⟨ha1, ha_lt, hnd, hlead⟩)

/-- For odd `m ≥ 3` and `1 ≤ a < q ^ (m - m / 3)` with `q ∤ a` and `a ∉ S_set m q`, `a` is a
coset leader modulo `q ^ m - 1` with cyclotomic coset cardinality `m`. -/
theorem isCosetLeader_and_card_of_not_mem_SH_odd {m q a : ℕ} (hm : Odd m) (hm3 : 3 ≤ m)
    (hq : 2 ≤ q) (ha1 : 1 ≤ a) (ha : a < q ^ (m - m / 3)) (hnd : ¬ q ∣ a)
    (haS : a ∉ S_set m q) :
    IsCosetLeader (q ^ m - 1) q a ∧
      #(ZMod.cyclotomicCoset (q ^ m - 1) q (a : ZMod (q ^ m - 1))) = m := by
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos hm.pos hq).ne'⟩
  exact ⟨isCosetLeader_of_not_mem_S_set ha1
    (lt_of_lt_of_le ha (pow_lt_pow_sub_one hm3 hq (by omega)).le) hnd haS,
    card_coset_odd_lt hm hq ha1 ha⟩

/-- For even `m ≥ 4` and `1 ≤ a < q ^ (m - m / 3)` with `q ∤ a` and `a ∉ S_set m q ∪ H_set m q`,
`a` is a coset leader modulo `q ^ m - 1` with cyclotomic coset cardinality `m`. -/
theorem isCosetLeader_and_card_of_not_mem_SH_even {m q a : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hq : 2 ≤ q) (ha1 : 1 ≤ a) (ha : a < q ^ (m - m / 3)) (hnd : ¬ q ∣ a)
    (haSH : a ∉ S_set m q ∪ H_set m q) :
    IsCosetLeader (q ^ m - 1) q a ∧
      #(ZMod.cyclotomicCoset (q ^ m - 1) q (a : ZMod (q ^ m - 1))) = m := by
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos (by omega) hq).ne'⟩
  have ha_lt := lt_of_lt_of_le ha (pow_lt_pow_sub_one (m := m) (by omega) hq (by omega)).le
  have hlead := isCosetLeader_of_not_mem_S_set ha1 ha_lt hnd fun h ↦ haSH (mem_union_left _ h)
  have hcard := card_coset_even_lt hm (by omega) hq ha1 ha ha_lt
  split_ifs at hcard with hfix
  · exact absurd hcard fun heq ↦ haSH (mem_union_right _ (mem_H_set.mpr ⟨ha1, ha_lt, hlead, heq⟩))
  · exact ⟨hlead, hcard⟩

private lemma eq_mul_pow_add_of_even_digits {q h k a : ℕ} (hq : 2 ≤ q) (hk : k < h)
    (ha : a < q ^ (h + k + 1)) (hzero : ∀ ℓ ∈ Finset.Ico (k + 1) h, digit q a ℓ = 0)
    (heq : ∀ ℓ ∈ Finset.range (k + 1), digit q a (h + ℓ) = digit q a ℓ) :
    a = (a % q ^ h) * q ^ h + (a % q ^ h) := by
  have ha_qm : a < q ^ (h + h) := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))
  have hdiv : a / q ^ h = a % q ^ h := by
    rw [← sum_digit_shift_eq_div hq (by omega : h ≤ h + h) ha_qm,
      show h + h - h = h by omega, ← sum_digit_mul_pow hq h a]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_; rw [Finset.mem_range] at hℓ
    by_cases hℓk : ℓ < k + 1
    · rw [heq ℓ (Finset.mem_range.mpr hℓk)]
    · rw [digit_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))),
        hzero ℓ (Finset.mem_Ico.mpr ⟨by omega, hℓ⟩)]
  have hd := Nat.div_add_mod a (q ^ h); rw [hdiv, mul_comm (q ^ h)] at hd; exact hd.symm

/-- **Lemma `corr`** (`[zheng2025, Cor 2]`): for even `m ≥ 4`, `k ≤ (2*m - 1)/3 - m/2`, and
`a ∈ [q^(h+k), q^(h+k+1))` (`h = m / 2`), `a ∈ H_set m q` iff `a` has matching lower and upper
`k + 1` digits with `a_0 > 0`, `a_k > 0`, and zeros on `[k + 1, h - 1]`. -/
theorem mem_H_set_iff {m q k a : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hk : k ≤ (2 * m - 1) / 3 - m / 2)
    (ha : a ∈ Finset.Ico (q ^ (m / 2 + k)) (q ^ (m / 2 + k + 1))) :
    a ∈ H_set m q ↔
      0 < digit q a 0 ∧ 0 < digit q a k ∧
      (∀ ℓ ∈ Finset.Ico (k + 1) (m / 2), digit q a ℓ = 0) ∧
      (∀ ℓ ∈ Finset.range (k + 1), digit q a (m / 2 + ℓ) = digit q a ℓ) := by
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos (by omega) hq).ne'⟩
  rcases hm with ⟨h, rfl⟩; have hmh : (h + h) / 2 = h := by omega
  rw [hmh] at hk ha ⊢; rw [Finset.mem_Ico] at ha
  have h3k : 3 * k ≤ h - 1 := by omega
  have ha1 : 1 ≤ a := le_trans (Nat.one_le_pow _ _ (by omega)) ha.1
  have ha_lt_3 : a < q ^ (h + h - (h + h) / 3) :=
    lt_of_lt_of_le ha.2 (Nat.pow_le_pow_right (by omega) (by omega))
  have ha_lt_n : a < q ^ (h + h) - 1 :=
    lt_of_lt_of_le ha_lt_3 (pow_lt_pow_sub_one (by omega) hq (by omega)).le
  constructor
  · intro haH; rw [mem_H_set] at haH
    have hnd : ¬ q ∣ a := fun hd ↦ not_isCosetLeader_of_dvd (by omega)
      (coprime_pow_sub_one (by omega) hq) ha1 hd haH.2.2.1
    have hcard := card_coset_even_lt ⟨h, rfl⟩ (by omega) hq ha1 ha_lt_3 ha_lt_n
    rw [haH.2.2.2, hmh] at hcard
    have hfix : (a * q ^ h) % (q ^ (h + h) - 1) = a := by split_ifs at hcard with hfix <;> omega
    have hper : ∀ ℓ < h, digit q a (h + ℓ) = digit q a ℓ := fun ℓ hℓ ↦ by
      have h1 := digit_add_mod_of_mul_pow_mod (by omega) hq ha_lt_n hfix (by omega : ℓ < h + h)
      rwa [Nat.mod_eq_of_lt (by omega : ℓ + h < h + h), add_comm ℓ h] at h1
    refine ⟨not_dvd_iff_digit_zero_pos.mp hnd,
      (hper k (by omega)) ▸ digit_top_pos_of_mem_Ico hq ha.1 ha.2, fun ℓ hℓ ↦ ?_,
      fun ℓ hℓ ↦ hper ℓ (by rw [Finset.mem_range] at hℓ; omega)⟩
    rw [Finset.mem_Ico] at hℓ; rw [← hper ℓ hℓ.2]
    exact digit_eq_zero_of_lt (lt_of_lt_of_le ha.2 (Nat.pow_le_pow_right (by omega) (by omega)))
  · rintro ⟨h0, hkpos, hzero, heq⟩; have hq0 : 0 < q := by omega
    have ha_decomp := eq_mul_pow_add_of_even_digits hq (by omega) ha.2 hzero heq
    have hfix : (a * q ^ h) % (q ^ (h + h) - 1) = a := by
      have ha_mul : a * q ^ h = (a % q ^ h) * (q ^ (h + h) - 1) + a := by
        set s := a % q ^ h; zify [Nat.one_le_pow (h + h) q hq0]
        have hza : (a : ℤ) = (s : ℤ) * (q : ℤ) ^ h + (s : ℤ) := by exact_mod_cast ha_decomp
        rw [hza, pow_add]; ring
      rw [ha_mul, mul_comm (a % q ^ h), Nat.mul_add_mod, Nat.mod_eq_of_lt ha_lt_n]
    have hlead : IsCosetLeader (q ^ (h + h) - 1) q a := by
      rw [isCosetLeader_iff_forall_le]; refine ⟨ha_lt_n, fun r ↦ ?_⟩
      let n := q ^ (h + h) - 1
      have hr_mod : (a * q ^ r) % n = (a * q ^ (r % h)) % n := by
        have haZ : (a : ZMod n) * (q : ZMod n) ^ h = (a : ZMod n) :=
          (zmod_mul_pow_eq_iff ha_lt_n).mp hfix
        have haZ_mul : ∀ c : ℕ, (a : ZMod n) * (q : ZMod n) ^ (h * c) = (a : ZMod n) :=
          Nat.rec (by simp) fun _ ih ↦ by rw [Nat.mul_succ, pow_add, ← mul_assoc, ih, haZ]
        have hZ : ((a * q ^ r : ℕ) : ZMod n) = ((a * q ^ (r % h) : ℕ) : ZMod n) := by
          push_cast; conv_lhs => rw [← Nat.div_add_mod r h, pow_add, ← mul_assoc, haZ_mul]
        simpa only [ZMod.val_natCast] using congrArg ZMod.val hZ
      rw [hr_mod]; set s := r % h; have hsh : s < h := Nat.mod_lt r (by omega)
      rcases Nat.eq_zero_or_pos s with hs0 | hspos
      · rw [hs0, pow_zero, mul_one, Nat.mod_eq_of_lt ha_lt_n]
      · set b := (a * q ^ s) % n
        have hb_lt : b < q ^ (h + h) :=
          lt_of_lt_of_le (Nat.mod_lt _ (pow_sub_one_pos (by omega) hq)) (Nat.sub_le _ _)
        suffices q ^ (h + k + 1) ≤ b from (lt_of_lt_of_le ha.2 this).le
        let t := if s ≤ h - k - 1 then k else 0
        have ht_pos : 0 < digit q a (h + t) := by
          dsimp [t]; split_ifs
          · rwa [heq k (Finset.mem_range.mpr (Nat.lt_succ_self k))]
          · rw [Nat.add_zero]; exact (heq 0 (Finset.mem_range.mpr (Nat.succ_pos k))).symm ▸ h0
        have hj : h + t + s < h + h := by dsimp [t]; split_ifs <;> omega
        have hd := digit_mul_pow_mod_add (by omega) hq ha_lt_n (by omega : s < h + h) hj
        exact le_trans (Nat.pow_le_pow_right hq0 (by dsimp [t]; split_ifs <;> omega))
          (pow_le_of_digit_pos hq hb_lt hj (hd.symm ▸ ht_pos))
    exact mem_H_set.mpr ⟨ha1, ha_lt_n, hlead,
      by rw [card_coset_even_lt ⟨h, rfl⟩ (by omega) hq ha1 ha_lt_3 ha_lt_n, hmh,
        ite_eq_left_iff.mpr fun hc ↦ absurd hfix hc]⟩

/-- For `a ∈ H_set m q` in `[q^(h+k), q^(h+k+1))` (`m` even), `a = (a % q^h) * q^h + (a % q^h)`. -/
theorem eq_mul_pow_add_of_mem_H_set {m q k a : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hk : k ≤ (2 * m - 1) / 3 - m / 2)
    (ha : a ∈ Finset.Ico (q ^ (m / 2 + k)) (q ^ (m / 2 + k + 1))) (haH : a ∈ H_set m q) :
    a = (a % q ^ (m / 2)) * q ^ (m / 2) + (a % q ^ (m / 2)) := by
  have hmem := (mem_H_set_iff hm hm4 hq hk ha).mp haH
  rcases hm with ⟨h, rfl⟩; have hmh : (h + h) / 2 = h := by omega
  rw [hmh] at hk ha hmem ⊢; rw [Finset.mem_Ico] at ha
  exact eq_mul_pow_add_of_even_digits hq (by omega) ha.2 hmem.2.2.1 hmem.2.2.2


end Papers.arxiv_2510_02020

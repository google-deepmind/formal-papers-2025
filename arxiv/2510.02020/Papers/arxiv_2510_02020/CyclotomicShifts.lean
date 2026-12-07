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

public import Mathlib.Data.List.Lex
public import Papers.arxiv_2510_02020.BCHBasic

import Mathlib.Tactic

/-!
# Base-$q$ Expansions, Cyclic Shifts, and Coset-Leader Criteria

Formalizes the base-$q$ lexicographic representation, cyclic shift periodicity modulo $q^m - 1$,
and Section 3 coset-leader and coset-size results (Lemmas `lll` and `th1`) from Run Zheng,
Nung-Sing Sze, and Zejun Huang, *The dimension and Bose distance of some BCH codes of length
$\frac{q^m-1}{\lambda}$* (`arXiv:2510.02020v2`), under standard Lean axioms.

* **Main declarations**: `digit`, `qAdicVec`, `V_lt_iff`, `V_eq_iff`, `V_le_iff`,
  `mul_pow_mod_pow_sub_one`, `digit_mul_pow_mod`, `isCosetLeader_iff_not_dvd_odd`,
  `isCosetLeader_iff_not_dvd_even`, `card_coset_odd_lt`, `card_coset_even_lt`.
* **Source correspondence**: Section 3 base-$q$ expansion `V(a)`, lexicographic order,
  Lemma `lll` (`[YF2000, Thm 2.3]`), and Lemma `th1` (`[zheng2025, Thm 1]`).
* **Source notes**: None.
-/

@[expose] public section

namespace Papers.arxiv_2510_02020

open Finset

/-! ### Base-$q$ digits and lexicographic `qAdicVec` ordering -/

section BaseQDigits

/-- The `ℓ`-th base-`q` digit `(a / q ^ ℓ) % q` of `a : ℕ`. -/
def digit (q a ℓ : ℕ) : ℕ := (a / q ^ ℓ) % q

/-- Definitional unfolding lemma for `digit`. -/
theorem digit_def (q a ℓ : ℕ) : digit q a ℓ = (a / q ^ ℓ) % q := rfl

/-- The units base-`q` digit `digit q a 0` equals `a % q`. -/
@[simp] theorem digit_zero_eq (q a : ℕ) : digit q a 0 = a % q := by simp [digit]

/-- The length-`m` most-significant-first base-`q` digit vector `(a_{m-1}, ..., a_0)`. -/
def qAdicVec (q m a : ℕ) : List ℕ := (List.range m).reverse.map (digit q a)

/-- Every base-`q` digit is strictly less than `q` when `0 < q`. -/
theorem digit_lt {q : ℕ} (hq : 0 < q) (a ℓ : ℕ) : digit q a ℓ < q := Nat.mod_lt _ hq

/-- If `a < q ^ ℓ`, then `digit q a ℓ = 0`. -/
theorem digit_eq_zero_of_lt {q a ℓ : ℕ} (h : a < q ^ ℓ) : digit q a ℓ = 0 := by
  simp [digit, Nat.div_eq_of_lt h]

/-- Base-`q` expansion of `a % q ^ m` in terms of `digit q a ℓ`. -/
theorem sum_digit_mul_pow {q : ℕ} (hq : 2 ≤ q) (m a : ℕ) :
    ∑ ℓ ∈ Finset.range m, digit q a ℓ * q ^ ℓ = a % q ^ m := by
  have hq0 : 0 < q := by omega
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : a = q ^ (m + 1) * (a / q ^ (m + 1)) + (digit q a m * q ^ m + a % q ^ m) := by
      have hm1 := Nat.div_add_mod a (q ^ m); have hm2 := Nat.div_add_mod (a / q ^ m) q
      rw [digit, pow_succ, ← Nat.div_div_eq_div_mul]
      calc a = q ^ m * (q * (a / q ^ m / q) + a / q ^ m % q) + a % q ^ m := by rw [hm2, hm1]
        _ = q ^ m * q * (a / q ^ m / q) + (a / q ^ m % q * q ^ m + a % q ^ m) := by ring
    have hlt : digit q a m * q ^ m + a % q ^ m < q ^ (m + 1) := by
      have hdm : digit q a m + 1 ≤ q := digit_lt hq0 a m
      have := Nat.mul_le_mul_right (q ^ m) hdm; have := Nat.mod_lt a (pow_pos hq0 m)
      rw [pow_succ', add_one_mul] at *; omega
    conv_rhs => rw [h1]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, add_comm]

/-- For `a < q ^ m`, `∑ ℓ ∈ Finset.range m, digit q a ℓ * q ^ ℓ = a`. -/
theorem sum_digit_mul_pow_eq_self {q m a : ℕ} (hq : 2 ≤ q) (ha : a < q ^ m) :
    ∑ ℓ ∈ Finset.range m, digit q a ℓ * q ^ ℓ = a := by
  rw [sum_digit_mul_pow hq m a, Nat.mod_eq_of_lt ha]

/-- Digits of `c * q ^ k + a` when `a < q ^ k`. -/
theorem digit_add_mul_pow {q : ℕ} (hq : 0 < q) (c a k ℓ : ℕ) (ha : a < q ^ k) :
    digit q (c * q ^ k + a) ℓ = if ℓ < k then digit q a ℓ else digit q c (ℓ - k) := by
  split_ifs with hlk
  · have hpow : q ^ k = q ^ ℓ * (q * q ^ (k - ℓ - 1)) := by
      rw [← pow_succ', ← pow_add, show ℓ + (k - ℓ - 1 + 1) = k by omega]
    rw [digit, digit, hpow,
      show c * (q ^ ℓ * (q * q ^ (k - ℓ - 1))) + a = q ^ ℓ * (q * (c * q ^ (k - ℓ - 1))) + a by
        ring, Nat.mul_add_div (pow_pos hq ℓ), Nat.mul_add_mod]
  · have hpow : q ^ ℓ = q ^ k * q ^ (ℓ - k) := by rw [← pow_add, Nat.add_sub_of_le (not_lt.mp hlk)]
    rw [digit, digit, hpow, ← Nat.div_div_eq_div_mul, mul_comm c (q ^ k),
      Nat.mul_add_div (pow_pos hq k), Nat.div_eq_of_lt ha, add_zero]

/-- Digit slice over `Finset.Ico i j`. -/
theorem sum_digit_Ico {q : ℕ} (hq : 2 ≤ q) (i j a : ℕ) :
    ∑ ℓ ∈ Finset.Ico i j, digit q a ℓ * q ^ (ℓ - i) = (a / q ^ i) % q ^ (j - i) := by
  rw [Finset.sum_Ico_eq_sum_range, ← sum_digit_mul_pow hq]
  exact Finset.sum_congr rfl fun t _ ↦ by
    simp only [digit, Nat.div_div_eq_div_mul, pow_add, Nat.add_sub_cancel_left]

/-- Bound and digit recovery for a base-`q` digit sum `∑ ℓ ∈ range m, c ℓ * q ^ ℓ`. -/
theorem sum_digit_coeff_lt {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (c : ℕ → ℕ)
    (hc : ∀ ℓ ∈ Finset.range m, c ℓ < q) :
    ∑ ℓ ∈ Finset.range m, c ℓ * q ^ ℓ < q ^ m ∧
      ∀ j, digit q (∑ ℓ ∈ Finset.range m, c ℓ * q ^ ℓ) j = if j < m then c j else 0 := by
  induction m with
  | zero => simp [digit]
  | succ m ih =>
    obtain ⟨ih_lt, ih_dig⟩ := ih fun ℓ h ↦
      hc ℓ (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp h) (Nat.lt_succ_self m)))
    have hcm_top : c m + 1 ≤ q := hc m (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have hsum : ∑ ℓ ∈ Finset.range (m + 1), c ℓ * q ^ ℓ =
        c m * q ^ m + ∑ ℓ ∈ Finset.range m, c ℓ * q ^ ℓ := by
      rw [Finset.sum_range_succ, add_comm]
    refine ⟨by have := Nat.mul_le_mul_right (q ^ m) hcm_top
               rw [pow_succ', add_one_mul] at *; omega, fun j ↦ ?_⟩
    rw [hsum, digit_add_mul_pow (by omega) _ _ m j ih_lt]
    by_cases hjm : j < m
    · rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), ih_dig j,
        ite_eq_left_iff.mpr (by omega)]
    · rw [ite_eq_right_iff.mpr (by omega)]
      rcases eq_or_lt_of_le (not_lt.mp hjm) with rfl | hgt
      · simp [digit, Nat.mod_eq_of_lt (show c m < q from hcm_top)]
      · rw [ite_eq_right_iff.mpr (by omega)]
        exact digit_eq_zero_of_lt (lt_of_lt_of_le hcm_top (Nat.le_self_pow (by omega) q))

/-- `digit q (a % q ^ m) ℓ = digit q a ℓ` whenever `ℓ < m`. -/
theorem digit_mod_pow_of_lt {q m a ℓ : ℕ} (hq : 2 ≤ q) (hℓ : ℓ < m) :
    digit q (a % q ^ m) ℓ = digit q a ℓ := by
  rw [← sum_digit_mul_pow hq m a]
  simpa [hℓ] using (sum_digit_coeff_lt hq m (digit q a) (fun i _ ↦ digit_lt (by omega) a i)).2 ℓ

/-- `qAdicVec q m (a % q ^ m) = qAdicVec q m a`. -/
theorem qAdicVec_mod_pow {q m a : ℕ} (hq : 2 ≤ q) :
    qAdicVec q m (a % q ^ m) = qAdicVec q m a :=
  List.map_congr_left fun ℓ hℓ ↦
    digit_mod_pow_of_lt hq (by rwa [List.mem_reverse, List.mem_range] at hℓ)

/-- `qAdicVec q (m + 1) a = digit q a m :: qAdicVec q m a`. -/
theorem qAdicVec_succ (q m a : ℕ) :
    qAdicVec q (m + 1) a = digit q a m :: qAdicVec q m a := by simp [qAdicVec, List.range_succ]

/-- `a / M < b / M` with `0 < M` implies `a < b`. -/
theorem lt_of_div_lt_of_pos {M a b : ℕ} (hM : 0 < M) (h : a / M < b / M) : a < b := by
  have := Nat.div_add_mod a M; have := Nat.div_add_mod b M
  have := Nat.mod_lt a hM; have := Nat.mul_le_mul_left M h; rw [Nat.mul_succ] at this; omega

private lemma digit_top_eq_div {q m a : ℕ} (hq : 0 < q) (ha : a < q ^ (m + 1)) :
    digit q a m = a / q ^ m := by
  rw [digit, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (pow_pos hq m)).mpr (by rwa [← pow_succ']))]

private lemma lex_cons_iff_lt {α : Type*} [LinearOrder α] (x y : α) (u v : List α) :
    List.Lex (· < ·) (x :: u) (y :: v) ↔ x < y ∨ (x = y ∧ List.Lex (· < ·) u v) :=
  ⟨fun | .rel hxy => .inl hxy | .cons h => .inr ⟨rfl, h⟩,
   fun h ↦ h.elim List.Lex.rel fun ⟨e, huv⟩ ↦ e ▸ List.Lex.cons huv⟩

/-- Lexicographic order on `qAdicVec q m` agrees with `<` on `[0, q ^ m - 1]`. -/
theorem V_lt_iff {q m a b : ℕ} (hq : 2 ≤ q) (ha : a < q ^ m) (hb : b < q ^ m) :
    List.Lex (· < ·) (qAdicVec q m a) (qAdicVec q m b) ↔ a < b := by
  induction m generalizing a b with
  | zero => rw [show a = 0 by simpa using ha, show b = 0 by simpa using hb]; simp [qAdicVec]
  | succ m ih =>
    have hqm : 0 < q ^ m := pow_pos (by omega) m
    rw [qAdicVec_succ, qAdicVec_succ, lex_cons_iff_lt, ← qAdicVec_mod_pow hq (a := a),
      ← qAdicVec_mod_pow hq (a := b), ih (Nat.mod_lt a hqm) (Nat.mod_lt b hqm),
      digit_top_eq_div (by omega) ha, digit_top_eq_div (by omega) hb]
    have ha_d := Nat.div_add_mod a (q ^ m); have hb_d := Nat.div_add_mod b (q ^ m)
    rcases lt_trichotomy (a / q ^ m) (b / q ^ m) with h | h | h
    · exact ⟨fun _ ↦ lt_of_div_lt_of_pos hqm h, fun _ ↦ Or.inl h⟩
    · simp only [h, lt_self_iff_false, true_and, false_or]
      conv_rhs => rw [← ha_d, ← hb_d, h]
      omega
    · exact ⟨fun | .inl hlt => absurd hlt h.not_gt | .inr ⟨he, _⟩ => absurd he h.ne',
        fun hab ↦ absurd hab (not_lt.mpr (lt_of_div_lt_of_pos hqm h).le)⟩

/-- Equality on `qAdicVec q m` agrees with `=` on `[0, q ^ m - 1]`. -/
theorem V_eq_iff {q m a b : ℕ} (hq : 2 ≤ q) (ha : a < q ^ m) (hb : b < q ^ m) :
    qAdicVec q m a = qAdicVec q m b ↔ a = b := by
  induction m generalizing a b with
  | zero => rw [show a = 0 by simpa using ha, show b = 0 by simpa using hb]; simp [qAdicVec]
  | succ m ih =>
    have hqm : 0 < q ^ m := pow_pos (by omega) m
    rw [qAdicVec_succ, qAdicVec_succ, List.cons.injEq, ← qAdicVec_mod_pow hq (a := a),
      ← qAdicVec_mod_pow hq (a := b), ih (Nat.mod_lt a hqm) (Nat.mod_lt b hqm),
      digit_top_eq_div (by omega) ha, digit_top_eq_div (by omega) hb]
    have ha_d := Nat.div_add_mod a (q ^ m); have hb_d := Nat.div_add_mod b (q ^ m)
    exact ⟨fun ⟨hd, hr⟩ ↦ by rw [← ha_d, ← hb_d, hd, hr], fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- Lexicographic `≤` on `qAdicVec q m` agrees with `≤` on `[0, q ^ m - 1]`. -/
theorem V_le_iff {q m a b : ℕ} (hq : 2 ≤ q) (ha : a < q ^ m) (hb : b < q ^ m) :
    (qAdicVec q m a = qAdicVec q m b ∨ List.Lex (· < ·) (qAdicVec q m a) (qAdicVec q m b)) ↔
      a ≤ b := by
  rw [V_eq_iff hq ha hb, V_lt_iff hq ha hb]; omega

end BaseQDigits

/-! ### Cyclic shifts modulo `q ^ m - 1`, periodicity, Lemma `lll`, and Lemma `th1` -/

section CyclicShifts

/-- `0 < q ^ m - 1` whenever `1 ≤ m` and `2 ≤ q`. -/
theorem pow_sub_one_pos {m q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q) : 0 < q ^ m - 1 :=
  (pos_and_mul_eq_pow_sub_one hm Nat.one_pos (one_dvd _) hq (Nat.div_one _).symm).1

/-- `q` is coprime to `q ^ m - 1` when `1 ≤ m` and `2 ≤ q`. -/
theorem coprime_pow_sub_one {m q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q) : q.Coprime (q ^ m - 1) :=
  (orderOf_of_eq_pow_sub_one_div hm Nat.one_pos (one_dvd _) hq (Nat.div_one _).symm).1.symm

/-- `orderOf (q : ZMod (q ^ m - 1)) = m` when `1 ≤ m` and `2 ≤ q`. -/
theorem orderOf_pow_sub_one {m q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q) :
    orderOf (q : ZMod (q ^ m - 1)) = m :=
  (orderOf_of_eq_pow_sub_one_div hm Nat.one_pos (one_dvd _) hq (Nat.div_one _).symm).2

private lemma mod_sub_mod_eq {j i m : ℕ} (hm : 0 < m) (hj : j < m) :
    ((j + i) % m + m - i % m) % m = j := by
  have him : i % m < m := Nat.mod_lt i hm
  have h1 : (j + i) % m = (j + i % m) % m := by
    rw [show j + i = (j + i % m) + m * (i / m) by have := Nat.div_add_mod i m; omega,
      Nat.add_mul_mod_self_left]
  rw [h1]; by_cases hlt : j + i % m < m
  · rw [Nat.mod_eq_of_lt hlt, show j + i % m + m - i % m = j + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · rw [show j + i % m = (j + i % m - m) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : j + i % m - m < m),
      show j + i % m - m + m - i % m = j by omega, Nat.mod_eq_of_lt hj]

private lemma add_mod_sub_mod_eq {t i m : ℕ} (hm : 0 < m) (ht : t < m) :
    ((t + m - i % m) % m + i) % m = t := by
  have him : i % m < m := Nat.mod_lt i hm
  rw [show (t + m - i % m) % m + i = ((t + m - i % m) % m + i % m) + m * (i / m) by
      have := Nat.mod_add_div i m; omega, Nat.add_mul_mod_self_left, Nat.mod_add_mod,
    show t + m - i % m + i % m = t + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ht]

private lemma sum_rotate_eq {m q a i : ℕ} (hm : 0 < m) :
    ∑ ℓ ∈ Finset.range m, digit q a ℓ * q ^ ((ℓ + i) % m) =
      ∑ t ∈ Finset.range m, digit q a ((t + m - i % m) % m) * q ^ t :=
  Finset.sum_bij (fun ℓ _ ↦ (ℓ + i) % m) (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hm))
    (fun ℓ₁ h₁ ℓ₂ h₂ heq ↦ by
      have h1 := mod_sub_mod_eq hm (Finset.mem_range.mp h₁) (i := i)
      have h2 := mod_sub_mod_eq hm (Finset.mem_range.mp h₂) (i := i)
      rw [heq] at h1; exact h1.symm.trans h2)
    (fun t ht ↦ ⟨(t + m - i % m) % m, Finset.mem_range.mpr (Nat.mod_lt _ hm),
      add_mod_sub_mod_eq hm (Finset.mem_range.mp ht)⟩)
    (fun ℓ hℓ ↦ by rw [mod_sub_mod_eq hm (Finset.mem_range.mp hℓ)])

/-- Cyclic shift formula for `(a * q ^ i) % (q ^ m - 1)` when `a < q ^ m - 1`. -/
theorem mul_pow_mod_pow_sub_one {m q a i : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q) (ha : a < q ^ m - 1) :
    (a * q ^ i) % (q ^ m - 1) = ∑ ℓ ∈ Finset.range m, digit q a ℓ * q ^ ((ℓ + i) % m) := by
  have hq0 : 0 < q := by omega
  let n := q ^ m - 1; let S : ℕ := ∑ ℓ ∈ Finset.range m, digit q a ℓ * q ^ ((ℓ + i) % m)
  have hS_qm : S < q ^ m := by
    rw [show S = _ from sum_rotate_eq (by omega)]
    exact (sum_digit_coeff_lt hq m _ (fun _ _ ↦ digit_lt hq0 a _)).1
  have hZ : ((a * q ^ i : ℕ) : ZMod n) = (S : ZMod n) := by
    conv_lhs => rw [← sum_digit_mul_pow_eq_self hq (lt_of_lt_of_le ha (Nat.sub_le _ _))]
    push_cast [S]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [mul_assoc, ← pow_add]; conv_rhs => rw [← orderOf_pow_sub_one hm hq, pow_mod_orderOf]
  have hS_lt_n : S < n := by
    rcases lt_or_eq_of_le (Nat.le_pred_of_lt hS_qm) with h | h
    · exact h
    · exfalso
      have ha0 : a = 0 := Nat.eq_zero_of_dvd_of_lt
        (((coprime_pow_sub_one hm hq).symm.pow_right i).dvd_of_dvd_mul_right
          ((ZMod.natCast_eq_zero_iff _ _).mp (by rw [hZ, h, ZMod.natCast_self]))) ha
      have hS0 : S = 0 := by simp [S, ha0, digit]
      have := hq.trans (Nat.le_self_pow (by omega : m ≠ 0) q); dsimp [n] at h; omega
  have hval := congrArg ZMod.val hZ
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hS_lt_n] at hval

/-- Digit formula for the cyclic shift `(a * q ^ i) % (q ^ m - 1)`. -/
theorem digit_mul_pow_mod {m q a i j : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q) (ha : a < q ^ m - 1)
    (hj : j < m) :
    digit q ((a * q ^ i) % (q ^ m - 1)) j = digit q a ((j + m - i % m) % m) := by
  rw [mul_pow_mod_pow_sub_one hm hq ha, sum_rotate_eq (by omega)]
  simpa [hj] using (sum_digit_coeff_lt hq m (fun t ↦ digit q a ((t + m - i % m) % m))
    (fun _ _ ↦ digit_lt (by omega) a _)).2 j

/-- If `(a * q ^ d) % (q ^ m - 1) = a`, then `digit q a` is `d`-periodic modulo `m`. -/
theorem digit_add_mod_of_mul_pow_mod {m q a d j : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q)
    (ha : a < q ^ m - 1) (hfix : (a * q ^ d) % (q ^ m - 1) = a) (hj : j < m) :
    digit q a ((j + d) % m) = digit q a j := by
  calc digit q a ((j + d) % m)
      = digit q ((a * q ^ d) % (q ^ m - 1)) ((j + d) % m) := by rw [hfix]
    _ = digit q a (((j + d) % m + m - d % m) % m) := digit_mul_pow_mod hm hq ha (Nat.mod_lt _ hm)
    _ = digit q a j := by rw [mod_sub_mod_eq hm hj]

/-- Iterated `d`-periodicity of `digit q a` modulo `m`. -/
theorem digit_add_mul_mod_of_mul_pow_mod {m q a d k j : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q)
    (ha : a < q ^ m - 1) (hfix : (a * q ^ d) % (q ^ m - 1) = a) (hj : j < m) :
    digit q a ((j + k * d) % m) = digit q a j := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hj]
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc, ← Nat.mod_add_mod (j + k * d) m d,
      digit_add_mod_of_mul_pow_mod hm hq ha hfix (Nat.mod_lt _ hm), ih]

/-- Orbit period characterization of `#(ZMod.cyclotomicCoset n q (a : ZMod n))`. -/
theorem card_cyclotomicCoset_eq_order {n q a : ℕ} [NeZero n] (hcop : q.Coprime n) :
    let d := #(ZMod.cyclotomicCoset n q (a : ZMod n))
    0 < d ∧ (a : ZMod n) * (q : ZMod n) ^ d = (a : ZMod n) ∧
      ∀ t : ℕ, (a : ZMod n) * (q : ZMod n) ^ t = (a : ZMod n) ↔ d ∣ t := by
  classical
  have hu : IsUnit (q : ZMod n) := (ZMod.isUnit_iff_coprime q n).mpr hcop
  have hord : 0 < orderOf (q : ZMod n) := by
    rw [← ZMod.coe_unitOfCoprime q hcop, orderOf_units]
    exact (isOfFinOrder_of_finite (ZMod.unitOfCoprime q hcop)).orderOf_pos
  have hex : ∃ k : ℕ, 0 < k ∧ (a : ZMod n) * (q : ZMod n) ^ k = (a : ZMod n) :=
    ⟨orderOf (q : ZMod n), hord, by rw [pow_orderOf_eq_one, mul_one]⟩
  let k₀ := Nat.find hex; have hk₀ := Nat.find_spec hex
  have hk₀_mul : ∀ c : ℕ, (a : ZMod n) * (q : ZMod n) ^ (k₀ * c) = (a : ZMod n) := fun c ↦ by
    induction c with
    | zero => simp
    | succ c ih => rw [Nat.mul_succ, pow_add, ← mul_assoc, ih, hk₀.2]
  have hiff : ∀ t : ℕ, (a : ZMod n) * (q : ZMod n) ^ t = (a : ZMod n) ↔ k₀ ∣ t := fun t ↦
    ⟨fun ht ↦ by_contra fun hnd ↦ Nat.find_min hex (Nat.mod_lt t hk₀.1)
      ⟨Nat.pos_of_ne_zero fun h ↦ hnd (Nat.dvd_of_mod_eq_zero h), by
        conv_lhs at ht => rw [← Nat.div_add_mod t k₀]
        rwa [pow_add, ← mul_assoc, hk₀_mul] at ht⟩, fun ⟨c, hc⟩ ↦ hc ▸ hk₀_mul c⟩
  have hcos : ZMod.cyclotomicCoset n q (a : ZMod n) =
      (Finset.range k₀).image (fun k ↦ (a : ZMod n) * (q : ZMod n) ^ k) := by
    ext x; rw [ZMod.mem_cyclotomicCoset, Finset.mem_image]
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨t % k₀, Finset.mem_range.mpr (Nat.mod_lt t hk₀.1), ?_⟩,
      fun ⟨k, _, hk⟩ ↦ ⟨k, hk.symm⟩⟩
    conv_rhs at ht => rw [← Nat.div_add_mod t k₀]
    rw [pow_add, ← mul_assoc, hk₀_mul] at ht; exact ht.symm
  have hinj : Set.InjOn (fun k ↦ (a : ZMod n) * (q : ZMod n) ^ k) ↑(Finset.range k₀) := by
    have hlt_false : ∀ u v : ℕ, u < v → v < k₀ →
        (a : ZMod n) * (q : ZMod n) ^ u = (a : ZMod n) * (q : ZMod n) ^ v → False :=
      fun u v huv hv heq ↦ absurd ((hiff (v - u)).mp ((hu.pow u).mul_left_cancel (by
        calc (q : ZMod n) ^ u * ((a : ZMod n) * (q : ZMod n) ^ (v - u))
            = (a : ZMod n) * (q : ZMod n) ^ v := by
                rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le huv.le]
          _ = (q : ZMod n) ^ u * (a : ZMod n) := by rw [← heq, mul_comm])))
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    intro i hi j hj heq; simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hlt_false i j hij hj heq).elim
    · rfl
    · exact (hlt_false j i hji hi heq.symm).elim
  rw [hcos, Finset.card_image_of_injOn hinj, Finset.card_range]; exact ⟨hk₀.1, hk₀.2, hiff⟩

/-- Reducing the shift exponent modulo `m` preserves `(a * q ^ r) % (q ^ m - 1)`. -/
theorem mul_pow_mod_rem {m q a : ℕ} (hm : 0 < m) (hq : 2 ≤ q) (r : ℕ) :
    (a * q ^ r) % (q ^ m - 1) = (a * q ^ (r % m)) % (q ^ m - 1) := by
  let n := q ^ m - 1
  have hZ : ((a * q ^ r : ℕ) : ZMod n) = ((a * q ^ (r % m) : ℕ) : ZMod n) := by
    push_cast; conv_rhs => rw [← orderOf_pow_sub_one hm hq, pow_mod_orderOf]
  simpa only [ZMod.val_natCast] using congrArg ZMod.val hZ

/-- Congruence `(a * q ^ d) % n = a` in `ℕ` (`a < n`) as equality in `ZMod n`. -/
theorem zmod_mul_pow_eq_iff {n q a d : ℕ} (ha_lt : a < n) :
    (a * q ^ d) % n = a ↔ (a : ZMod n) * (q : ZMod n) ^ d = (a : ZMod n) :=
  ⟨fun h ↦ by simpa [ZMod.natCast_mod] using congrArg (Nat.cast (R := ZMod n)) h,
   fun h ↦ by simpa only [← Nat.cast_pow, ← Nat.cast_mul, ZMod.val_natCast,
     Nat.mod_eq_of_lt ha_lt] using congrArg ZMod.val h⟩

private lemma mul_pow_sub_decomp {m q a s : ℕ} (hq : 0 < q) (hs : s ≤ m) :
    a * q ^ (m - s) = (a / q ^ s) * (q ^ m - 1) + ((a % q ^ s) * q ^ (m - s) + a / q ^ s) := by
  have hzeq := congrArg (Nat.cast (R := ℤ)) (Nat.div_add_mod a (q ^ s))
  zify [Nat.one_le_pow m q hq]; push_cast at hzeq
  conv_lhs => rw [← hzeq, add_mul, mul_right_comm ((q : ℤ) ^ s), ← pow_add, Nat.add_sub_of_le hs]
  ring

/-- `q ^ k < q ^ m - 1` when `3 ≤ m`, `2 ≤ q`, and `k ≤ m - 1`. -/
theorem pow_lt_pow_sub_one {m k q : ℕ} (hm3 : 3 ≤ m) (hq : 2 ≤ q) (hk : k ≤ m - 1) :
    q ^ k < q ^ m - 1 := by
  have h1 := Nat.pow_le_pow_right (by omega : 0 < q) hk
  have h2 : 2 ≤ q ^ (m - 1) := hq.trans (Nat.le_self_pow (by omega) q)
  have h3 := Nat.mul_le_mul_right (q ^ (m - 1)) hq
  rw [← pow_succ', Nat.sub_add_cancel (by omega)] at h3; omega

private lemma mul_pow_mod_ge_of_hi_shift {m q a r : ℕ} (hq : 2 ≤ q) (hnd : ¬ q ∣ a)
    (hr_pos : 0 < r) (hr_lt : r < m) (hm_ge : m / 2 + 1 ≤ r) (ha_lt_q : a < q ^ (m / 2 + 1)) :
    a ≤ (a * q ^ r) % (q ^ m - 1) := by
  have hq0 : 0 < q := by omega
  set s := m - r; have hqs : 0 < q ^ s := pow_pos hq0 s
  have hmod_pos : 1 ≤ a % q ^ s := Nat.pos_of_ne_zero fun h0 ↦
    hnd (dvd_trans (dvd_pow_self q (by omega)) (Nat.dvd_of_mod_eq_zero h0))
  let R := (a % q ^ s) * q ^ r + a / q ^ s
  have hdiv : a / q ^ s < q ^ (m / 2 + 1 - s) := by
    rw [Nat.div_lt_iff_lt_mul hqs, ← pow_add]
    exact lt_of_lt_of_le ha_lt_q (Nat.pow_le_pow_right hq0 (by omega))
  have hR_lt : R < q ^ m - 1 := by
    have hpow_lt : q ^ (m / 2 + 1 - s) < q ^ r := Nat.pow_lt_pow_right hq (by omega)
    have hmul : q ^ s * q ^ r = q ^ m := by rw [← pow_add, show s + r = m by omega]
    have hmod_le := Nat.mul_le_mul_right (q ^ r)
      (by have := Nat.mod_lt a hqs; omega : a % q ^ s ≤ q ^ s - 1)
    rw [Nat.sub_mul, one_mul, hmul] at hmod_le
    have := Nat.pow_le_pow_right hq0 (show r ≤ m by omega)
    have := Nat.one_le_pow (m / 2 + 1 - s) q hq0; dsimp [R]; omega
  have ha_eq := mul_pow_sub_decomp (m := m) (a := a) hq0 (by omega : s ≤ m)
  rw [show m - s = r by omega] at ha_eq
  rw [ha_eq, mul_comm (a / q ^ s), Nat.mul_add_mod, Nat.mod_eq_of_lt hR_lt]
  have h1 := Nat.mul_le_mul_right (q ^ r) hmod_pos; rw [one_mul] at h1
  exact ha_lt_q.le.trans ((Nat.pow_le_pow_right hq0 hm_ge).trans (h1.trans (Nat.le_add_right _ _)))

/-- **Lemma `lll`** (odd case, `[YF2000, Thm 2.3]`): for odd `m ≥ 1`, `2 ≤ q`, `1 ≤ a`,
`a ≤ q ^ (m / 2 + 1)`, and `a < q ^ m - 1`, `a` is a coset leader modulo `q ^ m - 1` iff
`q ∤ a`. -/
theorem isCosetLeader_iff_not_dvd_odd {m q a : ℕ} (hm : Odd m) (hq : 2 ≤ q) (ha1 : 1 ≤ a)
    (ha : a ≤ q ^ (m / 2 + 1)) (ha_lt : a < q ^ m - 1) :
    IsCosetLeader (q ^ m - 1) q a ↔ ¬ q ∣ a := by
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos hm.pos hq).ne'⟩
  have hq0 : 0 < q := by omega
  refine ⟨fun hl hd ↦ not_isCosetLeader_of_dvd (by omega) (coprime_pow_sub_one hm.pos hq)
    ha1 hd hl, fun hnd ↦ isCosetLeader_iff_forall_le.mpr ⟨ha_lt, fun r ↦ ?_⟩⟩
  rw [mul_pow_mod_rem hm.pos hq r]; rcases hm with ⟨h, rfl⟩
  rw [show (2 * h + 1) / 2 = h by omega] at ha
  set r' := r % (2 * h + 1); have hr'_lt : r' < 2 * h + 1 := Nat.mod_lt r (by omega)
  rcases Nat.eq_zero_or_pos r' with hr0 | hrpos
  · rw [hr0, pow_zero, mul_one, Nat.mod_eq_of_lt ha_lt]
  have ha_lt_q : a < q ^ (h + 1) :=
    lt_of_le_of_ne ha fun heq ↦ hnd (heq ▸ dvd_pow_self q (by omega))
  rcases le_or_gt r' h with hrh | hrh
  · have hmul_lt : a * q ^ r' < q ^ (2 * h + 1) - 1 := by
      have hle := Nat.mul_le_mul (by omega : a ≤ q ^ (h + 1) - 1) (Nat.pow_le_pow_right hq0 hrh)
      rw [Nat.sub_mul, one_mul, ← pow_add, show h + 1 + h = 2 * h + 1 by omega] at hle
      have := hq.trans (Nat.le_self_pow (by omega : h ≠ 0) q)
      have := hq.trans (Nat.le_self_pow (by omega : 2 * h + 1 ≠ 0) q); omega
    rw [Nat.mod_eq_of_lt hmul_lt]; exact Nat.le_mul_of_pos_right a (pow_pos hq0 r')
  · exact mul_pow_mod_ge_of_hi_shift hq hnd hrpos hr'_lt (by omega)
      (by simpa [show (2 * h + 1) / 2 = h by omega] using ha_lt_q)

/-- **Lemma `lll`** (odd case for `m ≥ 3`), where `a < q ^ m - 1` holds automatically. -/
theorem isCosetLeader_iff_not_dvd_odd_of_three_le {m q a : ℕ} (hm : Odd m) (hm3 : 3 ≤ m)
    (hq : 2 ≤ q) (ha1 : 1 ≤ a) (ha : a ≤ q ^ (m / 2 + 1)) :
    IsCosetLeader (q ^ m - 1) q a ↔ ¬ q ∣ a :=
  isCosetLeader_iff_not_dvd_odd hm hq ha1 ha
    (lt_of_le_of_lt ha (pow_lt_pow_sub_one hm3 hq (by omega)))

/-- **Lemma `lll`** (even case, `[YF2000, Thm 2.3]`): for even `m ≥ 2`, `2 ≤ q`, `1 ≤ a`,
`a ≤ 2 * q ^ (m / 2)`, and `a < q ^ m - 1`, `a` is a coset leader modulo `q ^ m - 1` iff
`q ∤ a`. -/
theorem isCosetLeader_iff_not_dvd_even {m q a : ℕ} (hm : Even m) (hm0 : 0 < m) (hq : 2 ≤ q)
    (ha1 : 1 ≤ a) (ha : a ≤ 2 * q ^ (m / 2)) (ha_lt : a < q ^ m - 1) :
    IsCosetLeader (q ^ m - 1) q a ↔ ¬ q ∣ a := by
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos hm0 hq).ne'⟩
  have hq0 : 0 < q := by omega
  refine ⟨fun hl hd ↦ not_isCosetLeader_of_dvd (by omega) (coprime_pow_sub_one hm0 hq)
    ha1 hd hl, fun hnd ↦ isCosetLeader_iff_forall_le.mpr ⟨ha_lt, fun r ↦ ?_⟩⟩
  rw [mul_pow_mod_rem hm0 hq r]; rcases hm with ⟨h, rfl⟩
  rw [show (h + h) / 2 = h by omega] at ha
  set r' := r % (h + h); have hr'_lt : r' < h + h := Nat.mod_lt r (by omega)
  have ha_lt_2q : a ≤ 2 * q ^ h - 1 := by
    rcases eq_or_lt_of_le ha with rfl | hlt
    · exact absurd (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) 2) hnd
    · omega
  have ha_lt_q1 : a < q ^ (h + 1) := by
    have := Nat.mul_le_mul_right (q ^ h) hq; rw [← pow_succ'] at this; omega
  rcases Nat.eq_zero_or_pos r' with hr0 | hrpos
  · rw [hr0, pow_zero, mul_one, Nat.mod_eq_of_lt ha_lt]
  rcases lt_trichotomy r' h with hrh | hreh | hrh
  · have hmul_lt : a * q ^ r' < q ^ (h + h) - 1 := by
      have hle := Nat.mul_le_mul ha_lt_2q (Nat.pow_le_pow_right hq0 (by omega : r' ≤ h - 1))
      rw [Nat.sub_mul, one_mul, mul_assoc, ← pow_add, show h + (h - 1) = 2 * h - 1 by omega] at hle
      have h2 := Nat.mul_le_mul_right (q ^ (2 * h - 1)) hq
      rw [← pow_succ', show 2 * h - 1 + 1 = h + h by omega] at h2
      have := hq.trans (Nat.le_self_pow (by omega : h - 1 ≠ 0) q); omega
    rw [Nat.mod_eq_of_lt hmul_lt]; exact Nat.le_mul_of_pos_right a (pow_pos hq0 r')
  · rw [hreh]
    by_cases haq : a < q ^ h
    · have hmul_lt : a * q ^ h < q ^ (h + h) - 1 := by
        have hle := Nat.mul_le_mul_right (q ^ h) (by omega : a ≤ q ^ h - 1)
        rw [Nat.sub_mul, one_mul, ← pow_add] at hle
        have := hq.trans (Nat.le_self_pow (by omega : h ≠ 0) q)
        have := hq.trans (Nat.le_self_pow (by omega : h + h ≠ 0) q); omega
      rw [Nat.mod_eq_of_lt hmul_lt]; exact Nat.le_mul_of_pos_right a (pow_pos hq0 h)
    · set c := a - q ^ h
      have hc1 : 1 ≤ c := by
        rcases eq_or_lt_of_le (not_lt.mp haq) with heq | hlt
        · exact absurd (heq ▸ dvd_pow_self q (by omega)) hnd
        · omega
      have hqh3 : 3 ≤ q ^ h := by
        by_contra hlt3
        have hqh2 : q ^ h = 2 := by have := hq.trans (Nat.le_self_pow (by omega : h ≠ 0) q); omega
        have : q ^ (h + h) = 4 := by rw [pow_add, hqh2]; norm_num
        omega
      let R := c * q ^ h + 1
      have hR_lt : R < q ^ (h + h) - 1 := by
        have h1 := Nat.mul_le_mul_right (q ^ h) (by omega : c + 1 ≤ q ^ h)
        rw [add_one_mul, ← pow_add] at h1
        have := Nat.pow_le_pow_right hq0 (show h ≤ h + h by omega); dsimp [R]; omega
      have ha_eq : a * q ^ h = 1 * (q ^ (h + h) - 1) + R := by
        zify [Nat.one_le_pow (h + h) q hq0]
        rw [show (a : ℤ) = (q : ℤ) ^ h + c by exact_mod_cast show a = q ^ h + c by omega]
        dsimp [R]; rw [pow_add]; ring
      rw [ha_eq, one_mul, Nat.add_mod_left, Nat.mod_eq_of_lt hR_lt]
      zify; rw [show (a : ℤ) = (q : ℤ) ^ h + c by exact_mod_cast show a = q ^ h + c by omega] at *
      dsimp [R]; nlinarith
  · exact mul_pow_mod_ge_of_hi_shift hq hnd hrpos hr'_lt (by omega)
      (by simpa [show (h + h) / 2 = h by omega] using ha_lt_q1)

/-- **Lemma `lll`** (even case for `m ≥ 4`), where `a < q ^ m - 1` holds automatically. -/
theorem isCosetLeader_iff_not_dvd_even_of_four_le {m q a : ℕ} (hm : Even m) (hm4 : 4 ≤ m)
    (hq : 2 ≤ q) (ha1 : 1 ≤ a) (ha : a ≤ 2 * q ^ (m / 2)) :
    IsCosetLeader (q ^ m - 1) q a ↔ ¬ q ∣ a :=
  isCosetLeader_iff_not_dvd_even hm (by omega) hq ha1 ha (lt_of_le_of_lt (ha.trans (by
    rw [pow_succ']; exact Nat.mul_le_mul_right _ hq)) (pow_lt_pow_sub_one (by omega) hq (by omega)))

private lemma eq_zero_of_mul_pow_mod_of_lt {m q a d : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q)
    (ha1 : 1 ≤ a) (ha_lt : a < q ^ m - 1) (hd_pos : 0 < d) (hdm : d ∣ m) (h3 : 3 * d ≤ m)
    (hbound : a < q ^ (m - d)) (hfix : (a * q ^ d) % (q ^ m - 1) = a) : False := by
  have hq0 : 0 < q := by omega
  rcases hdm with ⟨k, hk⟩; have hk3 : 3 ≤ k := by nlinarith
  have hall0 : ∀ j < m, digit q a j = 0 := fun j hj ↦ by
    have hdiv_lt : j / d < k :=
      (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [mul_comm, ← hk]; exact hj)
    have ht : (j + (k - 1 - j / d) * d) % m = m - d + j % d := by
      have heq : j + (k - 1 - j / d) * d = (k - 1) * d + j % d := by
        zify [show j / d ≤ k - 1 by omega, show 1 ≤ k by omega]
        have := congrArg (Nat.cast (R := ℤ)) (Nat.div_add_mod j d); push_cast at this; linarith
      have hlt : (k - 1) * d + j % d < m := by
        rw [Nat.sub_mul, one_mul, Nat.mul_comm k d, ← hk]; have := Nat.mod_lt j hd_pos; omega
      rw [heq, Nat.mod_eq_of_lt hlt, Nat.sub_mul, one_mul, Nat.mul_comm k d, ← hk]
    rw [← digit_add_mul_mod_of_mul_pow_mod hm hq ha_lt hfix hj (k := k - 1 - j / d), ht]
    exact digit_eq_zero_of_lt
      (lt_of_lt_of_le hbound (Nat.pow_le_pow_right hq0 (Nat.le_add_right _ _)))
  have ha0 : a = 0 := by
    rw [← sum_digit_mul_pow_eq_self hq (lt_of_lt_of_le ha_lt (Nat.sub_le _ _))]
    exact Finset.sum_eq_zero fun j hj ↦ by rw [hall0 j (Finset.mem_range.mp hj), zero_mul]
  omega

/-- **Lemma `th1`** (odd case, `[zheng2025, Thm 1]`): for odd `m ≥ 1`, `2 ≤ q`, and
`1 ≤ a < q ^ (m - m / 3)`, `#(ZMod.cyclotomicCoset (q ^ m - 1) q a) = m`. -/
theorem card_coset_odd_lt {m q a : ℕ} (hm : Odd m) (hq : 2 ≤ q) (ha1 : 1 ≤ a)
    (ha : a < q ^ (m - m / 3)) :
    #(ZMod.cyclotomicCoset (q ^ m - 1) q (a : ZMod (q ^ m - 1))) = m := by
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos hm.pos hq).ne'⟩
  have hcop := coprime_pow_sub_one hm.pos hq
  set d := #(ZMod.cyclotomicCoset (q ^ m - 1) q (a : ZMod (q ^ m - 1)))
  have hdm : d ∣ m := orderOf_pow_sub_one hm.pos hq ▸ ZMod.card_cyclotomicCoset_dvd_orderOf hcop _
  obtain ⟨hd_pos, hfixZ, _⟩ := card_cyclotomicCoset_eq_order (n := q ^ m - 1) hcop (a := a)
  rcases hdm with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦ by have := hm.pos; simp_all
  rcases eq_or_lt_of_le hk_pos with rfl | hk2
  · simpa using hk.symm
  · have hk_odd : Odd k := by_contra fun he ↦
      (Nat.not_odd_iff_even.mpr (hk ▸ (Nat.not_odd_iff_even.mp he).mul_left d)) hm
    have hk3 : 3 ≤ k := by rcases hk_odd with ⟨t, ht⟩; omega
    have hm3 : 3 ≤ m := by nlinarith
    have hd3 : 3 * d ≤ m := by nlinarith
    have hha_lt : a < q ^ m - 1 := lt_of_lt_of_le ha ((Nat.pow_le_pow_right (by omega)
      (by omega : m - m / 3 ≤ m - 1)).trans (pow_lt_pow_sub_one hm3 hq le_rfl).le)
    exact False.elim (eq_zero_of_mul_pow_mod_of_lt hm.pos hq ha1 hha_lt hd_pos ⟨k, hk⟩
      hd3 (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
      ((zmod_mul_pow_eq_iff hha_lt).mpr hfixZ))

/-- **Lemma `th1`** (even case, `[zheng2025, Thm 1]`): for even `m ≥ 2`, `2 ≤ q`, `1 ≤ a`,
`a < q ^ (m - m / 3)`, and `a < q ^ m - 1`, the coset cardinality is `m / 2` if
`(a * q ^ (m / 2)) % (q ^ m - 1) = a`, and `m` otherwise. -/
theorem card_coset_even_lt {m q a : ℕ} (hm : Even m) (hm0 : 0 < m) (hq : 2 ≤ q) (ha1 : 1 ≤ a)
    (ha : a < q ^ (m - m / 3)) (ha_lt : a < q ^ m - 1) :
    #(ZMod.cyclotomicCoset (q ^ m - 1) q (a : ZMod (q ^ m - 1))) =
      if (a * q ^ (m / 2)) % (q ^ m - 1) = a then m / 2 else m := by
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos hm0 hq).ne'⟩
  have hcop := coprime_pow_sub_one hm0 hq
  set d := #(ZMod.cyclotomicCoset (q ^ m - 1) q (a : ZMod (q ^ m - 1)))
  have hdm : d ∣ m := orderOf_pow_sub_one hm0 hq ▸ ZMod.card_cyclotomicCoset_dvd_orderOf hcop _
  obtain ⟨hd_pos, hfixZ, hiffZ⟩ := card_cyclotomicCoset_eq_order (n := q ^ m - 1) hcop (a := a)
  have hhalf_iff : (a * q ^ (m / 2)) % (q ^ m - 1) = a ↔ d ∣ m / 2 :=
    (zmod_mul_pow_eq_iff ha_lt).trans (hiffZ (m / 2))
  rcases hm with ⟨h, rfl⟩; have hhpos : 0 < h := by omega
  rcases hdm with ⟨k, hk⟩; have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by simp_all
  rcases eq_or_lt_of_le hk_pos with rfl | hk2
  · have hdm_eq : d = h + h := by simpa using hk.symm
    rw [hdm_eq, ite_eq_right_iff.mpr fun hcond ↦ by
      have hle := Nat.le_of_dvd (by omega) (hdm_eq ▸ hhalf_iff.mp hcond); omega]
  · rcases eq_or_lt_of_le (show 2 ≤ k from hk2) with rfl | hk3
    · have hm_even : (h + h) / 2 = d := by omega
      rw [hm_even, ite_eq_left_iff.mpr fun hc ↦
        absurd (hm_even ▸ hhalf_iff.mpr (hm_even.symm ▸ dvd_rfl)) hc]
    · have hd3 : 3 * d ≤ h + h := by nlinarith
      exact False.elim (eq_zero_of_mul_pow_mod_of_lt hm0 hq ha1 ha_lt hd_pos ⟨k, hk⟩
        hd3 (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
        ((zmod_mul_pow_eq_iff ha_lt).mpr hfixZ))

/-- **Lemma `th1`** (even case for `m ≥ 4`), where `a < q ^ m - 1` holds automatically. -/
theorem card_coset_even_lt_of_four_le {m q a : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (ha1 : 1 ≤ a) (ha : a < q ^ (m - m / 3)) :
    #(ZMod.cyclotomicCoset (q ^ m - 1) q (a : ZMod (q ^ m - 1))) =
      if (a * q ^ (m / 2)) % (q ^ m - 1) = a then m / 2 else m :=
  card_coset_even_lt hm (by omega) hq ha1 ha
    (lt_of_lt_of_le ha (pow_lt_pow_sub_one (by omega) hq (by omega)).le)

end CyclicShifts

end Papers.arxiv_2510_02020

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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic

/-!
# Auxiliary Floor-Sum Lemmas (Section 4)

Formalizes the auxiliary counting and floor-sum identities used in the dimension and Bose distance
analysis of BCH codes of length $(q^m - 1)/\lambda$ over $\mathbb{F}_q$ (`arXiv:2510.02020v2`,
Section 4 and Appendices A–H), under standard Lean axioms.

## Main declarations
- `ceilDiv`, `ceilDiv_eq_ceil`: integer ceiling division $\lceil x / q \rceil$ for $q > 0$.
- `mulPowFloor`, `mulPowFloor_eq_floor`: integer floor $\lfloor t q^j \rfloor$, $j \in \mathbb{Z}$.
- `le1`: cardinality of $\{\alpha \in [1, x] : q \nmid \alpha,\ \lambda \mid \alpha + y\}$.
- `lll8`, `lll8_of_pred_le`, `lll8_ceil`, `lll8_nat`: cardinality of
  $\{\alpha \in [x, y] : \lambda \mid 2\alpha,\ q \nmid \alpha\}$.
- `le0`, `le0_int`, `le0_int_div`: difference of consecutive floor sums over $[1, q - 1]$.
- `adl`, `adl_nat`: double sum over $t \in [q, aq]$ with $q \nmid t$.
- `ll9`, `ll9_int`, `ll9_nat`: parity-dependent floor-difference sum for even $x$.
- `lema12`, `lema12_nat`: floor-difference sum over $[q^k, a q^k - 1]$ with $q \nmid t$.
- `lead2`, `lead2_nat`: sum of $N(t + 1) = t - \lfloor t / q \rfloor$ over $[q^k, a q^k - 1]$.
- `le5_eq1`, `le5_eq1_nat`, `le5_eq15`, `le5_eq15_nat`: floor-difference sums with $q^{2i-1}$,
  $q^{2i-2}$, and $q^{2i}$ shifts.

## Source correspondence (`arXiv:2510.02020v2`)
- `le1` ↔ Lemma `le1` (Appendix A).
- `lll8` ↔ Lemma `lll8` (Appendix B).
- `le0` ↔ Lemma `le0` (Appendix C).
- `adl` ↔ Lemma `adl` (Appendix D).
- `ll9` ↔ Lemma `ll9` (Appendix E).
- `lema12` ↔ Lemma `lema12` (Appendix F, proved without needing $a \le q$).
- `lead2` ↔ Lemma `lead2` (Appendix G).
- `le5_eq1`, `le5_eq15` ↔ Lemma `le5`, Equations `1` and `1.5` (Appendix H).

## Source notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2510_02020

/-- Integer ceiling division $\lceil x / q \rceil = \lfloor (x + q - 1) / q \rfloor$ for $q > 0$. -/
def ceilDiv (x q : ℤ) : ℤ := (x + q - 1) / q

/-- `ceilDiv x q` equals `-((-x) / q)` for `0 < q`. -/
theorem ceilDiv_eq_neg_neg_ediv {x q : ℤ} (hq : 0 < q) : ceilDiv x q = -((-x) / q) := by
  have hm := Int.emod_add_mul_ediv (-x) q
  have hr0 := Int.emod_nonneg (-x) hq.ne'; have hrlt := Int.emod_lt_of_pos (-x) hq
  rw [ceilDiv, show x + q - 1 = (q - 1 - (-x) % q) + q * (-((-x) / q)) by linarith,
    Int.add_mul_ediv_left _ _ hq.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

/-- `ceilDiv x q` agrees with rational ceiling `⌈(x : ℚ) / (q : ℚ)⌉` when `0 < q`. -/
theorem ceilDiv_eq_ceil {x q : ℤ} (hq : 0 < q) : ceilDiv x q = ⌈(x : ℚ) / (q : ℚ)⌉ := by
  rw [ceilDiv_eq_neg_neg_ediv hq]; lift q to ℕ using hq.le
  simpa [Int.cast_natCast] using (Rat.ceil_intCast_div_natCast x q).symm

/-- `ceilDiv x q - 1` equals `(x - 1) / q` for `0 < q`. -/
theorem ceilDiv_sub_one_eq {x q : ℤ} (hq : 0 < q) : ceilDiv x q - 1 = (x - 1) / q := by
  rw [ceilDiv, show x + q - 1 = (x - 1) + q * 1 by ring, Int.add_mul_ediv_left _ _ hq.ne']; ring

/-- Universal characterization of `ceilDiv x q ≤ c` for `0 < q`. -/
theorem ceilDiv_le_iff {x q c : ℤ} (hq : 0 < q) : ceilDiv x q ≤ c ↔ x ≤ c * q := by
  rw [ceilDiv_eq_ceil hq, Int.ceil_le, div_le_iff₀ (by exact_mod_cast hq)]; exact_mod_cast Iff.rfl

/-- Lower bound `ceilDiv x q - 1 ≤ y / q` whenever `x - 1 ≤ y` and `0 < q`. -/
theorem ceilDiv_sub_one_le_ediv {x y q : ℤ} (hq : 0 < q) (hxy : x - 1 ≤ y) :
    ceilDiv x q - 1 ≤ y / q := by
  rw [ceilDiv_sub_one_eq hq]; exact Int.ediv_le_ediv hq hxy

/-- Exact integer floor $\lfloor t \cdot q^j \rfloor$ for `q t : ℕ` and `j : ℤ`. -/
def mulPowFloor (q t : ℕ) (j : ℤ) : ℕ :=
  if 0 ≤ j then t * q ^ j.toNat else t / q ^ (-j).toNat

@[simp]
theorem mulPowFloor_of_nonneg (q t : ℕ) {j : ℤ} (hj : 0 ≤ j) :
    mulPowFloor q t j = t * q ^ j.toNat := by simp [mulPowFloor, hj]

@[simp]
theorem mulPowFloor_of_neg (q t : ℕ) {j : ℤ} (hj : j < 0) :
    mulPowFloor q t j = t / q ^ (-j).toNat := by simp [mulPowFloor, not_le.mpr hj]

/-- `mulPowFloor q t j` agrees with `⌊(t : ℚ) * (q : ℚ) ^ j⌋` when `0 < q`. -/
theorem mulPowFloor_eq_floor {q : ℕ} (hq : 0 < q) (t : ℕ) (j : ℤ) :
    (mulPowFloor q t j : ℤ) = ⌊(t : ℚ) * (q : ℚ) ^ j⌋ := by
  by_cases hj : 0 ≤ j
  · rw [mulPowFloor_of_nonneg q t hj]; lift j to ℕ using hj
    simpa [Int.toNat_natCast, zpow_natCast] using (Int.floor_natCast (R := ℚ) (t * q ^ j)).symm
  · rw [mulPowFloor_of_neg q t (not_le.mp hj)]; set m : ℕ := (-j).toNat
    have hm : j = -(m : ℤ) := by dsimp [m]; omega
    have hqm : 0 < q ^ m := pow_pos hq m
    have hqmQ : (0 : ℚ) < (q ^ m : ℚ) := by exact_mod_cast hqm
    rw [hm, zpow_neg, zpow_natCast, ← div_eq_mul_inv]; symm
    rw [Int.floor_eq_iff, le_div_iff₀ hqmQ, div_lt_iff₀ hqmQ]
    refine ⟨by exact_mod_cast Nat.div_mul_le_self t (q ^ m), ?_⟩
    norm_cast; rw [add_mul, one_mul, ← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul hqm).mp (Nat.lt_succ_self _)

/-- Shifting the exponent down by one divides `mulPowFloor` by `q`. -/
theorem mulPowFloor_pred_eq_div {q : ℕ} (hq : 0 < q) (t : ℕ) (j : ℤ) :
    mulPowFloor q t (j - 1) = mulPowFloor q t j / q := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · rw [mulPowFloor_of_neg q t (by omega), mulPowFloor_of_neg q t hj, Nat.div_div_eq_div_mul,
      show (-(j - 1)).toNat = (-j).toNat + 1 by omega, pow_succ]
  · simp
  · rw [mulPowFloor_of_nonneg q t (by omega), mulPowFloor_of_nonneg q t hj.le,
      show j.toNat = (j - 1).toNat + 1 by omega, pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hq]

/-- Monotonicity of `mulPowFloor` under exponent increment. -/
theorem mulPowFloor_le_succ {q : ℕ} (hq : 0 < q) (t : ℕ) (j : ℤ) :
    mulPowFloor q t j ≤ mulPowFloor q t (j + 1) := by
  have h := mulPowFloor_pred_eq_div hq t (j + 1); rw [add_sub_cancel_right] at h
  exact h ▸ Nat.div_le_self _ q

/-! ### Private Algebraic and Interval Summation Helpers -/

private lemma div_add_lt {a b M : ℕ} (hb : b < M) : (a * M + b) / M = a := by
  rw [mul_comm a M, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, add_zero]

private lemma mul_sub_self_nat (a k : ℕ) : a * k - k = (a - 1) * k := by
  cases a <;> simp [Nat.succ_mul]

private lemma add_mul_div_of_dvd {a b c lam : ℕ} (hlam : 0 < lam) (hb : lam ∣ b) :
    (a * b + c) / lam = a * (b / lam) + c / lam := by
  rcases hb with ⟨k, rfl⟩
  rw [Nat.mul_div_cancel_left _ hlam, add_comm,
    show a * (lam * k) = lam * (a * k) by ring, Nat.add_mul_div_left _ _ hlam]; ring

private lemma two_mul_sum_Ico (A B : ℕ) (hAB : A ≤ B) :
    2 * (∑ i ∈ Finset.Ico A B, i) + (B - A) = (B - A) * (A + B) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, mul_add, show k + 1 - A = (k - A) + 1 by omega]
    have h2 : k - A + A = k := Nat.sub_add_cancel hk; nlinarith

private lemma two_mul_sum_Ico_one (a : ℕ) : 2 * (∑ i ∈ Finset.Ico 1 a, i) = a * (a - 1) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha; · simp
  · have := two_mul_sum_Ico 1 a ha; nlinarith

private lemma two_mul_sum_Ico_pow (q a m : ℕ) (ha : 1 ≤ a) :
    2 * (∑ i ∈ Finset.Ico (q ^ m) (a * q ^ m), i) + (a - 1) * q ^ m =
      (a ^ 2 - 1) * q ^ (2 * m) := by
  have h := two_mul_sum_Ico (q ^ m) (a * q ^ m) (Nat.le_mul_of_pos_left _ ha)
  have ha1 : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha
  rw [mul_sub_self_nat] at h; zify [ha, ha1] at h ⊢
  rw [show (q : ℤ) ^ (2 * m) = (q : ℤ) ^ m * (q : ℤ) ^ m by rw [two_mul, pow_add]]
  linarith

private lemma sum_Ico_mul {α : Type*} [AddCommMonoid α] {A B M : ℕ} (hM : 0 < M) (f : ℕ → α) :
    ∑ t ∈ Finset.Ico (A * M) (B * M), f t =
      ∑ i ∈ Finset.Ico A B, ∑ j ∈ Finset.range M, f (i * M + j) := by
  rw [← Finset.sum_product']; symm
  refine Finset.sum_bij (fun p _ => p.1 * M + p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp; simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hp ⊢
    exact ⟨le_trans (Nat.mul_le_mul_right M hp.1.1) (Nat.le_add_right _ _),
      lt_of_lt_of_le (by linarith [hp.2]) (Nat.mul_le_mul_right M hp.1.2)⟩
  · intro p₁ hp₁ p₂ hp₂ heq; simp only [Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    have hd := congrArg (· / M) heq; rw [div_add_lt hp₁.2, div_add_lt hp₂.2] at hd
    have hm := congrArg (· % M) heq
    simp only [mul_comm _ M, Nat.mul_add_mod, Nat.mod_eq_of_lt hp₁.2,
      Nat.mod_eq_of_lt hp₂.2] at hm; exact Prod.ext hd hm
  · intro t ht; simp only [Finset.mem_Ico] at ht
    refine ⟨(t / M, t % M), Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr
      ⟨(Nat.le_div_iff_mul_le hM).mpr ht.1, (Nat.div_lt_iff_lt_mul hM).mpr ht.2⟩,
      Finset.mem_range.mpr (Nat.mod_lt t hM)⟩, by rw [mul_comm (t / M) M, Nat.div_add_mod]⟩

private lemma sum_Ico_filter_not_dvd {A B q : ℕ} (hq : 0 < q) (f : ℕ → ℕ) :
    ∑ t ∈ (Finset.Ico (A * q) (B * q)).filter (fun t => ¬ q ∣ t), f t =
      ∑ i ∈ Finset.Ico A B, ∑ j ∈ Finset.Ico 1 q, f (i * q + j) := by
  rw [Finset.sum_filter, sum_Ico_mul hq]; refine Finset.sum_congr rfl fun i _ => ?_
  have h1q : (Finset.range q).filter (fun j => ¬ q ∣ (i * q + j)) = Finset.Ico 1 q := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact ⟨fun ⟨hj, hnd⟩ => ⟨Nat.pos_of_ne_zero fun h => by subst h; simp at hnd, hj⟩,
      fun ⟨hj1, hjq⟩ => ⟨hjq, fun hdvd => by
        have := Nat.le_of_dvd hj1 ((Nat.dvd_add_right (dvd_mul_left q i)).mp hdvd); omega⟩⟩
  rw [← Finset.sum_filter, h1q]

private lemma filter_not_dvd_Ico_eq_Icc (q a : ℕ) :
    (Finset.Ico q (a * q)).filter (fun t => ¬ q ∣ t) =
      (Finset.Icc q (a * q)).filter (fun t => ¬ q ∣ t) := by
  ext t; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  exact ⟨fun ⟨⟨h1, h2⟩, h⟩ => ⟨⟨h1, h2.le⟩, h⟩,
    fun ⟨⟨h1, h2⟩, h⟩ => ⟨⟨h1, lt_of_le_of_ne h2 fun e => h (e ▸ dvd_mul_left q a)⟩, h⟩⟩

private lemma int_sum_range_ediv (lam : ℕ) (hlam : 0 < lam) (z : ℤ) :
    ∑ j ∈ Finset.range lam, (z + (j : ℤ)) / (lam : ℤ) = z := by
  have hlamZ : (0 : ℤ) < lam := by exact_mod_cast hlam
  have hm := Int.emod_add_mul_ediv z lam; have hr0 := Int.emod_nonneg z hlamZ.ne'
  set r : ℕ := (z % (lam : ℤ)).toNat
  have hr_eq : (r : ℤ) = z % (lam : ℤ) := Int.toNat_of_nonneg hr0
  have hr_lt : r < lam := by exact_mod_cast hr_eq ▸ Int.emod_lt_of_pos z hlamZ
  have hpart := Finset.sum_range_add (fun j => (z + (j : ℤ)) / (lam : ℤ)) (lam - r) r
  rw [show lam - r + r = lam by omega] at hpart
  have h1 : ∀ j ∈ Finset.range (lam - r), (z + (j : ℤ)) / (lam : ℤ) = z / (lam : ℤ) :=
    fun j hj => by
      have := Finset.mem_range.mp hj
      rw [show z + (j : ℤ) = ((r + j : ℕ) : ℤ) + (lam : ℤ) * (z / (lam : ℤ)) by
          push_cast; linarith, Int.add_mul_ediv_left _ _ hlamZ.ne',
        Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast show r + j < lam by omega), zero_add]
  have h2 : ∀ j ∈ Finset.range r, (z + ((lam - r + j : ℕ) : ℤ)) / (lam : ℤ) =
      z / (lam : ℤ) + 1 := fun j hj => by
    have := Finset.mem_range.mp hj; have hle := hr_lt.le
    rw [show z + ((lam - r + j : ℕ) : ℤ) = (j : ℤ) + (lam : ℤ) * (z / (lam : ℤ) + 1) by
        push_cast [hle]; linarith, Int.add_mul_ediv_left _ _ hlamZ.ne',
      Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast show j < lam by omega), zero_add]
  rw [hpart, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
    Finset.card_range, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
  have hle := hr_lt.le; push_cast [hle]; linarith

private lemma sum_range_even_odd (m : ℕ) (g : ℕ → ℤ) :
    ∑ r ∈ Finset.range (2 * m + 1), g r =
      ∑ j ∈ Finset.range (m + 1), g (2 * j) + ∑ j ∈ Finset.range m, g (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
    conv_rhs =>
      rw [Finset.sum_range_succ (fun j => g (2 * j)) (m + 1),
        Finset.sum_range_succ (fun j => g (2 * j + 1)) m]
    ring

private lemma int_sum_range_double_ediv (lam : ℕ) (hlam : 0 < lam) (x : ℤ) (hx : Even x) :
    ∑ j ∈ Finset.range lam, (2 * (j : ℤ) + x) / (lam : ℤ) =
      x + if Odd lam then ((lam : ℤ) - 1) / 2 else (lam : ℤ) / 2 := by
  rcases Nat.even_or_odd lam with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp only [Nat.not_odd_iff_even.mpr ⟨m, rfl⟩, ↓reduceIte]
    rcases hx with ⟨k, rfl⟩; have hm : 0 < m := by omega
    have hside : ∀ b : ℕ,
        (2 * (b : ℤ) + (k + k)) / ((m + m : ℕ) : ℤ) = (k + (b : ℤ)) / (m : ℤ) := fun b => by
      rw [show 2 * (b : ℤ) + (k + k) = 2 * (k + (b : ℤ)) by ring,
        show ((m + m : ℕ) : ℤ) = 2 * (m : ℤ) by push_cast; ring,
        Int.mul_ediv_mul_of_pos _ _ (by omega)]
    rw [Finset.sum_range_add]
    have hl : ∑ j ∈ Finset.range m, (2 * (j : ℤ) + (k + k)) / ((m + m : ℕ) : ℤ) = k := by
      simp_rw [hside]; exact int_sum_range_ediv m hm k
    have hr : ∑ j ∈ Finset.range m,
        (2 * ((m + j : ℕ) : ℤ) + (k + k)) / ((m + m : ℕ) : ℤ) = k + (m : ℤ) := by
      simp_rw [hside, Nat.cast_add, ← add_assoc]; exact int_sum_range_ediv m hm (k + (m : ℤ))
    rw [hl, hr, show ((m + m : ℕ) : ℤ) = 2 * (m : ℤ) by push_cast; ring,
      Int.mul_ediv_cancel_left _ (by omega)]; ring
  · simp only [show Odd (2 * m + 1) from ⟨m, rfl⟩, ↓reduceIte]
    rw [show 2 * m + 1 = m + 1 + m by ring, Finset.sum_range_add]
    have hlo : ∀ j ∈ Finset.range (m + 1),
        (2 * (j : ℤ) + x) / ((m + 1 + m : ℕ) : ℤ) =
          (x + ((2 * j : ℕ) : ℤ)) / ((2 * m + 1 : ℕ) : ℤ) := fun j _ => by
      congr 1 <;> push_cast <;> ring
    have hhi : ∀ j ∈ Finset.range m,
        (2 * ((m + 1 + j : ℕ) : ℤ) + x) / ((m + 1 + m : ℕ) : ℤ) =
          1 + (x + ((2 * j + 1 : ℕ) : ℤ)) / ((2 * m + 1 : ℕ) : ℤ) := fun j _ => by
      rw [show 2 * ((m + 1 + j : ℕ) : ℤ) + x =
            (x + ((2 * j + 1 : ℕ) : ℤ)) + ((m + 1 + m : ℕ) : ℤ) * 1 by push_cast; ring,
        Int.add_mul_ediv_left _ _ (by omega), show m + 1 + m = 2 * m + 1 by ring]; ring
    have hsum := sum_range_even_odd m (fun r => (x + (r : ℤ)) / ((2 * m + 1 : ℕ) : ℤ))
    rw [int_sum_range_ediv (2 * m + 1) (by omega) x] at hsum
    rw [Finset.sum_congr rfl hlo, Finset.sum_congr rfl hhi, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      show m + 1 + m = 2 * m + 1 by ring,
      show ((2 * m + 1 : ℕ) : ℤ) - 1 = 2 * (m : ℤ) by push_cast; ring,
      Int.mul_ediv_cancel_left _ (by omega)]
    linear_combination -hsum

private lemma card_Icc_filter_dvd (a b d : ℤ) (hd : 0 < d) (hab : a - 1 ≤ b) :
    (((Finset.Icc a b).filter (fun α => d ∣ α)).card : ℤ) = b / d - (a - 1) / d := by
  have hIcc : Finset.Icc a b = Finset.Ioc (a - 1) b := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hIcc, Int.Ioc_filter_dvd_card (a - 1) b hd]
  have hle : (a - 1) / d ≤ b / d := Int.ediv_le_ediv hd hab; lift d to ℕ using hd.le
  simp only [Int.cast_natCast, Rat.floor_intCast_div_natCast, max_eq_left (sub_nonneg.mpr hle)]

/-! ### Section 4 Auxiliary Lemmas -/

/-- **Lemma `le1`** (Appendix A): counts $\alpha \in [1, x]$ with $q \nmid \alpha$ and
$\lambda \mid \alpha + y$, stated for arbitrary `x y : ℕ` with `0 < q`, `0 < lam`, and
`lam ∣ q - 1`. -/
theorem le1 (q lam x y : ℕ) (hq : 0 < q) (hlam : 0 < lam) (hdvd : lam ∣ q - 1) :
    ((Finset.Icc 1 x).filter (fun α => ¬ q ∣ α ∧ lam ∣ α + y)).card =
      (x + y) / lam - (x / q + y) / lam := by
  have hpart : ((Finset.Icc 1 x).filter (fun α => ¬ q ∣ α ∧ lam ∣ α + y)).card +
      ((Finset.Icc 1 x).filter (fun α => q ∣ α ∧ lam ∣ α + y)).card =
      ((Finset.Icc 1 x).filter (fun α => lam ∣ α + y)).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.1 h2.1)]
    congr 1; ext α; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]; tauto
  have hdecomp : ∀ β : ℕ, q * β + y = β * (q - 1) + (β + y) := fun β => by zify [hq]; ring
  have hdiv : ((Finset.Icc 1 x).filter (fun α => q ∣ α ∧ lam ∣ α + y)).card =
      ((Finset.Icc 1 (x / q)).filter (fun β => lam ∣ β + y)).card := by
    refine Finset.card_bij (fun α _ => α / q) ?_ ?_ ?_
    · intro α hα; simp only [Finset.mem_filter, Finset.mem_Icc] at hα ⊢
      rcases hα with ⟨⟨h1α, hαx⟩, ⟨⟨β, rfl⟩, hdvd_sum⟩⟩
      have hβ1 : 1 ≤ β := by rcases β with _ | β' <;> simp_all
      rw [Nat.mul_div_right β hq]; rw [hdecomp β] at hdvd_sum
      exact ⟨⟨hβ1, Nat.mul_div_right β hq ▸ Nat.div_le_div_right hαx⟩,
        (Nat.dvd_add_right (dvd_mul_of_dvd_right hdvd β)).mp hdvd_sum⟩
    · intro α₁ h₁ α₂ h₂ heq; simp only [Finset.mem_filter] at h₁ h₂
      rw [← Nat.mul_div_cancel' h₁.2.1, ← Nat.mul_div_cancel' h₂.2.1, heq]
    · intro β hβ; simp only [Finset.mem_filter, Finset.mem_Icc] at hβ
      refine ⟨q * β, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hq hβ.1.1, by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq).mp hβ.1.2⟩, dvd_mul_right q β, by
          rw [hdecomp β]; exact dvd_add (dvd_mul_of_dvd_right hdvd β) hβ.2⟩,
        Nat.mul_div_right β hq⟩
  have hcount : ∀ n : ℕ,
      ((Finset.Icc 1 n).filter (fun α => lam ∣ α + y)).card = (n + y) / lam - y / lam := fun n => by
    have hbij : ((Finset.Icc 1 n).filter (fun α => lam ∣ α + y)).card =
        ((Finset.Icc (1 + (y : ℤ)) ((n : ℤ) + y)).filter (fun β => (lam : ℤ) ∣ β)).card := by
      refine Finset.card_bij (fun α _ => (α : ℤ) + y) ?_ (fun _ _ _ _ h => by omega) ?_
      · intro α hα; simp only [Finset.mem_filter, Finset.mem_Icc] at hα ⊢
        exact ⟨⟨by omega, by omega⟩, by exact_mod_cast hα.2⟩
      · intro β hβ; simp only [Finset.mem_filter, Finset.mem_Icc] at hβ
        have heq : (((β - y).toNat + y : ℕ) : ℤ) = β := by omega
        refine ⟨(β - y).toNat, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Int.natCast_dvd_natCast.mp (by rw [heq]; exact hβ.2)⟩, by omega⟩
    refine Int.natCast_inj.mp ?_
    rw [hbij, card_Icc_filter_dvd (1 + y) ((n : ℤ) + y) lam (by exact_mod_cast hlam) (by omega),
      Int.ofNat_sub (Nat.div_le_div_right (Nat.le_add_left y n)),
      show 1 + (y : ℤ) - 1 = y by ring]; norm_cast
  rw [hdiv, hcount x, hcount (x / q)] at hpart
  have := Nat.div_le_div_right (Nat.le_add_left y (x / q)) (c := lam)
  have := Nat.div_le_div_right (Nat.add_le_add_right (Nat.div_le_self x q) y) (c := lam); omega

/-- **Lemma `lll8`** (Appendix B, generalized to `x - 1 ≤ y`): counts $\alpha \in [x, y]$ with
$\lambda \mid 2\alpha$ and $q \nmid \alpha$. -/
theorem lll8_of_pred_le (q lam : ℕ) (x y : ℤ) (hq : 0 < q) (hlam : 0 < lam)
    (hdvd : lam ∣ q - 1) (hxy : x - 1 ≤ y) :
    (((Finset.Icc x y).filter (fun α => (lam : ℤ) ∣ 2 * α ∧ ¬ (q : ℤ) ∣ α)).card : ℤ) =
      if Odd lam then
        y / (lam : ℤ) - (x - 1) / (lam : ℤ) -
          (y / (q : ℤ)) / (lam : ℤ) + (ceilDiv x (q : ℤ) - 1) / (lam : ℤ)
      else
        (2 * y) / (lam : ℤ) - (2 * x - 2) / (lam : ℤ) -
          (2 * (y / (q : ℤ))) / (lam : ℤ) + (2 * ceilDiv x (q : ℤ) - 2) / (lam : ℤ) := by
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hlamZ : (0 : ℤ) < lam := by exact_mod_cast hlam
  have hdvdZ : (lam : ℤ) ∣ (q : ℤ) - 1 := by zify [hq] at hdvd ⊢; exact hdvd
  have hpart : ((Finset.Icc x y).filter (fun α => (lam : ℤ) ∣ 2 * α ∧ ¬ (q : ℤ) ∣ α)).card +
      ((Finset.Icc x y).filter (fun α => (lam : ℤ) ∣ 2 * α ∧ (q : ℤ) ∣ α)).card =
      ((Finset.Icc x y).filter (fun α => (lam : ℤ) ∣ 2 * α)).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.2 h2.2)]
    congr 1; ext α; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdiv : ((Finset.Icc x y).filter (fun α => (lam : ℤ) ∣ 2 * α ∧ (q : ℤ) ∣ α)).card =
      ((Finset.Icc (ceilDiv x q) (y / q)).filter (fun β => (lam : ℤ) ∣ 2 * β)).card := by
    refine Finset.card_bij (fun α _ => α / (q : ℤ)) ?_ ?_ ?_
    · intro α hα; simp only [Finset.mem_filter, Finset.mem_Icc] at hα ⊢
      rcases hα with ⟨⟨hxα, hαy⟩, h2α, ⟨β, rfl⟩⟩; rw [Int.mul_ediv_cancel_left β hqZ.ne']
      rw [show 2 * ((q : ℤ) * β) = ((q : ℤ) - 1) * (2 * β) + 2 * β by ring] at h2α
      exact ⟨⟨(ceilDiv_le_iff hqZ).mpr (by linarith), (Int.le_ediv_iff_mul_le hqZ).mpr (by
        linarith)⟩, (Int.dvd_add_right (dvd_mul_of_dvd_left hdvdZ _)).mp h2α⟩
    · intro α₁ h₁ α₂ h₂ heq; simp only [Finset.mem_filter] at h₁ h₂
      rw [← Int.mul_ediv_cancel' h₁.2.2, ← Int.mul_ediv_cancel' h₂.2.2, heq]
    · intro β hβ; simp only [Finset.mem_filter, Finset.mem_Icc] at hβ
      refine ⟨β * q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(ceilDiv_le_iff hqZ).mp hβ.1.1,
        (Int.le_ediv_iff_mul_le hqZ).mp hβ.1.2⟩, ?_, dvd_mul_left (q : ℤ) β⟩,
        Int.mul_ediv_cancel _ hqZ.ne'⟩
      rw [show 2 * (β * (q : ℤ)) = ((q : ℤ) - 1) * (2 * β) + 2 * β by ring]
      exact dvd_add (dvd_mul_of_dvd_left hdvdZ _) hβ.2
  have hcast : (((Finset.Icc x y).filter (fun α => (lam : ℤ) ∣ 2 * α ∧ ¬ (q : ℤ) ∣ α)).card : ℤ) =
      (((Finset.Icc x y).filter (fun α => (lam : ℤ) ∣ 2 * α)).card : ℤ) -
        (((Finset.Icc (ceilDiv x q) (y / q)).filter
          (fun β => (lam : ℤ) ∣ 2 * β)).card : ℤ) := by omega
  have hceil_le : ceilDiv x (q : ℤ) - 1 ≤ y / (q : ℤ) := ceilDiv_sub_one_le_ediv hqZ hxy
  rw [hcast]; split_ifs with hOdd
  · have hcop := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_two_right).mpr hOdd)
    have hfilt : ∀ a b : ℤ, (Finset.Icc a b).filter (fun α => (lam : ℤ) ∣ 2 * α) =
        (Finset.Icc a b).filter (fun α => (lam : ℤ) ∣ α) := fun a b => by
      ext α; simp only [Finset.mem_filter]
      exact and_congr_right fun _ => ⟨hcop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h 2⟩
    rw [hfilt x y, hfilt (ceilDiv x q) (y / q), card_Icc_filter_dvd x y lam hlamZ hxy,
      card_Icc_filter_dvd (ceilDiv x q) (y / q) lam hlamZ hceil_le]; ring
  · rcases Nat.not_odd_iff_even.mp hOdd with ⟨m, rfl⟩
    have hmZ : (0 : ℤ) < m := by omega
    have h2m : ((m + m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
    have hfilt : ∀ a b : ℤ, (Finset.Icc a b).filter (fun α => ((m + m : ℕ) : ℤ) ∣ 2 * α) =
        (Finset.Icc a b).filter (fun α => (m : ℤ) ∣ α) := fun a b => by
      ext α; simp only [Finset.mem_filter, h2m]
      exact and_congr_right fun _ => Int.mul_dvd_mul_iff_left (by omega : (2 : ℤ) ≠ 0)
    have hdiv2 : ∀ z : ℤ, (2 * z) / (2 * (m : ℤ)) = z / (m : ℤ) :=
      fun z => Int.mul_ediv_mul_of_pos z (m : ℤ) (by omega)
    rw [hfilt x y, hfilt (ceilDiv x q) (y / q), card_Icc_filter_dvd x y m hmZ hxy,
      card_Icc_filter_dvd (ceilDiv x q) (y / q) m hmZ hceil_le, h2m,
      show 2 * x - 2 = 2 * (x - 1) by ring,
      show 2 * ceilDiv x (q : ℤ) - 2 = 2 * (ceilDiv x (q : ℤ) - 1) by ring,
      hdiv2 y, hdiv2 (x - 1), hdiv2 (y / (q : ℤ)), hdiv2 (ceilDiv x (q : ℤ) - 1)]; ring

/-- **Lemma `lll8`** (Appendix B): counts $\alpha \in [x, y]$ with $\lambda \mid 2\alpha$ and
$q \nmid \alpha$ for $x \le y$. -/
theorem lll8 (q lam : ℕ) (x y : ℤ) (hq : 2 ≤ q) (hlam : 0 < lam) (hdvd : lam ∣ q - 1)
    (hxy : x ≤ y) :
    (((Finset.Icc x y).filter (fun α => (lam : ℤ) ∣ 2 * α ∧ ¬ (q : ℤ) ∣ α)).card : ℤ) =
      if Odd lam then
        y / (lam : ℤ) - (x - 1) / (lam : ℤ) -
          (y / (q : ℤ)) / (lam : ℤ) + (ceilDiv x (q : ℤ) - 1) / (lam : ℤ)
      else
        (2 * y) / (lam : ℤ) - (2 * x - 2) / (lam : ℤ) -
          (2 * (y / (q : ℤ))) / (lam : ℤ) + (2 * ceilDiv x (q : ℤ) - 2) / (lam : ℤ) :=
  lll8_of_pred_le q lam x y (by omega) hlam hdvd (by omega)

/-- **Lemma `lll8`** written with rational ceiling `⌈(x : ℚ) / (q : ℚ)⌉`. -/
theorem lll8_ceil (q lam : ℕ) (x y : ℤ) (hq : 2 ≤ q) (hlam : 0 < lam) (hdvd : lam ∣ q - 1)
    (hxy : x ≤ y) :
    (((Finset.Icc x y).filter (fun α => (lam : ℤ) ∣ 2 * α ∧ ¬ (q : ℤ) ∣ α)).card : ℤ) =
      if Odd lam then
        y / (lam : ℤ) - (x - 1) / (lam : ℤ) -
          (y / (q : ℤ)) / (lam : ℤ) + (⌈(x : ℚ) / (q : ℚ)⌉ - 1) / (lam : ℤ)
      else
        (2 * y) / (lam : ℤ) - (2 * x - 2) / (lam : ℤ) -
          (2 * (y / (q : ℤ))) / (lam : ℤ) + (2 * ⌈(x : ℚ) / (q : ℚ)⌉ - 2) / (lam : ℤ) := by
  rw [lll8 q lam x y hq hlam hdvd hxy, ceilDiv_eq_ceil (by exact_mod_cast (by omega : 0 < q))]
  simp only [Int.cast_natCast]

/-- Natural-number specialization of `lll8_of_pred_le` for `1 ≤ a` and `a - 1 ≤ b`. -/
theorem lll8_nat (q lam a b : ℕ) (hq : 0 < q) (hlam : 0 < lam) (hdvd : lam ∣ q - 1)
    (ha : 1 ≤ a) (hab : a - 1 ≤ b) :
    (((Finset.Icc a b).filter (fun α => lam ∣ 2 * α ∧ ¬ q ∣ α)).card : ℤ) =
      if Odd lam then
        ((b / lam : ℕ) : ℤ) - (((a - 1) / lam : ℕ) : ℤ) -
          (((b / q) / lam : ℕ) : ℤ) + ((((a - 1) / q) / lam : ℕ) : ℤ)
      else
        (((2 * b) / lam : ℕ) : ℤ) - (((2 * (a - 1)) / lam : ℕ) : ℤ) -
          (((2 * (b / q)) / lam : ℕ) : ℤ) + (((2 * ((a - 1) / q)) / lam : ℕ) : ℤ) := by
  have hbij : ((Finset.Icc a b).filter (fun α => lam ∣ 2 * α ∧ ¬ q ∣ α)).card =
      ((Finset.Icc (a : ℤ) b).filter (fun α => (lam : ℤ) ∣ 2 * α ∧ ¬ (q : ℤ) ∣ α)).card := by
    refine Finset.card_bij (fun α _ => (α : ℤ)) ?_ (fun _ _ _ _ h => Int.ofNat.inj h) ?_
    · intro α hα; simp only [Finset.mem_filter, Finset.mem_Icc] at hα ⊢
      exact ⟨⟨by omega, by omega⟩, by exact_mod_cast hα.2.1, by exact_mod_cast hα.2.2⟩
    · intro α hα; simp only [Finset.mem_filter, Finset.mem_Icc] at hα; lift α to ℕ using (by omega)
      refine ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by exact_mod_cast hα.2.1, by exact_mod_cast hα.2.2⟩, rfl⟩
  rw [hbij, lll8_of_pred_le q lam a b hq hlam hdvd (by omega)]
  have hceil : ceilDiv (a : ℤ) q - 1 = (((a - 1) / q : ℕ) : ℤ) := by
    rw [ceilDiv_sub_one_eq (by exact_mod_cast hq), show (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) by omega]
    norm_cast
  rw [show (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) by omega,
    show 2 * (a : ℤ) - 2 = ((2 * (a - 1) : ℕ) : ℤ) by omega,
    show 2 * ceilDiv (a : ℤ) q - 2 = 2 * (ceilDiv (a : ℤ) q - 1) by ring, hceil]
  split_ifs <;> simp only [Int.natCast_ediv, Int.natCast_mul, Nat.cast_ofNat]

/-- **Lemma `le0`** (Appendix C, integer division form):
$\sum_{t=1}^{q-1} (\lfloor (t + x)/\lambda \rfloor - \lfloor (t + y)/\lambda \rfloor)
= \frac{q - 1}{\lambda}(x - y)$. -/
theorem le0_int_div (q lam : ℕ) (x y : ℤ) (hq : 0 < q) (hlam : 0 < lam) (hdvd : lam ∣ q - 1) :
    ∑ t ∈ Finset.Ico 1 q, (((t : ℤ) + x) / (lam : ℤ) - ((t : ℤ) + y) / (lam : ℤ)) =
      (((q - 1) / lam : ℕ) : ℤ) * (x - y) := by
  have hlamZ : (0 : ℤ) < lam := by exact_mod_cast hlam
  rcases hdvd with ⟨c, hc⟩; have hq1 : q - 1 = c * lam := by rw [hc, mul_comm]
  have h1q : Finset.Ico 1 q = (Finset.range (c * lam)).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext t; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ => ⟨t - 1, by omega, by omega⟩, fun ⟨k, hk, e⟩ => by omega⟩
  rw [h1q, Finset.sum_map]; simp only [Function.Embedding.coeFn_mk]
  rw [← Nat.Ico_zero_eq_range, show (0 : ℕ) = 0 * lam by ring, sum_Ico_mul hlam,
    Nat.Ico_zero_eq_range]
  have hinner : ∀ i ∈ Finset.range c,
      ∑ j ∈ Finset.range lam, ((((i * lam + j + 1 : ℕ) : ℤ) + x) / (lam : ℤ) -
          (((i * lam + j + 1 : ℕ) : ℤ) + y) / (lam : ℤ)) = x - y := fun i _ => by
    have hterm : ∀ j : ℕ, ((((i * lam + j + 1 : ℕ) : ℤ) + x) / (lam : ℤ) -
          (((i * lam + j + 1 : ℕ) : ℤ) + y) / (lam : ℤ)) =
        ((1 + x) + j) / (lam : ℤ) - ((1 + y) + j) / (lam : ℤ) := fun j => by
      rw [show ((i * lam + j + 1 : ℕ) : ℤ) + x = ((1 + x) + j) + (lam : ℤ) * i by push_cast; ring,
        show ((i * lam + j + 1 : ℕ) : ℤ) + y = ((1 + y) + j) + (lam : ℤ) * i by push_cast; ring,
        Int.add_mul_ediv_left _ _ hlamZ.ne', Int.add_mul_ediv_left _ _ hlamZ.ne']; ring
    simp_rw [hterm, Finset.sum_sub_distrib, int_sum_range_ediv lam hlam]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    hq1, Nat.mul_div_cancel _ hlam]

/-- **Lemma `le0`** (Appendix C, cleared-denominator integer form). -/
theorem le0_int (q lam : ℕ) (x y : ℤ) (hq : 0 < q) (hlam : 0 < lam) (hdvd : lam ∣ q - 1) :
    (∑ t ∈ Finset.Ico 1 q, (((t : ℤ) + x) / (lam : ℤ) - ((t : ℤ) + y) / (lam : ℤ))) *
        (lam : ℤ) = ((q : ℤ) - 1) * (x - y) := by
  rw [le0_int_div q lam x y hq hlam hdvd, mul_right_comm]
  congr 1; have hq1 := Nat.div_mul_cancel hdvd; zify [hq] at hq1 ⊢; exact hq1

/-- **Lemma `le0`** (Appendix C, rational form). -/
theorem le0 (q lam : ℕ) (x y : ℤ) (hq : 0 < q) (hlam : 0 < lam) (hdvd : lam ∣ q - 1) :
    (∑ t ∈ Finset.Ico 1 q,
        ((((t : ℤ) + x) / (lam : ℤ) - ((t : ℤ) + y) / (lam : ℤ) : ℤ) : ℚ)) =
      ((q : ℚ) - 1) * ((x : ℚ) - (y : ℚ)) / (lam : ℚ) := by
  refine eq_div_of_mul_eq (by exact_mod_cast hlam.ne') ?_
  exact_mod_cast le0_int q lam x y hq hlam hdvd

/-- **Lemma `adl`** (Appendix D, cleared-denominator natural form). -/
theorem adl_nat (q lam a : ℕ) (hq : 0 < q) (hlam : 0 < lam) (hdvd : lam ∣ q - 1) :
    2 * lam * ∑ t ∈ (Finset.Icc q (a * q)).filter (fun t => ¬ q ∣ t),
        ((t / q + t) / lam - t / lam) = a * (a - 1) * (q - 1) := by
  rw [← filter_not_dvd_Ico_eq_Icc,
    show Finset.Ico q (a * q) = Finset.Ico (1 * q) (a * q) by rw [one_mul],
    sum_Ico_filter_not_dvd hq]
  have hinner : ∀ i ∈ Finset.Ico 1 a,
      ∑ j ∈ Finset.Ico 1 q, (((i * q + j) / q + (i * q + j)) / lam - (i * q + j) / lam) =
        ((q - 1) / lam) * i := fun i _ => by
    have hsummand : ∀ j ∈ Finset.Ico 1 q,
        ((((i * q + j) / q + (i * q + j)) / lam - (i * q + j) / lam : ℕ) : ℤ) =
          ((j : ℤ) + 2 * i) / (lam : ℤ) - ((j : ℤ) + i) / (lam : ℤ) := fun j hj => by
      rw [div_add_lt (Finset.mem_Ico.mp hj).2,
        Int.ofNat_sub (Nat.div_le_div_right (Nat.le_add_left _ _)),
        show i + (i * q + j) = i * (q - 1) + (j + 2 * i) by zify [hq]; ring,
        show i * q + j = i * (q - 1) + (j + i) by zify [hq]; ring,
        add_mul_div_of_dvd hlam hdvd, add_mul_div_of_dvd hlam hdvd]; push_cast; ring
    refine Int.natCast_inj.mp ?_
    rw [Nat.cast_sum, Finset.sum_congr rfl hsummand, le0_int_div q lam (2 * i) i hq hlam hdvd]
    push_cast; ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
    show 2 * lam * (((q - 1) / lam) * ∑ i ∈ Finset.Ico 1 a, i) =
      (lam * ((q - 1) / lam)) * (2 * ∑ i ∈ Finset.Ico 1 a, i) by ring,
    Nat.mul_div_cancel' hdvd, two_mul_sum_Ico_one a]; ring

/-- **Lemma `adl`** (Appendix D, rational form). -/
theorem adl (q lam a : ℕ) (hq : 0 < q) (hlam : 0 < lam) (hdvd : lam ∣ q - 1) :
    (∑ t ∈ (Finset.Icc q (a * q)).filter (fun t => ¬ q ∣ t),
        ((((t / q + t) / lam - t / lam : ℕ) : ℚ))) =
      (a : ℚ) * ((a : ℚ) - 1) * ((q : ℚ) - 1) / (2 * (lam : ℚ)) := by
  refine eq_div_of_mul_eq (by positivity) ?_
  have hnat := congrArg (Nat.cast (R := ℚ)) (adl_nat q lam a hq hlam hdvd)
  rcases a with _ | a'; · simp_all
  · have hq1 : 1 ≤ q := hq; push_cast [hq1] at hnat ⊢; linarith

/-- **Lemma `ll9`** (Appendix E, cleared-denominator integer form). -/
theorem ll9_int (q lam : ℕ) (x : ℤ) (hq : 0 < q) (hlam : 0 < lam) (hdvd : lam ∣ q - 1)
    (hx : Even x) :
    2 * (lam : ℤ) *
        ∑ t ∈ Finset.Ico 1 q, ((2 * (t : ℤ) + x) / (lam : ℤ) - ((t : ℤ) + x) / (lam : ℤ)) =
      if Odd lam then (q : ℤ) * ((q : ℤ) - 1) else ((q : ℤ) - 1) * ((q : ℤ) + 1) := by
  rcases Nat.eq_or_lt_of_le hq with rfl | _; · simp
  let F : ℕ → ℤ := fun t => (2 * (t : ℤ) + x) / (lam : ℤ) - ((t : ℤ) + x) / (lam : ℤ)
  change 2 * (lam : ℤ) * ∑ t ∈ Finset.Ico 1 q, F t = _
  have hlamZ : (0 : ℤ) < lam := by exact_mod_cast hlam
  rcases hdvd with ⟨c, hc⟩; have hq1 : q - 1 = c * lam := by rw [hc, mul_comm]
  have hqc : (c : ℤ) * lam = (q : ℤ) - 1 := by zify [hq] at hc; linarith
  have hq1val : F (q - 1) = c := by
    dsimp [F]
    rw [show ((q - 1 : ℕ) : ℤ) = (lam : ℤ) * c by exact_mod_cast hc,
      show 2 * ((lam : ℤ) * c) + x = x + (lam : ℤ) * (2 * c) by ring,
      show (lam : ℤ) * c + x = x + (lam : ℤ) * c by ring,
      Int.add_mul_ediv_left _ _ hlamZ.ne', Int.add_mul_ediv_left _ _ hlamZ.ne']; ring
  have hshift : ∑ t ∈ Finset.Ico 1 q, F t = (∑ t ∈ Finset.Ico 0 (q - 1), F t) + c := by
    have hbot := Finset.sum_eq_sum_Ico_succ_bot hq F
    have htop := Finset.sum_Ico_succ_top (Nat.zero_le (q - 1)) F
    rw [show F 0 = 0 by simp [F], zero_add] at hbot
    rw [show q - 1 + 1 = q by omega, hq1val] at htop; linarith
  have hblock : ∑ t ∈ Finset.Ico 0 (q - 1), F t = (lam : ℤ) * (∑ i ∈ Finset.range c, (i : ℤ)) +
      (c : ℤ) * (if Odd lam then ((lam : ℤ) - 1) / 2 else (lam : ℤ) / 2) := by
    rw [hq1, show (0 : ℕ) = 0 * lam by ring, sum_Ico_mul hlam, Nat.Ico_zero_eq_range]
    have hinner : ∀ i ∈ Finset.range c, ∑ j ∈ Finset.range lam, F (i * lam + j) =
        (lam : ℤ) * i + (if Odd lam then ((lam : ℤ) - 1) / 2 else (lam : ℤ) / 2) := fun i _ => by
      have hterm : ∀ j : ℕ, F (i * lam + j) = (i : ℤ) + F j := fun j => by
        dsimp [F]
        rw [show 2 * ((i : ℤ) * lam + j) + x = (2 * (j : ℤ) + x) + (lam : ℤ) * (2 * i) by ring,
          show (i : ℤ) * lam + j + x = ((j : ℤ) + x) + (lam : ℤ) * i by ring,
          Int.add_mul_ediv_left _ _ hlamZ.ne', Int.add_mul_ediv_left _ _ hlamZ.ne']; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp [F]; rw [Finset.sum_sub_distrib, int_sum_range_double_ediv lam hlam x hx,
        show ∑ j ∈ Finset.range lam, ((j : ℤ) + x) / lam = x by
          simp_rw [add_comm _ x]; exact int_sum_range_ediv lam hlam x]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  have hsumc : 2 * (∑ i ∈ Finset.range c, (i : ℤ)) = (c : ℤ) * (c - 1) := by
    have hz := congrArg (Nat.cast (R := ℤ)) (two_mul_sum_Ico 0 c (Nat.zero_le c))
    rw [Nat.Ico_zero_eq_range, Nat.sub_zero, zero_add] at hz; push_cast at hz; linarith
  rw [hshift, hblock]; split_ifs with hOdd
  · have hhalf : 2 * (((lam : ℤ) - 1) / 2) = (lam : ℤ) - 1 := by
      rcases hOdd with ⟨m, rfl⟩; omega
    linear_combination (lam : ℤ) ^ 2 * hsumc + (c : ℤ) * lam * hhalf + ((c : ℤ) * lam + q) * hqc
  · have hhalf : 2 * ((lam : ℤ) / 2) = (lam : ℤ) := by
      rcases Nat.not_odd_iff_even.mp hOdd with ⟨m, rfl⟩; omega
    linear_combination (lam : ℤ) ^ 2 * hsumc + (c : ℤ) * lam * hhalf +
      ((c : ℤ) * lam + q + 1) * hqc

/-- **Lemma `ll9`** (Appendix E, natural-number form for even `x : ℕ`). -/
theorem ll9_nat (q lam x : ℕ) (hq : 0 < q) (hlam : 0 < lam) (hdvd : lam ∣ q - 1)
    (hx : Even x) :
    2 * lam * ∑ t ∈ Finset.Ico 1 q, ((2 * t + x) / lam - (t + x) / lam) =
      if Odd lam then q * (q - 1) else (q - 1) * (q + 1) := by
  have hxZ : Even (x : ℤ) := by rcases hx with ⟨k, rfl⟩; exact ⟨(k : ℤ), by push_cast; ring⟩
  have h := ll9_int q lam x hq hlam hdvd hxZ
  have hsum : (∑ t ∈ Finset.Ico 1 q, ((2 * (t : ℤ) + x) / (lam : ℤ) -
      ((t : ℤ) + x) / (lam : ℤ))) =
      ((∑ t ∈ Finset.Ico 1 q, ((2 * t + x) / lam - (t + x) / lam) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun t _ => by
      rw [Int.ofNat_sub (Nat.div_le_div_right (by omega))]; push_cast; rfl
  rw [hsum] at h; have hq1 : 1 ≤ q := hq
  split_ifs at h ⊢ <;> · refine Int.natCast_inj.mp ?_; push_cast [hq1]; rw [← Nat.cast_sum]; exact h

/-- **Lemma `ll9`** (Appendix E, rational form). -/
theorem ll9 (q lam : ℕ) (x : ℤ) (hq : 0 < q) (hlam : 0 < lam) (hdvd : lam ∣ q - 1)
    (hx : Even x) :
    (∑ t ∈ Finset.Ico 1 q,
        ((((2 * (t : ℤ) + x) / (lam : ℤ) - ((t : ℤ) + x) / (lam : ℤ) : ℤ) : ℚ))) =
      if Odd lam then (q : ℚ) * ((q : ℚ) - 1) / (2 * (lam : ℚ))
      else ((q : ℚ) - 1) * ((q : ℚ) + 1) / (2 * (lam : ℚ)) := by
  have hden : (2 * (lam : ℚ)) ≠ 0 := by positivity
  have hint := congrArg (Int.cast (R := ℚ)) (ll9_int q lam x hq hlam hdvd hx)
  split_ifs at hint ⊢ <;> · push_cast at hint ⊢; exact eq_div_of_mul_eq hden (by linarith)

/-- **Lemma `lema12`** (Appendix F, cleared-denominator natural form; holds for all `1 ≤ a`). -/
theorem lema12_nat (q lam k a : ℕ) (hq : 2 ≤ q) (hlam : 0 < lam) (hdvd : lam ∣ q - 1)
    (hk : 1 ≤ k) (ha : 1 ≤ a) :
    2 * lam * ∑ t ∈ (Finset.Ico (q ^ k) (a * q ^ k)).filter (fun t => ¬ q ∣ t),
        ((2 * t) / lam - (t / q + t) / lam) =
      (a ^ 2 - 1) * (q - 1) ^ 2 * q ^ (2 * k - 2) +
        (if Even lam then 2 else 1) * (a - 1) * (q - 1) * q ^ (k - 1) := by
  have hq0 : 0 < q := by omega
  rw [show q ^ k = q ^ (k - 1) * q by rw [← pow_succ, Nat.sub_add_cancel hk],
    ← mul_assoc a (q ^ (k - 1)) q, sum_Ico_filter_not_dvd hq0]
  have hinner : ∀ i ∈ Finset.Ico (q ^ (k - 1)) (a * q ^ (k - 1)),
      ∑ j ∈ Finset.Ico 1 q, ((2 * (i * q + j)) / lam - ((i * q + j) / q + (i * q + j)) / lam) =
        (q - 1) * i * ((q - 1) / lam) +
          ∑ j ∈ Finset.Ico 1 q, ((2 * j + 2 * i) / lam - (j + 2 * i) / lam) := fun i _ => by
    have hterm : ∀ j ∈ Finset.Ico 1 q,
        ((2 * (i * q + j)) / lam - ((i * q + j) / q + (i * q + j)) / lam) =
          i * ((q - 1) / lam) + ((2 * j + 2 * i) / lam - (j + 2 * i) / lam) := fun j hj => by
      rw [div_add_lt (Finset.mem_Ico.mp hj).2,
        show 2 * (i * q + j) = (2 * i) * (q - 1) + (2 * j + 2 * i) by zify [hq0]; ring,
        show i + (i * q + j) = i * (q - 1) + (j + 2 * i) by zify [hq0]; ring,
        add_mul_div_of_dvd hlam hdvd, add_mul_div_of_dvd hlam hdvd]
      set d : ℕ := (q - 1) / lam
      have hle1 : (j + 2 * i) / lam ≤ (2 * j + 2 * i) / lam := Nat.div_le_div_right (by omega)
      have hle2 : i * d + (j + 2 * i) / lam ≤ 2 * i * d + (2 * j + 2 * i) / lam :=
        Nat.add_le_add (by nlinarith) hle1
      refine Int.natCast_inj.mp ?_; push_cast [hle1, hle2]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
      Nat.card_Ico, smul_eq_mul]; congr 1; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, mul_add]
  have hfirst : 2 * lam * ∑ i ∈ Finset.Ico (q ^ (k - 1)) (a * q ^ (k - 1)),
      (q - 1) * i * ((q - 1) / lam) =
      (q - 1) ^ 2 * (2 * ∑ i ∈ Finset.Ico (q ^ (k - 1)) (a * q ^ (k - 1)), i) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum,
      show 2 * lam * ((q - 1) * (∑ i ∈ Finset.Ico (q ^ (k - 1)) (a * q ^ (k - 1)), i) *
          ((q - 1) / lam)) = (q - 1) * (lam * ((q - 1) / lam)) *
            (2 * ∑ i ∈ Finset.Ico (q ^ (k - 1)) (a * q ^ (k - 1)), i) by ring,
      Nat.mul_div_cancel' hdvd]; ring
  have hpow2 : 2 * (∑ i ∈ Finset.Ico (q ^ (k - 1)) (a * q ^ (k - 1)), i) +
      (a - 1) * q ^ (k - 1) = (a ^ 2 - 1) * q ^ (2 * k - 2) := by
    have h := two_mul_sum_Ico_pow q a (k - 1) ha; rwa [show 2 * (k - 1) = 2 * k - 2 by omega] at h
  have hsecond : 2 * lam * ∑ i ∈ Finset.Ico (q ^ (k - 1)) (a * q ^ (k - 1)),
      ∑ j ∈ Finset.Ico 1 q, ((2 * j + 2 * i) / lam - (j + 2 * i) / lam) =
      (a - 1) * q ^ (k - 1) * (if Odd lam then q * (q - 1) else (q - 1) * (q + 1)) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => ll9_nat q lam (2 * i) hq0 hlam hdvd
      ⟨i, by ring⟩), Finset.sum_const, Nat.card_Ico, mul_sub_self_nat, smul_eq_mul]
  rw [hfirst, hsecond]
  rcases Nat.even_or_odd lam with hEven | hOdd
  · simp only [Nat.not_odd_iff_even.mpr hEven, ↓reduceIte, hEven]
    rw [show (q - 1) * (q + 1) = (q - 1) ^ 2 + 2 * (q - 1) by zify [hq0]; ring]
    linear_combination (q - 1) ^ 2 * hpow2
  · simp only [hOdd, ↓reduceIte, Nat.not_even_iff_odd.mpr hOdd]
    rw [show q * (q - 1) = (q - 1) ^ 2 + (q - 1) by zify [hq0]; ring]
    linear_combination (q - 1) ^ 2 * hpow2

/-- **Lemma `lema12`** (Appendix F, rational form; holds for all `1 ≤ a`). -/
theorem lema12 (q lam k a : ℕ) (hq : 2 ≤ q) (hlam : 0 < lam) (hdvd : lam ∣ q - 1)
    (hk : 1 ≤ k) (ha : 1 ≤ a) :
    (∑ t ∈ (Finset.Ico (q ^ k) (a * q ^ k)).filter (fun t => ¬ q ∣ t),
        ((((2 * t) / lam - (t / q + t) / lam : ℕ) : ℚ))) =
      ((a : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ^ 2 * (q : ℚ) ^ (2 * k - 2) / (2 * (lam : ℚ)) +
        (3 + (-1 : ℚ) ^ lam) * ((a : ℚ) - 1) * ((q : ℚ) - 1) * (q : ℚ) ^ (k - 1) /
          (4 * (lam : ℚ)) := by
  have hnat := congrArg (Nat.cast (R := ℚ)) (lema12_nat q lam k a hq hlam hdvd hk ha)
  have ha1 : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha; have hq1 : 1 ≤ q := by omega
  have hlamQ : (lam : ℚ) ≠ 0 := by exact_mod_cast hlam.ne'
  rcases Nat.even_or_odd lam with h | h
  · simp only [h, ↓reduceIte, h.neg_one_pow] at hnat ⊢
    push_cast [ha1, ha, hq1] at hnat ⊢; field_simp [hlamQ]; linarith
  · simp only [Nat.not_even_iff_odd.mpr h, ↓reduceIte, h.neg_one_pow] at hnat ⊢
    push_cast [ha1, ha, hq1] at hnat ⊢; field_simp [hlamQ]; linarith

/-- **Lemma `lead2`** (Appendix G, cleared-denominator natural form). -/
theorem lead2_nat (q k a : ℕ) (hq : 2 ≤ q) (ha : 1 ≤ a) (haq : a ≤ q) :
    2 * ∑ t ∈ Finset.Ico (q ^ k) (a * q ^ k), (t - t / q) =
      if k = 0 then a * (a - 1) else (a ^ 2 - 1) * (q - 1) * q ^ (2 * k - 1) := by
  have hq0 : 0 < q := by omega
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [↓reduceIte, pow_zero, mul_one]
    rw [Finset.sum_congr rfl fun t ht => by
        rw [Nat.div_eq_of_lt (lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 haq), Nat.sub_zero],
      two_mul_sum_Ico_one a]
  · simp only [hk.ne', ↓reduceIte]
    have hsplit : (∑ t ∈ Finset.Ico (q ^ k) (a * q ^ k), (t - t / q)) +
        ∑ t ∈ Finset.Ico (q ^ k) (a * q ^ k), t / q = ∑ t ∈ Finset.Ico (q ^ k) (a * q ^ k), t := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => Nat.sub_add_cancel (Nat.div_le_self t q)
    have hqk : q ^ k = q ^ (k - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hk]
    have hsum_div : ∑ t ∈ Finset.Ico (q ^ k) (a * q ^ k), t / q =
        q * ∑ i ∈ Finset.Ico (q ^ (k - 1)) (a * q ^ (k - 1)), i := by
      rw [hqk, ← mul_assoc a (q ^ (k - 1)) q, sum_Ico_mul hq0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.sum_congr rfl (fun j hj => div_add_lt (Finset.mem_range.mp hj)),
          Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h1 := two_mul_sum_Ico_pow q a k ha; have h2 := two_mul_sum_Ico_pow q a (k - 1) ha
    have hqe : q ^ (2 * k) = q ^ (2 * k - 1) * q := by
      rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
    have hqe2 : q ^ (2 * (k - 1)) * q = q ^ (2 * k - 1) := by
      rw [← pow_succ, show 2 * (k - 1) + 1 = 2 * k - 1 by omega]
    have ha1 : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha
    refine Int.natCast_inj.mp ?_
    zify [hq0, ha1, ha] at hsplit h1 h2 hsum_div hqk hqe hqe2 ⊢
    linear_combination 2 * hsplit + h1 - 2 * hsum_div - (q : ℤ) * h2 - ((a : ℤ) - 1) * hqk +
      ((a : ℤ) ^ 2 - 1) * hqe - ((a : ℤ) ^ 2 - 1) * hqe2

/-- **Lemma `lead2`** (Appendix G, rational form). -/
theorem lead2 (q k a : ℕ) (hq : 2 ≤ q) (ha : 1 ≤ a) (haq : a ≤ q) :
    (∑ t ∈ Finset.Ico (q ^ k) (a * q ^ k), (((t - t / q : ℕ) : ℚ))) =
      if k = 0 then (a : ℚ) * ((a : ℚ) - 1) / 2
      else ((a : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) * (q : ℚ) ^ (2 * k - 1) / 2 := by
  have hnat := congrArg (Nat.cast (R := ℚ)) (lead2_nat q k a hq ha haq)
  have ha1 : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha; have hq1 : 1 ≤ q := by omega
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte] at hnat ⊢; push_cast [ha] at hnat; linarith
  · simp only [hk, ↓reduceIte] at hnat ⊢; push_cast [ha1, hq1] at hnat; linarith

/-! ### Helper Cases for Lemma `le5` (Appendix H) -/

private lemma le5_pos_aux (q lam a m e : ℕ) (hq : 2 ≤ q) (hlam : 0 < lam)
    (hdvd : lam ∣ q - 1) (ha : 1 ≤ a) (haq : a ≤ q) :
    2 * lam * ∑ t ∈ (Finset.Ico (q ^ m) (a * q ^ m)).filter (fun t => ¬ q ∣ t),
        ((t * q ^ (e + 1) + t) / lam - (t * q ^ e + t) / lam) =
      if m = 0 then a * (a - 1) * (q - 1) * q ^ e
      else (a ^ 2 - 1) * (q - 1) ^ 2 * q ^ (e + 2 * m - 1) := by
  have hq0 : 0 < q := by omega
  have hterm : ∀ t : ℕ, (t * q ^ (e + 1) + t) / lam - (t * q ^ e + t) / lam =
      t * (q ^ e * ((q - 1) / lam)) := fun t => by
    rw [show t * q ^ (e + 1) + t = (t * q ^ e) * (q - 1) + (t * q ^ e + t) by
        rw [pow_succ]; zify [hq0]; ring,
      add_mul_div_of_dvd hlam hdvd, Nat.add_sub_cancel, mul_assoc]
  rw [Finset.sum_congr rfl (fun t _ => hterm t), ← Finset.sum_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [↓reduceIte, pow_zero, mul_one]
    have hfilt : (Finset.Ico 1 a).filter (fun t => ¬ q ∣ t) = Finset.Ico 1 a :=
      Finset.filter_eq_self.mpr fun t ht hd => by
        have := Nat.le_of_dvd (Finset.mem_Ico.mp ht).1 hd; have := (Finset.mem_Ico.mp ht).2; omega
    rw [hfilt, show 2 * lam * ((∑ t ∈ Finset.Ico 1 a, t) * (q ^ e * ((q - 1) / lam))) =
        (2 * ∑ t ∈ Finset.Ico 1 a, t) * (lam * ((q - 1) / lam)) * q ^ e by ring,
      two_mul_sum_Ico_one a, Nat.mul_div_cancel' hdvd]
  · simp only [hm.ne', ↓reduceIte]
    rw [show q ^ m = q ^ (m - 1) * q by rw [← pow_succ, Nat.sub_add_cancel hm],
      ← mul_assoc a (q ^ (m - 1)) q, sum_Ico_filter_not_dvd hq0]
    have houter : 2 * ∑ i ∈ Finset.Ico (q ^ (m - 1)) (a * q ^ (m - 1)),
        ∑ j ∈ Finset.Ico 1 q, (i * q + j) = (a ^ 2 - 1) * (q - 1) * q ^ (2 * m - 1) := by
      have hinner : ∀ i, 2 * ∑ j ∈ Finset.Ico 1 q, (i * q + j) = (q - 1) * q * (2 * i + 1) :=
        fun i => by rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul,
          mul_add, two_mul_sum_Ico_one q]; ring
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => hinner i), ← Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one,
        ← Finset.mul_sum, mul_sub_self_nat, two_mul_sum_Ico_pow q a (m - 1) ha,
        show (q - 1) * q * ((a ^ 2 - 1) * q ^ (2 * (m - 1))) =
          (a ^ 2 - 1) * (q - 1) * (q ^ (2 * (m - 1)) * q) by ring,
        ← pow_succ, show 2 * (m - 1) + 1 = 2 * m - 1 by omega]
    rw [show 2 * lam * ((∑ i ∈ Finset.Ico (q ^ (m - 1)) (a * q ^ (m - 1)),
          ∑ j ∈ Finset.Ico 1 q, (i * q + j)) * (q ^ e * ((q - 1) / lam))) =
        (2 * ∑ i ∈ Finset.Ico (q ^ (m - 1)) (a * q ^ (m - 1)),
          ∑ j ∈ Finset.Ico 1 q, (i * q + j)) * (lam * ((q - 1) / lam)) * q ^ e by ring,
      houter, Nat.mul_div_cancel' hdvd,
      show (a ^ 2 - 1) * (q - 1) * q ^ (2 * m - 1) * (q - 1) * q ^ e =
        (a ^ 2 - 1) * (q - 1) ^ 2 * (q ^ (2 * m - 1) * q ^ e) by ring,
      ← pow_add, show 2 * m - 1 + e = e + 2 * m - 1 by omega]

private lemma le5_nonpos_aux (q lam a r p : ℕ) (hq : 2 ≤ q) (hlam : 0 < lam)
    (hdvd : lam ∣ q - 1) (ha : 1 ≤ a) (haq : a ≤ q) :
    2 * lam * ∑ t ∈ (Finset.Ico (q ^ (r + p + 1)) (a * q ^ (r + p + 1))).filter (fun t => ¬ q ∣ t),
        ((t / q ^ (p + 1) + t) / lam - (t / q ^ (p + 2) + t) / lam) =
      if r = 0 then a * (a - 1) * (q - 1) * q ^ p
      else (a ^ 2 - 1) * (q - 1) ^ 2 * q ^ (p + 2 * r - 1) := by
  have hq0 : 0 < q := by omega
  let F : ℕ → ℕ := fun t => (t / q ^ (p + 1) + t) / lam - (t / q ^ (p + 2) + t) / lam
  change 2 * lam * ∑ t ∈ (Finset.Ico (q ^ (r + p + 1)) (a * q ^ (r + p + 1))).filter
      (fun t => ¬ q ∣ t), F t = _
  rw [show q ^ (r + p + 1) = (q ^ r * q ^ p) * q by rw [pow_succ, pow_add],
    ← mul_assoc a (q ^ r * q ^ p) q, sum_Ico_filter_not_dvd hq0, ← mul_assoc a (q ^ r) (q ^ p),
    sum_Ico_mul (pow_pos hq0 p)]
  have hinner : ∀ u, ∀ s ∈ Finset.range (q ^ p),
      ∑ t₀ ∈ Finset.Ico 1 q, F ((u * q ^ p + s) * q + t₀) = ((q - 1) / lam) * (u - u / q) := by
    intro u s hs
    have hsq : s * q + q - 1 < q ^ (p + 1) := by
      have := Nat.mul_le_mul_right q (Finset.mem_range.mp hs)
      rw [← pow_succ, Nat.succ_mul] at this; omega
    have hrem : ∀ t₀ ∈ Finset.Ico 1 q, ((u * q ^ p + s) * q + t₀) / q ^ (p + 1) = u := fun t₀ h =>
      by have := (Finset.mem_Ico.mp h).2; rw [show (u * q ^ p + s) * q + t₀ = u * q ^ (p + 1) +
        (s * q + t₀) by rw [pow_succ]; ring, div_add_lt (by omega)]
    have hrem2 : ∀ t₀ ∈ Finset.Ico 1 q, ((u * q ^ p + s) * q + t₀) / q ^ (p + 2) = u / q :=
      fun t₀ h => by rw [show p + 2 = (p + 1) + 1 by ring, pow_succ, ← Nat.div_div_eq_div_mul,
        hrem t₀ h]
    set uq := u / q; set ur := u % q; set B := uq + (u * q ^ p + s) * q
    have hudiv : q * uq + ur = u := Nat.div_add_mod u q
    have hterm : ∀ t₀ ∈ Finset.Ico 1 q, (F ((u * q ^ p + s) * q + t₀) : ℤ) =
        ((uq * ((q - 1) / lam) : ℕ) : ℤ) + (((t₀ : ℤ) + ((B + ur : ℕ) : ℤ)) / (lam : ℤ) -
          ((t₀ : ℤ) + B) / (lam : ℤ)) := fun t₀ ht₀ => by
      have hle1 : (uq + ((u * q ^ p + s) * q + t₀)) / lam ≤
          (u + ((u * q ^ p + s) * q + t₀)) / lam :=
        Nat.div_le_div_right (Nat.add_le_add_right (Nat.div_le_self u q) _)
      dsimp [F]; rw [hrem t₀ ht₀, hrem2 t₀ ht₀, Int.ofNat_sub hle1,
        show u + ((u * q ^ p + s) * q + t₀) = uq * (q - 1) + (t₀ + (B + ur)) by
          dsimp [B]; zify [hq0] at hudiv ⊢; linarith,
        show uq + ((u * q ^ p + s) * q + t₀) = t₀ + B by dsimp [B]; ring,
        add_mul_div_of_dvd hlam hdvd]
      have := Nat.div_le_div_right (by omega : t₀ + B ≤ t₀ + (B + ur)) (c := lam)
      push_cast; omega
    have hu_sub : ((u - uq : ℕ) : ℤ) = ((q - 1 : ℕ) : ℤ) * uq + ur := by
      have hle : uq ≤ u := Nat.div_le_self u q; zify [hle, hq0] at hudiv ⊢; linarith
    refine Int.natCast_inj.mp ?_
    rw [Nat.cast_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul, le0_int_div q lam (B + ur : ℕ) B hq0 hlam hdvd]
    push_cast; rw [hu_sub]; ring
  have hu_sum : ∑ u ∈ Finset.Ico (q ^ r) (a * q ^ r), ∑ s ∈ Finset.range (q ^ p),
      ∑ t₀ ∈ Finset.Ico 1 q, F ((u * q ^ p + s) * q + t₀) =
      q ^ p * ((q - 1) / lam) * ∑ u ∈ Finset.Ico (q ^ r) (a * q ^ r), (u - u / q) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_congr rfl (fun s hs => hinner u s hs), Finset.sum_const,
      Finset.card_range, smul_eq_mul]; ring
  rw [hu_sum, show 2 * lam * (q ^ p * ((q - 1) / lam) *
      ∑ u ∈ Finset.Ico (q ^ r) (a * q ^ r), (u - u / q)) = q ^ p * (lam * ((q - 1) / lam)) *
        (2 * ∑ u ∈ Finset.Ico (q ^ r) (a * q ^ r), (u - u / q)) by ring,
    Nat.mul_div_cancel' hdvd, lead2_nat q r a hq ha haq]
  split_ifs with hr; · ring
  · rw [show q ^ p * (q - 1) * ((a ^ 2 - 1) * (q - 1) * q ^ (2 * r - 1)) =
        (a ^ 2 - 1) * (q - 1) ^ 2 * (q ^ p * q ^ (2 * r - 1)) by ring, ← pow_add,
      show p + (2 * r - 1) = p + 2 * r - 1 by omega]

private lemma le5_cast_rat {S a q lam p1 p2 : ℕ} (hq : 2 ≤ q) (hlam : 0 < lam)
    (ha : 1 ≤ a) {P : Prop} [Decidable P]
    (hnat : 2 * lam * S =
      if P then (a ^ 2 - 1) * (q - 1) ^ 2 * q ^ p1 else a * (a - 1) * (q - 1) * q ^ p2) :
    (S : ℚ) =
      if P then ((a : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ^ 2 * (q : ℚ) ^ p1 / (2 * (lam : ℚ))
      else (a : ℚ) * ((a : ℚ) - 1) * ((q : ℚ) - 1) * (q : ℚ) ^ p2 / (2 * (lam : ℚ)) := by
  have ha1 : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha; have hq1 : 1 ≤ q := by omega
  have hden : (2 * (lam : ℚ)) ≠ 0 := by positivity
  have hQ := congrArg (Nat.cast (R := ℚ)) hnat
  split_ifs at hQ ⊢ <;> · push_cast [ha, ha1, hq1] at hQ; exact eq_div_of_mul_eq hden (by linarith)

private lemma le5_shift_pos (q lam k a : ℕ) (i s : ℤ) (hq : 2 ≤ q) (hlam : 0 < lam)
    (hdvd : lam ∣ q - 1) (ha : 1 ≤ a) (haq : a ≤ q) (hs : 0 ≤ s) :
    2 * lam *
        ∑ t ∈ (Finset.Ico (q ^ ((k : ℤ) - i).toNat) (a * q ^ ((k : ℤ) - i).toNat)).filter
            (fun t => ¬ q ∣ t),
          ((mulPowFloor q t (s + 1) + t) / lam - (mulPowFloor q t s + t) / lam) =
      if ((k : ℤ) - i).toNat = 0 then a * (a - 1) * (q - 1) * q ^ s.toNat
      else (a ^ 2 - 1) * (q - 1) ^ 2 * q ^ (s.toNat + 2 * ((k : ℤ) - i).toNat - 1) := by
  rw [Finset.sum_congr rfl (fun t _ => by
      rw [mulPowFloor_of_nonneg q t (by omega), mulPowFloor_of_nonneg q t hs,
        show (s + 1).toNat = s.toNat + 1 by omega]),
    le5_pos_aux q lam a ((k : ℤ) - i).toNat s.toNat hq hlam hdvd ha haq]

private lemma le5_shift_neg (q lam k a : ℕ) (i s : ℤ) (hq : 2 ≤ q) (hlam : 0 < lam)
    (hdvd : lam ∣ q - 1) (ha : 1 ≤ a) (haq : a ≤ q) (hs : s ≤ -2)
    (hrp : ((k : ℤ) - i).toNat = ((k : ℤ) - i + s + 1).toNat + (-s - 2).toNat + 1) :
    2 * lam *
        ∑ t ∈ (Finset.Ico (q ^ ((k : ℤ) - i).toNat) (a * q ^ ((k : ℤ) - i).toNat)).filter
            (fun t => ¬ q ∣ t),
          ((mulPowFloor q t (s + 1) + t) / lam - (mulPowFloor q t s + t) / lam) =
      if ((k : ℤ) - i + s + 1).toNat = 0 then a * (a - 1) * (q - 1) * q ^ (-s - 2).toNat
      else (a ^ 2 - 1) * (q - 1) ^ 2 *
        q ^ ((-s - 2).toNat + 2 * ((k : ℤ) - i + s + 1).toNat - 1) := by
  rw [hrp, Finset.sum_congr rfl (fun t _ => by
      rw [mulPowFloor_of_neg q t (by omega), mulPowFloor_of_neg q t (by omega),
        show (-(s + 1)).toNat = (-s - 2).toNat + 1 by omega,
        show (-s).toNat = (-s - 2).toNat + 2 by omega]),
    le5_nonpos_aux q lam a ((k : ℤ) - i + s + 1).toNat (-s - 2).toNat hq hlam hdvd ha haq]

/-- **Lemma `le5`**, Equation (`1`) (Appendix H, cleared-denominator natural form). -/
theorem le5_eq1_nat (q lam k a : ℕ) (i : ℤ) (hq : 2 ≤ q) (hlam : 0 < lam) (hdvd : lam ∣ q - 1)
    (hk : 1 ≤ k) (ha : 1 ≤ a) (haq : a ≤ q) (hi1 : -(k : ℤ) + 1 ≤ i) (hi2 : i ≤ k) :
    2 * lam *
        ∑ t ∈ (Finset.Ico (q ^ ((k : ℤ) - i).toNat) (a * q ^ ((k : ℤ) - i).toNat)).filter
            (fun t => ¬ q ∣ t),
          ((mulPowFloor q t (2 * i - 1) + t) / lam - (mulPowFloor q t (2 * i - 2) + t) / lam) =
      if -(k : ℤ) + 2 ≤ i ∧ i ≤ (k : ℤ) - 1 then
        (a ^ 2 - 1) * (q - 1) ^ 2 * q ^ (2 * k - 3)
      else a * (a - 1) * (q - 1) * q ^ (2 * k - 2) := by
  rw [show 2 * i - 1 = (2 * i - 2) + 1 by ring]
  rcases le_or_gt 1 i with hipos | hineg
  · rw [le5_shift_pos q lam k a i (2 * i - 2) hq hlam hdvd ha haq (by omega)]
    split_ifs <;> first | (exfalso; omega) | (congr 2; omega)
  · rw [le5_shift_neg q lam k a i (2 * i - 2) hq hlam hdvd ha haq (by omega) (by omega)]
    split_ifs <;> first | (exfalso; omega) | (congr 2; omega)

/-- **Lemma `le5`**, Equation (`1`) (Appendix H, rational form). -/
theorem le5_eq1 (q lam k a : ℕ) (i : ℤ) (hq : 2 ≤ q) (hlam : 0 < lam) (hdvd : lam ∣ q - 1)
    (hk : 1 ≤ k) (ha : 1 ≤ a) (haq : a ≤ q) (hi1 : -(k : ℤ) + 1 ≤ i) (hi2 : i ≤ k) :
    (∑ t ∈ (Finset.Ico (q ^ ((k : ℤ) - i).toNat) (a * q ^ ((k : ℤ) - i).toNat)).filter
        (fun t => ¬ q ∣ t),
        ((((mulPowFloor q t (2 * i - 1) + t) / lam -
          (mulPowFloor q t (2 * i - 2) + t) / lam : ℕ) : ℚ))) =
      if -(k : ℤ) + 2 ≤ i ∧ i ≤ (k : ℤ) - 1 then
        ((a : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ^ 2 * (q : ℚ) ^ (2 * k - 3) / (2 * (lam : ℚ))
      else (a : ℚ) * ((a : ℚ) - 1) * ((q : ℚ) - 1) * (q : ℚ) ^ (2 * k - 2) / (2 * (lam : ℚ)) := by
  rw [← Nat.cast_sum]
  exact le5_cast_rat hq hlam ha (le5_eq1_nat q lam k a i hq hlam hdvd hk ha haq hi1 hi2)

/-- **Lemma `le5`**, Equation (`1.5`) (Appendix H, cleared-denominator natural form). -/
theorem le5_eq15_nat (q lam k a : ℕ) (i : ℤ) (hq : 2 ≤ q) (hlam : 0 < lam) (hdvd : lam ∣ q - 1)
    (hk : 1 ≤ k) (ha : 1 ≤ a) (haq : a ≤ q) (hi1 : -(k : ℤ) ≤ i) (hi2 : i ≤ k) (hi0 : i ≠ 0) :
    2 * lam *
        ∑ t ∈ (Finset.Ico (q ^ ((k : ℤ) - i).toNat) (a * q ^ ((k : ℤ) - i).toNat)).filter
            (fun t => ¬ q ∣ t),
          ((mulPowFloor q t (2 * i) + t) / lam - (mulPowFloor q t (2 * i - 1) + t) / lam) =
      if -(k : ℤ) + 1 ≤ i ∧ i ≤ (k : ℤ) - 1 then
        (a ^ 2 - 1) * (q - 1) ^ 2 * q ^ (2 * k - 2)
      else a * (a - 1) * (q - 1) * q ^ (2 * k - 1) := by
  nth_rw 1 [show 2 * i = (2 * i - 1) + 1 by ring]
  rcases lt_or_gt_of_ne hi0 with hineg | hipos
  · rw [le5_shift_neg q lam k a i (2 * i - 1) hq hlam hdvd ha haq (by omega) (by omega)]
    split_ifs <;> first | (exfalso; omega) | (congr 2; omega)
  · rw [le5_shift_pos q lam k a i (2 * i - 1) hq hlam hdvd ha haq (by omega)]
    split_ifs <;> first | (exfalso; omega) | (congr 2; omega)

/-- **Lemma `le5`**, Equation (`1.5`) (Appendix H, rational form). -/
theorem le5_eq15 (q lam k a : ℕ) (i : ℤ) (hq : 2 ≤ q) (hlam : 0 < lam) (hdvd : lam ∣ q - 1)
    (hk : 1 ≤ k) (ha : 1 ≤ a) (haq : a ≤ q) (hi1 : -(k : ℤ) ≤ i) (hi2 : i ≤ k) (hi0 : i ≠ 0) :
    (∑ t ∈ (Finset.Ico (q ^ ((k : ℤ) - i).toNat) (a * q ^ ((k : ℤ) - i).toNat)).filter
        (fun t => ¬ q ∣ t),
        ((((mulPowFloor q t (2 * i) + t) / lam -
          (mulPowFloor q t (2 * i - 1) + t) / lam : ℕ) : ℚ))) =
      if -(k : ℤ) + 1 ≤ i ∧ i ≤ (k : ℤ) - 1 then
        ((a : ℚ) ^ 2 - 1) * ((q : ℚ) - 1) ^ 2 * (q : ℚ) ^ (2 * k - 2) / (2 * (lam : ℚ))
      else (a : ℚ) * ((a : ℚ) - 1) * ((q : ℚ) - 1) * (q : ℚ) ^ (2 * k - 1) / (2 * (lam : ℚ)) := by
  rw [← Nat.cast_sum]
  exact le5_cast_rat hq hlam ha (le5_eq15_nat q lam k a i hq hlam hdvd hk ha haq hi1 hi2 hi0)

end Papers.arxiv_2510_02020

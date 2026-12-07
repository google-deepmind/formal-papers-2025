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

public import Papers.arxiv_2510_02020.CosetDecomposition

import Mathlib.Tactic

/-!
# Interval Non-Leader and Candidate-Leader Bridges

Formalizes the base-$q$ block perturbation and interval coset-leader / non-leader bridges used in
the Bose-distance and non-narrow-sense theorems (Sections 6 and 8) of Run Zheng, Nung-Sing Sze,
and Zejun Huang, *The dimension and Bose distance of some BCH codes of length
$\frac{q^m-1}{\lambda}$* (`arXiv:2510.02020v2`), under standard Lean axioms.

* **Main declarations**: `not_dvd_mul_of_dvd_sub_one`, `digit_div_mul_pow_add`,
  `isCosetLeader_of_gt_odd`, `isCosetLeader_of_gt_even`, `isCosetLeader_of_ge_even`,
  `not_isCosetLeader_Icc_odd`, `dvd_q_cand_iff_odd`, `isCosetLeader_cand_odd`,
  `not_isCosetLeader_Icc_even_ne`, `dvd_q_cand_iff_even`, `isCosetLeader_cand_even_ne`,
  `not_isCosetLeader_Ico_even_zero`, `mem_H_set_deltaHat_even_zero`, `isCosetLeader_cand_even_zero`.
* **Source correspondence**: Block non-leader and candidate coset-leader bridges for Section 6
  (Theorems `bosth`, `bosth2`) and Section 8 (Theorem `baobao`).
* **Source notes**: None.
-/

@[expose] public section

namespace Papers.arxiv_2510_02020

open Finset

/-! ### Interval non-leader and candidate-leader bridges (Sections 6 & 8) -/

section IntervalBridges

/-- If `lam ∣ q - 1` (`2 ≤ q`) and `q ∤ δ`, then `q ∤ lam * δ`. -/
theorem not_dvd_mul_of_dvd_sub_one {q lam δ : ℕ} (hq : 2 ≤ q) (hlam : lam ∣ q - 1)
    (hnd : ¬ q ∣ δ) : ¬ q ∣ lam * δ := fun hd ↦ hnd ((Nat.coprime_of_dvd fun p hp _ hpl ↦
  hp.not_dvd_one ((Nat.dvd_add_right (hpl.trans hlam)).mp
    (by rwa [Nat.sub_add_cancel (by omega)]))).dvd_of_dvd_mul_left hd)

/-- Replacing the bottom `K` base-`q` digits of `x₀` by `u < q ^ K` leaves high digits unchanged. -/
theorem digit_div_mul_pow_add {q K x₀ u ℓ : ℕ} (hq : 0 < q) (hu : u < q ^ K) :
    digit q ((x₀ / q ^ K) * q ^ K + u) ℓ = if ℓ < K then digit q u ℓ else digit q x₀ ℓ := by
  rw [digit_add_mul_pow hq _ u K ℓ hu]; split_ifs with h
  · rfl
  · simp [digit_def, Nat.div_div_eq_div_mul, ← pow_add, show K + (ℓ - K) = ℓ by omega]

private abbrev blkM (m q j x : ℕ) (r : ℤ) : ℕ :=
  ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) + r).toNat (m / 2 + j + 1), digit q x ℓ * q ^ ℓ

private abbrev blkW (m q j x p : ℕ) (r : ℤ) : ℕ :=
  ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) - r + p).toNat (m / 2 + j + 1),
    digit q x ℓ * q ^ (ℓ - (((m / 2 : ℕ) : ℤ) - r + p).toNat)

private def blkH (m q j x p : ℕ) (r : ℤ) : Prop :=
  4 ≤ m ∧ 2 ≤ q ∧ p = m % 2 ∧ j ≤ (2 * m - 1) / 3 - m / 2 ∧
  -(j : ℤ) + p ≤ r ∧ r ≤ j ∧ q ^ (m / 2 + j) ≤ x ∧ x < q ^ (m / 2 + j + 1) ∧
  ∀ s : ℤ, -(j : ℤ) + p ≤ s → s < r → digit q x (((m / 2 : ℕ) : ℤ) + s).toNat = 0

private lemma blkH_odd {m q j x : ℕ} {r : ℤ} (hm : Odd m) (hm5 : 5 ≤ m) (hq : 2 ≤ q)
    (hj2 : j ≤ (2 * m - 1) / 3 - m / 2) (hr1 : -(j : ℤ) + 1 ≤ r) (hr2 : r ≤ j)
    (hx_lo : q ^ (m / 2 + j) ≤ x) (hx_hi : x < q ^ (m / 2 + j + 1))
    (hr_min : ∀ s : ℤ, -(j : ℤ) + 1 ≤ s → s < r → digit q x (((m / 2 : ℕ) : ℤ) + s).toNat = 0) :
    blkH m q j x 1 r :=
  ⟨by omega, hq, (Nat.odd_iff.mp hm).symm, hj2, hr1, hr2, hx_lo, hx_hi, hr_min⟩

private lemma blkH_even {m q j x : ℕ} {r : ℤ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hj2 : j ≤ (2 * m - 1) / 3 - m / 2) (hr1 : -(j : ℤ) ≤ r) (hr2 : r ≤ j)
    (hx_lo : q ^ (m / 2 + j) ≤ x) (hx_hi : x < q ^ (m / 2 + j + 1))
    (hr_min : ∀ s : ℤ, -(j : ℤ) ≤ s → s < r → digit q x (((m / 2 : ℕ) : ℤ) + s).toNat = 0) :
    blkH m q j x 0 r :=
  ⟨hm4, hq, (Nat.even_iff.mp hm).symm, hj2, by simpa using hr1, hr2, hx_lo, hx_hi,
    fun s hs ↦ hr_min s (by simpa using hs)⟩

private lemma add_lt_pow_succ {q n w k : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hw : w < q ^ n) (hk : k ≤ 2 * (q - 1)) : w + k < q ^ (n + 1) := by
  have hqn : q ≤ q ^ n := Nat.le_self_pow (by omega) q
  rw [pow_succ']
  rcases eq_or_lt_of_le hq with rfl | _
  · omega
  · have := Nat.mul_le_mul_right q (by omega : 2 ≤ q - 1)
    have := Nat.mul_le_mul_left (q - 1) hqn
    have : (q - 1) * q ^ n + q ^ n = q * q ^ n := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    omega

private lemma blkM_eq_and_bounds {m q j x : ℕ} {r : ℤ} (hq : 2 ≤ q)
    (hlo : (((m / 2 : ℕ) : ℤ) + r).toNat ≤ m / 2 + j)
    (hx_lo : q ^ (m / 2 + j) ≤ x) (hx_hi : x < q ^ (m / 2 + j + 1)) :
    let hi := (((m / 2 : ℕ) : ℤ) + r).toNat
    blkM m q j x r = (x / q ^ hi) * q ^ hi ∧ q ^ (m / 2 + j) ≤ blkM m q j x r ∧
      blkM m q j x r + q ^ hi ≤ q ^ (m / 2 + j + 1) := by
  let h := m / 2; let hi := ((h : ℤ) + r).toNat; have hq0 : 0 < q := by omega
  have hM_eq : blkM m q j x r = (x / q ^ hi) * q ^ hi := by
    rw [← sum_digit_Ico_eq_div hq (by omega : hi ≤ h + j + 1) hx_hi, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ℓ hℓ ↦ by
      rw [Finset.mem_Ico] at hℓ; rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hℓ.1]
  refine ⟨hM_eq, ?_, ?_⟩
  · rw [hM_eq, show h + j = (h + j - hi) + hi by omega, pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (pow_pos hq0 _)).mpr
      (by rwa [← pow_add, show h + j - hi + hi = h + j by omega]))
  · rw [hM_eq, ← Nat.succ_mul, show h + j + 1 = (h + j + 1 - hi) + hi by omega, pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.div_lt_iff_lt_mul (pow_pos hq0 _)).mpr
      (by rwa [← pow_add, show h + j + 1 - hi + hi = h + j + 1 by omega]))

private lemma blkW_rew_and_bounds {m q j x p : ℕ} {r : ℤ} (hq : 2 ≤ q)
    (hsub : m / 2 + j + 1 - (((m / 2 : ℕ) : ℤ) - r + p).toNat = (j + r + 1 - p).toNat)
    (hml_pos : 1 ≤ (j + r + 1 - p).toNat) :
    let ms := (((m / 2 : ℕ) : ℤ) - r + p).toNat; let ml := (j + r + 1 - p).toNat
    blkW m q j x p r = ∑ ℓ ∈ Finset.range ml, digit q x (ms + ℓ) * q ^ ℓ ∧
      blkW m q j x p r < q ^ ml ∧ digit q (blkW m q j x p r) 0 = digit q x ms := by
  let h := m / 2; let ms := ((h : ℤ) - r + p).toNat; let ml := (j + r + 1 - p).toNat
  have hW_rew : blkW m q j x p r = ∑ ℓ ∈ Finset.range ml, digit q x (ms + ℓ) * q ^ ℓ := by
    dsimp only [blkW, ms, ml, h]; rw [Finset.sum_Ico_eq_sum_range, hsub]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Nat.add_sub_cancel_left]
  have hsp := sum_digit_coeff_lt hq ml (fun ℓ ↦ digit q x (ms + ℓ))
    (fun _ _ ↦ digit_lt (by omega) x _)
  have hd := hsp.2 0; rw [← hW_rew, ite_eq_left_iff.mpr (by omega)] at hd
  exact ⟨hW_rew, hW_rew ▸ hsp.1, by simpa [ms, h] using hd⟩

private lemma block_decomp {m q j x p : ℕ} {r : ℤ} (hb : blkH m q j x p r) :
    blkM m q j x r = (x / q ^ (((m / 2 : ℕ) : ℤ) + r).toNat) *
        q ^ (((m / 2 : ℕ) : ℤ) + r).toNat ∧
      q ^ (m / 2 + j) ≤ blkM m q j x r ∧
      blkM m q j x r + q ^ (((m / 2 : ℕ) : ℤ) + r).toNat ≤ q ^ (m / 2 + j + 1) ∧
      x = blkM m q j x r + ∑ ℓ ∈ Finset.range (m / 2 - j + p), digit q x ℓ * q ^ ℓ ∧
      ∑ ℓ ∈ Finset.range (m / 2 - j + p), digit q x ℓ * q ^ ℓ < q ^ (m / 2 - j + p) ∧
      blkW m q j x p r < q ^ (j + r + 1 - p).toNat ∧
      digit q (blkW m q j x p r) 0 = digit q x (((m / 2 : ℕ) : ℤ) - r + p).toNat ∧
      ∀ ℓ ∈ Finset.Ico (m / 2 - j + p) (((m / 2 : ℕ) : ℤ) + r).toNat, digit q x ℓ = 0 := by
  rcases hb with ⟨hm4, hq, hp, hj_hi, hr_lo, hr_hi, hx_lo, hx_hi, hr_min⟩
  let h := m / 2; let lo := h - j + p; let hi := ((h : ℤ) + r).toNat
  have hm_eq : m = 2 * h + p := by omega
  have h3j : 3 * j ≤ h + 2 * p - 1 := by omega
  obtain ⟨hM_eq, hM_lo, hM_hi⟩ := blkM_eq_and_bounds (r := r) hq (by omega) hx_lo hx_hi
  have hz : ∀ ℓ ∈ Finset.Ico lo hi, digit q x ℓ = 0 := fun ℓ hℓ ↦ by
    rw [Finset.mem_Ico] at hℓ
    have h1 := hr_min ((ℓ : ℤ) - h) (by omega) (by omega)
    rwa [show (((m / 2 : ℕ) : ℤ) + ((ℓ : ℤ) - h)).toNat = ℓ by omega] at h1
  have hx_eq : x = blkM m q j x r + ∑ ℓ ∈ Finset.range lo, digit q x ℓ * q ^ ℓ := by
    have hL : ∑ ℓ ∈ Finset.range lo, digit q x ℓ * q ^ ℓ = x % q ^ hi := by
      rw [← sum_digit_mul_pow hq hi x, sum_digit_range_eq_of_zero (by omega : lo ≤ hi) hz]
    rw [hM_eq, hL, mul_comm (x / q ^ hi)]; exact (Nat.div_add_mod x (q ^ hi)).symm
  obtain ⟨_, hW_lt, hW_d0⟩ := blkW_rew_and_bounds (m := m) (q := q) (j := j) (x := x) (p := p)
    (r := r) hq (by omega) (by omega)
  exact ⟨hM_eq, hM_lo, hM_hi, hx_eq,
    (sum_digit_coeff_lt hq lo (digit q x) (fun _ _ ↦ digit_lt (by omega) x _)).1, hW_lt, hW_d0, hz⟩

private lemma block_perturb_digits {m q j x u p : ℕ} {r : ℤ} (hb : blkH m q j x p r)
    (hr_pos : 0 < digit q x (((m / 2 : ℕ) : ℤ) + r).toNat) (hu : u < q ^ (m / 2 - j + p)) :
    let h := m / 2; let lo := h - j + p; let hi := ((h : ℤ) + r).toNat
    let ms := ((h : ℤ) - r + p).toNat; let ml := (j + r + 1 - p).toNat
    let y := blkM m q j x r + u
    q ^ (h + j) ≤ y ∧ y < q ^ (h + j + 1) ∧
      (∀ ℓ, digit q y ℓ = if ℓ < hi then digit q u ℓ else digit q x ℓ) ∧
      0 < digit q y hi ∧ (∀ ℓ ∈ Finset.Ico lo hi, digit q y ℓ = 0) ∧
      (∀ s : ℤ, -(j : ℤ) + p ≤ s → s < r → digit q y ((h : ℤ) + s).toNat = 0) ∧
      ∑ ℓ ∈ Finset.range lo, digit q y ℓ * q ^ ℓ = u ∧
      ∑ ℓ ∈ Finset.range ml, digit q y (ms + ℓ) * q ^ ℓ = blkW m q j x p r := by
  have hb' := hb; rcases hb with ⟨hm4, hq, hp, hj_hi, hr_lo, hr_hi, _, _, _⟩
  let h := m / 2; let lo := h - j + p; let hi := ((h : ℤ) + r).toNat
  let ms := ((h : ℤ) - r + p).toNat; let ml := (j + r + 1 - p).toNat
  let y := blkM m q j x r + u; have hq0 : 0 < q := by omega
  have hm_eq : m = 2 * h + p := by omega
  have h3j : 3 * j ≤ h + 2 * p - 1 := by omega
  obtain ⟨hM_eq, hM_lo, hM_hi, _, _, _, _, hz⟩ := block_decomp hb'
  have hu_hi : u < q ^ hi := lt_of_lt_of_le hu (Nat.pow_le_pow_right hq0 (by omega))
  have hdig : ∀ ℓ, digit q y ℓ = if ℓ < hi then digit q u ℓ else digit q x ℓ := fun ℓ ↦ by
    dsimp only [y]; rw [hM_eq]; exact digit_div_mul_pow_add hq0 hu_hi
  have hyz : ∀ ℓ ∈ Finset.Ico lo hi, digit q y ℓ = 0 := fun ℓ hℓ ↦ by
    rw [Finset.mem_Ico] at hℓ; rw [hdig, ite_eq_left_iff.mpr (by omega)]
    exact digit_eq_zero_of_lt (lt_of_lt_of_le hu (Nat.pow_le_pow_right hq0 hℓ.1))
  have hy_low : ∑ ℓ ∈ Finset.range lo, digit q y ℓ * q ^ ℓ = u := by
    rw [Finset.sum_congr rfl (fun ℓ hℓ ↦ by
      rw [hdig, ite_eq_left_iff.mpr (by rw [Finset.mem_range] at hℓ; omega)]),
      sum_digit_mul_pow_eq_self hq hu]
  have hy_mir : ∑ ℓ ∈ Finset.range ml, digit q y (ms + ℓ) * q ^ ℓ = blkW m q j x p r := by
    have hyW : ∑ ℓ ∈ Finset.Ico ms (h + j + 1), digit q y ℓ * q ^ (ℓ - ms) = blkW m q j x p r :=
      Finset.sum_congr rfl fun ℓ hℓ ↦ by
        rw [Finset.mem_Ico] at hℓ; by_cases hlt : ℓ < hi
        · rw [hyz ℓ (Finset.mem_Ico.mpr ⟨by omega, hlt⟩), hz ℓ (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)]
        · rw [hdig, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hlt)]
    rw [← hyW, Finset.sum_Ico_eq_sum_range, show h + j + 1 - ms = ml by omega]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Nat.add_sub_cancel_left]
  exact ⟨le_trans hM_lo (Nat.le_add_right _ _), lt_of_lt_of_le (Nat.add_lt_add_left hu_hi _) hM_hi,
    hdig, by rw [hdig, ite_eq_right_iff.mpr (by omega)]; exact hr_pos, hyz,
    fun s hs1 hs2 ↦ hyz _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), hy_low, hy_mir⟩

private lemma block_interval_not_leader {m q j x a p : ℕ} {r : ℤ} [NeZero (q ^ m - 1)]
    (hb : blkH m q j x p r) (hj_lo : p ≤ j)
    (hr_pos : 0 < digit q x (((m / 2 : ℕ) : ℤ) + r).toNat)
    (ha_lo : x ≤ a) (ha_hi : a ≤ blkM m q j x r + blkW m q j x p r)
    (ha_lt : p = 0 ∧ r = 0 → a < blkM m q j x r + blkW m q j x p r) :
    ¬ IsCosetLeader (q ^ m - 1) q a := by
  have hb' := hb; rcases hb with ⟨hm4, hq, hp, hj_hi, hr_lo, hr_hi, _, _, _⟩
  let h := m / 2; let lo := h - j + p; let hi := ((h : ℤ) + r).toNat
  let ms := ((h : ℤ) - r + p).toNat; let ml := (j + r + 1 - p).toNat
  have hq0 : 0 < q := by omega
  have hm_eq : m = 2 * h + p := by omega
  have h3j : 3 * j ≤ h + 2 * p - 1 := by omega
  have hml_lo : ml ≤ lo := by omega
  obtain ⟨_, _, _, hx_eq, _, hW_lt, _, _⟩ := block_decomp hb'
  have hMa : blkM m q j x r ≤ a :=
    le_trans (by (conv_rhs => rw [hx_eq]); exact Nat.le_add_right _ _) ha_lo
  set u := a - blkM m q j x r
  have hu_le : u ≤ blkW m q j x p r := by omega
  have hu_mir : u < q ^ ml := lt_of_le_of_lt hu_le hW_lt
  obtain ⟨hy_lo, hy_hi, hdig, hhi_pos, hyz, _, _, hy_mir⟩ := block_perturb_digits hb' hr_pos
    (lt_of_lt_of_le hu_mir (Nat.pow_le_pow_right hq0 hml_lo))
  rw [← Nat.add_sub_of_le hMa]; set y := blkM m q j x r + u
  by_cases hd : q ∣ y
  · exact not_isCosetLeader_of_dvd (by omega) (coprime_pow_sub_one (by omega) hq)
      (le_trans (Nat.one_le_pow _ _ hq0) hy_lo) hd
  · have hy_low_mir : ∑ ℓ ∈ Finset.range ml, digit q y ℓ * q ^ ℓ = u := by
      rw [Finset.sum_congr rfl (fun ℓ hℓ ↦ by
        rw [hdig, ite_eq_left_iff.mpr (by rw [Finset.mem_range] at hℓ; omega)]),
        sum_digit_mul_pow_eq_self hq hu_mir]
    have hy_zero : ∀ ℓ ∈ Finset.Ico ml hi, digit q y ℓ = 0 := fun ℓ hℓ ↦ by
      rw [Finset.mem_Ico] at hℓ; by_cases hlt : ℓ < lo
      · rw [hdig, ite_eq_left_iff.mpr (by omega)]
        exact digit_eq_zero_of_lt (lt_of_lt_of_le hu_mir (Nat.pow_le_pow_right hq0 hℓ.1))
      · exact hyz ℓ (Finset.mem_Ico.mpr ⟨not_lt.mp hlt, hℓ.2⟩)
    have hblk : isShiftBlock m q j r y := by
      refine ⟨hy_lo, hy_hi, hhi_pos, ?_, not_dvd_iff_digit_zero_pos.mp hd,
        fun ℓ hℓ ↦ hy_zero ℓ (by rwa [← hp] at hℓ)⟩
      rw [← hp]; change ∑ ℓ ∈ Finset.range ml, digit q y ℓ * q ^ ℓ ≤
        ∑ ℓ ∈ Finset.range ml, digit q y (ms + ℓ) * q ^ ℓ
      rw [hy_low_mir, hy_mir]; exact hu_le
    rcases shift_block_mem_S_or_H hm4 hq (by rw [← hp]; exact hj_lo) hj_hi
        (by rw [show (m : ℤ) % 2 = p by omega]; exact hr_lo) hr_hi hblk with hyS | ⟨hp0, hr0, hyH⟩
    · exact not_isCosetLeader_of_mem_S_set hyS
    · have hcorr := (mem_H_set_iff (Nat.even_iff.mpr hp0) hm4 hq hj_hi
        (Finset.mem_Ico.mpr ⟨hy_lo, hy_hi⟩)).mp hyH
      have heq_sums : u = blkW m q j x p r := by
        rw [← hy_low_mir, ← hy_mir]; exact Finset.sum_congr rfl fun ℓ hℓ ↦ by
          rw [Finset.mem_range] at hℓ
          rw [show ms + ℓ = h + ℓ by omega, hcorr.2.2.2 ℓ (Finset.mem_range.mpr (by omega))]
      have hult := ha_lt ⟨hp.trans hp0, hr0⟩; omega

private lemma block_perturb_leader {m q j x u p : ℕ} {r : ℤ}
    (hb : blkH m q j x p r) (hj_lo : p ≤ j)
    (hr_pos : 0 < digit q x (((m / 2 : ℕ) : ℤ) + r).toNat)
    (hu_gt : blkW m q j x p r < u) (hu_lt : u < q ^ (m / 2 - j + p))
    (hnd : ¬ q ∣ blkM m q j x r + u) :
    IsCosetLeader (q ^ m - 1) q (blkM m q j x r + u) ∧
      #(ZMod.cyclotomicCoset (q ^ m - 1) q (((blkM m q j x r + u : ℕ) : ZMod (q ^ m - 1)))) =
        m := by
  have hb' := hb; rcases hb with ⟨hm4, hq, hp, hj_hi, hr_lo, hr_hi, _, _, _⟩
  let h := m / 2; let y := blkM m q j x r + u; have hq0 : 0 < q := by omega
  have hm_eq : m = 2 * h + p := by omega
  have h3j : 3 * j ≤ h + 2 * p - 1 := by omega
  obtain ⟨hy_lo, hy_hi, _, hy_hi_pos, _, hy_min, hy_low, hy_mir⟩ :=
    block_perturb_digits hb' hr_pos hu_lt
  have hy1 : 1 ≤ y := le_trans (Nat.one_le_pow _ _ hq0) hy_lo
  have hy_lt3 : y < q ^ (m - m / 3) := lt_of_lt_of_le hy_hi (Nat.pow_le_pow_right hq0 (by omega))
  have hy_mem : y ∈ Finset.Ico (q ^ (h + j)) (q ^ (h + j + 1)) := Finset.mem_Ico.mpr ⟨hy_lo, hy_hi⟩
  have heq_idx : ∀ {i : ℤ}, -(j : ℤ) + p ≤ i → i ≤ j →
      0 < digit q y ((h : ℤ) + i).toNat →
      (∀ s : ℤ, -(j : ℤ) + p ≤ s → s < i → digit q y ((h : ℤ) + s).toNat = 0) → i = r := by
    intro i hi1 hi2 hip hmin; rcases lt_trichotomy i r with hlt | rfl | hgt
    · exact absurd hip (by rw [hy_min i hi1 hlt]; simp)
    · rfl
    · exact absurd hy_hi_pos (by rw [hmin r hr_lo hgt]; simp)
  rcases show p = 0 ∨ p = 1 by omega with rfl | rfl
  · have hm_even : Even m := Nat.even_iff.mpr hp.symm
    refine isCosetLeader_and_card_of_not_mem_SH_even hm_even hm4 hq hy1 hy_lt3 hnd fun hySH ↦ ?_
    have hsh := Finset.mem_inter.mpr ⟨hySH, hy_mem⟩
    rw [SH_inter_Ico_eq_biUnion_BkSet hm_even hm4 hq hj_hi, Finset.mem_biUnion] at hsh
    rcases hsh with ⟨i, hi_mem, hyB⟩; rw [Finset.mem_Icc] at hi_mem
    have hir : i = r := heq_idx (by omega) hi_mem.2 (Finset.mem_filter.mp hyB).2.1
      (fun s hs1 hs2 ↦ mem_BkSet_min_index hm_even hm4 hj_hi hi_mem.1 hi_mem.2 hyB
        (by simpa only [Nat.cast_zero, add_zero] using hs1) hs2)
    have hle := sum_low_le_high_of_mem_BkSet hm_even hm4 hj_hi (by omega) hr_hi (hir ▸ hyB)
    simp only [Nat.cast_zero, add_zero, sub_zero] at hy_low hy_mir hu_gt
    rw [hy_low, Finset.sum_Ico_eq_sum_range,
      show h + j + 1 - ((h : ℤ) - r).toNat = (j + r + 1).toNat by omega] at hle
    exact absurd (le_trans hle (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by
      rw [Nat.add_sub_cancel_left]))) (not_le.mpr (hy_mir ▸ hu_gt))
  · have hm_odd : Odd m := Nat.odd_iff.mpr hp.symm
    refine isCosetLeader_and_card_of_not_mem_SH_odd hm_odd (by omega) hq hy1 hy_lt3 hnd fun hyS ↦ ?_
    have hs := Finset.mem_inter.mpr ⟨hyS, hy_mem⟩
    rw [S_inter_Ico_eq_biUnion_AkSet hm_odd (by omega) hq hj_lo hj_hi, Finset.mem_biUnion] at hs
    rcases hs with ⟨i, hi_mem, hyA⟩; rw [Finset.mem_Icc] at hi_mem
    have hir : i = r := heq_idx hi_mem.1 hi_mem.2 (Finset.mem_filter.mp hyA).2.1
      (fun s hs1 hs2 ↦ mem_AkSet_min_index (by omega) hj_lo hj_hi hi_mem.1 hi_mem.2 hyA hs1 hs2)
    have hle := sum_low_le_high_of_mem_AkSet (by omega) hj_lo hj_hi (by omega) hr_hi (hir ▸ hyA)
    simp only [Nat.cast_one] at hy_mir hu_gt
    rw [hy_low, Finset.sum_Ico_eq_sum_range,
      show h + j + 1 - ((h : ℤ) - r + 1).toNat = (j + r + 1 - 1).toNat by omega] at hle
    exact absurd (le_trans hle (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by
      rw [Nat.add_sub_cancel_left]))) (not_le.mpr (hy_mir ▸ hu_gt))

private lemma block_even_zero_H_set {m q j x : ℕ} [NeZero (q ^ m - 1)] (hm : Even m)
    (hm4 : 4 ≤ m) (hq : 2 ≤ q) (hj_hi : j ≤ (2 * m - 1) / 3 - m / 2)
    (hx_lo : q ^ (m / 2 + j) ≤ x) (hx_hi : x < q ^ (m / 2 + j + 1))
    (hr_pos : 0 < digit q x (m / 2)) :
    let h := m / 2
    let M := ∑ ℓ ∈ Finset.Ico h (h + j + 1), digit q x ℓ * q ^ ℓ
    let W := ∑ ℓ ∈ Finset.Ico h (h + j + 1), digit q x ℓ * q ^ (ℓ - h)
    (M + W) ∈ H_set m q ∧ IsCosetLeader (q ^ m - 1) q (M + W) := by
  let h := m / 2
  let M := ∑ ℓ ∈ Finset.Ico h (h + j + 1), digit q x ℓ * q ^ ℓ
  let W := ∑ ℓ ∈ Finset.Ico h (h + j + 1), digit q x ℓ * q ^ (ℓ - h)
  have hq0 : 0 < q := by omega
  have hp : m % 2 = 0 := Nat.even_iff.mp hm
  have h3j : 3 * j ≤ h - 1 := by omega
  obtain ⟨hM_eq, hM_lo, hM_hi⟩ :=
    blkM_eq_and_bounds (m := m) (q := q) (j := j) (x := x) (r := 0) hq (by omega) hx_lo hx_hi
  obtain ⟨hW_rew, hW_lt, _⟩ := blkW_rew_and_bounds (m := m) (q := q) (j := j) (x := x)
    (p := 0) (r := 0) hq (by omega) (by omega)
  dsimp only [blkM, blkW] at hM_eq hM_lo hM_hi hW_rew hW_lt
  simp only [Nat.cast_zero, add_zero, sub_zero, Int.toNat_natCast]
    at hM_eq hM_lo hM_hi hW_rew hW_lt
  rw [show (↑j + 1 : ℤ).toNat = j + 1 by omega] at hW_rew hW_lt
  have hW_lt_h : W < q ^ h := lt_of_lt_of_le hW_lt (Nat.pow_le_pow_right hq0 (by omega))
  have hy_mem : M + W ∈ Finset.Ico (q ^ (h + j)) (q ^ (h + j + 1)) :=
    Finset.mem_Ico.mpr ⟨le_trans hM_lo (Nat.le_add_right _ _),
      lt_of_lt_of_le (Nat.add_lt_add_left hW_lt_h _) hM_hi⟩
  have hdig : ∀ ℓ, digit q (M + W) ℓ = if ℓ < h then digit q W ℓ else digit q x ℓ :=
    fun ℓ ↦ by rw [show M = x / q ^ h * q ^ h from hM_eq]; exact digit_div_mul_pow_add hq0 hW_lt_h
  have hW_dig : ∀ ℓ, digit q W ℓ = if ℓ < j + 1 then digit q x (h + ℓ) else 0 := by
    rw [show W = ∑ ℓ ∈ Finset.range (j + 1), digit q x (h + ℓ) * q ^ ℓ from hW_rew]
    exact (sum_digit_coeff_lt hq (j + 1) (fun ℓ ↦ digit q x (h + ℓ)) (fun _ _ ↦ digit_lt hq0 x _)).2
  have hH := (mem_H_set_iff hm hm4 hq hj_hi hy_mem).mpr ⟨
    by rw [hdig, ite_eq_left_iff.mpr (by omega), hW_dig, ite_eq_left_iff.mpr (by omega)]
       simpa using hr_pos,
    by rw [hdig, ite_eq_left_iff.mpr (by omega), hW_dig, ite_eq_left_iff.mpr (by omega)]
       exact digit_top_pos_of_mem_Ico hq hx_lo hx_hi,
    fun ℓ hℓ ↦ by
      rw [Finset.mem_Ico] at hℓ
      rw [hdig, ite_eq_left_iff.mpr (by omega), hW_dig, ite_eq_right_iff.mpr (by omega)],
    fun ℓ hℓ ↦ by
      rw [Finset.mem_range] at hℓ
      rw [hdig, ite_eq_right_iff.mpr (by omega), hdig, ite_eq_left_iff.mpr (by omega), hW_dig,
        ite_eq_left_iff.mpr (by omega)]⟩
  exact ⟨hH, (mem_H_set.mp hH).2.2.1⟩

private lemma block_cand_dvd_iff {m q lam j x p : ℕ} {r : ℤ} (hb : blkH m q j x p r)
    (hlam1 : 1 ≤ lam) (hlam_dvd : lam ∣ q - 1) :
    let x_hat := blkM m q j x r + blkW m q j x p r
    q ∣ lam * (x_hat / lam + 1) ↔
      (digit q x (((m / 2 : ℕ) : ℤ) - r + p).toNat : ℤ) + lam - q = (x_hat : ℤ) % lam := by
  have hb' := hb; rcases hb with ⟨hm4, hq, hp, hj_hi, hr_lo, hr_hi, _, _, _⟩
  let h := m / 2; let ms := ((h : ℤ) - r + p).toNat
  let x_hat := blkM m q j x r + blkW m q j x p r; let c := lam * (x_hat / lam + 1)
  have hq0 : 0 < q := by omega
  have hm_eq : m = 2 * h + p := by omega
  have h3j : 3 * j ≤ h + 2 * p - 1 := by omega
  have hlam_lt : lam < q := Nat.lt_of_le_of_lt (Nat.le_of_dvd (by omega) hlam_dvd) (by omega)
  obtain ⟨hM_eq, _, _, _, _, _, hW_d0, _⟩ := block_decomp hb'
  have hd0_lt : digit q x ms < q := digit_lt hq0 x ms
  have hW_mod : blkW m q j x p r = q * (blkW m q j x p r / q) + digit q x ms := by
    have h1 := (Nat.div_add_mod (blkW m q j x p r) q).symm
    rwa [← show digit q (blkW m q j x p r) 0 = blkW m q j x p r % q by simp only [digit_zero_eq],
      hW_d0] at h1
  obtain ⟨kM, hkM⟩ : q ∣ blkM m q j x r := by
    rw [hM_eq, show (((m / 2 : ℕ) : ℤ) + r).toNat = (((m / 2 : ℕ) : ℤ) + r).toNat - 1 + 1 by
      have : 1 ≤ (((m / 2 : ℕ) : ℤ) + r).toNat := by omega
      omega, pow_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hrem_lt : x_hat % lam < lam := Nat.mod_lt _ hlam1
  have hc_sum : c = q * (kM + blkW m q j x p r / q) + (digit q x ms + lam - x_hat % lam) := by
    have h1 : c + x_hat % lam = x_hat + lam := by
      dsimp only [c]; rw [mul_add, mul_one, add_right_comm, Nat.div_add_mod]
    have hx : x_hat = q * (kM + blkW m q j x p r / q) + digit q x ms := by
      dsimp only [x_hat]; (conv_lhs => rw [hkM, hW_mod]); ring
    zify [hrem_lt.le, show x_hat % lam ≤ digit q x ms + lam by omega]
    have : (c : ℤ) + (x_hat % lam : ℕ) = (x_hat : ℤ) + lam := by exact_mod_cast h1
    have : (x_hat : ℤ) = (q : ℤ) * (kM + blkW m q j x p r / q : ℕ) + digit q x ms := by
      exact_mod_cast hx
    linarith
  have hzm : (x_hat : ℤ) % (lam : ℤ) = ((x_hat % lam : ℕ) : ℤ) := by
    have h1 : (x_hat : ℤ) = ((x_hat % lam : ℕ) : ℤ) + (lam : ℤ) * (x_hat / lam : ℤ) := by
      exact_mod_cast (Nat.div_add_mod x_hat lam).symm.trans (by ring)
    rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hrem_lt)]
  change q ∣ c ↔ _; rw [hc_sum, Nat.dvd_add_right (dvd_mul_right _ _)]
  dsimp only [ms, h, x_hat] at hrem_lt hd0_lt ⊢
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun heq ↦ ?_⟩
  · have ht0 : 1 ≤ t := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ht; omega
    have hsub : digit q x (((m / 2 : ℕ) : ℤ) - r + p).toNat + lam -
        (blkM m q j x r + blkW m q j x p r) % lam < 2 * q := by omega
    have ht1 : t = 1 := by nlinarith
    subst ht1; rw [hzm]; dsimp only [x_hat]; omega
  · rw [hzm] at heq; dsimp only [x_hat] at heq
    rw [show digit q x (((m / 2 : ℕ) : ℤ) - r + p).toNat + lam -
      (blkM m q j x r + blkW m q j x p r) % lam = q by omega]

/-- Candidate coset-leader property for `c = lam * (deltaHat / lam + 1)` modulo `q^m - 1`. -/
abbrev CandLeaderSpec (m q lam deltaHat : ℕ) : Prop :=
  let c := lam * (deltaHat / lam + 1)
  (¬ q ∣ c → IsCosetLeader (q ^ m - 1) q c ∧
    #(ZMod.cyclotomicCoset (q ^ m - 1) q (c : ZMod (q ^ m - 1))) = m) ∧
  (q ∣ c → ¬ IsCosetLeader (q ^ m - 1) q c ∧
    IsCosetLeader (q ^ m - 1) q (c + lam) ∧
    #(ZMod.cyclotomicCoset (q ^ m - 1) q ((c + lam : ℕ) : ZMod (q ^ m - 1))) = m)

private lemma block_cand_leader {m q lam j x p : ℕ} {r : ℤ} [NeZero (q ^ m - 1)]
    (hb : blkH m q j x p r) (hlam1 : 1 ≤ lam) (hlam_dvd : lam ∣ q - 1) (hj_lo : p ≤ j)
    (hr_pos : 0 < digit q x (((m / 2 : ℕ) : ℤ) + r).toNat) :
    CandLeaderSpec m q lam (blkM m q j x r + blkW m q j x p r) := by
  dsimp only [CandLeaderSpec]
  have hb' := hb; rcases hb with ⟨hm4, hq, hp, hj_hi, hr_lo, hr_hi, _, _, _⟩
  let h := m / 2; let lo := h - j + p; let ms := ((h : ℤ) - r + p).toNat
  let ml := (j + r + 1 - p).toNat; let x_hat := blkM m q j x r + blkW m q j x p r
  let c := lam * (x_hat / lam + 1); have hq0 : 0 < q := by omega
  have hm_eq : m = 2 * h + p := by omega
  have h3j : 3 * j ≤ h + 2 * p - 1 := by omega
  have hml_lo : ml ≤ lo := by omega
  have hlam_lt : lam < q := Nat.lt_of_le_of_lt (Nat.le_of_dvd (by omega) hlam_dvd) (by omega)
  obtain ⟨_, hM_lo, _, _, _, hW_lt, hW_d0, hz⟩ := block_decomp hb'
  have hdvd_iff := block_cand_dvd_iff hb' hlam1 hlam_dvd
  have hrem_lt : x_hat % lam < lam := Nat.mod_lt _ hlam1
  let u1 := blkW m q j x p r + (lam - x_hat % lam)
  have hc_eq : c = blkM m q j x r + u1 := by
    have h1 : c + x_hat % lam = blkM m q j x r + blkW m q j x p r + lam := by
      dsimp only [c, x_hat]; rw [mul_add, mul_one, add_right_comm, Nat.div_add_mod]
    dsimp only [u1]; zify [hrem_lt.le] at h1 ⊢; linarith
  have hu1_gt : blkW m q j x p r < u1 := lt_add_of_pos_right _ (Nat.sub_pos_of_lt hrem_lt)
  have hu1_low : u1 < q ^ lo := by
    rcases le_or_gt r 0 with hr0 | hrpos
    · exact lt_of_lt_of_le (add_lt_pow_succ hq (by omega) hW_lt (by omega))
        (Nat.pow_le_pow_right hq0 (by omega))
    · obtain ⟨kW, hkW⟩ : q ∣ blkW m q j x p r := Nat.dvd_of_mod_eq_zero (by
        rw [← digit_zero_eq q (blkW m q j x p r), hW_d0,
          hz ms (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)])
      have hqm : q ^ ml = q * q ^ (ml - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ ml)]
      have hW_plus_q : blkW m q j x p r + q ≤ q ^ ml := by
        rw [hkW, hqm, ← Nat.mul_succ]
        exact Nat.mul_le_mul_left q (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_eq (hkW ▸ hW_lt) hqm))
      exact lt_of_lt_of_le (by dsimp only [u1]; omega)
        (le_trans hW_plus_q (Nat.pow_le_pow_right hq0 hml_lo))
  refine ⟨fun hnd ↦ ?_, fun hd ↦ ?_⟩
  · have hres := block_perturb_leader hb' hj_lo hr_pos hu1_gt hu1_low (hc_eq ▸ hnd)
    change _ ∧ _; rw [show lam * ((blkM m q j x r + blkW m q j x p r) / lam + 1) =
      blkM m q j x r + u1 from hc_eq]; exact hres
  · have hnot_lead : ¬ IsCosetLeader (q ^ m - 1) q c := not_isCosetLeader_of_dvd (by omega)
      (coprime_pow_sub_one (by omega) hq) (le_trans (Nat.one_le_pow _ _ hq0)
        (hc_eq ▸ le_trans hM_lo (Nat.le_add_right _ _))) hd
    have hr0 : r ≤ 0 := by_contra fun hgt ↦ by
      have hd0 := hz ms (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      have heq := hdvd_iff.mp hd; rw [hd0] at heq; omega
    let u2 := u1 + lam; have hc2_eq : c + lam = blkM m q j x r + u2 := by rw [hc_eq, add_assoc]
    have hu2_low : u2 < q ^ lo := lt_of_lt_of_le
      (show u2 = blkW m q j x p r + (lam - x_hat % lam + lam) by dsimp only [u2, u1]; omega ▸
        add_lt_pow_succ hq (by omega) hW_lt (by omega)) (Nat.pow_le_pow_right hq0 (by omega))
    have hnd2 : ¬ q ∣ blkM m q j x r + u2 := fun hd2 ↦ absurd (Nat.le_of_dvd hlam1
      ((Nat.dvd_add_right hd).mp (hc2_eq.symm ▸ hd2))) (not_le.mpr hlam_lt)
    have hres := block_perturb_leader hb' hj_lo hr_pos
      (lt_trans hu1_gt (lt_add_of_pos_right u1 hlam1)) hu2_low hnd2
    change _ ∧ _; rw [show lam * ((blkM m q j x r + blkW m q j x p r) / lam + 1) + lam =
      blkM m q j x r + u2 from hc2_eq]; exact ⟨hnot_lead, hres⟩

/-- **Odd `>` leader bridge** (Sections 6 & 8): for odd `m ≥ 5`, `x ∈ [q^(h+j), q^(h+j+1))` with
`q ∤ x` and `W < L` is a coset leader modulo `q^m - 1` of coset cardinality `m`. -/
theorem isCosetLeader_of_gt_odd {m q j x : ℕ} {r : ℤ} (hm : Odd m) (hm5 : 5 ≤ m) (hq : 2 ≤ q)
    (hj1 : 1 ≤ j) (hj2 : j ≤ (2 * m - 1) / 3 - m / 2) (hr1 : -(j : ℤ) + 1 ≤ r) (hr2 : r ≤ j)
    (hx_lo : q ^ (m / 2 + j) ≤ x) (hx_hi : x < q ^ (m / 2 + j + 1)) (hnd : ¬ q ∣ x)
    (hr_pos : 0 < digit q x (((m / 2 : ℕ) : ℤ) + r).toNat)
    (hr_min : ∀ s : ℤ, -(j : ℤ) + 1 ≤ s → s < r → digit q x (((m / 2 : ℕ) : ℤ) + s).toNat = 0)
    (hgt : ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) - r + 1).toNat (m / 2 + j + 1),
        digit q x ℓ * q ^ (ℓ - (((m / 2 : ℕ) : ℤ) - r + 1).toNat) <
      ∑ ℓ ∈ Finset.range (m / 2 - j + 1), digit q x ℓ * q ^ ℓ) :
    IsCosetLeader (q ^ m - 1) q x ∧
      #(ZMod.cyclotomicCoset (q ^ m - 1) q (x : ZMod (q ^ m - 1))) = m := by
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos hm.pos hq).ne'⟩
  have hb := blkH_odd hm hm5 hq hj2 hr1 hr2 hx_lo hx_hi hr_min
  obtain ⟨_, _, _, hx_eq, hL_lt, _, _, _⟩ := block_decomp hb
  have hres := block_perturb_leader hb hj1 hr_pos
    (by dsimp only [blkW]; simpa only [Nat.cast_one] using hgt) hL_lt (by rw [← hx_eq]; exact hnd)
  rwa [← hx_eq] at hres

/-- **Even `>` leader bridge** (Sections 6 & 8): for even `m ≥ 4`, `x ∈ [q^(h+j), q^(h+j+1))` with
`q ∤ x` and `W < L` is a coset leader modulo `q^m - 1` of coset cardinality `m`. -/
theorem isCosetLeader_of_gt_even {m q j x : ℕ} {r : ℤ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hj2 : j ≤ (2 * m - 1) / 3 - m / 2) (hr1 : -(j : ℤ) ≤ r) (hr2 : r ≤ j)
    (hx_lo : q ^ (m / 2 + j) ≤ x) (hx_hi : x < q ^ (m / 2 + j + 1)) (hnd : ¬ q ∣ x)
    (hr_pos : 0 < digit q x (((m / 2 : ℕ) : ℤ) + r).toNat)
    (hr_min : ∀ s : ℤ, -(j : ℤ) ≤ s → s < r → digit q x (((m / 2 : ℕ) : ℤ) + s).toNat = 0)
    (hgt : ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) - r).toNat (m / 2 + j + 1),
        digit q x ℓ * q ^ (ℓ - (((m / 2 : ℕ) : ℤ) - r).toNat) <
      ∑ ℓ ∈ Finset.range (m / 2 - j), digit q x ℓ * q ^ ℓ) :
    IsCosetLeader (q ^ m - 1) q x ∧
      #(ZMod.cyclotomicCoset (q ^ m - 1) q (x : ZMod (q ^ m - 1))) = m := by
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos (by omega) hq).ne'⟩
  have hb := blkH_even hm hm4 hq hj2 hr1 hr2 hx_lo hx_hi hr_min
  obtain ⟨_, _, _, hx_eq, hL_lt, _, _, _⟩ := block_decomp hb
  have hres := block_perturb_leader hb (Nat.zero_le j) hr_pos
    (by dsimp only [blkW]; simpa only [Nat.cast_zero, add_zero] using hgt) hL_lt
    (by rw [← hx_eq]; exact hnd)
  rwa [← hx_eq] at hres

/-- **Even `≥` leader bridge** (Section 6, Theorem `bosth2` for `r = 0`). -/
theorem isCosetLeader_of_ge_even {m q j x : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hj2 : j ≤ (2 * m - 1) / 3 - m / 2)
    (hx_lo : q ^ (m / 2 + j) ≤ x) (hx_hi : x < q ^ (m / 2 + j + 1)) (hnd : ¬ q ∣ x)
    (hr_pos : 0 < digit q x (m / 2))
    (hr_min : ∀ s : ℤ, -(j : ℤ) ≤ s → s < 0 → digit q x (((m / 2 : ℕ) : ℤ) + s).toNat = 0)
    (hge : ∑ ℓ ∈ Finset.Ico (m / 2) (m / 2 + j + 1), digit q x ℓ * q ^ (ℓ - m / 2) ≤
      ∑ ℓ ∈ Finset.range (m / 2 - j), digit q x ℓ * q ^ ℓ) :
    IsCosetLeader (q ^ m - 1) q x := by
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos (by omega) hq).ne'⟩
  have hz0 : (((m / 2 : ℕ) : ℤ) + 0).toNat = m / 2 := by rw [add_zero, Int.toNat_natCast]
  have hz0' : (((m / 2 : ℕ) : ℤ) - 0).toNat = m / 2 := by rw [sub_zero, Int.toNat_natCast]
  rcases eq_or_lt_of_le hge with heq | hgt
  · obtain ⟨_, _, _, hx_eq, _, _, _, _⟩ := block_decomp
      (blkH_even hm hm4 hq hj2 (by omega : -(j : ℤ) ≤ 0) (by omega) hx_lo hx_hi hr_min)
    dsimp only [blkM] at hx_eq; rw [hz0, add_zero] at hx_eq
    have hH := (block_even_zero_H_set hm hm4 hq hj2 hx_lo hx_hi hr_pos).2
    rwa [heq, ← hx_eq] at hH
  · exact (isCosetLeader_of_gt_even hm hm4 hq hj2 (r := 0) (by omega) (by omega) hx_lo hx_hi hnd
      (by rwa [hz0]) hr_min (by rwa [hz0'])).1

/-- **Odd interval non-leader bridge** (Section 6, Theorem `bosth`). -/
theorem not_isCosetLeader_Icc_odd {m q lam δ j : ℕ} {r : ℤ} (hm : Odd m) (hm5 : 5 ≤ m)
    (hq : 2 ≤ q) (hj1 : 1 ≤ j) (hj2 : j ≤ (2 * m - 1) / 3 - m / 2)
    (hr1 : -(j : ℤ) + 1 ≤ r) (hr2 : r ≤ j)
    (hx_lo : q ^ (m / 2 + j) ≤ lam * δ) (hx_hi : lam * δ < q ^ (m / 2 + j + 1))
    (hr_pos : 0 < digit q (lam * δ) (((m / 2 : ℕ) : ℤ) + r).toNat)
    (hr_min : ∀ s : ℤ, -(j : ℤ) + 1 ≤ s → s < r →
      digit q (lam * δ) (((m / 2 : ℕ) : ℤ) + s).toNat = 0)
    (hle : ∑ ℓ ∈ Finset.range (m / 2 - j + 1), digit q (lam * δ) ℓ * q ^ ℓ ≤
      ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) - r + 1).toNat (m / 2 + j + 1),
        digit q (lam * δ) ℓ * q ^ (ℓ - (((m / 2 : ℕ) : ℤ) - r + 1).toNat)) :
    let h := m / 2
    let deltaHat :=
      ∑ ℓ ∈ Finset.Ico ((h : ℤ) + r).toNat (h + j + 1), digit q (lam * δ) ℓ * q ^ ℓ +
      ∑ ℓ ∈ Finset.Ico ((h : ℤ) - r + 1).toNat (h + j + 1),
        digit q (lam * δ) ℓ * q ^ (ℓ - ((h : ℤ) - r + 1).toNat)
    lam * δ ≤ deltaHat ∧ ∀ a ∈ Finset.Icc (lam * δ) deltaHat,
      ¬ IsCosetLeader (q ^ m - 1) q a := by
  dsimp only; let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos hm.pos hq).ne'⟩
  have hb := blkH_odd hm hm5 hq hj2 hr1 hr2 hx_lo hx_hi hr_min
  obtain ⟨_, _, _, hx_eq, _, _, _, _⟩ := block_decomp hb
  refine ⟨by (conv_lhs => rw [hx_eq]); exact Nat.add_le_add_left hle _, fun a ha ↦ ?_⟩
  exact block_interval_not_leader hb hj1 hr_pos (Finset.mem_Icc.mp ha).1
    (by dsimp only [blkM, blkW]; simpa only [Nat.cast_one] using (Finset.mem_Icc.mp ha).2)
    (fun ⟨h0, _⟩ ↦ by omega)

/-- **Odd candidate `q ∣ c` congruence** (Section 6, Theorem `bosth`). -/
theorem dvd_q_cand_iff_odd {m q lam δ j : ℕ} {r : ℤ} (hm : Odd m) (hm5 : 5 ≤ m) (hq : 2 ≤ q)
    (hlam1 : 1 ≤ lam) (hlam_dvd : lam ∣ q - 1) (hj2 : j ≤ (2 * m - 1) / 3 - m / 2)
    (hr1 : -(j : ℤ) + 1 ≤ r) (hr2 : r ≤ j)
    (hx_lo : q ^ (m / 2 + j) ≤ lam * δ) (hx_hi : lam * δ < q ^ (m / 2 + j + 1))
    (hr_min : ∀ s : ℤ, -(j : ℤ) + 1 ≤ s → s < r →
      digit q (lam * δ) (((m / 2 : ℕ) : ℤ) + s).toNat = 0) :
    let h := m / 2
    let deltaHat :=
      ∑ ℓ ∈ Finset.Ico ((h : ℤ) + r).toNat (h + j + 1), digit q (lam * δ) ℓ * q ^ ℓ +
      ∑ ℓ ∈ Finset.Ico ((h : ℤ) - r + 1).toNat (h + j + 1),
        digit q (lam * δ) ℓ * q ^ (ℓ - ((h : ℤ) - r + 1).toNat)
    q ∣ lam * (deltaHat / lam + 1) ↔
      (digit q (lam * δ) ((h : ℤ) - r + 1).toNat : ℤ) + lam - q = (deltaHat : ℤ) % lam := by
  have hres := block_cand_dvd_iff (blkH_odd hm hm5 hq hj2 hr1 hr2 hx_lo hx_hi hr_min) hlam1 hlam_dvd
  dsimp only [blkM, blkW] at hres ⊢; simp only [Nat.cast_one] at hres; exact hres

/-- **Odd candidate coset-leader bridge** (Section 6, Theorem `bosth`). -/
theorem isCosetLeader_cand_odd {m q lam δ j : ℕ} {r : ℤ} (hm : Odd m) (hm5 : 5 ≤ m) (hq : 2 ≤ q)
    (hlam1 : 1 ≤ lam) (hlam_dvd : lam ∣ q - 1) (hj1 : 1 ≤ j) (hj2 : j ≤ (2 * m - 1) / 3 - m / 2)
    (hr1 : -(j : ℤ) + 1 ≤ r) (hr2 : r ≤ j)
    (hx_lo : q ^ (m / 2 + j) ≤ lam * δ) (hx_hi : lam * δ < q ^ (m / 2 + j + 1))
    (hr_pos : 0 < digit q (lam * δ) (((m / 2 : ℕ) : ℤ) + r).toNat)
    (hr_min : ∀ s : ℤ, -(j : ℤ) + 1 ≤ s → s < r →
      digit q (lam * δ) (((m / 2 : ℕ) : ℤ) + s).toNat = 0) :
    let h := m / 2
    let deltaHat :=
      ∑ ℓ ∈ Finset.Ico ((h : ℤ) + r).toNat (h + j + 1), digit q (lam * δ) ℓ * q ^ ℓ +
      ∑ ℓ ∈ Finset.Ico ((h : ℤ) - r + 1).toNat (h + j + 1),
        digit q (lam * δ) ℓ * q ^ (ℓ - ((h : ℤ) - r + 1).toNat)
    CandLeaderSpec m q lam deltaHat := by
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos hm.pos hq).ne'⟩
  have hres := block_cand_leader (blkH_odd hm hm5 hq hj2 hr1 hr2 hx_lo hx_hi hr_min)
    hlam1 hlam_dvd hj1 hr_pos
  dsimp only [blkM, blkW] at hres ⊢; simp only [Nat.cast_one] at hres; exact hres

/-- **Even `r ≠ 0` interval non-leader bridge** (Section 6, Theorem `bosth2`). -/
theorem not_isCosetLeader_Icc_even_ne {m q lam δ j : ℕ} {r : ℤ} (hm : Even m) (hm4 : 4 ≤ m)
    (hq : 2 ≤ q) (hj2 : j ≤ (2 * m - 1) / 3 - m / 2) (hr1 : -(j : ℤ) ≤ r) (hr2 : r ≤ j)
    (hr_ne : r ≠ 0) (hx_lo : q ^ (m / 2 + j) ≤ lam * δ) (hx_hi : lam * δ < q ^ (m / 2 + j + 1))
    (hr_pos : 0 < digit q (lam * δ) (((m / 2 : ℕ) : ℤ) + r).toNat)
    (hr_min : ∀ s : ℤ, -(j : ℤ) ≤ s → s < r →
      digit q (lam * δ) (((m / 2 : ℕ) : ℤ) + s).toNat = 0)
    (hle : ∑ ℓ ∈ Finset.range (m / 2 - j), digit q (lam * δ) ℓ * q ^ ℓ ≤
      ∑ ℓ ∈ Finset.Ico (((m / 2 : ℕ) : ℤ) - r).toNat (m / 2 + j + 1),
        digit q (lam * δ) ℓ * q ^ (ℓ - (((m / 2 : ℕ) : ℤ) - r).toNat)) :
    let h := m / 2
    let deltaHat :=
      ∑ ℓ ∈ Finset.Ico ((h : ℤ) + r).toNat (h + j + 1), digit q (lam * δ) ℓ * q ^ ℓ +
      ∑ ℓ ∈ Finset.Ico ((h : ℤ) - r).toNat (h + j + 1),
        digit q (lam * δ) ℓ * q ^ (ℓ - ((h : ℤ) - r).toNat)
    lam * δ ≤ deltaHat ∧ ∀ a ∈ Finset.Icc (lam * δ) deltaHat,
      ¬ IsCosetLeader (q ^ m - 1) q a := by
  dsimp only; let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos (by omega) hq).ne'⟩
  have hb := blkH_even hm hm4 hq hj2 hr1 hr2 hx_lo hx_hi hr_min
  obtain ⟨_, _, _, hx_eq, _, _, _, _⟩ := block_decomp hb
  rw [add_zero] at hx_eq
  refine ⟨by (conv_lhs => rw [hx_eq]); exact Nat.add_le_add_left hle _, fun a ha ↦ ?_⟩
  exact block_interval_not_leader hb (Nat.zero_le j) hr_pos (Finset.mem_Icc.mp ha).1
    (by dsimp only [blkM, blkW]
        simpa only [Nat.cast_zero, add_zero] using (Finset.mem_Icc.mp ha).2)
    (fun ⟨_, h0⟩ ↦ absurd h0 hr_ne)

/-- **Even candidate `q ∣ c` congruence** (Section 6, Theorem `bosth2`). -/
theorem dvd_q_cand_iff_even {m q lam δ j : ℕ} {r : ℤ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hlam1 : 1 ≤ lam) (hlam_dvd : lam ∣ q - 1) (hj2 : j ≤ (2 * m - 1) / 3 - m / 2)
    (hr1 : -(j : ℤ) ≤ r) (hr2 : r ≤ j)
    (hx_lo : q ^ (m / 2 + j) ≤ lam * δ) (hx_hi : lam * δ < q ^ (m / 2 + j + 1))
    (hr_min : ∀ s : ℤ, -(j : ℤ) ≤ s → s < r →
      digit q (lam * δ) (((m / 2 : ℕ) : ℤ) + s).toNat = 0) :
    let h := m / 2
    let deltaHat :=
      ∑ ℓ ∈ Finset.Ico ((h : ℤ) + r).toNat (h + j + 1), digit q (lam * δ) ℓ * q ^ ℓ +
      ∑ ℓ ∈ Finset.Ico ((h : ℤ) - r).toNat (h + j + 1),
        digit q (lam * δ) ℓ * q ^ (ℓ - ((h : ℤ) - r).toNat)
    q ∣ lam * (deltaHat / lam + 1) ↔
      (digit q (lam * δ) ((h : ℤ) - r).toNat : ℤ) + lam - q = (deltaHat : ℤ) % lam := by
  have hres := block_cand_dvd_iff (blkH_even hm hm4 hq hj2 hr1 hr2 hx_lo hx_hi hr_min)
    hlam1 hlam_dvd
  dsimp only [blkM, blkW] at hres ⊢; simp only [Nat.cast_zero, add_zero] at hres; exact hres

/-- **Even `r ≠ 0` candidate coset-leader bridge** (Section 6, Theorem `bosth2`). -/
theorem isCosetLeader_cand_even_ne {m q lam δ j : ℕ} {r : ℤ} (hm : Even m) (hm4 : 4 ≤ m)
    (hq : 2 ≤ q) (hlam1 : 1 ≤ lam) (hlam_dvd : lam ∣ q - 1) (hj2 : j ≤ (2 * m - 1) / 3 - m / 2)
    (hr1 : -(j : ℤ) ≤ r) (hr2 : r ≤ j)
    (hx_lo : q ^ (m / 2 + j) ≤ lam * δ) (hx_hi : lam * δ < q ^ (m / 2 + j + 1))
    (hr_pos : 0 < digit q (lam * δ) (((m / 2 : ℕ) : ℤ) + r).toNat)
    (hr_min : ∀ s : ℤ, -(j : ℤ) ≤ s → s < r →
      digit q (lam * δ) (((m / 2 : ℕ) : ℤ) + s).toNat = 0) :
    let h := m / 2
    let deltaHat :=
      ∑ ℓ ∈ Finset.Ico ((h : ℤ) + r).toNat (h + j + 1), digit q (lam * δ) ℓ * q ^ ℓ +
      ∑ ℓ ∈ Finset.Ico ((h : ℤ) - r).toNat (h + j + 1),
        digit q (lam * δ) ℓ * q ^ (ℓ - ((h : ℤ) - r).toNat)
    CandLeaderSpec m q lam deltaHat := by
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos (by omega) hq).ne'⟩
  have hres := block_cand_leader (blkH_even hm hm4 hq hj2 hr1 hr2 hx_lo hx_hi hr_min)
    hlam1 hlam_dvd (Nat.zero_le j) hr_pos
  dsimp only [blkM, blkW] at hres ⊢; simp only [Nat.cast_zero, add_zero] at hres; exact hres

/-- **Even `r = 0` half-open interval non-leader bridge** (Section 6, Theorem `bosth2`). -/
theorem not_isCosetLeader_Ico_even_zero {m q lam δ j : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hj2 : j ≤ (2 * m - 1) / 3 - m / 2)
    (hx_lo : q ^ (m / 2 + j) ≤ lam * δ) (hx_hi : lam * δ < q ^ (m / 2 + j + 1))
    (hr_pos : 0 < digit q (lam * δ) (m / 2))
    (hr_min : ∀ s : ℤ, -(j : ℤ) ≤ s → s < 0 → digit q (lam * δ) (((m / 2 : ℕ) : ℤ) + s).toNat = 0)
    (hlt : ∑ ℓ ∈ Finset.range (m / 2 - j), digit q (lam * δ) ℓ * q ^ ℓ <
      ∑ ℓ ∈ Finset.Ico (m / 2) (m / 2 + j + 1), digit q (lam * δ) ℓ * q ^ (ℓ - m / 2)) :
    let h := m / 2
    let deltaHat :=
      ∑ ℓ ∈ Finset.Ico h (h + j + 1), digit q (lam * δ) ℓ * q ^ ℓ +
      ∑ ℓ ∈ Finset.Ico h (h + j + 1), digit q (lam * δ) ℓ * q ^ (ℓ - h)
    lam * δ < deltaHat ∧ ∀ a ∈ Finset.Ico (lam * δ) deltaHat,
      ¬ IsCosetLeader (q ^ m - 1) q a := by
  dsimp only; let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos (by omega) hq).ne'⟩
  have hz0 : (((m / 2 : ℕ) : ℤ) + 0).toNat = m / 2 := by rw [add_zero, Int.toNat_natCast]
  have hz0'' : (((m / 2 : ℕ) : ℤ) - 0 + (0 : ℕ)).toNat = m / 2 := by
    rw [Nat.cast_zero, add_zero, sub_zero, Int.toNat_natCast]
  have hb := blkH_even hm hm4 hq hj2 (by omega : -(j : ℤ) ≤ 0) (by omega) hx_lo hx_hi hr_min
  obtain ⟨_, _, _, hx_eq, _, _, _, _⟩ := block_decomp hb
  dsimp only [blkM] at hx_eq; rw [hz0, add_zero] at hx_eq
  refine ⟨by (conv_lhs => rw [hx_eq]); exact Nat.add_lt_add_left hlt _, fun a ha ↦ ?_⟩
  rw [Finset.mem_Ico] at ha
  exact block_interval_not_leader hb (Nat.zero_le j) (by rwa [hz0]) ha.1
    (by dsimp only [blkM, blkW]; rw [hz0, hz0'']; exact ha.2.le)
    (fun _ ↦ by dsimp only [blkM, blkW]; rw [hz0, hz0'']; exact ha.2)

/-- **Even `r = 0` `δ_hat ∈ H_set` bridge** (Section 6, Theorem `bosth2` Subcase 1). -/
theorem mem_H_set_deltaHat_even_zero {m q lam δ j : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hj2 : j ≤ (2 * m - 1) / 3 - m / 2)
    (hx_lo : q ^ (m / 2 + j) ≤ lam * δ) (hx_hi : lam * δ < q ^ (m / 2 + j + 1))
    (hr_pos : 0 < digit q (lam * δ) (m / 2)) :
    let h := m / 2
    let deltaHat :=
      ∑ ℓ ∈ Finset.Ico h (h + j + 1), digit q (lam * δ) ℓ * q ^ ℓ +
      ∑ ℓ ∈ Finset.Ico h (h + j + 1), digit q (lam * δ) ℓ * q ^ (ℓ - h)
    deltaHat ∈ H_set m q ∧
      IsCosetLeader (q ^ m - 1) q deltaHat := by
  let _ : NeZero (q ^ m - 1) := ⟨(pow_sub_one_pos (by omega) hq).ne'⟩
  exact block_even_zero_H_set hm hm4 hq hj2 hx_lo hx_hi hr_pos

/-- **Even `r = 0` candidate coset-leader bridge** (Section 6, Theorem `bosth2` Subcase 2). -/
theorem isCosetLeader_cand_even_zero {m q lam δ j : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hq : 2 ≤ q)
    (hlam1 : 1 ≤ lam) (hlam_dvd : lam ∣ q - 1) (hj2 : j ≤ (2 * m - 1) / 3 - m / 2)
    (hx_lo : q ^ (m / 2 + j) ≤ lam * δ) (hx_hi : lam * δ < q ^ (m / 2 + j + 1))
    (hr_pos : 0 < digit q (lam * δ) (m / 2))
    (hr_min : ∀ s : ℤ, -(j : ℤ) ≤ s → s < 0 →
      digit q (lam * δ) (((m / 2 : ℕ) : ℤ) + s).toNat = 0) :
    let h := m / 2
    let deltaHat :=
      ∑ ℓ ∈ Finset.Ico h (h + j + 1), digit q (lam * δ) ℓ * q ^ ℓ +
      ∑ ℓ ∈ Finset.Ico h (h + j + 1), digit q (lam * δ) ℓ * q ^ (ℓ - h)
    CandLeaderSpec m q lam deltaHat := by
  have hz0 : (((m / 2 : ℕ) : ℤ) + 0).toNat = m / 2 := by rw [add_zero, Int.toNat_natCast]
  have hz0' : (((m / 2 : ℕ) : ℤ) - 0).toNat = m / 2 := by rw [sub_zero, Int.toNat_natCast]
  have hres := isCosetLeader_cand_even_ne hm hm4 hq hlam1 hlam_dvd hj2 (r := 0) (by omega)
    (by omega) hx_lo hx_hi (by rwa [hz0]) hr_min
  dsimp only at hres ⊢; rwa [hz0, hz0'] at hres

end IntervalBridges

end Papers.arxiv_2510_02020

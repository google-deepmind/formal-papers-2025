module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Lidón, Darío Martínez, Patrick
   Morris, Miquel Ortega, "Monochromatic products in random integer sets",
   arXiv:2512.04916 (v2), https://arxiv.org/abs/2512.04916v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04916.CountingBounds

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Forbidden Configurations of Group 1 and Group 2

This module formalizes the Group 1 (`a = b`, Cases 1.1--1.3) and Group 2 (`a ≠ b` with `d, e, f`
distinct, Cases 2.1--2.4) parts of Proposition `\label{lem:NoForbidden}` from
`main.tex` (`arXiv:2512.04916v2`, `main.tex:685--771`), proved
completely under standard Lean axioms.

## Main declarations

- **Group 1 (`a = b`, Cases 1.1--1.3)**: `isTailForbiddenGroup1`, `isTailForbiddenGroup1_def`,
  `isTailForbiddenGroup1_iff`, `tendsto_zero_group1_case_1_1` (`5 ≤ M.effectiveSize`),
  `tendsto_zero_group1_case_1_2` (`M.effectiveSize = 4`), `isTailForbiddenGroup1_three_empty`
  (`M.effectiveSize = 3` is empty), and `tendsto_zero_group1`.
- **Group 2 (`a ≠ b` and `d, e, f` distinct, Cases 2.1--2.4)**: `isTailForbiddenGroup2`,
  `isTailForbiddenGroup2_def`, `isTailForbiddenGroup2_iff`, `group2MatchCount`,
  `group2MatchCount_def`, `group2_size_identity`, `tendsto_zero_group2_case_2_1` (`m = 0`),
  `tendsto_zero_group2_case_2_2` (`m = 1`), `tendsto_zero_group2_case_2_3` (`m = 2`),
  `isTailForbiddenGroup2_three_empty` (`m = 3` is empty), and `tendsto_zero_group2`.

## Source correspondence

Formalizes `main.tex:685--771` (`\label{case:1.1}`--`\label{case:1.3}` and
`\label{case:2.1}`--`\label{case:2.4}`) of `arXiv:2512.04916v2` under standard Lean axioms. Note
that in Case 1.3 (`s = 3`, `main.tex:716--722`), where the paper asserts an
`O(n ^ (1 / 4) * D(n) ^ 11)` upper bound, `isTailForbiddenGroup1_three_empty` proves the stronger
fact that no such tail forbidden configuration exists (`a = x * y * z ≥ d ^ 2` gives
`c = a ^ 2 ≥ d ^ 4 > d ^ 3 ≥ d * e * f = c`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_04916

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped Finset Topology

/-! ### 1. Group 1 (`a = b`, Cases 1.1--1.3) -/

section Group1

/-- Tail-supported forbidden configurations of Group 1 (`a = b`). -/
def isTailForbiddenGroup1 (n : ℕ) (M : ForbiddenTuple) : Prop :=
  IsTailForbiddenTuple n M ∧ M.a = M.b

/-- Definitional equality for `isTailForbiddenGroup1`. -/
theorem isTailForbiddenGroup1_def (n : ℕ) (M : ForbiddenTuple) :
    isTailForbiddenGroup1 n M = (IsTailForbiddenTuple n M ∧ M.a = M.b) := by rfl

/-- Characterization of `isTailForbiddenGroup1`. -/
@[simp, grind =]
theorem isTailForbiddenGroup1_iff {n : ℕ} {M : ForbiddenTuple} :
    isTailForbiddenGroup1 n M ↔ IsTailForbiddenTuple n M ∧ M.a = M.b := Iff.rfl

/-- Vanishing probability for Group 1 configurations with effective size at least `5`. -/
theorem tendsto_zero_group1_case_1_1 {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :
    Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ M : ForbiddenTuple,
          (isTailForbiddenGroup1 n M ∧ 5 ≤ M.effectiveSize) ∧ (M.nonOneFinset : Set ℕ) ⊆ S})
      atTop (𝓝 0) := by
  classical
  let C : ℕ → Finset ℕ := fun n ↦ (Finset.Icc 1 n).filter fun c ↦ ∃ a : ℕ, c = a ^ 2
  refine tendsto_tail_tuple_of_bound hp
    (P := fun n M ↦ isTailForbiddenGroup1 n M ∧ 5 ≤ M.effectiveSize)
    (ℱ := fun n ↦ tailForbiddenFilter n fun M ↦ M.a = M.b ∧ 5 ≤ M.effectiveSize)
    (C := 1) zero_le_one (α := 1 / 2) (k := 11) (s₀ := 5) (by norm_num) (by omega) ?_
  refine Eventually.of_forall fun n ↦ ⟨fun M ⟨hG1, hs5⟩ ↦ ?_, fun M hM ↦ ?_, ?_⟩
  · exact mem_tailForbiddenFilter.mpr ⟨(isTailForbiddenGroup1_iff.mp hG1).1,
      (isTailForbiddenGroup1_iff.mp hG1).2, hs5⟩
  · obtain ⟨hTM, -, hs5⟩ := mem_tailForbiddenFilter.mp hM
    exact ⟨hTM.nonOneFinset_subset_Icc, hs5⟩
  · have hC_mem : ∀ M : ForbiddenTuple, IsTailForbiddenTuple n M →
        (M.a = M.b ∧ 5 ≤ M.effectiveSize) → M.c ∈ C n := fun M hTM ⟨hab, _⟩ ↦ by
      have hc2 := hTM.two_le_c
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hTM.c_le_n⟩,
        M.a, by rw [hTM.c_eq_ab, ← hab, sq]⟩
    calc
      (#(tailForbiddenFilter n fun M ↦ M.a = M.b ∧ 5 ≤ M.effectiveSize) : ℝ)
          ≤ (#(C n) : ℝ) * (maxDivisors n : ℝ) ^ 11 :=
        card_tailForbiddenFilter_of_c_mem_le (C n)
          (fun c hc ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2) hC_mem
      _ ≤ 1 * (n : ℝ) ^ (1 / 2 : ℝ) * (maxDivisors n : ℝ) ^ 11 := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right
          (card_squares_Icc_le (C n) fun c hc ↦ Finset.mem_filter.mp hc) (by positivity)

private lemma mem_sdiff_a_c_of_entry {M : ForbiddenTuple} {t : ℕ}
    (ht_all : t ∈ M.allFinset) (ht_not_a : t ≠ M.a) (ht_lt_c : t < M.c) (ht1 : t ≠ 1) :
    t ∈ M.nonOneFinset \ {M.a, M.c} :=
  Finset.mem_sdiff.mpr ⟨ForbiddenTuple.mem_nonOneFinset.mpr ⟨ht_all, ht1⟩,
    by simp [ht_not_a, ht_lt_c.ne]⟩

private lemma nine_entries_sdiff_a_c {n : ℕ} {M : ForbiddenTuple} (h : IsTailForbiddenTuple n M) :
    M.d ∈ M.nonOneFinset \ {M.a, M.c} ∧ M.e ∈ M.nonOneFinset \ {M.a, M.c} ∧
      (M.f = 1 ∨ M.f ∈ M.nonOneFinset \ {M.a, M.c}) ∧
      M.x ∈ M.nonOneFinset \ {M.a, M.c} ∧ M.y ∈ M.nonOneFinset \ {M.a, M.c} ∧
      (M.z = 1 ∨ M.z ∈ M.nonOneFinset \ {M.a, M.c}) ∧
      M.u ∈ M.nonOneFinset \ {M.a, M.c} ∧ M.v ∈ M.nonOneFinset \ {M.a, M.c} ∧
      (M.w = 1 ∨ M.w ∈ M.nonOneFinset \ {M.a, M.c}) := by
  have hna := h.a_notMem
  refine ⟨mem_sdiff_a_c_of_entry (by simp) (fun q ↦ hna (by simp [q])) h.d_lt_c h.d_ne_one,
    mem_sdiff_a_c_of_entry (by simp) (fun q ↦ hna (by simp [q])) h.e_lt_c h.e_ne_one,
    or_iff_not_imp_left.mpr
      (mem_sdiff_a_c_of_entry (by simp) (fun q ↦ hna (by simp [q])) h.f_lt_c),
    mem_sdiff_a_c_of_entry (by simp) (fun q ↦ hna (by simp [q])) h.x_lt_c h.x_ne_one,
    mem_sdiff_a_c_of_entry (by simp) (fun q ↦ hna (by simp [q])) h.y_lt_c h.y_ne_one,
    or_iff_not_imp_left.mpr
      (mem_sdiff_a_c_of_entry (by simp) (fun q ↦ hna (by simp [q])) h.z_lt_c),
    mem_sdiff_a_c_of_entry (by simp) (fun q ↦ hna (by simp [q])) h.u_lt_c h.u_ne_one,
    mem_sdiff_a_c_of_entry (by simp) (fun q ↦ hna (by simp [q])) h.v_lt_c h.v_ne_one,
    or_iff_not_imp_left.mpr
      (mem_sdiff_a_c_of_entry (by simp) (fun q ↦ hna (by simp [q])) h.w_lt_c)⟩

private lemma ac_subset_nonOneFinset {n : ℕ} {M : ForbiddenTuple} (h : IsTailForbiddenTuple n M) :
    ({M.a, M.c} : Finset ℕ) ⊆ M.nonOneFinset ∧ #({M.a, M.c} : Finset ℕ) = 2 := by
  refine ⟨fun k hk ↦ ?_, Finset.card_pair h.a_lt_c.ne⟩
  rcases Finset.mem_insert.mp hk with rfl | hk'
  · exact ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, h.a_ne_one⟩
  · rw [Finset.mem_singleton.mp hk']
    exact ForbiddenTuple.mem_nonOneFinset.mpr ⟨by simp, h.c_ne_one⟩

private lemma exists_pow_mul_pow_of_triple {g₁ g₂ x y z : ℕ}
    (hx : x = g₁ ∨ x = g₂) (hy : y = g₁ ∨ y = g₂) (hz : z = 1 ∨ (z = g₁ ∨ z = g₂)) :
    ∃ i j : ℕ, 2 ≤ i + j ∧ i + j ≤ 3 ∧ x * y * z = g₁ ^ i * g₂ ^ j := by
  have hp : ∀ {t}, t = g₁ ∨ t = g₂ → ∃ i j : ℕ, i + j = 1 ∧ t = g₁ ^ i * g₂ ^ j := by
    rintro _ (rfl | rfl)
    · exact ⟨1, 0, rfl, by simp⟩
    · exact ⟨0, 1, rfl, by simp⟩
  obtain ⟨ix, jx, _, rfl⟩ := hp hx
  obtain ⟨iy, jy, _, rfl⟩ := hp hy
  obtain ⟨iz, jz, _, rfl⟩ : ∃ i j : ℕ, i + j ≤ 1 ∧ z = g₁ ^ i * g₂ ^ j := by
    rcases hz with rfl | hz'
    · exact ⟨0, 0, by omega, by simp⟩
    · obtain ⟨i, j, _, rfl⟩ := hp hz'
      exact ⟨i, j, by omega, rfl⟩
  exact ⟨ix + iy + iz, jx + jy + jz, by omega, by omega, by simp only [pow_add]; ring⟩

private lemma cancel_pow_mul_eq {a b x₁ x₂ y₁ y₂ : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hx : x₁ < x₂) (hy : y₂ < y₁) (heq : a ^ x₂ * b ^ y₂ = a ^ x₁ * b ^ y₁) :
    a ^ (x₂ - x₁) = b ^ (y₁ - y₂) := by
  have hmul : (a ^ x₁ * b ^ y₂) * a ^ (x₂ - x₁) = (a ^ x₁ * b ^ y₂) * b ^ (y₁ - y₂) := by
    calc
      (a ^ x₁ * b ^ y₂) * a ^ (x₂ - x₁) = a ^ (x₁ + (x₂ - x₁)) * b ^ y₂ := by
        simp only [pow_add]; ring
      _ = a ^ x₂ * b ^ y₂ := by rw [Nat.add_sub_of_le hx.le]
      _ = a ^ x₁ * b ^ y₁ := heq
      _ = a ^ x₁ * b ^ (y₂ + (y₁ - y₂)) := by rw [Nat.add_sub_of_le hy.le]
      _ = (a ^ x₁ * b ^ y₂) * b ^ (y₁ - y₂) := by simp only [pow_add]; ring
  exact Nat.mul_left_cancel (by positivity : 0 < a ^ x₁ * b ^ y₂) hmul

private lemma exists_common_base_of_pow_mul_eq {g₁ g₂ i j ℓ r : ℕ}
    (hg₁ : 2 ≤ g₁) (hg₂ : 2 ≤ g₂) (hlt : i + j < ℓ + r)
    (heq : g₁ ^ ℓ * g₂ ^ r = g₁ ^ i * g₂ ^ j) :
    ∃ c₀ p₁ p₂ : ℕ, 2 ≤ c₀ ∧ 1 ≤ p₁ ∧ 1 ≤ p₂ ∧ g₁ = c₀ ^ p₁ ∧ g₂ = c₀ ^ p₂ := by
  have hpow : ∃ m₁ m₂ : ℕ, 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ g₁ ^ m₁ = g₂ ^ m₂ := by
    by_cases hi : i ≤ ℓ <;> by_cases hj : j ≤ r
    · exfalso
      have hmul : (g₁ ^ i * g₂ ^ j) * (g₁ ^ (ℓ - i) * g₂ ^ (r - j)) = (g₁ ^ i * g₂ ^ j) * 1 := by
        calc
          (g₁ ^ i * g₂ ^ j) * (g₁ ^ (ℓ - i) * g₂ ^ (r - j))
              = g₁ ^ (i + (ℓ - i)) * g₂ ^ (j + (r - j)) := by simp only [pow_add]; ring
          _ = g₁ ^ ℓ * g₂ ^ r := by rw [Nat.add_sub_of_le hi, Nat.add_sub_of_le hj]
          _ = (g₁ ^ i * g₂ ^ j) * 1 := by rw [heq, mul_one]
      obtain ⟨hpow1, hpow2⟩ := mul_eq_one.mp
        (Nat.mul_left_cancel (by positivity : 0 < g₁ ^ i * g₂ ^ j) hmul)
      have hli0 : ℓ - i = 0 := by
        by_contra h0; have := hg₁.trans (Nat.le_self_pow h0 g₁); omega
      have hrj0 : r - j = 0 := by
        by_contra h0; have := hg₂.trans (Nat.le_self_pow h0 g₂); omega
      omega
    · exact ⟨ℓ - i, j - r, by omega, by omega,
        cancel_pow_mul_eq hg₁ hg₂ (by omega) (by omega) heq⟩
    · exact ⟨i - ℓ, r - j, by omega, by omega,
        cancel_pow_mul_eq hg₁ hg₂ (by omega) (by omega) heq.symm⟩
    · omega
  obtain ⟨m₁, m₂, hm₁, hm₂, hm_eq⟩ := hpow
  obtain ⟨c₀, hg₁_eq, hg₂_eq⟩ :=
    Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (by omega : m₁ ≠ 0)) hm_eq
  have hd₀_pos : 0 < m₁.gcd m₂ := Nat.gcd_pos_of_pos_left m₂ (by omega)
  have hp₁ : 1 ≤ m₂ / m₁.gcd m₂ :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right m₁ m₂)) hd₀_pos
  have hp₂ : 1 ≤ m₁ / m₁.gcd m₂ :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left m₁ m₂)) hd₀_pos
  have hc₀ : 2 ≤ c₀ := by
    by_contra hc₀_lt
    rcases (by omega : c₀ = 0 ∨ c₀ = 1) with rfl | rfl
    · rw [zero_pow (by omega : m₂ / m₁.gcd m₂ ≠ 0)] at hg₁_eq; omega
    · rw [one_pow] at hg₁_eq; omega
  exact ⟨c₀, m₂ / m₁.gcd m₂, m₁ / m₁.gcd m₂, hc₀, hp₁, hp₂, hg₁_eq, hg₂_eq⟩

private lemma exists_perfectPow_four_of_group1_four {n : ℕ} {M : ForbiddenTuple}
    (hG1 : isTailForbiddenGroup1 n M) (hs4 : M.effectiveSize = 4) :
    ∃ q e : ℕ, 2 ≤ q ∧ 4 ≤ e ∧ M.c = q ^ e := by
  obtain ⟨h, hab⟩ := isTailForbiddenGroup1_iff.mp hG1
  obtain ⟨hac_sub, hac_card⟩ := ac_subset_nonOneFinset h
  have hcard_sdiff : #(M.nonOneFinset \ {M.a, M.c}) = 2 := by
    have hadd := Finset.card_sdiff_add_card_eq_card hac_sub
    rw [ForbiddenTuple.effectiveSize_def] at hs4; omega
  obtain ⟨g₁, g₂, _, hR_eq⟩ := Finset.card_eq_two.mp hcard_sdiff
  have hg₁ : 2 ≤ g₁ := h.two_le_of_mem_nonOneFinset
    (Finset.sdiff_subset (hR_eq ▸ Finset.mem_insert_self g₁ {g₂}))
  have hg₂ : 2 ≤ g₂ := h.two_le_of_mem_nonOneFinset
    (Finset.sdiff_subset (hR_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self g₂)))
  have h9 := nine_entries_sdiff_a_c h
  rw [hR_eq] at h9
  simp only [Finset.mem_insert, Finset.mem_singleton] at h9
  obtain ⟨hd, he, hf, hx, hy, hz, hu, hv, hw⟩ := h9
  obtain ⟨ℓ₁, r₁, hℓr₁_ge, hℓr₁_le, hxyz⟩ := exists_pow_mul_pow_of_triple hx hy hz
  obtain ⟨ℓ₂, r₂, hℓr₂_ge, hℓr₂_le, huvw⟩ := exists_pow_mul_pow_of_triple hu hv hw
  obtain ⟨i, j, hij_ge, hij_le, hdef⟩ := exists_pow_mul_pow_of_triple hd he hf
  have hrel : g₁ ^ (ℓ₁ + ℓ₂) * g₂ ^ (r₁ + r₂) = g₁ ^ i * g₂ ^ j := by
    calc
      g₁ ^ (ℓ₁ + ℓ₂) * g₂ ^ (r₁ + r₂)
          = (g₁ ^ ℓ₁ * g₂ ^ r₁) * (g₁ ^ ℓ₂ * g₂ ^ r₂) := by simp only [pow_add]; ring
      _ = M.x * M.y * M.z * M.u * M.v * M.w := by rw [← hxyz, ← huvw]; ring
      _ = g₁ ^ i * g₂ ^ j := h.xyzuvw_eq_def.trans hdef
  obtain ⟨c₀, p₁, p₂, hc₀, hp₁, hp₂, rfl, rfl⟩ :=
    exists_common_base_of_pow_mul_eq hg₁ hg₂ (by omega : i + j < (ℓ₁ + ℓ₂) + (r₁ + r₂)) hrel
  have ha_pow : M.a = c₀ ^ (p₁ * ℓ₁ + p₂ * r₁) := by
    rw [h.a_eq_xyz, hxyz, ← pow_mul, ← pow_mul, ← pow_add]
  have hE_ge : 2 ≤ p₁ * ℓ₁ + p₂ * r₁ := by nlinarith
  refine ⟨c₀, 2 * (p₁ * ℓ₁ + p₂ * r₁), hc₀, by omega, ?_⟩
  rw [h.c_eq_ab, ← hab, ha_pow, ← pow_add, two_mul]

/-- Vanishing probability for Group 1 configurations with effective size equal to `4`. -/
theorem tendsto_zero_group1_case_1_2 {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :
    Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ M : ForbiddenTuple,
          (isTailForbiddenGroup1 n M ∧ M.effectiveSize = 4) ∧ (M.nonOneFinset : Set ℕ) ⊆ S})
      atTop (𝓝 0) := by
  classical
  let C : ℕ → Finset ℕ := fun n ↦
    (Finset.Icc 1 n).filter fun c ↦ ∃ q e : ℕ, 2 ≤ q ∧ 4 ≤ e ∧ c = q ^ e
  refine tendsto_tail_tuple_of_bound hp
    (P := fun n M ↦ isTailForbiddenGroup1 n M ∧ M.effectiveSize = 4)
    (ℱ := fun n ↦ tailForbiddenFilter n fun M ↦ M.a = M.b ∧ M.effectiveSize = 4)
    (C := 2) (by norm_num) (α := 1 / 4) (k := 11) (s₀ := 4) (by norm_num) (by omega) ?_
  filter_upwards [eventually_card_perfectPow_ge_four_Icc_le] with n hpow_le
  refine ⟨fun M ⟨hG1, hs4⟩ ↦ ?_, fun M hM ↦ ?_, ?_⟩
  · exact mem_tailForbiddenFilter.mpr ⟨(isTailForbiddenGroup1_iff.mp hG1).1,
      (isTailForbiddenGroup1_iff.mp hG1).2, hs4⟩
  · obtain ⟨hTM, -, hs4⟩ := mem_tailForbiddenFilter.mp hM
    exact ⟨hTM.nonOneFinset_subset_Icc, hs4.ge⟩
  · have hC_mem : ∀ M : ForbiddenTuple, IsTailForbiddenTuple n M →
        (M.a = M.b ∧ M.effectiveSize = 4) → M.c ∈ C n := fun M hTM ⟨hab, hs4⟩ ↦ by
      have hc2 := hTM.two_le_c
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hTM.c_le_n⟩,
        exists_perfectPow_four_of_group1_four (isTailForbiddenGroup1_iff.mpr ⟨hTM, hab⟩) hs4⟩
    calc
      (#(tailForbiddenFilter n fun M ↦ M.a = M.b ∧ M.effectiveSize = 4) : ℝ)
          ≤ (#(C n) : ℝ) * (maxDivisors n : ℝ) ^ 11 :=
        card_tailForbiddenFilter_of_c_mem_le (C n)
          (fun c hc ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2) hC_mem
      _ ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) * (maxDivisors n : ℝ) ^ 11 :=
        mul_le_mul_of_nonneg_right (hpow_le (C n) fun c hc ↦ Finset.mem_filter.mp hc)
          (by positivity)

/-- Group 1 configurations with effective size `3` do not exist: `a = b` and `#M.nonOneFinset = 3`
force `M.c ≥ M.d ^ 4` via `M.a = M.x * M.y * M.z` and `M.c ≤ M.d ^ 3` via `M.c = M.d * M.e * M.f`,
contradicting `2 ≤ M.d`. -/
theorem isTailForbiddenGroup1_three_empty {n : ℕ} {M : ForbiddenTuple} :
    ¬ (isTailForbiddenGroup1 n M ∧ M.effectiveSize = 3) := by
  rintro ⟨hG1, hs3⟩
  obtain ⟨h, hab⟩ := isTailForbiddenGroup1_iff.mp hG1
  obtain ⟨hac_sub, hac_card⟩ := ac_subset_nonOneFinset h
  have hcard_sdiff : #(M.nonOneFinset \ {M.a, M.c}) = 1 := by
    have hadd := Finset.card_sdiff_add_card_eq_card hac_sub
    rw [ForbiddenTuple.effectiveSize_def] at hs3; omega
  obtain ⟨q, hR_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
  have h9 := nine_entries_sdiff_a_c h
  rw [hR_eq] at h9
  simp only [Finset.mem_singleton] at h9
  obtain ⟨hdq, heq, hfq, hxq, hyq, -, -, -, -⟩ := h9
  subst hdq
  have hd2 : 2 ≤ M.d := h.two_le_d
  have hf_le : M.f ≤ M.d := by rcases hfq with h1 | hfd <;> omega
  have ha_ge : M.d * M.d ≤ M.a := by
    rw [h.a_eq_xyz, hxq, hyq]
    exact (mul_one (M.d * M.d)).symm.trans_le (Nat.mul_le_mul_left _ h.one_le_z)
  have hc_ge : M.d ^ 4 ≤ M.c := by
    calc
      M.d ^ 4 = (M.d * M.d) * (M.d * M.d) := by ring
      _ ≤ M.a * M.a := Nat.mul_le_mul ha_ge ha_ge
      _ = M.c := by rw [h.c_eq_ab, ← hab]
  have hc_le : M.c ≤ M.d ^ 3 := by
    rw [h.c_eq_def, heq, show M.d ^ 3 = M.d * M.d * M.d by ring]
    exact Nat.mul_le_mul_left _ hf_le
  have hd3_pos : 0 < M.d ^ 3 := by positivity
  have hd4_gt : M.d ^ 3 < M.d ^ 4 := by
    calc
      M.d ^ 3 < M.d ^ 3 * 2 := by omega
      _ ≤ M.d ^ 3 * M.d := Nat.mul_le_mul_left _ hd2
      _ = M.d ^ 4 := by ring
  omega

/-- All Group 1 forbidden configurations (`a = b`) appear in `[n]_{p(n)} ∩ (n ^ (1 / 9), n]` with
probability tending to `0` as `n → ∞`. -/
theorem tendsto_zero_group1 {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :
    Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ M : ForbiddenTuple,
          isTailForbiddenGroup1 n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S})
      atTop (𝓝 0) := by
  have hsum := (tendsto_zero_group1_case_1_2 hp).add (tendsto_zero_group1_case_1_1 hp)
  rw [add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ ?_) hsum
  have hsub : {S : Set ℕ | ∃ M : ForbiddenTuple,
      isTailForbiddenGroup1 n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S} ⊆
      {S : Set ℕ | ∃ M : ForbiddenTuple,
        (isTailForbiddenGroup1 n M ∧ M.effectiveSize = 4) ∧ (M.nonOneFinset : Set ℕ) ⊆ S} ∪
      {S : Set ℕ | ∃ M : ForbiddenTuple,
        (isTailForbiddenGroup1 n M ∧ 5 ≤ M.effectiveSize) ∧ (M.nonOneFinset : Set ℕ) ⊆ S} := by
    rintro S ⟨M, hG1, hMS⟩
    have hs3 : 3 ≤ M.effectiveSize := (isTailForbiddenGroup1_iff.mp hG1).1.three_le_effectiveSize
    have hne3 : M.effectiveSize ≠ 3 := fun h3 ↦ isTailForbiddenGroup1_three_empty ⟨hG1, h3⟩
    exact (by omega : M.effectiveSize = 4 ∨ 5 ≤ M.effectiveSize).elim
      (fun h4 ↦ Or.inl ⟨M, ⟨hG1, h4⟩, hMS⟩) (fun h5 ↦ Or.inr ⟨M, ⟨hG1, h5⟩, hMS⟩)
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

end Group1

/-! ### 2. Group 2 (`a ≠ b` and `d, e, f` distinct, Cases 2.1--2.4) -/

section Group2

/-- Tail-supported forbidden configurations of Group 2 (`a ≠ b` and `d, e, f` pairwise distinct).
-/
def isTailForbiddenGroup2 (n : ℕ) (M : ForbiddenTuple) : Prop :=
  IsTailForbiddenTuple n M ∧ M.a ≠ M.b ∧ M.d ≠ M.e ∧ M.d ≠ M.f ∧ M.e ≠ M.f

/-- Definitional equality for `isTailForbiddenGroup2`. -/
theorem isTailForbiddenGroup2_def (n : ℕ) (M : ForbiddenTuple) :
    isTailForbiddenGroup2 n M =
      (IsTailForbiddenTuple n M ∧ M.a ≠ M.b ∧ M.d ≠ M.e ∧ M.d ≠ M.f ∧ M.e ≠ M.f) := by rfl

/-- Characterization of `isTailForbiddenGroup2`. -/
@[simp, grind =]
theorem isTailForbiddenGroup2_iff {n : ℕ} {M : ForbiddenTuple} :
    isTailForbiddenGroup2 n M ↔
      IsTailForbiddenTuple n M ∧ M.a ≠ M.b ∧ M.d ≠ M.e ∧ M.d ≠ M.f ∧ M.e ≠ M.f := Iff.rfl

/-- Number `m` of entries among `{d, e, f}` belonging to `{x, y, z, u, v, w} \ {1}`. -/
def group2MatchCount (M : ForbiddenTuple) : ℕ :=
  #({M.d, M.e, M.f} ∩ (Finset.univ.image M.xSeq \ {1}))

/-- Definitional equality for `group2MatchCount`. -/
theorem group2MatchCount_def (M : ForbiddenTuple) :
    group2MatchCount M = #({M.d, M.e, M.f} ∩ (Finset.univ.image M.xSeq \ {1})) := by rfl

private lemma mem_image_xSeq_iff {M : ForbiddenTuple} {k : ℕ} :
    k ∈ Finset.univ.image M.xSeq ↔
      k = M.x ∨ k = M.y ∨ k = M.z ∨ k = M.u ∨ k = M.v ∨ k = M.w := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
    fin_cases i <;> simp
  · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, M.xSeq_zero⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, M.xSeq_one⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, M.xSeq_two⟩
    · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, M.xSeq_three⟩
    · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, M.xSeq_four⟩
    · exact Finset.mem_image.mpr ⟨5, Finset.mem_univ _, M.xSeq_five⟩

private lemma one_le_xSeq {n : ℕ} {M : ForbiddenTuple} (hT : IsTailForbiddenTuple n M)
    (i : Fin 6) : 1 ≤ M.xSeq i := by
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      ForbiddenTuple.xSeq_zero, ForbiddenTuple.xSeq_one, ForbiddenTuple.xSeq_two,
      ForbiddenTuple.xSeq_three, ForbiddenTuple.xSeq_four, ForbiddenTuple.xSeq_five]
  · exact le_trans (by decide) hT.two_le_x
  · exact le_trans (by decide) hT.two_le_y
  · exact hT.one_le_z
  · exact le_trans (by decide) hT.two_le_u
  · exact le_trans (by decide) hT.two_le_v
  · exact hT.one_le_w

/-- Exact counting identity for Group 2 configurations: `s + r + m` equals the total number of
non-`1` entries across `(a, b, c)`, `(d, e, f)`, and `(x, y, z, u, v, w)`. -/
theorem group2_size_identity {n : ℕ} {M : ForbiddenTuple} (h : isTailForbiddenGroup2 n M) :
    M.effectiveSize + M.repCount + group2MatchCount M =
      3 + #({M.d, M.e, M.f} \ {1}) + M.xNonOneCount := by
  obtain ⟨hT, hab, -, -, -⟩ := isTailForbiddenGroup2_iff.mp h
  let B : Finset ℕ := {M.a, M.b, M.c}
  let D : Finset ℕ := {M.d, M.e, M.f} \ {1}
  let X : Finset ℕ := Finset.univ.image M.xSeq \ {1}
  have hB_card : #B = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hT.a_lt_c.ne]),
      Finset.card_pair hT.b_lt_c.ne]
  have hunion : M.nonOneFinset = B ∪ (D ∪ X) := by
    ext k
    simp only [ForbiddenTuple.mem_nonOneFinset, ForbiddenTuple.mem_allFinset, Finset.mem_union,
      Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, mem_image_xSeq_iff, B, D, X]
    have ha1 := hT.a_ne_one; have hb1 := hT.b_ne_one; have hc1 := hT.c_ne_one
    constructor
    · rintro ⟨hk_eq, hk1⟩
      rcases hk_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        tauto
    · rintro ((rfl | rfl | rfl) | ⟨rfl | rfl | rfl, _⟩ |
        ⟨rfl | rfl | rfl | rfl | rfl | rfl, _⟩) <;> tauto
  have hdisj : Disjoint B (D ∪ X) := by
    refine Finset.disjoint_left.mpr fun k hkB hkDX ↦ ?_
    have hk_nine : k ∈ ({M.d, M.e, M.f, M.x, M.y, M.z, M.u, M.v, M.w} : Finset ℕ) := by
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        mem_image_xSeq_iff, D, X] at hkDX ⊢; tauto
    simp only [Finset.mem_insert, Finset.mem_singleton, B] at hkB
    rcases hkB with rfl | rfl | rfl
    · exact hT.a_notMem (Finset.mem_insert_of_mem hk_nine)
    · exact hT.b_notMem (Finset.mem_insert_of_mem hk_nine)
    · have := hT.d_lt_c; have := hT.e_lt_c; have := hT.f_lt_c
      have := hT.x_lt_c; have := hT.y_lt_c; have := hT.z_lt_c
      have := hT.u_lt_c; have := hT.v_lt_c; have := hT.w_lt_c
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk_nine; omega
  have hinter : D ∩ X = {M.d, M.e, M.f} ∩ X := by
    ext k; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton, D, X]; tauto
  have heff : M.effectiveSize = 3 + #(D ∪ X) := by
    rw [ForbiddenTuple.effectiveSize_def, hunion, Finset.card_union_of_disjoint hdisj, hB_card]
  have hDX : #(D ∪ X) + group2MatchCount M =
      #({M.d, M.e, M.f} \ {1}) + M.xDistinctNonOneCount := by
    rw [group2MatchCount_def, ← hinter, ForbiddenTuple.xDistinctNonOneCount_def]
    exact Finset.card_union_add_card_inter D X
  have hrep : M.xDistinctNonOneCount + M.repCount = M.xNonOneCount := by
    rw [ForbiddenTuple.repCount_def]
    have := M.xDistinctNonOneCount_le_xNonOneCount; omega
  omega

private lemma card_def_triple {M : ForbiddenTuple}
    (hde : M.d ≠ M.e) (hdf : M.d ≠ M.f) (hef : M.e ≠ M.f) :
    #({M.d, M.e, M.f} : Finset ℕ) = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hde, hdf]), Finset.card_pair hef]

private lemma two_le_card_def_sdiff_one {n : ℕ} {M : ForbiddenTuple}
    (hT : IsTailForbiddenTuple n M) (hde : M.d ≠ M.e) :
    2 ≤ #({M.d, M.e, M.f} \ {1}) := by
  have hsub : ({M.d, M.e} : Finset ℕ) ⊆ {M.d, M.e, M.f} \ {1} := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact Finset.mem_sdiff.mpr ⟨by simp, Finset.notMem_singleton.mpr hT.d_ne_one⟩
    · rw [Finset.mem_singleton.mp hk']
      exact Finset.mem_sdiff.mpr ⟨by simp, Finset.notMem_singleton.mpr hT.e_ne_one⟩
  exact (Finset.card_pair hde) ▸ Finset.card_le_card hsub

private lemma card_def_sdiff_one_eq_three {n : ℕ} {M : ForbiddenTuple}
    (hT : IsTailForbiddenTuple n M) (hde : M.d ≠ M.e) (hdf : M.d ≠ M.f) (hef : M.e ≠ M.f)
    (hf1 : M.f ≠ 1) :
    #({M.d, M.e, M.f} \ {1}) = 3 := by
  have heq : ({M.d, M.e, M.f} : Finset ℕ) \ {1} = {M.d, M.e, M.f} :=
    Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr
      (by simp [hT.d_ne_one.symm, hT.e_ne_one.symm, hf1.symm]))
  rw [heq, card_def_triple hde hdf hef]

private lemma group2MatchCount_le_three (M : ForbiddenTuple) : group2MatchCount M ≤ 3 := by
  rw [group2MatchCount_def]
  exact (Finset.card_le_card Finset.inter_subset_left).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (by simp)))))

private lemma xSeq_mem_baseSet_of_ne_one {M : ForbiddenTuple} {i : Fin 6} (hi : M.xSeq i ≠ 1) :
    M.xSeq i ∈ M.baseSet := by
  fin_cases i <;> simp_all [ForbiddenTuple.mem_baseSet]

private lemma prod_sdiff_mul_eq_def {n : ℕ} {M : ForbiddenTuple} (hT : IsTailForbiddenTuple n M)
    (K : Finset (Fin 6)) :
    (∏ i ∈ Finset.univ \ K, M.xSeq i) * (∏ i ∈ K, M.xSeq i) = M.d * M.e * M.f := by
  rw [Finset.prod_sdiff (Finset.subset_univ K), M.prod_xSeq, hT.xyzuvw_eq_def]

private lemma not_prod_sdiff_eq_one_of_card_le_three {n : ℕ} {M : ForbiddenTuple}
    (hT : IsTailForbiddenTuple n M) {K : Finset (Fin 6)} (hK : #K ≤ 3)
    (hprod : ∏ i ∈ Finset.univ \ K, M.xSeq i = 1) : False := by
  let P₄ : Finset (Fin 6) := {0, 1, 3, 4}
  have hnot_sub : ¬ P₄ ⊆ K := fun hsub ↦ by
    have h4 : 4 ≤ #K := (by decide : #P₄ = 4) ▸ Finset.card_le_card hsub; omega
  obtain ⟨j, hjP, hjK⟩ := Finset.not_subset.mp hnot_sub
  have hj1 : M.xSeq j = 1 := Nat.eq_one_of_dvd_one
    (hprod ▸ Finset.dvd_prod_of_mem M.xSeq (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjK⟩))
  simp only [Finset.mem_insert, Finset.mem_singleton, P₄] at hjP
  rcases hjP with rfl | rfl | rfl | rfl <;>
    simp only [ForbiddenTuple.xSeq_zero, ForbiddenTuple.xSeq_one,
      ForbiddenTuple.xSeq_three, ForbiddenTuple.xSeq_four] at hj1
  · exact hT.x_ne_one hj1
  · exact hT.y_ne_one hj1
  · exact hT.u_ne_one hj1
  · exact hT.v_ne_one hj1

private lemma not_mem_baseSet_of_prod_sdiff_eq {n : ℕ} {M : ForbiddenTuple}
    (hT : IsTailForbiddenTuple n M) {K : Finset (Fin 6)} {q : ℕ}
    (hKN : ∀ i ∈ K, M.xSeq i ≠ 1) (hq : q ∈ M.baseSet)
    (hprod : ∏ i ∈ Finset.univ \ K, M.xSeq i = q)
    (hlen : M.xNonOneCount - #K = 2 ∨ M.xNonOneCount - #K = 3) : False := by
  let N : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 ↦ M.xSeq i ≠ 1
  have hK_sub : K ⊆ N := fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hKN i hi⟩
  let L : Finset (Fin 6) := N \ K
  have hL_card : #L = M.xNonOneCount - #K := by
    have hadd : #L + #K = #N := Finset.card_sdiff_add_card_eq_card hK_sub
    have hN_eq : #N = M.xNonOneCount := M.xNonOneCount_def.symm; omega
  have hL_prod : ∏ i ∈ L, M.xSeq i = q := by
    rw [← hprod]
    refine Finset.prod_subset
      (fun i hi ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, (Finset.mem_sdiff.mp hi).2⟩)
      fun i hi hnotL ↦ ?_
    by_contra hne1
    exact hnotL (Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne1⟩, (Finset.mem_sdiff.mp hi).2⟩)
  have hL_base : ∀ i ∈ L, M.xSeq i ∈ M.baseSet := fun i hi ↦
    xSeq_mem_baseSet_of_ne_one (Finset.mem_filter.mp (Finset.sdiff_subset hi)).2
  rcases hlen with h2 | h3
  · obtain ⟨i₁, i₂, hi₁₂, hL_eq⟩ := Finset.card_eq_two.mp (hL_card.trans h2)
    refine Finset.disjoint_left.mp hT.disjoint_baseSet_prod2 hq ?_
    rw [← hL_prod, hL_eq, Finset.prod_pair hi₁₂]
    exact mul_mem_finsetProd2 (hL_base i₁ (by simp [hL_eq])) (hL_base i₂ (by simp [hL_eq]))
  · obtain ⟨i₁, i₂, i₃, hi₁₂, hi₁₃, hi₂₃, hL_eq⟩ := Finset.card_eq_three.mp (hL_card.trans h3)
    refine Finset.disjoint_left.mp hT.disjoint_baseSet_prod3 hq ?_
    rw [← hL_prod, hL_eq, Finset.prod_insert (by simp [hi₁₂, hi₁₃]), Finset.prod_pair hi₂₃,
      ← mul_assoc]
    exact mul_mem_finsetProd3 (hL_base i₁ (by simp [hL_eq])) (hL_base i₂ (by simp [hL_eq]))
      (hL_base i₃ (by simp [hL_eq]))

/-! #### Case 2.1 (`m = 0`) -/

private lemma nine_le_of_group2_zero {n : ℕ} {M : ForbiddenTuple}
    (h : isTailForbiddenGroup2 n M) (hm : group2MatchCount M = 0) :
    9 ≤ M.effectiveSize + M.repCount := by
  obtain ⟨hT, -, hde, -, -⟩ := isTailForbiddenGroup2_iff.mp h
  have := group2_size_identity h; have := two_le_card_def_sdiff_one hT hde
  have := hT.four_le_xNonOneCount; omega

/-- Vanishing probability for Group 2 configurations with `group2MatchCount M = 0`. -/
theorem tendsto_zero_group2_case_2_1 {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :
    Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ M : ForbiddenTuple,
          (isTailForbiddenGroup2 n M ∧ group2MatchCount M = 0) ∧ (M.nonOneFinset : Set ℕ) ⊆ S})
      atTop (𝓝 0) :=
  macro_tail_bound hp _ (Eventually.of_forall fun _ _ ⟨hG2, hm0⟩ ↦
    ⟨(isTailForbiddenGroup2_iff.mp hG2).1, nine_le_of_group2_zero hG2 hm0⟩)

/-! #### Case 2.2 (`m = 1`) -/

private lemma not_f_z_w_eq_one_of_group2_one {n : ℕ} {M : ForbiddenTuple}
    (h : isTailForbiddenGroup2 n M) (hm : group2MatchCount M = 1) :
    ¬ (M.f = 1 ∧ M.z = 1 ∧ M.w = 1) := by
  rintro ⟨hf1, hz1, hw1⟩
  obtain ⟨hT, -, -, -, -⟩ := isTailForbiddenGroup2_iff.mp h
  rw [group2MatchCount_def] at hm
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hm
  obtain ⟨hv_def, hv_img1⟩ := Finset.mem_inter.mp (hv_eq ▸ Finset.mem_singleton_self v)
  obtain ⟨hv_img, hv_ne1⟩ := Finset.mem_sdiff.mp hv_img1
  rw [Finset.mem_singleton] at hv_ne1
  obtain ⟨i₀, -, hi₀_eq⟩ := Finset.mem_image.mp hv_img
  obtain ⟨q, hq_base, hdef_eq⟩ : ∃ q : ℕ, q ∈ M.baseSet ∧ M.d * M.e * M.f = q * v := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_def
    rcases hv_def with rfl | rfl | rfl
    · exact ⟨M.e, ForbiddenTuple.mem_baseSet.mpr ⟨by simp, hT.e_ne_one⟩, by rw [hf1]; ring⟩
    · exact ⟨M.d, ForbiddenTuple.mem_baseSet.mpr ⟨by simp, hT.d_ne_one⟩, by rw [hf1]; ring⟩
    · exact absurd hf1 hv_ne1
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one (hi₀_eq ▸ one_le_xSeq hT i₀)
  have hprod_sdiff : ∏ i ∈ Finset.univ \ ({i₀} : Finset (Fin 6)), M.xSeq i = q := by
    have hmul := prod_sdiff_mul_eq_def hT {i₀}
    rw [Finset.prod_singleton, hi₀_eq, hdef_eq] at hmul
    exact Nat.mul_right_cancel hv_pos hmul
  have hx_count : M.xNonOneCount = 4 := by
    rw [ForbiddenTuple.xNonOneCount_def]
    have hset : (Finset.univ.filter fun i : Fin 6 ↦ M.xSeq i ≠ 1) = {0, 1, 3, 4} := by
      ext i; fin_cases i <;> simp [hT.x_ne_one, hT.y_ne_one, hz1, hT.u_ne_one, hT.v_ne_one, hw1]
    rw [hset]; decide
  exact not_mem_baseSet_of_prod_sdiff_eq hT (K := {i₀}) (q := q)
    (fun i hi ↦ by rw [Finset.mem_singleton.mp hi, hi₀_eq]; exact hv_ne1)
    hq_base hprod_sdiff (Or.inr (by simp [hx_count]))

private lemma five_le_xNonOneCount_of_z_or_w_ne_one {n : ℕ} {M : ForbiddenTuple}
    (hT : IsTailForbiddenTuple n M) (hzw : M.z ≠ 1 ∨ M.w ≠ 1) :
    5 ≤ M.xNonOneCount := by
  rw [ForbiddenTuple.xNonOneCount_def]
  let j : Fin 6 := if M.z ≠ 1 then 5 else 2
  have hsub : Finset.univ.erase j ⊆ Finset.univ.filter fun i : Fin 6 ↦ M.xSeq i ≠ 1 :=
    fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      fin_cases i <;> dsimp [j] at hij <;> split_ifs at hij <;>
        simp_all [hT.x_ne_one, hT.y_ne_one, hT.u_ne_one, hT.v_ne_one]⟩
  exact (by simp [Finset.card_erase_of_mem] : #(Finset.univ.erase j) = 5) ▸
    Finset.card_le_card hsub

private lemma nine_le_of_group2_one {n : ℕ} {M : ForbiddenTuple}
    (h : isTailForbiddenGroup2 n M) (hm : group2MatchCount M = 1) :
    9 ≤ M.effectiveSize + M.repCount := by
  obtain ⟨hT, -, hde, hdf, hef⟩ := isTailForbiddenGroup2_iff.mp h
  have hid := group2_size_identity h
  have hnot := not_f_z_w_eq_one_of_group2_one h hm
  by_cases hf1 : M.f = 1
  · have := two_le_card_def_sdiff_one hT hde
    have := five_le_xNonOneCount_of_z_or_w_ne_one hT (by tauto); omega
  · have := card_def_sdiff_one_eq_three hT hde hdf hef hf1
    have := hT.four_le_xNonOneCount; omega

/-- Vanishing probability for Group 2 configurations with `group2MatchCount M = 1`. -/
theorem tendsto_zero_group2_case_2_2 {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :
    Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ M : ForbiddenTuple,
          (isTailForbiddenGroup2 n M ∧ group2MatchCount M = 1) ∧ (M.nonOneFinset : Set ℕ) ⊆ S})
      atTop (𝓝 0) :=
  macro_tail_bound hp _ (Eventually.of_forall fun _ _ ⟨hG2, hm1⟩ ↦
    ⟨(isTailForbiddenGroup2_iff.mp hG2).1, nine_le_of_group2_one hG2 hm1⟩)

/-! #### Case 2.3 (`m = 2`) -/

private lemma extract_two_matches {n : ℕ} {M : ForbiddenTuple}
    (hT : IsTailForbiddenTuple n M) (hm : group2MatchCount M = 2) :
    ∃ (v₁ v₂ : ℕ) (i₁ i₂ : Fin 6), v₁ ≠ v₂ ∧ i₁ ≠ i₂ ∧
      v₁ ∈ ({M.d, M.e, M.f} : Finset ℕ) ∧ v₂ ∈ ({M.d, M.e, M.f} : Finset ℕ) ∧
      v₁ ≠ 1 ∧ v₂ ≠ 1 ∧ M.xSeq i₁ = v₁ ∧ M.xSeq i₂ = v₂ ∧ 0 < v₁ * v₂ := by
  rw [group2MatchCount_def] at hm
  obtain ⟨v₁, v₂, hv₁₂, hI_eq⟩ := Finset.card_eq_two.mp hm
  obtain ⟨hv₁_def, hv₁_sdiff⟩ := Finset.mem_inter.mp (hI_eq ▸ Finset.mem_insert_self v₁ {v₂})
  obtain ⟨hv₂_def, hv₂_sdiff⟩ :=
    Finset.mem_inter.mp (hI_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂))
  obtain ⟨hv₁_img, hv₁_ne1⟩ := Finset.mem_sdiff.mp hv₁_sdiff
  obtain ⟨hv₂_img, hv₂_ne1⟩ := Finset.mem_sdiff.mp hv₂_sdiff
  rw [Finset.mem_singleton] at hv₁_ne1 hv₂_ne1
  obtain ⟨i₁, -, hi₁_eq⟩ := Finset.mem_image.mp hv₁_img
  obtain ⟨i₂, -, hi₂_eq⟩ := Finset.mem_image.mp hv₂_img
  have hv₁_pos : 0 < v₁ := lt_of_lt_of_le zero_lt_one (hi₁_eq ▸ one_le_xSeq hT i₁)
  have hv₂_pos : 0 < v₂ := lt_of_lt_of_le zero_lt_one (hi₂_eq ▸ one_le_xSeq hT i₂)
  exact ⟨v₁, v₂, i₁, i₂, hv₁₂, fun heq ↦ hv₁₂ (by rw [← hi₁_eq, ← hi₂_eq, heq]),
    hv₁_def, hv₂_def, hv₁_ne1, hv₂_ne1, hi₁_eq, hi₂_eq, Nat.mul_pos hv₁_pos hv₂_pos⟩

private lemma f_ne_one_of_group2_two {n : ℕ} {M : ForbiddenTuple}
    (h : isTailForbiddenGroup2 n M) (hm : group2MatchCount M = 2) :
    M.f ≠ 1 := by
  intro hf1
  obtain ⟨hT, -, -, -, -⟩ := isTailForbiddenGroup2_iff.mp h
  obtain ⟨v₁, v₂, i₁, i₂, hv₁₂, hi₁₂, hv₁_def, hv₂_def, hv₁_ne1, hv₂_ne1, hi₁_eq, hi₂_eq,
    hv_pos⟩ := extract_two_matches hT hm
  have hv_prod : M.d * M.e * M.f = v₁ * v₂ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁_def hv₂_def
    rcases hv₁_def with rfl | rfl | rfl <;> rcases hv₂_def with rfl | rfl | rfl <;>
      first | exact absurd rfl hv₁₂ | exact absurd hf1 hv₁_ne1 | exact absurd hf1 hv₂_ne1 |
        (rw [hf1]; ring)
  have hprod_one : ∏ i ∈ Finset.univ \ ({i₁, i₂} : Finset (Fin 6)), M.xSeq i = 1 := by
    have hmul := prod_sdiff_mul_eq_def hT {i₁, i₂}
    rw [Finset.prod_pair hi₁₂, hi₁_eq, hi₂_eq, hv_prod] at hmul
    exact Nat.mul_right_cancel hv_pos (hmul.trans (one_mul _).symm)
  exact not_prod_sdiff_eq_one_of_card_le_three hT
    ((Finset.card_pair hi₁₂).trans_le (by omega)) hprod_one

private lemma xNonOneCount_le_five_of_xSeq_eq_one {M : ForbiddenTuple} {j : Fin 6}
    (hj : M.xSeq j = 1) : M.xNonOneCount ≤ 5 := by
  rw [ForbiddenTuple.xNonOneCount_def]
  have hsub : (Finset.univ.filter fun i : Fin 6 ↦ M.xSeq i ≠ 1) ⊆ Finset.univ.erase j :=
    fun i hi ↦ Finset.mem_erase.mpr
      ⟨fun heq ↦ (Finset.mem_filter.mp hi).2 (heq ▸ hj), Finset.mem_univ i⟩
  exact (Finset.card_le_card hsub).trans_eq (by simp [Finset.card_erase_of_mem])

private lemma z_ne_one_and_w_ne_one_of_group2_two {n : ℕ} {M : ForbiddenTuple}
    (h : isTailForbiddenGroup2 n M) (hm : group2MatchCount M = 2) :
    M.z ≠ 1 ∧ M.w ≠ 1 := by
  have hf1 : M.f ≠ 1 := f_ne_one_of_group2_two h hm
  obtain ⟨hT, -, -, -, -⟩ := isTailForbiddenGroup2_iff.mp h
  by_contra hnot_both
  have hx_le5 : M.xNonOneCount ≤ 5 := by
    by_cases hz1 : M.z = 1
    · exact xNonOneCount_le_five_of_xSeq_eq_one (j := 2) (by simp [hz1])
    · have hw1 : M.w = 1 := by tauto
      exact xNonOneCount_le_five_of_xSeq_eq_one (j := 5) (by simp [hw1])
  obtain ⟨v₁, v₂, i₁, i₂, hv₁₂, hi₁₂, hv₁_def, hv₂_def, hv₁_ne1, hv₂_ne1, hi₁_eq, hi₂_eq,
    hv_pos⟩ := extract_two_matches hT hm
  obtain ⟨q, hq_base, hdef_eq⟩ : ∃ q : ℕ, q ∈ M.baseSet ∧ M.d * M.e * M.f = q * (v₁ * v₂) := by
    have hd_base : M.d ∈ M.baseSet := ForbiddenTuple.mem_baseSet.mpr ⟨by simp, hT.d_ne_one⟩
    have he_base : M.e ∈ M.baseSet := ForbiddenTuple.mem_baseSet.mpr ⟨by simp, hT.e_ne_one⟩
    have hf_base : M.f ∈ M.baseSet := ForbiddenTuple.mem_baseSet.mpr ⟨by simp, hf1⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁_def hv₂_def
    rcases hv₁_def with rfl | rfl | rfl <;> rcases hv₂_def with rfl | rfl | rfl <;>
      try exact absurd rfl hv₁₂
    · exact ⟨M.f, hf_base, by ring⟩
    · exact ⟨M.e, he_base, by ring⟩
    · exact ⟨M.f, hf_base, by ring⟩
    · exact ⟨M.d, hd_base, by ring⟩
    · exact ⟨M.e, he_base, by ring⟩
    · exact ⟨M.d, hd_base, by ring⟩
  have hprod_q : ∏ i ∈ Finset.univ \ ({i₁, i₂} : Finset (Fin 6)), M.xSeq i = q := by
    have hmul := prod_sdiff_mul_eq_def hT {i₁, i₂}
    rw [Finset.prod_pair hi₁₂, hi₁_eq, hi₂_eq, hdef_eq] at hmul
    exact Nat.mul_right_cancel hv_pos hmul
  have hx_ge4 := hT.four_le_xNonOneCount
  have hcardK : #({i₁, i₂} : Finset (Fin 6)) = 2 := Finset.card_pair hi₁₂
  exact not_mem_baseSet_of_prod_sdiff_eq hT (K := {i₁, i₂}) (q := q)
    (fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h1 ↦ by rw [h1, hi₁_eq]; exact hv₁_ne1)
      fun h2 ↦ by rw [Finset.mem_singleton.mp h2, hi₂_eq]; exact hv₂_ne1)
    hq_base hprod_q (by omega)

private lemma nine_le_of_group2_two {n : ℕ} {M : ForbiddenTuple}
    (h : isTailForbiddenGroup2 n M) (hm : group2MatchCount M = 2) :
    9 ≤ M.effectiveSize + M.repCount := by
  obtain ⟨hT, -, hde, hdf, hef⟩ := isTailForbiddenGroup2_iff.mp h
  have hf1 : M.f ≠ 1 := f_ne_one_of_group2_two h hm
  obtain ⟨hz1, hw1⟩ := z_ne_one_and_w_ne_one_of_group2_two h hm
  have hD := card_def_sdiff_one_eq_three hT hde hdf hef hf1
  have hX : M.xNonOneCount = 6 := by
    rw [ForbiddenTuple.xNonOneCount_def]
    have hset : (Finset.univ.filter fun i : Fin 6 ↦ M.xSeq i ≠ 1) = Finset.univ := by
      ext i; fin_cases i <;> simp [hT.x_ne_one, hT.y_ne_one, hz1, hT.u_ne_one, hT.v_ne_one, hw1]
    simp [hset]
  have := group2_size_identity h; omega

/-- Vanishing probability for Group 2 configurations with `group2MatchCount M = 2`. -/
theorem tendsto_zero_group2_case_2_3 {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :
    Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ M : ForbiddenTuple,
          (isTailForbiddenGroup2 n M ∧ group2MatchCount M = 2) ∧ (M.nonOneFinset : Set ℕ) ⊆ S})
      atTop (𝓝 0) :=
  macro_tail_bound hp _ (Eventually.of_forall fun _ _ ⟨hG2, hm2⟩ ↦
    ⟨(isTailForbiddenGroup2_iff.mp hG2).1, nine_le_of_group2_two hG2 hm2⟩)

/-! #### Case 2.4 (`m = 3`) and combined Group 2 bound -/

/-- Group 2 configurations with `group2MatchCount M = 3` do not exist: matching all three distinct
factors `d, e, f` in `(x, y, z, u, v, w)` forces the remaining three positions of `xSeq` to have
product `1`, whereas at least one of `{x, y, u, v}` remains un-canceled. -/
theorem isTailForbiddenGroup2_three_empty {n : ℕ} {M : ForbiddenTuple} :
    ¬ (isTailForbiddenGroup2 n M ∧ group2MatchCount M = 3) := by
  rintro ⟨hG2, hm3⟩
  obtain ⟨hT, -, hde, hdf, hef⟩ := isTailForbiddenGroup2_iff.mp hG2
  rw [group2MatchCount_def] at hm3
  have hI_eq : ({M.d, M.e, M.f} : Finset ℕ) ∩ (Finset.univ.image M.xSeq \ {1}) =
      {M.d, M.e, M.f} :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [card_def_triple hde hdf hef, hm3])
  have hsub : ({M.d, M.e, M.f} : Finset ℕ) ⊆ Finset.univ.image M.xSeq \ {1} :=
    Finset.inter_eq_left.mp hI_eq
  obtain ⟨i₁, -, hi₁_eq⟩ :=
    Finset.mem_image.mp (Finset.mem_sdiff.mp (hsub (by simp : M.d ∈ _))).1
  obtain ⟨i₂, -, hi₂_eq⟩ :=
    Finset.mem_image.mp (Finset.mem_sdiff.mp (hsub (by simp : M.e ∈ _))).1
  obtain ⟨i₃, -, hi₃_eq⟩ :=
    Finset.mem_image.mp (Finset.mem_sdiff.mp (hsub (by simp : M.f ∈ _))).1
  have hi₁₂ : i₁ ≠ i₂ := fun heq ↦ hde (by rw [← hi₁_eq, ← hi₂_eq, heq])
  have hi₁₃ : i₁ ≠ i₃ := fun heq ↦ hdf (by rw [← hi₁_eq, ← hi₃_eq, heq])
  have hi₂₃ : i₂ ≠ i₃ := fun heq ↦ hef (by rw [← hi₂_eq, ← hi₃_eq, heq])
  have hK_card : #({i₁, i₂, i₃} : Finset (Fin 6)) = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hi₁₂, hi₁₃]), Finset.card_pair hi₂₃]
  have hdef_pos : 0 < M.d * M.e * M.f := by
    have := hT.two_le_d; have := hT.two_le_e; have := hT.one_le_f; positivity
  have hprod_one : ∏ i ∈ Finset.univ \ ({i₁, i₂, i₃} : Finset (Fin 6)), M.xSeq i = 1 := by
    have hmul := prod_sdiff_mul_eq_def hT {i₁, i₂, i₃}
    rw [Finset.prod_insert (by simp [hi₁₂, hi₁₃]), Finset.prod_pair hi₂₃, hi₁_eq, hi₂_eq, hi₃_eq,
      ← mul_assoc M.d M.e M.f] at hmul
    exact Nat.mul_right_cancel hdef_pos (hmul.trans (one_mul _).symm)
  exact not_prod_sdiff_eq_one_of_card_le_three hT hK_card.le hprod_one

/-- All Group 2 forbidden configurations (`a ≠ b` and `d, e, f` distinct) appear in
`[n]_{p(n)} ∩ (n ^ (1 / 9), n]` with probability tending to `0` as `n → ∞`. -/
theorem tendsto_zero_group2 {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :
    Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ M : ForbiddenTuple,
          isTailForbiddenGroup2 n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S})
      atTop (𝓝 0) := by
  refine macro_tail_bound hp isTailForbiddenGroup2 (Eventually.of_forall fun n M hG2 ↦ ?_)
  refine ⟨(isTailForbiddenGroup2_iff.mp hG2).1, ?_⟩
  have hm_le : group2MatchCount M ≤ 3 := group2MatchCount_le_three M
  have hm_ne3 : group2MatchCount M ≠ 3 := fun hm3 ↦ isTailForbiddenGroup2_three_empty ⟨hG2, hm3⟩
  rcases (by omega :
      group2MatchCount M = 0 ∨ group2MatchCount M = 1 ∨ group2MatchCount M = 2) with
    hm0 | hm1 | hm2
  · exact nine_le_of_group2_zero hG2 hm0
  · exact nine_le_of_group2_one hG2 hm1
  · exact nine_le_of_group2_two hG2 hm2

end Group2

end Papers.arxiv_2512_04916

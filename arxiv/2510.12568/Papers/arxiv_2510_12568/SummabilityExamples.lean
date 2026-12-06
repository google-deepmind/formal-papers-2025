module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilek Söylemez, Mehmet Ünver, "On
   Korovkin-type theorems including exponential test functions on infinite intervals through
   power series convergence", arXiv:2510.12568, https://arxiv.org/abs/2510.12568. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12568.IntegralSummabilityKorovkin

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Concrete Non-Borel Example 2 Witness and Example 3

This module formalizes the bounded non-Borel Abel-to-1 witness completing Example 2 and the
square-index zeroed Szász–Mirakjan operator sequence from Example 3 of Dilek Söylemez and Mehmet
Ünver, *"On Korovkin-type theorems including exponential test functions on infinite intervals
through power series convergence"* (`arXiv:2510.12568`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_12568.bddNonBorelAbelSeq`,
  `Papers.arxiv_2510_12568.abelMethod_isConvergentTo_bddNonBorelAbelSeq`,
  `Papers.arxiv_2510_12568.not_borelMethod_isConvergentTo_bddNonBorelAbelSeq`, and
  `Papers.arxiv_2510_12568.exists_bdd_nonneg_abel_to_one_not_borel`: a concrete `[1, 2]`-valued
  sequence that is strongly Abel convergent to `1` yet fails Borel convergence to any finite limit,
  showing strict separation in Example 2.
* `Papers.arxiv_2510_12568.example3Op`,
  `Papers.arxiv_2510_12568.example3Op_not_tendsto_zero`,
  `Papers.arxiv_2510_12568.tendsto_abel_sq_mul_zero`, and
  `Papers.arxiv_2510_12568.tendsto_example3_abelBorel`: Example 3, proving that
  the square-index zeroed Szász–Mirakjan operators fail classical Boyanov–Veselinov convergence at
  `φ_0 = 1` yet converge uniformly to `φ` in the Abel–Borel sense for every `φ ∈ C_*[0, ∞)`.

## Source correspondence

* Section 4, Example 2 (`main.tex:782-911`): `bddNonBorelAbelSeq`,
  `exists_bdd_nonneg_abel_to_one_not_borel`, `tendsto_example2_bddNonBorelAbelSeq`.
* Section 4, Example 3 (`main.tex:919-1081`), Eqs. (4.20)–(4.24) (`main.tex:924-1068`):
  `example3Op`, `example3Op_not_tendsto_zero`, `tendsto_abel_sq_mul_zero`,
  `tendsto_example3_abelBorel`.

## Formalization Notes

* In Example 3, Eq. (4.24) (`main.tex:1042-1068`) repeats the upper bound
  `(4 - θ_m^2) / (4 e θ_m) → 3 / (4 e) ≠ 0`; here `tendsto_example3_abelBorel` uses the sharp
  vanishing bound `(1 - θ_m^2) / (2 e θ_m) → 0` from `SzaszOperators.lean`. Also, intermediate
  displays in Example 3 (`main.tex:979`, `1037`, `1039`) write `R_m` and `m` instead of
  `S_{k^2+1}` and `k^2+1` in the subtracted square-index sums.
-/

public section

noncomputable section

open Filter Finset Function Metric Set Topology

namespace Papers.arxiv_2510_12568

/-! ### 1. Bounded Non-Borel Abel-to-1 Witness for Example 2 -/

/-- Concrete `[1, 2]`-valued sequence equal to `2` on disjoint blocks `[4^k - 2·2^k, 4^k + 2·2^k]`
for `k ≥ 2` and `1` elsewhere. -/
@[expose, nolint defsWithUnderscore] noncomputable def bddNonBorelAbelSeq (m : ℕ) : ℝ :=
  if ∃ k < m + 1, 2 ≤ k ∧ 4 ^ k - 2 * 2 ^ k ≤ m ∧ m ≤ 4 ^ k + 2 * 2 ^ k
  then 2 else 1

/-- Definitional characterization of `bddNonBorelAbelSeq`. -/
theorem bddNonBorelAbelSeq_def (m : ℕ) :
    bddNonBorelAbelSeq m =
      if ∃ k < m + 1, 2 ≤ k ∧ 4 ^ k - 2 * 2 ^ k ≤ m ∧ m ≤ 4 ^ k + 2 * 2 ^ k
      then 2 else 1 :=
  rfl

/-- Lower bound `1 ≤ bddNonBorelAbelSeq m`. -/
theorem one_le_bddNonBorelAbelSeq (m : ℕ) : 1 ≤ bddNonBorelAbelSeq m := by
  rw [bddNonBorelAbelSeq_def]
  split_ifs <;> norm_num

/-- Nonnegativity `0 ≤ bddNonBorelAbelSeq m`. -/
theorem bddNonBorelAbelSeq_nonneg (m : ℕ) : 0 ≤ bddNonBorelAbelSeq m :=
  zero_le_one.trans (one_le_bddNonBorelAbelSeq m)

/-- Upper bound `bddNonBorelAbelSeq m ≤ 2`. -/
theorem bddNonBorelAbelSeq_le_two (m : ℕ) : bddNonBorelAbelSeq m ≤ 2 := by
  rw [bddNonBorelAbelSeq_def]
  split_ifs <;> norm_num

private lemma four_pow_sub_two_mul_two_pow_ge {k : ℕ} (hk : 2 ≤ k) :
    4 ^ (k - 1) ≤ 4 ^ k - 2 * 2 ^ k := by
  have h1 : 1 ≤ k := by omega
  have hp4 : 4 ^ k = 4 * 4 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ']
  have h2_le_prev : 2 ^ k ≤ 4 ^ (k - 1) := by
    have hpow : 2 ^ k ≤ 4 ^ (k - 1) ↔ 2 ^ k ≤ 2 ^ (2 * (k - 1)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [hpow]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma block_card_le (k : ℕ) :
    (Finset.Icc (4 ^ k - 2 * 2 ^ k) (4 ^ k + 2 * 2 ^ k)).card ≤ 4 * 2 ^ k + 1 := by
  rw [Nat.card_Icc]
  omega

private lemma block_disjoint :
    Pairwise (Disjoint on fun k : ℕ ↦
      Finset.Icc (4 ^ (k + 2) - 2 * 2 ^ (k + 2)) (4 ^ (k + 2) + 2 * 2 ^ (k + 2))) := by
  intro k₁ k₂ hne
  wlog hlt : k₁ < k₂
  · exact (this hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)).symm
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  simp only [Finset.mem_Icc] at hm₁ hm₂
  have hsucc : 4 ^ (k₁ + 2) + 2 * 2 ^ (k₁ + 2) <
      4 ^ ((k₁ + 2) + 1) - 2 * 2 ^ ((k₁ + 2) + 1) := by
    have hp4 : 4 ^ ((k₁ + 2) + 1) = 4 * 4 ^ (k₁ + 2) := by rw [pow_succ']
    have hp2 : 2 ^ ((k₁ + 2) + 1) = 2 * 2 ^ (k₁ + 2) := by rw [pow_succ']
    have h4 : 4 ≤ 2 ^ (k₁ + 2) :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 2 ≤ k₁ + 2))
    have hsq : 4 ^ (k₁ + 2) = 2 ^ (k₁ + 2) * 2 ^ (k₁ + 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul, sq]
    have h4e_le_d : 4 * 2 ^ (k₁ + 2) ≤ 4 ^ (k₁ + 2) := by nlinarith
    omega
  have hmono : ∀ j : ℕ, 2 ≤ j → 4 ^ j - 2 * 2 ^ j ≤ 4 ^ (j + 1) - 2 * 2 ^ (j + 1) := by
    intro j hj
    have hp4 : 4 ^ (j + 1) = 4 * 4 ^ j := by rw [pow_succ']
    have hp2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
    have h2le4 : 2 ^ j ≤ 4 ^ j := Nat.pow_le_pow_left (by norm_num) j
    omega
  have hchain : ∀ j : ℕ, k₁ + 1 ≤ j →
      4 ^ ((k₁ + 2) + 1) - 2 * 2 ^ ((k₁ + 2) + 1) ≤ 4 ^ (j + 2) - 2 * 2 ^ (j + 2) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j _ ih => exact ih.trans (hmono (j + 2) (by omega))
  have hchain_k2 := hchain k₂ hlt
  omega

private lemma four_pow_ge_mul_two (k : ℕ) : 2 * k ≤ 4 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ']
    have : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
    omega

private lemma bddNonBorelAbelSeq_eq_two_of_mem {m k : ℕ} (hk : 2 ≤ k)
    (hlo : 4 ^ k - 2 * 2 ^ k ≤ m) (hhi : m ≤ 4 ^ k + 2 * 2 ^ k) :
    bddNonBorelAbelSeq m = 2 := by
  have hk_lt : k < m + 1 := by
    have h1 := four_pow_sub_two_mul_two_pow_ge hk
    have h2 := four_pow_ge_mul_two (k - 1)
    omega
  rw [bddNonBorelAbelSeq_def, ite_eq_left_iff]
  intro hnot
  exfalso
  exact hnot ⟨k, hk_lt, hk, hlo, hhi⟩

private lemma bddNonBorelAbelSeq_eq_one_of_not_exists {m : ℕ}
    (hnot : ¬ ∃ k : ℕ, 2 ≤ k ∧ 4 ^ k - 2 * 2 ^ k ≤ m ∧ m ≤ 4 ^ k + 2 * 2 ^ k) :
    bddNonBorelAbelSeq m = 1 := by
  rw [bddNonBorelAbelSeq_def, ite_eq_right_iff]
  intro hex
  exfalso
  rcases hex with ⟨k, _, hk, hlo, hhi⟩
  exact hnot ⟨k, hk, hlo, hhi⟩

private lemma bddNonBorelAbelSeq_ne_one_exists {m : ℕ} (hm : bddNonBorelAbelSeq m ≠ 1) :
    ∃ k : ℕ, 2 ≤ k ∧ 4 ^ k - 2 * 2 ^ k ≤ m ∧ m ≤ 4 ^ k + 2 * 2 ^ k := by
  by_contra hnot
  exact hm (bddNonBorelAbelSeq_eq_one_of_not_exists hnot)

private lemma pow_le_four_div_sq_mul_sq_ex {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {n : ℕ} (hn : 2 ≤ n) :
    (1 - r) ^ n ≤ 4 / ((n : ℝ) ^ 2 * r ^ 2) := by
  have hy_nonneg : 0 ≤ 1 - r := by linarith
  have hinv_le : 1 - r ≤ (1 + r)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith)]
    nlinarith
  have hpow_le : (1 - r) ^ n ≤ ((1 + r) ^ n)⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ hy_nonneg hinv_le n
  have hbin : (n.choose 2 : ℝ) * r ^ 2 ≤ (1 + r) ^ n := by
    rw [add_comm 1 r, add_pow]
    refine (Finset.single_le_sum (f := fun i : ℕ ↦ r ^ i * 1 ^ (n - i) * (n.choose i : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.2 (by omega : 2 < n + 1))).trans_eq' ?_
    simp [mul_comm]
  have hchoose_ge : (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
    rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num)]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ n)]
    rw [Nat.cast_mul, hn1, Nat.cast_ofNat]
    have hnn : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hlow : (n : ℝ) ^ 2 * r ^ 2 / 4 ≤ (1 + r) ^ n := by
    calc (n : ℝ) ^ 2 * r ^ 2 / 4 = ((n : ℝ) ^ 2 / 4) * r ^ 2 := by ring
      _ ≤ (n.choose 2 : ℝ) * r ^ 2 := mul_le_mul_of_nonneg_right hchoose_ge (sq_nonneg r)
      _ ≤ (1 + r) ^ n := hbin
  have hlow_pos : 0 < (n : ℝ) ^ 2 * r ^ 2 / 4 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    positivity
  refine hpow_le.trans ((inv_anti₀ hlow_pos hlow).trans_eq ?_)
  field_simp

private lemma maj_term_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (k : ℕ) :
    (4 * (2 : ℝ) ^ (k + 2) + 1) * y ^ (4 ^ (k + 1)) ≤
      (17 / (4 * (1 - y) ^ 2)) * (1 / 8 : ℝ) ^ k := by
  set r : ℝ := 1 - y
  have hr_pos : 0 < r := sub_pos.2 hy1
  have hn2 : 2 ≤ 4 ^ (k + 1) :=
    le_trans (by norm_num) (Nat.le_self_pow (Nat.succ_ne_zero k) 4)
  have hy_pow : y ^ (4 ^ (k + 1)) ≤ 4 / ((16 : ℝ) ^ (k + 1) * r ^ 2) := by
    rcases lt_or_ge r 1 with hr_lt | hr_ge
    · have h1 := pow_le_four_div_sq_mul_sq_ex hr_pos hr_lt hn2
      have h16 : ((4 ^ (k + 1) : ℕ) : ℝ) ^ 2 = (16 : ℝ) ^ (k + 1) := by
        push_cast
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have hyr : 1 - r = y := by dsimp [r]; ring
      rwa [hyr, h16] at h1
    · have hyz : y = 0 := by linarith
      subst hyz
      rw [zero_pow (pow_ne_zero _ (Nat.succ_ne_zero _))]
      positivity
  have hcoef : 4 * (2 : ℝ) ^ (k + 2) + 1 ≤ 17 * (2 : ℝ) ^ k := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := by
      simpa only [pow_zero] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.zero_le k)
    have hpow : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by rw [pow_add]; ring
    linarith
  have hfrac : (17 * (2 : ℝ) ^ k) * (4 / ((16 : ℝ) ^ (k + 1) * r ^ 2)) =
      (17 / (4 * r ^ 2)) * (1 / 8 : ℝ) ^ k := by
    rw [pow_succ', show (16 : ℝ) = 2 * 8 by norm_num, mul_pow, one_div_pow]
    have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    have h8ne : (8 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hr_pos.ne', h2ne, h8ne]
    ring
  calc
    (4 * (2 : ℝ) ^ (k + 2) + 1) * y ^ (4 ^ (k + 1))
      ≤ (17 * (2 : ℝ) ^ k) * (4 / ((16 : ℝ) ^ (k + 1) * r ^ 2)) :=
          mul_le_mul hcoef hy_pow (pow_nonneg hy0 _) (by positivity)
    _ = (17 / (4 * r ^ 2)) * (1 / 8 : ℝ) ^ k := hfrac

private lemma summable_maj {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Summable (fun k : ℕ ↦ (4 * (2 : ℝ) ^ (k + 2) + 1) * y ^ (4 ^ (k + 1))) := by
  have hgeo : Summable (fun k : ℕ ↦ (17 / (4 * (1 - y) ^ 2)) * (1 / 8 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact Summable.of_nonneg_of_le (fun k ↦ by positivity) (maj_term_le hy0 hy1) hgeo

private lemma bddNonBorelAbelSeq_tsum_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    (∑' m : ℕ, |bddNonBorelAbelSeq m - 1| * y ^ m) ≤
      ∑' k : ℕ, (4 * (2 : ℝ) ^ (k + 2) + 1) * y ^ (4 ^ (k + 1)) := by
  let S : ℕ → Finset ℕ := fun k ↦
    Finset.Icc (4 ^ (k + 2) - 2 * 2 ^ (k + 2)) (4 ^ (k + 2) + 2 * 2 ^ (k + 2))
  let a : ℕ → ℝ := fun m ↦ |bddNonBorelAbelSeq m - 1| * y ^ m
  let maj : ℕ → ℝ := fun k ↦ (4 * (2 : ℝ) ^ (k + 2) + 1) * y ^ (4 ^ (k + 1))
  have ha_nonneg : ∀ m : ℕ, 0 ≤ a m := fun m ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hy0 m)
  have ha_sum : Summable a := by
    refine Summable.of_nonneg_of_le ha_nonneg (fun m ↦ ?_)
      ((summable_geometric_of_lt_one hy0 hy1).mul_left 1)
    have hbd : |bddNonBorelAbelSeq m - 1| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.2 (one_le_bddNonBorelAbelSeq m))]
      linarith [bddNonBorelAbelSeq_le_two m]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hbd (pow_nonneg hy0 m)
  have hmaj_sum : Summable maj := summable_maj hy0 hy1
  have ha_out : ∀ m : ℕ, (∀ k : ℕ, m ∉ S k) → a m = 0 := by
    intro m hm
    have hnot : ¬ ∃ k : ℕ, 2 ≤ k ∧ 4 ^ k - 2 * 2 ^ k ≤ m ∧ m ≤ 4 ^ k + 2 * 2 ^ k := by
      rintro ⟨k, hk, h1, h2⟩
      exact hm (k - 2) (by
        simp only [S, Finset.mem_Icc, Nat.sub_add_cancel hk]
        exact ⟨h1, h2⟩)
    simp [a, bddNonBorelAbelSeq_eq_one_of_not_exists hnot]
  have hblock_le : ∀ k : ℕ, (∑ m ∈ S k, a m) ≤ maj k := by
    intro k
    have hterm : ∀ m ∈ S k, a m ≤ y ^ (4 ^ (k + 1)) := by
      intro m hm
      simp only [S, Finset.mem_Icc] at hm
      have hbd : |bddNonBorelAbelSeq m - 1| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.2 (one_le_bddNonBorelAbelSeq m))]
        linarith [bddNonBorelAbelSeq_le_two m]
      have hexp_ge : 4 ^ (k + 1) ≤ m :=
        (four_pow_sub_two_mul_two_pow_ge (by omega : 2 ≤ k + 2)).trans hm.1
      have hpow_le : y ^ m ≤ y ^ (4 ^ (k + 1)) := pow_le_pow_of_le_one hy0 hy1.le hexp_ge
      calc
        |bddNonBorelAbelSeq m - 1| * y ^ m ≤ 1 * y ^ m :=
            mul_le_mul_of_nonneg_right hbd (pow_nonneg hy0 m)
        _ = y ^ m := one_mul _
        _ ≤ y ^ (4 ^ (k + 1)) := hpow_le
    calc
      ∑ m ∈ S k, a m ≤ ∑ _m ∈ S k, y ^ (4 ^ (k + 1)) := Finset.sum_le_sum hterm
      _ = ((S k).card : ℝ) * y ^ (4 ^ (k + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (2 : ℝ) ^ (k + 2) + 1) * y ^ (4 ^ (k + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hy0 _)
          have hcard : (S k).card ≤ 4 * 2 ^ (k + 2) + 1 := block_card_le (k + 2)
          exact_mod_cast hcard
  refine ha_sum.tsum_le_of_sum_le fun M_fin ↦ ?_
  by_cases hM : M_fin.Nonempty
  · set K_max : ℕ := M_fin.sup id + 1
    have hsub : ∀ m ∈ M_fin, a m ≠ 0 → m ∈ (Finset.range K_max).biUnion S := by
      intro m hm hne
      have hm_lt : m < K_max := Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)
      have hex : ∃ k : ℕ, m ∈ S k := by
        by_contra hnot
        push Not at hnot
        exact hne (ha_out m hnot)
      obtain ⟨k, hk⟩ := hex
      refine Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 ?_, hk⟩
      have hk_le : k ≤ m := by
        have hm1 : 4 ^ (k + 1) ≤ m :=
          (four_pow_sub_two_mul_two_pow_ge (by omega : 2 ≤ k + 2)).trans (Finset.mem_Icc.1 hk).1
        have hk4 : k ≤ 4 ^ (k + 1) := by
          have := four_pow_ge_mul_two (k + 1)
          omega
        exact hk4.trans hm1
      exact hk_le.trans_lt hm_lt
    calc
      ∑ m ∈ M_fin, a m ≤ ∑ m ∈ M_fin.filter (fun m ↦ a m ≠ 0), a m := by
          rw [← Finset.sum_filter_ne_zero]
      _ ≤ ∑ m ∈ (Finset.range K_max).biUnion S, a m :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
            simp only [Finset.mem_filter] at hm
            exact hsub m hm.1 hm.2) fun _ _ _ ↦ ha_nonneg _
      _ = ∑ k ∈ Finset.range K_max, ∑ m ∈ S k, a m :=
          Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦ block_disjoint hne)
      _ ≤ ∑ k ∈ Finset.range K_max, maj k := Finset.sum_le_sum fun k _ ↦ hblock_le k
      _ ≤ ∑' k : ℕ, maj k := hmaj_sum.sum_le_tsum (Finset.range K_max) fun k _ ↦ by
          dsimp [maj]; positivity
  · rw [Finset.not_nonempty_iff_eq_empty] at hM
    subst hM
    simp only [Finset.sum_empty]
    exact tsum_nonneg fun _ ↦ by positivity

private lemma maj_head_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) {K : ℕ}
    (hpow : (4 : ℝ) ^ K ≤ (1 - y)⁻¹) :
    (1 - y) * ∑ k ∈ Finset.range (K - 1), (4 * (2 : ℝ) ^ (k + 2) + 1) * y ^ (4 ^ (k + 1)) ≤
      17 * (1 / 2 : ℝ) ^ K := by
  have hr_pos : 0 < 1 - y := sub_pos.2 hy1
  have hsum_le :
      ∑ k ∈ Finset.range (K - 1), (4 * (2 : ℝ) ^ (k + 2) + 1) * y ^ (4 ^ (k + 1)) ≤
        17 * (2 : ℝ) ^ K := by
    calc
      ∑ k ∈ Finset.range (K - 1), (4 * (2 : ℝ) ^ (k + 2) + 1) * y ^ (4 ^ (k + 1))
        ≤ ∑ k ∈ Finset.range (K - 1), 17 * (2 : ℝ) ^ k := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := by
              simpa only [pow_zero] using
                pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.zero_le k)
            have hpow2 : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by rw [pow_add]; ring
            have hle1 : 4 * (2 : ℝ) ^ (k + 2) + 1 ≤ 17 * (2 : ℝ) ^ k := by linarith
            exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hy0 hy1.le)).trans hle1
      _ = 17 * ∑ k ∈ Finset.range (K - 1), (2 : ℝ) ^ k := by rw [Finset.mul_sum]
      _ ≤ 17 * (2 : ℝ) ^ K := by
          have hgeom := mul_geom_sum (2 : ℝ) (K - 1)
          have hpow_le : (2 : ℝ) ^ (K - 1) ≤ (2 : ℝ) ^ K :=
            pow_le_pow_right₀ (by norm_num) (Nat.sub_le K 1)
          linarith
  have hr_le : 1 - y ≤ (4 : ℝ)⁻¹ ^ K := by
    rw [inv_pow]
    exact (le_inv_comm₀ hr_pos (by positivity)).2 hpow
  calc
    (1 - y) * ∑ k ∈ Finset.range (K - 1), (4 * (2 : ℝ) ^ (k + 2) + 1) * y ^ (4 ^ (k + 1))
      ≤ (1 - y) * (17 * (2 : ℝ) ^ K) := mul_le_mul_of_nonneg_left hsum_le hr_pos.le
    _ ≤ (4 : ℝ)⁻¹ ^ K * (17 * (2 : ℝ) ^ K) := mul_le_mul_of_nonneg_right hr_le (by positivity)
    _ = 17 * (1 / 2 : ℝ) ^ K := by rw [mul_left_comm, ← mul_pow]; norm_num

private lemma maj_tail_eval (r : ℝ) (hr_pos : 0 < r) {K : ℕ} (hK : 1 ≤ K) :
    (∑' j : ℕ, (17 / (4 * r ^ 2)) * (1 / 8 : ℝ) ^ (j + (K - 1))) =
      (272 / 7 : ℝ) * r⁻¹ ^ 2 * (1 / 8 : ℝ) ^ K := by
  have hfact : (fun j : ℕ ↦ (17 / (4 * r ^ 2)) * (1 / 8 : ℝ) ^ (j + (K - 1))) =
      fun j : ℕ ↦ ((17 / (4 * r ^ 2)) * (1 / 8 : ℝ) ^ (K - 1)) * (1 / 8 : ℝ) ^ j := by
    ext j
    rw [add_comm j (K - 1), pow_add]
    ring
  have hpow_idx : (1 / 8 : ℝ) ^ (K - 1) = 8 * (1 / 8 : ℝ) ^ K := by
    conv_rhs => rw [← Nat.sub_add_cancel hK, pow_succ']
    ring
  rw [hfact, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), hpow_idx]
  have hgeo8 : (1 - (1 / 8 : ℝ))⁻¹ = (8 / 7 : ℝ) := by norm_num
  rw [hgeo8, div_eq_mul_inv, mul_inv, ← inv_pow r 2]
  field_simp [hr_pos.ne']
  norm_num

private lemma maj_tail_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) {K : ℕ} (hK : 1 ≤ K)
    (hr_lt : (1 - y)⁻¹ < (4 : ℝ) ^ (K + 1)) :
    (1 - y) * ∑' j : ℕ, (4 * (2 : ℝ) ^ (j + (K - 1) + 2) + 1) * y ^ (4 ^ (j + (K - 1) + 1)) ≤
      156 * (1 / 2 : ℝ) ^ K := by
  have hr_pos : 0 < 1 - y := sub_pos.2 hy1
  have hmaj_sum : Summable (fun k : ℕ ↦ (4 * (2 : ℝ) ^ (k + 2) + 1) * y ^ (4 ^ (k + 1))) :=
    summable_maj hy0 hy1
  have hmaj_shift := (summable_nat_add_iff (K - 1)).2 hmaj_sum
  have hbase : Summable (fun k : ℕ ↦ (17 / (4 * (1 - y) ^ 2)) * (1 / 8 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (17 / (4 * (1 - y) ^ 2))
  have hdom_tail := (summable_nat_add_iff (K - 1)).2 hbase
  have htsum_tail :=
    Summable.tsum_le_tsum (fun j ↦ maj_term_le hy0 hy1 (j + (K - 1))) hmaj_shift hdom_tail
  have htsum_eq := htsum_tail.trans_eq (maj_tail_eval (1 - y) hr_pos hK)
  have hr_mul :
      (1 - y) * ∑' j : ℕ, (4 * (2 : ℝ) ^ (j + (K - 1) + 2) + 1) * y ^ (4 ^ (j + (K - 1) + 1)) ≤
        (1 - y) * ((272 / 7 : ℝ) * (1 - y)⁻¹ ^ 2 * (1 / 8 : ℝ) ^ K) :=
    mul_le_mul_of_nonneg_left htsum_eq hr_pos.le
  have hr_bound :
      (1 - y) * ((272 / 7 : ℝ) * (1 - y)⁻¹ ^ 2 * (1 / 8 : ℝ) ^ K) ≤ 156 * (1 / 2 : ℝ) ^ K := by
    have hsq : (1 - y) * (1 - y)⁻¹ ^ 2 = (1 - y)⁻¹ := by
      rw [sq, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
    have hr_inv_le : (1 - y)⁻¹ ≤ 4 * (4 : ℝ) ^ K := by
      have h := hr_lt.le
      rwa [pow_succ'] at h
    have h8_eq : (4 : ℝ) ^ K * (1 / 8 : ℝ) ^ K = (1 / 2 : ℝ) ^ K := by
      rw [← mul_pow]
      norm_num
    have hhalf : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := pow_nonneg (by norm_num) K
    calc
      (1 - y) * ((272 / 7 : ℝ) * (1 - y)⁻¹ ^ 2 * (1 / 8 : ℝ) ^ K)
        = (272 / 7 : ℝ) * ((1 - y) * (1 - y)⁻¹ ^ 2) * (1 / 8 : ℝ) ^ K := by ring
      _ = (272 / 7 : ℝ) * (1 - y)⁻¹ * (1 / 8 : ℝ) ^ K := by rw [hsq]
      _ ≤ (272 / 7 : ℝ) * (4 * (4 : ℝ) ^ K) * (1 / 8 : ℝ) ^ K := by
          have h1 : (272 / 7 : ℝ) * (1 - y)⁻¹ ≤ (272 / 7 : ℝ) * (4 * (4 : ℝ) ^ K) :=
            mul_le_mul_of_nonneg_left hr_inv_le (by norm_num)
          exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num) K)
      _ = (1088 / 7 : ℝ) * ((4 : ℝ) ^ K * (1 / 8 : ℝ) ^ K) := by ring
      _ = (1088 / 7 : ℝ) * (1 / 2 : ℝ) ^ K := by rw [h8_eq]
      _ ≤ 156 * (1 / 2 : ℝ) ^ K := mul_le_mul_of_nonneg_right (by norm_num) hhalf
  exact hr_mul.trans hr_bound

/-- Strong Abel convergence of `bddNonBorelAbelSeq` to `1`:
`(1 - y) * ∑' m, |bddNonBorelAbelSeq m - 1| * y ^ m → 0` as `0 < y → 1⁻`. -/
theorem tendsto_one_sub_mul_tsum_abs_bddNonBorelAbelSeq_sub_one :
    Tendsto (fun y : ℝ ↦ (1 - y) * ∑' m : ℕ, |bddNonBorelAbelSeq m - 1| * y ^ m)
      (𝓝[<] 1) (𝓝 0) := by
  let K : ℝ → ℕ := fun y ↦ Nat.log 4 ⌊(1 - y)⁻¹⌋₊
  have hK_top : Tendsto K (𝓝[<] 1) atTop := by
    have hr_pos : Tendsto (fun y : ℝ ↦ 1 - y) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (by filter_upwards [self_mem_nhdsWithin] with y hy; exact sub_pos.2 hy)
      have hc : Continuous (fun y : ℝ ↦ 1 - y) := continuous_const.sub continuous_id
      simpa only [sub_self] using
        (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hfloor_top : Tendsto (fun y : ℝ ↦ ⌊(1 - y)⁻¹⌋₊) (𝓝[<] 1) atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp hr_pos)
    rw [Filter.tendsto_atTop] at hfloor_top ⊢
    intro M
    filter_upwards [hfloor_top (4 ^ M)] with y hy
    exact (Nat.le_log_iff_pow_le (by norm_num) (by
      have : 0 < 4 ^ M := pow_pos (by norm_num) M; omega)).2 hy
  have hupper_lim : Tendsto (fun y : ℝ ↦ (173 : ℝ) * (1 / 2 : ℝ) ^ K y) (𝓝[<] 1) (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (173 : ℝ) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (173 : ℝ)
    exact hpow.comp hK_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y ⟨hy0, hy1⟩
    exact mul_nonneg (sub_pos.2 hy1).le
      (tsum_nonneg fun m ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hy0.le m))
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (15 / 16 : ℝ) < 1)] with y ⟨hy_lo, hy1⟩
    have hy0 : 0 ≤ y := by linarith
    set r : ℝ := 1 - y
    have hr_pos : 0 < r := sub_pos.2 hy1
    have hr_inv_gt16 : 16 < r⁻¹ := by
      rw [← one_div, lt_div_iff₀ hr_pos]; dsimp [r]; linarith
    have hfloor_ge16 : 16 ≤ ⌊r⁻¹⌋₊ := Nat.le_floor (by exact_mod_cast hr_inv_gt16.le)
    have hfloor_ne0 : ⌊r⁻¹⌋₊ ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) hfloor_ge16)
    have hK_ge2 : 2 ≤ K y :=
      (Nat.le_log_iff_pow_le (by norm_num) hfloor_ne0).2 (by norm_num; exact hfloor_ge16)
    have hpow_le_r_inv : (4 : ℝ) ^ K y ≤ r⁻¹ := by
      have hnat : 4 ^ K y ≤ ⌊r⁻¹⌋₊ := Nat.pow_log_le_self 4 hfloor_ne0
      have hcast : ((4 ^ K y : ℕ) : ℝ) ≤ (⌊r⁻¹⌋₊ : ℝ) := by exact_mod_cast hnat
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        hcast.trans (Nat.floor_le (inv_pos.2 hr_pos).le)
    have hr_inv_lt_pow : r⁻¹ < (4 : ℝ) ^ (K y + 1) := by
      have hnat1 : ⌊r⁻¹⌋₊ + 1 ≤ 4 ^ (K y + 1) := Nat.lt_pow_succ_log_self (by norm_num) ⌊r⁻¹⌋₊
      have hcast : (⌊r⁻¹⌋₊ : ℝ) + 1 ≤ ((4 ^ (K y + 1) : ℕ) : ℝ) := by exact_mod_cast hnat1
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.lt_floor_add_one r⁻¹).trans_le hcast
    have hmaj_sum := summable_maj hy0 hy1
    have hsplit_maj := hmaj_sum.sum_add_tsum_nat_add (K y - 1)
    have hhead := maj_head_le hy0 hy1 hpow_le_r_inv
    have htail := maj_tail_le hy0 hy1 (by omega : 1 ≤ K y) hr_inv_lt_pow
    calc
      (1 - y) * ∑' m : ℕ, |bddNonBorelAbelSeq m - 1| * y ^ m
        ≤ r * ∑' k : ℕ, (4 * (2 : ℝ) ^ (k + 2) + 1) * y ^ (4 ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left (bddNonBorelAbelSeq_tsum_le hy0 hy1) hr_pos.le
      _ = r * (∑ k ∈ Finset.range (K y - 1), (4 * (2 : ℝ) ^ (k + 2) + 1) * y ^ (4 ^ (k + 1)) +
            ∑' j : ℕ, (4 * (2 : ℝ) ^ (j + (K y - 1) + 2) + 1) * y ^ (4 ^ (j + (K y - 1) + 1))) := by
            rw [← hsplit_maj]
      _ = r * ∑ k ∈ Finset.range (K y - 1), (4 * (2 : ℝ) ^ (k + 2) + 1) * y ^ (4 ^ (k + 1)) +
            r * ∑' j : ℕ,
              (4 * (2 : ℝ) ^ (j + (K y - 1) + 2) + 1) * y ^ (4 ^ (j + (K y - 1) + 1)) := by
            rw [mul_add]
      _ ≤ 17 * (1 / 2 : ℝ) ^ K y + 156 * (1 / 2 : ℝ) ^ K y := add_le_add hhead htail
      _ = 173 * (1 / 2 : ℝ) ^ K y := by ring

/-- `bddNonBorelAbelSeq` is Abel convergent to `1`. -/
theorem abelMethod_isConvergentTo_bddNonBorelAbelSeq :
    abelMethod.IsConvergentTo bddNonBorelAbelSeq 1 := by
  rw [abelMethod_isConvergentTo_iff]
  refine ⟨fun y hy0 hy1 ↦ ?_, ?_⟩
  · refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hy0.le hy1).mul_left 2) fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bddNonBorelAbelSeq_nonneg m),
      abs_of_nonneg (pow_nonneg hy0.le m)]
    exact (mul_le_mul_of_nonneg_right
      (bddNonBorelAbelSeq_le_two m) (pow_nonneg hy0.le m)).trans (by ring_nf; rfl)
  · have hadd : Tendsto (fun y : ℝ ↦ (1 - y) * ∑' m : ℕ, |bddNonBorelAbelSeq m - 1| * y ^ m + 1)
        (𝓝[<] 1) (𝓝 (0 + 1)) :=
      tendsto_one_sub_mul_tsum_abs_bddNonBorelAbelSeq_sub_one.add tendsto_const_nhds
    simp only [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y ⟨hy0, hy1⟩
    have hgeom : Summable (fun m : ℕ ↦ y ^ m) := summable_geometric_of_lt_one hy0.le hy1
    have htot : Summable (fun m : ℕ ↦ bddNonBorelAbelSeq m * y ^ m) := by
      refine Summable.of_norm_bounded (hgeom.mul_left 2) fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bddNonBorelAbelSeq_nonneg m),
        abs_of_nonneg (pow_nonneg hy0.le m)]
      exact (mul_le_mul_of_nonneg_right
        (bddNonBorelAbelSeq_le_two m) (pow_nonneg hy0.le m)).trans (by ring_nf; rfl)
    have htsum_sub : (∑' m : ℕ, |bddNonBorelAbelSeq m - 1| * y ^ m) =
        (∑' m : ℕ, bddNonBorelAbelSeq m * y ^ m) - ∑' m : ℕ, y ^ m := by
      rw [← htot.tsum_sub hgeom]
      exact tsum_congr fun m ↦ by
        rw [abs_of_nonneg (sub_nonneg.2 (one_le_bddNonBorelAbelSeq m))]
        ring
    rw [htsum_sub, tsum_geometric_of_lt_one hy0.le hy1, mul_sub,
      mul_inv_cancel₀ (sub_pos.2 hy1).ne', sub_add_cancel]

private lemma poisson_sq_diff_sum (y : ℝ) :
    (∑' m : ℕ, ((m : ℝ) - y) ^ 2 * (Real.exp (-y) * y ^ m / (Nat.factorial m : ℝ))) = y := by
  have hs0 : Summable (fun m : ℕ ↦ y ^ m / (Nat.factorial m : ℝ)) :=
    Real.summable_pow_div_factorial y
  have hs1 : Summable (fun m : ℕ ↦ (m : ℝ) * (y ^ m / (Nat.factorial m : ℝ))) := by
    have h := hs0.mul_left y
    have hshift : Summable (fun m : ℕ ↦
        ((m + 1 : ℕ) : ℝ) * (y ^ (m + 1) / ((Nat.factorial (m + 1)) : ℝ))) := by
      refine h.congr fun m ↦ ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ']
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm1]
    exact (summable_nat_add_iff 1).1 hshift
  have hs2 : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 2) * (y ^ m / (Nat.factorial m : ℝ))) := by
    have hshift : Summable (fun m : ℕ ↦
        ((m + 1 : ℕ) : ℝ) ^ 2 * (y ^ (m + 1) / ((Nat.factorial (m + 1)) : ℝ))) := by
      have hcomb : Summable (fun m : ℕ ↦
          y * ((m : ℝ) * (y ^ m / (Nat.factorial m : ℝ))) +
          y * (y ^ m / (Nat.factorial m : ℝ))) :=
        (hs1.mul_left y).add (hs0.mul_left y)
      refine hcomb.congr fun m ↦ ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ']
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm1]
      ring
    exact (summable_nat_add_iff 1).1 hshift
  have ht0 : (∑' m : ℕ, y ^ m / (Nat.factorial m : ℝ)) = Real.exp y := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have ht1 : (∑' m : ℕ, (m : ℝ) * (y ^ m / (Nat.factorial m : ℝ))) = y * Real.exp y := by
    rw [hs1.tsum_eq_zero_add]
    have hzero : ((0 : ℕ) : ℝ) * (y ^ 0 / (Nat.factorial 0 : ℝ)) = 0 := by simp
    rw [hzero, zero_add]
    have hshift : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (y ^ (m + 1) / ((Nat.factorial (m + 1)) : ℝ))) =
        fun m : ℕ ↦ y * (y ^ m / (Nat.factorial m : ℝ)) := by
      ext m
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ']
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm1]
    simp_rw [hshift, tsum_mul_left, ht0]
  have ht2 : (∑' m : ℕ, ((m : ℝ) ^ 2) * (y ^ m / (Nat.factorial m : ℝ))) =
      (y ^ 2 + y) * Real.exp y := by
    rw [hs2.tsum_eq_zero_add]
    have hzero : ((0 : ℕ) : ℝ) ^ 2 * (y ^ 0 / (Nat.factorial 0 : ℝ)) = 0 := by simp
    rw [hzero, zero_add]
    have hshift : (fun m : ℕ ↦
        ((m + 1 : ℕ) : ℝ) ^ 2 * (y ^ (m + 1) / ((Nat.factorial (m + 1)) : ℝ))) =
        fun m : ℕ ↦
          y * ((m : ℝ) * (y ^ m / (Nat.factorial m : ℝ))) +
          y * (y ^ m / (Nat.factorial m : ℝ)) := by
      ext m
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ']
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm1]
      ring
    simp_rw [hshift]
    rw [(hs1.mul_left y).tsum_add (hs0.mul_left y), tsum_mul_left, tsum_mul_left, ht1, ht0]
    ring
  have hsplit : (fun m : ℕ ↦ ((m : ℝ) - y) ^ 2 * (Real.exp (-y) * y ^ m / (Nat.factorial m : ℝ))) =
      fun m : ℕ ↦ Real.exp (-y) * ((((m : ℝ) ^ 2) * (y ^ m / (Nat.factorial m : ℝ))) +
        ((-2 * y) * ((m : ℝ) * (y ^ m / (Nat.factorial m : ℝ))) +
          y ^ 2 * (y ^ m / (Nat.factorial m : ℝ)))) := by
    ext m
    ring
  rw [hsplit, tsum_mul_left, hs2.tsum_add ((hs1.mul_left (-2 * y)).add (hs0.mul_left (y ^ 2))),
    (hs1.mul_left (-2 * y)).tsum_add (hs0.mul_left (y ^ 2)), tsum_mul_left, tsum_mul_left,
    ht2, ht1, ht0]
  have hexp : Real.exp (-y) * Real.exp y = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    Real.exp (-y) * ((y ^ 2 + y) * Real.exp y + (-2 * y * (y * Real.exp y) + y ^ 2 * Real.exp y))
      = (Real.exp (-y) * Real.exp y) * y := by ring
    _ = y := by rw [hexp, one_mul]

private lemma poisson_sq_diff_summable (y : ℝ) :
    Summable (fun m : ℕ ↦
      ((m : ℝ) - y) ^ 2 * (Real.exp (-y) * y ^ m / (Nat.factorial m : ℝ))) := by
  have hs0 := Real.summable_pow_div_factorial y
  have hs1 : Summable (fun m : ℕ ↦ (m : ℝ) * (y ^ m / (Nat.factorial m : ℝ))) := by
    have h := hs0.mul_left y
    have hshift : Summable (fun m : ℕ ↦
        ((m + 1 : ℕ) : ℝ) * (y ^ (m + 1) / ((Nat.factorial (m + 1)) : ℝ))) := by
      refine h.congr fun m ↦ ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ']
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm1]
    exact (summable_nat_add_iff 1).1 hshift
  have hs2 : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 2) * (y ^ m / (Nat.factorial m : ℝ))) := by
    have hshift : Summable (fun m : ℕ ↦
        ((m + 1 : ℕ) : ℝ) ^ 2 * (y ^ (m + 1) / ((Nat.factorial (m + 1)) : ℝ))) := by
      have hcomb := (hs1.mul_left y).add (hs0.mul_left y)
      refine hcomb.congr fun m ↦ ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ']
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm1]
      ring
    exact (summable_nat_add_iff 1).1 hshift
  have htot := ((hs2.add ((hs1.mul_left (-2 * y)).add (hs0.mul_left (y ^ 2))))).mul_left
    (Real.exp (-y))
  exact htot.congr fun m ↦ by ring

/-- `bddNonBorelAbelSeq` is not Borel convergent to any finite limit `L`. -/
theorem not_borelMethod_isConvergentTo_bddNonBorelAbelSeq (L : ℝ) :
    ¬ borelMethod.IsConvergentTo bddNonBorelAbelSeq L := by
  intro hconv
  rw [borelMethod_isConvergentTo_iff] at hconv
  have hb_at_0 : ∀ y : ℝ, 0 < y →
      Real.exp (-y) * ∑' m : ℕ, bddNonBorelAbelSeq m / (Nat.factorial m : ℝ) * y ^ m =
        1 + ∑' m : ℕ,
          (bddNonBorelAbelSeq m - 1) * (Real.exp (-y) * y ^ m / (Nat.factorial m : ℝ)) := by
    intro y hy
    have hsum1 := hconv.1 y hy
    have hsum0 : Summable (fun m : ℕ ↦ y ^ m / (Nat.factorial m : ℝ)) :=
      Real.summable_pow_div_factorial y
    have hdiff : (∑' m : ℕ, (bddNonBorelAbelSeq m - 1) / (Nat.factorial m : ℝ) * y ^ m) =
        (∑' m : ℕ, bddNonBorelAbelSeq m / (Nat.factorial m : ℝ) * y ^ m) - Real.exp y := by
      have hterm : (fun m : ℕ ↦ (bddNonBorelAbelSeq m - 1) / (Nat.factorial m : ℝ) * y ^ m) =
          fun m : ℕ ↦ bddNonBorelAbelSeq m / (Nat.factorial m : ℝ) * y ^ m -
            y ^ m / (Nat.factorial m : ℝ) := by
        ext m; ring
      rw [hterm, hsum1.tsum_sub hsum0, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hmul : (∑' m : ℕ, (bddNonBorelAbelSeq m - 1) *
          (Real.exp (-y) * y ^ m / (Nat.factorial m : ℝ))) =
        Real.exp (-y) * ∑' m : ℕ, (bddNonBorelAbelSeq m - 1) / (Nat.factorial m : ℝ) * y ^ m := by
      rw [← tsum_mul_left]
      exact tsum_congr fun m ↦ by ring
    rw [hmul, hdiff, mul_sub, mul_comm (Real.exp (-y)) (Real.exp y), ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]
    ring
  have hlim_seq : Tendsto (fun y : ℝ ↦ Real.exp (-y) *
      ∑' m : ℕ, bddNonBorelAbelSeq m / (Nat.factorial m : ℝ) * y ^ m) atTop (𝓝 L) := hconv.2
  have hL_ge : (7 / 4 : ℝ) ≤ L := by
    have hsub_ge : Tendsto (fun k : ℕ ↦ Real.exp (-((4 : ℝ) ^ (k + 2))) *
        ∑' m : ℕ, bddNonBorelAbelSeq m / (Nat.factorial m : ℝ) * ((4 : ℝ) ^ (k + 2)) ^ m)
        atTop (𝓝 L) :=
      hlim_seq.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp
        (tendsto_add_atTop_nat 2))
    refine ge_of_tendsto hsub_ge ?_
    filter_upwards [eventually_ge_atTop 0] with k _
    set n : ℕ := 4 ^ (k + 2)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hb_n :
        Real.exp (-((4 : ℝ) ^ (k + 2))) *
            ∑' m : ℕ, bddNonBorelAbelSeq m / (Nat.factorial m : ℝ) * ((4 : ℝ) ^ (k + 2)) ^ m =
          1 + ∑' m : ℕ,
            (bddNonBorelAbelSeq m - 1) *
              (Real.exp (-(n : ℝ)) * (n : ℝ) ^ m / (Nat.factorial m : ℝ)) := by
      simpa only [n, Nat.cast_pow, Nat.cast_ofNat] using hb_at_0 (n : ℝ) hn_pos
    rw [hb_n]
    let p : ℕ → ℝ := fun m ↦ Real.exp (-(n : ℝ)) * (n : ℝ) ^ m / (Nat.factorial m : ℝ)
    have hp_nonneg : ∀ m : ℕ, 0 ≤ p m := fun m ↦ by dsimp [p]; positivity
    have hp_sum : Summable p :=
      ((Real.summable_pow_div_factorial (n : ℝ)).mul_left (Real.exp (-(n : ℝ)))).congr
        fun m ↦ by dsimp [p]; ring
    have hp_tot : ∑' m : ℕ, p m = 1 := by
      have hp_eq : (∑' m : ℕ, p m) =
          ∑' m : ℕ, Real.exp (-(n : ℝ)) * ((n : ℝ) ^ m / (Nat.factorial m : ℝ)) :=
        tsum_congr fun m ↦ by simp only [p, mul_div_assoc]
      rw [hp_eq, tsum_mul_left, show (∑' m : ℕ, (n : ℝ) ^ m / (Nat.factorial m : ℝ)) =
        Real.exp (n : ℝ) by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div],
        ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    let S_k : Finset ℕ := Finset.Icc (4 ^ (k + 2) - 2 * 2 ^ (k + 2))
      (4 ^ (k + 2) + 2 * 2 ^ (k + 2))
    have hp_diff : Summable (fun m : ℕ ↦ (bddNonBorelAbelSeq m - 1) * p m) := by
      refine Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg (sub_nonneg.2 (one_le_bddNonBorelAbelSeq m)) (hp_nonneg m))
        (fun m ↦ ?_) hp_sum
      have hle : bddNonBorelAbelSeq m - 1 ≤ 1 := by linarith [bddNonBorelAbelSeq_le_two m]
      exact mul_le_of_le_one_left (hp_nonneg m) hle
    have hblock_sum : (∑ m ∈ S_k, p m) ≤ ∑' m : ℕ, (bddNonBorelAbelSeq m - 1) * p m := by
      calc
        ∑ m ∈ S_k, p m = ∑ m ∈ S_k, (bddNonBorelAbelSeq m - 1) * p m := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hm' := Finset.mem_Icc.1 hm
            have hval : bddNonBorelAbelSeq m = 2 :=
              bddNonBorelAbelSeq_eq_two_of_mem (by omega) hm'.1 hm'.2
            rw [hval]
            ring
        _ ≤ ∑' m : ℕ, (bddNonBorelAbelSeq m - 1) * p m :=
            hp_diff.sum_le_tsum S_k fun m _ ↦
              mul_nonneg (sub_nonneg.2 (one_le_bddNonBorelAbelSeq m)) (hp_nonneg m)
    have hcomp_sum : (∑' m : ℕ, p m) = (∑ m ∈ S_k, p m) +
        ∑' m : ℕ, (if m ∈ S_k then 0 else p m) := by
      have hind : Summable (fun m : ℕ ↦ if m ∈ S_k then p m else 0) :=
        Summable.of_nonneg_of_le (fun m ↦ by by_cases hm : m ∈ S_k <;> simp [hm, hp_nonneg m])
          (fun m ↦ by by_cases hm : m ∈ S_k <;> simp [hm, hp_nonneg m]) hp_sum
      have hindc : Summable (fun m : ℕ ↦ if m ∈ S_k then 0 else p m) :=
        Summable.of_nonneg_of_le (fun m ↦ by by_cases hm : m ∈ S_k <;> simp [hm, hp_nonneg m])
          (fun m ↦ by by_cases hm : m ∈ S_k <;> simp [hm, hp_nonneg m]) hp_sum
      have hpt : (∑' m : ℕ, p m) = ∑' m : ℕ,
          ((if m ∈ S_k then p m else 0) + (if m ∈ S_k then 0 else p m)) :=
        tsum_congr fun m ↦ by split_ifs <;> ring
      have htsum_fin : (∑' m : ℕ, if m ∈ S_k then p m else 0) = ∑ m ∈ S_k, p m := by
        rw [tsum_eq_sum (s := S_k) fun m hm ↦ by simp [hm]]
        exact Finset.sum_congr rfl fun m hm ↦ by simp [hm]
      rw [hpt, hind.tsum_add hindc, htsum_fin]
    have hcheb : (∑' m : ℕ, if m ∈ S_k then 0 else p m) ≤ 1 / 4 := by
      have hsq_sum : Summable (fun m : ℕ ↦ ((m : ℝ) - (n : ℝ)) ^ 2 * p m) :=
        poisson_sq_diff_summable (n : ℝ)
      have hterm_le : ∀ m : ℕ, (if m ∈ S_k then (0 : ℝ) else p m) ≤
          (((m : ℝ) - (n : ℝ)) ^ 2 / (4 * (n : ℝ))) * p m := by
        intro m
        split_ifs with hm
        · positivity
        · have hnot : m < 4 ^ (k + 2) - 2 * 2 ^ (k + 2) ∨
              4 ^ (k + 2) + 2 * 2 ^ (k + 2) < m := by
            simp only [S_k, Finset.mem_Icc] at hm
            omega
          have hdist : 2 * (2 : ℝ) ^ (k + 2) ≤ |(m : ℝ) - (n : ℝ)| := by
            have hn_eq : (n : ℝ) = (4 : ℝ) ^ (k + 2) := by push_cast [n]; norm_num
            have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by positivity
            have h2k : (2 : ℝ) * (2 : ℝ) ^ (k + 2) ≤ (4 : ℝ) ^ (k + 2) := by
              have : 2 * 2 ^ (k + 2) ≤ 4 ^ (k + 2) := by
                have h4 : 4 ≤ 2 ^ (k + 2) :=
                  le_trans (by norm_num)
                    (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 2 ≤ k + 2))
                have hp4 : 4 ^ (k + 2) = 2 ^ (k + 2) * 2 ^ (k + 2) := by
                  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul, sq]
                nlinarith
              exact_mod_cast this
            rcases hnot with hlt | hgt
            · have hlt' : (m : ℝ) ≤ (4 : ℝ) ^ (k + 2) - 2 * (2 : ℝ) ^ (k + 2) := by
                have hnat : m + 2 * 2 ^ (k + 2) ≤ 4 ^ (k + 2) := by omega
                have hcast : (m : ℝ) + 2 * (2 : ℝ) ^ (k + 2) ≤ (4 : ℝ) ^ (k + 2) := by
                  exact_mod_cast hnat
                linarith
              rw [hn_eq, abs_of_nonpos (by linarith)]
              linarith
            · have hgt' : (4 : ℝ) ^ (k + 2) + 2 * (2 : ℝ) ^ (k + 2) ≤ (m : ℝ) := by
                exact_mod_cast hgt.le
              rw [hn_eq, abs_of_nonneg (by linarith)]
              linarith
          have hsq : 4 * (n : ℝ) ≤ ((m : ℝ) - (n : ℝ)) ^ 2 := by
            have hn_eq : (n : ℝ) = ((2 : ℝ) ^ (k + 2)) ^ 2 := by
              push_cast [n]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
            have h1 : (2 * (2 : ℝ) ^ (k + 2)) ^ 2 ≤ ((m : ℝ) - (n : ℝ)) ^ 2 := by
              have hneg : -|(m : ℝ) - (n : ℝ)| ≤ 2 * (2 : ℝ) ^ (k + 2) :=
                (neg_nonpos.2 (abs_nonneg _)).trans (by positivity)
              simpa only [sq_abs] using sq_le_sq' hneg hdist
            calc
              4 * (n : ℝ) = (2 * (2 : ℝ) ^ (k + 2)) ^ 2 := by rw [hn_eq]; ring
              _ ≤ ((m : ℝ) - (n : ℝ)) ^ 2 := h1
          have hratio : 1 ≤ ((m : ℝ) - (n : ℝ)) ^ 2 / (4 * (n : ℝ)) :=
            (one_le_div (by positivity)).2 hsq
          exact (le_mul_of_one_le_left (hp_nonneg m) hratio)
      have hindc : Summable (fun m : ℕ ↦ if m ∈ S_k then 0 else p m) :=
        Summable.of_nonneg_of_le (fun m ↦ by by_cases hm : m ∈ S_k <;> simp [hm, hp_nonneg m])
          (fun m ↦ by by_cases hm : m ∈ S_k <;> simp [hm, hp_nonneg m]) hp_sum
      have hbound_sum :
          Summable (fun m : ℕ ↦ (((m : ℝ) - (n : ℝ)) ^ 2 / (4 * (n : ℝ))) * p m) := by
        simpa only [div_eq_inv_mul, mul_assoc] using (hsq_sum.mul_left (4 * (n : ℝ))⁻¹)
      calc
        ∑' m : ℕ, (if m ∈ S_k then 0 else p m)
          ≤ ∑' m : ℕ, (((m : ℝ) - (n : ℝ)) ^ 2 / (4 * (n : ℝ))) * p m :=
            hindc.tsum_le_tsum hterm_le hbound_sum
        _ = (4 * (n : ℝ))⁻¹ * ∑' m : ℕ, ((m : ℝ) - (n : ℝ)) ^ 2 * p m := by
            rw [← tsum_mul_left]
            exact tsum_congr fun m ↦ by ring
        _ = (4 * (n : ℝ))⁻¹ * (n : ℝ) := by
            congr 1
            simpa only [p] using poisson_sq_diff_sum (n : ℝ)
        _ = 1 / 4 := by field_simp [hn_pos.ne']
    have hp_block_ge : (3 / 4 : ℝ) ≤ ∑ m ∈ S_k, p m := by linarith
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using by linarith
  have hL_le : L ≤ 1 := by
    let g : ℕ → ℕ := fun k ↦ 2 * 4 ^ (k + 2)
    have hg_top : Tendsto (fun k : ℕ ↦ (g k : ℝ)) atTop atTop := by
      have hg_eq : (fun k : ℕ ↦ (g k : ℝ)) = fun k : ℕ ↦ (2 : ℝ) * (4 : ℝ) ^ (k + 2) := by
        ext k
        dsimp [g]
        push_cast
        rfl
      rw [hg_eq]
      exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp
        (tendsto_add_atTop_nat 2)).const_mul_atTop (by norm_num)
    have hsub_le : Tendsto (fun k : ℕ ↦ Real.exp (-(g k : ℝ)) *
        ∑' m : ℕ, bddNonBorelAbelSeq m / (Nat.factorial m : ℝ) * (g k : ℝ) ^ m) atTop (𝓝 L) :=
      hlim_seq.comp hg_top
    have hbound : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 16 / (g k : ℝ)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun k : ℕ ↦ (16 : ℝ) / (g k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hg_top
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
    refine le_of_tendsto_of_tendsto hsub_le hbound ?_
    filter_upwards [eventually_ge_atTop 0] with k _
    set n : ℕ := g k
    have hn_pos : (0 : ℝ) < (n : ℝ) := by dsimp [n, g]; positivity
    rw [hb_at_0 (n : ℝ) hn_pos]
    let p : ℕ → ℝ := fun m ↦ Real.exp (-(n : ℝ)) * (n : ℝ) ^ m / (Nat.factorial m : ℝ)
    have hp_nonneg : ∀ m : ℕ, 0 ≤ p m := fun m ↦ by dsimp [p]; positivity
    have hp_sum : Summable p :=
      ((Real.summable_pow_div_factorial (n : ℝ)).mul_left (Real.exp (-(n : ℝ)))).congr
        fun m ↦ by dsimp [p]; ring
    have hsep : ∀ m : ℕ, bddNonBorelAbelSeq m ≠ 1 → n / 4 ≤ |((m : ℤ) - (n : ℤ))| := by
      intro m hm1
      obtain ⟨i, hi2, hlo, hhi⟩ := bddNonBorelAbelSeq_ne_one_exists hm1
      have h2_le_4 : 2 ^ (k + 2) ≤ 4 ^ (k + 2) := Nat.pow_le_pow_left (by norm_num) (k + 2)
      have hn_eq : n = 2 * 4 ^ (k + 2) := rfl
      have h4_k : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by
        rw [show k + 2 = (k + 1) + 1 by omega, pow_succ']
      have hn4_eq : n / 4 = 2 * 4 ^ (k + 1) := by
        rw [hn_eq, h4_k]
        omega
      rcases le_or_gt i (k + 2) with hik | hik
      · have h4i_le : 4 ^ i ≤ 4 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) hik
        have h2i_le : 2 ^ i ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) hik
        have h2k_le : 2 * 2 ^ (k + 2) ≤ 2 * 4 ^ (k + 1) := by
          have hpow : 2 ^ (k + 2) ≤ 4 ^ (k + 1) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
            exact Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)
          omega
        have hm_le : m + n / 4 ≤ n := by
          rw [hn_eq, hn4_eq, h4_k]
          omega
        have hm_sub : ((n / 4 : ℕ) : ℤ) ≤ -((m : ℤ) - (n : ℤ)) := by omega
        exact hm_sub.trans (neg_le_abs _)
      · have hk2_le : 4 ^ (k + 2) ≤ 4 ^ (i - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2i_le_4i : 2 * 2 ^ i ≤ 4 ^ (i - 1) := by
          have hpow : 2 ^ (i + 1) ≤ 2 ^ (2 * (i - 1)) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          calc
            2 * 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ']
            _ ≤ 2 ^ (2 * (i - 1)) := hpow
            _ = 4 ^ (i - 1) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        have h4_split : 4 ^ i = 4 * 4 ^ (i - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ i), pow_succ']
        have hm_ge : n + n / 4 ≤ m := by
          have h34 : 3 * 4 ^ (k + 2) ≤ 4 ^ i - 2 * 2 ^ i := by omega
          rw [hn_eq, hn4_eq, h4_k]
          omega
        have hm_sub : ((n / 4 : ℕ) : ℤ) ≤ (m : ℤ) - (n : ℤ) := by omega
        exact hm_sub.trans (le_abs_self _)
    have hterm_le : ∀ m : ℕ, (bddNonBorelAbelSeq m - 1) * p m ≤
        (((m : ℝ) - (n : ℝ)) ^ 2 * (16 / (n : ℝ) ^ 2)) * p m := by
      intro m
      by_cases hm1 : bddNonBorelAbelSeq m = 1
      · rw [hm1, sub_self, zero_mul]
        exact mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (hp_nonneg m)
      · have hdist_nat := hsep m hm1
        have hsep_real : (n : ℝ) / 4 ≤ |(m : ℝ) - (n : ℝ)| := by
          have hn_even : 4 ∣ n := by
            dsimp [n, g]
            rw [show k + 2 = (k + 1) + 1 by omega, pow_succ']
            exact ⟨2 * 4 ^ (k + 1), by ring⟩
          have hcast_eq : ((n / 4 : ℕ) : ℝ) = (n : ℝ) / 4 := by
            rw [Nat.cast_div hn_even (by norm_num)]
            simp
          have hcast_dist : (((n / 4 : ℕ) : ℤ) : ℝ) ≤ (|((m : ℤ) - (n : ℤ))| : ℝ) := by
            exact_mod_cast hdist_nat
          simpa only [Int.cast_natCast, hcast_eq, Int.cast_abs, Int.cast_sub] using hcast_dist
        have hsq : (n : ℝ) ^ 2 / 16 ≤ ((m : ℝ) - (n : ℝ)) ^ 2 := by
          have h1 : ((n : ℝ) / 4) ^ 2 ≤ ((m : ℝ) - (n : ℝ)) ^ 2 := by
            have hneg : -|(m : ℝ) - (n : ℝ)| ≤ (n : ℝ) / 4 :=
              (neg_nonpos.2 (abs_nonneg _)).trans (by positivity)
            simpa only [sq_abs] using sq_le_sq' hneg hsep_real
          linarith
        have hratio : 1 ≤ ((m : ℝ) - (n : ℝ)) ^ 2 * (16 / (n : ℝ) ^ 2) := by
          calc
            (1 : ℝ) = ((n : ℝ) ^ 2 / 16) * (16 / (n : ℝ) ^ 2) := by field_simp [hn_pos.ne']
            _ ≤ ((m : ℝ) - (n : ℝ)) ^ 2 * (16 / (n : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right hsq (by positivity)
        have hbd : bddNonBorelAbelSeq m - 1 ≤ 1 := by linarith [bddNonBorelAbelSeq_le_two m]
        calc
          (bddNonBorelAbelSeq m - 1) * p m ≤ 1 * p m :=
              mul_le_mul_of_nonneg_right hbd (hp_nonneg m)
          _ ≤ (((m : ℝ) - (n : ℝ)) ^ 2 * (16 / (n : ℝ) ^ 2)) * p m :=
              mul_le_mul_of_nonneg_right hratio (hp_nonneg m)
    have hdiff_sum : Summable (fun m : ℕ ↦ (bddNonBorelAbelSeq m - 1) * p m) := by
      refine Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg (sub_nonneg.2 (one_le_bddNonBorelAbelSeq m)) (hp_nonneg m))
        (fun m ↦ mul_le_of_le_one_left (hp_nonneg m) (by linarith [bddNonBorelAbelSeq_le_two m]))
        hp_sum
    have hsq_sum :
        Summable (fun m : ℕ ↦ (((m : ℝ) - (n : ℝ)) ^ 2 * (16 / (n : ℝ) ^ 2)) * p m) := by
      have hs := (poisson_sq_diff_summable (n : ℝ)).mul_left (16 / (n : ℝ) ^ 2)
      exact hs.congr fun m ↦ by dsimp [p]; ring
    have htsum_le : (∑' m : ℕ, (bddNonBorelAbelSeq m - 1) * p m) ≤ 16 / (n : ℝ) := by
      calc
        ∑' m : ℕ, (bddNonBorelAbelSeq m - 1) * p m
          ≤ ∑' m : ℕ, (((m : ℝ) - (n : ℝ)) ^ 2 * (16 / (n : ℝ) ^ 2)) * p m :=
            hdiff_sum.tsum_le_tsum hterm_le hsq_sum
        _ = (16 / (n : ℝ) ^ 2) * ∑' m : ℕ, ((m : ℝ) - (n : ℝ)) ^ 2 * p m := by
            rw [← tsum_mul_left]
            exact tsum_congr fun m ↦ by ring
        _ = (16 / (n : ℝ) ^ 2) * (n : ℝ) := by
            congr 1
            simpa only [p] using poisson_sq_diff_sum (n : ℝ)
        _ = 16 / (n : ℝ) := by field_simp [hn_pos.ne']
    linarith
  linarith

/-- Existence of a bounded `[1, 2]`-valued nonnegative sequence `α` that is (strongly) Abel
convergent to `1` yet fails Borel convergence to every finite limit. -/
theorem exists_bdd_nonneg_abel_to_one_not_borel :
    ∃ (α : ℕ → ℝ) (C : ℝ),
      (∀ m : ℕ, 0 ≤ α m) ∧ (∀ m : ℕ, α m ≤ C) ∧
      abelMethod.IsConvergentTo α 1 ∧
      (∀ L : ℝ, ¬ borelMethod.IsConvergentTo α L) :=
  ⟨bddNonBorelAbelSeq, 2, bddNonBorelAbelSeq_nonneg, bddNonBorelAbelSeq_le_two,
    abelMethod_isConvergentTo_bddNonBorelAbelSeq, not_borelMethod_isConvergentTo_bddNonBorelAbelSeq⟩

/-- Complete Example 2 demonstration using `bddNonBorelAbelSeq`: `example2Op bddNonBorelAbelSeq`
satisfies Eq. (4.1), fails both classical Boyanov–Veselinov convergence and Borel convergence at
`φ_0`, yet converges uniformly in the Abel–Borel sense for every `φ ∈ C_*[0, ∞)`. -/
theorem tendsto_example2_bddNonBorelAbelSeq :
    (¬ Tendsto (fun m : ℕ ↦
        ‖example2Op bddNonBorelAbelSeq bddNonBorelAbelSeq_nonneg m (expTestFun 0) -
          expTestFunB 0‖) atTop (𝓝 0)) ∧
    (¬ ((∀ y : ℝ, 0 < y →
          Summable (fun m : ℕ ↦ (borelMethod.coeff m * y ^ m) •
            example2Op bddNonBorelAbelSeq bddNonBorelAbelSeq_nonneg m (expTestFun 0))) ∧
        Tendsto (fun y : ℝ ↦ Real.exp (-y) *
          ‖∑' m : ℕ, (y ^ m / (Nat.factorial m : ℝ)) •
            (example2Op bddNonBorelAbelSeq bddNonBorelAbelSeq_nonneg m (expTestFun 0) -
              expTestFunB 0)‖) atTop (𝓝 0))) ∧
    (∀ φ : CConv, Tendsto (fun s : ℝ ↦
        ‖integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius
            (example2Op bddNonBorelAbelSeq bddNonBorelAbelSeq_nonneg)
            (uniformPowerSeriesBound_example2Op bddNonBorelAbelSeq bddNonBorelAbelSeq_nonneg
              bddNonBorelAbelSeq_le_two)
            (max 0 s) (le_max_left 0 s) φ - cConvToBConv φ‖) atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine example2Op_not_tendsto_zero bddNonBorelAbelSeq_nonneg fun hlim ↦ ?_
    have h1 := abelMethod_isRegular bddNonBorelAbelSeq 1 hlim
    have h2 : ¬ borelMethod.IsConvergentTo bddNonBorelAbelSeq 1 :=
      not_borelMethod_isConvergentTo_bddNonBorelAbelSeq 1
    exact h2 (borelMethod_isRegular bddNonBorelAbelSeq 1 hlim)
  · exact example2Op_not_borel_zero bddNonBorelAbelSeq_nonneg
      (not_borelMethod_isConvergentTo_bddNonBorelAbelSeq 1)
  · exact tendsto_example2_abelBorel bddNonBorelAbelSeq bddNonBorelAbelSeq_nonneg
      (uniformPowerSeriesBound_example2Op bddNonBorelAbelSeq bddNonBorelAbelSeq_nonneg
        bddNonBorelAbelSeq_le_two) abelMethod_isConvergentTo_bddNonBorelAbelSeq

/-! ### 2. Example 3: Square-Index Zeroed Szász–Mirakjan Operators -/

/-- The square-index zeroed Szász–Mirakjan operator sequence (Eq. (4.20), `main.tex:924-931`):
`R_m = 0` when `m` is a perfect square (including `0 = 0^2`), and `R_m = S_{m+1}` otherwise. -/
@[expose, nolint defsWithUnderscore] def example3Op (m : ℕ) : CConv →ₚ[ℝ] BConv :=
  if IsSquare m then 0 else cConvToBConv.comp (szaszOp m.succPNat)

/-- Pointwise evaluation of `example3Op`. -/
@[simp, grind =]
theorem example3Op_apply (m : ℕ) (φ : CConv) (ξ : HalfLine) :
    (example3Op m φ).1 ξ = if IsSquare m then 0 else (szaszOp m.succPNat φ).1 ξ := by
  by_cases hm : IsSquare m
  · simp [example3Op, hm]
  · simp [example3Op, hm]

/-- Evaluation of `example3Op` on `expTestFun 0`. -/
theorem example3Op_expTestFun_zero (m : ℕ) :
    example3Op m (expTestFun 0) = if IsSquare m then 0 else (1 : BConv) := by
  ext ξ
  rw [example3Op_apply]
  split_ifs with hm
  · simp
  · rw [szaszOp_expTestFun_zero, expTestFun_zero, cConv_one_apply, bConv_one_apply]

/-- Uniform norm bound `‖example3Op m (expTestFun 0)‖ ≤ 1`. -/
theorem norm_example3Op_expTestFun_zero_le (m : ℕ) :
    ‖example3Op m (expTestFun 0)‖ ≤ 1 := by
  rw [example3Op_expTestFun_zero]
  split_ifs
  · simp
  · simp [norm_one]

/-- `example3Op` satisfies `UniformPowerSeriesBound borelMethod example3Op 1` (Eq. (4.1),
`main.tex:489-492`). -/
theorem uniformPowerSeriesBound_example3Op :
    UniformPowerSeriesBound borelMethod example3Op 1 := by
  have hsum : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < borelMethod.radius →
      Summable (fun m : ℕ ↦ ‖example3Op m (expTestFun 0)‖ * borelMethod.coeff m * y ^ m) := by
    intro y hy _
    refine Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (borelMethod.coeff_nonneg m))
        (pow_nonneg hy.le m))
      (fun m ↦ ?_)
      (borelMethod.summable_on hy.le (borelMethod_radius ▸ ENNReal.ofReal_lt_top))
    have hcoeff : 0 ≤ borelMethod.coeff m * y ^ m :=
      mul_nonneg (borelMethod.coeff_nonneg m) (pow_nonneg hy.le m)
    simpa only [mul_assoc, one_mul] using
      mul_le_mul_of_nonneg_right (norm_example3Op_expTestFun_zero_le m) hcoeff
  rw [uniformPowerSeriesBound_def]
  refine ⟨hsum, fun y hy hyR ↦ ?_⟩
  have htsum_le :
      (∑' m : ℕ, ‖example3Op m (expTestFun 0)‖ * borelMethod.coeff m * y ^ m) ≤
        borelMethod.eval y := by
    rw [PowerSeriesMethod.eval_def]
    refine (hsum y hy hyR).tsum_le_tsum (fun m ↦ ?_)
      (borelMethod.summable_on hy.le (borelMethod_radius ▸ ENNReal.ofReal_lt_top))
    have hcoeff : 0 ≤ borelMethod.coeff m * y ^ m :=
      mul_nonneg (borelMethod.coeff_nonneg m) (pow_nonneg hy.le m)
    simpa only [mul_assoc, one_mul] using
      mul_le_mul_of_nonneg_right (norm_example3Op_expTestFun_zero_le m) hcoeff
  rw [borelMethod_eval, ← Real.exp_neg]
  calc
    Real.exp (-y) * ∑' m : ℕ, ‖example3Op m (expTestFun 0)‖ * borelMethod.coeff m * y ^ m
      ≤ Real.exp (-y) * Real.exp y :=
          mul_le_mul_of_nonneg_left (by simpa only [borelMethod_eval] using htsum_le)
            (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Classical failure at `φ_0`: since `example3Op (k^2) φ_0 = 0`, `‖example3Op m φ_0 - φ_0‖` does
not tend to `0`, so Boyanov–Veselinov does not apply. -/
theorem example3Op_not_tendsto_zero :
    ¬ Tendsto (fun m : ℕ ↦ ‖example3Op m (expTestFun 0) - expTestFunB 0‖) atTop (𝓝 0) := by
  intro hlim
  have hsub := hlim.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hsq : (fun k : ℕ ↦ ‖example3Op (k ^ 2) (expTestFun 0) - expTestFunB 0‖) =
      fun _ ↦ (1 : ℝ) := by
    ext k
    have hIs : IsSquare (k ^ 2) := ⟨k, sq k⟩
    rw [example3Op_expTestFun_zero, ite_eq_left_iff.2 fun hn ↦ absurd hIs hn,
      zero_sub, norm_neg, expTestFunB_zero, norm_one]
  change Tendsto (fun k : ℕ ↦ ‖example3Op (k ^ 2) (expTestFun 0) - expTestFunB 0‖) atTop (𝓝 0)
    at hsub
  rw [hsq] at hsub
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsub)

/-- Vanishing of the square-index generating series `(1 - y) * ∑' k, y ^ (k^2) → 0` (Eq. (4.22),
`main.tex:945-949`) as `y → 1⁻`. -/
theorem tendsto_abel_sq_mul_zero :
    Tendsto (fun y : ℝ ↦ (1 - y) * ∑' k : ℕ, y ^ (k ^ 2)) (𝓝[<] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 0 < N ∧ (1 : ℝ) / (N : ℝ) < ε / 2 := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 2)
    exact ⟨N + 1, Nat.succ_pos N, by simpa using hN⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN.1
  refine ⟨min (1 / 2) ((ε / 2) / (N : ℝ)), lt_min (by norm_num) (by positivity),
    fun y hy1 hy_dist ↦ ?_⟩
  have hy_pos : 1 / 2 < y := by
    have := hy_dist.trans_le (min_le_left _ _)
    rw [Real.dist_eq, abs_of_neg (sub_neg.2 hy1)] at this
    linarith
  have hy0 : 0 ≤ y := by linarith
  have h1y_pos : 0 < 1 - y := sub_pos.2 hy1
  have h1y_lt : 1 - y < (ε / 2) / (N : ℝ) := by
    have := hy_dist.trans_le (min_le_right _ _)
    rwa [Real.dist_eq, abs_of_neg (sub_neg.2 hy1), neg_sub] at this
  have hsum_sq : Summable (fun k : ℕ ↦ y ^ (k ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ pow_nonneg hy0 _) (fun k ↦ ?_)
      (summable_geometric_of_lt_one hy0 hy1)
    exact pow_le_pow_of_le_one hy0 hy1.le (by nlinarith : k ≤ k ^ 2)
  rw [← hsum_sq.sum_add_tsum_nat_add N, mul_add]
  have hhead : (1 - y) * ∑ k ∈ Finset.range N, y ^ (k ^ 2) < ε / 2 := by
    have hsum_le : ∑ k ∈ Finset.range N, y ^ (k ^ 2) ≤ (N : ℝ) := by
      calc
        ∑ k ∈ Finset.range N, y ^ (k ^ 2) ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ pow_le_one₀ hy0 hy1.le
        _ = (N : ℝ) := by simp
    calc
      (1 - y) * ∑ k ∈ Finset.range N, y ^ (k ^ 2)
        ≤ (1 - y) * (N : ℝ) := mul_le_mul_of_nonneg_left hsum_le h1y_pos.le
      _ < ((ε / 2) / (N : ℝ)) * (N : ℝ) := by gcongr
      _ = ε / 2 := div_mul_cancel₀ (ε / 2) hN_pos.ne'
  have htail : (1 - y) * ∑' j : ℕ, y ^ ((j + N) ^ 2) ≤ (1 : ℝ) / (N : ℝ) := by
    have hdom : Summable (fun j : ℕ ↦ y ^ (N ^ 2 + N * j)) := by
      have hgeo : Summable (fun j : ℕ ↦ y ^ (N ^ 2) * (y ^ N) ^ j) :=
        (summable_geometric_of_lt_one (pow_nonneg hy0 N)
          (pow_lt_one₀ hy0 hy1 hN.1.ne')).mul_left (y ^ (N ^ 2))
      refine hgeo.congr fun j ↦ ?_
      rw [pow_add, ← pow_mul]
    have hterm_le : ∀ j : ℕ, y ^ ((j + N) ^ 2) ≤ y ^ (N ^ 2 + N * j) := fun j ↦ by
      refine pow_le_pow_of_le_one hy0 hy1.le ?_
      nlinarith
    have htsum_le :=
      Summable.tsum_le_tsum hterm_le ((summable_nat_add_iff N).2 hsum_sq) hdom
    have hdom_eval : (∑' j : ℕ, y ^ (N ^ 2 + N * j)) = y ^ (N ^ 2) * (1 - y ^ N)⁻¹ := by
      have heq : (fun j : ℕ ↦ y ^ (N ^ 2 + N * j)) = fun j : ℕ ↦ y ^ (N ^ 2) * (y ^ N) ^ j := by
        ext j; rw [pow_add, ← pow_mul]
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg hy0 N)
        (pow_lt_one₀ hy0 hy1 hN.1.ne')]
    have hfinal : y ^ (N ^ 2) * ((1 - y) / (1 - y ^ N)) ≤ 1 / (N : ℝ) := by
      have hyN_pos : 0 < y ^ N := pow_pos (by linarith) N
      have hmul_geom : (1 - y) * ∑ i ∈ Finset.range N, y ^ i = 1 - y ^ N := by
        have := geom_sum_mul_neg y N; linarith
      have hsum_y_ge : (N : ℝ) * y ^ N ≤ ∑ i ∈ Finset.range N, y ^ i := by
        calc
          (N : ℝ) * y ^ N = ∑ _i ∈ Finset.range N, y ^ N := by simp
          _ ≤ ∑ i ∈ Finset.range N, y ^ i :=
              Finset.sum_le_sum fun i hi ↦
                pow_le_pow_of_le_one hy0 hy1.le (Finset.mem_range.1 hi).le
      have hden_pos : 0 < (1 - y) * ((N : ℝ) * y ^ N) :=
        mul_pos h1y_pos (mul_pos hN_pos hyN_pos)
      have hyN_sq : y ^ (N ^ 2) ≤ y ^ N :=
        pow_le_pow_of_le_one hy0 hy1.le (by nlinarith : N ≤ N ^ 2)
      calc
        y ^ (N ^ 2) * ((1 - y) / (1 - y ^ N))
          ≤ y ^ N * ((1 - y) / (1 - y ^ N)) :=
              mul_le_mul_of_nonneg_right hyN_sq
                (div_nonneg h1y_pos.le (sub_pos.2 (pow_lt_one₀ hy0 hy1 hN.1.ne')).le)
        _ ≤ y ^ N * ((1 - y) / ((1 - y) * ((N : ℝ) * y ^ N))) := by
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hy0 N)
              rw [← hmul_geom]
              exact div_le_div_of_nonneg_left h1y_pos.le hden_pos
                (mul_le_mul_of_nonneg_left hsum_y_ge h1y_pos.le)
        _ = 1 / (N : ℝ) := by
              field_simp [h1y_pos.ne', hyN_pos.ne', hN_pos.ne']
    calc
      (1 - y) * ∑' j : ℕ, y ^ ((j + N) ^ 2)
        ≤ (1 - y) * (y ^ (N ^ 2) * (1 - y ^ N)⁻¹) :=
            mul_le_mul_of_nonneg_left (htsum_le.trans_eq hdom_eval) h1y_pos.le
      _ = y ^ (N ^ 2) * ((1 - y) / (1 - y ^ N)) := by rw [div_eq_mul_inv]; ring
      _ ≤ 1 / (N : ℝ) := hfinal
  have hnonneg : 0 ≤ (1 - y) * ∑ k ∈ Finset.range N, y ^ (k ^ 2) +
      (1 - y) * ∑' j : ℕ, y ^ ((j + N) ^ 2) :=
    add_nonneg (mul_nonneg h1y_pos.le (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hy0 _))
      (mul_nonneg h1y_pos.le (tsum_nonneg fun _ ↦ pow_nonneg hy0 _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

private lemma tendsto_abel_example3_testFun (ν : ℕ) (hν : ν ≤ 2) :
    Tendsto (fun y : ℝ ↦
        ‖(1 - y) • ∑' m : ℕ, y ^ m • (example3Op m (expTestFun ν) - expTestFunB ν)‖)
      (𝓝[<] 1) (𝓝 0) := by
  let b : ℕ → ℝ := fun m ↦ ‖szaszOp ⟨m + 1, Nat.succ_pos m⟩ (expTestFun ν) - expTestFun ν‖
  have hb_lim : Tendsto b atTop (𝓝 0) := tendsto_norm_szaszOp_expTestFun_sub ν hν
  have hb_abel := (abelMethod_isConvergentTo_iff b 0).1 (abelMethod_isRegular b 0 hb_lim)
  have hsq_lim := tendsto_abel_sq_mul_zero
  have hupper : Tendsto (fun y : ℝ ↦
      (1 - y) * ∑' m : ℕ, b m * y ^ m + (1 - y) * ∑' k : ℕ, y ^ (k ^ 2))
      (𝓝[<] 1) (𝓝 (0 + 0)) := hb_abel.2.add hsq_lim
  rw [add_zero] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y ⟨hy0, hy1⟩
    have hsum_1 : Summable (fun m : ℕ ↦ y ^ m) := summable_geometric_of_lt_one hy0.le hy1
    have hsum_b := hb_abel.1 y hy0 hy1
    have hsum_op : Summable (fun m : ℕ ↦
        y ^ m • (example3Op m (expTestFun ν) - expTestFunB ν)) := by
      refine Summable.of_norm_bounded (hsum_1.mul_left 2) fun m ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hy0.le m)]
      have hdiff_le : ‖example3Op m (expTestFun ν) - expTestFunB ν‖ ≤ 2 := by
        have h1 : ‖example3Op m (expTestFun ν)‖ ≤ 1 := by
          have hplm : ‖example3Op m (expTestFun ν)‖ ≤
              ‖example3Op m (expTestFun 0)‖ * ‖expTestFun ν‖ := by
            simpa only [expTestFun_zero] using
              positiveLinearMap_norm_apply_le (example3Op m) (expTestFun ν)
          have h0 := norm_example3Op_expTestFun_zero_le m
          rw [norm_expTestFun, mul_one] at hplm
          exact hplm.trans h0
        calc
          ‖example3Op m (expTestFun ν) - expTestFunB ν‖
            ≤ ‖example3Op m (expTestFun ν)‖ + ‖expTestFunB ν‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by rw [norm_expTestFunB]; exact add_le_add h1 le_rfl
          _ = 2 := by norm_num
      calc
        y ^ m * ‖example3Op m (expTestFun ν) - expTestFunB ν‖
          ≤ y ^ m * 2 := mul_le_mul_of_nonneg_left hdiff_le (pow_nonneg hy0.le m)
        _ = 2 * y ^ m := mul_comm _ 2
    rw [bConv_norm_le_iff]
    intro ξ
    have hterm_pt : ∀ m : ℕ,
        (y ^ m • (example3Op m (expTestFun ν) - expTestFunB ν)).1 ξ =
          (if IsSquare m then 0 else
            y ^ m * ((szaszOp m.succPNat (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ)) -
          (if IsSquare m then y ^ m * (expTestFun ν).1 ξ else 0) := by
      intro m
      rw [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply,
        example3Op_apply, expTestFunB_apply, ← expTestFun_apply]
      split_ifs <;> ring
    have hs_first : Summable (fun m : ℕ ↦
        if IsSquare m then (0 : ℝ) else
          y ^ m * ((szaszOp m.succPNat (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ)) := by
      refine Summable.of_norm_bounded hsum_b fun m ↦ ?_
      split_ifs
      · simp only [norm_zero]
        exact mul_nonneg (by dsimp [b]; exact norm_nonneg _) (pow_nonneg hy0.le m)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hy0.le m)]
        have hsz : |(szaszOp m.succPNat (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ| ≤
            ‖szaszOp m.succPNat (expTestFun ν) - expTestFun ν‖ :=
          cConv_abs_apply_le_norm (szaszOp m.succPNat (expTestFun ν) - expTestFun ν) ξ
        calc
          y ^ m * |(szaszOp m.succPNat (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ|
            ≤ y ^ m * ‖szaszOp m.succPNat (expTestFun ν) - expTestFun ν‖ :=
                mul_le_mul_of_nonneg_left hsz (pow_nonneg hy0.le m)
          _ = b m * y ^ m := by
              dsimp [b]
              rw [show m.succPNat = ⟨m + 1, Nat.succ_pos m⟩ from rfl]
              ring
    have hs_second : Summable (fun m : ℕ ↦ if IsSquare m then y ^ m * (expTestFun ν).1 ξ else 0) :=
      Summable.of_norm_bounded hsum_1 fun m ↦ by
        split_ifs
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hy0.le m),
            abs_of_pos (expTestFun_pos ν ξ)]
          have hle1 : (expTestFun ν).1 ξ ≤ 1 := by
            simpa only [cConv_one_apply] using (cConv_le_iff.mp (expTestFun_le_one ν)) ξ
          exact mul_le_of_le_one_right (pow_nonneg hy0.le m) hle1
        · simp [pow_nonneg hy0.le m]
    have heval :
        ((1 - y) • ∑' m : ℕ, y ^ m • (example3Op m (expTestFun ν) - expTestFunB ν)).1 ξ =
          (1 - y) * ∑' m : ℕ,
              (if IsSquare m then (0 : ℝ) else
                y ^ m * ((szaszOp m.succPNat (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ)) -
          (1 - y) * ∑' m : ℕ, (if IsSquare m then y ^ m * (expTestFun ν).1 ξ else 0) := by
      rw [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, bConv_tsum_apply hsum_op ξ]
      simp_rw [hterm_pt]
      rw [hs_first.tsum_sub hs_second, mul_sub]
    have hfirst_abs :
        |(1 - y) * ∑' m : ℕ,
            (if IsSquare m then (0 : ℝ) else
              y ^ m * ((szaszOp m.succPNat (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ))| ≤
          (1 - y) * ∑' m : ℕ, b m * y ^ m := by
      rw [abs_mul, abs_of_nonneg (sub_pos.2 hy1).le]
      refine mul_le_mul_of_nonneg_left ?_ (sub_pos.2 hy1).le
      refine (norm_tsum_le_tsum_norm hs_first.norm).trans ?_
      refine hs_first.norm.tsum_le_tsum (fun m ↦ ?_) hsum_b
      split_ifs
      · simp only [norm_zero]
        exact mul_nonneg (by dsimp [b]; exact norm_nonneg _) (pow_nonneg hy0.le m)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hy0.le m)]
        have hsz : |(szaszOp m.succPNat (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ| ≤
            ‖szaszOp m.succPNat (expTestFun ν) - expTestFun ν‖ :=
          cConv_abs_apply_le_norm (szaszOp m.succPNat (expTestFun ν) - expTestFun ν) ξ
        calc
          y ^ m * |(szaszOp m.succPNat (expTestFun ν)).1 ξ - (expTestFun ν).1 ξ|
            ≤ y ^ m * ‖szaszOp m.succPNat (expTestFun ν) - expTestFun ν‖ :=
                mul_le_mul_of_nonneg_left hsz (pow_nonneg hy0.le m)
          _ = b m * y ^ m := by
              dsimp [b]
              rw [show m.succPNat = ⟨m + 1, Nat.succ_pos m⟩ from rfl]
              ring
    have hsecond_abs :
        |(1 - y) * ∑' m : ℕ, (if IsSquare m then y ^ m * (expTestFun ν).1 ξ else 0)| ≤
          (1 - y) * ∑' k : ℕ, y ^ (k ^ 2) := by
      have hsum_sq_m : Summable (fun m : ℕ ↦ if IsSquare m then y ^ m else 0) :=
        Summable.of_nonneg_of_le
          (fun m ↦ by split_ifs <;> positivity)
          (fun m ↦ by
            split_ifs
            · exact le_rfl
            · exact pow_nonneg hy0.le m)
          hsum_1
      have hsq_eq : (∑' m : ℕ, if IsSquare m then y ^ m else 0) = ∑' k : ℕ, y ^ (k ^ 2) := by
        have hinj : Function.Injective (fun k : ℕ ↦ k ^ 2) := fun a b hab ↦ by nlinarith
        have hout : ∀ m : ℕ, m ∉ Set.range (fun k : ℕ ↦ k ^ 2) →
            (if IsSquare m then y ^ m else 0) = 0 := by
          intro m hm
          have hnot : ¬ IsSquare m := by
            rintro ⟨k, hk⟩
            exact hm ⟨k, by dsimp; rw [hk, sq]⟩
          simp [hnot]
        have heq := (hinj.hasSum_iff hout).2 hsum_sq_m.hasSum
        refine heq.tsum_eq.symm.trans (tsum_congr fun k ↦ ?_)
        have hIs : IsSquare (k ^ 2) := ⟨k, sq k⟩
        simp [hIs]
      rw [abs_mul, abs_of_nonneg (sub_pos.2 hy1).le]
      refine mul_le_mul_of_nonneg_left ?_ (sub_pos.2 hy1).le
      have hnonneg_t : 0 ≤ ∑' m : ℕ, if IsSquare m then y ^ m * (expTestFun ν).1 ξ else 0 :=
        tsum_nonneg fun m ↦ by
          split_ifs
          · exact mul_nonneg (pow_nonneg hy0.le m) (expTestFun_pos ν ξ).le
          · exact le_rfl
      rw [abs_of_nonneg hnonneg_t, ← hsq_eq]
      refine hs_second.tsum_le_tsum (fun m ↦ ?_) hsum_sq_m
      split_ifs
      · have hle1 : (expTestFun ν).1 ξ ≤ 1 := by
          simpa only [cConv_one_apply] using (cConv_le_iff.mp (expTestFun_le_one ν)) ξ
        exact mul_le_of_le_one_right (pow_nonneg hy0.le m) hle1
      · exact le_rfl
    rw [heval]
    exact (abs_sub _ _).trans (add_le_add hfirst_abs hsecond_abs)

/-- Complete Abel–Borel Korovkin conclusion of **Example 3**:
`(ℱ_{B, R}^s φ)` converges uniformly to `φ` on `[0, ∞)` as `s → ∞` for every `φ ∈ C_*[0, ∞)`. -/
theorem tendsto_example3_abelBorel (φ : CConv) :
    Tendsto (fun s : ℝ ↦
        ‖integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius example3Op
            uniformPowerSeriesBound_example3Op (max 0 s) (le_max_left 0 s) φ -
          cConvToBConv φ‖)
      atTop (𝓝 0) := by
  let hM := uniformPowerSeriesBound_example3Op
  refine tendsto_integral_powerSeries_korovkin abelIntegralMethod borelMethod borelMethod_radius
    example3Op hM (fun ν hν ↦ ?_) φ
  have htest_y := tendsto_abel_example3_testFun ν hν
  have hy_lim : Tendsto (fun s : ℝ ↦ s / (s + 1)) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have heq : (fun s : ℝ ↦ s / (s + 1)) =ᶠ[atTop] fun s : ℝ ↦ 1 - (s + 1)⁻¹ :=
        eventually_atTop.2 ⟨1, fun s hs ↦ by field_simp [(by linarith : s + 1 ≠ 0)]; ring⟩
      refine Tendsto.congr' heq.symm ?_
      have hinv : Tendsto (fun s : ℝ ↦ (s + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      exact div_lt_one (by linarith) |>.mpr (by linarith)
  refine (htest_y.comp hy_lim).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hs0 : 0 ≤ s := hs.le
  have heq_op : integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius
        example3Op hM (max 0 s) (le_max_left 0 s) =
      integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius
        example3Op hM s hs0 := by
    ext ψ ξ
    rw [integralPowerSeriesOp_apply, integralPowerSeriesOp_apply, max_eq_right hs0]
  rw [heq_op]
  have hy0 : 0 ≤ s / (s + 1) := by positivity
  have hy1 : s / (s + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hsum_1 : Summable (fun m : ℕ ↦ (s / (s + 1)) ^ m) := summable_geometric_of_lt_one hy0 hy1
  have hsum_sub : Summable (fun m : ℕ ↦
      (s / (s + 1)) ^ m • (example3Op m (expTestFun ν) - expTestFunB ν)) := by
    refine Summable.of_norm_bounded (hsum_1.mul_left 2) fun m ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hy0 m)]
    have h1 : ‖example3Op m (expTestFun ν)‖ ≤ 1 := by
      have hplm : ‖example3Op m (expTestFun ν)‖ ≤
          ‖example3Op m (expTestFun 0)‖ * ‖expTestFun ν‖ := by
        simpa only [expTestFun_zero] using
          positiveLinearMap_norm_apply_le (example3Op m) (expTestFun ν)
      have h0 := norm_example3Op_expTestFun_zero_le m
      rw [norm_expTestFun, mul_one] at hplm
      exact hplm.trans h0
    have hdiff_le : ‖example3Op m (expTestFun ν) - expTestFunB ν‖ ≤ 2 := by
      have hnormB := norm_expTestFunB ν
      calc
        ‖example3Op m (expTestFun ν) - expTestFunB ν‖
          ≤ ‖example3Op m (expTestFun ν)‖ + ‖expTestFunB ν‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by rw [hnormB]; exact add_le_add h1 le_rfl
        _ = 2 := by norm_num
    calc
      (s / (s + 1)) ^ m * ‖example3Op m (expTestFun ν) - expTestFunB ν‖
        ≤ (s / (s + 1)) ^ m * 2 := mul_le_mul_of_nonneg_left hdiff_le (pow_nonneg hy0 m)
      _ = 2 * (s / (s + 1)) ^ m := mul_comm _ 2
  have hsum_op : Summable (fun m : ℕ ↦ (s / (s + 1)) ^ m • example3Op m (expTestFun ν)) := by
    refine Summable.of_norm_bounded hsum_1 fun m ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hy0 m)]
    have h1 : ‖example3Op m (expTestFun ν)‖ ≤ 1 := by
      have hplm : ‖example3Op m (expTestFun ν)‖ ≤
          ‖example3Op m (expTestFun 0)‖ * ‖expTestFun ν‖ := by
        simpa only [expTestFun_zero] using
          positiveLinearMap_norm_apply_le (example3Op m) (expTestFun ν)
      have h0 := norm_example3Op_expTestFun_zero_le m
      rw [norm_expTestFun, mul_one] at hplm
      exact hplm.trans h0
    exact mul_le_of_le_one_right (pow_nonneg hy0 m) h1
  have hpt : integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius
        example3Op hM s hs0 (expTestFun ν) - expTestFunB ν =
      (1 - s / (s + 1)) •
        ∑' m : ℕ, (s / (s + 1)) ^ m • (example3Op m (expTestFun ν) - expTestFunB ν) := by
    ext ξ
    have hs1_inv : 1 - s / (s + 1) = (s + 1)⁻¹ := by
      field_simp [(by linarith : s + 1 ≠ 0)]
      ring
    rw [Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply,
      integralPowerSeriesOp_abel_borel_apply example3Op hM hs,
      Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, bConv_tsum_apply hsum_sub ξ,
      hs1_inv]
    have hs_eval1 : Summable (fun m : ℕ ↦
        (s / (s + 1)) ^ m * (example3Op m (expTestFun ν)).1 ξ) :=
      (((bConvEvalCLM ξ).hasSum hsum_op.hasSum).summable).congr fun _ ↦ by
        rw [bConvEvalCLM_apply]; rfl
    have hs_eval2 : Summable (fun m : ℕ ↦ (s / (s + 1)) ^ m * (expTestFunB ν).1 ξ) :=
      hsum_1.mul_right _
    have hsplit : (∑' m : ℕ, (s / (s + 1)) ^ m *
          ((example3Op m (expTestFun ν)).1 ξ - (expTestFunB ν).1 ξ)) =
        (∑' m : ℕ, (s / (s + 1)) ^ m * (example3Op m (expTestFun ν)).1 ξ) -
          (s + 1) * (expTestFunB ν).1 ξ := by
      have hterm : (fun m : ℕ ↦ (s / (s + 1)) ^ m *
            ((example3Op m (expTestFun ν)).1 ξ - (expTestFunB ν).1 ξ)) =
          fun m : ℕ ↦ (s / (s + 1)) ^ m * (example3Op m (expTestFun ν)).1 ξ -
            (s / (s + 1)) ^ m * (expTestFunB ν).1 ξ := by
        ext m; ring
      rw [hterm, hs_eval1.tsum_sub hs_eval2, tsum_mul_right, tsum_geometric_of_lt_one hy0 hy1]
      congr 1
      have hgeom : (1 - s / (s + 1))⁻¹ = s + 1 := by
        field_simp [(by linarith : s + 1 ≠ 0)]
        ring
      rw [hgeom]
    have hterm_b : ∀ m : ℕ, ((s / (s + 1)) ^ m •
          (example3Op m (expTestFun ν) - expTestFunB ν)).1 ξ =
        (s / (s + 1)) ^ m * ((example3Op m (expTestFun ν)).1 ξ - (expTestFunB ν).1 ξ) :=
      fun _ ↦ rfl
    simp_rw [hterm_b]
    rw [hsplit, mul_sub]
    congr 1
    field_simp [(by linarith : s + 1 ≠ 0)]
  change ‖(1 - s / (s + 1)) • ∑' m : ℕ, (s / (s + 1)) ^ m •
      (example3Op m (expTestFun ν) - expTestFunB ν)‖ =
    ‖integralPowerSeriesOp abelIntegralMethod borelMethod borelMethod_radius
        example3Op hM s hs0 (expTestFun ν) - expTestFunB ν‖
  rw [hpt]

end Papers.arxiv_2510_12568

end

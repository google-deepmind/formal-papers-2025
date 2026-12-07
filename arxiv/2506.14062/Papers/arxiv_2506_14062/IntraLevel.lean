module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lilith Orion Hafner, Adriano Meligrana,
   "Exact and Efficient Sampling from Dynamic Discrete Distributions with Finite-Precision
   Weights", arXiv:2506.14062 (v2), https://arxiv.org/abs/2506.14062. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.DiscreteRejection.Basic
public import PaperLib.Probability.MonteCarlo.DiscreteRejection.GeometricCost
public import Papers.arxiv_2506_14062.Model

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Intra-Level Rejection Sampling

This module formalizes exact intra-level sampling from a nonempty exponent bucket of
normalized finite-precision weights for the Exact BUcket Sampling (EBUS) algorithm of
Hafner and Meligrana (`arXiv:2506.14062v2`).

Given `n ≥ 1` items in a fixed exponent level with `b`-bit normalized significands
`σ : Fin n → ℕ`, the intra-level sampler sets `B = 2 ^ Nat.clog 2 n` (`2 ^ ⌈log₂ n⌉`),
repeatedly draws a uniform proposal `(j, x)` on `Fin B × Fin (2 ^ b)`, and accepts `j`
when `j.val < n` and `x.val < σ j`. We prove exact proportional output probabilities, the
strict acceptance lower bound `1 / 4 < p_acc`, expected iteration count `< 4`, and the
permutation-invariant bridge to `levelActiveItems` and `levelExactWeight` for arbitrary
item index types.

## Main declarations

- `intraLevelProposalBound`, `intraLevelProposalBound_def`, `one_le_intraLevelProposalBound`,
  `le_intraLevelProposalBound`, `intraLevelProposalBound_lt_two_mul`,
  `nat_clog_two_eq_ceil_logb`.
- `intraLevelRoundPMF`, `intraLevelRoundPMF_def`, `intraLevelRoundPMF_apply`,
  `intraLevelDecode`, `intraLevelDecode_def`, `intraLevelDecode_eq_some_iff`,
  `isSome_intraLevelDecode_iff`.
- `intraLevelRound_map_decode_some`, `one_sub_intraLevelRound_map_decode_none`,
  `intraLevelRound_map_decode_none_lt_one`, `intraLevelRound_map_decode_none_lt_one_of_normalized`,
  `intraLevelRound_map_decode_none_lt_one_of_weights`.
- `intraLevelTracePMF`, `intraLevelTracePMF_def`, `intraLevelPMF`, `intraLevelPMF_def`,
  `map_decode_traceAccept_intraLevelTracePMF`,
  `map_getD_decode_traceAccept_intraLevelTracePMF_eq`.
- `intraLevelPMF_apply_eq`, `intraLevelPMF_toReal_apply_eq`, `intraLevelPMF_realVal_eq`.
- `one_fourth_lt_intraLevel_acc_prob`, `intraLevelTracePMF_expected_iterations_lt_four`,
  `intraLevelTracePMF_expected_iterations_le_four`.
- `levelActiveItems`, `mem_levelActiveItems_iff`, `sum_levelActiveItems_sig_eq_levelSigSum`,
  `sum_levelActiveItems_realVal_eq_levelExactWeight`, `levelSlotWeight`, `levelSlotSig`,
  `levelSlotSig_normalized`, `sum_levelSlotSig_eq_levelSigSum`,
  `intraLevelItemTracePMF`, `intraLevelItemPMF`, `intraLevelItemPMF_apply_toReal`,
  `intraLevelItemPMF_eq_of_equiv`, `intraLevelItemTracePMF_expected_iterations_lt_four`,
  `intraLevelItemTracePMF_expected_iterations_le_four`.
- `exists_intraLevel_nontrivial_witness`.

## Source correspondence

- `lineno-lipics-v2021-sample-article.tex`:
  - Section 3.2 (`alg:intra-level`): `intraLevelProposalBound`, `intraLevelRoundPMF`,
    `intraLevelDecode`, `intraLevelTracePMF`, `intraLevelPMF`.
  - Section 3.2 (`thm:intra-level-exactness`): `intraLevelPMF_apply_eq`,
    `intraLevelPMF_toReal_apply_eq`, `intraLevelPMF_realVal_eq`.
  - Section 3.2 and Appendix A (`cor:intra-level-runtime`):
    `one_fourth_lt_intraLevel_acc_prob`, `intraLevelTracePMF_expected_iterations_lt_four`,
    `intraLevelTracePMF_expected_iterations_le_four`.
  - Section 3.5 (`thm:main-guarantee`, level-slot bridge): `levelActiveItems`, `levelSlotSig`,
    `intraLevelItemPMF`, `intraLevelItemPMF_apply_toReal`,
    `intraLevelItemTracePMF_expected_iterations_lt_four`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_14062

open scoped BigOperators ENNReal

/-! ### Proposal Range Bound -/

/-- Power-of-two proposal range `B = 2 ^ Nat.clog 2 n` enclosing `n` items. -/
def intraLevelProposalBound (n : ℕ) : ℕ := 2 ^ Nat.clog 2 n

/-- Unfolding formula for `intraLevelProposalBound`. -/
lemma intraLevelProposalBound_def (n : ℕ) :
    intraLevelProposalBound n = 2 ^ Nat.clog 2 n := rfl

/-- The proposal range `intraLevelProposalBound n` is always at least `1`. -/
lemma one_le_intraLevelProposalBound (n : ℕ) : 1 ≤ intraLevelProposalBound n :=
  Nat.one_le_pow (Nat.clog 2 n) 2 (by norm_num)

/-- The proposal range `intraLevelProposalBound n` is at least `n`. -/
lemma le_intraLevelProposalBound (n : ℕ) : n ≤ intraLevelProposalBound n :=
  Nat.le_pow_clog (by norm_num) n

/-- For `1 ≤ n`, the proposal range satisfies `intraLevelProposalBound n < 2 * n`. -/
theorem intraLevelProposalBound_lt_two_mul {n : ℕ} (hn : 1 ≤ n) :
    intraLevelProposalBound n < 2 * n := by
  dsimp [intraLevelProposalBound]
  rcases eq_or_lt_of_le hn with rfl | hn1
  · norm_num
  · have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) hn1
    have hpred : 2 ^ (Nat.clog 2 n - 1) < n :=
      Nat.pow_lt_of_lt_clog (Nat.sub_lt hpos Nat.one_pos)
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.pow_succ']
    omega

/-- For `1 ≤ n`, `Nat.clog 2 n` coincides with `⌈Real.logb 2 (n : ℝ)⌉`. -/
theorem nat_clog_two_eq_ceil_logb {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 n : ℤ) = ⌈Real.logb 2 (n : ℝ)⌉ := by
  symm
  rw [Int.ceil_eq_iff]
  have h1 : (1 : ℝ) < (2 : ℝ) := by norm_num
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  constructor
  · rcases Nat.eq_zero_or_pos (Nat.clog 2 n) with hc0 | hcpos
    · rw [hc0]
      have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_nonneg h1 hn_ge_one
      simp only [Nat.cast_zero, Int.cast_zero, zero_sub]
      linarith
    · have hpred_lt : 2 ^ (Nat.clog 2 n - 1) < n :=
        Nat.pow_lt_of_lt_clog (Nat.sub_lt hcpos Nat.one_pos)
      have hpred_r : (2 : ℝ) ^ (Nat.clog 2 n - 1 : ℕ) < (n : ℝ) := by
        exact_mod_cast hpred_lt
      have hlog_lt : (((Nat.clog 2 n - 1 : ℕ) : ℤ) : ℝ) < Real.logb 2 (n : ℝ) := by
        have hpow_log : Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 n - 1 : ℕ)) =
            (((Nat.clog 2 n - 1 : ℕ) : ℤ) : ℝ) := by
          rw [Real.logb_pow]; simp
        rw [← hpow_log]
        exact Real.logb_lt_logb h1 (by positivity) hpred_r
      have hcast : ((Nat.clog 2 n : ℤ) : ℝ) - 1 = (((Nat.clog 2 n - 1 : ℕ) : ℤ) : ℝ) := by
        have hc1 : 1 ≤ Nat.clog 2 n := hcpos
        push_cast [hc1]
        ring
      linarith
  · have hle : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n : ℕ) := by
      exact_mod_cast le_intraLevelProposalBound n
    calc
      Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 n : ℕ)) :=
        Real.logb_le_logb_of_le h1 hn_pos hle
      _ = ((Nat.clog 2 n : ℤ) : ℝ) := by rw [Real.logb_pow]; simp

/-! ### Single-Round Intra-Level Proposal Kernel and Stopped Trace -/

/-- Single proposal iteration drawing `j ~ Unif(Fin (intraLevelProposalBound n))` and
`x ~ Unif(Fin (2 ^ b))` sequentially. -/
noncomputable def intraLevelRoundPMF (b n : ℕ) (hn : 1 ≤ n) :
    PMF (Fin (intraLevelProposalBound n) × Fin (2 ^ b)) :=
  (PMF.uniformFin (intraLevelProposalBound n)
      (le_trans hn (le_intraLevelProposalBound n))).bind fun j ↦
    (PMF.uniformFin (2 ^ b) (Nat.one_le_pow b 2 (by omega))).map fun x ↦ (j, x)

/-- Unfolding formula for `intraLevelRoundPMF`. -/
lemma intraLevelRoundPMF_def (b n : ℕ) (hn : 1 ≤ n) :
    intraLevelRoundPMF b n hn =
      (PMF.uniformFin (intraLevelProposalBound n) (one_le_intraLevelProposalBound n)).bind
        fun j ↦ (PMF.uniformFin (2 ^ b) (Nat.one_le_pow b 2 (by omega))).map
          fun x ↦ (j, x) := rfl

/-- Pointwise `ℝ≥0∞` evaluation of `intraLevelRoundPMF`. -/
@[simp, grind =]
lemma intraLevelRoundPMF_apply (b n : ℕ) (hn : 1 ≤ n)
    (p : Fin (intraLevelProposalBound n) × Fin (2 ^ b)) :
    intraLevelRoundPMF b n hn p =
      ((intraLevelProposalBound n * 2 ^ b : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  rw [intraLevelRoundPMF_def, PMF.bind_apply, tsum_eq_single p.1]
  · rw [PMF.uniformFin_apply, PMF.map_apply, tsum_eq_single p.2]
    · rw [ite_eq_left (Prod.ext rfl rfl), PMF.uniformFin_apply, Nat.cast_mul]
      have hB0 : (intraLevelProposalBound n : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := one_le_intraLevelProposalBound n; omega)
      have hBtop : (intraLevelProposalBound n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [ENNReal.mul_inv (Or.inl hB0) (Or.inl hBtop)]
    · intro x hx
      split_ifs with heq
      · exact False.elim (hx (congrArg Prod.snd heq).symm)
      · rfl
  · intro j hj
    have hmap0 : ((PMF.uniformFin (2 ^ b) (Nat.one_le_pow b 2 (by omega))).map
        fun x ↦ (j, x)) p = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun x ↦ ?_
      split_ifs with heq
      · exact False.elim (hj (congrArg Prod.fst heq).symm)
      · rfl
    rw [hmap0, mul_zero]

/-- Acceptance decoder for a single intra-level proposal `(j, x)`: returns `some ⟨j.val, hj⟩`
when `hj : j.val < n` and `x.val < σ ⟨j.val, hj⟩`, and `none` otherwise. -/
def intraLevelDecode (b n : ℕ) (σ : Fin n → ℕ)
    (p : Fin (intraLevelProposalBound n) × Fin (2 ^ b)) : Option (Fin n) :=
  if hj : p.1.val < n then
    if p.2.val < σ ⟨p.1.val, hj⟩ then some ⟨p.1.val, hj⟩ else none
  else
    none

/-- Unfolding formula for `intraLevelDecode`. -/
lemma intraLevelDecode_def (b n : ℕ) (σ : Fin n → ℕ)
    (p : Fin (intraLevelProposalBound n) × Fin (2 ^ b)) :
    intraLevelDecode b n σ p =
      if hj : p.1.val < n then
        if p.2.val < σ ⟨p.1.val, hj⟩ then some ⟨p.1.val, hj⟩ else none
      else
        none := rfl

/-- Characterization of when `intraLevelDecode` accepts a given index `j : Fin n`. -/
@[simp, grind =]
lemma intraLevelDecode_eq_some_iff (b n : ℕ) (σ : Fin n → ℕ)
    (p : Fin (intraLevelProposalBound n) × Fin (2 ^ b)) (j : Fin n) :
    intraLevelDecode b n σ p = some j ↔ p.1.val = j.val ∧ p.2.val < σ j := by
  rw [intraLevelDecode_def]
  constructor
  · intro h
    by_cases hj : p.1.val < n
    · rw [dite_eq_left hj] at h
      by_cases hx : p.2.val < σ ⟨p.1.val, hj⟩
      · rw [ite_eq_left hx, Option.some.injEq] at h
        subst h
        exact ⟨rfl, hx⟩
      · rw [ite_eq_right hx] at h
        cases h
    · rw [dite_eq_right hj] at h
      cases h
  · rintro ⟨hp1, hp2⟩
    have hj : p.1.val < n := hp1 ▸ j.isLt
    have heq : (⟨p.1.val, hj⟩ : Fin n) = j := Fin.ext hp1
    rw [dite_eq_left hj, heq, ite_eq_left hp2]

/-- Characterization of when `intraLevelDecode` accepts some index. -/
@[simp, grind =]
lemma isSome_intraLevelDecode_iff (b n : ℕ) (σ : Fin n → ℕ)
    (p : Fin (intraLevelProposalBound n) × Fin (2 ^ b)) :
    (intraLevelDecode b n σ p).isSome ↔
      ∃ hj : p.1.val < n, p.2.val < σ ⟨p.1.val, hj⟩ := by
  rw [intraLevelDecode_def]
  by_cases hj : p.1.val < n
  · rw [dite_eq_left hj]
    by_cases hx : p.2.val < σ ⟨p.1.val, hj⟩
    · rw [ite_eq_left hx]
      exact ⟨fun _ ↦ ⟨hj, hx⟩, fun _ ↦ rfl⟩
    · rw [ite_eq_right hx]
      exact ⟨fun h ↦ by simp at h, fun ⟨_, h⟩ ↦ absurd h hx⟩
  · rw [dite_eq_right hj]
    exact ⟨fun h ↦ by simp at h, fun ⟨h, _⟩ ↦ absurd h hj⟩

private lemma card_filter_intraLevelDecode_eq_some (b n : ℕ) (σ : Fin n → ℕ) (j : Fin n)
    (hj_le : σ j ≤ 2 ^ b)
    [DecidablePred fun p : Fin (intraLevelProposalBound n) × Fin (2 ^ b) ↦
      some j = intraLevelDecode b n σ p] :
    (Finset.univ.filter fun p : Fin (intraLevelProposalBound n) × Fin (2 ^ b) ↦
      some j = intraLevelDecode b n σ p).card = σ j := by
  have hjB : j.val < intraLevelProposalBound n :=
    lt_of_lt_of_le j.isLt (le_intraLevelProposalBound n)
  rw [← Finset.card_fin (σ j)]
  refine Finset.card_bij
    (t := (Finset.univ : Finset (Fin (σ j))))
    (fun p hp ↦ ⟨p.2.val, ((intraLevelDecode_eq_some_iff b n σ p j).mp
      (Finset.mem_filter.mp hp).2.symm).2⟩) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p₁ hp₁ p₂ hp₂ h12
    have h₁ := (intraLevelDecode_eq_some_iff b n σ p₁ j).mp (Finset.mem_filter.mp hp₁).2.symm
    have h₂ := (intraLevelDecode_eq_some_iff b n σ p₂ j).mp (Finset.mem_filter.mp hp₂).2.symm
    ext
    · exact h₁.1.trans h₂.1.symm
    · exact Fin.mk.inj h12
  · intro x _
    refine ⟨(⟨j.val, hjB⟩, ⟨x.val, lt_of_lt_of_le x.isLt hj_le⟩), ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Eq.symm ?_⟩
    rw [intraLevelDecode_eq_some_iff]
    exact ⟨rfl, x.isLt⟩

/-- Single-round probability of accepting index `j : Fin n` when `∀ k, σ k ≤ 2 ^ b`. -/
theorem intraLevelRound_map_decode_some (b n : ℕ) (hn : 1 ≤ n) (σ : Fin n → ℕ)
    (hle : ∀ k, σ k ≤ 2 ^ b) (j : Fin n) :
    ((intraLevelRoundPMF b n hn).map (intraLevelDecode b n σ)) (some j) =
      (σ j : ℝ≥0∞) / ((intraLevelProposalBound n : ℝ≥0∞) * (2 ^ b : ℝ≥0∞)) := by
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [intraLevelRoundPMF_apply]
  rw [← Finset.sum_filter, Finset.sum_const,
    card_filter_intraLevelDecode_eq_some b n σ j (hle j),
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← div_eq_mul_inv]

/-- Single-round total acceptance probability `1 - (round.map decode) none` when
`∀ k, σ k ≤ 2 ^ b`. -/
theorem one_sub_intraLevelRound_map_decode_none (b n : ℕ) (hn : 1 ≤ n) (σ : Fin n → ℕ)
    (hle : ∀ k, σ k ≤ 2 ^ b) :
    1 - (intraLevelRoundPMF b n hn).map (intraLevelDecode b n σ) none =
      (∑ k : Fin n, (σ k : ℝ≥0∞)) /
        ((intraLevelProposalBound n : ℝ≥0∞) * (2 ^ b : ℝ≥0∞)) := by
  rw [← PMF.tsum_apply_some_eq_one_sub_none, tsum_fintype]
  simp_rw [intraLevelRound_map_decode_some b n hn σ hle, div_eq_mul_inv, ← Finset.sum_mul]

/-- Strict positive single-round acceptance probability (`none < 1`) from positive total
significand sum `0 < ∑ k, σ k` and `∀ k, σ k ≤ 2 ^ b`. -/
theorem intraLevelRound_map_decode_none_lt_one (b n : ℕ) (hn : 1 ≤ n) (σ : Fin n → ℕ)
    (hpos : 0 < ∑ k : Fin n, σ k) (hle : ∀ k, σ k ≤ 2 ^ b) :
    (intraLevelRoundPMF b n hn).map (intraLevelDecode b n σ) none < 1 := by
  rw [← tsub_pos_iff_lt, one_sub_intraLevelRound_map_decode_none b n hn σ hle]
  have hnum_ne : (∑ k : Fin n, (σ k : ℝ≥0∞)) ≠ 0 := by
    have hnat : (∑ k : Fin n, (σ k : ℝ≥0∞)) = ((∑ k : Fin n, σ k : ℕ) : ℝ≥0∞) := by
      rw [Nat.cast_sum]
    rw [hnat]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have hden_ne_top : ((intraLevelProposalBound n : ℝ≥0∞) * (2 ^ b : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top 2))
  exact ENNReal.div_pos hnum_ne hden_ne_top

/-- Strict positive single-round acceptance probability (`none < 1`) for `b`-bit normalized
significands `2 ^ (b - 1) ≤ σ k < 2 ^ b` with `1 ≤ b` and `1 ≤ n`. -/
theorem intraLevelRound_map_decode_none_lt_one_of_normalized (b n : ℕ) (hb : 1 ≤ b)
    (hn : 1 ≤ n) (σ : Fin n → ℕ) (hnorm : ∀ k, 2 ^ (b - 1) ≤ σ k ∧ σ k < 2 ^ b) :
    (intraLevelRoundPMF b n hn).map (intraLevelDecode b n σ) none < 1 := by
  have hk0 : Fin n := ⟨0, hn⟩
  have hb_sub : b - 1 + 1 = b := Nat.sub_add_cancel hb
  have hpow_pos : 0 < 2 ^ (b - 1) := by
    have h2b : 0 < 2 ^ b := Nat.two_pow_pos b
    rw [← hb_sub, pow_succ'] at h2b
    omega
  have hsig_pos : 0 < σ hk0 := lt_of_lt_of_le hpow_pos (hnorm hk0).1
  have hsum_pos : 0 < ∑ k : Fin n, σ k :=
    lt_of_lt_of_le hsig_pos
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ hk0))
  exact intraLevelRound_map_decode_none_lt_one b n hn σ hsum_pos fun k ↦ (hnorm k).2.le

/-- Strict positive single-round acceptance probability (`none < 1`) directly for a nonempty
family of normalized weights `w : Fin n → NormalizedWeight fmt`. -/
lemma intraLevelRound_map_decode_none_lt_one_of_weights {fmt : FloatFormat} (n : ℕ)
    (hn : 1 ≤ n) (w : Fin n → NormalizedWeight fmt) :
    (intraLevelRoundPMF fmt.b n hn).map
        (intraLevelDecode fmt.b n (fun k ↦ (w k).sig)) none < 1 :=
  intraLevelRound_map_decode_none_lt_one_of_normalized fmt.b n fmt.hb hn
    (fun k ↦ (w k).sig) fun k ↦ ⟨(w k).sig_ge, (w k).sig_lt⟩

/-- Stopped execution trace distribution of intra-level rejection sampling. -/
noncomputable def intraLevelTracePMF (b n : ℕ) (hn : 1 ≤ n) (σ : Fin n → ℕ)
    (hacc : (intraLevelRoundPMF b n hn).map (intraLevelDecode b n σ) none < 1) :
    PMF (PMF.RetryTrace (Fin (intraLevelProposalBound n) × Fin (2 ^ b))) :=
  PMF.retryTracePMF (intraLevelRoundPMF b n hn) (intraLevelDecode b n σ) hacc

/-- Unfolding formula for `intraLevelTracePMF`. -/
lemma intraLevelTracePMF_def (b n : ℕ) (hn : 1 ≤ n) (σ : Fin n → ℕ)
    (hacc : (intraLevelRoundPMF b n hn).map (intraLevelDecode b n σ) none < 1) :
    intraLevelTracePMF b n hn σ hacc =
      PMF.retryTracePMF (intraLevelRoundPMF b n hn) (intraLevelDecode b n σ) hacc := rfl

/-- Exact marginal output distribution of intra-level rejection sampling on `Fin n`. -/
noncomputable def intraLevelPMF (b n : ℕ) (hn : 1 ≤ n) (σ : Fin n → ℕ)
    (hacc : (intraLevelRoundPMF b n hn).map (intraLevelDecode b n σ) none < 1) :
    PMF (Fin n) :=
  PMF.retryPMF ((intraLevelRoundPMF b n hn).map (intraLevelDecode b n σ)) hacc

/-- Unfolding formula for `intraLevelPMF`. -/
lemma intraLevelPMF_def (b n : ℕ) (hn : 1 ≤ n) (σ : Fin n → ℕ)
    (hacc : (intraLevelRoundPMF b n hn).map (intraLevelDecode b n σ) none < 1) :
    intraLevelPMF b n hn σ hacc =
      PMF.retryPMF ((intraLevelRoundPMF b n hn).map (intraLevelDecode b n σ)) hacc := rfl

/-- Marginal law of the decoded final accepting outcome in `intraLevelTracePMF` matches
`(intraLevelPMF b n hn σ hacc).map some`. -/
theorem map_decode_traceAccept_intraLevelTracePMF (b n : ℕ) (hn : 1 ≤ n) (σ : Fin n → ℕ)
    (hacc : (intraLevelRoundPMF b n hn).map (intraLevelDecode b n σ) none < 1) :
    (intraLevelTracePMF b n hn σ hacc).map (fun t ↦ intraLevelDecode b n σ t.2.2) =
      (intraLevelPMF b n hn σ hacc).map some :=
  PMF.map_decode_traceAccept_retryTracePMF (intraLevelRoundPMF b n hn)
    (intraLevelDecode b n σ) hacc

/-- Extracting the decoded accepting index from `intraLevelTracePMF` via `Option.getD · d`
yields `intraLevelPMF` identically. -/
theorem map_getD_decode_traceAccept_intraLevelTracePMF_eq (b n : ℕ) (hn : 1 ≤ n)
    (σ : Fin n → ℕ)
    (hacc : (intraLevelRoundPMF b n hn).map (intraLevelDecode b n σ) none < 1)
    (d : Fin n) :
    (intraLevelTracePMF b n hn σ hacc).map
        (fun t ↦ (intraLevelDecode b n σ t.2.2).getD d) =
      intraLevelPMF b n hn σ hacc :=
  PMF.map_getD_decode_traceAccept_retryTracePMF (intraLevelRoundPMF b n hn)
    (intraLevelDecode b n σ) hacc d

/-! ### Exactness of Intra-Level Sampling -/

/-- Extended-real exactness of intra-level sampling: index `j : Fin n` is returned with
probability `(σ j : ℝ≥0∞) / ∑ k : Fin n, (σ k : ℝ≥0∞)`. -/
theorem intraLevelPMF_apply_eq (b n : ℕ) (hn : 1 ≤ n) (σ : Fin n → ℕ)
    (hle : ∀ k, σ k ≤ 2 ^ b)
    (hacc : (intraLevelRoundPMF b n hn).map (intraLevelDecode b n σ) none < 1)
    (j : Fin n) :
    intraLevelPMF b n hn σ hacc j = (σ j : ℝ≥0∞) / ∑ k : Fin n, (σ k : ℝ≥0∞) := by
  rw [intraLevelPMF_def, PMF.retryPMF_apply,
    intraLevelRound_map_decode_some b n hn σ hle j,
    one_sub_intraLevelRound_map_decode_none b n hn σ hle]
  set D : ℝ≥0∞ := (intraLevelProposalBound n : ℝ≥0∞) * (2 ^ b : ℝ≥0∞)
  have hD0 : D ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact Nat.cast_ne_zero.mpr (by have := one_le_intraLevelProposalBound n; omega)
    · exact pow_ne_zero b (by norm_num)
  have hDtop : D ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top 2))
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr hD0))
      (Or.inr (ENNReal.inv_ne_zero.mpr hDtop)),
    inv_inv]
  calc
    (σ j : ℝ≥0∞) * D⁻¹ * ((∑ k : Fin n, (σ k : ℝ≥0∞))⁻¹ * D)
        = (σ j : ℝ≥0∞) * (D⁻¹ * D) * (∑ k : Fin n, (σ k : ℝ≥0∞))⁻¹ := by ring
    _ = (σ j : ℝ≥0∞) * (∑ k : Fin n, (σ k : ℝ≥0∞))⁻¹ := by
          rw [ENNReal.inv_mul_cancel hD0 hDtop, mul_one]

/-- Real-valued exactness of intra-level sampling: index `j : Fin n` is returned with
probability `(σ j : ℝ) / ∑ k : Fin n, (σ k : ℝ)`. -/
theorem intraLevelPMF_toReal_apply_eq (b n : ℕ) (hn : 1 ≤ n) (σ : Fin n → ℕ)
    (hle : ∀ k, σ k ≤ 2 ^ b)
    (hacc : (intraLevelRoundPMF b n hn).map (intraLevelDecode b n σ) none < 1)
    (j : Fin n) :
    (intraLevelPMF b n hn σ hacc j).toReal = (σ j : ℝ) / ∑ k : Fin n, (σ k : ℝ) := by
  rw [intraLevelPMF_apply_eq b n hn σ hle hacc j, ENNReal.toReal_div]
  have hsum_enn : ∑ k : Fin n, (σ k : ℝ≥0∞) = ((∑ k : Fin n, σ k : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_sum]
  have hsum_real : ∑ k : Fin n, (σ k : ℝ) = ((∑ k : Fin n, σ k : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
  rw [ENNReal.toReal_natCast, hsum_enn, ENNReal.toReal_natCast, hsum_real]

/-- Exactness in terms of represented real weights when all `w k` lie in the same exponent
level `ℓ`: `intraLevelPMF` outputs `j` with probability `(w j).realVal / ∑ k, (w k).realVal`. -/
theorem intraLevelPMF_realVal_eq {fmt : FloatFormat} (n : ℕ) (hn : 1 ≤ n)
    (w : Fin n → NormalizedWeight fmt) (ℓ : ℤ) (hℓ : ∀ k, (w k).exp = ℓ)
    (hacc : (intraLevelRoundPMF fmt.b n hn).map
        (intraLevelDecode fmt.b n (fun k ↦ (w k).sig)) none < 1)
    (j : Fin n) :
    (intraLevelPMF fmt.b n hn (fun k ↦ (w k).sig) hacc j).toReal =
      (w j).realVal / ∑ k : Fin n, (w k).realVal := by
  rw [intraLevelPMF_toReal_apply_eq fmt.b n hn (fun k ↦ (w k).sig)
    (fun k ↦ (w k).sig_lt.le) hacc j]
  have hpow_ne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
  have hw_eq : ∀ k : Fin n, (w k).realVal = ((w k).sig : ℝ) * (2 : ℝ) ^ ℓ := fun k ↦ by
    rw [NormalizedWeight.realVal_def, hℓ k]
  simp_rw [hw_eq, ← Finset.sum_mul]
  rw [mul_div_mul_right _ _ hpow_ne]

/-! ### Expected Intra-Level Runtime Bound -/

/-- Strict lower bound `1 / 4 < p_acc` on the single-round acceptance probability for
`b`-bit normalized significands. -/
theorem one_fourth_lt_intraLevel_acc_prob (b n : ℕ) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (σ : Fin n → ℕ) (hnorm : ∀ j, 2 ^ (b - 1) ≤ σ j ∧ σ j < 2 ^ b) :
    (1 / 4 : ℝ) <
      1 - ((intraLevelRoundPMF b n hn).map (intraLevelDecode b n σ) none).toReal := by
  have hacc := intraLevelRound_map_decode_none_lt_one_of_normalized b n hb hn σ hnorm
  have hacc_eq :
      1 - ((intraLevelRoundPMF b n hn).map (intraLevelDecode b n σ) none).toReal =
        ((∑ k : Fin n, σ k : ℕ) : ℝ) /
          (((intraLevelProposalBound n : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ)) := by
    have h1 := congrArg ENNReal.toReal
      (one_sub_intraLevelRound_map_decode_none b n hn σ fun k ↦ (hnorm k).2.le)
    rw [ENNReal.toReal_sub_of_le hacc.le ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_div] at h1
    have hnum : ∑ k : Fin n, (σ k : ℝ≥0∞) = ((∑ k : Fin n, σ k : ℕ) : ℝ≥0∞) := by
      rw [Nat.cast_sum]
    have hden : (intraLevelProposalBound n : ℝ≥0∞) * (2 ^ b : ℝ≥0∞) =
        ((intraLevelProposalBound n * 2 ^ b : ℕ) : ℝ≥0∞) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hnum, hden, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_mul] at h1
    exact h1
  rw [hacc_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hB_pos : (0 : ℝ) < (intraLevelProposalBound n : ℝ) := by
    exact_mod_cast one_le_intraLevelProposalBound n
  have hB_lt : (intraLevelProposalBound n : ℝ) < 2 * (n : ℝ) := by
    exact_mod_cast intraLevelProposalBound_lt_two_mul hn
  have hpow_half : ((2 ^ b : ℕ) : ℝ) = 2 * ((2 ^ (b - 1) : ℕ) : ℝ) := by
    have hnat : 2 ^ b = 2 * 2 ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, Nat.pow_succ']
    exact_mod_cast hnat
  have hpow_pos : (0 : ℝ) < ((2 ^ (b - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.two_pow_pos (b - 1)
  have hsum_ge : n * 2 ^ (b - 1) ≤ ∑ k : Fin n, σ k := by
    calc
      n * 2 ^ (b - 1) = ∑ _k : Fin n, 2 ^ (b - 1) := by
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      _ ≤ ∑ k : Fin n, σ k := Finset.sum_le_sum fun k _ ↦ (hnorm k).1
  have hsum_ge_r : (n : ℝ) * ((2 ^ (b - 1) : ℕ) : ℝ) ≤ ((∑ k : Fin n, σ k : ℕ) : ℝ) := by
    exact_mod_cast hsum_ge
  have hden_pos : (0 : ℝ) < (intraLevelProposalBound n : ℝ) * ((2 ^ b : ℕ) : ℝ) := by
    rw [hpow_half]
    positivity
  have hlt_mid : (1 / 4 : ℝ) <
      ((n : ℝ) * ((2 ^ (b - 1) : ℕ) : ℝ)) /
        ((intraLevelProposalBound n : ℝ) * ((2 ^ b : ℕ) : ℝ)) := by
    rw [hpow_half, lt_div_iff₀ (by positivity)]
    nlinarith
  exact lt_of_lt_of_le hlt_mid (div_le_div_of_nonneg_right hsum_ge_r hden_pos.le)

/-- Expected number of proposal iterations of Algorithm 2 (`intraLevelTracePMF`) is strictly
less than `4` for `b`-bit normalized significands. -/
theorem intraLevelTracePMF_expected_iterations_lt_four (b n : ℕ) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (σ : Fin n → ℕ) (hnorm : ∀ j, 2 ^ (b - 1) ≤ σ j ∧ σ j < 2 ^ b)
    (hacc : (intraLevelRoundPMF b n hn).map (intraLevelDecode b n σ) none < 1) :
    ∑' t : PMF.RetryTrace (Fin (intraLevelProposalBound n) × Fin (2 ^ b)),
        (intraLevelTracePMF b n hn σ hacc t).toReal * (PMF.traceLength t : ℝ) < 4 := by
  rw [intraLevelTracePMF_def, PMF.tsum_traceLength_retryTracePMF_eq_traceLength]
  have hacc_lb := one_fourth_lt_intraLevel_acc_prob b n hb hn σ hnorm
  have h4 : (4 : ℝ) = (1 / 4 : ℝ)⁻¹ := by norm_num
  rw [h4]
  exact inv_strictAnti₀ (by norm_num) hacc_lb

/-- Expected number of proposal iterations of Algorithm 2 (`intraLevelTracePMF`) is at most
`4` for `b`-bit normalized significands. -/
theorem intraLevelTracePMF_expected_iterations_le_four (b n : ℕ) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (σ : Fin n → ℕ) (hnorm : ∀ j, 2 ^ (b - 1) ≤ σ j ∧ σ j < 2 ^ b)
    (hacc : (intraLevelRoundPMF b n hn).map (intraLevelDecode b n σ) none < 1) :
    ∑' t : PMF.RetryTrace (Fin (intraLevelProposalBound n) × Fin (2 ^ b)),
        (intraLevelTracePMF b n hn σ hacc t).toReal * (PMF.traceLength t : ℝ) ≤ 4 :=
  (intraLevelTracePMF_expected_iterations_lt_four b n hb hn σ hnorm hacc).le

/-! ### Dynamic-Level Bridge -/

section LevelBridge

variable {fmt : FloatFormat} {ι : Type*} [Fintype ι]

/-- Finset of all active items `j : ι` currently assigned a normalized weight at exponent
level `ℓ`. -/
def levelActiveItems (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) : Finset ι :=
  Finset.univ.filter fun j ↦
    (match weights j with
     | none => false
     | some w => decide (w.exp = ℓ) : Bool) = true

/-- Membership characterization for `levelActiveItems`. -/
@[simp, grind =]
lemma mem_levelActiveItems_iff (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ)
    (j : ι) :
    j ∈ levelActiveItems weights ℓ ↔ ∃ w, weights j = some w ∧ w.exp = ℓ := by
  dsimp [levelActiveItems]
  rw [Finset.mem_filter]
  cases hw : weights j with
  | none => simp
  | some w => simp

/-- Summing `itemLevelSig (weights j) ℓ` over `levelActiveItems weights ℓ` recovers
`levelSigSum weights ℓ`. -/
theorem sum_levelActiveItems_sig_eq_levelSigSum
    (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) :
    ∑ j ∈ levelActiveItems weights ℓ, itemLevelSig (weights j) ℓ = levelSigSum weights ℓ := by
  rw [levelSigSum_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [mem_levelActiveItems_iff] at hj
  cases hw : weights j with
  | none => rfl
  | some w =>
    simp only [itemLevelSig_some]
    split_ifs with heq
    · exact False.elim (hj ⟨w, hw, heq⟩)
    · rfl

/-- Summing `itemRealWeight (weights j)` over `levelActiveItems weights ℓ` recovers
`levelExactWeight weights ℓ`. -/
theorem sum_levelActiveItems_realVal_eq_levelExactWeight
    (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) :
    ∑ j ∈ levelActiveItems weights ℓ, itemRealWeight (weights j) =
      levelExactWeight weights ℓ := by
  have hpt : ∀ j ∈ levelActiveItems weights ℓ,
      itemRealWeight (weights j) = (itemLevelSig (weights j) ℓ : ℝ) * (2 : ℝ) ^ ℓ := by
    intro j hj
    obtain ⟨w, hw, hexp⟩ := (mem_levelActiveItems_iff weights ℓ j).mp hj
    rw [hw, itemRealWeight_some, itemLevelSig_some, ite_eq_left hexp,
      NormalizedWeight.realVal_def, hexp]
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, levelExactWeight_def,
    ← sum_levelActiveItems_sig_eq_levelSigSum weights ℓ, Nat.cast_sum]

/-- `levelActiveItems weights ℓ` is nonempty if and only if `0 < levelSigSum weights ℓ`. -/
lemma levelActiveItems_nonempty_iff_levelSigSum_pos
    (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) :
    (levelActiveItems weights ℓ).Nonempty ↔ 0 < levelSigSum weights ℓ := by
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨w, hw, hexp⟩ := (mem_levelActiveItems_iff weights ℓ j).mp hj
    have hle : w.sig ≤ levelSigSum weights ℓ := by
      calc
        w.sig = itemLevelSig (weights j) ℓ := by simp [hw, hexp]
        _ ≤ levelSigSum weights ℓ :=
          Finset.single_le_sum (f := fun k ↦ itemLevelSig (weights k) ℓ)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    exact lt_of_lt_of_le w.sig_pos hle
  · intro hpos
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 := sum_levelActiveItems_sig_eq_levelSigSum weights ℓ
    rw [hne, Finset.sum_empty] at h0
    omega

/-- Normalized weight stored at slot `k : Fin n` under an arbitrary slot bijection
`ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ}`. -/
def levelSlotWeight (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) {n : ℕ}
    (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ}) (k : Fin n) :
    NormalizedWeight fmt :=
  (weights (ord k).1).get <|
    Option.isSome_iff_exists.mpr
      (let ⟨w, hw, _⟩ := (mem_levelActiveItems_iff weights ℓ (ord k).1).mp (ord k).2
       ⟨w, hw⟩)

/-- Every slot weight `levelSlotWeight weights ℓ ord k` has normalized exponent `ℓ`. -/
@[simp, grind =]
lemma levelSlotWeight_exp (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) {n : ℕ}
    (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ}) (k : Fin n) :
    (levelSlotWeight weights ℓ ord k).exp = ℓ := by
  obtain ⟨w, hw, hexp⟩ := (mem_levelActiveItems_iff weights ℓ (ord k).1).mp (ord k).2
  have hget : levelSlotWeight weights ℓ ord k = w := by
    dsimp [levelSlotWeight]
    simp [hw]
  rw [hget, hexp]

/-- Every slot weight `levelSlotWeight weights ℓ ord k` has real value equal to
`itemRealWeight (weights (ord k).1)`. -/
@[simp, grind =]
lemma levelSlotWeight_realVal (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) {n : ℕ}
    (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ}) (k : Fin n) :
    (levelSlotWeight weights ℓ ord k).realVal = itemRealWeight (weights (ord k).1) := by
  obtain ⟨w, hw, _⟩ := (mem_levelActiveItems_iff weights ℓ (ord k).1).mp (ord k).2
  have hget : levelSlotWeight weights ℓ ord k = w := by
    dsimp [levelSlotWeight]
    simp [hw]
  rw [hget, hw, itemRealWeight_some]

/-- Normalized significand `σ k` stored at slot `k : Fin n` of level `ℓ` under slot ordering
`ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ}`. -/
def levelSlotSig (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) {n : ℕ}
    (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ}) (k : Fin n) : ℕ :=
  (levelSlotWeight weights ℓ ord k).sig

/-- Unfolding formula for `levelSlotSig`. -/
lemma levelSlotSig_def (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) {n : ℕ}
    (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ}) (k : Fin n) :
    levelSlotSig weights ℓ ord k = (levelSlotWeight weights ℓ ord k).sig := rfl

/-- When `weights (ord k).1 = some w`, `levelSlotSig weights ℓ ord k` reduces to `w.sig`. -/
lemma levelSlotSig_eq_of_eq_some (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) {n : ℕ}
    (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ}) (k : Fin n)
    {w : NormalizedWeight fmt} (hw : weights (ord k).1 = some w) :
    levelSlotSig weights ℓ ord k = w.sig := by
  dsimp [levelSlotSig, levelSlotWeight]
  simp [hw]

/-- Every slot significand `levelSlotSig weights ℓ ord k` satisfies the `fmt.b`-bit
normalization bounds `2 ^ (fmt.b - 1) ≤ σ k < 2 ^ fmt.b`. -/
lemma levelSlotSig_normalized (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) {n : ℕ}
    (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ}) (k : Fin n) :
    2 ^ (fmt.b - 1) ≤ levelSlotSig weights ℓ ord k ∧
      levelSlotSig weights ℓ ord k < 2 ^ fmt.b :=
  ⟨(levelSlotWeight weights ℓ ord k).sig_ge, (levelSlotWeight weights ℓ ord k).sig_lt⟩

/-- Summing slot significands over `Fin n` equals `levelSigSum weights ℓ`, independently of the
slot bijection `ord`. -/
theorem sum_levelSlotSig_eq_levelSigSum (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ)
    {n : ℕ} (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ}) :
    ∑ k : Fin n, levelSlotSig weights ℓ ord k = levelSigSum weights ℓ := by
  have hslot : ∀ k : Fin n,
      levelSlotSig weights ℓ ord k = itemLevelSig (weights (ord k).1) ℓ := by
    intro k
    obtain ⟨w, hw, hexp⟩ := (mem_levelActiveItems_iff weights ℓ (ord k).1).mp (ord k).2
    rw [levelSlotSig_eq_of_eq_some weights ℓ ord k hw, hw, itemLevelSig_some, ite_eq_left hexp]
  simp_rw [hslot]
  rw [Equiv.sum_comp ord (fun x : {j : ι // j ∈ levelActiveItems weights ℓ} ↦
      itemLevelSig (weights x.1) ℓ),
    Finset.sum_coe_sort (levelActiveItems weights ℓ) (fun j ↦ itemLevelSig (weights j) ℓ)]
  exact sum_levelActiveItems_sig_eq_levelSigSum weights ℓ

/-- Summing slot real weights over `Fin n` equals `levelExactWeight weights ℓ`. -/
theorem sum_levelSlotWeight_realVal_eq_levelExactWeight
    (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) {n : ℕ}
    (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ}) :
    ∑ k : Fin n, (levelSlotWeight weights ℓ ord k).realVal = levelExactWeight weights ℓ := by
  simp_rw [levelSlotWeight_realVal]
  rw [Equiv.sum_comp ord (fun x : {j : ι // j ∈ levelActiveItems weights ℓ} ↦
      itemRealWeight (weights x.1)),
    Finset.sum_coe_sort (levelActiveItems weights ℓ) (fun j ↦ itemRealWeight (weights j))]
  exact sum_levelActiveItems_realVal_eq_levelExactWeight weights ℓ

/-- Stopped intra-level execution trace on slot array ordered by `ord`. -/
noncomputable def intraLevelItemTracePMF (weights : ι → Option (NormalizedWeight fmt))
    (ℓ : ℤ) {n : ℕ} (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ})
    (hn : 1 ≤ n) :
    PMF (PMF.RetryTrace (Fin (intraLevelProposalBound n) × Fin (2 ^ fmt.b))) :=
  intraLevelTracePMF fmt.b n hn (levelSlotSig weights ℓ ord)
    (intraLevelRound_map_decode_none_lt_one_of_normalized fmt.b n fmt.hb hn
      (levelSlotSig weights ℓ ord) (levelSlotSig_normalized weights ℓ ord))

/-- Unfolding formula for `intraLevelItemTracePMF`. -/
lemma intraLevelItemTracePMF_def (weights : ι → Option (NormalizedWeight fmt))
    (ℓ : ℤ) {n : ℕ} (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ})
    (hn : 1 ≤ n) :
    intraLevelItemTracePMF weights ℓ ord hn =
      intraLevelTracePMF fmt.b n hn (levelSlotSig weights ℓ ord)
        (intraLevelRound_map_decode_none_lt_one_of_normalized fmt.b n fmt.hb hn
          (levelSlotSig weights ℓ ord) (levelSlotSig_normalized weights ℓ ord)) := rfl

/-- Item-level output distribution on `ι` produced by running Algorithm 2 on the dynamic
array slots of level `ℓ` ordered by `ord` and mapping the sampled slot back to `ι`. -/
noncomputable def intraLevelItemPMF (weights : ι → Option (NormalizedWeight fmt))
    (ℓ : ℤ) {n : ℕ} (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ})
    (hn : 1 ≤ n) : PMF ι :=
  (intraLevelPMF fmt.b n hn (levelSlotSig weights ℓ ord)
    (intraLevelRound_map_decode_none_lt_one_of_normalized fmt.b n fmt.hb hn
      (levelSlotSig weights ℓ ord) (levelSlotSig_normalized weights ℓ ord))).map
    fun k ↦ (ord k).1

/-- Unfolding formula for `intraLevelItemPMF`. -/
lemma intraLevelItemPMF_def (weights : ι → Option (NormalizedWeight fmt))
    (ℓ : ℤ) {n : ℕ} (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ})
    (hn : 1 ≤ n) :
    intraLevelItemPMF weights ℓ ord hn =
      (intraLevelPMF fmt.b n hn (levelSlotSig weights ℓ ord)
        (intraLevelRound_map_decode_none_lt_one_of_normalized fmt.b n fmt.hb hn
          (levelSlotSig weights ℓ ord) (levelSlotSig_normalized weights ℓ ord))).map
        fun k ↦ (ord k).1 := rfl

/-- Mapping the decoded final outcome of `intraLevelItemTracePMF` to `ι` recovers
`intraLevelItemPMF` identically. -/
theorem intraLevelItemTracePMF_map_decode_eq (weights : ι → Option (NormalizedWeight fmt))
    (ℓ : ℤ) {n : ℕ} (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ})
    (hn : 1 ≤ n) :
    (intraLevelItemTracePMF weights ℓ ord hn).map
        (fun t ↦ (ord ((intraLevelDecode fmt.b n (levelSlotSig weights ℓ ord) t.2.2).getD
          ⟨0, hn⟩)).1) =
      intraLevelItemPMF weights ℓ ord hn := by
  have hcomp :
      (fun t : PMF.RetryTrace (Fin (intraLevelProposalBound n) × Fin (2 ^ fmt.b)) ↦
          (ord ((intraLevelDecode fmt.b n (levelSlotSig weights ℓ ord) t.2.2).getD
            ⟨0, hn⟩)).1) =
        (fun k ↦ (ord k).1) ∘
          (fun t ↦ (intraLevelDecode fmt.b n (levelSlotSig weights ℓ ord) t.2.2).getD
            ⟨0, hn⟩) := rfl
  rw [hcomp, ← PMF.map_comp, intraLevelItemTracePMF_def,
    map_getD_decode_traceAccept_intraLevelTracePMF_eq, intraLevelItemPMF_def]

/-- Exact `ℝ≥0∞` output probability of `intraLevelItemPMF` at an item `j` in level `ℓ`. -/
theorem intraLevelItemPMF_apply_of_mem (weights : ι → Option (NormalizedWeight fmt))
    (ℓ : ℤ) {n : ℕ} (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ})
    (hn : 1 ≤ n) {j : ι} (hj : j ∈ levelActiveItems weights ℓ) :
    intraLevelItemPMF weights ℓ ord hn j =
      ((itemLevelSig (weights j) ℓ : ℝ≥0∞) / (levelSigSum weights ℓ : ℝ≥0∞)) := by
  classical
  let k₀ : Fin n := ord.symm ⟨j, hj⟩
  have hk₀_val : (ord k₀).1 = j := congrArg Subtype.val (ord.apply_symm_apply ⟨j, hj⟩)
  rw [intraLevelItemPMF_def, PMF.map_apply, tsum_fintype, Finset.sum_eq_single k₀]
  · rw [ite_eq_left hk₀_val.symm]
    rw [intraLevelPMF_apply_eq fmt.b n hn (levelSlotSig weights ℓ ord)
      (fun k ↦ (levelSlotSig_normalized weights ℓ ord k).2.le)]
    have hnum : levelSlotSig weights ℓ ord k₀ = itemLevelSig (weights j) ℓ := by
      obtain ⟨w, hw, hexp⟩ := (mem_levelActiveItems_iff weights ℓ j).mp hj
      have hw' : weights (ord k₀).1 = some w := hk₀_val ▸ hw
      rw [levelSlotSig_eq_of_eq_some weights ℓ ord k₀ hw', hw, itemLevelSig_some,
        ite_eq_left hexp]
    have hden : ∑ k : Fin n, (levelSlotSig weights ℓ ord k : ℝ≥0∞) =
        (levelSigSum weights ℓ : ℝ≥0∞) := by
      rw [← Nat.cast_sum, sum_levelSlotSig_eq_levelSigSum weights ℓ ord]
    rw [hnum, hden]
  · intro k _ hk
    have hne : j ≠ (ord k).1 := by
      intro heq
      exact hk (ord.injective (Subtype.ext (heq.symm.trans hk₀_val.symm)))
    rw [ite_eq_right hne]
  · intro hkmem
    exact False.elim (hkmem (Finset.mem_univ k₀))

/-- `intraLevelItemPMF` assigns zero probability to every item not in level `ℓ`. -/
theorem intraLevelItemPMF_apply_of_notMem (weights : ι → Option (NormalizedWeight fmt))
    (ℓ : ℤ) {n : ℕ} (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ})
    (hn : 1 ≤ n) {j : ι} (hj : j ∉ levelActiveItems weights ℓ) :
    intraLevelItemPMF weights ℓ ord hn j = 0 := by
  classical
  rw [intraLevelItemPMF_def, PMF.map_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hne : j ≠ (ord k).1 := by
    intro heq
    exact hj (heq ▸ (ord k).2)
  rw [ite_eq_right hne]

/-- Exact real-valued output distribution of `intraLevelItemPMF`: every `j : ι` is sampled
with probability `itemRealWeight (weights j) / levelExactWeight weights ℓ` if
`j ∈ levelActiveItems weights ℓ` and `0` otherwise, independent of the slot permutation
`ord`. -/
theorem intraLevelItemPMF_apply_toReal [DecidableEq ι]
    (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) {n : ℕ}
    (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ}) (hn : 1 ≤ n) (j : ι) :
    (intraLevelItemPMF weights ℓ ord hn j).toReal =
      if j ∈ levelActiveItems weights ℓ then
        itemRealWeight (weights j) / levelExactWeight weights ℓ
      else 0 := by
  by_cases hj : j ∈ levelActiveItems weights ℓ
  · rw [ite_eq_left hj, intraLevelItemPMF_apply_of_mem weights ℓ ord hn hj, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    obtain ⟨w, hw, hexp⟩ := (mem_levelActiveItems_iff weights ℓ j).mp hj
    have hpow_ne : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
    rw [hw, itemLevelSig_some, ite_eq_left hexp, itemRealWeight_some,
      NormalizedWeight.realVal_def, hexp, levelExactWeight_def,
      mul_div_mul_right _ _ hpow_ne]
  · rw [ite_eq_right hj, intraLevelItemPMF_apply_of_notMem weights ℓ ord hn hj,
      ENNReal.toReal_zero]

/-- `intraLevelItemPMF` is independent of the slot bijection `ord`. -/
theorem intraLevelItemPMF_eq_of_equiv (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ)
    {n₁ n₂ : ℕ} (ord₁ : Fin n₁ ≃ {j : ι // j ∈ levelActiveItems weights ℓ})
    (ord₂ : Fin n₂ ≃ {j : ι // j ∈ levelActiveItems weights ℓ})
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    intraLevelItemPMF weights ℓ ord₁ hn₁ = intraLevelItemPMF weights ℓ ord₂ hn₂ := by
  ext j
  by_cases hj : j ∈ levelActiveItems weights ℓ
  · rw [intraLevelItemPMF_apply_of_mem weights ℓ ord₁ hn₁ hj,
      intraLevelItemPMF_apply_of_mem weights ℓ ord₂ hn₂ hj]
  · rw [intraLevelItemPMF_apply_of_notMem weights ℓ ord₁ hn₁ hj,
      intraLevelItemPMF_apply_of_notMem weights ℓ ord₂ hn₂ hj]

/-- Expected intra-level iteration count of `intraLevelItemTracePMF` is strictly less than
`4`. -/
theorem intraLevelItemTracePMF_expected_iterations_lt_four
    (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) {n : ℕ}
    (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ}) (hn : 1 ≤ n) :
    ∑' t : PMF.RetryTrace (Fin (intraLevelProposalBound n) × Fin (2 ^ fmt.b)),
        (intraLevelItemTracePMF weights ℓ ord hn t).toReal * (PMF.traceLength t : ℝ) < 4 :=
  intraLevelTracePMF_expected_iterations_lt_four fmt.b n fmt.hb hn
    (levelSlotSig weights ℓ ord) (levelSlotSig_normalized weights ℓ ord) _

/-- Expected intra-level iteration count of `intraLevelItemTracePMF` is at most `4`. -/
theorem intraLevelItemTracePMF_expected_iterations_le_four
    (weights : ι → Option (NormalizedWeight fmt)) (ℓ : ℤ) {n : ℕ}
    (ord : Fin n ≃ {j : ι // j ∈ levelActiveItems weights ℓ}) (hn : 1 ≤ n) :
    ∑' t : PMF.RetryTrace (Fin (intraLevelProposalBound n) × Fin (2 ^ fmt.b)),
        (intraLevelItemTracePMF weights ℓ ord hn t).toReal * (PMF.traceLength t : ℝ) ≤ 4 :=
  (intraLevelItemTracePMF_expected_iterations_lt_four weights ℓ ord hn).le

end LevelBridge

/-! ### Non-Vacuity Witness (`n = 3`, `B = 4`, `b = 64`) -/

private def witnessFloat0 : PositiveBinaryFloat 53 11 :=
  ⟨⟨1023, by decide⟩, ⟨0, by decide⟩, by decide, by decide⟩

private def witnessFloat1 : PositiveBinaryFloat 53 11 :=
  ⟨⟨1023, by decide⟩, ⟨2 ^ 51, by decide⟩, by decide, by decide⟩

private def witnessFloat2 : PositiveBinaryFloat 53 11 :=
  ⟨⟨1023, by decide⟩, ⟨2 ^ 50, by decide⟩, by decide, by decide⟩

private def witnessWeightsFin3 : Fin 3 → NormalizedWeight ieee64FloatFormat
  | 0 => witnessFloat0.normalize (by norm_num) (by norm_num) (by norm_num)
  | 1 => witnessFloat1.normalize (by norm_num) (by norm_num) (by norm_num)
  | 2 => witnessFloat2.normalize (by norm_num) (by norm_num) (by norm_num)

private lemma witnessWeightsFin3_exp (k : Fin 3) :
    (witnessWeightsFin3 k).exp = -63 := by
  fin_cases k <;>
    exact show ieee64FloatFormat.levelExp ⟨1074, by decide⟩ = -63 by
      rw [FloatFormat.levelExp_def, ieee64FloatFormat_eMin]; norm_num

private lemma witnessWeightsFin3_sig0 : (witnessWeightsFin3 0).sig = 4 * 2 ^ 61 := by
  change (2 ^ (53 - 1) + 0) * 2 ^ (64 - 53) = 4 * 2 ^ 61; norm_num

private lemma witnessWeightsFin3_sig1 : (witnessWeightsFin3 1).sig = 6 * 2 ^ 61 := by
  change (2 ^ (53 - 1) + 2 ^ 51) * 2 ^ (64 - 53) = 6 * 2 ^ 61; norm_num

private lemma witnessWeightsFin3_sig2 : (witnessWeightsFin3 2).sig = 5 * 2 ^ 61 := by
  change (2 ^ (53 - 1) + 2 ^ 50) * 2 ^ (64 - 53) = 5 * 2 ^ 61; norm_num

/-- Concrete non-vacuity witness in IEEE-64 (`b = 64`, `n = 3`, `B = 4`) using three normal
floating-point weights (`1.0`, `1.5`, `1.25`) at exponent `-63`: verifies `B = 4`, unequal
significands, exact output distribution `(4 / 15, 2 / 5, 1 / 3)`, single-round acceptance
probability `15 / 32 > 1 / 4`, and exact expected iterations `32 / 15 < 4`. -/
theorem exists_intraLevel_nontrivial_witness :
    ∃ (w : Fin 3 → NormalizedWeight ieee64FloatFormat)
      (hacc : (intraLevelRoundPMF ieee64FloatFormat.b 3 (by norm_num)).map
        (intraLevelDecode ieee64FloatFormat.b 3 (fun k ↦ (w k).sig)) none < 1),
      intraLevelProposalBound 3 = 4 ∧
      ieee64FloatFormat.b = 64 ∧
      (∀ k : Fin 3, (w k).exp = -63) ∧
      (w 0).sig ≠ (w 1).sig ∧ (w 1).sig ≠ (w 2).sig ∧ (w 0).sig ≠ (w 2).sig ∧
      (intraLevelPMF ieee64FloatFormat.b 3 (by norm_num) (fun k ↦ (w k).sig) hacc 0).toReal =
        4 / 15 ∧
      (intraLevelPMF ieee64FloatFormat.b 3 (by norm_num) (fun k ↦ (w k).sig) hacc 1).toReal =
        2 / 5 ∧
      (intraLevelPMF ieee64FloatFormat.b 3 (by norm_num) (fun k ↦ (w k).sig) hacc 2).toReal =
        1 / 3 ∧
      1 - ((intraLevelRoundPMF ieee64FloatFormat.b 3 (by norm_num)).map
        (intraLevelDecode ieee64FloatFormat.b 3 (fun k ↦ (w k).sig)) none).toReal =
        15 / 32 ∧
      (1 / 4 : ℝ) < 1 - ((intraLevelRoundPMF ieee64FloatFormat.b 3 (by norm_num)).map
        (intraLevelDecode ieee64FloatFormat.b 3 (fun k ↦ (w k).sig)) none).toReal ∧
      (∑' t : PMF.RetryTrace (Fin (intraLevelProposalBound 3) × Fin (2 ^ ieee64FloatFormat.b)),
        (intraLevelTracePMF ieee64FloatFormat.b 3 (by norm_num)
          (fun k ↦ (w k).sig) hacc t).toReal * (PMF.traceLength t : ℝ)) = 32 / 15 ∧
      (∑' t : PMF.RetryTrace (Fin (intraLevelProposalBound 3) × Fin (2 ^ ieee64FloatFormat.b)),
        (intraLevelTracePMF ieee64FloatFormat.b 3 (by norm_num)
          (fun k ↦ (w k).sig) hacc t).toReal * (PMF.traceLength t : ℝ)) < 4 := by
  have hacc := intraLevelRound_map_decode_none_lt_one_of_weights 3 (by norm_num)
    witnessWeightsFin3
  have hB : intraLevelProposalBound 3 = 4 := by
    rw [intraLevelProposalBound_def]
    have hclog : Nat.clog 2 3 = 2 := Nat.le_antisymm
      (Nat.clog_le_of_le_pow (by norm_num))
      (Nat.lt_clog_iff_pow_lt (by norm_num) |>.mpr (by norm_num))
    rw [hclog]
    norm_num
  have hsum_real : ∑ k : Fin 3, ((witnessWeightsFin3 k).sig : ℝ) = 15 * (2 : ℝ) ^ (61 : ℕ) := by
    rw [Fin.sum_univ_three, witnessWeightsFin3_sig0, witnessWeightsFin3_sig1,
      witnessWeightsFin3_sig2]
    push_cast
    ring
  have hp_acc : 1 - ((intraLevelRoundPMF ieee64FloatFormat.b 3 (by norm_num)).map
      (intraLevelDecode ieee64FloatFormat.b 3
        (fun k ↦ (witnessWeightsFin3 k).sig)) none).toReal = 15 / 32 := by
    have h1 := congrArg ENNReal.toReal (one_sub_intraLevelRound_map_decode_none
      ieee64FloatFormat.b 3 (by norm_num) (fun k ↦ (witnessWeightsFin3 k).sig)
      fun k ↦ (witnessWeightsFin3 k).sig_lt.le)
    rw [ENNReal.toReal_sub_of_le hacc.le ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_div] at h1
    have hnum : ∑ k : Fin 3, ((witnessWeightsFin3 k).sig : ℝ≥0∞) =
        ((∑ k : Fin 3, (witnessWeightsFin3 k).sig : ℕ) : ℝ≥0∞) := by rw [Nat.cast_sum]
    have hden : (intraLevelProposalBound 3 : ℝ≥0∞) * (2 ^ ieee64FloatFormat.b : ℝ≥0∞) =
        ((intraLevelProposalBound 3 * 2 ^ ieee64FloatFormat.b : ℕ) : ℝ≥0∞) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hden_val :
        (intraLevelProposalBound 3 : ℝ) * ((2 ^ ieee64FloatFormat.b : ℕ) : ℝ) =
          4 * (2 : ℝ) ^ (64 : ℕ) := by
      rw [hB, ieee64FloatFormat_b]
      push_cast
      ring
    rw [hnum, hden, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_sum,
      hsum_real, hden_val] at h1
    rw [h1]
    norm_num
  have hiter : (∑' t : PMF.RetryTrace (Fin (intraLevelProposalBound 3) ×
      Fin (2 ^ ieee64FloatFormat.b)),
      (intraLevelTracePMF ieee64FloatFormat.b 3 (by norm_num)
        (fun k ↦ (witnessWeightsFin3 k).sig) hacc t).toReal * (PMF.traceLength t : ℝ)) =
      32 / 15 := by
    rw [intraLevelTracePMF_def, PMF.tsum_traceLength_retryTracePMF_eq_traceLength, hp_acc]
    norm_num
  refine ⟨witnessWeightsFin3, hacc, hB, rfl, witnessWeightsFin3_exp, ?_, ?_, ?_,
    ?_, ?_, ?_, hp_acc, ?_, hiter, ?_⟩
  · rw [witnessWeightsFin3_sig0, witnessWeightsFin3_sig1]; norm_num
  · rw [witnessWeightsFin3_sig1, witnessWeightsFin3_sig2]; norm_num
  · rw [witnessWeightsFin3_sig0, witnessWeightsFin3_sig2]; norm_num
  · rw [intraLevelPMF_toReal_apply_eq ieee64FloatFormat.b 3 (by norm_num)
      (fun k ↦ (witnessWeightsFin3 k).sig) (fun k ↦ (witnessWeightsFin3 k).sig_lt.le) hacc 0,
      hsum_real, witnessWeightsFin3_sig0]
    push_cast; norm_num
  · rw [intraLevelPMF_toReal_apply_eq ieee64FloatFormat.b 3 (by norm_num)
      (fun k ↦ (witnessWeightsFin3 k).sig) (fun k ↦ (witnessWeightsFin3 k).sig_lt.le) hacc 1,
      hsum_real, witnessWeightsFin3_sig1]
    push_cast; norm_num
  · rw [intraLevelPMF_toReal_apply_eq ieee64FloatFormat.b 3 (by norm_num)
      (fun k ↦ (witnessWeightsFin3 k).sig) (fun k ↦ (witnessWeightsFin3 k).sig_lt.le) hacc 2,
      hsum_real, witnessWeightsFin3_sig2]
    push_cast; norm_num
  · rw [hp_acc]; norm_num
  · rw [hiter]; norm_num

end Papers.arxiv_2506_14062

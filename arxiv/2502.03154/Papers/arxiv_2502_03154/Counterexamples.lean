module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Kristensen, Mathias Løkkegaard
   Laursen, "Infinite products with algebraic numbers", arXiv:2502.03154,
   https://arxiv.org/abs/2502.03154v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2502_03154.Defs
public import TauCeti.NumberTheory.Height.Absolute
public import TauCeti.NumberTheory.Height.House

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import PaperLib.NumberTheory.Height.PolyEval
import Papers.arxiv_2502_03154.HeightAux
import Papers.arxiv_2502_03154.MainResults
import Papers.arxiv_2502_03154.SeriesAux
import Papers.arxiv_2502_03154.Theorem1Lower
import Papers.arxiv_2502_03154.Theorem1UpperAux
import Papers.arxiv_2502_03154.Theorem2Phase
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Counterexamples and Boundary Disproofs for Source Hypotheses

This module collects concrete `0`-sorry counterexample and disproof theorems on shared carriers
documenting boundary conditions and proof-step hypotheses in *Infinite products with algebraic
numbers* by Simon Kristensen and Mathias Løkkegaard Laursen (`arXiv:2502.03154v1`), verified under
standard Lean axioms:

1. `Papers.arxiv_2502_03154.not_absMulHeight₁_le_house_zero`: at `α = 0`, `0` is an algebraic
   integer with `H(0) = 1 > 0 = ⌈0⌉`, justifying the `α ≠ 0` guard in Lemma 4
   (`lem:height_house_measure`, `main.tex:218–222`).
2. `Papers.arxiv_2502_03154.not_infinite_jump_fixed_k`: for any fixed `k ≥ 1`, `a_n = n` has
   `limsup a_n = ∞` while `(1 + 1 / k^2) max_{1 ≤ n ≤ N} a_n < a_{N+1}` holds for only finitely
   many `N`, justifying the `1 + 1 / N^2` factor in Lemma 9 (`lem:aN+1_lower_bound`,
   `main.tex:273–278`).
3. `Papers.arxiv_2502_03154.not_lemma_lower_bound_1_without_ne_neg` and
   `Papers.arxiv_2502_03154.not_thm_main1_without_ne_neg`: without the non-vanishing factor guard
   `α_n ≠ -b_n` when `e = -1`, an explicit sequence of negative integers (`α_1 = -2, b_1 = 2`)
   satisfies all printed hypotheses of Lemma 15 (`lem:lower bound 1`, `main.tex:363–392`) and
   Theorem 1 (`thm:main1`, `main.tex:128–144`) for arbitrary `D ≥ 1`, yet yields infinite
   product `0` of degree `1 ≤ D`.
4. `Papers.arxiv_2502_03154.not_xi_re_lt_neg_half_of_mul_lt_one`,
   `Papers.arxiv_2502_03154.counterexample_lemma_Re_gt_itemIV_xi`, and
   `Papers.arxiv_2502_03154.counterexample_lemma_Re_gt_itemIV_xi_full`: explicit Gaussian-integer
   witnesses in the gap `X * R < 1 < X * √(1 + R^2)` refuting the intermediate step
   `Re(ξ_{N+1, 1}) < -1/2` (`main.tex:983–987`, including `hprod_house` and `hlimsup` for every
   `D ≥ 1`), justifying the Cauchy–Schwarz condition `X * √(1 + R^2) < 1` in `PhaseCondition`.
   For refutations of the actual finite-fiber, eventual-separation, and algebraic-degree
   conclusions (`diagPartialProd α b N = diagPartialProd α b 4 = doubleProd α b` for `N ≥ 4`),
   see `CounterexamplesItemIV.lean` (`not_lemma_Re_gt_of_mul_lt_one`, without `hprod_house` or
   `hlimsup`) and `CounterexamplesItemIVFull.lean` (`not_lemma_Re_gt_full_of_mul_lt_one` and
   `not_thm_main2_remark_bullet3_of_mul_lt_one`, with `hprod_house` and `∀ D ≥ 1, hlimsup = ⊤`).
-/

public section

namespace Papers.arxiv_2502_03154

open Filter NumberField Polynomial Real Set
open scoped Topology

/-! ### 1. Lemma 4 (`lem:height_house_measure`, `main.tex:218–222`): `α = 0` boundary -/

/-- Counterexample at `α = 0` showing that `0` is an algebraic integer in `ℂ` for which
`H(0) ≤ ⌈0⌉` fails (`H(0) = 1` whereas `⌈0⌉ = 0`). Compare the repaired theorem
`absMulHeight₁_le_house_and_house_le_mahlerMeasure`. -/
theorem not_absMulHeight₁_le_house_zero :
    IsIntegral ℤ (0 : ℂ) ∧ ¬ absMulHeight₁ (0 : ℂ) ≤ TauCeti.house (0 : ℂ) := by
  refine ⟨isIntegral_zero, ?_⟩
  have h1 : 1 ≤ absMulHeight₁ (0 : ℂ) := one_le_absMulHeight₁ (0 : ℂ)
  rw [TauCeti.house_zero]
  linarith

/-! ### 2. Lemma 9 (`lem:aN+1_lower_bound`, `main.tex:273–278`): fixed `k` vs `N` -/

/-- Counterexample showing that for any fixed `k ≥ 1`, the sequence `a_n = n` satisfies
`limsup_{n → ∞} a_n = ∞` while `(1 + 1 / k^2) * max_{1 ≤ n ≤ N} a_n < a_{N + 1}` holds for only
finitely many `N`. Compare the repaired theorem `infinite_jump_one_add_inv_sq`. -/
theorem not_infinite_jump_fixed_k (k : ℕ) (hk : 1 ≤ k) :
    Filter.limsup (fun n : ℕ ↦ ((n : ℝ) : EReal)) Filter.atTop = ⊤ ∧
      {N : ℕ | ∃ hN : 1 ≤ N,
        (1 + 1 / (k : ℝ) ^ 2) *
          (Finset.Icc 1 N).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ (fun n : ℕ ↦ (n : ℝ)) <
          ((N + 1 : ℕ) : ℝ)}.Finite := by
  refine ⟨(EReal.tendsto_coe_atTop.comp tendsto_natCast_atTop_atTop).limsup_eq, ?_⟩
  refine (Finset.finite_toSet (Finset.range (k ^ 2))).subset fun N ⟨hN, hlt⟩ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hge
  have hsup : (N : ℝ) ≤
      (Finset.Icc 1 N).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ (fun n : ℕ ↦ (n : ℝ)) :=
    Finset.le_sup' (fun n : ℕ ↦ (n : ℝ)) (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)
  have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hgeR : (k : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hge
  have h1 : (1 : ℝ) ≤ (N : ℝ) / (k : ℝ) ^ 2 := (one_le_div hk2_pos).mpr hgeR
  have hle : ((N + 1 : ℕ) : ℝ) ≤
      (1 + 1 / (k : ℝ) ^ 2) *
        (Finset.Icc 1 N).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ (fun n : ℕ ↦ (n : ℝ)) := by
    calc ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      _ ≤ (N : ℝ) + (N : ℝ) / (k : ℝ) ^ 2 := by linarith
      _ = (1 + 1 / (k : ℝ) ^ 2) * (N : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsup (by positivity)
  exact hlt.not_ge hle

/-! ### 3. Theorem 1 & Lemma 15 (`main.tex:128–144, 363–392`): non-vanishing factor guard -/

private def negWitnessExp (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => 4 * D ^ 2 * (n + 2) ^ 2 * negWitnessExp D (n + 1) + 2

private lemma negWitnessExp_succ {D : ℕ} (n : ℕ) (hn : 1 ≤ n) :
    negWitnessExp D (n + 1) = 4 * D ^ 2 * (n + 1) ^ 2 * negWitnessExp D n + 2 := by
  cases n with
  | zero => omega
  | succ _ => rfl

private lemma negWitnessExp_pos {D : ℕ} (n : ℕ) : 1 ≤ negWitnessExp D n := by
  cases n with
  | zero => exact le_rfl
  | succ k =>
    cases k with
    | zero => exact le_rfl
    | succ m => rw [negWitnessExp_succ (m + 1) (Nat.succ_pos m)]; omega

private lemma negWitnessExp_strictMono {D : ℕ} (hD : 1 ≤ D) {n : ℕ} (hn : 1 ≤ n) :
    negWitnessExp D n < negWitnessExp D (n + 1) := by
  rw [negWitnessExp_succ n hn]
  have h1 : 1 ≤ negWitnessExp D n := negWitnessExp_pos n
  have h2 : 1 ≤ 4 * D ^ 2 * (n + 1) ^ 2 := by
    have : 1 ≤ D ^ 2 := Nat.one_le_pow 2 D hD
    nlinarith
  nlinarith

private lemma negWitnessExp_add_ge {D : ℕ} (hD : 1 ≤ D) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    negWitnessExp D (N + 1) + k ≤ negWitnessExp D (N + k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt := negWitnessExp_strictMono hD (by omega : 1 ≤ N + k + 1)
    rw [show N + (k + 1) + 1 = (N + k + 1) + 1 by omega]
    omega

private lemma negWitnessExp_ge_two_mul {D : ℕ} (hD : 1 ≤ D) {n : ℕ} (hn : 2 ≤ n) :
    2 * n ≤ negWitnessExp D n := by
  cases n with
  | zero => omega
  | succ k =>
    rw [negWitnessExp_succ k (by omega)]
    have h1 : 1 ≤ negWitnessExp D k := negWitnessExp_pos k
    have hD2 : 1 ≤ D ^ 2 := Nat.one_le_pow 2 D hD
    have h2 : 4 * (k + 1) ^ 2 ≤ 4 * D ^ 2 * (k + 1) ^ 2 * negWitnessExp D k := by
      calc 4 * (k + 1) ^ 2 = 4 * 1 * (k + 1) ^ 2 * 1 := by ring
        _ ≤ 4 * D ^ 2 * (k + 1) ^ 2 * negWitnessExp D k := by gcongr
    nlinarith

private lemma negWitnessExp_ge_mul_two_mul_pow {D : ℕ} (hD : 1 ≤ D) {n : ℕ} (hn : 2 ≤ n) :
    n * (2 * D) ^ n ≤ negWitnessExp D n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [negWitnessExp_succ 1 le_rfl]
    change 2 * (2 * D) ^ 2 ≤ 4 * D ^ 2 * 2 ^ 2 * 1 + 2
    nlinarith
  | succ m hm ih =>
    rw [negWitnessExp_succ m (by omega)]
    have h2D : 2 * D ≤ 4 * D ^ 2 := by nlinarith
    have hm1 : m + 1 ≤ (m + 1) ^ 2 := by nlinarith
    have hstep : (m + 1) * (2 * D) ^ (m + 1) ≤
        (4 * D ^ 2) * (m + 1) ^ 2 * (m * (2 * D) ^ m) := by
      calc (m + 1) * (2 * D) ^ (m + 1)
          = (2 * D) * (m + 1) * (1 * (2 * D) ^ m) := by rw [pow_succ]; ring
        _ ≤ (4 * D ^ 2) * (m + 1) ^ 2 * (m * (2 * D) ^ m) := by
            refine Nat.mul_le_mul (Nat.mul_le_mul h2D hm1)
              (Nat.mul_le_mul_right _ (by omega))
    exact hstep.trans ((Nat.mul_le_mul_left _ ih).trans (Nat.le_add_right _ 2))

private lemma four_pow_gt_sq_ce {n : ℕ} (hn : 1 ≤ n) : n ^ 2 < 4 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hm := ih (Nat.succ_pos m)
      have h1 : (m + 2) ^ 2 ≤ 4 * (m + 1) ^ 2 := by nlinarith
      calc (m + 2) ^ 2 ≤ 4 * (m + 1) ^ 2 := h1
        _ < 4 * 4 ^ (m + 1) := by omega
        _ = 4 ^ (m + 2) := by ring

private lemma prod_mul_tprod_nat_add_ce {f : ℕ → ℂ} (hf : Multipliable f) (N : ℕ)
    (hshift : Multipliable (fun k : ℕ ↦ f (N + k))) :
    (∏ k ∈ Finset.range N, f k) * (∏' k : ℕ, f (N + k)) = ∏' k : ℕ, f k := by
  have h1 : Tendsto (fun M : ℕ ↦ (∏ k ∈ Finset.range N, f k) * ∏ k ∈ Finset.range M, f (N + k))
      atTop (𝓝 ((∏ k ∈ Finset.range N, f k) * ∏' k : ℕ, f (N + k))) :=
    hshift.hasProd.tendsto_prod_nat.const_mul _
  have h2 : Tendsto (fun M : ℕ ↦ ∏ k ∈ Finset.range (N + M), f k) atTop (𝓝 (∏' k : ℕ, f k)) := by
    have hadd : Tendsto (fun M : ℕ ↦ N + M) atTop atTop := by
      simpa [Nat.add_comm] using tendsto_add_atTop_nat N
    exact hf.hasProd.tendsto_prod_nat.comp hadd
  have heq : (fun M : ℕ ↦ (∏ k ∈ Finset.range N, f k) * ∏ k ∈ Finset.range M, f (N + k)) =
      fun M : ℕ ↦ ∏ k ∈ Finset.range (N + M), f k := by
    funext M; rw [Finset.prod_range_add]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Counterexample showing that omitting the non-vanishing factor hypothesis `α_n ≠ -b_n` makes
both `x_N ≠ x` and the divergence conclusion of Lemma 15 (`lem:lower bound 1`,
`main.tex:363–392`) false for every `D ≥ 1`, even when `‖α_1‖ = 2 > 1` and `‖α_n‖` is strictly
increasing. Compare the repaired theorem `lemma_lower_bound_1`. -/
theorem not_lemma_lower_bound_1_without_ne_neg {D : ℕ} (hD : 1 ≤ D) :
    ∃ (b : ℕ → ℕ) (α : ℕ → ℂ),
      (∀ n : ℕ, 1 ≤ n → 1 ≤ b n) ∧
      (∀ n : ℕ, 1 ≤ n → IsIntegral ℤ (α n)) ∧
      (∀ n : ℕ, 1 ≤ n →
        TauCeti.house (α n) * (b n : ℝ) ≤
          ‖α n‖ * (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ (1 / 2 : ℝ))) ∧
      (∀ n : ℕ, 1 ≤ n → ‖α n‖ < ‖α (n + 1)‖) ∧
      (∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (1 + (1 : ℝ)) < ‖α n‖) ∧
      (∀ n : ℕ, 1 ≤ n → 1 < ‖α n‖) ∧
      (∀ n : ℕ, 1 ≤ n → 0 < ((α n / (b n : ℂ)).re + 1 / 2) * (-1 : ℝ)) ∧
      (∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))) = 0 ∧
      (∀ N : ℕ, 1 ≤ N → (∏ n ∈ Finset.Icc 1 N, (1 + (b n : ℂ) / α n)) = 0) ∧
      algDeg (IntermediateField.adjoin ℚ (α '' Set.Ici 1))
        (∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))) ≤ (D : ℕ∞) ∧
      ¬ Tendsto
        (fun N : ℕ ↦
          ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 ‖α N‖) ^ (1 / 2 : ℝ)) *
              ∏ n ∈ Finset.Icc 1 N, ‖α n‖) ^ (D * seqAbsDeg α N) *
            ∑' k : ℕ, ‖(b (N + k + 1) : ℂ) / α (N + k + 1)‖)
        atTop atTop := by
  let b : ℕ → ℕ := fun n ↦ if n = 1 then 2 else 1
  let α : ℕ → ℂ := fun n ↦ -(((2 ^ negWitnessExp D n : ℕ) : ℂ))
  have hnorm (n : ℕ) : ‖α n‖ = (2 : ℝ) ^ negWitnessExp D n := by simp [α]
  have hlog (n : ℕ) : Real.logb 2 ‖α n‖ = (negWitnessExp D n : ℝ) := by
    rw [hnorm, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hhouse_eq (n : ℕ) : TauCeti.house (α n) = (2 : ℝ) ^ negWitnessExp D n := by
    have hcast : α n = ((-(2 ^ negWitnessExp D n : ℤ) : ℤ) : ℂ) := by simp [α]
    rw [hcast, TauCeti.house_intCast]; simp
  have hb1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ b n := fun n _ ↦ by
    dsimp only [b]
    split_ifs
    · omega
    · omega
  have hα_int : ∀ n : ℕ, 1 ≤ n → IsIntegral ℤ (α n) := fun n _ ↦
    IsIntegral.neg (isIntegral_natCast _)
  have hhouse : ∀ n : ℕ, 1 ≤ n →
      TauCeti.house (α n) * (b n : ℝ) ≤
        ‖α n‖ * (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ (1 / 2 : ℝ)) := by
    intro n _
    rw [hhouse_eq, hlog, hnorm]
    by_cases hn1 : n = 1
    · subst hn1; simp [b, negWitnessExp]
    · simp only [b, ite_eq_right_iff.mpr (fun h ↦ absurd h hn1), Nat.cast_one, mul_one]
      exact le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow one_le_two (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hstrict : ∀ n : ℕ, 1 ≤ n → ‖α n‖ < ‖α (n + 1)‖ := fun n hn ↦ by
    rw [hnorm, hnorm]
    exact pow_lt_pow_right₀ one_lt_two (negWitnessExp_strictMono hD hn)
  have hgrow : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (1 + (1 : ℝ)) < ‖α n‖ := by
    intro n hn
    rw [hnorm, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rcases eq_or_lt_of_le hn with rfl | hgt
    · norm_num [negWitnessExp]
    · have hpow : (n : ℝ) ^ 2 < (4 : ℝ) ^ n := by exact_mod_cast four_pow_gt_sq_ce hn
      calc (n : ℝ) ^ 2 < (4 : ℝ) ^ n := hpow
        _ = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
        _ ≤ (2 : ℝ) ^ negWitnessExp D n :=
          pow_le_pow_right₀ one_le_two (negWitnessExp_ge_two_mul hD (by omega))
  have hgt1 : ∀ n : ℕ, 1 ≤ n → 1 < ‖α n‖ := fun n _ ↦ by
    rw [hnorm]
    exact one_lt_pow₀ one_lt_two (Nat.one_le_iff_ne_zero.mp (negWitnessExp_pos n))
  have hre : ∀ n : ℕ, 1 ≤ n → 0 < ((α n / (b n : ℂ)).re + 1 / 2) * (-1 : ℝ) := by
    intro n _
    have hre_div : (α n / (b n : ℂ)).re = -((2 : ℝ) ^ negWitnessExp D n) / (b n : ℝ) := by
      have hcast : α n = ((-(2 : ℝ) ^ negWitnessExp D n : ℝ) : ℂ) := by simp [α]
      rw [hcast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre_div]
    by_cases hn1 : n = 1
    · subst hn1; norm_num [b, negWitnessExp]
    · simp only [b, ite_eq_right_iff.mpr (fun h ↦ absurd h hn1), Nat.cast_one, div_one]
      have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ negWitnessExp D n := by
        simpa [pow_one] using pow_le_pow_right₀ one_le_two (negWitnessExp_pos n)
      linarith
  have hfac1 : 1 + (b 1 : ℂ) / α 1 = 0 := by norm_num [b, α, negWitnessExp]
  have ⟨hsum0, hmult0⟩ := summable_norm_div_of_thm1_hyp zero_lt_one (by norm_num) hα_int hhouse
    ⟨1, le_rfl, hgrow⟩
  have htprod0 : (∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))) = 0 := by
    have hshift : Multipliable (fun k : ℕ ↦ 1 + (b (1 + k + 1) : ℂ) / α (1 + k + 1)) := by
      refine Complex.multipliable_one_add_of_summable (Summable.of_norm ?_)
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        (summable_nat_add_iff 1).mpr hsum0
    have h := prod_mul_tprod_nat_add_ce hmult0 1 hshift
    rw [Finset.prod_range_one, hfac1, zero_mul] at h
    exact h.symm
  have hpart0 : ∀ N : ℕ, 1 ≤ N → (∏ n ∈ Finset.Icc 1 N, (1 + (b n : ℂ) / α n)) = 0 :=
    fun N hN ↦ Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩) hfac1
  have hdeg : algDeg (IntermediateField.adjoin ℚ (α '' Set.Ici 1))
      (∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))) ≤ (D : ℕ∞) := by
    rw [htprod0, algDeg_mem (IntermediateField.zero_mem _)]
    exact Nat.one_le_cast.mpr hD
  have hseqAbsDeg (N : ℕ) : seqAbsDeg α N = 1 := by
    have hα_alg : ∀ i, 1 ≤ i → IsAlgebraic ℚ (α i) := fun i hi ↦
      ((hα_int i hi).tower_top (A := ℚ)).isAlgebraic
    rw [← finrank_seqTower_eq_seqAbsDeg hα_alg N]
    have hbot : seqTower α N = ⊥ := by
      rw [seqTower_def, eq_bot_iff, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, _, rfl⟩
      exact (⊥ : IntermediateField ℚ ℂ).neg_mem ((⊥ : IntermediateField ℚ ℂ).natCast_mem _)
    rw [hbot, IntermediateField.finrank_bot]
  refine ⟨b, α, hb1, hα_int, hhouse, hstrict, hgrow, hgt1, hre, htprod0, hpart0, hdeg, ?_⟩
  intro htend
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (Filter.eventually_gt_atTop (1 : ℝ)))
  set N : ℕ := max M 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have hgt := hM N (le_max_left _ _)
  have htail_le : (∑' k : ℕ, ‖(b (N + k + 1) : ℂ) / α (N + k + 1)‖) ≤
      2 * (2 : ℝ) ^ (-(negWitnessExp D (N + 1) : ℝ)) := by
    have hgeom :
        Summable (fun k : ℕ ↦ (2 : ℝ) ^ (-(negWitnessExp D (N + 1) : ℝ)) * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsum_tail : Summable (fun k : ℕ ↦ ‖(b (N + k + 1) : ℂ) / α (N + k + 1)‖) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        (summable_nat_add_iff N).mpr hsum0
    calc (∑' k : ℕ, ‖(b (N + k + 1) : ℂ) / α (N + k + 1)‖)
        ≤ ∑' k : ℕ, (2 : ℝ) ^ (-(negWitnessExp D (N + 1) : ℝ)) * (1 / 2 : ℝ) ^ k := by
          refine hsum_tail.tsum_le_tsum (fun k ↦ ?_) hgeom
          have hne1 : N + k + 1 ≠ 1 := by omega
          rw [norm_div, hnorm]
          simp only [b, ite_eq_right_iff.mpr (fun h ↦ absurd h hne1), Nat.cast_one, norm_one]
          calc 1 / (2 : ℝ) ^ negWitnessExp D (N + k + 1)
              ≤ 1 / (2 : ℝ) ^ (negWitnessExp D (N + 1) + k) :=
                one_div_le_one_div_of_le (by positivity)
                  (pow_le_pow_right₀ one_le_two (negWitnessExp_add_ge hD hN1 k))
            _ = (2 : ℝ) ^ (-(negWitnessExp D (N + 1) : ℝ)) * (1 / 2 : ℝ) ^ k := by
                rw [pow_add, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div_pow]
                ring
      _ = (2 : ℝ) ^ (-(negWitnessExp D (N + 1) : ℝ)) * (1 - 1 / 2)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = 2 * (2 : ℝ) ^ (-(negWitnessExp D (N + 1) : ℝ)) := by ring
  have hnum_le :
      ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 ‖α N‖) ^ (1 / 2 : ℝ)) *
          ∏ n ∈ Finset.Icc 1 N, ‖α n‖) ^ (D * seqAbsDeg α N) ≤
      (2 : ℝ) ^ ((D * (N ^ 2 + N) * negWitnessExp D N : ℕ) : ℝ) := by
    rw [hseqAbsDeg, mul_one, hlog]
    have hsqrt_le : (negWitnessExp D N : ℝ) ^ (1 / 2 : ℝ) ≤ (negWitnessExp D N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (negWitnessExp D N : ℝ) := by exact_mod_cast negWitnessExp_pos N
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hprod_le :
        ∏ n ∈ Finset.Icc 1 N, ‖α n‖ ≤ (2 : ℝ) ^ ((N * negWitnessExp D N : ℕ) : ℝ) := by
      calc ∏ n ∈ Finset.Icc 1 N, ‖α n‖
          ≤ ∏ _n ∈ Finset.Icc 1 N, (2 : ℝ) ^ negWitnessExp D N := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun n hn ↦ ?_
            rw [hnorm]
            refine pow_le_pow_right₀ one_le_two ?_
            exact Nat.cast_le.mp (mono_from_step_u (f := fun m ↦ (negWitnessExp D m : ℝ))
              (fun m hm ↦ by exact_mod_cast (negWitnessExp_strictMono hD hm).le)
              (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)
        _ = ((2 : ℝ) ^ negWitnessExp D N) ^ N := by simp [Nat.card_Icc]
        _ = (2 : ℝ) ^ ((N * negWitnessExp D N : ℕ) : ℝ) := by
            rw [← pow_mul, mul_comm, Real.rpow_natCast]
    have hbase_le : (2 : ℝ) ^ ((N : ℝ) ^ 2 * (negWitnessExp D N : ℝ) ^ (1 / 2 : ℝ)) *
        ∏ n ∈ Finset.Icc 1 N, ‖α n‖ ≤
        (2 : ℝ) ^ (((N ^ 2 + N) * negWitnessExp D N : ℕ) : ℝ) := by
      calc _ ≤ (2 : ℝ) ^ ((N : ℝ) ^ 2 * (negWitnessExp D N : ℝ)) *
              (2 : ℝ) ^ ((N * negWitnessExp D N : ℕ) : ℝ) := by
            refine mul_le_mul ?_ hprod_le
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le one_le_two
              (mul_le_mul_of_nonneg_left hsqrt_le (by positivity))
        _ = (2 : ℝ) ^ (((N ^ 2 + N) * negWitnessExp D N : ℕ) : ℝ) := by
            rw [← Real.rpow_add zero_lt_two]
            congr 1
            push_cast
            ring
    calc _ ≤ ((2 : ℝ) ^ (((N ^ 2 + N) * negWitnessExp D N : ℕ) : ℝ)) ^ D :=
          pow_le_pow_left₀ (mul_nonneg (by positivity)
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) hbase_le D
      _ = (2 : ℝ) ^ ((D * (N ^ 2 + N) * negWitnessExp D N : ℕ) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
          congr 1
          push_cast
          ring
  have hexp_diff : ((D * (N ^ 2 + N) * negWitnessExp D N : ℕ) : ℝ) -
      (negWitnessExp D (N + 1) : ℝ) ≤ -2 := by
    rw [negWitnessExp_succ N hN1]
    have hnat : D * (N ^ 2 + N) * negWitnessExp D N ≤
        4 * D ^ 2 * (N + 1) ^ 2 * negWitnessExp D N := by
      have hle : N ^ 2 + N ≤ 4 * (N + 1) ^ 2 := by nlinarith
      have hDD2 : D ≤ D ^ 2 := by nlinarith
      calc D * (N ^ 2 + N) * negWitnessExp D N
          ≤ D ^ 2 * (4 * (N + 1) ^ 2) * negWitnessExp D N := by gcongr
        _ = 4 * D ^ 2 * (N + 1) ^ 2 * negWitnessExp D N := by ring
    have hreal : ((D * (N ^ 2 + N) * negWitnessExp D N : ℕ) : ℝ) ≤
        ((4 * D ^ 2 * (N + 1) ^ 2 * negWitnessExp D N : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hreal ⊢
    linarith
  have hle_half :
      ((2 : ℝ) ^ ((N : ℝ) ^ 2 * (Real.logb 2 ‖α N‖) ^ (1 / 2 : ℝ)) *
          ∏ n ∈ Finset.Icc 1 N, ‖α n‖) ^ (D * seqAbsDeg α N) *
        ∑' k : ℕ, ‖(b (N + k + 1) : ℂ) / α (N + k + 1)‖ ≤ 1 / 2 := by
    calc _ ≤ (2 : ℝ) ^ ((D * (N ^ 2 + N) * negWitnessExp D N : ℕ) : ℝ) *
            (2 * (2 : ℝ) ^ (-(negWitnessExp D (N + 1) : ℝ))) :=
          mul_le_mul hnum_le htail_le (tsum_nonneg fun _ ↦ norm_nonneg _) (by positivity)
      _ = 2 * (2 : ℝ) ^ (((D * (N ^ 2 + N) * negWitnessExp D N : ℕ) : ℝ) -
            (negWitnessExp D (N + 1) : ℝ)) := by
          rw [mul_left_comm, ← Real.rpow_add zero_lt_two, ← sub_eq_add_neg]
      _ ≤ 2 * (2 : ℝ) ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le one_le_two hexp_diff) zero_le_two
      _ = 1 / 2 := by norm_num
  linarith

/-- Counterexample to Theorem 1 (`thm:main1`, `main.tex:128–144`) when the non-vanishing
factor hypothesis `α_n ≠ -b_n` is omitted: for every `D ≥ 1`, the sequence `α_n = -2^{E_n}` with
`b_1 = 2` and `b_n = 1` (`n ≥ 2`) satisfies all printed hypotheses of Theorem 1 including root
divergence, yet `∏_{n=1}^∞ (1 + b_n / α_n) = 0` has degree `1 ≤ D` over `ℚ(α_1, α_2, …)`. -/
theorem not_thm_main1_without_ne_neg {D : ℕ} (hD : 1 ≤ D) :
    ∃ (b : ℕ → ℕ) (α : ℕ → ℂ),
      (∀ n : ℕ, 1 ≤ n → 1 ≤ b n) ∧
      (∀ n : ℕ, 1 ≤ n → IsIntegral ℤ (α n)) ∧
      (∀ n : ℕ, 1 ≤ n → α n ≠ 0) ∧
      (∀ n : ℕ, 1 ≤ n →
        TauCeti.house (α n) * (b n : ℝ) ≤
          ‖α n‖ * (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ (1 / 2 : ℝ))) ∧
      (∀ n : ℕ, 1 ≤ n → ‖α n‖ < ‖α (n + 1)‖) ∧
      (∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (1 + (1 : ℝ)) < ‖α n‖) ∧
      (∀ n : ℕ, 1 ≤ n → 0 < ((α n / (b n : ℂ)).re + 1 / 2) * (-1 : ℝ)) ∧
      (¬ ∃ L : ℝ, Tendsto
        (fun n : ℕ ↦ ‖α n‖ ^ (1 / ((D ^ n *
          ∏ i ∈ Finset.Icc 1 (n - 1), (seqAbsDeg α i + seqRelDeg α i) : ℕ) : ℝ)))
        atTop (𝓝 L)) ∧
      algDeg (IntermediateField.adjoin ℚ (α '' Set.Ici 1))
        (∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))) ≤ (D : ℕ∞) := by
  let b : ℕ → ℕ := fun n ↦ if n = 1 then 2 else 1
  let α : ℕ → ℂ := fun n ↦ -(((2 ^ negWitnessExp D n : ℕ) : ℂ))
  have hnorm (n : ℕ) : ‖α n‖ = (2 : ℝ) ^ negWitnessExp D n := by simp [α]
  have hlog (n : ℕ) : Real.logb 2 ‖α n‖ = (negWitnessExp D n : ℝ) := by
    rw [hnorm, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hhouse_eq (n : ℕ) : TauCeti.house (α n) = (2 : ℝ) ^ negWitnessExp D n := by
    have hcast : α n = ((-(2 ^ negWitnessExp D n : ℤ) : ℤ) : ℂ) := by simp [α]
    rw [hcast, TauCeti.house_intCast]; simp
  have hb1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ b n := fun n _ ↦ by
    dsimp only [b]
    split_ifs
    · omega
    · omega
  have hα_int : ∀ n : ℕ, 1 ≤ n → IsIntegral ℤ (α n) := fun n _ ↦
    IsIntegral.neg (isIntegral_natCast _)
  have hα_ne : ∀ n : ℕ, 1 ≤ n → α n ≠ 0 := fun n _ ↦ by
    rw [← norm_ne_zero_iff, hnorm]
    positivity
  have hhouse : ∀ n : ℕ, 1 ≤ n →
      TauCeti.house (α n) * (b n : ℝ) ≤
        ‖α n‖ * (2 : ℝ) ^ ((Real.logb 2 ‖α n‖) ^ (1 / 2 : ℝ)) := by
    intro n _
    rw [hhouse_eq, hlog, hnorm]
    by_cases hn1 : n = 1
    · subst hn1; simp [b, negWitnessExp]
    · simp only [b, ite_eq_right_iff.mpr (fun h ↦ absurd h hn1), Nat.cast_one, mul_one]
      exact le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow one_le_two (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hstrict : ∀ n : ℕ, 1 ≤ n → ‖α n‖ < ‖α (n + 1)‖ := fun n hn ↦ by
    rw [hnorm, hnorm]
    exact pow_lt_pow_right₀ one_lt_two (negWitnessExp_strictMono hD hn)
  have hgrow : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (1 + (1 : ℝ)) < ‖α n‖ := by
    intro n hn
    rw [hnorm, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rcases eq_or_lt_of_le hn with rfl | hgt
    · norm_num [negWitnessExp]
    · have hpow : (n : ℝ) ^ 2 < (4 : ℝ) ^ n := by exact_mod_cast four_pow_gt_sq_ce hn
      calc (n : ℝ) ^ 2 < (4 : ℝ) ^ n := hpow
        _ = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
        _ ≤ (2 : ℝ) ^ negWitnessExp D n :=
          pow_le_pow_right₀ one_le_two (negWitnessExp_ge_two_mul hD (by omega))
  have hre : ∀ n : ℕ, 1 ≤ n → 0 < ((α n / (b n : ℂ)).re + 1 / 2) * (-1 : ℝ) := by
    intro n _
    have hre_div : (α n / (b n : ℂ)).re = -((2 : ℝ) ^ negWitnessExp D n) / (b n : ℝ) := by
      have hcast : α n = ((-(2 : ℝ) ^ negWitnessExp D n : ℝ) : ℂ) := by simp [α]
      rw [hcast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre_div]
    by_cases hn1 : n = 1
    · subst hn1; norm_num [b, negWitnessExp]
    · simp only [b, ite_eq_right_iff.mpr (fun h ↦ absurd h hn1), Nat.cast_one, div_one]
      have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ negWitnessExp D n := by
        simpa [pow_one] using pow_le_pow_right₀ one_le_two (negWitnessExp_pos n)
      linarith
  have hfac1 : 1 + (b 1 : ℂ) / α 1 = 0 := by norm_num [b, α, negWitnessExp]
  have ⟨hsum0, hmult0⟩ := summable_norm_div_of_thm1_hyp zero_lt_one (by norm_num) hα_int hhouse
    ⟨1, le_rfl, hgrow⟩
  have htprod0 : (∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))) = 0 := by
    have hshift : Multipliable (fun k : ℕ ↦ 1 + (b (1 + k + 1) : ℂ) / α (1 + k + 1)) := by
      refine Complex.multipliable_one_add_of_summable (Summable.of_norm ?_)
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        (summable_nat_add_iff 1).mpr hsum0
    have h := prod_mul_tprod_nat_add_ce hmult0 1 hshift
    rw [Finset.prod_range_one, hfac1, zero_mul] at h
    exact h.symm
  have hdeg : algDeg (IntermediateField.adjoin ℚ (α '' Set.Ici 1))
      (∏' k : ℕ, (1 + (b (k + 1) : ℂ) / α (k + 1))) ≤ (D : ℕ∞) := by
    rw [htprod0, algDeg_mem (IntermediateField.zero_mem _)]
    exact Nat.one_le_cast.mpr hD
  have hrel1 (i : ℕ) : seqRelDeg α i = 1 := by
    rw [seqRelDeg_def]
    have hmem : α i ∈ seqTower α (i - 1) :=
      (seqTower α (i - 1)).neg_mem ((seqTower α (i - 1)).natCast_mem _)
    rw [algDeg_mem hmem]
    rfl
  have habs1 (i : ℕ) : seqAbsDeg α i = 1 := by
    rw [seqAbsDeg_def]
    exact Finset.prod_eq_one fun j _ ↦ hrel1 j
  have hdiv : ¬ ∃ L : ℝ, Tendsto
      (fun n : ℕ ↦ ‖α n‖ ^ (1 / ((D ^ n *
        ∏ i ∈ Finset.Icc 1 (n - 1), (seqAbsDeg α i + seqRelDeg α i) : ℕ) : ℝ)))
      atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hatTop : Tendsto
        (fun n : ℕ ↦ ‖α n‖ ^ (1 / ((D ^ n *
          ∏ i ∈ Finset.Icc 1 (n - 1), (seqAbsDeg α i + seqRelDeg α i) : ℕ) : ℝ)))
        atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      refine eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
      set E_n : ℕ := D ^ n * ∏ i ∈ Finset.Icc 1 (n - 1), (seqAbsDeg α i + seqRelDeg α i)
      have hEn_pos : 0 < E_n := by
        dsimp only [E_n]
        exact Nat.mul_pos (Nat.pow_pos hD) (Finset.prod_pos fun i _ ↦ by rw [habs1, hrel1]; omega)
      have hEn_le : E_n ≤ (2 * D) ^ n := by
        dsimp only [E_n]
        have hprod : (∏ i ∈ Finset.Icc 1 (n - 1), (seqAbsDeg α i + seqRelDeg α i)) =
            2 ^ (n - 1) := by
          simp [habs1, hrel1, Nat.card_Icc, show n - 1 + 1 - 1 = n - 1 by omega]
        rw [hprod, mul_pow, mul_comm (2 ^ n)]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right zero_lt_two (Nat.sub_le n 1))
      have hexp_ge : (n : ℝ) ≤ (negWitnessExp D n : ℝ) / (E_n : ℝ) := by
        have hEnR : (0 : ℝ) < (E_n : ℝ) := by exact_mod_cast hEn_pos
        rw [le_div_iff₀ hEnR]
        have hnat : n * E_n ≤ negWitnessExp D n :=
          (Nat.mul_le_mul_left n hEn_le).trans (negWitnessExp_ge_mul_two_mul_pow hD hn)
        exact_mod_cast hnat
      dsimp only
      rw [hnorm, ← Real.rpow_natCast 2 (negWitnessExp D n), ← Real.rpow_mul zero_le_two,
        mul_one_div, ← Real.rpow_natCast 2 n]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hexp_ge
    exact not_tendsto_nhds_of_tendsto_atTop hatTop L hL
  exact ⟨b, α, hb1, hα_int, hα_ne, hhouse, hstrict, hgrow, hre, hdiv, hdeg⟩

/-! ### 4. Lemma 17 Item IV (`lem:Re>`, `main.tex:871, 977–984`): Gaussian-integer array -/

private lemma isIntegral_gaussian_ce (x y : ℤ) : IsIntegral ℤ ((x : ℂ) + (y : ℂ) * Complex.I) := by
  have hI : IsIntegral ℤ Complex.I :=
    ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), by simp [Complex.I_sq]⟩
  exact (isIntegral_intCast (R := ℤ) (B := ℂ) x).add
    ((isIntegral_intCast (R := ℤ) (B := ℂ) y).mul hI)

/-- Finite 5-element Gaussian-integer counterexample to the intermediate step `Re(ξ_{N,m}) < -1/2`
in the proof of Lemma 17 Item IV (`main.tex:871, 977–984`) under `X < 1` and `R ∈ [1, 1/X)`. Taking
`X = 4/5`, `R = 1`, and `a 1 = a 2 = a 3 = -3 - 3i`, `a 4 = -10 - 10i`, `a 5 = -100 - 100i` (with
`b = 1`), every entry satisfies `Re(a_k) ≤ -1 / (2 (1 - X R)) = -5/2` and `|Im(a_k)| ≤ R |Re(a_k)|`,
with `∑_{k=1}^4 ‖1 / a_k‖ < X = 4/5`, yet `Re(a_5 * (1 + ∑_{k=1}^4 1 / a_k)) = 10 > 0`. -/
theorem not_xi_re_lt_neg_half_of_mul_lt_one :
    ∃ (X R : ℝ) (a : ℕ → ℂ),
      0 ≤ X ∧ X < 1 ∧ 1 ≤ R ∧ R < 1 / X ∧
      (∀ k ∈ Finset.Icc 1 5, IsIntegral ℤ (a k) ∧ a k ≠ 0 ∧
        (a k).re ≤ -(1 : ℝ) / (2 * (1 - X * R)) ∧ |(a k).im| ≤ R * |(a k).re|) ∧
      (∑ k ∈ Finset.Icc 1 4, ‖(1 : ℂ) / a k‖) < X ∧
      0 < (a 5 * (1 + ∑ k ∈ Finset.Icc 1 4, (1 : ℂ) / a k)).re := by
  let a : ℕ → ℂ := fun k ↦
    if k ≤ 3 then ((-3 : ℤ) : ℂ) + ((-3 : ℤ) : ℂ) * Complex.I
    else if k = 4 then ((-10 : ℤ) : ℂ) + ((-10 : ℤ) : ℂ) * Complex.I
    else ((-100 : ℤ) : ℂ) + ((-100 : ℤ) : ℂ) * Complex.I
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  refine ⟨4 / 5, 1, a, by norm_num, by norm_num, le_rfl, by norm_num, ?_, ?_, ?_⟩
  · intro k hk
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
      rw [Finset.mem_Icc] at hk; omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨by dsimp [a]; exact isIntegral_gaussian_ce _ _, ?_, ?_, ?_⟩
      · intro h0; have hre := congrArg Complex.re h0; simp [a] at hre
      · simp [a]; norm_num
      · simp [a]
  · have hsum : ∑ k ∈ Finset.Icc 1 4, ‖(1 : ℂ) / a k‖ =
        3 * (1 / Real.sqrt 18) + 1 / Real.sqrt 200 := by
      rw [hIcc]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        OfNat.one_ne_ofNat, not_false_eq_true, or_self,
        show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 4 by decide]
      have hn3 : ‖((-3 : ℤ) : ℂ) + ((-3 : ℤ) : ℂ) * Complex.I‖ = Real.sqrt 18 := by
        rw [Complex.norm_def, Complex.normSq_apply]; norm_num
      have hn10 : ‖((-10 : ℤ) : ℂ) + ((-10 : ℤ) : ℂ) * Complex.I‖ = Real.sqrt 200 := by
        rw [Complex.norm_def, Complex.normSq_apply]; norm_num
      simp only [a, show (1 : ℕ) ≤ 3 by decide, show (2 : ℕ) ≤ 3 by decide,
        show (3 : ℕ) ≤ 3 by decide, show ¬(4 : ℕ) ≤ 3 by decide, ↓reduceIte, norm_div, norm_one,
        hn3, hn10]
      ring
    rw [hsum]
    have h18 : Real.sqrt 18 = 3 * Real.sqrt 2 := by
      rw [show (18 : ℝ) = 3 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have h200 : Real.sqrt 200 = 10 * Real.sqrt 2 := by
      rw [show (200 : ℝ) = 10 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h18, h200]
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hval : 3 * (1 / (3 * Real.sqrt 2)) + 1 / (10 * Real.sqrt 2) =
        11 / (10 * Real.sqrt 2) := by
      field_simp [hsq2.ne']; ring
    rw [hval, div_lt_iff₀ (by positivity)]
    have hlt_sq : (11 : ℝ) ^ 2 < (4 / 5 * (10 * Real.sqrt 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  · rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, not_false_eq_true, or_self,
      show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 4 by decide]
    simp only [a, show (1 : ℕ) ≤ 3 by decide, show (2 : ℕ) ≤ 3 by decide,
      show (3 : ℕ) ≤ 3 by decide, show ¬(4 : ℕ) ≤ 3 by decide, show ¬(5 : ℕ) ≤ 3 by decide,
      show (5 : ℕ) ≠ 4 by decide, ↓reduceIte]
    have hinv3 : (1 : ℂ) / (((-3 : ℤ) : ℂ) + ((-3 : ℤ) : ℂ) * Complex.I) =
        (-1 + Complex.I) / 6 := by
      rw [div_eq_div_iff (by intro h0; have := congrArg Complex.re h0; simp at this) (by norm_num)]
      apply Complex.ext
      · simp; norm_num
      · simp
    have hinv10 : (1 : ℂ) / (((-10 : ℤ) : ℂ) + ((-10 : ℤ) : ℂ) * Complex.I) =
        (-1 + Complex.I) / 20 := by
      rw [div_eq_div_iff (by intro h0; have := congrArg Complex.re h0; simp at this) (by norm_num)]
      apply Complex.ext
      · simp; norm_num
      · simp
    rw [hinv3, hinv10]
    norm_num [Complex.mul_re, Complex.add_re, Complex.add_im]

private def mkItemIVScale (E : ℕ → ℕ) (n m : ℕ) : ℕ :=
  if m = 1 ∧ n ≤ 3 then 3
  else if m = 1 ∧ n = 4 then 10
  else 2 ^ (E (n + m))

private def itemIVScale (n m : ℕ) : ℕ :=
  mkItemIVScale (fun k ↦ 8 ^ k) n m

private lemma three_le_mkItemIVScale {E : ℕ → ℕ} (hE_ge : ∀ k : ℕ, 8 ^ k ≤ E k)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    3 ≤ mkItemIVScale E n m := by
  dsimp only [mkItemIVScale]
  split_ifs
  · exact le_rfl
  · omega
  · have h2 : 2 ≤ E (n + m) := by
      have : 8 ^ 1 ≤ 8 ^ (n + m) := Nat.pow_le_pow_right (by omega) (by omega)
      exact (by omega : 2 ≤ 8 ^ 1).trans (this.trans (hE_ge (n + m)))
    exact (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right zero_lt_two h2)

private lemma three_le_itemIVScale {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    3 ≤ itemIVScale n m :=
  three_le_mkItemIVScale (fun _ ↦ le_rfl) hn hm

private lemma eight_pow_ge_add_sixteen (k : ℕ) : k + 16 ≤ 8 ^ (k + 2) := by
  induction k with
  | zero => decide
  | succ j ih =>
    have hpos : 1 ≤ 8 ^ (j + 2) := Nat.one_le_pow _ _ (by omega)
    calc j + 1 + 16 ≤ 8 * (j + 16) := by omega
      _ ≤ 8 * 8 ^ (j + 2) := Nat.mul_le_mul_left 8 ih
      _ = 8 ^ (j + 3) := by ring

private lemma norm_one_add_I_eq_sqrt_two : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  norm_num

private lemma mul_nat_le_rpow_loglog_of_eight_pow {c n : ℕ} {y : ℝ} (hc1 : 1 ≤ c)
    (hn : 720 * 6 ^ 4 * c + 5 ≤ n)
    (hy_ge : ((2 ^ (8 ^ (n + 1)) : ℕ) : ℝ) ≤ y) (hy_le : y ≤ (2 : ℝ) ^ (8 ^ (n + 1) + 1)) :
    ((c * n : ℕ) : ℝ) ≤ y ^ (1 / (Real.log (Real.log y)) ^ (3 + (1 : ℝ))) := by
  have hn5 : 5 ≤ n := by omega
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_ge
  rw [show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast]
  set u : ℝ := Real.log y
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h8_le_exp3 : (8 : ℝ) ≤ Real.exp 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ zero_le_two h2_le_exp1 3
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp1_le_8 : Real.exp 1 ≤ 8 := by
    have h1 : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
    have hpow : (2 / 3 : ℝ) ^ 3 ≤ (Real.exp 1)⁻¹ := by
      calc (2 / 3 : ℝ) ^ 3 ≤ (Real.exp (-(1 / 3 : ℝ))) ^ 3 :=
            pow_le_pow_left₀ (by norm_num) h1 3
        _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; norm_num
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have hinv := inv_anti₀ (by norm_num) hpow
    rw [inv_inv] at hinv
    linarith [show ((2 / 3 : ℝ) ^ 3)⁻¹ < 8 by norm_num]
  have hu_ge : (1 / 2 : ℝ) * (8 : ℝ) ^ (n + 1) ≤ u := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hinv := inv_anti₀ (by norm_num) h1
        rw [Real.exp_neg, inv_inv] at hinv; linarith
      have hl := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at hl
    have hlu : ((8 ^ (n + 1) : ℕ) : ℝ) * Real.log 2 ≤ u := by
      have h := Real.log_le_log (by positivity) hy_ge
      simpa [u, Real.log_pow] using h
    push_cast at hlu
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 8) (n + 1)]
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
  have hu_le : u ≤ Real.exp (6 * (n : ℝ)) := by
    have hlu : u ≤ ((8 ^ (n + 1) + 1 : ℕ) : ℝ) * Real.log 2 := by
      have h := Real.log_le_log hy_pos hy_le
      simpa [u, Real.log_pow] using h
    have hlog2_lt1 : Real.log 2 ≤ 1 :=
      (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
    have h1 : u ≤ (8 : ℝ) ^ (n + 2) := by
      push_cast at hlu
      have h8pos : (1 : ℝ) ≤ (8 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
      have hpow_succ : (8 : ℝ) ^ (n + 2) = 8 * (8 : ℝ) ^ (n + 1) := by rw [pow_succ']
      nlinarith
    have h2 : (8 : ℝ) ^ (n + 2) ≤ Real.exp (3 * ((n : ℝ) + 2)) := by
      calc (8 : ℝ) ^ (n + 2) ≤ (Real.exp 3) ^ (n + 2) :=
            pow_le_pow_left₀ (by norm_num) h8_le_exp3 (n + 2)
        _ = Real.exp (3 * ((n : ℝ) + 2)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hnR5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
    exact h1.trans (h2.trans (Real.exp_le_exp.mpr (by linarith)))
  have hlogu_pos : 0 < Real.log u := by
    have h4 : (4 : ℝ) ≤ u := by
      have : (8 : ℝ) ≤ (8 : ℝ) ^ (n + 1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) (by omega : 1 ≤ n + 1)
      linarith
    exact lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 4))
      (Real.log_le_log (by norm_num) h4)
  have hlogu_le : Real.log u ≤ 6 * (n : ℝ) := by
    have h := Real.log_le_log hu_pos hu_le
    rwa [Real.log_exp] at h
  have hcn_le_div : ((c * n : ℕ) : ℝ) ≤ u / (Real.log u) ^ 4 := by
    rw [le_div_iff₀ (pow_pos hlogu_pos 4)]
    have hn6_le_u : (n : ℝ) ^ 6 / 720 ≤ u := by
      have hfact := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) 6
      have h6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [h6] at hfact
      have hexp_le : Real.exp (n : ℝ) ≤ (8 : ℝ) ^ n := by
        calc Real.exp (n : ℝ) = (Real.exp 1) ^ n := by rw [← Real.exp_nat_mul, mul_one]
          _ ≤ (8 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos 1).le hexp1_le_8 n
      have h8_step : (8 : ℝ) ^ n ≤ (1 / 2 : ℝ) * (8 : ℝ) ^ (n + 1) := by
        rw [pow_succ']
        linarith [pow_pos (by norm_num : (0 : ℝ) < 8) n]
      exact hfact.trans (hexp_le.trans (h8_step.trans hu_ge))
    have hpow4 : (Real.log u) ^ 4 ≤ (6 * (n : ℝ)) ^ 4 :=
      pow_le_pow_left₀ hlogu_pos.le hlogu_le 4
    have hn_big : (720 * 6 ^ 4 * (c : ℝ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : 720 * 6 ^ 4 * c ≤ n)
    have hn5_nn : (0 : ℝ) ≤ (n : ℝ) ^ 5 := by positivity
    have hdeg5 : (c : ℝ) * 6 ^ 4 * (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 6 / 720 := by
      have hmul := mul_le_mul_of_nonneg_right hn_big hn5_nn
      linarith [show (n : ℝ) * (n : ℝ) ^ 5 = (n : ℝ) ^ 6 by ring]
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    push_cast
    calc ((c : ℝ) * (n : ℝ)) * (Real.log u) ^ 4
        ≤ ((c : ℝ) * (n : ℝ)) * (6 * (n : ℝ)) ^ 4 :=
          mul_le_mul_of_nonneg_left hpow4 (mul_nonneg hc_nn (Nat.cast_nonneg n))
      _ = (c : ℝ) * 6 ^ 4 * (n : ℝ) ^ 5 := by ring
      _ ≤ (n : ℝ) ^ 6 / 720 := hdeg5
      _ ≤ u := hn6_le_u
  have hexp_le : u / (Real.log u) ^ 4 ≤ Real.exp (u / (Real.log u) ^ 4) := by
    linarith [Real.add_one_le_exp (u / (Real.log u) ^ 4)]
  rw [Real.rpow_def_of_pos hy_pos, mul_one_div]
  exact hcn_le_div.trans hexp_le

private lemma itemIV_xi_common {E : ℕ → ℕ}
    (hE_mono : ∀ a b : ℕ, a ≤ b → E a ≤ E b) (hE_ge : ∀ k : ℕ, 8 ^ k ≤ E k) :
    let b : ℕ → ℕ → ℕ := fun _ _ ↦ 1
    let α : ℕ → ℕ → ℂ := fun n m ↦ -((mkItemIVScale E n m : ℂ) * (1 + Complex.I))
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m)) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0) ∧
      (∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + (1 : ℝ)) < ‖α n 1‖) ∧
      (∀ m : ℕ, 1 ≤ m → (∑' k : ℕ, ‖(b (k + 1) m : ℂ) / α (k + 1) m‖) < (4 / 5 : ℝ)) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
        (α n m / (b n m : ℂ)).re ≤ -(1 : ℝ) / (2 * (1 - (4 / 5 : ℝ) * 1)) ∧
          |(α n m / (b n m : ℂ)).im| ≤ 1 * |(α n m / (b n m : ℂ)).re|) ∧
      (∀ N : ℕ, 4 ≤ N →
        0 < ((α (N + 1) 1 / (b (N + 1) 1 : ℂ)) *
          (1 + ∑ n ∈ Finset.Icc 1 N, (b n 1 : ℂ) / α n 1)).re) := by
  intro b α
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hα_re (n m : ℕ) : (α n m).re = -(mkItemIVScale E n m : ℝ) := by simp [α]
  have hα_im (n m : ℕ) : (α n m).im = -(mkItemIVScale E n m : ℝ) := by simp [α]
  have hα_norm (n m : ℕ) : ‖α n m‖ = (mkItemIVScale E n m : ℝ) * Real.sqrt 2 := by
    simp [α, norm_one_add_I_eq_sqrt_two]
  have hb1 : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m := fun _ _ _ _ ↦ le_rfl
  have hα_int : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m) := by
    intro n m _ _
    have heq : α n m = ((-(mkItemIVScale E n m : ℤ) : ℤ) : ℂ) +
        ((-(mkItemIVScale E n m : ℤ) : ℤ) : ℂ) * Complex.I := by
      dsimp only [α]; push_cast; ring
    rw [heq]
    exact isIntegral_gaussian_ce _ _
  have hα_ne : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0 := by
    intro n m hn hm h0
    have hre0 := congrArg Complex.re h0
    rw [hα_re, Complex.zero_re] at hre0
    have h3 : (3 : ℝ) ≤ (mkItemIVScale E n m : ℝ) := by
      exact_mod_cast three_le_mkItemIVScale hE_ge hn hm
    linarith
  have hmono : ∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖ := by
    intro n hn
    rw [hα_norm, hα_norm]
    refine mul_le_mul_of_nonneg_right ?_ hsq2.le
    exact_mod_cast (show mkItemIVScale E n 1 ≤ mkItemIVScale E (n + 1) 1 by
      by_cases h3 : n ≤ 2
      · have hcases : n = 1 ∨ n = 2 := by omega
        rcases hcases with rfl | rfl <;> simp [mkItemIVScale]
      · by_cases h4 : n = 3
        · subst h4; simp [mkItemIVScale]
        · by_cases h5 : n = 4
          · subst h5
            have hsc4 : mkItemIVScale E 4 1 = 10 := by simp [mkItemIVScale]
            have hsc5 : mkItemIVScale E 5 1 = 2 ^ (E 6) := by
              dsimp only [mkItemIVScale]
              rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
            have h10 : 10 ≤ 2 ^ 4 := by decide
            have h8_6 : 4 ≤ E 6 :=
              ((by omega : 4 ≤ 8).trans (Nat.le_self_pow (by omega : 6 ≠ 0) 8)).trans (hE_ge 6)
            rw [hsc4, hsc5]
            exact h10.trans (Nat.pow_le_pow_right zero_lt_two h8_6)
          · have hn5 : 5 ≤ n := by omega
            simp only [mkItemIVScale, true_and, show ¬(n ≤ 3) by omega,
              show ¬(n = 4) by omega, show ¬(n + 1 ≤ 3) by omega,
              show ¬(n + 1 = 4) by omega, ↓reduceIte]
            exact Nat.pow_le_pow_right zero_lt_two (hE_mono _ _ (by omega)))
  have hgrow : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + (1 : ℝ)) < ‖α n 1‖ := by
    refine ⟨5, by omega, fun n hn ↦ ?_⟩
    rw [hα_norm, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hsc : mkItemIVScale E n 1 = 2 ^ (E (n + 1)) := by
      simp [mkItemIVScale, show ¬(n ≤ 3) by omega, show ¬(n = 4) by omega]
    rw [hsc]
    have hpow : (n : ℝ) ^ 2 < (4 : ℝ) ^ n := by exact_mod_cast four_pow_gt_sq_ce (by omega)
    have hle : 2 * n ≤ E (n + 1) := by
      have h8 : 8 ^ n ≤ 8 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2n : 2 * n ≤ 4 ^ n := by nlinarith [four_pow_gt_sq_ce (n := n) (by omega)]
      have h4_8 : 4 ^ n ≤ 8 ^ n := Nat.pow_le_pow_left (by omega) n
      exact h2n.trans (h4_8.trans (h8.trans (hE_ge (n + 1))))
    calc (n : ℝ) ^ 2 < (4 : ℝ) ^ n := hpow
      _ = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
      _ ≤ ((2 ^ (E (n + 1)) : ℕ) : ℝ) := by
          push_cast; exact pow_le_pow_right₀ one_le_two hle
      _ ≤ ((2 ^ (E (n + 1)) : ℕ) : ℝ) * Real.sqrt 2 :=
          le_mul_of_one_le_right (by positivity) hsq2_gt1.le
  have htail_small (s m : ℕ) (hm1 : 1 ≤ m) (hs1 : 1 ≤ s) (hcond : 2 ≤ m ∨ 5 ≤ s) :
      Summable (fun j : ℕ ↦ ‖(b (s + j) m : ℂ) / α (s + j) m‖) ∧
        (∑' j : ℕ, ‖(b (s + j) m : ℂ) / α (s + j) m‖) ≤ 1 / 1000 := by
    have hgeom : Summable (fun j : ℕ ↦ (1 / 2 ^ 16 : ℝ) * (1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hterm (j : ℕ) : ‖(b (s + j) m : ℂ) / α (s + j) m‖ ≤
        (1 / 2 ^ 16 : ℝ) * (1 / 2 : ℝ) ^ j := by
      have hnot1 : ¬(m = 1 ∧ s + j ≤ 3) := by omega
      have hnot2 : ¬(m = 1 ∧ s + j = 4) := by omega
      have hsc : mkItemIVScale E (s + j) m = 2 ^ (E (s + j + m)) := by
        dsimp only [mkItemIVScale]
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot1),
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot2)]
      have hexp_ge : j + 16 ≤ E (s + j + m) := by
        have h1 := eight_pow_ge_add_sixteen (s + j + m - 2)
        rw [show s + j + m - 2 + 2 = s + j + m by omega] at h1
        exact (by omega : j + 16 ≤ s + j + m - 2 + 16).trans (h1.trans (hE_ge (s + j + m)))
      rw [norm_div, hα_norm, hsc]
      simp only [b, Nat.cast_one, norm_one]
      have hden_ge : (2 : ℝ) ^ (j + 16) ≤ ((2 ^ (E (s + j + m)) : ℕ) : ℝ) * Real.sqrt 2 := by
        calc (2 : ℝ) ^ (j + 16) ≤ ((2 ^ (E (s + j + m)) : ℕ) : ℝ) := by
              push_cast; exact pow_le_pow_right₀ one_le_two hexp_ge
          _ ≤ ((2 ^ (E (s + j + m)) : ℕ) : ℝ) * Real.sqrt 2 :=
              le_mul_of_one_le_right (by positivity) hsq2_gt1.le
      calc 1 / (((2 ^ (E (s + j + m)) : ℕ) : ℝ) * Real.sqrt 2)
          ≤ 1 / (2 : ℝ) ^ (j + 16) := one_div_le_one_div_of_le (by positivity) hden_ge
        _ = (1 / 2 ^ 16 : ℝ) * (1 / 2 : ℝ) ^ j := by rw [pow_add, one_div_pow]; ring
    have hsum : Summable (fun j : ℕ ↦ ‖(b (s + j) m : ℂ) / α (s + j) m‖) :=
      hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    refine ⟨hsum, ?_⟩
    calc (∑' j : ℕ, ‖(b (s + j) m : ℂ) / α (s + j) m‖)
        ≤ ∑' j : ℕ, (1 / 2 ^ 16 : ℝ) * (1 / 2 : ℝ) ^ j := hsum.tsum_le_tsum hterm hgeom
      _ = (1 / 2 ^ 16 : ℝ) * (1 - 1 / 2)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ ≤ 1 / 1000 := by norm_num
  have hrow_lt : ∀ m : ℕ, 1 ≤ m →
      (∑' k : ℕ, ‖(b (k + 1) m : ℂ) / α (k + 1) m‖) < 4 / 5 := by
    intro m hm1
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · obtain ⟨htail_sum, htail_le⟩ := htail_small 5 1 le_rfl (by omega) (Or.inr le_rfl)
      have hfull_sum : Summable (fun k : ℕ ↦ ‖(b (k + 1) 1 : ℂ) / α (k + 1) 1‖) := by
        rw [← summable_nat_add_iff 4]
        exact htail_sum.congr fun j ↦ by rw [show 5 + j = j + 4 + 1 by omega]
      rw [← hfull_sum.sum_add_tsum_nat_add 4]
      have htail_eq : (∑' j : ℕ, ‖(b (j + 4 + 1) 1 : ℂ) / α (j + 4 + 1) 1‖) =
          ∑' j : ℕ, ‖(b (5 + j) 1 : ℂ) / α (5 + j) 1‖ :=
        tsum_congr fun j ↦ by rw [show j + 4 + 1 = 5 + j by omega]
      rw [htail_eq]
      have hfin4 : (∑ k ∈ Finset.range 4, ‖(b (k + 1) 1 : ℂ) / α (k + 1) 1‖) =
          11 / (10 * Real.sqrt 2) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        have hv1 : mkItemIVScale E 1 1 = 3 := by simp [mkItemIVScale]
        have hv2 : mkItemIVScale E 2 1 = 3 := by simp [mkItemIVScale]
        have hv3 : mkItemIVScale E 3 1 = 3 := by simp [mkItemIVScale]
        have hv4 : mkItemIVScale E 4 1 = 10 := by simp [mkItemIVScale]
        simp only [norm_div, hα_norm, b, Nat.cast_one, norm_one, hv1, hv2, hv3, hv4,
          Nat.cast_ofNat]
        field_simp [hsq2.ne']; ring
      have hfin4_lt : 11 / (10 * Real.sqrt 2) < 78 / 100 := by
        rw [div_lt_iff₀ (by positivity)]
        have hsq : (11 : ℝ) ^ 2 < ((78 / 100 : ℝ) * (10 * Real.sqrt 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith
      linarith
    · obtain ⟨htail_sum, htail_le⟩ := htail_small 1 m hm1 le_rfl (Or.inl (by omega))
      have heq : (∑' k : ℕ, ‖(b (k + 1) m : ℂ) / α (k + 1) m‖) =
          ∑' j : ℕ, ‖(b (1 + j) m : ℂ) / α (1 + j) m‖ :=
        tsum_congr fun j ↦ by rw [Nat.add_comm]
      linarith
  have hIV_angle : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      (α n m / (b n m : ℂ)).re ≤ -(1 : ℝ) / (2 * (1 - (4 / 5) * 1)) ∧
        |(α n m / (b n m : ℂ)).im| ≤ 1 * |(α n m / (b n m : ℂ)).re| := by
    intro n m hn hm
    simp only [b, Nat.cast_one, div_one, hα_re, hα_im, one_mul, le_refl, and_true]
    have h3 : (3 : ℝ) ≤ (mkItemIVScale E n m : ℝ) := by
      exact_mod_cast three_le_mkItemIVScale hE_ge hn hm
    norm_num; linarith
  have hxi_pos : ∀ N : ℕ, 4 ≤ N →
      0 < ((α (N + 1) 1 / (b (N + 1) 1 : ℂ)) *
        (1 + ∑ n ∈ Finset.Icc 1 N, (b n 1 : ℂ) / α n 1)).re := by
    intro N hN4
    simp only [b, Nat.cast_one, div_one]
    have hsplit_Icc : Finset.Icc 1 N = Finset.Icc 1 4 ∪ Finset.Icc 5 N := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 4) (Finset.Icc 5 N) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rw [Finset.mem_Icc] at hj1 hj2; omega
    set S₄ : ℂ := 1 + ∑ n ∈ Finset.Icc 1 4, (1 : ℂ) / α n 1
    set T_N : ℂ := ∑ n ∈ Finset.Icc 5 N, (1 : ℂ) / α n 1
    have hsum_split : (1 : ℂ) + ∑ n ∈ Finset.Icc 1 N, (1 : ℂ) / α n 1 = S₄ + T_N := by
      rw [hsplit_Icc, Finset.sum_union hdisj, ← add_assoc]
    have hS₄_re : ((-(1 + Complex.I)) * S₄).re = 1 / 10 := by
      have hIcc4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
      dsimp only [S₄]; rw [hIcc4]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, OfNat.one_ne_ofNat, not_false_eq_true, or_self,
        show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 4 by decide]
      simp only [α, mkItemIVScale, true_and, show (1 : ℕ) ≤ 3 by decide,
        show (2 : ℕ) ≤ 3 by decide, show (3 : ℕ) ≤ 3 by decide, show ¬(4 : ℕ) ≤ 3 by decide,
        ↓reduceIte, Nat.cast_ofNat]
      have hinv3 : (1 : ℂ) / -((3 : ℂ) * (1 + Complex.I)) = (-1 + Complex.I) / 6 := by
        rw [div_eq_div_iff
          (by intro h0; have := congrArg Complex.re h0; simp at this) (by norm_num)]
        apply Complex.ext
        · simp; norm_num
        · simp
      have hinv10 : (1 : ℂ) / -((10 : ℂ) * (1 + Complex.I)) = (-1 + Complex.I) / 20 := by
        rw [div_eq_div_iff
          (by intro h0; have := congrArg Complex.re h0; simp at this) (by norm_num)]
        apply Complex.ext
        · simp; norm_num
        · simp
      rw [hinv3, hinv10]
      norm_num [Complex.mul_re, Complex.add_re, Complex.add_im]
    have hTN_norm : ‖T_N‖ ≤ 1 / 1000 := by
      obtain ⟨htail_sum, htail_le⟩ := htail_small 5 1 le_rfl (by omega) (Or.inr le_rfl)
      have hbij : (∑ n ∈ Finset.Icc 5 N, ‖(1 : ℂ) / α n 1‖) =
          ∑ j ∈ Finset.range (N - 4), ‖(b (5 + j) 1 : ℂ) / α (5 + j) 1‖ := by
        refine Finset.sum_nbij' (· - 5) (5 + ·) ?_ ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
        · intro n hn; rw [Finset.mem_Icc] at hn; omega
        · intro j _; omega
        · intro n hn
          rw [Finset.mem_Icc] at hn
          dsimp [b]; rw [Nat.cast_one, show 5 + (n - 5) = n by omega]
      calc ‖T_N‖ ≤ ∑ n ∈ Finset.Icc 5 N, ‖(1 : ℂ) / α n 1‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.range (N - 4), ‖(b (5 + j) 1 : ℂ) / α (5 + j) 1‖ := hbij
        _ ≤ ∑' j : ℕ, ‖(b (5 + j) 1 : ℂ) / α (5 + j) 1‖ :=
            htail_sum.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
        _ ≤ 1 / 1000 := htail_le
    have hTN_re : -(1 / 500 : ℝ) ≤ ((-(1 + Complex.I)) * T_N).re := by
      have habs : |((-(1 + Complex.I)) * T_N).re| ≤ 1 / 500 := by
        have hsq2_lt2 : Real.sqrt 2 ≤ 2 := by
          rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
        calc |((-(1 + Complex.I)) * T_N).re|
            ≤ ‖(-(1 + Complex.I)) * T_N‖ := Complex.abs_re_le_norm _
          _ = Real.sqrt 2 * ‖T_N‖ := by
              rw [norm_mul, norm_neg, norm_one_add_I_eq_sqrt_two]
          _ ≤ 2 * (1 / 1000) := mul_le_mul hsq2_lt2 hTN_norm (norm_nonneg _) zero_le_two
          _ = 1 / 500 := by norm_num
      exact (abs_le.mp habs).1
    have hfac_eq : α (N + 1) 1 * (S₄ + T_N) =
        ((mkItemIVScale E (N + 1) 1 : ℝ) : ℂ) * ((-(1 + Complex.I)) * (S₄ + T_N)) := by
      dsimp only [α]; push_cast; ring
    rw [hsum_split, hfac_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, mul_add, Complex.add_re, hS₄_re]
    have hsc_pos : (0 : ℝ) < (mkItemIVScale E (N + 1) 1 : ℝ) := by
      have := three_le_mkItemIVScale hE_ge (n := N + 1) (m := 1) (by omega) le_rfl
      exact_mod_cast (by omega : 0 < mkItemIVScale E (N + 1) 1)
    exact mul_pos hsc_pos (by linarith)
  exact ⟨hb1, hα_int, hα_ne, hmono, hgrow, hrow_lt, hIV_angle, hxi_pos⟩

/-- Infinite double-array Gaussian-integer counterexample on the shared `(α : ℕ → ℕ → ℂ)` and
`(b : ℕ → ℕ → ℕ)` carrier of Section 4: with `X = 4/5`, `R = 1`, and `ε = 1`, all standing
integrality, non-vanishing, monotonicity, polynomial growth, antidiagonal decay, and printed
Lemma 17 Item IV hypotheses (`main.tex:871`) hold, yet for every `N ≥ 4` the row-`1` auxiliary
quantity `ξ_{N+1, 1} = (α_{N+1, 1} / b_{N+1, 1}) * (1 + ∑_{n=1}^N b_{n, 1} / α_{n, 1})` has
strictly positive real part (`0 < Re(ξ_{N+1, 1})`), refuting `Re(ξ_{M, 1}) < -1/2` for all
`M = N + 1 ≥ 5` (`main.tex:983–987`).
Compare `counterexample_lemma_Re_gt_itemIV_xi_full` (which also verifies `hprod_house` and
`hlimsup` for every `D ≥ 1`) and `not_lemma_Re_gt_of_mul_lt_one`. -/
theorem counterexample_lemma_Re_gt_itemIV_xi :
    ∃ (X R : ℝ) (α : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℕ),
      0 ≤ X ∧ X < 1 ∧ 1 ≤ R ∧ R < 1 / X ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m)) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0) ∧
      (∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + (1 : ℝ)) < ‖α n 1‖) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
          ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)))) ∧
      (∀ m : ℕ, 1 ≤ m → (∑' k : ℕ, ‖(b (k + 1) m : ℂ) / α (k + 1) m‖) < X) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
        (α n m / (b n m : ℂ)).re ≤ -(1 : ℝ) / (2 * (1 - X * R)) ∧
          |(α n m / (b n m : ℂ)).im| ≤ R * |(α n m / (b n m : ℂ)).re|) ∧
      (∀ N : ℕ, 4 ≤ N →
        0 < ((α (N + 1) 1 / (b (N + 1) 1 : ℂ)) *
          (1 + ∑ n ∈ Finset.Icc 1 N, (b n 1 : ℂ) / α n 1)).re) := by
  let E : ℕ → ℕ := fun k ↦ 8 ^ k
  obtain ⟨hb1, hα_int, hα_ne, hmono, hgrow, hrow_lt, hIV_angle, hxi_pos⟩ :=
    itemIV_xi_common (E := E) (fun _ _ hab ↦ Nat.pow_le_pow_right (by omega) hab) (fun _ ↦ le_rfl)
  let b : ℕ → ℕ → ℕ := fun _ _ ↦ 1
  let α : ℕ → ℕ → ℂ := fun n m ↦ -((mkItemIVScale E n m : ℂ) * (1 + Complex.I))
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hα_norm (n m : ℕ) : ‖α n m‖ = (mkItemIVScale E n m : ℝ) * Real.sqrt 2 := by
    simp [α, norm_one_add_I_eq_sqrt_two]
  have hdiag : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ))) := by
    refine ⟨720 * 6 ^ 4 + 5, by omega, fun n hn ↦ ?_⟩
    have hn5 : 5 ≤ n := by omega
    have hsc_n : mkItemIVScale E n 1 = 2 ^ (8 ^ (n + 1)) := by
      simp [mkItemIVScale, E, show ¬(n ≤ 3) by omega, show ¬(n = 4) by omega]
    have hsame (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : ‖α (n - j + 1) j‖ = ‖α n 1‖ := by
      obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
      rw [hα_norm, hα_norm, hsc_n]; congr 2
      dsimp only [mkItemIVScale]
      have hnot1 : ¬(j = 1 ∧ n - j + 1 ≤ 3) := by omega
      have hnot2 : ¬(j = 1 ∧ n - j + 1 = 4) := by omega
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot1),
        ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot2), show n - j + 1 + j = n + 1 by omega]
    have hsum_eq : (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) =
        (n : ℝ) / ‖α n 1‖ := by
      have hcongr : ∀ j ∈ Finset.Icc 1 n,
          ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖ = 1 / ‖α n 1‖ := fun j hj ↦ by
        rw [norm_div, hsame j hj]; simp [b]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel]; ring
    rw [hsum_eq]
    set y : ℝ := ‖α n 1‖
    have hy_pos : 0 < y := by
      dsimp only [y]; rw [hα_norm]
      have h3 := three_le_mkItemIVScale (E := E) (fun _ ↦ le_rfl) (n := n) (m := 1)
        (by omega) le_rfl
      exact mul_pos (Nat.cast_pos.mpr (by omega)) hsq2
    have hy_ge : ((2 ^ (8 ^ (n + 1)) : ℕ) : ℝ) ≤ y := by
      dsimp only [y]; rw [hα_norm, hsc_n]
      exact le_mul_of_one_le_right (by positivity) hsq2_gt1.le
    have hy_le : y ≤ (2 : ℝ) ^ (8 ^ (n + 1) + 1) := by
      dsimp only [y]; rw [hα_norm, hsc_n, pow_succ]; push_cast
      exact mul_le_mul_of_nonneg_left
        (by rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)) (by positivity)
    have hbound := mul_nat_le_rpow_loglog_of_eight_pow le_rfl (by omega) hy_ge hy_le
    rw [one_mul] at hbound
    rw [add_comm (-1 : ℝ), Real.rpow_add hy_pos, Real.rpow_neg_one, div_eq_mul_inv (n : ℝ) y]
    exact mul_le_mul_of_nonneg_right hbound (inv_nonneg.mpr hy_pos.le)
  exact ⟨4 / 5, 1, α, b, by norm_num, by norm_num, le_rfl, by norm_num,
    hb1, hα_int, hα_ne, hmono, hgrow, hdiag, hrow_lt, hIV_angle, hxi_pos⟩

private lemma pow9_le_eight_pow_ce {k : ℕ} (hk : 16 ≤ k) :
    2600 * (k : ℝ) ^ 9 ≤ (8 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm16 : (16 : ℝ) ≤ m := by exact_mod_cast hm
    have hstep1 : ((m + 1 : ℕ) : ℝ) ≤ (17 / 16 : ℝ) * (m : ℝ) := by push_cast; linarith
    have hstep9 : ((m + 1 : ℕ) : ℝ) ^ 9 ≤ 8 * (m : ℝ) ^ 9 := by
      calc ((m + 1 : ℕ) : ℝ) ^ 9
          ≤ ((17 / 16 : ℝ) * (m : ℝ)) ^ 9 := pow_le_pow_left₀ (by positivity) hstep1 9
        _ = (17 / 16 : ℝ) ^ 9 * (m : ℝ) ^ 9 := mul_pow _ _ 9
        _ ≤ 8 * (m : ℝ) ^ 9 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc 2600 * ((m + 1 : ℕ) : ℝ) ^ 9
        ≤ 2600 * (8 * (m : ℝ) ^ 9) := mul_le_mul_of_nonneg_left hstep9 (by norm_num)
      _ = 8 * (2600 * (m : ℝ) ^ 9) := by ring
      _ ≤ 8 * (8 : ℝ) ^ m := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (8 : ℝ) ^ (m + 1) := (pow_succ' 8 m).symm

/-- Full Theorem 2 standing-hypothesis counterexample to the intermediate claim
`Re(ξ_{N+1, 1}) < -1/2` (`main.tex:983–987`) in the Cauchy–Schwarz gap
`X * R < 1 < X * √(1 + R^2)`: taking `X = 4/5`, `R = 1`, and fast-growing Gaussian integers
`α_{n,m} = -2^{(8(n+m))^{n+m}(n+m)!}(1 + i)` past the first four row-`1` entries, all standing
hypotheses of Theorem 2 and Remark Bullet 3 / Lemma 17 Item IV hold—including `hprod_house` and
the factorial-root divergence condition `hlimsup` for **every** `D ≥ 1`—while `0 < Re(ξ_{N+1, 1})`
for all `N ≥ 4`. -/
theorem counterexample_lemma_Re_gt_itemIV_xi_full :
    ∃ (X R : ℝ) (α : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℕ),
      0 ≤ X ∧ X < 1 ∧ 1 ≤ R ∧ R < 1 / X ∧ 1 < X * Real.sqrt (1 + R ^ 2) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → 1 ≤ b n m) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsIntegral ℤ (α n m)) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → α n m ≠ 0) ∧
      (∀ n : ℕ, 1 ≤ n → ‖α n 1‖ ≤ ‖α (n + 1) 1‖) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → (n : ℝ) ^ (1 + (1 : ℝ)) < ‖α n 1‖) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
          ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)))) ∧
      (∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        (∏ j ∈ Finset.Icc 1 n, TauCeti.house (α (n - j + 1) j)) ≤
          ‖α n 1‖ ^ ((n : ℝ) + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)))) ∧
      (∀ D : ℕ, 1 ≤ D → Filter.limsup (fun N : ℕ ↦
        ((‖α N 1‖ ^ (1 / ((D : ℝ) ^ N * (N.factorial : ℝ) *
          ∏ n ∈ Finset.Icc 1 (N - 1), (diagAbsDeg α n : ℝ))) : ℝ) : EReal)) Filter.atTop = ⊤) ∧
      (∀ m : ℕ, 1 ≤ m → (∑' k : ℕ, ‖(b (k + 1) m : ℂ) / α (k + 1) m‖) < X) ∧
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
        (α n m / (b n m : ℂ)).re ≤ -(1 : ℝ) / (2 * (1 - X * R)) ∧
          |(α n m / (b n m : ℂ)).im| ≤ R * |(α n m / (b n m : ℂ)).re|) ∧
      (∀ N : ℕ, 4 ≤ N →
        0 < ((α (N + 1) 1 / (b (N + 1) 1 : ℂ)) *
          (1 + ∑ n ∈ Finset.Icc 1 N, (b n 1 : ℂ) / α n 1)).re) := by
  let E : ℕ → ℕ := fun k ↦ (8 * k) ^ k * k.factorial
  have hE_mono : ∀ a b : ℕ, a ≤ b → E a ≤ E b := fun a b hab ↦ by
    dsimp only [E]
    refine Nat.mul_le_mul ?_ (Nat.factorial_le hab)
    by_cases ha0 : a = 0
    · subst ha0
      by_cases hb0 : b = 0
      · subst hb0; simp
      · simp only [pow_zero]; exact Nat.one_le_pow b (8 * b) (by omega)
    · exact (Nat.pow_le_pow_left (by omega) a).trans (Nat.pow_le_pow_right (by omega) hab)
  have hE_ge : ∀ k : ℕ, 8 ^ k ≤ E k := fun k ↦ by
    dsimp only [E]
    by_cases hk0 : k = 0
    · subst hk0; decide
    · exact (Nat.pow_le_pow_left (by omega) k).trans
        (Nat.le_mul_of_pos_right _ (Nat.factorial_pos k))
  obtain ⟨hb1, hα_int, hα_ne, hmono, hgrow, hrow_lt, hIV_angle, hxi_pos⟩ :=
    itemIV_xi_common hE_mono hE_ge
  let b : ℕ → ℕ → ℕ := fun _ _ ↦ 1
  let α : ℕ → ℕ → ℂ := fun n m ↦ -((mkItemIVScale E n m : ℂ) * (1 + Complex.I))
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq2_lt2 : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
  have hα_norm (n m : ℕ) : ‖α n m‖ = (mkItemIVScale E n m : ℝ) * Real.sqrt 2 := by
    simp [α, norm_one_add_I_eq_sqrt_two]
  have hnorm_gt1 (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) : 1 < ‖α n m‖ := by
    rw [hα_norm]
    have h3 : (3 : ℝ) ≤ mkItemIVScale E n m := by
      exact_mod_cast three_le_mkItemIVScale hE_ge hn hm
    nlinarith
  have hdiag : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) ≤
        ‖α n 1‖ ^ (-1 + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ))) := by
    refine ⟨15, by omega, fun n hn ↦ ?_⟩
    set k : ℕ := n + 1
    have hk_ge : 16 ≤ k := by omega
    have hk2 : 2 ≤ k := by omega
    have hsc_n : mkItemIVScale E n 1 = 2 ^ E k := by
      simp [mkItemIVScale, k, show ¬(n ≤ 3) by omega, show ¬(n = 4) by omega]
    have hsame (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : ‖α (n - j + 1) j‖ = ‖α n 1‖ := by
      obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
      rw [hα_norm, hα_norm, hsc_n]; congr 2
      dsimp only [mkItemIVScale]
      have hnot1 : ¬(j = 1 ∧ n - j + 1 ≤ 3) := by omega
      have hnot2 : ¬(j = 1 ∧ n - j + 1 = 4) := by omega
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot1),
        ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot2), show n - j + 1 + j = k by omega]
    have hsum_eq : (∑ j ∈ Finset.Icc 1 n, ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖) =
        (n : ℝ) * ‖α n 1‖ ^ (-1 : ℝ) := by
      have hcongr : ∀ j ∈ Finset.Icc 1 n,
          ‖(b (n - j + 1) j : ℂ) / α (n - j + 1) j‖ = ‖α n 1‖ ^ (-1 : ℝ) := fun j hj ↦ by
        rw [norm_div, hsame j hj, show (b (n - j + 1) j : ℂ) = 1 from by simp [b], norm_one,
          one_div, Real.rpow_neg_one]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul]
    have hE_le_2 : E k ≤ 2 ^ (5 * k ^ 2) := by
      dsimp only [E]
      have hfac : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
      have hk_sq : k ^ 2 ≤ 2 ^ (2 * k) := by
        have h4 : k ^ 2 ≤ 4 ^ k := (four_pow_gt_sq_ce (by omega)).le
        rwa [show 4 ^ k = (2 ^ 2) ^ k by rfl, ← pow_mul] at h4
      have h3k : (3 + 2 * k) * k ≤ 5 * k ^ 2 := by
        calc (3 + 2 * k) * k ≤ (3 * k + 2 * k) * k := Nat.mul_le_mul_right k (by omega)
          _ = 5 * k ^ 2 := by ring
      calc (8 * k) ^ k * k.factorial ≤ (8 * k) ^ k * k ^ k := Nat.mul_le_mul_left _ hfac
        _ = (8 * k ^ 2) ^ k := by rw [← mul_pow]; ring
        _ ≤ (2 ^ 3 * 2 ^ (2 * k)) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 hk_sq) k
        _ = 2 ^ ((3 + 2 * k) * k) := by rw [← pow_add, ← pow_mul]
        _ ≤ 2 ^ (5 * k ^ 2) := Nat.pow_le_pow_right zero_lt_two h3k
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [one_div, Real.log_inv] at h; linarith
    have hlog2_le : Real.log 2 ≤ 1 :=
      (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
    have hnorm_n1 : ‖α n 1‖ = ((2 ^ E k : ℕ) : ℝ) * Real.sqrt 2 := by rw [hα_norm, hsc_n]
    have hlogα_ge : (8 : ℝ) ^ k / 2 ≤ Real.log ‖α n 1‖ := by
      rw [hnorm_n1]
      have hE_R : (8 : ℝ) ^ k ≤ (E k : ℝ) := by exact_mod_cast hE_ge k
      have hpos1 : (0 : ℝ) < ((2 ^ E k : ℕ) : ℝ) := by positivity
      rw [Real.log_mul hpos1.ne' (by positivity), Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
      have hlog_sq2 : 0 ≤ Real.log (Real.sqrt 2) := Real.log_nonneg hsq2_gt1.le
      have hmul : (8 : ℝ) ^ k * (1 / 2) ≤ (E k : ℝ) * Real.log 2 :=
        mul_le_mul hE_R hlog2_ge (by norm_num) (Nat.cast_nonneg _)
      linarith
    have h8k_ge : (64 : ℝ) ≤ (8 : ℝ) ^ k := by
      exact_mod_cast (Nat.pow_le_pow_right (by omega) hk2 : 8 ^ 2 ≤ 8 ^ k)
    have hllog_gt1 : 1 < Real.log (Real.log ‖α n 1‖) := by
      have hexp1 : Real.exp 1 < Real.log ‖α n 1‖ := by
        have h1_log4 : 1 ≤ Real.log 4 := by
          have : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
          linarith
        have hle4 : Real.exp 1 ≤ 4 :=
          (Real.exp_le_exp.mpr h1_log4).trans_eq (Real.exp_log (by norm_num))
        linarith
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hexp1
    have hllog_le : Real.log (Real.log ‖α n 1‖) ≤ 6 * (k : ℝ) ^ 2 := by
      have hlogα_le : Real.log ‖α n 1‖ ≤ Real.exp (6 * (k : ℝ) ^ 2) := by
        rw [hnorm_n1]
        have hpos1 : (0 : ℝ) < ((2 ^ E k : ℕ) : ℝ) := by positivity
        rw [Real.log_mul hpos1.ne' (by positivity), Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
        have hER : (E k : ℝ) ≤ (2 : ℝ) ^ (5 * k ^ 2) := by exact_mod_cast hE_le_2
        have hlog2_rt : Real.log (Real.sqrt 2) ≤ 3 :=
          (Real.log_le_sub_one_of_pos hsq2).trans (by linarith)
        have h2_exp : (2 : ℝ) ^ (5 * k ^ 2) ≤ Real.exp ((5 * k ^ 2 : ℕ) : ℝ) := by
          have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (2 : ℝ) ^ (5 * k ^ 2) ≤ (Real.exp 1) ^ (5 * k ^ 2) :=
                pow_le_pow_left₀ zero_le_two h2e _
            _ = Real.exp ((5 * k ^ 2 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
        have hexp_step : Real.exp ((5 * k ^ 2 : ℕ) : ℝ) + 3 ≤ Real.exp (6 * (k : ℝ) ^ 2) := by
          have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
          have hk_sq4 : (4 : ℝ) ≤ (k : ℝ) ^ 2 :=
            (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans (pow_le_pow_left₀ zero_le_two hkR 2)
          have h5cast : ((5 * k ^ 2 : ℕ) : ℝ) = 5 * (k : ℝ) ^ 2 := by push_cast; ring
          have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have he_ge : 2 * Real.exp ((5 * k ^ 2 : ℕ) : ℝ) ≤ Real.exp (6 * (k : ℝ) ^ 2) := by
            calc 2 * Real.exp ((5 * k ^ 2 : ℕ) : ℝ)
                ≤ Real.exp 1 * Real.exp ((5 * k ^ 2 : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
              _ = Real.exp (1 + ((5 * k ^ 2 : ℕ) : ℝ)) := (Real.exp_add _ _).symm
              _ ≤ Real.exp (6 * (k : ℝ) ^ 2) := Real.exp_le_exp.mpr (by rw [h5cast]; linarith)
          have he_gt3 : (3 : ℝ) ≤ Real.exp ((5 * k ^ 2 : ℕ) : ℝ) := by
            have h1 : (3 : ℝ) ≤ ((5 * k ^ 2 : ℕ) : ℝ) := by rw [h5cast]; linarith
            linarith [Real.add_one_le_exp ((5 * k ^ 2 : ℕ) : ℝ)]
          linarith
        have hElog_le : (E k : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ (5 * k ^ 2) :=
          (mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2_le).trans hER
        linarith
      calc Real.log (Real.log ‖α n 1‖)
          ≤ Real.log (Real.exp (6 * (k : ℝ) ^ 2)) := Real.log_le_log (by linarith) hlogα_le
        _ = 6 * (k : ℝ) ^ 2 := Real.log_exp _
    have hpow9_le : 2600 * (k : ℝ) ^ 9 ≤ (8 : ℝ) ^ k := pow9_le_eight_pow_ce hk_ge
    have hn_le_rpow : (n : ℝ) ≤
        ‖α n 1‖ ^ (1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ))) := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlogn : Real.log (n : ℝ) ≤ (k : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos hn_pos
        have hk_eq : (k : ℝ) = (n : ℝ) + 1 := by dsimp [k]; push_cast; rfl
        linarith
      have hpow4 : (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)) ≤ 1296 * (k : ℝ) ^ 8 := by
        rw [show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast]
        calc (Real.log (Real.log ‖α n 1‖)) ^ 4 ≤ (6 * (k : ℝ) ^ 2) ^ 4 :=
              pow_le_pow_left₀ (by linarith) hllog_le 4
          _ = 1296 * (k : ℝ) ^ 8 := by ring
      have hmul_le : Real.log (n : ℝ) * (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)) ≤
          Real.log ‖α n 1‖ := by
        have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        calc Real.log (n : ℝ) * (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ))
            ≤ (k : ℝ) * (1296 * (k : ℝ) ^ 8) :=
              mul_le_mul hlogn hpow4 (by positivity) (Nat.cast_nonneg k)
          _ = 1296 * (k : ℝ) ^ 9 := by ring
          _ ≤ (8 : ℝ) ^ k / 2 := by linarith
          _ ≤ Real.log ‖α n 1‖ := hlogα_ge
      have hdiv_le : Real.log (n : ℝ) ≤
          Real.log ‖α n 1‖ / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)) :=
        (le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans hllog_gt1) _)).mpr hmul_le
      have hα_pos : 0 < ‖α n 1‖ := zero_lt_one.trans (hnorm_gt1 n 1 (by omega) le_rfl)
      rw [← Real.exp_log hn_pos, Real.rpow_def_of_pos hα_pos, mul_one_div]
      exact Real.exp_le_exp.mpr hdiv_le
    rw [hsum_eq, add_comm (-1 : ℝ),
      Real.rpow_add (zero_lt_one.trans (hnorm_gt1 n 1 (by omega) le_rfl))]
    exact mul_le_mul_of_nonneg_right hn_le_rpow (by positivity)
  have hprod_house : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (∏ j ∈ Finset.Icc 1 n, TauCeti.house (α (n - j + 1) j)) ≤
        ‖α n 1‖ ^ ((n : ℝ) + 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ))) := by
    refine ⟨5, by omega, fun n hn ↦ ?_⟩
    have hsc_n : mkItemIVScale E n 1 = 2 ^ E (n + 1) := by
      simp [mkItemIVScale, show ¬(n ≤ 3) by omega, show ¬(n = 4) by omega]
    have hterm : ∀ j ∈ Finset.Icc 1 n, TauCeti.house (α (n - j + 1) j) = ‖α n 1‖ := by
      intro j hj
      obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
      have hnot1 : ¬(j = 1 ∧ n - j + 1 ≤ 3) := by omega
      have hnot2 : ¬(j = 1 ∧ n - j + 1 = 4) := by omega
      have hsc_j : mkItemIVScale E (n - j + 1) j = 2 ^ E (n + 1) := by
        dsimp only [mkItemIVScale]
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot1),
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot2), show n - j + 1 + j = n + 1 by omega]
      have hα_eq : α (n - j + 1) j =
          ((-(mkItemIVScale E (n - j + 1) j : ℤ) : ℤ) : ℂ) +
            ((-(mkItemIVScale E (n - j + 1) j : ℤ) : ℤ) : ℂ) * Complex.I := by
        dsimp only [α]; push_cast; ring
      rw [hα_eq, house_gaussian_eq_norm, ← hα_eq, hα_norm, hα_norm, hsc_j, hsc_n]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
      ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (hnorm_gt1 n 1 (by omega) le_rfl).le ?_
    have hnn : 0 ≤ 1 / (Real.log (Real.log ‖α n 1‖)) ^ (3 + (1 : ℝ)) := by
      rw [show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast]
      exact one_div_nonneg.mpr (Even.pow_nonneg (by decide) _)
    linarith
  have hI_mem_1 : Complex.I ∈ diagTower α 1 := by
    have hα11 : α 1 1 ∈ diagTower α 1 := mem_diagTower le_rfl le_rfl (by omega)
    have h11_eq : α 1 1 = -(3 : ℂ) - 3 * Complex.I := by
      simp [α, mkItemIVScale]; ring
    have hI_eq : Complex.I = (-α 1 1 - 3) / 3 := by rw [h11_eq]; ring
    rw [hI_eq]
    exact (diagTower α 1).div_mem
      ((diagTower α 1).sub_mem ((diagTower α 1).neg_mem hα11) ((diagTower α 1).natCast_mem 3))
      ((diagTower α 1).natCast_mem 3)
  have htower_eq (n : ℕ) (hn : 1 ≤ n) : diagTower α n = IntermediateField.adjoin ℚ {Complex.I} := by
    refine le_antisymm ?_
      (IntermediateField.adjoin_le_iff.mpr fun z hz ↦ by
        obtain rfl := Set.mem_singleton_iff.mp hz; exact diagTower_mono α hn hI_mem_1)
    rw [diagTower_def, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, j, -, -, -, rfl⟩
    have hα_eq : α i j = ((-(mkItemIVScale E i j : ℤ) : ℤ) : ℂ) +
        ((-(mkItemIVScale E i j : ℤ) : ℤ) : ℂ) * Complex.I := by
      dsimp only [α]; push_cast; ring
    rw [hα_eq]
    exact (IntermediateField.adjoin ℚ {Complex.I}).add_mem
      ((IntermediateField.adjoin ℚ {Complex.I}).intCast_mem _)
      ((IntermediateField.adjoin ℚ {Complex.I}).mul_mem
        ((IntermediateField.adjoin ℚ {Complex.I}).intCast_mem _)
        (IntermediateField.subset_adjoin ℚ {Complex.I} rfl))
  have habs_two : ∀ n : ℕ, 1 ≤ n → diagAbsDeg α n = 2 := fun n hn ↦ by
    rw [diagAbsDeg_def, htower_eq n hn, finrank_adjoin_I_eq_two]
  have hlimsup : ∀ D : ℕ, 1 ≤ D → Filter.limsup (fun N : ℕ ↦
      ((‖α N 1‖ ^ (1 / ((D : ℝ) ^ N * (N.factorial : ℝ) *
        ∏ n ∈ Finset.Icc 1 (N - 1), (diagAbsDeg α n : ℝ))) : ℝ) : EReal)) Filter.atTop = ⊤ := by
    intro D hD
    refine (EReal.tendsto_coe_atTop.comp ?_).limsup_eq
    refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    refine eventually_atTop.mpr ⟨max D 5, fun N hN ↦ ?_⟩
    have hND : D ≤ N := (le_max_left _ _).trans hN
    have hN5 : 5 ≤ N := (le_max_right _ _).trans hN
    set W_N : ℕ := D ^ N * N.factorial * 2 ^ (N - 1)
    have hprod_eq : (∏ n ∈ Finset.Icc 1 (N - 1), (diagAbsDeg α n : ℝ)) = (2 : ℝ) ^ (N - 1) := by
      have hterm : ∀ n ∈ Finset.Icc 1 (N - 1), (diagAbsDeg α n : ℝ) = 2 := fun n hn ↦ by
        exact_mod_cast habs_two n (Finset.mem_Icc.mp hn).1
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Nat.card_Icc,
        show N - 1 + 1 - 1 = N - 1 by omega]
    have hW_cast : (D : ℝ) ^ N * (N.factorial : ℝ) *
        (∏ n ∈ Finset.Icc 1 (N - 1), (diagAbsDeg α n : ℝ)) = (W_N : ℝ) := by
      rw [hprod_eq]; dsimp [W_N]; push_cast; rfl
    dsimp only; rw [hW_cast]
    have hW_pos : 1 ≤ W_N := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow N D hD) (Nat.factorial_pos N))
      (Nat.one_le_pow _ _ zero_lt_two)
    have hW_le : W_N ≤ (2 * N) ^ N * (N + 1).factorial := by
      calc D ^ N * N.factorial * 2 ^ (N - 1)
          ≤ N ^ N * (N + 1).factorial * 2 ^ N :=
            Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.pow_le_pow_left hND N) (Nat.factorial_le (Nat.le_succ N)))
              (Nat.pow_le_pow_right zero_lt_two (Nat.sub_le N 1))
        _ = (2 * N) ^ N * (N + 1).factorial := by rw [mul_pow]; ring
    have hratio : N * W_N ≤ E (N + 1) := by
      have hN4 : N ≤ 4 ^ N := (Nat.lt_two_pow_self.trans_le
        (Nat.pow_le_pow_left (by omega : 2 ≤ 4) N)).le
      dsimp only [E]
      calc N * W_N ≤ 4 ^ N * ((2 * N) ^ N * (N + 1).factorial) := Nat.mul_le_mul hN4 hW_le
        _ = (8 * N) ^ N * (N + 1).factorial := by
            rw [← mul_assoc, ← mul_pow, show 4 * (2 * N) = 8 * N by ring]
        _ ≤ (8 * (N + 1)) ^ (N + 1) * (N + 1).factorial :=
            Nat.mul_le_mul_right _
              ((Nat.pow_le_pow_left (by omega) N).trans
                (Nat.pow_le_pow_right (by omega) (Nat.le_succ N)))
    have hexp_ge : (N : ℝ) ≤ (E (N + 1) : ℝ) / (W_N : ℝ) := by
      have hWR : (0 : ℝ) < W_N := by exact_mod_cast hW_pos
      rw [le_div_iff₀ hWR]; exact_mod_cast hratio
    have hsc_N : mkItemIVScale E N 1 = 2 ^ E (N + 1) := by
      simp [mkItemIVScale, show ¬(N ≤ 3) by omega, show ¬(N = 4) by omega]
    have hS_le : (2 : ℝ) ^ E (N + 1) ≤ ‖α N 1‖ := by
      rw [hα_norm, hsc_N]; push_cast
      exact le_mul_of_one_le_right (by positivity) hsq2_gt1.le
    calc (2 : ℝ) ^ N = (2 : ℝ) ^ (N : ℝ) := (Real.rpow_natCast 2 N).symm
      _ ≤ (2 : ℝ) ^ ((E (N + 1) : ℝ) / (W_N : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp_ge
      _ = ((2 : ℝ) ^ E (N + 1)) ^ (1 / (W_N : ℝ)) := by
          rw [← Real.rpow_natCast 2 (E (N + 1)), ← Real.rpow_mul zero_le_two, mul_one_div]
      _ ≤ ‖α N 1‖ ^ (1 / (W_N : ℝ)) := Real.rpow_le_rpow (by positivity) hS_le (by positivity)
  have hgap : 1 < (4 / 5 : ℝ) * Real.sqrt (1 + (1 : ℝ) ^ 2) := by
    rw [show (1 : ℝ) + (1 : ℝ) ^ 2 = 2 by norm_num]
    have hsq : (1 : ℝ) ^ 2 < ((4 / 5 : ℝ) * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  exact ⟨4 / 5, 1, α, b, by norm_num, by norm_num, le_rfl, by norm_num, hgap,
    hb1, hα_int, hα_ne, hmono, hgrow, hdiag, hprod_house, hlimsup, hrow_lt, hIV_angle, hxi_pos⟩

end Papers.arxiv_2502_03154

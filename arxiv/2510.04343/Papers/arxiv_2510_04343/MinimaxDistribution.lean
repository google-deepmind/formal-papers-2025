module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. G. van Eck, Pieter Kleer, Johan S.
   H. van Leeuwaarden, "Robust Optimality of Bundling Goods Beyond Finite Variance",
   arXiv:2510.04343 (v2), https://arxiv.org/abs/2510.04343v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04343.Model

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FinCases

/-!
# Minimax Objective and $(N + 1)$-Point Adversarial Mean–MAD Distribution Family

This module formalizes the minimax revenue objective, its reduction to the worst-case
full-information optimal revenue, and the $(N + 1)$-point adversarial mean–MAD distribution
family `wcdProbMeasure` and `wcdProdMeasure` (`\eqref{def:wcd}`) from Section 2.2, Section 3.1,
and Section 4 of van Eck, Kleer, and van Leeuwaarden (`arXiv:2510.04343v2`).

## Main declarations

- `Papers.arxiv_2510_04343.minimaxRevenue`,
  `Papers.arxiv_2510_04343.minimaxRevenue_def`,
  `Papers.arxiv_2510_04343.minimaxRevenue_nonneg`,
  `Papers.arxiv_2510_04343.minimaxRevenue_le_of_mem_meanMadProd`,
  `Papers.arxiv_2510_04343.minimaxRevenue_le_mean`,
  `Papers.arxiv_2510_04343.minimaxRevenue_eq_sInf_optRevenue`: minimax expected revenue per good
  over `meanMadProdSet m μ d` and `truthfulSet m`, nonnegativity, upper bounds, and equivalence
  with the infimum of normalized full-information optimal revenue `optRevenue m P / m`.
- `Papers.arxiv_2510_04343.wcdAlpha`,
  `Papers.arxiv_2510_04343.wcdPoint`,
  `Papers.arxiv_2510_04343.wcdWeight`,
  `Papers.arxiv_2510_04343.wcdProbMeasure`,
  `Papers.arxiv_2510_04343.wcdProdMeasure`,
  `Papers.arxiv_2510_04343.integral_wcdProbMeasure`,
  `Papers.arxiv_2510_04343.wcdPoint_monotone`,
  `Papers.arxiv_2510_04343.wcdPoint_strictMono`,
  `Papers.arxiv_2510_04343.wcdProbMeasure_mem_meanMadAmbiguitySet`,
  `Papers.arxiv_2510_04343.wcdProdMeasure_mem_meanMadProdSet`: $(N + 1)$-point adversarial
  distribution family built via `ProbabilityTheory.finsetWeightMeasure` and `@Measure.map`,
  together with monotonicity, integration, mean, MAD, nonnegativity, and product ambiguity-set
  membership proofs.

## Source correspondence

- `Main.tex` (`arXiv:2510.04343v2`):
  - Section 2.2 (`\eqref{eq:minmax_intro}`) & Section 3.2 (`\eqref{eq:opt}`): `minimaxRevenue`,
    `minimaxRevenue_eq_sInf_optRevenue`.
  - Section 4 (, `\eqref{def:wcd}`): `wcdAlpha`, `wcdPoint`, `wcdWeight`,
    `wcdProbMeasure`, `wcdProdMeasure`, `wcdProbMeasure_mem_meanMadAmbiguitySet`,
    `wcdProdMeasure_mem_meanMadProdSet`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2510_04343

/-! ### Minimax Revenue Objective and Reduction to Full-Information Optimum -/

section MinimaxObjective

/-- Minimax expected revenue per good
`⨅ P : meanMadProdSet m μ d, ⨆ A : truthfulSet m, expectedRevenue A.1 P.1 / m` over independent
mean–MAD product distributions and truthful direct mechanisms. -/
noncomputable def minimaxRevenue (m : ℕ) (μ d : ℝ) : ℝ :=
  ⨅ P : meanMadProdSet m μ d, ⨆ A : truthfulSet m, expectedRevenue A.1 P.1 / m

/-- Unfolding formula for `Papers.arxiv_2510_04343.minimaxRevenue`. -/
lemma minimaxRevenue_def (m : ℕ) (μ d : ℝ) :
    minimaxRevenue m μ d =
      ⨅ P : meanMadProdSet m μ d, ⨆ A : truthfulSet m, expectedRevenue A.1 P.1 / m :=
  rfl

private lemma bddAbove_truthfulRevenue_div {m : ℕ} {μ d : ℝ} {P : Fin m → Measure ℝ}
    (hP : P ∈ meanMadProdSet m μ d) :
    BddAbove (Set.range fun A : truthfulSet m ↦ expectedRevenue A.1 P / m) := by
  refine ⟨((m : ℝ) * μ) / m, ?_⟩
  rintro _ ⟨A, rfl⟩
  exact div_le_div_of_nonneg_right (expectedRevenue_le_mul_mean A.2 hP) (Nat.cast_nonneg m)

private lemma iSup_truthfulRevenue_div_nonneg {m : ℕ} {μ d : ℝ} {P : Fin m → Measure ℝ}
    (hP : P ∈ meanMadProdSet m μ d) :
    0 ≤ ⨆ A : truthfulSet m, expectedRevenue A.1 P / m := by
  let A₀ : truthfulSet m := ⟨bundlingMechanism m 0, bundlingMechanism_isTruthful m 0⟩
  have h0 : 0 ≤ expectedRevenue A₀.1 P / m :=
    div_nonneg (expectedRevenue_nonneg_of_mem_meanMadProd hP) (Nat.cast_nonneg m)
  exact h0.trans (le_ciSup (bddAbove_truthfulRevenue_div hP) A₀)

private lemma bddBelow_minimaxInner (m : ℕ) (μ d : ℝ) :
    BddBelow
      (Set.range fun P : meanMadProdSet m μ d ↦ ⨆ A : truthfulSet m, expectedRevenue A.1 P.1 / m) :=
  ⟨0, Set.forall_mem_range.mpr fun P ↦ iSup_truthfulRevenue_div_nonneg P.2⟩

/-- For any `m : ℕ` and `μ, d : ℝ`, `minimaxRevenue m μ d` is nonnegative. -/
theorem minimaxRevenue_nonneg (m : ℕ) (μ d : ℝ) : 0 ≤ minimaxRevenue m μ d := by
  rw [minimaxRevenue_def]
  exact Real.iInf_nonneg fun P ↦ iSup_truthfulRevenue_div_nonneg P.2

/-- For any product law `P ∈ meanMadProdSet m μ d`, `minimaxRevenue m μ d` is bounded above by
`⨆ A : truthfulSet m, expectedRevenue A.1 P / m`. -/
theorem minimaxRevenue_le_of_mem_meanMadProd {m : ℕ} {μ d : ℝ} {P : Fin m → Measure ℝ}
    (hP : P ∈ meanMadProdSet m μ d) :
    minimaxRevenue m μ d ≤ ⨆ A : truthfulSet m, expectedRevenue A.1 P / m := by
  rw [minimaxRevenue_def]
  exact ciInf_le (bddBelow_minimaxInner m μ d) ⟨P, hP⟩

private instance instNonemptyTruthfulSet (m : ℕ) : Nonempty (truthfulSet m) :=
  ⟨⟨bundlingMechanism m 0, bundlingMechanism_isTruthful m 0⟩⟩

private lemma iSup_truthfulRevenue_div_eq_optRevenue_div {m : ℕ} {μ d : ℝ}
    {P : Fin m → Measure ℝ} (hP : P ∈ meanMadProdSet m μ d) :
    (⨆ A : truthfulSet m, expectedRevenue A.1 P / m) = optRevenue m P / m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, div_zero]
    exact ciSup_const
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hrange :
        Set.range (fun A : truthfulSet m ↦ expectedRevenue A.1 P) =
          {r : ℝ | ∃ A : DirectMechanism m, IsTruthful A ∧ r = expectedRevenue A P} := by
      ext r
      simp [Set.mem_range, mem_truthfulSet_iff, eq_comm]
    have hbdd : BddAbove (Set.range fun A : truthfulSet m ↦ expectedRevenue A.1 P) := by
      rw [hrange]
      exact bddAbove_truthfulRevenue hP
    have hopt_eq : optRevenue m P = ⨆ A : truthfulSet m, expectedRevenue A.1 P := by
      rw [optRevenue_def, ← hrange, sSup_range]
    rw [hopt_eq]
    refine le_antisymm ?_ ?_
    · exact ciSup_le fun A ↦ div_le_div_of_nonneg_right (le_ciSup hbdd A) hm_pos.le
    · rw [div_le_iff₀ hm_pos]
      refine ciSup_le fun A ↦ ?_
      have hA : expectedRevenue A.1 P / m ≤ ⨆ B : truthfulSet m, expectedRevenue B.1 P / m :=
        le_ciSup (bddAbove_truthfulRevenue_div hP) A
      exact (div_le_iff₀ hm_pos).mp hA

/-- For `1 ≤ m` and `0 ≤ d < 2 * μ`, `minimaxRevenue m μ d` is at most the mean `μ`. -/
theorem minimaxRevenue_le_mean {m : ℕ} (hm : 1 ≤ m) {μ d : ℝ} (hd : 0 ≤ d)
    (hd_lt : d < 2 * μ) :
    minimaxRevenue m μ d ≤ μ := by
  have hμ : 0 < μ := by linarith
  obtain ⟨P, hP⟩ := (nonempty_meanMadProdSet_iff hm hμ).mpr ⟨hd, hd_lt⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsup_le : (⨆ A : truthfulSet m, expectedRevenue A.1 P / m) ≤ μ := by
    refine ciSup_le fun A ↦ ?_
    rw [div_le_iff₀ hm_pos]
    calc
      expectedRevenue A.1 P ≤ (m : ℝ) * μ := expectedRevenue_le_mul_mean A.2 hP
      _ = μ * (m : ℝ) := mul_comm _ _
  exact (minimaxRevenue_le_of_mem_meanMadProd hP).trans hsup_le

/-- Equivalence between `minimaxRevenue m μ d` and the infimum of normalized full-information
optimal revenue `⨅ P : meanMadProdSet m μ d, optRevenue m P.1 / m`. -/
theorem minimaxRevenue_eq_sInf_optRevenue (m : ℕ) (μ d : ℝ) :
    minimaxRevenue m μ d = ⨅ P : meanMadProdSet m μ d, optRevenue m P.1 / m := by
  rw [minimaxRevenue_def]
  refine congrArg iInf (funext fun P ↦ ?_)
  exact iSup_truthfulRevenue_div_eq_optRevenue_div P.2

end MinimaxObjective

/-! ### Adversarial (N + 1)-Point Mean–MAD Distribution Family -/

section AdversarialDistribution

/-- Left atom probability `α(m) = 1 - ((N * m) ^ (m + 1) * exp m)⁻¹` of the `(N + 1)`-point
adversarial distribution (`\eqref{def:wcd}`). -/
noncomputable def wcdAlpha (m N : ℕ) : ℝ :=
  1 - ((N * m : ℝ) ^ (m + 1) * Real.exp m)⁻¹

/-- Unfolding formula for `Papers.arxiv_2510_04343.wcdAlpha`. -/
lemma wcdAlpha_def (m N : ℕ) :
    wcdAlpha m N = 1 - ((N * m : ℝ) ^ (m + 1) * Real.exp m)⁻¹ :=
  rfl

/-- Exact formula for `1 - wcdAlpha m N`. -/
lemma one_sub_wcdAlpha_eq (m N : ℕ) :
    1 - wcdAlpha m N = ((N * m : ℝ) ^ (m + 1) * Real.exp m)⁻¹ := by
  rw [wcdAlpha_def, sub_sub_cancel]

/-- Strict positivity of `1 - wcdAlpha m N` for `1 ≤ N` and `1 ≤ m`. -/
lemma one_sub_wcdAlpha_pos {m N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    0 < 1 - wcdAlpha m N := by
  rw [one_sub_wcdAlpha_eq]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  positivity

/-- Inverse-square upper bound `1 - wcdAlpha m N ≤ (m ^ 2)⁻¹` for `1 ≤ N` and `2 ≤ m`. -/
lemma one_sub_wcdAlpha_le_inv_sq {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) :
    1 - wcdAlpha m N ≤ ((m : ℝ) ^ 2)⁻¹ := by
  rw [one_sub_wcdAlpha_eq]
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hm_le_Nm : (m : ℝ) ≤ (N * m : ℝ) := by nlinarith
  have hpow1 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ (m + 1) :=
    pow_le_pow_right₀ hm1 (by omega)
  have hpow2 : (m : ℝ) ^ (m + 1) ≤ (N * m : ℝ) ^ (m + 1) :=
    pow_le_pow_left₀ hm_pos.le hm_le_Nm (m + 1)
  have hexp : (1 : ℝ) ≤ Real.exp m := Real.one_le_exp (Nat.cast_nonneg m)
  have hden : (m : ℝ) ^ 2 ≤ (N * m : ℝ) ^ (m + 1) * Real.exp m := by
    calc
      (m : ℝ) ^ 2 ≤ (N * m : ℝ) ^ (m + 1) := hpow1.trans hpow2
      _ = (N * m : ℝ) ^ (m + 1) * 1 := (mul_one _).symm
      _ ≤ (N * m : ℝ) ^ (m + 1) * Real.exp m :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
  exact inv_anti₀ (by positivity) hden

/-- Strict positivity `0 < wcdAlpha m N` for `1 ≤ N` and `2 ≤ m`. -/
lemma wcdAlpha_pos {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) :
    0 < wcdAlpha m N := by
  have h1 : 1 - wcdAlpha m N ≤ ((m : ℝ) ^ 2)⁻¹ := one_sub_wcdAlpha_le_inv_sq hN hm
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hinv : ((m : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- Nonnegativity `0 ≤ wcdAlpha m N` for `1 ≤ N` and `2 ≤ m`. -/
lemma wcdAlpha_nonneg {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) :
    0 ≤ wcdAlpha m N :=
  (wcdAlpha_pos hN hm).le

/-- Strict upper bound `wcdAlpha m N < 1` for `1 ≤ N` and `1 ≤ m`. -/
lemma wcdAlpha_lt_one {m N : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    wcdAlpha m N < 1 := by
  linarith [one_sub_wcdAlpha_pos hN hm]

/-- As `m → ∞` with `1 ≤ N`, `wcdAlpha m N` converges to `1`. -/
theorem tendsto_wcdAlpha (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (fun m : ℕ ↦ wcdAlpha m N) atTop (nhds 1) := by
  have hzero : Tendsto (fun m : ℕ ↦ 1 - wcdAlpha m N) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_
      ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).comp
        tendsto_natCast_atTop_atTop)
    · filter_upwards [eventually_ge_atTop 1] with m hm
      exact (one_sub_wcdAlpha_pos hN hm).le
    · filter_upwards [eventually_ge_atTop 2] with m hm
      exact one_sub_wcdAlpha_le_inv_sq hN hm
  have hsub : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (1 - wcdAlpha m N)) atTop (nhds ((1 : ℝ) - 0)) :=
    tendsto_const_nhds.sub hzero
  simpa using hsub

/-- For `1 ≤ N`, `0 < μ`, and `d < 2 * μ`, eventually `d / (2 * μ) ≤ wcdAlpha m N` as `m → ∞`. -/
theorem eventually_div_le_wcdAlpha (N : ℕ) (hN : 1 ≤ N) {μ d : ℝ} (hμ : 0 < μ)
    (hd_lt : d < 2 * μ) :
    ∀ᶠ m : ℕ in atTop, d / (2 * μ) ≤ wcdAlpha m N := by
  have hlt : d / (2 * μ) < 1 := (div_lt_one (by positivity)).mpr hd_lt
  exact (tendsto_wcdAlpha N hN).eventually (Ici_mem_nhds hlt)

/-- Support points `x_0, x_1, ..., x_N` of the `(N + 1)`-point adversarial distribution
(`\eqref{def:wcd}`), indexed by `k : Fin (N + 1)`. -/
noncomputable def wcdPoint (m N : ℕ) (μ d : ℝ) (k : Fin (N + 1)) : ℝ :=
  if k = 0 then μ - d / (2 * wcdAlpha m N)
  else μ + (d / (2 * N)) *
    (((m : ℝ) ^ N - 1) / (((m : ℝ) - 1) * (m : ℝ) ^ (N - k.val) * (1 - wcdAlpha m N)))

/-- Unfolding formula for `Papers.arxiv_2510_04343.wcdPoint`. -/
lemma wcdPoint_def (m N : ℕ) (μ d : ℝ) (k : Fin (N + 1)) :
    wcdPoint m N μ d k =
      if k = 0 then μ - d / (2 * wcdAlpha m N)
      else μ + (d / (2 * N)) *
        (((m : ℝ) ^ N - 1) / (((m : ℝ) - 1) * (m : ℝ) ^ (N - k.val) * (1 - wcdAlpha m N))) :=
  rfl

/-- Evaluation of `wcdPoint` at index `0`. -/
@[simp, grind =]
theorem wcdPoint_zero (m N : ℕ) (μ d : ℝ) :
    wcdPoint m N μ d 0 = μ - d / (2 * wcdAlpha m N) := by
  simp [wcdPoint_def]

/-- Evaluation of `wcdPoint` at successor index `n.succ`. -/
@[simp, grind =]
theorem wcdPoint_succ (m N : ℕ) (μ d : ℝ) (n : Fin N) :
    wcdPoint m N μ d n.succ =
      μ + (d / (2 * N)) *
        (((m : ℝ) ^ N - 1) / (((m : ℝ) - 1) * (m : ℝ) ^ (N - 1 - n.val) * (1 - wcdAlpha m N))) := by
  rw [wcdPoint_def]
  split_ifs with h
  · exact absurd h (Fin.succ_ne_zero n)
  · have hsub : N - (n.succ : ℕ) = N - 1 - n.val := by
      simp only [Fin.val_succ]
      omega
    rw [hsub]

/-- Probability weights `w_0, w_1, ..., w_N` of the `(N + 1)`-point adversarial distribution
(`\eqref{def:wcd}`), indexed by `k : Fin (N + 1)`. -/
noncomputable def wcdWeight (m N : ℕ) (k : Fin (N + 1)) : ℝ :=
  if k = 0 then wcdAlpha m N
  else (((m : ℝ) - 1) * (m : ℝ) ^ (N - k.val) / ((m : ℝ) ^ N - 1)) * (1 - wcdAlpha m N)

/-- Unfolding formula for `Papers.arxiv_2510_04343.wcdWeight`. -/
lemma wcdWeight_def (m N : ℕ) (k : Fin (N + 1)) :
    wcdWeight m N k =
      if k = 0 then wcdAlpha m N
      else (((m : ℝ) - 1) * (m : ℝ) ^ (N - k.val) / ((m : ℝ) ^ N - 1)) * (1 - wcdAlpha m N) :=
  rfl

/-- Evaluation of `wcdWeight` at index `0`. -/
@[simp, grind =]
theorem wcdWeight_zero (m N : ℕ) : wcdWeight m N 0 = wcdAlpha m N := by
  simp [wcdWeight_def]

/-- Evaluation of `wcdWeight` at successor index `n.succ`. -/
@[simp, grind =]
theorem wcdWeight_succ (m N : ℕ) (n : Fin N) :
    wcdWeight m N n.succ =
      (((m : ℝ) - 1) * (m : ℝ) ^ (N - 1 - n.val) / ((m : ℝ) ^ N - 1)) * (1 - wcdAlpha m N) := by
  rw [wcdWeight_def]
  split_ifs with h
  · exact absurd h (Fin.succ_ne_zero n)
  · have hsub : N - (n.succ : ℕ) = N - 1 - n.val := by
      simp only [Fin.val_succ]
      omega
    rw [hsub]

/-- Nonnegativity of `wcdWeight m N k` for `1 ≤ N` and `2 ≤ m`. -/
lemma wcdWeight_nonneg {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) (k : Fin (N + 1)) :
    0 ≤ wcdWeight m N k := by
  induction k using Fin.cases with
  | zero =>
    rw [wcdWeight_zero]
    exact wcdAlpha_nonneg hN hm
  | succ n =>
    rw [wcdWeight_succ]
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hmN : (0 : ℝ) < (m : ℝ) ^ N - 1 := by
      have : (1 : ℝ) < (m : ℝ) ^ N := one_lt_pow₀ (by exact_mod_cast (by omega : 1 < m)) (by omega)
      linarith
    have h1α : 0 ≤ 1 - wcdAlpha m N := (one_sub_wcdAlpha_pos hN (by omega)).le
    positivity

/-- Sum of positive-atom weights `∑ n : Fin N, wcdWeight m N n.succ = 1 - wcdAlpha m N`. -/
lemma sum_wcdWeight_succ {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) :
    ∑ n : Fin N, wcdWeight m N n.succ = 1 - wcdAlpha m N := by
  simp_rw [wcdWeight_succ]
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hmN : (m : ℝ) ^ N - 1 ≠ 0 := by
    have : (1 : ℝ) < (m : ℝ) ^ N := one_lt_pow₀ (by exact_mod_cast (by omega : 1 < m)) (by omega)
    linarith
  have hfactor :
      (∑ n : Fin N,
        (((m : ℝ) - 1) * (m : ℝ) ^ (N - 1 - n.val) / ((m : ℝ) ^ N - 1)) * (1 - wcdAlpha m N)) =
        (((m : ℝ) - 1) / ((m : ℝ) ^ N - 1) * (1 - wcdAlpha m N)) *
          ∑ n : Fin N, (m : ℝ) ^ (N - 1 - n.val) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have hgeom : ∑ n : Fin N, (m : ℝ) ^ (N - 1 - n.val) = ((m : ℝ) ^ N - 1) / ((m : ℝ) - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (m : ℝ) ^ (N - 1 - k)) N,
      Finset.sum_range_reflect (fun k ↦ (m : ℝ) ^ k) N]
    exact (eq_div_iff hm1).mpr (geom_sum_mul (m : ℝ) N)
  rw [hfactor, hgeom]
  field_simp [hm1, hmN]

/-- Total probability weight sum `∑ k : Fin (N + 1), wcdWeight m N k = 1`. -/
lemma sum_wcdWeight {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) :
    ∑ k : Fin (N + 1), wcdWeight m N k = 1 := by
  rw [Fin.sum_univ_succ, wcdWeight_zero, sum_wcdWeight_succ hN hm]
  ring

/-- Upper bound `wcdWeight m N n.succ ≤ 1 - wcdAlpha m N`. -/
lemma wcdWeight_succ_le {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) (n : Fin N) :
    wcdWeight m N n.succ ≤ 1 - wcdAlpha m N := by
  rw [← sum_wcdWeight_succ hN hm]
  exact Finset.single_le_sum (fun j _ ↦ wcdWeight_nonneg hN hm j.succ) (Finset.mem_univ n)

/-- Unit upper bound `wcdWeight m N k ≤ 1`. -/
lemma wcdWeight_le_one {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) (k : Fin (N + 1)) :
    wcdWeight m N k ≤ 1 := by
  rw [← sum_wcdWeight hN hm]
  exact Finset.single_le_sum (fun j _ ↦ wcdWeight_nonneg hN hm j) (Finset.mem_univ k)

/-- Product identity for positive atoms `n.succ` of `wcdProbMeasure`. -/
lemma wcdPoint_mul_wcdWeight_succ {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    (μ d : ℝ) (n : Fin N) :
    wcdPoint m N μ d n.succ * wcdWeight m N n.succ = μ * wcdWeight m N n.succ + d / (2 * N) := by
  rw [wcdPoint_succ, wcdWeight_succ]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hmN : (m : ℝ) ^ N - 1 ≠ 0 := by
    have : (1 : ℝ) < (m : ℝ) ^ N := one_lt_pow₀ (by exact_mod_cast (by omega : 1 < m)) (by omega)
    linarith
  have h1α : 1 - wcdAlpha m N ≠ 0 := (one_sub_wcdAlpha_pos hN (by omega)).ne'
  field_simp [hN0, hm0, hm1, hmN, h1α]

/-- Adversarial `(N + 1)`-point probability measure `ℙ_N` on `ℝ` (`\eqref{def:wcd}`), constructed
via `ProbabilityTheory.finsetWeightMeasure` and `@Measure.map`. -/
noncomputable def wcdProbMeasure (m N : ℕ) (μ d : ℝ) : Measure ℝ :=
  let p : Fin (N + 1) → ℝ := fun k ↦
    if 1 ≤ N ∧ 2 ≤ m then wcdWeight m N k else if k = 0 then 1 else 0
  let hp_nn : ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))), 0 ≤ p k := by
    intro k _
    dsimp only [p]
    split_ifs with h
    · exact wcdWeight_nonneg h.1 h.2 k
    · exact zero_le_one
    · exact le_rfl
  let hp_sum : ∑ k ∈ (Finset.univ : Finset (Fin (N + 1))), p k = 1 := by
    by_cases h : 1 ≤ N ∧ 2 ≤ m
    · simp [p, h, sum_wcdWeight]
    · simp [p, h]
  @Measure.map (Finset.univ : Finset (Fin (N + 1))) ℝ ⊤ Real.measurableSpace
    (fun k ↦ wcdPoint m N μ d k.1) (finsetWeightMeasure Finset.univ p hp_nn hp_sum)

/-- Unfolding formula for `Papers.arxiv_2510_04343.wcdProbMeasure`. -/
lemma wcdProbMeasure_def (m N : ℕ) (μ d : ℝ) :
    wcdProbMeasure m N μ d =
      let p : Fin (N + 1) → ℝ := fun k ↦
        if 1 ≤ N ∧ 2 ≤ m then wcdWeight m N k else if k = 0 then 1 else 0
      let hp_nn : ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))), 0 ≤ p k := by
        intro k _
        dsimp only [p]
        split_ifs with h
        · exact wcdWeight_nonneg h.1 h.2 k
        · exact zero_le_one
        · exact le_rfl
      let hp_sum : ∑ k ∈ (Finset.univ : Finset (Fin (N + 1))), p k = 1 := by
        by_cases h : 1 ≤ N ∧ 2 ≤ m
        · simp [p, h, sum_wcdWeight]
        · simp [p, h]
      @Measure.map (Finset.univ : Finset (Fin (N + 1))) ℝ ⊤ Real.measurableSpace
        (fun k ↦ wcdPoint m N μ d k.1) (finsetWeightMeasure Finset.univ p hp_nn hp_sum) :=
  rfl

private noncomputable def wcdFinMeasure (m N : ℕ) : Measure (Fin (N + 1)) :=
  let p : Fin (N + 1) → ℝ := fun k ↦
    if 1 ≤ N ∧ 2 ≤ m then wcdWeight m N k else if k = 0 then 1 else 0
  let hp_nn : ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))), 0 ≤ p k := by
    intro k _
    dsimp only [p]
    split_ifs with h
    · exact wcdWeight_nonneg h.1 h.2 k
    · exact zero_le_one
    · exact le_rfl
  let hp_sum : ∑ k ∈ (Finset.univ : Finset (Fin (N + 1))), p k = 1 := by
    by_cases h : 1 ≤ N ∧ 2 ≤ m
    · simp [p, h, sum_wcdWeight]
    · simp [p, h]
  @Measure.map (Finset.univ : Finset (Fin (N + 1))) (Fin (N + 1)) ⊤ _ Subtype.val
    (finsetWeightMeasure Finset.univ p hp_nn hp_sum)

private instance instIsProbabilityMeasureWcdFinMeasure (m N : ℕ) :
    IsProbabilityMeasure (wcdFinMeasure m N) := by
  refine ⟨?_⟩
  rw [wcdFinMeasure]
  rw [@Measure.map_apply (Finset.univ : Finset (Fin (N + 1))) (Fin (N + 1)) ⊤ _
    (finsetWeightMeasure Finset.univ _ _ _)
    Subtype.val (fun _ _ ↦ trivial) Set.univ MeasurableSet.univ, Set.preimage_univ]
  exact measure_univ (m0 := ⊤)

private lemma wcdProbMeasure_eq_map_fin (m N : ℕ) (μ d : ℝ) :
    wcdProbMeasure m N μ d = Measure.map (wcdPoint m N μ d) (wcdFinMeasure m N) := by
  rw [wcdProbMeasure_def, wcdFinMeasure]
  dsimp only
  rw [@Measure.map_map (Finset.univ : Finset (Fin (N + 1))) (Fin (N + 1)) ℝ ⊤ _ _
    (finsetWeightMeasure Finset.univ _ _ _)
    (wcdPoint m N μ d) Subtype.val (Measurable.of_discrete) (fun _ _ ↦ trivial)]
  rfl

/-- `Papers.arxiv_2510_04343.wcdProbMeasure m N μ d` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_wcdProbMeasure (m N : ℕ) (μ d : ℝ) :
    IsProbabilityMeasure (wcdProbMeasure m N μ d) := by
  rw [wcdProbMeasure_eq_map_fin]
  refine ⟨?_⟩
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- Typeclass instance registering `wcdProbMeasure m N μ d` as a probability measure. -/
instance instIsProbabilityMeasureWcdProbMeasure (m N : ℕ) (μ d : ℝ) :
    IsProbabilityMeasure (wcdProbMeasure m N μ d) :=
  isProbabilityMeasure_wcdProbMeasure m N μ d

private lemma stronglyMeasurable_indicator_finset {E : Type*} [NormedAddCommGroup E]
    (S : Finset ℝ) (f : ℝ → E) :
    StronglyMeasurable (fun x : ℝ ↦ if x ∈ S then f x else 0) := by
  induction S using Finset.induction_on with
  | empty =>
    simpa using (stronglyMeasurable_const : StronglyMeasurable (fun _ : ℝ ↦ (0 : E)))
  | @insert a s ha ih =>
    have heq : (fun x : ℝ ↦ if x ∈ insert a s then f x else 0) =
        fun x : ℝ ↦ if x = a then f a else if x ∈ s then f x else 0 := by
      ext x
      by_cases hxa : x = a
      · subst hxa
        simp
      · simp [hxa]
    rw [heq]
    exact StronglyMeasurable.ite (measurableSet_singleton a) stronglyMeasurable_const ih

private lemma aestronglyMeasurable_wcdProbMeasure {E : Type*} [NormedAddCommGroup E]
    (m N : ℕ) (μ d : ℝ) (f : ℝ → E) :
    AEStronglyMeasurable f (wcdProbMeasure m N μ d) := by
  let S : Finset ℝ := Finset.univ.image (wcdPoint m N μ d)
  let g : ℝ → E := fun x ↦ if x ∈ S then f x else 0
  have hg : StronglyMeasurable g := stronglyMeasurable_indicator_finset S f
  have hnull : wcdProbMeasure m N μ d (S : Set ℝ)ᶜ = 0 := by
    rw [wcdProbMeasure_eq_map_fin,
      Measure.map_apply Measurable.of_discrete S.measurableSet.compl]
    have hempty : (wcdPoint m N μ d ⁻¹' (S : Set ℝ)ᶜ) = ∅ := by
      ext k
      simp [S]
    rw [hempty, measure_empty]
  have hae : f =ᵐ[wcdProbMeasure m N μ d] g := by
    rw [eventuallyEq_iff_exists_mem]
    refine ⟨(S : Set ℝ), mem_ae_iff.mpr hnull, fun x hx ↦ ?_⟩
    have hx' : x ∈ S := hx
    simp [g, hx']
  exact hg.aestronglyMeasurable.congr hae.symm

/-- Every function `f : ℝ → E` into a normed group is integrable with respect to
`Papers.arxiv_2510_04343.wcdProbMeasure m N μ d`. -/
theorem integrable_wcdProbMeasure {E : Type*} [NormedAddCommGroup E]
    (m N : ℕ) (μ d : ℝ) (f : ℝ → E) :
    Integrable f (wcdProbMeasure m N μ d) := by
  have hfm := aestronglyMeasurable_wcdProbMeasure m N μ d f
  rw [wcdProbMeasure_eq_map_fin] at hfm ⊢
  rw [integrable_map_measure hfm Measurable.of_discrete.aemeasurable]
  exact Integrable.of_finite

private lemma integral_wcdFinMeasure {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) (g : Fin (N + 1) → ℝ) :
    ∫ k, g k ∂(wcdFinMeasure m N) = ∑ k : Fin (N + 1), wcdWeight m N k * g k := by
  rw [wcdFinMeasure]
  rw [integral_map (m := ⊤) (Measurable.aemeasurable (m := ⊤) (fun _ _ ↦ trivial))
      (Measurable.of_discrete.aestronglyMeasurable),
    integral_finsetWeightMeasure Finset.univ _ _ _ g]
  simp [hN, hm]

/-- Explicit integration formula under `Papers.arxiv_2510_04343.wcdProbMeasure m N μ d` for
`1 ≤ N` and `2 ≤ m`. -/
theorem integral_wcdProbMeasure {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) (μ d : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(wcdProbMeasure m N μ d) =
      ∑ k : Fin (N + 1), wcdWeight m N k * f (wcdPoint m N μ d k) := by
  have hfm := aestronglyMeasurable_wcdProbMeasure m N μ d f
  rw [wcdProbMeasure_eq_map_fin] at hfm ⊢
  rw [integral_map Measurable.of_discrete.aemeasurable hfm,
    integral_wcdFinMeasure hN hm (fun k ↦ f (wcdPoint m N μ d k))]

/-- For `1 ≤ N`, `2 ≤ m`, and `0 < d`, `wcdPoint m N μ d 0 < μ`. -/
lemma wcdPoint_zero_lt_mean {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {μ d : ℝ} (hd : 0 < d) :
    wcdPoint m N μ d 0 < μ := by
  rw [wcdPoint_zero]
  have hα_pos : 0 < wcdAlpha m N := wcdAlpha_pos hN hm
  have hdiv : 0 < d / (2 * wcdAlpha m N) := div_pos hd (by positivity)
  linarith

/-- For `1 ≤ N`, `2 ≤ m`, and `0 ≤ d`, `wcdPoint m N μ d 0 ≤ μ - d / 2`. -/
lemma wcdPoint_zero_le {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {μ d : ℝ} (hd : 0 ≤ d) :
    wcdPoint m N μ d 0 ≤ μ - d / 2 := by
  rw [wcdPoint_zero]
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp
  · have hα_pos : 0 < wcdAlpha m N := wcdAlpha_pos hN hm
    have hα_lt : wcdAlpha m N < 1 := wcdAlpha_lt_one hN (by omega)
    have hdiv : d / 2 ≤ d / (2 * wcdAlpha m N) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith

/-- Nonnegativity of `wcdPoint m N μ d 0` when `d / (2 * μ) ≤ wcdAlpha m N`. -/
lemma wcdPoint_zero_nonneg {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (hα : d / (2 * μ) ≤ wcdAlpha m N) :
    0 ≤ wcdPoint m N μ d 0 := by
  rw [wcdPoint_zero, sub_nonneg]
  have hμ : 0 < μ := by linarith
  have hα_pos : 0 < wcdAlpha m N := wcdAlpha_pos hN hm
  rw [div_le_iff₀ (by positivity)]
  have h1 : d ≤ wcdAlpha m N * (2 * μ) := (div_le_iff₀ (by positivity)).mp hα
  linarith

/-- Every positive-atom point satisfies `μ ≤ wcdPoint m N μ d n.succ`. -/
lemma mean_le_wcdPoint_succ {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {μ d : ℝ} (hd : 0 ≤ d) (n : Fin N) :
    μ ≤ wcdPoint m N μ d n.succ := by
  rw [wcdPoint_succ, le_add_iff_nonneg_right]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hmN : (0 : ℝ) < (m : ℝ) ^ N - 1 := by
    have : (1 : ℝ) < (m : ℝ) ^ N := one_lt_pow₀ (by exact_mod_cast (by omega : 1 < m)) (by omega)
    linarith
  have h1α : 0 < 1 - wcdAlpha m N := one_sub_wcdAlpha_pos hN (by omega)
  positivity

/-- Nonnegativity of all support points `wcdPoint m N μ d k`. -/
lemma wcdPoint_nonneg {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (hα : d / (2 * μ) ≤ wcdAlpha m N)
    (k : Fin (N + 1)) :
    0 ≤ wcdPoint m N μ d k := by
  have hμ : 0 < μ := by linarith
  induction k using Fin.cases with
  | zero => exact wcdPoint_zero_nonneg hN hm hd hd_lt hα
  | succ n => exact hμ.le.trans (mean_le_wcdPoint_succ hN hm hd n)

/-- Monotonicity of `wcdPoint m N μ d` in the atom index `k : Fin (N + 1)`. -/
theorem wcdPoint_monotone {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {μ d : ℝ} (hd : 0 ≤ d) :
    Monotone (wcdPoint m N μ d) := by
  intro a b hab
  have h0_le_μ : wcdPoint m N μ d 0 ≤ μ := by
    rcases eq_or_lt_of_le hd with rfl | hd_pos
    · simp
    · exact (wcdPoint_zero_lt_mean hN hm hd_pos).le
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => exact le_rfl
    | succ n => exact h0_le_μ.trans (mean_le_wcdPoint_succ hN hm hd n)
  | succ n₁ =>
    induction b using Fin.cases with
    | zero => exact absurd hab (Fin.succ_pos n₁).not_ge
    | succ n₂ =>
      have hn : n₁ ≤ n₂ := Fin.succ_le_succ_iff.mp hab
      rw [wcdPoint_succ, wcdPoint_succ, add_le_add_iff_left]
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have hm1_le : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      have hmN_pos : (0 : ℝ) < (m : ℝ) ^ N - 1 := by
        have : (1 : ℝ) < (m : ℝ) ^ N :=
          one_lt_pow₀ (by exact_mod_cast (by omega : 1 < m)) (by omega)
        linarith
      have h1α_pos : 0 < 1 - wcdAlpha m N := one_sub_wcdAlpha_pos hN (by omega)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hexp_le : N - 1 - n₂.val ≤ N - 1 - n₁.val := by
        have : n₁.val ≤ n₂.val := hn
        omega
      have hpow_le : (m : ℝ) ^ (N - 1 - n₂.val) ≤ (m : ℝ) ^ (N - 1 - n₁.val) :=
        pow_le_pow_right₀ hm1_le hexp_le
      have hden_le :
          ((m : ℝ) - 1) * (m : ℝ) ^ (N - 1 - n₂.val) * (1 - wcdAlpha m N) ≤
            ((m : ℝ) - 1) * (m : ℝ) ^ (N - 1 - n₁.val) * (1 - wcdAlpha m N) := by
        gcongr
      exact div_le_div_of_nonneg_left hmN_pos.le (by positivity) hden_le

/-- Strict monotonicity of `wcdPoint m N μ d` in `k : Fin (N + 1)` when `0 < d`. -/
theorem wcdPoint_strictMono {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {μ d : ℝ} (hd : 0 < d) :
    StrictMono (wcdPoint m N μ d) := by
  intro a b hab
  have h0_lt_μ : wcdPoint m N μ d 0 < μ := wcdPoint_zero_lt_mean hN hm hd
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => exact absurd hab (lt_irrefl 0)
    | succ n => exact h0_lt_μ.trans_le (mean_le_wcdPoint_succ hN hm hd.le n)
  | succ n₁ =>
    induction b using Fin.cases with
    | zero => exact absurd hab (Fin.succ_pos n₁).not_gt
    | succ n₂ =>
      have hn : n₁ < n₂ := Fin.succ_lt_succ_iff.mp hab
      rw [wcdPoint_succ, wcdPoint_succ, add_lt_add_iff_left]
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have hm1_lt : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
      have hmN_pos : (0 : ℝ) < (m : ℝ) ^ N - 1 := by
        have : (1 : ℝ) < (m : ℝ) ^ N := one_lt_pow₀ hm1_lt (by omega)
        linarith
      have h1α_pos : 0 < 1 - wcdAlpha m N := one_sub_wcdAlpha_pos hN (by omega)
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      have hexp_lt : N - 1 - n₂.val < N - 1 - n₁.val := by
        have : n₁.val < n₂.val := hn
        have : n₂.val < N := n₂.isLt
        omega
      have hpow_lt : (m : ℝ) ^ (N - 1 - n₂.val) < (m : ℝ) ^ (N - 1 - n₁.val) :=
        pow_lt_pow_right₀ hm1_lt hexp_lt
      have hden_pos : 0 < ((m : ℝ) - 1) * (m : ℝ) ^ (N - 1 - n₂.val) * (1 - wcdAlpha m N) := by
        positivity
      have hden_lt :
          ((m : ℝ) - 1) * (m : ℝ) ^ (N - 1 - n₂.val) * (1 - wcdAlpha m N) <
            ((m : ℝ) - 1) * (m : ℝ) ^ (N - 1 - n₁.val) * (1 - wcdAlpha m N) := by
        gcongr
      exact div_lt_div_of_pos_left hmN_pos hden_pos hden_lt

/-- For `1 ≤ N`, `2 ≤ m`, `0 ≤ d < 2 * μ`, and `d / (2 * μ) ≤ wcdAlpha m N`, the adversarial
measure `wcdProbMeasure m N μ d` belongs to `ProbabilityTheory.meanMadAmbiguitySet μ d`. -/
theorem wcdProbMeasure_mem_meanMadAmbiguitySet {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (hα : d / (2 * μ) ≤ wcdAlpha m N) :
    wcdProbMeasure m N μ d ∈ ProbabilityTheory.meanMadAmbiguitySet μ d := by
  have hα_pos : 0 < wcdAlpha m N := wcdAlpha_pos hN hm
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨isProbabilityMeasure_wcdProbMeasure m N μ d,
    integrable_wcdProbMeasure m N μ d id, ?_, ?_, ?_⟩
  · rw [wcdProbMeasure_eq_map_fin, ae_map_iff Measurable.of_discrete.aemeasurable measurableSet_Ici]
    exact ae_of_all _ fun k ↦ wcdPoint_nonneg hN hm hd hd_lt hα k
  · rw [integral_wcdProbMeasure hN hm μ d (fun x : ℝ ↦ x), Fin.sum_univ_succ]
    simp_rw [mul_comm (wcdWeight m N _) (wcdPoint m N μ d _), wcdPoint_mul_wcdWeight_succ hN hm]
    rw [wcdPoint_zero, wcdWeight_zero, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_wcdWeight_succ hN hm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hα_pos.ne', hN0]
    ring
  · rw [integral_wcdProbMeasure hN hm μ d (fun x ↦ |x - μ|), Fin.sum_univ_succ]
    have h0_le : wcdPoint m N μ d 0 ≤ μ := by
      rcases eq_or_lt_of_le hd with rfl | hd_pos
      · simp
      · exact (wcdPoint_zero_lt_mean hN hm hd_pos).le
    have habs0 : |wcdPoint m N μ d 0 - μ| = d / (2 * wcdAlpha m N) := by
      rw [abs_of_nonpos (sub_nonpos.mpr h0_le), wcdPoint_zero]
      ring
    have habs_succ : ∀ n : Fin N,
        wcdWeight m N n.succ * |wcdPoint m N μ d n.succ - μ| = d / (2 * N) := by
      intro n
      have hge := mean_le_wcdPoint_succ (μ := μ) hN hm hd n
      rw [abs_of_nonneg (sub_nonneg.mpr hge), mul_sub,
        mul_comm (wcdWeight m N n.succ) (wcdPoint m N μ d n.succ),
        wcdPoint_mul_wcdWeight_succ hN hm, mul_comm (wcdWeight m N n.succ) μ]
      ring
    rw [habs0, wcdWeight_zero]
    simp_rw [habs_succ]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hα_pos.ne', hN0]
    ring

/-- Independent and identically distributed `m`-fold product tuple `ℙ_N^m` of the `(N + 1)`-point
adversarial distribution `wcdProbMeasure m N μ d`. -/
noncomputable def wcdProdMeasure (m N : ℕ) (μ d : ℝ) : Fin m → Measure ℝ :=
  fun _ ↦ wcdProbMeasure m N μ d

/-- Unfolding formula for `Papers.arxiv_2510_04343.wcdProdMeasure`. -/
lemma wcdProdMeasure_def (m N : ℕ) (μ d : ℝ) :
    wcdProdMeasure m N μ d = fun _ ↦ wcdProbMeasure m N μ d :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2510_04343.wcdProdMeasure`. -/
@[simp, grind =]
theorem wcdProdMeasure_apply (m N : ℕ) (μ d : ℝ) (i : Fin m) :
    wcdProdMeasure m N μ d i = wcdProbMeasure m N μ d :=
  rfl

/-- Each coordinate of `Papers.arxiv_2510_04343.wcdProdMeasure m N μ d` is a Borel probability
measure on `ℝ`. -/
instance instIsProbabilityMeasureWcdProdMeasure (m N : ℕ) (μ d : ℝ) (i : Fin m) :
    IsProbabilityMeasure (wcdProdMeasure m N μ d i) :=
  instIsProbabilityMeasureWcdProbMeasure m N μ d

/-- For `1 ≤ N`, `2 ≤ m`, `0 ≤ d < 2 * μ`, and `d / (2 * μ) ≤ wcdAlpha m N`, the adversarial
product measure `wcdProdMeasure m N μ d` belongs to `meanMadProdSet m μ d`. -/
theorem wcdProdMeasure_mem_meanMadProdSet {m N : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {μ d : ℝ} (hd : 0 ≤ d) (hd_lt : d < 2 * μ) (hα : d / (2 * μ) ≤ wcdAlpha m N) :
    wcdProdMeasure m N μ d ∈ meanMadProdSet m μ d :=
  fun _ ↦ wcdProbMeasure_mem_meanMadAmbiguitySet hN hm hd hd_lt hα

end AdversarialDistribution

end Papers.arxiv_2510_04343

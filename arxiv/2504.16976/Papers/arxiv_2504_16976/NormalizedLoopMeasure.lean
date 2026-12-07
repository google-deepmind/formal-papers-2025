module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Le Jan, "Loop clusters on complete
   graphs", arXiv:2504.16976 (v2), https://arxiv.org/abs/2504.16976. Original copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2504_16976.CompleteGraph

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Total Loop Mass and Normalized Log-Length Uniform Limit on Complete Graphs

Exact closed-walk trace formulas, total loop mass asymptotics, and normalized log-length weak
convergence under standard Lean axioms for Markov loop measures on complete graphs `K_n` with
unit conductances and constant killing rate `κ > 0`:

1. **Closed-walk traces and total loop mass** (`onesMatrix_sub_one_pow`,
   `trace_onesMatrix_sub_one_pow`, `completeLoopMeasure_length_eq`,
   `completeLoopMeasure_univ_toReal`, `completeLoopMeasure_univ_toReal_expanded`,
   `completeLoopMeasure_univ_pos`, `completeLoopMeasure_two_one_ne_approxFormula`,
   `tendsto_completeLoopMeasure_univ_sub_log`, `tendsto_completeLoopMeasure_univ_div_log`): exact
   length-`k` loop mass `((n - 1)^k + (n - 1) (-1)^k) / (k (n - 1 + κ)^k)`, exact total loop mass
   `log((n - 1 + κ) / κ) - (n - 1) log(1 + 1 / (n - 1 + κ))`, finite-`n` discrepancy at
   `(n, κ) = (2, 1)`, and asymptotic equivalence `|ν_n| ~ log(n / κ)`.
2. **Normalized loop measure and log-length uniform limit** (`normalizedCompleteLoopMeasure`,
   `normalizedLogLength`, `uniformIccProbMeasure`, `logLengthProbMeasure`,
   `tendsto_normalizedCompleteLoopMeasure_normalizedLogLength_le`,
   `tendsto_logLengthProbMeasure_uniformIcc`): convergence of cumulative interval masses
   `ν̄_n({ξ | log |ξ| / log n ≤ t}) → t` for `t ∈ (0, 1)` and weak convergence of the law of
   `log |ξ| / log n` under `ν̄_n` to the uniform probability measure on `[0, 1]`.

## Main declarations

* `Papers.«arxiv-2504.16976».onesMatrix_sub_one_pow`,
  `Papers.«arxiv-2504.16976».trace_onesMatrix_sub_one_pow`,
  `Papers.«arxiv-2504.16976».completeLoopMeasure_length_eq`,
  `Papers.«arxiv-2504.16976».completeLoopMeasure_univ_toReal`,
  `Papers.«arxiv-2504.16976».completeLoopMeasure_univ_toReal_expanded`,
  `Papers.«arxiv-2504.16976».completeLoopMeasure_univ_pos`,
  `Papers.«arxiv-2504.16976».completeLoopMeasure_two_one_ne_approxFormula`,
  `Papers.«arxiv-2504.16976».tendsto_completeLoopMeasure_univ_sub_log`,
  `Papers.«arxiv-2504.16976».tendsto_completeLoopMeasure_univ_div_log`.
* `Papers.«arxiv-2504.16976».normalizedCompleteLoopMeasure`,
  `Papers.«arxiv-2504.16976».isProbabilityMeasure_normalizedCompleteLoopMeasure`,
  `Papers.«arxiv-2504.16976».normalizedLogLength`,
  `Papers.«arxiv-2504.16976».uniformIccProbMeasure`,
  `Papers.«arxiv-2504.16976».logLengthProbMeasure`,
  `Papers.«arxiv-2504.16976».tendsto_normalizedCompleteLoopMeasure_normalizedLogLength_le`,
  `Papers.«arxiv-2504.16976».tendsto_logLengthProbMeasure_uniformIcc`.

## Source correspondence

Corresponds to Section 4 of `completeloops3-1.tex`
(`arXiv:2504.16976v2`, lines 260–261):
* Line 260: total loop mass `|ν_n|` on `K_n` and its asymptotic equivalence `|ν_n| ~ log(n / κ)`.
* Line 261: convergence in distribution of `u(l) = log(|l|) / log(n)` under the normalized loop
  measure `ν̄_n` toward the uniform distribution on `[0, 1]` (Chang, Theorem 1.2).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology Matrix

namespace Papers.arxiv_2504_16976

private lemma measureReal_le_one_of_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Set Ω) : μ.real s ≤ 1 := by
  calc
    μ.real s ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ s)
    _ = 1 := probReal_univ

/-! ### 1. Exact Closed-Walk Traces, Total Loop Mass `|ν_n|`, and `log(n / κ)` Asymptotics -/

section LoopMassAndTrace

/-- Closed-form `k`-th power of the complete-graph adjacency matrix `onesMatrix X - 1` on any
nonempty finite vertex set `X`. -/
theorem onesMatrix_sub_one_pow {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] (k : ℕ) :
    (onesMatrix X - (1 : Matrix X X ℝ)) ^ k =
      ((((Fintype.card X : ℝ) - 1) ^ k - (-1 : ℝ) ^ k) / (Fintype.card X : ℝ)) • onesMatrix X +
        ((-1 : ℝ) ^ k) • (1 : Matrix X X ℝ) := by
  have hN : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : onesMatrix X - (1 : Matrix X X ℝ) =
        (-1 : ℝ) • (1 : Matrix X X ℝ) + (1 : ℝ) • onesMatrix X := by
      ext x y; simp [sub_eq_add_neg, add_comm]
    rw [pow_succ, ih, add_comm, hsub, smul_one_add_smul_onesMatrix_mul]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, onesMatrix_apply, Matrix.one_apply, smul_eq_mul]
    field_simp [hN]; ring

/-- Trace of `(onesMatrix X - 1) ^ k` on a nonempty finite vertex set `X`, counting closed walks of
length `k` in `SimpleGraph.completeGraph X`: `(|X| - 1)^k + (|X| - 1) (-1)^k`. -/
theorem trace_onesMatrix_sub_one_pow {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (k : ℕ) :
    ((onesMatrix X - (1 : Matrix X X ℝ)) ^ k).trace =
      ((Fintype.card X : ℝ) - 1) ^ k + ((Fintype.card X : ℝ) - 1) * (-1 : ℝ) ^ k := by
  have hN : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htr_ones : (onesMatrix X).trace = (Fintype.card X : ℝ) := by
    simp [Matrix.trace, onesMatrix_apply]
  have htr_one : (1 : Matrix X X ℝ).trace = (Fintype.card X : ℝ) := by simp [Matrix.trace]
  rw [onesMatrix_sub_one_pow, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    htr_ones, htr_one, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hN]
  ring

/-- Complete-graph transition matrix written as a scalar multiple of `onesMatrix X - 1`. -/
theorem transMatrix_completeGraph_eq_smul (X : Type*) [Fintype X] [DecidableEq X] (κ : ℝ) :
    transMatrix (unitConductance X) (constKilling X κ) =
      (1 / ((Fintype.card X : ℝ) - 1 + κ)) • (onesMatrix X - (1 : Matrix X X ℝ)) := by
  ext x y
  rw [transMatrix_completeGraph_apply, Matrix.smul_apply, Matrix.sub_apply, onesMatrix_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Trace of the `k`-th power of the transition matrix on `SimpleGraph.completeGraph X`. -/
theorem trace_transMatrix_completeGraph_pow {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (κ : ℝ) (k : ℕ) :
    ((transMatrix (unitConductance X) (constKilling X κ)) ^ k).trace =
      (((Fintype.card X : ℝ) - 1) ^ k + ((Fintype.card X : ℝ) - 1) * (-1 : ℝ) ^ k) /
        ((Fintype.card X : ℝ) - 1 + κ) ^ k := by
  rw [transMatrix_completeGraph_eq_smul, smul_pow, Matrix.trace_smul,
    trace_onesMatrix_sub_one_pow, smul_eq_mul, one_div_pow]
  ring

/-- Exact real mass of loops of length `k ≥ 1` on `SimpleGraph.completeGraph X` with unit
conductances and constant killing `κ > 0`. -/
theorem loopMeasure_completeGraph_length_eq {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {κ : ℝ} (hκ : 0 < κ) {k : ℕ} (hk : 1 ≤ k) :
    (loopMeasure (SimpleGraph.completeGraph X) (unitConductance X) (constKilling X κ)
      {ξ | ξ.length = k}).toReal =
      (((Fintype.card X : ℝ) - 1) ^ k + ((Fintype.card X : ℝ) - 1) * (-1 : ℝ) ^ k) /
        ((k : ℝ) * ((Fintype.card X : ℝ) - 1 + κ) ^ k) := by
  have hweight := vertexWeight_pos (SimpleGraph.completeGraph X) (connected_completeGraph X)
    (unitConductance_nonneg X) (unitConductance_pos_iff_adj X)
    (constKilling_nonneg X hκ.le) (exists_constKilling_pos X hκ)
  rw [loopMeasure_apply_eq_ofReal_tsum (SimpleGraph.completeGraph X) (connected_completeGraph X)
    (unitConductance_symm X) (unitConductance_nonneg X) (unitConductance_pos_iff_adj X)
    (constKilling_nonneg X hκ.le) (exists_constKilling_pos X hκ)]
  have hnn : 0 ≤ ∑' ξ : {ξ : DiscreteLoop (SimpleGraph.completeGraph X) | ξ.length = k},
      loopWeight (unitConductance X) (constKilling X κ) ξ.1 :=
    tsum_nonneg fun ξ ↦ loopWeight_nonneg (unitConductance_nonneg X) hweight ξ.1
  rw [ENNReal.toReal_ofReal hnn]
  change (∑' ξ : {ξ : DiscreteLoop (SimpleGraph.completeGraph X) // ξ.length = k},
      loopWeight (unitConductance X) (constKilling X κ) ξ.1) = _
  rw [sum_loopWeight_of_length_eq (SimpleGraph.completeGraph X) (unitConductance_pos_iff_adj X)
    (unitConductance_nonneg X) k hk, trace_transMatrix_completeGraph_pow, div_div,
    mul_comm (((Fintype.card X : ℝ) - 1 + κ) ^ k)]

/-- Exact real mass of loops of length `k` (`2 ≤ k`) under `completeLoopMeasure n κ` (`1 ≤ n`,
`0 < κ`): `((n - 1)^k + (n - 1) (-1)^k) / (k (n - 1 + κ)^k)`. -/
theorem completeLoopMeasure_length_eq {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 < κ)
    {k : ℕ} (hk : 2 ≤ k) :
    (completeLoopMeasure n κ {ξ | ξ.length = k}).toReal =
      (((n : ℝ) - 1) ^ k + ((n : ℝ) - 1) * (-1 : ℝ) ^ k) /
        ((k : ℝ) * ((n : ℝ) - 1 + κ) ^ k) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [completeLoopMeasure_def]
  simpa using loopMeasure_completeGraph_length_eq (X := Fin n) hκ (by omega)

/-- `completeLoopMeasure n κ` is a finite measure whenever `1 ≤ n` and `0 < κ`. -/
theorem isFiniteMeasure_completeLoopMeasure {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 < κ) :
    IsFiniteMeasure (completeLoopMeasure n κ) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [completeLoopMeasure_def]
  exact isFiniteMeasure_loopMeasure (SimpleGraph.completeGraph (Fin n))
    (connected_completeGraph (Fin n)) (unitConductance_symm (Fin n))
    (unitConductance_nonneg (Fin n)) (unitConductance_pos_iff_adj (Fin n))
    (constKilling_nonneg (Fin n) hκ.le) (exists_constKilling_pos (Fin n) hκ)

/-- Determinant of `1 - transMatrix` on `SimpleGraph.completeGraph X` for nonempty `X` and
`|X| - 1 + κ ≠ 0`: `det(I - P) = ((|X| + κ)^(|X| - 1) * κ) / (|X| - 1 + κ)^|X|`. -/
theorem det_one_sub_transMatrix_completeGraph {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {κ : ℝ} (hd : (Fintype.card X : ℝ) - 1 + κ ≠ 0) :
    (1 - transMatrix (unitConductance X) (constKilling X κ)).det =
      (((Fintype.card X : ℝ) + κ) ^ (Fintype.card X - 1) * κ) /
        ((Fintype.card X : ℝ) - 1 + κ) ^ Fintype.card X := by
  have hmat : (1 : Matrix X X ℝ) - transMatrix (unitConductance X) (constKilling X κ) =
      (1 / ((Fintype.card X : ℝ) - 1 + κ)) •
        (((Fintype.card X : ℝ) + κ) • (1 : Matrix X X ℝ) + (-1 : ℝ) • onesMatrix X) := by
    ext x y
    rw [Matrix.sub_apply, Matrix.one_apply, transMatrix_completeGraph_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, onesMatrix_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    split_ifs
    · field_simp [hd]; ring
    · ring
  rw [hmat, Matrix.det_smul, det_smul_one_add_smul_onesMatrix, one_div_pow]
  ring

/-- Expanded closed-form total mass of `completeLoopMeasure n κ` for `1 ≤ n` and `0 < κ`:
`n log(n - 1 + κ) - log κ - (n - 1) log(n + κ)`. -/
theorem completeLoopMeasure_univ_toReal_expanded {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 < κ) :
    (completeLoopMeasure n κ Set.univ).toReal =
      (n : ℝ) * Real.log ((n : ℝ) - 1 + κ) - Real.log κ -
        ((n : ℝ) - 1) * Real.log ((n : ℝ) + κ) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hd_pos : 0 < (n : ℝ) - 1 + κ := by linarith
  have hnκ_pos : 0 < (n : ℝ) + κ := by linarith
  have hweight := vertexWeight_pos (SimpleGraph.completeGraph (Fin n))
    (connected_completeGraph (Fin n)) (unitConductance_nonneg (Fin n))
    (unitConductance_pos_iff_adj (Fin n)) (constKilling_nonneg (Fin n) hκ.le)
    (exists_constKilling_pos (Fin n) hκ)
  have hs := hasSum_loopWeight_univ_eq_neg_log_det (SimpleGraph.completeGraph (Fin n))
    (connected_completeGraph (Fin n)) (unitConductance_symm (Fin n))
    (unitConductance_nonneg (Fin n)) (unitConductance_pos_iff_adj (Fin n))
    (constKilling_nonneg (Fin n) hκ.le) (exists_constKilling_pos (Fin n) hκ)
  have hlog_nn : 0 ≤ -Real.log
      (1 - transMatrix (unitConductance (Fin n)) (constKilling (Fin n) κ)).det := by
    rw [← hs.tsum_eq]
    exact tsum_nonneg fun ξ ↦ loopWeight_nonneg (unitConductance_nonneg (Fin n)) hweight ξ
  rw [completeLoopMeasure_def,
    loopMeasure_univ_eq_neg_log_det (SimpleGraph.completeGraph (Fin n))
      (connected_completeGraph (Fin n)) (unitConductance_symm (Fin n))
      (unitConductance_nonneg (Fin n)) (unitConductance_pos_iff_adj (Fin n))
      (constKilling_nonneg (Fin n) hκ.le) (exists_constKilling_pos (Fin n) hκ),
    ENNReal.toReal_ofReal hlog_nn,
    det_one_sub_transMatrix_completeGraph (by simpa using hd_pos.ne')]
  simp only [Fintype.card_fin]
  have hnum_pos : 0 < ((n : ℝ) + κ) ^ (n - 1) * κ := by positivity
  have hden_pos : 0 < ((n : ℝ) - 1 + κ) ^ n := by positivity
  rw [Real.log_div hnum_pos.ne' hden_pos.ne', Real.log_mul (pow_ne_zero _ hnκ_pos.ne') hκ.ne',
    Real.log_pow, Real.log_pow, Nat.cast_sub hn, Nat.cast_one]
  ring

/-- Closed-form total mass of `completeLoopMeasure n κ` for `1 ≤ n` and `0 < κ`:
`log((n - 1 + κ) / κ) - (n - 1) log(1 + 1 / (n - 1 + κ))`. -/
theorem completeLoopMeasure_univ_toReal {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 < κ) :
    (completeLoopMeasure n κ Set.univ).toReal =
      Real.log (((n : ℝ) - 1 + κ) / κ) -
        ((n : ℝ) - 1) * Real.log (1 + 1 / ((n : ℝ) - 1 + κ)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hd_pos : 0 < (n : ℝ) - 1 + κ := by linarith
  have hnκ_pos : 0 < (n : ℝ) + κ := by linarith
  have h1 : 1 + 1 / ((n : ℝ) - 1 + κ) = ((n : ℝ) + κ) / ((n : ℝ) - 1 + κ) := by
    field_simp [hd_pos.ne']; ring
  rw [completeLoopMeasure_univ_toReal_expanded hn hκ, Real.log_div hd_pos.ne' hκ.ne', h1,
    Real.log_div hnκ_pos.ne' hd_pos.ne']
  ring

/-- Strict positivity of the total mass `(completeLoopMeasure n κ Set.univ).toReal` whenever
`2 ≤ n` and `0 < κ`. -/
theorem completeLoopMeasure_univ_pos {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 < κ) :
    0 < (completeLoopMeasure n κ Set.univ).toReal := by
  have _ : IsFiniteMeasure (completeLoopMeasure n κ) :=
    isFiniteMeasure_completeLoopMeasure (by omega) hκ
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hd_pos : 0 < (n : ℝ) - 1 + κ := by linarith
  have hlen2 : 0 < (completeLoopMeasure n κ {ξ | ξ.length = 2}).toReal := by
    rw [completeLoopMeasure_length_eq (by omega) hκ le_rfl]
    exact div_pos (by nlinarith) (by positivity)
  exact hlen2.trans_le
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _)))

/-- Explicit finite-`n` witness at `n = 2`, `κ = 1`: the exact total loop mass on `K_2` equals
`log(4 / 3)` and differs from `(2 / (2 - 1)) (-log(1 - (2 - 1) / (2 - 1 + 1)) -
(2 - 1) / (2 - 1 + 1)) = 2 log 2 - 1`. -/
theorem completeLoopMeasure_two_one_ne_approxFormula :
    (completeLoopMeasure 2 1 Set.univ).toReal = Real.log (4 / 3) ∧
      (completeLoopMeasure 2 1 Set.univ).toReal ≠
        ((2 : ℝ) / (2 - 1)) *
          (-Real.log (1 - (2 - 1) / (2 - 1 + 1)) - (2 - 1) / (2 - 1 + 1)) := by
  have hexact : (completeLoopMeasure 2 1 Set.univ).toReal = Real.log (4 / 3) := by
    rw [completeLoopMeasure_univ_toReal (by decide : 1 ≤ 2) one_pos]
    norm_num
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hexact, fun heq ↦ ?_⟩
  rw [hexact] at heq
  have hrhs : ((2 : ℝ) / (2 - 1)) *
      (-Real.log (1 - (2 - 1) / (2 - 1 + 1)) - (2 - 1) / (2 - 1 + 1)) =
      2 * Real.log 2 - 1 := by
    norm_num
    rw [one_div, Real.log_inv]
    ring
  rw [hrhs] at heq
  have hexp := congrArg Real.exp heq
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3), Real.exp_sub,
    show (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 2) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 2)] at hexp
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h3 : Real.exp 1 = 3 := by
    field_simp [hexp_pos.ne'] at hexp
    linarith
  linarith [Real.exp_one_lt_d9]

private lemma log_one_add_bounds {u : ℝ} (hu : 0 < u) :
    u / (1 + u) ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ u := by
  have h1u : 0 < 1 + u := by linarith
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos h1u]⟩
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at hinv
  have hsub : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp [h1u.ne']; ring
  linarith

/-- Asymptotic shift of the total loop mass on `K_n`:
`(completeLoopMeasure n κ Set.univ).toReal - log(n / κ) → -1` as `n → ∞` for every `0 < κ`. -/
theorem tendsto_completeLoopMeasure_univ_sub_log {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ ↦ (completeLoopMeasure n κ Set.univ).toReal - Real.log ((n : ℝ) / κ))
      atTop (𝓝 (-1)) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (1 + (κ - 1) / (n : ℝ))) atTop (𝓝 0) := by
    have hinner : Tendsto (fun n : ℕ ↦ 1 + (κ - 1) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hinner
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hinner
    rwa [Real.log_one] at hlog
  have h2_scale : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1 + κ) * Real.log (1 + 1 / ((n : ℝ) - 1 + κ)))
      atTop (𝓝 1) := by
    have hlow : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1 + κ) / ((n : ℝ) + κ)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + κ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have hnκ : (n : ℝ) + κ ≠ 0 := by linarith
      field_simp [hnκ]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have hd : 0 < (n : ℝ) - 1 + κ := by linarith
      have hnκ : 0 < (n : ℝ) + κ := by linarith
      have hmul := mul_le_mul_of_nonneg_left (log_one_add_bounds (div_pos one_pos hd)).1 hd.le
      refine le_trans ?_ hmul
      field_simp [hd.ne', hnκ.ne']; linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have hd : 0 < (n : ℝ) - 1 + κ := by linarith
      have hmul := mul_le_mul_of_nonneg_left (log_one_add_bounds (div_pos one_pos hd)).2 hd.le
      rwa [mul_one_div_cancel hd.ne'] at hmul
  have h2_ratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / ((n : ℝ) - 1 + κ)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - κ / ((n : ℝ) - 1 + κ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds))
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hd : (n : ℝ) - 1 + κ ≠ 0 := by linarith
    field_simp [hd]; ring
  have hcomb : Tendsto (fun n : ℕ ↦
      Real.log (1 + (κ - 1) / (n : ℝ)) -
        (((n : ℝ) - 1) / ((n : ℝ) - 1 + κ)) *
          (((n : ℝ) - 1 + κ) * Real.log (1 + 1 / ((n : ℝ) - 1 + κ))))
      atTop (𝓝 (0 - 1 * 1)) :=
    h1.sub (h2_ratio.mul h2_scale)
  rw [show (0 : ℝ) - 1 * 1 = -1 by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hd_pos : 0 < (n : ℝ) - 1 + κ := by linarith
  rw [completeLoopMeasure_univ_toReal hn hκ]
  have hlog_diff : Real.log (((n : ℝ) - 1 + κ) / κ) - Real.log ((n : ℝ) / κ) =
      Real.log (1 + (κ - 1) / (n : ℝ)) := by
    rw [← Real.log_div (div_pos hd_pos hκ).ne' (div_pos hn_pos hκ).ne']
    congr 1; field_simp [hκ.ne', hn_pos.ne']; ring
  have hmul_eq : (((n : ℝ) - 1) / ((n : ℝ) - 1 + κ)) *
      (((n : ℝ) - 1 + κ) * Real.log (1 + 1 / ((n : ℝ) - 1 + κ))) =
      ((n : ℝ) - 1) * Real.log (1 + 1 / ((n : ℝ) - 1 + κ)) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hd_pos.ne']
  linarith

/-- Asymptotic equivalence `|ν_n| ~ log(n / κ)` of the total loop mass on `K_n`:
`(completeLoopMeasure n κ Set.univ).toReal / log(n / κ) → 1` as `n → ∞` for every `0 < κ`. -/
theorem tendsto_completeLoopMeasure_univ_div_log {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ ↦ (completeLoopMeasure n κ Set.univ).toReal / Real.log ((n : ℝ) / κ))
      atTop (𝓝 1) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) / κ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hκ)
  have hquot : Tendsto (fun n : ℕ ↦
      1 + ((completeLoopMeasure n κ Set.univ).toReal - Real.log ((n : ℝ) / κ)) /
        Real.log ((n : ℝ) / κ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add ((tendsto_completeLoopMeasure_univ_sub_log hκ).div_atTop hlog_top)
  rw [add_zero] at hquot
  refine hquot.congr' ?_
  filter_upwards [hlog_top.eventually_gt_atTop 0] with n hpos
  field_simp [hpos.ne']; ring

/-- Asymptotic ratio `(completeLoopMeasure n κ Set.univ).toReal / log n → 1` as `n → ∞`. -/
theorem tendsto_completeLoopMeasure_univ_div_log_nat {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ ↦ (completeLoopMeasure n κ Set.univ).toReal / Real.log (n : ℝ))
      atTop (𝓝 1) := by
  have hlog_n : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio_logs : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) / κ) / Real.log (n : ℝ))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - Real.log κ / Real.log (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_n)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hn_pos : 0 < (n : ℝ) := by linarith
    have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    rw [Real.log_div hn_pos.ne' hκ.ne']
    field_simp [hln_pos.ne']
  have hprod := (tendsto_completeLoopMeasure_univ_div_log hκ).mul hratio_logs
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt κ
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn
  have hgt_κ : κ < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr (le_of_max_le_left hn))
  have hlog_ne : Real.log ((n : ℝ) / κ) ≠ 0 := (Real.log_pos ((one_lt_div hκ).mpr hgt_κ)).ne'
  exact div_mul_div_cancel₀ hlog_ne

end LoopMassAndTrace

/-! ### 2. Normalized Loop Measure and Uniform `[0, 1]` Limit of Normalized Log-Length -/

section NormalizedLoopMeasure

/-- Normalized Markov loop probability measure `ν̄_n = |ν_n|⁻¹ • ν_n` on `K_n`. -/
@[expose] noncomputable def normalizedCompleteLoopMeasure (n : ℕ) (κ : ℝ) :
    Measure (DiscreteLoop (SimpleGraph.completeGraph (Fin n))) :=
  (completeLoopMeasure n κ Set.univ)⁻¹ • completeLoopMeasure n κ

/-- Unfolding equation for `normalizedCompleteLoopMeasure`. -/
theorem normalizedCompleteLoopMeasure_def (n : ℕ) (κ : ℝ) :
    normalizedCompleteLoopMeasure n κ =
      (completeLoopMeasure n κ Set.univ)⁻¹ • completeLoopMeasure n κ :=
  rfl

/-- `normalizedCompleteLoopMeasure n κ` is a probability measure whenever `2 ≤ n` and `0 < κ`. -/
theorem isProbabilityMeasure_normalizedCompleteLoopMeasure {n : ℕ} (hn : 2 ≤ n) {κ : ℝ}
    (hκ : 0 < κ) :
    IsProbabilityMeasure (normalizedCompleteLoopMeasure n κ) := by
  have _ : IsFiniteMeasure (completeLoopMeasure n κ) :=
    isFiniteMeasure_completeLoopMeasure (by omega) hκ
  have hpos : 0 < (completeLoopMeasure n κ Set.univ).toReal := completeLoopMeasure_univ_pos hn hκ
  have hne_zero : completeLoopMeasure n κ Set.univ ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  refine ⟨?_⟩
  rw [normalizedCompleteLoopMeasure_def, smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel hne_zero (measure_ne_top _ _)]

/-- Real evaluation of `normalizedCompleteLoopMeasure n κ` as a ratio of loop masses. -/
theorem normalizedCompleteLoopMeasure_real_apply (n : ℕ) (κ : ℝ)
    (A : Set (DiscreteLoop (SimpleGraph.completeGraph (Fin n)))) :
    (normalizedCompleteLoopMeasure n κ).real A =
      (completeLoopMeasure n κ A).toReal / (completeLoopMeasure n κ Set.univ).toReal := by
  rw [Measure.real, normalizedCompleteLoopMeasure_def, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]

/-- Normalized logarithmic loop length `u(ξ) = log |ξ| / log n` on `K_n`. -/
@[expose] noncomputable def normalizedLogLength {n : ℕ}
    (ξ : DiscreteLoop (SimpleGraph.completeGraph (Fin n))) : ℝ :=
  Real.log (ξ.length : ℝ) / Real.log (n : ℝ)

/-- Unfolding equation for `normalizedLogLength`. -/
theorem normalizedLogLength_def {n : ℕ}
    (ξ : DiscreteLoop (SimpleGraph.completeGraph (Fin n))) :
    normalizedLogLength ξ = Real.log (ξ.length : ℝ) / Real.log (n : ℝ) :=
  rfl

/-- Pointwise evaluation of `normalizedLogLength`. -/
@[simp, grind =]
theorem normalizedLogLength_apply {n : ℕ}
    (ξ : DiscreteLoop (SimpleGraph.completeGraph (Fin n))) :
    normalizedLogLength ξ = Real.log (ξ.length : ℝ) / Real.log (n : ℝ) :=
  rfl

/-- Lebesgue measure restricted to `Set.Icc (0 : ℝ) 1` is a probability measure. -/
theorem isProbabilityMeasure_volume_restrict_Icc :
    IsProbabilityMeasure (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

/-- The uniform probability measure on `[0, 1]` packaged as a `ProbabilityMeasure ℝ`. -/
@[expose] noncomputable def uniformIccProbMeasure : ProbabilityMeasure ℝ :=
  ⟨MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1), isProbabilityMeasure_volume_restrict_Icc⟩

/-- Unfolding equation for `uniformIccProbMeasure`. -/
theorem uniformIccProbMeasure_def :
    uniformIccProbMeasure =
      ⟨MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1),
        isProbabilityMeasure_volume_restrict_Icc⟩ :=
  rfl

/-- Underlying measure of `uniformIccProbMeasure`. -/
@[simp]
theorem coe_uniformIccProbMeasure :
    (uniformIccProbMeasure : Measure ℝ) = MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) :=
  rfl

/-- Cumulative distribution values of `uniformIccProbMeasure` on `(-∞, t]`. -/
theorem uniformIccProbMeasure_real_Iic (t : ℝ) :
    (uniformIccProbMeasure : Measure ℝ).real (Set.Iic t) = min 1 (max 0 t) := by
  have hinter : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (min 1 t) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
    tauto
  rw [coe_uniformIccProbMeasure, Measure.real, Measure.restrict_apply measurableSet_Iic,
    hinter, Real.volume_Icc]
  rcases le_or_gt t 0 with ht0 | ht0
  · have hsub : min 1 t - 0 ≤ 0 := by linarith [min_le_right 1 t]
    rw [ENNReal.ofReal_eq_zero.mpr hsub, ENNReal.toReal_zero, max_eq_left ht0,
      min_eq_right zero_le_one]
  · rcases le_or_gt t 1 with ht1 | ht1
    · rw [min_eq_right ht1, max_eq_right ht0.le, min_eq_right ht1, sub_zero,
        ENNReal.toReal_ofReal ht0.le]
    · rw [min_eq_left ht1.le, max_eq_right ht0.le, min_eq_left ht1.le, sub_zero,
        ENNReal.ofReal_one, ENNReal.toReal_one]

/-- Probability law of `normalizedLogLength` under `normalizedCompleteLoopMeasure n κ` for `2 ≤ n`
and `0 < κ`, extended by `uniformIccProbMeasure` at `n < 2` so the sequence is indexed by all
`n : ℕ`. -/
@[expose] noncomputable def logLengthProbMeasure (n : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ProbabilityMeasure ℝ :=
  if hn : 2 ≤ n then
    let _ : IsProbabilityMeasure (normalizedCompleteLoopMeasure n κ) :=
      isProbabilityMeasure_normalizedCompleteLoopMeasure hn hκ
    ⟨(normalizedCompleteLoopMeasure n κ).map normalizedLogLength,
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance⟩
  else
    uniformIccProbMeasure

/-- Unfolding equation for `logLengthProbMeasure`. -/
theorem logLengthProbMeasure_def (n : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    logLengthProbMeasure n κ hκ =
      if hn : 2 ≤ n then
        let _ : IsProbabilityMeasure (normalizedCompleteLoopMeasure n κ) :=
          isProbabilityMeasure_normalizedCompleteLoopMeasure hn hκ
        ⟨(normalizedCompleteLoopMeasure n κ).map normalizedLogLength,
          (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
            inferInstance⟩
      else
        uniformIccProbMeasure :=
  rfl

/-- Underlying measure of `logLengthProbMeasure n κ hκ` for `2 ≤ n`. -/
@[simp]
theorem coe_logLengthProbMeasure_of_two_le {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : 0 < κ) :
    (logLengthProbMeasure n κ hκ : Measure ℝ) =
      (normalizedCompleteLoopMeasure n κ).map normalizedLogLength := by
  have h : logLengthProbMeasure n κ hκ =
      let _ : IsProbabilityMeasure (normalizedCompleteLoopMeasure n κ) :=
        isProbabilityMeasure_normalizedCompleteLoopMeasure hn hκ
      ⟨(normalizedCompleteLoopMeasure n κ).map normalizedLogLength,
        (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
          inferInstance⟩ := by
    rw [logLengthProbMeasure_def]
    exact dite_eq_left hn
  exact congrArg ProbabilityMeasure.toMeasure h

private lemma one_sub_mul_le_pow_of_le_one {u : ℝ} (hu₁ : u ≤ 1) (M : ℕ) :
    1 - (M : ℝ) * u ≤ (1 - u) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul : (1 - (M : ℝ) * u) * (1 - u) ≤ (1 - u) ^ M * (1 - u) :=
      mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu₁)
    exact (by nlinarith [sq_nonneg u] : 1 - ((M : ℝ) + 1) * u ≤ (1 - (M : ℝ) * u) * (1 - u)).trans
      hmul

private lemma harmonic_tail_bounds {M : ℕ} (hM : 1 ≤ M) :
    Real.log ((M + 1 : ℕ) : ℝ) - Real.log 2 ≤ ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / (k : ℝ) ∧
      (∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / (k : ℝ)) ≤ Real.log (M : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hM
  clear hM
  induction m with
  | zero =>
    have hemp : Finset.Icc 2 (1 + 0) = ∅ := by decide
    rw [hemp, Finset.sum_empty]; norm_num
  | succ m ih =>
    have hrew : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [hrew, Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : 0 < ((1 + m : ℕ) : ℝ) := by positivity
    have hm1_pos : 0 < ((1 + m + 1 : ℕ) : ℝ) := by positivity
    have hm2_pos : 0 < ((1 + m + 1 + 1 : ℕ) : ℝ) := by positivity
    constructor
    · have hstep : Real.log ((1 + m + 1 + 1 : ℕ) : ℝ) - Real.log ((1 + m + 1 : ℕ) : ℝ) ≤
          (1 : ℝ) / ((1 + m + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hm2_pos.ne' hm1_pos.ne']
        have hdiv : ((1 + m + 1 + 1 : ℕ) : ℝ) / ((1 + m + 1 : ℕ) : ℝ) =
            1 + 1 / ((1 + m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hm1_pos.ne']
        rw [hdiv]
        exact (log_one_add_bounds (div_pos one_pos hm1_pos)).2
      linarith [ih.1]
    · have hstep : (1 : ℝ) / ((1 + m + 1 : ℕ) : ℝ) ≤
          Real.log ((1 + m + 1 : ℕ) : ℝ) - Real.log ((1 + m : ℕ) : ℝ) := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
        rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
        have hsub : ((1 + m : ℕ) : ℝ) / ((1 + m + 1 : ℕ) : ℝ) - 1 =
            -((1 : ℝ) / ((1 + m + 1 : ℕ) : ℝ)) := by push_cast; field_simp [hm1_pos.ne']; ring
        linarith
      linarith [ih.2]

private lemma completeLoopMeasure_length_le_eq_sum {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 < κ)
    (M : ℕ) :
    (completeLoopMeasure n κ {ξ | ξ.length ≤ M}).toReal =
      ∑ k ∈ Finset.Icc 2 M, (completeLoopMeasure n κ {ξ | ξ.length = k}).toReal := by
  have _ : IsFiniteMeasure (completeLoopMeasure n κ) :=
    isFiniteMeasure_completeLoopMeasure hn hκ
  let S : ℕ → Set (DiscreteLoop (SimpleGraph.completeGraph (Fin n))) := fun k ↦ {ξ | ξ.length = k}
  have hset : {ξ : DiscreteLoop (SimpleGraph.completeGraph (Fin n)) | ξ.length ≤ M} =
      ⋃ k ∈ Finset.Icc 2 M, S k := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, S]
    exact ⟨fun hle ↦ ⟨ξ.length, ⟨ξ.two_le_length, hle⟩, rfl⟩,
      fun ⟨k, ⟨_, hkM⟩, hlen⟩ ↦ hlen ▸ hkM⟩
  have hdisj : ((Finset.Icc 2 M : Finset ℕ) : Set ℕ).PairwiseDisjoint S := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    rintro ξ ⟨h1, h2⟩; exact hne (h1.symm.trans h2)
  rw [hset, measure_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]

/-- Asymptotic cumulative loop mass up to length `⌊n^t⌋₊` for `t ∈ (0, 1)`:
`(completeLoopMeasure n κ {ξ | ξ.length ≤ ⌊n^t⌋₊}).toReal / log n → t` as `n → ∞`. -/
theorem tendsto_completeLoopMeasure_length_le_floor_div_log {κ : ℝ} (hκ : 0 < κ)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    Tendsto (fun n : ℕ ↦
        (completeLoopMeasure n κ {ξ | ξ.length ≤ ⌊(n : ℝ) ^ t⌋₊}).toReal / Real.log (n : ℝ))
      atTop (𝓝 t) := by
  let M : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) ^ t⌋₊
  have hrpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ t) atTop atTop :=
    (tendsto_rpow_atTop ht₀).comp tendsto_natCast_atTop_atTop
  have hlog_n_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogM_div : Tendsto (fun n : ℕ ↦ Real.log (M n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 t) := by
    have hlow : Tendsto (fun n : ℕ ↦ t + Real.log (1 / 2) / Real.log (n : ℝ)) atTop (𝓝 (t + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_n_top)
    rw [add_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2, hrpow_top.eventually_ge_atTop 2] with n hn hnt
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      have hn_pos : 0 < (n : ℝ) := by linarith
      have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hfloor_gt : (n : ℝ) ^ t - 1 < (M n : ℝ) := Nat.sub_one_lt_floor ((n : ℝ) ^ t)
      have hlog_le : Real.log ((1 / 2 : ℝ) * (n : ℝ) ^ t) ≤ Real.log (M n : ℝ) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hn_pos t).ne',
        Real.log_rpow hn_pos] at hlog_le
      rw [le_div_iff₀ hln_pos]
      linarith [div_mul_cancel₀ (Real.log (1 / 2)) hln_pos.ne']
    · filter_upwards [eventually_ge_atTop 2, hrpow_top.eventually_ge_atTop 2] with n hn hnt
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      have hn_pos : 0 < (n : ℝ) := by linarith
      have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hM_pos : 0 < (M n : ℝ) := by linarith [Nat.sub_one_lt_floor ((n : ℝ) ^ t)]
      have hlog_le := Real.log_le_log hM_pos
        (Nat.floor_le (by positivity) : (M n : ℝ) ≤ (n : ℝ) ^ t)
      rw [Real.log_rpow hn_pos] at hlog_le
      exact (div_le_iff₀ hln_pos).mpr hlog_le
  let H : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 2 (M n), (1 : ℝ) / (k : ℝ)
  have hH_div : Tendsto (fun n : ℕ ↦ H n / Real.log (n : ℝ)) atTop (𝓝 t) := by
    have hlow : Tendsto (fun n : ℕ ↦
        Real.log (M n : ℝ) / Real.log (n : ℝ) - Real.log 2 / Real.log (n : ℝ))
        atTop (𝓝 (t - 0)) :=
      hlogM_div.sub (tendsto_const_nhds.div_atTop hlog_n_top)
    rw [sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hlogM_div ?_ ?_
    · filter_upwards [eventually_ge_atTop 2, hrpow_top.eventually_ge_atTop 2] with n hn hnt
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hM1 : 1 ≤ M n := Nat.le_floor (by norm_num; linarith)
      have hM_pos : 0 < (M n : ℝ) := by positivity
      have hle_succ : Real.log (M n : ℝ) ≤ Real.log ((M n + 1 : ℕ) : ℝ) :=
        Real.log_le_log hM_pos (by exact_mod_cast Nat.le_succ (M n))
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith [(harmonic_tail_bounds hM1).1]) hln_pos.le
    · filter_upwards [eventually_ge_atTop 2, hrpow_top.eventually_ge_atTop 2] with n hn hnt
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hM1 : 1 ≤ M n := Nat.le_floor (by norm_num; linarith)
      exact div_le_div_of_nonneg_right (harmonic_tail_bounds hM1).2 hln_pos.le
  have hM_over_n : Tendsto (fun n : ℕ ↦ (M n : ℝ) * κ / ((n : ℝ) - 1 + κ)) atTop (𝓝 0) := by
    have hup : Tendsto (fun n : ℕ ↦ (2 * κ) * ((n : ℝ) ^ (1 - t))⁻¹) atTop (𝓝 ((2 * κ) * 0)) :=
      tendsto_const_nhds.mul
        ((tendsto_rpow_atTop (sub_pos.mpr ht₁)).comp
          tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    rw [mul_zero] at hup
    refine squeeze_zero' ?_ ?_ hup
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      have hd : 0 < (n : ℝ) - 1 + κ := by linarith
      positivity
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      have hn_pos : 0 < (n : ℝ) := by linarith
      have hd_ge : (1 / 2 : ℝ) * (n : ℝ) ≤ (n : ℝ) - 1 + κ := by linarith
      have hM_le : (M n : ℝ) ≤ (n : ℝ) ^ t := Nat.floor_le (by positivity)
      have hrpow_split : (n : ℝ) ^ t * (n : ℝ) ^ (1 - t) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hnt_div : (n : ℝ) ^ t / (n : ℝ) = ((n : ℝ) ^ (1 - t))⁻¹ := by
        have hpos1 : 0 < (n : ℝ) ^ (1 - t) := Real.rpow_pos_of_pos hn_pos (1 - t)
        rw [div_eq_iff hn_pos.ne', inv_mul_eq_div, eq_div_iff hpos1.ne', hrpow_split]
      calc
        (M n : ℝ) * κ / ((n : ℝ) - 1 + κ)
          ≤ ((n : ℝ) ^ t * κ) / ((1 / 2 : ℝ) * (n : ℝ)) := by gcongr
        _ = (2 * κ) * ((n : ℝ) ^ t / (n : ℝ)) := by ring
        _ = (2 * κ) * ((n : ℝ) ^ (1 - t))⁻¹ := by rw [hnt_div]
  let S_main : ℕ → ℝ := fun n ↦
    ∑ k ∈ Finset.Icc 2 (M n), (((n : ℝ) - 1) / ((n : ℝ) - 1 + κ)) ^ k * (1 / (k : ℝ))
  let S_alt : ℕ → ℝ := fun n ↦
    ∑ k ∈ Finset.Icc 2 (M n), ((n : ℝ) - 1) * (-1 : ℝ) ^ k / ((k : ℝ) * ((n : ℝ) - 1 + κ) ^ k)
  have hmain_div : Tendsto (fun n : ℕ ↦ S_main n / Real.log (n : ℝ)) atTop (𝓝 t) := by
    have hlow : Tendsto (fun n : ℕ ↦
        (1 - (M n : ℝ) * κ / ((n : ℝ) - 1 + κ)) * (H n / Real.log (n : ℝ)))
        atTop (𝓝 ((1 - 0) * t)) :=
      (tendsto_const_nhds.sub hM_over_n).mul hH_div
    simp only [sub_zero, one_mul] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hH_div ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hd_pos : 0 < (n : ℝ) - 1 + κ := by linarith
      let u := κ / ((n : ℝ) - 1 + κ)
      have hr_eq : ((n : ℝ) - 1) / ((n : ℝ) - 1 + κ) = 1 - u := by
        dsimp [u]; field_simp [hd_pos.ne']; ring
      have hbern : 1 - (M n : ℝ) * κ / ((n : ℝ) - 1 + κ) ≤
          (((n : ℝ) - 1) / ((n : ℝ) - 1 + κ)) ^ M n := by
        rw [hr_eq, mul_div_assoc]
        exact one_sub_mul_le_pow_of_le_one ((div_le_one hd_pos).mpr (by linarith)) (M n)
      have hsum_le : (1 - (M n : ℝ) * κ / ((n : ℝ) - 1 + κ)) * H n ≤ S_main n := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hr_nn : 0 ≤ ((n : ℝ) - 1) / ((n : ℝ) - 1 + κ) := div_nonneg (by linarith) hd_pos.le
        have hr_le1 : ((n : ℝ) - 1) / ((n : ℝ) - 1 + κ) ≤ 1 := (div_le_one hd_pos).mpr (by linarith)
        have hpow_le := pow_le_pow_of_le_one hr_nn hr_le1 (Finset.mem_Icc.mp hk).2
        exact mul_le_mul_of_nonneg_right (hbern.trans hpow_le) (by positivity)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hsum_le hln_pos.le
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hd_pos : 0 < (n : ℝ) - 1 + κ := by linarith
      have hsum_le : S_main n ≤ H n := Finset.sum_le_sum fun k _ ↦
        mul_le_of_le_one_left (by positivity)
          (pow_le_one₀ (div_nonneg (by linarith) hd_pos.le) ((div_le_one hd_pos).mpr (by linarith)))
      exact div_le_div_of_nonneg_right hsum_le hln_pos.le
  have halt_div : Tendsto (fun n : ℕ ↦ S_alt n / Real.log (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hlog_n_top :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
    have hM_le_n : M n ≤ n := by
      have hle_real : (M n : ℝ) ≤ (n : ℝ) :=
        (Nat.floor_le (by positivity)).trans
          ((Real.rpow_le_rpow_of_exponent_le (by linarith) ht₁.le).trans_eq (Real.rpow_one _))
      exact_mod_cast hle_real
    have habs_S : |S_alt n| ≤ 1 := by
      calc
        |S_alt n| ≤ ∑ k ∈ Finset.Icc 2 (M n),
            |((n : ℝ) - 1) * (-1 : ℝ) ^ k / ((k : ℝ) * ((n : ℝ) - 1 + κ) ^ k)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.Icc 2 (M n), 1 / (2 * ((n : ℝ) - 1)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
          have hpow_ge : ((n : ℝ) - 1) ^ 2 ≤ ((n : ℝ) - 1 + κ) ^ k :=
            (pow_le_pow_right₀ (by linarith) hk2).trans
              (pow_le_pow_left₀ hn1_pos.le (by linarith) k)
          have hk_ge : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2
          have hd_pos : 0 < (n : ℝ) - 1 + κ := by linarith
          rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
            abs_of_pos hn1_pos, abs_of_pos (by positivity)]
          calc
            ((n : ℝ) - 1) / ((k : ℝ) * ((n : ℝ) - 1 + κ) ^ k)
              ≤ ((n : ℝ) - 1) / (2 * ((n : ℝ) - 1) ^ 2) := by gcongr
            _ = 1 / (2 * ((n : ℝ) - 1)) := by field_simp [hn1_pos.ne']
        _ = ((Finset.Icc 2 (M n)).card : ℝ) / (2 * ((n : ℝ) - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (n : ℝ) / (2 * ((n : ℝ) - 1)) := by
          have hcard : (Finset.Icc 2 (M n)).card ≤ n := by rw [Nat.card_Icc]; omega
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
        _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hln_pos]
    exact div_le_div_of_nonneg_right habs_S hln_pos.le
  have hsum_div : Tendsto (fun n : ℕ ↦ (S_main n + S_alt n) / Real.log (n : ℝ))
      atTop (𝓝 (t + 0)) := by
    simpa [add_div] using hmain_div.add halt_div
  rw [add_zero] at hsum_div
  refine hsum_div.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  rw [completeLoopMeasure_length_le_eq_sum hn1 hκ (M n)]
  congr 1
  simp only [S_main, S_alt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [completeLoopMeasure_length_eq hn1 hκ (Finset.mem_Icc.mp hk).1, div_pow]
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hd_ne : ((n : ℝ) - 1 + κ) ^ k ≠ 0 := pow_ne_zero _ (by linarith)
  have hk_ne : (k : ℝ) ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; positivity
  field_simp [hd_ne, hk_ne]

/-- Equivalence `normalizedLogLength ξ ≤ t ↔ ξ.length ≤ ⌊n^t⌋₊` for `2 ≤ n`. -/
theorem normalizedLogLength_le_iff_length_le_floor {n : ℕ} (hn : 2 ≤ n) (t : ℝ)
    (ξ : DiscreteLoop (SimpleGraph.completeGraph (Fin n))) :
    normalizedLogLength ξ ≤ t ↔ ξ.length ≤ ⌊(n : ℝ) ^ t⌋₊ := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlen_pos : 0 < (ξ.length : ℝ) := Nat.cast_pos.mpr ξ.length_pos
  have hrpow_pos : 0 < (n : ℝ) ^ t := Real.rpow_pos_of_pos hn_pos t
  rw [normalizedLogLength_apply, div_le_iff₀ hln_pos, ← Real.log_rpow hn_pos,
    Real.log_le_log_iff hlen_pos hrpow_pos, Nat.le_floor_iff hrpow_pos.le]

/-- Convergence of interval probabilities under `normalizedCompleteLoopMeasure`:
for every `0 < κ` and `t ∈ Set.Ioo (0 : ℝ) 1`,
`(normalizedCompleteLoopMeasure n κ).real {ξ | normalizedLogLength ξ ≤ t} → t` as `n → ∞`. -/
theorem tendsto_normalizedCompleteLoopMeasure_normalizedLogLength_le {κ : ℝ} (hκ : 0 < κ)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦
        (normalizedCompleteLoopMeasure n κ).real {ξ | normalizedLogLength ξ ≤ t})
      atTop (𝓝 t) := by
  have hquot : Tendsto (fun n : ℕ ↦
      ((completeLoopMeasure n κ {ξ | ξ.length ≤ ⌊(n : ℝ) ^ t⌋₊}).toReal / Real.log (n : ℝ)) /
        ((completeLoopMeasure n κ Set.univ).toReal / Real.log (n : ℝ))) atTop (𝓝 (t / 1)) :=
    (tendsto_completeLoopMeasure_length_le_floor_div_log hκ ht.1 ht.2).div
      (tendsto_completeLoopMeasure_univ_div_log_nat hκ) one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hln_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hset : {ξ : DiscreteLoop (SimpleGraph.completeGraph (Fin n)) | normalizedLogLength ξ ≤ t} =
      {ξ | ξ.length ≤ ⌊(n : ℝ) ^ t⌋₊} := by
    ext ξ; exact normalizedLogLength_le_iff_length_le_floor hn t ξ
  rw [normalizedCompleteLoopMeasure_real_apply n κ, hset, div_div_div_cancel_right₀ hln_ne]

private lemma tendsto_logLengthProbMeasure_real_Iic {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (logLengthProbMeasure n κ hκ : Measure ℝ).real (Set.Iic t))
      atTop (𝓝 ((uniformIccProbMeasure : Measure ℝ).real (Set.Iic t))) := by
  rw [uniformIccProbMeasure_real_Iic]
  have hmap_apply : ∀ {n : ℕ}, 2 ≤ n → (s : ℝ) →
      (logLengthProbMeasure n κ hκ : Measure ℝ).real (Set.Iic s) =
        (normalizedCompleteLoopMeasure n κ).real {ξ | normalizedLogLength ξ ≤ s} := by
    intro n hn s
    rw [coe_logLengthProbMeasure_of_two_le hn hκ,
      map_measureReal_apply Measurable.of_discrete measurableSet_Iic]
    rfl
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [max_eq_left ht0, min_eq_right zero_le_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [hmap_apply hn t]
    have hemp : {ξ : DiscreteLoop (SimpleGraph.completeGraph (Fin n)) |
        normalizedLogLength ξ ≤ t} = ∅ := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      have hlen2 : (2 : ℝ) ≤ (ξ.length : ℝ) := Nat.ofNat_le_cast.mpr ξ.two_le_length
      have hpos : 0 < normalizedLogLength ξ :=
        div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))
      exact ht0.trans_lt hpos
    rw [hemp, measureReal_empty]
  · rcases lt_or_ge t 1 with ht1 | ht1
    · rw [max_eq_right ht0.le, min_eq_right ht1.le]
      refine (tendsto_normalizedCompleteLoopMeasure_normalizedLogLength_le hκ ⟨ht0, ht1⟩).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      exact (hmap_apply hn t).symm
    · rw [max_eq_right ht0.le, min_eq_left ht1, Metric.tendsto_atTop]
      intro ε hε
      let s : ℝ := max (1 / 2) (1 - ε / 2)
      have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
      have hs_tendsto := tendsto_normalizedCompleteLoopMeasure_normalizedLogLength_le hκ hs_Ioo
      rw [Metric.tendsto_atTop] at hs_tendsto
      obtain ⟨N, hN⟩ := hs_tendsto (ε / 2) (half_pos hε)
      refine ⟨max N 2, fun n hn ↦ ?_⟩
      have hnN : N ≤ n := le_of_max_le_left hn
      have hn2 : 2 ≤ n := le_of_max_le_right hn
      have hs_close := hN n hnN
      rw [Real.dist_eq] at hs_close ⊢
      have hprob_le : (logLengthProbMeasure n κ hκ : Measure ℝ).real (Set.Iic t) ≤ 1 :=
        measureReal_le_one_of_prob _ _
      have hmono : (normalizedCompleteLoopMeasure n κ).real {ξ | normalizedLogLength ξ ≤ s} ≤
          (logLengthProbMeasure n κ hκ : Measure ℝ).real (Set.Iic t) := by
        rw [hmap_apply hn2 t]
        have _ : IsFiniteMeasure (normalizedCompleteLoopMeasure n κ) := by
          have _ := isProbabilityMeasure_normalizedCompleteLoopMeasure hn2 hκ
          infer_instance
        exact measureReal_mono fun ξ (hξ : normalizedLogLength ξ ≤ s) ↦
          hξ.trans (hs_Ioo.2.le.trans ht1)
      have hs_ge : 1 - ε / 2 ≤ s := le_max_right _ _
      have hlow_s : s - ε / 2 <
          (normalizedCompleteLoopMeasure n κ).real {ξ | normalizedLogLength ξ ≤ s} := by
        linarith [(abs_lt.mp hs_close).1]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Weak convergence of the normalized logarithmic loop length law `logLengthProbMeasure n κ hκ`
toward the uniform probability measure `uniformIccProbMeasure` on `[0, 1]` as `n → ∞`. -/
theorem tendsto_logLengthProbMeasure_uniformIcc {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ ↦ logLengthProbMeasure n κ hκ) atTop (𝓝 uniformIccProbMeasure) := by
  let S : Set (Set ℝ) := {s | ∃ a b : ℝ, a < b ∧ s = Set.Ioc a b}
  have hS : IsPiSystem S := by
    rintro s₁ ⟨a₁, b₁, _, rfl⟩ s₂ ⟨a₂, b₂, _, rfl⟩ hne
    rw [Set.Ioc_inter_Ioc] at hne ⊢
    obtain ⟨x, hx₁, hx₂⟩ := hne
    exact ⟨max a₁ a₂, min b₁ b₂, lt_of_lt_of_le hx₁ hx₂, rfl⟩
  have hmeas : ∀ s ∈ S, MeasurableSet s := by
    rintro _ ⟨_, _, _, rfl⟩; exact measurableSet_Ioc
  have hnhds : ∀ u : Set ℝ, IsOpen u → ∀ x ∈ u, ∃ s ∈ S, s ∈ 𝓝 x ∧ s ⊆ u := by
    intro u hu x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hu x hx
    refine ⟨Set.Ioc (x - r / 2) (x + r / 2), ⟨x - r / 2, x + r / 2, by linarith, rfl⟩,
      Ioc_mem_nhds (by linarith) (by linarith), fun y hy ↦ hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine hS.tendsto_probabilityMeasure_of_tendsto_of_mem hmeas hnhds ?_
  rintro _ ⟨a, b, hab, rfl⟩
  rw [← NNReal.tendsto_coe]
  simp_rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
  have hsdiff : ∀ ν : Measure ℝ, [IsProbabilityMeasure ν] →
      ν.real (Set.Ioc a b) = ν.real (Set.Iic b) - ν.real (Set.Iic a) := by
    intro ν _
    have hdiff : Set.Ioc a b = Set.Iic b \ Set.Iic a := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Iic, not_le]
      exact and_comm
    rw [hdiff, measureReal_sdiff (Set.Iic_subset_Iic.mpr hab.le) measurableSet_Iic]
  simp_rw [hsdiff]
  exact (tendsto_logLengthProbMeasure_real_Iic hκ b).sub
    (tendsto_logLengthProbMeasure_real_Iic hκ a)

end NormalizedLoopMeasure


end Papers.arxiv_2504_16976

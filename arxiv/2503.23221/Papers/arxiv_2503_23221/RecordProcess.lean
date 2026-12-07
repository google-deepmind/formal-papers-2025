module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rolando Rubilar-Torrealba, Lisandro Fermin, and Soledad Torres, "Modeling Maximum drawdown Records
with Piecewise Deterministic Markov Processe in Capital Markets", arXiv:2503.23221 (v1),
https://arxiv.org/abs/2503.23221. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Papers.arxiv_2503_23221.Preliminaries

/-!
# Piecewise Deterministic Record Process: Path Construction and Lemma 1 (`arXiv:2503.23221`, §2.2)

Formalizes the sample-path construction of the maximum drawdown record process
`(R_t)_{t \in \mathbb{R}_+}` and Lemma 1 from Section 2.2
(`Definition of record process`) of
Rolando Rubilar-Torrealba, Lisandro Fermin, and Soledad Torres, *Modeling Maximum drawdown Records
with Piecewise Deterministic Markov Processe in Capital Markets* (`arXiv:2503.23221v1`).

## Main declarations

- **Pathwise jump updates and jump sizes**: `recordUpdate`, `recordState`, `recordJumpSize`,
  `recordState_jump_diff`, `one_sub_recordState`, `recordJumpSize_eq_prod`, `recordState_eq_sum`,
  `recordState_mem_Icc`, `recordState_mono`.
- **Continuous-time record process and Lemma 1**: `recordProcess`, `zeroRecordProcess`,
  `summable_recordJumpSize_indicator`, `zeroRecordProcess_eq_tsum`,
  `lemma1_recordProcess_decomposition`, `recordProcess_eq_of_mem_Ico`, `recordProcess_mem_Icc`,
  `recordProcess_mono_time`.

## Source correspondence

- Section 2.2, Assumption 1: piecewise-constant paths between jump times
  `T_n`, relative jump sizes `\Delta_n = \rho(1 - r_{n-1})` with `\rho \sim G_i` on `[0, 1]`, and
  exponential holding rates `\lambda_i > 0`.
- Eq. (5): series representation
  `R_t = r + \sum_{k \ge 1} \Delta_k \mathbf{1}_{t \ge T_k}`.
- Lemma 1: affine scaling
  `R_t = R_0 + (1 - R_0) R_t^0`.
-/

public section

open Filter Finset Function Set
open scoped BigOperators Topology

namespace Papers.arxiv_2503_23221

/-! ### 1. Pathwise Record Updates and Discrete Jump-Epoch States -/

section PathwiseRecordProcess

/-- Post-jump record value `r + ρ * (1 - r)` when the current record is `r` and the relative
remaining-drawdown jump fraction is `ρ` (Assumption 1(ii)). -/
@[expose] def recordUpdate (r ρ : ℝ) : ℝ :=
  r + ρ * (1 - r)

/-- Definitional unfolding of `recordUpdate`. -/
theorem recordUpdate_def (r ρ : ℝ) : recordUpdate r ρ = r + ρ * (1 - r) := rfl

/-- Pointwise evaluation of `recordUpdate`. -/
@[simp, grind =]
theorem recordUpdate_apply (r ρ : ℝ) : recordUpdate r ρ = r + ρ * (1 - r) := rfl

/-- Complement identity `1 - (r + ρ * (1 - r)) = (1 - ρ) * (1 - r)`. -/
theorem one_sub_recordUpdate (r ρ : ℝ) : 1 - recordUpdate r ρ = (1 - ρ) * (1 - r) := by
  rw [recordUpdate_def]
  ring

/-- With zero jump fraction `ρ = 0`, `recordUpdate r 0 = r`. -/
theorem recordUpdate_zero_right (r : ℝ) : recordUpdate r 0 = r := by
  simp

/-- With unit jump fraction `ρ = 1`, `recordUpdate r 1 = 1`. -/
theorem recordUpdate_one_right (r : ℝ) : recordUpdate r 1 = 1 := by
  simp

/-- Unit-interval invariance of `recordUpdate`: if `r ∈ [0, 1]` and `ρ ∈ [0, 1]`, then
`r + ρ * (1 - r) ∈ [0, 1]`. -/
theorem recordUpdate_mem_Icc {r ρ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) : recordUpdate r ρ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · exact add_nonneg hr.1 (mul_nonneg hρ.1 (sub_nonneg.mpr hr.2))
  · rw [← sub_nonneg, one_sub_recordUpdate]
    exact mul_nonneg (sub_nonneg.mpr hρ.2) (sub_nonneg.mpr hr.2)

/-- Monotonicity of a single jump update: `r ≤ recordUpdate r ρ` whenever `r ≤ 1` and `0 ≤ ρ`. -/
theorem le_recordUpdate_of_nonneg {r ρ : ℝ} (hr : r ≤ 1) (hρ : 0 ≤ ρ) :
    r ≤ recordUpdate r ρ := by
  rw [recordUpdate_def]
  exact le_add_of_nonneg_right (mul_nonneg hρ (sub_nonneg.mpr hr))

/-- Upper bound `recordUpdate r ρ ≤ 1` whenever `r ≤ 1` and `ρ ≤ 1`. -/
theorem recordUpdate_le_one {r ρ : ℝ} (hr : r ≤ 1) (hρ : ρ ≤ 1) :
    recordUpdate r ρ ≤ 1 := by
  rw [← sub_nonneg, one_sub_recordUpdate]
  exact mul_nonneg (sub_nonneg.mpr hρ) (sub_nonneg.mpr hr)

/-- Discrete jump-epoch record sequence `r_n = R_{T_n}` starting from `r_0 = r` and updated via
`r_{n+1} = r_n + ρ_{n+1} (1 - r_n)` (Assumption 1(i)–(ii)). -/
@[expose] def recordState (r : ℝ) (ρ : ℕ → ℝ) : ℕ → ℝ
  | 0 => r
  | n + 1 => recordUpdate (recordState r ρ n) (ρ (n + 1))

/-- At jump index `0`, `recordState r ρ 0 = r`. -/
@[simp, grind =]
theorem recordState_zero (r : ℝ) (ρ : ℕ → ℝ) : recordState r ρ 0 = r := rfl

/-- Step recurrence `recordState r ρ (n + 1) = recordUpdate (recordState r ρ n) (ρ (n + 1))`. -/
@[simp, grind =]
theorem recordState_succ (r : ℝ) (ρ : ℕ → ℝ) (n : ℕ) :
    recordState r ρ (n + 1) = recordUpdate (recordState r ρ n) (ρ (n + 1)) := rfl

/-- Record jump size `Δ_k = ρ_k (1 - r_{k-1})` at jump epoch `k ≥ 1` (and `0` at `k = 0`). -/
@[expose] def recordJumpSize (r : ℝ) (ρ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => ρ (k + 1) * (1 - recordState r ρ k)

/-- At index `0`, `recordJumpSize r ρ 0 = 0`. -/
@[simp, grind =]
theorem recordJumpSize_zero (r : ℝ) (ρ : ℕ → ℝ) : recordJumpSize r ρ 0 = 0 := rfl

/-- At jump epoch `k + 1`, `recordJumpSize r ρ (k + 1) = ρ (k + 1) * (1 - recordState r ρ k)`. -/
@[simp, grind =]
theorem recordJumpSize_succ (r : ℝ) (ρ : ℕ → ℝ) (k : ℕ) :
    recordJumpSize r ρ (k + 1) = ρ (k + 1) * (1 - recordState r ρ k) := rfl

/-- Step increment identity `r_{k+1} - r_k = Δ_{k+1}` (Figure 1). -/
theorem recordState_jump_diff (r : ℝ) (ρ : ℕ → ℝ) (k : ℕ) :
    recordState r ρ (k + 1) - recordState r ρ k = recordJumpSize r ρ (k + 1) := by
  rw [recordState_succ, recordUpdate_def, recordJumpSize_succ]
  ring

/-- Multiplicative remaining-gap identity after `n` jumps:
`1 - r_n = (1 - r) * ∏_{i=1}^n (1 - ρ_i)`. -/
theorem one_sub_recordState (r : ℝ) (ρ : ℕ → ℝ) (n : ℕ) :
    1 - recordState r ρ n = (1 - r) * ∏ i ∈ Finset.Icc 1 n, (1 - ρ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [recordState_succ, one_sub_recordUpdate, ih, Finset.prod_Icc_succ_top (by omega)]
    ring

/-- Explicit product formula for the `k`-th jump size (`k ≥ 1`):
`Δ_k = (1 - r) * (ρ_k * ∏_{i=1}^{k-1} (1 - ρ_i))` (proof of Lemma 1). -/
theorem recordJumpSize_eq_prod (r : ℝ) (ρ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    recordJumpSize r ρ k =
      (1 - r) * (ρ k * ∏ i ∈ Finset.Icc 1 (k - 1), (1 - ρ i)) := by
  cases k with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel, recordJumpSize_succ, one_sub_recordState]
    ring

/-- Cumulative sum identity `r_n = r + ∑_{k=1}^n Δ_k`. -/
theorem recordState_eq_sum (r : ℝ) (ρ : ℕ → ℝ) (n : ℕ) :
    recordState r ρ n = r + ∑ k ∈ Finset.Icc 1 n, recordJumpSize r ρ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), recordState_succ, recordUpdate_def,
      recordJumpSize_succ, ih]
    ring

/-- Telescoping product-sum identity for jump fractions:
`∑_{k=1}^n ρ_k ∏_{i=1}^{k-1} (1 - ρ_i) = 1 - ∏_{i=1}^n (1 - ρ_i)`. -/
theorem sum_jumpProd_eq (ρ : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (ρ k * ∏ i ∈ Finset.Icc 1 (k - 1), (1 - ρ i)) =
      1 - ∏ i ∈ Finset.Icc 1 n, (1 - ρ i) := by
  have h := recordState_eq_sum 0 ρ n
  have h1 := one_sub_recordState 0 ρ n
  simp only [sub_zero, one_mul] at h1
  rw [zero_add] at h
  have hcongr : ∑ k ∈ Finset.Icc 1 n, recordJumpSize 0 ρ k =
      ∑ k ∈ Finset.Icc 1 n, (ρ k * ∏ i ∈ Finset.Icc 1 (k - 1), (1 - ρ i)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [recordJumpSize_eq_prod 0 ρ (Finset.mem_Icc.mp hk).1, sub_zero, one_mul]
  linarith

/-- Whenever `r ≤ 1` and `ρ k ∈ [0, 1]` for all `k ≥ 1`, every jump-epoch state `r_n` lies
in `[r, 1]`. -/
theorem recordState_mem_Icc {r : ℝ} {ρ : ℕ → ℝ} (hr : r ≤ 1)
    (hρ : ∀ k ≥ 1, ρ k ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    recordState r ρ n ∈ Set.Icc r 1 := by
  induction n with
  | zero => exact ⟨le_rfl, hr⟩
  | succ n ih =>
    rw [recordState_succ]
    have hρn := hρ (n + 1) (by omega)
    exact ⟨ih.1.trans (le_recordUpdate_of_nonneg ih.2 hρn.1), recordUpdate_le_one ih.2 hρn.2⟩

/-- Whenever `r ≤ 1` and `ρ k ∈ [0, 1]` for all `k ≥ 1`, `n ↦ recordState r ρ n` is
monotone nondecreasing. -/
theorem recordState_mono {r : ℝ} {ρ : ℕ → ℝ} (hr : r ≤ 1)
    (hρ : ∀ k ≥ 1, ρ k ∈ Set.Icc (0 : ℝ) 1) : Monotone (recordState r ρ) := by
  intro m n hmn
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    rfl
  | succ n ih =>
    rcases Nat.of_le_succ hmn with h | rfl
    · refine (ih h).trans ?_
      rw [recordState_succ]
      exact le_recordUpdate_of_nonneg (recordState_mem_Icc hr hρ n).2 (hρ (n + 1) (by omega)).1
    · rfl

/-! ### 2. Continuous-Time Record Process and Lemma 1 -/

/-- Continuous-time **record process** `(R_t)_{t ∈ ℝ_+}` defined by Eq. (5):
`R_t = r + ∑_{k ≥ 1} Δ_k 1_{t ≥ T_k}`. -/
@[expose] noncomputable def recordProcess (r : ℝ) (ρ : ℕ → ℝ) (T : ℕ → ℝ) (t : ℝ) : ℝ :=
  r + ∑' k : ℕ, if 1 ≤ k ∧ T k ≤ t then recordJumpSize r ρ k else 0

/-- Definitional unfolding of `recordProcess`. -/
theorem recordProcess_def (r : ℝ) (ρ : ℕ → ℝ) (T : ℕ → ℝ) (t : ℝ) :
    recordProcess r ρ T t =
      r + ∑' k : ℕ, if 1 ≤ k ∧ T k ≤ t then recordJumpSize r ρ k else 0 := rfl

/-- Zero-initial-record process `(R_t^0)_{t ∈ ℝ_+}` obtained when `R_0^0 = 0`
(Lemma 1, Eq. (7)). -/
@[expose] noncomputable def zeroRecordProcess (ρ : ℕ → ℝ) (T : ℕ → ℝ) (t : ℝ) : ℝ :=
  recordProcess 0 ρ T t

/-- Definitional unfolding of `zeroRecordProcess`. -/
theorem zeroRecordProcess_def (ρ : ℕ → ℝ) (T : ℕ → ℝ) (t : ℝ) :
    zeroRecordProcess ρ T t = recordProcess 0 ρ T t := rfl

private lemma jumpProd_nonneg {ρ : ℕ → ℝ} (hρ : ∀ k ≥ 1, ρ k ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ ρ k * ∏ i ∈ Finset.Icc 1 (k - 1), (1 - ρ i) := by
  refine mul_nonneg (hρ k hk).1 (Finset.prod_nonneg fun i hi ↦ ?_)
  exact sub_nonneg.mpr (hρ i (Finset.mem_Icc.mp hi).1).2

private lemma sum_range_jumpProd_indicator_le {ρ : ℕ → ℝ}
    (hρ : ∀ k ≥ 1, ρ k ∈ Set.Icc (0 : ℝ) 1) (T : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n,
      (if 1 ≤ k ∧ T k ≤ t then ρ k * ∏ i ∈ Finset.Icc 1 (k - 1), (1 - ρ i) else 0) ≤ 1 := by
  calc ∑ k ∈ Finset.range n,
        (if 1 ≤ k ∧ T k ≤ t then ρ k * ∏ i ∈ Finset.Icc 1 (k - 1), (1 - ρ i) else 0)
      ≤ ∑ k ∈ Finset.range n,
        (if 1 ≤ k then ρ k * ∏ i ∈ Finset.Icc 1 (k - 1), (1 - ρ i) else 0) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hk1 : 1 ≤ k
        · by_cases hkt : T k ≤ t
          · simp [hk1, hkt]
          · simp [hk1, hkt, jumpProd_nonneg hρ hk1]
        · simp [hk1]
    _ ≤ ∑ k ∈ Finset.Icc 1 n, (ρ k * ∏ i ∈ Finset.Icc 1 (k - 1), (1 - ρ i)) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k hk _ ↦
          jumpProd_nonneg hρ (Finset.mem_Icc.mp hk).1
        intro k hk
        rw [Finset.mem_filter, Finset.mem_range] at hk
        exact Finset.mem_Icc.mpr ⟨hk.2, hk.1.le⟩
    _ = 1 - ∏ i ∈ Finset.Icc 1 n, (1 - ρ i) := sum_jumpProd_eq ρ n
    _ ≤ 1 := by
        refine sub_le_self 1 (Finset.prod_nonneg fun i hi ↦ ?_)
        exact sub_nonneg.mpr (hρ i (Finset.mem_Icc.mp hi).1).2

private lemma summable_jumpProd_indicator {ρ : ℕ → ℝ}
    (hρ : ∀ k ≥ 1, ρ k ∈ Set.Icc (0 : ℝ) 1) (T : ℕ → ℝ) (t : ℝ) :
    Summable (fun k : ℕ ↦
      if 1 ≤ k ∧ T k ≤ t then ρ k * ∏ i ∈ Finset.Icc 1 (k - 1), (1 - ρ i) else 0) := by
  refine summable_of_sum_range_le (c := 1) (fun k ↦ ?_)
    (sum_range_jumpProd_indicator_le hρ T t)
  split_ifs with hk
  · exact jumpProd_nonneg hρ hk.1
  · exact le_rfl

/-- Summability of the infinite series in Eq. (5) for all `r : ℝ` and
`ρ_k ∈ [0, 1]`. -/
theorem summable_recordJumpSize_indicator {r : ℝ} {ρ : ℕ → ℝ}
    (hρ : ∀ k ≥ 1, ρ k ∈ Set.Icc (0 : ℝ) 1) (T : ℕ → ℝ) (t : ℝ) :
    Summable (fun k : ℕ ↦ if 1 ≤ k ∧ T k ≤ t then recordJumpSize r ρ k else 0) := by
  have hcongr : (fun k : ℕ ↦ if 1 ≤ k ∧ T k ≤ t then recordJumpSize r ρ k else 0) =
      fun k : ℕ ↦ (1 - r) *
        (if 1 ≤ k ∧ T k ≤ t then ρ k * ∏ i ∈ Finset.Icc 1 (k - 1), (1 - ρ i) else 0) := by
    ext k
    split_ifs with hk
    · exact recordJumpSize_eq_prod r ρ hk.1
    · simp
  rw [hcongr]
  exact (summable_jumpProd_indicator hρ T t).mul_left (1 - r)

/-- Explicit series representation of `zeroRecordProcess`:
`R_t^0 = ∑_{k ≥ 1} ρ_k (∏_{i=1}^{k-1} (1 - ρ_i)) 1_{t ≥ T_k}`. -/
theorem zeroRecordProcess_eq_tsum (ρ : ℕ → ℝ) (T : ℕ → ℝ) (t : ℝ) :
    zeroRecordProcess ρ T t =
      ∑' k : ℕ, if 1 ≤ k ∧ T k ≤ t then
        ρ k * ∏ i ∈ Finset.Icc 1 (k - 1), (1 - ρ i) else 0 := by
  rw [zeroRecordProcess_def, recordProcess_def, zero_add]
  refine tsum_congr fun k ↦ ?_
  split_ifs with hk
  · rw [recordJumpSize_eq_prod 0 ρ hk.1, sub_zero, one_mul]
  · rfl

/-- **Lemma 1**: for initial
record `r` and jump fractions `ρ_k`, the record process decomposes affinely as
`R_t = R_0 + (1 - R_0) R_t^0`. -/
theorem lemma1_recordProcess_decomposition (r : ℝ) (ρ : ℕ → ℝ) (T : ℕ → ℝ) (t : ℝ) :
    recordProcess r ρ T t = r + (1 - r) * zeroRecordProcess ρ T t := by
  rw [recordProcess_def, zeroRecordProcess_eq_tsum]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  split_ifs with hk
  · exact recordJumpSize_eq_prod r ρ hk.1
  · simp

/-- Piecewise-constant path identity preceding Eq. (5): for monotone jump times `T`, on the
inter-jump interval `[T_n, T_{n+1})` the continuous-time record process equals
`r_n = r + ∑_{k=1}^n Δ_k`. -/
theorem recordProcess_eq_of_mem_Ico (r : ℝ) (ρ : ℕ → ℝ) {T : ℕ → ℝ} (hmono : Monotone T)
    {n : ℕ} {t : ℝ} (hlo : T n ≤ t) (hhi : t < T (n + 1)) :
    recordProcess r ρ T t = recordState r ρ n := by
  rw [recordProcess_def, recordState_eq_sum]
  congr 1
  have hvanish : ∀ k ∉ Finset.Icc 1 n,
      (if 1 ≤ k ∧ T k ≤ t then recordJumpSize r ρ k else 0) = 0 := by
    intro k hk
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    split_ifs with hc
    · rcases hk with hk0 | hkn
      · omega
      · have hle : T (n + 1) ≤ T k := hmono hkn
        linarith
    · rfl
  rw [tsum_eq_sum hvanish]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_Icc.mp hk
  have hTk : T k ≤ t := (hmono hk'.2).trans hlo
  simp [hk'.1, hTk]

/-- Range invariance: when `r ≤ 1` and `ρ_k ∈ [0, 1]` for all `k ≥ 1`, `R_t ∈ [r, 1]` for all
`t : ℝ` (and in particular `R_t ∈ [0, 1]` whenever `r ∈ [0, 1]`). -/
theorem recordProcess_mem_Icc {r : ℝ} {ρ : ℕ → ℝ} (hr : r ≤ 1)
    (hρ : ∀ k ≥ 1, ρ k ∈ Set.Icc (0 : ℝ) 1) (T : ℕ → ℝ) (t : ℝ) :
    recordProcess r ρ T t ∈ Set.Icc r 1 := by
  rw [lemma1_recordProcess_decomposition, zeroRecordProcess_eq_tsum]
  have hs := summable_jumpProd_indicator hρ T t
  have hnonneg : 0 ≤ ∑' k : ℕ,
      if 1 ≤ k ∧ T k ≤ t then ρ k * ∏ i ∈ Finset.Icc 1 (k - 1), (1 - ρ i) else 0 :=
    tsum_nonneg fun k ↦ by
      split_ifs with hk
      · exact jumpProd_nonneg hρ hk.1
      · exact le_rfl
  have hle_one : (∑' k : ℕ,
      if 1 ≤ k ∧ T k ≤ t then ρ k * ∏ i ∈ Finset.Icc 1 (k - 1), (1 - ρ i) else 0) ≤ 1 := by
    refine hs.tsum_le_of_sum_le fun s ↦ ?_
    obtain ⟨n, hn⟩ := s.exists_nat_subset_range
    refine (Finset.sum_le_sum_of_subset_of_nonneg hn fun k _ _ ↦ ?_).trans
      (sum_range_jumpProd_indicator_le hρ T t n)
    split_ifs with hk
    · exact jumpProd_nonneg hρ hk.1
    · exact le_rfl
  have hr1 : 0 ≤ 1 - r := sub_nonneg.mpr hr
  refine ⟨le_add_of_nonneg_right (mul_nonneg hr1 hnonneg), ?_⟩
  nlinarith

/-- Time monotonicity of the record process: for `r ≤ 1` and `ρ_k ∈ [0, 1]`,
`t ↦ recordProcess r ρ T t` is monotone nondecreasing. -/
theorem recordProcess_mono_time {r : ℝ} {ρ : ℕ → ℝ} (hr : r ≤ 1)
    (hρ : ∀ k ≥ 1, ρ k ∈ Set.Icc (0 : ℝ) 1) (T : ℕ → ℝ) :
    Monotone (recordProcess r ρ T) := by
  intro s t hst
  rw [recordProcess_def, recordProcess_def]
  refine add_le_add_right ?_ r
  refine (summable_recordJumpSize_indicator hρ T s).tsum_le_tsum (fun k ↦ ?_)
    (summable_recordJumpSize_indicator hρ T t)
  have hjk : 0 ≤ recordJumpSize r ρ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [recordJumpSize_eq_prod r ρ hk]
      exact mul_nonneg (sub_nonneg.mpr hr) (jumpProd_nonneg hρ hk)
  by_cases hk1 : 1 ≤ k
  · by_cases hks : T k ≤ s
    · simp [hk1, hks, hks.trans hst]
    · by_cases hkt : T k ≤ t
      · simp [hk1, hks, hkt, hjk]
      · simp [hk1, hks, hkt]
  · simp [hk1]

end PathwiseRecordProcess

end Papers.arxiv_2503_23221

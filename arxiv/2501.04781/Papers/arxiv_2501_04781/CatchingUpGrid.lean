/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Maximiliano Lioi,
   Emilio Vilches, "Inexact Catching-Up Algorithm for Moreau's Sweeping Processes",
   arXiv:2501.04781, https://arxiv.org/abs/2501.04781. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04781.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Inexact Catching-Up Algorithm: Grid Partition, Measurable Selection, and Iterates

Formalization of the grid construction, Proposition 3.1, and recursive iterate existence in
Section 3 of Garrido–Lioi–Vilches (`arXiv:2501.04781`):

1. **Grid partition & piecewise interpolation**: Basic properties of `gridTime`, `gridStepLeft`
   ($\delta_n$), `gridStepRight` ($\theta_n$), and `inexactCatchingUpInterp` ($x_n$), including
   continuity on $[0, T]$, agreement at grid points, and almost-everywhere derivative formulas.
2. **Measurable approximate selection (Proposition 3.1)**: Existence of a measurable selection
   $f(\cdot, x)$ of $\mathrm{proj}_{F(t, x)}^\gamma(0)$ (`HypF3`) when $\mathcal{H}$ is a
   separable Hilbert space and $F(\cdot, x)$ is Lebesgue measurable with nonempty closed values.
3. **Iterate existence**: Recursive existence of discrete iterates `xGrid` and piecewise
   interpolants `xCurve` satisfying `IsInexactCatchingUpSeq`.

## Main declarations

- `Papers.arxiv_2501_04781.continuousOn_inexactCatchingUpInterp`
- `Papers.arxiv_2501_04781.ae_hasDerivAt_inexactCatchingUpInterp`
- `Papers.arxiv_2501_04781.exists_hypF3_of_separableSpace` (Proposition 3.1).
- `Papers.arxiv_2501_04781.exists_inexactCatchingUpSeq` (existence of algorithm iterates).

## Source correspondence

- `Inexact_Catching-Up_Algorithm_for_Moreau_s_Sweeping_Processes_arxiv.tex` (`arXiv:2501.04781`):
  - Section 3: Eq. (7)–(8),
    step functions $\delta_n, \theta_n$, and Proposition 3.1.

## Formalization Notes

None.
-/

public section

open Filter intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2501_04781

/-! ### Grid Partition and Piecewise Interpolation Lemmas -/

section GridAndInterp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- At index `0`, `gridTime T n 0 = 0`. -/
@[simp]
theorem gridTime_zero (T : ℝ) (n : ℕ) : gridTime T n 0 = 0 := by
  simp [gridTime_def]

/-- At index `n` (with `0 < n`), `gridTime T n n = T`. -/
theorem gridTime_self {T : ℝ} {n : ℕ} (hn : 0 < n) : gridTime T n n = T := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [gridTime_def, mul_div_cancel₀ T hn0]

/-- Step relation `gridTime T n (k + 1) = gridTime T n k + T / n`. -/
theorem gridTime_succ (T : ℝ) (n k : ℕ) :
    gridTime T n (k + 1) = gridTime T n k + T / (n : ℝ) := by
  simp only [gridTime_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Monotonicity of `gridTime T n` in the grid index when `0 ≤ T`. -/
theorem gridTime_mono {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    gridTime T n k₁ ≤ gridTime T n k₂ := by
  simp only [gridTime_def]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (div_nonneg hT (Nat.cast_nonneg n))

/-- Strict monotonicity of `gridTime T n` in the grid index when `0 < T` and `0 < n`. -/
theorem gridTime_strictMono {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {k₁ k₂ : ℕ}
    (hk : k₁ < k₂) :
    gridTime T n k₁ < gridTime T n k₂ := by
  simp only [gridTime_def]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hk) (div_pos hT (Nat.cast_pos.mpr hn))

/-- Every grid node `gridTime T n k` (`k ≤ n`) belongs to `Set.Icc 0 T`. -/
theorem gridTime_mem_Icc {T : ℝ} (hT : 0 ≤ T) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    gridTime T n k ∈ Set.Icc 0 T := by
  refine ⟨?_, ?_⟩
  · rw [← gridTime_zero T n]
    exact gridTime_mono hT n (Nat.zero_le k)
  · calc gridTime T n k ≤ gridTime T n n := gridTime_mono hT n hk
      _ = T := gridTime_self hn

/-- Exact grid cell indices and endpoint equalities for `gridStepLeft` and `gridStepRight`
on `Set.Icc 0 T`. -/
theorem grid_index_spec {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    let k : ℕ := if t = T then n - 1 else ⌊t / (T / (n : ℝ))⌋₊
    k < n ∧ gridStepLeft T n t = gridTime T n k ∧ gridStepRight T n t = gridTime T n (k + 1) ∧
      t ∈ Set.Icc (gridTime T n k) (gridTime T n (k + 1)) := by
  dsimp only
  have hμ : 0 < T / (n : ℝ) := div_pos hT (Nat.cast_pos.mpr hn)
  by_cases htT : t = T
  · simp only [htT, ↓reduceIte]
    have hk_lt : n - 1 < n := Nat.sub_lt hn zero_lt_one
    have hk_succ : n - 1 + 1 = n := Nat.sub_add_cancel hn
    refine ⟨hk_lt, ?_, ?_, ?_, ?_⟩
    · simp [gridStepLeft_def]
    · simp [gridStepRight_def, hk_succ, gridTime_self hn]
    · have h0 : 0 ≤ T / (n : ℝ) := div_nonneg hT.le (Nat.cast_nonneg n)
      have hT_eq : gridTime T n (n - 1) + T / (n : ℝ) = T := by
        rw [← gridTime_succ, hk_succ, gridTime_self hn]
      linarith
    · rw [hk_succ, gridTime_self hn]
  · simp only [htT, ↓reduceIte]
    set k : ℕ := ⌊t / (T / (n : ℝ))⌋₊
    have ht_lt_T : t < T := lt_of_le_of_ne ht.2 htT
    have hdiv_nonneg : 0 ≤ t / (T / (n : ℝ)) := div_nonneg ht.1 hμ.le
    have hdiv_lt : t / (T / (n : ℝ)) < (n : ℝ) := by
      rw [div_lt_iff₀ hμ]
      calc t < T := ht_lt_T
        _ = (n : ℝ) * (T / (n : ℝ)) := (mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hn.ne')).symm
    have hk_lt : k < n := (Nat.floor_lt hdiv_nonneg).mpr hdiv_lt
    have hlow : gridTime T n k ≤ t := by
      simpa [gridTime_def] using (le_div_iff₀ hμ).mp (Nat.floor_le hdiv_nonneg)
    have hhigh : t < gridTime T n (k + 1) := by
      simpa [gridTime_def] using (div_lt_iff₀ hμ).mp (Nat.lt_floor_add_one (t / (T / (n : ℝ))))
    refine ⟨hk_lt, ?_, ?_, hlow, hhigh.le⟩
    · simp [gridStepLeft_def, htT, k]
    · simp [gridStepRight_def, htT, k]

/-- For `t ∈ Set.Icc 0 T`, `gridStepLeft T n t ∈ Set.Icc 0 T`. -/
theorem gridStepLeft_mem_Icc {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    gridStepLeft T n t ∈ Set.Icc 0 T := by
  obtain ⟨hk, hL, _, _⟩ := grid_index_spec hT hn ht
  rw [hL]
  exact gridTime_mem_Icc hT.le hn hk.le

/-- For `t ∈ Set.Icc 0 T`, `gridStepRight T n t ∈ Set.Icc 0 T`. -/
theorem gridStepRight_mem_Icc {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    gridStepRight T n t ∈ Set.Icc 0 T := by
  obtain ⟨hk, _, hR, _⟩ := grid_index_spec hT hn ht
  rw [hR]
  exact gridTime_mem_Icc hT.le hn (Nat.succ_le_of_lt hk)

/-- The step width `gridStepRight T n t - gridStepLeft T n t` equals `T / n`. -/
theorem gridStepRight_sub_gridStepLeft {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    gridStepRight T n t - gridStepLeft T n t = T / (n : ℝ) := by
  obtain ⟨_, hL, hR, _⟩ := grid_index_spec hT hn ht
  rw [hL, hR, gridTime_succ]
  ring

/-- `0 ≤ t - gridStepLeft T n t` for `t ∈ Set.Icc 0 T`. -/
theorem sub_gridStepLeft_nonneg {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    0 ≤ t - gridStepLeft T n t := by
  obtain ⟨_, hL, _, htIcc⟩ := grid_index_spec hT hn ht
  rw [hL]
  linarith [htIcc.1]

/-- `t - gridStepLeft T n t ≤ T / n` for `t ∈ Set.Icc 0 T`. -/
theorem sub_gridStepLeft_le {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    t - gridStepLeft T n t ≤ T / (n : ℝ) := by
  obtain ⟨_, hL, _, htIcc⟩ := grid_index_spec hT hn ht
  rw [hL]
  have := gridTime_succ T n (if t = T then n - 1 else ⌊t / (T / (n : ℝ))⌋₊)
  linarith [htIcc.2]

/-- `0 ≤ gridStepRight T n t - t` for `t ∈ Set.Icc 0 T`. -/
theorem gridStepRight_sub_self_nonneg {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    0 ≤ gridStepRight T n t - t := by
  obtain ⟨_, _, hR, htIcc⟩ := grid_index_spec hT hn ht
  rw [hR]
  linarith [htIcc.2]

/-- `gridStepRight T n t - t ≤ T / n` for `t ∈ Set.Icc 0 T`. -/
theorem gridStepRight_sub_self_le {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    gridStepRight T n t - t ≤ T / (n : ℝ) := by
  obtain ⟨_, _, hR, htIcc⟩ := grid_index_spec hT hn ht
  rw [hR, gridTime_succ]
  linarith [htIcc.1]

/-- `|gridStepRight T n t - t| ≤ T / n` for `t ∈ Set.Icc 0 T`. -/
theorem abs_gridStepRight_sub_le {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    |gridStepRight T n t - t| ≤ T / (n : ℝ) := by
  rw [abs_of_nonneg (gridStepRight_sub_self_nonneg hT hn ht)]
  exact gridStepRight_sub_self_le hT hn ht

/-- `|gridStepLeft T n t - t| ≤ T / n` for `t ∈ Set.Icc 0 T`. -/
theorem abs_gridStepLeft_sub_le {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    |gridStepLeft T n t - t| ≤ T / (n : ℝ) := by
  rw [abs_sub_comm, abs_of_nonneg (sub_gridStepLeft_nonneg hT hn ht)]
  exact sub_gridStepLeft_le hT hn ht

/-- Cross-grid distance `|gridStepRight T n t - gridStepRight T m t| ≤ T / n + T / m`. -/
theorem abs_gridStepRight_sub_gridStepRight_le {T : ℝ} (hT : 0 < T) {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |gridStepRight T n t - gridStepRight T m t| ≤ T / (n : ℝ) + T / (m : ℝ) := by
  calc |gridStepRight T n t - gridStepRight T m t|
      = |(gridStepRight T n t - t) - (gridStepRight T m t - t)| := by ring_nf
    _ ≤ |gridStepRight T n t - t| + |gridStepRight T m t - t| := abs_sub _ _
    _ ≤ T / (n : ℝ) + T / (m : ℝ) :=
        add_le_add (abs_gridStepRight_sub_le hT hn ht) (abs_gridStepRight_sub_le hT hm ht)

/-- On `Set.Ioo (gridTime T n k) (gridTime T n (k + 1))`, `gridStepLeft T n t = gridTime T n k`. -/
theorem gridStepLeft_eq_of_mem_Ioo {T : ℝ} (hT : 0 < T) {n k : ℕ} (hn : 0 < n) (hk : k < n)
    {t : ℝ} (ht : t ∈ Set.Ioo (gridTime T n k) (gridTime T n (k + 1))) :
    gridStepLeft T n t = gridTime T n k := by
  have hμ : 0 < T / (n : ℝ) := div_pos hT (Nat.cast_pos.mpr hn)
  have htT : t ≠ T := by
    have hle : gridTime T n (k + 1) ≤ T := (gridTime_mem_Icc hT.le hn (Nat.succ_le_of_lt hk)).2
    linarith [ht.2]
  have hfl : ⌊t / (T / (n : ℝ))⌋₊ = k := by
    rw [Nat.floor_eq_iff (div_nonneg ((gridTime_mem_Icc hT.le hn hk.le).1.trans ht.1.le) hμ.le)]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hμ]
      simpa [gridTime_def] using ht.1.le
    · rw [div_lt_iff₀ hμ]
      simpa [gridTime_def, Nat.cast_add, Nat.cast_one] using ht.2
  simp [gridStepLeft_def, htT, hfl]

/-- On `Set.Ioo (gridTime T n k) (gridTime T n (k + 1))`,
`gridStepRight T n t = gridTime T n (k + 1)`. -/
theorem gridStepRight_eq_of_mem_Ioo {T : ℝ} (hT : 0 < T) {n k : ℕ} (hn : 0 < n) (hk : k < n)
    {t : ℝ} (ht : t ∈ Set.Ioo (gridTime T n k) (gridTime T n (k + 1))) :
    gridStepRight T n t = gridTime T n (k + 1) := by
  have hμ : 0 < T / (n : ℝ) := div_pos hT (Nat.cast_pos.mpr hn)
  have htT : t ≠ T := by
    have hle : gridTime T n (k + 1) ≤ T := (gridTime_mem_Icc hT.le hn (Nat.succ_le_of_lt hk)).2
    linarith [ht.2]
  have hfl : ⌊t / (T / (n : ℝ))⌋₊ = k := by
    rw [Nat.floor_eq_iff (div_nonneg ((gridTime_mem_Icc hT.le hn hk.le).1.trans ht.1.le) hμ.le)]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hμ]
      simpa [gridTime_def] using ht.1.le
    · rw [div_lt_iff₀ hμ]
      simpa [gridTime_def, Nat.cast_add, Nat.cast_one] using ht.2
  simp [gridStepRight_def, htT, hfl]

/-- Formula for `inexactCatchingUpInterp` on `Set.Ioc (gridTime T n k) (gridTime T n (k + 1))`
(`k < n`). -/
theorem inexactCatchingUpInterp_eq_of_mem_Ioc {T : ℝ} (hT : 0 < T) {n k : ℕ} (hn : 0 < n)
    (hk : k < n) (f : ℝ → H → H) (xGrid : ℕ → H) {t : ℝ}
    (ht : t ∈ Set.Ioc (gridTime T n k) (gridTime T n (k + 1))) :
    inexactCatchingUpInterp T n f xGrid t =
      xGrid k +
        ((t - gridTime T n k) / (T / (n : ℝ))) •
          (xGrid (k + 1) - xGrid k - ∫ s in gridTime T n k..gridTime T n (k + 1), f s (xGrid k)) +
        ∫ s in gridTime T n k..t, f s (xGrid k) := by
  have hμ : 0 < T / (n : ℝ) := div_pos hT (Nat.cast_pos.mpr hn)
  have ht_pos : 0 < t := lt_of_le_of_lt (gridTime_mem_Icc hT.le hn hk.le).1 ht.1
  have hceil : ⌈t / (T / (n : ℝ))⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hμ]
      simpa [gridTime_def] using ht.1
    · rw [div_le_iff₀ hμ]
      simpa [gridTime_def, Nat.cast_add, Nat.cast_one] using ht.2
  have hmin : min (n - 1) ⌈t / (T / (n : ℝ))⌉₊.pred = k := by
    rw [hceil, Nat.pred_succ]
    exact min_eq_right (Nat.le_sub_one_of_lt hk)
  simp only [inexactCatchingUpInterp_def, not_le.mpr ht_pos, ↓reduceIte, hmin, gridTime_succ]

/-- At every grid point `gridTime T n k` (`k ≤ n`), `inexactCatchingUpInterp` equals `xGrid k`. -/
theorem inexactCatchingUpInterp_gridTime {T : ℝ} (hT : 0 < T) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (f : ℝ → H → H) (xGrid : ℕ → H) :
    inexactCatchingUpInterp T n f xGrid (gridTime T n k) = xGrid k := by
  cases k with
  | zero =>
    simp [inexactCatchingUpInterp_def]
  | succ j =>
    have hj : j < n := Nat.lt_of_succ_le hk
    have hμ_ne : T / (n : ℝ) ≠ 0 := (div_pos hT (Nat.cast_pos.mpr hn)).ne'
    have hmem : gridTime T n (j + 1) ∈ Set.Ioc (gridTime T n j) (gridTime T n (j + 1)) :=
      ⟨gridTime_strictMono hT hn (Nat.lt_succ_self j), le_rfl⟩
    rw [inexactCatchingUpInterp_eq_of_mem_Ioc hT hn hj f xGrid hmem, gridTime_succ,
      add_sub_cancel_left, div_self hμ_ne, one_smul]
    abel

/-- Evaluation of `inexactCatchingUpInterp` at `gridStepLeft` and `gridStepRight`. -/
theorem interp_at_grid_endpoints {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (f : ℝ → H → H) (xGrid : ℕ → H) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    let k : ℕ := if t = T then n - 1 else ⌊t / (T / (n : ℝ))⌋₊
    inexactCatchingUpInterp T n f xGrid (gridStepLeft T n t) = xGrid k ∧
      inexactCatchingUpInterp T n f xGrid (gridStepRight T n t) = xGrid (k + 1) := by
  obtain ⟨hk, hL, hR, _⟩ := grid_index_spec hT hn ht
  refine ⟨?_, ?_⟩
  · rw [hL]
    exact inexactCatchingUpInterp_gridTime hT hn hk.le f xGrid
  · rw [hR]
    exact inexactCatchingUpInterp_gridTime hT hn (Nat.succ_le_of_lt hk) f xGrid

/-- Continuity of `inexactCatchingUpInterp T n f xGrid` on `Set.Icc 0 T` when `f · (xGrid k)` is
interval-integrable on `[0, T]` for every `k < n`. -/
theorem continuousOn_inexactCatchingUpInterp {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (f : ℝ → H → H) (xGrid : ℕ → H)
    (hint : ∀ k < n, IntervalIntegrable (fun s ↦ f s (xGrid k)) volume 0 T) :
    ContinuousOn (inexactCatchingUpInterp T n f xGrid) (Set.Icc 0 T) := by
  have hpiece : ∀ k < n,
      ContinuousOn (inexactCatchingUpInterp T n f xGrid)
        (Set.Icc (gridTime T n k) (gridTime T n (k + 1))) := by
    intro k hk
    set tk : ℝ := gridTime T n k
    set tk1 : ℝ := gridTime T n (k + 1)
    set μ : ℝ := T / (n : ℝ)
    let g : ℝ → H := fun t ↦
      xGrid k + ((t - tk) / μ) • (xGrid (k + 1) - xGrid k - ∫ s in tk..tk1, f s (xGrid k)) +
        ∫ s in tk..t, f s (xGrid k)
    have htk_mem : tk ∈ Set.Icc 0 T := gridTime_mem_Icc hT.le hn hk.le
    have htk1_mem : tk1 ∈ Set.Icc 0 T := gridTime_mem_Icc hT.le hn (Nat.succ_le_of_lt hk)
    have htk_le : tk ≤ tk1 := gridTime_mono hT.le n (Nat.le_succ k)
    have hint_sub : IntervalIntegrable (fun s ↦ f s (xGrid k)) volume tk tk1 :=
      (hint k hk).mono_set (by
        rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le htk_le]
        exact Set.Icc_subset_Icc htk_mem.1 htk1_mem.2)
    have hg_cont : ContinuousOn g (Set.Icc tk tk1) := by
      have hlin : ContinuousOn (fun t : ℝ ↦
          xGrid k + ((t - tk) / μ) • (xGrid (k + 1) - xGrid k - ∫ s in tk..tk1, f s (xGrid k)))
          (Set.Icc tk tk1) :=
        continuousOn_const.add
          (((continuousOn_id.sub continuousOn_const).div_const μ).smul continuousOn_const)
      have hint_cont : ContinuousOn (fun t : ℝ ↦ ∫ s in tk..t, f s (xGrid k)) (Set.Icc tk tk1) :=
        Set.uIcc_of_le htk_le ▸
          intervalIntegral.continuousOn_primitive_interval' hint_sub Set.left_mem_uIcc
      exact hlin.add hint_cont
    refine hg_cont.congr fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · rw [inexactCatchingUpInterp_gridTime hT hn hk.le f xGrid]
      simp [g, tk]
    · exact inexactCatchingUpInterp_eq_of_mem_Ioc hT hn hk f xGrid ⟨hlt, ht.2⟩
  have hprefix : ∀ m ≤ n,
      ContinuousOn (inexactCatchingUpInterp T n f xGrid) (Set.Icc 0 (gridTime T n m)) := by
    intro m hm
    induction m with
    | zero =>
      rw [gridTime_zero, Set.Icc_self]
      exact continuousOn_singleton _ _
    | succ k ih =>
      have hk : k < n := Nat.lt_of_succ_le hm
      have hsub : gridTime T n k ≤ gridTime T n (k + 1) :=
        gridTime_mono hT.le n (Nat.le_succ k)
      have h0 : 0 ≤ gridTime T n k := (gridTime_mem_Icc hT.le hn hk.le).1
      rw [← Set.Icc_union_Icc_eq_Icc h0 hsub]
      exact ContinuousOn.union_of_isClosed (ih hk.le) (hpiece k hk) isClosed_Icc isClosed_Icc
  simpa [gridTime_self hn] using hprefix n le_rfl

/-- Pointwise derivative of `inexactCatchingUpInterp T n f xGrid` at any
`t ∈ Set.Ioo (gridTime T n k) (gridTime T n (k + 1))` where the primitive integral has derivative
`f t (xGrid k)`. -/
theorem hasDerivAt_inexactCatchingUpInterp_of_hasDerivAt_integral {T : ℝ} (hT : 0 < T)
    {n k : ℕ} (hn : 0 < n) (hk : k < n) (f : ℝ → H → H) (xGrid : ℕ → H) {t : ℝ}
    (ht : t ∈ Set.Ioo (gridTime T n k) (gridTime T n (k + 1)))
    (hint : HasDerivAt (fun s ↦ ∫ u in gridTime T n k..s, f u (xGrid k)) (f t (xGrid k)) t) :
    HasDerivAt (inexactCatchingUpInterp T n f xGrid)
      ((T / (n : ℝ))⁻¹ •
          (xGrid (k + 1) - xGrid k - ∫ s in gridTime T n k..gridTime T n (k + 1), f s (xGrid k)) +
        f t (xGrid k)) t := by
  set tk : ℝ := gridTime T n k
  set tk1 : ℝ := gridTime T n (k + 1)
  set μ : ℝ := T / (n : ℝ)
  set v : H := xGrid (k + 1) - xGrid k - ∫ s in tk..tk1, f s (xGrid k)
  have hlin : HasDerivAt (fun s : ℝ ↦ xGrid k + ((s - tk) / μ) • v) (μ⁻¹ • v) t := by
    have h0 : HasDerivAt (fun s : ℝ ↦ s - tk) 1 t := (hasDerivAt_id t).sub_const tk
    have h1 : HasDerivAt (fun s : ℝ ↦ (s - tk) / μ) (1 / μ) t := h0.div_const μ
    have h2 : HasDerivAt (fun s : ℝ ↦ ((s - tk) / μ) • v) ((1 / μ) • v) t := h1.smul_const v
    have h3 : HasDerivAt (fun s : ℝ ↦ xGrid k + ((s - tk) / μ) • v) ((1 / μ) • v) t :=
      h2.const_add (xGrid k)
    simpa only [one_div] using h3
  have hsum : HasDerivAt (fun s : ℝ ↦ xGrid k + ((s - tk) / μ) • v + ∫ u in tk..s, f u (xGrid k))
      (μ⁻¹ • v + f t (xGrid k)) t := hlin.add hint
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact inexactCatchingUpInterp_eq_of_mem_Ioc hT hn hk f xGrid ⟨hs.1, hs.2.le⟩

/-- Almost-everywhere derivative of `inexactCatchingUpInterp T n f xGrid` on
`Set.Ioo (gridTime T n k) (gridTime T n (k + 1))` (`k < n`). -/
theorem ae_hasDerivAt_inexactCatchingUpInterp [CompleteSpace H] {T : ℝ} (hT : 0 < T) {n k : ℕ}
    (hn : 0 < n) (hk : k < n) (f : ℝ → H → H) (xGrid : ℕ → H)
    (hint : IntervalIntegrable (fun s ↦ f s (xGrid k)) volume 0 T) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo (gridTime T n k) (gridTime T n (k + 1)))),
      HasDerivAt (inexactCatchingUpInterp T n f xGrid)
        ((T / (n : ℝ))⁻¹ •
            (xGrid (k + 1) - xGrid k -
              ∫ s in gridTime T n k..gridTime T n (k + 1), f s (xGrid k)) +
          f t (xGrid k)) t := by
  have htk_mem : gridTime T n k ∈ Set.Icc 0 T := gridTime_mem_Icc hT.le hn hk.le
  have htk1_mem : gridTime T n (k + 1) ∈ Set.Icc 0 T :=
    gridTime_mem_Icc hT.le hn (Nat.succ_le_of_lt hk)
  have htk_le : gridTime T n k ≤ gridTime T n (k + 1) := gridTime_mono hT.le n (Nat.le_succ k)
  have hint_sub : IntervalIntegrable (fun s ↦ f s (xGrid k)) volume
      (gridTime T n k) (gridTime T n (k + 1)) :=
    hint.mono_set (by
      rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le htk_le]
      exact Set.Icc_subset_Icc htk_mem.1 htk1_mem.2)
  have hae := hint_sub.ae_hasDerivAt_integral
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae] with t ht_deriv ht_mem
  have ht_uIcc : t ∈ Set.uIcc (gridTime T n k) (gridTime T n (k + 1)) := by
    rw [Set.uIcc_of_le htk_le]
    exact Set.Ioo_subset_Icc_self ht_mem
  exact hasDerivAt_inexactCatchingUpInterp_of_hasDerivAt_integral hT hn hk f xGrid ht_mem
    (ht_deriv ht_uIcc (gridTime T n k) Set.left_mem_uIcc)

end GridAndInterp

/-! ### Proposition 3.1: Measurable Approximate Selection -/

section MeasurableSelection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

omit [InnerProductSpace ℝ H] in
/-- Proposition 3.1 (`arXiv:2501.04781`): if `H` is a separable Hilbert space and `F(·, x)` is
Lebesgue-measurable with nonempty closed values on `[0, T]` for every `x ∈ H`, then `HypF3 F T γ f`
holds for every `γ > 0`. -/
theorem exists_hypF3_of_separableSpace {F : ℝ → H → Set H} {T : ℝ} (_hT : 0 < T)
    (hF_ne : ∀ t ∈ Set.Icc 0 T, ∀ x : H, (F t x).Nonempty)
    (hF_cl : ∀ t ∈ Set.Icc 0 T, ∀ x : H, IsClosed (F t x))
    (hF_meas : ∀ x : H, ∀ U : Set H, IsOpen U →
      NullMeasurableSet {t ∈ Set.Icc 0 T | (F t x ∩ U).Nonempty} volume)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ f : ℝ → H → H, HypF3 F T γ f := by
  classical
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq H
  let rad : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ (m + 1)
  have hrad_pos : ∀ m : ℕ, 0 < rad m := fun m ↦ by positivity
  let ballFin : (m : ℕ) → (Fin (m + 1) → ℕ) → Set H :=
    fun m idx ↦ ⋂ j : Fin (m + 1), Metric.ball (d (idx j)) (rad j.1)
  have hballFin_open : ∀ m idx, IsOpen (ballFin m idx) :=
    fun m idx ↦ isOpen_iInter_of_finite fun _ ↦ Metric.isOpen_ball
  have h_one_point : ∀ x : H, ∃ fx : ℝ → H,
      NullMeasurable fx volume ∧ ∀ t ∈ Set.Icc 0 T, fx t ∈ approxProj (F t x) γ 0 := by
    intro x
    let inf0 : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc 0 T then Metric.infDist 0 (F t x) else 0
    have hinf_lt_meas : ∀ a : ℝ,
        NullMeasurableSet {t ∈ Set.Icc 0 T | Metric.infDist 0 (F t x) < a} volume := by
      intro a
      by_cases ha : a ≤ 0
      · have heq : {t ∈ Set.Icc 0 T | Metric.infDist 0 (F t x) < a} = ∅ := by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
          exact fun _ ↦ ha.trans Metric.infDist_nonneg
        rw [heq]; exact nullMeasurableSet_empty
      · push Not at ha
        have heq : {t ∈ Set.Icc 0 T | Metric.infDist 0 (F t x) < a} =
            {t ∈ Set.Icc 0 T | (F t x ∩ Metric.ball 0 a).Nonempty} := by
          ext t; simp only [Set.mem_ofPred_eq]
          refine ⟨fun ⟨ht, hlt⟩ ↦ ?_, fun ⟨ht, ⟨y, hyF, hyb⟩⟩ ↦ ?_⟩
          · obtain ⟨y, hyF, hyd⟩ := (Metric.infDist_lt_iff (hF_ne t ht x)).1 hlt
            exact ⟨ht, y, hyF, Metric.mem_ball.mpr (dist_comm 0 y ▸ hyd)⟩
          · exact ⟨ht, (Metric.infDist_lt_iff (hF_ne t ht x)).2
              ⟨y, hyF, dist_comm y 0 ▸ Metric.mem_ball.mp hyb⟩⟩
        rw [heq]; exact hF_meas x (Metric.ball 0 a) Metric.isOpen_ball
    have hinf0_meas : NullMeasurable inf0 volume := by
      change @Measurable (NullMeasurableSpace ℝ volume) ℝ _ _ inf0
      refine measurable_of_Ioi fun a ↦ ?_
      change NullMeasurableSet {t : ℝ | a < inf0 t} volume
      by_cases ha : a < 0
      · have heq : {t : ℝ | a < inf0 t} = Set.univ := by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, inf0]
          split_ifs
          · exact lt_of_lt_of_le ha Metric.infDist_nonneg
          · exact ha
        rw [heq]; exact nullMeasurableSet_univ
      · push Not at ha
        have heq : {t : ℝ | a < inf0 t} =
            Set.Icc 0 T \ ⋂ m : ℕ,
              {t ∈ Set.Icc 0 T | Metric.infDist 0 (F t x) < a + 1 / ((m : ℝ) + 1)} := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iInter, inf0]
          by_cases ht : t ∈ Set.Icc 0 T
          · simp only [ht, ↓reduceIte, true_and, not_forall, not_lt]
            refine ⟨fun hlt ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
            · have hgap : 0 < Metric.infDist 0 (F t x) - a := sub_pos.mpr hlt
              refine ⟨Nat.floor (1 / (Metric.infDist 0 (F t x) - a)), ?_⟩
              have hfl : 1 / (Metric.infDist 0 (F t x) - a) <
                  (Nat.floor (1 / (Metric.infDist 0 (F t x) - a)) : ℝ) + 1 :=
                Nat.lt_floor_add_one _
              have hpos_m :
                  (0 : ℝ) < (Nat.floor (1 / (Metric.infDist 0 (F t x) - a)) : ℝ) + 1 :=
                by positivity
              have hinv : 1 / ((Nat.floor (1 / (Metric.infDist 0 (F t x) - a)) : ℝ) + 1) <
                  Metric.infDist 0 (F t x) - a := by
                rw [div_lt_iff₀ hpos_m]
                have hmul := mul_lt_mul_of_pos_left hfl hgap
                rw [mul_one_div_cancel hgap.ne'] at hmul
                linarith
              linarith
            · by_contra! hle
              have : Metric.infDist 0 (F t x) < a + 1 / ((m : ℝ) + 1) :=
                lt_of_le_of_lt hle (lt_add_of_pos_right a (by positivity))
              linarith
          · simp [ht, ha]
        rw [heq]
        exact measurableSet_Icc.nullMeasurableSet.diff
          (NullMeasurableSet.iInter fun m ↦ hinf_lt_meas _)
    let r0 : ℝ → ℝ := fun t ↦ Real.sqrt (inf0 t ^ 2 + γ / 2)
    have hr0_pos : ∀ t : ℝ, 0 < r0 t := fun t ↦ Real.sqrt_pos.mpr (by positivity)
    have hr0_meas : NullMeasurable r0 volume :=
      Real.continuous_sqrt.measurable.comp
        ((hinf0_meas.measurable'.pow_const 2).add measurable_const)
    have h_inter_meas : ∀ (U : Set H), IsOpen U →
        NullMeasurableSet {t ∈ Set.Icc 0 T | (F t x ∩ Metric.ball 0 (r0 t) ∩ U).Nonempty}
          volume := by
      intro U hU
      have heq : {t ∈ Set.Icc 0 T | (F t x ∩ Metric.ball 0 (r0 t) ∩ U).Nonempty} =
          ⋃ q : ℚ, ({t ∈ Set.Icc 0 T | (q : ℝ) < r0 t} ∩
            {t ∈ Set.Icc 0 T | (F t x ∩ (Metric.ball 0 (q : ℝ) ∩ U)).Nonempty}) := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        refine ⟨fun ⟨ht, z, ⟨hzF, hzb⟩, hzU⟩ ↦ ?_, fun ⟨q, ⟨ht, hqr⟩, _, z, hzF, hzb, hzU⟩ ↦ ?_⟩
        · rw [Metric.mem_ball] at hzb
          obtain ⟨q, hzq, hqr⟩ := exists_rat_btwn hzb
          exact ⟨q, ⟨ht, hqr⟩, ⟨ht, z, hzF, Metric.mem_ball.mpr hzq, hzU⟩⟩
        · refine ⟨ht, z, ⟨hzF, Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hzb) hqr)⟩, hzU⟩
      rw [heq]
      refine NullMeasurableSet.iUnion fun q ↦ ?_
      exact (measurableSet_Icc.nullMeasurableSet.inter (hr0_meas measurableSet_Ioi)).inter
        (hF_meas x (Metric.ball 0 (q : ℝ) ∩ U) (Metric.isOpen_ball.inter hU))
    have h_natFind_meas : ∀ (P : ℝ → ℕ → Prop)
        (_hP_meas : ∀ k : ℕ, NullMeasurableSet {t ∈ Set.Icc 0 T | P t k} volume)
        (hP_ex : ∀ t, ∀ ht : t ∈ Set.Icc 0 T, ∃ k, P t k),
        NullMeasurable (fun t : ℝ ↦
          if ht : t ∈ Set.Icc 0 T then Nat.find (hP_ex t ht)
          else 0) volume := by
      intro P hP_meas hP_ex s _
      have hs_eq : (fun t : ℝ ↦ if ht : t ∈ Set.Icc 0 T then Nat.find (hP_ex t ht) else 0) ⁻¹' s =
          ⋃ n ∈ s, (fun t : ℝ ↦
            if ht : t ∈ Set.Icc 0 T then Nat.find (hP_ex t ht) else 0) ⁻¹' {n} := by
        ext t; simp
      rw [hs_eq]
      refine NullMeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ ?_
      have heq : (fun t : ℝ ↦ if ht : t ∈ Set.Icc 0 T then Nat.find (hP_ex t ht) else 0) ⁻¹' {n} =
          ({t ∈ Set.Icc 0 T | P t n} \ ⋃ j < n, {t ∈ Set.Icc 0 T | P t j}) ∪
            (if n = 0 then (Set.Icc 0 T)ᶜ else ∅) := by
        ext t
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_sdiff,
          Set.mem_ofPred_eq, Set.mem_iUnion]
        by_cases ht : t ∈ Set.Icc 0 T
        · simp only [ht, ↓reduceDIte, true_and, Nat.find_eq_iff]
          by_cases hn0 : n = 0
          · subst hn0
            simp only [↓reduceIte, Set.mem_compl_iff, ht, not_true_eq_false, or_false,
              not_lt_zero, IsEmpty.forall_iff, imp_true_iff, and_true, IsEmpty.exists_iff]
            exact ⟨fun h ↦ ⟨h, fun ⟨_, hf⟩ ↦ hf⟩, fun h ↦ h.1⟩
          · simp only [hn0, ↓reduceIte, Set.mem_empty_iff_false, or_false]
            constructor
            · rintro ⟨hpn, hmin⟩
              refine ⟨hpn, fun ⟨j, hj, hpj⟩ ↦ hmin j hj hpj⟩
            · rintro ⟨hpn, hno⟩
              exact ⟨hpn, fun j hj hpj ↦ hno ⟨j, hj, hpj⟩⟩
        · simp only [ht, ↓reduceDIte, false_and, false_or]
          by_cases hn0 : n = 0
          · subst hn0
            simp only [↓reduceIte, Set.mem_compl_iff, ht, not_false_eq_true]
          · simp only [hn0, ↓reduceIte, Set.mem_empty_iff_false, Ne.symm hn0]
      rw [heq]
      refine ((hP_meas n).diff
        (NullMeasurableSet.iUnion fun j ↦ NullMeasurableSet.iUnion fun _ ↦ hP_meas j)).union ?_
      split_ifs
      · exact measurableSet_Icc.nullMeasurableSet.compl
      · exact nullMeasurableSet_empty
    let InvType := fun m : ℕ ↦ { idx : ℝ → Fin (m + 1) → ℕ //
      NullMeasurable idx volume ∧
        ∀ t ∈ Set.Icc 0 T, (F t x ∩ Metric.ball 0 (r0 t) ∩ ballFin m (idx t)).Nonempty }
    let stepZero : InvType 0 := by
      let P0 : ℝ → ℕ → Prop := fun t k ↦
        (F t x ∩ Metric.ball 0 (r0 t) ∩ ballFin 0 (fun _ ↦ k)).Nonempty
      have hP0_ex : ∀ t, ∀ ht : t ∈ Set.Icc 0 T, ∃ k, P0 t k := by
        intro t ht
        obtain ⟨z, hzF, hznorm⟩ := approxProj_nonempty (hF_ne t ht x) (half_pos hγ) 0
        have hzr0 : z ∈ Metric.ball 0 (r0 t) := by
          rw [Metric.mem_ball, dist_zero_right]
          have hsq : ‖z‖ ^ 2 < r0 t ^ 2 := by
            simp only [r0, inf0, ht, ↓reduceIte]
            rw [Real.sq_sqrt (by positivity)]
            simpa [dist_zero_left] using hznorm
          nlinarith [norm_nonneg z, hr0_pos t]
        obtain ⟨k, hk⟩ := hd_dense.exists_dist_lt z (hrad_pos 0)
        refine ⟨k, z, ⟨hzF, hzr0⟩, ?_⟩
        simp only [ballFin, Set.mem_iInter, Metric.mem_ball]
        intro i
        rw [Fin.eq_zero i]
        exact hk
      let k0 : ℝ → ℕ := fun t ↦ if ht : t ∈ Set.Icc 0 T then Nat.find (hP0_ex t ht) else 0
      have hk0_meas : NullMeasurable k0 volume :=
        h_natFind_meas P0 (fun k ↦ h_inter_meas _ (hballFin_open 0 _)) hP0_ex
      refine ⟨fun t _ ↦ k0 t,
        @Measurable.of_eval (NullMeasurableSpace ℝ volume) _ _ _ _ _ fun _ ↦ hk0_meas.measurable',
        fun t ht ↦ ?_⟩
      have hspec := Nat.find_spec (hP0_ex t ht)
      simp only [P0, k0, ht, ↓reduceDIte] at hspec ⊢
      exact hspec
    let stepSucc : ∀ m : ℕ, InvType m → InvType (m + 1) := fun m ih ↦ by
      let P : ℝ → ℕ → Prop := fun t k ↦
        (F t x ∩ Metric.ball 0 (r0 t) ∩ ballFin (m + 1) (Fin.snoc (ih.1 t) k)).Nonempty
      have hP_ex : ∀ t, ∀ ht : t ∈ Set.Icc 0 T, ∃ k, P t k := by
        intro t ht
        obtain ⟨z, ⟨hzF, hzr0⟩, hzball⟩ := ih.2.2 t ht
        obtain ⟨k, hk⟩ := hd_dense.exists_dist_lt z (hrad_pos (m + 1))
        refine ⟨k, z, ⟨hzF, hzr0⟩, ?_⟩
        simp only [ballFin, Set.mem_iInter]
        intro j
        refine Fin.lastCases ?_ ?_ j
        · simp only [Fin.snoc_last, Metric.mem_ball]
          exact hk
        · intro i
          simpa [Fin.snoc_castSucc] using Set.mem_iInter.mp hzball i
      have hP_meas : ∀ k : ℕ, NullMeasurableSet {t ∈ Set.Icc 0 T | P t k} volume := by
        intro k
        have heq : {t ∈ Set.Icc 0 T | P t k} =
            ⋃ c : Fin (m + 1) → ℕ, ({t ∈ Set.Icc 0 T | ih.1 t = c} ∩
              {t ∈ Set.Icc 0 T | (F t x ∩ Metric.ball 0 (r0 t) ∩
                ballFin (m + 1) (Fin.snoc c k)).Nonempty}) := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, P]
          exact ⟨fun ⟨ht, hne⟩ ↦ ⟨ih.1 t, ⟨ht, rfl⟩, ⟨ht, hne⟩⟩,
            fun ⟨c, ⟨ht, hc⟩, _, hne⟩ ↦ ⟨ht, hc ▸ hne⟩⟩
        rw [heq]
        refine NullMeasurableSet.iUnion fun (c : Fin (m + 1) → ℕ) ↦ ?_
        have hsing : MeasurableSet ({c} : Set (Fin (m + 1) → ℕ)) := measurableSet_singleton c
        exact (measurableSet_Icc.nullMeasurableSet.inter (ih.2.1 hsing)).inter
          (h_inter_meas _ (hballFin_open (m + 1) (Fin.snoc c k)))
      let knext : ℝ → ℕ := fun t ↦ if ht : t ∈ Set.Icc 0 T then Nat.find (hP_ex t ht) else 0
      have hk_meas : NullMeasurable knext volume := h_natFind_meas P hP_meas hP_ex
      refine ⟨fun t ↦ Fin.snoc (ih.1 t) (knext t), ?_, fun t ht ↦ ?_⟩
      · refine @Measurable.of_eval (NullMeasurableSpace ℝ volume) _ _ _ _ _ fun j ↦ ?_
        refine Fin.lastCases ?_ ?_ j
        · simpa using hk_meas.measurable'
        · intro i
          simp only [Fin.snoc_castSucc]
          exact (measurable_pi_apply i).comp ih.2.1.measurable'
      · have hspec := Nat.find_spec (hP_ex t ht)
        simp only [P, knext, ht, ↓reduceDIte] at hspec ⊢
        exact hspec
    let hstep : ∀ m : ℕ, InvType m := Nat.rec stepZero stepSucc
    let seq : ℕ → ℝ → H := fun m t ↦
      if t ∈ Set.Icc 0 T then d ((hstep m).1 t ⟨m, Nat.lt_succ_self m⟩) else 0
    have hseq_meas : ∀ m : ℕ, NullMeasurable (seq m) volume := by
      intro m
      have hIcc_nm : NullMeasurableSet (Set.Icc (0 : ℝ) T) volume :=
        measurableSet_Icc.nullMeasurableSet
      change @Measurable (NullMeasurableSpace ℝ volume) H _ _ (seq m)
      refine Measurable.ite (m := NullMeasurableSpace.instMeasurableSpace) hIcc_nm ?_
        measurable_const
      exact (measurable_of_countable d).comp
        ((measurable_pi_apply (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))).comp
          (hstep m).2.1.measurable')
    have hseq_cauchy : ∀ t : ℝ, CauchySeq (fun m ↦ seq m t) := by
      intro t
      by_cases ht : t ∈ Set.Icc 0 T
      · refine cauchySeq_of_le_geometric (1 / 2 : ℝ) 2 (by norm_num) fun m ↦ ?_
        obtain ⟨z, _, hzball⟩ := (hstep (m + 1)).2.2 t ht
        have hz_m : dist z (seq m t) < rad m := by
          have hmem := Set.mem_iInter.mp hzball ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩
          have hidx_eq : (hstep (m + 1)).1 t ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ =
              (hstep m).1 t ⟨m, Nat.lt_succ_self m⟩ := by
            simp only [hstep, stepSucc]
            exact Fin.snoc_castSucc _ _ ⟨m, Nat.lt_succ_self m⟩
          rw [Metric.mem_ball, hidx_eq] at hmem
          simp only [seq, ht, ↓reduceIte]
          exact hmem
        have hz_m1 : dist z (seq (m + 1) t) < rad (m + 1) := by
          have hmem := Set.mem_iInter.mp hzball ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
          simp only [seq, ht, ↓reduceIte]
          exact Metric.mem_ball.mp hmem
        have htri : dist (seq m t) (seq (m + 1) t) ≤ rad m + rad (m + 1) :=
          (dist_triangle_left (seq m t) (seq (m + 1) t) z).trans (add_lt_add hz_m hz_m1).le
        have hcalc : rad m + rad (m + 1) ≤ 2 * (1 / 2 : ℝ) ^ m := by
          simp only [rad, pow_succ]
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
        exact htri.trans hcalc
      · simp only [seq, ht, ↓reduceIte]
        exact cauchySeq_const 0
    let fx : ℝ → H := fun t ↦ Classical.choose (cauchySeq_tendsto_of_complete (hseq_cauchy t))
    have hfx_lim : ∀ t : ℝ, Tendsto (fun m ↦ seq m t) atTop (𝓝 (fx t)) :=
      fun t ↦ Classical.choose_spec (cauchySeq_tendsto_of_complete (hseq_cauchy t))
    refine ⟨fx,
      measurable_of_tendsto_metrizable (α := NullMeasurableSpace ℝ volume) (β := H)
        (fun m ↦ (hseq_meas m).measurable') (tendsto_pi_nhds.mpr hfx_lim),
      fun t ht ↦ ?_⟩
    choose z hz using fun m ↦ (hstep m).2.2 t ht
    have hzF : ∀ m : ℕ, z m ∈ F t x := fun m ↦ (hz m).1.1
    have hzr0 : ∀ m : ℕ, z m ∈ Metric.ball 0 (r0 t) := fun m ↦ (hz m).1.2
    have hzball : ∀ m : ℕ, z m ∈ ballFin m ((hstep m).1 t) := fun m ↦ (hz m).2
    have hz_lim : Tendsto z atTop (𝓝 (fx t)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (g := fun m ↦ rad m + dist (seq m t) (fx t))
        (fun _ ↦ dist_nonneg) (fun m ↦ ?_) ?_
      · have h1 : dist (z m) (seq m t) ≤ rad m := by
          have hmem := Set.mem_iInter.mp (hzball m) ⟨m, Nat.lt_succ_self m⟩
          simp only [seq, ht, ↓reduceIte]
          exact (Metric.mem_ball.mp hmem).le
        exact (dist_triangle (z m) (seq m t) (fx t)).trans (add_le_add_left h1 _)
      · have hrad_lim : Tendsto rad atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).comp
            (tendsto_add_atTop_nat 1)
        simpa using hrad_lim.add ((tendsto_iff_dist_tendsto_zero.mp (hfx_lim t)))
    refine ⟨(hF_cl t ht x).isSeqClosed hzF hz_lim, ?_⟩
    have hnorm_lim : Tendsto (fun m ↦ ‖z m‖) atTop (𝓝 ‖fx t‖) := hz_lim.norm
    have hnorm_le : ‖fx t‖ ≤ r0 t := by
      refine le_of_tendsto' hnorm_lim fun m ↦ ?_
      rw [← dist_zero_right]
      exact (Metric.mem_ball.mp (hzr0 m)).le
    have hsq : ‖0 - fx t‖ ^ 2 ≤ r0 t ^ 2 := by
      rw [zero_sub, norm_neg]
      nlinarith [norm_nonneg (fx t), hr0_pos t]
    rw [Real.sq_sqrt (by positivity)] at hsq
    simp only [inf0, ht, ↓reduceIte] at hsq
    linarith
  choose f hf_meas hf_mem using h_one_point
  refine ⟨fun t x ↦ f x t, hγ, fun x ↦ ⟨?_, hf_mem x⟩⟩
  have hsep : TopologicalSpace.IsSeparable (Set.univ : Set H) :=
    ⟨Set.range d, Set.countable_range d, by rw [hd_dense.closure_eq]⟩
  exact (aestronglyMeasurable_iff_nullMeasurable_separable.mpr
    ⟨hf_meas x, Set.univ, hsep, ae_of_all _ fun _ ↦ Set.mem_univ _⟩).restrict

end MeasurableSelection

/-! ### Existence of Inexact Catching-Up Iterates -/

section IterateExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Existence of discrete iterates `xGrid` and piecewise interpolants `xCurve` satisfying
`IsInexactCatchingUpSeq`. -/
theorem exists_inexactCatchingUpSeq {C : ℝ → Set H} {F : ℝ → H → Set H} {f : ℝ → H → H}
    {T γ : ℝ} {x₀ : H} {ε η : ℕ → ℝ}
    (hT : 0 < T)
    (hC_ne : ∀ t ∈ Set.Icc 0 T, (C t).Nonempty)
    (hC_cl : ∀ t ∈ Set.Icc 0 T, IsClosed (C t))
    (_hF3 : HypF3 F T γ f)
    (h_tol : ∀ n > 0, 0 < ε n ∧ 0 < η n) :
    ∃ xGrid : ℕ → ℕ → H, ∃ xCurve : ℕ → ℝ → H,
      IsInexactCatchingUpSeq C f T x₀ ε η xGrid xCurve := by
  have hstep_ne : ∀ (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k < n) (y : H),
      (approxProjEta (C (gridTime T n (k + 1))) (ε n) (η n)
        (y + ∫ s in gridTime T n k..gridTime T n (k + 1), f s y)).Nonempty := by
    intro n hn k hk y
    have htk1 : gridTime T n (k + 1) ∈ Set.Icc 0 T :=
      gridTime_mem_Icc hT.le hn (Nat.succ_le_of_lt hk)
    obtain ⟨hε, hη⟩ := h_tol n hn
    obtain ⟨z, hz⟩ := approxProj_nonempty (hC_ne _ htk1) hε
      (y + ∫ s in gridTime T n k..gridTime T n (k + 1), f s y)
    exact ⟨z, approxProj_subset_approxProjEta (hC_cl _ htk1) hη.le _ hz⟩
  let xGrid : ℕ → ℕ → H := fun n ↦
    if hn : 0 < n then
      Nat.rec x₀ (fun k prev ↦
        if hk : k < n then Classical.choose (hstep_ne n hn k hk prev) else prev)
    else fun _ ↦ x₀
  refine ⟨xGrid, fun n t ↦ inexactCatchingUpInterp T n f (xGrid n) t, fun n hn ↦ ?_⟩
  refine ⟨?_, ?_, fun _ _ ↦ rfl⟩
  · simp [xGrid, hn]
  · intro k hk
    have hrec : xGrid n (k + 1) = Classical.choose (hstep_ne n hn k hk (xGrid n k)) := by
      simp [xGrid, hn, hk]
    rw [hrec]
    exact Classical.choose_spec (hstep_ne n hn k hk (xGrid n k))

end IterateExistence

end Papers.arxiv_2501_04781

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravabati Chingangbam, "On the statistical
   nature of Betti numbers and Euler characteristic of smooth random fields", arXiv:2507.06255,
   https://arxiv.org/abs/2507.06255v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2507_06255.MomentsAndVariance

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Central Limit Theorems for Topological Statistics

This module formalizes Section 4B2 (lines 534–574) and the three-dimensional
asymptotic normality discussion in Section 5 (line 838) of Pravabati Chingangbam,
*On the statistical nature of Betti numbers and Euler characteristic of smooth random fields*
(`arXiv:2507.06255v1`), building on `ProbabilityTheory.IsLindebergArray.tendstoInDistribution_sum`:

1. **Lindeberg condition under vanishing uniform row envelopes
   (`isLindebergArray_of_vanishing_bound`)**: if a triangular array `Z n j` (`j < k n`) satisfies
   `|Z n j ω| ≤ B n` with `B n → 0`, then all truncation tails `{ω | ε < |Z n j ω|}` become
   eventually empty and `Z` satisfies `ProbabilityTheory.IsLindebergArray`.
2. **Lindeberg–Feller CLT for uniformly bounded independent variables (Section 4B2,
   lines 541–545)**: for mutually independent discrete random variables `X_i` with `|X_i| ≤ c` and
   diverging cumulative variance `s_n^2 = ∑_{i < n} Var[X_i; P] → ∞`, the standardized sum
   `s_n⁻¹ ∑_{i < n} (X_i - P[X_i])` converges in distribution to `gaussianReal 0 1`.
3. **Block-sum independent CLT (lines 546–550)**: for uniformly bounded variables `X_i` grouped
   into independent blocks `Y_m = ∑_{r < k} X_{m k + r}` of fixed length `k ≥ 1` with diverging
   cumulative block variance `S_M^2 = ∑_{m < M} Var[Y_m; P] → ∞`, the standardized sum over `M * k`
   terms converges in distribution to `gaussianReal 0 1`.
4. **Asymptotic Gaussianity of topological statistics (`b₀, b₁, χ, b_sum` in 2D and `b₀, b₁, b₂, χ,
   b_sum` in 3D, lines 556–573 and 838)**: for row-wise independent or block-sum independent
   multiplicity arrays `m_{n, j}` with weights `w_j` (`w_j ∈ {1, j, 1 - j, 1 + j}` in 2D), whenever
   the cumulative row/block variance `S_n^2` is eventually positive and the rescaled uniform
   envelope `2 B_n / √(S_n^2) → 0` (resp. `2 b_n B_n / √(S_n^2) → 0` for blocks of size `b_n`), the
   standardized topological statistic converges in distribution to `gaussianReal 0 1`.

## Main declarations

* `Papers.arxiv_2507_06255.isLindebergArray_of_vanishing_bound`.
* `Papers.arxiv_2507_06255.tendstoInDistribution_std_sum_of_uniform_bound`.
* `Papers.arxiv_2507_06255.tendstoInDistribution_blockSum_of_uniform_bound`.
* `Papers.arxiv_2507_06255.tendstoInDistribution_weighted_topology_stat`.
* `Papers.arxiv_2507_06255.tendstoInDistribution_triangular_blockSum`.
* `Papers.arxiv_2507_06255.tendstoInDistribution_blockSum_weighted_topology_stat`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2507.06255v1`,
Sections 4B2 and 5):

* Bounded-variable Lindeberg–Feller CLT (Section 4B2, lines 541–545):
  `isLindebergArray_of_vanishing_bound`, `tendstoInDistribution_std_sum_of_uniform_bound`.
* Block-sum independent CLT (lines 546–550): `tendstoInDistribution_blockSum_of_uniform_bound`,
  `tendstoInDistribution_triangular_blockSum`.
* Asymptotic Gaussianity of `b₀, b₁, χ, b_sum` as `j_max → ∞` (lines 556–573, 838):
  `tendstoInDistribution_weighted_topology_stat`,
  `tendstoInDistribution_blockSum_weighted_topology_stat`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace Papers.arxiv_2507_06255

/-! ### Vanishing-envelope Lindeberg criterion and bounded Lindeberg–Feller CLT -/

/-- **Lindeberg condition from a vanishing row-wise uniform bound**: if `|Z n j ω| ≤ B n` for all
`j < k n` and `B n → 0`, then `Z` satisfies `ProbabilityTheory.IsLindebergArray`. -/
theorem isLindebergArray_of_vanishing_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : (n : ℕ) → ℕ → Ω → ℝ} {k : ℕ → ℕ} {B : ℕ → ℝ}
    (hmeas : ∀ n, ∀ j < k n, AEMeasurable (Z n j) P)
    (hbound : ∀ n, ∀ j < k n, ∀ ω, |Z n j ω| ≤ B n)
    (hB : Tendsto B atTop (𝓝 0)) :
    IsLindebergArray Z k (fun _ ↦ P) := by
  rw [isLindebergArray_iff]
  refine ⟨?_, ?_⟩
  · intro n j hj
    refine MemLp.of_bound (hmeas n j hj).aestronglyMeasurable (B n) ?_
    exact ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hbound n j hj ω
  · intro ε hε
    have hev : ∀ᶠ n in atTop, B n < ε := hB.eventually (Iio_mem_nhds hε)
    have hzero : ∀ᶠ n in atTop,
        (∑ j ∈ Finset.range (k n), ∫ ω in {ω | ε < |Z n j ω|}, Z n j ω ^ 2 ∂P) = 0 := by
      filter_upwards [hev] with n hn
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj' : j < k n := Finset.mem_range.mp hj
      have hemp : {ω : Ω | ε < |Z n j ω|} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (hbound n j hj' ω).trans hn.le
      rw [hemp, setIntegral_empty]
    exact tendsto_const_nhds.congr' (EventuallyEq.symm hzero)

/-- **Lindeberg–Feller CLT for uniformly bounded independent discrete random variables
(Section 4B2, lines 541–545)**: if `X_i` are mutually independent with `|X_i(ω)| ≤ c` and
diverging cumulative variance `v_cum(n) = ∑_{i < n} Var[X_i; P] → ∞`, then the standardized sum
`(∑_{i < n} (X_i - P[X_i])) / √(v_cum(n))` converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_std_sum_of_uniform_bound {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {c : ℝ}
    (hmeas : ∀ i, AEMeasurable (X i) P)
    (hindep : iIndepFun X P)
    (hbound : ∀ i ω, |X i ω| ≤ c)
    (hvar_top : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, Var[X i; P]) atTop atTop)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦
        (∑ i ∈ Finset.range n, (X i ω - P[X i])) /
          Real.sqrt (∑ i ∈ Finset.range n, Var[X i; P]))
      atTop Z (fun _ ↦ P) P' := by
  let v : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, Var[X i; P]
  let s : ℕ → ℝ := fun n ↦ Real.sqrt (v n)
  let Y : (n : ℕ) → ℕ → Ω → ℝ := fun n i ω ↦ (X i ω - P[X i]) / s n
  let hmemX : ∀ i, MemLp (X i) 2 P := fun i ↦
    MemLp.of_bound (hmeas i).aestronglyMeasurable c
      (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hbound i ω)
  have hint_abs : ∀ i, |P[X i]| ≤ c := by
    intro i
    calc
      |P[X i]| ≤ ∫ ω, |X i ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Ω, c ∂P :=
        integral_mono ((hmemX i).integrable (by norm_num)).abs (integrable_const c)
          (fun ω ↦ hbound i ω)
      _ = c := by simp
  have hY_bound : ∀ n i ω, |Y n i ω| ≤ (2 * c) / s n := by
    intro n i ω
    have hs_nn : 0 ≤ s n := Real.sqrt_nonneg _
    dsimp [Y]
    rw [abs_div, abs_of_nonneg hs_nn]
    refine div_le_div_of_nonneg_right ?_ hs_nn
    calc
      |X i ω - P[X i]| ≤ |X i ω| + |P[X i]| := abs_sub _ _
      _ ≤ c + c := add_le_add (hbound i ω) (hint_abs i)
      _ = 2 * c := by ring
  have hs_top : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp hvar_top
  have hB_zero : Tendsto (fun n ↦ (2 * c) / s n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs_top
  have hLind : IsLindebergArray Y (fun n ↦ n) (fun _ ↦ P) :=
    isLindebergArray_of_vanishing_bound
      (fun n i _ ↦ ((hmeas i).sub_const _).div_const _)
      (fun n i _ ω ↦ hY_bound n i ω)
      hB_zero
  have hindep_row : ∀ n, iIndepFun ((Finset.range n).restrict (Y n)) P := by
    intro n
    have hcomp : iIndepFun (Y n) P := by
      simpa [Y, Function.comp_def] using
        hindep.comp (fun (i : ℕ) (x : ℝ) ↦ (x - (P[X i] : ℝ)) / s n)
          (fun i ↦ (measurable_id.sub_const _).div_const _)
    exact hcomp.precomp (g := Subtype.val) Subtype.val_injective
  have hmean_row : ∀ n, ∀ i < n, ∫ ω, Y n i ω ∂P = 0 := by
    intro n i _
    dsimp [Y]
    rw [integral_div, integral_sub ((hmemX i).integrable (by norm_num)) (integrable_const _)]
    simp
  have hvar_row :
      Tendsto (fun n ↦ ∑ i ∈ Finset.range n, ∫ ω, Y n i ω ^ 2 ∂P) atTop (𝓝 (1 : ℝ)) := by
    have hev : ∀ᶠ n in atTop, (∑ i ∈ Finset.range n, ∫ ω, Y n i ω ^ 2 ∂P) = 1 := by
      filter_upwards [hvar_top.eventually_ge_atTop 1] with n hn
      have hv_pos : 0 < v n := lt_of_lt_of_le zero_lt_one hn
      have hterm : ∀ i ∈ Finset.range n, ∫ ω, Y n i ω ^ 2 ∂P = Var[X i; P] / v n := by
        intro i _
        have hsq_eq : (fun ω ↦ Y n i ω ^ 2) = fun ω ↦ (v n)⁻¹ * (X i ω - P[X i]) ^ 2 := by
          ext ω
          dsimp [Y, s]
          rw [div_pow, Real.sq_sqrt hv_pos.le]
          ring
        rw [hsq_eq, integral_const_mul, ← variance_eq_integral (hmeas i), div_eq_inv_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      exact div_self hv_pos.ne'
    exact tendsto_const_nhds.congr' (EventuallyEq.symm hev)
  have hclt := hLind.tendstoInDistribution_sum (v := 1) hindep_row hmean_row hvar_row hZ
  have hsum_eq : (fun n ω ↦ ∑ i ∈ Finset.range n, Y n i ω) =
      (fun n ω ↦ (∑ i ∈ Finset.range n, (X i ω - P[X i])) / s n) := by
    ext n ω
    dsimp [Y]
    rw [← Finset.sum_div]
  rwa [hsum_eq] at hclt

/-! ### Block-sum independent CLT (lines 546–550) -/

/-- **Block-sum independent CLT (lines 546–550)**: if `X_i` are uniformly bounded (`|X_i(ω)| ≤ c`)
and the block sums `Y_m = ∑_{r < k} X_{m k + r}` of fixed length `k ≥ 1` are mutually independent
with diverging cumulative block variance `S_M^2 = ∑_{m < M} Var[Y_m; P] → ∞`, then the
standardized sum over `M * k` terms converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_blockSum_of_uniform_bound {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {c : ℝ} {k : ℕ}
    (hmeas : ∀ i, AEMeasurable (X i) P)
    (hbound : ∀ i ω, |X i ω| ≤ c)
    (hindep_block : iIndepFun (fun m ω ↦ ∑ r ∈ Finset.range k, X (m * k + r) ω) P)
    (hvar_top : Tendsto
      (fun M : ℕ ↦ ∑ m ∈ Finset.range M, Var[fun ω ↦ ∑ r ∈ Finset.range k, X (m * k + r) ω; P])
      atTop atTop)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (M : ℕ) (ω : Ω) ↦
        (∑ i ∈ Finset.range (M * k), (X i ω - P[X i])) /
          Real.sqrt (∑ m ∈ Finset.range M,
            Var[fun ω' ↦ ∑ r ∈ Finset.range k, X (m * k + r) ω'; P]))
      atTop Z (fun _ ↦ P) P' := by
  let Y : ℕ → Ω → ℝ := fun m ω ↦ ∑ r ∈ Finset.range k, X (m * k + r) ω
  have hY_meas : ∀ m, AEMeasurable (Y m) P := fun m ↦
    Finset.aemeasurable_fun_sum _ fun r _ ↦ hmeas (m * k + r)
  have hY_bound : ∀ m ω, |Y m ω| ≤ (k : ℝ) * c := by
    intro m ω
    calc
      |Y m ω| ≤ ∑ r ∈ Finset.range k, |X (m * k + r) ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range k, c := Finset.sum_le_sum fun r _ ↦ hbound (m * k + r) ω
      _ = (k : ℝ) * c := by simp
  let hmemX : ∀ i, Integrable (X i) P := fun i ↦
    (MemLp.of_bound (p := 2) (hmeas i).aestronglyMeasurable c
      (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hbound i ω)).integrable
      (by norm_num)
  have hsum_block : ∀ (M : ℕ) (ω : Ω),
      ∑ m ∈ Finset.range M, (Y m ω - P[Y m]) = ∑ i ∈ Finset.range (M * k), (X i ω - P[X i]) := by
    intro M ω
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
      congr 1
      dsimp [Y]
      rw [integral_finsetSum _ fun r _ ↦ hmemX (M * k + r), ← Finset.sum_sub_distrib]
  have hclt :=
    tendstoInDistribution_std_sum_of_uniform_bound hY_meas hindep_block hY_bound hvar_top hZ
  have hfun_eq :
      (fun (M : ℕ) (ω : Ω) ↦
        (∑ m ∈ Finset.range M, (Y m ω - P[Y m])) / Real.sqrt (∑ m ∈ Finset.range M, Var[Y m; P])) =
      (fun (M : ℕ) (ω : Ω) ↦
        (∑ i ∈ Finset.range (M * k), (X i ω - P[X i])) /
          Real.sqrt (∑ m ∈ Finset.range M, Var[Y m; P])) := by
    ext M ω
    rw [hsum_block]
  rwa [hfun_eq] at hclt

/-! ### Asymptotic Gaussianity of topological statistics (`b₀, b₁, b₂, χ, b_sum`) -/

/-- **Asymptotic normality of weighted topological statistics (lines 556–573 and 838)**:
for a row-wise independent array of multiplicity variables `m : (n : ℕ) → ℕ → Ω → ℝ` with weights
`w : ℕ → ℝ` (`w j ∈ {1, j, 1 - j, 1 + j}` in 2D), if the weighted row variance
`S_n² = ∑_{j < k n} w_j² Var[m_{n,j}; P]` diverges (`0 < S_n²` eventually) and the rescaled
weighted envelope `B_n / √(S_n²) → 0`, then the standardized topological statistic converges in
distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_weighted_topology_stat {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {m : (n : ℕ) → ℕ → Ω → ℝ} {w : ℕ → ℝ} {k : ℕ → ℕ} {B : ℕ → ℝ}
    {Z : Ω' → ℝ}
    (hmeas : ∀ n, ∀ j < k n, AEMeasurable (m n j) P)
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (m n)) P)
    (hbound : ∀ n, ∀ j < k n, ∀ ω, |w j * m n j ω| ≤ B n)
    (hvar_pos : ∀ᶠ n in atTop, 0 < ∑ j ∈ Finset.range (k n), w j ^ 2 * Var[m n j; P])
    (hB_ratio : Tendsto
      (fun n ↦ (2 * B n) / Real.sqrt (∑ j ∈ Finset.range (k n), w j ^ 2 * Var[m n j; P]))
      atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦
        (∑ j ∈ Finset.range (k n), (w j * m n j ω - P[fun ω' ↦ w j * m n j ω'])) /
          Real.sqrt (∑ j ∈ Finset.range (k n), w j ^ 2 * Var[m n j; P]))
      atTop Z (fun _ ↦ P) P' := by
  let v : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range (k n), w j ^ 2 * Var[m n j; P]
  let s : ℕ → ℝ := fun n ↦ Real.sqrt (v n)
  let Y : (n : ℕ) → ℕ → Ω → ℝ :=
    fun n j ω ↦ (w j * m n j ω - P[fun ω' ↦ w j * m n j ω']) / s n
  let hmem_wm : ∀ n, ∀ j < k n, MemLp (fun ω ↦ w j * m n j ω) 2 P := fun n j hj ↦
    MemLp.of_bound ((hmeas n j hj).const_mul (w j)).aestronglyMeasurable (B n)
      (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hbound n j hj ω)
  have hint_abs : ∀ n, ∀ j < k n, |P[fun ω ↦ w j * m n j ω]| ≤ B n := by
    intro n j hj
    calc
      |P[fun ω ↦ w j * m n j ω]| ≤ ∫ ω, |w j * m n j ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Ω, B n ∂P :=
        integral_mono ((hmem_wm n j hj).integrable (by norm_num)).abs (integrable_const (B n))
          (fun ω ↦ hbound n j hj ω)
      _ = B n := by simp
  have hY_bound : ∀ n, ∀ j < k n, ∀ ω, |Y n j ω| ≤ (2 * B n) / s n := by
    intro n j hj ω
    have hs_nn : 0 ≤ s n := Real.sqrt_nonneg _
    dsimp [Y]
    rw [abs_div, abs_of_nonneg hs_nn]
    refine div_le_div_of_nonneg_right ?_ hs_nn
    calc
      |w j * m n j ω - P[fun ω' ↦ w j * m n j ω']|
        ≤ |w j * m n j ω| + |P[fun ω' ↦ w j * m n j ω']| := abs_sub _ _
      _ ≤ B n + B n := add_le_add (hbound n j hj ω) (hint_abs n j hj)
      _ = 2 * B n := by ring
  have hLind : IsLindebergArray Y k (fun _ ↦ P) :=
    isLindebergArray_of_vanishing_bound
      (fun n j hj ↦ (((hmeas n j hj).const_mul (w j)).sub_const _).div_const _)
      hY_bound
      hB_ratio
  have hindep_row : ∀ n, iIndepFun ((Finset.range (k n)).restrict (Y n)) P := by
    intro n
    exact (hindep n).comp
      (fun j x ↦ (w (j : ℕ) * x - P[fun ω' ↦ w (j : ℕ) * m n (j : ℕ) ω']) / s n)
      (fun j ↦ ((measurable_const_mul (w (j : ℕ))).sub_const _).div_const _)
  have hmean_row : ∀ n, ∀ j < k n, ∫ ω, Y n j ω ∂P = 0 := by
    intro n j hj
    dsimp [Y]
    rw [integral_div, integral_sub ((hmem_wm n j hj).integrable (by norm_num)) (integrable_const _)]
    simp
  have hvar_row :
      Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, Y n j ω ^ 2 ∂P) atTop (𝓝 (1 : ℝ)) := by
    have hev : ∀ᶠ n in atTop, (∑ j ∈ Finset.range (k n), ∫ ω, Y n j ω ^ 2 ∂P) = 1 := by
      filter_upwards [hvar_pos] with n hv_pos
      have hterm : ∀ j ∈ Finset.range (k n),
          ∫ ω, Y n j ω ^ 2 ∂P = (w j ^ 2 * Var[m n j; P]) / v n := by
        intro j hj
        have hj' : j < k n := Finset.mem_range.mp hj
        have hsq_eq : (fun ω ↦ Y n j ω ^ 2) =
            fun ω ↦ (v n)⁻¹ * ((w j * m n j ω - P[fun ω' ↦ w j * m n j ω']) ^ 2) := by
          ext ω
          dsimp [Y, s]
          rw [div_pow, Real.sq_sqrt hv_pos.le]
          ring
        rw [hsq_eq, integral_const_mul, ← variance_eq_integral ((hmeas n j hj').const_mul (w j)),
          variance_const_mul, div_eq_inv_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      exact div_self hv_pos.ne'
    exact tendsto_const_nhds.congr' (EventuallyEq.symm hev)
  have hclt := hLind.tendstoInDistribution_sum (v := 1) hindep_row hmean_row hvar_row hZ
  have hsum_eq : (fun n ω ↦ ∑ j ∈ Finset.range (k n), Y n j ω) =
      (fun (n : ℕ) (ω : Ω) ↦
        (∑ j ∈ Finset.range (k n), (w j * m n j ω - P[fun ω' ↦ w j * m n j ω'])) / s n) := by
    ext n ω
    dsimp [Y]
    rw [← Finset.sum_div]
  rwa [hsum_eq] at hclt

private lemma sum_range_mul_blocks {α : Type*} [AddCommMonoid α] (f : ℕ → α) (M b : ℕ) :
    ∑ r ∈ Finset.range M, ∑ t ∈ Finset.range b, f (r * b + t) =
      ∑ j ∈ Finset.range (M * b), f j := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

/-- **Triangular-array block-sum Lindeberg–Feller CLT (lines 546–550)**: for a triangular array
`X n j` partitioned into `M n` blocks `Y_{n,r} = ∑_{t < b n} X_{n, r b_n + t}` of block size `b n`
that are row-wise independent across `r < M n`, if `|Y_{n,r}| ≤ B n`, the cumulative block variance
`S_n² = ∑_{r < M n} Var[Y_{n,r}; P]` is eventually positive, and `2 B_n / √(S_n²) → 0`, then the
standardized sum `(∑_{j < M_n b_n} (X_{n,j} - P[X_{n,j}])) / √(S_n²)` converges in distribution
to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_triangular_blockSum {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : (n : ℕ) → ℕ → Ω → ℝ} {Z : Ω' → ℝ} {M b : ℕ → ℕ} {B : ℕ → ℝ}
    (hmeas : ∀ n, ∀ j < M n * b n, AEMeasurable (X n j) P)
    (hint : ∀ n, ∀ j < M n * b n, Integrable (X n j) P)
    (hindep_block : ∀ n, iIndepFun
      ((Finset.range (M n)).restrict
        (fun r ω ↦ ∑ t ∈ Finset.range (b n), X n (r * b n + t) ω)) P)
    (hbound_block : ∀ n, ∀ r < M n, ∀ ω,
      |∑ t ∈ Finset.range (b n), X n (r * b n + t) ω| ≤ B n)
    (hvar_pos : ∀ᶠ n in atTop,
      0 < ∑ r ∈ Finset.range (M n),
        Var[fun ω ↦ ∑ t ∈ Finset.range (b n), X n (r * b n + t) ω; P])
    (hB_ratio : Tendsto
      (fun n ↦ (2 * B n) / Real.sqrt (∑ r ∈ Finset.range (M n),
        Var[fun ω ↦ ∑ t ∈ Finset.range (b n), X n (r * b n + t) ω; P]))
      atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦
        (∑ j ∈ Finset.range (M n * b n), (X n j ω - P[X n j])) /
          Real.sqrt (∑ r ∈ Finset.range (M n),
            Var[fun ω' ↦ ∑ t ∈ Finset.range (b n), X n (r * b n + t) ω'; P]))
      atTop Z (fun _ ↦ P) P' := by
  let Y : (n : ℕ) → ℕ → Ω → ℝ := fun n r ω ↦ ∑ t ∈ Finset.range (b n), X n (r * b n + t) ω
  let v : ℕ → ℝ := fun n ↦ ∑ r ∈ Finset.range (M n), Var[Y n r; P]
  let s : ℕ → ℝ := fun n ↦ Real.sqrt (v n)
  let W : (n : ℕ) → ℕ → Ω → ℝ := fun n r ω ↦ (Y n r ω - P[Y n r]) / s n
  have hidx_lt : ∀ n r t, r < M n → t < b n → r * b n + t < M n * b n := by
    intro n r t hr ht
    calc
      r * b n + t < r * b n + b n := Nat.add_lt_add_left ht _
      _ = (r + 1) * b n := by rw [Nat.succ_mul]
      _ ≤ M n * b n := Nat.mul_le_mul_right _ hr
  have hY_meas : ∀ n, ∀ r < M n, AEMeasurable (Y n r) P := fun n r hr ↦
    Finset.aemeasurable_fun_sum _ fun t ht ↦
      hmeas n _ (hidx_lt n r t hr (Finset.mem_range.mp ht))
  have hY_mem : ∀ n, ∀ r < M n, MemLp (Y n r) 2 P := fun n r hr ↦
    MemLp.of_bound (hY_meas n r hr).aestronglyMeasurable (B n)
      (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hbound_block n r hr ω)
  have hint_abs : ∀ n, ∀ r < M n, |P[Y n r]| ≤ B n := by
    intro n r hr
    calc
      |P[Y n r]| ≤ ∫ ω, |Y n r ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Ω, B n ∂P :=
        integral_mono ((hY_mem n r hr).integrable (by norm_num)).abs (integrable_const (B n))
          (fun ω ↦ hbound_block n r hr ω)
      _ = B n := by simp
  have hW_bound : ∀ n, ∀ r < M n, ∀ ω, |W n r ω| ≤ (2 * B n) / s n := by
    intro n r hr ω
    have hs_nn : 0 ≤ s n := Real.sqrt_nonneg _
    dsimp [W]
    rw [abs_div, abs_of_nonneg hs_nn]
    refine div_le_div_of_nonneg_right ?_ hs_nn
    calc
      |Y n r ω - P[Y n r]| ≤ |Y n r ω| + |P[Y n r]| := abs_sub _ _
      _ ≤ B n + B n := add_le_add (hbound_block n r hr ω) (hint_abs n r hr)
      _ = 2 * B n := by ring
  have hLind : IsLindebergArray W M (fun _ ↦ P) :=
    isLindebergArray_of_vanishing_bound
      (fun n r hr ↦ ((hY_meas n r hr).sub_const _).div_const _)
      hW_bound
      hB_ratio
  have hindep_row : ∀ n, iIndepFun ((Finset.range (M n)).restrict (W n)) P := by
    intro n
    exact (hindep_block n).comp
      (fun r x ↦ (x - P[Y n (r : ℕ)]) / s n)
      (fun r ↦ (measurable_id.sub_const _).div_const _)
  have hmean_row : ∀ n, ∀ r < M n, ∫ ω, W n r ω ∂P = 0 := by
    intro n r hr
    dsimp [W]
    rw [integral_div, integral_sub ((hY_mem n r hr).integrable (by norm_num)) (integrable_const _)]
    simp
  have hvar_row :
      Tendsto (fun n ↦ ∑ r ∈ Finset.range (M n), ∫ ω, W n r ω ^ 2 ∂P) atTop (𝓝 (1 : ℝ)) := by
    have hev : ∀ᶠ n in atTop, (∑ r ∈ Finset.range (M n), ∫ ω, W n r ω ^ 2 ∂P) = 1 := by
      filter_upwards [hvar_pos] with n hv_pos
      have hterm : ∀ r ∈ Finset.range (M n), ∫ ω, W n r ω ^ 2 ∂P = Var[Y n r; P] / v n := by
        intro r hr
        have hr' : r < M n := Finset.mem_range.mp hr
        have hsq_eq : (fun ω ↦ W n r ω ^ 2) = fun ω ↦ (v n)⁻¹ * (Y n r ω - P[Y n r]) ^ 2 := by
          ext ω
          dsimp [W, s]
          rw [div_pow, Real.sq_sqrt hv_pos.le]
          ring
        rw [hsq_eq, integral_const_mul, ← variance_eq_integral (hY_meas n r hr'), div_eq_inv_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      exact div_self hv_pos.ne'
    exact tendsto_const_nhds.congr' (EventuallyEq.symm hev)
  have hclt := hLind.tendstoInDistribution_sum (v := 1) hindep_row hmean_row hvar_row hZ
  have hsum_block : ∀ n ω,
      ∑ r ∈ Finset.range (M n), (Y n r ω - P[Y n r]) =
        ∑ j ∈ Finset.range (M n * b n), (X n j ω - P[X n j]) := by
    intro n ω
    have hterm : ∀ r ∈ Finset.range (M n),
        Y n r ω - P[Y n r] =
          ∑ t ∈ Finset.range (b n), (X n (r * b n + t) ω - P[X n (r * b n + t)]) := by
      intro r hr
      have hr' : r < M n := Finset.mem_range.mp hr
      dsimp [Y]
      rw [integral_finsetSum _ fun t ht ↦
        hint n _ (hidx_lt n r t hr' (Finset.mem_range.mp ht)), ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl hterm, sum_range_mul_blocks (fun j ↦ X n j ω - P[X n j])]
  have hsum_eq : (fun n ω ↦ ∑ r ∈ Finset.range (M n), W n r ω) =
      (fun (n : ℕ) (ω : Ω) ↦
        (∑ j ∈ Finset.range (M n * b n), (X n j ω - P[X n j])) / s n) := by
    ext n ω
    dsimp [W]
    rw [← Finset.sum_div, hsum_block]
  rwa [hsum_eq] at hclt

/-- **Block-sum triangular-array CLT for weighted topological statistics (Sections 4B2 & 5,
lines 546–573 and 838)**: for a triangular array of multiplicities `m_{n, j}` (`j < M n * b n`)
with weights `w_j` (`w_j ∈ {1, j, 1 - j, 1 + j}` in 2D) whose block sums
`Y_{n,r} = ∑_{t < b n} w_{r b_n + t} m_{n, r b_n + t}` are row-wise independent across `r < M n`,
if `|w_j m_{n, j}| ≤ B_n`, the cumulative block variance `S_n² = ∑_{r < M n} Var[Y_{n,r}; P]` is
eventually positive, and `2 b_n B_n / √(S_n²) → 0`, then the standardized topological statistic
converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_blockSum_weighted_topology_stat {Ω Ω' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {m : (n : ℕ) → ℕ → Ω → ℝ} {w : ℕ → ℝ} {M b : ℕ → ℕ} {B : ℕ → ℝ}
    {Z : Ω' → ℝ}
    (hmeas : ∀ n, ∀ j < M n * b n, AEMeasurable (m n j) P)
    (hindep_block : ∀ n, iIndepFun
      ((Finset.range (M n)).restrict
        (fun r ω ↦ ∑ t ∈ Finset.range (b n), w (r * b n + t) * m n (r * b n + t) ω)) P)
    (hbound : ∀ n, ∀ j < M n * b n, ∀ ω, |w j * m n j ω| ≤ B n)
    (hvar_pos : ∀ᶠ n in atTop,
      0 < ∑ r ∈ Finset.range (M n),
        Var[fun ω ↦ ∑ t ∈ Finset.range (b n), w (r * b n + t) * m n (r * b n + t) ω; P])
    (hB_ratio : Tendsto
      (fun n ↦ (2 * ((b n : ℝ) * B n)) / Real.sqrt (∑ r ∈ Finset.range (M n),
        Var[fun ω ↦ ∑ t ∈ Finset.range (b n), w (r * b n + t) * m n (r * b n + t) ω; P]))
      atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦
        (∑ j ∈ Finset.range (M n * b n),
          (w j * m n j ω - P[fun ω' ↦ w j * m n j ω'])) /
          Real.sqrt (∑ r ∈ Finset.range (M n),
            Var[fun ω' ↦ ∑ t ∈ Finset.range (b n), w (r * b n + t) * m n (r * b n + t) ω'; P]))
      atTop Z (fun _ ↦ P) P' := by
  let X : (n : ℕ) → ℕ → Ω → ℝ := fun n j ω ↦ w j * m n j ω
  have hX_meas : ∀ n, ∀ j < M n * b n, AEMeasurable (X n j) P :=
    fun n j hj ↦ (hmeas n j hj).const_mul (w j)
  have hX_int : ∀ n, ∀ j < M n * b n, Integrable (X n j) P := fun n j hj ↦
    (MemLp.of_bound (p := 2) (hX_meas n j hj).aestronglyMeasurable (B n)
      (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs, X] using hbound n j hj ω)).integrable
      (by norm_num)
  have hblock_bound : ∀ n, ∀ r < M n, ∀ ω,
      |∑ t ∈ Finset.range (b n), X n (r * b n + t) ω| ≤ (b n : ℝ) * B n := by
    intro n r hr ω
    have hidx : ∀ t < b n, r * b n + t < M n * b n := fun t ht ↦ by
      calc
        r * b n + t < r * b n + b n := Nat.add_lt_add_left ht _
        _ = (r + 1) * b n := by rw [Nat.succ_mul]
        _ ≤ M n * b n := Nat.mul_le_mul_right _ hr
    calc
      |∑ t ∈ Finset.range (b n), X n (r * b n + t) ω|
        ≤ ∑ t ∈ Finset.range (b n), |X n (r * b n + t) ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range (b n), B n :=
        Finset.sum_le_sum fun t ht ↦ hbound n _ (hidx t (Finset.mem_range.mp ht)) ω
      _ = (b n : ℝ) * B n := by simp
  exact tendstoInDistribution_triangular_blockSum
    hX_meas hX_int hindep_block hblock_bound hvar_pos hB_ratio hZ

end Papers.arxiv_2507_06255

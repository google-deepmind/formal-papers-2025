module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Elie Attal, Dimitri
   Sotnikov, "Efficient Simulation of Hawkes Processes using their Affine Volterra Structure",
   arXiv:2511.13554, https://arxiv.org/abs/2511.13554. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13554.Scheme
public import PaperLib.Probability.SkorokhodSpace.Compactness

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# Hawkes iVi Scheme: Pathwise Supremum Identities, Grid Variation, and Martingale Bounds

This module establishes the small-step kernel weight asymptotics, pathwise monotonicity and
supremum identities for the `SkorokhodD01` embeddings of `(Λ^n, N^n, Z^n)`, the pathwise grid
variation inequality for `Λ^n`, and the quadratic-variation Doob maximal inequality for the
compensated martingale `Z^n = N^n - Λ^n`.

## Main declarations

* `Papers.arxiv_2511_13554.tendsto_kernelWeight_zero`,
  `Papers.arxiv_2511_13554.exists_n0_kernelWeight_zero_lt_one`
* `Papers.arxiv_2511_13554.HawkesIviScheme.monotoneOn_schemeLambda`,
  `Papers.arxiv_2511_13554.HawkesIviScheme.monotoneOn_schemeCount`,
  `Papers.arxiv_2511_13554.HawkesIviScheme.supAbsFunctional_schemeLambdaD01`,
  `Papers.arxiv_2511_13554.HawkesIviScheme.supAbsFunctional_schemeCountD01`,
  `Papers.arxiv_2511_13554.HawkesIviScheme.supAbsFunctional_schemeZD01`
* `Papers.arxiv_2511_13554.HawkesIviScheme.integral_schemeZ_sq_eq_schemeQuadVar`,
  `Papers.arxiv_2511_13554.HawkesIviScheme.integral_sup_schemeZ_sq_le`
* `Papers.arxiv_2511_13554.HawkesIviScheme.schemeLambda_gridPt_sub_le`,
  `Papers.arxiv_2511_13554.HawkesIviScheme.schemeLambda_gridPt_sub_le_succ`,
  `Papers.arxiv_2511_13554.HawkesIviScheme.schemeLambda_gridPt_sub_le_succ_indicator`

## Source correspondence

* Section 3 small-step threshold `k_0^n < 1`:
  `tendsto_kernelWeight_zero`, `exists_n0_kernelWeight_zero_lt_one`.
* Lemma 5.4 (Equation (5.8)):
  `HawkesIviScheme.schemeLambda_gridPt_sub_le`,
  `HawkesIviScheme.schemeLambda_gridPt_sub_le_succ`,
  `HawkesIviScheme.schemeLambda_gridPt_sub_le_succ_indicator`.
* Remark 5.5 (Equation (5.4) maximal bound):
  `HawkesIviScheme.integral_schemeZ_sq_eq_schemeQuadVar`,
  `HawkesIviScheme.integral_sup_schemeZ_sq_le`.

## Formalization notes

In Lemma 5.4 (`main.tex` L1018), the literal upper integration limit
`t_{j+1}^n` evaluates `K(s + t_i^n - t_j^n)` at shifted times up to `T + T/n > T` when `i = n`
and `s ∈ (t_j^n, t_{j+1}^n)`. Because `N_0^n = 0`, the `m = j` summand drops out, yielding the
sharper unconditional bound `schemeLambda_gridPt_sub_le` with upper limit `t_j^n` (keeping
`s + t_i^n - t_j^n ≤ t_i^n ≤ T`). We also prove the literal `t_{j+1}^n` bound both under
`IntegrableOn K (Icc 0 (2 * T))` (`schemeLambda_gridPt_sub_le_succ`) and unconditionally for the
paper's zero-extended kernel `K̃ = (Icc 0 T).indicator K` from `main.tex` L222
(`schemeLambda_gridPt_sub_le_succ_indicator`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2511_13554

/-! ### 1. Small-Step Kernel Weight Asymptotics and Threshold `n₀` -/

/-- For `0 < T` and `K` integrable on `[0, T]`, the initial kernel weight
`k_0^n = ∫_0^{T/n} K(s) ds` converges to `0` as `n → ∞`. -/
theorem tendsto_kernelWeight_zero {T : ℝ} (hT : 0 < T) {K : ℝ → ℝ}
    (hK_int : IntegrableOn K (Icc 0 T)) :
    Tendsto (fun n : ℕ ↦ kernelWeight K T n 0) atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let F : ℕ → ℝ → ℝ := fun n s ↦ (Ioc (0 : ℝ) (T / (n : ℝ))).indicator K s
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n ↦
    hK_int.aestronglyMeasurable.indicator measurableSet_Ioc
  have hF_bound : ∀ n : ℕ, ∀ᵐ s ∂μ, ‖F n s‖ ≤ ‖K s‖ := fun n ↦
    ae_of_all _ fun s ↦ norm_indicator_le_norm_self K s
  have h_tendsto_div : Tendsto (fun n : ℕ ↦ T / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hF_lim : ∀ᵐ s ∂μ, Tendsto (fun n : ℕ ↦ F n s) atTop (𝓝 (0 : ℝ)) := by
    refine ae_of_all _ fun s ↦ ?_
    by_cases hs : 0 < s
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [h_tendsto_div.eventually (gt_mem_nhds hs)] with n hn
      have hnot : s ∉ Ioc (0 : ℝ) (T / (n : ℝ)) := fun hmem ↦ (hmem.2.trans_lt hn).false
      simp [F, hnot]
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
      have hnot : s ∉ Ioc (0 : ℝ) (T / (n : ℝ)) := fun hmem ↦ hs hmem.1
      simp [F, hnot]
  have h_int_lim :=
    tendsto_integral_of_dominated_convergence (fun s ↦ ‖K s‖) hF_meas hK_int.norm hF_bound hF_lim
  simp only [integral_zero] at h_int_lim
  refine h_int_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv_le : T / (n : ℝ) ≤ T := div_le_self hT.le (by exact_mod_cast hn)
  have hsub : Ioc (0 : ℝ) (T / (n : ℝ)) ⊆ Icc 0 T :=
    fun s hs ↦ ⟨hs.1.le, hs.2.trans hdiv_le⟩
  have h_ind : ∫ s, F n s ∂μ = ∫ s in Ioc (0 : ℝ) (T / (n : ℝ)), K s := by
    dsimp only [μ, F]
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left hsub]
  rw [h_ind, kernelWeight_def, gridPt_zero]
  have hg1 : gridPt T n 1 = T / (n : ℝ) := by simp [gridPt_def]
  rw [hg1, intervalIntegral.integral_of_le (div_nonneg hT.le hn_pos.le)]

/-- For `0 < T` and `K` integrable on `[0, T]`, there exists a threshold `n₀ ≥ 1` such that
`k_0^n < 1` for every `n ≥ n₀`. -/
theorem exists_n0_kernelWeight_zero_lt_one {T : ℝ} (hT : 0 < T) {K : ℝ → ℝ}
    (hK_int : IntegrableOn K (Icc 0 T)) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, kernelWeight K T n 0 < 1 := by
  have hev := (tendsto_kernelWeight_zero hT hK_int).eventually
    (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact ⟨max N 1, le_max_right N 1, fun n hn ↦ hN n ((le_max_left N 1).trans hn)⟩

/-! ### 2. Pathwise Monotonicity, Supremum Identities, and `L²` Integrability -/

namespace HawkesIviScheme

section PathwiseAndMartingale

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {g₀ K : ℝ → ℝ} {n : ℕ} (S : HawkesIviScheme P T g₀ K n)

private lemma floor_le_n_of_le_T {T : ℝ} (hT : 0 < T) (n : ℕ) {t : ℝ} (ht : t ≤ T) :
    ⌊(n : ℝ) * t / T⌋₊ ≤ n := by
  by_cases ht0 : t ≤ 0
  · rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) ht0) hT.le)]
    exact Nat.zero_le n
  · refine Nat.floor_le_of_le ?_
    rw [div_le_iff₀ hT]
    exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)

/-- Pathwise nonnegativity of `Λ_t^n` for `t ≤ T`. -/
theorem schemeLambda_nonneg {t : ℝ} (ht : t ≤ T) (ω : Ω) : 0 ≤ S.schemeLambda t ω := by
  rw [schemeLambda_def]
  have hle : ⌊(n : ℝ) * t / T⌋₊ ≤ n := floor_le_n_of_le_T S.hT n ht
  exact Finset.sum_nonneg fun i hi ↦ S.lamHat_nonneg ((Finset.mem_range.mp hi).trans_le hle) ω

/-- Pathwise monotonicity of `Λ^n` on `[0, T]`. -/
theorem monotoneOn_schemeLambda (ω : Ω) :
    MonotoneOn (fun t ↦ S.schemeLambda t ω) (Icc 0 T) := by
  intro s _ t ht hst
  simp only [schemeLambda_def]
  have hmono : ⌊(n : ℝ) * s / T⌋₊ ≤ ⌊(n : ℝ) * t / T⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)) S.hT.le)
  have ht_le : ⌊(n : ℝ) * t / T⌋₊ ≤ n := floor_le_n_of_le_T S.hT n ht.2
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmono) fun i hi _ ↦
    S.lamHat_nonneg ((Finset.mem_range.mp hi).trans_le ht_le) ω

/-- Pathwise nonnegativity of `N_t^n` for all `t : ℝ`. -/
theorem schemeCount_nonneg (t : ℝ) (ω : Ω) : 0 ≤ S.schemeCount t ω := by
  rw [schemeCount_def]
  exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Pathwise monotonicity of `N^n` on `ℝ`. -/
theorem monotone_schemeCount (ω : Ω) : Monotone (fun t ↦ S.schemeCount t ω) := by
  intro s t hst
  simp only [schemeCount_def]
  have hmono : ⌊(n : ℝ) * s / T⌋₊ ≤ ⌊(n : ℝ) * t / T⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)) S.hT.le)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmono)
    fun _ _ _ ↦ Nat.cast_nonneg _

/-- Pathwise monotonicity of `N^n` on `[0, T]`. -/
theorem monotoneOn_schemeCount (ω : Ω) :
    MonotoneOn (fun t ↦ S.schemeCount t ω) (Icc 0 T) :=
  (S.monotone_schemeCount ω).monotoneOn (Icc 0 T)

/-- Supremum norm of the Skorokhod embedding `schemeLambdaD01` equals the terminal value
`Λ_T^n(ω)`. -/
theorem supAbsFunctional_schemeLambdaD01 (ω : Ω) :
    supAbsFunctional (S.schemeLambdaD01 ω) = S.schemeLambda T ω := by
  rw [schemeLambdaD01_def, supAbsFunctional_flatRightInterpD01]
  have hT_eq : S.schemeLambda T ω = ∑ i ∈ Finset.range n, S.lamHat i ω := by
    rw [schemeLambda_def, mul_div_cancel_right₀ _ S.hT.ne', Nat.floor_natCast]
  rw [hT_eq]
  refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) ?_
  · have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hnonneg : 0 ≤ ∑ i ∈ Finset.range k, S.lamHat i ω :=
      Finset.sum_nonneg fun i hi ↦ S.lamHat_nonneg ((Finset.mem_range.mp hi).trans_le hk_le) ω
    rw [abs_of_nonneg hnonneg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk_le) fun i hi _ ↦
      S.lamHat_nonneg (Finset.mem_range.mp hi) ω
  · have hn_mem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    calc ∑ i ∈ Finset.range n, S.lamHat i ω
        ≤ |∑ i ∈ Finset.range n, S.lamHat i ω| := le_abs_self _
      _ ≤ _ := Finset.le_sup' (fun k ↦ |∑ i ∈ Finset.range k, S.lamHat i ω|) hn_mem

/-- Pathwise supremum of `Λ_t^n(ω)` over `t ∈ [0, T]` equals `Λ_T^n(ω)`. -/
theorem sSup_schemeLambda_Icc (ω : Ω) :
    sSup ((fun t ↦ S.schemeLambda t ω) '' Icc 0 T) = S.schemeLambda T ω := by
  refine IsGreatest.csSup_eq ⟨⟨T, ⟨S.hT.le, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact S.monotoneOn_schemeLambda ω ht ⟨S.hT.le, le_rfl⟩ ht.2

/-- Pathwise supremum of `|Λ_t^n(ω)|` over `t ∈ [0, T]` equals `Λ_T^n(ω)`. -/
theorem sSup_abs_schemeLambda_Icc (ω : Ω) :
    sSup ((fun t ↦ |S.schemeLambda t ω|) '' Icc 0 T) = S.schemeLambda T ω := by
  refine IsGreatest.csSup_eq
    ⟨⟨T, ⟨S.hT.le, le_rfl⟩, abs_of_nonneg (S.schemeLambda_nonneg le_rfl ω)⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rw [abs_of_nonneg (S.schemeLambda_nonneg ht.2 ω)]
  exact S.monotoneOn_schemeLambda ω ht ⟨S.hT.le, le_rfl⟩ ht.2

/-- Supremum norm of the Skorokhod embedding `schemeCountD01` equals the terminal value
`N_T^n(ω)`. -/
theorem supAbsFunctional_schemeCountD01 (ω : Ω) :
    supAbsFunctional (S.schemeCountD01 ω) = S.schemeCount T ω := by
  rw [schemeCountD01_def, supAbsFunctional_flatRightInterpD01]
  have hT_eq : S.schemeCount T ω = ∑ i ∈ Finset.range n, (S.Nhat i ω : ℝ) := by
    rw [schemeCount_def, mul_div_cancel_right₀ _ S.hT.ne', Nat.floor_natCast]
  rw [hT_eq]
  refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) ?_
  · have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hnonneg : 0 ≤ ∑ i ∈ Finset.range k, (S.Nhat i ω : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    rw [abs_of_nonneg hnonneg]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk_le)
      fun _ _ _ ↦ Nat.cast_nonneg _
  · have hn_mem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    calc ∑ i ∈ Finset.range n, (S.Nhat i ω : ℝ)
        ≤ |∑ i ∈ Finset.range n, (S.Nhat i ω : ℝ)| := le_abs_self _
      _ ≤ _ := Finset.le_sup' (fun k ↦ |∑ i ∈ Finset.range k, (S.Nhat i ω : ℝ)|) hn_mem

/-- Pathwise supremum of `N_t^n(ω)` over `t ∈ [0, T]` equals `N_T^n(ω)`. -/
theorem sSup_schemeCount_Icc (ω : Ω) :
    sSup ((fun t ↦ S.schemeCount t ω) '' Icc 0 T) = S.schemeCount T ω := by
  refine IsGreatest.csSup_eq ⟨⟨T, ⟨S.hT.le, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact S.monotoneOn_schemeCount ω ht ⟨S.hT.le, le_rfl⟩ ht.2

/-- Pathwise supremum of `|N_t^n(ω)|` over `t ∈ [0, T]` equals `N_T^n(ω)`. -/
theorem sSup_abs_schemeCount_Icc (ω : Ω) :
    sSup ((fun t ↦ |S.schemeCount t ω|) '' Icc 0 T) = S.schemeCount T ω := by
  refine IsGreatest.csSup_eq ⟨⟨T, ⟨S.hT.le, le_rfl⟩, abs_of_nonneg (S.schemeCount_nonneg T ω)⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rw [abs_of_nonneg (S.schemeCount_nonneg t ω)]
  exact S.monotoneOn_schemeCount ω ht ⟨S.hT.le, le_rfl⟩ ht.2

/-- Supremum norm of the Skorokhod embedding `schemeZD01` equals the maximum of `|Z_{t_k^n}^n(ω)|`
over `0 ≤ k ≤ n`. -/
theorem supAbsFunctional_schemeZD01 (ω : Ω) :
    supAbsFunctional (S.schemeZD01 ω) =
      (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
        (fun k ↦ |S.schemeZ (gridPt T n k) ω|) := by
  rw [schemeZD01_def, supAbsFunctional_flatRightInterpD01]
  refine Finset.sup'_congr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ rfl fun k _ ↦ ?_
  rw [S.schemeZ_gridPt]

/-- Pathwise supremum of `|Z_t^n(ω)|` over `t ∈ [0, T]` equals
`supAbsFunctional (S.schemeZD01 ω)`. -/
theorem sSup_abs_schemeZ_Icc (ω : Ω) :
    sSup ((fun t ↦ |S.schemeZ t ω|) '' Icc 0 T) = supAbsFunctional (S.schemeZD01 ω) := by
  rw [S.supAbsFunctional_schemeZD01]
  have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ :=
    Finset.exists_mem_eq_sup' hne (fun k ↦ |S.schemeZ (gridPt T n k) ω|)
  have hk₀_le : k₀ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀_mem)
  refine IsGreatest.csSup_eq ⟨⟨gridPt T n k₀,
    ⟨gridPt_nonneg S.hT.le n k₀, gridPt_le_T S.hT.le S.hn hk₀_le⟩, hk₀_eq.symm⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  let k := ⌊(n : ℝ) * t / T⌋₊
  have hk_mem : k ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (floor_le_n_of_le_T S.hT n ht.2))
  have hZ_eq : S.schemeZ t ω = S.schemeZ (gridPt T n k) ω := by
    rw [schemeZ_def, schemeCount_def, schemeLambda_def, S.schemeZ_gridPt, Finset.sum_sub_distrib]
  dsimp only
  rw [hZ_eq]
  exact Finset.le_sup' (fun j ↦ |S.schemeZ (gridPt T n j) ω|) hk_mem

/-- Square-integrability of `supAbsFunctional (S.schemeLambdaD01 ·)`. -/
lemma memLp_supAbsFunctional_schemeLambdaD01 :
    MemLp (fun ω ↦ supAbsFunctional (S.schemeLambdaD01 ω)) 2 P := by
  have heq : (fun ω ↦ supAbsFunctional (S.schemeLambdaD01 ω)) = S.schemeLambda T :=
    funext S.supAbsFunctional_schemeLambdaD01
  rw [heq]
  exact S.memLp_schemeLambda le_rfl

/-- Square-integrability of `supAbsFunctional (S.schemeCountD01 ·)`. -/
lemma memLp_supAbsFunctional_schemeCountD01 :
    MemLp (fun ω ↦ supAbsFunctional (S.schemeCountD01 ω)) 2 P := by
  have heq : (fun ω ↦ supAbsFunctional (S.schemeCountD01 ω)) = S.schemeCount T :=
    funext S.supAbsFunctional_schemeCountD01
  rw [heq]
  exact S.memLp_schemeCount le_rfl

/-- Square-integrability of `supAbsFunctional (S.schemeZD01 ·)`. -/
lemma memLp_supAbsFunctional_schemeZD01 :
    MemLp (fun ω ↦ supAbsFunctional (S.schemeZD01 ω)) 2 P := by
  have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  have heq : (fun ω ↦ supAbsFunctional (S.schemeZD01 ω)) =
      (Finset.range (n + 1)).sup' hne (fun k ω ↦ |S.schemeZ (gridPt T n k) ω|) := by
    ext ω
    rw [S.supAbsFunctional_schemeZD01, Finset.sup'_apply hne]
  rw [heq]
  exact Finset.sup'_induction hne (fun k ω ↦ |S.schemeZ (gridPt T n k) ω|)
    (p := fun g ↦ MemLp g 2 P)
    (fun _ hf _ hg ↦ hf.sup hg) fun k hk ↦
      (S.memLp_schemeZ
        (gridPt_le_T S.hT.le S.hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).abs

/-! ### 3. Martingale `L²` Isometry and Doob Maximal Bound for `Z^n` -/

private lemma integral_schemeZ_gridPt_sq_eq {i : ℕ} (hi : i ≤ n) :
    ∫ ω, (S.schemeZ (gridPt T n i) ω) ^ 2 ∂P =
      ∫ ω, S.schemeQuadVar (gridPt T n i) ω ∂P := by
  induction i with
  | zero => simp [gridPt_zero]
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_le hi
    have hk_le : k ≤ n := hk_lt.le
    let Zk : Ω → ℝ := S.schemeZ (gridPt T n k)
    let dk : Ω → ℝ := fun ω ↦ (S.Nhat k ω : ℝ) - S.lamHat k ω
    have hZk_L2 : MemLp Zk 2 P := S.memLp_schemeZ (gridPt_le_T S.hT.le S.hn hk_le)
    have hdk_L2 : MemLp dk 2 P := (S.memLp_Nhat hk_lt).sub (S.memLp_lamHat hk_lt)
    have hZ_succ : ∀ ω, (S.schemeZ (gridPt T n (k + 1)) ω) ^ 2 =
        Zk ω ^ 2 + 2 * (Zk ω * dk ω) + dk ω ^ 2 := by
      intro ω
      simp only [Zk, dk, S.schemeZ_gridPt, Finset.sum_range_succ]
      ring
    have hQ_succ : ∀ ω, S.schemeQuadVar (gridPt T n (k + 1)) ω =
        S.schemeQuadVar (gridPt T n k) ω + dk ω ^ 2 := by
      intro ω
      simp only [dk, S.schemeQuadVar_gridPt, Finset.sum_range_succ]
    have hcross_int : Integrable (fun ω ↦ Zk ω * dk ω) P := hZk_L2.integrable_mul hdk_L2
    have hdk_int : Integrable dk P := hdk_L2.integrable one_le_two
    have hcond_dk : P[dk | S.filtration (gridPt T n k)] =ᵐ[P] 0 := by
      have hsub := condExp_sub
        ((S.memLp_Nhat hk_lt).integrable one_le_two)
        ((S.memLp_lamHat hk_lt).integrable one_le_two) (S.filtration (gridPt T n k))
      filter_upwards [hsub, S.condExp_Nhat_eq le_rfl hk_lt] with ω hs hN
      change P[(fun ω' ↦ (S.Nhat k ω' : ℝ)) - S.lamHat k | S.filtration (gridPt T n k)] ω = 0
      rw [hs, Pi.sub_apply, hN, sub_self]
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (m := S.filtration (gridPt T n k))
      (S.stronglyAdapted_schemeZ (gridPt T n k)) hcross_int hdk_int
    have hcond_cross : P[fun ω ↦ Zk ω * dk ω | S.filtration (gridPt T n k)] =ᵐ[P] 0 := by
      filter_upwards [hpull, hcond_dk] with ω hp hd
      have hp' : P[fun ω' ↦ Zk ω' * dk ω' | S.filtration (gridPt T n k)] ω =
          Zk ω * P[dk | S.filtration (gridPt T n k)] ω := hp
      rw [hp', hd, Pi.zero_apply, mul_zero]
    have hcross_zero : ∫ ω, Zk ω * dk ω ∂P = 0 := by
      rw [← integral_condExp (S.filtration.le (gridPt T n k)),
        integral_congr_ae hcond_cross]
      simp
    have hZ_eq_fun : (fun ω ↦ (S.schemeZ (gridPt T n (k + 1)) ω) ^ 2) =
        fun ω ↦ (Zk ω ^ 2 + 2 * (Zk ω * dk ω)) + dk ω ^ 2 := by
      ext ω; exact hZ_succ ω
    have hQ_eq_fun : (fun ω ↦ S.schemeQuadVar (gridPt T n (k + 1)) ω) =
        fun ω ↦ S.schemeQuadVar (gridPt T n k) ω + dk ω ^ 2 := by
      ext ω; exact hQ_succ ω
    rw [hZ_eq_fun, hQ_eq_fun,
      integral_add (f := fun ω ↦ Zk ω ^ 2 + 2 * (Zk ω * dk ω)) (g := fun ω ↦ dk ω ^ 2)
        (hZk_L2.integrable_sq.add (hcross_int.const_mul 2)) hdk_L2.integrable_sq,
      integral_add (f := fun ω ↦ Zk ω ^ 2) (g := fun ω ↦ 2 * (Zk ω * dk ω))
        hZk_L2.integrable_sq (hcross_int.const_mul 2),
      integral_const_mul, hcross_zero, mul_zero, add_zero, ih hk_le,
      integral_add (f := fun ω ↦ S.schemeQuadVar (gridPt T n k) ω) (g := fun ω ↦ dk ω ^ 2)
        (S.integrable_schemeQuadVar (gridPt_le_T S.hT.le S.hn hk_le)) hdk_L2.integrable_sq]

/-- For every `t ≤ T`, `𝔼[(Z_t^n)^2] = 𝔼[[Z^n]_t]`. -/
theorem integral_schemeZ_sq_eq_schemeQuadVar {t : ℝ} (ht : t ≤ T) :
    ∫ ω, (S.schemeZ t ω) ^ 2 ∂P = ∫ ω, S.schemeQuadVar t ω ∂P := by
  let i := ⌊(n : ℝ) * t / T⌋₊
  have hi : i ≤ n := floor_le_n_of_le_T S.hT n ht
  have hZ : S.schemeZ t = S.schemeZ (gridPt T n i) := by
    ext ω
    rw [schemeZ_def, schemeCount_def, schemeLambda_def, S.schemeZ_gridPt, Finset.sum_sub_distrib]
  have hQ : S.schemeQuadVar t = S.schemeQuadVar (gridPt T n i) := by
    ext ω
    rw [schemeQuadVar_def, S.schemeQuadVar_gridPt]
  rw [hZ, hQ]
  exact S.integral_schemeZ_gridPt_sq_eq hi

/-- Discrete Doob / BDG `L²` maximal inequality for `Z^n = N^n - Λ^n`:
`𝔼[sup_{0 ≤ t ≤ T} |Z_t^n|^2] ≤ 4 𝔼[[Z^n]_T] = 4 ((k_0^n)^2 + (1 - k_0^n)^2) 𝔼[Λ_T^n]`. -/
theorem integral_sup_schemeZ_sq_le :
    ∫ ω, (supAbsFunctional (S.schemeZD01 ω)) ^ 2 ∂P ≤ 4 * ∫ ω, S.schemeQuadVar T ω ∂P ∧
      4 * ∫ ω, S.schemeQuadVar T ω ∂P =
        4 * (kernelWeight K T n 0 ^ 2 + (1 - kernelWeight K T n 0) ^ 2) *
          ∫ ω, S.schemeLambda T ω ∂P := by
  refine ⟨?_, ?_⟩
  · let τ : ℕ → Icc (0 : ℝ) T := fun k ↦
      ⟨gridPt T n (min k n), gridPt_nonneg S.hT.le n _, gridPt_le_T S.hT.le S.hn (min_le_right k n)⟩
    let 𝒢 : Filtration ℕ m :=
      ⟨fun k ↦ S.filtration (τ k).1,
        fun i j hij ↦ S.filtration.mono (gridPt_mono S.hT.le n (min_le_min_right n hij)),
        fun k ↦ S.filtration.le (τ k).1⟩
    let M : ℕ → Ω → ℝ := fun k ↦ S.schemeZ (τ k).1
    have hM : Martingale M 𝒢 P := by
      refine ⟨fun k ↦ S.martingale_schemeZ.1.1 (τ k), fun i j hij ↦ ?_⟩
      exact S.martingale_schemeZ.1.2 (τ i) (τ j)
        (gridPt_mono S.hT.le n (min_le_min_right n hij))
    have hMn_eq : M n = S.schemeZ T := by
      ext ω
      dsimp only [M, τ]
      rw [min_self, gridPt_self T (Nat.one_le_iff_ne_zero.mp S.hn)]
    have hMn_L2 : MemLp (M n) 2 P := by
      rw [hMn_eq]
      exact S.memLp_schemeZ le_rfl
    have hdoob := hM.integral_sq_partialSups_norm_le n hMn_L2
    have hsup_eq : ∀ ω, partialSups (fun k ω' ↦ ‖M k ω'‖) n ω =
        supAbsFunctional (S.schemeZD01 ω) := by
      intro ω
      rw [S.supAbsFunctional_schemeZD01, Pi.partialSups_apply, partialSups_eq_sup'_range]
      refine Finset.sup'_congr ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [M, τ, min_eq_left hk_le, Real.norm_eq_abs]
    have hnorm_T : ∀ ω, ‖M n ω‖ ^ 2 = (S.schemeZ T ω) ^ 2 := by
      intro ω
      rw [hMn_eq, Real.norm_eq_abs, sq_abs]
    simp_rw [hsup_eq, hnorm_T] at hdoob
    exact hdoob.trans_eq (congrArg (4 * ·) (S.integral_schemeZ_sq_eq_schemeQuadVar le_rfl))
  · rw [S.integral_schemeQuadVar_eq S.hT.le le_rfl, mul_assoc]

/-! ### 4. Pathwise Grid Variation Bound for `Λ^n` -/

private lemma volterra_grid_sum_eq {k : ℕ} (hk : k ≤ n) (ω : Ω) :
    ∫ s in Icc 0 (gridPt T n k), S.schemeCount (gridPt T n k - s) ω ∂(discreteKernelMeasure K T n) =
      ∑ l ∈ Finset.range k, kernelWeight K T n l * S.schemeCount (gridPt T n (k - l)) ω := by
  rw [setIntegral_Icc_discreteKernelMeasure S.hT.le S.hK_nonneg S.hn]
  have hfilt : (Finset.range n).filter (fun l ↦ gridPt T n l ≤ gridPt T n k) =
      Finset.range (min n (k + 1)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff,
      gridPt_le_iff_le_floor S.hT S.hn (gridPt_nonneg S.hT.le n k),
      floor_mul_gridPt_div S.hT S.hn k]
    omega
  rw [hfilt]
  have hterm : ∀ l < k,
      kernelWeight K T n l * S.schemeCount (gridPt T n k - gridPt T n l) ω =
        kernelWeight K T n l * S.schemeCount (gridPt T n (k - l)) ω := fun l hl ↦ by
    rw [gridPt_sub_gridPt T n l k hl.le]
  rcases lt_or_eq_of_le hk with hk_lt | rfl
  · rw [min_eq_right hk_lt, Finset.sum_range_succ, sub_self, S.schemeCount_zero, mul_zero,
      add_zero]
    exact Finset.sum_congr rfl fun l hl ↦ hterm l (Finset.mem_range.mp hl)
  · rw [min_eq_left (Nat.le_succ k)]
    exact Finset.sum_congr rfl fun l hl ↦ hterm l (Finset.mem_range.mp hl)

/-- Pathwise grid variation inequality for `Λ^n`: for `j < i ≤ n` and `ω : Ω`,
`Λ_{t_i^n}^n(ω) - Λ_{t_j^n}^n(ω)` is bounded by `∫_{t_j^n}^{t_i^n} g₀(s) ds` plus
`‖N^n(ω)‖_∞ (∫_0^{t_j^n} |K(s + t_i^n - t_j^n) - K(s)| ds + ∫_0^{t_i^n - t_j^n} K(s) ds)`. -/
theorem schemeLambda_gridPt_sub_le {j i : ℕ} (hji : j < i) (hi : i ≤ n) (ω : Ω) :
    S.schemeLambda (gridPt T n i) ω - S.schemeLambda (gridPt T n j) ω ≤
      (∫ s in gridPt T n j..gridPt T n i, g₀ s) +
        supAbsFunctional (S.schemeCountD01 ω) *
          ((∫ s in (0 : ℝ)..gridPt T n j, |K (s + gridPt T n i - gridPt T n j) - K s|) +
            ∫ s in (0 : ℝ)..(gridPt T n i - gridPt T n j), K s) := by
  have hj_le : j ≤ n := hji.le.trans hi
  have hLi := S.schemeLambda_eq_volterra (gridPt_nonneg S.hT.le n i)
    (gridPt_le_T S.hT.le S.hn hi) ω
  have hLj := S.schemeLambda_eq_volterra (gridPt_nonneg S.hT.le n j)
    (gridPt_le_T S.hT.le S.hn hj_le) ω
  rw [floor_mul_gridPt_div S.hT S.hn i, S.volterra_grid_sum_eq hi ω] at hLi
  rw [floor_mul_gridPt_div S.hT S.hn j, S.volterra_grid_sum_eq hj_le ω] at hLj
  have hg₀_0j : IntervalIntegrable g₀ volume 0 (gridPt T n j) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (gridPt_nonneg S.hT.le n j)]
    exact S.hg₀_int.mono_set (Icc_subset_Icc_right (gridPt_le_T S.hT.le S.hn hj_le))
  have hg₀_ji : IntervalIntegrable g₀ volume (gridPt T n j) (gridPt T n i) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (gridPt_mono S.hT.le n hji.le)]
    exact S.hg₀_int.mono_set fun s hs ↦
      ⟨(gridPt_nonneg S.hT.le n j).trans hs.1, hs.2.trans (gridPt_le_T S.hT.le S.hn hi)⟩
  have hg₀_diff : (∫ s in (0 : ℝ)..gridPt T n i, g₀ s) - (∫ s in (0 : ℝ)..gridPt T n j, g₀ s) =
      ∫ s in gridPt T n j..gridPt T n i, g₀ s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hg₀_0j hg₀_ji]
    ring
  have hsum_split :
      (∑ l ∈ Finset.range i, kernelWeight K T n l * S.schemeCount (gridPt T n (i - l)) ω) -
        (∑ m ∈ Finset.range j, kernelWeight K T n m * S.schemeCount (gridPt T n (j - m)) ω) =
      (∑ l ∈ Finset.range (i - j), kernelWeight K T n l * S.schemeCount (gridPt T n (i - l)) ω) +
        ∑ m ∈ Finset.range j,
          (kernelWeight K T n (m + i - j) - kernelWeight K T n m) *
            S.schemeCount (gridPt T n (j - m)) ω := by
    have hij_eq : i = (i - j) + j := (Nat.sub_add_cancel hji.le).symm
    conv_lhs => rw [hij_eq, Finset.sum_range_add]
    have hfirst : ∑ m ∈ Finset.range (i - j),
        kernelWeight K T n m * S.schemeCount (gridPt T n ((i - j) + j - m)) ω =
        ∑ l ∈ Finset.range (i - j),
          kernelWeight K T n l * S.schemeCount (gridPt T n (i - l)) ω := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have h1 : i - j + j - m = i - m := by omega
      rw [h1]
    have hshift : ∑ m ∈ Finset.range j,
        kernelWeight K T n (i - j + m) * S.schemeCount (gridPt T n ((i - j) + j - (i - j + m))) ω =
        ∑ m ∈ Finset.range j,
          kernelWeight K T n (m + i - j) * S.schemeCount (gridPt T n (j - m)) ω := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < j := Finset.mem_range.mp hm
      have h1 : i - j + m = m + i - j := by omega
      have h2 : i - j + j - (m + i - j) = j - m := by omega
      rw [h1, h2]
    rw [hfirst, hshift, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hN_le : ∀ k ≤ n, S.schemeCount (gridPt T n k) ω ≤ supAbsFunctional (S.schemeCountD01 ω) := by
    intro k hk
    rw [S.supAbsFunctional_schemeCountD01]
    exact S.monotoneOn_schemeCount ω
      ⟨gridPt_nonneg S.hT.le n k, gridPt_le_T S.hT.le S.hn hk⟩ ⟨S.hT.le, le_rfl⟩
      (gridPt_le_T S.hT.le S.hn hk)
  have hpart1 :
      ∑ l ∈ Finset.range (i - j),
          kernelWeight K T n l * S.schemeCount (gridPt T n (i - l)) ω ≤
        supAbsFunctional (S.schemeCountD01 ω) *
          ∫ s in (0 : ℝ)..(gridPt T n i - gridPt T n j), K s := by
    have hij_le : i - j ≤ n := (Nat.sub_le i j).trans hi
    calc ∑ l ∈ Finset.range (i - j), kernelWeight K T n l * S.schemeCount (gridPt T n (i - l)) ω
        ≤ ∑ l ∈ Finset.range (i - j),
            kernelWeight K T n l * supAbsFunctional (S.schemeCountD01 ω) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hl_lt : l < n := (Finset.mem_range.mp hl).trans_le hij_le
          exact mul_le_mul_of_nonneg_left (hN_le (i - l) ((Nat.sub_le i l).trans hi))
            (kernelWeight_nonneg S.hT.le S.hK_nonneg S.hn hl_lt)
      _ = supAbsFunctional (S.schemeCountD01 ω) *
            ∑ l ∈ Finset.range (i - j), kernelWeight K T n l := by
          rw [← Finset.sum_mul, mul_comm]
      _ = supAbsFunctional (S.schemeCountD01 ω) *
            ∫ s in (0 : ℝ)..(gridPt T n i - gridPt T n j), K s := by
          rw [sum_kernelWeight_eq_integral S.hT.le S.hK_int S.hn hij_le,
            gridPt_sub_gridPt T n j i hji.le]
  let δ := gridPt T n i - gridPt T n j
  have hgrid_add : ∀ m : ℕ, gridPt T n m + δ = gridPt T n (m + i - j) := fun m ↦ by
    dsimp only [δ]
    simp only [gridPt_def, Nat.cast_sub (hji.le.trans (Nat.le_add_left i m)), Nat.cast_add]
    ring
  have hgrid_add_succ : ∀ m : ℕ, gridPt T n (m + 1) + δ = gridPt T n (m + i - j + 1) := fun m ↦ by
    have hsucc : m + 1 + i - j = m + i - j + 1 := by omega
    rw [← hsucc]
    exact hgrid_add (m + 1)
  have hK_shift_int : ∀ m < j,
      IntervalIntegrable (fun s ↦ K (s + gridPt T n i - gridPt T n j))
        volume (gridPt T n m) (gridPt T n (m + 1)) := by
    intro m hm
    have heq_fn : (fun s ↦ K (s + gridPt T n i - gridPt T n j)) = fun s ↦ K (s + δ) := by
      ext s; rw [add_sub_assoc]
    rw [heq_fn, IntervalIntegrable.comp_add_right_iff, hgrid_add m, hgrid_add_succ m,
      intervalIntegrable_iff_integrableOn_Icc_of_le (gridPt_mono S.hT.le n (Nat.le_succ _))]
    have hhi : m + i - j + 1 ≤ n := by omega
    exact S.hK_int.mono_set fun s hs ↦
      ⟨(gridPt_nonneg S.hT.le n _).trans hs.1, hs.2.trans (gridPt_le_T S.hT.le S.hn hhi)⟩
  have hK_base_int : ∀ m < j,
      IntervalIntegrable K volume (gridPt T n m) (gridPt T n (m + 1)) := by
    intro m hm
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (gridPt_mono S.hT.le n (Nat.le_succ m))]
    have hhi : m + 1 ≤ n := by omega
    exact S.hK_int.mono_set fun s hs ↦
      ⟨(gridPt_nonneg S.hT.le n m).trans hs.1, hs.2.trans (gridPt_le_T S.hT.le S.hn hhi)⟩
  have hpart2 :
      ∑ m ∈ Finset.range j,
          (kernelWeight K T n (m + i - j) - kernelWeight K T n m) *
            S.schemeCount (gridPt T n (j - m)) ω ≤
        supAbsFunctional (S.schemeCountD01 ω) *
          ∫ s in (0 : ℝ)..gridPt T n j, |K (s + gridPt T n i - gridPt T n j) - K s| := by
    have hterm_le : ∀ m ∈ Finset.range j,
        (kernelWeight K T n (m + i - j) - kernelWeight K T n m) *
          S.schemeCount (gridPt T n (j - m)) ω ≤
        supAbsFunctional (S.schemeCountD01 ω) *
          ∫ s in gridPt T n m..gridPt T n (m + 1),
            |K (s + gridPt T n i - gridPt T n j) - K s| := by
      intro m hm
      have hm_lt : m < j := Finset.mem_range.mp hm
      have hcnt_nonneg : 0 ≤ S.schemeCount (gridPt T n (j - m)) ω := S.schemeCount_nonneg _ ω
      have hcnt_le : S.schemeCount (gridPt T n (j - m)) ω ≤
          supAbsFunctional (S.schemeCountD01 ω) :=
        hN_le (j - m) ((Nat.sub_le j m).trans hj_le)
      have hk_shift : kernelWeight K T n (m + i - j) =
          ∫ s in gridPt T n m..gridPt T n (m + 1), K (s + gridPt T n i - gridPt T n j) := by
        have heq_fn : (fun s ↦ K (s + gridPt T n i - gridPt T n j)) = fun s ↦ K (s + δ) := by
          ext s; rw [add_sub_assoc]
        rw [heq_fn, intervalIntegral.integral_comp_add_right K δ, kernelWeight_def,
          hgrid_add m, hgrid_add_succ m]
      have hk_diff_abs : |kernelWeight K T n (m + i - j) - kernelWeight K T n m| ≤
          ∫ s in gridPt T n m..gridPt T n (m + 1),
            |K (s + gridPt T n i - gridPt T n j) - K s| := by
        rw [hk_shift, kernelWeight_def,
          ← intervalIntegral.integral_sub (hK_shift_int m hm_lt) (hK_base_int m hm_lt)]
        exact intervalIntegral.abs_integral_le_integral_abs
          (gridPt_mono S.hT.le n (Nat.le_succ m))
      calc (kernelWeight K T n (m + i - j) - kernelWeight K T n m) *
              S.schemeCount (gridPt T n (j - m)) ω
          ≤ |kernelWeight K T n (m + i - j) - kernelWeight K T n m| *
              S.schemeCount (gridPt T n (j - m)) ω :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hcnt_nonneg
        _ ≤ (∫ s in gridPt T n m..gridPt T n (m + 1),
              |K (s + gridPt T n i - gridPt T n j) - K s|) *
              supAbsFunctional (S.schemeCountD01 ω) :=
            mul_le_mul hk_diff_abs hcnt_le hcnt_nonneg
              ((abs_nonneg _).trans hk_diff_abs)
        _ = supAbsFunctional (S.schemeCountD01 ω) *
              ∫ s in gridPt T n m..gridPt T n (m + 1),
                |K (s + gridPt T n i - gridPt T n j) - K s| := mul_comm _ _
    have habs_int : ∀ m < j,
        IntervalIntegrable (fun s ↦ |K (s + gridPt T n i - gridPt T n j) - K s|)
          volume (gridPt T n m) (gridPt T n (m + 1)) :=
      fun m hm ↦ ((hK_shift_int m hm).sub (hK_base_int m hm)).norm
    calc ∑ m ∈ Finset.range j,
            (kernelWeight K T n (m + i - j) - kernelWeight K T n m) *
              S.schemeCount (gridPt T n (j - m)) ω
        ≤ ∑ m ∈ Finset.range j,
            supAbsFunctional (S.schemeCountD01 ω) *
              ∫ s in gridPt T n m..gridPt T n (m + 1),
                |K (s + gridPt T n i - gridPt T n j) - K s| := Finset.sum_le_sum hterm_le
      _ = supAbsFunctional (S.schemeCountD01 ω) *
            ∑ m ∈ Finset.range j,
              ∫ s in gridPt T n m..gridPt T n (m + 1),
                |K (s + gridPt T n i - gridPt T n j) - K s| := by rw [← Finset.mul_sum]
      _ = supAbsFunctional (S.schemeCountD01 ω) *
            ∫ s in (0 : ℝ)..gridPt T n j, |K (s + gridPt T n i - gridPt T n j) - K s| := by
          have hsum := intervalIntegral.sum_integral_adjacent_intervals habs_int
          simp only [gridPt_zero] at hsum
          rw [hsum]
  calc S.schemeLambda (gridPt T n i) ω - S.schemeLambda (gridPt T n j) ω
      = ((∫ s in (0 : ℝ)..gridPt T n i, g₀ s) - ∫ s in (0 : ℝ)..gridPt T n j, g₀ s) +
          ((∑ l ∈ Finset.range i, kernelWeight K T n l * S.schemeCount (gridPt T n (i - l)) ω) -
            ∑ m ∈ Finset.range j,
              kernelWeight K T n m * S.schemeCount (gridPt T n (j - m)) ω) := by
        rw [hLi, hLj]; ring
    _ = (∫ s in gridPt T n j..gridPt T n i, g₀ s) +
          ((∑ l ∈ Finset.range (i - j),
              kernelWeight K T n l * S.schemeCount (gridPt T n (i - l)) ω) +
            ∑ m ∈ Finset.range j,
              (kernelWeight K T n (m + i - j) - kernelWeight K T n m) *
                S.schemeCount (gridPt T n (j - m)) ω) := by
        rw [hg₀_diff, hsum_split]
    _ ≤ (∫ s in gridPt T n j..gridPt T n i, g₀ s) +
          (supAbsFunctional (S.schemeCountD01 ω) *
            (∫ s in (0 : ℝ)..(gridPt T n i - gridPt T n j), K s) +
            supAbsFunctional (S.schemeCountD01 ω) *
              ∫ s in (0 : ℝ)..gridPt T n j, |K (s + gridPt T n i - gridPt T n j) - K s|) := by
        linarith [hpart1, hpart2]
    _ = (∫ s in gridPt T n j..gridPt T n i, g₀ s) +
          supAbsFunctional (S.schemeCountD01 ω) *
            ((∫ s in (0 : ℝ)..gridPt T n j, |K (s + gridPt T n i - gridPt T n j) - K s|) +
              ∫ s in (0 : ℝ)..(gridPt T n i - gridPt T n j), K s) := by ring

/-- Grid variation inequality with upper translation-integral limit `t_{j+1}^n` when `K` is
integrable on `[0, 2T]` (for example under zero-extension of `K` outside `[0, T]`). -/
theorem schemeLambda_gridPt_sub_le_succ (hK_int2 : IntegrableOn K (Icc 0 (2 * T)))
    {j i : ℕ} (hji : j < i) (hi : i ≤ n) (ω : Ω) :
    S.schemeLambda (gridPt T n i) ω - S.schemeLambda (gridPt T n j) ω ≤
      (∫ s in gridPt T n j..gridPt T n i, g₀ s) +
        supAbsFunctional (S.schemeCountD01 ω) *
          ((∫ s in (0 : ℝ)..gridPt T n (j + 1), |K (s + gridPt T n i - gridPt T n j) - K s|) +
            ∫ s in (0 : ℝ)..(gridPt T n i - gridPt T n j), K s) := by
  let δ := gridPt T n i - gridPt T n j
  have hδ_nonneg : 0 ≤ δ := sub_nonneg.mpr (gridPt_mono S.hT.le n hji.le)
  have hδ_le_T : δ ≤ T := by
    have h1 := gridPt_le_T S.hT.le S.hn hi
    have h2 := gridPt_nonneg S.hT.le n j
    dsimp only [δ]; linarith
  have hj1_le_T : gridPt T n (j + 1) ≤ T := gridPt_le_T S.hT.le S.hn (hji.trans_le hi)
  have hint_sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ gridPt T n (j + 1) →
      IntervalIntegrable (fun s ↦ |K (s + gridPt T n i - gridPt T n j) - K s|) volume a b := by
    intro a b ha hab hb
    have hshift : IntervalIntegrable (fun s ↦ K (s + gridPt T n i - gridPt T n j)) volume a b := by
      have heq_fn : (fun s ↦ K (s + gridPt T n i - gridPt T n j)) = fun s ↦ K (s + δ) := by
        ext s; rw [add_sub_assoc]
      rw [heq_fn, IntervalIntegrable.comp_add_right_iff,
        intervalIntegrable_iff_integrableOn_Icc_of_le (add_le_add_left hab δ)]
      refine hK_int2.mono_set fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hbase : IntervalIntegrable K volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact S.hK_int.mono_set fun s hs ↦ ⟨ha.trans hs.1, hs.2.trans (hb.trans hj1_le_T)⟩
    exact (hshift.sub hbase).norm
  have h0j := hint_sub le_rfl (gridPt_nonneg S.hT.le n j)
    (gridPt_mono S.hT.le n (Nat.le_succ j))
  have hjj1 := hint_sub (gridPt_nonneg S.hT.le n j)
    (gridPt_mono S.hT.le n (Nat.le_succ j)) le_rfl
  have htail_nonneg : 0 ≤ ∫ s in gridPt T n j..gridPt T n (j + 1),
      |K (s + gridPt T n i - gridPt T n j) - K s| :=
    intervalIntegral.integral_nonneg (gridPt_mono S.hT.le n (Nat.le_succ j))
      fun s _ ↦ abs_nonneg _
  have hint_le : ∫ s in (0 : ℝ)..gridPt T n j, |K (s + gridPt T n i - gridPt T n j) - K s| ≤
      ∫ s in (0 : ℝ)..gridPt T n (j + 1), |K (s + gridPt T n i - gridPt T n j) - K s| := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h0j hjj1]
    linarith
  have hbase_bound := S.schemeLambda_gridPt_sub_le hji hi ω
  have hmul_le := mul_le_mul_of_nonneg_left
    (add_le_add_left hint_le (∫ s in (0 : ℝ)..(gridPt T n i - gridPt T n j), K s))
    (supAbsFunctional_nonneg (S.schemeCountD01 ω))
  linarith

/-- Unconditional Lemma 5.4 variation bound (`main.tex` L1018) using the paper's zero-extended
kernel `K̃(s) = K(s) * 1_{[0, T]}(s)` from `main.tex` L222, requiring only `S.hK_int`. -/
theorem schemeLambda_gridPt_sub_le_succ_indicator {j i : ℕ} (hji : j < i) (hi : i ≤ n) (ω : Ω) :
    let Ktilde : ℝ → ℝ := (Icc 0 T).indicator K
    S.schemeLambda (gridPt T n i) ω - S.schemeLambda (gridPt T n j) ω ≤
      (∫ s in gridPt T n j..gridPt T n i, g₀ s) +
        supAbsFunctional (S.schemeCountD01 ω) *
          ((∫ s in (0 : ℝ)..gridPt T n (j + 1),
              |Ktilde (s + gridPt T n i - gridPt T n j) - Ktilde s|) +
            ∫ s in (0 : ℝ)..(gridPt T n i - gridPt T n j), Ktilde s) := by
  intro Ktilde
  let δ := gridPt T n i - gridPt T n j
  have hj_le : j ≤ n := hji.le.trans hi
  have hj_nn : 0 ≤ gridPt T n j := gridPt_nonneg S.hT.le n j
  have hj_le_j1 : gridPt T n j ≤ gridPt T n (j + 1) := gridPt_mono S.hT.le n (Nat.le_succ j)
  have hj1_le_T : gridPt T n (j + 1) ≤ T := gridPt_le_T S.hT.le S.hn (hji.trans_le hi)
  have hi_le_T : gridPt T n i ≤ T := gridPt_le_T S.hT.le S.hn hi
  have hKt_int : Integrable Ktilde volume := S.hK_int.integrable_indicator measurableSet_Icc
  have hint_sub : ∀ {a b : ℝ}, IntervalIntegrable
      (fun s ↦ |Ktilde (s + gridPt T n i - gridPt T n j) - Ktilde s|) volume a b := by
    intro a b
    have hshift :
        IntervalIntegrable (fun s ↦ Ktilde (s + gridPt T n i - gridPt T n j)) volume a b := by
      have heq_fn :
          (fun s ↦ Ktilde (s + gridPt T n i - gridPt T n j)) = fun s ↦ Ktilde (s + δ) := by
        ext s; rw [add_sub_assoc]
      rw [heq_fn, IntervalIntegrable.comp_add_right_iff]
      exact hKt_int.intervalIntegrable
    exact (hshift.sub hKt_int.intervalIntegrable).norm
  have hcongr_j : (∫ s in (0 : ℝ)..gridPt T n j, |K (s + gridPt T n i - gridPt T n j) - K s|) =
      ∫ s in (0 : ℝ)..gridPt T n j, |Ktilde (s + gridPt T n i - gridPt T n j) - Ktilde s| := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hj_nn] at hs
    have hs_mem : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans (hj_le_j1.trans hj1_le_T)⟩
    have hs_shift_mem : s + gridPt T n i - gridPt T n j ∈ Icc 0 T :=
      ⟨by linarith [hs.1, gridPt_mono S.hT.le n hji.le], by linarith [hs.2, hi_le_T]⟩
    simp [Ktilde, indicator_of_mem hs_mem, indicator_of_mem hs_shift_mem]
  have hcongr_d : (∫ s in (0 : ℝ)..δ, K s) = ∫ s in (0 : ℝ)..δ, Ktilde s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (sub_nonneg.mpr (gridPt_mono S.hT.le n hji.le))] at hs
    have hs_mem : s ∈ Icc 0 T := ⟨hs.1, by linarith [hs.2, hi_le_T, hj_nn]⟩
    simp [Ktilde, indicator_of_mem hs_mem]
  have htail_nn : 0 ≤ ∫ s in gridPt T n j..gridPt T n (j + 1),
      |Ktilde (s + gridPt T n i - gridPt T n j) - Ktilde s| :=
    intervalIntegral.integral_nonneg hj_le_j1 fun s _ ↦ abs_nonneg _
  have hint_le : ∫ s in (0 : ℝ)..gridPt T n j,
      |Ktilde (s + gridPt T n i - gridPt T n j) - Ktilde s| ≤
      ∫ s in (0 : ℝ)..gridPt T n (j + 1),
        |Ktilde (s + gridPt T n i - gridPt T n j) - Ktilde s| := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_sub (a := 0) (b := gridPt T n j))
      (hint_sub (a := gridPt T n j) (b := gridPt T n (j + 1)))]
    linarith
  have hbase := S.schemeLambda_gridPt_sub_le hji hi ω
  rw [hcongr_j, hcongr_d] at hbase
  have hmul_le := mul_le_mul_of_nonneg_left
    (add_le_add_right hint_le (∫ s in (0 : ℝ)..δ, Ktilde s))
    (supAbsFunctional_nonneg (S.schemeCountD01 ω))
  linarith

end PathwiseAndMartingale

end HawkesIviScheme

end Papers.arxiv_2511_13554

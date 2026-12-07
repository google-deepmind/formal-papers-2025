module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. T. Dung, H. T. P. Thao, "Total variation
   bounds in the Lindeberg central limit theorem", arXiv:2511.02391v2,
   https://arxiv.org/abs/2511.02391. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.LocallyAC
public import PaperLib.Probability.SteinMethod.NormalEquation.Basic
public import PaperLib.Probability.SteinMethod.SteinKernel.UnboundedTest
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.SteinMethod.NormalEquation.Characterization
import PaperLib.Probability.SteinMethod.NormalEquation.Regularity
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Stein Regularity, Stein Kernels, and Leave-One-Out Score Bounds

Foundational definitions and auxiliary lemmas for *Total variation bounds in the Lindeberg central
limit theorem* (`arXiv:2511.02391v2` by N. T. Dung and H. T. P. Thao), formalized in Lean with
standard axioms:

1. **Normalized partial sums, leave-one-out sums, total variation distance, and Fisher index**:
   `partialNormStd`, `partialNormSum`, `leaveOneOutStd`, `leaveOneOutSum`, variance identities,
   positivity, measurability, `L²` membership, leave-one-out independence, `totalVariationDist`
   duality and convergence in distribution, `fisherInfoIndex`, and `standardizedFisherInfo`.
2. **Uniform bounds for the normal Stein solution**: for any measurable `h : ℝ → ℝ` bounded by `1`,
   `‖normalSteinSol h‖_∞ ≤ √(2 * π)` (`abs_normalSteinSol_le_sqrt_two_mul_pi`) and
   `‖deriv (normalSteinSol h)‖_∞ ≤ 4` (`abs_deriv_normalSteinSol_le_four`).
3. **Stein kernel wrapper**: `steinKernelOfDensity`, nonnegativity, variance identity, and
   integration by parts on order-connected support.
4. **Leave-one-out density and score representation**: `rawDensityScore`,
   `leaveOneOutScoreWeight`, `leaveOneOutSteinWeight`, `L²` bound by the maximal Fisher index,
   Stein integration by parts for `leaveOneOutSum`, local absolute continuity of the leave-one-out
   density, and conditional-expectation score representation.

## Main declarations

- `Papers.arxiv_2511_02391.partialNormStd`, `Papers.arxiv_2511_02391.partialNormSum`,
  `Papers.arxiv_2511_02391.leaveOneOutStd`, `Papers.arxiv_2511_02391.leaveOneOutSum`
- `Papers.arxiv_2511_02391.totalVariationDist`,
  `Papers.arxiv_2511_02391.fisherInfoIndex`, `Papers.arxiv_2511_02391.standardizedFisherInfo`
- `Papers.arxiv_2511_02391.abs_normalSteinSol_le_sqrt_two_mul_pi`,
  `Papers.arxiv_2511_02391.abs_deriv_normalSteinSol_le_four`,
  `Papers.arxiv_2511_02391.normalSteinSol_uniform_bounds`
- `Papers.arxiv_2511_02391.steinKernelOfDensity`,
  `Papers.arxiv_2511_02391.integral_steinKernelOfDensity_mul_eq_variance`,
  `Papers.arxiv_2511_02391.integral_deriv_mul_steinKernelOfDensity_mul_eq_of_ordConnected`
- `Papers.arxiv_2511_02391.rawDensityScore`,
  `Papers.arxiv_2511_02391.leaveOneOutScoreWeight`,
  `Papers.arxiv_2511_02391.leaveOneOutSteinWeight`,
  `Papers.arxiv_2511_02391.memLp_leaveOneOutSteinWeight`,
  `Papers.arxiv_2511_02391.integral_sq_leaveOneOutSteinWeight_le`,
  `Papers.arxiv_2511_02391.integral_deriv_leaveOneOutSum_eq`,
  `Papers.arxiv_2511_02391.leaveOneOutSum_law_and_score`
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_02391

/-! ### 1. Normalized Partial Sums, Leave-One-Out Sums, Total Variation, and Fisher Index -/

section NormalizationAndDistances

/-- Standard deviation `b_n = √(∑_{k < n} E[X_k²])` of the partial sum `X_0 + ... + X_{n-1}`. -/
noncomputable def partialNormStd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  √(∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P)

/-- Unfolding equation for `partialNormStd`. -/
@[simp]
lemma partialNormStd_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) :
    partialNormStd P X n = √(∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P) := by rfl

/-- Normalized partial sum `S_n = (∑_{k < n} X_k) / b_n`. -/
noncomputable def partialNormSum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range n, X k ω) / partialNormStd P X n

/-- Unfolding equation for `partialNormSum`. -/
@[simp]
lemma partialNormSum_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialNormSum P X n ω = (∑ k ∈ Finset.range n, X k ω) / partialNormStd P X n := by rfl

/-- Leave-one-out standard deviation `b_{k,n} = √(b_n² - E[X_k²])`. -/
noncomputable def leaveOneOutStd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (n k : ℕ) : ℝ :=
  √(partialNormStd P X n ^ 2 - ∫ ω, X k ω ^ 2 ∂P)

/-- Unfolding equation for `leaveOneOutStd`. -/
@[simp]
lemma leaveOneOutStd_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (n k : ℕ) :
    leaveOneOutStd P X n k = √(partialNormStd P X n ^ 2 - ∫ ω, X k ω ^ 2 ∂P) := by rfl

/-- Leave-one-out normalized sum `S_{k,n} = (∑_{i < n, i ≠ k} X_i) / b_{k,n}`. -/
noncomputable def leaveOneOutSum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n with i ≠ k, X i ω) / leaveOneOutStd P X n k

/-- Unfolding equation for `leaveOneOutSum`. -/
@[simp]
lemma leaveOneOutSum_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    leaveOneOutSum P X n k ω =
      (∑ i ∈ Finset.range n with i ≠ k, X i ω) / leaveOneOutStd P X n k := by rfl

/-- Nonnegativity of `partialNormStd`. -/
theorem partialNormStd_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) : 0 ≤ partialNormStd P X n :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `leaveOneOutStd`. -/
theorem leaveOneOutStd_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (n k : ℕ) : 0 ≤ leaveOneOutStd P X n k :=
  Real.sqrt_nonneg _

/-- Squared normalization constant `b_n² = ∑_{k < n} E[X_k²]`. -/
theorem partialNormStd_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) :
    partialNormStd P X n ^ 2 = ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P :=
  Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ sq_nonneg (X k ω))

/-- Strict positivity of `partialNormStd` when `1 ≤ n` and each summand has positive second
moment. -/
theorem partialNormStd_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hpos : ∀ i < n, 0 < ∫ ω, X i ω ^ 2 ∂P) :
    0 < partialNormStd P X n := by
  rw [partialNormStd_eq, Real.sqrt_pos]
  exact Finset.sum_pos' (fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (X i ω))
    ⟨0, Finset.mem_range.mpr hn, hpos 0 hn⟩

private lemma partialNormStd_sq_sub_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) {n k : ℕ} (hk : k < n) :
    partialNormStd P X n ^ 2 - ∫ ω, X k ω ^ 2 ∂P =
      ∑ i ∈ Finset.range n with i ≠ k, ∫ ω, X i ω ^ 2 ∂P := by
  rw [partialNormStd_sq, Finset.filter_ne',
    Finset.sum_erase_eq_sub (Finset.mem_range.mpr hk)]

/-- Squared leave-one-out normalization `b_{k,n}² = ∑_{i < n, i ≠ k} E[X_i²]`. -/
theorem leaveOneOutStd_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) {n k : ℕ} (hk : k < n) :
    leaveOneOutStd P X n k ^ 2 =
      ∑ i ∈ Finset.range n with i ≠ k, ∫ ω, X i ω ^ 2 ∂P := by
  rw [leaveOneOutStd_eq, partialNormStd_sq_sub_eq P X hk]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (X i ω))

/-- Decomposition `b_n² = b_{k,n}² + E[X_k²]` for `k < n`. -/
theorem partialNormStd_sq_eq_leaveOneOutStd_sq_add {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) {n k : ℕ} (hk : k < n) :
    partialNormStd P X n ^ 2 = leaveOneOutStd P X n k ^ 2 + ∫ ω, X k ω ^ 2 ∂P := by
  have h1 := partialNormStd_sq_sub_eq P X hk
  have h2 := leaveOneOutStd_sq P X hk
  linarith

/-- Strict positivity of `leaveOneOutStd` for `2 ≤ n` and `k < n` under positive second
moments. -/
theorem leaveOneOutStd_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    (hpos : ∀ i < n, 0 < ∫ ω, X i ω ^ 2 ∂P) :
    0 < leaveOneOutStd P X n k := by
  rw [leaveOneOutStd_eq, partialNormStd_sq_sub_eq P X hk, Real.sqrt_pos]
  let j : ℕ := if k = 0 then 1 else 0
  have hj_lt : j < n := by dsimp only [j]; split_ifs <;> omega
  have hj_ne : j ≠ k := by dsimp only [j]; split_ifs <;> omega
  exact Finset.sum_pos' (fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (X i ω))
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hj_ne⟩, hpos j hj_lt⟩

/-- Decomposition `S_n = (b_{k,n} S_{k,n} + X_k) / b_n` for `2 ≤ n` and `k < n`. -/
theorem partialNormSum_eq_leaveOneOut {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    (hpos : ∀ i < n, 0 < ∫ ω, X i ω ^ 2 ∂P) (ω : Ω) :
    partialNormSum P X n ω =
      (leaveOneOutStd P X n k * leaveOneOutSum P X n k ω + X k ω) / partialNormStd P X n := by
  have hb_pos : 0 < leaveOneOutStd P X n k := leaveOneOutStd_pos P X hn hk hpos
  rw [partialNormSum_eq, leaveOneOutSum_eq, mul_div_cancel₀ _ hb_pos.ne',
    Finset.filter_ne', Finset.sum_erase_add _ _ (Finset.mem_range.mpr hk)]

/-- Almost-everywhere measurability of `partialNormSum P X n`. -/
theorem aemeasurable_partialNormSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {n : ℕ} (hX : ∀ i < n, AEMeasurable (X i) P) :
    AEMeasurable (partialNormSum P X n) P :=
  (Finset.aemeasurable_fun_sum (Finset.range n) fun i hi ↦
    hX i (Finset.mem_range.mp hi)).div_const _

/-- Almost-everywhere measurability of `leaveOneOutSum P X n k`. -/
theorem aemeasurable_leaveOneOutSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {n : ℕ} (hX : ∀ i < n, AEMeasurable (X i) P) (k : ℕ) :
    AEMeasurable (leaveOneOutSum P X n k) P :=
  (Finset.aemeasurable_fun_sum _ fun i hi ↦
    hX i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)).div_const _

private lemma memLp_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma eventuallyEq_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f g : ι → Ω → ℝ} (hfg : ∀ i ∈ s, f i =ᵐ[P] g i) :
    (fun ω ↦ ∑ i ∈ s, f i ω) =ᵐ[P] fun ω ↦ ∑ i ∈ s, g i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hfg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))

private lemma memLp_div_const_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 P) (c : ℝ) :
    MemLp (fun ω ↦ f ω / c) 2 P := by
  simpa [div_eq_inv_mul] using hf.const_mul c⁻¹

/-- Square-integrability of `partialNormSum P X n`. -/
theorem memLp_partialNormSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {n : ℕ} (hX : ∀ i < n, MemLp (X i) 2 P) :
    MemLp (partialNormSum P X n) 2 P :=
  memLp_div_const_aux
    (memLp_finset_sum_aux (Finset.range n) fun i hi ↦ hX i (Finset.mem_range.mp hi)) _

/-- Square-integrability of `leaveOneOutSum P X n k`. -/
theorem memLp_leaveOneOutSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {n : ℕ} (hX : ∀ i < n, MemLp (X i) 2 P) (k : ℕ) :
    MemLp (leaveOneOutSum P X n k) 2 P :=
  memLp_div_const_aux
    (memLp_finset_sum_aux ((Finset.range n).filter (· ≠ k)) fun i hi ↦
      hX i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)) _

private lemma indepFun_coord_finset_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {s : Finset ℕ} {k : ℕ} (hk : k ∉ s) (c : ℕ → ℝ) :
    IndepFun (X k) (fun ω ↦ ∑ i ∈ s, c i * X i ω) P := by
  let Y : ℕ → Ω → ℝ := fun i ↦ (hX i).mk (X i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (hX i).measurable_mk
  have hXY : ∀ i, X i =ᵐ[P] Y i := fun i ↦ (hX i).ae_eq_mk
  have hindepY : iIndepFun Y P := hindep.congr hXY
  have hdisj : Disjoint ({k} : Set ℕ) (↑s : Set ℕ) :=
    Set.disjoint_singleton_left.mpr (Finset.mem_coe.not.mpr hk)
  have hset := hindepY.indepFun_set ({k} : Set ℕ) (↑s : Set ℕ) hdisj hY_meas
  have hL : Measurable (fun z : ({k} : Set ℕ) → ℝ ↦ z ⟨k, Set.mem_singleton k⟩) :=
    measurable_pi_apply (⟨k, Set.mem_singleton k⟩ : ({k} : Set ℕ))
  have hR : Measurable (fun z : (↑s : Set ℕ) → ℝ ↦
      ∑ i ∈ s.attach, c i.1 * z ⟨i.1, Finset.mem_coe.mpr i.2⟩) := by
    refine Finset.measurable_fun_sum s.attach fun i _ ↦ ?_
    exact measurable_const.mul
      (measurable_pi_apply (⟨i.1, Finset.mem_coe.mpr i.2⟩ : (↑s : Set ℕ)))
  have hind_comp := hset.comp hL hR
  have hR_eq : (fun ω ↦ ∑ i ∈ s.attach, c i.1 * Y i.1 ω) =
      fun ω ↦ ∑ i ∈ s, c i * Y i ω := by
    ext ω
    exact Finset.sum_attach s fun i ↦ c i * Y i ω
  have hind_YV : IndepFun (Y k) (fun ω ↦ ∑ i ∈ s, c i * Y i ω) P := by
    simpa [Function.comp_def, hR_eq] using hind_comp
  have hV_ae : (fun ω ↦ ∑ i ∈ s, c i * Y i ω) =ᵐ[P] fun ω ↦ ∑ i ∈ s, c i * X i ω :=
    eventuallyEq_finset_sum_aux s fun i _ ↦ (hXY i).symm.mono fun ω hω ↦ by simp [hω]
  exact hind_YV.congr (hXY k).symm hV_ae

/-- Independence of `X k` and the leave-one-out normalized sum `leaveOneOutSum P X n k`. -/
theorem indepFun_X_leaveOneOutSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) {n k : ℕ} (hk : k < n) :
    IndepFun (X k) (leaveOneOutSum P X n k) P := by
  let s : Finset ℕ := (Finset.range n).erase k
  have hk_not : k ∉ s := Finset.notMem_erase k (Finset.range n)
  let b : ℝ := leaveOneOutStd P X n k
  have hind := indepFun_coord_finset_sum hindep hX hk_not (fun _ ↦ b⁻¹)
  have heq : (fun ω ↦ ∑ i ∈ s, b⁻¹ * X i ω) = leaveOneOutSum P X n k := by
    ext ω
    rw [leaveOneOutSum_eq, Finset.filter_ne', div_eq_inv_mul, Finset.mul_sum]
  have hk_mem : k ∈ Finset.range n := Finset.mem_range.mpr hk
  rw [← Finset.insert_erase hk_mem] at hk_mem
  exact heq ▸ hind

/-- Classical total variation distance `d_TV(μ, ν) = (1 / 2) * tvDist μ ν` in `[0, 1]`. -/
noncomputable def totalVariationDist {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) : ℝ :=
  (2 : ℝ)⁻¹ * MeasureTheory.tvDist μ ν

/-- Unfolding equation for `totalVariationDist`. -/
@[simp]
lemma totalVariationDist_eq {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    totalVariationDist μ ν = (2 : ℝ)⁻¹ * MeasureTheory.tvDist μ ν := by rfl

/-- Nonnegativity of `totalVariationDist`. -/
theorem totalVariationDist_nonneg {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    0 ≤ totalVariationDist μ ν :=
  mul_nonneg (by positivity) MeasureTheory.tvDist_nonneg

/-- Measurable dual supremum characterization of `totalVariationDist`. -/
theorem totalVariationDist_eq_half_sSup_measurable {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] (huv : μ Set.univ = ν Set.univ) :
    totalVariationDist μ ν =
      (2 : ℝ)⁻¹ * sSup {r : ℝ | ∃ h : α → ℝ, Measurable h ∧ (∀ x, |h x| ≤ 1) ∧
        r = |∫ x, h x ∂μ - ∫ x, h x ∂ν|} := by
  rw [totalVariationDist_eq, MeasureTheory.tvDist_eq_sSup_measurable huv]

/-- Continuous test-function upper bound on `totalVariationDist`. -/
theorem totalVariationDist_le_of_forall_continuous {α : Type*} [TopologicalSpace α]
    [NormalSpace α] [MeasurableSpace α] [BorelSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [(μ + ν).WeaklyRegular]
    {C : ℝ} (hC : 0 ≤ C)
    (hcont : ∀ h : α → ℝ, Continuous h → (∀ x, |h x| ≤ 1) →
      |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ 2 * C) :
    totalVariationDist μ ν ≤ C := by
  rw [totalVariationDist_eq]
  have htv := MeasureTheory.tvDist_le_of_forall_continuous (μ := μ) (ν := ν)
    (mul_nonneg (by positivity) hC) hcont
  linarith

/-- Half-scaled continuous test-function upper bound on `totalVariationDist`. -/
theorem totalVariationDist_le_half_of_forall_continuous {α : Type*} [TopologicalSpace α]
    [NormalSpace α] [MeasurableSpace α] [BorelSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [(μ + ν).WeaklyRegular]
    {C : ℝ} (hC : 0 ≤ C)
    (hcont : ∀ h : α → ℝ, Continuous h → (∀ x, |h x| ≤ 1) →
      |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ C) :
    totalVariationDist μ ν ≤ (2 : ℝ)⁻¹ * C := by
  rw [totalVariationDist_eq]
  exact mul_le_mul_of_nonneg_left
    (MeasureTheory.tvDist_le_of_forall_continuous (μ := μ) (ν := ν) hC hcont) (by positivity)

/-- Convergence in `totalVariationDist` implies convergence in distribution. -/
theorem tendstoInDistribution_of_tendsto_totalVariationDist {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ n, AEMeasurable (X n) P) (hZ : ProbabilityTheory.HasLaw Z ν P')
    (htv : Filter.Tendsto (fun n ↦ totalVariationDist (P.map (X n)) ν)
      Filter.atTop (𝓝 0)) :
    MeasureTheory.TendstoInDistribution X Filter.atTop Z (fun _ ↦ P) P' := by
  have htv' : Filter.Tendsto (fun n ↦ MeasureTheory.tvDist (P.map (X n)) ν)
      Filter.atTop (𝓝 0) := by
    have hmul := htv.const_mul (2 : ℝ)
    rw [mul_zero] at hmul
    refine hmul.congr fun n ↦ ?_
    rw [totalVariationDist_eq]
    ring
  exact MeasureTheory.tendstoInDistribution_of_tendsto_tvDist hX hZ htv'

/-- Scale-invariant Fisher information index `J(μ) = Var[id; μ] * locationFisherInfo(μ)`. -/
noncomputable def fisherInfoIndex (μ : Measure ℝ) : ℝ :=
  ProbabilityTheory.variance id μ * (InformationTheory.locationFisherInfo μ).toReal

/-- Unfolding equation for `fisherInfoIndex`. -/
@[simp]
lemma fisherInfoIndex_eq (μ : Measure ℝ) :
    fisherInfoIndex μ =
      ProbabilityTheory.variance id μ * (InformationTheory.locationFisherInfo μ).toReal := by rfl

/-- Standardized Fisher information `J_st(μ) = J(μ) - 1`. -/
noncomputable def standardizedFisherInfo (μ : Measure ℝ) : ℝ :=
  fisherInfoIndex μ - 1

/-- Unfolding equation for `standardizedFisherInfo`. -/
@[simp]
lemma standardizedFisherInfo_eq (μ : Measure ℝ) :
    standardizedFisherInfo μ = fisherInfoIndex μ - 1 := by rfl

/-- Nonnegativity of `fisherInfoIndex`. -/
theorem fisherInfoIndex_nonneg (μ : Measure ℝ) : 0 ≤ fisherInfoIndex μ :=
  mul_nonneg (ProbabilityTheory.variance_nonneg id μ) ENNReal.toReal_nonneg

/-- Pushforward formula for `fisherInfoIndex` along a random variable `F`. -/
theorem fisherInfoIndex_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → ℝ} (hF : AEMeasurable F P) :
    fisherInfoIndex (P.map F) =
      ProbabilityTheory.variance F P * (InformationTheory.locationFisherInfo (P.map F)).toReal := by
  rw [fisherInfoIndex_eq, ProbabilityTheory.variance_map aemeasurable_id hF]
  rfl

/-- Integral formula for `fisherInfoIndex` of a locally absolutely continuous density. -/
theorem fisherInfoIndex_eq_variance_mul_integral {p : ℝ → ℝ}
    (hp_ac : InformationTheory.IsLocallyAC p) (hp_nn : ∀ x, 0 ≤ p x)
    (hp_mass : ∫ x, p x = 1)
    (hJ : Integrable (fun x ↦ (deriv p x) ^ 2 / p x) volume) :
    let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
    fisherInfoIndex μ = ProbabilityTheory.variance id μ * ∫ x, (deriv p x) ^ 2 / p x := by
  intro μ
  rw [fisherInfoIndex_eq,
    InformationTheory.locationFisherInfo_withDensity_of_isLocallyAC hp_ac hp_nn hp_mass hJ,
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (hp_nn x))]

/-- Cramér–Rao lower bound `1 ≤ J(μ)` for measures with finite Fisher information and second
moment. -/
theorem one_le_fisherInfoIndex {μ : Measure ℝ}
    (hfin : InformationTheory.locationFisherInfo μ ≠ ∞) (h2 : MemLp id 2 μ) :
    1 ≤ fisherInfoIndex μ := by
  obtain ⟨ρ, hρ⟩ := InformationTheory.locationFisherInfo_ne_top_iff.mp hfin
  rw [fisherInfoIndex_eq, mul_comm]
  exact hρ.one_le_locationFisherInfo_mul_variance h2

/-- Nonnegativity of `standardizedFisherInfo` for measures with finite Fisher information and
second moment. -/
theorem standardizedFisherInfo_nonneg {μ : Measure ℝ}
    (hfin : InformationTheory.locationFisherInfo μ ≠ ∞) (h2 : MemLp id 2 μ) :
    0 ≤ standardizedFisherInfo μ :=
  sub_nonneg.mpr (one_le_fisherInfoIndex hfin h2)

/-- Strict positivity of `fisherInfoIndex` for measures with finite Fisher information and second
moment. -/
theorem fisherInfoIndex_pos {μ : Measure ℝ}
    (hfin : InformationTheory.locationFisherInfo μ ≠ ∞) (h2 : MemLp id 2 μ) :
    0 < fisherInfoIndex μ :=
  lt_of_lt_of_le zero_lt_one (one_le_fisherInfoIndex hfin h2)

end NormalizationAndDistances

/-! ### 2. Uniform Bounds on `ProbabilityTheory.normalSteinSol` -/

section NormalSteinSolBounds

private lemma integrable_exp_neg_half_sq :
    Integrable (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) volume := by
  have hint : Integrable (fun u : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 u • (1 : ℝ)) volume :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero).mp (integrable_const (1 : ℝ))
  have hc : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine (hint.const_mul √(2 * Real.pi)).congr (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_one, TauCeti.Probability.gaussianPDFReal_zero_one]
  field_simp [hc]

private lemma integrable_centered_mul_exp {h : ℝ → ℝ} (hm : Measurable h)
    (hb : ∀ u, |h u| ≤ 1) :
    Integrable (fun u ↦ (h u - ∫ z, h z ∂gaussianReal 0 1) * Real.exp (-(u ^ 2 / 2))) volume := by
  have hh_int : Integrable h (gaussianReal 0 1) :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hb u)
  have hmean : |∫ z, h z ∂gaussianReal 0 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
      (f := h) (C := 1) (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hb z)
  refine (integrable_exp_neg_half_sq.const_mul 2).mono'
    ((hm.sub measurable_const).mul (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hsub : |h u - ∫ z, h z ∂gaussianReal 0 1| ≤ 2 := by
    linarith [abs_sub (h u) (∫ z, h z ∂gaussianReal 0 1), hb u]
  exact mul_le_mul_of_nonneg_right hsub (Real.exp_pos _).le

private lemma abs_setIntegral_centered_mul_exp_le {h : ℝ → ℝ} (hm : Measurable h)
    (hb : ∀ u, |h u| ≤ 1) {s : Set ℝ} (hs : MeasurableSet s) :
    |∫ u in s, (h u - ∫ z, h z ∂gaussianReal 0 1) * Real.exp (-(u ^ 2 / 2))| ≤
      2 * ∫ u in s, Real.exp (-(u ^ 2 / 2)) := by
  have hmean : |∫ z, h z ∂gaussianReal 0 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
      (f := h) (C := 1) (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hb z)
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine setIntegral_mono_on (integrable_centered_mul_exp hm hb).norm.integrableOn
    (integrable_exp_neg_half_sq.const_mul 2).integrableOn hs fun u _ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hsub : |h u - ∫ z, h z ∂gaussianReal 0 1| ≤ 2 := by
    linarith [abs_sub (h u) (∫ z, h z ∂gaussianReal 0 1), hb u]
  exact mul_le_mul_of_nonneg_right hsub (Real.exp_pos _).le

/-- Uniform supremum bound `|normalSteinSol h x| ≤ √(2 * π)` for any measurable `h : ℝ → ℝ` with
`|h| ≤ 1`. -/
theorem abs_normalSteinSol_le_sqrt_two_mul_pi {h : ℝ → ℝ} (hm : Measurable h)
    (hb : ∀ u, |h u| ≤ 1) (x : ℝ) :
    |ProbabilityTheory.normalSteinSol h x| ≤ √(2 * Real.pi) := by
  have hsqrt_eq : 2 * √(Real.pi / 2) = √(2 * Real.pi) := by
    nth_rw 1 [(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm]
    rw [← Real.sqrt_mul (by positivity), show (2 : ℝ) ^ 2 * (Real.pi / 2) = 2 * Real.pi by ring]
  rw [← hsqrt_eq]
  rcases le_or_gt x 0 with hx | hx
  · rw [ProbabilityTheory.normalSteinSol_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
    have htail := abs_setIntegral_centered_mul_exp_le hm hb measurableSet_Iic (s := Set.Iic x)
    have hmills := ProbabilityTheory.exp_mul_setIntegral_Iic_exp_neg_half_sq_le_sqrt_pi_div_two hx
    calc Real.exp (x ^ 2 / 2) *
          |∫ u in Set.Iic x, (h u - ∫ z, h z ∂gaussianReal 0 1) * Real.exp (-(u ^ 2 / 2))|
        ≤ Real.exp (x ^ 2 / 2) * (2 * ∫ u in Set.Iic x, Real.exp (-(u ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le
      _ = 2 * (Real.exp (x ^ 2 / 2) * ∫ u in Set.Iic x, Real.exp (-(u ^ 2 / 2))) := by ring
      _ ≤ 2 * √(Real.pi / 2) := mul_le_mul_of_nonneg_left hmills (by positivity)
  · have hh_int : Integrable h (gaussianReal 0 1) :=
      Integrable.of_bound hm.aestronglyMeasurable 1
        (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hb u)
    rw [ProbabilityTheory.normalSteinSol_eq_neg_exp_mul_setIntegral_Ioi hh_int,
      abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have htail := abs_setIntegral_centered_mul_exp_le hm hb measurableSet_Ioi (s := Set.Ioi x)
    have hmills :=
      ProbabilityTheory.exp_mul_setIntegral_Ioi_exp_neg_half_sq_le_sqrt_pi_div_two hx.le
    calc Real.exp (x ^ 2 / 2) *
          |∫ u in Set.Ioi x, (h u - ∫ z, h z ∂gaussianReal 0 1) * Real.exp (-(u ^ 2 / 2))|
        ≤ Real.exp (x ^ 2 / 2) * (2 * ∫ u in Set.Ioi x, Real.exp (-(u ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le
      _ = 2 * (Real.exp (x ^ 2 / 2) * ∫ u in Set.Ioi x, Real.exp (-(u ^ 2 / 2))) := by ring
      _ ≤ 2 * √(Real.pi / 2) := mul_le_mul_of_nonneg_left hmills (by positivity)

private lemma abs_mul_normalSteinSol_le_two {h : ℝ → ℝ} (hm : Measurable h)
    (hb : ∀ u, |h u| ≤ 1) (x : ℝ) :
    |x * ProbabilityTheory.normalSteinSol h x| ≤ 2 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [abs_mul, abs_of_nonpos hx, ProbabilityTheory.normalSteinSol_apply,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    have htail := abs_setIntegral_centered_mul_exp_le hm hb measurableSet_Iic (s := Set.Iic x)
    have hmills := ProbabilityTheory.neg_mul_exp_setIntegral_Iic_exp_neg_half_sq_le_one x
    calc (-x) * (Real.exp (x ^ 2 / 2) *
          |∫ u in Set.Iic x, (h u - ∫ z, h z ∂gaussianReal 0 1) * Real.exp (-(u ^ 2 / 2))|)
        ≤ (-x) * (Real.exp (x ^ 2 / 2) * (2 * ∫ u in Set.Iic x, Real.exp (-(u ^ 2 / 2)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le) (neg_nonneg.mpr hx)
      _ = 2 * ((-x) * Real.exp (x ^ 2 / 2) * ∫ u in Set.Iic x, Real.exp (-(u ^ 2 / 2))) := by ring
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hmills (by positivity)
      _ = 2 := mul_one 2
  · have hh_int : Integrable h (gaussianReal 0 1) :=
      Integrable.of_bound hm.aestronglyMeasurable 1
        (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hb u)
    rw [abs_mul, abs_of_pos hx,
      ProbabilityTheory.normalSteinSol_eq_neg_exp_mul_setIntegral_Ioi hh_int,
      abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have htail := abs_setIntegral_centered_mul_exp_le hm hb measurableSet_Ioi (s := Set.Ioi x)
    have hmills := ProbabilityTheory.mul_exp_setIntegral_Ioi_exp_neg_half_sq_le_one x
    calc x * (Real.exp (x ^ 2 / 2) *
          |∫ u in Set.Ioi x, (h u - ∫ z, h z ∂gaussianReal 0 1) * Real.exp (-(u ^ 2 / 2))|)
        ≤ x * (Real.exp (x ^ 2 / 2) * (2 * ∫ u in Set.Ioi x, Real.exp (-(u ^ 2 / 2)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le) hx.le
      _ = 2 * (x * Real.exp (x ^ 2 / 2) * ∫ u in Set.Ioi x, Real.exp (-(u ^ 2 / 2))) := by ring
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hmills (by positivity)
      _ = 2 := mul_one 2

/-- Uniform derivative bound `|deriv (normalSteinSol h) x| ≤ 4` for any measurable `h : ℝ → ℝ`
with `|h| ≤ 1`. -/
theorem abs_deriv_normalSteinSol_le_four {h : ℝ → ℝ} (hm : Measurable h)
    (hb : ∀ u, |h u| ≤ 1) (x : ℝ) :
    |deriv (ProbabilityTheory.normalSteinSol h) x| ≤ 4 := by
  let f := ProbabilityTheory.normalSteinSol h
  have hline_eq : lineDeriv ℝ f x 1 = deriv f x := by
    change deriv (fun t : ℝ ↦ f (x + t • (1 : ℝ))) 0 = deriv f x
    simp_rw [smul_eq_mul, mul_one]
    rw [deriv_comp_const_add f x 0, add_zero]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let g : ℝ → ℝ := fun u ↦
    (h u - ∫ z, h z ∂gaussianReal 0 1) * Real.exp (-(u ^ 2 / 2))
  have hg_int : Integrable g volume := integrable_centered_mul_exp hm hb
  let F : ℝ → ℝ := fun y ↦ ∫ u in Set.Iic y, g u
  have hF_eq (y : ℝ) : f y = Real.exp (y ^ 2 / 2) * F y :=
    ProbabilityTheory.normalSteinSol_apply h y
  have hexp_pos_hd :
      HasDerivAt (fun y : ℝ ↦ Real.exp (y ^ 2 / 2)) (x * Real.exp (x ^ 2 / 2)) x := by
    convert (((hasDerivAt_pow 2 x).div_const 2).exp) using 1
    ring
  let G : ℝ → ℝ := fun y ↦ ∫ u in (0 : ℝ)..y, Real.exp (-(u ^ 2 / 2))
  have hcont_exp : Continuous (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) := by fun_prop
  have hG_hd : HasDerivAt G (Real.exp (-(x ^ 2 / 2))) x :=
    intervalIntegral.integral_hasDerivAt_right
      integrable_exp_neg_half_sq.intervalIntegrable
      (hcont_exp.stronglyMeasurableAtFilter volume (𝓝 x)) hcont_exp.continuousAt
  have hF_diff_le (y : ℝ) : |F y - F x| ≤ 2 * |G y - G x| := by
    rcases le_total x y with hxy | hyx
    · have hsdiff : F y - F x = ∫ u in Set.Ioc x y, g u := by
        have h1 := setIntegral_sdiff measurableSet_Iic hg_int.integrableOn
          (Set.Iic_subset_Iic.mpr hxy)
        rw [show Set.Iic y \ Set.Iic x = Set.Ioc x y by
          ext u; simp only [Set.mem_sdiff, Set.mem_Iic, not_le, Set.mem_Ioc]; tauto] at h1
        linarith
      have hG_sub : G y - G x = ∫ u in Set.Ioc x y, Real.exp (-(u ^ 2 / 2)) := by
        rw [← intervalIntegral.integral_of_le hxy,
          intervalIntegral.integral_interval_sub_left
            integrable_exp_neg_half_sq.intervalIntegrable
            integrable_exp_neg_half_sq.intervalIntegrable]
      have hG_nn : 0 ≤ G y - G x := by
        rw [hG_sub]
        exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ (Real.exp_pos _).le
      rw [hsdiff, abs_of_nonneg hG_nn, hG_sub]
      exact abs_setIntegral_centered_mul_exp_le hm hb measurableSet_Ioc
    · have hsdiff : F x - F y = ∫ u in Set.Ioc y x, g u := by
        have h1 := setIntegral_sdiff measurableSet_Iic hg_int.integrableOn
          (Set.Iic_subset_Iic.mpr hyx)
        rw [show Set.Iic x \ Set.Iic y = Set.Ioc y x by
          ext u; simp only [Set.mem_sdiff, Set.mem_Iic, not_le, Set.mem_Ioc]; tauto] at h1
        linarith
      have hG_sub : G x - G y = ∫ u in Set.Ioc y x, Real.exp (-(u ^ 2 / 2)) := by
        rw [← intervalIntegral.integral_of_le hyx,
          intervalIntegral.integral_interval_sub_left
            integrable_exp_neg_half_sq.intervalIntegrable
            integrable_exp_neg_half_sq.intervalIntegrable]
      have hG_nn : 0 ≤ G x - G y := by
        rw [hG_sub]
        exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ (Real.exp_pos _).le
      rw [abs_sub_comm (F y) (F x), abs_sub_comm (G y) (G x), hsdiff, abs_of_nonneg hG_nn, hG_sub]
      exact abs_setIntegral_centered_mul_exp_le hm hb measurableSet_Ioc
  have hc1_pos : 0 < (ε / 2) / (|F x| + 1) := by positivity
  have hexp_ev : ∀ᶠ y in 𝓝 x,
      |Real.exp (y ^ 2 / 2) - Real.exp (x ^ 2 / 2) - (y - x) * (x * Real.exp (x ^ 2 / 2))| ≤
        ((ε / 2) / (|F x| + 1)) * |y - x| := by
    simpa [Real.norm_eq_abs, smul_eq_mul] using hexp_pos_hd.isLittleO.bound hc1_pos
  let η : ℝ := min 1 (ε / 12)
  have hη_pos : 0 < η := lt_min one_pos (by linarith)
  have hη_le_one : η ≤ 1 := min_le_left _ _
  have hη_le_div : η ≤ ε / 12 := min_le_right _ _
  have hexp_cont : ContinuousAt (fun y : ℝ ↦ Real.exp (y ^ 2 / 2)) x := by fun_prop
  have hexp_ub : ∀ᶠ y in 𝓝 x, Real.exp (y ^ 2 / 2) < (1 + η) * Real.exp (x ^ 2 / 2) :=
    hexp_cont.tendsto.eventually
      (gt_mem_nhds (by nlinarith [Real.exp_pos (x ^ 2 / 2)]))
  have hc2_pos : 0 < η * Real.exp (-(x ^ 2 / 2)) := by positivity
  have hG_ev : ∀ᶠ y in 𝓝 x,
      |G y - G x - (y - x) * Real.exp (-(x ^ 2 / 2))| ≤
        (η * Real.exp (-(x ^ 2 / 2))) * |y - x| := by
    simpa [Real.norm_eq_abs, smul_eq_mul] using hG_hd.isLittleO.bound hc2_pos
  have hlip : ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ (4 + ε) * ‖y - x‖ := by
    filter_upwards [hexp_ev, hexp_ub, hG_ev] with y hy_exp hy_ub hy_G
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hF_eq y, hF_eq x]
    have hsplit : Real.exp (y ^ 2 / 2) * F y - Real.exp (x ^ 2 / 2) * F x =
        (Real.exp (y ^ 2 / 2) - Real.exp (x ^ 2 / 2)) * F x +
          Real.exp (y ^ 2 / 2) * (F y - F x) := by ring
    have hterm1 : |(Real.exp (y ^ 2 / 2) - Real.exp (x ^ 2 / 2)) * F x| ≤
        (2 + ε / 2) * |y - x| := by
      have hdecomp : (Real.exp (y ^ 2 / 2) - Real.exp (x ^ 2 / 2)) * F x =
          (Real.exp (y ^ 2 / 2) - Real.exp (x ^ 2 / 2) -
            (y - x) * (x * Real.exp (x ^ 2 / 2))) * F x +
            (y - x) * (x * f x) := by
        rw [hF_eq x]
        ring
      have h1a : |(Real.exp (y ^ 2 / 2) - Real.exp (x ^ 2 / 2) -
            (y - x) * (x * Real.exp (x ^ 2 / 2))) * F x| ≤ (ε / 2) * |y - x| := by
        rw [abs_mul]
        calc |Real.exp (y ^ 2 / 2) - Real.exp (x ^ 2 / 2) -
                (y - x) * (x * Real.exp (x ^ 2 / 2))| * |F x|
            ≤ (((ε / 2) / (|F x| + 1)) * |y - x|) * |F x| :=
              mul_le_mul_of_nonneg_right hy_exp (abs_nonneg _)
          _ = (ε / 2) * (|F x| / (|F x| + 1)) * |y - x| := by ring
          _ ≤ (ε / 2) * 1 * |y - x| := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
                (abs_nonneg _)
              exact (div_le_one (by positivity)).mpr (by linarith)
          _ = (ε / 2) * |y - x| := by ring
      have h1b : |(y - x) * (x * f x)| ≤ 2 * |y - x| := by
        rw [abs_mul, mul_comm |y - x| _]
        exact mul_le_mul_of_nonneg_right (abs_mul_normalSteinSol_le_two hm hb x) (abs_nonneg _)
      rw [hdecomp]
      calc |((Real.exp (y ^ 2 / 2) - Real.exp (x ^ 2 / 2) -
              (y - x) * (x * Real.exp (x ^ 2 / 2))) * F x) + (y - x) * (x * f x)|
          ≤ |((Real.exp (y ^ 2 / 2) - Real.exp (x ^ 2 / 2) -
              (y - x) * (x * Real.exp (x ^ 2 / 2))) * F x)| + |(y - x) * (x * f x)| :=
            abs_add_le _ _
        _ ≤ (ε / 2) * |y - x| + 2 * |y - x| := add_le_add h1a h1b
        _ = (2 + ε / 2) * |y - x| := by ring
    have hG_bd : |G y - G x| ≤ (1 + η) * Real.exp (-(x ^ 2 / 2)) * |y - x| := by
      have hdecomp : G y - G x =
          (G y - G x - (y - x) * Real.exp (-(x ^ 2 / 2))) + (y - x) * Real.exp (-(x ^ 2 / 2)) := by
        ring
      rw [hdecomp]
      calc |(G y - G x - (y - x) * Real.exp (-(x ^ 2 / 2))) + (y - x) * Real.exp (-(x ^ 2 / 2))|
          ≤ |G y - G x - (y - x) * Real.exp (-(x ^ 2 / 2))| +
              |(y - x) * Real.exp (-(x ^ 2 / 2))| := abs_add_le _ _
        _ ≤ (η * Real.exp (-(x ^ 2 / 2))) * |y - x| +
              |y - x| * Real.exp (-(x ^ 2 / 2)) := by
            gcongr
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ = (1 + η) * Real.exp (-(x ^ 2 / 2)) * |y - x| := by ring
    have hterm2 : |Real.exp (y ^ 2 / 2) * (F y - F x)| ≤ (2 + ε / 2) * |y - x| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hη_sq : 2 * (1 + η) ^ 2 ≤ 2 + ε / 2 := by
        have h1 : η ^ 2 ≤ η := by nlinarith
        nlinarith
      calc Real.exp (y ^ 2 / 2) * |F y - F x|
          ≤ Real.exp (y ^ 2 / 2) * (2 * |G y - G x|) :=
            mul_le_mul_of_nonneg_left (hF_diff_le y) (Real.exp_pos _).le
        _ ≤ ((1 + η) * Real.exp (x ^ 2 / 2)) *
              (2 * ((1 + η) * Real.exp (-(x ^ 2 / 2)) * |y - x|)) := by
            gcongr
        _ = 2 * (1 + η) ^ 2 * (Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2))) * |y - x| := by
            ring
        _ = 2 * (1 + η) ^ 2 * |y - x| := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ (2 + ε / 2) * |y - x| := by gcongr
    rw [hsplit]
    calc |(Real.exp (y ^ 2 / 2) - Real.exp (x ^ 2 / 2)) * F x +
            Real.exp (y ^ 2 / 2) * (F y - F x)|
        ≤ |(Real.exp (y ^ 2 / 2) - Real.exp (x ^ 2 / 2)) * F x| +
            |Real.exp (y ^ 2 / 2) * (F y - F x)| := abs_add_le _ _
      _ ≤ (2 + ε / 2) * |y - x| + (2 + ε / 2) * |y - x| := add_le_add hterm1 hterm2
      _ = (4 + ε) * |y - x| := by ring
  simpa [hline_eq, Real.norm_eq_abs] using
    norm_lineDeriv_le_of_lip' ℝ (v := (1 : ℝ)) (by linarith : (0 : ℝ) ≤ 4 + ε) hlip

/-- Combined uniform bounds `|normalSteinSol h x| ≤ √(2 * π)` and
`|deriv (normalSteinSol h) x| ≤ 4` for measurable `h : ℝ → ℝ` with `|h| ≤ 1`. -/
theorem normalSteinSol_uniform_bounds {h : ℝ → ℝ} (hm : Measurable h)
    (hb : ∀ u, |h u| ≤ 1) (x : ℝ) :
    |ProbabilityTheory.normalSteinSol h x| ≤ √(2 * Real.pi) ∧
      |deriv (ProbabilityTheory.normalSteinSol h) x| ≤ 4 :=
  ⟨abs_normalSteinSol_le_sqrt_two_mul_pi hm hb x, abs_deriv_normalSteinSol_le_four hm hb x⟩

end NormalSteinSolBounds

/-! ### 3. Stein Kernel Wrapper -/

section SteinKernelWrapper

/-- Stein kernel `τ_p(x) = (∫_{x}^{∞} (y - E[p]) p(y) dy) / p(x)` of a density `p`. -/
noncomputable def steinKernelOfDensity (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  ProbabilityTheory.steinKernel p x

/-- Unfolding equation for `steinKernelOfDensity`. -/
@[simp]
lemma steinKernelOfDensity_eq (p : ℝ → ℝ) (x : ℝ) :
    steinKernelOfDensity p x = (∫ y in Set.Ioi x, (y - ∫ u, u * p u) * p y) / p x := by
  rfl

/-- Nonnegativity of `steinKernelOfDensity p x` for a probability density `p ≥ 0` with finite
first moment. -/
theorem steinKernelOfDensity_nonneg {p : ℝ → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (hxp : Integrable (fun y ↦ y * p y) volume) (x : ℝ) :
    0 ≤ steinKernelOfDensity p x :=
  ProbabilityTheory.steinKernel_nonneg hp_nn hp hp1 hxp x

private lemma integrable_id_mul_of_sq_mul {p : ℝ → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp : Integrable p volume) (h_sq : Integrable (fun y ↦ y ^ 2 * p y) volume) :
    Integrable (fun y ↦ |y| * p y) volume ∧ Integrable (fun y ↦ y * p y) volume := by
  have h_yp : Integrable (fun y ↦ |y| * p y) volume := by
    refine (hp.add h_sq).mono' (continuous_abs.aestronglyMeasurable.mul hp.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hp_nn y)), Pi.add_apply]
    have h1 : |y| ≤ 1 + y ^ 2 := by
      rcases le_or_gt |y| 1 with hy | hy <;> nlinarith [sq_abs y, abs_nonneg y]
    nlinarith [mul_le_mul_of_nonneg_right h1 (hp_nn y)]
  have hxp : Integrable (fun y ↦ y * p y) volume :=
    h_yp.mono' (continuous_id.aestronglyMeasurable.mul hp.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by simp [abs_of_nonneg (hp_nn y)])
  exact ⟨h_yp, hxp⟩

/-- Integrability of `x ↦ steinKernelOfDensity p x * p x` on `ℝ` for a density `p ≥ 0` with
order-connected positivity set and finite second moment. -/
theorem integrable_steinKernelOfDensity_mul {p : ℝ → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (h_sq : Integrable (fun y ↦ y ^ 2 * p y) volume)
    (hconn : Set.OrdConnected {x : ℝ | 0 < p x}) :
    Integrable (fun x ↦ steinKernelOfDensity p x * p x) volume := by
  obtain ⟨h_yp, hxp⟩ := integrable_id_mul_of_sq_mul hp_nn hp h_sq
  have h_yyp : Integrable (fun y ↦ |y| * |id y| * p y) volume :=
    h_sq.congr (ae_of_all _ fun y ↦ by
      dsimp only; rw [id_eq, ← abs_mul, ← sq, abs_of_nonneg (sq_nonneg y)])
  have hint_T := ProbabilityTheory.integrable_steinTailIntegral hp_nn hp hp1 hxp h_yp h_yyp
  have hp_ae : ∀ᵐ x, p x = 0 → ProbabilityTheory.steinTailIntegral p id x = 0 :=
    ae_of_all _ fun x hx ↦
      ProbabilityTheory.steinTailIntegral_id_eq_zero_of_ordConnected hp_nn hp hp1 hxp hconn hx
  exact hint_T.congr ((ProbabilityTheory.ae_steinKernel_mul_eq_steinTailIntegral hp_ae).mono
    fun x hx ↦ hx.symm)

/-- Variance identity `∫ τ_p(x) p(x) dx = ∫ (x - μ)² p(x) dx` for a density `p ≥ 0` with
order-connected positivity set and finite second moment. -/
theorem integral_steinKernelOfDensity_mul_eq_variance {p : ℝ → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (h_sq : Integrable (fun y ↦ y ^ 2 * p y) volume)
    (hconn : Set.OrdConnected {x : ℝ | 0 < p x}) :
    ∫ x, steinKernelOfDensity p x * p x = ∫ x, (x - ∫ u, u * p u) ^ 2 * p x := by
  obtain ⟨_, hxp⟩ := integrable_id_mul_of_sq_mul hp_nn hp h_sq
  have hp_ae : ∀ᵐ x, p x = 0 → ProbabilityTheory.steinTailIntegral p id x = 0 :=
    ae_of_all _ fun x hx ↦
      ProbabilityTheory.steinTailIntegral_id_eq_zero_of_ordConnected hp_nn hp hp1 hxp hconn hx
  exact ProbabilityTheory.integral_steinKernel_mul_eq_variance hp_nn hp hp1 h_sq hp_ae

/-- Stein kernel integration by parts on order-connected support for differentiable test
functions with bounded derivative. -/
theorem integral_deriv_mul_steinKernelOfDensity_mul_eq_of_ordConnected {p φ : ℝ → ℝ}
    (hp_nn : ∀ x, 0 ≤ p x) (hp : Integrable p volume) (hp1 : ∫ u, p u = 1)
    (h_sq : Integrable (fun y ↦ y ^ 2 * p y) volume)
    (hconn : Set.OrdConnected {x : ℝ | 0 < p x})
    (hφ : Differentiable ℝ φ) {B : ℝ} (hB : ∀ x, |deriv φ x| ≤ B) :
    ∫ x, deriv φ x * steinKernelOfDensity p x * p x =
      ∫ x, φ x * (x - ∫ u, u * p u) * p x :=
  ProbabilityTheory.integral_deriv_mul_steinKernel_mul_eq_of_ordConnected_of_bdd_deriv
    hp_nn hp hp1 h_sq hconn hφ hB

end SteinKernelWrapper

/-! ### 4. Leave-One-Out Density and Score Representation -/

section LeaveOneOutScore

/-- Pointwise logarithmic derivative `p'(x) / p(x)` of a density `p : ℝ → ℝ`. -/
noncomputable def rawDensityScore (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv p x / p x

/-- Unfolding equation for `rawDensityScore`. -/
@[simp]
lemma rawDensityScore_eq (p : ℝ → ℝ) (x : ℝ) :
    rawDensityScore p x = deriv p x / p x := by rfl

/-- Leave-one-out score weight `(∑_{i < n, i ≠ k} E[X_i²] (p_i'(X_i) / p_i(X_i))) / b_{k,n}`. -/
noncomputable def leaveOneOutScoreWeight {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (p : ℕ → ℝ → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n with i ≠ k,
    (∫ ω', X i ω' ^ 2 ∂P) * rawDensityScore (p i) (X i ω)) / leaveOneOutStd P X n k

/-- Unfolding equation for `leaveOneOutScoreWeight`. -/
@[simp]
lemma leaveOneOutScoreWeight_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (p : ℕ → ℝ → ℝ) (n k : ℕ) (ω : Ω) :
    leaveOneOutScoreWeight P X p n k ω =
      (∑ i ∈ Finset.range n with i ≠ k,
        (∫ ω', X i ω' ^ 2 ∂P) * rawDensityScore (p i) (X i ω)) / leaveOneOutStd P X n k := by
  rfl

/-- Leave-one-out Stein integration-by-parts weight `-leaveOneOutScoreWeight P X p n k`. -/
noncomputable def leaveOneOutSteinWeight {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (p : ℕ → ℝ → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n with i ≠ k,
    (∫ ω', X i ω' ^ 2 ∂P) * (-rawDensityScore (p i) (X i ω))) / leaveOneOutStd P X n k

/-- Unfolding equation for `leaveOneOutSteinWeight`. -/
@[simp]
lemma leaveOneOutSteinWeight_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (p : ℕ → ℝ → ℝ) (n k : ℕ) (ω : Ω) :
    leaveOneOutSteinWeight P X p n k ω =
      (∑ i ∈ Finset.range n with i ≠ k,
        (∫ ω', X i ω' ^ 2 ∂P) * (-rawDensityScore (p i) (X i ω))) / leaveOneOutStd P X n k := by
  rfl

private lemma memLp_neg_rawDensityScore {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {p : ℝ → ℝ} (hX : AEMeasurable X P)
    (hmap : P.map X = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hp_ac : InformationTheory.IsLocallyAC p) (hp_nn : ∀ x, 0 ≤ p x)
    (hJ : Integrable (fun x ↦ (deriv p x) ^ 2 / p x) volume) :
    MemLp (fun ω ↦ -rawDensityScore p (X ω)) 2 P := by
  have hmem : MemLp (fun x ↦ -rawDensityScore p x) 2 (P.map X) := by
    rw [hmap]
    simpa [rawDensityScore_eq, neg_div] using
      InformationTheory.memLp_locallyACDensityScore hp_ac hp_nn hJ
  have hm : AEStronglyMeasurable (fun x ↦ -rawDensityScore p x) (P.map X) :=
    ((measurable_deriv p).div hp_ac.measurable).neg.aestronglyMeasurable
  exact (memLp_map_measure_iff hm hX).mp hmem

private lemma integral_neg_rawDensityScore_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p : ℝ → ℝ} (hX : AEMeasurable X P)
    (hmap : P.map X = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hp_ac : InformationTheory.IsLocallyAC p) (hp_nn : ∀ x, 0 ≤ p x)
    (hp_mass : ∫ x, p x = 1) (hJ : Integrable (fun x ↦ (deriv p x) ^ 2 / p x) volume) :
    ∫ ω, -rawDensityScore p (X ω) ∂P = 0 := by
  have hm : AEStronglyMeasurable (fun x ↦ -rawDensityScore p x) (P.map X) :=
    ((measurable_deriv p).div hp_ac.measurable).neg.aestronglyMeasurable
  rw [← integral_map hX hm, hmap]
  have hscore := InformationTheory.hasLocationScore_withDensity_of_isLocallyAC
    hp_ac hp_nn hp_mass hJ
  have hae := InformationTheory.locallyACDensityScore_ae_eq p hp_ac hp_nn hJ
  rw [← hscore.integral_eq_zero]
  refine integral_congr_ae (hae.symm.mono fun x hx ↦ ?_)
  simpa [rawDensityScore_eq, neg_div] using hx

private lemma integral_sq_neg_rawDensityScore_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p : ℝ → ℝ} (hX : AEMeasurable X P)
    (hmap : P.map X = volume.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hp_ac : InformationTheory.IsLocallyAC p) (hp_nn : ∀ x, 0 ≤ p x)
    (hp_mass : ∫ x, p x = 1) (hJ : Integrable (fun x ↦ (deriv p x) ^ 2 / p x) volume) :
    ∫ ω, (-rawDensityScore p (X ω)) ^ 2 ∂P =
      (InformationTheory.locationFisherInfo (P.map X)).toReal := by
  have hm : AEStronglyMeasurable (fun x ↦ (-rawDensityScore p x) ^ 2) (P.map X) :=
    (((measurable_deriv p).div hp_ac.measurable).neg.pow_const 2).aestronglyMeasurable
  rw [← integral_map hX hm, hmap,
    integral_withDensity_eq_integral_toReal_smul hp_ac.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    InformationTheory.locationFisherInfo_withDensity_of_isLocallyAC hp_ac hp_nn hp_mass hJ,
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (hp_nn x))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nn x), rawDensityScore_eq, neg_sq]
  rcases eq_or_ne (p x) 0 with hx0 | hxne
  · simp [hx0]
  · field_simp [hxne]

/-- Square-integrability of `leaveOneOutSteinWeight P X p n k`. -/
theorem memLp_leaveOneOutSteinWeight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {p : ℕ → ℝ → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P)
    (hmap : ∀ i, P.map (X i) = volume.withDensity fun x ↦ ENNReal.ofReal (p i x))
    (hp_ac : ∀ i, InformationTheory.IsLocallyAC (p i))
    (hp_nn : ∀ i x, 0 ≤ p i x)
    (hJ_int : ∀ i, Integrable (fun x ↦ (deriv (p i) x) ^ 2 / p i x) volume)
    (n k : ℕ) :
    MemLp (leaveOneOutSteinWeight P X p n k) 2 P :=
  memLp_div_const_aux
    (memLp_finset_sum_aux ((Finset.range n).filter (· ≠ k)) fun i _ ↦
      (memLp_neg_rawDensityScore (hX i) (hmap i) (hp_ac i) (hp_nn i) (hJ_int i)).const_mul _) _

/-- `L²(P)` upper bound on `leaveOneOutSteinWeight` by the maximal Fisher information index. -/
theorem integral_sq_leaveOneOutSteinWeight_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {p : ℕ → ℝ → ℝ}
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hpos : ∀ i, 0 < ∫ ω, X i ω ^ 2 ∂P)
    (hmap : ∀ i, P.map (X i) = volume.withDensity fun x ↦ ENNReal.ofReal (p i x))
    (hp_ac : ∀ i, InformationTheory.IsLocallyAC (p i))
    (hp_nn : ∀ i x, 0 ≤ p i x) (hp_mass : ∀ i, ∫ x, p i x = 1)
    (hJ_int : ∀ i, Integrable (fun x ↦ (deriv (p i) x) ^ 2 / p i x) volume)
    {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    ∫ ω, leaveOneOutSteinWeight P X p n k ω ^ 2 ∂P ≤
      (Finset.range n).fold max 0 (fun i ↦ fisherInfoIndex (P.map (X i))) := by
  let s : Finset ℕ := (Finset.range n).filter (· ≠ k)
  let b : ℝ := leaveOneOutStd P X n k
  have hb_pos : 0 < b := leaveOneOutStd_pos P X hn hk (fun i _ ↦ hpos i)
  let σ2 : ℕ → ℝ := fun i ↦ ∫ ω', X i ω' ^ 2 ∂P
  let g : ℕ → Ω → ℝ := fun i ω ↦ -rawDensityScore (p i) (X i ω)
  have hg_mem (i : ℕ) : MemLp (g i) 2 P :=
    memLp_neg_rawDensityScore (hmem i).aestronglyMeasurable.aemeasurable
      (hmap i) (hp_ac i) (hp_nn i) (hJ_int i)
  have hg_int_mul (i j : ℕ) : Integrable (fun ω ↦ (σ2 i * σ2 j) * (g i ω * g j ω)) P :=
    ((hg_mem i).integrable_mul (hg_mem j)).const_mul (σ2 i * σ2 j)
  have hexpand (ω : Ω) : leaveOneOutSteinWeight P X p n k ω ^ 2 =
      b⁻¹ ^ 2 * ∑ i ∈ s, ∑ j ∈ s, (σ2 i * σ2 j) * (g i ω * g j ω) := by
    rw [leaveOneOutSteinWeight_eq, div_eq_inv_mul, mul_pow,
      sq (∑ i ∈ s, σ2 i * g i ω), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hint_inner (i : ℕ) :
      Integrable (fun ω ↦ ∑ j ∈ s, (σ2 i * σ2 j) * (g i ω * g j ω)) P :=
    integrable_finset_sum_aux s fun j _ ↦ hg_int_mul i j
  rw [integral_congr_ae (ae_of_all _ hexpand), integral_const_mul,
    integral_finset_sum_aux s fun i _ ↦ hint_inner i]
  have hterm (i j : ℕ) : ∫ ω, (σ2 i * σ2 j) * (g i ω * g j ω) ∂P =
      if i = j then σ2 i ^ 2 * (InformationTheory.locationFisherInfo (P.map (X i))).toReal
      else 0 := by
    rw [integral_const_mul]
    split_ifs with hij
    · subst hij
      have hsq : (fun ω ↦ g i ω * g i ω) = fun ω ↦ (-rawDensityScore (p i) (X i ω)) ^ 2 :=
        funext fun ω ↦ (sq _).symm
      rw [hsq, integral_sq_neg_rawDensityScore_eq (hmem i).aestronglyMeasurable.aemeasurable
        (hmap i) (hp_ac i) (hp_nn i) (hp_mass i) (hJ_int i), sq]
    · have hind_ij : IndepFun (g i) (g j) P :=
        (hindep.indepFun hij).comp
          ((measurable_deriv (p i)).div (hp_ac i).measurable).neg
          ((measurable_deriv (p j)).div (hp_ac j).measurable).neg
      have hmul_int : ∫ ω, g i ω * g j ω ∂P = (∫ ω, g i ω ∂P) * (∫ ω, g j ω ∂P) :=
        hind_ij.integral_fun_mul_eq_mul_integral
          (hg_mem i).aestronglyMeasurable (hg_mem j).aestronglyMeasurable
      have hi0 := integral_neg_rawDensityScore_eq_zero (hmem i).aestronglyMeasurable.aemeasurable
        (hmap i) (hp_ac i) (hp_nn i) (hp_mass i) (hJ_int i)
      rw [hmul_int, hi0, zero_mul, mul_zero]
  have hdiag_sum :
      (∑ i ∈ s, ∫ ω, ∑ j ∈ s, (σ2 i * σ2 j) * (g i ω * g j ω) ∂P) =
        ∑ i ∈ s, σ2 i ^ 2 * (InformationTheory.locationFisherInfo (P.map (X i))).toReal := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_finset_sum_aux s fun j _ ↦ hg_int_mul i j]
    simp_rw [hterm, eq_comm (a := i)]
    rw [Finset.sum_ite_eq' s i]
    simp [hi]
  rw [hdiag_sum]
  set M : ℝ := (Finset.range n).fold max 0 (fun i ↦ fisherInfoIndex (P.map (X i)))
  have hbound_sum :
      (∑ i ∈ s, σ2 i ^ 2 * (InformationTheory.locationFisherInfo (P.map (X i))).toReal) ≤
        (∑ i ∈ s, σ2 i) * M := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_range : i ∈ Finset.range n := (Finset.mem_filter.mp hi).1
    have hvar : ProbabilityTheory.variance (X i) P = σ2 i := by
      rw [ProbabilityTheory.variance_eq_sub (hmem i), hmean i]
      simp [σ2]
    have hJ_eq : σ2 i * (InformationTheory.locationFisherInfo (P.map (X i))).toReal =
        fisherInfoIndex (P.map (X i)) := by
      rw [fisherInfoIndex_map (hmem i).aestronglyMeasurable.aemeasurable, hvar]
    have hle_M : fisherInfoIndex (P.map (X i)) ≤ M :=
      (Finset.le_fold_max (b := 0) (f := fun j ↦ fisherInfoIndex (P.map (X j)))
        (s := Finset.range n) (c := fisherInfoIndex (P.map (X i)))).mpr
        (Or.inr ⟨i, hi_range, le_rfl⟩)
    have hσ_nn : 0 ≤ σ2 i := integral_nonneg fun ω ↦ sq_nonneg (X i ω)
    calc σ2 i ^ 2 * (InformationTheory.locationFisherInfo (P.map (X i))).toReal
        = σ2 i * (σ2 i * (InformationTheory.locationFisherInfo (P.map (X i))).toReal) := by ring
      _ = σ2 i * fisherInfoIndex (P.map (X i)) := by rw [hJ_eq]
      _ ≤ σ2 i * M := mul_le_mul_of_nonneg_left hle_M hσ_nn
  have hsum_σ2 : (∑ i ∈ s, σ2 i) = b ^ 2 := (leaveOneOutStd_sq P X hk).symm
  calc b⁻¹ ^ 2 * ∑ i ∈ s, σ2 i ^ 2 * (InformationTheory.locationFisherInfo (P.map (X i))).toReal
      ≤ b⁻¹ ^ 2 * ((∑ i ∈ s, σ2 i) * M) :=
        mul_le_mul_of_nonneg_left hbound_sum (sq_nonneg b⁻¹)
    _ = b⁻¹ ^ 2 * (b ^ 2 * M) := by rw [hsum_σ2]
    _ = M := by field_simp [hb_pos.ne']

/-- Stein integration-by-parts identity for `leaveOneOutSum P X n k` against
`leaveOneOutSteinWeight P X p n k`. -/
theorem integral_deriv_leaveOneOutSum_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {p : ℕ → ℝ → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    (hpos : ∀ i, 0 < ∫ ω, X i ω ^ 2 ∂P)
    (hmap : ∀ i, P.map (X i) = volume.withDensity fun x ↦ ENNReal.ofReal (p i x))
    (hp_ac : ∀ i, InformationTheory.IsLocallyAC (p i))
    (hp_nn : ∀ i x, 0 ≤ p i x) (hp_mass : ∀ i, ∫ x, p i x = 1)
    (hJ_int : ∀ i, Integrable (fun x ↦ (deriv (p i) x) ^ 2 / p i x) volume)
    {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hA : ∃ A, ∀ x, |f x| ≤ A)
    (hB : ∃ B, ∀ x, |deriv f x| ≤ B) :
    ∫ ω, deriv f (leaveOneOutSum P X n k ω) ∂P =
      ∫ ω, f (leaveOneOutSum P X n k ω) * leaveOneOutSteinWeight P X p n k ω ∂P := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  let s : Finset ℕ := (Finset.range n).filter (· ≠ k)
  let b : ℝ := leaveOneOutStd P X n k
  have hb_pos : 0 < b := leaveOneOutStd_pos P X hn hk (fun i _ ↦ hpos i)
  let σ2 : ℕ → ℝ := fun i ↦ ∫ ω', X i ω' ^ 2 ∂P
  let g : ℕ → Ω → ℝ := fun i ω ↦ -rawDensityScore (p i) (X i ω)
  have hg_mem (i : ℕ) : MemLp (g i) 2 P :=
    memLp_neg_rawDensityScore (hX i) (hmap i) (hp_ac i) (hp_nn i) (hJ_int i)
  have hS_aem : AEMeasurable (leaveOneOutSum P X n k) P :=
    aemeasurable_leaveOneOutSum (fun i _ ↦ hX i) k
  have hW_split (ω : Ω) : f (leaveOneOutSum P X n k ω) * leaveOneOutSteinWeight P X p n k ω =
      ∑ i ∈ s, (σ2 i / b) * (f (leaveOneOutSum P X n k ω) * g i ω) := by
    rw [leaveOneOutSteinWeight_eq, div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [σ2, b, g]
    ring
  have hint_term (i : ℕ) :
      Integrable (fun ω ↦ (σ2 i / b) * (f (leaveOneOutSum P X n k ω) * g i ω)) P := by
    have hf_mem : MemLp (fun ω ↦ f (leaveOneOutSum P X n k ω)) 2 P :=
      MemLp.of_bound (hf.continuous.aestronglyMeasurable.comp_aemeasurable hS_aem) A
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hA _)
    exact (hf_mem.integrable_mul (hg_mem i)).const_mul (σ2 i / b)
  rw [integral_congr_ae (ae_of_all _ hW_split), integral_finset_sum_aux s fun i _ ↦ hint_term i]
  have hterm_eq (i : ℕ) (hi : i ∈ s) :
      ∫ ω, f (leaveOneOutSum P X n k ω) * g i ω ∂P =
        b⁻¹ * ∫ ω, deriv f (leaveOneOutSum P X n k ω) ∂P := by
    let W : Ω → ℝ := fun ω ↦ ∑ j ∈ s.erase i, b⁻¹ * X j ω
    have hW_aem : AEMeasurable W P :=
      Finset.aemeasurable_fun_sum (s.erase i) fun j _ ↦ (hX j).const_mul b⁻¹
    have hS_decomp (ω : Ω) : leaveOneOutSum P X n k ω = b⁻¹ * X i ω + W ω := by
      rw [leaveOneOutSum_eq, div_eq_inv_mul, Finset.mul_sum, ← Finset.add_sum_erase s _ hi]
    have hind_XW : IndepFun (X i) W P :=
      indepFun_coord_finset_sum hindep hX (Finset.notMem_erase i s) (fun _ ↦ b⁻¹)
    have hprod_eq : P.map (fun ω ↦ (X i ω, W ω)) = (P.map (X i)).prod (P.map W) :=
      hind_XW.map_prod_eq_prod_map_map (hX i) hW_aem
    have : IsProbabilityMeasure (P.map (X i)) :=
      (Measure.isProbabilityMeasure_map_iff (hX i)).mpr inferInstance
    have : IsProbabilityMeasure (P.map W) :=
      (Measure.isProbabilityMeasure_map_iff hW_aem).mpr inferInstance
    let G₁ : ℝ × ℝ → ℝ := fun q ↦ f (b⁻¹ * q.1 + q.2) * (-rawDensityScore (p i) q.1)
    have hG₁_meas : Measurable G₁ :=
      (hf.continuous.comp ((continuous_const.mul continuous_fst).add continuous_snd)).measurable.mul
        (((measurable_deriv (p i)).div (hp_ac i).measurable).neg.comp measurable_fst)
    have hg_map_int : Integrable (fun x ↦ -rawDensityScore (p i) x) (P.map (X i)) := by
      have hmem_map : MemLp (fun x ↦ -rawDensityScore (p i) x) 2 (P.map (X i)) := by
        rw [hmap i]
        simpa [rawDensityScore_eq, neg_div] using
          InformationTheory.memLp_locallyACDensityScore (hp_ac i) (hp_nn i) (hJ_int i)
      exact hmem_map.integrable one_le_two
    have hG₁_int : Integrable G₁ ((P.map (X i)).prod (P.map W)) := by
      have hdom : Integrable (fun q : ℝ × ℝ ↦
          (A * |-rawDensityScore (p i) q.1|) * (1 : ℝ)) ((P.map (X i)).prod (P.map W)) :=
        (hg_map_int.abs.const_mul A).mul_prod (integrable_const (1 : ℝ))
      refine hdom.mono' hG₁_meas.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_one]
      exact mul_le_mul_of_nonneg_right (hA _) (abs_nonneg _)
    have hinner (w : ℝ) : ∫ x, G₁ (x, w) ∂(P.map (X i)) =
        b⁻¹ * ∫ x, deriv f (b⁻¹ * x + w) ∂(P.map (X i)) := by
      let φ : ℝ → ℝ := fun x ↦ f (b⁻¹ * x + w)
      have hφ_c1 : ContDiff ℝ 1 φ :=
        hf.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
      have hφ_der (x : ℝ) : deriv φ x = b⁻¹ * deriv f (b⁻¹ * x + w) := by
        have hd := ((hf.differentiable one_ne_zero (b⁻¹ * x + w)).hasDerivAt.comp x
          (((hasDerivAt_id x).const_mul b⁻¹).add_const w)).deriv
        simpa [φ, Function.comp_def, mul_comm] using hd
      have hφ_B : ∃ B', ∀ x, |deriv φ x| ≤ B' := ⟨b⁻¹ * B, fun x ↦ by
        rw [hφ_der x, abs_mul, abs_of_pos (inv_pos.mpr hb_pos)]
        exact mul_le_mul_of_nonneg_left (hB _) (inv_pos.mpr hb_pos).le⟩
      have hloc := InformationTheory.hasLocationScore_withDensity_of_isLocallyAC
        (hp_ac i) (hp_nn i) (hp_mass i) (hJ_int i)
      have hae := InformationTheory.locallyACDensityScore_ae_eq
        (p i) (hp_ac i) (hp_nn i) (hJ_int i)
      have hstein := hloc.integral_deriv_eq hφ_c1 ⟨A, fun x ↦ hA _⟩ hφ_B
      rw [hmap i]
      have h1 : (∫ x, G₁ (x, w) ∂volume.withDensity fun x ↦ ENNReal.ofReal (p i x)) =
          ∫ x, φ x * InformationTheory.locallyACDensityScore
            (p i) (hp_ac i) (hp_nn i) (hJ_int i) x ∂volume.withDensity
              (fun x ↦ ENNReal.ofReal (p i x)) := by
        refine integral_congr_ae (hae.symm.mono fun x hx ↦ ?_)
        simpa [G₁, φ, rawDensityScore_eq, neg_div] using congrArg (φ x * ·) hx
      rw [h1, ← hstein]
      simp_rw [hφ_der]
      rw [integral_const_mul]
    let G₂ : ℝ × ℝ → ℝ := fun q ↦ deriv f (b⁻¹ * q.1 + q.2)
    have hG₂_meas : Measurable G₂ :=
      ((hf.continuous_deriv le_rfl).comp
        ((continuous_const.mul continuous_fst).add continuous_snd)).measurable
    have hG₂_int : Integrable G₂ ((P.map (X i)).prod (P.map W)) :=
      Integrable.of_bound hG₂_meas.aestronglyMeasurable B
        (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hB _)
    have hmap_G₁ : ∫ q, G₁ q ∂(P.map (fun ω ↦ (X i ω, W ω))) = ∫ ω, G₁ (X i ω, W ω) ∂P :=
      integral_map ((hX i).prodMk hW_aem) hG₁_meas.aestronglyMeasurable
    have hmap_G₂ : ∫ q, G₂ q ∂(P.map (fun ω ↦ (X i ω, W ω))) = ∫ ω, G₂ (X i ω, W ω) ∂P :=
      integral_map ((hX i).prodMk hW_aem) hG₂_meas.aestronglyMeasurable
    calc ∫ ω, f (leaveOneOutSum P X n k ω) * g i ω ∂P
        = ∫ ω, G₁ (X i ω, W ω) ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only [G₁, g]
          rw [hS_decomp ω]
      _ = ∫ q, G₁ q ∂((P.map (X i)).prod (P.map W)) := by
          rw [← hprod_eq, hmap_G₁]
      _ = ∫ w, (∫ x, G₁ (x, w) ∂(P.map (X i))) ∂(P.map W) :=
          integral_prod_symm G₁ hG₁_int
      _ = ∫ w, (b⁻¹ * ∫ x, deriv f (b⁻¹ * x + w) ∂(P.map (X i))) ∂(P.map W) := by
          refine integral_congr_ae (ae_of_all _ fun w ↦ hinner w)
      _ = b⁻¹ * ∫ w, (∫ x, G₂ (x, w) ∂(P.map (X i))) ∂(P.map W) :=
          integral_const_mul _ _
      _ = b⁻¹ * ∫ q, G₂ q ∂((P.map (X i)).prod (P.map W)) := by
          rw [integral_prod_symm G₂ hG₂_int]
      _ = b⁻¹ * ∫ ω, deriv f (leaveOneOutSum P X n k ω) ∂P := by
          rw [← hprod_eq, hmap_G₂]
          congr 1
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only [G₂]
          rw [hS_decomp ω]
  have hcalc : (∑ i ∈ s, ∫ ω, (σ2 i / b) * (f (leaveOneOutSum P X n k ω) * g i ω) ∂P) =
      ∫ ω, deriv f (leaveOneOutSum P X n k ω) ∂P := by
    calc ∑ i ∈ s, ∫ ω, (σ2 i / b) * (f (leaveOneOutSum P X n k ω) * g i ω) ∂P
        = ∑ i ∈ s, (σ2 i / b) * (b⁻¹ * ∫ ω, deriv f (leaveOneOutSum P X n k ω) ∂P) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [integral_const_mul, hterm_eq i hi]
      _ = ((∑ i ∈ s, σ2 i) / b ^ 2) * ∫ ω, deriv f (leaveOneOutSum P X n k ω) ∂P := by
          rw [← Finset.sum_mul, ← Finset.sum_div]
          ring
      _ = (b ^ 2 / b ^ 2) * ∫ ω, deriv f (leaveOneOutSum P X n k ω) ∂P := by
          rw [leaveOneOutStd_sq P X hk]
      _ = ∫ ω, deriv f (leaveOneOutSum P X n k ω) ∂P := by
          field_simp [hb_pos.ne']
  exact hcalc.symm

/-- Local absolute continuity, conditional-expectation score representation, and Fisher
information bound for the leave-one-out sum `leaveOneOutSum P X n k` (`2 ≤ n`, `k < n`). -/
theorem leaveOneOutSum_law_and_score {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {p : ℕ → ℝ → ℝ}
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hpos : ∀ i, 0 < ∫ ω, X i ω ^ 2 ∂P)
    (hmap : ∀ i, P.map (X i) = volume.withDensity fun x ↦ ENNReal.ofReal (p i x))
    (hp_ac : ∀ i, InformationTheory.IsLocallyAC (p i))
    (hp_nn : ∀ i x, 0 ≤ p i x) (hp_mass : ∀ i, ∫ x, p i x = 1)
    (hJ_int : ∀ i, Integrable (fun x ↦ (deriv (p i) x) ^ 2 / p i x) volume)
    {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    (∃ q : ℝ → ℝ, InformationTheory.IsLocallyAC q ∧ (∀ x, 0 ≤ q x) ∧ (∫ x, q x = 1) ∧
      P.map (leaveOneOutSum P X n k) = volume.withDensity (fun x ↦ ENNReal.ofReal (q x)) ∧
      (fun x ↦ deriv q x / q x) =ᵐ[P.map (leaveOneOutSum P X n k)]
        InformationTheory.steinCondExpWeight P (leaveOneOutSum P X n k)
          (leaveOneOutScoreWeight P X p n k)) ∧
    ∃ ρ : Lp ℝ 2 (P.map (leaveOneOutSum P X n k)),
      InformationTheory.HasLocationScore (P.map (leaveOneOutSum P X n k)) ρ ∧
      ∫ x, (ρ x) ^ 2 ∂(P.map (leaveOneOutSum P X n k)) ≤
        (Finset.range n).fold max 0 (fun i ↦ fisherInfoIndex (P.map (X i))) := by
  have hX : ∀ i, AEMeasurable (X i) P := fun i ↦ (hmem i).aestronglyMeasurable.aemeasurable
  let F : Ω → ℝ := leaveOneOutSum P X n k
  let H : Ω → ℝ := leaveOneOutSteinWeight P X p n k
  have hF_aem : AEMeasurable F P := aemeasurable_leaveOneOutSum (fun i _ ↦ hX i) k
  have hH_mem : MemLp H 2 P :=
    memLp_leaveOneOutSteinWeight hX hmap hp_ac hp_nn hJ_int n k
  have hH_int : Integrable H P := hH_mem.integrable one_le_two
  have hstein : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ A, ∀ x, |f x| ≤ A) →
      (∃ B, ∀ x, |deriv f x| ≤ B) → ∫ ω, deriv f (F ω) ∂P = ∫ ω, f (F ω) * H ω ∂P :=
    fun f hf hA hB ↦ integral_deriv_leaveOneOutSum_eq hindep hX hpos hmap hp_ac hp_nn hp_mass
      hJ_int hn hk hf hA hB
  let q : ℝ → ℝ := InformationTheory.steinDensity P F H
  have hscore_ae : (fun x ↦ deriv q x / q x) =ᵐ[P.map F]
      InformationTheory.steinCondExpWeight P F (leaveOneOutScoreWeight P X p n k) := by
    have h1 := InformationTheory.ae_deriv_div_steinDensity_eq_neg_condExp hF_aem hH_int hstein
    have : IsProbabilityMeasure (P.map F) :=
      (Measure.isProbabilityMeasure_map_iff hF_aem).mpr inferInstance
    have hw_int : Integrable (fun x ↦ -InformationTheory.steinCondExpWeight P F H x) (P.map F) :=
      (InformationTheory.integrable_steinCondExpWeight hH_int).neg
    have h2 : (fun x ↦ -InformationTheory.steinCondExpWeight P F H x) =ᵐ[P.map F]
        InformationTheory.steinCondExpWeight P F (fun ω ↦ -H ω) := by
      refine InformationTheory.ae_eq_steinCondExpWeight_of_setIntegral_eq hF_aem hH_int.neg
        hw_int fun s hs ↦ ?_
      rw [integral_neg, InformationTheory.setIntegral_steinCondExpWeight hF_aem hH_int hs,
        ← integral_neg]
      rfl
    have hneg_H : (fun ω ↦ -H ω) = leaveOneOutScoreWeight P X p n k := by
      ext ω
      simp only [H, leaveOneOutSteinWeight_eq, leaveOneOutScoreWeight_eq, ← neg_div,
        ← Finset.sum_neg_distrib]
      refine congrArg (· / leaveOneOutStd P X n k) (Finset.sum_congr rfl fun i _ ↦ ?_)
      ring
    exact h1.trans (h2.trans (by rw [hneg_H]))
  refine ⟨⟨q, InformationTheory.isLocallyAC_steinDensity hF_aem hH_int hstein,
    InformationTheory.steinDensity_nonneg hF_aem hH_int hstein,
    InformationTheory.integral_steinDensity_eq_one hF_aem hH_int hstein,
    InformationTheory.map_eq_withDensity_steinDensity hF_aem hH_int hstein,
    hscore_ae⟩, ?_⟩
  let ρ : Lp ℝ 2 (P.map F) := InformationTheory.steinLocationScore hF_aem hH_mem
  have hρ : InformationTheory.HasLocationScore (P.map F) ρ :=
    InformationTheory.hasLocationScore_map_steinLocationScore hF_aem hH_mem hstein
  refine ⟨ρ, hρ, ?_⟩
  calc ∫ x, (ρ x) ^ 2 ∂(P.map F)
      = (InformationTheory.locationFisherInfo (P.map F)).toReal :=
        hρ.toReal_locationFisherInfo_eq_integral_sq.symm
    _ ≤ ∫ ω, H ω ^ 2 ∂P :=
        InformationTheory.toReal_locationFisherInfo_map_le_of_stein_ibp hF_aem hH_mem hstein
    _ ≤ (Finset.range n).fold max 0 (fun i ↦ fisherInfoIndex (P.map (X i))) :=
        integral_sq_leaveOneOutSteinWeight_le hindep hmem hmean hpos hmap hp_ac hp_nn
          hp_mass hJ_int hn hk

end LeaveOneOutScore

end Papers.arxiv_2511_02391

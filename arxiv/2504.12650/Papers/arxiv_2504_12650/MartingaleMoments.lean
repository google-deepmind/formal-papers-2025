module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Tangent Space
   Parametrization for Stochastic Differential Equations on SO(n)", arXiv:2504.12650 (v1),
   https://arxiv.org/abs/2504.12650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12650.GridAdaptedness
public import TauCeti.Probability.Martingale.MaximalInequality.L2

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Discrete Predictable Martingale Inequalities and Brownian Increment Moments

This module provides the discrete martingale $L^2$ maximal inequalities, Gaussian/Brownian
increment fourth- and eighth-moment estimates, and finite-sum / Frobenius-norm inequalities used
in the proof of Lemma 1 (`Appendix B`, `lines 466–532`) of Xi Wang and Victor Solo,
*Tangent Space Parametrization for Stochastic Differential Equations on SO(n)*
(`arXiv:2504.12650v1`).

## Main declarations

* `Papers.arxiv_2504_12650.discretePredictableSum`,
  `Papers.arxiv_2504_12650.martingale_discretePredictableSum`,
  `Papers.arxiv_2504_12650.integral_partialSups_sq_discretePredictableSum_le`:
  discrete predictable martingale $L^2$ Doob maximal inequality.
* `Papers.arxiv_2504_12650.preBrownian_memLp_sub_sq_sub`,
  `Papers.arxiv_2504_12650.preBrownian_integral_sub_pow_eight_le`:
  centered squared increment variance and eighth-moment bounds for pre-Brownian motion.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_12650

section DiscreteMartingaleBounds

/-- Predictable discrete-time stochastic sum $\sum_{k=0}^{m-1} H_k \xi_k$. -/
@[expose] def discretePredictableSum {Ω : Type*} (H ξ : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range m, H k ω * ξ k ω

/-- Definitional expansion of `discretePredictableSum`. -/
theorem discretePredictableSum_def {Ω : Type*} (H ξ : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    discretePredictableSum H ξ m ω = ∑ k ∈ Finset.range m, H k ω * ξ k ω := by
  unfold discretePredictableSum; rfl

/-- Finset-indexed sum of integrable real random variables is integrable. -/
theorem integrable_finset_sum_nat {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (s : Finset ℕ) {f : ℕ → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Expectation commutes with finite sums over `Finset ℕ`. -/
theorem integral_finset_sum_nat {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (s : Finset ℕ) {f : ℕ → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_nat s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Finset-indexed sum over an arbitrary finite index set is integrable. -/
theorem integrable_finset_sum_idx {α Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (s : Finset α) {f : α → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Expectation commutes with finite sums over an arbitrary `Finset α`. -/
theorem integral_finset_sum_idx {α Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (s : Finset α) {f : α → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_idx s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- A discrete-time predictable transform $\sum_{k=0}^{m-1} H_k \xi_k$ of bounded
$\mathcal{G}_k$-measurable weights $H_k$ against centered independent increments $\xi_k$ is a
$\mathcal{G}$-martingale. -/
theorem martingale_discretePredictableSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ}
    {H ξ : ℕ → Ω → ℝ} {BH : ℝ} (hBH : 0 ≤ BH)
    (hH_meas : ∀ k, Measurable[𝒢 k] (H k))
    (hH_bdd : ∀ k ω, |H k ω| ≤ BH)
    (hξ_meas : ∀ k, Measurable[𝒢 (k + 1)] (ξ k))
    (hξ_indep : ∀ k, Indep (MeasurableSpace.comap (ξ k) inferInstance) (𝒢 k) P)
    (hξ_int : ∀ k, Integrable (ξ k) P)
    (hξ_mean : ∀ k, ∫ ω, ξ k ω ∂P = 0) :
    Martingale (discretePredictableSum H ξ) 𝒢 P := by
  have hterm_int : ∀ k, Integrable (fun ω ↦ H k ω * ξ k ω) P := by
    intro k
    refine ((hξ_int k).norm.const_mul BH).mono'
      (((hH_meas k).mono (𝒢.le k) le_rfl).mul ((hξ_meas k).mono (𝒢.le (k + 1)) le_rfl)
        |>.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hH_bdd k ω) le_rfl (abs_nonneg _) hBH
  have hS_sa : StronglyAdapted 𝒢 (discretePredictableSum H ξ) := by
    intro m
    let _ : MeasurableSpace Ω := 𝒢 m
    change StronglyMeasurable (fun ω ↦ ∑ k ∈ Finset.range m, H k ω * ξ k ω)
    refine Finset.stronglyMeasurable_fun_sum (Finset.range m) fun k hk ↦ ?_
    have hkm : k < m := Finset.mem_range.mp hk
    have hH' : Measurable[𝒢 m] (H k) := (hH_meas k).mono (𝒢.mono (by omega)) le_rfl
    have hξ' : Measurable[𝒢 m] (ξ k) := (hξ_meas k).mono (𝒢.mono (by omega)) le_rfl
    exact (hH'.mul hξ').stronglyMeasurable
  have hS_int : ∀ m, Integrable (discretePredictableSum H ξ m) P := fun m ↦
    integrable_finset_sum_nat (Finset.range m) fun k _ ↦ hterm_int k
  refine ⟨hS_sa, fun m n hmn ↦ ?_⟩
  refine Nat.le_induction ?_ ?_ n hmn
  · exact Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (𝒢.le m) (hS_sa m) (hS_int m))
  · intro n hmn ih
    have hsplit : discretePredictableSum H ξ (n + 1) =
        discretePredictableSum H ξ n + fun ω ↦ H n ω * ξ n ω := by
      ext ω
      simp only [discretePredictableSum, Finset.sum_range_succ, Pi.add_apply]
    have hcond_step : P[fun ω ↦ H n ω * ξ n ω | 𝒢 n] =ᵐ[P] 0 := by
      have hpull := condExp_mul_of_stronglyMeasurable_left (m := 𝒢 n)
        (hH_meas n).stronglyMeasurable (hterm_int n) (hξ_int n)
      have hind : P[ξ n | 𝒢 n] =ᵐ[P] fun _ ↦ ∫ ω, ξ n ω ∂P :=
        MeasureTheory.condExp_indep_eq ((hξ_meas n).mono (𝒢.le (n + 1)) le_rfl).comap_le
          (𝒢.le n) (comap_measurable (ξ n)).stronglyMeasurable (hξ_indep n)
      filter_upwards [hpull, hind] with ω h1 h2
      dsimp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
      change P[H n * ξ n | 𝒢 n] ω = 0
      rw [h1, h2, hξ_mean n, mul_zero]
    have hcond_tower : P[fun ω ↦ H n ω * ξ n ω | 𝒢 m] =ᵐ[P] 0 := by
      have htower :=
        (condExp_condExp_of_le (μ := P) (𝒢.mono hmn) (𝒢.le n)
          (f := fun ω ↦ H n ω * ξ n ω)).symm
      have hcongr : P[P[fun ω ↦ H n ω * ξ n ω | 𝒢 n] | 𝒢 m] =ᵐ[P] P[fun _ : Ω ↦ (0 : ℝ) | 𝒢 m] :=
        condExp_congr_ae hcond_step
      have hz : P[fun _ : Ω ↦ (0 : ℝ) | 𝒢 m] = fun _ : Ω ↦ (0 : ℝ) :=
        condExp_const (𝒢.le m) (0 : ℝ)
      filter_upwards [htower, hcongr] with ω h1 h2
      rw [h1, h2, hz]
      rfl
    rw [hsplit]
    filter_upwards [condExp_add (m := 𝒢 m) (hS_int n) (hterm_int n), ih, hcond_tower] with
      ω h1 h2 h3
    simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 h3 ⊢
    linarith

/-- Second-moment bound $\mathbb{E}[(\sum_{k=0}^{m-1} H_k \xi_k)^2] \le m B_H^2 V_\xi$. -/
theorem integral_sq_discretePredictableSum_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {𝒢 : Filtration ℕ mΩ}
    {H ξ : ℕ → Ω → ℝ} {BH Vξ : ℝ} (hBH : 0 ≤ BH)
    (hH_meas : ∀ k, Measurable[𝒢 k] (H k))
    (hH_bdd : ∀ k ω, |H k ω| ≤ BH)
    (hξ_meas : ∀ k, Measurable[𝒢 (k + 1)] (ξ k))
    (hξ_indep : ∀ k, Indep (MeasurableSpace.comap (ξ k) inferInstance) (𝒢 k) P)
    (hξ_lp : ∀ k, MemLp (ξ k) 2 P)
    (hξ_mean : ∀ k, ∫ ω, ξ k ω ∂P = 0)
    (hξ_var : ∀ k, ∫ ω, ξ k ω ^ 2 ∂P ≤ Vξ) (m : ℕ) :
    MemLp (discretePredictableSum H ξ m) 2 P ∧
      ∫ ω, discretePredictableSum H ξ m ω ^ 2 ∂P ≤ (m : ℝ) * BH ^ 2 * Vξ := by
  have hterm_lp : ∀ k, MemLp (fun ω ↦ H k ω * ξ k ω) 2 P := by
    intro k
    have hsm : AEStronglyMeasurable (fun ω ↦ H k ω * ξ k ω) P :=
      (((hH_meas k).mono (𝒢.le k) le_rfl).mul
        ((hξ_meas k).mono (𝒢.le (k + 1)) le_rfl)).aestronglyMeasurable
    refine ((hξ_lp k).norm.const_mul BH).mono' hsm (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hH_bdd k ω) (abs_nonneg _)
  induction m with
  | zero =>
    have h0 : discretePredictableSum H ξ 0 = 0 := by
      ext ω
      simp [discretePredictableSum]
    rw [h0]
    simp [MemLp.zero]
  | succ m ih =>
    obtain ⟨hSm_lp, hSm_bound⟩ := ih
    have hSm_meas : Measurable[𝒢 m] (discretePredictableSum H ξ m) := by
      let _ : MeasurableSpace Ω := 𝒢 m
      change Measurable (fun ω ↦ ∑ k ∈ Finset.range m, H k ω * ξ k ω)
      refine Finset.measurable_sum (Finset.range m) fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.mp hk
      exact ((hH_meas k).mono (𝒢.mono (by omega)) le_rfl).mul
        ((hξ_meas k).mono (𝒢.mono (by omega)) le_rfl)
    have hSm1_eq : discretePredictableSum H ξ (m + 1) =
        discretePredictableSum H ξ m + fun ω ↦ H m ω * ξ m ω := by
      ext ω
      simp only [discretePredictableSum, Finset.sum_range_succ, Pi.add_apply]
    have hSm1_lp : MemLp (discretePredictableSum H ξ (m + 1)) 2 P := by
      rw [hSm1_eq]
      exact hSm_lp.add (hterm_lp m)
    refine ⟨hSm1_lp, ?_⟩
    have hcross_int : Integrable (fun ω ↦ (discretePredictableSum H ξ m ω * H m ω) * ξ m ω) P := by
      have hleft_lp : MemLp (fun ω ↦ discretePredictableSum H ξ m ω * H m ω) 2 P := by
        have hsm : AEStronglyMeasurable (fun ω ↦ discretePredictableSum H ξ m ω * H m ω) P :=
          ((hSm_meas.mono (𝒢.le m) le_rfl).mul
            ((hH_meas m).mono (𝒢.le m) le_rfl)).aestronglyMeasurable
        refine (hSm_lp.norm.const_mul BH).mono' hsm (Filter.Eventually.of_forall fun ω ↦ ?_)
        simp only [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hH_bdd m ω) (abs_nonneg _)
      exact hleft_lp.integrable_mul (hξ_lp m)
    have hcross_zero :
        ∫ ω, (discretePredictableSum H ξ m ω * H m ω) * ξ m ω ∂P = 0 := by
      have hind_fun : IndepFun (fun ω ↦ discretePredictableSum H ξ m ω * H m ω) (ξ m) P := by
        rw [IndepFun_iff_Indep]
        exact indep_of_indep_of_le_left (hξ_indep m).symm (hSm_meas.mul (hH_meas m)).comap_le
      have hmul := ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind_fun
        ((hSm_meas.mono (𝒢.le m) le_rfl).mul ((hH_meas m).mono (𝒢.le m) le_rfl)
          |>.aestronglyMeasurable)
        ((hξ_meas m).mono (𝒢.le (m + 1)) le_rfl).aestronglyMeasurable
      have hpi : (fun ω ↦ (discretePredictableSum H ξ m ω * H m ω) * ξ m ω) =
          (fun ω ↦ discretePredictableSum H ξ m ω * H m ω) * ξ m := rfl
      rw [hpi, hmul, hξ_mean m, mul_zero]
    have hsq_term_int : Integrable (fun ω ↦ (H m ω * ξ m ω) ^ 2) P := (hterm_lp m).integrable_sq
    have hsq_term_bound : ∫ ω, (H m ω * ξ m ω) ^ 2 ∂P ≤ BH ^ 2 * Vξ := by
      have hpt : ∀ ω, (H m ω * ξ m ω) ^ 2 ≤ BH ^ 2 * ξ m ω ^ 2 := fun ω ↦ by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (sq_le_sq.mpr (by rw [abs_of_nonneg hBH]; exact hH_bdd m ω)) (sq_nonneg _)
      exact (integral_mono hsq_term_int ((hξ_lp m).integrable_sq.const_mul (BH ^ 2)) hpt).trans
        (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hξ_var m) (sq_nonneg BH))
    have hexp : (fun ω ↦ discretePredictableSum H ξ (m + 1) ω ^ 2) =
        (fun ω ↦ discretePredictableSum H ξ m ω ^ 2 +
          2 * ((discretePredictableSum H ξ m ω * H m ω) * ξ m ω)) +
          fun ω ↦ (H m ω * ξ m ω) ^ 2 := by
      ext ω
      rw [hSm1_eq]
      simp only [Pi.add_apply]
      ring
    have hadd1 := integral_add (hSm_lp.integrable_sq.add (hcross_int.const_mul 2)) hsq_term_int
    have hadd2 := integral_add hSm_lp.integrable_sq (hcross_int.const_mul 2)
    have h2zero : ∫ ω, 2 * ((discretePredictableSum H ξ m ω * H m ω) * ξ m ω) ∂P = 0 := by
      rw [integral_const_mul, hcross_zero, mul_zero]
    have hcast : ((m + 1 : ℕ) : ℝ) * BH ^ 2 * Vξ = (m : ℝ) * BH ^ 2 * Vξ + BH ^ 2 * Vξ := by
      push_cast
      ring
    rw [hexp]
    change ∫ ω, ((fun ω ↦ discretePredictableSum H ξ m ω ^ 2 +
          2 * ((discretePredictableSum H ξ m ω * H m ω) * ξ m ω)) ω +
        (fun ω ↦ (H m ω * ξ m ω) ^ 2) ω) ∂P ≤ _
    dsimp only [Pi.add_apply] at hadd1
    linarith

/-- Discrete Doob $L^2$ maximal inequality for `discretePredictableSum`. -/
theorem integral_partialSups_sq_discretePredictableSum_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ mΩ}
    {H ξ : ℕ → Ω → ℝ} {BH Vξ : ℝ} (hBH : 0 ≤ BH)
    (hH_meas : ∀ k, Measurable[𝒢 k] (H k))
    (hH_bdd : ∀ k ω, |H k ω| ≤ BH)
    (hξ_meas : ∀ k, Measurable[𝒢 (k + 1)] (ξ k))
    (hξ_indep : ∀ k, Indep (MeasurableSpace.comap (ξ k) inferInstance) (𝒢 k) P)
    (hξ_lp : ∀ k, MemLp (ξ k) 2 P)
    (hξ_mean : ∀ k, ∫ ω, ξ k ω ∂P = 0)
    (hξ_var : ∀ k, ∫ ω, ξ k ω ^ 2 ∂P ≤ Vξ) (M : ℕ) :
    Integrable (fun ω ↦ (partialSups (fun k ω ↦ |discretePredictableSum H ξ k ω|) M ω) ^ 2) P ∧
      ∫ ω, (partialSups (fun k ω ↦ |discretePredictableSum H ξ k ω|) M ω) ^ 2 ∂P ≤
        4 * ((M : ℝ) * BH ^ 2 * Vξ) := by
  have hmart := martingale_discretePredictableSum hBH hH_meas hH_bdd hξ_meas hξ_indep
    (fun k ↦ (hξ_lp k).integrable one_le_two) hξ_mean
  have hlp_all : ∀ k, MemLp (discretePredictableSum H ξ k) 2 P := fun k ↦
    (integral_sq_discretePredictableSum_le hBH hH_meas hH_bdd hξ_meas hξ_indep
      hξ_lp hξ_mean hξ_var k).1
  have hps_lp : MemLp (partialSups (fun k ω ↦ |discretePredictableSum H ξ k ω|) M) 2 P := by
    have hfn : partialSups (fun k ω ↦ |discretePredictableSum H ξ k ω|) M =
        (Finset.Iic M).sup' ⟨0, Finset.mem_Iic.mpr (Nat.zero_le M)⟩
          (fun k ω ↦ |discretePredictableSum H ξ k ω|) := by
      ext ω
      rw [partialSups_apply]
    rw [hfn]
    refine Finset.sup'_induction _ _ (p := fun g ↦ MemLp g 2 P)
      (fun _ hf _ hg ↦ hf.sup hg) fun k _ ↦ (hlp_all k).norm
  obtain ⟨hM_lp, hM_bound⟩ := integral_sq_discretePredictableSum_le hBH hH_meas hH_bdd
    hξ_meas hξ_indep hξ_lp hξ_mean hξ_var M
  have hdoob := hmart.integral_sq_partialSups_norm_le M hM_lp
  refine ⟨hps_lp.integrable_sq, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs] at hdoob
  exact hdoob.trans (mul_le_mul_of_nonneg_left hM_bound (by norm_num))

end DiscreteMartingaleBounds

section BrownianIncrementMoments

/-- Mean zero of pre-Brownian increments $W_t - W_s$ ($s \le t$). -/
theorem preBrownian_integral_sub_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (W t ω - W s ω) ∂P = 0 := by
  have hlaw := (hW.hasLaw_sub_of_le hst).integral_comp measurable_id.aestronglyMeasurable
  simpa [integral_id_gaussianReal] using hlaw

/-- Second moment $\mathbb{E}[(W_t - W_s)^2] = t - s$ ($s \le t$). -/
theorem preBrownian_integral_sub_sq_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (W t ω - W s ω) ^ 2 ∂P = (t : ℝ) - (s : ℝ) := by
  have hlaw := (hW.hasLaw_sub_of_le hst).integral_comp
    (measurable_id.pow_const 2).aestronglyMeasurable
  simpa [integral_sq_gaussianReal, NNReal.coe_sub hst] using hlaw

/-- Centered squared pre-Brownian increment $(W_t - W_s)^2 - (t - s)$ lies in $L^2(P)$ with
second moment bounded by $18(t - s)^2$. -/
theorem preBrownian_memLp_sub_sq_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) (hmeas : ∀ u : ℝ≥0, StronglyMeasurable (W u))
    {s t : ℝ≥0} (hst : s ≤ t) :
    MemLp (fun ω ↦ (W t ω - W s ω) ^ 2 - ((t : ℝ) - (s : ℝ))) 2 P ∧
      ∫ ω, ((W t ω - W s ω) ^ 2 - ((t : ℝ) - (s : ℝ))) ^ 2 ∂P ≤
        18 * ((t : ℝ) - (s : ℝ)) ^ 2 := by
  let δ := (t : ℝ) - (s : ℝ)
  have hδ : 0 ≤ δ := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have h4 := hW.integral_sub_sq_pow_le hst 2
  have h4_gauss : Integrable (fun x : ℝ ↦ ‖x‖ ^ 4) (gaussianReal 0 (t - s)) :=
    (memLp_id_gaussianReal (μ := 0) (v := t - s) 4).integrable_norm_pow (by norm_num)
  have h4_int_abs := (hW.hasLaw_sub_of_le hst).integrable_comp h4_gauss
  have h4_eq : (fun ω ↦ ((W t ω - W s ω) ^ 2) ^ 2) = fun ω ↦ ‖W t ω - W s ω‖ ^ 4 := by
    ext ω
    calc
      ((W t ω - W s ω) ^ 2) ^ 2 = (|W t ω - W s ω| ^ 2) ^ 2 := by rw [sq_abs]
      _ = ‖W t ω - W s ω‖ ^ 4 := by rw [Real.norm_eq_abs]; ring
  have h4_int : Integrable (fun ω ↦ ((W t ω - W s ω) ^ 2) ^ 2) P := by
    rw [h4_eq]
    exact h4_int_abs
  have hsq_lp : MemLp (fun ω ↦ (W t ω - W s ω) ^ 2) 2 P :=
    (memLp_two_iff_integrable_sq
      (((hmeas t).measurable.sub (hmeas s).measurable).pow_const 2).aestronglyMeasurable).mpr h4_int
  refine ⟨hsq_lp.sub (memLp_const δ), ?_⟩
  have h4_bound : ∫ ω, ((W t ω - W s ω) ^ 2) ^ 2 ∂P ≤ 8 * δ ^ 2 := by
    have hnum : (2 : ℝ) ^ 2 * ((Nat.factorial 2 : ℕ) : ℝ) * δ ^ 2 = 8 * δ ^ 2 := by
      norm_num [Nat.factorial]
    linarith
  have hpt : ∀ ω, ((W t ω - W s ω) ^ 2 - δ) ^ 2 ≤ 2 * ((W t ω - W s ω) ^ 2) ^ 2 + 2 * δ ^ 2 :=
    fun ω ↦ by nlinarith [sq_nonneg ((W t ω - W s ω) ^ 2 + δ)]
  have hint_rhs : Integrable (fun ω ↦ 2 * ((W t ω - W s ω) ^ 2) ^ 2 + 2 * δ ^ 2) P :=
    (h4_int.const_mul 2).add (integrable_const _)
  have hmono := integral_mono ((hsq_lp.sub (memLp_const δ)).integrable_sq) hint_rhs hpt
  dsimp only [Pi.sub_apply] at hmono
  rw [integral_add (h4_int.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const] at hmono
  simp only [smul_eq_mul, probReal_univ, one_mul] at hmono
  linarith

/-- Eighth-moment bound $\mathbb{E}[|W_t - W_s|^8] \le 384 (t - s)^4$ ($s \le t$). -/
theorem preBrownian_integral_sub_pow_eight_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) {s t : ℝ≥0} (hst : s ≤ t) :
    Integrable (fun ω ↦ |W t ω - W s ω| ^ 8) P ∧
      ∫ ω, |W t ω - W s ω| ^ 8 ∂P ≤ 384 * ((t : ℝ) - (s : ℝ)) ^ 4 := by
  let δ := (t : ℝ) - (s : ℝ)
  have h8 := hW.integral_sub_sq_pow_le hst 4
  have h8_gauss : Integrable (fun x : ℝ ↦ ‖x‖ ^ 8) (gaussianReal 0 (t - s)) :=
    (memLp_id_gaussianReal (μ := 0) (v := t - s) 8).integrable_norm_pow (by norm_num)
  have h8_int_abs := (hW.hasLaw_sub_of_le hst).integrable_comp h8_gauss
  have h8_int : Integrable (fun ω ↦ |W t ω - W s ω| ^ 8) P := h8_int_abs
  have heq : (fun ω ↦ |W t ω - W s ω| ^ 8) = fun ω ↦ ((W t ω - W s ω) ^ 2) ^ 4 := by
    ext ω
    calc
      |W t ω - W s ω| ^ 8 = (|W t ω - W s ω| ^ 2) ^ 4 := by ring
      _ = ((W t ω - W s ω) ^ 2) ^ 4 := by rw [sq_abs]
  refine ⟨h8_int, ?_⟩
  rw [heq]
  have hnum : (2 : ℝ) ^ 4 * ((Nat.factorial 4 : ℕ) : ℝ) * δ ^ 4 = 384 * δ ^ 4 := by
    norm_num [Nat.factorial]
  linarith

end BrownianIncrementMoments

section MatrixAndSumInequalities

/-- Every entry of a real matrix is bounded in absolute value by its Frobenius norm. -/
theorem matrix_entry_abs_le_frobenius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) :
    |A p q| ≤ ‖A‖ := by
  have hsq : |A p q| ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [sq_abs, norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [RCLike.re_to_real, sq]
    exact (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (A p j)) (Finset.mem_univ q)).trans
      (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A i j))
        (Finset.mem_univ p))
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg A)).mp hsq

/-- Squared Frobenius norm equals the sum of squared matrix entries. -/
theorem frobenius_norm_sq_eq_sum_entries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ p : Fin n, ∑ q : Fin n, (A p q) ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [RCLike.re_to_real, sq]

/-- Left multiplication by $R \in \mathrm{SO}(n)$ preserves the Frobenius norm. -/
theorem frobenius_norm_so_mul {n : ℕ}
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖(R : Matrix (Fin n) (Fin n) ℝ) * A‖ = ‖A‖ := by
  let U : Matrix.unitaryGroup (Fin n) ℝ :=
    ⟨(R : Matrix (Fin n) (Fin n) ℝ), by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp R.2.1⟩
  exact Matrix.frobenius_norm_unitary_mul U A

/-- Eighth-power finite sum inequality
$(\sum_{i \in \iota} a_i)^8 \le |\iota|^8 \sum_{i \in \iota} a_i^8$. -/
theorem sum_pow_eight_le_card_pow_mul_sum {ι : Type*} [Fintype ι]
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (∑ i : ι, a i) ^ 8 ≤ (Fintype.card ι : ℝ) ^ 8 * ∑ i : ι, a i ^ 8 := by
  rcases isEmpty_or_nonempty ι with hempty | hne
  · simp
  · have huniv : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
    let M := Finset.univ.sup' huniv a
    have hsum : ∑ i : ι, a i ≤ (Fintype.card ι : ℝ) * M := by
      calc
        ∑ i : ι, a i ≤ ∑ _i : ι, M :=
          Finset.sum_le_sum fun i _ ↦ Finset.le_sup' a (Finset.mem_univ i)
        _ = (Fintype.card ι : ℝ) * M := by simp
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' huniv a
    have hM8 : M ^ 8 ≤ ∑ i : ι, a i ^ 8 := by
      rw [show M = a i₀ from hi₀]
      exact Finset.single_le_sum (fun i _ ↦ pow_nonneg (ha i) 8) (Finset.mem_univ i₀)
    calc
      (∑ i : ι, a i) ^ 8 ≤ ((Fintype.card ι : ℝ) * M) ^ 8 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ ha i) hsum 8
      _ = (Fintype.card ι : ℝ) ^ 8 * M ^ 8 := mul_pow _ _ 8
      _ ≤ (Fintype.card ι : ℝ) ^ 8 * ∑ i : ι, a i ^ 8 :=
        mul_le_mul_of_nonneg_left hM8 (pow_nonneg (Nat.cast_nonneg _) 8)

/-- Cauchy–Schwarz inequality $(\sum_{i \in \iota} a_i)^2 \le |\iota| \sum_{i \in \iota} a_i^2$. -/
theorem sq_sum_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (∑ i : ι, a i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, a i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ : ι ↦ (1 : ℝ)) a
  simpa using hcs

/-- Three-term triangle + Cauchy–Schwarz norm squared inequality. -/
theorem norm_add_three_sq_le {E : Type*} [SeminormedAddCommGroup E] (u₁ u₂ u₃ : E) :
    ‖u₁ + u₂ + u₃‖ ^ 2 ≤ 3 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2) := by
  have htri : ‖u₁ + u₂ + u₃‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ :=
    ((norm_add_le (u₁ + u₂) u₃).trans (by gcongr; exact norm_add_le u₁ u₂))
  have hsq : ‖u₁ + u₂ + u₃‖ ^ 2 ≤ (‖u₁‖ + ‖u₂‖ + ‖u₃‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h3 : (‖u₁‖ + ‖u₂‖ + ‖u₃‖) ^ 2 ≤ 3 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u₁‖ - ‖u₂‖), sq_nonneg (‖u₁‖ - ‖u₃‖), sq_nonneg (‖u₂‖ - ‖u₃‖)]
  exact hsq.trans h3

end MatrixAndSumInequalities

end Papers.arxiv_2504_12650

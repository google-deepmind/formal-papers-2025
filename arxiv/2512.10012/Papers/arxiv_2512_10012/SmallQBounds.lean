module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattes Mollenhauer, Christian Fiedler,
   "Fuk-Nagaev inequality in smooth Banach spaces: Optimum bounds for distributions of
   heavy-tailed martingales", arXiv:2512.10012v2, https://arxiv.org/abs/2512.10012v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10012.Definitions

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Module.DualitySet
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# Auxiliary L² Doob Maximal, Bennett Drift, and Small-`q` Case-Analysis Helpers

Internal auxiliary lemmas supporting the unconditional `2 < q ≤ 3`, `1 < D` recovery of the
verbatim Fuk–Nagaev constant `fnConst q D` in `Papers/arxiv_2512_10012/MainTheorems.lean`:

1. `measureReal_gt_martingaleRunningMax_le_of_sq`: L² Doob maximal inequality for martingales in a
   `(2, D)`-smooth Banach space, proved via duality-set simple-function approximation and dominated
   convergence.
2. `exp_sub_one_sub_le_div_sq_mul` and `two_rpow_sub_two_le`: power-series Bennett quadratic
   comparison and `(2 : ℝ) ^ (q - 2) ≤ q - 1` (`2 ≤ q ≤ 3`).
3. `fukNagaev_caseC_bennett_gap`: arithmetic/convexity inequality verifying that whenever both the
   L² Doob bound and the half-radius Rio Chernoff candidates fail in the small-variance regime,
   `(51 / 100) * xhat / (31 / 30 - 1 / (6 * xhat) + y) ≤
     Real.log ((1 / 100) * D * xhat ^ 2 / y ^ 2)`.
-/

public section

namespace Papers.arxiv_2512_10012

open Filter Finset MeasureTheory NormedSpace ProbabilityTheory Set

lemma fnConst_pos {q D : ℝ} (hq : 0 < q) : 0 < fnConst q D := by
  rw [fnConst_def]
  have h1 : 0 < 1 / (2 * q) := by positivity
  have h2 : 0 ≤ min (1 / q) (1 / 5) := le_min (by positivity) (by norm_num)
  have h3 : 0 ≤ if 3 < q then D ^ 2 * q / 3 else 0 := by split_ifs <;> positivity
  linarith

lemma sqrt_le_self_of_one_le {D : ℝ} (hD : 1 ≤ D) : Real.sqrt D ≤ D := by
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hsq : Real.sqrt D ^ 2 ≤ D ^ 2 := by rw [Real.sq_sqrt hD0]; nlinarith
  nlinarith [Real.sqrt_nonneg D]

private lemma stronglyMeasurable_approxOn_range {Ω E : Type*} (m : MeasurableSpace Ω)
    [NormedAddCommGroup E] {b : Ω → E} (hb : StronglyMeasurable[m] b) :
    ∃ (s : ℕ → Ω → E) (r : ℕ → Finset E),
      (∀ k ω, s k ω ∈ r k) ∧
      (∀ k v, MeasurableSet[m] (s k ⁻¹' {v})) ∧
      (∀ k, StronglyMeasurable[m] (s k)) ∧
      (∀ ω, Tendsto (fun k ↦ s k ω) atTop (nhds (b ω))) ∧
      (∀ k ω, ‖s k ω‖ ≤ 2 * ‖b ω‖) := by
  borelize E
  have : TopologicalSpace.SeparableSpace (Set.range b ∪ {0} : Set E) :=
    hb.separableSpace_range_union_singleton
  let s : ℕ → @SimpleFunc Ω m E :=
    SimpleFunc.approxOn b hb.measurable (Set.range b ∪ {0}) 0 (by simp)
  refine ⟨fun k ω ↦ s k ω, fun k ↦ (s k).range,
    fun k ω ↦ (s k).mem_range_self ω,
    fun k v ↦ (s k).measurableSet_fiber v,
    fun k ↦ (s k).stronglyMeasurable,
    fun ω ↦ SimpleFunc.tendsto_approxOn hb.measurable (by simp) (subset_closure (by simp)),
    fun k ω ↦ ?_⟩
  have h := SimpleFunc.norm_approxOn_zero_le hb.measurable (s := Set.range b ∪ {0}) (by simp) ω k
  dsimp only
  linarith

private lemma integrable_sum_range_aux {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    (n : ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ k < n, Integrable (f k) μ) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range n, f k ω) μ := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf k (Nat.lt_succ_self k))

private lemma integral_sum_range_aux {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    (n : ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ k < n, Integrable (f k) μ) :
    ∫ ω, (∑ k ∈ Finset.range n, f k ω) ∂μ = ∑ k ∈ Finset.range n, ∫ ω, f k ω ∂μ := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range_aux k f fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))
      (hf k (Nat.lt_succ_self k)), ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)]

private lemma integral_norm_add_sq_le_of_condExp_zero {Ω E : Type*} {m m0 : MeasurableSpace Ω}
    (hm : m ≤ m0) {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {D : ℝ} [IsTwoSmoothWith E D]
    {X Y : Ω → E} (hX_sm : StronglyMeasurable[m] X) (hX_int : Integrable X μ)
    (hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) (hY_int : Integrable Y μ)
    (hY2 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ) (hY_zero : μ[Y | m] =ᵐ[μ] 0) :
    ∫ ω, ‖X ω + Y ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖X ω‖ ^ 2 ∂μ + D * ∫ ω, ‖Y ω‖ ^ 2 ∂μ := by
  classical
  have hX_mem : MemLp X 2 μ :=
    (integrable_norm_rpow_iff hX_int.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top).mp
      (by simpa using hX2)
  have hY_mem : MemLp Y 2 μ :=
    (integrable_norm_rpow_iff hY_int.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top).mp
      (by simpa using hY2)
  have hXY2 : Integrable (fun ω ↦ ‖X ω + Y ω‖ ^ 2) μ := by
    simpa using (hX_mem.add hY_mem).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  obtain ⟨s, r, hs_mem_r, hs_fiber, hs_sm, hs_tend, hs_bound⟩ :=
    stronglyMeasurable_approxOn_range m hX_sm
  let dual : E → StrongDual ℝ E := fun v ↦ (TauCeti.dualitySet_nonempty ℝ v).choose
  have hdual_mem : ∀ v : E, dual v ∈ TauCeti.dualitySet ℝ v :=
    fun v ↦ (TauCeti.dualitySet_nonempty ℝ v).choose_spec
  have hsum_ind : ∀ (k : ℕ) (ω : Ω),
      dual (s k ω) (Y ω) =
        ∑ v ∈ r k, Set.indicator (s k ⁻¹' {v}) (fun ω' ↦ dual v (Y ω')) ω :=
    fun k ω ↦ by
      have hmem : s k ω ∈ r k := hs_mem_r k ω
      rw [← Finset.add_sum_erase _ _ hmem]
      have h0 : ∑ v ∈ (r k).erase (s k ω),
          Set.indicator (s k ⁻¹' {v}) (fun ω' ↦ dual v (Y ω')) ω = 0 :=
        Finset.sum_eq_zero fun v hv ↦ Set.indicator_of_notMem
          (by simpa [Set.mem_preimage, Set.mem_singleton_iff] using
            (Finset.ne_of_mem_erase hv).symm) _
      simp [h0]
  have hdual_int_zero : ∀ k : ℕ,
      Integrable (fun ω ↦ dual (s k ω) (Y ω)) μ ∧ ∫ ω, dual (s k ω) (Y ω) ∂μ = 0 := fun k ↦ by
    have hint_piece : ∀ v : E,
        Integrable (Set.indicator (s k ⁻¹' {v}) (fun ω ↦ dual v (Y ω))) μ :=
      fun v ↦ ((dual v).integrable_comp hY_int).indicator (hm _ (hs_fiber k v))
    have heq : (fun ω ↦ dual (s k ω) (Y ω)) =
        fun ω ↦ ∑ v ∈ r k, Set.indicator (s k ⁻¹' {v}) (fun ω' ↦ dual v (Y ω')) ω :=
      funext (hsum_ind k)
    refine ⟨heq ▸ integrable_finsetSum _ fun v _ ↦ hint_piece v, ?_⟩
    rw [heq, integral_finsetSum _ fun v _ ↦ hint_piece v]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [integral_indicator (hm _ (hs_fiber k v)), (dual v).integral_comp_comm hY_int.integrableOn,
      ← setIntegral_condExp hm hY_int (hs_fiber k v),
      setIntegral_congr_ae (hm _ (hs_fiber k v)) (hY_zero.mono fun ω hω _ ↦ hω),
      Pi.zero_def, integral_zero, map_zero]
  have hs_mem : ∀ k : ℕ, MemLp (s k) 2 μ := fun k ↦
    (hX_mem.norm.const_mul 2).mono' ((hs_sm k).mono hm).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ by
        simpa [Pi.mul_apply, Real.norm_of_nonneg (norm_nonneg (X ω))] using hs_bound k ω)
  have hs2 : ∀ k : ℕ, Integrable (fun ω ↦ ‖s k ω‖ ^ 2) μ := fun k ↦ by
    simpa using (hs_mem k).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hsY2 : ∀ k : ℕ, Integrable (fun ω ↦ ‖s k ω + Y ω‖ ^ 2) μ := fun k ↦ by
    simpa using ((hs_mem k).add hY_mem).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hk_ineq : ∀ k : ℕ,
      ∫ ω, ‖s k ω + Y ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖s k ω‖ ^ 2 ∂μ + D * ∫ ω, ‖Y ω‖ ^ 2 ∂μ := fun k ↦ by
    have hpt : ∀ ω : Ω,
        ‖s k ω + Y ω‖ ^ 2 ≤ ‖s k ω‖ ^ 2 + 2 * dual (s k ω) (Y ω) + D * ‖Y ω‖ ^ 2 := fun ω ↦
      IsTwoSmoothWith.norm_add_sq_le (D := D) (s k ω) (Y ω) (hdual_mem (s k ω))
    have hmono := integral_mono (hsY2 k)
      (((hs2 k).add ((hdual_int_zero k).1.const_mul 2)).add (hY2.const_mul D)) hpt
    have hint1 := integral_add ((hs2 k).add ((hdual_int_zero k).1.const_mul 2)) (hY2.const_mul D)
    have hint2 := integral_add (hs2 k) ((hdual_int_zero k).1.const_mul 2)
    dsimp only [Pi.add_apply] at hmono hint1 hint2
    rw [integral_const_mul, (hdual_int_zero k).2, mul_zero, add_zero] at hint2
    rw [hint2, integral_const_mul] at hint1
    linarith
  have htend_lhs : Tendsto (fun k : ℕ ↦ ∫ ω, ‖s k ω + Y ω‖ ^ 2 ∂μ) atTop
      (nhds (∫ ω, ‖X ω + Y ω‖ ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ 8 * ‖X ω‖ ^ 2 + 2 * ‖Y ω‖ ^ 2)
      (fun k ↦ (hsY2 k).aestronglyMeasurable) ((hX2.const_mul 8).add (hY2.const_mul 2))
      (fun k ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖s k ω + Y ω‖ ≤ 2 * ‖X ω‖ + ‖Y ω‖ :=
        (norm_add_le _ _).trans (add_le_add (hs_bound k ω) le_rfl)
      have hnn : 0 ≤ ‖s k ω + Y ω‖ := norm_nonneg _
      nlinarith [sq_nonneg (2 * ‖X ω‖ - ‖Y ω‖)]
    · exact ((hs_tend ω).add tendsto_const_nhds).norm.pow 2
  have htend_rhs : Tendsto (fun k : ℕ ↦ ∫ ω, ‖s k ω‖ ^ 2 ∂μ + D * ∫ ω, ‖Y ω‖ ^ 2 ∂μ) atTop
      (nhds (∫ ω, ‖X ω‖ ^ 2 ∂μ + D * ∫ ω, ‖Y ω‖ ^ 2 ∂μ)) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ 4 * ‖X ω‖ ^ 2)
      (fun k ↦ (hs2 k).aestronglyMeasurable) (hX2.const_mul 4)
      (fun k ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ (hs_tend ω).norm.pow 2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsb := hs_bound k ω
    nlinarith [norm_nonneg (s k ω), norm_nonneg (X ω)]
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hk_ineq)

private lemma integral_norm_martingale_sq_le {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} [IsTwoSmoothWith E D] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → E} {σ : ℝ} {n : ℕ} (hM_mart : Martingale M ℱ μ) (hM_zero : M 0 = 0)
    (hξ2_int : ∀ k < n, Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2) μ)
    (hsum2 : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2) :
    Integrable (fun ω ↦ ‖M n ω‖ ^ 2) μ ∧ ∫ ω, ‖M n ω‖ ^ 2 ∂μ ≤ D * σ ^ 2 := by
  have hD0 : 0 ≤ D := zero_le_one.trans (IsTwoSmoothWith.one_le_const E D)
  have hstep_ind : ∀ k ≤ n, Integrable (fun ω ↦ ‖M k ω‖ ^ 2) μ ∧
      ∫ ω, ‖M k ω‖ ^ 2 ∂μ ≤ D * ∑ j ∈ Finset.range k, ∫ ω, ‖M (j + 1) ω - M j ω‖ ^ 2 ∂μ := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [hM_zero, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, integral_zero,
        Finset.range_zero, Finset.sum_empty, mul_zero, le_refl]
      exact ⟨integrable_zero _ _ _, trivial⟩
    | succ k ih =>
      intro hkn
      have hk : k < n := Nat.lt_of_succ_le hkn
      obtain ⟨ih_int, ih_le⟩ := ih hk.le
      let ξk : Ω → E := fun ω ↦ M (k + 1) ω - M k ω
      have hξk_int : Integrable ξk μ := (hM_mart.integrable (k + 1)).sub (hM_mart.integrable k)
      have hξk_zero : μ[ξk | ℱ k] =ᵐ[μ] 0 := by
        have h1 := condExp_sub (hM_mart.integrable (k + 1)) (hM_mart.integrable k) (ℱ k)
        have h2 := hM_mart.condExp_ae_eq (Nat.le_succ k)
        have h3 := hM_mart.condExp_ae_eq (le_rfl : k ≤ k)
        filter_upwards [h1, h2, h3] with ω ha hb hc
        rw [Pi.sub_apply] at ha
        rw [Nat.succ_eq_add_one] at hb
        change μ[M (k + 1) - M k | ℱ k] ω = 0
        rw [ha, hb, hc, sub_self]
      have hMk_mem : MemLp (M k) 2 μ :=
        (integrable_norm_rpow_iff (hM_mart.integrable k).aestronglyMeasurable
          two_ne_zero ENNReal.ofNat_ne_top).mp (by simpa using ih_int)
      have hξk_mem : MemLp ξk 2 μ :=
        (integrable_norm_rpow_iff hξk_int.aestronglyMeasurable
          two_ne_zero ENNReal.ofNat_ne_top).mp (by simpa using hξ2_int k hk)
      have hMsucc_eq : M (k + 1) = fun ω ↦ M k ω + ξk ω := by ext ω; dsimp [ξk]; abel
      have hMsucc_int : Integrable (fun ω ↦ ‖M (k + 1) ω‖ ^ 2) μ := by
        rw [hMsucc_eq]
        simpa using (hMk_mem.add hξk_mem).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      have hadd := integral_norm_add_sq_le_of_condExp_zero (D := D) (ℱ.le k)
        (hM_mart.stronglyAdapted k) (hM_mart.integrable k) ih_int hξk_int (hξ2_int k hk) hξk_zero
      refine ⟨hMsucc_int, ?_⟩
      calc ∫ ω, ‖M (k + 1) ω‖ ^ 2 ∂μ
          = ∫ ω, ‖M k ω + ξk ω‖ ^ 2 ∂μ := by rw [hMsucc_eq]
        _ ≤ ∫ ω, ‖M k ω‖ ^ 2 ∂μ + D * ∫ ω, ‖ξk ω‖ ^ 2 ∂μ := hadd
        _ ≤ D * ∑ j ∈ Finset.range k, ∫ ω, ‖M (j + 1) ω - M j ω‖ ^ 2 ∂μ +
              D * ∫ ω, ‖ξk ω‖ ^ 2 ∂μ := add_le_add ih_le le_rfl
        _ = D * ∑ j ∈ Finset.range (k + 1), ∫ ω, ‖M (j + 1) ω - M j ω‖ ^ 2 ∂μ := by
              rw [Finset.sum_range_succ, mul_add]
  obtain ⟨hMn2, hMn_le⟩ := hstep_ind n le_rfl
  refine ⟨hMn2, hMn_le.trans ?_⟩
  have hsum_eq : ∑ j ∈ Finset.range n, ∫ ω, ‖M (j + 1) ω - M j ω‖ ^ 2 ∂μ =
      ∫ ω, (∑ j ∈ Finset.range n, μ[fun ω' ↦ ‖M (j + 1) ω' - M j ω'‖ ^ 2 | ℱ j] ω) ∂μ := by
    rw [integral_sum_range_aux n _ fun _ _ ↦ integrable_condExp]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_condExp (ℱ.le j)).symm
  have hsum_le : ∑ j ∈ Finset.range n, ∫ ω, ‖M (j + 1) ω - M j ω‖ ^ 2 ∂μ ≤ σ ^ 2 := by
    rw [hsum_eq]
    refine (integral_mono_ae (integrable_sum_range_aux n _ fun _ _ ↦ integrable_condExp)
      (integrable_const (σ ^ 2)) ?_).trans_eq (by rw [integral_const, probReal_univ, one_smul])
    filter_upwards [hsum2] with ω hω
    simpa only [Finset.sum_apply] using hω
  exact mul_le_mul_of_nonneg_left hsum_le hD0

lemma measureReal_gt_martingaleRunningMax_le_of_sq {Ω E : Type*}
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {D : ℝ} [IsTwoSmoothWith E D]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → E} {σ t : ℝ} {n : ℕ} (ht : 0 < t)
    (hM_mart : Martingale M ℱ μ) (hM_zero : M 0 = 0)
    (hξ2_int : ∀ k < n, Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2) μ)
    (hsum2 : ∑ k ∈ Finset.range n,
      μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2) :
    t ^ 2 * μ.real {ω | t < martingaleRunningMax M n ω} ≤ D * σ ^ 2 := by
  have hD0 : 0 ≤ D := zero_le_one.trans (IsTwoSmoothWith.one_le_const E D)
  obtain ⟨hMn2, hMn_le⟩ := integral_norm_martingale_sq_le (D := D) hM_mart hM_zero hξ2_int hsum2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : {ω | t < martingaleRunningMax M 0 ω} = ∅ := by
      ext ω; simp [martingaleRunningMax_zero, ht.not_gt]
    rw [hsub, measureReal_empty, mul_zero]
    positivity
  · let ε : NNReal := ⟨t, ht.le⟩
    let A : Set Ω := {ω | ∃ k ∈ Finset.Icc 1 n, (ε : ℝ) ≤ ‖M k ω‖}
    have hA_eq : A = ⋃ k ∈ Finset.Icc 1 n, {ω | (ε : ℝ) ≤ ‖M k ω‖} := by
      ext ω; simp [A]
    have hA_meas : MeasurableSet A := by
      rw [hA_eq]
      exact Finset.measurableSet_biUnion _ fun k _ ↦
        ((hM_mart.stronglyAdapted k).mono (ℱ.le k)).norm.measurable measurableSet_Ici
    have hsub : {ω | t < martingaleRunningMax M n ω} ⊆ A := by
      intro ω hω
      change t < martingaleRunningMax M n ω at hω
      simp only [martingaleRunningMax_def, show 1 ≤ n by omega, ↓reduceDIte,
        Finset.lt_sup'_iff] at hω
      rcases hω with ⟨k, hk, htk⟩
      exact ⟨k, hk, htk.le⟩
    have hdoob := (hM_mart.norm).mul_measure_exists_mem_le_le_setIntegral
      (fun _ _ ↦ norm_nonneg _) ε (F := Finset.Icc 1 n) (T := n)
      fun _ hk ↦ (Finset.mem_Icc.mp hk).2
    have hdoob_real : t * μ.real A ≤ ∫ ω in A, ‖M n ω‖ ∂μ := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdoob
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def] at h1
      have hint_nn : 0 ≤ ∫ ω in A, ‖M n ω‖ ∂μ :=
        setIntegral_nonneg hA_meas fun ω _ ↦ norm_nonneg _
      exact h1.trans_eq (ENNReal.toReal_ofReal hint_nn)
    have h2t : 2 * t ^ 2 * μ.real A ≤ ∫ ω in A, 2 * t * ‖M n ω‖ ∂μ := by
      rw [integral_const_mul]
      nlinarith
    have hquad_pt : ∀ ω, 2 * t * ‖M n ω‖ ≤ ‖M n ω‖ ^ 2 + t ^ 2 := fun ω ↦ by
      nlinarith [sq_nonneg (t - ‖M n ω‖)]
    have hquad_int : ∫ ω in A, 2 * t * ‖M n ω‖ ∂μ ≤
        ∫ ω in A, (‖M n ω‖ ^ 2 + t ^ 2) ∂μ :=
      setIntegral_mono_on ((hM_mart.integrable n).norm.const_mul (2 * t)).integrableOn
        (hMn2.add (integrable_const (t ^ 2))).integrableOn hA_meas (fun _ _ ↦ hquad_pt _)
    have hsplit : ∫ ω in A, (‖M n ω‖ ^ 2 + t ^ 2) ∂μ =
        ∫ ω in A, ‖M n ω‖ ^ 2 ∂μ + t ^ 2 * μ.real A := by
      rw [integral_add hMn2.integrableOn (integrable_const (t ^ 2)).integrableOn,
        setIntegral_const, smul_eq_mul, mul_comm]
    have hset_le : ∫ ω in A, ‖M n ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖M n ω‖ ^ 2 ∂μ :=
      setIntegral_le_integral hMn2 (ae_of_all _ fun _ ↦ sq_nonneg _)
    have hA_le : t ^ 2 * μ.real A ≤ D * σ ^ 2 := by linarith
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg t)).trans hA_le

lemma exp_sub_one_sub_le_div_sq_mul {r L t : ℝ} (hr0 : 0 ≤ r) (hrL : r ≤ L)
    (hL : 0 < L) (ht : 0 ≤ t) :
    Real.exp (t * r) - 1 - t * r ≤ (r ^ 2 / L ^ 2) * (Real.exp (t * L) - 1 - t * L) := by
  let series : ℝ → ℕ → ℝ := fun x m ↦ x ^ (m + 2) / (Nat.factorial (m + 2) : ℝ)
  have hrep : ∀ x : ℝ, Real.exp x - 1 - x = ∑' m : ℕ, series x m := fun x ↦ by
    have hsum : Summable (fun k : ℕ ↦ x ^ k / (Nat.factorial k : ℝ)) :=
      Real.summable_pow_div_factorial x
    have hexp_eq : Real.exp x = ∑' k : ℕ, x ^ k / (Nat.factorial k : ℝ) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq.symm
    have hsplit := hsum.sum_add_tsum_nat_add 2
    have hhead : ∑ k ∈ Finset.range 2, x ^ k / (Nat.factorial k : ℝ) = 1 + x := by
      simp [Finset.sum_range_succ, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one]
    rw [hexp_eq, ← hsplit, hhead]
    dsimp only [series]
    ring_nf
  have hsum_L : Summable (series (t * L)) :=
    (Real.summable_pow_div_factorial (t * L)).comp_injective (fun _ _ h ↦ by omega)
  have hsum_r : Summable (series (t * r)) :=
    (Real.summable_pow_div_factorial (t * r)).comp_injective (fun _ _ h ↦ by omega)
  have hterm_le : ∀ m : ℕ, series (t * r) m ≤ (r ^ 2 / L ^ 2) * series (t * L) m := fun m ↦ by
    dsimp only [series]
    have hpow : (t * r) ^ (m + 2) ≤ (r ^ 2 / L ^ 2) * (t * L) ^ (m + 2) := by
      have h1 : (t * r) ^ (m + 2) = (t * r) ^ 2 * (t * r) ^ m := by ring
      have h2 : (r ^ 2 / L ^ 2) * (t * L) ^ (m + 2) = (t * r) ^ 2 * (t * L) ^ m := by
        field_simp [hL.ne']; ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg ht hr0) (mul_le_mul_of_nonneg_left hrL ht) m) (sq_nonneg _)
    have hfact : 0 ≤ (Nat.factorial (m + 2) : ℝ) := Nat.cast_nonneg _
    simpa only [mul_div_assoc'] using div_le_div_of_nonneg_right hpow hfact
  rw [hrep (t * r), hrep (t * L), ← tsum_mul_left]
  exact hsum_r.tsum_le_tsum hterm_le (hsum_L.mul_left _)

lemma two_rpow_sub_two_le {q : ℝ} (hq2 : 2 ≤ q) (hq3 : q ≤ 3) :
    (2 : ℝ) ^ (q - 2) ≤ q - 1 := by
  have hrew : (2 : ℝ) ^ (q - 2) = Real.exp ((q - 2) * Real.log 2) := by
    rw [Real.rpow_def_of_pos two_pos _, mul_comm]
  let θ : ℝ := q - 2
  have hθ0 : 0 ≤ θ := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
    (by linarith : 0 ≤ 1 - θ) hθ0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, Real.exp_log two_pos] at hconv
  rw [hrew]
  exact hconv.trans_eq (by dsimp [θ]; ring)

private lemma exp_lt_affine_on_Icc {k a b C₀ C₁ x : ℝ} (hx : x ∈ Set.Icc a b) (hk : k ≠ 0)
    (ha : Real.exp (k * a) < C₀ + C₁ * a) (hb : Real.exp (k * b) < C₀ + C₁ * b) :
    Real.exp (k * x) < C₀ + C₁ * x := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with rfl | hab
  · have hxa : x = a := le_antisymm hx.2 hx.1
    simpa [hxa] using ha
  · let θ : ℝ := (x - a) / (b - a)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le
    have h1θ0 : 0 ≤ 1 - θ :=
      sub_nonneg.mpr ((div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hx.2 a))
    have hsum : (1 - θ) + θ = 1 := by ring
    have hkx : k * x = (1 - θ) * (k * a) + θ * (k * b) := by
      dsimp [θ]; field_simp [(sub_pos.mpr hab).ne']; ring
    have hconv := convexOn_exp.2 (Set.mem_univ (k * a)) (Set.mem_univ (k * b)) h1θ0 hθ0 hsum
    simp only [smul_eq_mul] at hconv
    rw [← hkx] at hconv
    have hlt : (1 - θ) * Real.exp (k * a) + θ * Real.exp (k * b) <
        (1 - θ) * (C₀ + C₁ * a) + θ * (C₀ + C₁ * b) := by
      rcases eq_or_lt_of_le hθ0 with h0 | hθpos
      · rw [← h0, zero_mul, add_zero, zero_mul, add_zero, sub_zero, one_mul, one_mul]; exact ha
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha.le h1θ0)
          (mul_lt_mul_of_pos_left hb hθpos)
    refine hconv.trans_lt (hlt.trans_eq ?_)
    dsimp [θ]; field_simp [(sub_pos.mpr hab).ne']; ring

private lemma exp_div_lt_of_pow_lt {p q : ℕ} {B : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    (hp : (27183 / 10000 : ℝ) ^ p < B ^ q) : Real.exp ((p : ℝ) / q) < B := by
  have h1 : Real.exp ((p : ℝ) / q) ^ q = Real.exp p := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp [Nat.cast_ne_zero.mpr hq.ne']
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · simp only [Nat.cast_zero, zero_div, Real.exp_zero, pow_zero] at hp ⊢
    have hpow : (1 : ℝ) ^ q < B ^ q := by simpa using hp
    exact lt_of_pow_lt_pow_left₀ q hB hpow
  · have he : Real.exp 1 < 27183 / 10000 := Real.exp_one_lt_d9.trans (by norm_num)
    have h2 : Real.exp (p : ℕ) < (27183 / 10000 : ℝ) ^ p := by
      rw [← mul_one (p : ℝ), Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he (Real.exp_pos _).le hp_pos.ne'
    have hlt : Real.exp ((p : ℝ) / q) ^ q < B ^ q := by linarith
    exact lt_of_pow_lt_pow_left₀ q hB hlt

private lemma exp_ge_div_of_pow_le {p q : ℕ} {B : ℝ} (hq : 0 < q)
    (hp : B ^ q ≤ (27182 / 10000 : ℝ) ^ p) : B ≤ Real.exp ((p : ℝ) / q) := by
  have h1 : Real.exp ((p : ℝ) / q) ^ q = Real.exp p := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp [Nat.cast_ne_zero.mpr hq.ne']
  have he : (27182 / 10000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (27182 / 10000 : ℝ) ^ p ≤ Real.exp (p : ℕ) := by
    rw [← mul_one (p : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he p
  have hle : B ^ q ≤ Real.exp ((p : ℝ) / q) ^ q := by linarith
  exact le_of_pow_le_pow_left₀ hq.ne' (Real.exp_pos _).le hle

lemma four_mul_lt_exp_imp_two_lt {x : ℝ} (hx0 : Real.log 2 < x) (hx : 4 * x < Real.exp x) :
    2 < x := by
  by_contra hle
  push Not at hle
  have hexp_lt : Real.exp x < 4 * x := by
    have hlog2 : Real.exp (1 * Real.log 2) < 0 + 4 * Real.log 2 := by
      rw [one_mul, Real.exp_log two_pos, zero_add]
      linarith [Real.log_two_gt_d9]
    have h2 : Real.exp (1 * 2) < 0 + 4 * 2 := by
      rw [one_mul, zero_add]
      have h := exp_div_lt_of_pow_lt (p := 2) (q := 1) (B := 8) one_pos (by norm_num)
        (by norm_num)
      linarith
    simpa only [one_mul, zero_add] using
      exp_lt_affine_on_Icc ⟨hx0.le, hle⟩ one_ne_zero hlog2 h2
  linarith

private lemma inv_diff_pen {a xhat : ℝ} (ha0 : 0 < a) (hax : 0 < a - 1 / (6 * xhat))
    (hx : 0 < xhat) :
    xhat / (2 * (a - 1 / (6 * xhat))) - xhat / (2 * a) = 1 / (12 * a * (a - 1 / (6 * xhat))) := by
  let u := a - 1 / (6 * xhat)
  have hu : u ≠ 0 := hax.ne'
  have hau : a - u = 1 / (6 * xhat) := by dsimp [u]; ring
  calc xhat / (2 * u) - xhat / (2 * a)
      = xhat * (a - u) / (2 * a * u) := by field_simp [ha0.ne', hu]
    _ = xhat * (1 / (6 * xhat)) / (2 * a * u) := by rw [hau]
    _ = 1 / (12 * a * u) := by field_simp [ha0.ne', hu, hx.ne']; ring

private lemma sben_diff_pen {b xhat : ℝ} (hb0 : 0 < b) (hbx : 0 < b - 1 / (6 * xhat))
    (hx : 0 < xhat) :
    (51 / 100) * xhat / (b - 1 / (6 * xhat)) - (51 / 100) * xhat / b =
      (51 / 600) / (b * (b - 1 / (6 * xhat))) := by
  let u := b - 1 / (6 * xhat)
  have hu : u ≠ 0 := hbx.ne'
  have hbu : b - u = 1 / (6 * xhat) := by dsimp [u]; ring
  calc (51 / 100) * xhat / u - (51 / 100) * xhat / b
      = (51 / 100) * xhat * (b - u) / (b * u) := by field_simp [hb0.ne', hu]
    _ = (51 / 100) * xhat * (1 / (6 * xhat)) / (b * u) := by rw [hbu]
    _ = (51 / 600) / (b * u) := by field_simp [hb0.ne', hu, hx.ne']; ring

private lemma hx_interval_lt {A_min rhs_c x_lo x_tgt xhat : ℝ} {p1 q1 p2 q2 : ℕ}
    (hx_pos : 0 < xhat) (hx_lo_pos : 0 < x_lo) (hx_tgt_pos : 0 < x_tgt)
    (hlo : x_lo < xhat) (hAmin : 0 < A_min) (hrhs : 0 < rhs_c)
    (hq1 : 0 < q1) (hq2 : 0 < q2)
    (hlog1 : Real.log (xhat * rhs_c) < xhat / (2 * A_min))
    (hle1 : x_lo / (2 * A_min) ≤ (p1 : ℝ) / q1)
    (hpow1 : (27183 / 10000 : ℝ) ^ p1 < (rhs_c * x_lo) ^ q1)
    (hle2 : x_tgt / (2 * A_min) ≤ (p2 : ℝ) / q2)
    (hpow2 : (27183 / 10000 : ℝ) ^ p2 < (rhs_c * x_tgt) ^ q2) :
    x_tgt < xhat := by
  by_contra hle; push Not at hle
  have hineq : rhs_c * xhat < Real.exp ((1 / (2 * A_min)) * xhat) := by
    rw [← Real.exp_lt_exp, Real.exp_log (mul_pos hx_pos hrhs)] at hlog1
    calc rhs_c * xhat = xhat * rhs_c := mul_comm _ _
      _ < Real.exp (xhat / (2 * A_min)) := hlog1
      _ = Real.exp ((1 / (2 * A_min)) * xhat) := by ring_nf
  have h1 : Real.exp ((1 / (2 * A_min)) * x_lo) < 0 + rhs_c * x_lo := by
    rw [zero_add, show (1 / (2 * A_min)) * x_lo = x_lo / (2 * A_min) by ring]
    exact (Real.exp_le_exp.mpr hle1).trans_lt
      (exp_div_lt_of_pow_lt hq1 (mul_pos hrhs hx_lo_pos).le hpow1)
  have h2 : Real.exp ((1 / (2 * A_min)) * x_tgt) < 0 + rhs_c * x_tgt := by
    rw [zero_add, show (1 / (2 * A_min)) * x_tgt = x_tgt / (2 * A_min) by ring]
    exact (Real.exp_le_exp.mpr hle2).trans_lt
      (exp_div_lt_of_pow_lt hq2 (mul_pos hrhs hx_tgt_pos).le hpow2)
  have hlt := exp_lt_affine_on_Icc ⟨hlo.le, hle⟩
    (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hAmin.ne')) h1 h2
  linarith

private lemma case1_core {D xhat y y_lo p_ub exp_p : ℝ}
    (hx_pos : 0 < xhat) (hy0 : 0 < y) (h1x33 : 1 / (6 * xhat) ≤ 1 / 33)
    (hlogD_lb_s1 : xhat - xhat / (2 * (149 / 150 - 1 / (6 * xhat) + (4 / 5) * y)) -
      Real.log 20 < Real.log D)
    (hy_lo0 : 0 ≤ y_lo) (hy_lo : y_lo ≤ y)
    (hpub : 1 / (12 * (149 / 150 + (4 / 5) * y_lo) * (149 / 150 - 1 / 33 + (4 / 5) * y_lo)) +
      (51 / 600) / ((31 / 30 + y_lo) * (31 / 30 - 1 / 33 + y_lo)) ≤ p_ub)
    (hexp_p_ub : Real.exp p_ub ≤ exp_p)
    (hmain : 2000 * exp_p ≤
      Real.exp ((1 - 1 / (2 * (149 / 150 + (4 / 5) * y_lo)) -
        (51 / 100) / (31 / 30 + y_lo)) * xhat) * (xhat / y) ^ 2) :
    (51 / 100) * xhat / (31 / 30 - 1 / (6 * xhat) + y) ≤
      Real.log D + 2 * Real.log (xhat / y) - Real.log 100 := by
  have ha1 : 0 < 149 / 150 + (4 / 5) * y - 1 / (6 * xhat) := by linarith
  have hb1 : 0 < 31 / 30 + y - 1 / (6 * xhat) := by linarith
  have hpen_eq :
      xhat / (2 * (149 / 150 - 1 / (6 * xhat) + (4 / 5) * y)) -
        xhat / (2 * (149 / 150 + (4 / 5) * y)) +
        ((51 / 100) * xhat / (31 / 30 - 1 / (6 * xhat) + y) -
          (51 / 100) * xhat / (31 / 30 + y)) =
      1 / (12 * (149 / 150 + (4 / 5) * y) * (149 / 150 - 1 / (6 * xhat) + (4 / 5) * y)) +
        (51 / 600) / ((31 / 30 + y) * (31 / 30 - 1 / (6 * xhat) + y)) := by
    have h1 := inv_diff_pen (by positivity) ha1 hx_pos
    have h2 := sben_diff_pen (by positivity) hb1 hx_pos
    rw [show 149 / 150 - 1 / (6 * xhat) + (4 / 5) * y =
      149 / 150 + (4 / 5) * y - 1 / (6 * xhat) by ring,
      show 31 / 30 - 1 / (6 * xhat) + y = 31 / 30 + y - 1 / (6 * xhat) by ring]
    linarith
  have hp_ub_le : xhat / (2 * (149 / 150 - 1 / (6 * xhat) + (4 / 5) * y)) -
      xhat / (2 * (149 / 150 + (4 / 5) * y)) +
      ((51 / 100) * xhat / (31 / 30 - 1 / (6 * xhat) + y) -
        (51 / 100) * xhat / (31 / 30 + y)) ≤ p_ub := by
    rw [hpen_eq]
    have ha_pos : 0 < 149 / 150 - 1 / 33 + (4 / 5) * y_lo := by linarith
    have hb_pos : 0 < 31 / 30 - 1 / 33 + y_lo := by linarith
    have ha_y : 0 < 149 / 150 - 1 / (6 * xhat) + (4 / 5) * y := by linarith
    have hb_y : 0 < 31 / 30 - 1 / (6 * xhat) + y := by linarith
    have h1 : 1 / (12 * (149 / 150 + (4 / 5) * y) *
        (149 / 150 - 1 / (6 * xhat) + (4 / 5) * y)) ≤
        1 / (12 * (149 / 150 + (4 / 5) * y_lo) * (149 / 150 - 1 / 33 + (4 / 5) * y_lo)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul (by linarith) (by linarith) ha_pos.le (by positivity))
    have h2 : (51 / 600) / ((31 / 30 + y) * (31 / 30 - 1 / (6 * xhat) + y)) ≤
        (51 / 600) / ((31 / 30 + y_lo) * (31 / 30 - 1 / 33 + y_lo)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul (by linarith) (by linarith) hb_pos.le (by positivity))
    linarith
  have hK_le : 1 - 1 / (2 * (149 / 150 + (4 / 5) * y_lo)) - (51 / 100) / (31 / 30 + y_lo) ≤
      1 - 1 / (2 * (149 / 150 + (4 / 5) * y)) - (51 / 100) / (31 / 30 + y) := by
    have h1 : 1 / (2 * (149 / 150 + (4 / 5) * y)) ≤
        1 / (2 * (149 / 150 + (4 / 5) * y_lo)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : (51 / 100) / (31 / 30 + y) ≤ (51 / 100) / (31 / 30 + y_lo) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hmain' : 2000 * Real.exp (xhat / (2 * (149 / 150 - 1 / (6 * xhat) + (4 / 5) * y)) -
      xhat / (2 * (149 / 150 + (4 / 5) * y)) +
      ((51 / 100) * xhat / (31 / 30 - 1 / (6 * xhat) + y) -
        (51 / 100) * xhat / (31 / 30 + y))) ≤
      Real.exp ((1 - 1 / (2 * (149 / 150 + (4 / 5) * y)) -
        (51 / 100) / (31 / 30 + y)) * xhat) * (xhat / y) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr hp_ub_le).trans hexp_p_ub) (by norm_num)).trans
      (hmain.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK_le hx_pos.le)) (sq_nonneg _)))
  have hlog := Real.log_le_log (by positivity) hmain'
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (Real.exp_pos _).ne' (pow_pos (div_pos hx_pos hy0) 2).ne',
    Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  have hlog2000 : Real.log 2000 = Real.log 20 + Real.log 100 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hrew : (1 - 1 / (2 * (149 / 150 + (4 / 5) * y)) - (51 / 100) / (31 / 30 + y)) * xhat =
      xhat - xhat / (2 * (149 / 150 + (4 / 5) * y)) - (51 / 100) * xhat / (31 / 30 + y) := by
    ring
  rw [hrew, hlog2000] at hlog
  linarith

private lemma case1_step {D xhat y y_lo y_hi x_tgt p_ub B_k exp_p : ℝ}
    {p1 q1 p2 q2 pk qk rp rq : ℕ}
    (hx_pos : 0 < xhat) (hy0 : 0 < y) (hx55 : 11 / 2 < xhat) (h1x33 : 1 / (6 * xhat) ≤ 1 / 33)
    (hlogD_ub : Real.log D < xhat - Real.log (4 * xhat) - 2 * Real.log (1 + (41 / 30) / y))
    (hlogD_lb_s1 : xhat - xhat / (2 * (149 / 150 - 1 / (6 * xhat) + (4 / 5) * y)) -
      Real.log 20 < Real.log D)
    (hy_lo0 : 0 ≤ y_lo) (hy_lo : y_lo ≤ y) (hy_hi : y ≤ y_hi)
    (hxtgt : 11 / 2 < x_tgt) (hq1 : 0 < q1) (hq2 : 0 < q2) (hqk : 0 < qk) (hrq : 0 < rq)
    (_hBk : 0 ≤ B_k) (hexp_nn : 0 ≤ exp_p)
    (hAmin_pos : 149 / 150 - 1 / (6 * (11 / 2)) + (4 / 5) * y_lo > 0)
    (hle1 : (11 / 2) / (2 * (149 / 150 - 1 / (6 * (11 / 2)) + (4 / 5) * y_lo)) ≤ (p1 : ℝ) / q1)
    (hpow1 : (27183 / 10000 : ℝ) ^ p1 < ((1 + (41 / 30) / y_hi) ^ 2 / 5 * (11 / 2)) ^ q1)
    (hle2 : x_tgt / (2 * (149 / 150 - 1 / (6 * (11 / 2)) + (4 / 5) * y_lo)) ≤ (p2 : ℝ) / q2)
    (hpow2 : (27183 / 10000 : ℝ) ^ p2 < ((1 + (41 / 30) / y_hi) ^ 2 / 5 * x_tgt) ^ q2)
    (hpub : 1 / (12 * (149 / 150 + (4 / 5) * y_lo) * (149 / 150 - 1 / 33 + (4 / 5) * y_lo)) +
      (51 / 600) / ((31 / 30 + y_lo) * (31 / 30 - 1 / 33 + y_lo)) ≤ p_ub)
    (hrpub : p_ub ≤ (rp : ℝ) / rq) (hexp_p : (27183 / 10000 : ℝ) ^ rp < exp_p ^ rq)
    (hpk : (pk : ℝ) / qk ≤ (1 - 1 / (2 * (149 / 150 + (4 / 5) * y_lo)) -
      (51 / 100) / (31 / 30 + y_lo)) * x_tgt)
    (hBkpow : B_k ^ qk ≤ (27182 / 10000 : ℝ) ^ pk)
    (hmain_cmp : 2000 * exp_p ≤ B_k * (x_tgt / y_hi) ^ 2) :
    (51 / 100) * xhat / (31 / 30 - 1 / (6 * xhat) + y) ≤
      Real.log D + 2 * Real.log (xhat / y) - Real.log 100 := by
  have hy_hi_pos : 0 < y_hi := hy0.trans_le hy_hi
  have hx_tgt_pos : 0 < x_tgt := by linarith
  have h1y_hi : 0 < 1 + (41 / 30) / y_hi := by positivity
  have h1y : 0 < 1 + (41 / 30) / y := by positivity
  have hrhs_pos : 0 < (1 + (41 / 30) / y_hi) ^ 2 / 5 := by positivity
  have hA_lo : 149 / 150 - 1 / (6 * (11 / 2)) + (4 / 5) * y_lo ≤
      149 / 150 - 1 / (6 * xhat) + (4 / 5) * y := by linarith
  have hA_pos : 0 < 149 / 150 - 1 / (6 * xhat) + (4 / 5) * y := hAmin_pos.trans_le hA_lo
  have hlog_x : Real.log (xhat * ((1 + (41 / 30) / y_hi) ^ 2 / 5)) <
      xhat / (2 * (149 / 150 - 1 / (6 * (11 / 2)) + (4 / 5) * y_lo)) := by
    rw [Real.log_mul hx_pos.ne' hrhs_pos.ne',
      Real.log_div (pow_pos h1y_hi 2).ne' (by norm_num), Real.log_pow]
    push_cast
    have h1 : Real.log (1 + (41 / 30) / y_hi) ≤ Real.log (1 + (41 / 30) / y) :=
      Real.log_le_log h1y_hi (by gcongr)
    have h2 : Real.log (4 * xhat) = Real.log 4 + Real.log xhat :=
      Real.log_mul (by norm_num) hx_pos.ne'
    have h3 : Real.log 20 - Real.log 4 = Real.log 5 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have h4 : xhat / (2 * (149 / 150 - 1 / (6 * xhat) + (4 / 5) * y)) ≤
        xhat / (2 * (149 / 150 - 1 / (6 * (11 / 2)) + (4 / 5) * y_lo)) :=
      div_le_div_of_nonneg_left hx_pos.le (mul_pos two_pos hAmin_pos) (by linarith)
    linarith
  have hx_lb : x_tgt < xhat := hx_interval_lt hx_pos (by norm_num) hx_tgt_pos hx55
    hAmin_pos hrhs_pos hq1 hq2 hlog_x hle1 hpow1 hle2 hpow2
  have hexp_p_ub : Real.exp p_ub ≤ exp_p :=
    (Real.exp_le_exp.mpr hrpub).trans (exp_div_lt_of_pow_lt hrq hexp_nn hexp_p).le
  refine case1_core hx_pos hy0 h1x33 hlogD_lb_s1 hy_lo0 hy_lo hpub hexp_p_ub ?_
  have hK0 : 0 ≤ 1 - 1 / (2 * (149 / 150 + (4 / 5) * y_lo)) - (51 / 100) / (31 / 30 + y_lo) := by
    have h1 : 1 / (2 * (149 / 150 + (4 / 5) * y_lo)) ≤ 75 / 149 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    have h2 : (51 / 100) / (31 / 30 + y_lo) ≤ 153 / 310 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hK_prod : (pk : ℝ) / qk ≤ (1 - 1 / (2 * (149 / 150 + (4 / 5) * y_lo)) -
      (51 / 100) / (31 / 30 + y_lo)) * xhat :=
    hpk.trans (mul_le_mul_of_nonneg_left hx_lb.le hK0)
  have hexp_B : B_k ≤ Real.exp ((1 - 1 / (2 * (149 / 150 + (4 / 5) * y_lo)) -
      (51 / 100) / (31 / 30 + y_lo)) * xhat) :=
    (exp_ge_div_of_pow_le hqk hBkpow).trans (Real.exp_le_exp.mpr hK_prod)
  have hrat_sq : (x_tgt / y_hi) ^ 2 ≤ (xhat / y) ^ 2 :=
    pow_le_pow_left₀ (div_pos hx_tgt_pos hy_hi_pos).le
      (div_le_div₀ hx_pos.le hx_lb.le hy0 hy_hi) 2
  exact hmain_cmp.trans (mul_le_mul hexp_B hrat_sq (by positivity) (Real.exp_pos _).le)

private lemma caseC_bennett_gap_le_half {q D xhat y : ℝ} (hD : 1 < D)
    (hx2 : 2 < xhat) (hy0 : 0 < y) (hy_half : y ≤ 1 / 2)
    (hc_ge : 41 / 30 ≤ fnConst q D) (hq_log2 : (q - 1) * Real.log 2 ≤ 2 * Real.log 2)
    (hlogD_ub : Real.log D < xhat - Real.log (4 * xhat) - 2 * Real.log (1 + (41 / 30) / y))
    (hdoob : Real.exp (-xhat) * (4 * D * xhat * (y + fnConst q D) ^ 2) < y ^ 2)
    (hrio1_fail :
      ¬ (0 < xhat - Real.log D - (q - 1) * Real.log 2 - Real.log 5 ∧
        xhat / (2 * (xhat - Real.log D - (q - 1) * Real.log 2 - Real.log 5)) ≤
          149 / 150 - 1 / (6 * xhat) + (4 / 5) * y)) :
    (51 / 100) * xhat / (31 / 30 - 1 / (6 * xhat) + y) ≤
      Real.log D + 2 * Real.log (xhat / y) - Real.log 100 := by
  have hx_pos : 0 < xhat := by linarith
  have hD_pos : 0 < D := by linarith
  have h55x : 55 * xhat < Real.exp xhat := by
    have hsq : (56 / 15 : ℝ) ^ 2 ≤ (1 + (41 / 30) / y) ^ 2 := by
      have h1 : 41 / 15 ≤ (41 / 30) / y := by rw [le_div_iff₀ hy0]; nlinarith
      nlinarith
    have hlog_ub : 4 * D * xhat * (1 + (41 / 30) / y) ^ 2 < Real.exp xhat := by
      have hmul := mul_lt_mul_of_pos_left hdoob (Real.exp_pos xhat)
      rw [← mul_assoc, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos xhat).ne', one_mul] at hmul
      have hrew : (1 + (41 / 30) / y) ^ 2 ≤ (y + fnConst q D) ^ 2 / y ^ 2 := by
        have : (y + 41 / 30) ^ 2 ≤ (y + fnConst q D) ^ 2 := by nlinarith
        rw [show (1 + (41 / 30) / y) ^ 2 = (y + 41 / 30) ^ 2 / y ^ 2 by field_simp [hy0.ne']]
        exact div_le_div_of_nonneg_right this (sq_nonneg y)
      calc 4 * D * xhat * (1 + (41 / 30) / y) ^ 2
          ≤ 4 * D * xhat * ((y + fnConst q D) ^ 2 / y ^ 2) :=
            mul_le_mul_of_nonneg_left hrew (by positivity)
        _ = (4 * D * xhat * (y + fnConst q D) ^ 2) / y ^ 2 := by ring
        _ < Real.exp xhat := by rw [div_lt_iff₀ (sq_pos_of_pos hy0)]; linarith
    have h55_le : (55 : ℝ) ≤ 4 * D * (56 / 15) ^ 2 := by nlinarith
    have hmul55 : 55 * xhat ≤ 4 * D * xhat * (1 + (41 / 30) / y) ^ 2 := by
      calc 55 * xhat ≤ 4 * D * (56 / 15) ^ 2 * xhat :=
            mul_le_mul_of_nonneg_right h55_le hx_pos.le
        _ = 4 * D * xhat * (56 / 15) ^ 2 := by ring
        _ ≤ 4 * D * xhat * (1 + (41 / 30) / y) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  have hx55 : 11 / 2 < xhat := by
    by_contra hle; push Not at hle
    have ha : Real.exp (1 * 2) < 0 + 55 * 2 := by
      rw [one_mul, zero_add]
      have h := exp_div_lt_of_pow_lt (p := 2) (q := 1) (B := 110) one_pos (by norm_num)
        (by norm_num)
      linarith
    have hb : Real.exp (1 * (11 / 2)) < 0 + 55 * (11 / 2) := by
      rw [one_mul, zero_add]
      have h := exp_div_lt_of_pow_lt (p := 11) (q := 2) (B := 605 / 2) two_pos
        (by norm_num) (by norm_num)
      linarith
    have hlt := exp_lt_affine_on_Icc ⟨hx2.le, hle⟩ one_ne_zero ha hb
    simp only [one_mul, zero_add] at hlt
    linarith
  have hs1_pos : 0 < xhat - Real.log D - (q - 1) * Real.log 2 - Real.log 5 := by
    by_contra hle; push Not at hle
    have hexp20 : Real.exp xhat ≤ 20 * D := by
      have h1 : xhat ≤ Real.log D + Real.log (2 ^ 2) + Real.log 5 := by
        rw [Real.log_pow]; push_cast; linarith
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_add, Real.exp_add, Real.exp_log hD_pos, Real.exp_log (by norm_num),
        Real.exp_log (by norm_num)] at h2
      linarith
    have h4D : 4 * D * xhat * (56 / 15) ^ 2 < 20 * D := by
      have h1 : (56 / 15 : ℝ) ^ 2 ≤ (y + fnConst q D) ^ 2 / y ^ 2 := by
        have : 41 / 15 ≤ (41 / 30) / y := by rw [le_div_iff₀ hy0]; nlinarith
        have h2 : (56 / 15 : ℝ) ≤ (y + fnConst q D) / y := by rw [le_div_iff₀ hy0]; nlinarith
        have hsq := pow_le_pow_left₀ (by norm_num) h2 2
        simpa only [div_pow] using hsq
      have hmul := mul_lt_mul_of_pos_left hdoob (Real.exp_pos xhat)
      rw [← mul_assoc, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos xhat).ne', one_mul] at hmul
      have hlt2 : 4 * D * xhat * ((y + fnConst q D) ^ 2 / y ^ 2) < Real.exp xhat := by
        rw [mul_div_assoc', div_lt_iff₀ (sq_pos_of_pos hy0)]; linarith
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_lt (hlt2.trans_le hexp20)
    nlinarith
  have hlogD_lb_s1 :
      xhat - xhat / (2 * (149 / 150 - 1 / (6 * xhat) + (4 / 5) * y)) - Real.log 20 <
        Real.log D := by
    rw [not_and, not_le] at hrio1_fail
    have hlt := hrio1_fail hs1_pos
    have hA_pos : 0 < 149 / 150 - 1 / (6 * xhat) + (4 / 5) * y := by
      have : 1 / (6 * xhat) < 1 / 30 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hs_lt : xhat - Real.log D - (q - 1) * Real.log 2 - Real.log 5 <
        xhat / (2 * (149 / 150 - 1 / (6 * xhat) + (4 / 5) * y)) := by
      have hprod : (149 / 150 - 1 / (6 * xhat) + (4 / 5) * y) *
          (2 * (xhat - Real.log D - (q - 1) * Real.log 2 - Real.log 5)) < xhat :=
        (lt_div_iff₀ (mul_pos two_pos hs1_pos)).mp hlt
      rw [lt_div_iff₀ (mul_pos two_pos hA_pos)]
      linarith
    have hlog20 : 2 * Real.log 2 + Real.log 5 = Real.log 20 := by
      rw [show (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; push_cast; rfl,
        ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith
  have h1x33 : 1 / (6 * xhat) ≤ 1 / 33 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  by_cases hy1 : y ≤ 15 / 100
  · exact case1_step hx_pos hy0 hx55 h1x33 hlogD_ub hlogD_lb_s1 (y_lo := 0) (y_hi := 15 / 100)
      (x_tgt := 17 / 2) (p_ub := 1 / 5) (B_k := 1) (exp_p := 11 / 9) (p1 := 3) (q1 := 1)
      (p2 := 5) (q2 := 1) (pk := 0) (qk := 1) (rp := 1) (rq := 5) le_rfl hy0.le hy1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · push Not at hy1
    by_cases hy2 : y ≤ 27 / 100
    · exact case1_step hx_pos hy0 hx55 h1x33 hlogD_ub hlogD_lb_s1 (y_lo := 15 / 100)
        (y_hi := 27 / 100) (x_tgt := 88 / 10) (p_ub := 1 / 6) (B_k := 271 / 100)
        (exp_p := 6 / 5) (p1 := 3) (q1 := 1) (p2 := 41) (q2 := 10) (pk := 1) (qk := 1)
        (rp := 1) (rq := 6) (by norm_num) hy1.le hy2 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · push Not at hy2
      by_cases hy3 : y ≤ 36 / 100
      · exact case1_step hx_pos hy0 hx55 h1x33 hlogD_ub hlogD_lb_s1 (y_lo := 27 / 100)
          (y_hi := 36 / 100) (x_tgt := 84 / 10) (p_ub := 1 / 9) (B_k := 495 / 100)
          (exp_p := 28 / 25) (p1 := 3) (q1 := 1) (p2 := 18) (q2 := 5) (pk := 8) (qk := 5)
          (rp := 1) (rq := 9) (by norm_num) hy2.le hy3 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      · push Not at hy3
        by_cases hy4 : y ≤ 43 / 100
        · exact case1_step hx_pos hy0 hx55 h1x33 hlogD_ub hlogD_lb_s1 (y_lo := 36 / 100)
            (y_hi := 43 / 100) (x_tgt := 8) (p_ub := 1 / 9) (B_k := 668 / 100)
            (exp_p := 28 / 25) (p1 := 5) (q1 := 2) (p2 := 13) (q2 := 4) (pk := 19) (qk := 10)
            (rp := 1) (rq := 9) (by norm_num) hy3.le hy4 (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
        · push Not at hy4
          by_cases hy5 : y ≤ 465 / 1000
          · exact case1_step hx_pos hy0 hx55 h1x33 hlogD_ub hlogD_lb_s1 (y_lo := 43 / 100)
              (y_hi := 465 / 1000) (x_tgt := 79 / 10) (p_ub := 1 / 9) (B_k := 816 / 100)
              (exp_p := 28 / 25) (p1 := 5) (q1 := 2) (p2 := 19) (q2 := 6) (pk := 21) (qk := 10)
              (rp := 1) (rq := 9) (by norm_num) hy4.le hy5 (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num)
          · push Not at hy5
            exact case1_step hx_pos hy0 hx55 h1x33 hlogD_ub hlogD_lb_s1 (y_lo := 465 / 1000)
              (y_hi := 1 / 2) (x_tgt := 785 / 100) (p_ub := 1 / 9) (B_k := 997 / 100)
              (exp_p := 28 / 25) (p1 := 5) (q1 := 2) (p2 := 3) (q2 := 1) (pk := 23) (qk := 10)
              (rp := 1) (rq := 9) (by norm_num) hy5.le hy_half (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma case2_core {D xhat y y_lo : ℝ} (hx_pos : 0 < xhat) (hy0 : 0 < y)
    (hy_half : 1 / 2 < y) (h1x33 : 1 / (6 * xhat) ≤ 1 / 33)
    (hlogD_lb_s0 : xhat - xhat / (2 * (5 / 6 - 1 / (6 * xhat) + (4 / 5) * y)) -
      2 * Real.log 2 < Real.log D)
    (hy_lo_half : 1 / 2 ≤ y_lo) (hy_lo : y_lo ≤ y)
    (hmain : 400 * Real.exp (1 / 6 : ℝ) ≤
      Real.exp ((1 - 1 / (2 * (5 / 6 + (4 / 5) * y_lo)) -
        (51 / 100) / (31 / 30 + y_lo)) * xhat) * (xhat / y) ^ 2) :
    (51 / 100) * xhat / (31 / 30 - 1 / (6 * xhat) + y) ≤
      Real.log D + 2 * Real.log (xhat / y) - Real.log 100 := by
  have ha1 : 0 < 5 / 6 + (4 / 5) * y - 1 / (6 * xhat) := by linarith
  have hb1 : 0 < 31 / 30 + y - 1 / (6 * xhat) := by linarith
  have hpen_eq :
      xhat / (2 * (5 / 6 - 1 / (6 * xhat) + (4 / 5) * y)) -
        xhat / (2 * (5 / 6 + (4 / 5) * y)) +
        ((51 / 100) * xhat / (31 / 30 - 1 / (6 * xhat) + y) -
          (51 / 100) * xhat / (31 / 30 + y)) =
      1 / (12 * (5 / 6 + (4 / 5) * y) * (5 / 6 - 1 / (6 * xhat) + (4 / 5) * y)) +
        (51 / 600) / ((31 / 30 + y) * (31 / 30 - 1 / (6 * xhat) + y)) := by
    have h1 := inv_diff_pen (by positivity) ha1 hx_pos
    have h2 := sben_diff_pen (by positivity) hb1 hx_pos
    rw [show 5 / 6 - 1 / (6 * xhat) + (4 / 5) * y = 5 / 6 + (4 / 5) * y - 1 / (6 * xhat) by ring,
      show 31 / 30 - 1 / (6 * xhat) + y = 31 / 30 + y - 1 / (6 * xhat) by ring]
    linarith
  have hpen_le_16 : xhat / (2 * (5 / 6 - 1 / (6 * xhat) + (4 / 5) * y)) -
      xhat / (2 * (5 / 6 + (4 / 5) * y)) +
      ((51 / 100) * xhat / (31 / 30 - 1 / (6 * xhat) + y) -
        (51 / 100) * xhat / (31 / 30 + y)) ≤ 1 / 6 := by
    rw [hpen_eq]
    have ha' : 0 < 5 / 6 - 1 / (6 * xhat) + (4 / 5) * y := by linarith
    have hb' : 0 < 31 / 30 - 1 / (6 * xhat) + y := by linarith
    have h1 : 1 / (12 * (5 / 6 + (4 / 5) * y) * (5 / 6 - 1 / (6 * xhat) + (4 / 5) * y)) ≤
        1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h2 : (51 / 600) / ((31 / 30 + y) * (31 / 30 - 1 / (6 * xhat) + y)) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hK_le : 1 - 1 / (2 * (5 / 6 + (4 / 5) * y_lo)) - (51 / 100) / (31 / 30 + y_lo) ≤
      1 - 1 / (2 * (5 / 6 + (4 / 5) * y)) - (51 / 100) / (31 / 30 + y) := by
    have h1 : 1 / (2 * (5 / 6 + (4 / 5) * y)) ≤ 1 / (2 * (5 / 6 + (4 / 5) * y_lo)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : (51 / 100) / (31 / 30 + y) ≤ (51 / 100) / (31 / 30 + y_lo) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hmain' : 400 * Real.exp (xhat / (2 * (5 / 6 - 1 / (6 * xhat) + (4 / 5) * y)) -
      xhat / (2 * (5 / 6 + (4 / 5) * y)) +
      ((51 / 100) * xhat / (31 / 30 - 1 / (6 * xhat) + y) -
        (51 / 100) * xhat / (31 / 30 + y))) ≤
      Real.exp ((1 - 1 / (2 * (5 / 6 + (4 / 5) * y)) -
        (51 / 100) / (31 / 30 + y)) * xhat) * (xhat / y) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpen_le_16)
      (by norm_num)).trans (hmain.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK_le hx_pos.le)) (sq_nonneg _)))
  have hlog := Real.log_le_log (by positivity) hmain'
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (Real.exp_pos _).ne' (pow_pos (div_pos hx_pos hy0) 2).ne',
    Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  have hlog400 : Real.log 400 = Real.log 4 + Real.log 100 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h2log2 : 2 * Real.log 2 = Real.log 4 := by
    rw [show (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; push_cast; rfl]
    norm_num
  have hrew : (1 - 1 / (2 * (5 / 6 + (4 / 5) * y)) - (51 / 100) / (31 / 30 + y)) * xhat =
      xhat - xhat / (2 * (5 / 6 + (4 / 5) * y)) - (51 / 100) * xhat / (31 / 30 + y) := by
    ring
  rw [hrew, hlog400] at hlog
  linarith

private lemma case2_step {D xhat y y_lo y_hi x_tgt B_k : ℝ} {p1 q1 p2 q2 pk qk : ℕ}
    (hx_pos : 0 < xhat) (hy0 : 0 < y) (hy_half : 1 / 2 < y) (hx55 : 11 / 2 < xhat)
    (h1x33 : 1 / (6 * xhat) ≤ 1 / 33)
    (hlogD_ub : Real.log D < xhat - Real.log (4 * xhat) - 2 * Real.log (1 + (41 / 30) / y))
    (hlogD_lb_s0 : xhat - xhat / (2 * (5 / 6 - 1 / (6 * xhat) + (4 / 5) * y)) -
      2 * Real.log 2 < Real.log D)
    (hy_lo_half : 1 / 2 ≤ y_lo) (hy_lo : y_lo ≤ y) (hy_hi : y ≤ y_hi)
    (hxtgt : 11 / 2 < x_tgt) (hq1 : 0 < q1) (hq2 : 0 < q2) (hqk : 0 < qk)
    (hAmin_pos : 5 / 6 - 1 / (6 * (11 / 2)) + (4 / 5) * y_lo > 0)
    (hle1 : (11 / 2) / (2 * (5 / 6 - 1 / (6 * (11 / 2)) + (4 / 5) * y_lo)) ≤ (p1 : ℝ) / q1)
    (hpow1 : (27183 / 10000 : ℝ) ^ p1 < ((1 + (41 / 30) / y_hi) ^ 2 * (11 / 2)) ^ q1)
    (hle2 : x_tgt / (2 * (5 / 6 - 1 / (6 * (11 / 2)) + (4 / 5) * y_lo)) ≤ (p2 : ℝ) / q2)
    (hpow2 : (27183 / 10000 : ℝ) ^ p2 < ((1 + (41 / 30) / y_hi) ^ 2 * x_tgt) ^ q2)
    (hpk : (pk : ℝ) / qk ≤ (1 - 1 / (2 * (5 / 6 + (4 / 5) * y_lo)) -
      (51 / 100) / (31 / 30 + y_lo)) * x_tgt)
    (hBkpow : B_k ^ qk ≤ (27182 / 10000 : ℝ) ^ pk)
    (hmain_cmp : 480 ≤ B_k * (x_tgt / y_hi) ^ 2) :
    (51 / 100) * xhat / (31 / 30 - 1 / (6 * xhat) + y) ≤
      Real.log D + 2 * Real.log (xhat / y) - Real.log 100 := by
  have hy_hi_pos : 0 < y_hi := hy0.trans_le hy_hi
  have hx_tgt_pos : 0 < x_tgt := by linarith
  have h1y_hi : 0 < 1 + (41 / 30) / y_hi := by positivity
  have h1y : 0 < 1 + (41 / 30) / y := by positivity
  have hrhs_pos : 0 < (1 + (41 / 30) / y_hi) ^ 2 := by positivity
  have hA_lo : 5 / 6 - 1 / (6 * (11 / 2)) + (4 / 5) * y_lo ≤
      5 / 6 - 1 / (6 * xhat) + (4 / 5) * y := by linarith
  have hA_pos : 0 < 5 / 6 - 1 / (6 * xhat) + (4 / 5) * y := hAmin_pos.trans_le hA_lo
  have hlog_x : Real.log (xhat * (1 + (41 / 30) / y_hi) ^ 2) <
      xhat / (2 * (5 / 6 - 1 / (6 * (11 / 2)) + (4 / 5) * y_lo)) := by
    rw [Real.log_mul hx_pos.ne' hrhs_pos.ne', Real.log_pow]
    push_cast
    have h1 : Real.log (1 + (41 / 30) / y_hi) ≤ Real.log (1 + (41 / 30) / y) :=
      Real.log_le_log h1y_hi (by gcongr)
    have h2 : Real.log (4 * xhat) = 2 * Real.log 2 + Real.log xhat := by
      rw [show (4 : ℝ) * xhat = 2 ^ 2 * xhat by ring,
        Real.log_mul (by norm_num) hx_pos.ne', Real.log_pow]
      push_cast; ring
    have h4 : xhat / (2 * (5 / 6 - 1 / (6 * xhat) + (4 / 5) * y)) ≤
        xhat / (2 * (5 / 6 - 1 / (6 * (11 / 2)) + (4 / 5) * y_lo)) :=
      div_le_div_of_nonneg_left hx_pos.le (mul_pos two_pos hAmin_pos) (by linarith)
    linarith
  have hx_lb : x_tgt < xhat := hx_interval_lt hx_pos (by norm_num) hx_tgt_pos hx55
    hAmin_pos hrhs_pos hq1 hq2 hlog_x hle1 hpow1 hle2 hpow2
  refine case2_core hx_pos hy0 hy_half h1x33 hlogD_lb_s0 hy_lo_half hy_lo ?_
  have hK0 : 0 ≤ 1 - 1 / (2 * (5 / 6 + (4 / 5) * y_lo)) - (51 / 100) / (31 / 30 + y_lo) := by
    have h1 : 1 / (2 * (5 / 6 + (4 / 5) * y_lo)) ≤ 1 / (2 * (5 / 6 + (4 / 5) * (1 / 2))) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : (51 / 100) / (31 / 30 + y_lo) ≤ (51 / 100) / (31 / 30 + (1 / 2)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hK_prod : (pk : ℝ) / qk ≤ (1 - 1 / (2 * (5 / 6 + (4 / 5) * y_lo)) -
      (51 / 100) / (31 / 30 + y_lo)) * xhat :=
    hpk.trans (mul_le_mul_of_nonneg_left hx_lb.le hK0)
  have hexp_B : B_k ≤ Real.exp ((1 - 1 / (2 * (5 / 6 + (4 / 5) * y_lo)) -
      (51 / 100) / (31 / 30 + y_lo)) * xhat) :=
    (exp_ge_div_of_pow_le hqk hBkpow).trans (Real.exp_le_exp.mpr hK_prod)
  have hrat_sq : (x_tgt / y_hi) ^ 2 ≤ (xhat / y) ^ 2 :=
    pow_le_pow_left₀ (div_pos hx_tgt_pos hy_hi_pos).le
      (div_le_div₀ hx_pos.le hx_lb.le hy0 hy_hi) 2
  have hexp_16 : Real.exp (1 / 6 : ℝ) < 6 / 5 := by
    simpa using exp_div_lt_of_pow_lt (p := 1) (q := 6) (B := 6 / 5)
      (by norm_num) (by norm_num) (by norm_num)
  have h480 : 400 * Real.exp (1 / 6 : ℝ) < 480 := by linarith
  exact h480.le.trans (hmain_cmp.trans (mul_le_mul hexp_B hrat_sq (by positivity)
    (Real.exp_pos _).le))

private lemma caseC_bennett_gap_gt_half {q D xhat y : ℝ} (hD : 1 < D)
    (hx2 : 2 < xhat) (hy0 : 0 < y) (hy_half : 1 / 2 < y) (hy_max : y < (D + Real.sqrt D) / 5)
    (hc_ge : 41 / 30 ≤ fnConst q D)
    (hs0_gt : Real.log xhat < xhat - Real.log D - (q - 1) * Real.log 2)
    (hs0_pos : 0 < xhat - Real.log D - (q - 1) * Real.log 2)
    (hq_log2 : (q - 1) * Real.log 2 ≤ 2 * Real.log 2)
    (hlogD_ub : Real.log D < xhat - Real.log (4 * xhat) - 2 * Real.log (1 + (41 / 30) / y))
    (hdoob : Real.exp (-xhat) * (4 * D * xhat * (y + fnConst q D) ^ 2) < y ^ 2)
    (hrio0_fail :
      ¬ (0 < xhat - Real.log D - (q - 1) * Real.log 2 ∧
        xhat / (2 * (xhat - Real.log D - (q - 1) * Real.log 2)) ≤
          5 / 6 - 1 / (6 * xhat) + (4 / 5) * y)) :
    (51 / 100) * xhat / (31 / 30 - 1 / (6 * xhat) + y) ≤
      Real.log D + 2 * Real.log (xhat / y) - Real.log 100 := by
  have hx_pos : 0 < xhat := by linarith
  have hlogD_lb_s0 :
      xhat - xhat / (2 * (5 / 6 - 1 / (6 * xhat) + (4 / 5) * y)) - 2 * Real.log 2 <
        Real.log D := by
    rw [not_and, not_le] at hrio0_fail
    have hlt := hrio0_fail hs0_pos
    have hA0_pos : 0 < 5 / 6 - 1 / (6 * xhat) + (4 / 5) * y := by
      have : 1 / (6 * xhat) < 1 / 12 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hs_lt : xhat - Real.log D - (q - 1) * Real.log 2 <
        xhat / (2 * (5 / 6 - 1 / (6 * xhat) + (4 / 5) * y)) := by
      have hprod : (5 / 6 - 1 / (6 * xhat) + (4 / 5) * y) *
          (2 * (xhat - Real.log D - (q - 1) * Real.log 2)) < xhat :=
        (lt_div_iff₀ (mul_pos two_pos hs0_pos)).mp hlt
      rw [lt_div_iff₀ (mul_pos two_pos hA0_pos)]
      linarith
    linarith
  have hD_ge_y : (5 / 2 : ℝ) * y < D := by
    have hsq : Real.sqrt D ≤ D := sqrt_le_self_of_one_le hD.le
    linarith
  have h54x : (164 / 3 : ℝ) * xhat < Real.exp xhat := by
    have h1 : (82 / 15 : ℝ) * y ≤ (y + fnConst q D) ^ 2 := by
      nlinarith [sq_nonneg (y - 41 / 30)]
    have hmul := mul_lt_mul_of_pos_left hdoob (Real.exp_pos xhat)
    rw [← mul_assoc, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos xhat).ne', one_mul] at hmul
    have h2 : (164 / 3 : ℝ) * xhat * y ^ 2 ≤ 4 * D * xhat * (y + fnConst q D) ^ 2 := by
      have h3 : 4 * ((5 / 2 : ℝ) * y) * xhat * ((82 / 15 : ℝ) * y) ≤
          4 * D * xhat * (y + fnConst q D) ^ 2 :=
        mul_le_mul (by nlinarith) h1 (by positivity) (by positivity)
      linarith [show 4 * ((5 / 2 : ℝ) * y) * xhat * ((82 / 15 : ℝ) * y) =
        (164 / 3 : ℝ) * xhat * y ^ 2 by ring]
    nlinarith [sq_pos_of_pos hy0]
  have hx55 : 11 / 2 < xhat := by
    by_contra hle; push Not at hle
    have ha : Real.exp (1 * 2) < 0 + (164 / 3) * 2 := by
      rw [one_mul, zero_add]
      have h := exp_div_lt_of_pow_lt (p := 2) (q := 1) (B := 328 / 3) one_pos
        (by norm_num) (by norm_num)
      linarith
    have hb : Real.exp (1 * (11 / 2)) < 0 + (164 / 3) * (11 / 2) := by
      rw [one_mul, zero_add]
      have h := exp_div_lt_of_pow_lt (p := 11) (q := 2) (B := 902 / 3) two_pos
        (by norm_num) (by norm_num)
      linarith
    have hlt := exp_lt_affine_on_Icc ⟨hx2.le, hle⟩ one_ne_zero ha hb
    simp only [one_mul, zero_add] at hlt
    linarith
  have h1x33 : 1 / (6 * xhat) ≤ 1 / 33 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  by_cases hy065 : y ≤ 65 / 100
  · exact case2_step hx_pos hy0 hy_half hx55 h1x33 hlogD_ub hlogD_lb_s0
      (y_lo := 1 / 2) (y_hi := 65 / 100) (x_tgt := 76 / 10) (B_k := 668 / 100)
      (p1 := 3) (q1 := 1) (p2 := 4) (q2 := 1) (pk := 19) (qk := 10) le_rfl hy_half.le hy065
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · push Not at hy065
    by_cases hy08 : y ≤ 8 / 10
    · exact case2_step hx_pos hy0 hy_half hx55 h1x33 hlogD_ub hlogD_lb_s0
        (y_lo := 65 / 100) (y_hi := 8 / 10) (x_tgt := 75 / 10) (B_k := 1102 / 100)
        (p1 := 3) (q1 := 1) (p2 := 3) (q2 := 1) (pk := 24) (qk := 10) (by norm_num) hy065.le
        hy08 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · push Not at hy08
      by_cases hy12 : y ≤ 12 / 10
      · exact case2_step hx_pos hy0 hy_half hx55 h1x33 hlogD_ub hlogD_lb_s0
          (y_lo := 8 / 10) (y_hi := 12 / 10) (x_tgt := 8) (B_k := 2008 / 100)
          (p1 := 2) (q1 := 1) (p2 := 3) (q2 := 1) (pk := 3) (qk := 1) (by norm_num) hy08.le
          hy12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · push Not at hy12
        by_cases hy20 : y ≤ 2
        · exact case2_step hx_pos hy0 hy_half hx55 h1x33 hlogD_ub hlogD_lb_s0
            (y_lo := 12 / 10) (y_hi := 2) (x_tgt := 9) (B_k := 8144 / 100)
            (p1 := 2) (q1 := 1) (p2 := 3) (q2 := 1) (pk := 22) (qk := 5) (by norm_num) hy12.le
            hy20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · push Not at hy20
          by_cases hy41 : y ≤ 41 / 10
          · exact case2_step hx_pos hy0 hy_half hx55 h1x33 hlogD_ub hlogD_lb_s0
              (y_lo := 2) (y_hi := 41 / 10) (x_tgt := 21 / 2) (B_k := 66501 / 100)
              (p1 := 2) (q1 := 1) (p2 := 5) (q2 := 2) (pk := 13) (qk := 2) (by norm_num)
              hy20.le hy41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num)
          · push Not at hy41
            have hlog55 : (17 / 10 : ℝ) ≤ Real.log (11 / 2) := by
              rw [Real.le_log_iff_exp_le (by norm_num)]
              have h := exp_div_lt_of_pow_lt (p := 17) (q := 10) (B := 11 / 2)
                (by norm_num) (by norm_num) (by norm_num)
              exact le_of_lt (by simpa using h)
            have hlogx_ge : (17 / 10 : ℝ) ≤ Real.log xhat :=
              hlog55.trans (Real.log_le_log (by norm_num) hx55.le)
            have hlogx_pos : 0 < Real.log xhat := by linarith
            have hx_div_y : (4 / 5 : ℝ) * y < xhat / (2 * Real.log xhat) := by
              rw [not_and, not_le] at hrio0_fail
              have hlt := hrio0_fail hs0_pos
              have hfrac : xhat / (2 * (xhat - Real.log D - (q - 1) * Real.log 2)) <
                  xhat / (2 * Real.log xhat) :=
                div_lt_div_of_pos_left hx_pos (by positivity) (by linarith)
              linarith
            have hprod_lt : (8 / 5 : ℝ) * y * Real.log xhat < xhat := by
              calc (8 / 5 : ℝ) * y * Real.log xhat
                  = 2 * ((4 / 5) * y) * Real.log xhat := by ring
                _ < 2 * (xhat / (2 * Real.log xhat)) * Real.log xhat := by gcongr
                _ = xhat := by field_simp [hlogx_pos.ne']
            have hx11 : (11 : ℝ) < xhat := by
              have h2 : (11 : ℝ) ≤ (8 / 5 : ℝ) * y * Real.log xhat := by nlinarith
              linarith
            have hxy_ge : (272 / 100 : ℝ) ≤ xhat / y := by
              have h1 : (8 / 5 : ℝ) * Real.log xhat < xhat / y := by
                rw [lt_div_iff₀ hy0]; linarith
              exact (by linarith : (272 / 100 : ℝ) ≤ (8 / 5) * (17 / 10)).trans
                ((mul_le_mul_of_nonneg_left hlogx_ge (by norm_num)).trans h1.le)
            refine case2_core hx_pos hy0 hy_half h1x33 hlogD_lb_s0 (y_lo := 8 / 10)
              (by norm_num) (by linarith) ?_
            have hK08 : (38 / 100 : ℝ) ≤
                1 - 1 / (2 * (5 / 6 + (4 / 5) * (8 / 10 : ℝ))) -
                  (51 / 100) / (31 / 30 + (8 / 10 : ℝ)) := by norm_num
            have hK_prod : (209 / 50 : ℝ) ≤
                (1 - 1 / (2 * (5 / 6 + (4 / 5) * (8 / 10 : ℝ))) -
                  (51 / 100) / (31 / 30 + (8 / 10 : ℝ))) * xhat := by
              have h1 : (209 / 50 : ℝ) ≤ (38 / 100) * 11 := by norm_num
              have h2 : (38 / 100 : ℝ) * 11 ≤
                  (1 - 1 / (2 * (5 / 6 + (4 / 5) * (8 / 10 : ℝ))) -
                    (51 / 100) / (31 / 30 + (8 / 10 : ℝ))) * xhat :=
                mul_le_mul hK08 hx11.le (by norm_num) (by norm_num)
              linarith
            have h65 : (65 : ℝ) ≤ Real.exp ((209 : ℝ) / 50) := by
              have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              have he2 : (209 / 200 : ℝ) ≤ Real.exp (9 / 200) := by
                linarith [Real.add_one_lt_exp (by norm_num : (9 / 200 : ℝ) ≠ 0)]
              have hprod : (2718 / 1000 : ℝ) * (209 / 200) ≤ Real.exp (209 / 200) := by
                calc (2718 / 1000 : ℝ) * (209 / 200)
                    ≤ Real.exp 1 * Real.exp (9 / 200) :=
                      mul_le_mul he1 he2 (by norm_num) (Real.exp_pos _).le
                  _ = Real.exp (1 + 9 / 200) := (Real.exp_add _ _).symm
                  _ = Real.exp (209 / 200) := by norm_num
              have hpow4 := pow_le_pow_left₀ (by norm_num) hprod 4
              rw [← Real.exp_nat_mul] at hpow4
              norm_num at hpow4 ⊢
              linarith
            have h2 : (272 / 100 : ℝ) ^ 2 ≤ (xhat / y) ^ 2 :=
              pow_le_pow_left₀ (by norm_num) hxy_ge 2
            have hexp_16 : Real.exp (1 / 6 : ℝ) < 6 / 5 := by
              simpa using exp_div_lt_of_pow_lt (p := 1) (q := 6) (B := 6 / 5)
                (by norm_num) (by norm_num) (by norm_num)
            have h480 : 400 * Real.exp (1 / 6 : ℝ) < 480 := by linarith
            have hexp_K := h65.trans (Real.exp_le_exp.mpr hK_prod)
            have hmul := mul_le_mul hexp_K h2 (by positivity) (Real.exp_pos _).le
            linarith [show (65 : ℝ) * (272 / 100) ^ 2 ≥ 480 by norm_num]

lemma fukNagaev_caseC_bennett_gap {q D xhat y : ℝ} (hq2 : 2 < q) (hq3 : q ≤ 3)
    (hD : 1 < D) (hx0 : Real.log 2 < xhat) (hy0 : 0 < y) (hy_max : y < (D + Real.sqrt D) / 5)
    (h4Dx : 4 * D * xhat < Real.exp xhat)
    (hdoob : Real.exp (-xhat) * (4 * D * xhat * (y + fnConst q D) ^ 2) < y ^ 2)
    (hrio1_fail : y ≤ 1 / 2 →
      ¬ (0 < xhat - Real.log D - (q - 1) * Real.log 2 - Real.log 5 ∧
        xhat / (2 * (xhat - Real.log D - (q - 1) * Real.log 2 - Real.log 5)) ≤
          149 / 150 - 1 / (6 * xhat) + (4 / 5) * y))
    (hrio0_fail : 1 / 2 < y →
      ¬ (0 < xhat - Real.log D - (q - 1) * Real.log 2 ∧
        xhat / (2 * (xhat - Real.log D - (q - 1) * Real.log 2)) ≤
          5 / 6 - 1 / (6 * xhat) + (4 / 5) * y)) :
    (51 / 100) * xhat / (31 / 30 - 1 / (6 * xhat) + y) ≤
      Real.log ((1 / 100) * D * xhat ^ 2 / y ^ 2) := by
  have hq0 : 0 < q := by linarith
  have hx_pos : 0 < xhat := hx0.trans' (Real.log_pos one_lt_two)
  have hx2 : 2 < xhat := four_mul_lt_exp_imp_two_lt hx0 (by nlinarith)
  have hD_pos : 0 < D := by linarith
  have hc_ge : 41 / 30 ≤ fnConst q D := by
    rw [fnConst_le_three hq3, min_eq_right
      ((one_div_le_one_div (by norm_num) hq0).mpr (by linarith))]
    have hq_inv : 1 / (6 : ℝ) ≤ 1 / (2 * q) :=
      one_div_le_one_div_of_le (by linarith : 0 < 2 * q) (by linarith)
    linarith
  have hlogD_ub : Real.log D < xhat - Real.log (4 * xhat) - 2 * Real.log (1 + (41 / 30) / y) := by
    have h1 : 4 * D * xhat * (y + 41 / 30) ^ 2 < y ^ 2 * Real.exp xhat := by
      have hsq : (y + 41 / 30) ^ 2 ≤ (y + fnConst q D) ^ 2 := by nlinarith
      have hmul := mul_lt_mul_of_pos_left hdoob (Real.exp_pos xhat)
      rw [← mul_assoc, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos xhat).ne', one_mul] at hmul
      nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * D * xhat)]
    have hdiv : D * (4 * xhat) * (1 + (41 / 30) / y) ^ 2 < Real.exp xhat := by
      rw [show (1 + (41 / 30) / y) ^ 2 = (y + 41 / 30) ^ 2 / y ^ 2 by field_simp [hy0.ne'],
        mul_div_assoc', div_lt_iff₀ (sq_pos_of_pos hy0)]
      nlinarith
    have hlog := Real.log_lt_log (by positivity) hdiv
    rw [Real.log_exp, Real.log_mul (by positivity) (by positivity),
      Real.log_mul hD_pos.ne' (by positivity), Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hq_log2 : (q - 1) * Real.log 2 ≤ 2 * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.log_pos one_lt_two).le
  have hs0_gt : Real.log xhat < xhat - Real.log D - (q - 1) * Real.log 2 := by
    have h0 : 0 < Real.log (1 + (41 / 30) / y) :=
      Real.log_pos (lt_add_of_pos_right 1 (div_pos (by norm_num) hy0))
    have h2 : Real.log (4 * xhat) = 2 * Real.log 2 + Real.log xhat := by
      rw [show (4 : ℝ) * xhat = 2 ^ 2 * xhat by ring,
        Real.log_mul (by norm_num) hx_pos.ne', Real.log_pow]
      push_cast; ring
    linarith
  have hs0_pos : 0 < xhat - Real.log D - (q - 1) * Real.log 2 :=
    hs0_gt.trans' (Real.log_pos (by linarith : 1 < xhat))
  have htarget_eq : Real.log ((1 / 100) * D * xhat ^ 2 / y ^ 2) =
      Real.log D + 2 * Real.log (xhat / y) - Real.log 100 := by
    have heq : (1 / 100) * D * xhat ^ 2 / y ^ 2 = (D * (xhat / y) ^ 2) / 100 := by
      field_simp [hy0.ne']
    rw [heq, Real.log_div (by positivity) (by norm_num),
      Real.log_mul hD_pos.ne' (pow_pos (div_pos hx_pos hy0) 2).ne', Real.log_pow]
    push_cast; ring
  rw [htarget_eq]
  rcases le_or_gt y (1 / 2) with hy_half | hy_half
  · exact caseC_bennett_gap_le_half hD hx2 hy0 hy_half hc_ge hq_log2 hlogD_ub hdoob
      (hrio1_fail hy_half)
  · exact caseC_bennett_gap_gt_half hD hx2 hy0 hy_half hy_max hc_ge hs0_gt hs0_pos hq_log2
      hlogD_ub hdoob (hrio0_fail hy_half)

end Papers.arxiv_2512_10012

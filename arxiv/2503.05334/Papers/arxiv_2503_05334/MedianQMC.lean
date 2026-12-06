module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Ye, Josef Dick, Xiaoqun Wang, "A
   median QMC method for unbounded integrands over $$\mathbb {R}^{s}$$ in weighted unanchored
   Sobolev spaces", arXiv:2503.05334, https://arxiv.org/abs/2503.05334, DOI:
   https://doi.org/10.1007/s00211-026-01548-0. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05334.WorstCaseMoments
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Median QMC Estimator and Probabilistic Error Bounds

This module formalizes the single-sample probabilistic error bound (`Theorem 3.4`),
the construction-free median QMC estimator `medianQMC` (`Eq. (3.1)`), and the median
probabilistic tail bound (`Theorem 3.5`). The subsequent rate simplifications and
$L^1$ mean absolute error bounds (`Corollary 3.6`, `Theorem 3.7`, and `Corollary 3.8`) are
established in `Papers.«arxiv-2503.05334».MedianConvergence`.

## Main declarations

* `measurable_weightedSobolevSpace`, `measurable_shiftedLatticeQMC_prod`: Borel measurability of
  functions in `WeightedSobolevSpace` and shifted lattice QMC estimators.
* `prob_abs_shiftedLatticeQMC_sub_gt_le`, `prob_abs_shiftedLatticeQMC_sub_ge_le`: single-sample
  probabilistic QMC error bounds (`Theorem 3.4`, `Eq. (3.8)`).
* `medianQMC`, `medianQMC_def`, `exists_eq_medianQMC`, `sq_medianQMC_sub_le_sum`,
  `measurable_medianQMC`, `aemeasurable_medianQMC`: median QMC rank-1 lattice estimator
  (`Eq. (3.1)`) and its structural and measurability properties.
* `iIndepFun_pairs_of_indep_sequences`: independence of coordinate pairs `(Z_l, Δ_l)` from
  independent sequences `Z` and `Δ`.
* `prob_abs_medianQMC_sub_gt_le`, `prob_abs_medianQMC_sub_ge_le`: median probabilistic error
  bounds (`Theorem 3.5`, `Eq. (3.11)`).

## Source correspondence

Corresponds to Section 3 (`Theorem 3.4`, `Eq. (3.1)`, and `Theorem 3.5`) of `median_main.tex`.
In `Theorem 3.4` (`Eq. (3.8)`) and `Theorem 3.5` (`Eq. (3.11)`), the weak inequality `≥` fails at
`f = 0` (and at `s = 0` for `f ≠ 0`) whenever the upper bound is strictly below `1`, since the
threshold vanishes and the event has probability `1`. Sharp strict `>` bounds hold unconditionally,
and weak `≥` holds whenever `1 ≤ s` and `f ≠ 0`; counterexamples are formalized in
`Papers.«arxiv-2503.05334».MedianConvergence`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2503_05334

/-! ### Part 1: Measurability of Sobolev Functions and Shifted Lattice QMC -/

section Measurability

/-- Every function `f : WeightedSobolevSpace φ ψ γ` is Borel measurable on `Fin s → ℝ`. -/
lemma measurable_weightedSobolevSpace {s : ℕ} {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ]
    (f : WeightedSobolevSpace φ ψ γ) :
    Measurable (f : (Fin s → ℝ) → ℝ) := by
  let _ : Fact (sobolevKernelMatrix φ ψ γ).PosSemidef :=
    factPosSemidefSobolevKernelMatrix φ ψ γ
  have hkern_meas : ∀ x : Fin s → ℝ,
      Measurable (fun y : Fin s → ℝ ↦ sobolevKernel φ ψ γ x y) := by
    intro x
    simp only [sobolevKernel_def]
    refine Finset.measurable_sum _ fun u _ ↦ measurable_const.mul ?_
    refine Finset.measurable_prod _ fun j _ ↦ ?_
    exact (measurable_etaFactor (φ := φ) (ψ := ψ) j).comp
      (measurable_const.prodMk (measurable_pi_apply j))
  have hkerFun_meas : ∀ (x : Fin s → ℝ) (v : ℝ),
      Measurable (⇑(RKHS.kerFun (WeightedSobolevSpace φ ψ γ) x v)) := by
    intro x v
    have heq : ⇑(RKHS.kerFun (WeightedSobolevSpace φ ψ γ) x v) =
        fun y ↦ v * sobolevKernel φ ψ γ x y := by
      ext y
      rw [RKHS.kerFun_apply, kernel_weightedSobolevSpace, sobolevKernelMatrix_apply,
        sobolevKernel_symm, mul_comm]
    rw [heq]
    exact measurable_const.mul (hkern_meas x)
  have hspan_meas : ∀ g ∈ Submodule.span ℝ
      {RKHS.kerFun (WeightedSobolevSpace φ ψ γ) x v | (x : Fin s → ℝ) (v : ℝ)},
      Measurable (g : (Fin s → ℝ) → ℝ) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨x, v, rfl⟩
      exact hkerFun_meas x v
    | zero =>
      rw [RKHS.coe_zero]
      exact measurable_const
    | add a b _ _ ha hb =>
      rw [RKHS.coe_add]
      exact ha.add hb
    | smul c a _ ha =>
      rw [RKHS.coe_smul]
      exact ha.const_mul c
  have hf_mem : f ∈ closure (Submodule.span ℝ
      {RKHS.kerFun (WeightedSobolevSpace φ ψ γ) x v | (x : Fin s → ℝ) (v : ℝ)} :
      Set (WeightedSobolevSpace φ ψ γ)) := by
    have hdense := RKHS.kerFun_dense (𝕜 := ℝ) (H := WeightedSobolevSpace φ ψ γ)
    change f ∈ (Submodule.topologicalClosure (Submodule.span ℝ
      {RKHS.kerFun (WeightedSobolevSpace φ ψ γ) x v | (x : Fin s → ℝ) (v : ℝ)}))
    rw [hdense]
    trivial
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hf_mem
  refine measurable_of_tendsto_metrizable (fun n ↦ hspan_meas (seq n) (hseq_mem n)) ?_
  rw [tendsto_pi_nhds]
  intro y
  exact ((RKHS.continuous_eval_const (𝕜 := ℝ) (H := WeightedSobolevSpace φ ψ γ) y).tendsto
    f).comp hseq_lim

/-- Joint measurability of `(z, Δ) ↦ shiftedLatticePoint N z Δ n` on `(Fin s → ℕ) × (Fin s → ℝ)`. -/
lemma measurable_shiftedLatticePoint_prod {s : ℕ} (N n : ℕ) :
    Measurable (fun p : (Fin s → ℕ) × (Fin s → ℝ) ↦ shiftedLatticePoint N p.1 p.2 n) := by
  refine Measurable.of_eval fun j ↦ ?_
  simp only [shiftedLatticePoint_apply]
  refine measurable_fract.comp ?_
  have hz : Measurable (fun p : (Fin s → ℕ) × (Fin s → ℝ) ↦
      (n : ℝ) * (p.1 j : ℝ) / (N : ℝ)) :=
    (measurable_of_countable (fun z : Fin s → ℕ ↦ (n : ℝ) * (z j : ℝ) / (N : ℝ))).comp
      measurable_fst
  exact hz.add ((measurable_pi_apply j).comp measurable_snd)

/-- Joint measurability of `(z, Δ) ↦ shiftedLatticeQMC N φ z Δ f` for
`f : WeightedSobolevSpace φ ψ γ`. -/
lemma measurable_shiftedLatticeQMC_prod {s : ℕ} (N : ℕ) {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] (f : WeightedSobolevSpace φ ψ γ) :
    Measurable (fun p : (Fin s → ℕ) × (Fin s → ℝ) ↦ shiftedLatticeQMC N φ p.1 p.2 f) := by
  simp only [shiftedLatticeQMC_def]
  refine measurable_const.mul (Finset.measurable_sum _ fun n _ ↦ ?_)
  refine (measurable_weightedSobolevSpace f).comp ?_
  refine Measurable.of_eval fun j ↦ ?_
  simp only [invTransform_apply]
  refine (Measure.measurable_quantile (densityMeasure φ)).comp ?_
  exact (measurable_pi_apply j).comp (measurable_shiftedLatticePoint_prod N n)

/-- Measurability of `Δ ↦ shiftedLatticeQMC N φ z Δ f` for fixed `z` and
`f : WeightedSobolevSpace φ ψ γ`. -/
lemma measurable_shiftedLatticeQMC_shift {s : ℕ} (N : ℕ) {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ}
    {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] (z : Fin s → ℕ)
    (f : WeightedSobolevSpace φ ψ γ) :
    Measurable (fun Δ : Fin s → ℝ ↦ shiftedLatticeQMC N φ z Δ f) := by
  change Measurable ((fun p : (Fin s → ℕ) × (Fin s → ℝ) ↦ shiftedLatticeQMC N φ p.1 p.2 f) ∘
    (fun Δ : Fin s → ℝ ↦ (z, Δ)))
  exact (measurable_shiftedLatticeQMC_prod N f).comp (measurable_const.prodMk measurable_id)

end Measurability

/-! ### Part 2: Single-Sample Probabilistic Bound (`Theorem 3.4`, `Eq. (3.8)`) -/

section Theorem2

private lemma shiftedLatticeQMC_sub_eq_zero_of_dim_zero (N : ℕ) [NeZero N] {φ : ℝ → ℝ}
    {ψ : Fin 0 → ℝ → ℝ} {γ : Finset (Fin 0) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] (z : Fin 0 → ℕ) (Δ : Fin 0 → ℝ)
    (f : WeightedSobolevSpace φ ψ γ) :
    shiftedLatticeQMC N φ z Δ f - sobolevIntegralCLM φ ψ γ f = 0 := by
  have hf_at : ∀ y : Fin 0 → ℝ, f y = f Fin.elim0 :=
    fun y ↦ congrArg f (Subsingleton.elim y Fin.elim0)
  have hI : sobolevIntegralCLM φ ψ γ f = f Fin.elim0 := by
    rw [sobolevIntegralCLM_apply, show (fun y : Fin 0 → ℝ ↦ f y) = fun _ ↦ f Fin.elim0 from
        funext hf_at,
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  have hQ : shiftedLatticeQMC N φ z Δ f = f Fin.elim0 := by
    rw [shiftedLatticeQMC_def]
    simp_rw [hf_at, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    field_simp [hN']
  rw [hQ, hI, sub_self]

private lemma measureReal_prod_uniform_coprimeVectors {s N : ℕ}
    {E : Set ((Fin s → ℕ) × (Fin s → ℝ))} (hE : MeasurableSet E) :
    ((coprimeVectorMeasure s N).prod
      ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s))).real E =
      ((N.totient : ℝ) ^ s)⁻¹ * ∑ z ∈ coprimeVectors s N,
        ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)).real {Δ | (z, Δ) ∈ E} := by
  let μZ : Measure (Fin s → ℕ) := coprimeVectorMeasure s N
  let μΔ : Measure (Fin s → ℝ) := (volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)
  have hprobΔ : IsProbabilityMeasure μΔ := ⟨by simp [μΔ, QMC.volume_unitCube]⟩
  have hlin : ∫⁻ z, μΔ (Prod.mk z ⁻¹' E) ∂μZ =
      ENNReal.ofReal (∫ z, μΔ.real {Δ : Fin s → ℝ | (z, Δ) ∈ E} ∂μZ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_coprimeVectorMeasure s N _)
      (ae_of_all _ fun _ ↦ measureReal_nonneg)]
    refine lintegral_congr fun z ↦ ?_
    exact (ENNReal.ofReal_toReal (measure_ne_top μΔ _)).symm
  rw [Measure.real, Measure.prod_apply hE, hlin,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg),
    integral_coprimeVectorMeasure_eq_avg]

private lemma prod_shift_error_gt_le_of_good {s N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] (f : WeightedSobolevSpace φ ψ γ)
    {δ₁ : ℝ} (hδ₁ : δ₁ ∈ Ioo (0 : ℝ) 1) {eps : ℝ} (heps : 0 ≤ eps)
    {z : Fin s → ℕ} (hz : shiftAvgWorstCaseError N φ ψ γ z ≤ eps) :
    ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)).real
        {Δ | eps * ‖f‖ / Real.sqrt δ₁ <
          |shiftedLatticeQMC N φ z Δ f - sobolevIntegralCLM φ ψ γ f|} ≤ δ₁ := by
  let μΔ : Measure (Fin s → ℝ) := (volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)
  have hprobΔ : IsProbabilityMeasure μΔ := ⟨by simp [μΔ, QMC.volume_unitCube]⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hemp : {Δ : Fin 0 → ℝ | eps * ‖f‖ / Real.sqrt δ₁ <
        |shiftedLatticeQMC N φ z Δ f - sobolevIntegralCLM φ ψ γ f|} = ∅ := by
      ext Δ
      simp only [Set.mem_ofPred_eq, shiftedLatticeQMC_sub_eq_zero_of_dim_zero, abs_zero,
        Set.mem_empty_iff_false, iff_false, not_lt]
      positivity
    rw [hemp, measureReal_empty]
    exact hδ₁.1.le
  · by_cases hf0 : f = 0
    · subst hf0
      have hemp : {Δ : Fin s → ℝ | eps * ‖(0 : WeightedSobolevSpace φ ψ γ)‖ / Real.sqrt δ₁ <
            |shiftedLatticeQMC N φ z Δ (0 : WeightedSobolevSpace φ ψ γ) -
              sobolevIntegralCLM φ ψ γ 0|} = ∅ := by
        ext Δ
        simp [shiftedLatticeQMC_def]
      rw [hemp, measureReal_empty]
      exact hδ₁.1.le
    · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      have hesh_pos : 0 < shiftAvgWorstCaseErrorSq N φ ψ γ z :=
        shiftAvgWorstCaseErrorSq_pos hs N φ ψ γ z
      have hsqrt_esh_pos : 0 < shiftAvgWorstCaseError N φ ψ γ z := by
        rw [shiftAvgWorstCaseError_def]
        exact Real.sqrt_pos.mpr hesh_pos
      set t : ℝ := shiftAvgWorstCaseError N φ ψ γ z * ‖f‖ / Real.sqrt δ₁
      have ht_pos : 0 < t := by
        dsimp [t]
        exact div_pos (mul_pos hsqrt_esh_pos hf_pos) (Real.sqrt_pos.mpr hδ₁.1)
      have hsub : {Δ : Fin s → ℝ | eps * ‖f‖ / Real.sqrt δ₁ <
            |shiftedLatticeQMC N φ z Δ f - sobolevIntegralCLM φ ψ γ f|} ⊆
          {Δ : Fin s → ℝ | t ^ 2 ≤
            (shiftedLatticeQMC N φ z Δ f - sobolevIntegralCLM φ ψ γ f) ^ 2} := by
        intro Δ hΔ
        rw [Set.mem_ofPred_eq] at hΔ ⊢
        have ht_le : t ≤ eps * ‖f‖ / Real.sqrt δ₁ := by
          dsimp [t]
          gcongr
        have hlt_t : t < |shiftedLatticeQMC N φ z Δ f - sobolevIntegralCLM φ ψ γ f| :=
          ht_le.trans_lt hΔ
        calc t ^ 2 ≤ |shiftedLatticeQMC N φ z Δ f - sobolevIntegralCLM φ ψ γ f| ^ 2 :=
              pow_le_pow_left₀ ht_pos.le hlt_t.le 2
          _ = (shiftedLatticeQMC N φ z Δ f - sobolevIntegralCLM φ ψ γ f) ^ 2 := sq_abs _
      have hint_sq : Integrable (fun Δ : Fin s → ℝ ↦
          (shiftedLatticeQMC N φ z Δ f - sobolevIntegralCLM φ ψ γ f) ^ 2) μΔ :=
        ((memLp_two_shiftedLatticeQMC N z f).sub
          (memLp_const (sobolevIntegralCLM φ ψ γ f))).integrable_sq
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μΔ)
        (f := fun Δ : Fin s → ℝ ↦
          (shiftedLatticeQMC N φ z Δ f - sobolevIntegralCLM φ ψ γ f) ^ 2)
        (ae_of_all _ fun _ ↦ sq_nonneg _) hint_sq (t ^ 2)
      have hvar := integral_sq_shiftedLatticeQMC_sub_le_worstCase N z f
      have htsq_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      have htsq_eq : t ^ 2 = shiftAvgWorstCaseErrorSq N φ ψ γ z * ‖f‖ ^ 2 / δ₁ := by
        dsimp [t]
        rw [div_pow, mul_pow, sq_shiftAvgWorstCaseError, Real.sq_sqrt hδ₁.1.le]
      have hle_mul : t ^ 2 * μΔ.real {Δ : Fin s → ℝ | eps * ‖f‖ / Real.sqrt δ₁ <
            |shiftedLatticeQMC N φ z Δ f - sobolevIntegralCLM φ ψ γ f|} ≤
          shiftAvgWorstCaseErrorSq N φ ψ γ z * ‖f‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub) htsq_pos.le).trans
          (hmarkov.trans hvar)
      have hdiv := (le_div_iff₀' htsq_pos).mpr hle_mul
      refine hdiv.trans_eq ?_
      rw [htsq_eq]
      field_simp [hδ₁.1.ne', hesh_pos.ne', hf_pos.ne']

/-- Single-sample probabilistic QMC error bound (sharp strict-inequality form):
for independent random generating vector `Z ~ U(G_N^s)` and random shift `Δ ~ U([0, 1]^s)`,
any `f ∈ WeightedSobolevSpace φ ψ γ`, `λ ∈ (1/(2r), 1]`, and `δ₁, δ₂ ∈ (0, 1)`,
`P(|Q_{s,Z,Δ}(f) - I_φ(f)| > ε(δ₂, λ) ‖f‖ / √δ₁) ≤ δ₁ + δ₂`. -/
theorem prob_abs_shiftedLatticeQMC_sub_gt_le {s N : ℕ} [NeZero N] {φ : ℝ → ℝ}
    {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] {r : ℝ} (hr : (1 / 2 : ℝ) < r)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j)
    (hdecay : ∀ (j : Fin s) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {lam : ℝ} (hlam : lam ∈ Ioc (1 / (2 * r)) 1)
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Ioo (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → Fin s → ℕ} {Δ : Ω → Fin s → ℝ}
    (hZ : HasLaw Z (coprimeVectorMeasure s N) P)
    (hΔ : HasLaw Δ ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hInd : IndepFun Z Δ P) (f : WeightedSobolevSpace φ ψ γ) :
    P.real {ω | cor1Eps s N γ C rVec δ₂ lam * ‖f‖ / Real.sqrt δ₁ <
        |shiftedLatticeQMC N φ (Z ω) (Δ ω) f - sobolevIntegralCLM φ ψ γ f|} ≤
      δ₁ + δ₂ := by
  have _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let μZ : Measure (Fin s → ℕ) := coprimeVectorMeasure s N
  let μΔ : Measure (Fin s → ℝ) := (volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)
  have hprobΔ : IsProbabilityMeasure μΔ := ⟨by simp [μΔ, QMC.volume_unitCube]⟩
  let eps := cor1Eps s N γ C rVec δ₂ lam
  let thresh := eps * ‖f‖ / Real.sqrt δ₁
  let E : Set ((Fin s → ℕ) × (Fin s → ℝ)) :=
    {p | thresh < |shiftedLatticeQMC N φ p.1 p.2 f - sobolevIntegralCLM φ ψ γ f|}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp
        ((measurable_shiftedLatticeQMC_prod N f).sub measurable_const))
  have hpair : HasLaw (fun ω ↦ (Z ω, Δ ω)) (μZ.prod μΔ) P := hInd.hasLaw_prod hZ hΔ
  have hset :
      {ω | thresh <
        |shiftedLatticeQMC N φ (Z ω) (Δ ω) f - sobolevIntegralCLM φ ψ γ f|} =
      {ω | (Z ω, Δ ω) ∈ E} := rfl
  change P.real {ω | thresh <
      |shiftedLatticeQMC N φ (Z ω) (Δ ω) f - sobolevIntegralCLM φ ψ γ f|} ≤ δ₁ + δ₂
  rw [hset, hpair.measureReal_eq (p := (· ∈ E)) hE_meas, Set.ofPred_mem_eq,
    measureReal_prod_uniform_coprimeVectors hE_meas]
  have hr2 : (0 : ℝ) < 2 * r := by linarith
  have hr_j : ∀ j : Fin s, 1 < 2 * rVec j * lam := fun j ↦ by
    have h1 : 1 < 2 * r * lam := (div_lt_iff₀' hr2).mp hlam.1
    exact lt_of_lt_of_le h1 (by nlinarith [hrVec j])
  have heps_nn : 0 ≤ eps :=
    cor1Eps_nonneg hδ₂.1.le (fun u ↦ (IsPositiveWeights.pos u).le) (fun j ↦ (hC j).le) hr_j
  let Xbad : Finset (Fin s → ℕ) :=
    (coprimeVectors s N).filter (fun z ↦ eps < shiftAvgWorstCaseError N φ ψ γ z)
  have hsplit := Finset.sum_filter_add_sum_filter_not (coprimeVectors s N)
    (fun z ↦ eps < shiftAvgWorstCaseError N φ ψ γ z)
    (fun z ↦ μΔ.real {Δ₀ | (z, Δ₀) ∈ E})
  have hbad_le : ∑ z ∈ Xbad, μΔ.real {Δ₀ | (z, Δ₀) ∈ E} ≤ ∑ _z ∈ Xbad, (1 : ℝ) :=
    Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
  have hgood_le : ∑ z ∈ (coprimeVectors s N).filter
      (fun z ↦ ¬ eps < shiftAvgWorstCaseError N φ ψ γ z), μΔ.real {Δ₀ | (z, Δ₀) ∈ E} ≤
      ∑ _z ∈ (coprimeVectors s N).filter
        (fun z ↦ ¬ eps < shiftAvgWorstCaseError N φ ψ γ z), δ₁ := by
    refine Finset.sum_le_sum fun z hz ↦ ?_
    have hz_le : shiftAvgWorstCaseError N φ ψ γ z ≤ eps :=
      not_lt.mp (Finset.mem_filter.mp hz).2
    exact prod_shift_error_gt_le_of_good f hδ₁ heps_nn hz_le
  have htot_pos : (0 : ℝ) < (N.totient : ℝ) ^ s :=
    pow_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))) s
  have hcor1 : ((N.totient : ℝ) ^ s)⁻¹ * (Xbad.card : ℝ) ≤ δ₂ := by
    have hmeas_bad := prob_shiftAvgWorstCaseError_gt_cor1Eps_le
      (s := s) (N := N) (φ := φ) (ψ := ψ) (γ := γ) hr hC hrVec hdecay hδ₂ hlam
    rw [coprimeVectorMeasure_real_eq_card_div] at hmeas_bad
    simpa only [Xbad, Set.mem_ofPred_eq, div_eq_mul_inv, mul_comm] using hmeas_bad
  have hsum_bound : ∑ z ∈ coprimeVectors s N, μΔ.real {Δ₀ | (z, Δ₀) ∈ E} ≤
      (Xbad.card : ℝ) + δ₁ * ((coprimeVectors s N).card : ℝ) := by
    rw [← hsplit]
    have hgood_card : ∑ _z ∈ (coprimeVectors s N).filter
        (fun z ↦ ¬ eps < shiftAvgWorstCaseError N φ ψ γ z), δ₁ ≤
        δ₁ * ((coprimeVectors s N).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast Finset.card_filter_le _ _) hδ₁.1.le
    calc ∑ z ∈ Xbad, μΔ.real {Δ₀ | (z, Δ₀) ∈ E} +
          ∑ z ∈ (coprimeVectors s N).filter (fun z ↦ ¬ eps < shiftAvgWorstCaseError N φ ψ γ z),
            μΔ.real {Δ₀ | (z, Δ₀) ∈ E}
        ≤ (Xbad.card : ℝ) +
          ∑ _z ∈ (coprimeVectors s N).filter (fun z ↦ ¬ eps < shiftAvgWorstCaseError N φ ψ γ z),
            δ₁ := add_le_add (by simpa using hbad_le) hgood_le
      _ ≤ (Xbad.card : ℝ) + δ₁ * ((coprimeVectors s N).card : ℝ) := add_le_add le_rfl hgood_card
  calc ((N.totient : ℝ) ^ s)⁻¹ * ∑ z ∈ coprimeVectors s N, μΔ.real {Δ₀ | (z, Δ₀) ∈ E}
      ≤ ((N.totient : ℝ) ^ s)⁻¹ * ((Xbad.card : ℝ) + δ₁ * ((coprimeVectors s N).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_bound (inv_nonneg.mpr htot_pos.le)
    _ = ((N.totient : ℝ) ^ s)⁻¹ * (Xbad.card : ℝ) + δ₁ := by
        rw [mul_add, card_coprimeVectors, Nat.cast_pow]
        field_simp [htot_pos.ne']
    _ ≤ δ₂ + δ₁ := add_le_add hcor1 le_rfl
    _ = δ₁ + δ₂ := add_comm _ _

/-- Single-sample probabilistic QMC error bound (weak-inequality form for `1 ≤ s` and `f ≠ 0`):
`P(|Q_{s,Z,Δ}(f) - I_φ(f)| ≥ ε(δ₂, λ) ‖f‖ / √δ₁) ≤ δ₁ + δ₂`. -/
theorem prob_abs_shiftedLatticeQMC_sub_ge_le {s N : ℕ} (hs : 1 ≤ s) [NeZero N] {φ : ℝ → ℝ}
    {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] {r : ℝ} (hr : (1 / 2 : ℝ) < r)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j)
    (hdecay : ∀ (j : Fin s) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {lam : ℝ} (hlam : lam ∈ Ioc (1 / (2 * r)) 1)
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Ioo (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → Fin s → ℕ} {Δ : Ω → Fin s → ℝ}
    (hZ : HasLaw Z (coprimeVectorMeasure s N) P)
    (hΔ : HasLaw Δ ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hInd : IndepFun Z Δ P) {f : WeightedSobolevSpace φ ψ γ} (hf : f ≠ 0) :
    P.real {ω | cor1Eps s N γ C rVec δ₂ lam * ‖f‖ / Real.sqrt δ₁ ≤
        |shiftedLatticeQMC N φ (Z ω) (Δ ω) f - sobolevIntegralCLM φ ψ γ f|} ≤
      δ₁ + δ₂ := by
  have _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let μZ : Measure (Fin s → ℕ) := coprimeVectorMeasure s N
  let μΔ : Measure (Fin s → ℝ) := (volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)
  have hprobΔ : IsProbabilityMeasure μΔ := ⟨by simp [μΔ, QMC.volume_unitCube]⟩
  let eps := cor1Eps s N γ C rVec δ₂ lam
  let thresh := eps * ‖f‖ / Real.sqrt δ₁
  let E : Set ((Fin s → ℕ) × (Fin s → ℝ)) :=
    {p | thresh ≤ |shiftedLatticeQMC N φ p.1 p.2 f - sobolevIntegralCLM φ ψ γ f|}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp
        ((measurable_shiftedLatticeQMC_prod N f).sub measurable_const))
  have hpair : HasLaw (fun ω ↦ (Z ω, Δ ω)) (μZ.prod μΔ) P := hInd.hasLaw_prod hZ hΔ
  have hset :
      {ω | thresh ≤
        |shiftedLatticeQMC N φ (Z ω) (Δ ω) f - sobolevIntegralCLM φ ψ γ f|} =
      {ω | (Z ω, Δ ω) ∈ E} := rfl
  change P.real {ω | thresh ≤
      |shiftedLatticeQMC N φ (Z ω) (Δ ω) f - sobolevIntegralCLM φ ψ γ f|} ≤ δ₁ + δ₂
  rw [hset, hpair.measureReal_eq (p := (· ∈ E)) hE_meas, Set.ofPred_mem_eq,
    measureReal_prod_uniform_coprimeVectors hE_meas]
  have hr2 : (0 : ℝ) < 2 * r := by linarith
  have hr_j : ∀ j : Fin s, 1 < 2 * rVec j * lam := fun j ↦ by
    have h1 : 1 < 2 * r * lam := (div_lt_iff₀' hr2).mp hlam.1
    exact lt_of_lt_of_le h1 (by nlinarith [hrVec j])
  have heps_pos : 0 < eps :=
    cor1Eps_pos hs hδ₂.1 (fun u ↦ IsPositiveWeights.pos u) hC hr_j
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hgood : ∀ z : Fin s → ℕ, shiftAvgWorstCaseError N φ ψ γ z ≤ eps →
      μΔ.real {Δ₀ | (z, Δ₀) ∈ E} ≤ δ₁ := fun z hz ↦ by
    have hesh_pos : 0 < shiftAvgWorstCaseErrorSq N φ ψ γ z :=
      shiftAvgWorstCaseErrorSq_pos hs N φ ψ γ z
    have hsqrt_esh_pos : 0 < shiftAvgWorstCaseError N φ ψ γ z := by
      rw [shiftAvgWorstCaseError_def]; exact Real.sqrt_pos.mpr hesh_pos
    set t : ℝ := shiftAvgWorstCaseError N φ ψ γ z * ‖f‖ / Real.sqrt δ₁
    have ht_pos : 0 < t := div_pos (mul_pos hsqrt_esh_pos hf_pos) (Real.sqrt_pos.mpr hδ₁.1)
    have hsub : {Δ₀ | (z, Δ₀) ∈ E} ⊆
        {Δ₀ : Fin s → ℝ | t ^ 2 ≤
          (shiftedLatticeQMC N φ z Δ₀ f - sobolevIntegralCLM φ ψ γ f) ^ 2} := by
      intro Δ₀ hΔ₀
      rw [Set.mem_ofPred_eq] at hΔ₀ ⊢
      have ht_le : t ≤ thresh := by dsimp [t, thresh]; gcongr
      calc t ^ 2 ≤ |shiftedLatticeQMC N φ z Δ₀ f - sobolevIntegralCLM φ ψ γ f| ^ 2 :=
            pow_le_pow_left₀ ht_pos.le (ht_le.trans hΔ₀) 2
        _ = (shiftedLatticeQMC N φ z Δ₀ f - sobolevIntegralCLM φ ψ γ f) ^ 2 := sq_abs _
    have hint_sq : Integrable (fun Δ₀ : Fin s → ℝ ↦
        (shiftedLatticeQMC N φ z Δ₀ f - sobolevIntegralCLM φ ψ γ f) ^ 2) μΔ :=
      ((memLp_two_shiftedLatticeQMC N z f).sub
        (memLp_const (sobolevIntegralCLM φ ψ γ f))).integrable_sq
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μΔ)
      (f := fun Δ₀ : Fin s → ℝ ↦
        (shiftedLatticeQMC N φ z Δ₀ f - sobolevIntegralCLM φ ψ γ f) ^ 2)
      (ae_of_all _ fun _ ↦ sq_nonneg _) hint_sq (t ^ 2)
    have hvar := integral_sq_shiftedLatticeQMC_sub_le_worstCase N z f
    have htsq_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    have htsq_eq : t ^ 2 = shiftAvgWorstCaseErrorSq N φ ψ γ z * ‖f‖ ^ 2 / δ₁ := by
      dsimp [t]; rw [div_pow, mul_pow, sq_shiftAvgWorstCaseError, Real.sq_sqrt hδ₁.1.le]
    have hle_mul : t ^ 2 * μΔ.real {Δ₀ | (z, Δ₀) ∈ E} ≤
        shiftAvgWorstCaseErrorSq N φ ψ γ z * ‖f‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) htsq_pos.le).trans (hmarkov.trans hvar)
    refine ((le_div_iff₀' htsq_pos).mpr hle_mul).trans_eq ?_
    rw [htsq_eq]; field_simp [hδ₁.1.ne', hesh_pos.ne', hf_pos.ne']
  let Xbad : Finset (Fin s → ℕ) :=
    (coprimeVectors s N).filter (fun z ↦ eps < shiftAvgWorstCaseError N φ ψ γ z)
  have hsplit := Finset.sum_filter_add_sum_filter_not (coprimeVectors s N)
    (fun z ↦ eps < shiftAvgWorstCaseError N φ ψ γ z)
    (fun z ↦ μΔ.real {Δ₀ | (z, Δ₀) ∈ E})
  have hbad_le : ∑ z ∈ Xbad, μΔ.real {Δ₀ | (z, Δ₀) ∈ E} ≤ (Xbad.card : ℝ) := by
    calc ∑ z ∈ Xbad, μΔ.real {Δ₀ | (z, Δ₀) ∈ E} ≤ ∑ _z ∈ Xbad, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
      _ = (Xbad.card : ℝ) := by simp
  have hgood_le : ∑ z ∈ (coprimeVectors s N).filter
      (fun z ↦ ¬ eps < shiftAvgWorstCaseError N φ ψ γ z), μΔ.real {Δ₀ | (z, Δ₀) ∈ E} ≤
      δ₁ * ((coprimeVectors s N).card : ℝ) := by
    calc ∑ z ∈ (coprimeVectors s N).filter (fun z ↦ ¬ eps < shiftAvgWorstCaseError N φ ψ γ z),
          μΔ.real {Δ₀ | (z, Δ₀) ∈ E}
        ≤ ∑ _z ∈ (coprimeVectors s N).filter
            (fun z ↦ ¬ eps < shiftAvgWorstCaseError N φ ψ γ z), δ₁ :=
          Finset.sum_le_sum fun z hz ↦ hgood z (not_lt.mp (Finset.mem_filter.mp hz).2)
      _ = (((coprimeVectors s N).filter
            (fun z ↦ ¬ eps < shiftAvgWorstCaseError N φ ψ γ z)).card : ℝ) * δ₁ := by
          simp
      _ ≤ ((coprimeVectors s N).card : ℝ) * δ₁ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hδ₁.1.le
      _ = δ₁ * ((coprimeVectors s N).card : ℝ) := mul_comm _ _
  have htot_pos : (0 : ℝ) < (N.totient : ℝ) ^ s :=
    pow_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))) s
  have hcor1 : ((N.totient : ℝ) ^ s)⁻¹ * (Xbad.card : ℝ) ≤ δ₂ := by
    have hmeas_bad := prob_shiftAvgWorstCaseError_gt_cor1Eps_le
      (s := s) (N := N) (φ := φ) (ψ := ψ) (γ := γ) hr hC hrVec hdecay hδ₂ hlam
    rw [coprimeVectorMeasure_real_eq_card_div] at hmeas_bad
    simpa only [Xbad, Set.mem_ofPred_eq, div_eq_mul_inv, mul_comm] using hmeas_bad
  calc ((N.totient : ℝ) ^ s)⁻¹ * ∑ z ∈ coprimeVectors s N, μΔ.real {Δ₀ | (z, Δ₀) ∈ E}
      = ((N.totient : ℝ) ^ s)⁻¹ * (∑ z ∈ Xbad, μΔ.real {Δ₀ | (z, Δ₀) ∈ E} +
          ∑ z ∈ (coprimeVectors s N).filter (fun z ↦ ¬ eps < shiftAvgWorstCaseError N φ ψ γ z),
            μΔ.real {Δ₀ | (z, Δ₀) ∈ E}) := by rw [← hsplit]
    _ ≤ ((N.totient : ℝ) ^ s)⁻¹ * ((Xbad.card : ℝ) + δ₁ * ((coprimeVectors s N).card : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hbad_le hgood_le) (inv_nonneg.mpr htot_pos.le)
    _ = ((N.totient : ℝ) ^ s)⁻¹ * (Xbad.card : ℝ) + δ₁ := by
        rw [mul_add, card_coprimeVectors, Nat.cast_pow]; field_simp [htot_pos.ne']
    _ ≤ δ₂ + δ₁ := add_le_add hcor1 le_rfl
    _ = δ₁ + δ₂ := add_comm _ _

end Theorem2

/-! ### Part 3: Median QMC Estimator and `Theorem 3.5` (`Eq. (3.11)`) -/

section MedianAndTheorem3

/-- Median QMC estimator $M_k(f)$: the sample median (order statistic at index `⌊k / 2⌋`) of
`k` randomly shifted lattice rule estimators `Q_{P_{s, Z_l, Δ_l}}(f)` (defaulting to `0` when
`k = 0`). -/
@[nolint defsWithUnderscore]
def medianQMC {s k : ℕ} (N : ℕ) (φ : ℝ → ℝ) (Z : Fin k → Fin s → ℕ)
    (Δ : Fin k → Fin s → ℝ) (f : (Fin s → ℝ) → ℝ) : ℝ :=
  if hk : 0 < k then
    TauCeti.orderStatistic ⟨k / 2, Nat.div_lt_self hk one_lt_two⟩
      fun l ↦ shiftedLatticeQMC N φ (Z l) (Δ l) f
  else 0

/-- Definitional equation for `medianQMC` when `0 < k`. -/
lemma medianQMC_def {s k : ℕ} (hk : 0 < k) (N : ℕ) (φ : ℝ → ℝ) (Z : Fin k → Fin s → ℕ)
    (Δ : Fin k → Fin s → ℝ) (f : (Fin s → ℝ) → ℝ) :
    medianQMC N φ Z Δ f =
      TauCeti.orderStatistic ⟨k / 2, Nat.div_lt_self hk one_lt_two⟩
        fun l ↦ shiftedLatticeQMC N φ (Z l) (Δ l) f :=
  dite_eq_left hk

/-- `medianQMC` equals one of the `k` component estimators `Q_{P_{s, Z_l, Δ_l}}(f)` when
`0 < k`. -/
lemma exists_eq_medianQMC {s k : ℕ} (hk : 0 < k) (N : ℕ) (φ : ℝ → ℝ)
    (Z : Fin k → Fin s → ℕ) (Δ : Fin k → Fin s → ℝ) (f : (Fin s → ℝ) → ℝ) :
    ∃ l : Fin k, medianQMC N φ Z Δ f = shiftedLatticeQMC N φ (Z l) (Δ l) f := by
  rw [medianQMC_def hk, TauCeti.orderStatistic_def]
  exact ⟨_, rfl⟩

/-- Pointwise bound on the squared median error by the sum of the `k` component squared
errors for `0 < k`. -/
lemma sq_medianQMC_sub_le_sum {s k : ℕ} (hk : 0 < k) (N : ℕ) (φ : ℝ → ℝ)
    (Z : Fin k → Fin s → ℕ) (Δ : Fin k → Fin s → ℝ) (f : (Fin s → ℝ) → ℝ) (a : ℝ) :
    (medianQMC N φ Z Δ f - a) ^ 2 ≤
      ∑ l : Fin k, (shiftedLatticeQMC N φ (Z l) (Δ l) f - a) ^ 2 := by
  obtain ⟨l₀, hl₀⟩ := exists_eq_medianQMC hk N φ Z Δ f
  rw [hl₀]
  exact Finset.single_le_sum (f := fun l ↦ (shiftedLatticeQMC N φ (Z l) (Δ l) f - a) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l₀)

/-- Measurability of `ω ↦ medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f` when `Z` and `Δ`
are measurable. -/
lemma measurable_medianQMC {s k : ℕ} (N : ℕ) {φ : ℝ → ℝ}
    {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] {Ω : Type*} [MeasurableSpace Ω]
    {Z : Fin k → Ω → Fin s → ℕ} {Δ : Fin k → Ω → Fin s → ℝ}
    (hZ : ∀ l, Measurable (Z l)) (hΔ : ∀ l, Measurable (Δ l))
    (f : WeightedSobolevSpace φ ψ γ) :
    Measurable (fun ω ↦ medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f) := by
  by_cases hk : 0 < k
  · simp only [medianQMC_def hk]
    let idx : Fin k := ⟨k / 2, Nat.div_lt_self hk one_lt_two⟩
    let q : (Fin s → ℕ) × (Fin s → ℝ) → ℝ := fun p ↦ shiftedLatticeQMC N φ p.1 p.2 f
    have hq : Measurable q := measurable_shiftedLatticeQMC_prod N f
    have hl : ∀ l : Fin k, Measurable (fun ω ↦ q (Z l ω, Δ l ω)) := fun l ↦
      hq.comp ((hZ l).prodMk (hΔ l))
    have hh : Measurable (fun ω (l : Fin k) ↦ q (Z l ω, Δ l ω)) := Measurable.of_eval hl
    exact (TauCeti.measurable_orderStatistic idx).comp hh
  · simp only [medianQMC, hk, ↓reduceDIte]
    exact measurable_const

/-- A.e. measurability of `ω ↦ medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f` under
`AEMeasurable` `Z` and `Δ`. -/
lemma aemeasurable_medianQMC {s k : ℕ} (N : ℕ) {φ : ℝ → ℝ}
    {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Fin k → Ω → Fin s → ℕ} {Δ : Fin k → Ω → Fin s → ℝ}
    (hZ : ∀ l, AEMeasurable (Z l) P) (hΔ : ∀ l, AEMeasurable (Δ l) P)
    (f : WeightedSobolevSpace φ ψ γ) :
    AEMeasurable (fun ω ↦ medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f) P := by
  by_cases hk : 0 < k
  · simp only [medianQMC_def hk]
    let idx : Fin k := ⟨k / 2, Nat.div_lt_self hk one_lt_two⟩
    let q : (Fin s → ℕ) × (Fin s → ℝ) → ℝ := fun p ↦ shiftedLatticeQMC N φ p.1 p.2 f
    have hq : Measurable q := measurable_shiftedLatticeQMC_prod N f
    have hl : ∀ l : Fin k, AEMeasurable (fun ω ↦ q (Z l ω, Δ l ω)) P := fun l ↦
      hq.comp_aemeasurable ((hZ l).prodMk (hΔ l))
    have hh : AEMeasurable (fun ω (l : Fin k) ↦ q (Z l ω, Δ l ω)) P := aemeasurable_pi_iff.mpr hl
    exact (TauCeti.measurable_orderStatistic idx).comp_aemeasurable hh
  · simp only [medianQMC, hk, ↓reduceDIte]
    exact aemeasurable_const

private lemma two_mul_choose_odd_le (m : ℕ) :
    2 * Nat.choose (2 * m + 1) (m + 1) ≤ 2 ^ (2 * m + 1) := by
  have hsymm : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
    have h := Nat.choose_symm (show m + 1 ≤ 2 * m + 1 by omega)
    rwa [show 2 * m + 1 - (m + 1) = m by omega] at h
  have hsum : Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) ≤
      ∑ j ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) j := by
    have hsub : {m, m + 1} ⊆ Finset.range (2 * m + 2) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hle := Finset.sum_le_sum_of_subset hsub (f := fun j ↦ Nat.choose (2 * m + 1) j)
    rwa [Finset.sum_pair (by omega)] at hle
  rw [Nat.sum_range_choose] at hsum
  omega

private lemma choose_powersetCard_odd_le_real {k : ℕ} (hk : Odd k) :
    (((Finset.univ : Finset (Fin k)).powersetCard (k / 2 + 1)).card : ℝ) ≤
      (2 : ℝ) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := hk
  have hk_div : (2 * m + 1) / 2 = m := by omega
  have h2m : 2 * m + 1 - 1 = 2 * m := by omega
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hk_div, h2m]
  have hnat : 2 * Nat.choose (2 * m + 1) (m + 1) ≤ 2 * 2 ^ (2 * m) := by
    simpa [pow_succ'] using two_mul_choose_odd_le m
  exact_mod_cast Nat.le_of_mul_le_mul_left hnat (by norm_num)

private lemma subset_biUnion_powersetCard_of_orderStatistic_gt {k : ℕ} (hk : Odd k)
    {Ω : Type*} (X : Fin k → Ω → ℝ) (a t : ℝ) :
    {ω | t < |TauCeti.orderStatistic ⟨k / 2, Nat.div_lt_self hk.pos one_lt_two⟩
        (fun l ↦ X l ω) - a|} ⊆
      ⋃ S ∈ (Finset.univ : Finset (Fin k)).powersetCard (k / 2 + 1),
        ⋂ l ∈ S, {ω | t < |X l ω - a|} := by
  obtain ⟨m, rfl⟩ := hk
  intro ω hω
  rw [Set.mem_ofPred_eq] at hω
  set x : Fin (2 * m + 1) → ℝ := fun l ↦ X l ω
  have hdiv : (2 * m + 1) / 2 = m := by omega
  set idx : Fin (2 * m + 1) := ⟨(2 * m + 1) / 2, Nat.div_lt_self (by omega) one_lt_two⟩
  have hidx_val : (idx : ℕ) = m := hdiv
  have hgt_or_lt : a + t < TauCeti.orderStatistic idx x ∨
      TauCeti.orderStatistic idx x < a - t := by
    rcases lt_abs.mp hω with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hgt_or_lt with hgt | hlt
  · have hnot : ¬ TauCeti.orderStatistic idx x ≤ a + t := not_le.mpr hgt
    rw [TauCeti.orderStatistic_le_iff, hidx_val, not_lt] at hnot
    have hcomp_card :
        (Finset.univ.filter fun l : Fin (2 * m + 1) ↦ x l ≤ a + t).card +
          (Finset.univ.filter fun l : Fin (2 * m + 1) ↦ a + t < x l).card =
          2 * m + 1 := by
      have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun l : Fin (2 * m + 1) ↦ x l ≤ a + t)
      simp only [Finset.card_univ, Fintype.card_fin, not_le] at hpart
      exact hpart
    have hnot' : (Finset.univ.filter fun l : Fin (2 * m + 1) ↦ x l ≤ a + t).card ≤ m := hnot
    have hm_le : m + 1 ≤ (Finset.univ.filter fun l : Fin (2 * m + 1) ↦ a + t < x l).card := by
      omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hm_le
    refine Set.mem_biUnion
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [hS_card, hdiv]⟩)
      (Set.mem_iInter₂.mpr fun l hl ↦ ?_)
    have hl_gt : a + t < x l := (Finset.mem_filter.mp (hS_sub hl)).2
    rw [Set.mem_ofPred_eq]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · rw [TauCeti.orderStatistic_lt_iff, hidx_val] at hlt
    have hlt' : m < (Finset.univ.filter fun l : Fin (2 * m + 1) ↦ x l < a - t).card := hlt
    have hm_le : m + 1 ≤ (Finset.univ.filter fun l : Fin (2 * m + 1) ↦ x l < a - t).card := by
      omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hm_le
    refine Set.mem_biUnion
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [hS_card, hdiv]⟩)
      (Set.mem_iInter₂.mpr fun l hl ↦ ?_)
    have hl_lt : x l < a - t := (Finset.mem_filter.mp (hS_sub hl)).2
    rw [Set.mem_ofPred_eq]
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

private lemma subset_biUnion_powersetCard_of_orderStatistic_ge {k : ℕ} (hk : Odd k)
    {Ω : Type*} (X : Fin k → Ω → ℝ) (a t : ℝ) :
    {ω | t ≤ |TauCeti.orderStatistic ⟨k / 2, Nat.div_lt_self hk.pos one_lt_two⟩
        (fun l ↦ X l ω) - a|} ⊆
      ⋃ S ∈ (Finset.univ : Finset (Fin k)).powersetCard (k / 2 + 1),
        ⋂ l ∈ S, {ω | t ≤ |X l ω - a|} := by
  obtain ⟨m, rfl⟩ := hk
  intro ω hω
  rw [Set.mem_ofPred_eq] at hω
  set x : Fin (2 * m + 1) → ℝ := fun l ↦ X l ω
  have hdiv : (2 * m + 1) / 2 = m := by omega
  set idx : Fin (2 * m + 1) := ⟨(2 * m + 1) / 2, Nat.div_lt_self (by omega) one_lt_two⟩
  have hidx_val : (idx : ℕ) = m := hdiv
  have hge_or_le : a + t ≤ TauCeti.orderStatistic idx x ∨
      TauCeti.orderStatistic idx x ≤ a - t := by
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hge_or_le with hge | hle
  · have hnot : ¬ TauCeti.orderStatistic idx x < a + t := not_lt.mpr hge
    rw [TauCeti.orderStatistic_lt_iff, hidx_val, not_lt] at hnot
    have hcomp_card :
        (Finset.univ.filter fun l : Fin (2 * m + 1) ↦ x l < a + t).card +
          (Finset.univ.filter fun l : Fin (2 * m + 1) ↦ a + t ≤ x l).card =
          2 * m + 1 := by
      have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun l : Fin (2 * m + 1) ↦ x l < a + t)
      simp only [Finset.card_univ, Fintype.card_fin, not_lt] at hpart
      exact hpart
    have hnot' : (Finset.univ.filter fun l : Fin (2 * m + 1) ↦ x l < a + t).card ≤ m := hnot
    have hm_le : m + 1 ≤ (Finset.univ.filter fun l : Fin (2 * m + 1) ↦ a + t ≤ x l).card := by
      omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hm_le
    refine Set.mem_biUnion
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [hS_card, hdiv]⟩)
      (Set.mem_iInter₂.mpr fun l hl ↦ ?_)
    have hl_ge : a + t ≤ x l := (Finset.mem_filter.mp (hS_sub hl)).2
    rw [Set.mem_ofPred_eq]
    exact le_trans (by linarith) (le_abs_self _)
  · rw [TauCeti.orderStatistic_le_iff, hidx_val] at hle
    have hle' : m < (Finset.univ.filter fun l : Fin (2 * m + 1) ↦ x l ≤ a - t).card := hle
    have hm_le : m + 1 ≤ (Finset.univ.filter fun l : Fin (2 * m + 1) ↦ x l ≤ a - t).card := by
      omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hm_le
    refine Set.mem_biUnion
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [hS_card, hdiv]⟩)
      (Set.mem_iInter₂.mpr fun l hl ↦ ?_)
    have hl_le : x l ≤ a - t := (Finset.mem_filter.mp (hS_sub hl)).2
    rw [Set.mem_ofPred_eq]
    exact le_trans (by linarith) (neg_le_abs _)

private lemma prob_abs_orderStatistic_sub_gt_le {k : ℕ} (hk : Odd k) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Fin k → Ω → ℝ} (hInd : iIndepFun X P) (a t p : ℝ) (hp : 0 ≤ p)
    (htail : ∀ l : Fin k, P.real {ω | t < |X l ω - a|} ≤ p) :
    P.real {ω | t < |TauCeti.orderStatistic ⟨k / 2, Nat.div_lt_self hk.pos one_lt_two⟩
        (fun l ↦ X l ω) - a|} ≤
      (2 : ℝ) ^ (k - 1) * p ^ ((k + 1) / 2) := by
  let Psets := (Finset.univ : Finset (Fin k)).powersetCard (k / 2 + 1)
  have hk_half : (k + 1) / 2 = k / 2 + 1 := by obtain ⟨m, rfl⟩ := hk; omega
  have hsub := subset_biUnion_powersetCard_of_orderStatistic_gt hk X a t
  have hborel : MeasurableSet {y : ℝ | t < |y - a|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const a))
  have hS_bound : ∀ S ∈ Psets, P.real (⋂ l ∈ S, {ω | t < |X l ω - a|}) ≤ p ^ ((k + 1) / 2) := by
    intro S hS
    have hS_card : S.card = (k + 1) / 2 := (Finset.mem_powersetCard.mp hS).2.trans hk_half.symm
    have hmeas_comap : ∀ l ∈ S,
        MeasurableSet[MeasurableSpace.comap (X l) inferInstance] {ω | t < |X l ω - a|} :=
      fun l _ ↦ ⟨{y : ℝ | t < |y - a|}, hborel, rfl⟩
    have hind := hInd.meas_biInter (S := S) hmeas_comap
    rw [Measure.real, hind, ENNReal.toReal_prod]
    calc ∏ l ∈ S, P.real {ω | t < |X l ω - a|}
        ≤ ∏ _l ∈ S, p := Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun l _ ↦ htail l
      _ = p ^ S.card := Finset.prod_const _
      _ = p ^ ((k + 1) / 2) := by rw [hS_card]
  calc P.real {ω | t < |TauCeti.orderStatistic ⟨k / 2, Nat.div_lt_self hk.pos one_lt_two⟩
          (fun l ↦ X l ω) - a|}
      ≤ P.real (⋃ S ∈ Psets, ⋂ l ∈ S, {ω | t < |X l ω - a|}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ S ∈ Psets, P.real (⋂ l ∈ S, {ω | t < |X l ω - a|}) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _S ∈ Psets, p ^ ((k + 1) / 2) := Finset.sum_le_sum hS_bound
    _ = (Psets.card : ℝ) * p ^ ((k + 1) / 2) := by simp
    _ ≤ (2 : ℝ) ^ (k - 1) * p ^ ((k + 1) / 2) :=
        mul_le_mul_of_nonneg_right (choose_powersetCard_odd_le_real hk) (pow_nonneg hp _)

private lemma prob_abs_orderStatistic_sub_ge_le {k : ℕ} (hk : Odd k) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Fin k → Ω → ℝ} (hInd : iIndepFun X P) (a t p : ℝ) (hp : 0 ≤ p)
    (htail : ∀ l : Fin k, P.real {ω | t ≤ |X l ω - a|} ≤ p) :
    P.real {ω | t ≤ |TauCeti.orderStatistic ⟨k / 2, Nat.div_lt_self hk.pos one_lt_two⟩
        (fun l ↦ X l ω) - a|} ≤
      (2 : ℝ) ^ (k - 1) * p ^ ((k + 1) / 2) := by
  let Psets := (Finset.univ : Finset (Fin k)).powersetCard (k / 2 + 1)
  have hk_half : (k + 1) / 2 = k / 2 + 1 := by obtain ⟨m, rfl⟩ := hk; omega
  have hsub := subset_biUnion_powersetCard_of_orderStatistic_ge hk X a t
  have hborel : MeasurableSet {y : ℝ | t ≤ |y - a|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const a))
  have hS_bound : ∀ S ∈ Psets, P.real (⋂ l ∈ S, {ω | t ≤ |X l ω - a|}) ≤ p ^ ((k + 1) / 2) := by
    intro S hS
    have hS_card : S.card = (k + 1) / 2 := (Finset.mem_powersetCard.mp hS).2.trans hk_half.symm
    have hmeas_comap : ∀ l ∈ S,
        MeasurableSet[MeasurableSpace.comap (X l) inferInstance] {ω | t ≤ |X l ω - a|} :=
      fun l _ ↦ ⟨{y : ℝ | t ≤ |y - a|}, hborel, rfl⟩
    have hind := hInd.meas_biInter (S := S) hmeas_comap
    rw [Measure.real, hind, ENNReal.toReal_prod]
    calc ∏ l ∈ S, P.real {ω | t ≤ |X l ω - a|}
        ≤ ∏ _l ∈ S, p := Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun l _ ↦ htail l
      _ = p ^ S.card := Finset.prod_const _
      _ = p ^ ((k + 1) / 2) := by rw [hS_card]
  calc P.real {ω | t ≤ |TauCeti.orderStatistic ⟨k / 2, Nat.div_lt_self hk.pos one_lt_two⟩
          (fun l ↦ X l ω) - a|}
      ≤ P.real (⋃ S ∈ Psets, ⋂ l ∈ S, {ω | t ≤ |X l ω - a|}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ S ∈ Psets, P.real (⋂ l ∈ S, {ω | t ≤ |X l ω - a|}) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _S ∈ Psets, p ^ ((k + 1) / 2) := Finset.sum_le_sum hS_bound
    _ = (Psets.card : ℝ) * p ^ ((k + 1) / 2) := by simp
    _ ≤ (2 : ℝ) ^ (k - 1) * p ^ ((k + 1) / 2) :=
        mul_le_mul_of_nonneg_right (choose_powersetCard_odd_le_real hk) (pow_nonneg hp _)

/-- Helper deriving sequence independence of pairs `(Z l, Δ l)` and coordinatewise independence
`Z l ⟂ᵢ[P] Δ l` from independent sequences `Z : Fin k → Ω → Fin s → ℕ` and
`Δ : Fin k → Ω → Fin s → ℝ` that are jointly independent of each other. -/
lemma iIndepFun_pairs_of_indep_sequences {s k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin k → Ω → Fin s → ℕ} {Δ : Fin k → Ω → Fin s → ℝ}
    (hZ_meas : ∀ l, AEMeasurable (Z l) P) (hΔ_meas : ∀ l, AEMeasurable (Δ l) P)
    (hZ_ind : iIndepFun Z P) (hΔ_ind : iIndepFun Δ P)
    (hZΔ_ind : IndepFun (fun ω l ↦ Z l ω) (fun ω l ↦ Δ l ω) P) :
    iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P ∧ ∀ l : Fin k, IndepFun (Z l) (Δ l) P := by
  have _ : IsProbabilityMeasure P := hZ_ind.isProbabilityMeasure
  let Z' : Fin k → Ω → Fin s → ℕ := fun l ↦ (hZ_meas l).mk (Z l)
  let Δ' : Fin k → Ω → Fin s → ℝ := fun l ↦ (hΔ_meas l).mk (Δ l)
  have hZ'_meas : ∀ l, Measurable (Z' l) := fun l ↦ (hZ_meas l).measurable_mk
  have hΔ'_meas : ∀ l, Measurable (Δ' l) := fun l ↦ (hΔ_meas l).measurable_mk
  have hZ'_ae : ∀ l, Z l =ᵐ[P] Z' l := fun l ↦ (hZ_meas l).ae_eq_mk
  have hΔ'_ae : ∀ l, Δ l =ᵐ[P] Δ' l := fun l ↦ (hΔ_meas l).ae_eq_mk
  have hZ'_ind : iIndepFun Z' P := hZ_ind.congr hZ'_ae
  have hΔ'_ind : iIndepFun Δ' P := hΔ_ind.congr hΔ'_ae
  have hZΔ'_ind : IndepFun (fun ω l ↦ Z' l ω) (fun ω l ↦ Δ' l ω) P := by
    refine hZΔ_ind.congr ?_ ?_
    · filter_upwards [ae_all_iff.mpr hZ'_ae] with ω hω; ext l j; exact congrFun (hω l) j
    · filter_upwards [ae_all_iff.mpr hΔ'_ae] with ω hω; ext l j; exact congrFun (hω l) j
  have hpair_each : ∀ l : Fin k, IndepFun (Z l) (Δ l) P := fun l ↦
    hZΔ_ind.comp (measurable_pi_apply l) (measurable_pi_apply l)
  refine ⟨?_, hpair_each⟩
  have hpair_ae : ∀ l, (fun ω ↦ (Z l ω, Δ l ω)) =ᵐ[P] (fun ω ↦ (Z' l ω, Δ' l ω)) := fun l ↦
    (hZ'_ae l).prodMk (hΔ'_ae l)
  rw [iIndepFun_congr hpair_ae, iIndepFun_iff_iIndep]
  let Pprod : Set (Set ((Fin s → ℕ) × (Fin s → ℝ))) :=
    image2 (· ×ˢ ·) {A | MeasurableSet A} {B | MeasurableSet B}
  let π : Fin k → Set (Set Ω) :=
    fun l ↦ {E | ∃ R ∈ Pprod, (fun ω ↦ (Z' l ω, Δ' l ω)) ⁻¹' R = E}
  have hπ_pi : ∀ l, IsPiSystem (π l) := fun _ ↦ isPiSystem_prod.comap _
  have hπ_gen : ∀ l, MeasurableSpace.comap (fun ω ↦ (Z' l ω, Δ' l ω)) inferInstance =
      MeasurableSpace.generateFrom (π l) := fun l ↦ by
    rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]
    congr 1
  refine iIndepSets.iIndep (fun l ↦ ((hZ'_meas l).prodMk (hΔ'_meas l)).comap_le) π hπ_pi
    hπ_gen ?_
  rw [iIndepSets_iff]
  intro S f hf
  choose R hR_mem hR_eq using fun l (hl : l ∈ S) ↦ hf l hl
  have hR_prod : ∀ l (hl : l ∈ S),
      ∃ (A : Set (Fin s → ℕ)) (B : Set (Fin s → ℝ)),
        MeasurableSet A ∧ MeasurableSet B ∧ R l hl = A ×ˢ B := by
    intro l hl
    rcases hR_mem l hl with ⟨A, hA, B, hB, hAB⟩
    exact ⟨A, B, hA, hB, hAB.symm⟩
  choose A B hA hB hAB using hR_prod
  classical
  let A' : Fin k → Set (Fin s → ℕ) := fun l ↦ if hl : l ∈ S then A l hl else Set.univ
  let B' : Fin k → Set (Fin s → ℝ) := fun l ↦ if hl : l ∈ S then B l hl else Set.univ
  have hA'_meas : ∀ l, MeasurableSet (A' l) := fun l ↦ by
    dsimp [A']; split_ifs with hl; exacts [hA l hl, MeasurableSet.univ]
  have hB'_meas : ∀ l, MeasurableSet (B' l) := fun l ↦ by
    dsimp [B']; split_ifs with hl; exacts [hB l hl, MeasurableSet.univ]
  let AZ : Set (Fin k → Fin s → ℕ) := Set.pi (S : Set (Fin k)) A'
  let BΔ : Set (Fin k → Fin s → ℝ) := Set.pi (S : Set (Fin k)) B'
  have hAZ_meas : MeasurableSet AZ := MeasurableSet.pi S.countable_toSet fun l _ ↦ hA'_meas l
  have hBΔ_meas : MeasurableSet BΔ := MeasurableSet.pi S.countable_toSet fun l _ ↦ hB'_meas l
  have hInter_eq : (⋂ l ∈ S, f l) =
      ((fun ω l ↦ Z' l ω) ⁻¹' AZ) ∩ ((fun ω l ↦ Δ' l ω) ⁻¹' BΔ) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, AZ, BΔ, Set.mem_pi,
      Finset.mem_coe]
    constructor
    · intro h
      refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
      · have hmem := h l hl
        rw [← hR_eq l hl, hAB l hl] at hmem
        simpa [A', hl] using hmem.1
      · have hmem := h l hl
        rw [← hR_eq l hl, hAB l hl] at hmem
        simpa [B', hl] using hmem.2
    · intro ⟨hZω, hΔω⟩ l hl
      rw [← hR_eq l hl, hAB l hl]
      exact ⟨by simpa [A', hl] using hZω l hl, by simpa [B', hl] using hΔω l hl⟩
  have hAZ_inter : ((fun ω l ↦ Z' l ω) ⁻¹' AZ) = ⋂ l ∈ S, Z' l ⁻¹' A' l := by
    ext ω; simp [AZ]
  have hBΔ_inter : ((fun ω l ↦ Δ' l ω) ⁻¹' BΔ) = ⋂ l ∈ S, Δ' l ⁻¹' B' l := by
    ext ω; simp [BΔ]
  have hZ_prod := hZ'_ind.measure_inter_preimage_eq_mul S (fun l _ ↦ hA'_meas l)
  have hΔ_prod := hΔ'_ind.measure_inter_preimage_eq_mul S (fun l _ ↦ hB'_meas l)
  rw [hInter_eq, hZΔ'_ind.measure_inter_preimage_eq_mul AZ BΔ hAZ_meas hBΔ_meas,
    hAZ_inter, hBΔ_inter, hZ_prod, hΔ_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hind_pair : IndepFun (Z' l) (Δ' l) P :=
    hZΔ'_ind.comp (measurable_pi_apply l) (measurable_pi_apply l)
  have hind_eq := hind_pair.measure_inter_preimage_eq_mul (A l hl) (B l hl) (hA l hl) (hB l hl)
  have hfl_eq : f l = Z' l ⁻¹' A l hl ∩ Δ' l ⁻¹' B l hl := by
    rw [← hR_eq l hl, hAB l hl]; rfl
  simpa [A', B', hl, hfl_eq] using hind_eq.symm

/-- Median QMC probabilistic error bound (sharp strict-inequality form):
for odd `k ≥ 1`, independent random pairs `(Z_l, Δ_l)` with independent coordinates
`Z_l ~ U(G_N^s)` and `Δ_l ~ U([0, 1]^s)`, any `f ∈ WeightedSobolevSpace φ ψ γ`,
`λ ∈ (1/(2r), 1]`, and `δ₁, δ₂ ∈ (0, 1)`,
`P(|M_k(f) - I_φ(f)| > ε(δ₂, λ) ‖f‖ / √δ₁) ≤ 2^(k - 1) (δ₁ + δ₂)^((k + 1) / 2)`. -/
theorem prob_abs_medianQMC_sub_gt_le {s N k : ℕ} (hk : Odd k) [NeZero N] {φ : ℝ → ℝ}
    {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ] [IsPositiveWeight ψ]
    [IsPositiveWeights γ] [StrongerCondition φ ψ] {r : ℝ} (hr : (1 / 2 : ℝ) < r)
    {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j) (hrVec : ∀ j, r ≤ rVec j)
    (hdecay : ∀ (j : Fin s) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {lam : ℝ} (hlam : lam ∈ Ioc (1 / (2 * r)) 1)
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Ioo (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin k → Ω → Fin s → ℕ} {Δ : Fin k → Ω → Fin s → ℝ}
    (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P)
    (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P) (f : WeightedSobolevSpace φ ψ γ) :
    P.real {ω | cor1Eps s N γ C rVec δ₂ lam * ‖f‖ / Real.sqrt δ₁ <
        |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f|} ≤
      (2 : ℝ) ^ (k - 1) * (δ₁ + δ₂) ^ ((k + 1) / 2) := by
  have _ : IsProbabilityMeasure P := (hZ ⟨0, hk.pos⟩).isProbabilityMeasure
  let X : Fin k → Ω → ℝ := fun l ω ↦ shiftedLatticeQMC N φ (Z l ω) (Δ l ω) f
  have hX_ind : iIndepFun X P :=
    hIndPairs.comp (fun _ p ↦ shiftedLatticeQMC N φ p.1 p.2 f)
      (fun _ ↦ measurable_shiftedLatticeQMC_prod N f)
  have htail : ∀ l : Fin k, P.real {ω | cor1Eps s N γ C rVec δ₂ lam * ‖f‖ / Real.sqrt δ₁ <
      |X l ω - sobolevIntegralCLM φ ψ γ f|} ≤ δ₁ + δ₂ := fun l ↦
    prob_abs_shiftedLatticeQMC_sub_gt_le hr hC hrVec hdecay hlam hδ₁ hδ₂
      (hZ l) (hΔ l) (hIndEach l) f
  have hmed := prob_abs_orderStatistic_sub_gt_le hk hX_ind (sobolevIntegralCLM φ ψ γ f)
    (cor1Eps s N γ C rVec δ₂ lam * ‖f‖ / Real.sqrt δ₁) (δ₁ + δ₂)
    (add_pos hδ₁.1 hδ₂.1).le htail
  simpa only [medianQMC_def hk.pos] using hmed

/-- Median QMC probabilistic error bound (weak-inequality form for `1 ≤ s` and `f ≠ 0`):
`P(|M_k(f) - I_φ(f)| ≥ ε(δ₂, λ) ‖f‖ / √δ₁) ≤ 2^(k - 1) (δ₁ + δ₂)^((k + 1) / 2)`. -/
theorem prob_abs_medianQMC_sub_ge_le {s N k : ℕ} (hs : 1 ≤ s) (hk : Odd k) [NeZero N]
    {φ : ℝ → ℝ} {ψ : Fin s → ℝ → ℝ} {γ : Finset (Fin s) → ℝ} [IsProbDensity φ]
    [IsPositiveWeight ψ] [IsPositiveWeights γ] [StrongerCondition φ ψ]
    {r : ℝ} (hr : (1 / 2 : ℝ) < r) {C rVec : Fin s → ℝ} (hC : ∀ j, 0 < C j)
    (hrVec : ∀ j, r ≤ rVec j)
    (hdecay : ∀ (j : Fin s) {h : ℤ}, h ≠ 0 →
      thetaFourierCoeff φ (ψ j) h ≤ C j / |(h : ℝ)| ^ (2 * rVec j))
    {lam : ℝ} (hlam : lam ∈ Ioc (1 / (2 * r)) 1)
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Ioo (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin k → Ω → Fin s → ℕ} {Δ : Fin k → Ω → Fin s → ℝ}
    (hZ : ∀ l, HasLaw (Z l) (coprimeVectorMeasure s N) P)
    (hΔ : ∀ l, HasLaw (Δ l) ((volume : Measure (Fin s → ℝ)).restrict (QMC.unitCube s)) P)
    (hIndPairs : iIndepFun (fun l ω ↦ (Z l ω, Δ l ω)) P)
    (hIndEach : ∀ l, IndepFun (Z l) (Δ l) P) {f : WeightedSobolevSpace φ ψ γ} (hf : f ≠ 0) :
    P.real {ω | cor1Eps s N γ C rVec δ₂ lam * ‖f‖ / Real.sqrt δ₁ ≤
        |medianQMC N φ (fun l ↦ Z l ω) (fun l ↦ Δ l ω) f - sobolevIntegralCLM φ ψ γ f|} ≤
      (2 : ℝ) ^ (k - 1) * (δ₁ + δ₂) ^ ((k + 1) / 2) := by
  have _ : IsProbabilityMeasure P := (hZ ⟨0, hk.pos⟩).isProbabilityMeasure
  let X : Fin k → Ω → ℝ := fun l ω ↦ shiftedLatticeQMC N φ (Z l ω) (Δ l ω) f
  have hX_ind : iIndepFun X P :=
    hIndPairs.comp (fun _ p ↦ shiftedLatticeQMC N φ p.1 p.2 f)
      (fun _ ↦ measurable_shiftedLatticeQMC_prod N f)
  have htail : ∀ l : Fin k, P.real {ω | cor1Eps s N γ C rVec δ₂ lam * ‖f‖ / Real.sqrt δ₁ ≤
      |X l ω - sobolevIntegralCLM φ ψ γ f|} ≤ δ₁ + δ₂ := fun l ↦
    prob_abs_shiftedLatticeQMC_sub_ge_le hs hr hC hrVec hdecay hlam hδ₁ hδ₂
      (hZ l) (hΔ l) (hIndEach l) hf
  have hmed := prob_abs_orderStatistic_sub_ge_le hk hX_ind (sobolevIntegralCLM φ ψ γ f)
    (cor1Eps s N γ C rVec δ₂ lam * ‖f‖ / Real.sqrt δ₁) (δ₁ + δ₂)
    (add_pos hδ₁.1 hδ₂.1).le htail
  simpa only [medianQMC_def hk.pos] using hmed

end MedianAndTheorem3

end Papers.arxiv_2503_05334

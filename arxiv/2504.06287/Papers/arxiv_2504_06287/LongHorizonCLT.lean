module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gaigall, Stefan Weber, "Jointly
   Exchangeable Collective Risk Models: Interaction, Structure, and Limit Theorems",
   arXiv:2504.06287 (v2), https://arxiv.org/abs/2504.06287. Original paper copyright (c) 2026
   Daniel Gaigall, Stefan Weber (retained under CC BY 4.0:
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.CharFunApproximation
public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Papers.arxiv_2504_06287.Moments

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Poisson.Basic

/-! # Long-Horizon CLTs (Theorems 11–12, Remark 13, Section 3.4, `arXiv:2504.06287v2`,
standard Lean axioms) -/

public section

namespace Papers.arxiv_2504_06287

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ}
  {I : ℕ × ℕ → Ω → ℕ} {Z : ℕ × ℕ → Ω → ℝ} {G : ℕ × ℕ → Ω → ℝ}
  {Iₖ : ℕ → ℕ × ℕ → Ω → ℕ} {Zₖ : ℕ → ℕ × ℕ → Ω → ℝ} {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ}

private lemma abs_sub_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |a - b| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma bddAbove_abs_cdf_sub (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (μ : Measure ℝ) : BddAbove (Set.range fun x : ℝ ↦ |P.real {ω | X ω ≤ x} - cdf μ x|) :=
  ⟨1, fun _ ⟨_, hx⟩ ↦ hx ▸ abs_sub_le_one
    measureReal_nonneg measureReal_le_one (cdf_nonneg _ _) (cdf_le_one _ _)⟩

private lemma norm_int_le_one {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E}
    (hf : AEStronglyMeasurable f μ) (hb : ∀ a, ‖f a‖ ≤ 1) : ‖∫ a, f a ∂μ‖ ≤ 1 :=
  (norm_integral_le_integral_norm _).trans <| (integral_mono
    (Integrable.of_bound hf 1 (.of_forall hb)).norm (integrable_const _) hb).trans_eq
    (by simp [probReal_univ])

private lemma norm_int_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) [IsFiniteMeasure P] (f g : Ω → E) (hf : AEStronglyMeasurable f P)
    (hg : AEStronglyMeasurable g P) (hfb : ∀ ω, ‖f ω‖ ≤ 1) (hgb : ∀ ω, ‖g ω‖ ≤ 1)
    {A : Set Ω} (hA : MeasurableSet A) (heq : ∀ ω, ω ∉ A → f ω = g ω) :
    ‖∫ ω, f ω ∂P - ∫ ω, g ω ∂P‖ ≤ 2 * P.real A := by
  have hfi := Integrable.of_bound hf 1 (.of_forall hfb)
  have hgi := Integrable.of_bound hg 1 (.of_forall hgb)
  rw [← integral_sub hfi hgi]
  refine (norm_integral_le_integral_norm _).trans <| (integral_mono (hfi.sub hgi).norm
    ((integrable_const (2 : ℝ)).indicator hA) fun ω ↦ by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]; exact (norm_sub_le _ _).trans (by linarith [hfb ω, hgb ω])
      · rw [Set.indicator_of_notMem hω, Pi.sub_apply, heq ω hω, sub_self, norm_zero]).trans_eq ?_
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul]; ring

private lemma norm_cexp_I_le (a b : ℝ) : ‖Complex.exp ((a : ℂ) * (b : ℝ) * Complex.I)‖ ≤ 1 := by
  rw [show (a : ℂ) * (b : ℝ) * Complex.I = ((a * b : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact (Complex.norm_exp_ofReal_mul_I _).le

private lemma aem_counting (h3 : Assumption3 P N) (t : ℝ≥0) : AEMeasurable (N t) P :=
  (show N t = fun ω ↦ ⌊(N t ω : ℝ)⌋₊ from funext fun _ ↦ (Nat.floor_natCast _).symm) ▸
    Nat.floor_mono.measurable.comp_aemeasurable (h3.memLp t).aestronglyMeasurable.aemeasurable

private lemma aem_totalLoss (h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (n : ℕ) (t : ℝ≥0) : AEMeasurable (totalLoss Gₖ N n t) P :=
  funext (totalLoss_eq_fixedCountTotalLoss Gₖ N n t) ▸ aemeasurable_eval_randomIndex
    (fun m ↦ (measurable_fixedCountTotalLoss h4.measurable_copy n m).aemeasurable)
    (aem_counting h3 t)

private lemma probReal_le_eq_int {X : Ω → ℝ} (hX : AEMeasurable X P) (x : ℝ) :
    P.real {ω | X ω ≤ x} = ∫ ω, (if X ω ≤ x then (1 : ℝ) else 0) ∂P := by
  rw [show (fun ω ↦ if X ω ≤ x then (1 : ℝ) else 0) = (X ⁻¹' Set.Iic x).indicator (fun _ ↦ 1) from
      funext fun ω ↦ by by_cases h : X ω ≤ x <;> simp [h],
    integral_indicator₀ (hX.nullMeasurable measurableSet_Iic), setIntegral_const, smul_eq_mul,
    mul_one]; rfl

private lemma measurable_sum_range_eval {α : Type*} [MeasurableSpace α] {N' : α → ℕ}
    (hN' : Measurable N') {f : α → ℕ → ℝ} (hf : ∀ j, Measurable (f · j)) :
    Measurable (fun a ↦ ∑ j ∈ Finset.range (N' a), f a j) := fun u hu ↦ by
  rw [show (fun a ↦ ∑ j ∈ Finset.range (N' a), f a j) ⁻¹' u = ⋃ m : ℕ,
      (N' ⁻¹' {m}) ∩ ((fun a ↦ ∑ j ∈ Finset.range m, f a j) ⁻¹' u) by ext a; simp]
  exact MeasurableSet.iUnion fun m ↦ (hN' (measurableSet_singleton m)).inter
    ((Finset.measurable_sum _ fun j _ ↦ hf j) hu)

private lemma tendsto_counting_lt [IsProbabilityMeasure P] (h3 : Assumption3 P N)
    (hN_top : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop atTop) (M : ℕ) :
    Tendsto (fun t : ℝ≥0 ↦ P.real {ω | N t ω < M}) atTop (𝓝 0) := by
  have hm t := (aem_counting h3 t).nullMeasurable (measurableSet_Iio (a := M))
  simp_rw [show ∀ t, P.real {ω | N t ω < M} =
      ∫ ω, (N t ⁻¹' Set.Iio M).indicator (fun _ ↦ (1 : ℝ)) ω ∂P from fun t ↦ by
    change P.real (N t ⁻¹' Set.Iio M) = _
    rw [integral_indicator₀ (hm t), setIntegral_const, smul_eq_mul, mul_one]]
  have hlim := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ≥0))
    (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ 1)
    (Eventually.of_forall fun t ↦ (aestronglyMeasurable_const :
      AEStronglyMeasurable (fun _ : Ω ↦ (1 : ℝ)) P).indicator₀ (hm t))
    (Eventually.of_forall fun t ↦ .of_forall fun ω ↦ by by_cases hω : N t ω < M <;> simp [hω])
    (integrable_const 1) (by
      filter_upwards [hN_top] with ω hω
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [hω.eventually (eventually_ge_atTop M)] with t ht
      exact (Set.indicator_of_notMem (not_lt.mpr ht) _).symm)
  rwa [integral_zero] at hlim

private lemma muL_sq_add_sigmaLSq_pos (h1 : Assumption1 P G) (h3 : Assumption3 P N)
    (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) {n : ℕ}
    (hσS : ∀ᶠ t in atTop, 0 < sigmaSSq P Gₖ N n t) : 0 < muL P G n ^ 2 + sigmaLSq P G n := by
  obtain ⟨t, ht⟩ := hσS.exists; rw [sigmaSSq_eq h1 h3 h4 n t] at ht; by_contra hle; push Not at hle
  have hsig : sigmaLSq P G n = 0 := by linarith [sq_nonneg (muL P G n), sigmaLSq_nonneg P G n]
  have hmu : muL P G n = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (muL P G n)])
  simp [hmu, hsig] at ht

private lemma indepFun_counting_fixed {N' : ℝ≥0 → Ω → ℕ} {n : ℕ}
    (h_ind : ∀ t, IndepFun (N' t) (fun ω k ↦ eventLoss Gₖ n k ω) P) (m : ℕ) (t : ℝ≥0) :
    IndepFun (N' t) (fixedCountTotalLoss Gₖ n m) P :=
  funext (fixedCountTotalLoss_eq_sum_eventLoss Gₖ n m) ▸
    (h_ind t).comp measurable_id (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k)

/-- **Theorem 11(a)** (Section 3.4): Standardized fixed-count total loss converges to `N(0,
1)`. -/
theorem thm4_a [IsProbabilityMeasure P] (h1 : Assumption1 P G) (_h2 : Assumption2 P G)
    (_h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) {n : ℕ}
    (hσ : 0 < sigmaLSq P G n) : TendstoInDistribution
      (fun m ω ↦ (fixedCountTotalLoss Gₖ n m ω - (m : ℝ) * muL P G n) /
        (Real.sqrt (m : ℝ) * Real.sqrt (sigmaLSq P G n)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  let σ := Real.sqrt (sigmaLSq P G n); have hL0 := h4.memLp_eventLoss h1 n 0
  let X : ℕ → Ω → ℝ := fun k ω ↦ (eventLoss Gₖ n k ω - muL P G n) / σ
  have h0 : ∫ ω, X 0 ω ∂P = 0 := by
    simp only [X]; rw [integral_div, integral_sub (hL0.integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, h4.integral_eventLoss_eq_muL n 0,
      sub_self, zero_div]
  have h1_sq : ∫ ω, X 0 ω ^ 2 ∂P = 1 := by
    rw [show (fun ω ↦ X 0 ω ^ 2) = fun ω ↦ (eventLoss Gₖ n 0 ω - muL P G n) ^ 2 / σ ^ 2 from
        funext fun ω ↦ by simp [X, div_pow], integral_div, ← h4.integral_eventLoss_eq_muL n 0,
      ← variance_eq_integral hL0.aemeasurable, h4.variance_eventLoss_eq_sigmaLSq n 0,
      Real.sq_sqrt hσ.le, div_self hσ.ne']
  let c : ℕ → ℕ → ℝ := fun m _ ↦ if m = 0 then 0 else (Real.sqrt (m : ℝ))⁻¹
  have hc_max : ∀ ε > 0, ∀ᶠ m in atTop, ∀ j < m, |c m j| ≤ ε := fun ε hε ↦ by
    filter_upwards [eventually_gt_atTop (Nat.floor (ε⁻¹ ^ 2))] with m hm j _
    have hm_gt : ε⁻¹ ^ 2 < m :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_of_lt hm)
    have hp : (0 : ℝ) < m := lt_trans (by positivity) hm_gt
    simp only [c, (Nat.cast_pos.mp hp).ne', ↓reduceIte, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact ((inv_lt_comm₀ hε (Real.sqrt_pos.mpr hp)).mp
      (Real.sqrt_sq (inv_nonneg.mpr hε.le) ▸ Real.sqrt_lt_sqrt (sq_nonneg _) hm_gt)).le
  have heq : (fun m ω ↦ ∑ j ∈ Finset.range m, c m j * X j ω) = fun m ω ↦
      (fixedCountTotalLoss Gₖ n m ω - (m : ℝ) * muL P G n) / (Real.sqrt (m : ℝ) * σ) := by
    ext m ω; by_cases hm : m = 0; · subst hm; simp [c]
    · simp only [c, hm, ↓reduceIte, ← Finset.mul_sum, X, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← fixedCountTotalLoss_eq_sum_eventLoss]
      ring
  exact heq ▸ tendstoInDistribution_sum_mul_of_identDistrib h0 h1_sq
    ((h4.iIndepFun_eventLoss n).comp (fun _ x ↦ (x - muL P G n) / σ) fun _ ↦ by fun_prop)
    (fun k ↦ ((h4.identDistrib_eventLoss n k).trans (h4.identDistrib_eventLoss n 0).symm).comp
      (u := fun x ↦ (x - muL P G n) / σ) (by fun_prop))
    (tendsto_const_nhds.congr' <| eventually_atTop.mpr ⟨1, fun m hm ↦ by
      simp [c, show m ≠ 0 by omega, inv_pow, Real.sq_sqrt (Nat.cast_nonneg m)]⟩)
    hc_max (HasLaw.id (μ := gaussianReal 0 1))

/-- **Theorem 11(b)** (Section 3.4): Standardized random-count dynamic total loss converges
to `N(0, 1)`. -/
theorem thm4_b [IsProbabilityMeasure P] (h1 : Assumption1 P G) (_h2 : Assumption2 P G)
    (h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) {n : ℕ}
    (hσ : 0 < sigmaLSq P G n) (hN_top : ∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop atTop) :
    TendstoInDistribution
      (fun t : ℝ≥0 ↦ fun ω ↦ (totalLoss Gₖ N n t ω - (N t ω : ℝ) * muL P G n) /
        (Real.sqrt (N t ω : ℝ) * Real.sqrt (sigmaLSq P G n)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  let W m ω := (fixedCountTotalLoss Gₖ n m ω - (m : ℝ) * muL P G n) /
    (Real.sqrt (m : ℝ) * Real.sqrt (sigmaLSq P G n))
  let Y t ω := (totalLoss Gₖ N n t ω - (N t ω : ℝ) * muL P G n) /
    (Real.sqrt (N t ω : ℝ) * Real.sqrt (sigmaLSq P G n))
  have hW_m m : Measurable (W m) :=
    ((measurable_fixedCountTotalLoss h4.measurable_copy n m).sub measurable_const).div_const _
  have hY_eq t ω : Y t ω = W (N t ω) ω := by simp only [Y, W, totalLoss_eq_fixedCountTotalLoss]
  have hY_aem t : AEMeasurable (Y t) P := funext (hY_eq t) ▸
    aemeasurable_eval_randomIndex (fun m ↦ (hW_m m).aemeasurable) (aem_counting h3 t)
  rw [tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (v := (1 : ℝ≥0)) one_ne_zero hY_aem (HasLaw.id (μ := gaussianReal 0 1))]
  have h_a := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub (v := (1 : ℝ≥0))
    one_ne_zero (fun m ↦ (hW_m m).aemeasurable) (HasLaw.id (μ := gaussianReal 0 1))).mp
    (thm4_a h1 _h2 h3 h4 hσ)
  have h_disj t : Pairwise fun i j : ℕ ↦ AEDisjoint P (N t ⁻¹' {i}) (N t ⁻¹' {j}) :=
    fun _ _ hij ↦ Disjoint.aedisjoint <| Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.symm.trans hj)
  have h_prob t : Summable (fun m ↦ P.real {ω | N t ω = m}) ∧ ∑' m, P.real {ω | N t ω = m} = 1 := by
    have hm := measure_iUnion₀ (h_disj t) fun m ↦
      (aem_counting h3 t).nullMeasurable (MeasurableSet.singleton m)
    rw [show (⋃ i : ℕ, N t ⁻¹' {i}) = Set.univ by ext ω; simp, measure_univ] at hm
    refine ⟨(ENNReal.hasSum_toReal (hm ▸ ENNReal.one_ne_top)).summable, ?_⟩
    simp_rw [measureReal_def, ← ENNReal.tsum_toReal_eq fun m ↦ measure_ne_top P _]
    exact (congrArg ENNReal.toReal hm.symm).trans ENNReal.toReal_one
  have h_decomp t x :
      P.real {ω | Y t ω ≤ x} = ∑' m, P.real {ω | N t ω = m} * P.real {ω | W m ω ≤ x} := by
    rw [measureReal_def, show {ω | Y t ω ≤ x} = ⋃ m : ℕ, (N t ⁻¹' {m}) ∩ (W m ⁻¹' Set.Iic x) by
        ext ω; simp [hY_eq t ω], measure_iUnion₀ (fun _ _ h ↦ (h_disj t h).mono
        Set.inter_subset_left Set.inter_subset_left) fun m ↦ ((aem_counting h3 t).nullMeasurable
        (MeasurableSet.singleton m)).inter (hW_m m measurableSet_Iic).nullMeasurableSet,
      ENNReal.tsum_toReal_eq fun m ↦ measure_ne_top P _]
    refine tsum_congr fun m ↦ ?_
    rw [show P ((N t ⁻¹' {m}) ∩ (W m ⁻¹' Set.Iic x)) = P (N t ⁻¹' {m}) * P (W m ⁻¹' Set.Iic x) from
      ((indepFun_counting_fixed (h4.indepFun_counting_eventLoss n) m t).comp measurable_id
        ((measurable_id.sub_const _).div_const _)).measure_inter_preimage_eq_mul {m} (Set.Iic x)
        (measurableSet_singleton m) measurableSet_Iic, ENNReal.toReal_mul]; rfl
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (h_a.eventually (gt_mem_nhds (half_pos hε)))
  filter_upwards [(tendsto_counting_lt h3 hN_top M).eventually (gt_mem_nhds (half_pos hε))]
    with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((abs_nonneg _).trans
    (le_csSup (bddAbove_abs_cdf_sub P (Y t) _) ⟨0, rfl⟩))]
  refine (csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_).trans_lt
    (by linarith : P.real {ω | N t ω < M} + ε / 2 < ε)
  subst hx; obtain ⟨hsum, htsum⟩ := h_prob t
  let p m := P.real {ω | N t ω = m}; let δ m := P.real {ω | W m ω ≤ x} - cdf (gaussianReal 0 1) x
  have hδ1 m : |δ m| ≤ 1 :=
    abs_sub_le_one measureReal_nonneg measureReal_le_one (cdf_nonneg _ _) (cdf_le_one _ _)
  have hs_abs : Summable (fun m ↦ p m * |δ m|) := hsum.of_nonneg_of_le
    (fun _ ↦ by positivity) fun m ↦ mul_le_of_le_one_right measureReal_nonneg (hδ1 m)
  have hnorm m : p m * |δ m| = ‖p m * δ m‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
  refine le_trans ?_ ((hs_abs.sum_add_tsum_nat_add M).symm.trans_le (add_le_add ?_ ?_))
  · have hs1 : Summable (fun m ↦ p m * P.real {ω | W m ω ≤ x}) := hsum.of_nonneg_of_le
      (fun _ ↦ by positivity) fun _ ↦ mul_le_of_le_one_right measureReal_nonneg measureReal_le_one
    have hdiff : P.real {ω | Y t ω ≤ x} - cdf (gaussianReal 0 1) x = ∑' m, p m * δ m := by
      conv_lhs => rw [h_decomp t x, ← one_mul (cdf _ x), ← htsum, ← tsum_mul_right]
      rw [← hs1.tsum_sub (hsum.mul_right _)]; exact tsum_congr fun m ↦ by dsimp [p, δ]; ring
    dsimp only; rw [hdiff]
    exact (norm_tsum_le_tsum_norm (hs_abs.congr hnorm)).trans_eq (tsum_congr fun m ↦ (hnorm m).symm)
  · rw [measureReal_def, show {ω | N t ω < M} = ⋃ m ∈ Finset.range M, N t ⁻¹' {m} by
        ext ω; simp [Finset.mem_range], measure_biUnion_finset₀ (fun _ _ _ _ h ↦ h_disj t h)
        (fun m _ ↦ (aem_counting h3 t).nullMeasurable (MeasurableSet.singleton m)),
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
    exact Finset.sum_le_sum fun m _ ↦ mul_le_of_le_one_right measureReal_nonneg (hδ1 m)
  · refine ((hs_abs.comp_injective (add_left_injective M)).tsum_le_tsum (fun m ↦
      mul_le_mul_of_nonneg_left ((le_csSup (bddAbove_abs_cdf_sub P (W (m + M)) _) ⟨x, rfl⟩).trans
        (hM (m + M) (by omega)).le) measureReal_nonneg)
      (((summable_nat_add_iff M).mpr hsum).mul_right _)).trans ?_
    rw [tsum_mul_right]; refine mul_le_of_le_one_left (half_pos hε).le ?_
    have hsum_eq := hsum.sum_add_tsum_nat_add M; rw [htsum] at hsum_eq
    linarith [Finset.sum_nonneg (s := Finset.range M) (f := p) fun _ _ ↦ measureReal_nonneg]

private lemma charFun_totalLoss_poisson [IsProbabilityMeasure P]
    (h1 : Assumption1 P G) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    {N' : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN' : IsHomogeneousPoissonProcess P N' r)
    {n : ℕ} (h_ind : ∀ t, IndepFun (N' t) (fun ω k ↦ eventLoss Gₖ n k ω) P)
    (t : ℝ≥0) (α : ℝ) :
    ∫ ω, Complex.exp ((α : ℂ) * (totalLoss Gₖ N' n t ω : ℝ) * Complex.I) ∂P =
      Complex.exp ((((r : ℝ) * (t : ℝ) : ℝ) : ℂ) *
        (charFun (P.map (eventLoss Gₖ n 0)) α - 1)) := by
  let f : Ω → ℂ := fun ω ↦ Complex.exp ((α : ℂ) * (totalLoss Gₖ N' n t ω : ℝ) * Complex.I)
  have hf_m : Measurable f := by
    have := measurable_totalLoss h4.measurable_copy (hN'.isCountingProcess.measurable t) n; fun_prop
  have h_univ : (⋃ m : ℕ, N' t ⁻¹' {m}) = Set.univ := by ext ω; simp
  have hsum1 := hasSum_integral_iUnion (μ := P) (f := f)
    (fun m ↦ hN'.isCountingProcess.measurable t (MeasurableSet.singleton m))
    (fun _ _ h ↦ Set.disjoint_left.mpr fun _ hi hj ↦ h (hi.symm.trans hj))
    (by rw [h_univ, integrableOn_univ]
        exact Integrable.of_bound hf_m.aestronglyMeasurable 1
          (.of_forall fun _ ↦ norm_cexp_I_le _ _))
  rw [h_univ, Measure.restrict_univ] at hsum1
  let ch := charFun (P.map (eventLoss Gₖ n 0)) α
  have hpiece m : ∫ ω in N' t ⁻¹' {m}, f ω ∂P = ((P.real (N' t ⁻¹' {m}) : ℝ) : ℂ) * ch ^ m := by
    have hm_set := hN'.isCountingProcess.measurable t (MeasurableSet.singleton m)
    let g₁ : Ω → ℂ := (N' t ⁻¹' {m}).indicator fun _ ↦ 1
    let g₂ : Ω → ℂ := fun ω ↦ Complex.exp ((α : ℂ) * (fixedCountTotalLoss Gₖ n m ω : ℝ) * Complex.I)
    have h_ae : (N' t ⁻¹' {m}).indicator f = fun ω ↦ g₁ ω * g₂ ω := by
      ext ω; by_cases hω : ω ∈ N' t ⁻¹' {m}
      · simp [f, g₁, g₂, totalLoss_eq_fixedCountTotalLoss, show N' t ω = m from hω]
      · simp [g₁, Set.indicator_of_notMem hω]
    have hind : IndepFun g₁ g₂ P := by
      rw [show g₁ = (fun k : ℕ ↦ if k = m then (1 : ℂ) else 0) ∘ N' t from funext fun ω ↦ by
          by_cases hω : N' t ω = m <;> simp [g₁, hω]]
      exact (indepFun_counting_fixed h_ind m t).comp (measurable_of_countable _)
        (show Measurable (fun x : ℝ ↦ Complex.exp ((α : ℂ) * (x : ℂ) * Complex.I)) by fun_prop)
    have hfm := measurable_fixedCountTotalLoss h4.measurable_copy n m
    rw [← integral_indicator hm_set, h_ae, hind.integral_fun_mul_eq_mul_integral
        (measurable_const.indicator hm_set).aestronglyMeasurable
        (show Measurable g₂ by fun_prop).aestronglyMeasurable,
      integral_indicator hm_set, setIntegral_const, Complex.real_smul, mul_one]; congr 1
    rw [show ∫ ω, g₂ ω ∂P = charFun (P.map (fixedCountTotalLoss Gₖ n m)) α by
        rw [charFun_apply_real, integral_map hfm.aemeasurable (by fun_prop)],
      show fixedCountTotalLoss Gₖ n m = fun ω ↦ ∑ k ∈ Finset.range m, eventLoss Gₖ n k ω from
        funext (fixedCountTotalLoss_eq_sum_eventLoss Gₖ n m), ((h4.iIndepFun_eventLoss n).restrict
        (Finset.range m)).charFun_map_fun_finsetSum_eq_prod fun k _ ↦
        (h4.memLp_eventLoss h1 n k).aemeasurable]
    simp only [Finset.prod_apply]
    rw [Finset.prod_congr rfl fun k _ ↦ congrArg (fun μ ↦ charFun μ α)
      ((h4.identDistrib_eventLoss n k).trans (h4.identDistrib_eventLoss n 0).symm).map_eq]
    simp [ch]
  have hsum2 : HasSum (fun m : ℕ ↦ ((P.real (N' t ⁻¹' {m}) : ℝ) : ℂ) * ch ^ m)
      (Complex.exp ((((r : ℝ) * (t : ℝ) : ℝ) : ℂ) * (ch - 1))) := by
    have hprob m : P.real (N' t ⁻¹' {m}) = Real.exp (-((r : ℝ) * (t : ℝ))) *
        ((r : ℝ) * (t : ℝ)) ^ m / (Nat.factorial m : ℝ) := by
      change P.real {ω | N' t ω = m} = _; simpa [poissonMeasure_real_singleton] using
        (hN'.hasLaw_eval t).measureReal_eq (p := fun k : ℕ ↦ k = m) (measurableSet_singleton m)
    have hser := (NormedSpace.expSeries_div_hasSum_exp ((((r : ℝ) * (t : ℝ) : ℝ) : ℂ) *
      ch)).mul_left (Complex.exp (-(((r : ℝ) * (t : ℝ) : ℝ) : ℂ)))
    rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add, show -(((r : ℝ) * (t : ℝ) : ℝ) : ℂ) +
        (((r : ℝ) * (t : ℝ) : ℝ) : ℂ) * ch = (((r : ℝ) * (t : ℝ) : ℝ) : ℂ) * (ch - 1) by ring]
      at hser
    exact hser.congr_fun fun m ↦ by rw [hprob m]; push_cast; rw [mul_pow]; ring
  exact hsum1.unique (hsum2.congr_fun hpiece)

private lemma tendsto_charFun_normalized_totalLoss_poisson [IsProbabilityMeasure P]
    (h1 : Assumption1 P G) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    {N' : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hr : 0 < r) (hN' : IsHomogeneousPoissonProcess P N' r)
    {n : ℕ} (h_ind : ∀ t, IndepFun (N' t) (fun ω k ↦ eventLoss Gₖ n k ω) P)
    (hvL : 0 < muL P G n ^ 2 + sigmaLSq P G n) (u : ℝ) :
    Tendsto (fun t : ℝ≥0 ↦ charFun (P.map fun ω ↦
        (totalLoss Gₖ N' n t ω - (r : ℝ) * (t : ℝ) * muL P G n) /
          Real.sqrt ((r : ℝ) * (t : ℝ) * (muL P G n ^ 2 + sigmaLSq P G n))) u)
      atTop (𝓝 (charFun (gaussianReal 0 1) u)) := by
  let L₀ := eventLoss Gₖ n 0; let μL := muL P G n; let vL := μL ^ 2 + sigmaLSq P G n
  have hL0 := h4.memLp_eventLoss h1 n 0
  have hint_map : MemLp (id : ℝ → ℝ) 2 (P.map L₀) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hL0.aemeasurable).mpr hL0
  have h_littleO : (fun v : ℝ ↦ charFun (P.map L₀) v -
      (1 + (μL : ℂ) * v * Complex.I - (vL : ℂ) * v ^ 2 / 2)) =o[𝓝 0] fun v : ℝ ↦ v ^ 2 := by
    have hL0_sq : P[L₀ ^ 2] = vL := by
      have hvar := variance_eq_sub hL0; simp only [Pi.pow_apply] at hvar
      rw [h4.integral_eventLoss_eq_muL n 0, h4.variance_eventLoss_eq_sigmaLSq n 0] at hvar
      change sigmaLSq P G n = P[L₀ ^ 2] - μL ^ 2 at hvar; dsimp only [vL]; linarith
    have hev v : taylorWithinEval (charFun (P.map L₀)) 2 Set.univ 0 v =
        1 + (μL : ℂ) * v * Complex.I - (vL : ℂ) * v ^ 2 / 2 := by
      rw [taylorWithinEval_charFun_two_zero hL0.aemeasurable hint_map v,
        h4.integral_eventLoss_eq_muL n 0, hL0_sq]
    simpa only [hev, sub_zero] using
      taylor_isLittleO_univ (x₀ := (0 : ℝ)) (contDiff_charFun hint_map)
  let α : ℝ≥0 → ℝ := fun t ↦ u / Real.sqrt ((r : ℝ) * (t : ℝ) * vL)
  have hα_zero : Tendsto α atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop
      (NNReal.coe_pos.mpr hr)).atTop_mul_const hvL))
  have h_exp_lim : Tendsto (fun t : ℝ≥0 ↦ (((r : ℝ) * (t : ℝ) : ℝ) : ℂ) *
      (charFun (P.map L₀) (α t) - 1 - ((α t * μL : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 (-(u : ℂ) ^ 2 / 2)) := by
    by_cases hu : u = 0; · subst hu; simp [α]
    · have hdiv : Tendsto (fun v : ℝ ↦ (charFun (P.map L₀) v - (1 + (μL : ℂ) * v * Complex.I -
          (vL : ℂ) * v ^ 2 / 2)) / (v : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 0) :=
        ((h_littleO.mono nhdsWithin_le_nhds).trans_isBigO
          (Asymptotics.isBigO_of_le _ fun _ ↦ by simp)).tendsto_div_nhds_zero
      have hα_ne : ∀ᶠ t : ℝ≥0 in atTop, α t ≠ 0 :=
        eventually_gt_atTop (0 : ℝ≥0) |>.mono fun t ht ↦ div_ne_zero hu
          (Real.sqrt_pos.mpr (mul_pos (mul_pos (NNReal.coe_pos.mpr hr)
            (NNReal.coe_pos.mpr ht)) hvL)).ne'
      have h_rem := ((hdiv.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hα_zero hα_ne)).const_mul ((u ^ 2 / vL : ℝ) : ℂ)).const_add (-(u : ℂ) ^ 2 / 2)
      rw [mul_zero, add_zero] at h_rem; refine h_rem.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
      have hrt : 0 < (r : ℝ) * (t : ℝ) * vL :=
        mul_pos (mul_pos (NNReal.coe_pos.mpr hr) (NNReal.coe_pos.mpr ht)) hvL
      have hsq : (Real.sqrt ((r : ℝ) * (t : ℝ) * vL) : ℂ) ^ 2 = ((r : ℝ) * (t : ℝ) * vL : ℂ) := by
        norm_cast; exact Real.sq_sqrt hrt.le
      dsimp only [Function.comp_def, α]; push_cast; rw [div_pow, hsq]
      simp only [div_eq_mul_inv, mul_inv]
      have hne_vL : (vL : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvL.ne'
      have hne_r : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr hr).ne'
      have hne_t : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr ht).ne'
      have hne_u : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
      field_simp [hne_vL, hne_r, hne_t, hne_u]
      ring
  have hchar (t : ℝ≥0) :
      charFun (P.map fun ω ↦ (totalLoss Gₖ N' n t ω - (r : ℝ) * (t : ℝ) * μL) /
          Real.sqrt ((r : ℝ) * (t : ℝ) * vL)) u = Complex.exp ((((r : ℝ) * (t : ℝ) : ℝ) : ℂ) *
            (charFun (P.map L₀) (α t) - 1 - ((α t * μL : ℝ) : ℂ) * Complex.I)) := by
    let s := Real.sqrt ((r : ℝ) * (t : ℝ) * vL); let m := (r : ℝ) * (t : ℝ) * μL
    rw [charFun_apply_real, integral_map (((measurable_totalLoss h4.measurable_copy
        (hN'.isCountingProcess.measurable t) n).sub_const m).div_const s).aemeasurable
        (by fun_prop), show (fun ω ↦ Complex.exp ((u : ℂ) *
          (((totalLoss Gₖ N' n t ω - m) / s : ℝ) : ℂ) * Complex.I)) =
        fun ω ↦ Complex.exp ((-(u * m / s : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((u / s : ℝ) : ℂ) * (totalLoss Gₖ N' n t ω : ℝ) * Complex.I) from
        funext fun ω ↦ by rw [← Complex.exp_add]; congr 1; push_cast; ring,
      integral_const_mul, charFun_totalLoss_poisson h1 h4 hN' h_ind t (u / s), ← Complex.exp_add]
    congr 1; dsimp only [m, s, α]; push_cast; ring
  rw [charFun_gaussianReal]; simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one,
    Complex.ofReal_one, one_mul, zero_sub, show -((u : ℂ) ^ 2 / 2) = -(u : ℂ) ^ 2 / 2 by ring]
  exact ((Complex.continuous_exp.tendsto _).comp h_exp_lim).congr fun t ↦ (hchar t).symm

private lemma rmk3b_a_aux [IsProbabilityMeasure P]
    (h1 : Assumption1 P G) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    {N' : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hr : 0 < r) (hN' : IsHomogeneousPoissonProcess P N' r)
    {n : ℕ} (h_ind : ∀ t, IndepFun (N' t) (fun ω k ↦ eventLoss Gₖ n k ω) P)
    (hvL : 0 < muL P G n ^ 2 + sigmaLSq P G n) :
    Tendsto (fun t : ℝ≥0 ↦ sSup (Set.range fun x : ℝ ↦
      |P.real {ω | totalLoss Gₖ N' n t ω ≤ x} -
        cdf (gaussianReal ((r : ℝ) * (t : ℝ) * muL P G n)
          ⟨(r : ℝ) * (t : ℝ) * (muL P G n ^ 2 + sigmaLSq P G n),
            mul_nonneg (mul_nonneg r.coe_nonneg t.coe_nonneg)
              (add_nonneg (sq_nonneg _) (sigmaLSq_nonneg P G n))⟩) x|))
      atTop (𝓝 0) := by
  have hm t : Measurable fun ω ↦ (totalLoss Gₖ N' n t ω - (r : ℝ) * (t : ℝ) * muL P G n) /
      Real.sqrt ((r : ℝ) * (t : ℝ) * (muL P G n ^ 2 + sigmaLSq P G n)) :=
    ((measurable_totalLoss h4.measurable_copy (hN'.isCountingProcess.measurable t) n).sub_const
      _).div_const _
  have hpolya := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (v := (1 : ℝ≥0)) one_ne_zero (fun t ↦ (hm t).aemeasurable)
    (HasLaw.id (μ := gaussianReal 0 1))).mp <| TendstoInDistribution.of_tendsto_charFun_filter
    (fun t ↦ (hm t).aemeasurable) aemeasurable_id fun u ↦ by
      rw [Measure.map_id]
      exact tendsto_charFun_normalized_totalLoss_poisson h1 h4 hr hN' h_ind hvL u
  refine hpolya.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  let m := (r : ℝ) * (t : ℝ) * muL P G n
  let v := (r : ℝ) * (t : ℝ) * (muL P G n ^ 2 + sigmaLSq P G n)
  have hvp : 0 < v := mul_pos (mul_pos (NNReal.coe_pos.mpr hr) (NNReal.coe_pos.mpr ht)) hvL
  let e : ℝ ≃ ℝ := ⟨fun x ↦ (x - m) / Real.sqrt v, fun y ↦ y * Real.sqrt v + m,
    fun _ ↦ by field_simp [(Real.sqrt_pos.mpr hvp).ne']; ring,
    fun _ ↦ by field_simp [(Real.sqrt_pos.mpr hvp).ne']; ring⟩
  rw [← e.surjective.range_comp]; congr 2; ext x
  have hset : {ω | (totalLoss Gₖ N' n t ω - m) / Real.sqrt v ≤ e x} =
      {ω | totalLoss Gₖ N' n t ω ≤ x} := by
    ext ω; simp only [Set.mem_ofPred_eq, e]
    exact (div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hvp)).trans (sub_le_sub_iff_right m)
  dsimp only [Function.comp_def, m, v] at hset ⊢
  let vnn : ℝ≥0 := ⟨v, hvp.le⟩
  have hvn : vnn ≠ 0 := by intro h; exact hvp.ne' (congrArg Subtype.val h)
  have hv_eq : (⟨(r : ℝ) * (t : ℝ) * (muL P G n ^ 2 + sigmaLSq P G n),
      mul_nonneg (mul_nonneg r.coe_nonneg t.coe_nonneg)
        (add_nonneg (sq_nonneg _) (sigmaLSq_nonneg P G n))⟩ : ℝ≥0) = vnn := rfl
  rw [hset, hv_eq]
  change |P.real {ω | totalLoss Gₖ N' n t ω ≤ x} - (cdf (gaussianReal 0 1)) (e x)| =
    |P.real {ω | totalLoss Gₖ N' n t ω ≤ x} - (cdf (gaussianReal m vnn)) x|
  rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m hvn x]
  rfl

/-- **Theorem 12(a)** (Section 3.4): Homogeneous Poisson total loss normalized by `r t`
converges to `N(0, 1)`. -/
theorem thm4b_a [IsProbabilityMeasure P] (h1 : Assumption1 P G) (_h2 : Assumption2 P G)
    (h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) {r : ℝ≥0} (hr : 0 < r)
    (hN : IsHomogeneousPoissonProcess P N r) {n : ℕ}
    (hσS : ∀ᶠ t in atTop, 0 < sigmaSSq P Gₖ N n t) : TendstoInDistribution
      (fun t : ℝ≥0 ↦ fun ω ↦ (totalLoss Gₖ N n t ω - (r : ℝ) * (t : ℝ) * muL P G n) /
        Real.sqrt ((r : ℝ) * (t : ℝ) * (muL P G n ^ 2 + sigmaLSq P G n)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  exact TendstoInDistribution.of_tendsto_charFun_filter (fun t ↦ (((measurable_totalLoss
    h4.measurable_copy (hN.isCountingProcess.measurable t) n).sub_const _).div_const
      _).aemeasurable) aemeasurable_id fun u ↦ by
    rw [Measure.map_id]; exact tendsto_charFun_normalized_totalLoss_poisson h1 h4 hr hN
      (h4.indepFun_counting_eventLoss n) (muL_sq_add_sigmaLSq_pos h1 h3 h4 hσS) u

/-- **Remark 13(a)** (Section 3.4): Uniform Gaussian CDF approximation for homogeneous
Poisson total loss. -/
theorem rmk3b_a (h1 : Assumption1 P G) (_h2 : Assumption2 P G) (h3 : Assumption3 P N)
    (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) {r : ℝ≥0} (hr : 0 < r)
    (hN : IsHomogeneousPoissonProcess P N r) {n : ℕ}
    (hσS : ∀ᶠ t in atTop, 0 < sigmaSSq P Gₖ N n t) :
    Tendsto (fun t : ℝ≥0 ↦ sSup (Set.range fun x : ℝ ↦
      |P.real {ω | totalLoss Gₖ N n t ω ≤ x} -
        cdf (gaussianReal ((r : ℝ) * (t : ℝ) * muL P G n)
          ⟨(r : ℝ) * (t : ℝ) * (muL P G n ^ 2 + sigmaLSq P G n),
            mul_nonneg (mul_nonneg r.coe_nonneg t.coe_nonneg)
              (add_nonneg (sq_nonneg _) (sigmaLSq_nonneg P G n))⟩) x|))
      atTop (𝓝 0) :=
  have := h4.isProbabilityMeasure
  rmk3b_a_aux h1 h4 hr hN (h4.indepFun_counting_eventLoss n) (muL_sq_add_sigmaLSq_pos h1 h3 h4 hσS)

private noncomputable def qDyad (d : ℕ) (s : ℝ≥0) (k : ℕ) : ℚ :=
  ((Nat.floor ((s : ℝ) * (2 : ℝ) ^ k) + d : ℕ) : ℚ) / (2 : ℚ) ^ k

private lemma qDyad_bounds (s : ℝ≥0) (k : ℕ) :
    0 ≤ (qDyad 0 s k : ℝ) ∧ (qDyad 0 s k : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ (qDyad 1 s k : ℝ) ∧
      (qDyad 1 s k : ℝ) - (qDyad 0 s k : ℝ) = (2 : ℝ)⁻¹ ^ k := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  dsimp only [qDyad]; push_cast; simp only [add_zero]
  refine ⟨by positivity, (div_le_iff₀ h2).mpr (Nat.floor_le (by positivity)),
    ((lt_div_iff₀ h2).mpr (Nat.lt_floor_add_one ((s : ℝ) * (2 : ℝ) ^ k))).le, ?_⟩
  rw [← sub_div, add_sub_cancel_left, one_div, inv_pow]

private lemma measurable_eval_qDyad (d k : ℕ) :
    Measurable (fun p : ℝ≥0 × (ℚ → ℕ) ↦ p.2 (qDyad d p.1 k)) := fun s hs ↦ by
  have hg : Measurable (fun t : ℝ≥0 ↦ qDyad d t k) := (measurable_of_countable
    (fun m : ℕ ↦ ((m + d : ℕ) : ℚ) / (2 : ℚ) ^ k)).comp (Monotone.measurable fun _ _ h ↦
      Nat.floor_mono (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr h) (by positivity)))
  rw [show (fun p : ℝ≥0 × (ℚ → ℕ) ↦ p.2 (qDyad d p.1 k)) ⁻¹' s = ⋃ q : ℚ,
      ((fun p : ℝ≥0 × (ℚ → ℕ) ↦ qDyad d p.1 k) ⁻¹' {q}) ∩ ((fun p ↦ p.2 q) ⁻¹' s) by
    ext p; simp [eq_comm]]
  exact MeasurableSet.iUnion fun q ↦ ((hg.comp measurable_fst) (measurableSet_singleton q)).inter
    (((measurable_pi_apply q).comp measurable_snd) hs)

omit [MeasurableSpace Ω] in
private lemma eventLoss_eq_pi (n : ℕ) :
    (fun ω k ↦ eventLoss Gₖ n k ω) = (fun g : ℕ → ℕ × ℕ → ℝ ↦ fun k ↦
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, g k (i, j)) ∘ (fun ω k p ↦ Gₖ k p ω) :=
  funext fun ω ↦ funext fun k ↦ eventLoss_def Gₖ n k ω

private lemma measurable_eventLoss_pi (n : ℕ) :
    Measurable (fun g : ℕ → ℕ × ℕ → ℝ ↦ fun k ↦
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, g k (i, j)) :=
  Measurable.of_eval fun k ↦ Finset.measurable_sum _ fun i _ ↦
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply (i, j)).comp (measurable_pi_apply k)

private abbrev coxSig (Ntilde : ℝ≥0 → Ω → ℕ) (T : ℝ≥0 → Ω → ℝ≥0)
    (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ) : Fin 3 → MeasurableSpace Ω
  | 0 => MeasurableSpace.comap (fun ω t ↦ Ntilde t ω) inferInstance
  | 1 => MeasurableSpace.comap (fun ω t ↦ T t ω) inferInstance
  | 2 => MeasurableSpace.comap (fun ω k p ↦ Gₖ k p ω) inferInstance

private lemma cox_indep_ntilde_eventLoss {Ntilde : ℝ≥0 → Ω → ℕ} {T : ℝ≥0 → Ω → ℝ≥0}
    (hindep : iIndep (coxSig Ntilde T Gₖ) P) (n : ℕ) (t : ℝ≥0) :
    IndepFun (Ntilde t) (fun ω k ↦ eventLoss Gₖ n k ω) P := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le (hindep.indep (by decide : (0 : Fin 3) ≠ 2))
    (by rw [show (Ntilde t : Ω → ℕ) = (fun g : ℝ≥0 → ℕ ↦ g t) ∘ (fun ω s ↦ Ntilde s ω) from rfl,
          ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_pi_apply t).comap_le)
    (by rw [eventLoss_eq_pi (Gₖ := Gₖ) n, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_eventLoss_pi n).comap_le)

private lemma cox_indep_T_ntildeQ_eventLoss {Ntilde : ℝ≥0 → Ω → ℕ}
    (hNtilde : IsCountingProcess Ntilde) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    {T : ℝ≥0 → Ω → ℝ≥0} (hT : ∀ t, Measurable (T t))
    (hindep : iIndep (coxSig Ntilde T Gₖ) P) (n : ℕ) (t : ℝ≥0) : IndepFun (T t)
      (fun ω ↦ (fun q : ℚ ↦ Ntilde (Real.toNNReal q) ω, fun k ↦ eventLoss Gₖ n k ω)) P := by
  let m := coxSig Ntilde T Gₖ
  have hm_le : ∀ i, m i ≤ ‹MeasurableSpace Ω› := fun i ↦ by
    fin_cases i
    · exact measurable_iff_comap_le.mp (Measurable.of_eval hNtilde.measurable)
    · exact measurable_iff_comap_le.mp (Measurable.of_eval hT)
    · exact measurable_iff_comap_le.mp
        (Measurable.of_eval fun k ↦ Measurable.of_eval fun p ↦ h4.measurable_copy k p)
  have hm1 : MeasurableSpace.comap (T t) inferInstance ≤ m 1 := by
    rw [show T t = (fun g : ℝ≥0 → ℝ≥0 ↦ g t) ∘ (fun ω s ↦ T s ω) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply t).comap_le
  have hm0 : MeasurableSpace.comap (fun ω (q : ℚ) ↦ Ntilde (Real.toNNReal q) ω) inferInstance ≤
      m 0 := by
    rw [show (fun ω (q : ℚ) ↦ Ntilde (Real.toNNReal q) ω) =
        (fun (g : ℝ≥0 → ℕ) (q : ℚ) ↦ g (Real.toNNReal (q : ℝ))) ∘ (fun ω s ↦ Ntilde s ω)
        from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Measurable.of_eval fun q : ℚ ↦ measurable_pi_apply (Real.toNNReal (q : ℝ))).comap_le
  have hm2 : MeasurableSpace.comap (fun ω k ↦ eventLoss Gₖ n k ω) inferInstance ≤ m 2 := by
    rw [eventLoss_eq_pi (Gₖ := Gₖ) n, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_eventLoss_pi n).comap_le
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le (indep_iSup_of_disjoint hm_le hindep (S := ({1} : Set (Fin 3)))
      (T := ({0, 2} : Set (Fin 3))) (Set.disjoint_left.mpr fun i _ _ ↦ by fin_cases i <;> simp_all))
    (hm1.trans (le_biSup m (by simp))) (measurable_iff_comap_le.mp <|
      (measurable_iff_comap_le.mpr (hm0.trans (le_biSup m (by simp)))).prodMk
      (measurable_iff_comap_le.mpr (hm2.trans (le_biSup m (by simp)))))

private lemma cox_fubini_and_measurable [IsProbabilityMeasure P]
    (h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    {Ntilde : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hNtilde : IsHomogeneousPoissonProcess P Ntilde r)
    {T : ℝ≥0 → Ω → ℝ≥0} (hT : ∀ t, Measurable (T t)) (hN_eq : ∀ t ω, N t ω = Ntilde (T t ω) ω)
    (hindep : iIndep (coxSig Ntilde T Gₖ) P) (n : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (Φ : ℝ≥0 → ℝ → E) (hΦ_m : Measurable (Function.uncurry Φ)) (hΦ_b : ∀ s y, ‖Φ s y‖ ≤ 1) :
    Measurable (fun s : ℝ≥0 ↦ ∫ ω, Φ s (totalLoss Gₖ Ntilde n s ω) ∂P) ∧
      ∀ t, ∫ ω, Φ (T t ω) (totalLoss Gₖ N n t ω) ∂P =
        ∫ s : ℝ≥0, (∫ ω, Φ s (totalLoss Gₖ Ntilde n s ω) ∂P) ∂(P.map (T t)) := by
  let f₀ ω (q : ℚ) := Ntilde (Real.toNNReal q) ω; let f₂ ω k := eventLoss Gₖ n k ω
  have hf₀_m : Measurable f₀ :=
    Measurable.of_eval fun q ↦ hNtilde.isCountingProcess.measurable (Real.toNNReal q)
  have hf₂_m : Measurable f₂ :=
    Measurable.of_eval fun k ↦ measurable_eventLoss (h4.measurable_copy k) n
  let lo k s (f : ℚ → ℕ) := f (qDyad 0 s k); let hi k s (f : ℚ → ℕ) := f (qDyad 1 s k)
  let Ψ_k k (p : ℝ≥0 × ((ℚ → ℕ) × (ℕ → ℝ))) : E :=
    Φ p.1 (∑ j ∈ Finset.range (hi k p.1 p.2.1), p.2.2 j)
  have hΨ_m k : Measurable (Ψ_k k) := hΦ_m.comp (measurable_fst.prodMk
    (measurable_sum_range_eval ((measurable_eval_qDyad 1 k).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) fun j ↦
      (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)))
  let g_k k s : E := ∫ ω, Ψ_k k (s, (f₀ ω, f₂ ω)) ∂P
  let g s : E := ∫ ω, Φ s (totalLoss Gₖ Ntilde n s ω) ∂P
  let ε_k k : ℝ := 1 - Real.exp (-((r : ℝ) * (2 : ℝ)⁻¹ ^ k))
  have hε_nn k : 0 ≤ ε_k k := sub_nonneg.mpr <|
    Real.exp_le_one_iff.mpr <| neg_nonpos.mpr <| mul_nonneg r.coe_nonneg (by positivity)
  have hε_lim : Tendsto ε_k atTop (𝓝 0) := by
    have hp : Tendsto (fun k : ℕ ↦ -(r : ℝ) * (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul (-(r : ℝ))
    simpa [ε_k, neg_mul, Real.exp_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((Real.continuous_exp.tendsto 0).comp hp)
  let S_bad k : Set (ℝ≥0 × (ℚ → ℕ)) := {p | lo k p.1 p.2 ≠ hi k p.1 p.2}
  have hS_bad k : MeasurableSet (S_bad k) :=
    (measurableSet_eq_fun (measurable_eval_qDyad 0 k) (measurable_eval_qDyad 1 k)).compl
  have hm_slice k s : P {ω | lo k s (f₀ ω) ≠ hi k s (f₀ ω)} ≤ ENNReal.ofReal (ε_k k) := by
    let l_k := Real.toNNReal (qDyad 0 s k : ℝ); let u_k := Real.toNNReal (qDyad 1 s k : ℝ)
    have hqb := qDyad_bounds s k; have hhi_nn := hqb.1.trans (hqb.2.1.trans hqb.2.2.1)
    have hlu : l_k ≤ u_k := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hqb.1, Real.coe_toNNReal _ hhi_nn]
      exact hqb.2.1.trans hqb.2.2.1
    refine (measure_mono (t := {ω | Ntilde u_k ω - Ntilde l_k ω ≠ 0}) fun ω hω ↦
      Nat.sub_ne_zero_of_lt ((hNtilde.isCountingProcess.monotone ω hlu).lt_of_ne hω)).trans ?_
    have hmeas : Measurable (fun ω ↦ Ntilde u_k ω - Ntilde l_k ω) :=
      (hNtilde.isCountingProcess.measurable u_k).sub (hNtilde.isCountingProcess.measurable l_k)
    rw [show {ω | Ntilde u_k ω - Ntilde l_k ω ≠ 0} =
        ((fun ω ↦ Ntilde u_k ω - Ntilde l_k ω) ⁻¹' {0})ᶜ by ext; simp,
      measure_compl (hmeas (MeasurableSet.singleton 0)) (measure_ne_top P _), measure_univ]
    change 1 - P {ω | Ntilde u_k ω - Ntilde l_k ω = 0} ≤ _
    rw [(hNtilde.hasLaw_sub hlu).measure_eq (MeasurableSet.singleton 0),
      Set.ofPred_eq_eq_singleton, poissonMeasure_singleton]
    simp only [NNReal.coe_mul, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [NNReal.coe_sub hlu, Real.coe_toNNReal _ hhi_nn, Real.coe_toNNReal _ hqb.1, hqb.2.2.2,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
  have h_eq_slice k s ω (h : lo k s (f₀ ω) = hi k s (f₀ ω)) :
      Ψ_k k (s, (f₀ ω, f₂ ω)) = Φ s (totalLoss Gₖ Ntilde n s ω) := by
    have hqb := qDyad_bounds s k
    have hlo : lo k s (f₀ ω) ≤ Ntilde s ω :=
      hNtilde.isCountingProcess.monotone ω (Real.toNNReal_le_iff_le_coe.mpr hqb.2.1)
    have hhi : Ntilde s ω ≤ hi k s (f₀ ω) := hNtilde.isCountingProcess.monotone ω
      ((Real.le_toNNReal_iff_coe_le (hqb.1.trans (hqb.2.1.trans hqb.2.2.1))).mpr hqb.2.2.1)
    have hN_eq_hi : hi k s (f₀ ω) = Ntilde s ω := le_antisymm (h ▸ hlo) hhi
    dsimp only [Ψ_k]; rw [hN_eq_hi, ← totalLoss_eq_sum_eventLoss]
  have hg_eq k s : g_k k s = ∫ q, Ψ_k k (s, q) ∂(P.map (fun ω ↦ (f₀ ω, f₂ ω))) :=
    (integral_map (hf₀_m.prodMk hf₂_m).aemeasurable
      ((hΨ_m k).comp measurable_prodMk_left).aestronglyMeasurable).symm
  have hg_m k : Measurable (g_k k) :=
    (funext (hg_eq k)) ▸ ((hΨ_m k).stronglyMeasurable (β := E)).integral_prod_right'.measurable
  have hg_diff k s : ‖g_k k s - g s‖ ≤ 2 * ε_k k := (norm_int_sub_le P _ _
    ((hΨ_m k).comp (measurable_const.prodMk (hf₀_m.prodMk hf₂_m))).aestronglyMeasurable
    (hΦ_m.comp (measurable_const.prodMk (measurable_totalLoss h4.measurable_copy
      (hNtilde.isCountingProcess.measurable s) n))).aestronglyMeasurable
    (fun _ ↦ hΦ_b _ _) (fun _ ↦ hΦ_b _ _) ((measurable_prodMk_left (hS_bad k)).preimage hf₀_m)
    fun ω hω ↦ h_eq_slice k s ω (not_not.mp hω)).trans <| mul_le_mul_of_nonneg_left
      (by rw [measureReal_def]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (hm_slice k s)).trans_eq (ENNReal.toReal_ofReal (hε_nn k))) (by norm_num)
  have hg_meas : Measurable g := measurable_of_tendsto_metrizable hg_m <| tendsto_pi_nhds.mpr
    fun s ↦ tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ hg_diff k s) (by simpa using hε_lim.const_mul 2)
  refine ⟨hg_meas, fun t ↦ sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto'
    tendsto_const_nhds (by simpa using hε_lim.const_mul 4) fun k ↦ ?_))⟩
  have hind_1_02 := cox_indep_T_ntildeQ_eventLoss hNtilde.isCountingProcess h4 hT hindep n t
  have hA_le : P.real ((fun ω ↦ (T t ω, f₀ ω)) ⁻¹' S_bad k) ≤ ε_k k := by
    have hmA : P ((fun ω ↦ (T t ω, f₀ ω)) ⁻¹' S_bad k) =
        ((P.map (T t)).prod (P.map f₀)) (S_bad k) := by
      rw [← (hind_1_02.comp measurable_id measurable_fst).map_prod_eq_prod_map_map
          (hT t).aemeasurable hf₀_m.aemeasurable,
        Measure.map_apply ((hT t).prodMk hf₀_m) (hS_bad k)]
    rw [measureReal_def]; refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq
      (ENNReal.toReal_ofReal (hε_nn k))
    rw [hmA, Measure.prod_apply (hS_bad k)]
    calc ∫⁻ s, (P.map f₀) (Prod.mk s ⁻¹' S_bad k) ∂(P.map (T t))
        ≤ ∫⁻ _s, ENNReal.ofReal (ε_k k) ∂(P.map (T t)) := lintegral_mono fun s ↦ by
          rw [Measure.map_apply hf₀_m (measurable_prodMk_left (hS_bad k))]; exact hm_slice k s
      _ = ENNReal.ofReal (ε_k k) := by rw [lintegral_const, measure_univ, mul_one]
  have h1 := (norm_int_sub_le P (fun ω ↦ Φ (T t ω) (totalLoss Gₖ N n t ω))
    (fun ω ↦ Ψ_k k (T t ω, (f₀ ω, f₂ ω)))
    (hΦ_m.comp_aemeasurable
      ((hT t).aemeasurable.prodMk (aem_totalLoss h3 h4 n t))).aestronglyMeasurable
    ((hΨ_m k).comp ((hT t).prodMk (hf₀_m.prodMk hf₂_m))).aestronglyMeasurable
    (fun _ ↦ hΦ_b _ _) (fun _ ↦ hΦ_b _ _) (((hT t).prodMk hf₀_m) (hS_bad k)) fun ω hω ↦ by
      rw [show totalLoss Gₖ N n t ω = totalLoss Gₖ Ntilde n (T t ω) ω by
        simp only [totalLoss_eq_fixedCountTotalLoss, hN_eq],
        ← h_eq_slice k (T t ω) ω (not_not.mp hω)]).trans
    (mul_le_mul_of_nonneg_left hA_le (by norm_num))
  have hfub : ∫ ω, Ψ_k k (T t ω, (f₀ ω, f₂ ω)) ∂P = ∫ s, g_k k s ∂(P.map (T t)) := by
    rw [← integral_map ((hT t).prodMk (hf₀_m.prodMk hf₂_m)).aemeasurable
        (hΨ_m k).aestronglyMeasurable,
      hind_1_02.map_prod_eq_prod_map_map (hT t).aemeasurable (hf₀_m.prodMk hf₂_m).aemeasurable,
      integral_prod (Ψ_k k) (Integrable.of_bound (hΨ_m k).aestronglyMeasurable 1
        (.of_forall fun _ ↦ hΦ_b _ _))]; simp_rw [hg_eq k]
  have hgk_i : Integrable (g_k k) (P.map (T t)) := Integrable.of_bound
    (hg_m k).aestronglyMeasurable 1 (.of_forall fun _ ↦ norm_int_le_one (μ := P) ((hΨ_m k).comp
      (measurable_const.prodMk (hf₀_m.prodMk hf₂_m))).aestronglyMeasurable fun _ ↦ hΦ_b _ _)
  have hg_i : Integrable g (P.map (T t)) := Integrable.of_bound
    hg_meas.aestronglyMeasurable 1 (.of_forall fun s ↦ norm_int_le_one (μ := P) (hΦ_m.comp
      (measurable_const.prodMk (measurable_totalLoss h4.measurable_copy
        (hNtilde.isCountingProcess.measurable s) n))).aestronglyMeasurable fun _ ↦ hΦ_b _ _)
  have h2 : ‖∫ s, g_k k s ∂(P.map (T t)) - ∫ s, g s ∂(P.map (T t))‖ ≤ 2 * ε_k k := by
    rw [← integral_sub hgk_i hg_i]
    exact (norm_integral_le_integral_norm _).trans <| (integral_mono (hgk_i.sub hg_i).norm
      (integrable_const _) (hg_diff k)).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  rw [← hfub] at h2
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ ω, Ψ_k k (T t ω, (f₀ ω, f₂ ω)) ∂P) _).trans
    (by linarith)

/-- **Theorem 12(b)** (Section 3.4): Normalized time-changed Cox loss `S(n, t)` converges to
`N(0, 1)`. -/
theorem thm4b_b [IsProbabilityMeasure P] (h1 : Assumption1 P G) (_h2 : Assumption2 P G)
    (h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) {r : ℝ≥0} (hr : 0 < r)
    {Ntilde : ℝ≥0 → Ω → ℕ} (hNtilde : IsHomogeneousPoissonProcess P Ntilde r)
    {T : ℝ≥0 → Ω → ℝ≥0} (hT : ∀ t, Measurable (T t))
    (hT_top : ∀ᵐ ω ∂P, Tendsto (fun t ↦ T t ω) atTop atTop)
    (hN_eq : ∀ t ω, N t ω = Ntilde (T t ω) ω)
    (hindep : iIndep (fun i : Fin 3 ↦ match i with
      | 0 => MeasurableSpace.comap (fun ω t ↦ Ntilde t ω) inferInstance
      | 1 => MeasurableSpace.comap (fun ω t ↦ T t ω) inferInstance
      | 2 => MeasurableSpace.comap (fun ω k p ↦ Gₖ k p ω) inferInstance) P)
    {n : ℕ} (hσS : ∀ᶠ t in atTop, 0 < sigmaSSq P Gₖ N n t) :
    TendstoInDistribution
      (fun t : ℝ≥0 ↦ fun ω ↦ (totalLoss Gₖ N n t ω - (r : ℝ) * (T t ω : ℝ) * muL P G n) /
        Real.sqrt ((r : ℝ) * (T t ω : ℝ) * (muL P G n ^ 2 + sigmaLSq P G n)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  have hvL := muL_sq_add_sigmaLSq_pos h1 h3 h4 hσS; let vL := muL P G n ^ 2 + sigmaLSq P G n
  have hY_aem t : AEMeasurable (fun ω ↦ (totalLoss Gₖ N n t ω -
      (r : ℝ) * (T t ω : ℝ) * muL P G n) / Real.sqrt ((r : ℝ) * (T t ω : ℝ) * vL)) P := by
    have := aem_totalLoss h3 h4 n t; have := hT t; fun_prop
  refine TendstoInDistribution.of_tendsto_charFun_filter hY_aem aemeasurable_id fun u ↦ ?_
  rw [Measure.map_id]
  let Φ : ℝ≥0 → ℝ → ℂ := fun s y ↦ Complex.exp ((u : ℂ) * ((y - (r : ℝ) * (s : ℝ) * muL P G n) /
    Real.sqrt ((r : ℝ) * (s : ℝ) * vL) : ℝ) * Complex.I)
  have hΦ_m : Measurable (Function.uncurry Φ) := by fun_prop
  let g s : ℂ := ∫ ω, Φ s (totalLoss Gₖ Ntilde n s ω) ∂P
  obtain ⟨hg_m, hfub⟩ :=
    cox_fubini_and_measurable h3 h4 hNtilde hT hN_eq hindep n Φ hΦ_m fun _ _ ↦ norm_cexp_I_le _ _
  have hchar t : charFun (P.map fun ω ↦ (totalLoss Gₖ N n t ω -
      (r : ℝ) * (T t ω : ℝ) * muL P G n) / Real.sqrt ((r : ℝ) * (T t ω : ℝ) * vL)) u =
      ∫ ω, g (T t ω) ∂P := by
    rw [charFun_apply_real, integral_map (hY_aem t) (by fun_prop)]
    exact (hfub t).trans (integral_map (hT t).aemeasurable hg_m.aestronglyMeasurable)
  dsimp only [vL] at hchar; simp_rw [hchar]
  have hg_lim : Tendsto g atTop (𝓝 (charFun (gaussianReal 0 1) u)) :=
    (tendsto_charFun_normalized_totalLoss_poisson h1 h4 hr hNtilde
      (cox_indep_ntilde_eventLoss hindep n) hvL u).congr fun s ↦ by
      rw [charFun_apply_real, integral_map (((measurable_totalLoss h4.measurable_copy
        (hNtilde.isCountingProcess.measurable s) n).sub_const _).div_const _).aemeasurable
        (by fun_prop)]
  have hlim := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun t ↦ (hg_m.comp (hT t)).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ .of_forall fun ω ↦ norm_int_le_one (hΦ_m.comp
      (measurable_const.prodMk (measurable_totalLoss h4.measurable_copy
        (hNtilde.isCountingProcess.measurable (T t ω)) n))).aestronglyMeasurable
      fun _ ↦ norm_cexp_I_le _ _)
    (integrable_const (1 : ℝ)) (by filter_upwards [hT_top] with ω hω; exact hg_lim.comp hω)
  rwa [integral_const, probReal_univ, one_smul] at hlim

/-- **Remark 13(b)** (Section 3.4): Uniform Gaussian-mixture CDF approximation for
time-changed Cox loss. -/
theorem rmk3b_b (h1 : Assumption1 P G) (_h2 : Assumption2 P G) (h3 : Assumption3 P N)
    (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) {r : ℝ≥0} (hr : 0 < r) {Ntilde : ℝ≥0 → Ω → ℕ}
    (hNtilde : IsHomogeneousPoissonProcess P Ntilde r) {T : ℝ≥0 → Ω → ℝ≥0}
    (hT : ∀ t, Measurable (T t)) (hT_top : ∀ᵐ ω ∂P, Tendsto (fun t ↦ T t ω) atTop atTop)
    (hN_eq : ∀ t ω, N t ω = Ntilde (T t ω) ω)
    (hindep : iIndep (fun i : Fin 3 ↦ match i with
      | 0 => MeasurableSpace.comap (fun ω t ↦ Ntilde t ω) inferInstance
      | 1 => MeasurableSpace.comap (fun ω t ↦ T t ω) inferInstance
      | 2 => MeasurableSpace.comap (fun ω k p ↦ Gₖ k p ω) inferInstance) P)
    {n : ℕ} (hσS : ∀ᶠ t in atTop, 0 < sigmaSSq P Gₖ N n t) :
    Tendsto (fun t : ℝ≥0 ↦ sSup (Set.range fun x : ℝ ↦
      |P.real {ω | totalLoss Gₖ N n t ω ≤ x} -
        ∫ s : ℝ≥0, cdf (gaussianReal ((r : ℝ) * (s : ℝ) * muL P G n)
          ⟨(r : ℝ) * (s : ℝ) * (muL P G n ^ 2 + sigmaLSq P G n),
            mul_nonneg (mul_nonneg r.coe_nonneg s.coe_nonneg)
              (add_nonneg (sq_nonneg _) (sigmaLSq_nonneg P G n))⟩) x ∂(P.map (T t))|))
      atTop (𝓝 0) := by
  have := h4.isProbabilityMeasure; have hvL := muL_sq_add_sigmaLSq_pos h1 h3 h4 hσS
  let vL := muL P G n ^ 2 + sigmaLSq P G n
  let v : ℝ≥0 → ℝ≥0 := fun s ↦ ⟨(r : ℝ) * (s : ℝ) * vL,
    mul_nonneg (mul_nonneg r.coe_nonneg s.coe_nonneg) hvL.le⟩
  let f_det : ℝ≥0 → ℝ → ℝ := fun s x ↦ P.real {ω | totalLoss Gₖ Ntilde n s ω ≤ x}
  let g_det : ℝ≥0 → ℝ → ℝ := fun s x ↦ cdf (gaussianReal ((r : ℝ) * (s : ℝ) * muL P G n) (v s)) x
  let D : ℝ≥0 → ℝ := fun s ↦ sSup (Set.range fun x : ℝ ↦ |f_det s x - g_det s x|)
  let Φ_x (x : ℝ) : ℝ≥0 → ℝ → ℝ := fun _ y ↦ if y ≤ x then 1 else 0
  have hΦ_m x : Measurable (Function.uncurry (Φ_x x)) :=
    Measurable.ite (measurable_snd measurableSet_Iic) measurable_const measurable_const
  have hΦ_b x (s : ℝ≥0) (y : ℝ) : ‖Φ_x x s y‖ ≤ 1 := by dsimp [Φ_x]; split_ifs <;> norm_num
  have hf_int x (s : ℝ≥0) : ∫ ω, Φ_x x s (totalLoss Gₖ Ntilde n s ω) ∂P = f_det s x :=
    (probReal_le_eq_int (measurable_totalLoss h4.measurable_copy
      (hNtilde.isCountingProcess.measurable s) n).aemeasurable x).symm
  have hf_m x : Measurable (fun s : ℝ≥0 ↦ f_det s x) := by
    convert (cox_fubini_and_measurable h3 h4 hNtilde hT hN_eq hindep n (Φ_x x) (hΦ_m x)
      (hΦ_b x)).1 using 1; ext s; exact (hf_int x s).symm
  have hg_m x : Measurable (fun s : ℝ≥0 ↦ g_det s x) := by
    have hcont : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr fun z ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).continuousAt
    rw [show (fun s : ℝ≥0 ↦ g_det s x) = fun s : ℝ≥0 ↦ if s = 0 then (if 0 ≤ x then 1 else 0)
        else cdf (gaussianReal 0 1) ((x - (r : ℝ) * (s : ℝ) * muL P G n) /
          Real.sqrt ((r : ℝ) * (s : ℝ) * vL)) from funext fun s ↦ by
      by_cases hs : s = 0
      · subst hs; have hv0 : v 0 = 0 := Subtype.ext (by simp [v])
        dsimp only [g_det]; rw [hv0, NNReal.coe_zero, mul_zero, zero_mul]; simp only [↓reduceIte]
        exact TauCeti.Probability.cdf_gaussianReal_zero 0 x
      · have hvp : ((v s : ℝ≥0) : ℝ) ≠ 0 := (mul_pos (mul_pos (NNReal.coe_pos.mpr hr)
          (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs))) hvL).ne'
        simp only [hs, ↓reduceIte, g_det]
        rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ (NNReal.coe_ne_zero.mp hvp) x]
        rfl]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  have hD_eq (s : ℝ≥0) : D s = ⨆ q : ℚ, |f_det s q - g_det s q| := by
    have hbq : BddAbove (Set.range fun q : ℚ ↦ |f_det s q - g_det s q|) := ⟨1, fun _ ⟨_, hq⟩ ↦
      hq ▸ abs_sub_le_one measureReal_nonneg measureReal_le_one (cdf_nonneg _ _) (cdf_le_one _ _)⟩
    refine le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_)
      (ciSup_le fun q ↦ le_csSup (bddAbove_abs_cdf_sub P (totalLoss Gₖ Ntilde n s) _) ⟨q, rfl⟩)
    subst hx; have hm_s : AEMeasurable (totalLoss Gₖ Ntilde n s) P := (measurable_totalLoss
      h4.measurable_copy (hNtilde.isCountingProcess.measurable s) n).aemeasurable
    have hfc : ContinuousWithinAt (f_det s) (Set.Ici x) x :=
      ((cdf (P.map (totalLoss Gₖ Ntilde n s))).right_continuous x).congr
        (fun y _ ↦ (Measure.cdf_map P _ hm_s y).symm) (Measure.cdf_map P _ hm_s x).symm
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨δ', hδ', hdist'⟩ := Metric.continuousWithinAt_iff.mp
      (hfc.sub ((cdf _).right_continuous x)).abs ε hε
    obtain ⟨q, hq1, _⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ')
    have hlt := hdist' hq1.le (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq1)]; linarith)
    rw [Real.dist_eq, abs_lt] at hlt; simp only [Pi.sub_apply] at hlt; linarith [le_ciSup hbq q]
  have hD_m : Measurable D := (funext hD_eq) ▸
    Measurable.iSup fun q ↦ continuous_abs.measurable.comp ((hf_m q).sub (hg_m q))
  have hD_le (s : ℝ≥0) : D s ≤ 1 := csSup_le (Set.range_nonempty _) fun _ ⟨_, hy⟩ ↦
    hy ▸ abs_sub_le_one measureReal_nonneg measureReal_le_one (cdf_nonneg _ _) (cdf_le_one _ _)
  have hD_nn (s : ℝ≥0) : 0 ≤ D s := (abs_nonneg _).trans
    (le_csSup (bddAbove_abs_cdf_sub P (totalLoss Gₖ Ntilde n s) _) ⟨0, rfl⟩)
  have hD_lim := rmk3b_a_aux h1 h4 hr hNtilde (cox_indep_ntilde_eventLoss hindep n) hvL
  have hbound t : sSup (Set.range fun x : ℝ ↦ |P.real {ω | totalLoss Gₖ N n t ω ≤ x} -
      ∫ s : ℝ≥0, g_det s x ∂(P.map (T t))|) ≤ ∫ ω, D (T t ω) ∂P := by
    refine csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_; subst hx
    have hprob_x : P.real {ω | totalLoss Gₖ N n t ω ≤ x} =
        ∫ s : ℝ≥0, f_det s x ∂(P.map (T t)) := by
      rw [probReal_le_eq_int (aem_totalLoss h3 h4 n t) x,
        (cox_fubini_and_measurable h3 h4 hNtilde hT hN_eq hindep n (Φ_x x) (hΦ_m x)
          (hΦ_b x)).2 t]; exact integral_congr_ae (.of_forall fun s ↦ hf_int x s)
    have hint_u {φ : ℝ≥0 → ℝ} (hm : Measurable φ) (hb : ∀ s, 0 ≤ φ s ∧ φ s ≤ 1) :
        Integrable φ (P.map (T t)) := Integrable.of_bound hm.aestronglyMeasurable 1
      (.of_forall fun s ↦ (Real.norm_of_nonneg (hb s).1).trans_le (hb s).2)
    have hif := hint_u (hf_m x) fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
    have hig := hint_u (hg_m x) fun _ ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
    dsimp only; rw [hprob_x, ← integral_sub hif hig]
    exact (norm_integral_le_integral_norm _).trans <| (integral_mono (hif.sub hig).norm
      (hint_u hD_m fun s ↦ ⟨hD_nn s, hD_le s⟩) fun s ↦
        le_csSup (bddAbove_abs_cdf_sub P (totalLoss Gₖ Ntilde n s) _) ⟨x, rfl⟩).trans_eq
      (integral_map (hT t).aemeasurable hD_m.aestronglyMeasurable)
  have h_int_lim : Tendsto (fun t : ℝ≥0 ↦ ∫ ω, D (T t ω) ∂P) atTop (𝓝 0) := by
    have hlim := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun t ↦ (hD_m.comp (hT t)).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ .of_forall fun ω ↦
        (Real.norm_of_nonneg (hD_nn _)).trans_le (hD_le _))
      (integrable_const (1 : ℝ)) (by filter_upwards [hT_top] with ω hω; exact hD_lim.comp hω)
    rwa [integral_zero] at hlim
  exact squeeze_zero (fun t ↦ (abs_nonneg _).trans (le_csSup ⟨1 + 1, fun _ ⟨x, hx⟩ ↦ hx ▸
    (abs_sub _ _).trans (add_le_add ((abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one)
      (norm_int_le_one (hg_m x).aestronglyMeasurable fun s ↦
        (Real.norm_of_nonneg (cdf_nonneg _ _)).trans_le (cdf_le_one _ _)))⟩ ⟨0, rfl⟩))
    hbound h_int_lim

end Papers.arxiv_2504_06287

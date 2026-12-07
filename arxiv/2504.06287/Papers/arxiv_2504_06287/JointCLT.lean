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

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2504_06287.Defs

import PaperLib.Probability.CentralLimitTheorem.DissociatedArrayUI
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Joint Large-Portfolio and Long-Horizon CLTs (Theorem 10, Section 3.3, `arXiv:2504.06287v2`,
standard Lean axioms)
-/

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

private lemma aem_counting (h3 : Assumption3 P N) (t : ℝ≥0) : AEMeasurable (N t) P :=
  (show N t = fun ω ↦ ⌊(N t ω : ℝ)⌋₊ from funext fun _ ↦ (Nat.floor_natCast _).symm) ▸
    Nat.floor_mono.measurable.comp_aemeasurable (h3.memLp t).aestronglyMeasurable.aemeasurable

private lemma tendsto_counting_lt [IsProbabilityMeasure P] (h3 : Assumption3 P N)
    (hN_top : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ N t ω) atTop atTop) (M : ℕ) :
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

private lemma indepFun_counting_fixed {N' : ℝ≥0 → Ω → ℕ} {n : ℕ}
    (h_ind : ∀ t, IndepFun (N' t) (fun ω k ↦ eventLoss Gₖ n k ω) P) (m : ℕ) (t : ℝ≥0) :
    IndepFun (N' t) (fixedCountTotalLoss Gₖ n m) P :=
  funext (fixedCountTotalLoss_eq_sum_eventLoss Gₖ n m) ▸
    (h_ind t).comp measurable_id (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k)

/-- **Theorem 10(a)** (Section 3.3): Standardized fixed-count portfolio loss converges
jointly in `(n, m) → ∞`
to `N(0, 1)` under Assumptions 1–4 and `∀ᶠ n in atTop, 0 < sigmaLSq P G n` (across all `τ² ≥ 0`
regimes). -/
theorem thm3_a [IsProbabilityMeasure P] (h1 : Assumption1 P G) (h2 : Assumption2 P G)
    (_h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (hσ : ∀ᶠ n in atTop, 0 < sigmaLSq P G n) :
    TendstoInDistribution
      (fun (p : ℕ × ℕ) ω ↦ (fixedCountTotalLoss Gₖ p.1 p.2 ω - (p.2 : ℝ) * muL P G p.1) /
        (Real.sqrt (p.2 : ℝ) * Real.sqrt (sigmaLSq P G p.1)))
      (atTop ×ˢ atTop) (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  have hv_pos : ∀ᶠ n in atTop,
      0 < Var[fun ω ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, G (i, j) ω; P] :=
    hσ.mono fun n hn ↦ by rwa [← sigmaLSq_def]
  have hclt := tendstoInDistribution_prod_iid_sum_of_dissociated_array h1.jointlyExchangeable
    h2.jointlyDissociated h1.measurable h1.memLp hv_pos h4.iIndepFun_eventLoss
    h4.identDistrib_eventLoss
  simpa only [← fixedCountTotalLoss_eq_sum_eventLoss, ← muL_def, ← sigmaLSq_def] using hclt

/-- **Theorem 10(b)** (Section 3.3): Standardized dynamic total portfolio loss converges
jointly in
`(n, t) → ∞` to `N(0, 1)` when `N(t) → ∞` almost surely. -/
theorem thm3_b [IsProbabilityMeasure P] (h1 : Assumption1 P G) (h2 : Assumption2 P G)
    (h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (hσ : ∀ᶠ n in atTop, 0 < sigmaLSq P G n)
    (hN_top : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ N t ω) atTop atTop) :
    TendstoInDistribution
      (fun (p : ℕ × ℝ≥0) ω ↦ (totalLoss Gₖ N p.1 p.2 ω - (N p.2 ω : ℝ) * muL P G p.1) /
        (Real.sqrt (N p.2 ω : ℝ) * Real.sqrt (sigmaLSq P G p.1)))
      (atTop ×ˢ atTop) (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  let W (p : ℕ × ℕ) (ω : Ω) : ℝ :=
    (fixedCountTotalLoss Gₖ p.1 p.2 ω - (p.2 : ℝ) * muL P G p.1) /
      (Real.sqrt (p.2 : ℝ) * Real.sqrt (sigmaLSq P G p.1))
  let Y (p : ℕ × ℝ≥0) (ω : Ω) : ℝ :=
    (totalLoss Gₖ N p.1 p.2 ω - (N p.2 ω : ℝ) * muL P G p.1) /
      (Real.sqrt (N p.2 ω : ℝ) * Real.sqrt (sigmaLSq P G p.1))
  have hW_m (p : ℕ × ℕ) : Measurable (W p) :=
    ((measurable_fixedCountTotalLoss h4.measurable_copy p.1 p.2).sub measurable_const).div_const _
  have hY_eq (p : ℕ × ℝ≥0) (ω : Ω) : Y p ω = W (p.1, N p.2 ω) ω := by
    simp only [Y, W, totalLoss_eq_fixedCountTotalLoss]
  have hY_aem (p : ℕ × ℝ≥0) : AEMeasurable (Y p) P := funext (hY_eq p) ▸
    aemeasurable_eval_randomIndex (fun m ↦ (hW_m (p.1, m)).aemeasurable) (aem_counting h3 p.2)
  rw [tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (v := (1 : ℝ≥0)) one_ne_zero hY_aem (HasLaw.id (μ := gaussianReal 0 1))]
  have h_a := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub (v := (1 : ℝ≥0))
    one_ne_zero (fun p ↦ (hW_m p).aemeasurable) (HasLaw.id (μ := gaussianReal 0 1))).mp
    (thm3_a h1 h2 h3 h4 hσ)
  have h_disj (t : ℝ≥0) : Pairwise fun i j : ℕ ↦ AEDisjoint P (N t ⁻¹' {i}) (N t ⁻¹' {j}) :=
    fun _ _ hij ↦ Disjoint.aedisjoint <| Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.symm.trans hj)
  have h_prob (t : ℝ≥0) :
      Summable (fun m ↦ P.real {ω | N t ω = m}) ∧ ∑' m, P.real {ω | N t ω = m} = 1 := by
    have hm := measure_iUnion₀ (h_disj t) fun m ↦
      (aem_counting h3 t).nullMeasurable (MeasurableSet.singleton m)
    rw [show (⋃ i : ℕ, N t ⁻¹' {i}) = Set.univ by ext ω; simp, measure_univ] at hm
    refine ⟨(ENNReal.hasSum_toReal (hm ▸ ENNReal.one_ne_top)).summable, ?_⟩
    simp_rw [measureReal_def, ← ENNReal.tsum_toReal_eq fun m ↦ measure_ne_top P _]
    exact (congrArg ENNReal.toReal hm.symm).trans ENNReal.toReal_one
  have h_decomp (n : ℕ) (t : ℝ≥0) (x : ℝ) :
      P.real {ω | Y (n, t) ω ≤ x} =
        ∑' m, P.real {ω | N t ω = m} * P.real {ω | W (n, m) ω ≤ x} := by
    rw [measureReal_def, show {ω | Y (n, t) ω ≤ x} =
        ⋃ m : ℕ, (N t ⁻¹' {m}) ∩ (W (n, m) ⁻¹' Set.Iic x) by
          ext ω; simp [hY_eq (n, t) ω],
      measure_iUnion₀ (fun _ _ h ↦ (h_disj t h).mono Set.inter_subset_left Set.inter_subset_left)
        fun m ↦ ((aem_counting h3 t).nullMeasurable (MeasurableSet.singleton m)).inter
          (hW_m (n, m) measurableSet_Iic).nullMeasurableSet,
      ENNReal.tsum_toReal_eq fun m ↦ measure_ne_top P _]
    refine tsum_congr fun m ↦ ?_
    rw [show P ((N t ⁻¹' {m}) ∩ (W (n, m) ⁻¹' Set.Iic x)) =
        P (N t ⁻¹' {m}) * P (W (n, m) ⁻¹' Set.Iic x) from
      ((indepFun_counting_fixed (h4.indepFun_counting_eventLoss n) m t).comp measurable_id
        ((measurable_id.sub_const _).div_const _)).measure_inter_preimage_eq_mul {m} (Set.Iic x)
        (measurableSet_singleton m) measurableSet_Iic, ENNReal.toReal_mul]
    rfl
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ :=
    eventually_prod_iff.mp (h_a.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hp₁
  obtain ⟨M, hM⟩ := eventually_atTop.mp hp₂
  have ht_ev : ∀ᶠ t : ℝ≥0 in atTop, P.real {ω | N t ω < M} < ε / 2 :=
    (tendsto_counting_lt h3 hN_top M).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [(eventually_ge_atTop N₀).prod_mk ht_ev] with p ⟨hn, ht⟩
  rcases p with ⟨n, t⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((abs_nonneg _).trans
    (le_csSup (bddAbove_abs_cdf_sub P (Y (n, t)) _) ⟨0, rfl⟩))]
  refine (csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_).trans_lt
    (by linarith : P.real {ω | N t ω < M} + ε / 2 < ε)
  subst hx; obtain ⟨hsum, htsum⟩ := h_prob t
  let p m := P.real {ω | N t ω = m}
  let δ m := P.real {ω | W (n, m) ω ≤ x} - cdf (gaussianReal 0 1) x
  have hδ1 m : |δ m| ≤ 1 :=
    abs_sub_le_one measureReal_nonneg measureReal_le_one (cdf_nonneg _ _) (cdf_le_one _ _)
  have hs_abs : Summable (fun m ↦ p m * |δ m|) := hsum.of_nonneg_of_le
    (fun _ ↦ by positivity) fun m ↦ mul_le_of_le_one_right measureReal_nonneg (hδ1 m)
  have hnorm m : p m * |δ m| = ‖p m * δ m‖ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
  refine le_trans ?_ ((hs_abs.sum_add_tsum_nat_add M).symm.trans_le (add_le_add ?_ ?_))
  · have hs1 : Summable (fun m ↦ p m * P.real {ω | W (n, m) ω ≤ x}) := hsum.of_nonneg_of_le
      (fun _ ↦ by positivity) fun _ ↦ mul_le_of_le_one_right measureReal_nonneg measureReal_le_one
    have hdiff : P.real {ω | Y (n, t) ω ≤ x} - cdf (gaussianReal 0 1) x = ∑' m, p m * δ m := by
      conv_lhs => rw [h_decomp n t x, ← one_mul (cdf _ x), ← htsum, ← tsum_mul_right]
      rw [← hs1.tsum_sub (hsum.mul_right _)]; exact tsum_congr fun m ↦ by dsimp [p, δ]; ring
    dsimp only; rw [hdiff]
    exact (norm_tsum_le_tsum_norm (hs_abs.congr hnorm)).trans_eq (tsum_congr fun m ↦ (hnorm m).symm)
  · rw [measureReal_def, show {ω | N t ω < M} = ⋃ m ∈ Finset.range M, N t ⁻¹' {m} by
        ext ω; simp [Finset.mem_range],
      measure_biUnion_finset₀ (fun _ _ _ _ h ↦ h_disj t h)
        (fun m _ ↦ (aem_counting h3 t).nullMeasurable (MeasurableSet.singleton m)),
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
    exact Finset.sum_le_sum fun m _ ↦ mul_le_of_le_one_right measureReal_nonneg (hδ1 m)
  · refine ((hs_abs.comp_injective (add_left_injective M)).tsum_le_tsum (fun m ↦
      mul_le_mul_of_nonneg_left ((le_csSup (bddAbove_abs_cdf_sub P (W (n, m + M)) _) ⟨x, rfl⟩).trans
        (hp₁₂ (hN₀ n hn) (hM (m + M) (by omega))).le) measureReal_nonneg)
      (((summable_nat_add_iff M).mpr hsum).mul_right _)).trans ?_
    rw [tsum_mul_right]; refine mul_le_of_le_one_left (half_pos hε).le ?_
    have hsum_eq := hsum.sum_add_tsum_nat_add M; rw [htsum] at hsum_eq
    linarith [Finset.sum_nonneg (s := Finset.range M) (f := p) fun _ _ ↦ measureReal_nonneg]

end Papers.arxiv_2504_06287

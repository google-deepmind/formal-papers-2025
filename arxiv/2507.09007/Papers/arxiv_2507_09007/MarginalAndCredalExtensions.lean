module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Possibilistic inferential
   models: a review", arXiv:2507.09007 (v2), https://arxiv.org/abs/2507.09007, DOI:
   https://doi.org/10.1080/01621459.2025.2606127. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2507_09007.CredalAndApproximation
public import Papers.arxiv_2507_09007.MarginalAndBeyond
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Marginal, Credal, Classification-Risk, and Conformal Conditioning Extensions

Extensions to `CredalAndApproximation` and `MarginalAndBeyond` for `arXiv:2507.09007v2`:
1. **Bernoulli IM necessity-gap witness** (Appendix A, `imreview.tex:943`):
   `bernoulliParam`, `bernoulliParamMeasure`, `bernoulliLikelihood`,
   `possibilisticIMContour_bernoulli_true`, `necessity_bernoulli_confidenceSet_gt` (`1/2 > 1/4`).
2. **Topological frontier bridge & discontinuous witness** (Section 3.5, `imreview.tex:582`):
   `frontier_imConfidenceSet_subset_levelSet`, `frontier_imStrongCut_subset_levelSet`,
   `frontier_imConfidenceSet_eq_levelSet`,
   `isInnerProbabilisticApprox_bind_of_continuous_frontier`,
   `not_isInnerProbabilisticApprox_of_frontier_discontinuous`.
3. **Ellipsoidal outer approximation geometry** (Figure 3, `imreview.tex:590-612`):
   `ellipsoidalConfidenceSet`, `coverage_ellipsoidalConfidenceSet_of_subset`,
   `exists_non_containing_ellipsoid_violating_coverage` on `d = 1` Gaussian location.
4. **Plug-in profile marginal contours** (Section 5, Trick 2, `imreview.tex:770-773`):
   `pluginProfileContourFull`, `pluginProfileContourSplit`, normalization, `IsPossibilityContour`,
   and pivotal collapse.
5. **Zero-one classification loss & `imreview.tex:819` discrepancy** (Section 6.2):
   `literalZeroOneMatchLoss` refuted by `not_bayesOptimal_literalZeroOneMatchLoss` and repaired
   with `zeroOneLoss` (`1{y ≠ c_θ(x)}`) in `populationRisk_zeroOneLoss_bayesOptimal`.
6. **Orbit / permutation-invariant `condExp`** (Section 6.3, `imreview.tex:853-858`):
   `permInvariantMeasurableSpace`, `permAvg`, `permAvg_ae_eq_condExp`, and conformal connection.
-/

public section
noncomputable section
namespace Papers.arxiv_2507_09007
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace Topology

/-! ### 1. Genuine Bernoulli IM Counterexample to `Nec_z(C_α(z)) = 1 - α` -/
section BernoulliCounterexample

/-- Parameter space `[0, 1]` for the Bernoulli sampling family. -/
def bernoulliParam : Set ℝ := Set.Icc (0 : ℝ) 1
/-- Unfolding formula for `bernoulliParam`. -/
lemma bernoulliParam_def : bernoulliParam = Set.Icc (0 : ℝ) 1 := by rfl

/-- Bernoulli sampling measure on `Bool` parameterized by success probability `θ ∈ [0, 1]`. -/
def bernoulliParamMeasure (θ : Icc (0 : ℝ) 1) : Measure Bool :=
  ENNReal.ofReal θ.1 • Measure.dirac true + ENNReal.ofReal (1 - θ.1) • Measure.dirac false
/-- Unfolding formula for `bernoulliParamMeasure`. -/
lemma bernoulliParamMeasure_def (θ : Icc (0 : ℝ) 1) :
    bernoulliParamMeasure θ =
      ENNReal.ofReal θ.1 • Measure.dirac true + ENNReal.ofReal (1 - θ.1) • Measure.dirac false :=
  by rfl
/-- Pointwise evaluation of `bernoulliParamMeasure`. -/
@[simp, grind =]
lemma bernoulliParamMeasure_apply (θ : Icc (0 : ℝ) 1) (s : Set Bool) :
    bernoulliParamMeasure θ s = ENNReal.ofReal θ.1 * Measure.dirac true s +
      ENNReal.ofReal (1 - θ.1) * Measure.dirac false s := by rw [bernoulliParamMeasure_def]; rfl
/-- `bernoulliParamMeasure θ` is a probability measure for every `θ ∈ [0, 1]`. -/
theorem isProbabilityMeasure_bernoulliParamMeasure (θ : Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliParamMeasure θ) := ⟨by
  rw [bernoulliParamMeasure_apply, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add θ.2.1 (sub_nonneg.mpr θ.2.2), add_sub_cancel, ENNReal.ofReal_one]⟩
local instance instIsProbabilityMeasureBernoulliParam (θ : Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliParamMeasure θ) :=
  isProbabilityMeasure_bernoulliParamMeasure θ

/-- Bernoulli likelihood `p_θ(z) = θ` if `z = true` else `1 - θ`. -/
def bernoulliLikelihood (θ : Icc (0 : ℝ) 1) (z : Bool) : ℝ := if z then θ.1 else 1 - θ.1
/-- Unfolding formula for `bernoulliLikelihood`. -/
lemma bernoulliLikelihood_def (θ : Icc (0 : ℝ) 1) (z : Bool) :
    bernoulliLikelihood θ z = if z then θ.1 else 1 - θ.1 := by rfl
/-- Evaluation of `bernoulliLikelihood` at `true`. -/
@[simp, grind =]
lemma bernoulliLikelihood_true (θ : Icc (0 : ℝ) 1) : bernoulliLikelihood θ true = θ.1 := by rfl
/-- Evaluation of `bernoulliLikelihood` at `false`. -/
@[simp, grind =]
lemma bernoulliLikelihood_false (θ : Icc (0 : ℝ) 1) : bernoulliLikelihood θ false = 1 - θ.1 := by
  rfl

private lemma sSup_bernoulliLikelihood_true :
    sSup (Set.range fun ϑ : Icc (0 : ℝ) 1 ↦ bernoulliLikelihood ϑ true) = 1 :=
  le_antisymm (csSup_le ⟨_, mem_range_self ⟨1, zero_le_one, le_rfl⟩⟩ (by
      rintro _ ⟨ϑ, rfl⟩; exact ϑ.2.2))
    (le_csSup ⟨1, by rintro _ ⟨ϑ, rfl⟩; exact ϑ.2.2⟩ ⟨⟨1, zero_le_one, le_rfl⟩, rfl⟩)

private lemma sSup_bernoulliLikelihood_false :
    sSup (Set.range fun ϑ : Icc (0 : ℝ) 1 ↦ bernoulliLikelihood ϑ false) = 1 :=
  le_antisymm (csSup_le ⟨_, mem_range_self ⟨0, le_rfl, zero_le_one⟩⟩ (by
      rintro _ ⟨ϑ, rfl⟩; exact sub_le_self 1 ϑ.2.1))
    (le_csSup ⟨1, by rintro _ ⟨ϑ, rfl⟩; exact sub_le_self 1 ϑ.2.1⟩
      ⟨⟨0, le_rfl, zero_le_one⟩, by simp⟩)

private lemma relativeLikelihood_bernoulli_true (θ : Icc (0 : ℝ) 1) :
    relativeLikelihood bernoulliLikelihood true θ = θ.1 := by
  rw [relativeLikelihood_def, sSup_bernoulliLikelihood_true, div_one, bernoulliLikelihood_true]

private lemma relativeLikelihood_bernoulli_false (θ : Icc (0 : ℝ) 1) :
    relativeLikelihood bernoulliLikelihood false θ = 1 - θ.1 := by
  rw [relativeLikelihood_def, sSup_bernoulliLikelihood_false, div_one, bernoulliLikelihood_false]

/-- Exact evaluation of the Bernoulli possibilistic IM contour at `z = true`. -/
theorem possibilisticIMContour_bernoulli_true (θ : Icc (0 : ℝ) 1) :
    possibilisticIMContour bernoulliParamMeasure bernoulliLikelihood true θ =
      if 1 / 2 ≤ θ.1 then 1 else θ.1 := by
  rw [possibilisticIMContour_def]; split_ifs with hhalf
  · have huniv : {w : Bool | relativeLikelihood bernoulliLikelihood w θ ≤
        relativeLikelihood bernoulliLikelihood true θ} = univ := by
      ext w; cases w
      · simp only [mem_ofPred_eq, mem_univ, iff_true, relativeLikelihood_bernoulli_false,
          relativeLikelihood_bernoulli_true]; linarith
      · simp
    rw [huniv, probReal_univ]
  · have hsing : {w : Bool | relativeLikelihood bernoulliLikelihood w θ ≤
        relativeLikelihood bernoulliLikelihood true θ} = {true} := by
      ext w; cases w
      · simp only [mem_ofPred_eq, relativeLikelihood_bernoulli_false,
          relativeLikelihood_bernoulli_true, mem_singleton_iff, Bool.false_eq_true, iff_false,
          not_le]; linarith
      · simp
    rw [hsing, measureReal_def, bernoulliParamMeasure_apply]; simp [ENNReal.toReal_ofReal θ.2.1]

/-- **Genuine Bernoulli IM Necessity-Gap Witness (`imreview.tex:943`)**: at `z = true` and
`α = 3 / 4`, the Bernoulli possibilistic IM gives `C_{3/4}(true) = [1/2, 1]` and
`∐_{true}(C_{3/4}(true)) = 1 / 2 > 1 - 3 / 4`. -/
theorem necessity_bernoulli_confidenceSet_gt :
    let C := imConfidenceSet
      (possibilisticIMContour bernoulliParamMeasure bernoulliLikelihood) (3 / 4) true
    IsPossibilityContour (possibilisticIMContour bernoulliParamMeasure bernoulliLikelihood true) ∧
      possibilisticIMLower bernoulliParamMeasure bernoulliLikelihood true C = 1 / 2 ∧
      (1 - (3 / 4 : ℝ) <
        possibilisticIMLower bernoulliParamMeasure bernoulliLikelihood true C) := by
  intro C
  have hcontour : IsPossibilityContour
      (possibilisticIMContour bernoulliParamMeasure bernoulliLikelihood true) :=
    isPossibilityContour_of_exists_eq_one
      (fun θ ↦ by rw [possibilisticIMContour_bernoulli_true]; split_ifs
                  exacts [⟨zero_le_one, le_rfl⟩, θ.2])
      ⟨⟨1, zero_le_one, le_rfl⟩, by rw [possibilisticIMContour_bernoulli_true]; norm_num⟩
  have hC_mem : ∀ θ : Icc (0 : ℝ) 1, θ ∈ C ↔ 1 / 2 ≤ θ.1 := fun θ ↦ by
    simp only [C, mem_imConfidenceSet_iff, possibilisticIMContour_bernoulli_true]
    split_ifs with hhalf
    exacts [⟨fun _ ↦ hhalf, fun _ ↦ by norm_num⟩,
      ⟨fun h ↦ False.elim (hhalf (by linarith)), fun h ↦ False.elim (hhalf h)⟩]
  have hupp : possibilisticIMUpper bernoulliParamMeasure bernoulliLikelihood true Cᶜ = 1 / 2 := by
    rw [possibilisticIMUpper_def]
    have hne :
        (possibilisticIMContour bernoulliParamMeasure bernoulliLikelihood true '' Cᶜ).Nonempty :=
      ⟨0, ⟨0, le_rfl, zero_le_one⟩, (hC_mem _).not.mpr (by norm_num), by
        rw [possibilisticIMContour_bernoulli_true]; norm_num⟩
    refine le_antisymm (csSup_le hne ?_) (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    · rintro _ ⟨θ, hθc, rfl⟩
      have hlt : θ.1 < 1 / 2 := not_le.mp ((hC_mem θ).not.mp hθc)
      rw [possibilisticIMContour_bernoulli_true,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]
      exact hlt.le
    · let t : ℝ := max 0 (1 / 2 - min (ε / 2) (1 / 4))
      have hm_pos : 0 < min (ε / 2) (1 / 4) := lt_min (by positivity) (by norm_num)
      have ht_lt : t < 1 / 2 := max_lt (by norm_num) (by linarith)
      let θt : Icc (0 : ℝ) 1 := ⟨t, le_max_left _ _, max_le zero_le_one (by linarith)⟩
      have hbdd : BddAbove
          (possibilisticIMContour bernoulliParamMeasure bernoulliLikelihood true '' Cᶜ) :=
        ⟨1, by rintro _ ⟨ϑ, -, rfl⟩; exact hcontour.le_one ϑ⟩
      have hval :
          possibilisticIMContour bernoulliParamMeasure bernoulliLikelihood true θt = t := by
        rw [possibilisticIMContour_bernoulli_true,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht_lt)]
      have hle_sup := hval ▸ le_csSup hbdd ⟨θt, (hC_mem θt).not.mpr (not_le.mpr ht_lt), rfl⟩
      linarith [le_max_right (0 : ℝ) (1 / 2 - min (ε / 2) (1 / 4)), min_le_left (ε / 2) (1 / 4)]
  have hlow : possibilisticIMLower bernoulliParamMeasure bernoulliLikelihood true C = 1 / 2 := by
    rw [possibilisticIMLower_def, hupp]; norm_num
  exact ⟨hcontour, hlow, by linarith⟩

end BernoulliCounterexample

/-! ### 2. Topological Frontier Bridge and Discontinuous Counterexample -/

section FrontierBridge

/-- Under continuity of `π z`, `frontier (imConfidenceSet π β z) ⊆ {θ | π z θ = β}`. -/
theorem frontier_imConfidenceSet_subset_levelSet {Z TT : Type*} [TopologicalSpace TT]
    {π : Z → TT → ℝ} {z : Z} (hcont : Continuous (π z)) (β : ℝ) :
    frontier (imConfidenceSet π β z) ⊆ {θ : TT | π z θ = β} := by
  intro θ hθ
  have hclosed : IsClosed (imConfidenceSet π β z) := imConfidenceSet_def π β z ▸
    isClosed_Ici.preimage hcont
  have hge : β ≤ π z θ := mem_imConfidenceSet_iff.mp (hclosed.closure_eq ▸ hθ.1)
  have hnot_gt : ¬ β < π z θ := fun hlt ↦ hθ.2 (interior_maximal
    (fun _ hϑ ↦ mem_imConfidenceSet_iff.mpr (le_of_lt hϑ)) (isOpen_Ioi.preimage hcont) hlt)
  exact le_antisymm (not_lt.mp hnot_gt) hge

/-- Under continuity of `π z`, `frontier (imStrongCut π β z) ⊆ {θ | π z θ = β}`. -/
theorem frontier_imStrongCut_subset_levelSet {Z TT : Type*} [TopologicalSpace TT]
    {π : Z → TT → ℝ} {z : Z} (hcont : Continuous (π z)) (β : ℝ) :
    frontier (imStrongCut π β z) ⊆ {θ : TT | π z θ = β} := by
  intro θ hθ
  have hopen : IsOpen (imStrongCut π β z) := imStrongCut_def π β z ▸ isOpen_Ioi.preimage hcont
  have hnot_gt : ¬ β < π z θ := fun hlt ↦
    hθ.2 (by rw [hopen.interior_eq]; exact mem_imStrongCut_iff.mpr hlt)
  have hge : β ≤ π z θ := closure_minimal
    (fun _ hϑ ↦ le_of_lt (mem_imStrongCut_iff.mp hϑ)) (isClosed_Ici.preimage hcont) hθ.1
  exact le_antisymm (not_lt.mp hnot_gt) hge

/-- Exact frontier–level-set identification when `π z` is continuous and every point on
`{θ | π z θ = β}` lies in `closure {θ | π z θ < β}`. -/
theorem frontier_imConfidenceSet_eq_levelSet {Z TT : Type*} [TopologicalSpace TT]
    {π : Z → TT → ℝ} {z : Z} (hcont : Continuous (π z)) {β : ℝ}
    (hreg : {θ : TT | π z θ = β} ⊆ closure {θ : TT | π z θ < β}) :
    frontier (imConfidenceSet π β z) = {θ : TT | π z θ = β} := by
  refine le_antisymm (frontier_imConfidenceSet_subset_levelSet hcont β) fun θ hθ ↦
    ⟨subset_closure (mem_imConfidenceSet_iff.mpr (le_of_eq hθ.symm)), fun hint ↦ ?_⟩
  obtain ⟨_, hϑ_int, hϑ_lt⟩ :=
    mem_closure_iff.mp (hreg hθ) (interior (imConfidenceSet π β z)) isOpen_interior hint
  exact not_lt_of_ge (mem_imConfidenceSet_iff.mp (interior_subset hϑ_int)) hϑ_lt

/-- Under continuity of `π z`, any mixture `(uniformMeasure 0 1).bind K_z` whose Markov kernel
`K_z β` concentrates mass `1` on `frontier (imConfidenceSet π β z)` for
`uniformMeasure 0 1`-almost every `β` satisfies
`IsInnerProbabilisticApprox π z ((uniformMeasure 0 1).bind K_z)`. -/
theorem isInnerProbabilisticApprox_bind_of_continuous_frontier {Z TT : Type*} [TopologicalSpace TT]
    [MeasurableSpace TT] [OpensMeasurableSpace TT] {π : Z → TT → ℝ} {z : Z}
    (hcont : Continuous (π z)) (h01 : ∀ θ : TT, 0 ≤ π z θ ∧ π z θ ≤ 1)
    {K_z : Kernel ℝ TT} [IsMarkovKernel K_z]
    (hK_front : ∀ᵐ β ∂(TauCeti.Probability.uniformMeasure 0 1),
      (K_z β).real (frontier (imConfidenceSet π β z)) = 1) :
    IsInnerProbabilisticApprox π z ((TauCeti.Probability.uniformMeasure 0 1).bind K_z) := by
  let U : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hmeas : Measurable (π z) := hcont.measurable
  have hQ_eq : ∀ α ∈ Icc (0 : ℝ) 1,
      (U.bind K_z).real (imConfidenceSet π α z) = 1 - α := by
    intro α hα
    have hs_meas : MeasurableSet (imConfidenceSet π α z) :=
      imConfidenceSet_def π α z ▸ measurableSet_Ici.preimage hmeas
    have hbind : (U.bind K_z) (imConfidenceSet π α z) =
        ∫⁻ β, K_z β (imConfidenceSet π α z) ∂U :=
      Measure.bind_apply hs_meas (Kernel.aemeasurable K_z)
    have h_ae_ind : (fun β ↦ K_z β (imConfidenceSet π α z)) =ᵐ[U]
        (Set.Ici α).indicator (fun _ ↦ 1) := by
      filter_upwards [hK_front] with β hβ_front
      have hprob : IsProbabilityMeasure (K_z β) := inferInstance
      have hfront_one : (K_z β) (frontier (imConfidenceSet π β z)) = 1 := by
        rw [← ENNReal.ofReal_one, ← hβ_front, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      by_cases hαβ : α ≤ β
      · rw [Set.indicator_of_mem hαβ]
        have hclosed : IsClosed (imConfidenceSet π β z) :=
          imConfidenceSet_def π β z ▸ isClosed_Ici.preimage hcont
        have hsub : frontier (imConfidenceSet π β z) ⊆ imConfidenceSet π α z := fun θ hmem ↦ by
          have hβmem : θ ∈ imConfidenceSet π β z := hclosed.closure_eq ▸ hmem.1
          exact mem_imConfidenceSet_iff.mpr (hαβ.trans (mem_imConfidenceSet_iff.mp hβmem))
        exact le_antisymm prob_le_one (hfront_one.symm.trans_le (measure_mono hsub))
      · rw [Set.indicator_of_notMem hαβ]
        have hlt : β < α := lt_of_not_ge hαβ
        have hdisj : Disjoint (frontier (imConfidenceSet π β z)) (imConfidenceSet π α z) :=
          Set.disjoint_left.mpr fun θ hθ hθs ↦
            ne_of_lt (lt_of_lt_of_le hlt (mem_imConfidenceSet_iff.mp hθs))
              (frontier_imConfidenceSet_subset_levelSet hcont β hθ).symm
        have hcompl : (K_z β) (frontier (imConfidenceSet π β z))ᶜ = 0 := by
          rw [measure_compl measurableSet_frontier (measure_ne_top _ _), hfront_one,
            measure_univ, tsub_self]
        exact le_antisymm ((measure_mono hdisj.subset_compl_left).trans hcompl.le) zero_le
    have hU_Ici : U (Ici α) = ENNReal.ofReal (1 - α) := by
      have hinter : Ici α ∩ Ioc (0 : ℝ) 1 =ᵐ[volume] Ioc α 1 := by
        rcases hα.1.eq_or_lt with rfl | hα_pos
        · filter_upwards with x
          simp only [mem_inter_iff, mem_Ici, mem_Ioc, and_iff_right_iff_imp]
          exact fun h ↦ h.1.le
        · have hae : ({α} : Set ℝ)ᶜ ∈ ae volume := by
            rw [mem_ae_iff, compl_compl, Real.volume_singleton]
          filter_upwards [hae] with x hx
          simp only [mem_compl_iff, mem_singleton_iff] at hx
          simp only [mem_inter_iff, mem_Ici, mem_Ioc]
          exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm hx), h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1.le, hα_pos.trans h1, h2⟩⟩
      change TauCeti.Probability.uniformMeasure 0 1 (Ici α) = ENNReal.ofReal (1 - α)
      rw [TauCeti.Probability.uniformMeasure_apply, measure_congr hinter, Real.volume_Ioc]
      simp
    rw [measureReal_def, hbind, lintegral_congr_ae h_ae_ind,
      lintegral_indicator_const measurableSet_Ici, one_mul, hU_Ici,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hα.2)]
  refine isInnerProbabilisticApprox_iff.mpr
    ⟨(mem_imCredalSet_iff_imConfidenceSet hmeas h01).mpr fun α hα ↦ ?_, hQ_eq⟩
  rw [hQ_eq α hα]

/-- Non-vacuity witness for `isInnerProbabilisticApprox_bind_of_continuous_frontier`: on the
continuous ramp contour `π _ θ := max 0 (min 1 θ)` and deterministic frontier kernel `K β = δ_β`,
`(K β).real (frontier (imConfidenceSet π β ())) = 1` holds for `Unif(0, 1)`-almost every `β`
and `(Unif(0, 1)).bind K` is an inner probabilistic approximation. -/
theorem exists_isInnerProbabilisticApprox_continuous_frontier :
    let π : Unit → ℝ → ℝ := fun _ θ ↦ max 0 (min 1 θ)
    let K : Kernel ℝ ℝ := Kernel.deterministic id measurable_id
    IsPossibilityContour (π ()) ∧ Continuous (π ()) ∧
      (∀ θ : ℝ, 0 ≤ π () θ ∧ π () θ ≤ 1) ∧
      (∀ᵐ β ∂(TauCeti.Probability.uniformMeasure 0 1),
        (K β).real (frontier (imConfidenceSet π β ())) = 1) ∧
      IsInnerProbabilisticApprox π () ((TauCeti.Probability.uniformMeasure 0 1).bind K) := by
  intro π K
  have hcont : Continuous (π ()) := continuous_const.max (continuous_const.min continuous_id)
  have h01 : ∀ θ : ℝ, 0 ≤ π () θ ∧ π () θ ≤ 1 := fun θ ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hposs : IsPossibilityContour (π ()) := by
    refine ⟨h01, le_antisymm (csSup_le (Set.range_nonempty _) ?_)
      (le_csSup ⟨1, ?_⟩ ⟨1, by simp [π]⟩)⟩
    · rintro _ ⟨θ, rfl⟩; exact (h01 θ).2
    · rintro _ ⟨θ, rfl⟩; exact (h01 θ).2
  have hU_Ioo : ∀ᵐ β ∂(TauCeti.Probability.uniformMeasure 0 1), β ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff]
    change TauCeti.Probability.uniformMeasure 0 1 (Ioo (0 : ℝ) 1)ᶜ = 0
    have hinter : (Ioo (0 : ℝ) 1)ᶜ ∩ Ioc (0 : ℝ) 1 = {1} := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Ioo, not_and, not_lt, mem_Ioc,
        mem_singleton_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ le_antisymm h3 (h1 h2),
        fun h ↦ by subst h; exact ⟨fun _ ↦ le_rfl, zero_lt_one, le_rfl⟩⟩
    rw [TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_singleton, mul_zero]
  have hK_front : ∀ᵐ β ∂(TauCeti.Probability.uniformMeasure 0 1),
      (K β).real (frontier (imConfidenceSet π β ())) = 1 := by
    filter_upwards [hU_Ioo] with β hβ
    have hset : imConfidenceSet π β () = Ici β := by
      ext θ
      simp only [mem_imConfidenceSet_iff, π, mem_Ici]
      constructor
      · intro h
        by_contra hlt
        have hlt' : θ < β := lt_of_not_ge hlt
        have : max 0 (min 1 θ) < β := by
          rcases le_total θ 0 with h0 | h0
          · rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]; exact hβ.1
          · rw [min_eq_right (hlt'.le.trans hβ.2.le), max_eq_right h0]; exact hlt'
        exact not_le_of_gt this h
      · intro h; exact le_max_of_le_right (le_min hβ.2.le h)
    rw [hset, frontier_Ici]
    simp [K, Kernel.deterministic_apply]
  exact ⟨hposs, hcont, h01, hK_front,
    isInnerProbabilisticApprox_bind_of_continuous_frontier hcont h01 hK_front⟩

/-- **Discontinuous Frontier Counterexample (`imreview.tex:582`)**: on the discontinuous
ramp contour `π _ θ := if θ ∈ [0, 1] then θ else 0`, `K β = if β = 0 then δ_0 else δ_1` has
full mass `1` on `frontier (imConfidenceSet π β ())` for `β ∈ (0, 1)`, yet `(Unif(0, 1)).bind K`
is not an inner probabilistic approximation. -/
theorem not_isInnerProbabilisticApprox_of_frontier_discontinuous :
    let π : Unit → ℝ → ℝ := fun _ θ ↦ if θ ∈ Icc (0 : ℝ) 1 then θ else 0
    let k : ℝ → ℝ := fun β ↦ if β = 0 then 0 else 1
    let hk : Measurable k :=
      Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
    let K : Kernel ℝ ℝ := Kernel.deterministic k hk
    IsPossibilityContour (π ()) ∧
      (∀ β : ℝ, K β = if β = 0 then Measure.dirac 0 else Measure.dirac 1) ∧
      (∀ β ∈ Ioo (0 : ℝ) 1, (K β).real (frontier (imConfidenceSet π β ())) = 1) ∧
      ¬ IsInnerProbabilisticApprox π () ((TauCeti.Probability.uniformMeasure 0 1).bind K) := by
  intro π k hk K
  have hcontour : IsPossibilityContour (π ()) := isPossibilityContour_of_exists_eq_one
    (fun θ ↦ by dsimp [π]; split_ifs with hθ; exacts [hθ, ⟨le_rfl, zero_le_one⟩]) ⟨1, by simp [π]⟩
  have hK_eq : ∀ β : ℝ, K β = if β = 0 then Measure.dirac 0 else Measure.dirac 1 := fun β ↦ by
    rw [Kernel.deterministic_apply]; dsimp [k]; split_ifs <;> rfl
  have hcut : ∀ {β : ℝ}, 0 < β → imConfidenceSet π β () = Icc β 1 := fun hβ ↦ by
    ext θ; simp only [mem_imConfidenceSet_iff, mem_Icc, π]
    split_ifs with hθ
    exacts [⟨fun h ↦ ⟨h, hθ.2⟩, fun h ↦ h.1⟩,
      ⟨fun h ↦ False.elim (not_le_of_gt hβ h), fun h ↦ False.elim (hθ ⟨hβ.le.trans h.1, h.2⟩)⟩]
  have hfront : ∀ β ∈ Ioo (0 : ℝ) 1,
      (K β).real (frontier (imConfidenceSet π β ())) = 1 := fun β hβ ↦ by
    have h1_mem : (1 : ℝ) ∈ frontier (Icc β 1) := by
      refine ⟨subset_closure ⟨hβ.2.le, le_rfl⟩, fun hint ↦ ?_⟩
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
      have hm : (1 + ε / 2 : ℝ) ∈ Metric.ball (1 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq]
        simp [abs_of_pos (by linarith : 0 < ε / 2), half_lt_self hε]
      linarith [(hball hm).2]
    rw [hK_eq β, ite_eq_right_iff.mpr fun h ↦ absurd h hβ.1.ne', hcut hβ.1, measureReal_def,
      Measure.dirac_apply' (1 : ℝ) measurableSet_frontier]; simp [h1_mem]
  have hnot_inner :
      ¬ IsInnerProbabilisticApprox π () ((TauCeti.Probability.uniformMeasure 0 1).bind K) := by
    intro hinner
    have hexact := (isInnerProbabilisticApprox_iff.mp hinner).2 (1 / 2) ⟨by norm_num, by norm_num⟩
    let U : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    have hae_ne : ∀ᵐ β ∂U, β ≠ 0 := by
      rw [ae_iff]; simp only [not_not, Set.ofPred_eq_eq_singleton]
      rw [TauCeti.Probability.uniformMeasure_apply,
        measure_mono_null inter_subset_left Real.volume_singleton, mul_zero]
    have hae_one : ∀ᵐ β ∂U, K β (imConfidenceSet π (1 / 2) ()) = 1 := by
      filter_upwards [hae_ne] with β hβ
      rw [hK_eq β, ite_eq_right_iff.mpr fun h ↦ absurd h hβ, hcut (by norm_num),
        Measure.dirac_apply' _ measurableSet_Icc,
        Set.indicator_of_mem (by norm_num : (1 : ℝ) ∈ Icc (1 / 2) 1), Pi.one_apply]
    have hbind_one : (U.bind K) (imConfidenceSet π (1 / 2) ()) = 1 := by
      have hm : MeasurableSet (imConfidenceSet π (1 / 2) ()) := by
        rw [hcut (by norm_num)]; exact measurableSet_Icc
      rw [Measure.bind_apply hm K.aemeasurable, lintegral_congr_ae hae_one, lintegral_one,
        measure_univ]
    linarith [show (U.bind K).real (imConfidenceSet π (1 / 2) ()) = 1 from by
      rw [measureReal_def, hbind_one, ENNReal.toReal_one]]
  exact ⟨hcontour, hK_eq, hfront, hnot_inner⟩

end FrontierBridge

/-! ### 3. Ellipsoidal Outer Approximation Geometry (Figure 3) -/

section EllipsoidalOuterApproximation

/-- Ellipsoidal confidence set `{θ : EuclideanSpace ℝ (Fin d) | mahalanobisForm S (θ - m) ≤ r}`.
-/
def ellipsoidalConfidenceSet {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {θ : EuclideanSpace ℝ (Fin d) | mahalanobisForm S (θ - m) ≤ r}
/-- Unfolding formula for `ellipsoidalConfidenceSet`. -/
lemma ellipsoidalConfidenceSet_def {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) : ellipsoidalConfidenceSet m S r =
      {θ : EuclideanSpace ℝ (Fin d) | mahalanobisForm S (θ - m) ≤ r} := by rfl
/-- Membership characterization for `ellipsoidalConfidenceSet`. -/
@[simp, grind =]
lemma mem_ellipsoidalConfidenceSet_iff {d : ℕ} {m : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} {r : ℝ} {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ ellipsoidalConfidenceSet m S r ↔ mahalanobisForm S (θ - m) ≤ r := by rfl

/-- **Ellipsoidal Outer-Bound Coverage Preservation (Figure 3)**: any data-dependent ellipsoid
containing `imConfidenceSet π α z` preserves uniform `(1 - α)` frequentist coverage. -/
theorem coverage_ellipsoidalConfidenceSet_of_subset {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {P : EuclideanSpace ℝ (Fin d) → Measure Z} [∀ θ, IsProbabilityMeasure (P θ)]
    {π : Z → EuclideanSpace ℝ (Fin d) → ℝ} (hvalid : IsStronglyValidContour P π)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (m : Z → EuclideanSpace ℝ (Fin d)) (S : Z → Matrix (Fin d) (Fin d) ℝ) (r : Z → ℝ)
    (hsub : ∀ z : Z, imConfidenceSet π α z ⊆ ellipsoidalConfidenceSet (m z) (S z) (r z)) :
    sSup (Set.range fun θ : EuclideanSpace ℝ (Fin d) ↦
        (P θ).real {z : Z | θ ∉ ellipsoidalConfidenceSet (m z) (S z) (r z)}) ≤ α ∧
      IsConfidenceRegion P univ (fun z ↦ ellipsoidalConfidenceSet (m z) (S z) (r z)) α :=
  coverage_outerBound_of_imConfidenceSet_subset hvalid hα hsub

private lemma gaussianReal_zero_one_real_le_mul_volume (s : Set ℝ) (hs : MeasurableSet s)
    (hvol : volume s ≠ ⊤) :
    (gaussianReal 0 1).real s ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (volume s).toReal := by
  have hdens : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) := by
    simpa using gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hle_pt : ∀ x : ℝ, gaussianPDF 0 1 x ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) := by
    intro x; rw [gaussianPDF_def, gaussianPDFReal_def]; refine ENNReal.ofReal_le_ofReal ?_
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hexp : Real.exp (-(x ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])
    simpa [neg_div] using mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ (√(2 * Real.pi))⁻¹)
  have hmeas_le :
      (gaussianReal 0 1) s ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) * volume s :=
    (hdens ▸ withDensity_apply _ hs).symm ▸
      (setLIntegral_mono' hs fun x _ ↦ hle_pt x).trans_eq (setLIntegral_const _ _)
  rw [measureReal_def]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol) hmeas_le).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)])

private lemma map_ofLp_zero_multivariateGaussian_one :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)).map
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) = gaussianReal 0 1 := by
  have hzero : (fun i : Fin 1 ↦ gaussianReal ((0 : EuclideanSpace ℝ (Fin 1)).ofLp i) 1) =
      fun _ ↦ gaussianReal (0 : ℝ) 1 := funext fun _ ↦ by simp
  rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
    Measure.map_map (by fun_prop) (by fun_prop),
    show (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) ∘ WithLp.toLp 2 = Function.eval 0 from rfl,
    hzero]
  exact (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal (0 : ℝ) 1) 0).map_eq

/-- **Non-Containing Ellipsoid Coverage Failure (Figure 3)**: in `d = 1` Gaussian location
`P_θ = N(θ, 1)`, the IM contour is strongly valid at `α = 1 / 10`, yet `ellipsoidalConfidenceSet z
1 (1 / 4)` fails `C_{1/10}(0) ⊆ C_bad 0` and strictly violates `1 - α` coverage at `θ = 0`. -/
theorem exists_non_containing_ellipsoid_violating_coverage :
    let P : EuclideanSpace ℝ (Fin 1) → Measure (EuclideanSpace ℝ (Fin 1)) :=
      fun θ ↦ multivariateGaussian θ (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let p : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun θ z ↦ TauCeti.Probability.multivariateGaussianPDFReal θ 1 z
    let π := possibilisticIMContour P p
    let C_bad : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) :=
      fun z ↦ ellipsoidalConfidenceSet z 1 (1 / 4)
    IsStronglyValidContour P π ∧
      (∀ z : EuclideanSpace ℝ (Fin 1), IsPossibilityContour (π z)) ∧
      ¬ (imConfidenceSet π (1 / 10) 0 ⊆ C_bad 0) ∧
      (P 0).real {z : EuclideanSpace ℝ (Fin 1) | 0 ∈ C_bad z} < 1 - (1 / 10 : ℝ) ∧
      ¬ IsConfidenceRegion P univ C_bad (1 / 10) := by
  intro P p π C_bad
  have hc_pos : 0 < (2 * Real.pi) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) *
      (1 : Matrix (Fin 1) (Fin 1) ℝ).det ^ (-(1 : ℝ) / 2) := by
    simp only [Fintype.card_fin, Nat.cast_one, Matrix.det_one]; positivity
  have hp_max : ∀ z θ : EuclideanSpace ℝ (Fin 1), p θ z ≤ p z z := fun z θ ↦ by
    simp only [p, TauCeti.Probability.multivariateGaussianPDFReal_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc_pos.le
    rw [← mahalanobisForm_def 1 (z - θ), mahalanobisForm_one]
    simp only [sub_self, map_zero, inner_zero_left, neg_zero, zero_div]
    linarith [sq_nonneg ‖z - θ‖]
  have hp_pos : ∀ z : EuclideanSpace ℝ (Fin 1), 0 < p z z := fun z ↦ by
    simp only [p, TauCeti.Probability.multivariateGaussianPDFReal_def, sub_self, map_zero,
      inner_zero_left, neg_zero, zero_div, Real.exp_zero, mul_one]; exact hc_pos
  have hR_eq : ∀ w θ : EuclideanSpace ℝ (Fin 1),
      relativeLikelihood p w θ = Real.exp (-‖w - θ‖ ^ 2 / 2) := fun w θ ↦ by
    have hsSup : sSup (Set.range fun ϑ : EuclideanSpace ℝ (Fin 1) ↦ p ϑ w) = p w w :=
      le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨ϑ, rfl⟩; exact hp_max w ϑ))
        (le_csSup ⟨p w w, by rintro _ ⟨ϑ, rfl⟩; exact hp_max w ϑ⟩ ⟨w, rfl⟩)
    rw [relativeLikelihood_def, hsSup]
    simp only [p, TauCeti.Probability.multivariateGaussianPDFReal_def]
    rw [← mahalanobisForm_def 1 (w - θ), mahalanobisForm_one]
    simp only [sub_self, map_zero, inner_zero_left, neg_zero, zero_div, Real.exp_zero, mul_one]
    rw [mul_div_cancel_left₀ _ hc_pos.ne']
  have hvalid : IsStronglyValidContour P π :=
    stronglyValid_possibilisticIMContour P p fun θ ↦ by
      rw [show (fun w ↦ relativeLikelihood p w θ) = fun w ↦ Real.exp (-‖w - θ‖ ^ 2 / 2) from
        funext fun w ↦ hR_eq w θ]; fun_prop
  have hcont : ∀ z : EuclideanSpace ℝ (Fin 1), IsPossibilityContour (π z) := fun z ↦
    isPossibilityContour_possibilisticIMContour P p z ⟨z, hp_pos z, hp_max z,
      Filter.Eventually.of_forall fun w ↦
        ⟨fun ϑ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg ϑ 1 w,
          ⟨p w w, by rintro _ ⟨ϑ, rfl⟩; exact hp_max w ϑ⟩⟩⟩
  have hnorm_sq_1d (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  let θ₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  have hθ₁_norm : ‖θ₁‖ ^ 2 = 1 := by rw [hnorm_sq_1d]; simp [θ₁]
  have hθ₁_not : θ₁ ∉ C_bad 0 := by
    simp only [C_bad, mem_ellipsoidalConfidenceSet_iff, sub_zero, mahalanobisForm_one, hθ₁_norm]
    norm_num
  have hpos_s : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hθ₁_in : θ₁ ∈ imConfidenceSet π (1 / 10) 0 := by
    rw [mem_imConfidenceSet_iff]; dsimp only [π]; rw [possibilisticIMContour_def]
    have hset : {w : EuclideanSpace ℝ (Fin 1) |
        relativeLikelihood p w θ₁ ≤ relativeLikelihood p 0 θ₁} = {w | 1 ≤ ‖w - θ₁‖ ^ 2} := by
      ext w; simp only [mem_ofPred_eq, hR_eq w θ₁, hR_eq 0 θ₁, Real.exp_le_exp, zero_sub,
        norm_neg, hθ₁_norm]; constructor <;> intro h <;> linarith
    have hshift : P θ₁ = (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (1 : Matrix (Fin 1) (Fin 1) ℝ)).map (fun u ↦ u + θ₁) := by
      simpa [P, add_zero] using (TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 1)) Matrix.PosSemidef.one 1 θ₁).symm
    have heval : (P θ₁).real {w | 1 ≤ ‖w - θ₁‖ ^ 2} =
        (gaussianReal 0 1).real (Ioo (-1 : ℝ) 1)ᶜ := by
      rw [hshift, map_measureReal_apply (by fun_prop) (by measurability)]
      have hpre : (fun u : EuclideanSpace ℝ (Fin 1) ↦ u + θ₁) ⁻¹' {w | 1 ≤ ‖w - θ₁‖ ^ 2} =
          (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) ⁻¹' (Ioo (-1 : ℝ) 1)ᶜ := by
        ext u; simp only [mem_preimage, mem_ofPred_eq, add_sub_cancel_right, hnorm_sq_1d,
          mem_compl_iff, mem_Ioo, not_and_or, not_lt]
        rw [← one_pow 2, sq_le_sq, abs_one, le_abs]; norm_num; rw [or_comm, le_neg]
      rw [hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Ioo.compl,
        map_ofLp_zero_multivariateGaussian_one]
    rw [hset, heval, probReal_compl_eq_one_sub measurableSet_Ioo]
    have hIoo_le := gaussianReal_zero_one_real_le_mul_volume (Ioo (-1 : ℝ) 1) measurableSet_Ioo
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)] at hIoo_le
    have hsqrt_gt : (20 / 9 : ℝ) < √(2 * Real.pi) :=
      (Real.lt_sqrt (by norm_num)).mpr (by linarith [Real.pi_gt_three])
    have hinv_lt : (√(2 * Real.pi))⁻¹ * 2 < 9 / 10 := by
      rw [← div_eq_inv_mul, div_lt_iff₀ hpos_s]; linarith
    linarith [hIoo_le, hinv_lt]
  have hcov_bad : (P 0).real {z : EuclideanSpace ℝ (Fin 1) | 0 ∈ C_bad z} < 1 - (1 / 10 : ℝ) := by
    have hset : {z : EuclideanSpace ℝ (Fin 1) | 0 ∈ C_bad z} =
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) ⁻¹' Icc (-1 / 2 : ℝ) (1 / 2) := by
      ext z; simp only [C_bad, mem_ofPred_eq, mem_ellipsoidalConfidenceSet_iff, zero_sub,
        mahalanobisForm_neg, mahalanobisForm_one, hnorm_sq_1d, mem_preimage, mem_Icc]
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sq_le_sq,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_le]; norm_num
    rw [hset, ← map_measureReal_apply (by fun_prop) measurableSet_Icc,
      show P 0 = multivariateGaussian 0 1 from rfl, map_ofLp_zero_multivariateGaussian_one]
    have hIcc_le := gaussianReal_zero_one_real_le_mul_volume (Icc (-1 / 2 : ℝ) (1 / 2))
      measurableSet_Icc (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)] at hIcc_le
    have hsqrt2 : (2 : ℝ) < √(2 * Real.pi) :=
      (Real.lt_sqrt (by norm_num)).mpr (by linarith [Real.pi_gt_three])
    have hinv_lt : (√(2 * Real.pi))⁻¹ * 1 < 1 / 2 := by
      rw [mul_one, inv_lt_comm₀ hpos_s (by norm_num)]; linarith
    linarith [hIcc_le, hinv_lt]
  exact ⟨hvalid, hcont, fun hsub ↦ hθ₁_not (hsub hθ₁_in), hcov_bad, fun hconf ↦ by
    linarith [(isConfidenceRegion_iff.mp hconf).2 0 (mem_univ 0)]⟩

end EllipsoidalOuterApproximation

/-! ### 4. Plug-in Profile Marginal Contours (`imreview.tex:770-773`) -/

section PluginProfileContours

variable {Z TT Phi Lam : Type*}

/-- Full-parameter plug-in profile marginal IM contour
`π_z^{pr}(φ) = P_{θ̂_z}{ R^{pr}(Z, g(θ̂_z)) ≤ R^{pr}(z, φ) }` (`imreview.tex:771`). -/
def pluginProfileContourFull [MeasurableSpace Z] (P : TT → Measure Z) (p : TT → Z → ℝ)
    (g : TT → Phi) (θHat : Z → TT) (z : Z) (φ : Phi) : ℝ :=
  (P (θHat z)).real {w : Z |
    relativeProfileLikelihood p g w (g (θHat z)) ≤ relativeProfileLikelihood p g z φ}
/-- Unfolding formula for `pluginProfileContourFull`. -/
lemma pluginProfileContourFull_def [MeasurableSpace Z] (P : TT → Measure Z) (p : TT → Z → ℝ)
    (g : TT → Phi) (θHat : Z → TT) (z : Z) (φ : Phi) :
    pluginProfileContourFull P p g θHat z φ = (P (θHat z)).real {w : Z |
      relativeProfileLikelihood p g w (g (θHat z)) ≤ relativeProfileLikelihood p g z φ} := by rfl
/-- Pointwise evaluation of `pluginProfileContourFull`. -/
@[simp, grind =]
lemma pluginProfileContourFull_apply [MeasurableSpace Z] (P : TT → Measure Z) (p : TT → Z → ℝ)
    (g : TT → Phi) (θHat : Z → TT) (z : Z) (φ : Phi) :
    pluginProfileContourFull P p g θHat z φ = (P (θHat z)).real {w : Z |
      relativeProfileLikelihood p g w (g (θHat z)) ≤ relativeProfileLikelihood p g z φ} := by rfl
/-- Equality relating `pluginProfileContourFull` to `oracleProfileContourFull` at `θHat z`. -/
lemma pluginProfileContourFull_eq_oracleProfileContourFull [MeasurableSpace Z]
    (P : TT → Measure Z) (p : TT → Z → ℝ) (g : TT → Phi) (θHat : Z → TT) (z : Z) (φ : Phi) :
    pluginProfileContourFull P p g θHat z φ = oracleProfileContourFull P p g (θHat z) z φ := by
  rw [pluginProfileContourFull_def, oracleProfileContourFull_def]

/-- Split-parameter plug-in profile marginal IM contour
`π_z^{pr}(φ) = P_{(φ, λ̂_z)}{ R^{pr}(Z, φ) ≤ R^{pr}(z, φ) }` (`imreview.tex:772`). -/
def pluginProfileContourSplit [MeasurableSpace Z] (P : Phi × Lam → Measure Z)
    (p : Phi × Lam → Z → ℝ) (lamHat : Z → Lam) (z : Z) (φ : Phi) : ℝ :=
  (P (φ, lamHat z)).real {w : Z |
    relativeProfileLikelihood p Prod.fst w φ ≤ relativeProfileLikelihood p Prod.fst z φ}
/-- Unfolding formula for `pluginProfileContourSplit`. -/
lemma pluginProfileContourSplit_def [MeasurableSpace Z] (P : Phi × Lam → Measure Z)
    (p : Phi × Lam → Z → ℝ) (lamHat : Z → Lam) (z : Z) (φ : Phi) :
    pluginProfileContourSplit P p lamHat z φ = (P (φ, lamHat z)).real {w : Z |
      relativeProfileLikelihood p Prod.fst w φ ≤ relativeProfileLikelihood p Prod.fst z φ} :=
  by rfl
/-- Pointwise evaluation of `pluginProfileContourSplit`. -/
@[simp, grind =]
lemma pluginProfileContourSplit_apply [MeasurableSpace Z] (P : Phi × Lam → Measure Z)
    (p : Phi × Lam → Z → ℝ) (lamHat : Z → Lam) (z : Z) (φ : Phi) :
    pluginProfileContourSplit P p lamHat z φ = (P (φ, lamHat z)).real {w : Z |
      relativeProfileLikelihood p Prod.fst w φ ≤ relativeProfileLikelihood p Prod.fst z φ} :=
  by rfl
/-- Equality relating `pluginProfileContourSplit` to `oracleProfileContourSplit` at `lamHat z`. -/
lemma pluginProfileContourSplit_eq_oracleProfileContourSplit [MeasurableSpace Z]
    (P : Phi × Lam → Measure Z) (p : Phi × Lam → Z → ℝ) (lamHat : Z → Lam) (z : Z) (φ : Phi) :
    pluginProfileContourSplit P p lamHat z φ = oracleProfileContourSplit P p (lamHat z) z φ := by
  rw [pluginProfileContourSplit_def, oracleProfileContourSplit_def]

/-- `[0, 1]` range bound for `pluginProfileContourFull`. -/
theorem pluginProfileContourFull_mem_Icc [MeasurableSpace Z] (P : TT → Measure Z)
    [∀ θ, IsProbabilityMeasure (P θ)] (p : TT → Z → ℝ) (g : TT → Phi) (θHat : Z → TT)
    (z : Z) (φ : Phi) : pluginProfileContourFull P p g θHat z φ ∈ Icc (0 : ℝ) 1 :=
  pluginProfileContourFull_apply P p g θHat z φ ▸ ⟨measureReal_nonneg, measureReal_le_one⟩
/-- `[0, 1]` range bound for `pluginProfileContourSplit`. -/
theorem pluginProfileContourSplit_mem_Icc [MeasurableSpace Z] (P : Phi × Lam → Measure Z)
    [∀ θ, IsProbabilityMeasure (P θ)] (p : Phi × Lam → Z → ℝ) (lamHat : Z → Lam)
    (z : Z) (φ : Phi) : pluginProfileContourSplit P p lamHat z φ ∈ Icc (0 : ℝ) 1 :=
  pluginProfileContourSplit_apply P p lamHat z φ ▸ ⟨measureReal_nonneg, measureReal_le_one⟩
/-- At a positive global MLE `θHat z` of `p · z`,
`pluginProfileContourFull P p g θHat z (g (θHat z)) = 1`. -/
theorem pluginProfileContourFull_mle_eq_one [MeasurableSpace Z] (P : TT → Measure Z)
    [∀ θ, IsProbabilityMeasure (P θ)] {p : TT → Z → ℝ} (g : TT → Phi) (θHat : Z → TT) {z : Z}
    (hnn : ∀ w θ, 0 ≤ p θ w) (hbdd : ∀ w, BddAbove (Set.range fun ϑ ↦ p ϑ w))
    (hpos : 0 < p (θHat z) z) (hmax : ∀ ϑ : TT, p ϑ z ≤ p (θHat z) z) :
    pluginProfileContourFull P p g θHat z (g (θHat z)) = 1 := by
  have huniv : {w : Z | relativeProfileLikelihood p g w (g (θHat z)) ≤
      relativeProfileLikelihood p g z (g (θHat z))} = univ := by
    ext w; simp only [mem_ofPred_eq, mem_univ, iff_true,
      relativeProfileLikelihood_mle_eq_one (hnn z) hpos hmax g]
    exact (relativeProfileLikelihood_mem_Icc (hnn w) (hbdd w) g (g (θHat z))).2
  rw [pluginProfileContourFull_apply, huniv, probReal_univ]
/-- Under a positive global MLE `θHat z`, `pluginProfileContourFull P p g θHat z` is a
possibility contour on `Phi`. -/
theorem isPossibilityContour_pluginProfileContourFull [MeasurableSpace Z] (P : TT → Measure Z)
    [∀ θ, IsProbabilityMeasure (P θ)] {p : TT → Z → ℝ} (g : TT → Phi) (θHat : Z → TT) {z : Z}
    (hnn : ∀ w θ, 0 ≤ p θ w) (hbdd : ∀ w, BddAbove (Set.range fun ϑ ↦ p ϑ w))
    (hpos : 0 < p (θHat z) z) (hmax : ∀ ϑ : TT, p ϑ z ≤ p (θHat z) z) :
    IsPossibilityContour (pluginProfileContourFull P p g θHat z) :=
  isPossibilityContour_of_exists_eq_one (pluginProfileContourFull_mem_Icc P p g θHat z)
    ⟨g (θHat z), pluginProfileContourFull_mle_eq_one P g θHat hnn hbdd hpos hmax⟩
/-- At a positive global MLE `(φ₀, l)` of `p · z`,
`pluginProfileContourSplit P p lamHat z φ₀ = 1`. -/
theorem pluginProfileContourSplit_mle_eq_one [MeasurableSpace Z] (P : Phi × Lam → Measure Z)
    [∀ θ, IsProbabilityMeasure (P θ)] {p : Phi × Lam → Z → ℝ} (lamHat : Z → Lam) {z : Z}
    {φ₀ : Phi} (hnn : ∀ w θ, 0 ≤ p θ w) (hbdd : ∀ w, BddAbove (Set.range fun ϑ ↦ p ϑ w))
    (hmle : ∃ l : Lam, 0 < p (φ₀, l) z ∧ ∀ ϑ : Phi × Lam, p ϑ z ≤ p (φ₀, l) z) :
    pluginProfileContourSplit P p lamHat z φ₀ = 1 := by
  obtain ⟨l, hpos, hmax⟩ := hmle
  have hpr_one : relativeProfileLikelihood p Prod.fst z φ₀ = 1 := by
    simpa using relativeProfileLikelihood_mle_eq_one (hnn z) hpos hmax Prod.fst
  have huniv : {w : Z | relativeProfileLikelihood p Prod.fst w φ₀ ≤
      relativeProfileLikelihood p Prod.fst z φ₀} = univ := by
    ext w; simp only [mem_ofPred_eq, mem_univ, iff_true, hpr_one]
    exact (relativeProfileLikelihood_mem_Icc (hnn w) (hbdd w) Prod.fst φ₀).2
  rw [pluginProfileContourSplit_apply, huniv, probReal_univ]
/-- Whenever `p · z` attains a positive global maximum, `pluginProfileContourSplit P p lamHat z`
is a possibility contour on `Phi`. -/
theorem isPossibilityContour_pluginProfileContourSplit [MeasurableSpace Z]
    (P : Phi × Lam → Measure Z) [∀ θ, IsProbabilityMeasure (P θ)] {p : Phi × Lam → Z → ℝ}
    (lamHat : Z → Lam) {z : Z} (hnn : ∀ w θ, 0 ≤ p θ w)
    (hbdd : ∀ w, BddAbove (Set.range fun ϑ ↦ p ϑ w))
    (hmle : ∃ θHat : Phi × Lam, 0 < p θHat z ∧ ∀ ϑ : Phi × Lam, p ϑ z ≤ p θHat z) :
    IsPossibilityContour (pluginProfileContourSplit P p lamHat z) := by
  obtain ⟨⟨φ₀, l⟩, hpos, hmax⟩ := hmle
  exact isPossibilityContour_of_exists_eq_one (pluginProfileContourSplit_mem_Icc P p lamHat z)
    ⟨φ₀, pluginProfileContourSplit_mle_eq_one P lamHat hnn hbdd ⟨l, hpos, hmax⟩⟩
/-- Pivotal collapse for `pluginProfileContourSplit` when the law of
`w ↦ relativeProfileLikelihood p Prod.fst w φ` is constant across `Prod.fst ⁻¹' {φ}`. -/
theorem pluginProfileContourSplit_eq_profileMarginalContour_of_pivot [MeasurableSpace Z]
    (P : Phi × Lam → Measure Z) (p : Phi × Lam → Z → ℝ) (lamHat : Z → Lam) (z : Z) (φ : Phi)
    (hmeas : ∀ θ ∈ Prod.fst ⁻¹' {φ},
      AEMeasurable (fun w ↦ relativeProfileLikelihood p Prod.fst w φ) (P θ))
    (hpiv : ∀ θ ∈ Prod.fst ⁻¹' {φ},
      (P θ).map (fun w ↦ relativeProfileLikelihood p Prod.fst w φ) =
        (P (φ, lamHat z)).map (fun w ↦ relativeProfileLikelihood p Prod.fst w φ)) :
    pluginProfileContourSplit P p lamHat z φ = profileMarginalContour P p Prod.fst z φ :=
  (profileMarginalContour_eq_of_pivot P p Prod.fst z rfl hmeas hpiv).symm
/-- Fiberwise pivotal collapse for `pluginProfileContourFull` when `g (θHat z) = φ`. -/
theorem pluginProfileContourFull_eq_profileMarginalContour_of_eq [MeasurableSpace Z]
    (P : TT → Measure Z) (p : TT → Z → ℝ) (g : TT → Phi) (θHat : Z → TT) (z : Z) {φ : Phi}
    (hφ : g (θHat z) = φ)
    (hmeas : ∀ θ ∈ g ⁻¹' {φ}, AEMeasurable (fun w ↦ relativeProfileLikelihood p g w φ) (P θ))
    (hpiv : ∀ θ ∈ g ⁻¹' {φ}, (P θ).map (fun w ↦ relativeProfileLikelihood p g w φ) =
      (P (θHat z)).map (fun w ↦ relativeProfileLikelihood p g w φ)) :
    pluginProfileContourFull P p g θHat z φ = profileMarginalContour P p g z φ := by
  rw [pluginProfileContourFull_apply, hφ]
  exact (profileMarginalContour_eq_of_pivot P p g z hφ hmeas hpiv).symm

/-- Global pivotal collapse for `pluginProfileContourFull` when
`w ↦ relativeProfileLikelihood p g w (g θ)` has constant law under `P θ`. -/
theorem pluginProfileContourFull_eq_profileMarginalContour_of_global_pivot [MeasurableSpace Z]
    (P : TT → Measure Z) (p : TT → Z → ℝ) (g : TT → Phi) (θHat : Z → TT) (z : Z) {φ : Phi}
    (hφ : φ ∈ Set.range g)
    (hmeas : ∀ θ : TT, AEMeasurable (fun w ↦ relativeProfileLikelihood p g w (g θ)) (P θ))
    (hpiv : ∀ θ₁ θ₂ : TT,
      (P θ₁).map (fun w ↦ relativeProfileLikelihood p g w (g θ₁)) =
        (P θ₂).map (fun w ↦ relativeProfileLikelihood p g w (g θ₂))) :
    pluginProfileContourFull P p g θHat z φ = profileMarginalContour P p g z φ := by
  obtain ⟨θ₀, rfl⟩ := hφ
  have hmeas_fib : ∀ θ ∈ g ⁻¹' {g θ₀},
      AEMeasurable (fun w ↦ relativeProfileLikelihood p g w (g θ₀)) (P θ) := fun θ hθ ↦ by
    rw [← mem_singleton_iff.mp (mem_preimage.mp hθ)]; exact hmeas θ
  have hpiv_fib : ∀ θ ∈ g ⁻¹' {g θ₀},
      (P θ).map (fun w ↦ relativeProfileLikelihood p g w (g θ₀)) =
        (P θ₀).map (fun w ↦ relativeProfileLikelihood p g w (g θ₀)) := fun θ hθ ↦ by
    conv_lhs => rw [← mem_singleton_iff.mp (mem_preimage.mp hθ)]; exact hpiv θ θ₀
  rw [profileMarginalContour_eq_of_pivot P p g z rfl hmeas_fib hpiv_fib,
    pluginProfileContourFull_apply]
  change (P (θHat z)).real ((fun w ↦ relativeProfileLikelihood p g w (g (θHat z))) ⁻¹'
      Iic (relativeProfileLikelihood p g z (g θ₀))) =
    (P θ₀).real ((fun w ↦ relativeProfileLikelihood p g w (g θ₀)) ⁻¹'
      Iic (relativeProfileLikelihood p g z (g θ₀)))
  rw [← map_measureReal_apply_of_aemeasurable (hmeas (θHat z)) measurableSet_Iic,
    ← map_measureReal_apply_of_aemeasurable (hmeas θ₀) measurableSet_Iic, hpiv (θHat z) θ₀]

end PluginProfileContours

/-! ### 5. Zero-One Classification Loss Bayes Optimality & `imreview.tex:819` Sign Discrepancy -/

section ZeroOneClassification

/-- Literal match indicator `1{y = c_θ(x)}` written in `imreview.tex:819` (inverts the
classification zero-one loss and is refuted by `not_bayesOptimal_literalZeroOneMatchLoss`). -/
def literalZeroOneMatchLoss {X Y TT : Type*} (c : TT → X → Y) (θ : TT) (z : X × Y) : ℝ :=
  by classical exact if z.2 = c θ z.1 then 1 else 0
/-- Unfolding formula for `literalZeroOneMatchLoss`. -/
lemma literalZeroOneMatchLoss_def {X Y TT : Type*} (c : TT → X → Y) (θ : TT) (z : X × Y) :
    literalZeroOneMatchLoss c θ z =
      (by classical exact if z.2 = c θ z.1 then 1 else 0) := by rfl
/-- Pointwise evaluation of `literalZeroOneMatchLoss`. -/
@[simp, grind =]
lemma literalZeroOneMatchLoss_apply {X Y TT : Type*} (c : TT → X → Y) (θ : TT) (z : X × Y) :
    literalZeroOneMatchLoss c θ z =
      (by classical exact if z.2 = c θ z.1 then 1 else 0) := by rfl

/-- **Refutation of `imreview.tex:819` (`literalZeroOneMatchLoss`)**: on a `(2/3, 1/3)` Bernoulli
distribution on `Bool`, the Bayes-optimal constant classifier `true` has strictly larger expected
`literalZeroOneMatchLoss` (`2/3`) than the suboptimal constant classifier `false` (`1/3`). -/
theorem not_bayesOptimal_literalZeroOneMatchLoss :
    let P_Y : Measure Bool :=
      ENNReal.ofReal (2 / 3) • Measure.dirac true + ENNReal.ofReal (1 / 3) • Measure.dirac false
    let P : Measure (Unit × Bool) := (Measure.dirac ()).prod P_Y
    let c : Bool → Unit → Bool := fun θ _ ↦ θ
    IsProbabilityMeasure P_Y ∧ (∀ y : Bool, P_Y.real {y} ≤ P_Y.real {c true ()}) ∧
      populationRisk P (zeroOneLoss c) true < populationRisk P (zeroOneLoss c) false ∧
      populationRisk P (literalZeroOneMatchLoss c) false <
        populationRisk P (literalZeroOneMatchLoss c) true := by
  intro P_Y P c
  have hprob_Y : IsProbabilityMeasure P_Y := ⟨by
    simp only [P_Y, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    norm_num⟩
  have htrue_real : P_Y.real {true} = 2 / 3 := by
    rw [measureReal_def]; simp [P_Y, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  have hfalse_real : P_Y.real {false} = 1 / 3 := by rw [measureReal_def]; simp [P_Y]
  have hopt_Y : ∀ y : Bool, P_Y.real {y} ≤ P_Y.real {c true ()} := fun y ↦ by
    cases y <;> simp [c, htrue_real, hfalse_real]; norm_num
  have hrisk_eval (f : Bool → ℝ) :
      (∫ z : Unit × Bool, f z.2 ∂P) = (2 / 3 : ℝ) * f true + (1 / 3 : ℝ) * f false := by
    have hint_f : Integrable (fun z : Unit × Bool ↦ f z.2) P :=
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (max |f true| |f false|)
        (Eventually.of_forall fun z ↦ by cases z.2 <;> simp [Real.norm_eq_abs])
    rw [show P = (Measure.dirac ()).prod P_Y from rfl, integral_prod _ hint_f, integral_dirac,
      show P_Y = ENNReal.ofReal (2 / 3) • Measure.dirac true +
        ENNReal.ofReal (1 / 3) • Measure.dirac false from rfl,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
      smul_eq_mul]
  have hz1 : populationRisk P (zeroOneLoss c) true = 1 / 3 := by
    rw [populationRisk_def, show (fun z : Unit × Bool ↦ zeroOneLoss c true z) =
      fun z ↦ if z.2 = true then (0 : ℝ) else 1 from by ext z; simp [zeroOneLoss_def, c],
      hrisk_eval (fun y : Bool ↦ if y = true then (0 : ℝ) else 1)]; norm_num
  have hz0 : populationRisk P (zeroOneLoss c) false = 2 / 3 := by
    rw [populationRisk_def, show (fun z : Unit × Bool ↦ zeroOneLoss c false z) =
      fun z ↦ if z.2 = false then (0 : ℝ) else 1 from by ext z; simp [zeroOneLoss_def, c],
      hrisk_eval (fun y : Bool ↦ if y = false then (0 : ℝ) else 1)]; norm_num
  have hl0 : populationRisk P (literalZeroOneMatchLoss c) false = 1 / 3 := by
    rw [populationRisk_def, show (fun z : Unit × Bool ↦ literalZeroOneMatchLoss c false z) =
      fun z ↦ if z.2 = false then (1 : ℝ) else 0 from by
      ext z; simp [literalZeroOneMatchLoss_apply, c],
      hrisk_eval (fun y : Bool ↦ if y = false then (1 : ℝ) else 0)]; norm_num
  have hl1 : populationRisk P (literalZeroOneMatchLoss c) true = 2 / 3 := by
    rw [populationRisk_def, show (fun z : Unit × Bool ↦ literalZeroOneMatchLoss c true z) =
      fun z ↦ if z.2 = true then (1 : ℝ) else 0 from by
      ext z; simp [literalZeroOneMatchLoss_apply, c],
      hrisk_eval (fun y : Bool ↦ if y = true then (1 : ℝ) else 0)]; norm_num
  exact ⟨hprob_Y, hopt_Y, by linarith, by linarith⟩

private lemma measurable_zeroOneLoss_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Finite Y] [MeasurableSingletonClass Y] {g : X → Y} (hg : Measurable g) :
    Measurable fun z : X × Y ↦ by classical exact if z.2 = g z.1 then (0 : ℝ) else 1 := by
  classical
  let : Fintype Y := Fintype.ofFinite Y
  have hm_set : MeasurableSet {z : X × Y | z.2 = g z.1} := by
    rw [show {z : X × Y | z.2 = g z.1} = ⋃ y : Y, (g ⁻¹' {y}) ×ˢ ({y} : Set Y) from by
      ext ⟨x, y⟩; simp [eq_comm]]
    exact MeasurableSet.iUnion fun y ↦
      (hg (measurableSet_singleton y)).prod (measurableSet_singleton y)
  exact Measurable.ite hm_set measurable_const measurable_const

private lemma populationRisk_compProd_zeroOneLoss {X Y TT : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [Finite Y] [MeasurableSingletonClass Y] (P_X : Measure X)
    [IsProbabilityMeasure P_X] (κ : Kernel X Y) [IsMarkovKernel κ] (c : TT → X → Y) {θ : TT}
    (hc : Measurable (c θ)) :
    populationRisk (P_X ⊗ₘ κ) (zeroOneLoss c) θ = ∫ x, (1 - (κ x).real {c θ x}) ∂P_X := by
  classical
  let : Fintype Y := Fintype.ofFinite Y
  have hm_z : Measurable fun z : X × Y ↦ zeroOneLoss c θ z := by
    simpa only [zeroOneLoss_def] using measurable_zeroOneLoss_comp hc
  have hint_z : Integrable (fun z : X × Y ↦ zeroOneLoss c θ z) (P_X ⊗ₘ κ) :=
    Integrable.of_bound hm_z.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (zeroOneLoss_mem_Icc c θ z).1]
      exact (zeroOneLoss_mem_Icc c θ z).2)
  rw [populationRisk_def, Measure.integral_compProd hint_z]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  have hfun : (fun y : Y ↦ zeroOneLoss c θ (x, y)) =
      fun y ↦ 1 - ({c θ x} : Set Y).indicator (1 : Y → ℝ) y := by
    ext y; simp only [zeroOneLoss_def, indicator_apply, mem_singleton_iff, Pi.one_apply]
    split_ifs <;> ring
  have hind_int : Integrable (({c θ x} : Set Y).indicator (1 : Y → ℝ)) (κ x) :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton (c θ x))
  rw [hfun, integral_sub (integrable_const 1) hind_int, integral_const, probReal_univ, one_smul,
    integral_indicator_one (measurableSet_singleton (c θ x))]

/-- **Bayes Optimality of Standard Zero-One Classification Loss (`zeroOneLoss`)**: under
`P = P_X ⊗ₘ κ` on a finite measurable label space `Y`, any measurable Bayes classifier `c θ_star`
satisfying `(κ x).real {y} ≤ (κ x).real {c θ_star x}` `P_X`-a.e. minimizes `populationRisk`. -/
theorem populationRisk_zeroOneLoss_bayesOptimal {X Y TT : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [Finite Y] [MeasurableSingletonClass Y] (P_X : Measure X)
    [IsProbabilityMeasure P_X] (κ : Kernel X Y) [IsMarkovKernel κ] (c : TT → X → Y)
    (hc : ∀ θ : TT, Measurable (c θ)) (θ_star : TT)
    (hopt : ∀ᵐ x ∂P_X, ∀ y : Y, (κ x).real {y} ≤ (κ x).real {c θ_star x}) (θ : TT) :
    populationRisk (P_X ⊗ₘ κ) (zeroOneLoss c) θ_star ≤
      populationRisk (P_X ⊗ₘ κ) (zeroOneLoss c) θ := by
  classical
  let : Fintype Y := Fintype.ofFinite Y
  rw [populationRisk_compProd_zeroOneLoss P_X κ c (hc θ_star),
    populationRisk_compProd_zeroOneLoss P_X κ c (hc θ)]
  have hint_fn (ϑ : TT) : Integrable (fun x : X ↦ 1 - (κ x).real {c ϑ x}) P_X := by
    refine Integrable.of_bound (measurable_const.sub ?_).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr measureReal_le_one)]
        linarith [measureReal_nonneg (μ := κ x) (s := {c ϑ x})])
    rw [show (fun x : X ↦ (κ x).real {c ϑ x}) =
        fun x ↦ ∑ y : Y, if c ϑ x = y then (κ x).real {y} else 0 from by ext x; simp]
    exact Finset.measurable_sum Finset.univ fun y _ ↦ Measurable.ite
      ((hc ϑ) (measurableSet_singleton y))
      (Kernel.measurable_coe κ (measurableSet_singleton y)).ennreal_toReal measurable_const
  refine integral_mono_ae (hint_fn θ_star) (hint_fn θ) ?_
  filter_upwards [hopt] with x hx; linarith [hx (c θ x)]

end ZeroOneClassification

/-! ### 6. Orbit / Permutation-Invariant `σ`-Algebra `condExp` Representation -/

section OrbitConditionalExpectation

/-- The permutation-invariant sub-`σ`-algebra on `Fin (n + 1) → Z`, consisting of measurable
sets invariant under every coordinate permutation `σ ∈ Equiv.Perm (Fin (n + 1))`. -/
@[instance_reducible]
def permInvariantMeasurableSpace (n : ℕ) (Z : Type*) [MeasurableSpace Z] :
    MeasurableSpace (Fin (n + 1) → Z) where
  MeasurableSet' s := MeasurableSet s ∧ ∀ σ : Equiv.Perm (Fin (n + 1)), (fun w ↦ w ∘ σ) ⁻¹' s = s
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ ↦ rfl⟩
  measurableSet_compl s hs := ⟨hs.1.compl, fun σ ↦ by rw [preimage_compl, hs.2 σ]⟩
  measurableSet_iUnion f hf := ⟨MeasurableSet.iUnion fun i ↦ (hf i).1, fun σ ↦ by
    rw [preimage_iUnion]; exact iUnion_congr fun i ↦ (hf i).2 σ⟩
/-- `permInvariantMeasurableSpace n Z` is a sub-`σ`-algebra of the product `σ`-algebra. -/
lemma permInvariantMeasurableSpace_le (n : ℕ) (Z : Type*) [MeasurableSpace Z] :
    permInvariantMeasurableSpace n Z ≤ (inferInstance : MeasurableSpace (Fin (n + 1) → Z)) :=
  fun _ hs ↦ hs.1
/-- Membership characterization for `permInvariantMeasurableSpace n Z`. -/
@[simp, grind =]
lemma measurableSet_permInvariantMeasurableSpace_iff {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    {s : Set (Fin (n + 1) → Z)} : MeasurableSet[permInvariantMeasurableSpace n Z] s ↔
      MeasurableSet s ∧ ∀ σ : Equiv.Perm (Fin (n + 1)), (fun w ↦ w ∘ σ) ⁻¹' s = s := Iff.rfl

/-- Orbit average `((n + 1)!)⁻¹ * ∑_{σ ∈ Perm (Fin (n + 1))} f (w ∘ σ)` over permutations. -/
def permAvg {n : ℕ} {Z : Type*} (f : (Fin (n + 1) → Z) → ℝ) (w : Fin (n + 1) → Z) : ℝ :=
  (Nat.factorial (n + 1) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (n + 1)), f (w ∘ σ)
/-- Unfolding formula for `permAvg`. -/
lemma permAvg_def {n : ℕ} {Z : Type*} (f : (Fin (n + 1) → Z) → ℝ) (w : Fin (n + 1) → Z) :
    permAvg f w = (Nat.factorial (n + 1) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (n + 1)), f (w ∘ σ) := by
  rfl
/-- Pointwise evaluation of `permAvg`. -/
@[simp, grind =]
lemma permAvg_apply {n : ℕ} {Z : Type*} (f : (Fin (n + 1) → Z) → ℝ) (w : Fin (n + 1) → Z) :
    permAvg f w = (Nat.factorial (n + 1) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (n + 1)), f (w ∘ σ) := by
  rfl
/-- `permAvg f` is invariant under right composition with every `τ : Equiv.Perm (Fin (n + 1))`. -/
lemma permAvg_comp_perm {n : ℕ} {Z : Type*} (f : (Fin (n + 1) → Z) → ℝ)
    (τ : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → Z) : permAvg f (w ∘ τ) = permAvg f w := by
  simp only [permAvg_apply]; congr 1
  simp_rw [show ∀ σ : Equiv.Perm (Fin (n + 1)), (w ∘ τ) ∘ σ = w ∘ (τ * σ) from fun _ ↦ rfl]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ (fun σ ↦ f (w ∘ σ)) fun _ ↦ rfl

private lemma measurable_permAvg_permInvariant {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    {f : (Fin (n + 1) → Z) → ℝ} (hf : Measurable f) :
    @Measurable (Fin (n + 1) → Z) ℝ (permInvariantMeasurableSpace n Z) _ (permAvg f) := by
  intro A hA; rw [measurableSet_permInvariantMeasurableSpace_iff]
  refine ⟨?_, fun τ ↦ by ext w; simp only [mem_preimage, permAvg_comp_perm]⟩
  have hm : Measurable (permAvg f) := by
    rw [show permAvg f = fun w ↦
        (Nat.factorial (n + 1) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (n + 1)), f (w ∘ σ) from
      funext (permAvg_apply f)]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun σ _ ↦
      hf.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i)))
  exact hm hA

/-- **Orbit Conditional Expectation Identity (`imreview.tex:853-858`)**: for any
permutation-invariant probability measure `P` on `Fin (n + 1) → Z` and measurable `P`-integrable
`f`, `permAvg f =ᵐ[P] P[f | permInvariantMeasurableSpace n Z]`. -/
theorem permAvg_ae_eq_condExp {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Measure (Fin (n + 1) → Z)) [IsProbabilityMeasure P]
    (hinv : ∀ σ : Equiv.Perm (Fin (n + 1)), P.map (fun w ↦ w ∘ σ) = P)
    {f : (Fin (n + 1) → Z) → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f P) :
    permAvg f =ᵐ[P] P[f | permInvariantMeasurableSpace n Z] := by
  have hmp (σ : Equiv.Perm (Fin (n + 1))) : MeasurePreserving (fun w ↦ w ∘ σ) P P :=
    ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i), hinv σ⟩
  have hcomp_int (σ : Equiv.Perm (Fin (n + 1))) : Integrable (fun w ↦ f (w ∘ σ)) P :=
    (integrable_map_measure (by rw [hinv σ]; exact hf_meas.aestronglyMeasurable)
      (hmp σ).measurable.aemeasurable).mp (by rw [hinv σ]; exact hf_int)
  have hint_avg : Integrable (permAvg f) P := by
    rw [show permAvg f = fun w ↦
        (Nat.factorial (n + 1) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (n + 1)), f (w ∘ σ) from
      funext (permAvg_apply f)]
    exact (integrable_finsetSum Finset.univ fun σ _ ↦ hcomp_int σ).const_mul _
  refine ae_eq_condExp_of_forall_setIntegral_eq (permInvariantMeasurableSpace_le n Z) hf_int
    (fun _ _ _ ↦ hint_avg.integrableOn) (fun s hs _ ↦ ?_)
    (measurable_permAvg_permInvariant hf_meas).stronglyMeasurable.aestronglyMeasurable
  calc ∫ w in s, permAvg f w ∂P
      = (Nat.factorial (n + 1) : ℝ)⁻¹ *
          ∫ w in s, (∑ σ : Equiv.Perm (Fin (n + 1)), f (w ∘ σ)) ∂P := by
          simp only [permAvg_apply, integral_const_mul]
    _ = (Nat.factorial (n + 1) : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin (n + 1)), ∫ w in s, f (w ∘ σ) ∂P := by
          congr 1; exact integral_finsetSum Finset.univ fun σ _ ↦ (hcomp_int σ).integrableOn
    _ = (Nat.factorial (n + 1) : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin (n + 1)), ∫ w in s, f w ∂P := by
          congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [← integral_indicator hs.1, ← integral_indicator hs.1]
          have hind_eq (w : Fin (n + 1) → Z) :
              s.indicator (fun u ↦ f (u ∘ σ)) w = s.indicator f (w ∘ σ) := by
            by_cases hw : w ∈ s
            · simp [hw, show w ∘ σ ∈ s from by rw [← hs.2 σ] at hw; exact hw]
            · simp [hw, show w ∘ σ ∉ s from fun hm' ↦ hw (by rw [← hs.2 σ]; exact hm')]
          simp_rw [hind_eq]
          rw [← integral_map (hmp σ).measurable.aemeasurable
            (by rw [hinv σ]; exact (hf_meas.indicator hs.1).aestronglyMeasurable), hinv σ]
    _ = ∫ w in s, f w ∂P := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]
/-- Exact evaluation of `permAvg` of the predictive threshold indicator at `Fin.snoc z z_next` as
`permPredictiveContour ρ z z_next`. -/
theorem permAvg_indicator_snoc_eq_permPredictiveContour {n : ℕ} {Z : Type*}
    (ρ : (Fin n → Z) → Z → ℝ) (z : Fin n → Z) (z_next : Z) :
    permAvg (fun w : Fin (n + 1) → Z ↦
        by classical exact if ρ (Fin.init w) (w (Fin.last n)) ≤ ρ z z_next then (1 : ℝ) else 0)
      (Fin.snoc z z_next) = permPredictiveContour ρ z z_next := by
  classical
  rw [permAvg_apply, permPredictiveContour_def, inv_mul_eq_div]; congr 1; simp [Finset.sum_boole]

/-- Conditional expectation and conformal-contour identification for symmetric conformity rankings
(`imreview.tex:853-858`). -/
theorem condExp_indicator_eq_permAvg_and_conformal {n : ℕ} {Z : Type*} [MeasurableSpace Z]
    (P : Measure (Fin (n + 1) → Z)) [IsProbabilityMeasure P]
    (hinv : ∀ σ : Equiv.Perm (Fin (n + 1)), P.map (fun w ↦ w ∘ σ) = P)
    {ρ : (Fin n → Z) → Z → ℝ} (hρ : IsFirstArgSymmetric ρ)
    (hmeas : Measurable fun p : (Fin n → Z) × Z ↦ ρ p.1 p.2) (z : Fin n → Z) (z_next : Z) :
    (let f : (Fin (n + 1) → Z) → ℝ := fun w ↦
        by classical exact if ρ (Fin.init w) (w (Fin.last n)) ≤ ρ z z_next then 1 else 0
     permAvg f =ᵐ[P] P[f | permInvariantMeasurableSpace n Z] ∧
       permAvg f (Fin.snoc z z_next) = conformalPredictiveContour ρ z z_next) := by
  classical
  let f : (Fin (n + 1) → Z) → ℝ := fun w ↦
    if ρ (Fin.init w) (w (Fin.last n)) ≤ ρ z z_next then 1 else 0
  have hf_meas : Measurable f := Measurable.ite (measurableSet_le (hmeas.comp
    ((measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc).prodMk
      (measurable_pi_apply (Fin.last n)))) measurable_const) measurable_const measurable_const
  refine ⟨permAvg_ae_eq_condExp P hinv hf_meas (Integrable.of_bound hf_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun w ↦ by dsimp [f]; split_ifs <;> norm_num)), ?_⟩
  rw [permAvg_indicator_snoc_eq_permPredictiveContour,
    permPredictiveContour_eq_conformalPredictiveContour hρ]

end OrbitConditionalExpectation
end Papers.arxiv_2507_09007
end

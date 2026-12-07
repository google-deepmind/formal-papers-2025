module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Momin Abbas, Ali Falahati, Hossein Goli,
   Mohammad Mohammadi Amiri, "Medix: Out-of-Distribution Detection from Unlabeled Wild Data via
   Robust Gradient Statistics", arXiv:2510.06505 (v2), https://arxiv.org/abs/2510.06505.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06505.Defs
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Latent Huber Gradient Mixture and Sub-Gaussian Distributional Assumptions

This module formalizes the stochastic Huber contamination partition `(I(ω), O(ω))`, sample counts
`(M_in(ω), M_out(ω))`, observed wild gradients `wildGradient`, expected mixture counts, exact
Huber marginal law `(1 - π) P_in + π P_out`, and Assumptions 4.1 (`\label{ass:subgauss}`),
4.3 (`\label{ass:subgauss-out}`), and C.1 (`\label{assump:reference_ewm_accuracy}`) of
`arXiv:2510.06505v2`.

## Main declarations

- `Papers.«arxiv-2510.06505».inlierSet`, `Papers.«arxiv-2510.06505».outlierSet`,
  `Papers.«arxiv-2510.06505».inlierCount`, `Papers.«arxiv-2510.06505».outlierCount`,
  `Papers.«arxiv-2510.06505».wildGradient`: realized InD/OOD index subsets, sample counts, and
  latent-mixture wild gradient vectors.
- `Papers.«arxiv-2510.06505».IsHuberIndicatorFamily`,
  `Papers.«arxiv-2510.06505».IsHuberIndicatorFamily.integral_inlierCount`,
  `Papers.«arxiv-2510.06505».IsHuberIndicatorFamily.integral_outlierCount`,
  `Papers.«arxiv-2510.06505».IsHuberIndicatorFamily.map_wildGradient_eq_huberMixture`: i.i.d.
  `Bernoulli(π)` mixture indicators, expected counts `E[M_in] = (1 - π) m` and `E[M_out] = π m`,
  and exact marginal law identity with `huberMixture` (`\label{huber}`).
- `Papers.«arxiv-2510.06505».IsSubgaussianInlierFamily`: Assumption 4.1 (`\label{ass:subgauss}`).
- `Papers.«arxiv-2510.06505».IsSeparatedSubgaussianOutlierFamily`: Assumption 4.3
  (`\label{ass:subgauss-out}`).
- `Papers.«arxiv-2510.06505».referenceEWMAccurateEvent`: Assumption C.1
  (`\label{assump:reference_ewm_accuracy}`).

## Source correspondence

From `main.tex` (`arXiv:2510.06505v2`):

- Section 4 Setup & Table 1 (lines 405–415, 1173–1180): `inlierSet`, `outlierSet`, `inlierCount`,
  `outlierCount`, `wildGradient`, `IsHuberIndicatorFamily`,
  `IsHuberIndicatorFamily.integral_inlierCount`, `IsHuberIndicatorFamily.integral_outlierCount`,
  `IsHuberIndicatorFamily.map_wildGradient_eq_huberMixture`.
- Assumption 4.1 (`\label{ass:subgauss}`, lines 428–432): `IsSubgaussianInlierFamily`.
- Assumption 4.3 (`\label{ass:subgauss-out}`, lines 488–495):
  `IsSeparatedSubgaussianOutlierFamily`.
- Assumption C.1 (`\label{assump:reference_ewm_accuracy}`, lines 1241–1253):
  `referenceEWMAccurateEvent`.
-/

public section

namespace Papers.arxiv_2510_06505

open MeasureTheory ProbabilityTheory

section HuberMixtureRealization

variable {m d : ℕ} {Ω : Type*}

/-- Realized true InD subset `I(ω) = {i ∈ Fin m | isOutlier i ω = false}` in `S_wild`. -/
def inlierSet (isOutlier : Fin m → Ω → Bool) (ω : Ω) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ isOutlier i ω = false

/-- Unfolding lemma for `inlierSet`. -/
lemma inlierSet_def (isOutlier : Fin m → Ω → Bool) (ω : Ω) :
    inlierSet isOutlier ω = Finset.univ.filter fun i ↦ isOutlier i ω = false := by
  rfl

@[simp, grind =]
lemma mem_inlierSet {isOutlier : Fin m → Ω → Bool} {ω : Ω} {i : Fin m} :
    i ∈ inlierSet isOutlier ω ↔ isOutlier i ω = false := by
  simp [inlierSet_def]

/-- Realized true OOD subset `O(ω) = {i ∈ Fin m | isOutlier i ω = true}` in `S_wild`. -/
def outlierSet (isOutlier : Fin m → Ω → Bool) (ω : Ω) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ isOutlier i ω = true

/-- Unfolding lemma for `outlierSet`. -/
lemma outlierSet_def (isOutlier : Fin m → Ω → Bool) (ω : Ω) :
    outlierSet isOutlier ω = Finset.univ.filter fun i ↦ isOutlier i ω = true := by
  rfl

@[simp, grind =]
lemma mem_outlierSet {isOutlier : Fin m → Ω → Bool} {ω : Ω} {i : Fin m} :
    i ∈ outlierSet isOutlier ω ↔ isOutlier i ω = true := by
  simp [outlierSet_def]

/-- `outlierSet` is the exact set-theoretic complement of `inlierSet` inside `Fin m`. -/
theorem outlierSet_eq_compl_inlierSet (isOutlier : Fin m → Ω → Bool) (ω : Ω) :
    outlierSet isOutlier ω = (inlierSet isOutlier ω)ᶜ := by
  ext i
  simp only [mem_outlierSet, Finset.mem_compl, mem_inlierSet]
  cases isOutlier i ω <;> simp

/-- Realized InD sample count `M_in(ω) = |I(ω)|`. -/
def inlierCount (isOutlier : Fin m → Ω → Bool) (ω : Ω) : ℕ :=
  (inlierSet isOutlier ω).card

/-- Unfolding lemma for `inlierCount`. -/
lemma inlierCount_def (isOutlier : Fin m → Ω → Bool) (ω : Ω) :
    inlierCount isOutlier ω = (inlierSet isOutlier ω).card := by
  rfl

/-- Realized OOD sample count `M_out(ω) = |O(ω)|`. -/
def outlierCount (isOutlier : Fin m → Ω → Bool) (ω : Ω) : ℕ :=
  (outlierSet isOutlier ω).card

/-- Unfolding lemma for `outlierCount`. -/
lemma outlierCount_def (isOutlier : Fin m → Ω → Bool) (ω : Ω) :
    outlierCount isOutlier ω = (outlierSet isOutlier ω).card := by
  rfl

/-- Sample-size partition identity `M_in(ω) + M_out(ω) = m` (`main.tex`, line 410). -/
@[simp]
theorem inlierCount_add_outlierCount (isOutlier : Fin m → Ω → Bool) (ω : Ω) :
    inlierCount isOutlier ω + outlierCount isOutlier ω = m := by
  rw [inlierCount_def, outlierCount_def, outlierSet_eq_compl_inlierSet]
  simp [Fintype.card_fin]

/-- `inlierCount` never exceeds `m`. -/
theorem inlierCount_le (isOutlier : Fin m → Ω → Bool) (ω : Ω) :
    inlierCount isOutlier ω ≤ m := by
  have h := inlierCount_add_outlierCount isOutlier ω
  omega

/-- `outlierCount` never exceeds `m`. -/
theorem outlierCount_le (isOutlier : Fin m → Ω → Bool) (ω : Ω) :
    outlierCount isOutlier ω ≤ m := by
  have h := inlierCount_add_outlierCount isOutlier ω
  omega

/-- Observed wild gradient `G_i(ω)`, equal to `G_in i ω` when `i ∈ I(ω)` and `G_out i ω` when
`i ∈ O(ω)`. -/
def wildGradient (isOutlier : Fin m → Ω → Bool)
    (G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (i : Fin m) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  if isOutlier i ω then G_out i ω else G_in i ω

/-- Unfolding lemma for `wildGradient`. -/
lemma wildGradient_def (isOutlier : Fin m → Ω → Bool)
    (G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (i : Fin m) (ω : Ω) :
    wildGradient isOutlier G_in G_out i ω =
      if isOutlier i ω then G_out i ω else G_in i ω := by
  rfl

/-- Evaluation of `wildGradient` on a true InD sample (`i ∈ inlierSet isOutlier ω`). -/
theorem wildGradient_of_mem_inlierSet {isOutlier : Fin m → Ω → Bool}
    {G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω} {i : Fin m}
    (hi : i ∈ inlierSet isOutlier ω) :
    wildGradient isOutlier G_in G_out i ω = G_in i ω := by
  rw [mem_inlierSet] at hi
  simp [wildGradient_def, hi]

/-- Evaluation of `wildGradient` on a true OOD sample (`i ∈ outlierSet isOutlier ω`). -/
theorem wildGradient_of_mem_outlierSet {isOutlier : Fin m → Ω → Bool}
    {G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω} {i : Fin m}
    (hi : i ∈ outlierSet isOutlier ω) :
    wildGradient isOutlier G_in G_out i ω = G_out i ω := by
  rw [mem_outlierSet] at hi
  simp [wildGradient_def, hi]

/-- On `inlierSet isOutlier ω`, the EWM of `wildGradient` coincides with the EWM of `G_in`. -/
@[simp]
theorem coordinateSampleMedian_inlierSet_wildGradient (isOutlier : Fin m → Ω → Bool)
    (G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    coordinateSampleMedian (inlierSet isOutlier ω)
        (fun i ↦ wildGradient isOutlier G_in G_out i ω) =
      coordinateSampleMedian (inlierSet isOutlier ω) (fun i ↦ G_in i ω) :=
  coordinateSampleMedian_congr fun _ hi ↦ wildGradient_of_mem_inlierSet hi

/-- On `outlierSet isOutlier ω`, the EWM of `wildGradient` coincides with the EWM of `G_out`. -/
@[simp]
theorem coordinateSampleMedian_outlierSet_wildGradient (isOutlier : Fin m → Ω → Bool)
    (G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    coordinateSampleMedian (outlierSet isOutlier ω)
        (fun i ↦ wildGradient isOutlier G_in G_out i ω) =
      coordinateSampleMedian (outlierSet isOutlier ω) (fun i ↦ G_out i ω) :=
  coordinateSampleMedian_congr fun _ hi ↦ wildGradient_of_mem_outlierSet hi

/-- Independent `Bernoulli(π)` contamination indicators under the Huber mixture model
(`main.tex`, Section 4 Setup, lines 405–410). -/
structure IsHuberIndicatorFamily [MeasurableSpace Ω] (isOutlier : Fin m → Ω → Bool) (π : ℝ)
    (P : Measure Ω) : Prop where
  /-- Contamination ratio lies in `[0, 1]`. -/
  mem_Icc : π ∈ Set.Icc 0 1
  /-- Contamination indicators are mutually independent across wild samples. -/
  indep : iIndepFun isOutlier P
  /-- Each indicator is measurable. -/
  measurable_apply : ∀ i : Fin m, Measurable (isOutlier i)
  /-- Each wild sample is OOD with probability `π`. -/
  prob_true : ∀ i : Fin m, P.real {ω | isOutlier i ω = true} = π

/-- Under `IsHuberIndicatorFamily`, each wild sample is InD (`false`) with probability `1 - π`. -/
theorem IsHuberIndicatorFamily.prob_false [MeasurableSpace Ω] {isOutlier : Fin m → Ω → Bool}
    {π : ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hH : IsHuberIndicatorFamily isOutlier π P)
    (i : Fin m) :
    P.real {ω | isOutlier i ω = false} = 1 - π := by
  have hcompl : {ω | isOutlier i ω = false} = {ω | isOutlier i ω = true}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    cases isOutlier i ω <;> simp
  have hm : MeasurableSet {ω | isOutlier i ω = true} :=
    hH.measurable_apply i (measurableSet_singleton true)
  rw [hcompl, measureReal_compl hm, probReal_univ, hH.prob_true i]

private lemma integrable_sum_finset {ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
      have hs_int : ∀ i ∈ s, Integrable (f i) P :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      rw [integral_add ha_int (integrable_sum_finset s hs_int), ih hs_int]

/-- Expected OOD count `E[M_out] = π * m` under `IsHuberIndicatorFamily`
(`main.tex`, Table 1, line 1175). -/
theorem IsHuberIndicatorFamily.integral_outlierCount [MeasurableSpace Ω]
    {isOutlier : Fin m → Ω → Bool} {π : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hH : IsHuberIndicatorFamily isOutlier π P) :
    ∫ ω, (outlierCount isOutlier ω : ℝ) ∂P = π * (m : ℝ) := by
  have hsum : (fun ω ↦ (outlierCount isOutlier ω : ℝ)) =
      fun ω ↦ ∑ i : Fin m, ({ω' | isOutlier i ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
    ext ω
    rw [outlierCount_def, outlierSet_def, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hb : isOutlier i ω = true <;> simp [hb]
  have hm : ∀ i : Fin m, MeasurableSet {ω | isOutlier i ω = true} :=
    fun i ↦ hH.measurable_apply i (measurableSet_singleton true)
  rw [hsum, integral_sum_finset Finset.univ
    (fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hm i))]
  have hterm : ∀ i : Fin m,
      ∫ ω, {ω' | isOutlier i ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = π := by
    intro i
    rw [integral_indicator (hm i), setIntegral_const, smul_eq_mul, mul_one, hH.prob_true i]
  simp [hterm, mul_comm]

/-- Expected InD count `E[M_in] = (1 - π) * m` under `IsHuberIndicatorFamily`
(`main.tex`, line 410 and Table 1, line 1174). -/
theorem IsHuberIndicatorFamily.integral_inlierCount [MeasurableSpace Ω]
    {isOutlier : Fin m → Ω → Bool} {π : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hH : IsHuberIndicatorFamily isOutlier π P) :
    ∫ ω, (inlierCount isOutlier ω : ℝ) ∂P = (1 - π) * (m : ℝ) := by
  have heq : (fun ω ↦ (inlierCount isOutlier ω : ℝ)) =
      fun ω ↦ (m : ℝ) - (outlierCount isOutlier ω : ℝ) := by
    ext ω
    have h := inlierCount_add_outlierCount isOutlier ω
    have hr : (inlierCount isOutlier ω : ℝ) + (outlierCount isOutlier ω : ℝ) = (m : ℝ) := by
      exact_mod_cast h
    linarith
  have hm : ∀ i : Fin m, MeasurableSet {ω | isOutlier i ω = true} :=
    fun i ↦ hH.measurable_apply i (measurableSet_singleton true)
  have hint_out : Integrable (fun ω ↦ (outlierCount isOutlier ω : ℝ)) P := by
    have hsum : (fun ω ↦ (outlierCount isOutlier ω : ℝ)) =
        fun ω ↦ ∑ i : Fin m, ({ω' | isOutlier i ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
      ext ω
      rw [outlierCount_def, outlierSet_def, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hb : isOutlier i ω = true <;> simp [hb]
    rw [hsum]
    exact integrable_sum_finset Finset.univ
      fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hm i)
  rw [heq, integral_sub (integrable_const _) hint_out, integral_const, probReal_univ, one_smul,
    hH.integral_outlierCount]
  ring

/-- Marginal law of each observed wild gradient `wildGradient isOutlier G_in G_out i` equals the
Huber contamination mixture `huberMixture (P.map (G_in i)) (P.map (G_out i)) π`
(`\label{huber}`). -/
theorem IsHuberIndicatorFamily.map_wildGradient_eq_huberMixture [MeasurableSpace Ω]
    {isOutlier : Fin m → Ω → Bool} {π : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hH : IsHuberIndicatorFamily isOutlier π P)
    {G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)} (i : Fin m)
    (hMeasIn : Measurable (G_in i)) (hMeasOut : Measurable (G_out i))
    (hIndIn : IndepFun (isOutlier i) (G_in i) P)
    (hIndOut : IndepFun (isOutlier i) (G_out i) P) :
    P.map (wildGradient isOutlier G_in G_out i) =
      huberMixture (P.map (G_in i)) (P.map (G_out i)) π := by
  have hmTrue : MeasurableSet {ω | isOutlier i ω = true} :=
    hH.measurable_apply i (measurableSet_singleton true)
  have hmFalse : MeasurableSet {ω | isOutlier i ω = false} :=
    hH.measurable_apply i (measurableSet_singleton false)
  have hMeasWild : Measurable (wildGradient isOutlier G_in G_out i) :=
    Measurable.ite hmTrue hMeasOut hMeasIn
  ext s hs
  rw [Measure.map_apply hMeasWild hs, huberMixture_apply, Measure.map_apply hMeasIn hs,
    Measure.map_apply hMeasOut hs]
  have hpre : wildGradient isOutlier G_in G_out i ⁻¹' s =
      (isOutlier i ⁻¹' {false} ∩ G_in i ⁻¹' s) ∪ (isOutlier i ⁻¹' {true} ∩ G_out i ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, wildGradient_def, Set.mem_union, Set.mem_inter_iff,
      Set.mem_singleton_iff]
    cases hb : isOutlier i ω <;> simp
  have hdisj : Disjoint (isOutlier i ⁻¹' {false} ∩ G_in i ⁻¹' s)
      (isOutlier i ⁻¹' {true} ∩ G_out i ⁻¹' s) := by
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
    have h1b : isOutlier i ω = false := h1.1
    have h2b : isOutlier i ω = true := h2.1
    rw [h1b] at h2b
    exact Bool.false_ne_true h2b
  rw [hpre, measure_union hdisj (hmTrue.inter (hMeasOut hs)),
    hIndIn.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton false) hs,
    hIndOut.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton true) hs]
  have hpTrue : P (isOutlier i ⁻¹' {true}) = ENNReal.ofReal π := by
    rw [← hH.prob_true i, Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rfl
  have hpFalse : P (isOutlier i ⁻¹' {false}) = ENNReal.ofReal (1 - π) := by
    rw [← hH.prob_false i, Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rfl
  rw [hpFalse, hpTrue]

/-- **Assumption 4.1** (`\label{ass:subgauss}`, Sub-Gaussian InD gradients): the InD gradients
`{G_in i}` are i.i.d. across samples and each centered coordinate `(G_in i ω)_j - g_bar_j` has a
sub-Gaussian MGF with variance proxy `σ^2`. -/
structure IsSubgaussianInlierFamily [MeasurableSpace Ω]
    (G_in : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (g_bar : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (P : Measure Ω) : Prop where
  /-- Standard-deviation proxy `σ` is nonnegative. -/
  sigma_nonneg : 0 ≤ σ
  /-- Sample gradients are mutually independent across indices `i : Fin m`. -/
  indep : iIndepFun G_in P
  /-- Sample gradients are identically distributed across indices `i, i' : Fin m`. -/
  identDistrib : ∀ i i' : Fin m, IdentDistrib (G_in i) (G_in i') P P
  /-- Each centered coordinate `(G_in i ω)_j - g_bar_j` is `σ^2`-sub-Gaussian. -/
  subgaussian : ∀ (i : Fin m) (j : Fin d),
    HasSubgaussianMGF (fun ω ↦ (G_in i ω).ofLp j - g_bar.ofLp j) ⟨σ ^ 2, sq_nonneg σ⟩ P

/-- **Assumption 4.3** (`\label{ass:subgauss-out}`, Sub-Gaussian OOD gradients with separation):
the OOD gradients `{G_out i}` are i.i.d. across samples, each coordinate centered at `μ_out` has a
sub-Gaussian MGF with variance proxy `σ_out^2` (`σ_out > 0`), and `‖μ_out - g_bar‖_2 ≥ Δ * √d` for
`Δ > 0`. -/
structure IsSeparatedSubgaussianOutlierFamily [MeasurableSpace Ω]
    (G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (g_bar μ_out : EuclideanSpace ℝ (Fin d))
    (σ_out Δ : ℝ) (P : Measure Ω) : Prop where
  /-- Positive OOD sub-Gaussian scale `σ_out > 0`. -/
  sigma_pos : 0 < σ_out
  /-- Positive separation parameter `Δ > 0`. -/
  sep_pos : 0 < Δ
  /-- OOD sample gradients are mutually independent across indices `i : Fin m`. -/
  indep : iIndepFun G_out P
  /-- OOD sample gradients are identically distributed across indices `i, i' : Fin m`. -/
  identDistrib : ∀ i i' : Fin m, IdentDistrib (G_out i) (G_out i') P P
  /-- Each centered coordinate `(G_out i ω)_j - μ_out_j` is `σ_out^2`-sub-Gaussian. -/
  subgaussian : ∀ (i : Fin m) (j : Fin d),
    HasSubgaussianMGF (fun ω ↦ (G_out i ω).ofLp j - μ_out.ofLp j)
      ⟨σ_out ^ 2, sq_nonneg σ_out⟩ P
  /-- Mean gradient separation `‖μ_out - g_bar‖_2 ≥ Δ * √d`. -/
  separated : Δ * √(d : ℝ) ≤ ‖μ_out - g_bar‖

/-- Event of `ε`-reference EWM accuracy (`\label{assump:reference_ewm_accuracy}`, Assumption C.1):
whenever the realized true InD set `I(ω)` is nonempty, `‖EWM(G_{I(ω)}) - g_bar‖_2 < ε * √d`. -/
def referenceEWMAccurateEvent (isOutlier : Fin m → Ω → Bool)
    (G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (g_bar : EuclideanSpace ℝ (Fin d))
    (ε : ℝ) : Set Ω :=
  {ω | (inlierSet isOutlier ω).Nonempty →
    ewmDeviation (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar (inlierSet isOutlier ω) <
      ε * √(d : ℝ)}

/-- Unfolding lemma for `referenceEWMAccurateEvent`. -/
lemma referenceEWMAccurateEvent_def (isOutlier : Fin m → Ω → Bool)
    (G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (g_bar : EuclideanSpace ℝ (Fin d))
    (ε : ℝ) :
    referenceEWMAccurateEvent isOutlier G_in G_out g_bar ε =
      {ω | (inlierSet isOutlier ω).Nonempty →
        ewmDeviation (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar
          (inlierSet isOutlier ω) < ε * √(d : ℝ)} := by
  rfl

@[simp, grind =]
lemma mem_referenceEWMAccurateEvent {isOutlier : Fin m → Ω → Bool}
    {G_in G_out : Fin m → Ω → EuclideanSpace ℝ (Fin d)} {g_bar : EuclideanSpace ℝ (Fin d)}
    {ε : ℝ} {ω : Ω} :
    ω ∈ referenceEWMAccurateEvent isOutlier G_in G_out g_bar ε ↔
      ((inlierSet isOutlier ω).Nonempty →
        ewmDeviation (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar
          (inlierSet isOutlier ω) < ε * √(d : ℝ)) :=
  Iff.rfl

end HuberMixtureRealization

end Papers.arxiv_2510_06505

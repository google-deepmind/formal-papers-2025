module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen, Haoyu Song, Young-San Lin, "A
   few good choices", arXiv:2506.22133 (v2), https://arxiv.org/abs/2506.22133. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2506_22133.Defs

import PaperLib.MeasureTheory.Constructions.BergeMaximum
import PaperLib.Optimization.GameTheory.Kakutani
import Mathlib.Analysis.Convex.Function
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Existence of Lindahl Equilibria (LEO and $s$-SLEO)

This module proves the existence of Lindahl equilibria with ordinal preferences (LEO) and
$s$-scaled Lindahl equilibria ($s$-SLEO) for continuous income distributions supported on
$[0, 1]$, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2506.22133».measure_singleton_eq_zero_of_continuous_cdf`,
  `measureReal_Iio_eq_cdf`, `measureReal_Ico_eq_max_cdf`, `measureReal_Ici_eq_one_sub_cdf`,
  `cdf_zero_eq_zero`, `cdf_one_eq_one`, `integrable_id_of_ae_mem_Icc`:
  atomlessness, interval probabilities, boundary values, and integrability for income measures
  supported on $[0, 1]$ with continuous CDF.
- `Papers.«arxiv-2506.22133».strictlyPreferredFinset`,
  `randomDemandProb_eq_one_sub_cdf`, `randomDemandProb_eq_inf'_cdf`,
  `randomDemandProb_eq_cdf`, `continuous_randomDemandProb`, `sum_randomDemandProb_eq_one`,
  `randomDemandProb_eq_zero_of_price_eq_one`, `expected_spending_le_integral`:
  closed-form CDF representation, continuity in prices, probability normalization, vanishing at
  unit price, and the expected-spending budget bound for random voter demand.
- `Papers.«arxiv-2506.22133».producerFeasible_nonempty`, `isCompact_producerFeasible`,
  `convex_producerFeasible`, `scaledProducerFeasible_nonempty`,
  `isCompact_scaledProducerFeasible`, `convex_scaledProducerFeasible`,
  `upperHemicontinuous_producerOptimal`, `producerOptimal_nonempty`, `isCompact_producerOptimal`,
  `convex_producerOptimal`, `upperHemicontinuous_scaledProducerOptimal`,
  `scaledProducerOptimal_nonempty`, `isCompact_scaledProducerOptimal`,
  `convex_scaledProducerOptimal`:
  geometry of the producer feasible polytopes and Berge maximum theorem regularity of the
  revenue-maximizing correspondences.
- `Papers.«arxiv-2506.22133».exists_leo`, `Papers.«arxiv-2506.22133».exists_scaled_leo`:
  existence of LEO and $s$-SLEO via Kakutani's fixed-point theorem.

## Source correspondence

- `framework.tex:109-112` (`thm:existence`) and `appendix.tex:1-70` (`app:LEO`)
- `generalized.tex:117-120` (`thm:sSLEO`) and `appendix.tex:306-339` (`app:pf-thm:sSLEO`)
-/

@[expose] public section

namespace Papers.arxiv_2506_22133

open Filter MeasureTheory ProbabilityTheory Set Topology

/-! ### Continuous CDF and random demand measure -/

section DemandMeasure

variable {V A : Type*}

private lemma leftLim_cdf_eq {μ : Measure ℝ}
    (hμ_cont : Continuous (ProbabilityTheory.cdf μ)) (c : ℝ) :
    Function.leftLim (ProbabilityTheory.cdf μ) c = ProbabilityTheory.cdf μ c :=
  (hμ_cont.continuousAt.continuousWithinAt).leftLim_eq

/-- A real probability measure with a continuous CDF has no atoms. -/
theorem measure_singleton_eq_zero_of_continuous_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_cont : Continuous (ProbabilityTheory.cdf μ)) (c : ℝ) :
    μ {c} = 0 := by
  rw [← ProbabilityTheory.measure_cdf μ, StieltjesFunction.measure_singleton,
    leftLim_cdf_eq hμ_cont c, sub_self, ENNReal.ofReal_zero]

/-- For a probability measure with continuous CDF, $\mu((-\infty, c)) = F_\mu(c)$. -/
theorem measureReal_Iio_eq_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_cont : Continuous (ProbabilityTheory.cdf μ)) (c : ℝ) :
    μ.real (Set.Iio c) = ProbabilityTheory.cdf μ c := by
  rw [measureReal_def]
  conv_lhs => rw [← ProbabilityTheory.measure_cdf μ]
  rw [StieltjesFunction.measure_Iio _ (ProbabilityTheory.tendsto_cdf_atBot μ),
    leftLim_cdf_eq hμ_cont c, sub_zero,
    ENNReal.toReal_ofReal (ProbabilityTheory.cdf_nonneg μ c)]

/-- For a probability measure with continuous CDF,
$\mu([a, b)) = \max(0, F_\mu(b) - F_\mu(a))$. -/
theorem measureReal_Ico_eq_max_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_cont : Continuous (ProbabilityTheory.cdf μ)) (a b : ℝ) :
    μ.real (Set.Ico a b) =
      max 0 (ProbabilityTheory.cdf μ b - ProbabilityTheory.cdf μ a) := by
  rw [measureReal_def]
  conv_lhs => rw [← ProbabilityTheory.measure_cdf μ]
  rw [StieltjesFunction.measure_Ico, leftLim_cdf_eq hμ_cont b, leftLim_cdf_eq hμ_cont a,
    ENNReal.toReal_ofReal', max_comm]

/-- For a probability measure with continuous CDF, $\mu([c, \infty)) = 1 - F_\mu(c)$. -/
theorem measureReal_Ici_eq_one_sub_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_cont : Continuous (ProbabilityTheory.cdf μ)) (c : ℝ) :
    μ.real (Set.Ici c) = 1 - ProbabilityTheory.cdf μ c := by
  rw [measureReal_def]
  conv_lhs => rw [← ProbabilityTheory.measure_cdf μ]
  rw [StieltjesFunction.measure_Ici _ (ProbabilityTheory.tendsto_cdf_atTop μ),
    leftLim_cdf_eq hμ_cont c,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (ProbabilityTheory.cdf_le_one μ c))]

/-- A probability measure supported on $[0, 1]$ with continuous CDF satisfies $F_\mu(0) = 0$. -/
theorem cdf_zero_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_supp : ∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1)
    (hμ_cont : Continuous (ProbabilityTheory.cdf μ)) :
    ProbabilityTheory.cdf μ 0 = 0 := by
  have hzero : μ (Set.Iio (0 : ℝ)) = 0 := by
    refine measure_mono_null (fun b hb ↦ ?_) (ae_iff.mp hμ_supp)
    intro hmem
    exact not_le_of_gt hb hmem.1
  rw [← measureReal_Iio_eq_cdf hμ_cont 0, measureReal_def, hzero, ENNReal.toReal_zero]

/-- A probability measure supported on $[0, 1]$ satisfies $F_\mu(1) = 1$. -/
theorem cdf_one_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_supp : ∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.cdf μ 1 = 1 := by
  have hcompl : μ (Set.Iic (1 : ℝ))ᶜ = 0 := by
    refine measure_mono_null (fun b hb ↦ ?_) (ae_iff.mp hμ_supp)
    intro hmem
    exact hb hmem.2
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
    prob_compl_eq_zero_iff measurableSet_Iic |>.mp hcompl, ENNReal.toReal_one]

/-- The identity function on $\mathbb{R}$ is integrable with respect to any probability measure
supported on $[0, 1]$. -/
theorem integrable_id_of_ae_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_supp : ∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (id : ℝ → ℝ) μ := by
  refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [hμ_supp] with b hb
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

/-- The income region where alternative `x` is affordable and every strictly preferred alternative
is unaffordable. -/
private def demandRegion (pref : V → LinearOrder A) (v : V) (pv : WithBot A → ℝ)
    (x : WithBot A) : Set ℝ :=
  {b : ℝ | pv x ≤ b ∧ ∀ y : WithBot A, prefersExt pref v y x → b < pv y}

private lemma measurableSet_demandRegion [Finite A] (pref : V → LinearOrder A) (v : V)
    (pv : WithBot A → ℝ) (x : WithBot A) :
    MeasurableSet (demandRegion pref v pv x) := by
  have heq : demandRegion pref v pv x =
      Set.Ici (pv x) ∩ ⋂ (y : WithBot A), ⋂ (_ : prefersExt pref v y x), Set.Iio (pv y) := by
    ext b
    simp [demandRegion]
  rw [heq]
  exact measurableSet_Ici.inter
    (MeasurableSet.iInter fun y ↦ MeasurableSet.iInter fun _ ↦ measurableSet_Iio)

private lemma voterDemand_set_ae_eq_demandRegion [Fintype A] (pref : V → LinearOrder A)
    {μ : Measure ℝ} (hμ_supp : ∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1)
    {v : V} {pv : WithBot A → ℝ} (hbot : pv ⊥ = 0) (x : WithBot A) :
    {b : ℝ | voterDemand pref v pv b = x} =ᵐ[μ] demandRegion pref v pv x := by
  filter_upwards [hμ_supp] with b hb
  have hle : pv ⊥ ≤ b := hbot.symm ▸ hb.1
  exact voterDemand_eq_iff hle

private lemma randomDemandProb_eq_measureReal_demandRegion [Fintype A]
    (pref : V → LinearOrder A) {μ : Measure ℝ}
    (hμ_supp : ∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1)
    {v : V} {pv : WithBot A → ℝ} (hbot : pv ⊥ = 0) (x : WithBot A) :
    randomDemandProb pref μ v pv x = μ.real (demandRegion pref v pv x) := by
  rw [randomDemandProb_def]
  exact measureReal_congr (voterDemand_set_ae_eq_demandRegion pref hμ_supp hbot x)

/-- The finite set of alternatives in $A \cup \{\emptyset\}$ strictly preferred to `x` by voter
`v`. -/
def strictlyPreferredFinset [Fintype A] (pref : V → LinearOrder A) (v : V)
    (x : WithBot A) : Finset (WithBot A) :=
  let _ : LinearOrder (WithBot A) := extPref pref v
  Finset.univ.filter fun y : WithBot A ↦ x < y

lemma strictlyPreferredFinset_def [Fintype A] (pref : V → LinearOrder A) (v : V)
    (x : WithBot A) :
    strictlyPreferredFinset pref v x =
      (let _ : LinearOrder (WithBot A) := extPref pref v;
        Finset.univ.filter fun y : WithBot A ↦ x < y) :=
  rfl

@[simp, grind =]
lemma mem_strictlyPreferredFinset_iff [Fintype A] {pref : V → LinearOrder A} {v : V}
    {x y : WithBot A} :
    y ∈ strictlyPreferredFinset pref v x ↔ prefersExt pref v y x := by
  let _ : LinearOrder (WithBot A) := extPref pref v
  simp [strictlyPreferredFinset_def, prefersExt_def]

/-- Closed form of `randomDemandProb` for voter `v`'s top-ranked alternative:
$\Pr[\mathcal{D}_v(\mathbf{p}_v, \mathcal{I}) = x] = 1 - F_\mu(p_{v,x})$. -/
theorem randomDemandProb_eq_one_sub_cdf [Fintype A] (pref : V → LinearOrder A) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ_supp : ∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1)
    (hμ_cont : Continuous (ProbabilityTheory.cdf μ))
    {v : V} {pv : WithBot A → ℝ} (hbot : pv ⊥ = 0) {x : WithBot A}
    (htop : ∀ y : WithBot A, ¬ prefersExt pref v y x) :
    randomDemandProb pref μ v pv x = 1 - ProbabilityTheory.cdf μ (pv x) := by
  rw [randomDemandProb_eq_measureReal_demandRegion pref hμ_supp hbot x]
  have heq : demandRegion pref v pv x = Set.Ici (pv x) := by
    ext b
    simp only [demandRegion, Set.mem_ofPred_eq, Set.mem_Ici, and_iff_left_iff_imp]
    intro _ y hy
    exact (htop y hy).elim
  rw [heq, measureReal_Ici_eq_one_sub_cdf hμ_cont]

/-- Closed form of `randomDemandProb` for any non-top-ranked alternative:
$\Pr[\mathcal{D}_v(\mathbf{p}_v, \mathcal{I}) = x] =
\min_{y \succ_v x} \max(0, F_\mu(p_{v,y}) - F_\mu(p_{v,x}))$. -/
theorem randomDemandProb_eq_inf'_cdf [Fintype A] (pref : V → LinearOrder A) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ_supp : ∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1)
    (hμ_cont : Continuous (ProbabilityTheory.cdf μ))
    {v : V} {pv : WithBot A → ℝ} (hbot : pv ⊥ = 0) {x : WithBot A}
    {S : Finset (WithBot A)} (hS : ∀ y, y ∈ S ↔ prefersExt pref v y x) (hne : S.Nonempty) :
    randomDemandProb pref μ v pv x =
      S.inf' hne
        (fun y ↦ max 0 (ProbabilityTheory.cdf μ (pv y) - ProbabilityTheory.cdf μ (pv x))) := by
  rw [randomDemandProb_eq_measureReal_demandRegion pref hμ_supp hbot x]
  have heq : demandRegion pref v pv x = Set.Ico (pv x) (S.inf' hne pv) := by
    ext b
    simp only [demandRegion, Set.mem_ofPred_eq, Set.mem_Ico, Finset.lt_inf'_iff, hS]
  rw [heq, measureReal_Ico_eq_max_cdf hμ_cont]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' hne _ fun y hy ↦ max_le_max_left 0 ?_
    exact sub_le_sub_right (ProbabilityTheory.monotone_cdf μ (Finset.inf'_le pv hy)) _
  · obtain ⟨y₀, hy₀, hmin⟩ := Finset.exists_mem_eq_inf' hne pv
    rw [hmin]
    exact Finset.inf'_le
      (fun y ↦ max 0 (ProbabilityTheory.cdf μ (pv y) - ProbabilityTheory.cdf μ (pv x))) hy₀

/-- Unified closed-form CDF formula for `randomDemandProb`. -/
theorem randomDemandProb_eq_cdf [Fintype A] (pref : V → LinearOrder A) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ_supp : ∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1)
    (hμ_cont : Continuous (ProbabilityTheory.cdf μ))
    {v : V} {pv : WithBot A → ℝ} (hbot : pv ⊥ = 0) (x : WithBot A) :
    randomDemandProb pref μ v pv x =
      if hne : (strictlyPreferredFinset pref v x).Nonempty then
        (strictlyPreferredFinset pref v x).inf' hne
          (fun y ↦ max 0 (ProbabilityTheory.cdf μ (pv y) - ProbabilityTheory.cdf μ (pv x)))
      else
        1 - ProbabilityTheory.cdf μ (pv x) := by
  split_ifs with hne
  · exact randomDemandProb_eq_inf'_cdf pref hμ_supp hμ_cont hbot
      (fun _ ↦ mem_strictlyPreferredFinset_iff) hne
  · refine randomDemandProb_eq_one_sub_cdf pref hμ_supp hμ_cont hbot fun y hy ↦ hne ?_
    exact ⟨y, mem_strictlyPreferredFinset_iff.mpr hy⟩

private lemma continuous_finset_inf' {ι X : Type*} [TopologicalSpace X]
    {S : Finset ι} (hne : S.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x ↦ S.inf' hne (fun i ↦ f i x)) := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    have heq : (fun x ↦ (s.cons i hi).inf' (Finset.cons_nonempty hi) (fun j ↦ f j x)) =
        fun x ↦ min (f i x) (s.inf' hs (fun j ↦ f j x)) := by
      ext x
      exact Finset.inf'_cons (f := fun j ↦ f j x) hs
    rw [heq]
    exact (hf i (Finset.mem_cons_self i s)).min
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

/-- Under an income distribution supported on $[0, 1]$ with continuous CDF, each voter's random
demand probability varies continuously in her personalized price vector on
$\{p_v \mid p_{v,\emptyset} = 0\}$. -/
theorem continuous_randomDemandProb [Fintype A] (pref : V → LinearOrder A) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ_supp : ∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1)
    (hμ_cont : Continuous (ProbabilityTheory.cdf μ)) (v : V) (x : WithBot A) :
    ContinuousOn (fun pv : WithBot A → ℝ ↦ randomDemandProb pref μ v pv x)
      {pv | pv ⊥ = 0} := by
  by_cases hne : (strictlyPreferredFinset pref v x).Nonempty
  · have hcont : Continuous (fun pv : WithBot A → ℝ ↦
        (strictlyPreferredFinset pref v x).inf' hne
          (fun y ↦ max 0 (ProbabilityTheory.cdf μ (pv y) - ProbabilityTheory.cdf μ (pv x)))) := by
      refine continuous_finset_inf' hne fun y _ ↦ continuous_const.max ?_
      exact (hμ_cont.comp (continuous_apply y)).sub (hμ_cont.comp (continuous_apply x))
    refine hcont.continuousOn.congr fun pv hpv ↦ ?_
    exact randomDemandProb_eq_inf'_cdf pref hμ_supp hμ_cont hpv
      (fun _ ↦ mem_strictlyPreferredFinset_iff) hne
  · have hcont : Continuous (fun pv : WithBot A → ℝ ↦ 1 - ProbabilityTheory.cdf μ (pv x)) :=
      continuous_const.sub (hμ_cont.comp (continuous_apply x))
    refine hcont.continuousOn.congr fun pv hpv ↦ ?_
    refine randomDemandProb_eq_one_sub_cdf pref hμ_supp hμ_cont hpv fun y hy ↦ hne ?_
    exact ⟨y, mem_strictlyPreferredFinset_iff.mpr hy⟩

/-- Random demand probabilities over $A \cup \{\emptyset\}$ sum to $1$ whenever
$p_{v,\emptyset} = 0$ and income is supported on $[0, 1]$. -/
theorem sum_randomDemandProb_eq_one [Fintype A] (pref : V → LinearOrder A) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ_supp : ∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1)
    {v : V} {pv : WithBot A → ℝ} (hbot : pv ⊥ = 0) :
    ∑ x : WithBot A, randomDemandProb pref μ v pv x = 1 := by
  have hmeas : ∀ x : WithBot A, MeasurableSet (demandRegion pref v pv x ∩ Set.Ici 0) :=
    fun x ↦ (measurableSet_demandRegion pref v pv x).inter measurableSet_Ici
  have hprob : ∀ x : WithBot A,
      randomDemandProb pref μ v pv x = μ.real (demandRegion pref v pv x ∩ Set.Ici 0) := by
    intro x
    rw [randomDemandProb_def]
    refine measureReal_congr ?_
    filter_upwards [hμ_supp] with b hb
    have hle : pv ⊥ ≤ b := hbot.symm ▸ hb.1
    exact ⟨fun h ↦ ⟨(voterDemand_eq_iff hle).mp h, hb.1⟩,
      fun h ↦ (voterDemand_eq_iff hle).mpr h.1⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (WithBot A)))
      (fun x ↦ demandRegion pref v pv x ∩ Set.Ici 0) := by
    intro x _ y _ hxy
    refine Set.disjoint_left.mpr fun b hbx hby ↦ hxy ?_
    have hle : pv ⊥ ≤ b := hbot.symm ▸ hbx.2
    rw [← (voterDemand_eq_iff hle).mpr hbx.1, (voterDemand_eq_iff hle).mpr hby.1]
  have hunion : (⋃ x ∈ (Finset.univ : Finset (WithBot A)),
      demandRegion pref v pv x ∩ Set.Ici 0) = Set.Ici 0 := by
    ext b
    simp only [Set.mem_iUnion₂, Finset.mem_univ, exists_true_left, Set.mem_inter_iff, Set.mem_Ici]
    constructor
    · rintro ⟨_, _, hb⟩
      exact hb
    · intro hb
      have hle : pv ⊥ ≤ b := hbot.symm ▸ hb
      exact ⟨voterDemand pref v pv b, (voterDemand_eq_iff hle).mp rfl, hb⟩
  have hIci : μ.real (Set.Ici (0 : ℝ)) = 1 := by
    have hcompl : μ (Set.Ici (0 : ℝ))ᶜ = 0 := by
      refine measure_mono_null (fun b hb ↦ ?_) (ae_iff.mp hμ_supp)
      intro hmem
      exact hb hmem.1
    rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Ici).mp hcompl, ENNReal.toReal_one]
  calc
    ∑ x : WithBot A, randomDemandProb pref μ v pv x
        = ∑ x : WithBot A, μ.real (demandRegion pref v pv x ∩ Set.Ici 0) :=
          Finset.sum_congr rfl fun x _ ↦ hprob x
    _ = μ.real (⋃ x ∈ (Finset.univ : Finset (WithBot A)),
          demandRegion pref v pv x ∩ Set.Ici 0) :=
          (measureReal_biUnion_finset hdisj fun x _ ↦ hmeas x).symm
    _ = μ.real (Set.Ici (0 : ℝ)) := by rw [hunion]
    _ = 1 := hIci

/-- If an alternative has price $1$ under an income distribution supported on $[0, 1]$ with
continuous CDF, then it is demanded with probability $0$. -/
theorem randomDemandProb_eq_zero_of_price_eq_one [Fintype A] (pref : V → LinearOrder A)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ_supp : ∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1)
    (hμ_cont : Continuous (ProbabilityTheory.cdf μ))
    {v : V} {pv : WithBot A → ℝ} (hbot : pv ⊥ = 0) {x : WithBot A} (hx : pv x = 1) :
    randomDemandProb pref μ v pv x = 0 := by
  refine le_antisymm ?_ (randomDemandProb_nonneg pref μ v pv x)
  rw [randomDemandProb_eq_measureReal_demandRegion pref hμ_supp hbot x]
  have hsub : demandRegion pref v pv x ⊆ Set.Ici (1 : ℝ) := fun b hb ↦ hx ▸ hb.1
  calc
    μ.real (demandRegion pref v pv x) ≤ μ.real (Set.Ici (1 : ℝ)) := measureReal_mono hsub
    _ = 1 - ProbabilityTheory.cdf μ 1 := measureReal_Ici_eq_one_sub_cdf hμ_cont 1
    _ = 0 := by rw [cdf_one_eq_one hμ_supp, sub_self]

/-- Expected voter spending never exceeds expected income:
$\sum_{a \in A} p_{v,a} \Pr[\mathcal{D}_v(\mathbf{p}_v, \mathcal{I}) = a] \le
\mathbb{E}[\mathcal{I}]$. -/
theorem expected_spending_le_integral [Fintype A] (pref : V → LinearOrder A) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ_supp : ∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1)
    {v : V} {pv : WithBot A → ℝ} (hbot : pv ⊥ = 0) :
    ∑ a : A, pv (a : WithBot A) * randomDemandProb pref μ v pv (a : WithBot A) ≤
      ∫ b, b ∂μ := by
  classical
  let S : WithBot A → Set ℝ := fun x ↦ demandRegion pref v pv x ∩ Set.Ici 0
  have hS_meas : ∀ x : WithBot A, MeasurableSet (S x) :=
    fun x ↦ (measurableSet_demandRegion pref v pv x).inter measurableSet_Ici
  have hprob : ∀ x : WithBot A, randomDemandProb pref μ v pv x = μ.real (S x) := by
    intro x
    rw [randomDemandProb_def]
    refine measureReal_congr ?_
    filter_upwards [hμ_supp] with b hb
    have hle : pv ⊥ ≤ b := hbot.symm ▸ hb.1
    exact ⟨fun h ↦ ⟨(voterDemand_eq_iff hle).mp h, hb.1⟩,
      fun h ↦ (voterDemand_eq_iff hle).mpr h.1⟩
  have hint_ind : ∀ x : WithBot A, Integrable ((S x).indicator (fun _ : ℝ ↦ pv x)) μ :=
    fun x ↦ (integrable_const (pv x)).indicator (hS_meas x)
  have hsum_eq : ∑ a : A, pv (a : WithBot A) * randomDemandProb pref μ v pv (a : WithBot A) =
      ∑ x : WithBot A, pv x * randomDemandProb pref μ v pv x := by
    have huniv : (Finset.univ : Finset (WithBot A)) =
        insert ⊥ (Finset.univ.image ((↑) : A → WithBot A)) := by
      ext x
      cases x with
      | bot => simp
      | coe a => simp
    rw [huniv, Finset.sum_insert (by simp), hbot, zero_mul, zero_add,
      Finset.sum_image (fun a₁ _ a₂ _ h ↦ WithBot.coe_injective h)]
  have hterm : ∀ x : WithBot A,
      pv x * randomDemandProb pref μ v pv x = ∫ b, (S x).indicator (fun _ : ℝ ↦ pv x) b ∂μ := by
    intro x
    rw [integral_indicator_const (pv x) (hS_meas x), smul_eq_mul, mul_comm, hprob x]
  rw [hsum_eq]
  calc
    ∑ x : WithBot A, pv x * randomDemandProb pref μ v pv x
        = ∑ x : WithBot A, ∫ b, (S x).indicator (fun _ : ℝ ↦ pv x) b ∂μ :=
          Finset.sum_congr rfl fun x _ ↦ hterm x
    _ = ∫ b, (∑ x : WithBot A, (S x).indicator (fun _ : ℝ ↦ pv x) b) ∂μ :=
          (integral_finsetSum Finset.univ fun x _ ↦ hint_ind x).symm
    _ ≤ ∫ b, b ∂μ := by
          refine integral_mono_ae (integrable_finsetSum _ fun x _ ↦ hint_ind x)
            (integrable_id_of_ae_mem_Icc hμ_supp) ?_
          filter_upwards [hμ_supp] with b hb
          have hle : pv ⊥ ≤ b := hbot.symm ▸ hb.1
          have hsum_b : (∑ x : WithBot A, (S x).indicator (fun _ : ℝ ↦ pv x) b) =
              pv (voterDemand pref v pv b) := by
            rw [Finset.sum_eq_single (voterDemand pref v pv b)]
            · have hmem : b ∈ S (voterDemand pref v pv b) :=
                ⟨(voterDemand_eq_iff hle).mp rfl, hb.1⟩
              exact Set.indicator_of_mem hmem _
            · intro x _ hne
              refine Set.indicator_of_notMem (fun hmem ↦ hne ?_) _
              exact ((voterDemand_eq_iff hle).mpr hmem.1).symm
            · intro hnot
              exact (hnot (Finset.mem_univ _)).elim
          rw [hsum_b]
          exact voterDemand_affordable hle

end DemandMeasure

/-! ### Producer feasible polytopes and Berge maximum regularity -/

section ProducerBerge

variable {V A : Type*}

/-- The LEO producer feasible simplex $\Gamma(B)$ is nonempty for $B \ge 0$ and nonempty $A$. -/
theorem producerFeasible_nonempty [Fintype A] [Nonempty A] {B : ℝ} (hB : 0 ≤ B) :
    (producerFeasible (A := A) B).Nonempty := by
  have hcard : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun _ ↦ B / (Fintype.card A : ℝ), ?_⟩
  rw [mem_producerFeasible_iff]
  refine ⟨fun _ ↦ div_nonneg hB hcard.le, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne']

/-- The LEO producer feasible simplex $\Gamma(B)$ is compact. -/
theorem isCompact_producerFeasible [Fintype A] (B : ℝ) :
    IsCompact (producerFeasible (A := A) B) := by
  have hsub : producerFeasible (A := A) B ⊆ Set.pi Set.univ fun _ : A ↦ Set.Icc (0 : ℝ) B := by
    intro z hz a _
    rw [mem_producerFeasible_iff] at hz
    refine ⟨hz.1 a, ?_⟩
    calc
      z a ≤ ∑ a' : A, z a' := Finset.single_le_sum (fun a' _ ↦ hz.1 a') (Finset.mem_univ a)
      _ = B := hz.2
  have hclosed : IsClosed (producerFeasible (A := A) B) := by
    have heq : producerFeasible (A := A) B =
        (⋂ a : A, (fun z : A → ℝ ↦ z a) ⁻¹' Set.Ici 0) ∩
          (fun z : A → ℝ ↦ ∑ a : A, z a) ⁻¹' {B} := by
      ext z
      simp [mem_producerFeasible_iff]
    rw [heq]
    exact (isClosed_iInter fun a ↦ isClosed_Ici.preimage (continuous_apply a)).inter
      (isClosed_singleton.preimage
        (continuous_finsetSum Finset.univ fun a _ ↦ continuous_apply a))
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- The LEO producer feasible simplex $\Gamma(B)$ is convex. -/
theorem convex_producerFeasible [Fintype A] (B : ℝ) :
    Convex ℝ (producerFeasible (A := A) B) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_producerFeasible_iff] at hz₁ hz₂ ⊢
  refine ⟨fun c ↦ add_nonneg (mul_nonneg ha (hz₁.1 c)) (mul_nonneg hb (hz₂.1 c)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hz₁.2, hz₂.2, ← add_mul, hab, one_mul]

/-- The $s$-SLEO producer feasible polytope $\Gamma^S(B)$ is nonempty for $0 \le B \le |A|$. -/
theorem scaledProducerFeasible_nonempty [Fintype A] {B : ℝ} (hB0 : 0 ≤ B)
    (hBA : B ≤ Fintype.card A) :
    (scaledProducerFeasible (A := A) B).Nonempty := by
  by_cases hA : Nonempty A
  · have hcard : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨fun _ ↦ B / (Fintype.card A : ℝ), ?_⟩
    rw [mem_scaledProducerFeasible_iff]
    refine ⟨fun _ ↦ ⟨div_nonneg hB0 hcard.le, (div_le_one hcard).mpr hBA⟩, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne']
  · have hcard0 : Fintype.card A = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hA)
    have hB_eq : B = 0 := le_antisymm (by simpa [hcard0] using hBA) hB0
    refine ⟨fun _ ↦ 0, ?_⟩
    rw [mem_scaledProducerFeasible_iff, hB_eq]
    exact ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp⟩

/-- The $s$-SLEO producer feasible polytope $\Gamma^S(B)$ is compact. -/
theorem isCompact_scaledProducerFeasible [Fintype A] (B : ℝ) :
    IsCompact (scaledProducerFeasible (A := A) B) := by
  have hsub : scaledProducerFeasible (A := A) B ⊆
      Set.pi Set.univ fun _ : A ↦ Set.Icc (0 : ℝ) 1 := by
    intro z hz a _
    rw [mem_scaledProducerFeasible_iff] at hz
    exact hz.1 a
  have hclosed : IsClosed (scaledProducerFeasible (A := A) B) := by
    have heq : scaledProducerFeasible (A := A) B =
        (⋂ a : A, (fun z : A → ℝ ↦ z a) ⁻¹' Set.Icc 0 1) ∩
          (fun z : A → ℝ ↦ ∑ a : A, z a) ⁻¹' {B} := by
      ext z
      simp [mem_scaledProducerFeasible_iff]
    rw [heq]
    exact (isClosed_iInter fun a ↦ isClosed_Icc.preimage (continuous_apply a)).inter
      (isClosed_singleton.preimage
        (continuous_finsetSum Finset.univ fun a _ ↦ continuous_apply a))
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- The $s$-SLEO producer feasible polytope $\Gamma^S(B)$ is convex. -/
theorem convex_scaledProducerFeasible [Fintype A] (B : ℝ) :
    Convex ℝ (scaledProducerFeasible (A := A) B) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_scaledProducerFeasible_iff] at hz₁ hz₂ ⊢
  refine ⟨fun c ↦ ⟨add_nonneg (mul_nonneg ha (hz₁.1 c).1) (mul_nonneg hb (hz₂.1 c).1), ?_⟩, ?_⟩
  · calc
      a * z₁ c + b * z₂ c ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hz₁.1 c).2 ha)
          (mul_le_mul_of_nonneg_left (hz₂.1 c).2 hb)
      _ = 1 := by linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hz₁.2, hz₂.2, ← add_mul, hab, one_mul]

/-- Producer revenue $\sum_{a \in A} (\sum_{v \in V} p_{v,a}) z_a$ is jointly continuous in prices
and allocations. -/
theorem continuous_producerRevenue [Fintype V] [Fintype A] :
    Continuous (Function.uncurry (producerRevenue (V := V) (A := A))) := by
  have heq : Function.uncurry (producerRevenue (V := V) (A := A)) =
      fun q : (V → WithBot A → ℝ) × (A → ℝ) ↦
        ∑ a : A, (∑ v : V, q.1 v (a : WithBot A)) * q.2 a := by
    ext ⟨p, z⟩
    exact producerRevenue_def p z
  rw [heq]
  refine continuous_finsetSum Finset.univ fun a _ ↦ Continuous.mul ?_ ?_
  · refine continuous_finsetSum Finset.univ fun v _ ↦ ?_
    exact (continuous_apply (a : WithBot A)).comp ((continuous_apply v).comp continuous_fst)
  · exact (continuous_apply a).comp continuous_snd

private lemma concaveOn_producerRevenue [Fintype V] [Fintype A] {Γ : Set (A → ℝ)}
    (hΓ_conv : Convex ℝ Γ) (p : V → WithBot A → ℝ) :
    ConcaveOn ℝ Γ (producerRevenue p) := by
  refine ⟨hΓ_conv, fun z₁ _ z₂ _ a b _ _ _ ↦ ?_⟩
  have hlin : producerRevenue p (a • z₁ + b • z₂) =
      a * producerRevenue p z₁ + b * producerRevenue p z₂ := by
    simp only [producerRevenue_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun c _ ↦ by ring
  rw [smul_eq_mul, smul_eq_mul, hlin]

private lemma isContinuousCorrespondence_const_feasible {X : Type*} [TopologicalSpace X]
    {Γ : Set (A → ℝ)} (hΓ_ne : Γ.Nonempty) (hΓ_comp : IsCompact Γ) :
    MeasureTheory.IsContinuousCorrespondence (fun _ : X ↦ Γ) :=
  MeasureTheory.isContinuousCorrespondence_iff.mpr
    ⟨fun _ ↦ hΓ_ne, fun _ ↦ hΓ_comp, UpperHemicontinuous.const, LowerHemicontinuous.const⟩

private lemma producerOptimal_eq_argmaxCorrespondence [Fintype V] [Fintype A] (B : ℝ) :
    producerOptimal (V := V) (A := A) B =
      MeasureTheory.argmaxCorrespondence (fun _ ↦ producerFeasible B) producerRevenue := by
  funext p
  ext y
  simp [mem_producerOptimal_iff, MeasureTheory.mem_argmaxCorrespondence_iff, IsMaxOn,
    IsMaxFilter, Filter.eventually_principal]

private lemma producerOptimal_eq_argmaxOn [Fintype V] [Fintype A] (B : ℝ) :
    producerOptimal (V := V) (A := A) B =
      GameTheory.argmaxOn (producerFeasible B) producerRevenue := by
  funext p
  ext y
  simp [mem_producerOptimal_iff, GameTheory.mem_argmaxOn_iff]

private lemma scaledProducerOptimal_eq_argmaxCorrespondence [Fintype V] [Fintype A] (B : ℝ) :
    scaledProducerOptimal (V := V) (A := A) B =
      MeasureTheory.argmaxCorrespondence (fun _ ↦ scaledProducerFeasible B) producerRevenue := by
  funext p
  ext y
  simp [mem_scaledProducerOptimal_iff, MeasureTheory.mem_argmaxCorrespondence_iff, IsMaxOn,
    IsMaxFilter, Filter.eventually_principal]

private lemma scaledProducerOptimal_eq_argmaxOn [Fintype V] [Fintype A] (B : ℝ) :
    scaledProducerOptimal (V := V) (A := A) B =
      GameTheory.argmaxOn (scaledProducerFeasible B) producerRevenue := by
  funext p
  ext y
  simp [mem_scaledProducerOptimal_iff, GameTheory.mem_argmaxOn_iff]

/-- By Berge's maximum theorem, the LEO producer optimal-response correspondence
$\mathcal{P}(B, \mathbf{p})$ is upper hemicontinuous in prices $\mathbf{p}$. -/
theorem upperHemicontinuous_producerOptimal [Fintype V] [Fintype A] [Nonempty A]
    {B : ℝ} (hB : 0 ≤ B) :
    UpperHemicontinuous (producerOptimal (V := V) (A := A) B) := by
  rw [producerOptimal_eq_argmaxCorrespondence]
  exact MeasureTheory.upperHemicontinuous_argmaxCorrespondence
    (isContinuousCorrespondence_const_feasible (producerFeasible_nonempty hB)
      (isCompact_producerFeasible B))
    continuous_producerRevenue

/-- The LEO producer optimal set $\mathcal{P}(B, \mathbf{p})$ is nonempty for $B \ge 0$ and
nonempty $A$. -/
theorem producerOptimal_nonempty [Fintype V] [Fintype A] [Nonempty A]
    {B : ℝ} (hB : 0 ≤ B) (p : V → WithBot A → ℝ) :
    (producerOptimal B p).Nonempty := by
  rw [producerOptimal_eq_argmaxCorrespondence]
  exact MeasureTheory.argmaxCorrespondence_nonempty
    (isContinuousCorrespondence_const_feasible (producerFeasible_nonempty hB)
      (isCompact_producerFeasible B))
    continuous_producerRevenue.continuousOn p

/-- The LEO producer optimal set $\mathcal{P}(B, \mathbf{p})$ is compact for every price
vector. -/
theorem isCompact_producerOptimal [Fintype V] [Fintype A] (B : ℝ) (p : V → WithBot A → ℝ) :
    IsCompact (producerOptimal B p) := by
  rw [producerOptimal_eq_argmaxOn]
  exact GameTheory.isCompact_argmaxOn (isCompact_producerFeasible B)
    (continuous_producerRevenue.comp (continuous_const.prodMk continuous_id)).continuousOn

/-- The LEO producer optimal set $\mathcal{P}(B, \mathbf{p})$ is convex for every price vector. -/
theorem convex_producerOptimal [Fintype V] [Fintype A] (B : ℝ) (p : V → WithBot A → ℝ) :
    Convex ℝ (producerOptimal B p) := by
  rw [producerOptimal_eq_argmaxOn]
  exact GameTheory.convex_argmaxOn
    (concaveOn_producerRevenue (convex_producerFeasible B) p).quasiconcaveOn

/-- By Berge's maximum theorem, the $s$-SLEO producer optimal-response correspondence
$\mathcal{P}^S(B, \mathbf{p})$ is upper hemicontinuous in prices $\mathbf{p}$. -/
theorem upperHemicontinuous_scaledProducerOptimal [Fintype V] [Fintype A]
    {B : ℝ} (hB0 : 0 ≤ B) (hBA : B ≤ Fintype.card A) :
    UpperHemicontinuous (scaledProducerOptimal (V := V) (A := A) B) := by
  rw [scaledProducerOptimal_eq_argmaxCorrespondence]
  exact MeasureTheory.upperHemicontinuous_argmaxCorrespondence
    (isContinuousCorrespondence_const_feasible (scaledProducerFeasible_nonempty hB0 hBA)
      (isCompact_scaledProducerFeasible B))
    continuous_producerRevenue

/-- The $s$-SLEO producer optimal set $\mathcal{P}^S(B, \mathbf{p})$ is nonempty for
$0 \le B \le |A|$. -/
theorem scaledProducerOptimal_nonempty [Fintype V] [Fintype A]
    {B : ℝ} (hB0 : 0 ≤ B) (hBA : B ≤ Fintype.card A) (p : V → WithBot A → ℝ) :
    (scaledProducerOptimal B p).Nonempty := by
  rw [scaledProducerOptimal_eq_argmaxCorrespondence]
  exact MeasureTheory.argmaxCorrespondence_nonempty
    (isContinuousCorrespondence_const_feasible (scaledProducerFeasible_nonempty hB0 hBA)
      (isCompact_scaledProducerFeasible B))
    continuous_producerRevenue.continuousOn p

/-- The $s$-SLEO producer optimal set $\mathcal{P}^S(B, \mathbf{p})$ is compact for every price
vector. -/
theorem isCompact_scaledProducerOptimal [Fintype V] [Fintype A] (B : ℝ) (p : V → WithBot A → ℝ) :
    IsCompact (scaledProducerOptimal B p) := by
  rw [scaledProducerOptimal_eq_argmaxOn]
  exact GameTheory.isCompact_argmaxOn (isCompact_scaledProducerFeasible B)
    (continuous_producerRevenue.comp (continuous_const.prodMk continuous_id)).continuousOn

/-- The $s$-SLEO producer optimal set $\mathcal{P}^S(B, \mathbf{p})$ is convex for every price
vector. -/
theorem convex_scaledProducerOptimal [Fintype V] [Fintype A] (B : ℝ) (p : V → WithBot A → ℝ) :
    Convex ℝ (scaledProducerOptimal B p) := by
  rw [scaledProducerOptimal_eq_argmaxOn]
  exact GameTheory.convex_argmaxOn
    (concaveOn_producerRevenue (convex_scaledProducerFeasible B) p).quasiconcaveOn

end ProducerBerge

/-! ### Existence of LEO and $s$-SLEO via Kakutani's fixed-point theorem -/

section Existence

private lemma hasClosedGraphOn_singleton_of_continuousOn {E E' : Type*}
    [TopologicalSpace E] [TopologicalSpace E'] [T2Space E']
    {X : Set E} {Y : Set E'} {f : E → E'} (hf : ContinuousOn f X) :
    GameTheory.HasClosedGraphOn X Y (fun x ↦ {f x}) := by
  rw [GameTheory.hasClosedGraphOn_iff]
  have h1 : Continuous (fun q : ↥X × ↥Y ↦ (q.2 : E')) :=
    continuous_subtype_val.comp continuous_snd
  have h2 : Continuous (fun q : ↥X × ↥Y ↦ f (q.1 : E)) :=
    (hf.comp_continuous continuous_subtype_val fun x ↦ x.2).comp continuous_fst
  exact isClosed_eq h1 h2

private lemma exists_general_leo {V A : Type*} [Fintype V] [Fintype A]
    (pref : V → LinearOrder A) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_supp : ∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1)
    (hμ_cont : Continuous (ProbabilityTheory.cdf μ))
    {Γ : Set (A → ℝ)} (hΓ_ne : Γ.Nonempty) (hΓ_comp : IsCompact Γ) (hΓ_conv : Convex ℝ Γ)
    (hΓ_nonneg : ∀ y ∈ Γ, ∀ a, 0 ≤ y a) {s : ℝ} (hs : 0 < s) :
    ∃ (x : V → WithBot A → ℝ) (y : A → ℝ) (p : V → WithBot A → ℝ),
      (∀ v a, p v a ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ v, p v ⊥ = 0) ∧
      (∀ v a, x v a ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ v a, x v a = randomDemandProb pref μ v (p v) a) ∧
      (∀ v (a : A),
        s * x v (a : WithBot A) ≤ y a ∧
          (s * x v (a : WithBot A) < y a → p v (a : WithBot A) = 0)) ∧
      y ∈ GameTheory.argmaxOn Γ producerRevenue p := by
  let E := (V → WithBot A → ℝ) × (A → ℝ) × (V → WithBot A → ℝ)
  let XSet : Set (V → WithBot A → ℝ) := {x | ∀ v a, x v a ∈ Set.Icc (0 : ℝ) 1}
  let PSet : Set (V → WithBot A → ℝ) := {p | (∀ v a, p v a ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ v, p v ⊥ = 0}
  let K : Set E := XSet ×ˢ (Γ ×ˢ PSet)
  have hX_ne : XSet.Nonempty := ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have hX_comp : IsCompact XSet := by
    have heq : XSet = Set.pi Set.univ fun _ : V ↦ Set.pi Set.univ fun _ : WithBot A ↦
        Set.Icc (0 : ℝ) 1 := by
      ext x
      simp only [XSet, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    rw [heq]
    exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hX_conv : Convex ℝ XSet := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab v c
    refine ⟨add_nonneg (mul_nonneg ha (hx₁ v c).1) (mul_nonneg hb (hx₂ v c).1), ?_⟩
    calc
      a * x₁ v c + b * x₂ v c ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hx₁ v c).2 ha)
          (mul_le_mul_of_nonneg_left (hx₂ v c).2 hb)
      _ = 1 := by linarith
  have hP_ne : PSet.Nonempty := ⟨0, ⟨fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ rfl⟩⟩
  have hP_comp : IsCompact PSet := by
    have hclosed : IsClosed {p : V → WithBot A → ℝ | ∀ v, p v ⊥ = 0} := by
      have heq : {p : V → WithBot A → ℝ | ∀ v, p v ⊥ = 0} =
          ⋂ v : V, (fun p : V → WithBot A → ℝ ↦ p v ⊥) ⁻¹' {0} := by
        ext p
        simp
      rw [heq]
      exact isClosed_iInter fun v ↦
        isClosed_singleton.preimage ((continuous_apply ⊥).comp (continuous_apply v))
    exact hX_comp.inter_right hclosed
  have hP_conv : Convex ℝ PSet := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    refine ⟨hX_conv hp₁.1 hp₂.1 ha hb hab, fun v ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp₁.2 v, hp₂.2 v, mul_zero, add_zero]
  have hK_ne : K.Nonempty := hX_ne.prod (hΓ_ne.prod hP_ne)
  have hK_comp : IsCompact K := hX_comp.prod (hΓ_comp.prod hP_comp)
  have hK_conv : Convex ℝ K := hX_conv.prod (hΓ_conv.prod hP_conv)
  let x' : E → V → WithBot A → ℝ := fun u v a ↦ randomDemandProb pref μ v (u.2.2 v) a
  let Y' : E → Set (A → ℝ) := fun u ↦ GameTheory.argmaxOn Γ producerRevenue u.2.2
  let p' : E → V → WithBot A → ℝ := fun u v a ↦
    match a with
    | ⊥ => 0
    | (c : A) =>
      max (min 1 (u.2.2 v (c : WithBot A) + (s * x' u v (c : WithBot A) - u.2.1 c))) 0
  let L : E → Set E := fun u ↦ {x' u} ×ˢ (Y' u ×ˢ {p' u})
  have hx'_cont : ContinuousOn x' K := by
    refine continuousOn_pi.mpr fun v ↦ continuousOn_pi.mpr fun a ↦ ?_
    have hproj : ContinuousOn (fun u : E ↦ u.2.2 v) K :=
      ((continuous_apply v).comp (continuous_snd.comp continuous_snd)).continuousOn
    have hmaps : Set.MapsTo (fun u : E ↦ u.2.2 v) K {pv | pv ⊥ = 0} :=
      fun u hu ↦ hu.2.2.2 v
    exact (continuous_randomDemandProb pref hμ_supp hμ_cont v a).comp hproj hmaps
  have hp'_cont : ContinuousOn p' K := by
    refine continuousOn_pi.mpr fun v ↦ continuousOn_pi.mpr fun a ↦ ?_
    cases a with
    | bot => exact continuousOn_const
    | coe c =>
      have hp_vc : ContinuousOn (fun u : E ↦ u.2.2 v (c : WithBot A)) K :=
        ((continuous_apply (c : WithBot A)).comp
          ((continuous_apply v).comp (continuous_snd.comp continuous_snd))).continuousOn
      have hx_vc : ContinuousOn (fun u : E ↦ x' u v (c : WithBot A)) K :=
        (continuous_apply (c : WithBot A)).comp_continuousOn
          ((continuous_apply v).comp_continuousOn hx'_cont)
      have hy_c : ContinuousOn (fun u : E ↦ u.2.1 c) K :=
        ((continuous_apply c).comp (continuous_fst.comp continuous_snd)).continuousOn
      have hclamp : Continuous (fun r : ℝ ↦ max (min (1 : ℝ) r) 0) :=
        (continuous_const.min continuous_id).max continuous_const
      exact hclamp.comp_continuousOn (hp_vc.add ((continuousOn_const.mul hx_vc).sub hy_c))
  have hY'_closed : GameTheory.HasClosedGraphOn K Γ Y' := by
    have harg : GameTheory.HasClosedGraphOn PSet Γ (GameTheory.argmaxOn Γ producerRevenue) :=
      GameTheory.hasClosedGraphOn_argmaxOn continuous_producerRevenue.continuousOn
    exact harg.comp_continuousOn (continuous_snd.comp continuous_snd).continuousOn
      fun u hu ↦ hu.2.2
  have hL_closed : GameTheory.HasClosedGraphOn K K L :=
    (hasClosedGraphOn_singleton_of_continuousOn hx'_cont).prod
      (hY'_closed.prod (hasClosedGraphOn_singleton_of_continuousOn hp'_cont))
  have hL_sub : ∀ u ∈ K, L u ⊆ K := by
    rintro u _ ⟨x₁, y₁, p₁⟩ ⟨hx₁, hy₁, hp₁⟩
    rw [Set.mem_singleton_iff] at hx₁ hp₁
    refine ⟨?_, GameTheory.argmaxOn_subset hy₁, ?_⟩
    · intro v a
      rw [hx₁]
      exact ⟨randomDemandProb_nonneg pref μ v (u.2.2 v) a,
        randomDemandProb_le_one pref μ v (u.2.2 v) a⟩
    · refine ⟨fun v a ↦ ?_, fun v ↦ by rw [hp₁]⟩
      rw [hp₁]
      cases a with
      | bot => exact ⟨le_rfl, zero_le_one⟩
      | coe c => exact ⟨le_max_right _ _, max_le (min_le_left _ _) zero_le_one⟩
  have hL_ne : ∀ u ∈ K, (L u).Nonempty := by
    intro u _
    have hY_ne : (Y' u).Nonempty :=
      GameTheory.nonempty_argmaxOn hΓ_ne hΓ_comp
        (continuous_producerRevenue.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact (Set.singleton_nonempty _).prod (hY_ne.prod (Set.singleton_nonempty _))
  have hL_conv : ∀ u ∈ K, Convex ℝ (L u) := by
    intro u _
    have hY_conv : Convex ℝ (Y' u) :=
      GameTheory.convex_argmaxOn (concaveOn_producerRevenue hΓ_conv u.2.2).quasiconcaveOn
    exact (convex_singleton _).prod (hY_conv.prod (convex_singleton _))
  obtain ⟨⟨x, y, p⟩, hK_mem, hfix⟩ :=
    GameTheory.kakutani_fixed_point hK_ne hK_comp hK_conv hL_sub hL_ne hL_conv hL_closed
  rcases hK_mem with ⟨hxK, hyK, hpK⟩
  rcases hfix with ⟨hx_fix, hy_fix, hp_fix⟩
  rw [Set.mem_singleton_iff] at hx_fix hp_fix
  have hx_eq : ∀ v a, x v a = randomDemandProb pref μ v (p v) a := fun v a ↦ by
    have := congr_fun (congr_fun hx_fix v) a
    simpa [x'] using this
  have hp_eq : ∀ v (a : A),
      p v (a : WithBot A) =
        max (min 1 (p v (a : WithBot A) + (s * x v (a : WithBot A) - y a))) 0 := by
    intro v a
    have := congr_fun (congr_fun hp_fix v) (a : WithBot A)
    simpa [p', x', ← hx_eq v (a : WithBot A)] using this
  refine ⟨x, y, p, hpK.1, hpK.2, hxK, hx_eq, fun v a ↦ ⟨?_, ?_⟩, hy_fix⟩
  · by_contra hnot
    have hlt : y a < s * x v (a : WithBot A) := lt_of_not_ge hnot
    have hya_nonneg : 0 ≤ y a := hΓ_nonneg y hyK a
    have hx_pos : 0 < x v (a : WithBot A) :=
      pos_of_mul_pos_right (lt_of_le_of_lt hya_nonneg hlt) hs.le
    have hp_one : p v (a : WithBot A) = 1 := by
      have hq := hp_eq v a
      have hp0 : 0 ≤ p v (a : WithBot A) := (hpK.1 v (a : WithBot A)).1
      have hp1 : p v (a : WithBot A) ≤ 1 := (hpK.1 v (a : WithBot A)).2
      have hpos : 0 < p v (a : WithBot A) + (s * x v (a : WithBot A) - y a) := by linarith
      have hmin_pos : 0 < min 1 (p v (a : WithBot A) + (s * x v (a : WithBot A) - y a)) :=
        lt_min zero_lt_one hpos
      rw [max_eq_left hmin_pos.le] at hq
      by_contra hne
      have hlt1 : p v (a : WithBot A) < 1 := lt_of_le_of_ne hp1 hne
      have hlt_min : p v (a : WithBot A) <
          min 1 (p v (a : WithBot A) + (s * x v (a : WithBot A) - y a)) :=
        lt_min hlt1 (by linarith)
      linarith
    have hx_zero : x v (a : WithBot A) = 0 := by
      rw [hx_eq v (a : WithBot A)]
      exact randomDemandProb_eq_zero_of_price_eq_one pref hμ_supp hμ_cont (hpK.2 v) hp_one
    linarith
  · intro hlt
    have hq := hp_eq v a
    have hp0 : 0 ≤ p v (a : WithBot A) := (hpK.1 v (a : WithBot A)).1
    have hp1 : p v (a : WithBot A) ≤ 1 := (hpK.1 v (a : WithBot A)).2
    have hlt1 : p v (a : WithBot A) + (s * x v (a : WithBot A) - y a) ≤ 1 := by linarith
    rw [min_eq_right hlt1] at hq
    by_contra hne
    have hpos : 0 < p v (a : WithBot A) := lt_of_le_of_ne hp0 (Ne.symm hne)
    have hmax_lt : max (p v (a : WithBot A) + (s * x v (a : WithBot A) - y a)) 0 <
        p v (a : WithBot A) :=
      max_lt (by linarith) hpos
    linarith

/-- **Existence of LEO**: for any income probability measure $\mu$ supported on $[0, 1]$ with
continuous CDF and any total budget $B > 0$, there exists a Lindahl equilibrium with ordinal
preferences $(\mathbf{x}, \mathbf{y}, \mathbf{p})$. -/
theorem exists_leo {V A : Type*} [Fintype V] [Fintype A] [Nonempty A]
    (pref : V → LinearOrder A) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_supp : ∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1)
    (hμ_cont : Continuous (ProbabilityTheory.cdf μ))
    {B : ℝ} (hB : 0 < B) :
    ∃ x y p, IsLEO pref μ B x y p := by
  obtain ⟨x, y, p, hp_Icc, hp_bot, hx_Icc, hx_eq, hmc, hy_opt⟩ :=
    exists_general_leo pref hμ_supp hμ_cont (producerFeasible_nonempty hB.le)
      (isCompact_producerFeasible B) (convex_producerFeasible B)
      (fun z hz ↦ (mem_producerFeasible_iff.mp hz).1) zero_lt_one
  refine ⟨x, y, p, ?_⟩
  rw [isLEO_def]
  have hy_feas : y ∈ producerFeasible B := GameTheory.argmaxOn_subset hy_opt
  have hy_Icc : ∀ a : A, y a ∈ Set.Icc (0 : ℝ) B := fun a ↦ by
    rw [mem_producerFeasible_iff] at hy_feas
    refine ⟨hy_feas.1 a, ?_⟩
    calc
      y a ≤ ∑ a' : A, y a' := Finset.single_le_sum (fun a' _ ↦ hy_feas.1 a') (Finset.mem_univ a)
      _ = B := hy_feas.2
  refine ⟨hp_Icc, hp_bot, hx_Icc, hy_Icc, hx_eq, ?_, ?_⟩
  · intro v a
    simpa only [one_mul] using hmc v a
  · rwa [producerOptimal_eq_argmaxOn]

/-- **Existence of $s$-SLEO**: for any income probability measure $\mu$ supported on $[0, 1]$ with
continuous CDF, total budget $0 < B \le |A|$, and scale $s > 0$, there exists an $s$-scaled
Lindahl equilibrium $(\mathbf{x}, \mathbf{y}, \mathbf{p})$. -/
theorem exists_scaled_leo {V A : Type*} [Fintype V] [Fintype A]
    (pref : V → LinearOrder A) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_supp : ∀ᵐ b ∂μ, b ∈ Set.Icc (0 : ℝ) 1)
    (hμ_cont : Continuous (ProbabilityTheory.cdf μ))
    {B s : ℝ} (hB0 : 0 < B) (hBA : B ≤ Fintype.card A) (hs : 0 < s) :
    ∃ x y p, IsScaledLEO pref μ B s x y p := by
  obtain ⟨x, y, p, hp_Icc, hp_bot, hx_Icc, hx_eq, hmc, hy_opt⟩ :=
    exists_general_leo pref hμ_supp hμ_cont (scaledProducerFeasible_nonempty hB0.le hBA)
      (isCompact_scaledProducerFeasible B) (convex_scaledProducerFeasible B)
      (fun z hz a ↦ ((mem_scaledProducerFeasible_iff.mp hz).1 a).1) hs
  refine ⟨x, y, p, ?_⟩
  rw [isScaledLEO_def]
  have hy_feas : y ∈ scaledProducerFeasible B := GameTheory.argmaxOn_subset hy_opt
  have hy_Icc : ∀ a : A, y a ∈ Set.Icc (0 : ℝ) 1 :=
    fun a ↦ (mem_scaledProducerFeasible_iff.mp hy_feas).1 a
  refine ⟨hp_Icc, hp_bot, hx_Icc, hy_Icc, hx_eq, hmc, ?_⟩
  rwa [scaledProducerOptimal_eq_argmaxOn]

end Existence

end Papers.arxiv_2506_22133

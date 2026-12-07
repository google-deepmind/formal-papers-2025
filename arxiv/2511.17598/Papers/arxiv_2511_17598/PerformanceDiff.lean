module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhizuo Chen, Theodore T. Allen,
   "Non-stationary and Varying-discounting Markov Decision Processes for Reinforcement
   Learning", arXiv:2511.17598 (v2), https://arxiv.org/abs/2511.17598. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17598.MatrixRep

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Matrix-to-Scalar Trajectory Rollouts and the Performance Difference Lemma

This module formalizes the matrix-to-scalar rollout identity, reusable trajectory-integral
Fubini/truncation helpers, and Lemma 4.2 (Performance Difference Lemma) from Section 4 and
Appendix `\label{sec:apndx-proofs}` of Zhizuo Chen and
Theodore T. Allen, *Non-stationary and Varying-discounting Markov Decision Processes for
Reinforcement Learning* (`arXiv:2511.17598v2`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Matrix-to-scalar trajectory rollout**:
  `integral_discountProd_mul_eq_stateStepProd_mulVec`,
  `sum_range_stateStepProd_mulVec_eq_integral`, `tsum_stateStepProd_mulVec_eq_integral`.
* **Lemma 4.2 (Performance Difference Lemma)**:
  scalar proof (`performanceDifference_eq_tsum_integral`,
  `performanceDifference_eq_integral_advantage`) and matrix proof (`stateValueVec_sub_selfiter`,
  `stateValueVec_sub_eq_sum_range_add`, `tendsto_stateValueVec_sub_partial_sum`,
  `performanceDifferenceVec_eq_tsum`, `performanceDifference_of_matrix`).
* **Reusable trajectory-integral and weighted-truncation Fubini helpers**:
  `HasCountableMarginalsFrom`, `integrable_traj_discountProd`, `summable_traj_discountProd`,
  `integral_tsum_traj_discountProd`, `integral_action_sum_eq_integral_coord`, and the
  weighted-truncation Fubini lemmas for `PolicyGradient` and `TRPOBound`.

## Source correspondence

* `NVMDP.tex` (`arXiv:2511.17598v2`, Section 4.2 and Appendix):
  * `\label{sv-recurs-nvmdp-mat2scar}`: `integral_discountProd_mul_eq_stateStepProd_mulVec`,
    `sum_range_stateStepProd_mulVec_eq_integral`, `tsum_stateStepProd_mulVec_eq_integral`.
  * `\label{thm:prfm-diff-lemma-nvmdp}`, `\label{prfm-diff-lemma-nvmdp}`:
    `performanceDifference_eq_tsum_integral`, `performanceDifference_eq_integral_advantage`,
    `stateValueVec_sub_selfiter`, `stateValueVec_sub_eq_sum_range_add`,
    `tendsto_stateValueVec_sub_partial_sum`, `performanceDifferenceVec_eq_tsum`,
    `performanceDifference_of_matrix`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2511_17598

section TrajectoryIntegralHelpers

variable {S A : Type*}

/-- Summability of real-valued probability masses for any `PMF`. -/
private lemma pmf_summable_toReal'' {α : Type*} (p : PMF α) : Summable (fun a ↦ (p a).toReal) :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

/-- Total real-valued mass of any `PMF` equals `1`. -/
theorem pmf_tsum_toReal_eq_one'' {α : Type*} (p : PMF α) : ∑' a, (p a).toReal = 1 := by
  have h1 : ENNReal.ofReal (∑' a, (p a).toReal) = 1 := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (pmf_summable_toReal'' p)]
    simp [ENNReal.ofReal_toReal (p.apply_ne_top _), p.tsum_coe]
  simpa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg)] using
    congrArg ENNReal.toReal h1

/-- Finite sum of real-valued probability masses of a `PMF` over a finite type equals `1`. -/
theorem sum_pmf_toReal_eq_one'' {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 :=
  (hasSum_fintype fun a : α ↦ (p a).toReal).tsum_eq.symm.trans (pmf_tsum_toReal_eq_one'' p)

/-- Expectation bound under a finite `PMF`: `|∑ a, (p a).toReal * f a| ≤ C` when `|f a| ≤ C`. -/
theorem pmf_abs_sum_mul_le' {α : Type*} [Fintype α] (p : PMF α) {f : α → ℝ} {C : ℝ}
    (hf : ∀ a, |f a| ≤ C) : |∑ a : α, (p a).toReal * f a| ≤ C := by
  calc |∑ a : α, (p a).toReal * f a|
    _ ≤ ∑ a : α, |(p a).toReal * f a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : α, (p a).toReal * C := Finset.sum_le_sum fun a _ ↦ by
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg
    _ = C := by rw [← Finset.sum_mul, sum_pmf_toReal_eq_one'', one_mul]

/-- Bound on Bochner integral under a trajectory probability measure from a uniform pointwise
bound. -/
theorem abs_integral_le_of_bound' {μ : Measure (TrajSpace S A)} [IsProbabilityMeasure μ]
    {f : TrajSpace S A → ℝ} {C : ℝ} (hf : ∀ ω : TrajSpace S A, |f ω| ≤ C) :
    |∫ ω, f ω ∂μ| ≤ C := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C := C)
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hf ω)).trans_eq
    (by simp [probReal_univ])

/-- Single-coordinate functions on `TrajSpace S A` are measurable with respect to the discrete
product σ-algebra. -/
theorem measurable_traj_one' (f : S × A → ℝ) (i : ℕ) :
    Measurable (fun ω : TrajSpace S A ↦ f (ω i)) := by
  let _ : MeasurableSpace (S × A) := ⊤
  have hf : Measurable f := fun _ _ ↦ trivial
  exact hf.comp (@measurable_pi_apply ℕ (fun _ ↦ S × A) (fun _ ↦ ⊤) i)

/-- Cylinder event `{ω | ω n ∈ C}` is measurable in `TrajSpace S A`. -/
theorem measurableSet_traj_coord (n : ℕ) (C : Set (S × A)) :
    MeasurableSet {ω : TrajSpace S A | ω n ∈ C} :=
  (@measurable_pi_apply ℕ (fun _ ↦ S × A) (fun _ ↦ ⊤) n) trivial

/-- A trajectory measure `μ` has countable marginals from time `t` onward if each coordinate
`ω (t + k)` is supported a.e. on a countable subset of `S × A`. -/
def HasCountableMarginalsFrom (t : ℕ) (μ : Measure (TrajSpace S A)) : Prop :=
  ∀ k : ℕ, ∃ C : Set (S × A), C.Countable ∧ ∀ᵐ ω ∂μ, ω (t + k) ∈ C

/-- Definitional unfolding of `HasCountableMarginalsFrom`. -/
theorem hasCountableMarginalsFrom_def (t : ℕ) (μ : Measure (TrajSpace S A)) :
    HasCountableMarginalsFrom t μ =
      ∀ k : ℕ, ∃ C : Set (S × A), C.Countable ∧ ∀ᵐ ω ∂μ, ω (t + k) ∈ C := by rfl

/-- Characterization of `HasCountableMarginalsFrom`. -/
@[simp, grind =]
theorem hasCountableMarginalsFrom_iff {t : ℕ} {μ : Measure (TrajSpace S A)} :
    HasCountableMarginalsFrom t μ ↔
      ∀ k : ℕ, ∃ C : Set (S × A), C.Countable ∧ ∀ᵐ ω ∂μ, ω (t + k) ∈ C := by rfl

private lemma ae_mem_of_oneStep_zero (M : NVMDP S A) (π : Policy S A) (t : ℕ) (s : S) (a : A)
    (n : ℕ) (hn_ge : t ≤ n) (C : Set (S × A))
    (h0 : n ≠ t → ∀ s' a', (s', a') ∈ (stepPMF M π t (s, a)).support →
      ∀ᵐ y ∂(trajMeasureFromStateAction M π (t + 1) s' a'), y n ∈ C)
    (hself : n = t → (s, a) ∈ C) :
    ∀ᵐ ω ∂(trajMeasureFromStateAction M π t s a), ω n ∈ C := by
  classical
  let S₁ : Set (TrajSpace S A) := {ω | ω n ∈ Cᶜ}
  have hmeas : MeasurableSet S₁ := measurableSet_traj_coord n Cᶜ
  let Φ : (S × A) → (S × A) → TrajSpace S A → ℝ := fun u _ y ↦
    if n = t then (if u ∈ C then 0 else 1) else (if y n ∈ C then 0 else 1)
  have hphi_eq : (fun ω : TrajSpace S A ↦ Φ (ω t) (ω (t + 1)) ω) = S₁.indicator 1 :=
    funext fun ω ↦ by
      dsimp only [Φ, S₁, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_compl_iff]
      split_ifs with hn h1 h2 <;> simp_all
  have hint : Integrable (fun ω : TrajSpace S A ↦ Φ (ω t) (ω (t + 1)) ω)
      (trajMeasureFromStateAction M π t s a) := by
    rw [hphi_eq]; exact (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hmeas
  have hint0 : ∫ ω, Φ (ω t) (ω (t + 1)) ω ∂(trajMeasureFromStateAction M π t s a) = 0 := by
    rw [integral_trajMeasureFromStateAction_oneStep M π t s a Φ (fun _ _ y₁ y₂ hy ↦ by
      dsimp only [Φ]; by_cases hn : n = t
      · simp [hn]
      · simp only [hn, ↓reduceIte]; rw [hy n (by omega)]) hint]
    have hterm (s' : S) (a' : A) :
        ((M.transition t s a s').toReal * (π (t + 1) s' a').toReal *
          ∫ y, Φ (s, a) (s', a') y ∂(trajMeasureFromStateAction M π (t + 1) s' a')) = 0 := by
      by_cases hsupp : (s', a') ∈ (stepPMF M π t (s, a)).support
      · have hae : Φ (s, a) (s', a') =ᵐ[trajMeasureFromStateAction M π (t + 1) s' a'] 0 := by
          by_cases hn : n = t
          · exact Filter.Eventually.of_forall fun y ↦ by simp [Φ, hn, hself hn]
          · filter_upwards [h0 hn s' a' hsupp] with y hy
            simp [Φ, hn, hy]
        simp [integral_congr_ae hae]
      · rw [PMF.mem_support_iff, not_ne_iff, stepPMF_apply, mul_eq_zero] at hsupp
        rcases hsupp with h1 | h2
        · simp [h1]
        · simp [h2]
    simp [hterm]
  rw [hphi_eq, integral_indicator_one hmeas] at hint0
  rw [ae_iff]
  exact ((ENNReal.toReal_eq_zero_iff _).1 hint0).resolve_right (measure_ne_top _ _)

/-- Trajectory measures starting from `(s, a)` at time `t` have countable marginals from `t`. -/
theorem hasCountableMarginalsFrom_trajMeasureFromStateAction
    (M : NVMDP S A) (π : Policy S A) (t : ℕ) (s : S) (a : A) :
    HasCountableMarginalsFrom t (trajMeasureFromStateAction M π t s a) := by
  classical
  rw [hasCountableMarginalsFrom_iff]
  intro k; induction k generalizing t s a with
  | zero =>
    exact ⟨{(s, a)}, Set.countable_singleton _,
      ae_mem_of_oneStep_zero M π t s a (t + 0) le_rfl {(s, a)}
        (fun hne ↦ absurd (Nat.add_zero t) hne)
        (fun _ ↦ Set.mem_singleton (s, a))⟩
  | succ k ih =>
    choose Ca hCa_cnt hCa_ae using fun sa' : S × A ↦ ih (t + 1) sa'.1 sa'.2
    let C : Set (S × A) := ⋃ sa' ∈ (stepPMF M π t (s, a)).support, Ca sa'
    refine ⟨C, (stepPMF M π t (s, a)).support_countable.biUnion fun sa' _ ↦ hCa_cnt sa',
      ae_mem_of_oneStep_zero M π t s a (t + (k + 1)) (by omega) C
        (fun _ s' a' hsupp ↦ ?_) (fun h ↦ by omega)⟩
    filter_upwards [hCa_ae (s', a')] with y hy
    rw [show t + (k + 1) = t + 1 + k by omega]; exact Set.mem_biUnion hsupp hy

/-- Trajectory measures starting from state `s` at time `t` have countable marginals from `t`. -/
theorem hasCountableMarginalsFrom_trajMeasureFromState
    (M : NVMDP S A) (π : Policy S A) (t : ℕ) (s : S) :
    HasCountableMarginalsFrom t (trajMeasureFromState M π t s) := by
  rw [hasCountableMarginalsFrom_iff]
  intro k
  choose Ca hCa_cnt hCa_ae using fun a : A ↦
    hasCountableMarginalsFrom_iff.1
      (hasCountableMarginalsFrom_trajMeasureFromStateAction M π t s a) k
  let C : Set (S × A) := ⋃ a ∈ (π t s).support, Ca a
  refine ⟨C, (π t s).support_countable.biUnion fun a _ ↦ hCa_cnt a, ?_⟩
  rw [ae_iff]
  change (trajMeasureFromState M π t s) {ω : TrajSpace S A | ω (t + k) ∈ Cᶜ} = 0
  rw [trajMeasureFromState_apply M π t s (measurableSet_traj_coord (t + k) Cᶜ)]
  refine tsum_eq_zero_iff.2 fun a ↦ ?_
  by_cases ha : a ∈ (π t s).support
  · have hsub : {ω : TrajSpace S A | ω (t + k) ∈ Cᶜ} ⊆
        {ω : TrajSpace S A | ω (t + k) ∉ Ca a} :=
      fun _ hω hωa ↦ hω (Set.mem_biUnion ha hωa)
    rw [measure_mono_null hsub (ae_iff.1 (hCa_ae a)), mul_zero]
  · rw [PMF.mem_support_iff, not_ne_iff] at ha; simp [ha]

/-- Any two-coordinate real function of `(ω (t + i), ω (t + j))` has a measurable a.e.-equal
representative under a measure with countable marginals from `t`. -/
theorem HasCountableMarginalsFrom.exists_measurable_ae_two
    {t : ℕ} {μ : Measure (TrajSpace S A)} (hμ : HasCountableMarginalsFrom t μ)
    (f : (S × A) → (S × A) → ℝ) (i j : ℕ) :
    ∃ g : TrajSpace S A → ℝ, Measurable g ∧ g =ᵐ[μ] fun ω ↦ f (ω (t + i)) (ω (t + j)) := by
  classical
  rw [hasCountableMarginalsFrom_iff] at hμ
  obtain ⟨C₁, hC₁_cnt, hC₁_ae⟩ := hμ i; obtain ⟨C₂, hC₂_cnt, hC₂_ae⟩ := hμ j
  refine ⟨fun ω ↦ if ω (t + i) ∈ C₁ ∧ ω (t + j) ∈ C₂ then f (ω (t + i)) (ω (t + j)) else 0, ?_, ?_⟩
  · intro E _
    let P : Set ((S × A) × (S × A)) := {p ∈ C₁ ×ˢ C₂ | f p.1 p.2 ∈ E}
    have hpre :
        ((fun ω : TrajSpace S A ↦ if ω (t + i) ∈ C₁ ∧ ω (t + j) ∈ C₂ then
          f (ω (t + i)) (ω (t + j)) else 0) ⁻¹' E) =
        (⋃ p ∈ P, {ω : TrajSpace S A | ω (t + i) ∈ ({p.1} : Set (S × A))} ∩
          {ω : TrajSpace S A | ω (t + j) ∈ ({p.2} : Set (S × A))}) ∪
          (if (0 : ℝ) ∈ E then
            ({ω : TrajSpace S A | ω (t + i) ∈ C₁} ∩ {ω : TrajSpace S A | ω (t + j) ∈ C₂})ᶜ
          else ∅) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_singleton_iff, P]
      by_cases h : ω (t + i) ∈ C₁ ∧ ω (t + j) ∈ C₂
      · simp only [h]; exact ⟨fun hE' ↦ Or.inl ⟨(ω (t + i), ω (t + j)), ⟨h, hE'⟩, rfl, rfl⟩,
          fun hOr ↦ hOr.elim (fun ⟨_, ⟨_, hpE⟩, hp1, hp2⟩ ↦ hp1 ▸ hp2 ▸ hpE)
            (fun hR ↦ by split_ifs at hR <;> simp_all)⟩
      · simp only [h, ↓reduceIte]; split_ifs with h0 <;> simp_all; tauto
    rw [hpre]
    refine (MeasurableSet.biUnion ((hC₁_cnt.prod hC₂_cnt).mono fun _ hp ↦ hp.1) fun p _ ↦
      (measurableSet_traj_coord (t + i) {p.1}).inter
        (measurableSet_traj_coord (t + j) {p.2})).union ?_
    split_ifs
    · exact ((measurableSet_traj_coord (t + i) C₁).inter
        (measurableSet_traj_coord (t + j) C₂)).compl
    · exact MeasurableSet.empty
  · filter_upwards [hC₁_ae, hC₂_ae] with ω h1 h2; simp [h1, h2]

/-- `discountProd M · t (t + i)` has a measurable a.e.-equal representative under a measure with
countable marginals from `t`. -/
theorem HasCountableMarginalsFrom.exists_measurable_ae_discountProd
    {t : ℕ} {μ : Measure (TrajSpace S A)} (hμ : HasCountableMarginalsFrom t μ)
    (M : NVMDP S A) (i : ℕ) :
    ∃ g : TrajSpace S A → ℝ, Measurable g ∧ g =ᵐ[μ] fun ω ↦ discountProd M ω t (t + i) := by
  choose gf hgf_meas hgf_ae using fun k : ℕ ↦
    hμ.exists_measurable_ae_two (fun u v ↦ M.discount (t + k) u.1 u.2 v.1) k (k + 1)
  refine ⟨fun ω ↦ ∏ k ∈ Finset.range i, gf k ω, Finset.measurable_prod _ fun k _ ↦ hgf_meas k, ?_⟩
  filter_upwards [ae_all_iff.2 hgf_ae] with ω hω
  rw [discountProd_def M (↑ω) t (t + i)]
  have hbij : ∏ j ∈ Finset.Ico t (t + i), M.discount j (ω j).1 (ω j).2 (ω (j + 1)).1 =
      ∏ k ∈ Finset.range i, M.discount (t + k) (ω (t + k)).1 (ω (t + k)).2 (ω (t + k + 1)).1 :=
    Finset.prod_bij (fun j _ ↦ j - t)
      (fun j hj ↦ Finset.mem_range.2 (by rw [Finset.mem_Ico] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
      (fun k hk ↦ ⟨t + k, Finset.mem_Ico.2 ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩,
        Nat.add_sub_cancel_left t k⟩)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj; simp [show t + (j - t) = j by omega])
  rw [hbij]; exact Finset.prod_congr rfl fun k _ ↦ hω k

/-- `AEMeasurable` for `discountProd M ω t (t + i) * f (ω (t + i))` under
`HasCountableMarginalsFrom`. -/
theorem aemeasurable_discountProd_mul' {M : NVMDP S A}
    {t : ℕ} {μ : Measure (TrajSpace S A)} (hμ : HasCountableMarginalsFrom t μ)
    (f : S × A → ℝ) (i : ℕ) :
    AEMeasurable (fun ω : TrajSpace S A ↦ discountProd M ω t (t + i) * f (ω (t + i))) μ := by
  obtain ⟨gp, hgp_m, hgp_ae⟩ := hμ.exists_measurable_ae_discountProd M i
  exact (hgp_m.mul (measurable_traj_one' f (t + i))).aemeasurable.congr
    (hgp_ae.mono fun ω hω ↦ by dsimp only [Pi.mul_apply]; rw [hω])

/-- `AEStronglyMeasurable` for `discountProd M ω t (t + i) • f (ω (t + i))` taking values in an
arbitrary normed real vector space `E`, using countable marginals to ensure separable range. -/
theorem aestronglyMeasurable_discountProd_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : NVMDP S A} {t : ℕ} {μ : Measure (TrajSpace S A)} (hμ : HasCountableMarginalsFrom t μ)
    (f : S × A → E) (i : ℕ) :
    AEStronglyMeasurable
      (fun ω : TrajSpace S A ↦ discountProd M ω t (t + i) • f (ω (t + i))) μ := by
  classical
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨C, hC_cnt, hC_ae⟩ := (hasCountableMarginalsFrom_iff.1 hμ) i
  obtain ⟨gp, hgp_m, hgp_ae⟩ := hμ.exists_measurable_ae_discountProd M i
  let fC : TrajSpace S A → E := fun ω ↦ if ω (t + i) ∈ C then f (ω (t + i)) else 0
  have hfC_meas : Measurable fC := by
    intro s _
    let P : Set (S × A) := {u ∈ C | f u ∈ s}
    have hpre : fC ⁻¹' s =
        (⋃ u ∈ P, {ω : TrajSpace S A | ω (t + i) ∈ ({u} : Set (S × A))}) ∪
          (if (0 : E) ∈ s then {ω : TrajSpace S A | ω (t + i) ∈ C}ᶜ else ∅) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff, fC, P]
      by_cases h : ω (t + i) ∈ C
      · simp only [h, ↓reduceIte]
        exact ⟨fun hs ↦ Or.inl ⟨ω (t + i), ⟨h, hs⟩, rfl⟩,
          fun hOr ↦ hOr.elim (fun ⟨_, ⟨_, hus⟩, hu⟩ ↦ hu ▸ hus)
            (fun hR ↦ by split_ifs at hR <;> simp_all)⟩
      · simp only [h, ↓reduceIte]; split_ifs with h0 <;> simp_all
    rw [hpre]
    refine (MeasurableSet.biUnion (hC_cnt.mono fun _ hu ↦ hu.1) fun u _ ↦
      measurableSet_traj_coord (t + i) {u}).union ?_
    split_ifs
    · exact (measurableSet_traj_coord (t + i) C).compl
    · exact MeasurableSet.empty
  have hfC_sep : TopologicalSpace.IsSeparable (Set.range fC) := by
    refine ((hC_cnt.image f).insert (0 : E)).mono (fun y hy ↦ ?_) |>.isSeparable
    rcases hy with ⟨ω, rfl⟩
    dsimp only [fC]
    split_ifs with hω
    · exact Set.mem_insert_of_mem _ ⟨ω (t + i), hω, rfl⟩
    · exact Set.mem_insert _ _
  have hfC_sm : StronglyMeasurable fC :=
    stronglyMeasurable_iff_measurable_separable.2 ⟨hfC_meas, hfC_sep⟩
  refine (hgp_m.stronglyMeasurable.smul hfC_sm).aestronglyMeasurable.congr ?_
  filter_upwards [hgp_ae, hC_ae] with ω hω₁ hω₂
  change gp ω • fC ω = discountProd M ω t (t + i) • f (ω (t + i))
  simp [fC, hω₁, hω₂]

/-- Domination of `discountProd` by `maxDiscountProd` under `HasBoundedDiscountSum`. -/
theorem discountProd_le_maxDiscountProd' {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (traj : ℕ → S × A) (t k : ℕ) :
    discountProd M traj t k ≤ maxDiscountProd M t k := by
  have hΓ_spec := Classical.choose_spec hΓ
  refine discountProd_le_maxDiscountProd hγ (fun j ↦ ⟨Classical.choose hΓ, ?_⟩) traj t k
  rintro _ ⟨p, rfl⟩
  let tr : ℕ → S × A := fun n ↦ if n ≤ j then (p.1, p.2.1) else (p.2.2, p.2.1)
  have h1 := (hΓ_spec.2 tr j).1.sum_le_tsum (Finset.range 2)
    (fun m _ ↦ discountProd_nonneg hγ tr j (j + m))
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
  have h1' : discountProd M tr j (j + 1) = M.discount j p.1 p.2.1 p.2.2 := by
    rw [discountProd_succ_left]; simp [tr]
  simp only [Nat.add_zero, discountProd_of_le M tr le_rfl, h1'] at h1
  linarith [h1.trans (hΓ_spec.2 tr j).2]

/-- Pointwise upper bound `discountProd M traj t (t + i) ≤ Classical.choose hΓ`. -/
theorem discountProd_le_of_boundedDiscountSum' {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (traj : ℕ → S × A) (t i : ℕ) :
    discountProd M traj t (t + i) ≤ Classical.choose hΓ :=
  (((Classical.choose_spec hΓ).2 traj t).1.le_tsum i
    (fun k _ ↦ discountProd_nonneg hγ traj t (t + k))).trans
    ((Classical.choose_spec hΓ).2 traj t).2

/-- Integrability of `discountProd M ω t (t + i) * g ω` for bounded `AEMeasurable` `g`. -/
theorem integrable_of_discountProd_mul_bound' {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    {t : ℕ} {μ : Measure (TrajSpace S A)} [IsProbabilityMeasure μ]
    (hμ : HasCountableMarginalsFrom t μ) {g : TrajSpace S A → ℝ} (hg_ae : AEMeasurable g μ)
    {C : ℝ} (hg_bound : ∀ ω : TrajSpace S A, |g ω| ≤ C) (i : ℕ) :
    Integrable (fun ω : TrajSpace S A ↦ discountProd M ω t (t + i) * g ω) μ :=
  Integrable.of_bound ((hμ.exists_measurable_ae_discountProd M i).choose_spec.1.aemeasurable.congr
      (hμ.exists_measurable_ae_discountProd M i).choose_spec.2 |>.mul hg_ae).aestronglyMeasurable
    (Classical.choose hΓ * C) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (discountProd_nonneg hγ ω t (t + i))]
      exact mul_le_mul (discountProd_le_of_boundedDiscountSum' hγ hΓ ω t i) (hg_bound ω)
        (abs_nonneg _) (Classical.choose_spec hΓ).1.le)

/-- Trajectory integrability of `discountProd M ω t (t + i) * g (ω (t + i))` for bounded `g`. -/
theorem integrable_traj_discountProd {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t i : ℕ) (s : S) (g : S × A → ℝ) {C : ℝ} (hg : ∀ u, |g u| ≤ C) :
    Integrable (fun ω : TrajSpace S A ↦ discountProd M ω t (t + i) * g (ω (t + i)))
      (trajMeasureFromState M π t s) :=
  integrable_of_discountProd_mul_bound' hγ hΓ
    (hasCountableMarginalsFrom_trajMeasureFromState M π t s)
    (measurable_traj_one' g (t + i)).aemeasurable (fun _ ↦ hg _) i

/-- Finiteness of the total `lintegral` sum `∑' i, ∫⁻ ω, ‖discountProd * f i ω‖ₑ ∂μ` for uniformly
bounded `f`. -/
theorem tsum_lintegral_discountProd_mul_ne_top' {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    {t : ℕ} {μ : Measure (TrajSpace S A)} [IsProbabilityMeasure μ]
    (hμ : HasCountableMarginalsFrom t μ) (f : ℕ → TrajSpace S A → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf_bound : ∀ i (ω : TrajSpace S A), |f i ω| ≤ C) :
    (∑' i : ℕ, ∫⁻ ω, ‖discountProd M ω t (t + i) * f i ω‖ₑ ∂μ) ≠ ⊤ := by
  let Γ_B := Classical.choose hΓ; have hΓ_spec := Classical.choose_spec hΓ
  let g : ℕ → TrajSpace S A → ℝ≥0∞ := fun i ω ↦ ENNReal.ofReal (discountProd M ω t (t + i) * C)
  have hsum_le : (∑' i : ℕ, ∫⁻ ω, ‖discountProd M ω t (t + i) * f i ω‖ₑ ∂μ) ≤
      ∑' i : ℕ, ∫⁻ ω, g i ω ∂μ :=
    tsum_le_tsum fun i ↦ lintegral_mono fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (discountProd_nonneg hγ ω t (t + i))]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hf_bound i ω) (discountProd_nonneg hγ ω t (t + i)))
  have hg_ae (i : ℕ) : AEMeasurable (g i) μ := by
    obtain ⟨gp, hgp_meas, hgp_ae⟩ := hμ.exists_measurable_ae_discountProd M i
    refine ((hgp_meas.mul (measurable_const (a := C))).ennreal_ofReal).aemeasurable.congr ?_
    filter_upwards [hgp_ae] with ω hω; simp [g, hω]
  rw [(lintegral_tsum hg_ae).symm] at hsum_le
  have hpt : ∀ ω : TrajSpace S A, (∑' i : ℕ, g i ω) ≤ ENNReal.ofReal (Γ_B * C) := fun ω ↦ by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun i ↦ mul_nonneg (discountProd_nonneg hγ ω t (t + i)) hC)
      ((hΓ_spec.2 ω t).1.mul_right C), tsum_mul_right]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hΓ_spec.2 ω t).2 hC)
  exact ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := Γ_B * C))
    (hsum_le.trans ((lintegral_mono hpt).trans (by simp)))

/-- Summability of expectations `∫ ω, discountProd M ω t (t + i) * f i ω ∂μ` for uniformly
bounded `f`. -/
theorem summable_integral_discountProd_mul' {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    {t : ℕ} {μ : Measure (TrajSpace S A)} [IsProbabilityMeasure μ]
    (hμ : HasCountableMarginalsFrom t μ) {f : ℕ → TrajSpace S A → ℝ}
    (hf_ae : ∀ i, AEMeasurable (f i) μ) {C : ℝ} (hC : 0 ≤ C)
    (hf_bound : ∀ i (ω : TrajSpace S A), |f i ω| ≤ C) :
    Summable (fun i : ℕ ↦ ∫ ω, discountProd M ω t (t + i) * f i ω ∂μ) := by
  have hint (i : ℕ) := integrable_of_discountProd_mul_bound' hγ hΓ hμ (hf_ae i) (hf_bound i) i
  have hnorm_sum : Summable (fun i : ℕ ↦ ∫ ω, ‖discountProd M ω t (t + i) * f i ω‖ ∂μ) := by
    simp_rw [integral_norm_eq_lintegral_eNorm (hint _).1]
    exact ENNReal.summable_toReal (tsum_lintegral_discountProd_mul_ne_top' hγ hΓ hμ f hC hf_bound)
  exact (hasSum_integral_of_summable_integral_norm hint hnorm_sum).summable

/-- Summability of trajectory expectations `∫ ω, discountProd M ω t (t + i) * f i (ω (t + i)) ∂μ`
for uniformly bounded `f : ℕ → S × A → ℝ`. -/
theorem summable_traj_discountProd {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) (f : ℕ → S × A → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i u, |f i u| ≤ C) :
    Summable (fun i : ℕ ↦ ∫ ω, discountProd M ω t (t + i) * f i (ω (t + i))
      ∂(trajMeasureFromState M π t s)) :=
  summable_integral_discountProd_mul' hγ hΓ
    (hasCountableMarginalsFrom_trajMeasureFromState M π t s)
    (fun i ↦ (measurable_traj_one' (f i) (t + i)).aemeasurable) hC (fun i _ ↦ hf i _)

/-- Fubini interchange for discounted trajectory expectations of uniformly bounded coordinate
functions. -/
theorem integral_tsum_traj_discountProd {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) (f : ℕ → S × A → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i u, |f i u| ≤ C) :
    ∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) * f i (ω (t + i)))
      ∂(trajMeasureFromState M π t s) =
      ∑' i : ℕ, ∫ ω, discountProd M ω t (t + i) * f i (ω (t + i))
        ∂(trajMeasureFromState M π t s) :=
  integral_tsum
    (fun i ↦ (integrable_traj_discountProd hγ hΓ π t i s (f i) (hf i)).1)
    (tsum_lintegral_discountProd_mul_ne_top' hγ hΓ
      (hasCountableMarginalsFrom_trajMeasureFromState M π t s)
      (fun i ω ↦ f i (ω (t + i))) hC (fun _ _ ↦ hf _ _))

/-- Evaluation of the initial coordinate expectation under `trajMeasureFromStateAction`. -/
theorem integral_oneStep_const_trajMeasureFromStateAction' (M : NVMDP S A) (π : Policy S A)
    (t : ℕ) (s : S) (a : A) {f : S × A → ℝ} {C : ℝ} (hf : ∀ u, |f u| ≤ C) :
    ∫ ω, f (ω t) ∂(trajMeasureFromStateAction M π t s a) = f (s, a) := by
  let Φ : (S × A) → (S × A) → TrajSpace S A → ℝ := fun u _ _ ↦ f u
  have hint : Integrable (fun ω : TrajSpace S A ↦ Φ (ω t) (ω (t + 1)) ω)
      (trajMeasureFromStateAction M π t s a) :=
    Integrable.of_bound (measurable_traj_one' f t).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hf (ω t))
  rw [integral_trajMeasureFromStateAction_oneStep M π t s a Φ (fun _ _ _ _ _ ↦ rfl) hint]
  simp only [Φ, integral_const, probReal_univ, one_smul]
  have hinner (s' : S) : (∑' a' : A, (M.transition t s a s').toReal *
      (π (t + 1) s' a').toReal * f (s, a)) = (M.transition t s a s').toReal * f (s, a) := by
    simp_rw [mul_right_comm _ ((π (t + 1) s') _).toReal _]
    rw [tsum_mul_left, pmf_tsum_toReal_eq_one'' (π (t + 1) s'), mul_one]
  simp_rw [hinner]; rw [tsum_mul_right, pmf_tsum_toReal_eq_one'' (M.transition t s a), one_mul]

/-- Evaluation of the initial state expectation under `trajMeasureFromState`. -/
theorem integral_oneStep_const_trajMeasureFromState (M : NVMDP S A) (π : Policy S A)
    (t : ℕ) (s : S) {f : S → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    ∫ ω, f (ω t).1 ∂(trajMeasureFromState M π t s) = f s := by
  have hint : Integrable (fun ω : TrajSpace S A ↦ f (ω t).1) (trajMeasureFromState M π t s) :=
    Integrable.of_bound (measurable_traj_one' (fun u ↦ f u.1) t).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hf (ω t).1)
  rw [integral_trajMeasureFromState M π t s hint]
  simp_rw [integral_oneStep_const_trajMeasureFromStateAction' M π t s _ (f := fun u ↦ f u.1)
    (fun u ↦ hf u.1)]
  rw [tsum_mul_right, pmf_tsum_toReal_eq_one'' (π t s), one_mul]

/-- Base step `i = 0` for `discountProd M ω t (t + i) * f (ω (t + i))` under
`trajMeasureFromState`. -/
theorem integral_discountProd_zero_trajMeasureFromState (M : NVMDP S A) (π : Policy S A)
    (t : ℕ) (s : S) (f : S × A → ℝ) {C : ℝ} (hf : ∀ u, |f u| ≤ C) :
    ∫ ω, discountProd M ω t (t + 0) * f (ω (t + 0)) ∂(trajMeasureFromState M π t s) =
      ∑' a : A, (π t s a).toReal * f (s, a) := by
  have hfn : (fun ω : TrajSpace S A ↦ discountProd M ω t (t + 0) * f (ω (t + 0))) =
      fun ω : TrajSpace S A ↦ f (ω t) := funext fun ω : TrajSpace S A ↦ by
    simp only [Nat.add_zero]; rw [discountProd_of_le M (↑ω) le_rfl, one_mul]
  rw [hfn, integral_trajMeasureFromState M π t s (Integrable.of_bound
    (measurable_traj_one' f t).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hf (ω t)))]
  exact tsum_congr fun a ↦ congrArg ((π t s a).toReal * ·)
    (integral_oneStep_const_trajMeasureFromStateAction' M π t s a hf)

/-- One-step Markov disintegration of `discountProd M ω t (t + (i + 1)) * f (ω (t + (i + 1)))`
under `trajMeasureFromState`. -/
theorem integral_discountProd_succ_trajMeasureFromState {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (f : S × A → ℝ) {C : ℝ} (hf : ∀ u, |f u| ≤ C) (t i : ℕ) (s : S) :
    ∫ ω, discountProd M ω t (t + (i + 1)) * f (ω (t + (i + 1)))
      ∂(trajMeasureFromState M π t s) =
    ∑' a : A, (π t s a).toReal *
      ∑' s' : S, (M.transition t s a s').toReal * M.discount t s a s' *
        ∫ y, discountProd M y (t + 1) (t + 1 + i) * f (y (t + 1 + i))
          ∂(trajMeasureFromState M π (t + 1) s') := by
  rw [integral_trajMeasureFromState M π t s (integrable_traj_discountProd hγ hΓ π t (i + 1) s f hf)]
  refine tsum_congr fun a ↦ ?_; congr 1
  have heq : t + (i + 1) = t + 1 + i := by omega
  let Φ : (S × A) → (S × A) → TrajSpace S A → ℝ := fun u v y ↦
    M.discount t u.1 u.2 v.1 * (discountProd M y (t + 1) (t + 1 + i) * f (y (t + 1 + i)))
  have hfn : (fun ω : TrajSpace S A ↦
      discountProd M ω t (t + (i + 1)) * f (ω (t + (i + 1)))) =
      fun ω : TrajSpace S A ↦ Φ (ω t) (ω (t + 1)) ω :=
    funext fun ω : TrajSpace S A ↦ by
      dsimp only [Φ]; rw [heq, discountProd_succ_split M (↑ω) (by omega), mul_assoc]
  have hint_sa : Integrable (fun ω : TrajSpace S A ↦ Φ (ω t) (ω (t + 1)) ω)
      (trajMeasureFromStateAction M π t s a) := by
    rw [← hfn]; exact integrable_of_discountProd_mul_bound' hγ hΓ
      (hasCountableMarginalsFrom_trajMeasureFromStateAction M π t s a)
      (measurable_traj_one' f (t + (i + 1))).aemeasurable (fun _ ↦ hf _) (i + 1)
  rw [hfn, integral_trajMeasureFromStateAction_oneStep M π t s a Φ (fun _ _ y₁ y₂ hy ↦ by
      dsimp only [Φ]
      rw [discountProd_congr M (fun j hj _ ↦ hy j hj), hy (t + 1 + i) (by omega)]) hint_sa]
  refine tsum_congr fun s' ↦ ?_
  have hinner : (∑' a' : A, (M.transition t s a s').toReal * (π (t + 1) s' a').toReal *
      ∫ y, Φ (s, a) (s', a') y ∂(trajMeasureFromStateAction M π (t + 1) s' a')) =
      (M.transition t s a s').toReal * M.discount t s a s' *
        ∑' a' : A, (π (t + 1) s' a').toReal *
          ∫ y, discountProd M y (t + 1) (t + 1 + i) * f (y (t + 1 + i))
            ∂(trajMeasureFromStateAction M π (t + 1) s' a') := by
    simp_rw [mul_assoc, ← tsum_mul_left]
    congr 1; ext a'; congr 1
    rw [show (fun y : TrajSpace S A ↦ Φ (s, a) (s', a') y) = fun y : TrajSpace S A ↦
      M.discount t s a s' * (discountProd M y (t + 1) (t + 1 + i) * f (y (t + 1 + i))) from rfl,
      integral_const_mul]; ring
  rw [hinner]; congr 2
  exact (integral_trajMeasureFromState M π (t + 1) s'
    (integrable_traj_discountProd hγ hΓ π (t + 1) i s' f hf)).symm

/-- Linearity and integrability of finite sums of integrable trajectory functions. -/
theorem integral_finset_sum_of_integrable' {ι : Type*} (s : Finset ι)
    {μ : Measure (TrajSpace S A)} {f : ι → TrajSpace S A → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun _ ↦ Finset.sum_insert ha]
    exact ⟨(hf a (Finset.mem_insert_self a s)).add hs_int,
      (integral_add (hf a (Finset.mem_insert_self a s)) hs_int).trans
        (by rw [hs_eq, Finset.sum_insert ha])⟩

/-- Conditioning on the state `(ω (t + i)).1` under `trajMeasureFromState M π t s` replaces
`g (t + i) (ω (t + i))` by its policy-weighted action sum when `g` is uniformly bounded. -/
theorem integral_action_sum_eq_integral_coord [Fintype A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (g : ℕ → S × A → ℝ) {B : ℝ} (hgB : ∀ k u, |g k u| ≤ B) (i : ℕ) :
    ∀ (t : ℕ) (s : S),
      ∫ ω, discountProd M ω t (t + i) *
        (∑ a' : A, (π (t + i) (ω (t + i)).1 a').toReal * g (t + i) ((ω (t + i)).1, a'))
        ∂(trajMeasureFromState M π t s) =
      ∫ ω, discountProd M ω t (t + i) * g (t + i) (ω (t + i))
        ∂(trajMeasureFromState M π t s) := by
  have hsum_bnd (k : ℕ) (u : S × A) :
      |∑ a' : A, (π k u.1 a').toReal * g k (u.1, a')| ≤ B :=
    pmf_abs_sum_mul_le' (π k u.1) fun a' ↦ hgB k (u.1, a')
  induction i with
  | zero =>
    intro t s
    have h1 := integral_discountProd_zero_trajMeasureFromState M π t s
      (fun u ↦ ∑ a' : A, (π t u.1 a').toReal * g t (u.1, a')) (fun u ↦ hsum_bnd t u)
    have h2 := integral_discountProd_zero_trajMeasureFromState M π t s (g t) (hgB t)
    simp only [Nat.add_zero] at h1 h2 ⊢
    rw [h1, h2, tsum_fintype, tsum_fintype, ← Finset.sum_mul, sum_pmf_toReal_eq_one'', one_mul]
  | succ i ih =>
    intro t s
    have heq : t + (i + 1) = t + i + 1 := by omega
    have h1 := integral_discountProd_succ_trajMeasureFromState hγ hΓ π
      (fun u : S × A ↦ ∑ a' : A, (π (t + i + 1) u.1 a').toReal * g (t + i + 1) (u.1, a'))
      (fun u ↦ hsum_bnd (t + i + 1) u) t i s
    have h2 := integral_discountProd_succ_trajMeasureFromState hγ hΓ π
      (fun u : S × A ↦ g (t + i + 1) u) (hgB (t + i + 1)) t i s
    rw [heq] at h1 h2 ⊢; rw [h1, h2]
    refine tsum_congr fun a ↦ ?_; congr 1; refine tsum_congr fun s' ↦ ?_; congr 1
    rw [← show t + 1 + i = t + i + 1 by omega]; exact ih (t + 1) s'

/-- Entrywise evaluation of `(policyMat π t).mulVec v`. -/
theorem policyMat_mulVec_apply [Fintype S] [Fintype A] [DecidableEq S]
    (π : Policy S A) (t : ℕ) (v : S × A → ℝ) (s : S) :
    ((policyMat π t).mulVec v) s = ∑ a : A, (π t s a).toReal * v (s, a) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Entrywise evaluation of `(stateStepMat M π t).mulVec v`. -/
theorem stateStepMat_mulVec_apply [Fintype S] [Fintype A] [DecidableEq S]
    (M : NVMDP S A) (π : Policy S A) (t : ℕ) (v : S → ℝ) (s : S) :
    ((stateStepMat M π t).mulVec v) s =
      ∑ a : A, (π t s a).toReal *
        ∑ s' : S, (M.transition t s a s').toReal * M.discount t s a s' * v s' := by
  simp_rw [Matrix.mulVec, dotProduct, stateStepMat_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ ↦ by ring

/-- Pointwise evaluation of a summable series of state vectors. -/
theorem tsum_vec_apply (f : ℕ → S → ℝ) (hf : Summable f) (s : S) :
    (∑' i : ℕ, f i) s = ∑' i : ℕ, f i s :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) s).map_tsum hf

/-! #### Weighted-Truncation Fubini Helpers -/

private lemma weighted_lintegral_enorm_le [Fintype A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) (g : ℕ → S × A → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ k x, ∑ a : A, (π (t + k) x a).toReal * |g (t + k) (x, a)| ≤ B) (k : ℕ) :
    ∫⁻ ω, ‖discountProd M ω t (t + k) * g (t + k) (ω (t + k))‖ₑ
      ∂(trajMeasureFromState M π t s) ≤
    ∫⁻ ω, ‖discountProd M ω t (t + k) * B‖ₑ ∂(trajMeasureFromState M π t s) := by
  let μ := trajMeasureFromState M π t s
  have hcm := hasCountableMarginalsFrom_trajMeasureFromState M π t s
  let gN : ℕ → S × A → ℝ := fun N u ↦ if |g (t + k) u| ≤ (N : ℝ) then g (t + k) u else 0
  have hgN_bnd (N : ℕ) (u : S × A) : |gN N u| ≤ (N : ℝ) := by
    dsimp only [gN]; split_ifs with h
    · exact h
    · simp
  have hgN_le_abs (N : ℕ) (u : S × A) : |gN N u| ≤ |g (t + k) u| := by
    dsimp only [gN]; split_ifs <;> simp
  let Φ : ℕ → TrajSpace S A → ℝ≥0∞ := fun N ω ↦
    ENNReal.ofReal (discountProd M ω t (t + k) * |gN N (ω (t + k))|)
  have hΦ_ae (N : ℕ) : AEMeasurable (Φ N) μ :=
    (aemeasurable_discountProd_mul' hcm (fun u ↦ |gN N u|) k).ennreal_ofReal
  have hΦ_mono : Monotone Φ := fun m n hmn ω ↦ by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (discountProd_nonneg hγ ω _ _))
    dsimp only [gN]; split_ifs with hm hn hn
    · exact le_rfl
    · exact absurd (hm.trans (Nat.cast_le.2 hmn)) hn
    · simp
    · simp
  have hΦ_sup : (fun ω : TrajSpace S A ↦
      ‖discountProd M ω t (t + k) * g (t + k) (ω (t + k))‖ₑ) = fun ω ↦ ⨆ N : ℕ, Φ N ω := by
    funext ω
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (discountProd_nonneg hγ ω t (t + k))]
    refine le_antisymm ?_ (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hgN_le_abs N _) (discountProd_nonneg hγ ω _ _)))
    obtain ⟨N, hN⟩ := exists_nat_ge |g (t + k) (ω (t + k))|
    refine le_iSup_of_le N (ENNReal.ofReal_le_ofReal ?_)
    simp [gN, hN]
  rw [hΦ_sup, lintegral_iSup' hΦ_ae (Filter.Eventually.of_forall fun ω m n hmn ↦ hΦ_mono hmn ω)]
  refine iSup_le fun N ↦ ?_
  have hint_N := integrable_traj_discountProd hγ hΓ π t k s (fun u ↦ |gN N u|)
    (fun u ↦ (abs_abs (gN N u)).trans_le (hgN_bnd N u))
  have hint_B := integrable_traj_discountProd hγ hΓ π t k s (fun _ ↦ B)
    (fun _ ↦ (abs_of_nonneg hB).le)
  have hsum_bnd (u : S × A) :
      abs (∑ a : A, (π (t + k) u.1 a).toReal * |gN N (u.1, a)|) ≤ B := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))]
    exact (Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_left (hgN_le_abs N (u.1, a)) ENNReal.toReal_nonneg).trans (hg k u.1)
  have hint_sum_N := integrable_traj_discountProd hγ hΓ π t k s
    (fun u ↦ ∑ a : A, (π (t + k) u.1 a).toReal * |gN N (u.1, a)|) hsum_bnd
  rw [← ofReal_integral_eq_lintegral_ofReal hint_N (Filter.Eventually.of_forall fun ω ↦
      mul_nonneg (discountProd_nonneg hγ ω _ _) (abs_nonneg _)),
    ← integral_action_sum_eq_integral_coord hγ hΓ π (fun _ u ↦ |gN N u|)
      (fun _ u ↦ (abs_abs (gN N u)).trans_le (hgN_bnd N u)) k t s]
  have hmono_int :
      (∫ ω, discountProd M ω t (t + k) *
        (∑ a : A, (π (t + k) (ω (t + k)).1 a).toReal * |gN N ((ω (t + k)).1, a)|) ∂μ) ≤
      ∫ ω, discountProd M ω t (t + k) * B ∂μ := by
    refine integral_mono hint_sum_N hint_B fun ω ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (discountProd_nonneg hγ ω t (t + k))
    exact (le_abs_self _).trans (hsum_bnd (ω (t + k)))
  refine (ENNReal.ofReal_le_ofReal hmono_int).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hint_B (Filter.Eventually.of_forall fun ω ↦
    mul_nonneg (discountProd_nonneg hγ ω _ _) hB)]
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (discountProd_nonneg hγ ω _ _),
    abs_of_nonneg hB]

/-- Finiteness of the total `lintegral` sum `∑' k, ∫⁻ ω, ‖discountProd * g‖ₑ ∂μ` when `g` only
satisfies a policy-weighted action-sum bound `∑ a, π_{t+k}(a|x) * |g_{t+k}(x, a)| ≤ B`. -/
theorem tsum_lintegral_discountProd_mul_ne_top_of_weighted_bound [Fintype A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) (g : ℕ → S × A → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ k x, ∑ a : A, (π (t + k) x a).toReal * |g (t + k) (x, a)| ≤ B) :
    (∑' k : ℕ, ∫⁻ ω, ‖discountProd M ω t (t + k) * g (t + k) (ω (t + k))‖ₑ
      ∂(trajMeasureFromState M π t s)) ≠ ⊤ := by
  have hle : (∑' k : ℕ, ∫⁻ ω, ‖discountProd M ω t (t + k) * g (t + k) (ω (t + k))‖ₑ
      ∂(trajMeasureFromState M π t s)) ≤
      ∑' k : ℕ, ∫⁻ ω, ‖discountProd M ω t (t + k) * B‖ₑ ∂(trajMeasureFromState M π t s) :=
    tsum_le_tsum fun k ↦ weighted_lintegral_enorm_le hγ hΓ π t s g hB hg k
  exact ne_top_of_le_ne_top
    (tsum_lintegral_discountProd_mul_ne_top' hγ hΓ
      (hasCountableMarginalsFrom_trajMeasureFromState M π t s) (fun _ _ ↦ B) hB
      fun _ _ ↦ (abs_of_nonneg hB).le) hle

/-- Single-step Bochner integrability under a policy-weighted action-sum bound. -/
theorem integrable_traj_discountProd_of_weighted_bound [Fintype A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t k : ℕ) (s : S) (g : ℕ → S × A → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ k x, ∑ a : A, (π (t + k) x a).toReal * |g (t + k) (x, a)| ≤ B) :
    Integrable (fun ω : TrajSpace S A ↦ discountProd M ω t (t + k) * g (t + k) (ω (t + k)))
      (trajMeasureFromState M π t s) := by
  let μ := trajMeasureFromState M π t s
  have hcm := hasCountableMarginalsFrom_trajMeasureFromState M π t s
  refine ⟨(aemeasurable_discountProd_mul' hcm (g (t + k)) k).aestronglyMeasurable, ?_⟩
  refine (weighted_lintegral_enorm_le hγ hΓ π t s g hB hg k).trans_lt ?_
  exact (integrable_traj_discountProd hγ hΓ π t k s (fun _ ↦ B)
    (fun _ ↦ (abs_of_nonneg hB).le)).2

/-- Term-by-term equality between `discountProd * g` and its policy-weighted action sum under a
uniform policy-weighted bound (proved via monotone truncation and dominated convergence). -/
theorem integral_discountProd_mul_eq_integral_action_sum_of_weighted_bound [Fintype A]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t k : ℕ) (s : S) (g : ℕ → S × A → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ k x, ∑ a : A, (π (t + k) x a).toReal * |g (t + k) (x, a)| ≤ B) :
    ∫ ω, discountProd M ω t (t + k) * g (t + k) (ω (t + k))
      ∂(trajMeasureFromState M π t s) =
    ∫ ω, discountProd M ω t (t + k) *
      (∑ a : A, (π (t + k) (ω (t + k)).1 a).toReal * g (t + k) ((ω (t + k)).1, a))
      ∂(trajMeasureFromState M π t s) := by
  let μ := trajMeasureFromState M π t s
  have hcm := hasCountableMarginalsFrom_trajMeasureFromState M π t s
  obtain ⟨Γ_B, hΓ0, hΓ_le⟩ := hΓ
  have hΓ' : HasBoundedDiscountSum M := ⟨Γ_B, hΓ0, hΓ_le⟩
  have hprod_Γ (tr : ℕ → S × A) (m : ℕ) : discountProd M tr t (t + m) ≤ Γ_B :=
    (((hΓ_le tr t).1).le_tsum m fun j _ ↦ discountProd_nonneg hγ tr t (t + j)).trans
      (hΓ_le tr t).2
  let gN : ℕ → S × A → ℝ := fun N u ↦ if |g (t + k) u| ≤ (N : ℝ) then g (t + k) u else 0
  have hgN_bnd (N : ℕ) (u : S × A) : |gN N u| ≤ (N : ℝ) := by
    dsimp only [gN]; split_ifs with h
    · exact h
    · simp
  have hgN_le_abs (N : ℕ) (u : S × A) : |gN N u| ≤ |g (t + k) u| := by
    dsimp only [gN]; split_ifs <;> simp
  have hsum_bnd (N : ℕ) (x : S) :
      |∑ a : A, (π (t + k) x a).toReal * gN N (x, a)| ≤ B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ ↦ ?_).trans (hg k x)
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hgN_le_abs N (x, a)) ENNReal.toReal_nonneg
  let bound : TrajSpace S A → ℝ := fun ω ↦ discountProd M ω t (t + k) * |g (t + k) (ω (t + k))|
  have hbound_int : Integrable bound μ := by
    refine ⟨(aemeasurable_discountProd_mul' hcm (fun u ↦ |g (t + k) u|) k).aestronglyMeasurable, ?_⟩
    have hhg_abs : ∀ m x, ∑ a : A, (π (t + m) x a).toReal * |(|g (t + m) (x, a)|)| ≤ B :=
      fun m x ↦ by simpa only [abs_abs] using hg m x
    refine (weighted_lintegral_enorm_le hγ hΓ' π t s (fun m u ↦ |g m u|) hB hhg_abs k).trans_lt ?_
    exact (integrable_traj_discountProd hγ hΓ' π t k s (fun _ ↦ B)
      (fun _ ↦ (abs_of_nonneg hB).le)).2
  let FL : ℕ → TrajSpace S A → ℝ := fun N ω ↦
    discountProd M ω t (t + k) *
      (∑ a : A, (π (t + k) (ω (t + k)).1 a).toReal * gN N ((ω (t + k)).1, a))
  let FR : ℕ → TrajSpace S A → ℝ := fun N ω ↦ discountProd M ω t (t + k) * gN N (ω (t + k))
  have hFL_FR (N : ℕ) : ∫ ω, FL N ω ∂μ = ∫ ω, FR N ω ∂μ :=
    integral_action_sum_eq_integral_coord hγ hΓ' π (fun _ u ↦ gN N u) (fun _ u ↦ hgN_bnd N u) k t s
  have htL := tendsto_integral_of_dominated_convergence (fun _ ↦ Γ_B * B)
    (fun N ↦ (integrable_traj_discountProd hγ hΓ' π t k s
      (fun u ↦ ∑ a : A, (π (t + k) u.1 a).toReal * gN N (u.1, a))
      (fun u ↦ hsum_bnd N u.1)).1)
    (integrable_const _)
    (fun N ↦ Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (discountProd_nonneg hγ ω _ _)]
      exact mul_le_mul (hprod_Γ ω k) (hsum_bnd N _) (abs_nonneg _) hΓ0.le)
    (Filter.Eventually.of_forall fun ω ↦ by
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge (∑ a : A, |g (t + k) ((ω (t + k)).1, a)|)
      refine tendsto_atTop_of_eventually_const (i₀ := N₀)
        (x := discountProd M ω t (t + k) *
          ∑ a : A, (π (t + k) (ω (t + k)).1 a).toReal * g (t + k) ((ω (t + k)).1, a))
        fun N hN ↦ ?_
      refine congrArg (discountProd M (↑ω) t (t + k) * ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
      have hle_a : |g (t + k) ((ω (t + k)).1, a)| ≤ (N : ℝ) :=
        (Finset.single_le_sum (fun b _ ↦ abs_nonneg _) (Finset.mem_univ a)).trans
          (hN₀.trans (Nat.cast_le.2 hN))
      simp [gN, hle_a])
  have htR := tendsto_integral_of_dominated_convergence bound
    (fun N ↦ (integrable_traj_discountProd hγ hΓ' π t k s (gN N) (hgN_bnd N)).1)
    hbound_int
    (fun N ↦ Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (discountProd_nonneg hγ ω _ _)]
      exact mul_le_mul_of_nonneg_left (hgN_le_abs N _) (discountProd_nonneg hγ ω _ _))
    (Filter.Eventually.of_forall fun ω ↦ by
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge |g (t + k) (ω (t + k))|
      refine tendsto_atTop_of_eventually_const (i₀ := N₀)
        (x := discountProd M ω t (t + k) * g (t + k) (ω (t + k))) fun N hN ↦ ?_
      change discountProd M ω t (t + k) *
        (if |g (t + k) (ω (t + k))| ≤ (N : ℝ) then g (t + k) (ω (t + k)) else 0) = _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hN₀.trans (Nat.cast_le.2 hN)) h])
  rw [show (fun N ↦ ∫ ω, FL N ω ∂μ) = fun N ↦ ∫ ω, FR N ω ∂μ from funext hFL_FR] at htL
  exact (tendsto_nhds_unique htL htR).symm

/-- `integral_tsum` interchange for `discountProd * g` under a policy-weighted action-sum bound.
-/
theorem integral_tsum_traj_discountProd_of_weighted_bound [Fintype A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) (g : ℕ → S × A → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ k x, ∑ a : A, (π (t + k) x a).toReal * |g (t + k) (x, a)| ≤ B) :
    ∫ ω, (∑' k : ℕ, discountProd M ω t (t + k) * g (t + k) (ω (t + k)))
      ∂(trajMeasureFromState M π t s) =
    ∑' k : ℕ, ∫ ω, discountProd M ω t (t + k) * g (t + k) (ω (t + k))
      ∂(trajMeasureFromState M π t s) :=
  integral_tsum
    (fun k ↦ (integrable_traj_discountProd_of_weighted_bound hγ hΓ π t k s g hB hg).1)
    (tsum_lintegral_discountProd_mul_ne_top_of_weighted_bound hγ hΓ π t s g hB hg)

/-- Combined Fubini and action-sum identity under a policy-weighted bound:
`∫ ω, ∑' k, discountProd M ω t (t + k) * g (t + k) (ω (t + k)) ∂μ =
 ∑' k, ∫ ω, discountProd M ω t (t + k) * ∑ a, (π (t + k) (ω (t + k)).1 a).toReal *
   g (t + k) ((ω (t + k)).1, a) ∂μ`. -/
theorem integral_tsum_traj_discountProd_eq_tsum_action_sum_of_weighted_bound [Fintype A]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) (g : ℕ → S × A → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ k x, ∑ a : A, (π (t + k) x a).toReal * |g (t + k) (x, a)| ≤ B) :
    ∫ ω, (∑' k : ℕ, discountProd M ω t (t + k) * g (t + k) (ω (t + k)))
      ∂(trajMeasureFromState M π t s) =
    ∑' k : ℕ, ∫ ω, discountProd M ω t (t + k) *
      (∑ a : A, (π (t + k) (ω (t + k)).1 a).toReal * g (t + k) ((ω (t + k)).1, a))
      ∂(trajMeasureFromState M π t s) := by
  rw [integral_tsum_traj_discountProd_of_weighted_bound hγ hΓ π t s g hB hg]
  exact tsum_congr fun k ↦
    integral_discountProd_mul_eq_integral_action_sum_of_weighted_bound hγ hΓ π t k s g hB hg

/-- Finiteness of `∑' k, ∫⁻ ω, ‖discountProd M ω t (t + k) • g (t + k) (ω (t + k))‖ₑ ∂μ` for
Banach-space-valued `g : ℕ → S × A → E` satisfying a policy-weighted norm bound. -/
theorem tsum_lintegral_discountProd_smul_ne_top_of_weighted_bound [Fintype A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) (g : ℕ → S × A → E) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ k x, ∑ a : A, (π (t + k) x a).toReal * ‖g (t + k) (x, a)‖ ≤ B) :
    (∑' k : ℕ, ∫⁻ ω, ‖discountProd M ω t (t + k) • g (t + k) (ω (t + k))‖ₑ
      ∂(trajMeasureFromState M π t s)) ≠ ⊤ := by
  have hg_norm : ∀ k x, ∑ a : A, (π (t + k) x a).toReal * |‖g (t + k) (x, a)‖| ≤ B :=
    fun k x ↦ by simpa only [abs_norm] using hg k x
  have heq (k : ℕ) (ω : TrajSpace S A) :
      ‖discountProd M ω t (t + k) • g (t + k) (ω (t + k))‖ₑ =
      ‖discountProd M ω t (t + k) * ‖g (t + k) (ω (t + k))‖‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, norm_smul,
      Real.norm_of_nonneg (discountProd_nonneg hγ ω t (t + k)),
      Real.norm_of_nonneg (mul_nonneg (discountProd_nonneg hγ ω t (t + k)) (norm_nonneg _))]
  simp_rw [heq]
  exact tsum_lintegral_discountProd_mul_ne_top_of_weighted_bound hγ hΓ π t s
    (fun k u ↦ ‖g k u‖) hB hg_norm

/-- Almost-everywhere summability and Bochner integrability of
`ω ↦ ∑' k : ℕ, discountProd M ω t (t + k) • g (t + k) (ω (t + k))` in a complete normed space `E`
under a policy-weighted norm bound. -/
theorem integrable_tsum_discountProd_smul_of_weighted_bound [Fintype A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (t : ℕ) (s : S) (g : ℕ → S × A → E) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ k x, ∑ a : A, (π (t + k) x a).toReal * ‖g (t + k) (x, a)‖ ≤ B) :
    (∀ᵐ ω ∂(trajMeasureFromState M π t s),
      Summable (fun k : ℕ ↦ discountProd M ω t (t + k) • g (t + k) (ω (t + k)))) ∧
    Integrable (fun ω : TrajSpace S A ↦
      ∑' k : ℕ, discountProd M ω t (t + k) • g (t + k) (ω (t + k)))
      (trajMeasureFromState M π t s) := by
  let μ := trajMeasureFromState M π t s
  have hcm := hasCountableMarginalsFrom_trajMeasureFromState M π t s
  let F : ℕ → TrajSpace S A → E := fun k ω ↦
    discountProd M ω t (t + k) • g (t + k) (ω (t + k))
  have hF_aesm (k : ℕ) : AEStronglyMeasurable (F k) μ :=
    aestronglyMeasurable_discountProd_smul hcm (g (t + k)) k
  have hF_enorm : (∑' k : ℕ, ∫⁻ ω, ‖F k ω‖ₑ ∂μ) ≠ ⊤ :=
    tsum_lintegral_discountProd_smul_ne_top_of_weighted_bound hγ hΓ π t s g hB hg
  have h_ae_sum_norm : ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ ‖F k ω‖) := by
    have hmeas_enorm (k : ℕ) : AEMeasurable (fun ω ↦ ‖F k ω‖ₑ) μ := (hF_aesm k).eNorm
    have hlt_top : ∫⁻ ω, ∑' k : ℕ, ‖F k ω‖ₑ ∂μ < ⊤ := by
      rw [lintegral_tsum hmeas_enorm, lt_top_iff_ne_top]; exact hF_enorm
    refine (ae_lt_top' (AEMeasurable.tsum hmeas_enorm) hlt_top.ne).mono fun ω hω ↦ ?_
    have hcoe : (∑' k : ℕ, (‖F k ω‖₊ : ℝ≥0∞)) ≠ ⊤ := by simpa only [eNorm_eq_nnNorm] using hω.ne
    exact NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hcoe)
  have h_ae_sum : ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ F k ω) :=
    h_ae_sum_norm.mono fun _ hω ↦ hω.of_norm
  refine ⟨h_ae_sum, ⟨?_, ?_⟩⟩
  · refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (fun N ↦ Finset.aestronglyMeasurable_sum (Finset.range N) fun k _ ↦ hF_aesm k) ?_
    filter_upwards [h_ae_sum] with ω hω
    simpa only [Finset.sum_apply] using hω.hasSum.tendsto_sum_nat
  · dsimp [HasFiniteIntegral]
    have hlt_top : ∫⁻ ω, ∑' k : ℕ, ‖F k ω‖ₑ ∂μ < ⊤ := by
      rw [lintegral_tsum (fun k ↦ (hF_aesm k).eNorm), lt_top_iff_ne_top]; exact hF_enorm
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlt_top
    filter_upwards [h_ae_sum_norm] with ω hω
    have hle : ‖∑' k : ℕ, F k ω‖ ≤ ∑' k : ℕ, ‖F k ω‖ := norm_tsum_le_tsum_norm hω
    have hcoe : (∑' k : ℕ, ‖F k ω‖ₑ) = ENNReal.ofReal (∑' k : ℕ, ‖F k ω‖) := by
      simp_rw [← ofReal_norm]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hω).symm
    rw [hcoe, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hle

end TrajectoryIntegralHelpers

/-! ### Section 1: Matrix-to-scalar trajectory rollout -/

section MatrixToScalarRollout

variable {S A : Type*}

/-- Generalized single-step matrix-to-scalar rollout identity:
for any state-action payoff `g : S × A → ℝ`, the discounted trajectory expectation at step `t + i`
equals `((∏_{j=t}^{t+i-1} L^π_{j+1}) Π^π_{t+i} g)_s`. -/
theorem integral_discountProd_mul_eq_stateStepProd_mulVec
    [Fintype S] [Fintype A] [DecidableEq S] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (g : S × A → ℝ) (i : ℕ) :
    ∀ (t : ℕ) (s : S),
      ∫ ω, discountProd M ω t (t + i) * g (ω (t + i)) ∂(trajMeasureFromState M π t s) =
        ((stateStepProd M π t (t + i)).mulVec ((policyMat π (t + i)).mulVec g)) s := by
  let B : ℝ := ∑ u : S × A, |g u|
  have hgB : ∀ u : S × A, |g u| ≤ B := fun u ↦
    Finset.single_le_sum (fun v _ ↦ abs_nonneg (g v)) (Finset.mem_univ u)
  induction i with
  | zero =>
    intro t s
    rw [integral_discountProd_zero_trajMeasureFromState M π t s g hgB, tsum_fintype,
      Nat.add_zero, stateStepProd_self, Matrix.one_mulVec, policyMat_mulVec_apply]
  | succ i ih =>
    intro t s
    have heq : t + (i + 1) = t + 1 + i := by omega
    rw [integral_discountProd_succ_trajMeasureFromState hγ hΓ π g hgB t i s, tsum_fintype]
    simp_rw [tsum_fintype, ih (t + 1)]
    rw [heq, stateStepProd_succ_split M π (by omega : t < t + 1 + i),
      ← Matrix.mulVec_mulVec, stateStepMat_mulVec_apply]

/-- Finite-horizon matrix-to-scalar rollout identity for an arbitrary payoff sequence
`f : ℕ → S × A → ℝ`. -/
theorem sum_range_stateStepProd_mulVec_eq_integral
    [Fintype S] [Fintype A] [DecidableEq S] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (f : ℕ → S × A → ℝ) (t m : ℕ) (s : S) :
    (∑ i ∈ Finset.range m,
      ((stateStepProd M π t (t + i)).mulVec ((policyMat π (t + i)).mulVec (f (t + i)))) s) =
      ∫ ω, (∑ i ∈ Finset.range m, discountProd M ω t (t + i) * f (t + i) (ω (t + i)))
        ∂(trajMeasureFromState M π t s) := by
  rw [(integral_finset_sum_of_integrable' (Finset.range m) fun i _ ↦
    integrable_traj_discountProd hγ hΓ π t i s (f (t + i)) fun _ ↦
      Finset.single_le_sum (fun v _ ↦ abs_nonneg (f (t + i) v)) (Finset.mem_univ _)).2]
  exact Finset.sum_congr rfl fun i _ ↦
    (integral_discountProd_mul_eq_stateStepProd_mulVec hγ hΓ π (f (t + i)) i t s).symm

/-- Infinite-horizon matrix-to-scalar rollout identity:
for any uniformly bounded sequence `f : ℕ → S × A → ℝ`,
`∑' i, ((∏_{j=t}^{t+i-1} L^π_{j+1}) Π^π_{t+i} f_{t+i})_s =
E^π[∑' i, Γ^τ_{t, t+i} f_{t+i}(s_{t+i}, a_{t+i}) | s_t = s]`. -/
theorem tsum_stateStepProd_mulVec_eq_integral
    [Fintype S] [Fintype A] [DecidableEq S] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hΓ : HasBoundedDiscountSum M)
    (π : Policy S A) (f : ℕ → S × A → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i u, |f i u| ≤ B) (t : ℕ) (s : S) :
    (∑' i : ℕ,
      ((stateStepProd M π t (t + i)).mulVec ((policyMat π (t + i)).mulVec (f (t + i)))) s) =
      ∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) * f (t + i) (ω (t + i)))
        ∂(trajMeasureFromState M π t s) := by
  rw [integral_tsum_traj_discountProd hγ hΓ π t s (fun i ↦ f (t + i)) hB (fun i _ ↦ hf _ _)]
  exact tsum_congr fun i ↦
    (integral_discountProd_mul_eq_stateStepProd_mulVec hγ hΓ π (f (t + i)) i t s).symm

end MatrixToScalarRollout

/-! ### Section 2: Performance Difference Lemma (Lemma 4.2) -/

section PerformanceDifference

variable {S A : Type*}

private lemma integral_telescoping_stateValue_step {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π π' : Policy S A) (t i : ℕ) (s : S) :
    (∫ ω, discountProd M ω t (t + i) * stateValue M π (t + i) (ω (t + i)).1
      ∂(trajMeasureFromState M π' t s)) -
    (∫ ω, discountProd M ω t (t + (i + 1)) * stateValue M π (t + (i + 1)) (ω (t + (i + 1))).1
      ∂(trajMeasureFromState M π' t s)) =
    ∫ ω, discountProd M ω t (t + i) *
      (avgReward M (t + i) (ω (t + i)).1 (ω (t + i)).2 -
        advantage M π (t + i) (ω (t + i)).1 (ω (t + i)).2)
      ∂(trajMeasureFromState M π' t s) := by
  obtain ⟨R_B, hR, hr_le⟩ := hr; obtain ⟨Γ_B, hΓ0, hΓ_le⟩ := hΓ
  have hΓ' : HasBoundedDiscountSum M := ⟨Γ_B, hΓ0, hΓ_le⟩
  have hsv_bnd := abs_stateValue_le hγ hR.le hr_le
    (fun tr n ↦ (hΓ_le tr n).1) (fun tr n ↦ (hΓ_le tr n).2) π
  have hq_bnd := abs_actionValue_le hγ hR.le hr_le
    (fun tr n ↦ (hΓ_le tr n).1) (fun tr n ↦ (hΓ_le tr n).2) π
  have hq_sub_bnd (k : ℕ) (u : S × A) :
      |actionValue M π k u.1 u.2 - avgReward M k u.1 u.2| ≤ Γ_B * R_B + R_B :=
    (abs_sub _ _).trans (add_le_add (hq_bnd _ _ _) (abs_avgReward_le hr_le _ _ _))
  have hsplit (t' i' : ℕ) (s' : S) :
      (∫ ω, discountProd M ω t' (t' + i') *
        (avgReward M (t' + i') (ω (t' + i')).1 (ω (t' + i')).2 -
          advantage M π (t' + i') (ω (t' + i')).1 (ω (t' + i')).2)
        ∂(trajMeasureFromState M π' t' s')) =
      (∫ ω, discountProd M ω t' (t' + i') * stateValue M π (t' + i') (ω (t' + i')).1
        ∂(trajMeasureFromState M π' t' s')) -
      ∫ ω, discountProd M ω t' (t' + i') *
        (actionValue M π (t' + i') (ω (t' + i')).1 (ω (t' + i')).2 -
          avgReward M (t' + i') (ω (t' + i')).1 (ω (t' + i')).2)
        ∂(trajMeasureFromState M π' t' s') := by
    rw [show (fun ω : TrajSpace S A ↦ discountProd M ω t' (t' + i') *
        (avgReward M (t' + i') (ω (t' + i')).1 (ω (t' + i')).2 -
          advantage M π (t' + i') (ω (t' + i')).1 (ω (t' + i')).2)) =
        fun ω : TrajSpace S A ↦ discountProd M ω t' (t' + i') *
          stateValue M π (t' + i') (ω (t' + i')).1 -
          discountProd M ω t' (t' + i') *
            (actionValue M π (t' + i') (ω (t' + i')).1 (ω (t' + i')).2 -
              avgReward M (t' + i') (ω (t' + i')).1 (ω (t' + i')).2) from
      funext fun _ ↦ by rw [advantage_apply]; ring,
      integral_sub (integrable_traj_discountProd hγ hΓ' π' t' i' s' _ (fun _ ↦ hsv_bnd _ _))
        (integrable_traj_discountProd hγ hΓ' π' t' i' s' _ (hq_sub_bnd _))]
  induction i generalizing t s with
  | zero =>
    rw [hsplit t 0 s]; congr 1
    have hsucc := integral_discountProd_succ_trajMeasureFromState hγ hΓ' π'
      (fun u : S × A ↦ stateValue M π (t + (0 + 1)) u.1) (fun u ↦ hsv_bnd _ u.1) t 0 s
    have hzero := integral_discountProd_zero_trajMeasureFromState M π' t s
      (fun u : S × A ↦ actionValue M π t u.1 u.2 - avgReward M t u.1 u.2) (hq_sub_bnd t)
    simp only [Nat.add_zero] at hzero ⊢; rw [hsucc, hzero]
    refine tsum_congr fun a₀ ↦ ?_; congr 1
    rw [actionValue_eq_avgReward_add hγ ⟨R_B, hR, hr_le⟩ hΓ' π t s a₀, add_sub_cancel_left]
    refine tsum_congr fun s' ↦
      congrArg ((M.transition t s a₀ s').toReal * M.discount t s a₀ s' * ·) ?_
    rw [show (fun y : TrajSpace S A ↦ discountProd M y (t + 1) (t + 1 + 0) *
        stateValue M π (t + (0 + 1)) (y (t + 1 + 0)).1) =
        fun y : TrajSpace S A ↦ stateValue M π (t + 1) (y (t + 1)).1 from
      funext fun y : TrajSpace S A ↦ by
        simp only [Nat.add_zero]; rw [discountProd_of_le M (↑y) le_rfl, one_mul],
      integral_oneStep_const_trajMeasureFromState M π' (t + 1) s' (hsv_bnd (t + 1))]
  | succ i ih =>
    rw [hsplit t (i + 1) s]; congr 1
    have h1 := integral_discountProd_succ_trajMeasureFromState hγ hΓ' π'
      (fun u : S × A ↦ stateValue M π (t + (i + 1 + 1)) u.1) (fun u ↦ hsv_bnd _ u.1) t (i + 1) s
    have h2 := integral_discountProd_succ_trajMeasureFromState hγ hΓ' π'
      (fun u : S × A ↦ actionValue M π (t + (i + 1)) u.1 u.2 -
        avgReward M (t + (i + 1)) u.1 u.2) (hq_sub_bnd _) t i s
    rw [h1, h2]; refine tsum_congr fun a₀ ↦ ?_; congr 1; refine tsum_congr fun s' ↦ ?_; congr 1
    rw [show t + (i + 1 + 1) = t + 1 + (i + 1) by omega, show t + (i + 1) = t + 1 + i by omega]
    have h_ih := ih (t + 1) s'; rw [hsplit (t + 1) i s'] at h_ih; linarith

/-- **Lemma 4.2 (`\label{thm:prfm-diff-lemma-nvmdp}`, Scalar Series Form)**:
$V^{\pi'}_t(s) - V^\pi_t(s) = \sum_{i=0}^\infty \mathbb{E}^{\pi'}[\Gamma^\tau_{t, t+i}
A^\pi_{t+i}(s_{t+i}, a_{t+i}) \mid s_t = s]$. -/
theorem performanceDifference_eq_tsum_integral {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (hvan : HasVanishingDiscountProd M) (π π' : Policy S A) (t : ℕ) (s : S) :
    stateValue M π' t s - stateValue M π t s =
      ∑' i : ℕ, ∫ ω, discountProd M ω t (t + i) *
        advantage M π (t + i) (ω (t + i)).1 (ω (t + i)).2
        ∂(trajMeasureFromState M π' t s) := by
  obtain ⟨R_B, hR, hr_le⟩ := hr; obtain ⟨Γ_B, hΓ0, hΓ_le⟩ := hΓ
  have hΓ' : HasBoundedDiscountSum M := ⟨Γ_B, hΓ0, hΓ_le⟩
  have hsv_bnd := abs_stateValue_le hγ hR.le hr_le
    (fun tr n ↦ (hΓ_le tr n).1) (fun tr n ↦ (hΓ_le tr n).2) π
  have hadv_bnd := abs_advantage_le hγ hR.le hr_le
    (fun tr n ↦ (hΓ_le tr n).1) (fun tr n ↦ (hΓ_le tr n).2) π
  have havg_V : stateValue M π' t s =
      ∑' i : ℕ, ∫ ω, discountProd M ω t (t + i) *
        avgReward M (t + i) (ω (t + i)).1 (ω (t + i)).2
        ∂(trajMeasureFromState M π' t s) := by
    rw [stateValue_eq_integral_avgReward hγ ⟨R_B, hR, hr_le⟩ hΓ' π' t s,
      integral_tsum_traj_discountProd hγ hΓ' π' t s
        (fun i u ↦ avgReward M (t + i) u.1 u.2) hR.le (fun _ _ ↦ abs_avgReward_le hr_le _ _ _)]
  let V_disc (i : ℕ) : ℝ :=
    ∫ ω, discountProd M ω t (t + i) * stateValue M π (t + i) (ω (t + i)).1
      ∂(trajMeasureFromState M π' t s)
  let b_term (i : ℕ) : ℝ := V_disc i - V_disc (i + 1)
  have hb_partial (m : ℕ) : ∑ i ∈ Finset.range m, b_term i = stateValue M π t s - V_disc m := by
    rw [Finset.sum_range_sub' V_disc m]; refine congrArg (· - V_disc m) ?_
    dsimp only [V_disc]
    rw [show (fun ω : TrajSpace S A ↦
          discountProd M ω t (t + 0) * stateValue M π (t + 0) (ω (t + 0)).1) =
        fun ω : TrajSpace S A ↦ stateValue M π t (ω t).1 from
      funext fun ω : TrajSpace S A ↦ by
        simp only [Nat.add_zero]; rw [discountProd_of_le M (↑ω) le_rfl, one_mul],
      integral_oneStep_const_trajMeasureFromState M π' t s (hsv_bnd t)]
  have hb_rem_tendsto : Tendsto V_disc atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have hv_shift : Tendsto (fun m : ℕ ↦ maxDiscountProd M t (t + m)) atTop (𝓝 0) := by
      rw [show (fun m : ℕ ↦ maxDiscountProd M t (t + m)) = fun m ↦ maxDiscountProd M t (m + t) from
        funext fun m ↦ by rw [Nat.add_comm]]
      exact (hasVanishingDiscountProd_iff.1 hvan t).comp (tendsto_add_atTop_nat t)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hv_shift.mul_const (Γ_B * R_B)) (fun _ ↦ norm_nonneg _) fun m ↦ by
        rw [Real.norm_eq_abs]; refine abs_integral_le_of_bound' fun ω ↦ ?_
        rw [abs_mul, abs_of_nonneg (discountProd_nonneg hγ ω t (t + m))]
        exact mul_le_mul (discountProd_le_maxDiscountProd' hγ hΓ' ω t (t + m))
          (hsv_bnd (t + m) _) (abs_nonneg _) (maxDiscountProd_nonneg hγ t (t + m))
  have hb_summable : Summable b_term := by
    rw [show b_term = fun i : ℕ ↦ ∫ ω, discountProd M ω t (t + i) *
        (avgReward M (t + i) (ω (t + i)).1 (ω (t + i)).2 -
          advantage M π (t + i) (ω (t + i)).1 (ω (t + i)).2)
        ∂(trajMeasureFromState M π' t s) from
      funext fun i ↦ integral_telescoping_stateValue_step hγ ⟨R_B, hR, hr_le⟩ hΓ' π π' t i s]
    exact summable_traj_discountProd hγ hΓ' π' t s _ (by positivity) fun i _ ↦
      (abs_sub _ _).trans (add_le_add (abs_avgReward_le hr_le _ _ _) (hadv_bnd _ _ _))
  have hb_tsum : ∑' i : ℕ, b_term i = stateValue M π t s :=
    tendsto_nhds_unique hb_summable.hasSum.tendsto_sum_nat
      (by simp_rw [hb_partial]; simpa using tendsto_const_nhds.sub hb_rem_tendsto)
  have ha_sum := summable_traj_discountProd hγ hΓ' π' t s
    (fun i u ↦ avgReward M (t + i) u.1 u.2) hR.le (fun _ _ ↦ abs_avgReward_le hr_le _ _ _)
  rw [havg_V, ← hb_tsum, ← ha_sum.tsum_sub hb_summable]
  refine tsum_congr fun i ↦ ?_; dsimp only [b_term]
  rw [integral_telescoping_stateValue_step hγ ⟨R_B, hR, hr_le⟩ hΓ' π π' t i s,
    ← integral_sub
      (integrable_traj_discountProd hγ hΓ' π' t i s _ (fun _ ↦ abs_avgReward_le hr_le _ _ _))
      (integrable_traj_discountProd hγ hΓ' π' t i s _ fun _ ↦
        (abs_sub _ _).trans (add_le_add (abs_avgReward_le hr_le _ _ _) (hadv_bnd _ _ _)))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- **Lemma 4.2**:
$V^{\pi'}_t(s) - V^\pi_t(s) = \mathbb{E}^{\pi'}[\sum_{i=t}^\infty \Gamma^\tau_{t, i}
A^\pi_i(s_i, a_i) \mid s_t = s]$. -/
theorem performanceDifference_eq_integral_advantage {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (hvan : HasVanishingDiscountProd M) (π π' : Policy S A) (t : ℕ) (s : S) :
    stateValue M π' t s - stateValue M π t s =
      ∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) *
        advantage M π (t + i) (ω (t + i)).1 (ω (t + i)).2)
        ∂(trajMeasureFromState M π' t s) := by
  obtain ⟨R_B, hR, hr_le⟩ := hr; obtain ⟨Γ_B, hΓ0, hΓ_le⟩ := hΓ
  have hadv_bnd := abs_advantage_le hγ hR.le hr_le
    (fun tr n ↦ (hΓ_le tr n).1) (fun tr n ↦ (hΓ_le tr n).2) π
  rw [performanceDifference_eq_tsum_integral hγ ⟨R_B, hR, hr_le⟩ ⟨Γ_B, hΓ0, hΓ_le⟩ hvan π π' t s,
    integral_tsum_traj_discountProd hγ ⟨Γ_B, hΓ0, hΓ_le⟩ π' t s
      (fun i u ↦ advantage M π (t + i) u.1 u.2) (by positivity) (fun _ _ ↦ hadv_bnd _ _ _)]

/-- One-step matrix performance-difference recursion:
$\bm{V}^{\pi'}_t - \bm{V}^\pi_t = \bm{\Pi}^{\pi'}_t \bm{A}^\pi_t +
\bm{L}^{\pi'}_{t+1} (\bm{V}^{\pi'}_{t+1} - \bm{V}^\pi_{t+1})$. -/
theorem stateValueVec_sub_selfiter [Fintype S] [Fintype A] [DecidableEq S] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π π' : Policy S A) (t : ℕ) :
    stateValueVec M π' t - stateValueVec M π t =
      (policyMat π' t).mulVec (advantageVec M π t) +
      (stateStepMat M π' t).mulVec (stateValueVec M π' (t + 1) - stateValueVec M π (t + 1)) := by
  have h1 : (policyMat π' t).mulVec (advantageVec M π t) =
      (policyMat π' t).mulVec (actionValueVec M π t) - stateValueVec M π t := by
    rw [advantageVec_eq_sub_stateLiftMat_mul, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      policyMat_mul_stateLiftMat, Matrix.one_mulVec]
  have h2 : (stateStepMat M π' t).mulVec (stateValueVec M π' (t + 1) - stateValueVec M π (t + 1)) =
      stateValueVec M π' t - (policyMat π' t).mulVec (actionValueVec M π t) := by
    rw [Matrix.mulVec_sub,
      show (stateStepMat M π' t).mulVec (stateValueVec M π' (t + 1)) =
        stateValueVec M π' t - (policyMat π' t).mulVec (avgRewardVec M t) from
        eq_sub_of_add_eq' (stateValueVec_selfiter hγ hr hΓ π' t).symm,
      stateStepMat_def, ← Matrix.mulVec_mulVec,
      show (stateDiscountMat M t).mulVec (stateValueVec M π (t + 1)) =
        actionValueVec M π t - avgRewardVec M t from
        eq_sub_of_add_eq' (actionValueVec_eq_add_stateDiscountMat_mul hγ hr hΓ π t).symm,
      Matrix.mulVec_sub]; abel
  rw [h1, h2]; abel

/-- Finite-horizon $m$-step matrix performance-difference unrolling. -/
theorem stateValueVec_sub_eq_sum_range_add [Fintype S] [Fintype A] [DecidableEq S] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (π π' : Policy S A) (t m : ℕ) :
    stateValueVec M π' t - stateValueVec M π t =
      (∑ i ∈ Finset.range m,
        (stateStepProd M π' t (t + i)).mulVec
          ((policyMat π' (t + i)).mulVec (advantageVec M π (t + i)))) +
      (stateStepProd M π' t (t + m)).mulVec
        (stateValueVec M π' (t + m) - stateValueVec M π (t + m)) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ', add_comm (∑ _ ∈ Finset.range m, _), add_assoc,
      stateValueVec_sub_selfiter hγ hr hΓ π π' t]
    simp only [Nat.add_zero, stateStepProd_self, Matrix.one_mulVec]; congr 1
    rw [ih (t + 1), Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_mulVec,
      ← stateStepProd_succ_split M π' (by omega : t < t + 1 + m),
      show t + 1 + m = t + (m + 1) by omega]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : t + (i + 1) = t + 1 + i := by omega
    rw [Matrix.mulVec_mulVec, ← stateStepProd_succ_split M π' (by omega : t < t + 1 + i), ← heq]

/-- Infinite-horizon convergence of the matrix performance-difference series. -/
theorem tendsto_stateValueVec_sub_partial_sum [Fintype S] [Fintype A] [DecidableEq S]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M)
    (hΓ : HasBoundedDiscountSum M) (hvan : HasVanishingDiscountProd M)
    (π π' : Policy S A) (t : ℕ) :
    Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.range m,
      (stateStepProd M π' t (t + i)).mulVec
        ((policyMat π' (t + i)).mulVec (advantageVec M π (t + i))))
      atTop (𝓝 (stateValueVec M π' t - stateValueVec M π t)) := by
  obtain ⟨R_B, hR, hr_le⟩ := hr; obtain ⟨Γ_B, hΓ0, hΓ_le⟩ := hΓ
  have hdiff_bnd (k : ℕ) : ‖stateValueVec M π' k - stateValueVec M π k‖ ≤ 2 * Γ_B * R_B :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s ↦ by
      rw [Real.norm_eq_abs, Pi.sub_apply]
      exact (abs_sub _ _).trans <| (add_le_add
        (abs_stateValue_le hγ hR.le hr_le (fun tr n ↦ (hΓ_le tr n).1) (fun tr n ↦ (hΓ_le tr n).2)
          π' k s)
        (abs_stateValue_le hγ hR.le hr_le (fun tr n ↦ (hΓ_le tr n).1) (fun tr n ↦ (hΓ_le tr n).2)
          π k s)).trans_eq (by ring)
  have hv_shift : Tendsto (fun m : ℕ ↦ maxDiscountProd M t (t + m)) atTop (𝓝 0) := by
    rw [show (fun m : ℕ ↦ maxDiscountProd M t (t + m)) = fun m ↦ maxDiscountProd M t (m + t) from
      funext fun m ↦ by rw [Nat.add_comm]]
    exact (hasVanishingDiscountProd_iff.1 hvan t).comp (tendsto_add_atTop_nat t)
  have hrem : Tendsto (fun m : ℕ ↦
      (stateStepProd M π' t (t + m)).mulVec
        (stateValueVec M π' (t + m) - stateValueVec M π (t + m))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hv_shift.mul_const (2 * Γ_B * R_B))
        (fun _ ↦ norm_nonneg _) fun m ↦
          (norm_stateStepProd_mulVec_le hγ π' t (t + m) _).trans
            (mul_le_mul_of_nonneg_left (hdiff_bnd (t + m)) (maxDiscountProd_nonneg hγ t (t + m)))
  rw [show (fun m : ℕ ↦ ∑ i ∈ Finset.range m,
      (stateStepProd M π' t (t + i)).mulVec
        ((policyMat π' (t + i)).mulVec (advantageVec M π (t + i)))) =
      fun m : ℕ ↦ (stateValueVec M π' t - stateValueVec M π t) -
        (stateStepProd M π' t (t + m)).mulVec
          (stateValueVec M π' (t + m) - stateValueVec M π (t + m)) from
    funext fun m ↦ eq_sub_of_add_eq
      (stateValueVec_sub_eq_sum_range_add hγ ⟨R_B, hR, hr_le⟩ ⟨Γ_B, hΓ0, hΓ_le⟩ π π' t m).symm]
  simpa using tendsto_const_nhds.sub hrem

private lemma summable_stateStepProd_policyMat_advantageVec [Fintype S] [Fintype A] [DecidableEq S]
    {M : NVMDP S A} (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M)
    (hΓ : HasBoundedDiscountSum M) (π π' : Policy S A) (t : ℕ) :
    Summable (fun i : ℕ ↦ (stateStepProd M π' t (t + i)).mulVec
      ((policyMat π' (t + i)).mulVec (advantageVec M π (t + i)))) := by
  obtain ⟨R_B, hR, hr_le⟩ := hr; obtain ⟨Γ_B, hΓ0, hΓ_le⟩ := hΓ
  have hadv_bnd := abs_advantage_le hγ hR.le hr_le
    (fun tr n ↦ (hΓ_le tr n).1) (fun tr n ↦ (hΓ_le tr n).2) π
  rw [Pi.summable]; intro x
  have hterm (i : ℕ) :
      ((stateStepProd M π' t (t + i)).mulVec
        ((policyMat π' (t + i)).mulVec (advantageVec M π (t + i)))) x =
      ∫ ω, discountProd M ω t (t + i) *
        (∑ a' : A, (π' (t + i) (ω (t + i)).1 a').toReal *
          advantage M π (t + i) (ω (t + i)).1 a')
        ∂(trajMeasureFromState M π' t x) := by
    let f_i : S × A → ℝ := fun u ↦
      ∑ a' : A, (π' (t + i) u.1 a').toReal * advantage M π (t + i) u.1 a'
    change _ = ∫ ω, discountProd M ω t (t + i) * f_i (ω (t + i)) ∂(trajMeasureFromState M π' t x)
    rw [integral_discountProd_mul_eq_stateStepProd_mulVec hγ ⟨Γ_B, hΓ0, hΓ_le⟩ π' f_i i t x]
    refine congrArg (fun v ↦ ((stateStepProd M π' t (t + i)).mulVec v) x) (funext fun y ↦ ?_)
    simp only [policyMat_mulVec_apply, f_i, ← Finset.sum_mul, sum_pmf_toReal_eq_one'', one_mul,
      advantageVec_apply]
  simp_rw [hterm]
  exact summable_traj_discountProd hγ ⟨Γ_B, hΓ0, hΓ_le⟩ π' t x _ (by positivity) fun i u ↦
    pmf_abs_sum_mul_le' (π' (t + i) u.1) fun a' ↦ hadv_bnd (t + i) u.1 a'

/-- Matrix series form of the performance difference vector:
$\bm{V}^{\pi'}_t - \bm{V}^\pi_t = \sum_{i=t}^\infty (\prod_{j=t+1}^i \bm{L}^{\pi'}_j)
\bm{\Pi}^{\pi'}_i \bm{A}^\pi_i$. -/
theorem performanceDifferenceVec_eq_tsum [Fintype S] [Fintype A] [DecidableEq S] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (hvan : HasVanishingDiscountProd M) (π π' : Policy S A) (t : ℕ) :
    stateValueVec M π' t - stateValueVec M π t =
      ∑' i : ℕ, (stateStepProd M π' t (t + i)).mulVec
        ((policyMat π' (t + i)).mulVec (advantageVec M π (t + i))) :=
  tendsto_nhds_unique
    (tendsto_stateValueVec_sub_partial_sum hγ hr hΓ hvan π π' t)
    (summable_stateStepProd_policyMat_advantageVec hγ hr hΓ π π' t).hasSum.tendsto_sum_nat

/-- **Lemma 4.2 (`\label{thm:prfm-diff-lemma-nvmdp}`, Matrix Proof 2)**:
recovers the trajectory integral performance difference lemma directly from the matrix series. -/
theorem performanceDifference_of_matrix [Finite S] [Finite A] {M : NVMDP S A}
    (hγ : HasNonnegDiscount M) (hr : HasBoundedRewards M) (hΓ : HasBoundedDiscountSum M)
    (hvan : HasVanishingDiscountProd M) (π π' : Policy S A) (t : ℕ) (s : S) :
    stateValue M π' t s - stateValue M π t s =
      ∫ ω, (∑' i : ℕ, discountProd M ω t (t + i) *
        advantage M π (t + i) (ω (t + i)).1 (ω (t + i)).2)
        ∂(trajMeasureFromState M π' t s) := by
  classical
  let : Fintype S := Fintype.ofFinite S; let : Fintype A := Fintype.ofFinite A
  obtain ⟨R_B, hR, hr_le⟩ := hr; obtain ⟨Γ_B, hΓ0, hΓ_le⟩ := hΓ
  have hadv_bnd := abs_advantage_le hγ hR.le hr_le
    (fun tr n ↦ (hΓ_le tr n).1) (fun tr n ↦ (hΓ_le tr n).2) π
  have hvec := congrFun (performanceDifferenceVec_eq_tsum hγ ⟨R_B, hR, hr_le⟩ ⟨Γ_B, hΓ0, hΓ_le⟩
    hvan π π' t) s
  rw [Pi.sub_apply, stateValueVec_apply, stateValueVec_apply,
    tsum_vec_apply _ (summable_stateStepProd_policyMat_advantageVec hγ ⟨R_B, hR, hr_le⟩
      ⟨Γ_B, hΓ0, hΓ_le⟩ π π' t) s] at hvec
  exact hvec.trans (tsum_stateStepProd_mulVec_eq_integral hγ ⟨Γ_B, hΓ0, hΓ_le⟩ π'
    (fun k u ↦ advantage M π k u.1 u.2) (by positivity) (fun k u ↦ hadv_bnd k u.1 u.2) t s)

end PerformanceDifference

end Papers.arxiv_2511_17598

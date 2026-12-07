module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Jiang, Cong Ma, "The Adaptivity
   Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown
   Margin", arXiv:2511.03708, https://arxiv.org/abs/2511.03708. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03708.Algorithm.CleanEvents

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Moments.SubGaussian

/-!
# Conditional Hoeffding Concentration on Visit-Index Cylinder Sets

Formalizes fixed visit-index cylinder conditioning (`batchFinset`, `armPullIdx`, `cylSet`),
conditional product-measure factorization for `roundLaw P` (`cond_pi_univ_pi`,
`integral_cond_roundLaw_reward`), Hoeffding subgaussian tail bounds per cylinder
(`cylSet_hoeffding_measureReal_le`), round-robin arm trajectories for `paperBaSEDBPolicy` and
`roBINPolicy`, and the `mStar`-weighted union bound (`roundRobin_empMean_dev_mStar_le`),
supporting `Appendix D.1` of `arXiv:2511.03708v2`.

## Main declarations

- `Papers.arxiv_2511_03708.batchFinset`, `Papers.arxiv_2511_03708.armPullIdx`,
  `Papers.arxiv_2511_03708.card_armPullIdx_eq`
- `Papers.arxiv_2511_03708.cylSet`, `Papers.arxiv_2511_03708.roundRobinStep`,
  `Papers.arxiv_2511_03708.roundRobin_binEmpMean_eq_of_mem_cylSet`
- `Papers.arxiv_2511_03708.roBINPolicy_roundRobin_of_preArms_eq_pair`,
  `Papers.arxiv_2511_03708.paperBaSEDBPolicy_roundRobin_of_preArms_eq_pair`,
  `Papers.arxiv_2511_03708.roundRobin_empMean_dev_mStar_le`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):

- Appendix D.1: conditional Hoeffding deviation bounds given the
  covariate-arrival index set `V` in batch `i`.
-/

public section

open Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2511_03708

/-! ### Conditional Hoeffding concentration over fixed visit-index cylinder sets `Cyl(V)` -/

section CylinderHoeffding

/-- Finset of round indices in `[tStart, tEnd)` inside `Fin T`. -/
def batchFinset (tStart tEnd T : ℕ) : Finset (Fin T) :=
  Finset.univ.filter fun t ↦ tStart ≤ t.val ∧ t.val < tEnd

/-- Definitional characterization of `batchFinset`. -/
theorem batchFinset_def (tStart tEnd T : ℕ) :
    batchFinset tStart tEnd T = Finset.univ.filter fun t ↦ tStart ≤ t.val ∧ t.val < tEnd := by rfl

/-- Subset of visit indices `V` assigned to arm `k` under parity-based round-robin pulling. -/
def armPullIdx {T : ℕ} (V : Finset (Fin T)) (k : Bool) : Finset (Fin T) :=
  V.filter fun t ↦ decide ((V.filter (· < t)).card % 2 = 0) = k

/-- Definitional characterization of `armPullIdx`. -/
theorem armPullIdx_def {T : ℕ} (V : Finset (Fin T)) (k : Bool) :
    armPullIdx V k = V.filter fun t ↦ decide ((V.filter (· < t)).card % 2 = 0) = k := by rfl

/-- Round-robin arm pull counts within `V` equal `(V.card + 1) / 2` and `V.card / 2`. -/
theorem card_armPullIdx_eq {T : ℕ} (V : Finset (Fin T)) :
    (armPullIdx V true).card = (V.card + 1) / 2 ∧ (armPullIdx V false).card = V.card / 2 := by
  classical
  let C : Set (Fin 1 → ℝ) := {0}
  let obs : ObsVec 1 T := fun t ↦
    ((if t ∈ V then 0 else 1), decide ((V.filter (· < t)).card % 2 = 0), 0)
  have hpv : ∀ t : Fin T, priorVisits C 0 t (fun s ↦ (obs s).1) = (V.filter (· < t)).card :=
    fun t ↦ by
      rw [priorVisits_def, Finset.card_filter,
        show V = Finset.univ.filter (· ∈ V) by ext; simp, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : s ∈ V <;> by_cases hlt : s < t <;> simp [obs, C, hs, hlt]
  have hv : binVisitCount C 0 T obs = V.card := by
    rw [binVisitCount_def, show V = Finset.univ.filter (· ∈ V) by ext; simp, Finset.card_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; by_cases ht : t ∈ V <;> simp [obs, C, ht]
  have ha : ∀ k, binArmCount C 0 T k obs = (armPullIdx V k).card := fun k ↦ by
    rw [binArmCount_def, armPullIdx_def, Finset.card_filter,
      show V = Finset.univ.filter (· ∈ V) by ext; simp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : t ∈ V <;> by_cases hk : decide ((V.filter (· < t)).card % 2 = 0) = k <;>
      simp [obs, C, ht, hk]
  have hrr := binArmCount_of_roundRobin C 0 T obs fun t _ _ _ ↦ by simp [obs, hpv t]
  rw [ha true, ha false, hv] at hrr; exact hrr

/-- Per-round cylinder predicate requiring `(ω t).1 ∈ C` iff `t ∈ V` on `[tStart, tEnd)`. -/
def cylPred {d T : ℕ} (tStart tEnd : ℕ) (C : Set (Fin d → ℝ))
    (V : Finset (Fin T)) (t : Fin T) : Set ((Fin d → ℝ) × ℝ × ℝ) :=
  if tStart ≤ t.val ∧ t.val < tEnd then
    if t ∈ V then Prod.fst ⁻¹' C else (Prod.fst ⁻¹' C)ᶜ
  else Set.univ

/-- Cylinder event of trajectories whose visits to `C` in `[tStart, tEnd)` are exactly `V`. -/
def cylSet {d T : ℕ} (tStart tEnd : ℕ) (C : Set (Fin d → ℝ))
    (V : Finset (Fin T)) : Set (SampleSpace d T) :=
  Set.pi Set.univ (cylPred tStart tEnd C V)

/-- Membership characterization for `cylSet`. -/
theorem mem_cylSet_iff {d T : ℕ} {tStart tEnd : ℕ} {C : Set (Fin d → ℝ)}
    {V : Finset (Fin T)} {ω : SampleSpace d T} :
    ω ∈ cylSet tStart tEnd C V ↔
      ∀ t : Fin T, tStart ≤ t.val → t.val < tEnd → ((ω t).1 ∈ C ↔ t ∈ V) := by
  simp only [cylSet, Set.mem_pi, Set.mem_univ, forall_true_left, cylPred]
  refine ⟨fun h t ht1 ht2 ↦ ?_, fun h t ↦ ?_⟩
  · have ht := h t; simp only [ht1, ht2, and_self, ↓reduceIte] at ht
    by_cases hv : t ∈ V <;>
      simp only [hv, ↓reduceIte, Set.mem_preimage, Set.mem_compl_iff] at ht <;> simp [hv, ht]
  · by_cases ht : tStart ≤ t.val ∧ t.val < tEnd
    · by_cases hv : t ∈ V <;> simp [ht, hv, h t ht.1 ht.2]
    · simp [ht]

private lemma measurableSet_cylPred {d T : ℕ} {tStart tEnd : ℕ} {C : Set (Fin d → ℝ)}
    (hC : MeasurableSet C) (V : Finset (Fin T)) (t : Fin T) :
    MeasurableSet (cylPred tStart tEnd C V t) := by
  dsimp only [cylPred]; split_ifs
  · exact measurable_fst hC
  · exact (measurable_fst hC).compl
  · exact MeasurableSet.univ

/-- Measurability of `cylSet`. -/
theorem measurableSet_cylSet {d T : ℕ} {tStart tEnd : ℕ} {C : Set (Fin d → ℝ)}
    (hC : MeasurableSet C) (V : Finset (Fin T)) :
    MeasurableSet (cylSet tStart tEnd C V) :=
  MeasurableSet.univ_pi fun t ↦ measurableSet_cylPred hC V t

private lemma pairwiseDisjoint_cylSet {d T : ℕ} (tStart tEnd : ℕ) (C : Set (Fin d → ℝ)) :
    (↑(batchFinset tStart tEnd T).powerset : Set (Finset (Fin T))).PairwiseDisjoint
      (cylSet tStart tEnd C) := by
  intro V₁ hV₁ V₂ hV₂ hne; rw [Finset.mem_coe, Finset.mem_powerset] at hV₁ hV₂
  change Disjoint (cylSet tStart tEnd C V₁) (cylSet tStart tEnd C V₂)
  rw [Set.disjoint_left]; intro ω hω₁ hω₂; apply hne; ext t
  by_cases ht : t ∈ batchFinset tStart tEnd T
  · simp only [batchFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [← mem_cylSet_iff.mp hω₁ t ht.1 ht.2, mem_cylSet_iff.mp hω₂ t ht.1 ht.2]
  · exact ⟨fun h ↦ absurd (hV₁ h) ht, fun h ↦ absurd (hV₂ h) ht⟩

private lemma sum_cylSet_nonempty_measureReal_le_mStar {d M T : ℕ} (P : ContextualBandit d)
    {tGrid : ℕ → ℕ} (hv : IsValidBatchGrid M T tGrid) {i : ℕ} (hi1 : 1 ≤ i) (hiM : i ≤ M)
    {C : Set (Fin d → ℝ)} (hC : MeasurableSet C) :
    ∑ V ∈ (batchFinset (tGrid (i - 1)) (tGrid i) T).powerset.filter (fun V ↦ 1 ≤ V.card),
      (Measure.pi fun _ : Fin T ↦ roundLaw P).real (cylSet (tGrid (i - 1)) (tGrid i) C V) ≤
      mStar P tGrid i C := by
  let S := (batchFinset (tGrid (i - 1)) (tGrid i) T).powerset.filter (fun V ↦ 1 ≤ V.card)
  have hdisj : (↑S : Set (Finset (Fin T))).PairwiseDisjoint (cylSet (tGrid (i - 1)) (tGrid i) C) :=
    (pairwiseDisjoint_cylSet (tGrid (i - 1)) (tGrid i) C).subset (Finset.filter_subset _ _)
  rw [← measureReal_biUnion_finset hdisj fun V _ ↦ measurableSet_cylSet hC V]
  have hsub : (⋃ V ∈ S, cylSet (tGrid (i - 1)) (tGrid i) C V) ⊆
      ⋃ t ∈ batchFinset (tGrid (i - 1)) (tGrid i) T, {ω : SampleSpace d T | (ω t).1 ∈ C} := by
    intro ω hω; rcases Set.mem_iUnion₂.mp hω with ⟨V, hVS, hωV⟩
    rcases Finset.mem_filter.mp hVS with ⟨hVp, hcard⟩
    rcases Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard) with ⟨t, htV⟩
    have htb := Finset.mem_powerset.mp hVp htV
    exact Set.mem_biUnion htb
      ((mem_cylSet_iff.mp hωV t (Finset.mem_filter.mp htb).2.1 (Finset.mem_filter.mp htb).2.2).mpr
        htV)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  simp_rw [eval_roundLaw_fst_measureReal P hC, Finset.sum_const, nsmul_eq_mul, batchFinset,
    card_batch_filter_eq hv hi1 hiM, ← mStar_def]; exact le_rfl

private lemma cond_pi_univ_pi {T : ℕ} {α : Fin T → Type*} [∀ t, MeasurableSpace (α t)]
    (μ : ∀ t, Measure (α t)) [∀ t, IsProbabilityMeasure (μ t)]
    {s : ∀ t, Set (α t)} (hs : ∀ t, MeasurableSet (s t))
    (hne : Measure.pi μ (Set.univ.pi s) ≠ 0) :
    (Measure.pi μ)[|Set.univ.pi s] = Measure.pi (fun t ↦ (μ t)[|s t]) ∧
      ∀ t, IsProbabilityMeasure ((μ t)[|s t]) := by
  have hne_t : ∀ t, μ t (s t) ≠ 0 := fun t ht ↦ hne <| by
    rw [Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ t) ht
  refine ⟨(Measure.pi_eq fun S _ ↦ ?_).symm, fun t ↦ cond_isProbabilityMeasure (hne_t t)⟩
  rw [cond_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib, Measure.pi_pi, Measure.pi_pi]
  have hinv : (∏ t, μ t (s t))⁻¹ = ∏ t, (μ t (s t))⁻¹ := by
    refine (ENNReal.eq_inv_of_mul_eq_one_left ?_).symm
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun t _ ↦ ENNReal.inv_mul_cancel (hne_t t) (measure_ne_top _ _)
  rw [hinv, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun t _ ↦ (cond_apply (hs t) (μ t) (S t)).symm

private lemma ae_roundLaw_reward_mem_Icc {d : ℕ} (P : ContextualBandit d) (k : Bool) :
    ∀ᵐ q ∂(roundLaw P), (if k then q.2.1 else q.2.2) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [roundLaw_def]
  have hp : MeasurableSet {q : (Fin d → ℝ) × ℝ × ℝ |
      (if k then q.2.1 else q.2.2) ∈ Set.Icc (0 : ℝ) 1} := by
    cases k <;> exact measurableSet_Icc.preimage (by fun_prop)
  rw [Measure.ae_compProd_iff hp]; refine Filter.Eventually.of_forall fun x ↦ ?_
  filter_upwards [ae_iff.mpr (P.support_rewardKernel x)] with y hy
  have hmem : y ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by simpa using hy
  cases k <;> simp [hmem.1, hmem.2]

private lemma integral_cond_roundLaw_reward {d : ℕ} (P : ContextualBandit d)
    {C : Set (Fin d → ℝ)} (hC : MeasurableSet C) (hpos : 0 < P.covariateLaw.real C) (k : Bool) :
    ∫ q, (if k then q.2.1 else q.2.2) ∂((roundLaw P)[|Prod.fst ⁻¹' C]) = binCondMean P C k := by
  let g : (Fin d → ℝ) × ℝ × ℝ → ℝ := fun q ↦ if k then q.2.1 else q.2.2
  have hg_m : Measurable g := by cases k <;> dsimp [g] <;> fun_prop
  have hsmul : ∫ q, g q ∂((roundLaw P)[|Prod.fst ⁻¹' C]) =
      (P.covariateLaw.real C)⁻¹ * ∫ q in Prod.fst ⁻¹' C, g q ∂(roundLaw P) := by
    change ∫ q, g q ∂(((roundLaw P) (Prod.fst ⁻¹' C))⁻¹ • (roundLaw P).restrict (Prod.fst ⁻¹' C)) =
      _
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, roundLaw_fst_preimage P hC,
      measureReal_def]
  have hint' : Integrable ((Prod.fst ⁻¹' C).indicator g) (P.covariateLaw ⊗ₘ P.rewardKernel) := by
    rw [← roundLaw_def]
    refine Integrable.of_mem_Icc 0 1 (hg_m.indicator (measurable_fst hC)).aemeasurable ?_
    filter_upwards [ae_roundLaw_reward_mem_Icc P k] with q hq
    by_cases h : q.1 ∈ C <;> [simpa [h] using hq; simp [h]]
  have hcomp : ∫ q in Prod.fst ⁻¹' C, g q ∂(roundLaw P) =
      ∫ x in C, meanReward P k x ∂P.covariateLaw := by
    rw [← integral_indicator (measurable_fst hC), ← integral_indicator hC, roundLaw_def,
      Measure.integral_compProd hint']
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ C <;> simp [hx, g, meanReward_def])
  rw [hsmul, hcomp, binCondMean_def, ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne', div_eq_inv_mul]

private lemma cylSet_hoeffding_measureReal_le {d T : ℕ} (P : ContextualBandit d)
    (tStart tEnd : ℕ) {C : Set (Fin d → ℝ)} (hC : MeasurableSet C)
    (V : Finset (Fin T)) (hV : V ⊆ batchFinset tStart tEnd T)
    (k : Bool) (hk_pos : 1 ≤ (armPullIdx V k).card) {rad : ℝ} (hrad : 0 ≤ rad) :
    (Measure.pi fun _ : Fin T ↦ roundLaw P).real
        (cylSet tStart tEnd C V ∩
          {ω : SampleSpace d T |
            rad ≤ |(∑ t ∈ armPullIdx V k, if k then (ω t).2.1 else (ω t).2.2) /
              ((armPullIdx V k).card : ℝ) - binCondMean P C k|}) ≤
      (Measure.pi fun _ : Fin T ↦ roundLaw P).real (cylSet tStart tEnd C V) *
        (2 * Real.exp (-2 * ((armPullIdx V k).card : ℝ) * rad ^ 2)) := by
  let ν := Measure.pi fun _ : Fin T ↦ roundLaw P
  let S : Set (SampleSpace d T) := {ω |
    rad ≤ |(∑ t ∈ armPullIdx V k, if k then (ω t).2.1 else (ω t).2.2) /
      ((armPullIdx V k).card : ℝ) - binCondMean P C k|}
  by_cases hzero : ν (cylSet tStart tEnd C V) = 0
  · change ν.real (cylSet tStart tEnd C V ∩ S) ≤ _
    rw [measureReal_def, measureReal_def, measure_mono_null Set.inter_subset_left hzero, hzero]
    simp
  · have hpi := cond_pi_univ_pi (fun _ : Fin T ↦ roundLaw P) (measurableSet_cylPred hC V) hzero
    let μ_V : Fin T → Measure ((Fin d → ℝ) × ℝ × ℝ) :=
      fun t ↦ (roundLaw P)[|cylPred tStart tEnd C V t]
    have : ∀ t, IsProbabilityMeasure (μ_V t) := hpi.2
    have hcond_prob : ν.real (cylSet tStart tEnd C V ∩ S) =
        ν.real (cylSet tStart tEnd C V) * (Measure.pi μ_V).real S := by
      have hmul : ν (cylSet tStart tEnd C V ∩ S) =
          ν (cylSet tStart tEnd C V) * ν[S | cylSet tStart tEnd C V] := by
        rw [cond_apply (μ := ν) (measurableSet_cylSet (tStart := tStart) (tEnd := tEnd) hC V) S,
          ← mul_assoc, ENNReal.mul_inv_cancel hzero (measure_ne_top _ _), one_mul]
      have hcm : ν[S | cylSet tStart tEnd C V] = (Measure.pi μ_V) S := by
        have h1 := hpi.1; dsimp only [ν]
        rw [show cylSet tStart tEnd C V = Set.univ.pi (cylPred tStart tEnd C V) from rfl, h1]
      rw [hcm] at hmul
      rw [measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    rw [hcond_prob]; refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    rcases Finset.card_pos.mp hk_pos with ⟨t₀, ht₀⟩
    have ht₀V := (Finset.mem_filter.mp ht₀).1
    have ht₀b := (Finset.mem_filter.mp (hV ht₀V)).2
    have hcov_pos : 0 < P.covariateLaw.real C := by
      by_contra hle
      have hc0 : (roundLaw P) (Prod.fst ⁻¹' C) = 0 := by
        rw [roundLaw_fst_preimage P hC]
        exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
          (le_antisymm (not_lt.mp hle) measureReal_nonneg)
      apply hzero
      change Measure.pi (fun _ : Fin T ↦ roundLaw P) (Set.univ.pi (cylPred tStart tEnd C V)) = 0
      rw [Measure.pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [cylPred, ht₀b.1, ht₀b.2, ht₀V, hc0])
    let c := binCondMean P C k
    let g : (Fin d → ℝ) × ℝ × ℝ → ℝ := fun q ↦ if k then q.2.1 else q.2.2
    let zFun : (Fin d → ℝ) × ℝ × ℝ → ℝ := fun q ↦ g q - c
    let Z : Fin T → SampleSpace d T → ℝ := fun t ω ↦ zFun (ω t)
    have hg_m : Measurable g := by cases k <;> dsimp [g] <;> fun_prop
    have hz_m : Measurable zFun := hg_m.sub measurable_const
    have hindep : iIndepFun Z (Measure.pi μ_V) := iIndepFun_pi fun _ ↦ hz_m.aemeasurable
    have hsubG : ∀ t ∈ armPullIdx V k,
        HasSubgaussianMGF (Z t) ((1 / 2 : ℝ≥0) ^ 2) (Measure.pi μ_V) := fun t ht ↦ by
      have htV := (Finset.mem_filter.mp ht).1
      have htb := (Finset.mem_filter.mp (hV htV)).2
      have hμt : μ_V t = (roundLaw P)[|Prod.fst ⁻¹' C] := by
        simp [μ_V, cylPred, htb.1, htb.2, htV]
      have hmp := measurePreserving_eval μ_V t
      have hae_t : ∀ᵐ q ∂(μ_V t), g q ∈ Set.Icc (0 : ℝ) 1 :=
        hμt ▸ cond_absolutelyContinuous (ae_roundLaw_reward_mem_Icc P k)
      have hint_Z : ∫ ω, Z t ω ∂(Measure.pi μ_V) = 0 := by
        have hm := integral_map (μ := Measure.pi μ_V) (measurable_pi_apply t).aemeasurable
          hz_m.aestronglyMeasurable
        rw [hmp.map_eq] at hm; change ∫ ω, zFun (ω t) ∂(Measure.pi μ_V) = 0; rw [← hm]
        rw [show zFun = fun q ↦ g q - c from rfl,
          integral_sub (Integrable.of_mem_Icc 0 1 hg_m.aemeasurable hae_t) (integrable_const c),
          integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
          hμt, integral_cond_roundLaw_reward P hC hcov_pos k, sub_self]
      have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := -c) (b := 1 - c)
        (hz_m.comp (measurable_pi_apply t)).aemeasurable
        (by filter_upwards [hmp.quasiMeasurePreserving.ae hae_t] with ω hω
            exact ⟨by dsimp [Z, zFun]; linarith [hω.1], by dsimp [Z, zFun]; linarith [hω.2]⟩)
        hint_Z
      rwa [show (‖(1 - c) - (-c)‖₊ / 2) ^ 2 = (1 / 2 : ℝ≥0) ^ 2 by
        rw [show (1 - c) - (-c) = (1 : ℝ) from by ring, nnNorm_one]] at hsg
    let N : ℝ := ((armPullIdx V k).card : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.mpr hk_pos
    let ε : ℝ := N * rad; have hε : 0 ≤ ε := mul_nonneg hN_pos.le hrad
    have hexp_eq : -ε ^ 2 / (2 * ↑(∑ _t ∈ armPullIdx V k, (1 / 2 : ℝ≥0) ^ 2)) =
        -2 * N * rad ^ 2 := by
      have hsum_c : (↑(∑ _t ∈ armPullIdx V k, (1 / 2 : ℝ≥0) ^ 2) : ℝ) = N / 4 := by
        simp [N]; ring
      rw [hsum_c]; dsimp [ε]; field_simp [hN_pos.ne']; ring
    have hupp := (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsubG hε).trans_eq
      (congrArg Real.exp hexp_eq)
    have hlow : (Measure.pi μ_V).real {ω | ε ≤ ∑ t ∈ armPullIdx V k, (-Z t ω)} ≤
        Real.exp (-2 * N * rad ^ 2) :=
      (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (iIndepFun_pi fun _ ↦
        hz_m.neg.aemeasurable) (fun t ht ↦ (hsubG t ht).neg) hε).trans_eq
        (congrArg Real.exp hexp_eq)
    have hsub : S ⊆ {ω | ε ≤ ∑ t ∈ armPullIdx V k, Z t ω} ∪
        {ω | ε ≤ ∑ t ∈ armPullIdx V k, (-Z t ω)} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, S] at hω
      have hdiff : (∑ t ∈ armPullIdx V k, g (ω t)) / N - c = (∑ t ∈ armPullIdx V k, Z t ω) / N := by
        simp only [Z, zFun, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        field_simp [hN_pos.ne']; ring
      have habs : ε ≤ |∑ t ∈ armPullIdx V k, Z t ω| := by
        rw [hdiff, abs_div, abs_of_pos hN_pos, le_div_iff₀ hN_pos] at hω
        simpa [ε, mul_comm] using hω
      rcases le_abs.mp habs with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by simpa [Finset.sum_neg_distrib] using h1)
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (by dsimp only [N] at hupp hlow; linarith))

/-- Deterministic round-robin observation step on bin `C` starting at round `tStart`. -/
noncomputable def roundRobinStep {d T : ℕ} (C : Set (Fin d → ℝ)) (tStart : ℕ)
    (ω : SampleSpace d T) (t : Fin T) : (Fin d → ℝ) × Bool × ℝ :=
  let a := decide (priorVisits C tStart t (fun s ↦ (ω s).1) % 2 = 0)
  ((ω t).1, a, if a then (ω t).2.1 else (ω t).2.2)

/-- Definitional formula for `roundRobinStep`. -/
theorem roundRobinStep_def {d T : ℕ} (C : Set (Fin d → ℝ)) (tStart : ℕ)
    (ω : SampleSpace d T) (t : Fin T) :
    roundRobinStep C tStart ω t =
      let a := decide (priorVisits C tStart t (fun s ↦ (ω s).1) % 2 = 0)
      ((ω t).1, a, if a then (ω t).2.1 else (ω t).2.2) := by rfl

/-- Exact bin counts, reward sums, and empirical means on a cylinder `cylSet tStart tEnd C V`
under round-robin pulling. -/
theorem roundRobin_binEmpMean_eq_of_mem_cylSet {d T : ℕ} (tStart tEnd : ℕ)
    (C : Set (Fin d → ℝ)) (obs : ObsVec d T) (ω : SampleSpace d T) (V : Finset (Fin T))
    (hV : V ⊆ batchFinset tStart tEnd T) (hω : ω ∈ cylSet tStart tEnd C V)
    (hrr : ∀ t : Fin T, tStart ≤ t.val → t.val < tEnd → (ω t).1 ∈ C →
      obs t = roundRobinStep C tStart ω t)
    (hfst : ∀ s, (obs s).1 = (ω s).1) :
    binVisitCount C tStart tEnd obs = V.card ∧
    ∀ k : Bool,
      binArmCount C tStart tEnd k obs = (armPullIdx V k).card ∧
      binRewardSum C tStart tEnd k obs =
        ∑ t ∈ armPullIdx V k, (if k then (ω t).2.1 else (ω t).2.2) ∧
      (1 ≤ (armPullIdx V k).card → binEmpMean C tStart tEnd k obs =
        (∑ t ∈ armPullIdx V k, (if k then (ω t).2.1 else (ω t).2.2)) /
          ((armPullIdx V k).card : ℝ)) := by
  classical
  have hV_mem : ∀ t : Fin T, t ∈ V ↔ (tStart ≤ t.val ∧ t.val < tEnd ∧ (ω t).1 ∈ C) := fun t ↦
    ⟨fun h ↦ let hb := (Finset.mem_filter.mp (hV h)).2
        ⟨hb.1, hb.2, (mem_cylSet_iff.mp hω t hb.1 hb.2).mpr h⟩,
      fun ⟨h1, h2, hm⟩ ↦ (mem_cylSet_iff.mp hω t h1 h2).mp hm⟩
  have hpv : ∀ t : Fin T, t.val < tEnd →
      priorVisits C tStart t (fun s ↦ (ω s).1) = (V.filter (· < t)).card := fun t ht2 ↦ by
    rw [priorVisits_def, Finset.card_filter,
      show V = Finset.univ.filter (· ∈ V) by ext; simp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : s ∈ V
    · have hm := (hV_mem s).mp hs
      by_cases hst : s < t
      · have hst' : s.val < t.val := hst
        simp [hs, hm.1, hm.2.2, hst, hst']
      · have hst' : ¬ s.val < t.val := hst
        simp [hs, hm.1, hst, hst']
    · by_cases h1a : tStart ≤ s.val <;> by_cases h1b : s.val < t.val <;>
        by_cases h2 : (ω s).1 ∈ C
      · exact absurd ((hV_mem s).mpr ⟨h1a, lt_trans h1b ht2, h2⟩) hs
      all_goals simp [hs, h1a, h1b, h2]
  have hvisit : binVisitCount C tStart tEnd obs = V.card := by
    rw [binVisitCount_def, show V = Finset.univ.filter (· ∈ V) by ext; simp, Finset.card_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [hfst t]
    by_cases ht : t ∈ V
    · simp [ht, (hV_mem t).mp ht]
    · simp only [ht, ↓reduceIte, Set.indicator_apply]; split_ifs with hb hmem
      · exact absurd ((hV_mem t).mpr ⟨hb.1, hb.2, hmem⟩) ht
      all_goals rfl
  refine ⟨hvisit, fun k ↦ ?_⟩
  have hterm : ∀ t : Fin T, t ∈ armPullIdx V k ↔
      (tStart ≤ t.val ∧ t.val < tEnd ∧ (obs t).2.1 = k ∧ (obs t).1 ∈ C) := fun t ↦ by
    simp only [armPullIdx, Finset.mem_filter]; constructor
    · rintro ⟨htv, hk⟩; rcases (hV_mem t).mp htv with ⟨h1, h2, hmem⟩
      refine ⟨h1, h2, ?_, hfst t ▸ hmem⟩
      rw [hrr t h1 h2 hmem]; dsimp [roundRobinStep]; rwa [hpv t h2]
    · rintro ⟨ht1, ht2, hk, hmem⟩; rw [hfst t] at hmem
      refine ⟨(hV_mem t).mpr ⟨ht1, ht2, hmem⟩, ?_⟩
      rw [← hk, hrr t ht1 ht2 hmem]; dsimp [roundRobinStep]; rw [hpv t ht2]
  have harm : binArmCount C tStart tEnd k obs = (armPullIdx V k).card := by
    rw [binArmCount_def,
      show armPullIdx V k = Finset.univ.filter (· ∈ armPullIdx V k) by ext; simp,
      Finset.card_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hm : t ∈ armPullIdx V k
    · rcases (hterm t).mp hm with ⟨h1, h2, ha, hc⟩; simp [hm, h1, h2, ha, hc]
    · simp only [hm, ↓reduceIte, Set.indicator_apply]; split_ifs with hb hmem
      · exact absurd ((hterm t).mpr ⟨hb.1, hb.2.1, hb.2.2, hmem⟩) hm
      all_goals rfl
  have hrwd : binRewardSum C tStart tEnd k obs =
      ∑ t ∈ armPullIdx V k, (if k then (ω t).2.1 else (ω t).2.2) := by
    rw [binRewardSum_def,
      show armPullIdx V k = Finset.univ.filter (· ∈ armPullIdx V k) by ext; simp,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hm : t ∈ armPullIdx V k
    · rcases (hterm t).mp hm with ⟨h1, h2, ha, hc⟩
      have ho := hrr t h1 h2 (hfst t ▸ hc)
      have hr : (obs t).2.2 = if k then (ω t).2.1 else (ω t).2.2 := by
        rw [ho]; dsimp [roundRobinStep]
        rw [show decide (priorVisits C tStart t (fun s ↦ (ω s).1) % 2 = 0) = k by
          simpa [ho, roundRobinStep] using ha]
      simp [hm, h1, h2, ha, hc, hr]
    · simp only [hm, ↓reduceIte, Set.indicator_apply]; split_ifs with hb hmem
      · exact absurd ((hterm t).mpr ⟨hb.1, hb.2.1, hb.2.2, hmem⟩) hm
      all_goals rfl
  exact ⟨harm, hrwd, fun _ ↦ by
    rw [binEmpMean_def, harm, hrwd, ite_eq_right_iff.mpr fun h ↦ by omega]⟩

/-- When `roBINPreArms = {true, false}`, `roBINPolicy` executes `roundRobinStep` on `u`. -/
theorem roBINPolicy_roundRobin_of_preArms_eq_pair {β L : ℝ} {d M T : ℕ} {g : ℕ → ℕ}
    (hg : ∀ l, 1 ≤ g l) {tGrid : ℕ → ℕ} (hv : IsValidBatchGrid M T tGrid)
    (minCount : ℕ → ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hiM : i ≤ M) (u : BinCoord d g i)
    (seed : PolicySeed T) (ω : SampleSpace d T)
    (hpre : roBINPreArms β L d T g tGrid minCount i u
      (runPolicy (roBINPolicy β L d M T g hg tGrid minCount) seed ω).2 = {true, false}) :
    ∀ t : Fin T, tGrid (i - 1) ≤ t.val → t.val < tGrid i → (ω t).1 ∈ binCell d g i u →
      (runPolicy (roBINPolicy β L d M T g hg tGrid minCount) seed ω).2 t =
        roundRobinStep (binCell d g i u) (tGrid (i - 1)) ω t := by
  intro t ht1 ht2 hxt; obtain ⟨b, rfl⟩ : ∃ b, i = b + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hpre ht1 ⊢
  rw [runPolicy_roBINPolicy_eq (β := β) (L := L) hg hv minCount seed ω (by omega) ht1 ht2,
    locateBin_eq_of_mem_binCell hg hxt, hpre, selectActiveArm_pair]; rfl

/-- When `paperPreBatchArms = {true, false}`, `paperBaSEDBPolicy` executes `roundRobinStep`. -/
theorem paperBaSEDBPolicy_roundRobin_of_preArms_eq_pair {d M T : ℕ} {g : ℕ → ℕ}
    (hg : ∀ l, 1 ≤ g l) {tGrid : ℕ → ℕ} (hv : IsValidBatchGrid M T tGrid)
    {i : ℕ} (hi1 : 1 ≤ i) (hiM : i ≤ M) (u : BinCoord d g i)
    (seed : PolicySeed T) (ω : SampleSpace d T)
    (hpre : paperPreBatchArms d T g tGrid i u
      (runPolicy (paperBaSEDBPolicy d M T g hg tGrid) seed ω).2 = {true, false}) :
    ∀ t : Fin T, tGrid (i - 1) ≤ t.val → t.val < tGrid i → (ω t).1 ∈ binCell d g i u →
      (runPolicy (paperBaSEDBPolicy d M T g hg tGrid) seed ω).2 t =
        roundRobinStep (binCell d g i u) (tGrid (i - 1)) ω t := by
  intro t ht1 ht2 hxt; obtain ⟨b, rfl⟩ : ∃ b, i = b + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hpre ht1 ⊢
  rw [runPolicy_paperBaSEDBPolicy_eq hg hv seed ω (by omega) ht1 ht2,
    locateBin_eq_of_mem_binCell hg hxt, hpre, selectActiveArm_pair]; rfl

/-- Cylinder sum Hoeffding deviation bound under round-robin arm pulling. -/
theorem roundRobin_empMean_dev_le {d M T : ℕ} (P : ContextualBandit d)
    (pol : BatchedPolicy d M T) {g tGrid : ℕ → ℕ}
    (hfst : ∀ seed ω t, ((runPolicy pol seed ω).2 t).1 = (ω t).1)
    (i : ℕ) (u : BinCoord d g i) (k : Bool) (seed : PolicySeed T) (S : Set (SampleSpace d T))
    (VSet : Finset (Finset (Fin T)))
    (hVSet : VSet ⊆ (batchFinset (tGrid (i - 1)) (tGrid i) T).powerset)
    (hV_pos : ∀ V ∈ VSet, 1 ≤ (armPullIdx V k).card)
    (rad : Finset (Fin T) → ℝ) (hrad : ∀ V ∈ VSet, 0 ≤ rad V)
    (hrr : ∀ ω ∈ S, ∀ t : Fin T, tGrid (i - 1) ≤ t.val → t.val < tGrid i →
      (ω t).1 ∈ binCell d g i u →
      (runPolicy pol seed ω).2 t = roundRobinStep (binCell d g i u) (tGrid (i - 1)) ω t)
    (hS_sub : ∀ V ∈ (batchFinset (tGrid (i - 1)) (tGrid i) T).powerset,
      ∀ ω ∈ S ∩ cylSet (tGrid (i - 1)) (tGrid i) (binCell d g i u) V,
        V ∈ VSet ∧
        rad V ≤ |binEmpMean (binCell d g i u) (tGrid (i - 1)) (tGrid i) k
          (runPolicy pol seed ω).2 - binCondMean P (binCell d g i u) k|) :
    (Measure.pi fun _ : Fin T ↦ roundLaw P).real S ≤
      ∑ V ∈ VSet, (Measure.pi fun _ : Fin T ↦ roundLaw P).real
        (cylSet (tGrid (i - 1)) (tGrid i) (binCell d g i u) V) *
        (2 * Real.exp (-2 * ((armPullIdx V k).card : ℝ) * (rad V) ^ 2)) := by
  classical
  let C := binCell d g i u; let tStart := tGrid (i - 1); let tEnd := tGrid i
  let badV (V : Finset (Fin T)) : Set (SampleSpace d T) := cylSet tStart tEnd C V ∩
    {ω | rad V ≤ |(∑ t ∈ armPullIdx V k, if k then (ω t).2.1 else (ω t).2.2) /
      ((armPullIdx V k).card : ℝ) - binCondMean P C k|}
  have hsub : S ⊆ ⋃ V ∈ VSet, badV V := by
    intro ω hω; let V := (batchFinset tStart tEnd T).filter fun t ↦ (ω t).1 ∈ C
    have hVp : V ∈ (batchFinset tStart tEnd T).powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have hωc : ω ∈ cylSet tStart tEnd C V :=
      mem_cylSet_iff.mpr fun t h1 h2 ↦ by simp [V, batchFinset, h1, h2]
    rcases hS_sub V hVp ω ⟨hω, hωc⟩ with ⟨hVV, hdev⟩
    have hemp := (roundRobin_binEmpMean_eq_of_mem_cylSet tStart tEnd C
      (runPolicy pol seed ω).2 ω V (Finset.mem_powerset.mp hVp) hωc (hrr ω hω)
      (hfst seed ω)).2 k |>.2.2 (hV_pos V hVV)
    rw [hemp] at hdev; exact Set.mem_biUnion hVV ⟨hωc, hdev⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun V hVV ↦ ?_))
  exact cylSet_hoeffding_measureReal_le P tStart tEnd (measurableSet_binCell d g i u) V
    (Finset.mem_powerset.mp (hVSet hVV)) k (hV_pos V hVV) (hrad V hVV)

/-- `mStar`-weighted Hoeffding deviation bound over nonempty visit cylinders under round-robin
arm pulling. -/
theorem roundRobin_empMean_dev_mStar_le {d M T : ℕ} (P : ContextualBandit d)
    (pol : BatchedPolicy d M T) {g tGrid : ℕ → ℕ} (hv : IsValidBatchGrid M T tGrid)
    (hfst : ∀ seed ω t, ((runPolicy pol seed ω).2 t).1 = (ω t).1)
    {i : ℕ} (hi1 : 1 ≤ i) (hiM : i ≤ M) (u : BinCoord d g i) (k : Bool) (seed : PolicySeed T)
    (S : Set (SampleSpace d T)) (VSet : Finset (Finset (Fin T)))
    (hVSet : VSet ⊆ (batchFinset (tGrid (i - 1)) (tGrid i) T).powerset)
    (hV_pos : ∀ V ∈ VSet, 1 ≤ (armPullIdx V k).card) (rad : Finset (Fin T) → ℝ)
    (hrad : ∀ V ∈ VSet, 0 ≤ rad V) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ V ∈ VSet, 2 * Real.exp (-2 * ((armPullIdx V k).card : ℝ) * (rad V) ^ 2) ≤ B)
    (hrr : ∀ ω ∈ S, ∀ t : Fin T, tGrid (i - 1) ≤ t.val → t.val < tGrid i →
      (ω t).1 ∈ binCell d g i u →
      (runPolicy pol seed ω).2 t = roundRobinStep (binCell d g i u) (tGrid (i - 1)) ω t)
    (hS_sub : ∀ V ∈ (batchFinset (tGrid (i - 1)) (tGrid i) T).powerset,
      ∀ ω ∈ S ∩ cylSet (tGrid (i - 1)) (tGrid i) (binCell d g i u) V,
        V ∈ VSet ∧ rad V ≤ |binEmpMean (binCell d g i u) (tGrid (i - 1)) (tGrid i) k
          (runPolicy pol seed ω).2 - binCondMean P (binCell d g i u) k|) :
    (Measure.pi fun _ : Fin T ↦ roundLaw P).real S ≤ mStar P tGrid i (binCell d g i u) * B := by
  have hdev := roundRobin_empMean_dev_le P pol hfst i u k seed S VSet hVSet hV_pos rad hrad hrr
    hS_sub
  have hV_sub : VSet ⊆ (batchFinset (tGrid (i - 1)) (tGrid i) T).powerset.filter
      (fun V ↦ 1 ≤ V.card) := fun V hV ↦ Finset.mem_filter.mpr ⟨hVSet hV,
    le_trans (hV_pos V hV) (Finset.card_le_card (Finset.filter_subset _ _))⟩
  have hsum_V : ∑ V ∈ VSet, (Measure.pi fun _ : Fin T ↦ roundLaw P).real
      (cylSet (tGrid (i - 1)) (tGrid i) (binCell d g i u) V) ≤
      mStar P tGrid i (binCell d g i u) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hV_sub fun _ _ _ ↦ measureReal_nonneg).trans
      (sum_cylSet_nonempty_measureReal_le_mStar P hv hi1 hiM (measurableSet_binCell d g i u))
  calc (Measure.pi fun _ : Fin T ↦ roundLaw P).real S
      ≤ ∑ V ∈ VSet, (Measure.pi fun _ : Fin T ↦ roundLaw P).real
          (cylSet (tGrid (i - 1)) (tGrid i) (binCell d g i u) V) * B := hdev.trans
        (Finset.sum_le_sum fun V hV ↦ mul_le_mul_of_nonneg_left (hbound V hV) measureReal_nonneg)
    _ = (∑ V ∈ VSet, (Measure.pi fun _ : Fin T ↦ roundLaw P).real
          (cylSet (tGrid (i - 1)) (tGrid i) (binCell d g i u) V)) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ mStar P tGrid i (binCell d g i u) * B := mul_le_mul_of_nonneg_right hsum_V hB

end CylinderHoeffding

end Papers.arxiv_2511_03708

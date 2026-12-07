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

public import Mathlib.Algebra.BigOperators.Fin
public import Papers.arxiv_2511_03708.Algorithm.CovariateTree
public import Papers.arxiv_2511_03708.Variational.Objective

import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Adaptive Covariate Binning and Successive Elimination (`BaSEDB` and `RoBIN`)

Formalizes empirical bin statistics, deterministic round-robin arm pulling, the literal `BaSEDB`
policy (`paperBaSEDBPolicy`) and smooth neighbor-regularized `RoBIN` policy (`roBINPolicy`) as
genuine measurable `BatchedPolicy` instances, fixed-grid `runPolicy` trajectory characterizations,
and the variational split-factor and batch-grid schedules (`Section 4.1–4.2` of
`arXiv:2511.03708v2`).

## Main declarations

- `Papers.arxiv_2511_03708.priorVisits`, `Papers.arxiv_2511_03708.binVisitCount`,
  `Papers.arxiv_2511_03708.binArmCount`, `Papers.arxiv_2511_03708.binRewardSum`,
  `Papers.arxiv_2511_03708.binEmpMean`, `Papers.arxiv_2511_03708.binCondMean`
- `Papers.arxiv_2511_03708.paperUncertaintyLevel`,
  `Papers.arxiv_2511_03708.smoothUncertainty`, `Papers.arxiv_2511_03708.seEliminate`,
  `Papers.arxiv_2511_03708.bestNeighbor`
- `Papers.arxiv_2511_03708.paperPreBatchArms`, `Papers.arxiv_2511_03708.paperPostBatchArms`,
  `Papers.arxiv_2511_03708.paperBaSEDBPolicy`,
  `Papers.arxiv_2511_03708.roBINPreArms`, `Papers.arxiv_2511_03708.roBINOwnPost`,
  `Papers.arxiv_2511_03708.roBINPostArms`, `Papers.arxiv_2511_03708.roBINPolicy`,
  `Papers.arxiv_2511_03708.IsValidBatchGrid`
- `Papers.arxiv_2511_03708.splitFactorsOfGrid`, `Papers.arxiv_2511_03708.batchGridOfSplit`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):

- Section 4.1: empirical bin means,
  uncertainty threshold, and successive elimination subroutine.
- Section 4.2: variational split-factor
  and batch-grid parameter schedules.

## Formalization Notes

- In literal successive elimination (`paperUncertaintyLevel`), bins grazing the boundary of
  `supp(P_X)` can have arbitrarily small positive mass `0 < P_X(C) ≪ w_i^d`, and comparing
  empirical bin means directly without an explicit `O(L d^{β/2} w_i^β)` Hölder oscillation
  buffer can eliminate an arm that is strictly optimal on part of `C`. Both literal
  `paperBaSEDBPolicy` and smooth neighbor-regularized `roBINPolicy` are formalized.
-/

public section

open Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_03708

/-! ### Empirical statistics, round-robin pulling, and successive elimination -/

section EmpiricalStats

theorem maskObs_apply {d T : ℕ} (k : ℕ) (v : ObsVec d T) (ℓ : Fin T) :
    maskObs k v ℓ = if ℓ.val < k then v ℓ else (0, false, 0) := by rfl

theorem maskCtx_apply {d T : ℕ} (t : Fin T) (X : Fin T → Fin d → ℝ) (ℓ : Fin T) :
    maskCtx t X ℓ = if ℓ ≤ t then X ℓ else 0 := by rfl

/-- Number of prior rounds `s` in `[tStart, t)` whose covariate `X s` landed in `C`. -/
noncomputable def priorVisits {d T : ℕ} (C : Set (Fin d → ℝ)) (tStart : ℕ) (t : Fin T)
    (X : Fin T → Fin d → ℝ) : ℕ :=
  ∑ s : Fin T, if tStart ≤ s.val ∧ s.val < t.val then C.indicator (fun _ ↦ 1) (X s) else 0

theorem priorVisits_def {d T : ℕ} (C : Set (Fin d → ℝ)) (tStart : ℕ) (t : Fin T)
    (X : Fin T → Fin d → ℝ) :
    priorVisits C tStart t X =
      ∑ s : Fin T,
        if tStart ≤ s.val ∧ s.val < t.val then C.indicator (fun _ ↦ 1) (X s) else 0 := by rfl

theorem measurable_priorVisits {d T : ℕ} {C : Set (Fin d → ℝ)} (hC : MeasurableSet C)
    (tStart : ℕ) (t : Fin T) : Measurable (priorVisits (T := T) C tStart t) := by
  rw [show priorVisits (T := T) C tStart t = _ from funext (priorVisits_def C tStart t)]
  refine Finset.measurable_sum Finset.univ fun s _ ↦ Measurable.ite ?_ ?_ measurable_const
  · exact (MeasurableSet.const _).inter (MeasurableSet.const _)
  · exact (measurable_const.indicator hC).comp (measurable_pi_apply s)

theorem priorVisits_maskCtx {d T : ℕ} (C : Set (Fin d → ℝ)) (tStart : ℕ) (t : Fin T)
    (X : Fin T → Fin d → ℝ) : priorVisits C tStart t (maskCtx t X) = priorVisits C tStart t X := by
  rw [priorVisits_def, priorVisits_def]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [maskCtx_apply]
  by_cases hlt : s.val < t.val <;> [simp [hlt, Fin.le_def.mpr hlt.le]; simp [hlt]]

/-- Covariate visit count `m_{C, i}` in `[tStart, tEnd)`. -/
noncomputable def binVisitCount {d T : ℕ} (C : Set (Fin d → ℝ)) (tStart tEnd : ℕ)
    (obs : ObsVec d T) : ℕ :=
  ∑ t : Fin T, if tStart ≤ t.val ∧ t.val < tEnd then C.indicator (fun _ ↦ 1) (obs t).1 else 0

theorem binVisitCount_def {d T : ℕ} (C : Set (Fin d → ℝ)) (tStart tEnd : ℕ) (obs : ObsVec d T) :
    binVisitCount C tStart tEnd obs =
      ∑ t : Fin T,
        if tStart ≤ t.val ∧ t.val < tEnd then C.indicator (fun _ ↦ 1) (obs t).1 else 0 := by rfl

/-- Arm-specific pull count `N_{C, i}^{(k)}` in `[tStart, tEnd)`. -/
noncomputable def binArmCount {d T : ℕ} (C : Set (Fin d → ℝ)) (tStart tEnd : ℕ) (k : Bool)
    (obs : ObsVec d T) : ℕ :=
  ∑ t : Fin T,
    if tStart ≤ t.val ∧ t.val < tEnd ∧ (obs t).2.1 = k then
      C.indicator (fun _ ↦ 1) (obs t).1 else 0

theorem binArmCount_def {d T : ℕ} (C : Set (Fin d → ℝ)) (tStart tEnd : ℕ) (k : Bool)
    (obs : ObsVec d T) :
    binArmCount C tStart tEnd k obs =
      ∑ t : Fin T,
        if tStart ≤ t.val ∧ t.val < tEnd ∧ (obs t).2.1 = k then
          C.indicator (fun _ ↦ 1) (obs t).1 else 0 := by rfl

/-- Cumulative observed reward for arm `k` in bin `C` over `[tStart, tEnd)`. -/
noncomputable def binRewardSum {d T : ℕ} (C : Set (Fin d → ℝ)) (tStart tEnd : ℕ) (k : Bool)
    (obs : ObsVec d T) : ℝ :=
  ∑ t : Fin T,
    if tStart ≤ t.val ∧ t.val < tEnd ∧ (obs t).2.1 = k then
      C.indicator (fun _ ↦ (obs t).2.2) (obs t).1 else 0

theorem binRewardSum_def {d T : ℕ} (C : Set (Fin d → ℝ)) (tStart tEnd : ℕ) (k : Bool)
    (obs : ObsVec d T) :
    binRewardSum C tStart tEnd k obs =
      ∑ t : Fin T,
        if tStart ≤ t.val ∧ t.val < tEnd ∧ (obs t).2.1 = k then
          C.indicator (fun _ ↦ (obs t).2.2) (obs t).1 else 0 := by rfl

/-- Empirical mean reward `\bar{Y}_{C, i}^{(k)}` in `[tStart, tEnd)` (`0` when unpulled). -/
noncomputable def binEmpMean {d T : ℕ} (C : Set (Fin d → ℝ)) (tStart tEnd : ℕ) (k : Bool)
    (obs : ObsVec d T) : ℝ :=
  if binArmCount C tStart tEnd k obs = 0 then 0
  else binRewardSum C tStart tEnd k obs / (binArmCount C tStart tEnd k obs : ℝ)

theorem binEmpMean_def {d T : ℕ} (C : Set (Fin d → ℝ)) (tStart tEnd : ℕ) (k : Bool)
    (obs : ObsVec d T) :
    binEmpMean C tStart tEnd k obs =
      if binArmCount C tStart tEnd k obs = 0 then 0
      else binRewardSum C tStart tEnd k obs / (binArmCount C tStart tEnd k obs : ℝ) := by rfl

theorem measurable_binVisitCount {d T : ℕ} {C : Set (Fin d → ℝ)} (hC : MeasurableSet C)
    (tStart tEnd : ℕ) : Measurable (binVisitCount (T := T) C tStart tEnd) := by
  rw [show binVisitCount (T := T) C tStart tEnd = _ from funext (binVisitCount_def C tStart tEnd)]
  refine Finset.measurable_sum Finset.univ fun t _ ↦ Measurable.ite ?_ ?_ measurable_const
  · exact (MeasurableSet.const _).inter (MeasurableSet.const _)
  · exact (measurable_const.indicator hC).comp (measurable_fst.comp (measurable_pi_apply t))

theorem measurable_binArmCount {d T : ℕ} {C : Set (Fin d → ℝ)} (hC : MeasurableSet C)
    (tStart tEnd : ℕ) (k : Bool) : Measurable (binArmCount (T := T) C tStart tEnd k) := by
  rw [show binArmCount (T := T) C tStart tEnd k = _ from funext (binArmCount_def C tStart tEnd k)]
  refine Finset.measurable_sum Finset.univ fun t _ ↦ Measurable.ite ?_ ?_ measurable_const
  · exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply t)))
        measurable_const))
  · exact (measurable_const.indicator hC).comp (measurable_fst.comp (measurable_pi_apply t))

theorem measurable_binRewardSum {d T : ℕ} {C : Set (Fin d → ℝ)} (hC : MeasurableSet C)
    (tStart tEnd : ℕ) (k : Bool) : Measurable (binRewardSum (T := T) C tStart tEnd k) := by
  rw [show binRewardSum (T := T) C tStart tEnd k = _ from funext (binRewardSum_def C tStart tEnd k)]
  refine Finset.measurable_sum Finset.univ fun t _ ↦ Measurable.ite ?_ ?_ measurable_const
  · exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply t)))
        measurable_const))
  · have hm : (fun obs : ObsVec d T ↦ C.indicator (fun _ ↦ (obs t).2.2) (obs t).1) =
        fun obs ↦ (C.indicator (fun _ ↦ (1 : ℝ)) (obs t).1) * (obs t).2.2 := by
      classical
      ext obs; by_cases hx : (obs t).1 ∈ C <;> simp [hx]
    rw [hm]
    exact ((measurable_const.indicator hC).comp (measurable_fst.comp (measurable_pi_apply t))).mul
      (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply t)))

theorem measurable_binEmpMean {d T : ℕ} {C : Set (Fin d → ℝ)} (hC : MeasurableSet C)
    (tStart tEnd : ℕ) (k : Bool) : Measurable (binEmpMean (T := T) C tStart tEnd k) := by
  rw [show binEmpMean (T := T) C tStart tEnd k = _ from funext (binEmpMean_def C tStart tEnd k)]
  have hc := measurable_binArmCount (T := T) hC tStart tEnd k
  have hs := measurable_binRewardSum (T := T) hC tStart tEnd k
  exact Measurable.ite (measurableSet_eq_fun hc measurable_const) measurable_const
    (hs.div ((measurable_of_countable Nat.cast).comp hc))

theorem binVisitCount_maskObs {d T : ℕ} (C : Set (Fin d → ℝ)) {tStart tEnd m : ℕ}
    (hm : tEnd ≤ m) (obs : ObsVec d T) :
    binVisitCount C tStart tEnd (maskObs m obs) = binVisitCount C tStart tEnd obs := by
  rw [binVisitCount_def, binVisitCount_def]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [maskObs_apply]; by_cases ht : t.val < tEnd <;> [simp [ht, lt_of_lt_of_le ht hm]; simp [ht]]

theorem binArmCount_maskObs {d T : ℕ} (C : Set (Fin d → ℝ)) {tStart tEnd m : ℕ}
    (hm : tEnd ≤ m) (k : Bool) (obs : ObsVec d T) :
    binArmCount C tStart tEnd k (maskObs m obs) = binArmCount C tStart tEnd k obs := by
  rw [binArmCount_def, binArmCount_def]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [maskObs_apply]; by_cases ht : t.val < tEnd <;> [simp [ht, lt_of_lt_of_le ht hm]; simp [ht]]

theorem binRewardSum_maskObs {d T : ℕ} (C : Set (Fin d → ℝ)) {tStart tEnd m : ℕ}
    (hm : tEnd ≤ m) (k : Bool) (obs : ObsVec d T) :
    binRewardSum C tStart tEnd k (maskObs m obs) = binRewardSum C tStart tEnd k obs := by
  rw [binRewardSum_def, binRewardSum_def]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [maskObs_apply]; by_cases ht : t.val < tEnd <;> [simp [ht, lt_of_lt_of_le ht hm]; simp [ht]]

theorem binEmpMean_maskObs {d T : ℕ} (C : Set (Fin d → ℝ)) {tStart tEnd m : ℕ}
    (hm : tEnd ≤ m) (k : Bool) (obs : ObsVec d T) :
    binEmpMean C tStart tEnd k (maskObs m obs) = binEmpMean C tStart tEnd k obs := by
  rw [binEmpMean_def, binEmpMean_def, binArmCount_maskObs C hm k obs,
    binRewardSum_maskObs C hm k obs]

theorem binArmCount_true_add_false {d T : ℕ} (C : Set (Fin d → ℝ)) (tStart tEnd : ℕ)
    (obs : ObsVec d T) :
    binArmCount C tStart tEnd true obs + binArmCount C tStart tEnd false obs =
      binVisitCount C tStart tEnd obs := by
  rw [binArmCount_def, binArmCount_def, binVisitCount_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  cases (obs t).2.1 <;> by_cases h : tStart ≤ t.val ∧ t.val < tEnd <;> simp [h]

private theorem card_filter_rank_even {α : Type*} [LinearOrder α] (S : Finset α) :
    (S.filter fun t ↦ (S.filter (· < t)).card % 2 = 0).card = (S.card + 1) / 2 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha_not_mem : a ∉ s := fun h ↦ lt_irrefl a (hmax a h)
    have hsplit : ((insert a s).filter fun t ↦ ((insert a s).filter (· < t)).card % 2 = 0) =
        (if s.card % 2 = 0 then {a} else ∅) ∪
          (s.filter fun t ↦ (s.filter (· < t)).card % 2 = 0) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      rcases eq_or_ne t a with hta | hne
      · subst hta
        have hfa : (insert t s).filter (· < t) = s := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hlt⟩ ↦ hx.resolve_left hlt.ne, fun hx ↦ ⟨Or.inr hx, hmax x hx⟩⟩
        rw [hfa]; by_cases hev : s.card % 2 = 0 <;> simp [hev, ha_not_mem]
      · by_cases hts : t ∈ s
        · have hft : (insert a s).filter (· < t) = s.filter (· < t) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert]
            refine ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx.resolve_left ?_, hlt⟩, fun ⟨hx, hlt⟩ ↦ ⟨Or.inr hx, hlt⟩⟩
            rintro rfl; exact not_lt_of_gt (hmax t hts) hlt
          rw [hft]; by_cases hev : s.card % 2 = 0 <;> simp [hne, hts, hev]
        · by_cases hev : s.card % 2 = 0 <;> simp [hne, hts, hev]
    have hdisj : Disjoint (if s.card % 2 = 0 then ({a} : Finset α) else ∅)
        (s.filter fun t ↦ (s.filter (· < t)).card % 2 = 0) := by
      by_cases hev : s.card % 2 = 0 <;> simp [hev, ha_not_mem]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, Finset.card_insert_of_notMem ha_not_mem]
    by_cases hev : s.card % 2 = 0 <;> simp [hev] <;> omega

/-- Under round-robin arm selection on `C` over `[tStart, tEnd)`, `true` is pulled
`(m + 1) / 2` times and `false` is pulled `m / 2` times (`m = binVisitCount`). -/
theorem binArmCount_of_roundRobin {d T : ℕ} (C : Set (Fin d → ℝ)) (tStart tEnd : ℕ)
    (obs : ObsVec d T)
    (hrr : ∀ t : Fin T, tStart ≤ t.val → t.val < tEnd → (obs t).1 ∈ C →
      (obs t).2.1 = decide (priorVisits C tStart t (fun s ↦ (obs s).1) % 2 = 0)) :
    binArmCount C tStart tEnd true obs = (binVisitCount C tStart tEnd obs + 1) / 2 ∧
      binArmCount C tStart tEnd false obs = binVisitCount C tStart tEnd obs / 2 := by
  classical
  set S := (Finset.univ : Finset (Fin T)).filter fun t ↦
    tStart ≤ t.val ∧ t.val < tEnd ∧ (obs t).1 ∈ C
  have hm : binVisitCount C tStart tEnd obs = S.card := by
    rw [binVisitCount_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : tStart ≤ t.val ∧ t.val < tEnd <;> by_cases hx : (obs t).1 ∈ C <;> simp [ht, hx]
  have hpv_eq : ∀ t : Fin T, t.val < tEnd →
      priorVisits C tStart t (fun s ↦ (obs s).1) = (S.filter (· < t)).card := by
    intro t ht2
    rw [priorVisits_def, Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Fin.lt_def]
    by_cases hs1 : tStart ≤ s.val <;> by_cases hslt : s.val < t.val <;>
      by_cases hsx : (obs s).1 ∈ C
    · simp [hs1, hslt, hsx, lt_trans hslt ht2]
    all_goals simp [hs1, hslt, hsx]
  have htrue : binArmCount C tStart tEnd true obs = (S.card + 1) / 2 := by
    rw [binArmCount_def, ← card_filter_rank_even S, Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht1 : tStart ≤ t.val <;> by_cases ht2 : t.val < tEnd <;>
      by_cases htx : (obs t).1 ∈ C
    · simp [ht1, ht2, htx, hrr t ht1 ht2 htx, hpv_eq t ht2]
    all_goals simp [ht1, ht2, htx]
  have hsum := binArmCount_true_add_false C tStart tEnd obs
  exact ⟨by omega, by omega⟩

/-- Conditional mean reward `\bar{f}_C^{(k)} = E[f^{(k)}(X) | X ∈ C]` (`0` when `P_X(C) = 0`). -/
noncomputable def binCondMean {d : ℕ} (P : ContextualBandit d) (C : Set (Fin d → ℝ))
    (k : Bool) : ℝ :=
  if P.covariateLaw.real C = 0 then 0
  else (∫ x in C, meanReward P k x ∂P.covariateLaw) / P.covariateLaw.real C

theorem binCondMean_def {d : ℕ} (P : ContextualBandit d) (C : Set (Fin d → ℝ)) (k : Bool) :
    binCondMean P C k =
      if P.covariateLaw.real C = 0 then 0
      else (∫ x in C, meanReward P k x ∂P.covariateLaw) / P.covariateLaw.real C := by rfl

theorem binCondMean_mem_Icc {d : ℕ} (P : ContextualBandit d) {C : Set (Fin d → ℝ)}
    (hC : MeasurableSet C) (k : Bool) : binCondMean P C k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [binCondMean_def]
  by_cases h0 : P.covariateLaw.real C = 0
  · simp [h0]
  · have hpos : 0 < P.covariateLaw.real C := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    have hint : IntegrableOn (meanReward P k) C P.covariateLaw :=
      (Integrable.of_mem_Icc 0 1 (measurable_meanReward P k).aemeasurable
        (Filter.Eventually.of_forall (meanReward_mem_Icc P k))).integrableOn
    have hlow : 0 ≤ ∫ x in C, meanReward P k x ∂P.covariateLaw :=
      setIntegral_nonneg hC fun x _ ↦ (meanReward_mem_Icc P k x).1
    have hupp : ∫ x in C, meanReward P k x ∂P.covariateLaw ≤ P.covariateLaw.real C :=
      (setIntegral_mono_on hint (integrableOn_const (measure_ne_top _ _)) hC
        fun x _ ↦ (meanReward_mem_Icc P k x).2).trans_eq (by simp)
    exact ⟨div_nonneg hlow hpos.le, (div_le_one hpos).mpr hupp⟩

theorem abs_binCondMean_sub_le {d : ℕ} (P : ContextualBandit d) {C : Set (Fin d → ℝ)}
    (hC : MeasurableSet C) (hpos : 0 < P.covariateLaw.real C) (k : Bool) {val B : ℝ}
    (hB : ∀ y ∈ C, |meanReward P k y - val| ≤ B) : |binCondMean P C k - val| ≤ B := by
  rw [binCondMean_def, ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne']
  have hint_f : IntegrableOn (meanReward P k) C P.covariateLaw :=
    (Integrable.of_mem_Icc 0 1 (measurable_meanReward P k).aemeasurable
      (Filter.Eventually.of_forall (meanReward_mem_Icc P k))).integrableOn
  have hint_c : IntegrableOn (fun _ ↦ val) C P.covariateLaw :=
    integrableOn_const (measure_ne_top _ _)
  have hident : (∫ y in C, meanReward P k y ∂P.covariateLaw) / P.covariateLaw.real C - val =
      (∫ y in C, (meanReward P k y - val) ∂P.covariateLaw) / P.covariateLaw.real C := by
    rw [integral_sub hint_f hint_c, setIntegral_const, smul_eq_mul,
      sub_div, mul_div_cancel_left₀ val hpos.ne']
  rw [hident, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact abs_integral_le_integral_abs.trans
    ((setIntegral_mono_on (hint_f.sub hint_c).abs (integrableOn_const (measure_ne_top _ _))
      hC fun y hy ↦ hB y hy).trans_eq (by simp [mul_comm]))

theorem abs_binCondMean_sub_meanReward_le {d : ℕ} (P : ContextualBandit d) {g : ℕ → ℕ}
    {i : ℕ} {v : BinCoord d g i} {β L : ℝ} (hf : IsHolderSmooth (meanReward P) β L)
    (hpos : 0 < P.covariateLaw.real (binCell d g i v)) (k : Bool) {x : Fin d → ℝ}
    (hx : x ∈ binCell d g i v) :
    |binCondMean P (binCell d g i v) k - meanReward P k x| ≤
      L * (d : ℝ) ^ (β / 2) * (binWidth g i) ^ β :=
  abs_binCondMean_sub_le P (measurableSet_binCell d g i v) hpos k fun _ hy ↦
    abs_sub_le_of_isHolderSmooth_of_mem_binCell hf k hy hx

theorem abs_binCondMean_sub_meanReward_le_of_areNeighborBins {d : ℕ} (P : ContextualBandit d)
    {g : ℕ → ℕ} {i : ℕ} {u v : BinCoord d g i} (huv : AreNeighborBins u v) {β L : ℝ}
    (hf : IsHolderSmooth (meanReward P) β L)
    (hpos : 0 < P.covariateLaw.real (binCell d g i u)) (k : Bool) {x : Fin d → ℝ}
    (hx : x ∈ binCell d g i v) :
    |binCondMean P (binCell d g i u) k - meanReward P k x| ≤
      2 * L * (d : ℝ) ^ (β / 2) * (binWidth g i) ^ β :=
  abs_binCondMean_sub_le P (measurableSet_binCell d g i u) hpos k fun _ hy ↦
    abs_sub_le_of_isHolderSmooth_of_areNeighborBins huv hf k hy hx

/-- Literal uncertainty threshold `U(τ, T, C) = 4 √(log(2 T w^d) / τ)` (`2` when `τ = 0`). -/
noncomputable def paperUncertaintyLevel (d τ T : ℕ) (w : ℝ) : ℝ :=
  if τ = 0 then 2 else 4 * √(Real.log (2 * (T : ℝ) * w ^ d) / (τ : ℝ))

theorem paperUncertaintyLevel_def (d τ T : ℕ) (w : ℝ) :
    paperUncertaintyLevel d τ T w =
      if τ = 0 then 2 else 4 * √(Real.log (2 * (T : ℝ) * w ^ d) / (τ : ℝ)) := by rfl

theorem paperUncertaintyLevel_nonneg (d τ T : ℕ) (w : ℝ) :
    0 ≤ paperUncertaintyLevel d τ T w := by
  rw [paperUncertaintyLevel_def]; split_ifs <;> positivity

/-- Smooth neighbor-regularized elimination threshold incorporating the Hölder oscillation
and geometric-neighbor buffer `12 L d^{β/2} w^β` plus Hoeffding confidence radius. -/
noncomputable def smoothUncertainty (β L : ℝ) (d T τ : ℕ) (w : ℝ) : ℝ :=
  if τ = 0 then 2
  else 12 * L * (d : ℝ) ^ (β / 2) * w ^ β + 4 * √(Real.log (4 * (T : ℝ) ^ 3) / (τ : ℝ))

theorem smoothUncertainty_def (β L : ℝ) (d T τ : ℕ) (w : ℝ) :
    smoothUncertainty β L d T τ w =
      if τ = 0 then 2
      else 12 * L * (d : ℝ) ^ (β / 2) * w ^ β +
        4 * √(Real.log (4 * (T : ℝ) ^ 3) / (τ : ℝ)) := by rfl

theorem smoothUncertainty_nonneg {β L : ℝ} (hL : 0 ≤ L) (d T τ : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ smoothUncertainty β L d T τ w := by
  rw [smoothUncertainty_def]; split_ifs
  · norm_num
  · have := Real.rpow_nonneg (Nat.cast_nonneg d) (β / 2)
    have := Real.rpow_nonneg hw β; positivity

/-- Single-bin successive-elimination filter on an active arm set `arms : Finset Bool`. -/
noncomputable def seEliminate (arms : Finset Bool) (empMean : Bool → ℝ) (thresh : ℝ) :
    Finset Bool :=
  if arms.card ≤ 1 then arms
  else
    let yMax := max (empMean true) (empMean false)
    arms.filter fun k ↦ yMax - empMean k ≤ thresh

theorem seEliminate_def (arms : Finset Bool) (empMean : Bool → ℝ) (thresh : ℝ) :
    seEliminate arms empMean thresh =
      if arms.card ≤ 1 then arms
      else
        let yMax := max (empMean true) (empMean false)
        arms.filter fun k ↦ yMax - empMean k ≤ thresh := by rfl

theorem seEliminate_subset (arms : Finset Bool) (empMean : Bool → ℝ) (thresh : ℝ) :
    seEliminate arms empMean thresh ⊆ arms := by
  rw [seEliminate_def]; split_ifs <;> [exact Finset.Subset.refl _; exact Finset.filter_subset _ _]

theorem seEliminate_pair {empMean : Bool → ℝ} {thresh : ℝ} (hth : 0 ≤ thresh) :
    seEliminate {true, false} empMean thresh =
      if empMean true - empMean false > thresh then {true}
      else if empMean false - empMean true > thresh then {false}
      else {true, false} := by
  rw [seEliminate_def]
  have hcard : ¬ ({true, false} : Finset Bool).card ≤ 1 := by decide
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcard]; dsimp only
  split_ifs with h1 h2
  · have hmax : max (empMean true) (empMean false) = empMean true := max_eq_left (by linarith)
    ext k; cases k <;> simp [hmax] <;> linarith
  · have hmax : max (empMean true) (empMean false) = empMean false := max_eq_right (by linarith)
    ext k; cases k <;> simp [hmax] <;> linarith
  · ext k; cases k <;> simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      true_or, or_true, true_and, iff_true] <;>
      (rcases max_choice (empMean true) (empMean false) with hm | hm <;> rw [hm] <;> linarith)

theorem seEliminate_nonempty {arms : Finset Bool} (hne : arms.Nonempty) (empMean : Bool → ℝ)
    {thresh : ℝ} (hth : 0 ≤ thresh) : (seEliminate arms empMean thresh).Nonempty := by
  by_cases hc : arms.card ≤ 1
  · rw [seEliminate_def, ite_eq_left_iff.mpr fun h ↦ absurd hc h]; exact hne
  · have hdec : ∀ s : Finset Bool, ¬ s.card ≤ 1 → s = {true, false} := by decide
    rw [hdec arms hc, seEliminate_pair hth]; split_ifs <;> simp

/-- Deterministic tie-broken maximizer of `score : BinCoord d g i → ℕ` over `neighborFinset u`. -/
def bestNeighbor {d : ℕ} {g : ℕ → ℕ} {i : ℕ} (u : BinCoord d g i)
    (score : BinCoord d g i → ℕ) : BinCoord d g i :=
  let maxScore := (neighborFinset u).sup score
  let cands := (neighborFinset u).filter fun u' ↦ score u' = maxScore
  have hcands : cands.Nonempty := by
    rcases Finset.exists_mem_eq_sup (neighborFinset u) (nonempty_neighborFinset u) score with
      ⟨w, hw, hsup⟩
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, hsup.symm⟩⟩
  finPiFinEquiv.symm ((cands.image finPiFinEquiv).min' (hcands.image finPiFinEquiv))

theorem bestNeighbor_spec {d : ℕ} {g : ℕ → ℕ} {i : ℕ} (u : BinCoord d g i)
    (score : BinCoord d g i → ℕ) :
    AreNeighborBins u (bestNeighbor u score) ∧
      ∀ u' : BinCoord d g i, AreNeighborBins u u' → score u' ≤ score (bestNeighbor u score) := by
  set maxScore := (neighborFinset u).sup score
  set cands := (neighborFinset u).filter fun u' ↦ score u' = maxScore
  have hcands : cands.Nonempty := by
    rcases Finset.exists_mem_eq_sup (neighborFinset u) (nonempty_neighborFinset u) score with
      ⟨w, hw, hsup⟩
    exact ⟨w, Finset.mem_filter.mpr ⟨hw, hsup.symm⟩⟩
  rcases Finset.mem_image.mp (Finset.min'_mem (cands.image finPiFinEquiv)
    (hcands.image finPiFinEquiv)) with ⟨w, hw_mem, hw_eq⟩
  have hbest_eq : bestNeighbor u score = w := by
    change finPiFinEquiv.symm ((cands.image finPiFinEquiv).min' _) = w
    rw [← hw_eq, Equiv.symm_apply_apply]
  rw [hbest_eq]; rcases Finset.mem_filter.mp hw_mem with ⟨hw_nb, hw_sc⟩
  exact ⟨mem_neighborFinset_iff.mp hw_nb, fun u' hu' ↦
    hw_sc ▸ Finset.le_sup (f := score) (mem_neighborFinset_iff.mpr hu')⟩

end EmpiricalStats

/-! ### `BaSEDB` and `RoBIN` policies and `runPolicy` characterizations -/

section PoliciesAndRunPolicy

private noncomputable def treeStepOwn {d T : ℕ} {g : ℕ → ℕ} (tGrid minCount : ℕ → ℕ)
    (threshFn : (i : ℕ) → BinCoord d g i → ObsVec d T → ℝ) (i : ℕ)
    (preOf : BinCoord d g i → ObsVec d T → Finset Bool)
    (u : BinCoord d g i) (obs : ObsVec d T) : Finset Bool :=
  let pre := preOf u obs
  let C := binCell d g i u
  if pre.card ≤ 1 then pre
  else if minCount i ≤ binVisitCount C (tGrid (i - 1)) (tGrid i) obs then
    seEliminate pre (fun k ↦ binEmpMean C (tGrid (i - 1)) (tGrid i) k obs) (threshFn i u obs)
  else pre

private noncomputable def treeStepPost {d T : ℕ} {g : ℕ → ℕ} (tGrid minCount : ℕ → ℕ)
    (threshFn : (i : ℕ) → BinCoord d g i → ObsVec d T → ℝ) (i : ℕ)
    (preOf : BinCoord d g i → ObsVec d T → Finset Bool)
    (u : BinCoord d g i) (obs : ObsVec d T) : Finset Bool :=
  let pre := preOf u obs
  let C := binCell d g i u
  if pre.card ≤ 1 then pre
  else if minCount i ≤ binVisitCount C (tGrid (i - 1)) (tGrid i) obs then
    treeStepOwn tGrid minCount threshFn i preOf u obs
  else
    let uStar := bestNeighbor u fun u' ↦
      binVisitCount (binCell d g i u') (tGrid (i - 1)) (tGrid i) obs
    if minCount i ≤ binVisitCount (binCell d g i uStar) (tGrid (i - 1)) (tGrid i) obs then
      treeStepOwn tGrid minCount threshFn i preOf uStar obs
    else pre

private noncomputable def treeBatchState (d T : ℕ) (g tGrid minCount : ℕ → ℕ)
    (threshFn : (i : ℕ) → BinCoord d g i → ObsVec d T → ℝ) :
    (i : ℕ) → BinCoord d g i → ObsVec d T → Finset Bool × Finset Bool × Finset Bool
  | 0 => fun _ _ ↦ ({true, false}, {true, false}, {true, false})
  | 1 =>
    let preOf : BinCoord d g 1 → ObsVec d T → Finset Bool := fun _ _ ↦ {true, false}
    fun u obs ↦ (preOf u obs, treeStepOwn tGrid minCount threshFn 1 preOf u obs,
      treeStepPost tGrid minCount threshFn 1 preOf u obs)
  | m + 2 =>
    let preOf : BinCoord d g (m + 2) → ObsVec d T → Finset Bool := fun u obs ↦
      (treeBatchState d T g tGrid minCount threshFn (m + 1) (parentCoord d g (m + 1) u) obs).2.2
    fun u obs ↦ (preOf u obs, treeStepOwn tGrid minCount threshFn (m + 2) preOf u obs,
      treeStepPost tGrid minCount threshFn (m + 2) preOf u obs)

private theorem treeBatchState_zero (d T : ℕ) (g tGrid minCount : ℕ → ℕ)
    (threshFn : (i : ℕ) → BinCoord d g i → ObsVec d T → ℝ) (u : BinCoord d g 0)
    (obs : ObsVec d T) :
    treeBatchState d T g tGrid minCount threshFn 0 u obs =
      ({true, false}, {true, false}, {true, false}) := rfl

private theorem treeBatchState_one (d T : ℕ) (g tGrid minCount : ℕ → ℕ)
    (threshFn : (i : ℕ) → BinCoord d g i → ObsVec d T → ℝ) (u : BinCoord d g 1)
    (obs : ObsVec d T) :
    treeBatchState d T g tGrid minCount threshFn 1 u obs =
      ({true, false}, treeStepOwn tGrid minCount threshFn 1 (fun _ _ ↦ {true, false}) u obs,
        treeStepPost tGrid minCount threshFn 1 (fun _ _ ↦ {true, false}) u obs) := rfl

private theorem treeBatchState_succ_succ (d T : ℕ) (g tGrid minCount : ℕ → ℕ)
    (threshFn : (i : ℕ) → BinCoord d g i → ObsVec d T → ℝ) (m : ℕ)
    (u : BinCoord d g (m + 2)) (obs : ObsVec d T) :
    treeBatchState d T g tGrid minCount threshFn (m + 2) u obs =
      let preOf : BinCoord d g (m + 2) → ObsVec d T → Finset Bool := fun w o ↦
        (treeBatchState d T g tGrid minCount threshFn (m + 1) (parentCoord d g (m + 1) w) o).2.2
      (preOf u obs, treeStepOwn tGrid minCount threshFn (m + 2) preOf u obs,
        treeStepPost tGrid minCount threshFn (m + 2) preOf u obs) := rfl

private theorem treeBatchState_nonempty {d T : ℕ} {g tGrid minCount : ℕ → ℕ}
    {threshFn : (i : ℕ) → BinCoord d g i → ObsVec d T → ℝ}
    (hth : ∀ i u obs, 0 ≤ threshFn i u obs) (i : ℕ) (obs : ObsVec d T) :
    ∀ u : BinCoord d g i,
      (treeBatchState d T g tGrid minCount threshFn i u obs).1.Nonempty ∧
      (treeBatchState d T g tGrid minCount threshFn i u obs).2.1.Nonempty ∧
      (treeBatchState d T g tGrid minCount threshFn i u obs).2.2.Nonempty := by
  have hown_ne : ∀ {j : ℕ} {preOf : BinCoord d g j → ObsVec d T → Finset Bool},
      (∀ w, (preOf w obs).Nonempty) → ∀ w,
        (treeStepOwn tGrid minCount threshFn j preOf w obs).Nonempty := by
    intro j preOf hpre w; dsimp only [treeStepOwn]; split_ifs
    · exact hpre w
    · exact seEliminate_nonempty (hpre w) _ (hth j w obs)
    · exact hpre w
  have hpost_ne : ∀ {j : ℕ} {preOf : BinCoord d g j → ObsVec d T → Finset Bool},
      (∀ w, (preOf w obs).Nonempty) → ∀ w,
        (treeStepPost tGrid minCount threshFn j preOf w obs).Nonempty := by
    intro j preOf hpre w; dsimp only [treeStepPost]; split_ifs
    · exact hpre w
    · exact hown_ne hpre w
    · exact hown_ne hpre _
    · exact hpre w
  have htf_ne : ({true, false} : Finset Bool).Nonempty := ⟨true, by decide⟩
  induction i with
  | zero => intro u; rw [treeBatchState_zero]; exact ⟨htf_ne, htf_ne, htf_ne⟩
  | succ n ih =>
    rcases n with _ | m
    · intro u; rw [treeBatchState_one]
      have hpre : ∀ _ : BinCoord d g 1, ({true, false} : Finset Bool).Nonempty := fun _ ↦ htf_ne
      exact ⟨htf_ne, hown_ne hpre u, hpost_ne hpre u⟩
    · intro u; rw [treeBatchState_succ_succ]
      have hpre : ∀ w : BinCoord d g (m + 2),
          (treeBatchState d T g tGrid minCount threshFn (m + 1)
            (parentCoord d g (m + 1) w) obs).2.2.Nonempty := fun w ↦ (ih _).2.2
      exact ⟨hpre u, hown_ne hpre u, hpost_ne hpre u⟩

private theorem measurableSet_eq_ite {Ω α : Type*} [MeasurableSpace Ω] {P : Ω → Prop}
    [DecidablePred P] (hP : MeasurableSet {ω | P ω}) {f g : Ω → α} {S : α}
    (hf : MeasurableSet {ω | f ω = S}) (hg : MeasurableSet {ω | g ω = S}) :
    MeasurableSet {ω | (if P ω then f ω else g ω) = S} := by
  have heq : {ω | (if P ω then f ω else g ω) = S} =
      ({ω | P ω} ∩ {ω | f ω = S}) ∪ ({ω | P ω}ᶜ ∩ {ω | g ω = S}) := by
    ext ω; by_cases h : P ω <;> simp [h]
  rw [heq]; exact (hP.inter hf).union (hP.compl.inter hg)

private theorem measurableSet_eq_seEliminate {Ω : Type*} [MeasurableSpace Ω]
    {arms : Ω → Finset Bool} (harms : ∀ S : Finset Bool, MeasurableSet {ω | arms ω = S})
    {emp : Bool → Ω → ℝ} (hemp : ∀ k, Measurable (emp k))
    {th : Ω → ℝ} (hth : Measurable th) (S : Finset Bool) :
    MeasurableSet {ω | seEliminate (arms ω) (fun k ↦ emp k ω) (th ω) = S} := by
  have hunion : {ω | seEliminate (arms ω) (fun k ↦ emp k ω) (th ω) = S} =
      ⋃ A : Finset Bool, ({ω | arms ω = A} ∩
        {ω | seEliminate A (fun k ↦ emp k ω) (th ω) = S}) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨arms ω, rfl, h⟩, fun ⟨A, hA, hS⟩ ↦ hA.symm ▸ hS⟩
  rw [hunion]; refine MeasurableSet.iUnion fun A ↦ (harms A).inter ?_
  by_cases hA : A.card ≤ 1
  · have heq : {ω | seEliminate A (fun k ↦ emp k ω) (th ω) = S} = {ω | A = S} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      rw [seEliminate_def, ite_eq_left_iff.mpr fun h ↦ absurd hA h]
    rw [heq]; exact MeasurableSet.const (A = S)
  · have hpair : ∀ B : Finset Bool, ¬ B.card ≤ 1 → B = {true, false} := by decide
    rw [hpair A hA]
    have hyMax : Measurable fun ω ↦ max (emp true ω) (emp false ω) := (hemp true).max (hemp false)
    have hmem : ∀ k : Bool, MeasurableSet {ω | k ∈ seEliminate {true, false}
        (fun b ↦ emp b ω) (th ω)} := fun k ↦ by
      have hk : {ω | k ∈ seEliminate {true, false} (fun b ↦ emp b ω) (th ω)} =
          {ω | max (emp true ω) (emp false ω) - emp k ω ≤ th ω} := by
        ext ω; simp only [Set.mem_ofPred_eq]; rw [seEliminate_def]
        have hc : ¬ ({true, false} : Finset Bool).card ≤ 1 := by decide
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]; cases k <;> simp
      rw [hk]; exact measurableSet_le (hyMax.sub (hemp k)) hth
    have hS_eq : {ω | seEliminate {true, false} (fun b ↦ emp b ω) (th ω) = S} =
        (if true ∈ S then {ω | true ∈ seEliminate {true, false} (fun b ↦ emp b ω) (th ω)}
          else {ω | true ∈ seEliminate {true, false} (fun b ↦ emp b ω) (th ω)}ᶜ) ∩
        (if false ∈ S then {ω | false ∈ seEliminate {true, false} (fun b ↦ emp b ω) (th ω)}
          else {ω | false ∈ seEliminate {true, false} (fun b ↦ emp b ω) (th ω)}ᶜ) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.ext_iff]
      refine ⟨fun hall ↦ ⟨?_, ?_⟩, fun ⟨ht, hf⟩ b ↦ ?_⟩
      · by_cases ht : true ∈ S <;> simp [ht, hall true]
      · by_cases hf : false ∈ S <;> simp [hf, hall false]
      · cases b
        · by_cases hfs : false ∈ S <;> simp [hfs] at hf <;> simp [hfs, hf]
        · by_cases hts : true ∈ S <;> simp [hts] at ht <;> simp [hts, ht]
    rw [hS_eq]; refine MeasurableSet.inter ?_ ?_
    · split_ifs <;> [exact hmem true; exact (hmem true).compl]
    · split_ifs <;> [exact hmem false; exact (hmem false).compl]

private theorem measurableSet_treeBatchState {d T : ℕ} {g tGrid minCount : ℕ → ℕ}
    {threshFn : (i : ℕ) → BinCoord d g i → ObsVec d T → ℝ}
    (hth : ∀ i u, Measurable (threshFn i u)) (i : ℕ) :
    ∀ (u : BinCoord d g i) (S : Finset Bool),
      MeasurableSet {obs : ObsVec d T |
        (treeBatchState d T g tGrid minCount threshFn i u obs).1 = S} ∧
      MeasurableSet {obs : ObsVec d T |
        (treeBatchState d T g tGrid minCount threshFn i u obs).2.1 = S} ∧
      MeasurableSet {obs : ObsVec d T |
        (treeBatchState d T g tGrid minCount threshFn i u obs).2.2 = S} := by
  have hstep : ∀ (j : ℕ) (preOf : BinCoord d g j → ObsVec d T → Finset Bool),
      (∀ w S, MeasurableSet {obs | preOf w obs = S}) →
      ∀ (u : BinCoord d g j) (S : Finset Bool),
        MeasurableSet {obs | treeStepOwn tGrid minCount threshFn j preOf u obs = S} ∧
        MeasurableSet {obs | treeStepPost tGrid minCount threshFn j preOf u obs = S} := by
    intro j preOf hpre u S
    have hle1 : ∀ w, MeasurableSet {obs | (preOf w obs).card ≤ 1} := fun w ↦ by
      have : {obs | (preOf w obs).card ≤ 1} =
          ⋃ (A : Finset Bool) (_ : A.card ≤ 1), {obs | preOf w obs = A} := by ext; simp
      rw [this]; exact MeasurableSet.iUnion fun A ↦ MeasurableSet.iUnion fun _ ↦ hpre w A
    have hown : ∀ w S', MeasurableSet
        {obs | treeStepOwn tGrid minCount threshFn j preOf w obs = S'} := fun w S' ↦ by
      have hCw := measurableSet_binCell d g j w
      have hcnt := measurable_binVisitCount (T := T) hCw (tGrid (j - 1)) (tGrid j)
      have hse := measurableSet_eq_seEliminate (hpre w)
        (fun k ↦ measurable_binEmpMean hCw (tGrid (j - 1)) (tGrid j) k) (hth j w) S'
      exact measurableSet_eq_ite (hle1 w) (hpre w S')
        (measurableSet_eq_ite (measurableSet_le measurable_const hcnt) hse (hpre w S'))
    refine ⟨hown u S, ?_⟩
    have hbest_m : Measurable fun obs : ObsVec d T ↦ bestNeighbor u fun u' ↦
        binVisitCount (binCell d g j u') (tGrid (j - 1)) (tGrid j) obs :=
      (measurable_of_countable (bestNeighbor u)).comp (Measurable.of_eval fun u' ↦
        measurable_binVisitCount (measurableSet_binCell d g j u') (tGrid (j - 1)) (tGrid j))
    have hfb : MeasurableSet {obs : ObsVec d T |
        (let uStar := bestNeighbor u fun u' ↦
          binVisitCount (binCell d g j u') (tGrid (j - 1)) (tGrid j) obs
        if minCount j ≤ binVisitCount (binCell d g j uStar) (tGrid (j - 1)) (tGrid j) obs then
          treeStepOwn tGrid minCount threshFn j preOf uStar obs
        else preOf u obs) = S} := by
      have hun : {obs : ObsVec d T |
          (let uStar := bestNeighbor u fun u' ↦
            binVisitCount (binCell d g j u') (tGrid (j - 1)) (tGrid j) obs
          if minCount j ≤ binVisitCount (binCell d g j uStar) (tGrid (j - 1)) (tGrid j) obs then
            treeStepOwn tGrid minCount threshFn j preOf uStar obs
          else preOf u obs) = S} =
          ⋃ w : BinCoord d g j, {obs | (bestNeighbor u fun u' ↦
              binVisitCount (binCell d g j u') (tGrid (j - 1)) (tGrid j) obs) = w} ∩
            {obs | (if minCount j ≤
                binVisitCount (binCell d g j w) (tGrid (j - 1)) (tGrid j) obs then
              treeStepOwn tGrid minCount threshFn j preOf w obs else preOf u obs) = S} := by
        ext obs; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨w, hw, hS⟩ ↦ hw.symm ▸ hS⟩
      rw [hun]; refine MeasurableSet.iUnion fun w ↦
        (measurableSet_eq_fun hbest_m measurable_const).inter ?_
      exact measurableSet_eq_ite (measurableSet_le measurable_const
        (measurable_binVisitCount (measurableSet_binCell d g j w) (tGrid (j - 1)) (tGrid j)))
        (hown w S) (hpre u S)
    exact measurableSet_eq_ite (hle1 u) (hpre u S) (measurableSet_eq_ite
      (measurableSet_le measurable_const
        (measurable_binVisitCount (measurableSet_binCell d g j u) (tGrid (j - 1)) (tGrid j)))
      (hown u S) hfb)
  induction i with
  | zero =>
    intro u S; simp only [treeBatchState_zero]
    exact ⟨MeasurableSet.const _, MeasurableSet.const _, MeasurableSet.const _⟩
  | succ n ih =>
    rcases n with _ | m
    · intro u S; dsimp only [treeBatchState]
      have hs := hstep 1 (fun _ _ ↦ {true, false}) (fun _ _ ↦ MeasurableSet.const _) u S
      exact ⟨MeasurableSet.const _, hs.1, hs.2⟩
    · intro u S; simp only [treeBatchState_succ_succ]
      have hpre : ∀ (w : BinCoord d g (m + 2)) (S' : Finset Bool),
          MeasurableSet {obs | (treeBatchState d T g tGrid minCount threshFn (m + 1)
            (parentCoord d g (m + 1) w) obs).2.2 = S'} := fun w S' ↦ (ih _ S').2.2
      have hs := hstep (m + 2) _ hpre u S
      exact ⟨hpre u S, hs.1, hs.2⟩

private theorem treeBatchState_maskObs {d T : ℕ} {g tGrid minCount : ℕ → ℕ}
    {threshFn : (i : ℕ) → BinCoord d g i → ObsVec d T → ℝ}
    (hth_mask : ∀ j {k}, tGrid j ≤ k → ∀ w obs, threshFn j w (maskObs k obs) = threshFn j w obs) :
    ∀ {i k : ℕ}, (∀ r < i - 1, tGrid r ≤ tGrid (r + 1)) → tGrid (i - 1) ≤ k →
      ∀ (obs : ObsVec d T),
        (∀ u : BinCoord d g i,
          (treeBatchState d T g tGrid minCount threshFn i u (maskObs k obs)).1 =
            (treeBatchState d T g tGrid minCount threshFn i u obs).1) ∧
        (tGrid i ≤ k → ∀ u : BinCoord d g i,
          (treeBatchState d T g tGrid minCount threshFn i u (maskObs k obs)).2 =
            (treeBatchState d T g tGrid minCount threshFn i u obs).2) := by
  have hstep_mask : ∀ (j : ℕ) {k : ℕ} (hk : tGrid j ≤ k)
      (preOf : BinCoord d g j → ObsVec d T → Finset Bool) (obs : ObsVec d T)
      (hpre : ∀ w, preOf w (maskObs k obs) = preOf w obs) (u : BinCoord d g j),
      treeStepOwn tGrid minCount threshFn j preOf u (maskObs k obs) =
        treeStepOwn tGrid minCount threshFn j preOf u obs ∧
      treeStepPost tGrid minCount threshFn j preOf u (maskObs k obs) =
        treeStepPost tGrid minCount threshFn j preOf u obs := by
    intro j k hk preOf obs hpre u
    have hown : ∀ w, treeStepOwn tGrid minCount threshFn j preOf w (maskObs k obs) =
        treeStepOwn tGrid minCount threshFn j preOf w obs := fun w ↦ by
      dsimp only [treeStepOwn]
      simp only [hpre w, binVisitCount_maskObs _ hk, binEmpMean_maskObs _ hk, hth_mask j hk w obs]
    refine ⟨hown u, ?_⟩; dsimp only [treeStepPost]
    simp only [hpre u, binVisitCount_maskObs _ hk, hown]
  intro i; induction i with
  | zero => intro _ _ _ _; exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  | succ n ih =>
    intro k hmono hk obs
    rcases n with _ | m
    · refine ⟨fun _ ↦ rfl, fun hk1 u ↦ ?_⟩
      rw [treeBatchState_one, treeBatchState_one]
      have hs := hstep_mask 1 hk1 (fun _ _ ↦ {true, false}) obs (fun _ ↦ rfl) u
      exact Prod.ext hs.1 hs.2
    · have hih := ih (fun r hr ↦ hmono r (by omega))
        ((hmono m (by omega)).trans hk) obs
      let preOf : BinCoord d g (m + 2) → ObsVec d T → Finset Bool := fun w o ↦
        (treeBatchState d T g tGrid minCount threshFn (m + 1) (parentCoord d g (m + 1) w) o).2.2
      have hpre : ∀ w : BinCoord d g (m + 2), preOf w (maskObs k obs) = preOf w obs :=
        fun w ↦ congrArg Prod.snd (hih.2 hk (parentCoord d g (m + 1) w))
      refine ⟨fun u ↦ ?_, fun hk2 u ↦ ?_⟩
      · rw [treeBatchState_succ_succ, treeBatchState_succ_succ]; exact hpre u
      · rw [treeBatchState_succ_succ, treeBatchState_succ_succ]
        have hs := hstep_mask (m + 2) hk2 preOf obs hpre u
        exact Prod.ext hs.1 hs.2

private noncomputable def paperThreshFn (d T : ℕ) (g tGrid : ℕ → ℕ) (i : ℕ)
    (v : BinCoord d g i) (obs : ObsVec d T) : ℝ :=
  paperUncertaintyLevel d
    (binVisitCount (binCell d g i v) (tGrid (i - 1)) (tGrid i) obs) T (binWidth g i)

private noncomputable def roBINThreshFn (β L : ℝ) (d T : ℕ) (g tGrid : ℕ → ℕ) (i : ℕ)
    (u : BinCoord d g i) (obs : ObsVec d T) : ℝ :=
  let C := binCell d g i u
  smoothUncertainty β L d T
    (min (binArmCount C (tGrid (i - 1)) (tGrid i) true obs)
      (binArmCount C (tGrid (i - 1)) (tGrid i) false obs)) (binWidth g i)

/-- Pre-batch active arm set `\mathcal{I}_C` entering 1-indexed batch `i` in `BaSEDB`. -/
noncomputable def paperPreBatchArms (d T : ℕ) (g tGrid : ℕ → ℕ) (i : ℕ)
    (v : BinCoord d g i) (obs : ObsVec d T) : Finset Bool :=
  (treeBatchState d T g tGrid (fun _ ↦ 0) (paperThreshFn d T g tGrid) i v obs).1

/-- Post-batch active arm set `\mathcal{I}_C'` after 1-indexed batch `i` in `BaSEDB`. -/
noncomputable def paperPostBatchArms (d T : ℕ) (g tGrid : ℕ → ℕ) (i : ℕ)
    (v : BinCoord d g i) (obs : ObsVec d T) : Finset Bool :=
  (treeBatchState d T g tGrid (fun _ ↦ 0) (paperThreshFn d T g tGrid) i v obs).2.2

@[simp, grind =]
theorem paperPreBatchArms_one (d T : ℕ) (g tGrid : ℕ → ℕ) (v : BinCoord d g 1)
    (obs : ObsVec d T) : paperPreBatchArms d T g tGrid 1 v obs = {true, false} := by rfl

@[simp, grind =]
theorem paperPreBatchArms_succ (d T : ℕ) (g tGrid : ℕ → ℕ) (m : ℕ)
    (v : BinCoord d g (m + 2)) (obs : ObsVec d T) :
    paperPreBatchArms d T g tGrid (m + 2) v obs =
      paperPostBatchArms d T g tGrid (m + 1) (parentCoord d g (m + 1) v) obs := by rfl

theorem paperPostBatchArms_eq_seEliminate (d T : ℕ) (g tGrid : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i)
    (v : BinCoord d g i) (obs : ObsVec d T) :
    paperPostBatchArms d T g tGrid i v obs =
      let C := binCell d g i v
      seEliminate (paperPreBatchArms d T g tGrid i v obs)
        (fun k ↦ binEmpMean C (tGrid (i - 1)) (tGrid i) k obs)
        (paperUncertaintyLevel d (binVisitCount C (tGrid (i - 1)) (tGrid i) obs) T
          (binWidth g i)) := by
  have hstep : ∀ (pre : Finset Bool) (emp : Bool → ℝ) (th : ℝ),
      (if pre.card ≤ 1 then pre else if pre.card ≤ 1 then pre else seEliminate pre emp th) =
        seEliminate pre emp th := by
    intro pre emp th; rw [seEliminate_def]; split_ifs <;> rfl
  rcases i with _ | n
  · omega
  · rcases n with _ | m
    · dsimp only [paperPostBatchArms, paperPreBatchArms]
      rw [treeBatchState_one]; dsimp only [treeStepPost, treeStepOwn, paperThreshFn]
      simp only [Nat.zero_le, ↓reduceIte]; exact hstep _ _ _
    · dsimp only [paperPostBatchArms, paperPreBatchArms]
      rw [treeBatchState_succ_succ]; dsimp only [treeStepPost, treeStepOwn, paperThreshFn]
      simp only [Nat.zero_le, ↓reduceIte]; exact hstep _ _ _

theorem paperBatchArms_nonempty (d T : ℕ) (g tGrid : ℕ → ℕ) (i : ℕ)
    (v : BinCoord d g i) (obs : ObsVec d T) :
    (paperPreBatchArms d T g tGrid i v obs).Nonempty ∧
      (paperPostBatchArms d T g tGrid i v obs).Nonempty := by
  have h := treeBatchState_nonempty (d := d) (T := T) (g := g) (tGrid := tGrid)
    (minCount := fun _ ↦ 0) (threshFn := paperThreshFn d T g tGrid)
    (fun j w o ↦ paperUncertaintyLevel_nonneg d
      (binVisitCount (binCell d g j w) (tGrid (j - 1)) (tGrid j) o) T (binWidth g j)) i obs v
  exact ⟨h.1, h.2.2⟩

/-- Pre-batch active arm set entering 1-indexed batch `i` under `RoBIN`. -/
noncomputable def roBINPreArms (β L : ℝ) (d T : ℕ) (g tGrid minCount : ℕ → ℕ) (i : ℕ)
    (u : BinCoord d g i) (obs : ObsVec d T) : Finset Bool :=
  (treeBatchState d T g tGrid minCount (roBINThreshFn β L d T g tGrid) i u obs).1

/-- Own-sample post-elimination arm set at 1-indexed batch `i` under `RoBIN`. -/
noncomputable def roBINOwnPost (β L : ℝ) (d T : ℕ) (g tGrid minCount : ℕ → ℕ) (i : ℕ)
    (u : BinCoord d g i) (obs : ObsVec d T) : Finset Bool :=
  (treeBatchState d T g tGrid minCount (roBINThreshFn β L d T g tGrid) i u obs).2.1

/-- Neighbor-regularized post-batch arm set after 1-indexed batch `i` under `RoBIN`. -/
noncomputable def roBINPostArms (β L : ℝ) (d T : ℕ) (g tGrid minCount : ℕ → ℕ) (i : ℕ)
    (u : BinCoord d g i) (obs : ObsVec d T) : Finset Bool :=
  (treeBatchState d T g tGrid minCount (roBINThreshFn β L d T g tGrid) i u obs).2.2

@[simp, grind =]
theorem roBINPreArms_one (β L : ℝ) (d T : ℕ) (g tGrid minCount : ℕ → ℕ)
    (u : BinCoord d g 1) (obs : ObsVec d T) :
    roBINPreArms β L d T g tGrid minCount 1 u obs = {true, false} := by rfl

@[simp, grind =]
theorem roBINPreArms_succ (β L : ℝ) (d T : ℕ) (g tGrid minCount : ℕ → ℕ) (m : ℕ)
    (v : BinCoord d g (m + 2)) (obs : ObsVec d T) :
    roBINPreArms β L d T g tGrid minCount (m + 2) v obs =
      roBINPostArms β L d T g tGrid minCount (m + 1) (parentCoord d g (m + 1) v) obs := by rfl

theorem roBINOwnPost_eq (β L : ℝ) (d T : ℕ) (g tGrid minCount : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i)
    (u : BinCoord d g i) (obs : ObsVec d T) :
    roBINOwnPost β L d T g tGrid minCount i u obs =
      let pre := roBINPreArms β L d T g tGrid minCount i u obs
      let C := binCell d g i u
      if pre.card ≤ 1 then pre
      else if minCount i ≤ binVisitCount C (tGrid (i - 1)) (tGrid i) obs then
        seEliminate pre (fun k ↦ binEmpMean C (tGrid (i - 1)) (tGrid i) k obs)
          (smoothUncertainty β L d T
            (min (binArmCount C (tGrid (i - 1)) (tGrid i) true obs)
              (binArmCount C (tGrid (i - 1)) (tGrid i) false obs)) (binWidth g i))
      else pre := by
  rcases i with _ | _ | m <;> [omega; rfl; rfl]

theorem roBINPostArms_eq (β L : ℝ) (d T : ℕ) (g tGrid minCount : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i)
    (u : BinCoord d g i) (obs : ObsVec d T) :
    roBINPostArms β L d T g tGrid minCount i u obs =
      let pre := roBINPreArms β L d T g tGrid minCount i u obs
      let C := binCell d g i u
      if pre.card ≤ 1 then pre
      else if minCount i ≤ binVisitCount C (tGrid (i - 1)) (tGrid i) obs then
        roBINOwnPost β L d T g tGrid minCount i u obs
      else
        let uStar := bestNeighbor u fun u' ↦
          binVisitCount (binCell d g i u') (tGrid (i - 1)) (tGrid i) obs
        if minCount i ≤ binVisitCount (binCell d g i uStar) (tGrid (i - 1)) (tGrid i) obs then
          roBINOwnPost β L d T g tGrid minCount i uStar obs
        else pre := by
  rcases i with _ | _ | m <;> [omega; rfl; rfl]

theorem roBINArms_nonempty {β L : ℝ} (hL : 0 ≤ L) (d T : ℕ) (g tGrid minCount : ℕ → ℕ)
    (i : ℕ) (obs : ObsVec d T) (u : BinCoord d g i) :
    (roBINPreArms β L d T g tGrid minCount i u obs).Nonempty ∧
    (roBINOwnPost β L d T g tGrid minCount i u obs).Nonempty ∧
    (roBINPostArms β L d T g tGrid minCount i u obs).Nonempty :=
  treeBatchState_nonempty (threshFn := roBINThreshFn β L d T g tGrid)
    (fun j _ _ ↦ smoothUncertainty_nonneg hL d T _ (binWidth_nonneg g j)) i obs u

/-- Own-sample elimination certificate at level `r` on bin `w` eliminating arm `!k`. -/
def IsRoBINOwnCert (β L : ℝ) (d T : ℕ) (g tGrid minCount : ℕ → ℕ) (r : ℕ)
    (w : BinCoord d g r) (obs : ObsVec d T) (k : Bool) : Prop :=
  roBINPreArms β L d T g tGrid minCount r w obs = {true, false} ∧
    minCount r ≤ binVisitCount (binCell d g r w) (tGrid (r - 1)) (tGrid r) obs ∧
    seEliminate {true, false}
      (fun b ↦ binEmpMean (binCell d g r w) (tGrid (r - 1)) (tGrid r) b obs)
      (smoothUncertainty β L d T
        (min (binArmCount (binCell d g r w) (tGrid (r - 1)) (tGrid r) true obs)
          (binArmCount (binCell d g r w) (tGrid (r - 1)) (tGrid r) false obs))
        (binWidth g r)) = {k}

theorem isRoBINOwnCert_def (β L : ℝ) (d T : ℕ) (g tGrid minCount : ℕ → ℕ) (r : ℕ)
    (w : BinCoord d g r) (obs : ObsVec d T) (k : Bool) :
    IsRoBINOwnCert β L d T g tGrid minCount r w obs k ↔
      roBINPreArms β L d T g tGrid minCount r w obs = {true, false} ∧
        minCount r ≤ binVisitCount (binCell d g r w) (tGrid (r - 1)) (tGrid r) obs ∧
        seEliminate {true, false}
          (fun b ↦ binEmpMean (binCell d g r w) (tGrid (r - 1)) (tGrid r) b obs)
          (smoothUncertainty β L d T
            (min (binArmCount (binCell d g r w) (tGrid (r - 1)) (tGrid r) true obs)
              (binArmCount (binCell d g r w) (tGrid (r - 1)) (tGrid r) false obs))
            (binWidth g r)) = {k} := by rfl

/-- **Geometric-series stopped-arm certificate for `RoBIN`**: whenever `roBINPostArms` reduces to
`{k}`, some well-sampled `(r, w)` (`1 ≤ r ≤ i`) satisfies `IsRoBINOwnCert` within `ℓ_∞` distance
`∑_{s = r}^i 2 w_s` of every point in `binCell d g i u`. -/
theorem exists_ownElim_of_roBINPostArms_singleton {β L : ℝ} {d T : ℕ}
    {g tGrid minCount : ℕ → ℕ} {i : ℕ} (hi : 1 ≤ i) {u : BinCoord d g i} {obs : ObsVec d T}
    {k : Bool} (hpost : roBINPostArms β L d T g tGrid minCount i u obs = {k}) :
    ∃ r ∈ Finset.Icc 1 i, ∃ w : BinCoord d g r,
      IsRoBINOwnCert β L d T g tGrid minCount r w obs k ∧
      ∀ x ∈ binCell d g i u, ∀ y ∈ binCell d g r w,
        ‖x - y‖ ≤ ∑ s ∈ Finset.Icc r i, 2 * binWidth g s := by
  induction i with
  | zero => omega
  | succ n ih =>
    have hpair : ∀ s : Finset Bool, ¬ s.card ≤ 1 → s = {true, false} := by decide
    have hown_cert : ∀ u' : BinCoord d g (n + 1),
        ¬ (roBINPreArms β L d T g tGrid minCount (n + 1) u' obs).card ≤ 1 →
        roBINOwnPost β L d T g tGrid minCount (n + 1) u' obs = {k} →
        IsRoBINOwnCert β L d T g tGrid minCount (n + 1) u' obs k := by
      intro u' hcard hown
      have hpre_eq := hpair _ hcard
      rw [roBINOwnPost_eq β L d T g tGrid minCount (by omega) u' obs] at hown
      dsimp only at hown; simp only [Nat.add_sub_cancel] at hown
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcard] at hown
      by_cases hm : minCount (n + 1) ≤
          binVisitCount (binCell d g (n + 1) u') (tGrid n) (tGrid (n + 1)) obs
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, hpre_eq] at hown
        rw [isRoBINOwnCert_def]; simp only [Nat.add_sub_cancel]; exact ⟨hpre_eq, hm, hown⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, hpre_eq] at hown
        have := congrArg Finset.card hown; simp at this
    have hfrom_pre : ∀ u' : BinCoord d g (n + 1),
        roBINPreArms β L d T g tGrid minCount (n + 1) u' obs = {k} →
        ∃ r ∈ Finset.Icc 1 n, ∃ w : BinCoord d g r,
          IsRoBINOwnCert β L d T g tGrid minCount r w obs k ∧
          ∀ x ∈ binCell d g (n + 1) u', ∀ y ∈ binCell d g r w,
            ‖x - y‖ ≤ ∑ s ∈ Finset.Icc r n, 2 * binWidth g s := by
      intro u' hpre_k; rcases n with _ | m
      · rw [roBINPreArms_one] at hpre_k; have := congrArg Finset.card hpre_k; simp at this
      · rw [roBINPreArms_succ] at hpre_k
        rcases ih (by omega) hpre_k with ⟨r, hr, w, hc, hdist⟩
        exact ⟨r, hr, w, hc, fun x hx y hy ↦
          hdist x (binCell_subset_parent d g (m + 1) u' hx) y hy⟩
    rw [roBINPostArms_eq β L d T g tGrid minCount (by omega) u obs] at hpost
    dsimp only at hpost; simp only [Nat.add_sub_cancel] at hpost
    by_cases hpre1 : (roBINPreArms β L d T g tGrid minCount (n + 1) u obs).card ≤ 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpre1 h] at hpost
      rcases hfrom_pre u hpost with ⟨r, hr, w, hc, hdist⟩
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
      refine ⟨r, Finset.mem_Icc.mpr ⟨hr1, by omega⟩, w, hc, fun x hx y hy ↦
        (hdist x hx y hy).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (Nat.le_succ n))
          fun s _ _ ↦ mul_nonneg zero_le_two (binWidth_nonneg g s))⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpre1] at hpost
      by_cases hmu : minCount (n + 1) ≤
          binVisitCount (binCell d g (n + 1) u) (tGrid n) (tGrid (n + 1)) obs
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmu h] at hpost
        refine ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, u, hown_cert u hpre1 hpost,
          fun x hx y hy ↦ ?_⟩
        simp only [Finset.Icc_self, Finset.sum_singleton]
        linarith [norm_sub_le_binWidth hx hy, binWidth_nonneg g (n + 1)]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmu] at hpost
        set uStar := bestNeighbor u fun u' ↦
          binVisitCount (binCell d g (n + 1) u') (tGrid n) (tGrid (n + 1)) obs
        have hnb : AreNeighborBins u uStar := (bestNeighbor_spec u _).1
        by_cases hms : minCount (n + 1) ≤
            binVisitCount (binCell d g (n + 1) uStar) (tGrid n) (tGrid (n + 1)) obs
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hms h] at hpost
          by_cases hpre_s : (roBINPreArms β L d T g tGrid minCount (n + 1) uStar obs).card ≤ 1
          · rw [roBINOwnPost_eq β L d T g tGrid minCount (by omega) uStar obs] at hpost
            dsimp only at hpost; rw [ite_eq_left_iff.mpr fun h ↦ absurd hpre_s h] at hpost
            rcases hfrom_pre uStar hpost with ⟨r, hr, w, hc, hdist⟩
            rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
            rcases nonempty_binCell d g (n + 1) uStar with ⟨xStar, hxStar⟩
            refine ⟨r, Finset.mem_Icc.mpr ⟨hr1, by omega⟩, w, hc, fun x hx y hy ↦ ?_⟩
            have hins : Finset.Icc r (n + 1) = insert (n + 1) (Finset.Icc r n) := by
              ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hins, Finset.sum_insert (by simp)]
            have htri : ‖x - y‖ ≤ ‖x - xStar‖ + ‖xStar - y‖ := by
              simpa using norm_add_le (x - xStar) (xStar - y)
            linarith [norm_sub_le_two_mul_binWidth_of_areNeighborBins hnb hx hxStar,
              hdist xStar hxStar y hy]
          · refine ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, uStar,
              hown_cert uStar hpre_s hpost, fun x hx y hy ↦ ?_⟩
            simp only [Finset.Icc_self, Finset.sum_singleton]
            exact norm_sub_le_two_mul_binWidth_of_areNeighborBins hnb hx hy
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hms, hpair _ hpre1] at hpost
          have := congrArg Finset.card hpost; simp at this

/-- Deterministic arm selection from an active arm set `arms` given prior bin visit count. -/
def selectActiveArm (arms : Finset Bool) (visits : ℕ) : Bool :=
  if true ∈ arms then
    if false ∈ arms then decide (visits % 2 = 0) else true
  else false

theorem selectActiveArm_mem {arms : Finset Bool} (hne : arms.Nonempty) (visits : ℕ) :
    selectActiveArm arms visits ∈ arms := by
  dsimp [selectActiveArm]; split_ifs with ht hf
  · cases decide (visits % 2 = 0) <;> assumption
  · exact ht
  · rcases hne with ⟨b, hb⟩; cases b <;> [exact hb; exact absurd hb ht]

@[simp, grind =]
theorem selectActiveArm_singleton (k : Bool) (visits : ℕ) :
    selectActiveArm {k} visits = k := by cases k <;> simp [selectActiveArm]

@[simp, grind =]
theorem selectActiveArm_pair (visits : ℕ) :
    selectActiveArm {true, false} visits = decide (visits % 2 = 0) := by simp [selectActiveArm]

/-- Batch index `0 ≤ b < M` containing round `t`, given by `sup {b < M | tGrid b ≤ t}`. -/
def batchIndex (M : ℕ) (tGrid : ℕ → ℕ) (t : ℕ) : ℕ :=
  ((Finset.range M).filter fun b ↦ tGrid b ≤ t).sup id

private noncomputable def treeBatchedPolicy (d M T : ℕ) (g : ℕ → ℕ) (hg : ∀ l, 1 ≤ g l)
    (tGrid minCount : ℕ → ℕ) (threshFn : (i : ℕ) → BinCoord d g i → ObsVec d T → ℝ)
    (hth : ∀ i u, Measurable (threshFn i u)) : BatchedPolicy d M T where
  nextEnd b _ _ := tGrid (b.val + 1)
  chooseArm t _ X obs :=
    if M = 0 then false
    else
      let b := batchIndex M tGrid t.val
      let v := locateBin d g hg (b + 1) (X t)
      selectActiveArm
        (treeBatchState d T g tGrid minCount threshFn (b + 1) v obs).1
        (priorVisits (binCell d g (b + 1) v) (tGrid b) t X)
  measurable_nextEnd _ := measurable_const
  measurable_chooseArm t := by
    by_cases hM : M = 0
    · simp [hM]
    · simp only [hM, ↓reduceIte]
      set b := batchIndex M tGrid t.val
      refine measurable_to_countable' fun a ↦ ?_
      have hloc : Measurable fun p : PolicySeed T × (Fin T → Fin d → ℝ) × ObsVec d T ↦
          locateBin d g hg (b + 1) (p.2.1 t) :=
        (measurable_locateBin d g hg (b + 1)).comp ((measurable_pi_apply t).comp measurable_snd.fst)
      have hun : {p : PolicySeed T × (Fin T → Fin d → ℝ) × ObsVec d T |
          (let v := locateBin d g hg (b + 1) (p.2.1 t)
          selectActiveArm (treeBatchState d T g tGrid minCount threshFn (b + 1) v p.2.2).1
            (priorVisits (binCell d g (b + 1) v) (tGrid b) t p.2.1)) = a} =
          ⋃ (w : BinCoord d g (b + 1)) (S : Finset Bool),
            {p | locateBin d g hg (b + 1) (p.2.1 t) = w} ∩
            ({p | (treeBatchState d T g tGrid minCount threshFn (b + 1) w p.2.2).1 = S} ∩
              {p | selectActiveArm S (priorVisits (binCell d g (b + 1) w) (tGrid b) t p.2.1) =
                a}) := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun h ↦ ⟨_, _, rfl, rfl, h⟩,
          fun ⟨w, S, hw, hS, ha⟩ ↦ by subst hw; subst hS; exact ha⟩
      change MeasurableSet {p : PolicySeed T × (Fin T → Fin d → ℝ) × ObsVec d T |
        (let v := locateBin d g hg (b + 1) (p.2.1 t)
        selectActiveArm (treeBatchState d T g tGrid minCount threshFn (b + 1) v p.2.2).1
          (priorVisits (binCell d g (b + 1) v) (tGrid b) t p.2.1)) = a}
      rw [hun]; refine MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun S ↦ ?_
      refine (measurableSet_eq_fun hloc measurable_const).inter (MeasurableSet.inter ?_ ?_)
      · exact measurable_snd.snd (measurableSet_treeBatchState hth (b + 1) w S).1
      · exact measurableSet_eq_fun ((measurable_of_countable (selectActiveArm S)).comp
          ((measurable_priorVisits (measurableSet_binCell d g (b + 1) w) (tGrid b) t).comp
            measurable_snd.fst)) measurable_const

/-- Literal `BaSEDB` batched policy (`Algorithm 1–2` with `paperUncertaintyLevel`). -/
noncomputable def paperBaSEDBPolicy (d M T : ℕ) (g : ℕ → ℕ) (hg : ∀ l, 1 ≤ g l)
    (tGrid : ℕ → ℕ) : BatchedPolicy d M T :=
  treeBatchedPolicy d M T g hg tGrid (fun _ ↦ 0) (paperThreshFn d T g tGrid) fun i v ↦
    (measurable_of_countable fun τ ↦ paperUncertaintyLevel d τ T (binWidth g i)).comp
      (measurable_binVisitCount (measurableSet_binCell d g i v) (tGrid (i - 1)) (tGrid i))

/-- Smooth neighbor-regularized `RoBIN` batched policy (`smoothUncertainty` + `3^d`-fallback). -/
noncomputable def roBINPolicy (β L : ℝ) (d M T : ℕ) (g : ℕ → ℕ) (hg : ∀ l, 1 ≤ g l)
    (tGrid minCount : ℕ → ℕ) : BatchedPolicy d M T :=
  treeBatchedPolicy d M T g hg tGrid minCount (roBINThreshFn β L d T g tGrid) fun i u ↦
    let hC := measurableSet_binCell d g i u
    (measurable_of_countable fun τ ↦ smoothUncertainty β L d T τ (binWidth g i)).comp
      ((measurable_binArmCount hC (tGrid (i - 1)) (tGrid i) true).min
        (measurable_binArmCount hC (tGrid (i - 1)) (tGrid i) false))

theorem BatchedPolicy.isFixedGrid_iff {d M T : ℕ} (pol : BatchedPolicy d M T) :
    pol.IsFixedGrid ↔ ∀ b seed₁ seed₂ obs₁ obs₂,
      pol.nextEnd b seed₁ obs₁ = pol.nextEnd b seed₂ obs₂ := by rfl

theorem isFixedGrid_paperBaSEDBPolicy (d M T : ℕ) (g : ℕ → ℕ) (hg : ∀ l, 1 ≤ g l)
    (tGrid : ℕ → ℕ) : (paperBaSEDBPolicy d M T g hg tGrid).IsFixedGrid :=
  fun _ _ _ _ _ ↦ rfl

theorem isFixedGrid_roBINPolicy (β L : ℝ) (d M T : ℕ) (g : ℕ → ℕ) (hg : ∀ l, 1 ≤ g l)
    (tGrid minCount : ℕ → ℕ) : (roBINPolicy β L d M T g hg tGrid minCount).IsFixedGrid :=
  fun _ _ _ _ _ ↦ rfl

@[simp]
theorem paperBaSEDBPolicy_nextEnd (d M T : ℕ) (g : ℕ → ℕ) (hg : ∀ l, 1 ≤ g l)
    (tGrid : ℕ → ℕ) (b : Fin M) (seed : PolicySeed T) (obs : ObsVec d T) :
    (paperBaSEDBPolicy d M T g hg tGrid).nextEnd b seed obs = tGrid (b.val + 1) := by rfl

@[simp]
theorem roBINPolicy_nextEnd (β L : ℝ) (d M T : ℕ) (g : ℕ → ℕ) (hg : ∀ l, 1 ≤ g l)
    (tGrid minCount : ℕ → ℕ) (b : Fin M) (seed : PolicySeed T) (obs : ObsVec d T) :
    (roBINPolicy β L d M T g hg tGrid minCount).nextEnd b seed obs = tGrid (b.val + 1) := by rfl

/-- Strict-monotonicity and boundary validity of an `M`-batch grid `0 = t_0 < ... < t_M = T`. -/
def IsValidBatchGrid (M T : ℕ) (tGrid : ℕ → ℕ) : Prop :=
  tGrid 0 = 0 ∧ tGrid M = T ∧ ∀ b < M, tGrid b < tGrid (b + 1)

theorem isValidBatchGrid_def (M T : ℕ) (tGrid : ℕ → ℕ) :
    IsValidBatchGrid M T tGrid ↔
      tGrid 0 = 0 ∧ tGrid M = T ∧ ∀ b < M, tGrid b < tGrid (b + 1) := by rfl

theorem IsValidBatchGrid.add_sub_le {M T : ℕ} {tGrid : ℕ → ℕ}
    (hv : IsValidBatchGrid M T tGrid) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M) :
    tGrid i + (j - i) ≤ tGrid j := by
  induction j with
  | zero => obtain rfl : i = 0 := Nat.le_zero.mp hij; simp
  | succ m ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp
    · have hih := ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hj)
      have hstep := hv.2.2 m hj
      omega

theorem IsValidBatchGrid.batchIndex_eq {M T : ℕ} {tGrid : ℕ → ℕ}
    (hv : IsValidBatchGrid M T tGrid) {b : ℕ} (hb : b < M) {t : ℕ}
    (ht1 : tGrid b ≤ t) (ht2 : t < tGrid (b + 1)) : batchIndex M tGrid t = b := by
  apply le_antisymm
  · refine Finset.sup_le fun c hc ↦ ?_
    rcases Finset.mem_filter.mp hc with ⟨hcm, hct⟩
    have hcM := Finset.mem_range.mp hcm
    dsimp only [id]; by_contra hgt
    have := hv.add_sub_le (by omega : b + 1 ≤ c) (by omega); omega
  · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, ht1⟩)

theorem IsValidBatchGrid.mem_batchIndex {M T : ℕ} {tGrid : ℕ → ℕ}
    (hv : IsValidBatchGrid M T tGrid) (t : Fin T) :
    batchIndex M tGrid t.val < M ∧
      tGrid (batchIndex M tGrid t.val) ≤ t.val ∧
      t.val < tGrid (batchIndex M tGrid t.val + 1) := by
  rcases hv with ⟨h0, hM_eq, hstep⟩
  have htT := t.isLt
  have hM : 1 ≤ M := by
    by_contra hlt; have hM0 : M = 0 := by omega
    subst hM0; omega
  set S := (Finset.range M).filter fun c ↦ tGrid c ≤ t.val
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hM, by omega⟩⟩
  rcases Finset.exists_mem_eq_sup S hS_ne id with ⟨b, hb_mem, hb_eq⟩
  have hb_idx : batchIndex M tGrid t.val = b := hb_eq
  rw [hb_idx]
  rcases Finset.mem_filter.mp hb_mem with ⟨hbm, hbt⟩
  have hbM := Finset.mem_range.mp hbm
  refine ⟨hbM, hbt, ?_⟩
  by_cases hlast : b + 1 = M
  · rw [hlast, hM_eq]; exact htT
  · by_contra hge; push Not at hge
    have hmem' : b + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
    have := Finset.le_sup (f := id) hmem'
    dsimp [id] at hb_eq this; omega

private theorem batchStep_eq {d M T : ℕ} (pol : BatchedPolicy d M T) (seed : PolicySeed T)
    (ω : SampleSpace d T) (b : Fin M) (st : (Fin (M + 1) → ℕ) × ObsVec d T) :
    batchStep pol seed ω b st =
      let prev := st.1 b.castSucc
      let tNext :=
        if b.val + 1 = M then T
        else min (T - (M - 1 - b.val)) (max (prev + 1) (pol.nextEnd b seed (maskObs prev st.2)))
      (Function.update st.1 b.succ tNext, fun ℓ ↦
        if prev ≤ ℓ.val ∧ ℓ.val < tNext then
          let a := pol.chooseArm ℓ seed (maskCtx ℓ fun s ↦ (ω s).1) (maskObs prev st.2)
          ((ω ℓ).1, a, if a then (ω ℓ).2.1 else (ω ℓ).2.2)
        else st.2 ℓ) := rfl

private theorem runPolicy_eq_foldl {d M T : ℕ} (pol : BatchedPolicy d M T) (seed : PolicySeed T)
    (ω : SampleSpace d T) :
    runPolicy pol seed ω =
      Fin.foldl M (fun st b ↦ batchStep pol seed ω b st) (fun _ ↦ 0, fun _ ↦ (0, false, 0)) := rfl

private theorem runPolicy_fixedGrid_inv {d M T : ℕ} (pol : BatchedPolicy d M T)
    {tGrid : ℕ → ℕ} (hv : IsValidBatchGrid M T tGrid) (seed : PolicySeed T)
    (hend : ∀ b : Fin M, ∀ obs, pol.nextEnd b seed obs = tGrid (b.val + 1))
    (ω : SampleSpace d T) (k : ℕ) (hk : k ≤ M) :
    let st := Fin.foldl k (fun st (b : Fin k) ↦
      batchStep pol seed ω ⟨b.val, lt_of_lt_of_le b.isLt hk⟩ st)
      (fun _ ↦ 0, fun _ ↦ (0, false, 0))
    (∀ j : Fin (M + 1), st.1 j = if j.val ≤ k then tGrid j.val else 0) ∧
    (∀ b < k, ∀ ℓ : Fin T, tGrid b ≤ ℓ.val → ℓ.val < tGrid (b + 1) →
      st.2 ℓ =
        let a := pol.chooseArm ℓ seed (maskCtx ℓ fun s ↦ (ω s).1) (maskObs (tGrid b) st.2)
        ((ω ℓ).1, a, if a then (ω ℓ).2.1 else (ω ℓ).2.2)) := by
  induction k with
  | zero =>
    simp only [Fin.foldl_zero]
    refine ⟨fun j ↦ ?_, fun _ hb ↦ absurd hb (Nat.not_lt_zero _)⟩
    by_cases hj : j.val ≤ 0
    · have hj0 : j.val = 0 := by omega
      simp [hj0, hv.1]
    · simp [hj]
  | succ k ih =>
    simp only [Fin.foldl_succ_last]
    let st_k := Fin.foldl k (fun st (b : Fin k) ↦
      batchStep pol seed ω ⟨b.val, lt_of_lt_of_le b.isLt (Nat.le_of_succ_le hk)⟩ st)
      (fun _ ↦ 0, fun _ ↦ (0, false, 0))
    rcases ih (Nat.le_of_succ_le hk) with ⟨hgrid_k, hobs_k⟩
    have hprev : st_k.1 (⟨k, hk⟩ : Fin M).castSucc = tGrid k := by
      simpa using hgrid_k (⟨k, hk⟩ : Fin M).castSucc
    have htNext : (if (⟨k, hk⟩ : Fin M).val + 1 = M then T
        else min (T - (M - 1 - k))
          (max (st_k.1 (⟨k, hk⟩ : Fin M).castSucc + 1)
            (pol.nextEnd ⟨k, hk⟩ seed
              (maskObs (st_k.1 (⟨k, hk⟩ : Fin M).castSucc) st_k.2)))) = tGrid (k + 1) := by
      rw [hprev, hend]
      by_cases hlast : k + 1 = M
      · simp [hlast, hv.2.1]
      · simp only [hlast, ↓reduceIte]
        have h1 := hv.2.2 k hk
        have h2 := hv.add_sub_le (by omega : k + 1 ≤ M) le_rfl
        have hT := hv.2.1; omega
    let st' := batchStep pol seed ω ⟨k, hk⟩ st_k
    have hst1 : ∀ j : Fin (M + 1), st'.1 j = if j.val ≤ k + 1 then tGrid j.val else 0 := by
      intro j; change (batchStep pol seed ω ⟨k, hk⟩ st_k).1 j = _
      rw [batchStep_eq]; dsimp only; rw [htNext]
      by_cases hj : j = (⟨k, hk⟩ : Fin M).succ
      · subst hj; simp
      · rw [Function.update_of_ne hj, hgrid_k j]
        have hjne : j.val ≠ k + 1 := fun h ↦ hj (Fin.ext h)
        by_cases hle : j.val ≤ k <;> [simp [hle, Nat.le_succ_of_le hle];
          simp [hle, show ¬ j.val ≤ k + 1 by omega]]
    have hst2_eq : ∀ ℓ : Fin T, st'.2 ℓ =
        if tGrid k ≤ ℓ.val ∧ ℓ.val < tGrid (k + 1) then
          let a := pol.chooseArm ℓ seed (maskCtx ℓ fun s ↦ (ω s).1) (maskObs (tGrid k) st_k.2)
          ((ω ℓ).1, a, if a then (ω ℓ).2.1 else (ω ℓ).2.2)
        else st_k.2 ℓ := by
      intro ℓ; change (batchStep pol seed ω ⟨k, hk⟩ st_k).2 ℓ = _
      rw [batchStep_eq]; dsimp only; rw [htNext, hprev]
    have hmask_eq : ∀ b ≤ k, maskObs (tGrid b) st'.2 = maskObs (tGrid b) st_k.2 := by
      intro b hb; refine funext fun ℓ ↦ ?_; rw [maskObs_apply, maskObs_apply]
      by_cases hlt : ℓ.val < tGrid b
      · have hle_bk := hv.add_sub_le hb (by omega)
        have hnot : ¬ (tGrid k ≤ ℓ.val ∧ ℓ.val < tGrid (k + 1)) := by omega
        simp [hlt, hst2_eq ℓ, hnot]
      · simp [hlt]
    change (∀ j : Fin (M + 1), st'.1 j = if j.val ≤ k + 1 then tGrid j.val else 0) ∧
      (∀ b < k + 1, ∀ ℓ : Fin T, tGrid b ≤ ℓ.val → ℓ.val < tGrid (b + 1) →
        st'.2 ℓ =
          let a := pol.chooseArm ℓ seed (maskCtx ℓ fun s ↦ (ω s).1) (maskObs (tGrid b) st'.2)
          ((ω ℓ).1, a, if a then (ω ℓ).2.1 else (ω ℓ).2.2))
    refine ⟨hst1, fun b hb ℓ h1 h2 ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
    · have hle_bk := hv.add_sub_le (by omega : b + 1 ≤ k) (by omega)
      have hnot : ¬ (tGrid k ≤ ℓ.val ∧ ℓ.val < tGrid (k + 1)) := by omega
      rw [hst2_eq ℓ, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
        hmask_eq b (by omega), hobs_k b hlt ℓ h1 h2]
    · rw [hst2_eq ℓ, ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h, hmask_eq b le_rfl]

/-- Under a valid fixed batch grid `tGrid`, `(runPolicy pol seed ω).1 j = tGrid j.val`. -/
theorem runPolicy_grid {d M T : ℕ} (pol : BatchedPolicy d M T) {tGrid : ℕ → ℕ}
    (hv : IsValidBatchGrid M T tGrid) (seed : PolicySeed T)
    (hend : ∀ b : Fin M, ∀ obs, pol.nextEnd b seed obs = tGrid (b.val + 1))
    (ω : SampleSpace d T) (j : Fin (M + 1)) :
    (runPolicy pol seed ω).1 j = tGrid j.val := by
  have h := (runPolicy_fixedGrid_inv pol hv seed hend ω M le_rfl).1 j
  rw [runPolicy_eq_foldl]; simpa [Nat.le_of_lt_succ j.isLt] using h

/-- Exact observation record at round `t` during batch `b` (`tGrid b ≤ t < tGrid (b + 1)`). -/
theorem runPolicy_obs_eq {d M T : ℕ} (pol : BatchedPolicy d M T) {tGrid : ℕ → ℕ}
    (hv : IsValidBatchGrid M T tGrid) (seed : PolicySeed T)
    (hend : ∀ b : Fin M, ∀ obs, pol.nextEnd b seed obs = tGrid (b.val + 1))
    (ω : SampleSpace d T) {b : ℕ} (hb : b < M) {t : Fin T}
    (ht1 : tGrid b ≤ t.val) (ht2 : t.val < tGrid (b + 1)) :
    let obs := (runPolicy pol seed ω).2
    let a := pol.chooseArm t seed (maskCtx t fun s ↦ (ω s).1) (maskObs (tGrid b) obs)
    obs t = ((ω t).1, a, if a then (ω t).2.1 else (ω t).2.2) := by
  dsimp only; rw [runPolicy_eq_foldl]
  exact (runPolicy_fixedGrid_inv pol hv seed hend ω M le_rfl).2 b hb t ht1 ht2

/-- Under any valid batch grid, observed covariates equal true covariates at all rounds. -/
theorem runPolicy_obs_fst {d M T : ℕ} (pol : BatchedPolicy d M T) {tGrid : ℕ → ℕ}
    (hv : IsValidBatchGrid M T tGrid) (seed : PolicySeed T)
    (hend : ∀ b : Fin M, ∀ obs, pol.nextEnd b seed obs = tGrid (b.val + 1))
    (ω : SampleSpace d T) (t : Fin T) :
    ((runPolicy pol seed ω).2 t).1 = (ω t).1 := by
  rcases hv.mem_batchIndex t with ⟨hb, ht1, ht2⟩
  rw [runPolicy_obs_eq pol hv seed hend ω hb ht1 ht2]

private theorem runPolicy_treeBatchedPolicy_eq {d M T : ℕ} {g : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l)
    {tGrid minCount : ℕ → ℕ} (hv : IsValidBatchGrid M T tGrid)
    {threshFn : (i : ℕ) → BinCoord d g i → ObsVec d T → ℝ}
    (hth : ∀ i u, Measurable (threshFn i u))
    (hth_mask : ∀ j {k}, tGrid j ≤ k → ∀ w obs, threshFn j w (maskObs k obs) = threshFn j w obs)
    (seed : PolicySeed T) (ω : SampleSpace d T) {b : ℕ} (hb : b < M) {t : Fin T}
    (ht1 : tGrid b ≤ t.val) (ht2 : t.val < tGrid (b + 1)) :
    let pol := treeBatchedPolicy d M T g hg tGrid minCount threshFn hth
    let obs := (runPolicy pol seed ω).2
    let v := locateBin d g hg (b + 1) (ω t).1
    let a := selectActiveArm (treeBatchState d T g tGrid minCount threshFn (b + 1) v obs).1
      (priorVisits (binCell d g (b + 1) v) (tGrid b) t fun s ↦ (ω s).1)
    obs t = ((ω t).1, a, if a then (ω t).2.1 else (ω t).2.2) := by
  let pol := treeBatchedPolicy d M T g hg tGrid minCount threshFn hth
  have hobs := runPolicy_obs_eq pol hv seed (fun _ _ ↦ rfl) ω hb ht1 ht2
  dsimp only at hobs ⊢
  have ha : pol.chooseArm t seed (maskCtx t fun s ↦ (ω s).1)
      (maskObs (tGrid b) (runPolicy pol seed ω).2) =
      selectActiveArm (treeBatchState d T g tGrid minCount threshFn (b + 1)
        (locateBin d g hg (b + 1) (ω t).1) (runPolicy pol seed ω).2).1
        (priorVisits (binCell d g (b + 1) (locateBin d g hg (b + 1) (ω t).1))
          (tGrid b) t fun s ↦ (ω s).1) := by
    have hM0 : M ≠ 0 := by omega
    have hb_eq := hv.batchIndex_eq hb ht1 ht2
    have hctx : maskCtx t (fun s ↦ (ω s).1) t = (ω t).1 := by simp [maskCtx_apply]
    have hpv := priorVisits_maskCtx (binCell d g (b + 1) (locateBin d g hg (b + 1) (ω t).1))
      (tGrid b) t (fun s ↦ (ω s).1)
    have hmask := (treeBatchState_maskObs (d := d) (T := T) (g := g) (tGrid := tGrid)
      (minCount := minCount) (threshFn := threshFn) hth_mask (i := b + 1) (k := tGrid b)
      (fun r hr ↦ (hv.2.2 r (by omega)).le) le_rfl (runPolicy pol seed ω).2).1
      (locateBin d g hg (b + 1) (ω t).1)
    change (if M = 0 then false
      else selectActiveArm
        (treeBatchState d T g tGrid minCount threshFn (batchIndex M tGrid t.val + 1)
          (locateBin d g hg (batchIndex M tGrid t.val + 1) (maskCtx t (fun s ↦ (ω s).1) t))
          (maskObs (tGrid b) (runPolicy pol seed ω).2)).1
        (priorVisits (binCell d g (batchIndex M tGrid t.val + 1)
          (locateBin d g hg (batchIndex M tGrid t.val + 1) (maskCtx t (fun s ↦ (ω s).1) t)))
          (tGrid (batchIndex M tGrid t.val)) t (maskCtx t fun s ↦ (ω s).1))) = _
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hM0, hb_eq, hctx, hpv, hmask]
  rw [hobs, ha]

/-- Closed-form arm and reward trajectory of `paperBaSEDBPolicy` during batch `b < M`. -/
theorem runPolicy_paperBaSEDBPolicy_eq {d M T : ℕ} {g : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l)
    {tGrid : ℕ → ℕ} (hv : IsValidBatchGrid M T tGrid) (seed : PolicySeed T)
    (ω : SampleSpace d T) {b : ℕ} (hb : b < M) {t : Fin T}
    (ht1 : tGrid b ≤ t.val) (ht2 : t.val < tGrid (b + 1)) :
    let obs := (runPolicy (paperBaSEDBPolicy d M T g hg tGrid) seed ω).2
    let v := locateBin d g hg (b + 1) (ω t).1
    let a := selectActiveArm (paperPreBatchArms d T g tGrid (b + 1) v obs)
      (priorVisits (binCell d g (b + 1) v) (tGrid b) t fun s ↦ (ω s).1)
    obs t = ((ω t).1, a, if a then (ω t).2.1 else (ω t).2.2) :=
  runPolicy_treeBatchedPolicy_eq hg hv _
    (fun _ _ hkj _ _ ↦ by dsimp [paperThreshFn]; rw [binVisitCount_maskObs _ hkj])
    seed ω hb ht1 ht2

/-- Closed-form arm and reward trajectory of `roBINPolicy` during batch `b < M`. -/
theorem runPolicy_roBINPolicy_eq {β L : ℝ} {d M T : ℕ} {g : ℕ → ℕ} (hg : ∀ l, 1 ≤ g l)
    {tGrid : ℕ → ℕ} (hv : IsValidBatchGrid M T tGrid) (minCount : ℕ → ℕ)
    (seed : PolicySeed T) (ω : SampleSpace d T) {b : ℕ} (hb : b < M) {t : Fin T}
    (ht1 : tGrid b ≤ t.val) (ht2 : t.val < tGrid (b + 1)) :
    let obs := (runPolicy (roBINPolicy β L d M T g hg tGrid minCount) seed ω).2
    let v := locateBin d g hg (b + 1) (ω t).1
    let a := selectActiveArm (roBINPreArms β L d T g tGrid minCount (b + 1) v obs)
      (priorVisits (binCell d g (b + 1) v) (tGrid b) t fun s ↦ (ω s).1)
    obs t = ((ω t).1, a, if a then (ω t).2.1 else (ω t).2.2) :=
  runPolicy_treeBatchedPolicy_eq hg hv _
    (fun _ _ hkj _ _ ↦ by dsimp [roBINThreshFn]; simp only [binArmCount_maskObs _ hkj])
    seed ω hb ht1 ht2

end PoliciesAndRunPolicy

/-! ### Variational split-factor and batch-grid parameter schedules -/

section VariationalSchedules

/-- Variational split-factor schedule `g_l = ⌊T ^ ((u_{l+1} - u_l) / (2 β + d))⌋₊` for
`l < M - 1` (`1` for `l ≥ M - 1`). -/
noncomputable def splitFactorsOfGrid (d M T : ℕ) (β : ℝ)
    (u : EuclideanSpace ℝ (Fin (M - 1))) (l : ℕ) : ℕ :=
  if l < M - 1 then
    ⌊(T : ℝ) ^ ((uExt M u (l + 1) - uExt M u l) / (2 * β + (d : ℝ)))⌋₊
  else 1

theorem splitFactorsOfGrid_def (d M T : ℕ) (β : ℝ) (u : EuclideanSpace ℝ (Fin (M - 1)))
    (l : ℕ) :
    splitFactorsOfGrid d M T β u l =
      if l < M - 1 then
        ⌊(T : ℝ) ^ ((uExt M u (l + 1) - uExt M u l) / (2 * β + (d : ℝ)))⌋₊
      else 1 := by rfl

@[simp, grind =]
theorem splitFactorsOfGrid_of_ge (d M T : ℕ) (β : ℝ) (u : EuclideanSpace ℝ (Fin (M - 1)))
    {l : ℕ} (hl : M - 1 ≤ l) : splitFactorsOfGrid d M T β u l = 1 := by
  rw [splitFactorsOfGrid_def, ite_eq_right_iff.mpr fun h ↦ by omega]

theorem one_le_splitFactorsOfGrid {d M T : ℕ} (hT : 1 ≤ T) {β : ℝ}
    (hβd : 0 ≤ 2 * β + (d : ℝ)) {u : EuclideanSpace ℝ (Fin (M - 1))} (hu : u ∈ uGrid M)
    (l : ℕ) : 1 ≤ splitFactorsOfGrid d M T β u l := by
  rcases mem_uGrid_iff.mp hu with ⟨hmono, hbnd⟩
  rw [splitFactorsOfGrid_def]; split_ifs with hl
  · have hdiff : 0 ≤ uExt M u (l + 1) - uExt M u l := by
      rw [uExt_succ u ⟨l, hl⟩]
      rcases l with _ | m
      · simp [(hbnd ⟨0, hl⟩).1]
      · rw [uExt_succ u ⟨m, by omega⟩]
        exact sub_nonneg.mpr (hmono (Fin.mk_le_mk.mpr (Nat.le_succ m)))
    exact Nat.le_floor
      (by simpa using Real.one_le_rpow (by exact_mod_cast hT) (div_nonneg hdiff hβd))
  · exact le_rfl

/-- Batch duration `t_i - t_{i-1} = ⌊l_i w_i^{-(2 β + d)} log(T w_i^d)⌋₊` for batch `i`. -/
noncomputable def batchLenOfSplit (d T : ℕ) (β : ℝ) (lScale : ℕ → ℝ) (g : ℕ → ℕ) (i : ℕ) : ℕ :=
  ⌊lScale i * (binWidth g i) ^ (-(2 * β + (d : ℝ))) * Real.log ((T : ℝ) * (binWidth g i) ^ d)⌋₊

theorem batchLenOfSplit_def (d T : ℕ) (β : ℝ) (lScale : ℕ → ℝ) (g : ℕ → ℕ) (i : ℕ) :
    batchLenOfSplit d T β lScale g i =
      ⌊lScale i * (binWidth g i) ^ (-(2 * β + (d : ℝ))) *
        Real.log ((T : ℝ) * (binWidth g i) ^ d)⌋₊ := by rfl

/-- Cumulative batch endpoints `t_k = ∑_{i = 1}^k Δ_i` for `1 ≤ k < M` (`0` at `0`, `T` at
`k ≥ M`). -/
noncomputable def batchGridOfSplit (d M T : ℕ) (β : ℝ) (lScale : ℕ → ℝ) (g : ℕ → ℕ)
    (k : ℕ) : ℕ :=
  if k = 0 then 0
  else if k < M then ∑ i ∈ Finset.Icc 1 k, batchLenOfSplit d T β lScale g i
  else T

theorem batchGridOfSplit_def (d M T : ℕ) (β : ℝ) (lScale : ℕ → ℝ) (g : ℕ → ℕ) (k : ℕ) :
    batchGridOfSplit d M T β lScale g k =
      if k = 0 then 0
      else if k < M then ∑ i ∈ Finset.Icc 1 k, batchLenOfSplit d T β lScale g i
      else T := by rfl

@[simp, grind =]
theorem batchGridOfSplit_zero (d M T : ℕ) (β : ℝ) (lScale : ℕ → ℝ) (g : ℕ → ℕ) :
    batchGridOfSplit d M T β lScale g 0 = 0 := by simp [batchGridOfSplit_def]

@[simp, grind =]
theorem batchGridOfSplit_of_ge {d M T : ℕ} (hM : 1 ≤ M) (β : ℝ) (lScale : ℕ → ℝ) (g : ℕ → ℕ)
    {k : ℕ} (hk : M ≤ k) : batchGridOfSplit d M T β lScale g k = T := by
  rw [batchGridOfSplit_def]; simp [show k ≠ 0 by omega, show ¬ k < M by omega]

theorem batchGridOfSplit_sub {d M T : ℕ} (β : ℝ) (lScale : ℕ → ℝ) (g : ℕ → ℕ)
    {i : ℕ} (hi1 : 1 ≤ i) (hiM : i < M) :
    batchGridOfSplit d M T β lScale g i - batchGridOfSplit d M T β lScale g (i - 1) =
      batchLenOfSplit d T β lScale g i := by
  rcases eq_or_lt_of_le hi1 with rfl | hgt
  · simp [batchGridOfSplit_def, hiM]
  · rw [batchGridOfSplit_def, batchGridOfSplit_def]
    simp only [show i ≠ 0 by omega, show i - 1 ≠ 0 by omega, hiM,
      show i - 1 < M by omega, ↓reduceIte]
    have hins : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp; omega)]
    omega

theorem isValidBatchGrid_batchGridOfSplit {d M T : ℕ} (hM : 1 ≤ M) {β : ℝ} {lScale : ℕ → ℝ}
    {g : ℕ → ℕ} (hpos : ∀ i ∈ Finset.Icc 1 (M - 1), 1 ≤ batchLenOfSplit d T β lScale g i)
    (hsum : ∑ i ∈ Finset.Icc 1 (M - 1), batchLenOfSplit d T β lScale g i < T) :
    IsValidBatchGrid M T (batchGridOfSplit d M T β lScale g) := by
  refine ⟨batchGridOfSplit_zero d M T β lScale g, batchGridOfSplit_of_ge hM β lScale g le_rfl,
    fun b hb ↦ ?_⟩
  by_cases hlast : b + 1 = M
  · rw [hlast, batchGridOfSplit_of_ge hM β lScale g le_rfl]
    rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb_pos
    · rw [batchGridOfSplit_zero]; exact Nat.zero_lt_of_lt (lt_of_le_of_lt (Nat.zero_le _) hsum)
    · rw [batchGridOfSplit_def, ite_eq_right_iff.mpr fun h ↦ by omega,
        ite_eq_left_iff.mpr fun h ↦ absurd hb h]
      simpa [show b = M - 1 by omega] using hsum
  · have hb1_lt : b + 1 < M := by omega
    have hsub := batchGridOfSplit_sub (d := d) (M := M) (T := T) β lScale g
      (by omega : 1 ≤ b + 1) hb1_lt
    have hge1 := hpos (b + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hle : batchGridOfSplit d M T β lScale g b ≤
        batchGridOfSplit d M T β lScale g (b + 1) := by
      rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb_pos
      · simp
      · rw [batchGridOfSplit_def, batchGridOfSplit_def]
        simp only [show b ≠ 0 by omega, show b + 1 ≠ 0 by omega, hb, hb1_lt, ↓reduceIte]
        exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (Nat.le_succ b))
    simp only [Nat.add_sub_cancel] at hsub; omega

end VariationalSchedules

end Papers.arxiv_2511_03708

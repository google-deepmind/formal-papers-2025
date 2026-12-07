module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Tianchun Li, Mengshi Lu, Pengyi
   Shi, "Dynamic Redeployment of Nurses Across Hospitals: A Sample Robust Optimization
   Approach", arXiv:2509.07387, https://arxiv.org/abs/2509.07387v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07387.StochasticMeasure
public import Papers.arxiv_2509_07387.StochasticEquiv

import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Carathéodory Measurability, Moment Bounds, and Bellman Lower Bound (`arXiv:2509.07387`)

Supporting measurability, moment propagation, and Bellman lower-bound machinery for the
general probability-measure (`[MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]`)
equivalence between `dpRecMeasure` and `stochasticObjMeasure`:

1. **Carathéodory measurable composition**: composing `dpRecMeasure` and `dpStepInf` with
   measurable prefix-feasible deployment maps via countable floor quantization and prefix
   Lipschitz continuity (`caratheodory_measurable`, `measurable_dpRecMeasure_comp`,
   `measurable_dpStepInf_comp`).
2. **`ENNReal` moment propagation (`dpBoundENN`)**: global everywhere-valid `‖·‖ₑ` domination and
   disintegrated `P`-integrability along measurable feasible policies.
3. **Bellman lower bound (`dpRecMeasure_zero_le_integral_deployCost`,
   `plannedCost_add_dpRecMeasure_zero_le_stochasticObjMeasure`)**: proving the general-`P` Bellman
   lower bound via disintegration against `dpKernel`.

Zero `sorry`s, standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2509_07387

section StochasticMeasureBounds

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {L T : ℕ}

/-! ### 1. Carathéodory Measurable Composition and Step-Infimum Lipschitz Continuity -/

lemma dpStepInf_lip_of_next {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (hK : ∀ i, 0 ≤ spec.capacity i)
    (a : TransferSchedule L T) (ξ : Ω → DemandMatrix L T) (t : ℕ) (ht : t < T)
    {C_next : ℝ} (hCnext0 : 0 ≤ C_next)
    (hLip_next : ∀ b₁ b₂, IsPrefixStepFeasible spec b₁ (t + 1) →
      IsPrefixStepFeasible spec b₂ (t + 1) → ∀ ξHist,
      |dpRecMeasure P spec a ξ (t + 1) b₁ ξHist - dpRecMeasure P spec a ξ (t + 1) b₂ ξHist| ≤
        C_next * prefixDist (t + 1) b₁ b₂) :
    let C_step := (dailyLipConst spec ⟨t, ht⟩ + C_next) *
      (1 + (L : ℝ) * (L : ℝ) * (L : ℝ) * (maxMinStay spec : ℝ))
    0 ≤ C_step ∧
      ∀ b₁ b₂, IsPrefixStepFeasible spec b₁ t → IsPrefixStepFeasible spec b₂ t →
      ∀ ξHist ξNow,
        |dpStepInf P spec a ξ t ht b₁ ξHist ξNow -
          dpStepInf P spec a ξ t ht b₂ ξHist ξNow| ≤ C_step * prefixDist t b₁ b₂ := by
  let tFin : Fin T := ⟨t, ht⟩
  let C_step : ℝ := (dailyLipConst spec tFin + C_next) *
    (1 + (L : ℝ) * (L : ℝ) * (L : ℝ) * (maxMinStay spec : ℝ))
  have hCstep0 : 0 ≤ C_step :=
    mul_nonneg (add_nonneg (dailyLipConst_nonneg spec tFin) hCnext0) (by positivity)
  refine ⟨hCstep0, fun b₁ b₂ hb₁ hb₂ ξHist ξNow ↦ ?_⟩
  have hcap₁ := remCap_nonneg_of_prefix hK (by omega) hb₁
  have hcap₂ := remCap_nonneg_of_prefix hK (by omega) hb₂
  have hcont₁ := dpStepTerm_continuousOn_of_lip P spec hK a ξ t ht hCnext0 hLip_next hb₁ ξHist ξNow
  have hcont₂ := dpStepTerm_continuousOn_of_lip P spec hK a ξ t ht hCnext0 hLip_next hb₂ ξHist ξNow
  rw [dpStepInf_def, dpStepInf_def,
    ← scaleStep_image_eq_dpStepFeasibleSet spec b₁ t hcap₁, Set.image_image,
    ← scaleStep_image_eq_dpStepFeasibleSet spec b₂ t hcap₂, Set.image_image]
  refine abs_sInf_sub_sInf_le ⟨0, zero_mem_unitSimplexStep L⟩
    ((isCompact_unitSimplexStep L).image_of_continuousOn hcont₁).bddBelow
    ((isCompact_unitSimplexStep L).image_of_continuousOn hcont₂).bddBelow
    fun u hu ↦ ?_
  have hbNext₁ := isPrefixStepFeasible_scheduleUpdate ht hb₁
    (by rw [← scaleStep_image_eq_dpStepFeasibleSet spec b₁ t hcap₁]; exact ⟨u, hu, rfl⟩)
  have hbNext₂ := isPrefixStepFeasible_scheduleUpdate ht hb₂
    (by rw [← scaleStep_image_eq_dpStepFeasibleSet spec b₂ t hcap₂]; exact ⟨u, hu, rfl⟩)
  let bNext₁ := scheduleUpdate tFin (scaleStep spec b₁ t u) b₁
  let bNext₂ := scheduleUpdate tFin (scaleStep spec b₂ t u) b₂
  let ξNext := demandUpdate tFin ξNow ξHist
  have hdc := abs_dailyDeployCost_sub_le spec a bNext₁ bNext₂ ξNext tFin
  have hdp := hLip_next bNext₁ bNext₂ hbNext₁ hbNext₂ ξNext
  have hdist : prefixDist (t + 1) bNext₁ bNext₂ ≤
      (1 + (L : ℝ) * (L : ℝ) * (L : ℝ) * (maxMinStay spec : ℝ)) * prefixDist t b₁ b₂ := by
    rw [prefixDist_scheduleUpdate ht]
    have hsc : stepDist (scaleStep spec b₁ t u) (scaleStep spec b₂ t u) ≤
        (L : ℝ) * (L : ℝ) * (L : ℝ) * (maxMinStay spec : ℝ) * prefixDist t b₁ b₂ := by
      have hu_le : ∀ i j, |u i j| ≤ 1 := fun i j ↦ by
        rw [abs_of_nonneg (hu.1 i j)]
        exact (Finset.single_le_sum (fun j' _ ↦ hu.1 i j') (Finset.mem_univ j)).trans (hu.2.2 i)
      rw [stepDist_def]
      calc ∑ i : Fin L, ∑ j : Fin L, |scaleStep spec b₁ t u i j - scaleStep spec b₂ t u i j|
          ≤ ∑ i : Fin L, ∑ _j : Fin L,
              (L : ℝ) * (maxMinStay spec : ℝ) * prefixDist t b₁ b₂ := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            simp only [scaleStep_def]
            rw [← sub_mul, abs_mul]
            have hrem : |max (remCap spec b₁ t i) 0 - max (remCap spec b₂ t i) 0| ≤
                (L : ℝ) * (maxMinStay spec : ℝ) * prefixDist t b₁ b₂ := by
              have hle_max : |max (remCap spec b₁ t i) 0 - max (remCap spec b₂ t i) 0| ≤
                  |remCap spec b₁ t i - remCap spec b₂ t i| := by
                rw [abs_le]
                constructor <;> cases le_total (remCap spec b₁ t i) 0 <;>
                  cases le_total (remCap spec b₂ t i) 0 <;> simp_all <;>
                  linarith [abs_nonneg (remCap spec b₁ t i - remCap spec b₂ t i),
                    le_abs_self (remCap spec b₁ t i - remCap spec b₂ t i),
                    neg_abs_le (remCap spec b₁ t i - remCap spec b₂ t i)]
              refine hle_max.trans ?_
              rw [remCap_def, remCap_def, sub_sub_sub_cancel_left]
              rw [abs_sub_comm, ← Finset.sum_sub_distrib]
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              calc ∑ j' : Fin L, |∑ k ∈ Finset.Ico 1 (maxMinStay spec),
                    secondmentState spec b₁ t i j' k -
                    ∑ k ∈ Finset.Ico 1 (maxMinStay spec), secondmentState spec b₂ t i j' k|
                  ≤ ∑ j' : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
                      |secondmentState spec b₁ t i j' k - secondmentState spec b₂ t i j' k| :=
                    Finset.sum_le_sum fun j' _ ↦ by
                      rw [← Finset.sum_sub_distrib]
                      exact Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _j' : Fin L, ∑ _k ∈ Finset.Ico 1 (maxMinStay spec), prefixDist t b₁ b₂ := by
                    refine Finset.sum_le_sum fun j' _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
                    rw [secondmentState_def, secondmentState_def, ← Finset.sum_sub_distrib]
                    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                    rw [prefixDist_def]
                    refine Finset.sum_le_sum fun k₀ _ ↦ ?_
                    by_cases hk₀ : k₀.1 < t
                    · simp only [hk₀, ite_true, true_and]
                      split_ifs
                      · exact abs_sub_le_stepDist (b₁ k₀) (b₂ k₀) i j'
                      · simpa only [sub_self, abs_zero] using stepDist_nonneg (b₁ k₀) (b₂ k₀)
                    · simp only [hk₀, ite_false, false_and, sub_self, abs_zero, le_refl]
                _ ≤ (L : ℝ) * (maxMinStay spec : ℝ) * prefixDist t b₁ b₂ := by
                    have hcard : (Finset.Ico 1 (maxMinStay spec)).card ≤ maxMinStay spec := by
                      rw [Nat.card_Ico]; omega
                    have hcardR : ((Finset.Ico 1 (maxMinStay spec)).card : ℝ) ≤ maxMinStay spec :=
                      Nat.cast_le.mpr hcard
                    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                    have hp0 := prefixDist_nonneg t b₁ b₂
                    calc (L : ℝ) * (((Finset.Ico 1 (maxMinStay spec)).card : ℝ) *
                          prefixDist t b₁ b₂)
                        ≤ (L : ℝ) * ((maxMinStay spec : ℝ) * prefixDist t b₁ b₂) :=
                          mul_le_mul_of_nonneg_left
                            (mul_le_mul_of_nonneg_right hcardR hp0) (Nat.cast_nonneg L)
                      _ = (L : ℝ) * (maxMinStay spec : ℝ) * prefixDist t b₁ b₂ := by ring
            have h1 := mul_le_mul hrem (hu_le i j) (abs_nonneg _)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg L) (Nat.cast_nonneg (maxMinStay spec)))
                (prefixDist_nonneg t b₁ b₂))
            simpa only [mul_one] using h1
        _ = (L : ℝ) * (L : ℝ) * (L : ℝ) * (maxMinStay spec : ℝ) * prefixDist t b₁ b₂ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    linarith
  have hadd : |dpStepTerm P spec a ξ t ht b₁ (scaleStep spec b₁ t u) ξHist ξNow -
      dpStepTerm P spec a ξ t ht b₂ (scaleStep spec b₂ t u) ξHist ξNow| ≤
      (dailyLipConst spec tFin + C_next) * prefixDist (t + 1) bNext₁ bNext₂ := by
    rw [dpStepTerm_def, dpStepTerm_def]
    have hsplit : (dailyDeployCost spec a bNext₁ ξNext tFin +
        dpRecMeasure P spec a ξ (t + 1) bNext₁ ξNext) -
        (dailyDeployCost spec a bNext₂ ξNext tFin +
          dpRecMeasure P spec a ξ (t + 1) bNext₂ ξNext) =
        (dailyDeployCost spec a bNext₁ ξNext tFin -
          dailyDeployCost spec a bNext₂ ξNext tFin) +
        (dpRecMeasure P spec a ξ (t + 1) bNext₁ ξNext -
          dpRecMeasure P spec a ξ (t + 1) bNext₂ ξNext) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith)
  calc |dpStepTerm P spec a ξ t ht b₁ (scaleStep spec b₁ t u) ξHist ξNow -
        dpStepTerm P spec a ξ t ht b₂ (scaleStep spec b₂ t u) ξHist ξNow|
      ≤ (dailyLipConst spec tFin + C_next) * prefixDist (t + 1) bNext₁ bNext₂ := hadd
    _ ≤ (dailyLipConst spec tFin + C_next) *
          ((1 + (L : ℝ) * (L : ℝ) * (L : ℝ) * (maxMinStay spec : ℝ)) * prefixDist t b₁ b₂) :=
        mul_le_mul_of_nonneg_left hdist (add_nonneg (dailyLipConst_nonneg spec tFin) hCnext0)
    _ = C_step * prefixDist t b₁ b₂ := by dsimp [C_step]; ring

/-- Carathéodory measurable composition: if `F b x` is invariant outside `s < t`, uniformly
Lipschitz in `b` on `IsPrefixStepFeasible spec b t`, and measurable in `x` for each fixed
prefix-feasible `b`, then `fun x ↦ F (bMap x) x` is measurable for any measurable prefix-feasible
`bMap`. -/
lemma caratheodory_measurable {X : Type*} [MeasurableSpace X] (spec : NetworkSpec L T) (t : ℕ)
    (F : TransferSchedule L T → X → ℝ)
    (hpref : ∀ b₁ b₂ x, (∀ s : Fin T, s.1 < t → b₁ s = b₂ s) → F b₁ x = F b₂ x)
    (hLip : ∃ C : ℝ, 0 ≤ C ∧
      ∀ b₁ b₂, IsPrefixStepFeasible spec b₁ t → IsPrefixStepFeasible spec b₂ t →
        ∀ x : X, |F b₁ x - F b₂ x| ≤ C * prefixDist t b₁ b₂)
    (hMeas : ∀ b, IsPrefixStepFeasible spec b t → Measurable (F b))
    (bMap : X → TransferSchedule L T) (hbMeas : Measurable bMap)
    (hbFeas : ∀ x, IsPrefixStepFeasible spec (bMap x) t) :
    Measurable (fun x ↦ F (bMap x) x) := by
  obtain ⟨C, hC0, hFLip⟩ := hLip
  let qCode (n : ℕ) (x : X) (s : Fin T) (i j : Fin L) : ℕ :=
    if s.1 < t then Nat.floor (((n + 1 : ℕ) : ℝ) * max (bMap x s i j) 0) else 0
  let decodeSched (n : ℕ) (m : Fin T → Fin L → Fin L → ℕ) : TransferSchedule L T :=
    fun s i j ↦ if s.1 < t then (m s i j : ℝ) / ((n + 1 : ℕ) : ℝ) else 0
  have happrox_le : ∀ n x (s : Fin T), s.1 < t → ∀ i j,
      decodeSched n (qCode n x) s i j ≤ bMap x s i j := by
    intro n x s hs i j
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have h0 : 0 ≤ bMap x s i j := (hbFeas x s hs).1 i j
    dsimp [decodeSched, qCode]
    simp only [hs, ite_true, max_eq_left h0]
    rw [div_le_iff₀ hn]
    calc (Nat.floor (((n + 1 : ℕ) : ℝ) * bMap x s i j) : ℝ)
        ≤ ((n + 1 : ℕ) : ℝ) * bMap x s i j := Nat.floor_le (mul_nonneg hn.le h0)
      _ = bMap x s i j * ((n + 1 : ℕ) : ℝ) := mul_comm _ _
  have happrox_feas : ∀ n x, IsPrefixStepFeasible spec (decodeSched n (qCode n x)) t := by
    intro n x s hs
    have hbx := hbFeas x s hs
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · dsimp [decodeSched]; split_ifs; positivity
    · have hii : bMap x s i i = 0 := hbx.2.1 i
      dsimp [decodeSched, qCode]
      simp [hs, hii]
    · have hsum_b : ∑ j : Fin L, decodeSched n (qCode n x) s i j ≤ ∑ j : Fin L, bMap x s i j :=
        Finset.sum_le_sum fun j _ ↦ happrox_le n x s hs i j
      have hsum_z : (∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
          secondmentState spec (decodeSched n (qCode n x)) s.1 i j k) ≤
          ∑ j : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
            secondmentState spec (bMap x) s.1 i j k := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
        rw [secondmentState_def, secondmentState_def]
        refine Finset.sum_le_sum fun k₀ _ ↦ ?_
        split_ifs with hk₀
        · exact happrox_le n x k₀ (hk₀.1.trans hs) i j
        · exact le_rfl
      linarith [hbx.2.2 i]
  have hMeasApprox : ∀ n : ℕ, Measurable (fun x ↦ F (decodeSched n (qCode n x)) x) := by
    intro n
    refine measurable_of_Iio fun c ↦ ?_
    let ValidCode := {m : Fin T → Fin L → Fin L → ℕ //
      IsPrefixStepFeasible spec (decodeSched n m) t}
    have hset : (fun x ↦ F (decodeSched n (qCode n x)) x) ⁻¹' Set.Iio c =
        ⋃ m : ValidCode,
          ({x : X | qCode n x = m.1} ∩ {x : X | F (decodeSched n m.1) x < c}) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      constructor
      · intro hlt
        refine ⟨⟨qCode n x, happrox_feas n x⟩, rfl, hlt⟩
      · rintro ⟨m, hm_eq, hm_lt⟩
        rw [hm_eq]
        exact hm_lt
    rw [hset]
    refine MeasurableSet.iUnion fun m ↦ MeasurableSet.inter ?_ ?_
    · have hfiber : {x : X | qCode n x = m.1} =
          ⋂ s : Fin T, ⋂ i : Fin L, ⋂ j : Fin L, {x : X | qCode n x s i j = m.1 s i j} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h s i j ↦ congrFun (congrFun (congrFun h s) i) j,
          fun h ↦ funext fun s ↦ funext fun i ↦ funext fun j ↦ h s i j⟩
      rw [hfiber]
      refine MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun i ↦
        MeasurableSet.iInter fun j ↦ ?_
      by_cases hs : s.1 < t
      · let r : X → ℝ := fun x ↦ ((n + 1 : ℕ) : ℝ) * max (bMap x s i j) 0
        have hr_meas : Measurable r :=
          measurable_const.mul
            ((((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
              ((measurable_pi_apply s).comp hbMeas))).max measurable_const))
        have hEq : {x : X | qCode n x s i j = m.1 s i j} =
            {x : X | (m.1 s i j : ℝ) ≤ r x} ∩
              {x : X | r x < ((m.1 s i j : ℝ) + 1)} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, qCode, hs, ite_true]
          have hr0 : 0 ≤ r x := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
          exact Nat.floor_eq_iff hr0
        rw [hEq]
        exact (measurableSet_le measurable_const hr_meas).inter
          (measurableSet_lt hr_meas measurable_const)
      · have hEq : {x : X | qCode n x s i j = m.1 s i j} =
            if (0 : ℕ) = m.1 s i j then Set.univ else ∅ := by
          ext x
          dsimp [qCode]
          split_ifs <;> simp [*]
        rw [hEq]
        split_ifs <;> [exact MeasurableSet.univ; exact MeasurableSet.empty]
    · exact measurableSet_lt (hMeas _ m.2) measurable_const
  refine measurable_of_tendsto_metrizable hMeasApprox (tendsto_pi_nhds.mpr fun x ↦ ?_)
  have hschedFeas : IsPrefixStepFeasible spec (schedulePrefix t (bMap x)) t := by
    refine isPrefixStepFeasible_of_lt (fun s hs ↦ ?_) (hbFeas x)
    simp [schedulePrefix_def, hs]
  have hF_eq : F (bMap x) x = F (schedulePrefix t (bMap x)) x :=
    hpref _ _ x (fun s hs ↦ by simp [schedulePrefix_def, hs])
  rw [hF_eq, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (C * (T * L * L : ℝ) / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hdist : prefixDist t (decodeSched n (qCode n x)) (schedulePrefix t (bMap x)) ≤
      (T * L * L : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    rw [prefixDist_def]
    calc ∑ s : Fin T, (if s.1 < t then
            stepDist (decodeSched n (qCode n x) s) (schedulePrefix t (bMap x) s) else 0)
        ≤ ∑ _s : Fin T, (L * L : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          split_ifs with hs
          · rw [stepDist_def]
            calc ∑ i : Fin L, ∑ j : Fin L,
                  |decodeSched n (qCode n x) s i j - schedulePrefix t (bMap x) s i j|
                ≤ ∑ _i : Fin L, ∑ _j : Fin L, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
                  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
                  have h0 : 0 ≤ bMap x s i j := (hbFeas x s hs).1 i j
                  simp only [decodeSched, qCode, schedulePrefix_def, hs, ite_true, max_eq_left h0]
                  have hfl1 : (Nat.floor (((n + 1 : ℕ) : ℝ) * bMap x s i j) : ℝ) ≤
                      ((n + 1 : ℕ) : ℝ) * bMap x s i j := Nat.floor_le (mul_nonneg hn_pos.le h0)
                  have hfl2 : ((n + 1 : ℕ) : ℝ) * bMap x s i j <
                      (Nat.floor (((n + 1 : ℕ) : ℝ) * bMap x s i j) : ℝ) + 1 :=
                    Nat.lt_floor_add_one _
                  rw [abs_le]
                  constructor
                  · rw [le_sub_iff_add_le]
                    have : bMap x s i j ≤
                        ((Nat.floor (((n + 1 : ℕ) : ℝ) * bMap x s i j) : ℝ) + 1) /
                          ((n + 1 : ℕ) : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
                    rw [add_div] at this
                    linarith
                  · have : (Nat.floor (((n + 1 : ℕ) : ℝ) * bMap x s i j) : ℝ) /
                        ((n + 1 : ℕ) : ℝ) ≤ bMap x s i j :=
                      (div_le_iff₀ hn_pos).mpr (by linarith)
                    linarith [div_nonneg zero_le_one hn_pos.le]
              _ = (L * L : ℝ) / ((n + 1 : ℕ) : ℝ) := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  ring
          · positivity
      _ = (T * L * L : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [Real.dist_eq]
  have hbound : |F (decodeSched n (qCode n x)) x - F (schedulePrefix t (bMap x)) x| ≤
      C * ((T * L * L : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
    (hFLip _ _ (happrox_feas n x) hschedFeas x).trans (mul_le_mul_of_nonneg_left hdist hC0)
  have hlt : C * ((T * L * L : ℝ) / ((n + 1 : ℕ) : ℝ)) < ε := by
    have hN1 : (C * (T * L * L : ℝ)) / ε < ((n + 1 : ℕ) : ℝ) := by
      have : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
      linarith
    have hN2 : C * (T * L * L : ℝ) < ((n + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp hN1
    calc C * ((T * L * L : ℝ) / ((n + 1 : ℕ) : ℝ))
        = (C * (T * L * L : ℝ)) / ((n + 1 : ℕ) : ℝ) := by ring
      _ < ε := (div_lt_iff₀ hn_pos).mpr (by linarith)
  exact hbound.trans_lt hlt

lemma measurable_dpRecMeasure_comp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (hK : ∀ i, 0 ≤ spec.capacity i)
    (a : TransferSchedule L T) (ξ : Ω → DemandMatrix L T) (t : ℕ) (ht : t ≤ T)
    (bMap : DemandMatrix L T → TransferSchedule L T) (hbMeas : Measurable bMap)
    (hbFeas : ∀ x, IsPrefixStepFeasible spec (bMap x) t) :
    Measurable (fun x : DemandMatrix L T ↦ dpRecMeasure P spec a ξ t (bMap x) x) := by
  have hlm := dpRecMeasure_lip_and_meas P spec hK a ξ (T - t) t (by omega)
  obtain ⟨C, hC0, hLip, hMeas⟩ := hlm
  refine caratheodory_measurable spec t (fun b x ↦ dpRecMeasure P spec a ξ t b x)
    (fun b₁ b₂ x hb ↦ dpRecMeasure_eq_of_prefix P spec a ξ (T - t) t (by omega) hb (fun _ _ ↦ rfl))
    ⟨C, hC0, fun b₁ b₂ hb₁ hb₂ x ↦ hLip b₁ b₂ hb₁ hb₂ x⟩ hMeas bMap hbMeas hbFeas

lemma measurable_dpStepInf_comp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (hK : ∀ i, 0 ≤ spec.capacity i)
    (a : TransferSchedule L T) (ξ : Ω → DemandMatrix L T) (t : ℕ) (ht : t < T)
    (bMap : DemandMatrix L T → TransferSchedule L T) (hbMeas : Measurable bMap)
    (hbFeas : ∀ x, IsPrefixStepFeasible spec (bMap x) t) :
    Measurable (fun p : DemandMatrix L T × (Fin L → ℝ) ↦
      dpStepInf P spec a ξ t ht (bMap p.1) p.1 p.2) := by
  obtain ⟨uSeq, huSeq⟩ := exists_dense_seq_unitSimplexStep L
  obtain ⟨C_next, hCnext0, hLip_next, hMeas_next⟩ :=
    dpRecMeasure_lip_and_meas P spec hK a ξ (T - (t + 1)) (t + 1) (by omega)
  have hLipStep := dpStepInf_lip_of_next P spec hK a ξ t ht hCnext0 hLip_next
  refine caratheodory_measurable spec t
    (fun b (p : DemandMatrix L T × (Fin L → ℝ)) ↦ dpStepInf P spec a ξ t ht b p.1 p.2)
    (fun b₁ b₂ p hb ↦ ?_)
    ⟨_, hLipStep.1, fun b₁ b₂ hb₁ hb₂ p ↦ hLipStep.2 b₁ b₂ hb₁ hb₂ p.1 p.2⟩
    (fun b hb ↦ dpStepInf_measurable_of_cont P spec hK a ξ t ht huSeq hMeas_next hb
      (fun p ↦ dpStepTerm_continuousOn_of_lip P spec hK a ξ t ht hCnext0 hLip_next hb p.1 p.2))
    (fun p : DemandMatrix L T × (Fin L → ℝ) ↦ bMap p.1) (hbMeas.comp measurable_fst)
    (fun p ↦ hbFeas p.1)
  have hfeas : dpStepFeasibleSet spec b₁ t = dpStepFeasibleSet spec b₂ t := by
    ext bToday
    simp only [mem_dpStepFeasibleSet_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
    have hst : ∀ j, ∀ k ∈ Finset.Ico 1 (maxMinStay spec),
        secondmentState spec b₁ t i j k = secondmentState spec b₂ t i j k := fun j k _ ↦
      secondmentState_eq_of_lt spec t hb i j k
    rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ hst j k hk]
  rw [dpStepInf_def, dpStepInf_def, hfeas]
  apply congrArg sInf
  ext v
  simp only [Set.mem_image]
  refine exists_congr fun bToday ↦ and_congr_right fun _ ↦ ?_
  rw [dpStepTerm_def, dpStepTerm_def]
  have hdc : dailyDeployCost spec a (scheduleUpdate ⟨t, ht⟩ bToday b₁)
      (demandUpdate ⟨t, ht⟩ p.2 p.1) ⟨t, ht⟩ =
      dailyDeployCost spec a (scheduleUpdate ⟨t, ht⟩ bToday b₂)
      (demandUpdate ⟨t, ht⟩ p.2 p.1) ⟨t, ht⟩ := by
    refine dailyDeployCost_eq_of_prefix a (fun s hs ↦ ?_) rfl
    by_cases hst : s = ⟨t, ht⟩
    · subst hst; simp [scheduleUpdate_def]
    · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
      simp [scheduleUpdate_def, hst, hb s (lt_of_le_of_ne hs hne)]
  have hdp : dpRecMeasure P spec a ξ (t + 1) (scheduleUpdate ⟨t, ht⟩ bToday b₁)
      (demandUpdate ⟨t, ht⟩ p.2 p.1) =
      dpRecMeasure P spec a ξ (t + 1) (scheduleUpdate ⟨t, ht⟩ bToday b₂)
      (demandUpdate ⟨t, ht⟩ p.2 p.1) := by
    refine dpRecMeasure_eq_of_prefix P spec a ξ (T - (t + 1)) (t + 1) (by omega)
      (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
    by_cases hst : s = ⟨t, ht⟩
    · subst hst; simp [scheduleUpdate_def]
    · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
      simp [scheduleUpdate_def, hst, hb s (by omega)]
  rw [hdc, hdp]

/-! ### 2. Global `ENNReal` Bounds and Disintegrated `P`-Integrability -/

/-- Sum of nonnegative hospital capacities, bounding any prefix-feasible one-day transfer matrix. -/
@[expose] noncomputable def capSum (spec : NetworkSpec L T) : ℝ :=
  ∑ i : Fin L, max (spec.capacity i) 0

/-- Definitional unfolding lemma for `capSum`. -/
lemma capSum_def (spec : NetworkSpec L T) :
    capSum spec = ∑ i : Fin L, max (spec.capacity i) 0 := rfl

lemma capSum_nonneg (spec : NetworkSpec L T) : 0 ≤ capSum spec := by
  rw [capSum_def spec]
  exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _

lemma prefix_entry_bounds {spec : NetworkSpec L T} {b : TransferSchedule L T} {m : ℕ}
    (hb : IsPrefixStepFeasible spec b m) {s : Fin T} (hs : s.1 < m) (i j : Fin L) :
    0 ≤ b s i j ∧ b s i j ≤ capSum spec := by
  have hbs := hb s hs
  refine ⟨hbs.1 i j, ?_⟩
  have hle_row : b s i j ≤ ∑ j' : Fin L, b s i j' :=
    Finset.single_le_sum (fun j' _ ↦ hbs.1 i j') (Finset.mem_univ j)
  have hsec0 : 0 ≤ ∑ j' : Fin L, ∑ k ∈ Finset.Ico 1 (maxMinStay spec),
      secondmentState spec b s.1 i j' k := by
    refine Finset.sum_nonneg fun j' _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
    rw [secondmentState_def]
    refine Finset.sum_nonneg fun k₀ _ ↦ ?_
    split_ifs with hk₀
    · exact (hb k₀ (hk₀.1.trans hs)).1 i j'
    · exact le_rfl
  have hcap_i : spec.capacity i ≤ capSum spec :=
    (le_max_left _ _).trans (Finset.single_le_sum (f := fun i' ↦ max (spec.capacity i') 0)
      (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ i))
  linarith [hbs.2.2 i]

/-- Uniform daily cost constant bound depending on `(spec, a, tFin)`. -/
@[expose] noncomputable def dailyConstBound (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (tFin : Fin T) : ℝ :=
  (∑ i : Fin L, ∑ j : Fin L,
    (|emergencyUnitCost spec tFin i j| * (capSum spec + |a tFin i j|) +
      |cancelAdjUnitCost spec tFin i j| * (|a tFin i j| + capSum spec))) +
  ∑ i : Fin L, |spec.shortageCost tFin i| * (|spec.capacity i| + 2 * (T : ℝ) * capSum spec)

/-- Definitional unfolding lemma for `dailyConstBound`. -/
lemma dailyConstBound_def (spec : NetworkSpec L T) (a : TransferSchedule L T) (tFin : Fin T) :
    dailyConstBound spec a tFin =
      (∑ i : Fin L, ∑ j : Fin L,
        (|emergencyUnitCost spec tFin i j| * (capSum spec + |a tFin i j|) +
          |cancelAdjUnitCost spec tFin i j| * (|a tFin i j| + capSum spec))) +
      ∑ i : Fin L, |spec.shortageCost tFin i| * (|spec.capacity i| + 2 * (T : ℝ) * capSum spec) :=
  rfl

lemma dailyConstBound_nonneg (spec : NetworkSpec L T) (a : TransferSchedule L T) (tFin : Fin T) :
    0 ≤ dailyConstBound spec a tFin := by
  have hcs := capSum_nonneg spec
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    add_nonneg (mul_nonneg (abs_nonneg _) (by positivity))
      (mul_nonneg (abs_nonneg _) (by positivity)))
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (by positivity))

/-- `ENNReal` upper bound on day-`t` deployment cost as a function of day-`t` demand `ξNow`. -/
@[expose] noncomputable def dailyBoundENN (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (tFin : Fin T) (ξNow : Fin L → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (dailyConstBound spec a tFin) +
    ∑ i : Fin L, ENNReal.ofReal |spec.shortageCost tFin i| * ‖ξNow i‖ₑ

/-- Definitional unfolding lemma for `dailyBoundENN`. -/
lemma dailyBoundENN_def (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (tFin : Fin T) (ξNow : Fin L → ℝ) :
    dailyBoundENN spec a tFin ξNow =
      ENNReal.ofReal (dailyConstBound spec a tFin) +
        ∑ i : Fin L, ENNReal.ofReal |spec.shortageCost tFin i| * ‖ξNow i‖ₑ := rfl

lemma measurable_dailyBoundENN (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (tFin : Fin T) :
    Measurable (dailyBoundENN spec a tFin) := by
  have hfn : dailyBoundENN spec a tFin = fun ξNow ↦
      ENNReal.ofReal (dailyConstBound spec a tFin) +
        ∑ i : Fin L, ENNReal.ofReal |spec.shortageCost tFin i| * ‖ξNow i‖ₑ :=
    funext (dailyBoundENN_def spec a tFin)
  rw [hfn]
  exact measurable_const.add
    (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (measurable_pi_apply i).eNorm)

lemma abs_dailyDeployCost_le_of_prefix {spec : NetworkSpec L T} (a : TransferSchedule L T)
    {b : TransferSchedule L T} {tFin : Fin T} (hb : IsPrefixStepFeasible spec b (tFin.1 + 1))
    (ξHist : DemandMatrix L T) (ξNow : Fin L → ℝ) :
    ‖dailyDeployCost spec a b (demandUpdate tFin ξNow ξHist) tFin‖ₑ ≤
      dailyBoundENN spec a tFin ξNow := by
  have hpart1 :
      |∑ i : Fin L, ∑ j : Fin L,
        (emergencyUnitCost spec tFin i j * max (b tFin i j - a tFin i j) 0 +
          cancelAdjUnitCost spec tFin i j * max (a tFin i j - b tFin i j) 0)| ≤
      ∑ i : Fin L, ∑ j : Fin L,
        (|emergencyUnitCost spec tFin i j| * (capSum spec + |a tFin i j|) +
          |cancelAdjUnitCost spec tFin i j| * (|a tFin i j| + capSum spec)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hb_b := prefix_entry_bounds hb (Nat.lt_succ_self tFin.1) i j
    have h1 : |emergencyUnitCost spec tFin i j * max (b tFin i j - a tFin i j) 0| ≤
        |emergencyUnitCost spec tFin i j| * (capSum spec + |a tFin i j|) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg (le_max_right _ _)]
      have hba : b tFin i j - a tFin i j ≤ capSum spec + |a tFin i j| := by
        linarith [hb_b.2, neg_abs_le (a tFin i j)]
      exact max_le hba (by linarith [capSum_nonneg spec, abs_nonneg (a tFin i j)])
    have h2 : |cancelAdjUnitCost spec tFin i j * max (a tFin i j - b tFin i j) 0| ≤
        |cancelAdjUnitCost spec tFin i j| * (|a tFin i j| + capSum spec) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg (le_max_right _ _)]
      have hab : a tFin i j - b tFin i j ≤ |a tFin i j| + capSum spec := by
        linarith [hb_b.1, le_abs_self (a tFin i j), capSum_nonneg spec]
      exact max_le hab (by linarith [capSum_nonneg spec, abs_nonneg (a tFin i j)])
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hpart2 :
      |∑ i : Fin L, spec.shortageCost tFin i *
        max (staffingImbalance spec b (demandUpdate tFin ξNow ξHist) tFin i) 0| ≤
      ∑ i : Fin L,
        (|spec.shortageCost tFin i| * (|spec.capacity i| + 2 * (T : ℝ) * capSum spec) +
          |spec.shortageCost tFin i| * |ξNow i|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    have himb : |max (staffingImbalance spec b (demandUpdate tFin ξNow ξHist) tFin i) 0| ≤
        (|spec.capacity i| + 2 * (T : ℝ) * capSum spec) + |ξNow i| := by
      rw [abs_of_nonneg (le_max_right _ _)]
      have hOut0 : 0 ≤ activeOut spec b tFin i := by
        rw [activeOut_def]
        refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k hk ↦ ?_
        have hk_le := Fin.le_iff_val_le_val.mp (activeWindow_le hk)
        exact (prefix_entry_bounds hb (Nat.lt_succ_of_le hk_le) i j).1
      have hOut_le : activeOut spec b tFin i ≤ (T : ℝ) * capSum spec := by
        rw [activeOut_def]
        calc ∑ j : Fin L, ∑ k ∈ activeWindow (spec.minStay i j) tFin, b k i j
            ≤ ∑ j : Fin L, ∑ k : Fin T, (if k.1 ≤ tFin.1 then b k i j else 0) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              calc ∑ k ∈ activeWindow (spec.minStay i j) tFin, b k i j
                  ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin T ↦ k.1 ≤ tFin.1), b k i j := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k hk _ ↦ ?_)
                    · intro k hk
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      exact Fin.le_iff_val_le_val.mp (activeWindow_le hk)
                    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                      exact (prefix_entry_bounds hb (Nat.lt_succ_of_le hk) i j).1
                _ = ∑ k : Fin T, (if k.1 ≤ tFin.1 then b k i j else 0) := by
                    rw [Finset.sum_filter]
          _ = ∑ k : Fin T, (if k.1 ≤ tFin.1 then ∑ j : Fin L, b k i j else 0) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              split_ifs
              · rfl
              · exact Finset.sum_const_zero
          _ ≤ ∑ _k : Fin T, capSum spec := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              split_ifs with hk
              · calc ∑ j : Fin L, b k i j
                    ≤ spec.capacity i := by
                      have hrow := (hb k (Nat.lt_succ_of_le hk)).2.2 i
                      have hsec0 : 0 ≤ ∑ j : Fin L, ∑ m ∈ Finset.Ico 1 (maxMinStay spec),
                          secondmentState spec b k.1 i j m := by
                        refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun m _ ↦ ?_
                        rw [secondmentState_def]
                        refine Finset.sum_nonneg fun k₀ _ ↦ ?_
                        split_ifs with hk₀
                        · exact (hb k₀ (hk₀.1.trans (Nat.lt_succ_of_le hk))).1 i j
                        · exact le_rfl
                      linarith
                  _ ≤ capSum spec :=
                      (le_max_left _ _).trans (Finset.single_le_sum
                        (f := fun i' ↦ max (spec.capacity i') 0)
                        (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ i))
              · exact capSum_nonneg spec
          _ = (T : ℝ) * capSum spec := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hIn0 : 0 ≤ activeIn spec b tFin i := by
        rw [activeIn_def]
        refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k hk ↦ ?_
        have hk_le := Fin.le_iff_val_le_val.mp (activeWindow_le hk)
        exact (prefix_entry_bounds hb (Nat.lt_succ_of_le hk_le) j i).1
      have hIn_le : activeIn spec b tFin i ≤ (T : ℝ) * capSum spec := by
        rw [activeIn_def]
        calc ∑ j : Fin L, ∑ k ∈ activeWindow (spec.minStay j i) tFin, b k j i
            ≤ ∑ j : Fin L, ∑ k : Fin T, (if k.1 ≤ tFin.1 then b k j i else 0) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              calc ∑ k ∈ activeWindow (spec.minStay j i) tFin, b k j i
                  ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin T ↦ k.1 ≤ tFin.1), b k j i := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k hk _ ↦ ?_)
                    · intro k hk
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                      exact Fin.le_iff_val_le_val.mp (activeWindow_le hk)
                    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                      exact (prefix_entry_bounds hb (Nat.lt_succ_of_le hk) j i).1
                _ = ∑ k : Fin T, (if k.1 ≤ tFin.1 then b k j i else 0) := by
                    rw [Finset.sum_filter]
          _ = ∑ k : Fin T, (if k.1 ≤ tFin.1 then ∑ j : Fin L, b k j i else 0) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              split_ifs
              · rfl
              · exact Finset.sum_const_zero
          _ ≤ ∑ _k : Fin T, capSum spec := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              split_ifs with hk
              · calc ∑ j : Fin L, b k j i
                    ≤ ∑ j : Fin L, ∑ i' : Fin L, b k j i' :=
                      Finset.sum_le_sum fun j _ ↦
                        Finset.single_le_sum (fun i' _ ↦
                          (prefix_entry_bounds hb (Nat.lt_succ_of_le hk) j i').1)
                          (Finset.mem_univ i)
                  _ ≤ ∑ j : Fin L, max (spec.capacity j) 0 := by
                      refine Finset.sum_le_sum fun j _ ↦ (le_trans ?_ (le_max_left _ _))
                      have hrow := (hb k (Nat.lt_succ_of_le hk)).2.2 j
                      have hsec0 : 0 ≤ ∑ i' : Fin L, ∑ m ∈ Finset.Ico 1 (maxMinStay spec),
                          secondmentState spec b k.1 j i' m := by
                        refine Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun m _ ↦ ?_
                        rw [secondmentState_def]
                        refine Finset.sum_nonneg fun k₀ _ ↦ ?_
                        split_ifs with hk₀
                        · exact (hb k₀ (hk₀.1.trans (Nat.lt_succ_of_le hk))).1 j i'
                        · exact le_rfl
                      linarith
                  _ = capSum spec := rfl
              · exact capSum_nonneg spec
          _ = (T : ℝ) * capSum spec := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have himb_le : staffingImbalance spec b (demandUpdate tFin ξNow ξHist) tFin i ≤
          (|spec.capacity i| + 2 * (T : ℝ) * capSum spec) + |ξNow i| := by
        rw [staffingImbalance_def, demandUpdate_def]
        simp only [ite_true]
        linarith [neg_abs_le (spec.capacity i), le_abs_self (ξNow i)]
      exact max_le himb_le
        (add_nonneg (add_nonneg (abs_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (capSum_nonneg spec)))
          (abs_nonneg _))
    calc |spec.shortageCost tFin i| *
          |max (staffingImbalance spec b (demandUpdate tFin ξNow ξHist) tFin i) 0|
        ≤ |spec.shortageCost tFin i| *
            ((|spec.capacity i| + 2 * (T : ℝ) * capSum spec) + |ξNow i|) :=
          mul_le_mul_of_nonneg_left himb (abs_nonneg _)
      _ = |spec.shortageCost tFin i| * (|spec.capacity i| + 2 * (T : ℝ) * capSum spec) +
            |spec.shortageCost tFin i| * |ξNow i| := by ring
  have hreal : |dailyDeployCost spec a b (demandUpdate tFin ξNow ξHist) tFin| ≤
      dailyConstBound spec a tFin + ∑ i : Fin L, |spec.shortageCost tFin i| * |ξNow i| := by
    rw [dailyDeployCost_def, dailyConstBound_def]
    rw [Finset.sum_add_distrib] at hpart2
    linarith [abs_add_le
      (∑ i : Fin L, ∑ j : Fin L,
        (emergencyUnitCost spec tFin i j * max (b tFin i j - a tFin i j) 0 +
          cancelAdjUnitCost spec tFin i j * max (a tFin i j - b tFin i j) 0))
      (∑ i : Fin L, spec.shortageCost tFin i *
        max (staffingImbalance spec b (demandUpdate tFin ξNow ξHist) tFin i) 0)]
  rw [Real.eNorm_eq_ofReal_abs]
  calc ENNReal.ofReal |dailyDeployCost spec a b (demandUpdate tFin ξNow ξHist) tFin|
      ≤ ENNReal.ofReal (dailyConstBound spec a tFin +
          ∑ i : Fin L, |spec.shortageCost tFin i| * |ξNow i|) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (dailyConstBound spec a tFin) +
          ENNReal.ofReal (∑ i : Fin L, |spec.shortageCost tFin i| * |ξNow i|) :=
        ENNReal.ofReal_add (dailyConstBound_nonneg spec a tFin)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = dailyBoundENN spec a tFin ξNow := by
        rw [dailyBoundENN, ENNReal.ofReal_sum_of_nonneg
          (fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ENNReal.ofReal_mul (abs_nonneg _), Real.eNorm_eq_ofReal_abs]

/-- `ENNReal` backward recursion dominating `‖dpRecMeasure‖ₑ` everywhere. -/
noncomputable def dpBoundENN {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (ξ : Ω → DemandMatrix L T) : (t : ℕ) → DemandMatrix L T → ℝ≥0∞
  | t, ξHist =>
    if ht : t < T then
      let tFin : Fin T := ⟨t, ht⟩
      ∫⁻ ξNow : Fin L → ℝ,
        (dailyBoundENN spec a tFin ξNow +
          dpBoundENN P spec a ξ (t + 1) (demandUpdate tFin ξNow ξHist))
        ∂(dpKernel P ξ tFin (demandPrefix t ξHist))
    else 0
termination_by t _ => T - t

@[simp]
lemma dpBoundENN_terminal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (ξ : Ω → DemandMatrix L T) (ξHist : DemandMatrix L T) :
    dpBoundENN P spec a ξ T ξHist = 0 := by
  rw [dpBoundENN.eq_1 (P := P) (spec := spec), dite_eq_right_of_eq_false (by simp)]

lemma dpBoundENN_step_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (ξ : Ω → DemandMatrix L T) {t : ℕ} (ht : t < T) (ξHist : DemandMatrix L T) :
    dpBoundENN P spec a ξ t ξHist =
      let tFin : Fin T := ⟨t, ht⟩
      ∫⁻ ξNow : Fin L → ℝ,
        (dailyBoundENN spec a tFin ξNow +
          dpBoundENN P spec a ξ (t + 1) (demandUpdate tFin ξNow ξHist))
        ∂(dpKernel P ξ tFin (demandPrefix t ξHist)) := by
  rw [dpBoundENN, dite_eq_left_of_eq_true (eq_true ht)]

lemma dpBoundENN_eq_of_prefix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (ξ : Ω → DemandMatrix L T) :
    ∀ (n t : ℕ), t + n = T → ∀ {ξ₁ ξ₂ : DemandMatrix L T},
      (∀ s : Fin T, s.1 < t → ξ₁ s = ξ₂ s) →
      dpBoundENN P spec a ξ t ξ₁ = dpBoundENN P spec a ξ t ξ₂ := by
  intro n
  induction n with
  | zero =>
    intro t ht ξ₁ ξ₂ _
    have ht_eq : t = T := by omega
    subst ht_eq
    simp [dpBoundENN_terminal]
  | succ n ih =>
    intro t ht ξ₁ ξ₂ hξ
    have ht_lt : t < T := by omega
    let tFin : Fin T := ⟨t, ht_lt⟩
    rw [dpBoundENN_step_eq P spec a ξ ht_lt ξ₁, dpBoundENN_step_eq P spec a ξ ht_lt ξ₂]
    dsimp only
    have hpref : demandPrefix t ξ₁ = demandPrefix t ξ₂ := by
      ext s i
      simp only [demandPrefix_def]
      split_ifs with hs
      · rw [hξ s hs]
      · rfl
    rw [hpref]
    refine lintegral_congr fun ξNow ↦ ?_
    congr 1
    refine ih (t + 1) (by omega) fun s hs ↦ ?_
    by_cases hst : s = tFin
    · subst hst; simp [demandUpdate_def, tFin]
    · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
      have hslt : s.1 < t := by omega
      simp [demandUpdate_def, hξ s hslt]

lemma measurable_dpBoundENN {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (ξ : Ω → DemandMatrix L T) :
    ∀ (n t : ℕ), t + n = T → Measurable (dpBoundENN P spec a ξ t) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    have ht_eq : t = T := by omega
    have h0 : dpBoundENN P spec a ξ t = fun _ ↦ 0 := by
      ext ξHist
      rw [ht_eq, dpBoundENN_terminal]
    rw [h0]
    exact measurable_const
  | succ n ih =>
    intro t ht
    have ht_lt : t < T := by omega
    let tFin : Fin T := ⟨t, ht_lt⟩
    have hm_next := ih (t + 1) (by omega)
    have hf : Measurable (fun p : DemandMatrix L T × (Fin L → ℝ) ↦
        dailyBoundENN spec a tFin p.2 +
          dpBoundENN P spec a ξ (t + 1) (demandUpdate tFin p.2 p.1)) := by
      refine Measurable.add ((measurable_dailyBoundENN spec a tFin).comp measurable_snd) ?_
      exact hm_next.comp
        ((measurable_demandUpdate tFin).comp (measurable_snd.prodMk measurable_fst))
    have hkern : Measurable (fun x : DemandMatrix L T ↦
        ∫⁻ ξNow : Fin L → ℝ, (dailyBoundENN spec a tFin ξNow +
          dpBoundENN P spec a ξ (t + 1) (demandUpdate tFin ξNow x))
          ∂(dpKernel P ξ tFin x)) := hf.lintegral_kernel_prod_right'
    have heq : dpBoundENN P spec a ξ t = (fun x ↦
        ∫⁻ ξNow : Fin L → ℝ, (dailyBoundENN spec a tFin ξNow +
          dpBoundENN P spec a ξ (t + 1) (demandUpdate tFin ξNow x))
          ∂(dpKernel P ξ tFin x)) ∘ demandPrefix t := by
      ext ξHist
      rw [dpBoundENN_step_eq P spec a ξ ht_lt ξHist, Function.comp_apply]
      refine lintegral_congr fun ξNow ↦ ?_
      congr 1
      refine dpBoundENN_eq_of_prefix P spec a ξ (T - (t + 1)) (t + 1) (by omega) fun s hs ↦ ?_
      by_cases hst : s = tFin
      · subst hst; simp [demandUpdate_def, tFin]
      · have hslt : s.1 < t := by
          have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
          omega
        simp only [demandUpdate_def, demandPrefix_def, hslt, ite_true]
        split_ifs with h
        · exact absurd h hst
        · rfl
    rw [heq]
    exact hkern.comp (measurable_demandPrefix t)

lemma dpRecMeasure_enorm_le_dpBoundENN {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (hK : ∀ i, 0 ≤ spec.capacity i)
    (a : TransferSchedule L T) (ξ : Ω → DemandMatrix L T) :
    ∀ (n t : ℕ), t + n = T → ∀ {bHist : TransferSchedule L T},
      IsPrefixStepFeasible spec bHist t → ∀ ξHist : DemandMatrix L T,
        ‖dpRecMeasure P spec a ξ t bHist ξHist‖ₑ ≤ dpBoundENN P spec a ξ t ξHist := by
  intro n
  induction n with
  | zero =>
    intro t ht bHist _ ξHist
    have ht_eq : t = T := by omega
    subst ht_eq
    simp [dpRecMeasure_terminal, dpBoundENN_terminal]
  | succ n ih =>
    intro t ht bHist hbHist ξHist
    have ht_lt : t < T := by omega
    let tFin : Fin T := ⟨t, ht_lt⟩
    rw [dpRecMeasure_step_eq P spec a ξ ht_lt bHist ξHist,
      dpBoundENN_step_eq P spec a ξ ht_lt ξHist]
    dsimp only
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ξNow ↦ ?_)
    let B : ℝ≥0∞ := dailyBoundENN spec a tFin ξNow +
      dpBoundENN P spec a ξ (t + 1) (demandUpdate tFin ξNow ξHist)
    by_cases hB : B = ⊤
    · simp only [B] at hB
      rw [hB]
      exact le_top
    · have hB_real : B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB).symm
      have hterm : ∀ bToday ∈ dpStepFeasibleSet spec bHist t,
          |dpStepTerm P spec a ξ t ht_lt bHist bToday ξHist ξNow| ≤ B.toReal := by
        intro bToday hbToday
        have hbNext : IsPrefixStepFeasible spec (scheduleUpdate tFin bToday bHist) (t + 1) :=
          isPrefixStepFeasible_scheduleUpdate ht_lt hbHist hbToday
        have h1 := abs_dailyDeployCost_le_of_prefix (tFin := tFin) a hbNext ξHist ξNow
        have h2 := ih (t + 1) (by omega) hbNext (demandUpdate tFin ξNow ξHist)
        have h3 : ‖dpStepTerm P spec a ξ t ht_lt bHist bToday ξHist ξNow‖ₑ ≤ B := by
          rw [dpStepTerm_def]
          exact (eNorm_add_le _ _).trans (add_le_add h1 h2)
        rw [Real.eNorm_eq_ofReal_abs, hB_real, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
          at h3
        exact h3
      have h0mem : (0 : Fin L → Fin L → ℝ) ∈ dpStepFeasibleSet spec bHist t := by
        refine ⟨fun _ _ ↦ le_rfl, fun _ ↦ rfl, fun i ↦ ?_⟩
        simpa [remCap_def] using remCap_nonneg_of_prefix hK (by omega) hbHist i
      have hne : ((fun bToday ↦ dpStepTerm P spec a ξ t ht_lt bHist bToday ξHist ξNow) ''
          dpStepFeasibleSet spec bHist t).Nonempty := ⟨_, Set.mem_image_of_mem _ h0mem⟩
      have hbdd : BddBelow ((fun bToday ↦
            dpStepTerm P spec a ξ t ht_lt bHist bToday ξHist ξNow) ''
            dpStepFeasibleSet spec bHist t) :=
        ⟨-B.toReal, fun _ ⟨bToday, hbToday, hy⟩ ↦ by
          rw [← hy]; exact (abs_le.mp (hterm bToday hbToday)).1⟩
      have hle_B : sInf ((fun bToday ↦
            dpStepTerm P spec a ξ t ht_lt bHist bToday ξHist ξNow) ''
            dpStepFeasibleSet spec bHist t) ≤ B.toReal :=
        (csInf_le hbdd (Set.mem_image_of_mem _ h0mem)).trans (abs_le.mp (hterm 0 h0mem)).2
      have hge_B : -B.toReal ≤ sInf ((fun bToday ↦
            dpStepTerm P spec a ξ t ht_lt bHist bToday ξHist ξNow) ''
            dpStepFeasibleSet spec bHist t) :=
        le_csInf hne fun _ ⟨bToday, hbToday, hy⟩ ↦ by
          rw [← hy]; exact (abs_le.mp (hterm bToday hbToday)).1
      rw [Real.eNorm_eq_ofReal_abs]
      change ENNReal.ofReal |sInf ((fun bToday ↦
            dpStepTerm P spec a ξ t ht_lt bHist bToday ξHist ξNow) ''
            dpStepFeasibleSet spec bHist t)| ≤ B
      rw [hB_real]
      exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨hge_B, hle_B⟩)

private lemma lintegral_dailyBoundENN_lt_top {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (ξ : Ω → DemandMatrix L T) (hξm : Measurable ξ)
    (hξInt : ∀ (t : Fin T) (i : Fin L), Integrable (fun ω ↦ ξ ω t i) P) (tFin : Fin T) :
    ∫⁻ ω, dailyBoundENN spec a tFin (ξ ω tFin) ∂P < ⊤ := by
  simp only [dailyBoundENN]
  rw [lintegral_add_left measurable_const]
  refine ENNReal.add_lt_top.mpr ⟨by simp, ?_⟩
  have hYm : Measurable (fun ω ↦ ξ ω tFin) := (measurable_pi_apply tFin).comp hξm
  have hYi : ∀ i : Fin L, Measurable (fun ω ↦ ξ ω tFin i) := fun i ↦
    (measurable_pi_apply i).comp hYm
  have hsum_eq : ∫⁻ ω, ∑ i : Fin L, ENNReal.ofReal |spec.shortageCost tFin i| * ‖ξ ω tFin i‖ₑ ∂P =
      ∑ i : Fin L, ∫⁻ ω, ENNReal.ofReal |spec.shortageCost tFin i| * ‖ξ ω tFin i‖ₑ ∂P :=
    lintegral_finsetSum Finset.univ fun i _ ↦ measurable_const.mul (hYi i).eNorm
  rw [hsum_eq]
  refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
  rw [lintegral_const_mul _ (hYi i).eNorm]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hξInt tFin i).2

lemma lintegral_dpBoundENN_lt_top {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (ξ : Ω → DemandMatrix L T) (hξm : Measurable ξ)
    (hξInt : ∀ (t : Fin T) (i : Fin L), Integrable (fun ω ↦ ξ ω t i) P) :
    ∀ (n t : ℕ), t + n = T →
      ∫⁻ ω, dpBoundENN P spec a ξ t (demandPrefix t (ξ ω)) ∂P < ⊤ := by
  intro n
  induction n with
  | zero =>
    intro t ht
    have ht_eq : t = T := by omega
    subst ht_eq
    simp [dpBoundENN_terminal]
  | succ n ih =>
    intro t ht
    have ht_lt : t < T := by omega
    let tFin : Fin T := ⟨t, ht_lt⟩
    let X : Ω → DemandMatrix L T := fun ω ↦ demandPrefix t (ξ ω)
    let Y : Ω → (Fin L → ℝ) := fun ω ↦ ξ ω tFin
    have hXm : Measurable X := (measurable_demandPrefix t).comp hξm
    have hYm : Measurable Y := (measurable_pi_apply tFin).comp hξm
    let f : DemandMatrix L T × (Fin L → ℝ) → ℝ≥0∞ := fun p ↦
      dailyBoundENN spec a tFin p.2 +
        dpBoundENN P spec a ξ (t + 1) (demandUpdate tFin p.2 p.1)
    have hfm : Measurable f :=
      ((measurable_dailyBoundENN spec a tFin).comp measurable_snd).add
        ((measurable_dpBoundENN P spec a ξ (T - (t + 1)) (t + 1) (by omega)).comp
          ((measurable_demandUpdate tFin).comp (measurable_snd.prodMk measurable_fst)))
    have hstep : ∫⁻ ω, dpBoundENN P spec a ξ t (X ω) ∂P =
        ∫⁻ ω, dailyBoundENN spec a tFin (Y ω) ∂P +
          ∫⁻ ω, dpBoundENN P spec a ξ (t + 1) (demandPrefix (t + 1) (ξ ω)) ∂P := by
      calc ∫⁻ ω, dpBoundENN P spec a ξ t (X ω) ∂P
          = ∫⁻ ω, (∫⁻ y, f (X ω, y) ∂(dpKernel P ξ tFin (X ω))) ∂P := by
            refine lintegral_congr fun ω ↦ ?_
            have hpref_X : demandPrefix t (X ω) = X ω := by
              ext s i; simp only [X, demandPrefix_def]; split_ifs <;> rfl
            rw [dpBoundENN_step_eq P spec a ξ ht_lt (X ω), hpref_X]
        _ = ∫⁻ x, (∫⁻ y, f (x, y) ∂(dpKernel P ξ tFin x)) ∂(P.map X) :=
            (lintegral_map hfm.lintegral_kernel_prod_right' hXm).symm
        _ = ∫⁻ p, f p ∂((P.map X) ⊗ₘ dpKernel P ξ tFin) :=
            (Measure.lintegral_compProd hfm).symm
        _ = ∫⁻ p, f p ∂(P.map fun ω ↦ (X ω, Y ω)) := by
            rw [dpKernel_def, compProd_map_condDistrib hXm.aemeasurable hYm.aemeasurable]
        _ = ∫⁻ ω, f (X ω, Y ω) ∂P := lintegral_map hfm (hXm.prodMk hYm)
        _ = ∫⁻ ω, (dailyBoundENN spec a tFin (Y ω) +
              dpBoundENN P spec a ξ (t + 1) (demandPrefix (t + 1) (ξ ω))) ∂P := by
            refine lintegral_congr fun ω ↦ ?_
            dsimp [f, X, Y]
            rw [demandUpdate_demandPrefix ht_lt (ξ ω)]
        _ = ∫⁻ ω, dailyBoundENN spec a tFin (Y ω) ∂P +
              ∫⁻ ω, dpBoundENN P spec a ξ (t + 1) (demandPrefix (t + 1) (ξ ω)) ∂P :=
            lintegral_add_left ((measurable_dailyBoundENN spec a tFin).comp hYm) _
    rw [hstep]
    exact ENNReal.add_lt_top.mpr
      ⟨lintegral_dailyBoundENN_lt_top P spec a ξ hξm hξInt tFin, ih (t + 1) (by omega)⟩

lemma integrable_dpRecMeasure_comp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (hK : ∀ i, 0 ≤ spec.capacity i)
    (a : TransferSchedule L T) (ξ : Ω → DemandMatrix L T) (hξm : Measurable ξ)
    (hξInt : ∀ (t : Fin T) (i : Fin L), Integrable (fun ω ↦ ξ ω t i) P)
    (t : ℕ) (ht : t ≤ T)
    (bMap : DemandMatrix L T → TransferSchedule L T) (hbMeas : Measurable bMap)
    (hbFeas : ∀ x, IsPrefixStepFeasible spec (bMap x) t) :
    Integrable (fun ω ↦
      dpRecMeasure P spec a ξ t (bMap (demandPrefix t (ξ ω))) (demandPrefix t (ξ ω))) P := by
  have hm : Measurable (fun ω ↦
      dpRecMeasure P spec a ξ t (bMap (demandPrefix t (ξ ω))) (demandPrefix t (ξ ω))) :=
    (measurable_dpRecMeasure_comp P spec hK a ξ t ht bMap hbMeas hbFeas).comp
      ((measurable_demandPrefix t).comp hξm)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hle : ∫⁻ ω, ‖dpRecMeasure P spec a ξ t (bMap (demandPrefix t (ξ ω)))
        (demandPrefix t (ξ ω))‖ₑ ∂P ≤
      ∫⁻ ω, dpBoundENN P spec a ξ t (demandPrefix t (ξ ω)) ∂P :=
    lintegral_mono fun ω ↦ dpRecMeasure_enorm_le_dpBoundENN P spec hK a ξ (T - t) t (by omega)
      (hbFeas _) _
  exact hle.trans_lt (lintegral_dpBoundENN_lt_top P spec a ξ hξm hξInt (T - t) t (by omega))

lemma integrable_dpStepInf_compProd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (hK : ∀ i, 0 ≤ spec.capacity i)
    (a : TransferSchedule L T) (ξ : Ω → DemandMatrix L T) (hξm : Measurable ξ)
    (hξInt : ∀ (t : Fin T) (i : Fin L), Integrable (fun ω ↦ ξ ω t i) P)
    (t : ℕ) (ht : t < T)
    (bMap : DemandMatrix L T → TransferSchedule L T) (hbMeas : Measurable bMap)
    (hbFeas : ∀ x, IsPrefixStepFeasible spec (bMap x) t) :
    Integrable (fun p : DemandMatrix L T × (Fin L → ℝ) ↦
        dpStepInf P spec a ξ t ht (bMap p.1) p.1 p.2)
      (P.map fun ω ↦ (demandPrefix t (ξ ω), ξ ω ⟨t, ht⟩)) := by
  let tFin : Fin T := ⟨t, ht⟩
  let X : Ω → DemandMatrix L T := fun ω ↦ demandPrefix t (ξ ω)
  let Y : Ω → (Fin L → ℝ) := fun ω ↦ ξ ω tFin
  have hXm : Measurable X := (measurable_demandPrefix t).comp hξm
  have hYm : Measurable Y := (measurable_pi_apply tFin).comp hξm
  have hGm := measurable_dpStepInf_comp P spec hK a ξ t ht bMap hbMeas hbFeas
  refine ⟨hGm.aestronglyMeasurable, ?_⟩
  have hdom : ∀ p : DemandMatrix L T × (Fin L → ℝ),
      ‖dpStepInf P spec a ξ t ht (bMap p.1) p.1 p.2‖ₑ ≤
        dailyBoundENN spec a tFin p.2 +
          dpBoundENN P spec a ξ (t + 1) (demandUpdate tFin p.2 p.1) := by
    intro p
    let B : ℝ≥0∞ := dailyBoundENN spec a tFin p.2 +
      dpBoundENN P spec a ξ (t + 1) (demandUpdate tFin p.2 p.1)
    by_cases hB : B = ⊤
    · simp only [B] at hB; rw [hB]; exact le_top
    · have hB_real : B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB).symm
      have hterm : ∀ bToday ∈ dpStepFeasibleSet spec (bMap p.1) t,
          |dpStepTerm P spec a ξ t ht (bMap p.1) bToday p.1 p.2| ≤ B.toReal := by
        intro bToday hbToday
        have hbNext : IsPrefixStepFeasible spec (scheduleUpdate tFin bToday (bMap p.1)) (t + 1) :=
          isPrefixStepFeasible_scheduleUpdate ht (hbFeas p.1) hbToday
        have h1 := abs_dailyDeployCost_le_of_prefix (tFin := tFin) a hbNext p.1 p.2
        have h2 := dpRecMeasure_enorm_le_dpBoundENN P spec hK a ξ (T - (t + 1)) (t + 1) (by omega)
          hbNext (demandUpdate tFin p.2 p.1)
        have h3 : ‖dpStepTerm P spec a ξ t ht (bMap p.1) bToday p.1 p.2‖ₑ ≤ B := by
          rw [dpStepTerm_def]
          exact (eNorm_add_le _ _).trans (add_le_add h1 h2)
        rw [Real.eNorm_eq_ofReal_abs, hB_real, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
          at h3
        exact h3
      have h0mem : (0 : Fin L → Fin L → ℝ) ∈ dpStepFeasibleSet spec (bMap p.1) t := by
        refine ⟨fun _ _ ↦ le_rfl, fun _ ↦ rfl, fun i ↦ ?_⟩
        simpa [remCap_def] using remCap_nonneg_of_prefix hK (by omega) (hbFeas p.1) i
      have hne : ((fun bToday ↦ dpStepTerm P spec a ξ t ht (bMap p.1) bToday p.1 p.2) ''
          dpStepFeasibleSet spec (bMap p.1) t).Nonempty := ⟨_, Set.mem_image_of_mem _ h0mem⟩
      have hbdd : BddBelow ((fun bToday ↦
            dpStepTerm P spec a ξ t ht (bMap p.1) bToday p.1 p.2) ''
            dpStepFeasibleSet spec (bMap p.1) t) :=
        ⟨-B.toReal, fun _ ⟨bToday, hbToday, hy⟩ ↦ by
          rw [← hy]; exact (abs_le.mp (hterm bToday hbToday)).1⟩
      have hle_B : dpStepInf P spec a ξ t ht (bMap p.1) p.1 p.2 ≤ B.toReal := by
        rw [dpStepInf_def]
        exact (csInf_le hbdd (Set.mem_image_of_mem _ h0mem)).trans (abs_le.mp (hterm 0 h0mem)).2
      have hge_B : -B.toReal ≤ dpStepInf P spec a ξ t ht (bMap p.1) p.1 p.2 := by
        rw [dpStepInf_def]
        exact le_csInf hne fun _ ⟨bToday, hbToday, hy⟩ ↦ by
          rw [← hy]; exact (abs_le.mp (hterm bToday hbToday)).1
      rw [Real.eNorm_eq_ofReal_abs]
      change ENNReal.ofReal |dpStepInf P spec a ξ t ht (bMap p.1) p.1 p.2| ≤ B
      rw [hB_real]
      exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨hge_B, hle_B⟩)
  have hf_meas : Measurable (fun p : DemandMatrix L T × (Fin L → ℝ) ↦
      dailyBoundENN spec a tFin p.2 +
        dpBoundENN P spec a ξ (t + 1) (demandUpdate tFin p.2 p.1)) :=
    ((measurable_dailyBoundENN spec a tFin).comp measurable_snd).add
      ((measurable_dpBoundENN P spec a ξ (T - (t + 1)) (t + 1) (by omega)).comp
        ((measurable_demandUpdate tFin).comp (measurable_snd.prodMk measurable_fst)))
  calc ∫⁻ p, ‖dpStepInf P spec a ξ t ht (bMap p.1) p.1 p.2‖ₑ
        ∂(P.map fun ω ↦ (X ω, Y ω))
      ≤ ∫⁻ p, (dailyBoundENN spec a tFin p.2 +
          dpBoundENN P spec a ξ (t + 1) (demandUpdate tFin p.2 p.1))
          ∂(P.map fun ω ↦ (X ω, Y ω)) := lintegral_mono hdom
    _ = ∫⁻ ω, (dailyBoundENN spec a tFin (Y ω) +
          dpBoundENN P spec a ξ (t + 1) (demandPrefix (t + 1) (ξ ω))) ∂P := by
        rw [lintegral_map hf_meas (hXm.prodMk hYm)]
        refine lintegral_congr fun ω ↦ ?_
        dsimp [X, Y]
        rw [demandUpdate_demandPrefix ht (ξ ω)]
    _ = ∫⁻ ω, dailyBoundENN spec a tFin (Y ω) ∂P +
          ∫⁻ ω, dpBoundENN P spec a ξ (t + 1) (demandPrefix (t + 1) (ξ ω)) ∂P :=
        lintegral_add_left ((measurable_dailyBoundENN spec a tFin).comp hYm) _
    _ < ⊤ := ENNReal.add_lt_top.mpr
        ⟨lintegral_dailyBoundENN_lt_top P spec a ξ hξm hξInt tFin,
          lintegral_dpBoundENN_lt_top P spec a ξ hξm hξInt (T - (t + 1)) (t + 1) (by omega)⟩

lemma integrable_dailyDeployCost_of_policy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (hω : ∀ i j, 1 ≤ spec.minStay i j)
    (a : TransferSchedule L T) (ξ : Ω → DemandMatrix L T) (hξm : Measurable ξ)
    (hξInt : ∀ (t : Fin T) (i : Fin L), Integrable (fun ω ↦ ξ ω t i) P)
    (π : DemandMatrix L T → TransferSchedule L T)
    (hπ : IsPolicyFeasible spec (Set.range ξ) π) (hπm : Measurable π) (tFin : Fin T) :
    Integrable (fun ω ↦ dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin) P := by
  have hfn : (fun ω ↦ dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin) =
      (fun p : TransferSchedule L T × DemandMatrix L T ↦
        dailyDeployCost spec a p.1 p.2 tFin) ∘ (fun ω ↦ (π (ξ ω), ξ ω)) := rfl
  have hm : Measurable (fun ω ↦ dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin) := by
    rw [hfn]
    exact (measurable_dailyDeployCost spec a tFin).comp ((hπm.comp hξm).prodMk hξm)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hle : ∀ ω, ‖dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin‖ₑ ≤
      dailyBoundENN spec a tFin (ξ ω tFin) := by
    intro ω
    have hbFeas : IsPrefixStepFeasible spec (π (ξ ω)) (tFin.1 + 1) :=
      isPrefixStepFeasible_of_isDeployFeasible hω (hπ.2 (ξ ω) ⟨ω, rfl⟩) (tFin.1 + 1)
    have heq : demandUpdate tFin (ξ ω tFin) (ξ ω) = ξ ω := by
      ext s i
      simp only [demandUpdate_def]
      split_ifs with hs <;> [subst hs; skip] <;> rfl
    have h1 := abs_dailyDeployCost_le_of_prefix (tFin := tFin) a hbFeas (ξ ω) (ξ ω tFin)
    rwa [heq] at h1
  exact (lintegral_mono hle).trans_lt
    (lintegral_dailyBoundENN_lt_top P spec a ξ hξm hξInt tFin)

lemma integrable_deployCost_of_policy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (hω : ∀ i j, 1 ≤ spec.minStay i j)
    (a : TransferSchedule L T) (ξ : Ω → DemandMatrix L T) (hξm : Measurable ξ)
    (hξInt : ∀ (t : Fin T) (i : Fin L), Integrable (fun ω ↦ ξ ω t i) P)
    (π : DemandMatrix L T → TransferSchedule L T)
    (hπ : IsPolicyFeasible spec (Set.range ξ) π) (hπm : Measurable π) :
    Integrable (fun ω ↦ deployCost spec a (π (ξ ω)) (ξ ω)) P := by
  simp only [deployCost_def]
  exact integrable_finsetSum Finset.univ fun tFin _ ↦
    integrable_dailyDeployCost_of_policy P spec hω a ξ hξm hξInt π hπ hπm tFin

/-! ### 3. Disintegration Identity and General-`P` Bellman Lower Bound -/

lemma integral_dpKernel_eq_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ξ : Ω → DemandMatrix L T) (hξm : Measurable ξ)
    (tFin : Fin T) {G : DemandMatrix L T × (Fin L → ℝ) → ℝ} (hGm : Measurable G)
    (hGint : Integrable G (P.map fun ω ↦ (demandPrefix tFin.1 (ξ ω), ξ ω tFin))) :
    ∫ ω, (∫ y, G (demandPrefix tFin.1 (ξ ω), y)
        ∂dpKernel P ξ tFin (demandPrefix tFin.1 (ξ ω))) ∂P =
      ∫ ω, G (demandPrefix tFin.1 (ξ ω), ξ ω tFin) ∂P := by
  let X : Ω → DemandMatrix L T := fun ω ↦ demandPrefix tFin.1 (ξ ω)
  let Y : Ω → (Fin L → ℝ) := fun ω ↦ ξ ω tFin
  have hXm : Measurable X := (measurable_demandPrefix tFin.1).comp hξm
  have hYm : Measurable Y := (measurable_pi_apply tFin).comp hξm
  have hint_sm : StronglyMeasurable (fun x : DemandMatrix L T ↦
      ∫ y, G (x, y) ∂(dpKernel P ξ tFin x)) := by
    rw [dpKernel_def]
    exact hGm.stronglyMeasurable.integral_condDistrib
  calc ∫ ω, (∫ y, G (X ω, y) ∂(dpKernel P ξ tFin (X ω))) ∂P
      = ∫ x, (∫ y, G (x, y) ∂(dpKernel P ξ tFin x)) ∂(P.map X) :=
        (integral_map_of_stronglyMeasurable hXm hint_sm).symm
    _ = ∫ p, G p ∂((P.map X) ⊗ₘ dpKernel P ξ tFin) := by
        refine (Measure.integral_compProd ?_).symm
        rw [dpKernel_def, compProd_map_condDistrib hXm.aemeasurable hYm.aemeasurable]
        exact hGint
    _ = ∫ p, G p ∂(P.map fun ω ↦ (X ω, Y ω)) := by
        rw [dpKernel_def, compProd_map_condDistrib hXm.aemeasurable hYm.aemeasurable]
    _ = ∫ ω, G (X ω, Y ω) ∂P :=
        integral_map_of_stronglyMeasurable (hXm.prodMk hYm) hGm.stronglyMeasurable

theorem dpRecMeasure_zero_le_integral_deployCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (spec : NetworkSpec L T) (hω : ∀ i j, 1 ≤ spec.minStay i j)
    (a : TransferSchedule L T) (ξ : Ω → DemandMatrix L T) (hξm : Measurable ξ)
    (hξInt : ∀ (t : Fin T) (i : Fin L), Integrable (fun ω ↦ ξ ω t i) P)
    (π : DemandMatrix L T → TransferSchedule L T)
    (hπ : IsPolicyFeasible spec (Set.range ξ) π) (hπm : Measurable π) :
    dpRecMeasure P spec a ξ 0 0 0 ≤ ∫ ω, deployCost spec a (π (ξ ω)) (ξ ω) ∂P := by
  by_cases hT : T = 0
  · subst hT
    rw [dpRecMeasure_terminal]
    simp [deployCost_def]
  · have hTpos : 0 < T := Nat.pos_of_ne_zero hT
    have hΩne : Nonempty Ω := by
      by_contra hEmp
      have h0 : P Set.univ = 0 := by
        rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hEmp), measure_empty]
      have h1 : P Set.univ = 1 := measure_univ
      exact absurd (h0.symm.trans h1) zero_ne_one
    obtain ⟨ω₀⟩ := hΩne
    have hK : ∀ i, 0 ≤ spec.capacity i := fun i ↦ by
      have hdep := (hπ.2 (ξ ω₀) ⟨ω₀, rfl⟩)
      have hact0 : 0 ≤ activeOut spec (π (ξ ω₀)) ⟨0, hTpos⟩ i := by
        rw [activeOut_def]
        exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hdep.1 k i j
      exact hact0.trans (hdep.2.2 ⟨0, hTpos⟩ i)
    let bProj (t : ℕ) (x : DemandMatrix L T) : TransferSchedule L T :=
      projPrefix spec (schedulePrefix t (π x)) t
    have hbProjMeas : ∀ t : ℕ, Measurable (bProj t) := fun t ↦ by
      refine (projPrefix_measurable spec t).comp ?_
      rw [measurable_pi_iff]
      intro s
      simp only [schedulePrefix_def]
      split_ifs
      · exact (measurable_pi_apply s).comp hπm
      · exact measurable_const
    have hbProjFeas : ∀ t ≤ T, ∀ x, IsPrefixStepFeasible spec (bProj t x) t := fun t ht x ↦
      projPrefix_isPrefixStepFeasible spec hK (schedulePrefix t (π x)) t ht
    have hbProj_eq_π : ∀ t ≤ T, ∀ ω (s : Fin T), s.1 < t →
        bProj t (demandPrefix t (ξ ω)) s = π (ξ ω) s := by
      intro t ht ω s hs
      have hsched_eq :
          schedulePrefix t (π (demandPrefix t (ξ ω))) = schedulePrefix t (π (ξ ω)) := by
        ext u i j
        simp only [schedulePrefix_def]
        split_ifs with hu
        · have hpref : DemandPrefixEq u (demandPrefix t (ξ ω)) (ξ ω) := fun v hv ↦ by
            have hvlt : v.1 < t := lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hv) hu
            simp [demandPrefix_def, hvlt]
          rw [hπ.1 u _ _ hpref]
        · rfl
      have hfeas_dep : IsPrefixStepFeasible spec (π (ξ ω)) t :=
        isPrefixStepFeasible_of_isDeployFeasible hω (hπ.2 (ξ ω) ⟨ω, rfl⟩) t
      have hfeas_pref : IsPrefixStepFeasible spec (schedulePrefix t (π (ξ ω))) t :=
        isPrefixStepFeasible_of_lt (fun u hu ↦ by simp [schedulePrefix_def, hu]) hfeas_dep
      have hproj_eq := projPrefix_eq_of_isPrefixStepFeasible spec hK t ht hfeas_pref s hs
      have h0 : schedulePrefix t (π (ξ ω)) s = π (ξ ω) s := by simp [schedulePrefix_def, hs]
      dsimp [bProj]
      rw [hsched_eq, hproj_eq, h0]
    have hmain : ∀ (n t : ℕ), t + n = T →
        ∫ ω, dpRecMeasure P spec a ξ t (bProj t (demandPrefix t (ξ ω))) (demandPrefix t (ξ ω)) ∂P ≤
          ∫ ω, ∑ s : Fin T, (if t ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0)
            ∂P := by
      intro n
      induction n with
      | zero =>
        intro t ht
        have ht_eq : t = T := by omega
        subst ht_eq
        have hnot : ∀ s : Fin t, ¬ t ≤ s.1 := fun s ↦ Nat.not_le.mpr s.isLt
        simp [dpRecMeasure_terminal, hnot]
      | succ n ih =>
        intro t ht
        have ht_lt : t < T := by omega
        let tFin : Fin T := ⟨t, ht_lt⟩
        have ih_next := ih (t + 1) (by omega)
        let G : DemandMatrix L T × (Fin L → ℝ) → ℝ := fun p ↦
          dpStepInf P spec a ξ t ht_lt (bProj t p.1) p.1 p.2
        have hGm : Measurable G :=
          measurable_dpStepInf_comp P spec hK a ξ t ht_lt (bProj t) (hbProjMeas t)
            (hbProjFeas t (by omega))
        have hGint : Integrable G (P.map fun ω ↦ (demandPrefix t (ξ ω), ξ ω tFin)) :=
          integrable_dpStepInf_compProd P spec hK a ξ hξm hξInt t ht_lt (bProj t)
            (hbProjMeas t) (hbProjFeas t (by omega))
        have hdisint : ∫ ω, dpRecMeasure P spec a ξ t (bProj t (demandPrefix t (ξ ω)))
              (demandPrefix t (ξ ω)) ∂P =
            ∫ ω, G (demandPrefix t (ξ ω), ξ ω tFin) ∂P := by
          calc ∫ ω, dpRecMeasure P spec a ξ t (bProj t (demandPrefix t (ξ ω)))
                (demandPrefix t (ξ ω)) ∂P
              = ∫ ω, (∫ y, G (demandPrefix t (ξ ω), y)
                  ∂dpKernel P ξ tFin (demandPrefix t (ξ ω))) ∂P := by
                refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
                dsimp only
                have hpref_d : demandPrefix t (demandPrefix t (ξ ω)) = demandPrefix t (ξ ω) := by
                  ext s i; simp only [demandPrefix_def]; split_ifs <;> rfl
                rw [dpRecMeasure_step_eq P spec a ξ ht_lt, hpref_d]
                refine integral_congr_ae (Filter.Eventually.of_forall fun ξNow ↦ ?_)
                dsimp only [G]
                rw [dpStepInf_def]
                simp only [dpStepTerm_def]
            _ = ∫ ω, G (demandPrefix t (ξ ω), ξ ω tFin) ∂P :=
                integral_dpKernel_eq_integral P ξ hξm tFin hGm hGint
        have hpoint : ∀ ω : Ω, G (demandPrefix t (ξ ω), ξ ω tFin) ≤
            dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin +
              dpRecMeasure P spec a ξ (t + 1) (bProj (t + 1) (demandPrefix (t + 1) (ξ ω)))
                (demandPrefix (t + 1) (ξ ω)) := by
          intro ω
          let bH := bProj t (demandPrefix t (ξ ω))
          let ξH := demandPrefix t (ξ ω)
          have hfeas_eq : dpStepFeasibleSet spec bH t = dpStepFeasibleSet spec (π (ξ ω)) t := by
            ext bToday
            simp only [mem_dpStepFeasibleSet_iff]
            refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
            have hst : ∀ j, ∀ k ∈ Finset.Ico 1 (maxMinStay spec),
                secondmentState spec bH t i j k = secondmentState spec (π (ξ ω)) t i j k :=
              fun j k _ ↦ secondmentState_eq_of_lt spec t
                (fun s hs ↦ hbProj_eq_π t (by omega) ω s hs) i j k
            rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ hst j k hk]
          have hmem : π (ξ ω) tFin ∈ dpStepFeasibleSet spec bH t := by
            rw [hfeas_eq]
            have hdep := hπ.2 (ξ ω) ⟨ω, rfl⟩
            exact ⟨hdep.1 tFin, hdep.2.1 tFin,
              fun i ↦ (activeOut_le_iff_state_cap spec hω (π (ξ ω)) tFin i).mp
                (hdep.2.2 tFin i)⟩
          have hb_next_eq : ∀ s : Fin T, s.1 < t + 1 →
              scheduleUpdate tFin (π (ξ ω) tFin) bH s =
                bProj (t + 1) (demandPrefix (t + 1) (ξ ω)) s := by
            intro s hs
            rw [hbProj_eq_π (t + 1) (by omega) ω s hs]
            by_cases hst : s = tFin
            · subst hst; simp [scheduleUpdate_def]
            · have hne : s.1 ≠ t := fun h ↦ hst (Fin.ext h)
              have hslt : s.1 < t := by omega
              simp only [scheduleUpdate_def, hst, ite_false]
              exact hbProj_eq_π t (by omega) ω s hslt
          have hdc : dailyDeployCost spec a (scheduleUpdate tFin (π (ξ ω) tFin) bH)
              (demandUpdate tFin (ξ ω tFin) ξH) tFin =
              dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin := by
            refine dailyDeployCost_eq_of_prefix a (fun s hs ↦ ?_) (by simp [demandUpdate_def])
            have hslt : s.1 < t + 1 := Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hs)
            rw [hb_next_eq s hslt, hbProj_eq_π (t + 1) (by omega) ω s hslt]
          have hdp : dpRecMeasure P spec a ξ (t + 1) (scheduleUpdate tFin (π (ξ ω) tFin) bH)
              (demandUpdate tFin (ξ ω tFin) ξH) =
              dpRecMeasure P spec a ξ (t + 1) (bProj (t + 1) (demandPrefix (t + 1) (ξ ω)))
                (demandPrefix (t + 1) (ξ ω)) := by
            refine dpRecMeasure_eq_of_prefix P spec a ξ (T - (t + 1)) (t + 1) (by omega)
              hb_next_eq (fun s hs ↦ ?_)
            dsimp [ξH]
            rw [demandUpdate_demandPrefix ht_lt (ξ ω)]
          obtain ⟨C_next, hCnext0, hLip_next, _⟩ :=
            dpRecMeasure_lip_and_meas P spec hK a ξ (T - (t + 1)) (t + 1) (by omega)
          have hcont := dpStepTerm_continuousOn_of_lip P spec hK a ξ t ht_lt hCnext0 hLip_next
            (hbProjFeas t (by omega) ξH) ξH (ξ ω tFin)
          have hcap := remCap_nonneg_of_prefix hK (by omega) (hbProjFeas t (by omega) ξH)
          have hbdd : BddBelow ((fun bToday ↦
              dpStepTerm P spec a ξ t ht_lt bH bToday ξH (ξ ω tFin)) ''
              dpStepFeasibleSet spec bH t) := by
            rw [← scaleStep_image_eq_dpStepFeasibleSet spec bH t hcap, Set.image_image]
            exact ((isCompact_unitSimplexStep L).image_of_continuousOn hcont).bddBelow
          dsimp only [G]
          rw [dpStepInf_def]
          calc sInf ((fun bToday ↦ dpStepTerm P spec a ξ t ht_lt bH bToday ξH (ξ ω tFin)) ''
                dpStepFeasibleSet spec bH t)
              ≤ dpStepTerm P spec a ξ t ht_lt bH (π (ξ ω) tFin) ξH (ξ ω tFin) :=
                csInf_le hbdd (Set.mem_image_of_mem _ hmem)
            _ = dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin +
                  dpRecMeasure P spec a ξ (t + 1) (bProj (t + 1) (demandPrefix (t + 1) (ξ ω)))
                    (demandPrefix (t + 1) (ξ ω)) := by
                rw [dpStepTerm_def, hdc, hdp]
        have hint_lhs : Integrable (fun ω ↦ G (demandPrefix t (ξ ω), ξ ω tFin)) P :=
          hGint.comp_measurable (((measurable_demandPrefix t).comp hξm).prodMk
            ((measurable_pi_apply tFin).comp hξm))
        have hint_day : Integrable (fun ω ↦ dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin) P :=
          integrable_dailyDeployCost_of_policy P spec hω a ξ hξm hξInt π hπ hπm tFin
        have hint_dp : Integrable (fun ω ↦
            dpRecMeasure P spec a ξ (t + 1) (bProj (t + 1) (demandPrefix (t + 1) (ξ ω)))
              (demandPrefix (t + 1) (ξ ω))) P :=
          integrable_dpRecMeasure_comp P spec hK a ξ hξm hξInt (t + 1) (by omega)
            (bProj (t + 1)) (hbProjMeas (t + 1)) (hbProjFeas (t + 1) (by omega))
        have hstep_int : ∫ ω, G (demandPrefix t (ξ ω), ξ ω tFin) ∂P ≤
            ∫ ω, dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin ∂P +
              ∫ ω, dpRecMeasure P spec a ξ (t + 1) (bProj (t + 1) (demandPrefix (t + 1) (ξ ω)))
                (demandPrefix (t + 1) (ξ ω)) ∂P := by
          rw [← integral_add hint_day hint_dp]
          exact integral_mono hint_lhs (hint_day.add hint_dp) hpoint
        have hint_tail : Integrable (fun ω ↦ ∑ s : Fin T,
            (if t + 1 ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0)) P := by
          refine integrable_finsetSum Finset.univ fun s _ ↦ ?_
          split_ifs
          · exact integrable_dailyDeployCost_of_policy P spec hω a ξ hξm hξInt π hπ hπm s
          · exact integrable_zero _ _ _
        have hsum_eq : (fun ω ↦ dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin +
              ∑ s : Fin T,
                (if t + 1 ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0)) =
            (fun ω ↦ ∑ s : Fin T,
              (if t ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0)) := by
          ext ω
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tFin)]
          have ht_tail : (if t + 1 ≤ tFin.1 then
              dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin else 0) = 0 := by
            simp [tFin]
          rw [ht_tail, zero_add]
          symm
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tFin)]
          have ht_hd : (if t ≤ tFin.1 then
              dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin else 0) =
              dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin := by simp [tFin]
          rw [ht_hd]
          congr 1
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hne : s ≠ tFin := (Finset.mem_erase.mp hs).1
          have hne1 : s.1 ≠ t := fun h ↦ hne (Fin.ext h)
          have hiff : t ≤ s.1 ↔ t + 1 ≤ s.1 := by omega
          simp only [hiff]
        rw [hdisint]
        calc ∫ ω, G (demandPrefix t (ξ ω), ξ ω tFin) ∂P
            ≤ ∫ ω, dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin ∂P +
                ∫ ω, dpRecMeasure P spec a ξ (t + 1)
                  (bProj (t + 1) (demandPrefix (t + 1) (ξ ω))) (demandPrefix (t + 1) (ξ ω)) ∂P :=
              hstep_int
          _ ≤ ∫ ω, dailyDeployCost spec a (π (ξ ω)) (ξ ω) tFin ∂P +
                ∫ ω, ∑ s : Fin T,
                  (if t + 1 ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0) ∂P :=
              add_le_add le_rfl ih_next
          _ = ∫ ω, ∑ s : Fin T,
                (if t ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0) ∂P := by
              rw [← integral_add hint_day hint_tail, hsum_eq]
    have h0 := hmain T 0 (zero_add T)
    have h0lhs : (fun ω ↦ dpRecMeasure P spec a ξ 0 (bProj 0 (demandPrefix 0 (ξ ω)))
          (demandPrefix 0 (ξ ω))) = fun _ ↦ dpRecMeasure P spec a ξ 0 0 0 := by
      ext ω; simp [bProj, projPrefix_zero]
    have h0rhs : (fun ω ↦ ∑ s : Fin T,
          (if 0 ≤ s.1 then dailyDeployCost spec a (π (ξ ω)) (ξ ω) s else 0)) =
        fun ω ↦ deployCost spec a (π (ξ ω)) (ξ ω) := by
      ext ω; simp [deployCost_def]
    rw [h0lhs, h0rhs, integral_const] at h0
    simpa using h0

theorem plannedCost_add_dpRecMeasure_zero_le_stochasticObjMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (spec : NetworkSpec L T)
    (hω : ∀ i j, 1 ≤ spec.minStay i j) (a : TransferSchedule L T) (ξ : Ω → DemandMatrix L T)
    (hξm : Measurable ξ) (hξInt : ∀ (t : Fin T) (i : Fin L), Integrable (fun ω ↦ ξ ω t i) P)
    (π : DemandMatrix L T → TransferSchedule L T)
    (hπ : IsPolicyFeasible spec (Set.range ξ) π) (hπm : Measurable π) :
    plannedCost spec a + dpRecMeasure P spec a ξ 0 0 0 ≤
      stochasticObjMeasure P spec ξ a π := by
  rw [stochasticObjMeasure_def]
  exact add_le_add le_rfl
    (dpRecMeasure_zero_le_integral_deployCost P spec hω a ξ hξm hξInt π hπ hπm)

end StochasticMeasureBounds

end Papers.arxiv_2509_07387

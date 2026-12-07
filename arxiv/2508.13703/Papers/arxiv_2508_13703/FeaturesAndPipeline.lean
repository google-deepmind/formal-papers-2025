module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Antonov, Prěmysl Šůcha, Mikoláš
   Janota, Jan Hůla, "Minimizing the Weighted Number of Tardy Jobs: Data-Driven Heuristic for
   Single-Machine Scheduling", arXiv:2508.13703 (v2), https://arxiv.org/abs/2508.13703, DOI:
   https://doi.org/10.1016/j.cor.2025.107281. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_13703.Algorithm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

import Mathlib.Data.List.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Incremental EDF Check, Robust Features, Marginal Probabilities, and Optimality Pipeline

Formalizes the incremental pre-sorted EDF check, unconditional `2n`-step count, and
early-job-preservation property (Section 4.3), sixteen-dimensional robust feature engineering
(Section 5.1, Equations (4)–(7)), marginal early probability decomposition and measure-theoretic
dominance specialization (Section 5.2.1, Equation (8)), percentage optimality gap (Section 6,
Equation (9)), and a joint optimal-schedule witness on `Fin 3`, all under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_13703

open Scheduling

/-! ### Section 4.3: Incremental Pre-Sorted EDF Check & Early-Preservation -/

section FastEdfFold

variable {ι R : Type*} [Add R] [LE R] [DecidableRel (α := R) (· ≤ ·)]

/-- Fold step for the incremental EDF check: advances `some t` to `some (t + p j)` when
`t + p j ≤ dTilde j`, and returns `none` otherwise. -/
@[expose] def fastEdfCheckAux (p dTilde : ι → R) : Option R → ι → Option R
  | none, _ => none
  | some t, j => if t + p j ≤ dTilde j then some (t + p j) else none

theorem fastEdfCheckAux_def (p dTilde : ι → R) :
    fastEdfCheckAux p dTilde = fun acc j ↦ match acc with
      | none => none | some t => if t + p j ≤ dTilde j then some (t + p j) else none := by
  funext acc j; cases acc <;> rfl

/-- Computable fold verifying that every job `j` along a pre-sorted list `s`, processed
consecutively starting at time `t`, satisfies `t_cur + p j ≤ dTilde j`. -/
@[expose] def fastEdfCheckFrom (p dTilde : ι → R) (t : R) (s : List ι) : Bool :=
  (s.foldl (fastEdfCheckAux p dTilde) (some t)).isSome

theorem fastEdfCheckFrom_def (p dTilde : ι → R) (t : R) (s : List ι) :
    fastEdfCheckFrom p dTilde t s = (s.foldl (fastEdfCheckAux p dTilde) (some t)).isSome := rfl

private lemma foldl_fastEdfCheckAux_none (p dTilde : ι → R) (s : List ι) :
    s.foldl (fastEdfCheckAux p dTilde) none = none := by
  induction s with | nil => rfl | cons _ _ ih => exact ih

@[simp] theorem fastEdfCheckFrom_nil (p dTilde : ι → R) (t : R) :
    fastEdfCheckFrom p dTilde t [] = true := rfl

@[simp] theorem fastEdfCheckFrom_cons (p dTilde : ι → R) (t : R) (j : ι) (js : List ι) :
    fastEdfCheckFrom p dTilde t (j :: js) =
      (decide (t + p j ≤ dTilde j) && fastEdfCheckFrom p dTilde (t + p j) js) := by
  dsimp only [fastEdfCheckFrom, List.foldl_cons, fastEdfCheckAux]
  split_ifs with h
  · simp [h]
  · simp [h, foldl_fastEdfCheckAux_none]

end FastEdfFold

section FastEdfAndEarlyPreservation

variable {ι : Type*} [DecidableEq ι]

/-- On duplicate-free lists, `fastEdfCheckFrom p dTilde t s = true` if and only if `s` is
deadline-feasible from `t` under `p` and `dTilde`. -/
theorem fastEdfCheckFrom_eq_true_iff (p dTilde : ι → ℝ) (t : ℝ) {s : List ι} (hnodup : s.Nodup) :
    fastEdfCheckFrom p dTilde t s = true ↔ IsDeadlineFeasibleFrom p dTilde t s := by
  induction s generalizing t with
  | nil => simp
  | cons j js ih =>
    obtain ⟨hjnot, hjs⟩ := List.nodup_cons.mp hnodup
    rw [fastEdfCheckFrom_cons, Bool.and_eq_true, decide_eq_true_eq,
      isDeadlineFeasibleFrom_cons_of_not_mem p dTilde t hjnot, ih (t + p j) hjs]

/-- Filtering the pre-sorted list `eddSort inst.dTilde jobs` to `rest` and running
`fastEdfCheckFrom` from `makespan inst.p committed` agrees with `edfCheck inst committed rest`
whenever `committed` is deadline-feasible from `0`. -/
theorem fastEdfCheckFrom_filter_iff_edfCheck (inst : Instance ι)
    {jobs committed rest : List ι} (hnodup : jobs.Nodup)
    (hcomm_nodup : (committed ++ rest).Nodup) (hsub : rest ⊆ jobs)
    (hcomm : IsDeadlineFeasibleFrom inst.p inst.dTilde 0 committed) :
    fastEdfCheckFrom inst.p inst.dTilde (makespan inst.p committed)
      ((eddSort inst.dTilde jobs).filter (fun x ↦ decide (x ∈ rest))) = true ↔
      edfCheck inst committed rest = true := by
  set filtered := (eddSort inst.dTilde jobs).filter (fun x ↦ decide (x ∈ rest))
  have hfilt_nodup : filtered.Nodup := List.Sublist.nodup List.filter_sublist
    ((eddSort_perm inst.dTilde jobs).nodup_iff.mpr hnodup)
  have hrest_nodup : rest.Nodup := (List.nodup_append.mp hcomm_nodup).2.1
  have hperm_edd : filtered.Perm (eddSort inst.dTilde rest) :=
    ((List.perm_ext_iff_of_nodup hfilt_nodup hrest_nodup).mpr fun x ↦ by
      simp only [filtered, List.mem_filter, mem_eddSort, decide_eq_true_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩).trans (eddSort_perm inst.dTilde rest).symm
  have hEDD_filt : IsEDD inst.dTilde filtered :=
    IsEDD.sublist List.filter_sublist (isEDD_eddSort inst.dTilde jobs)
  have hfeas_equiv :
      IsDeadlineFeasibleFrom inst.p inst.dTilde (makespan inst.p committed) filtered ↔
        IsDeadlineFeasibleFrom inst.p inst.dTilde (makespan inst.p committed)
          (eddSort inst.dTilde rest) :=
    ⟨isDeadlineFeasibleFrom_of_isEDD_of_perm (fun i ↦ le_of_lt (inst.p_pos i)) hperm_edd
        hfilt_nodup hEDD_filt (isEDD_eddSort inst.dTilde rest),
     isDeadlineFeasibleFrom_of_isEDD_of_perm (fun i ↦ le_of_lt (inst.p_pos i)) hperm_edd.symm
        ((eddSort_perm inst.dTilde rest).nodup_iff.mpr hrest_nodup)
        (isEDD_eddSort inst.dTilde rest) hEDD_filt⟩
  rw [fastEdfCheckFrom_eq_true_iff inst.p inst.dTilde (makespan inst.p committed) hfilt_nodup,
    edfCheck_eq_true_iff, isDeadlineFeasibleFrom_append_iff
      (((List.Perm.append_left committed (eddSort_perm inst.dTilde rest)).nodup_iff).mpr
        hcomm_nodup),
    zero_add, hfeas_equiv]
  exact ⟨fun h ↦ ⟨hcomm, h⟩, fun h ↦ h.2⟩

/-- Total loop iteration count executed by `schedAlgo inst jobs cRef`, returning `0` when the
initial EDF feasibility check fails and `(schedLoop inst st₀).steps` otherwise. -/
noncomputable def schedAlgoSteps (inst : Instance ι) (jobs : List ι) (cRef : ι → Bool) : ℕ :=
  if edfCheck inst [] jobs then
    (schedLoop inst (SchedState.mk [] (eddSort (effectiveDeadline inst cRef) jobs) cRef 0)).steps
  else 0
theorem schedAlgoSteps_def (inst : Instance ι) (jobs : List ι) (cRef : ι → Bool) :
    schedAlgoSteps inst jobs cRef = if edfCheck inst [] jobs then
      (schedLoop inst (SchedState.mk [] (eddSort (effectiveDeadline inst cRef) jobs) cRef 0)).steps
      else 0 := by rfl

/-- Unconditional `2n`-step termination bound covering both feasible and infeasible branches of
`schedAlgo`. -/
theorem schedAlgoSteps_le_two_mul (inst : Instance ι) (jobs : List ι) (cRef : ι → Bool) :
    schedAlgoSteps inst jobs cRef ≤ 2 * jobs.length := by
  dsimp only [schedAlgoSteps]
  split_ifs
  · exact schedAlgo_steps_le_two_mul inst jobs cRef
  · exact Nat.zero_le _

private lemma isDeadlineFeasibleFrom_mono_deadline {p D₁ D₂ : ι → ℝ} (hD : ∀ x, D₁ x ≤ D₂ x)
    {t : ℝ} {s : List ι} (hfeas : IsDeadlineFeasibleFrom p D₁ t s) :
    IsDeadlineFeasibleFrom p D₂ t s := fun x hx ↦ (hfeas x hx).trans (hD x)

private def EarlyPreservingInv (inst : Instance ι) (jobs : List ι) (cRef : ι → Bool)
    (st : SchedState ι) : Prop :=
  (st.committed ++ st.unscheduled).Perm jobs ∧
    IsDeadlineFeasibleFrom inst.p (effectiveDeadline inst cRef) 0 (st.committed ++ st.unscheduled)

private lemma earlyPreservingInv_schedStep (inst : Instance ι) {jobs : List ι} (hnodup : jobs.Nodup)
    (cRef : ι → Bool) {st : SchedState ι} (hinv : EarlyPreservingInv inst jobs cRef st) :
    EarlyPreservingInv inst jobs cRef (schedStep inst st) := by
  rcases hinv with ⟨hperm, hfeasD⟩
  cases hun : st.unscheduled with
  | nil => dsimp only [schedStep]; rw [hun]; exact ⟨hperm, hfeasD⟩
  | cons j rest =>
    dsimp only [schedStep]; rw [hun] at hperm hfeasD ⊢
    have hnext : EarlyPreservingInv inst jobs cRef
        ⟨st.committed ++ [j], rest, st.isEarly, st.steps + 1⟩ :=
      ⟨by simpa [List.append_assoc] using hperm, by simpa [List.append_assoc] using hfeasD⟩
    by_cases hjE : st.isEarly j = true
    · have hcheck : edfCheck inst (st.committed ++ [j]) rest = true := by
        rw [edfCheck_eq_true_iff]
        have hnodup_cr : ((st.committed ++ [j]) ++ rest).Nodup :=
          (by simpa [List.append_assoc] using hperm :
            ((st.committed ++ [j]) ++ rest).Perm jobs).nodup_iff.mpr hnodup
        have hfeasD_cr := (isDeadlineFeasibleFrom_append_iff hnodup_cr).mp
          (by simpa [List.append_assoc] using hfeasD :
            IsDeadlineFeasibleFrom inst.p (effectiveDeadline inst cRef) 0
              ((st.committed ++ [j]) ++ rest))
        exact (isDeadlineFeasibleFrom_append_iff (((List.Perm.append_left _
          (eddSort_perm inst.dTilde rest)).nodup_iff).mpr hnodup_cr)).mpr
          ⟨isDeadlineFeasibleFrom_mono_deadline (effectiveDeadline_le_dTilde inst cRef)
            hfeasD_cr.1,
           isDeadlineFeasibleFrom_eddSort_of_perm (fun i ↦ le_of_lt (inst.p_pos i))
            (List.Perm.refl rest) (List.nodup_append.mp hnodup_cr).2.1
            (isDeadlineFeasibleFrom_mono_deadline (effectiveDeadline_le_dTilde inst cRef)
              hfeasD_cr.2)⟩
      simp only [hjE, hcheck, ↓reduceIte]; exact hnext
    · simp only [hjE, Bool.false_eq_true, ↓reduceIte]; exact hnext

private lemma earlyPreservingInv_schedLoop (inst : Instance ι) {jobs : List ι} (hnodup : jobs.Nodup)
    (cRef : ι → Bool) (st : SchedState ι) (hinv : EarlyPreservingInv inst jobs cRef st) :
    EarlyPreservingInv inst jobs cRef (schedLoop inst st) ∧
      (schedLoop inst st).unscheduled = [] := by
  induction hm : schedMeasure st using Nat.strong_induction_on generalizing st with
  | ind k ih =>
    unfold schedLoop; split_ifs with hempty
    · exact ⟨hinv, hempty⟩
    · exact ih _ (hm ▸ schedMeasure_schedStep_lt inst hempty) (schedStep inst st)
        (earlyPreservingInv_schedStep inst hnodup cRef hinv) rfl

/-- When `jobs.Nodup` and there exists a feasible schedule realizing `{j ∈ jobs | cRef j = true}`
as early, `schedAlgo inst jobs cRef` returns `some s` that is feasible, keeps all
`{j ∈ jobs | cRef j = true}` early, and achieves at least their total weight. -/
theorem schedAlgo_preserves_feasible_early (inst : Instance ι) {jobs : List ι} (hnodup : jobs.Nodup)
    (cRef : ι → Bool)
    (hex : ∃ s₀ : List ι, IsFeasibleSchedule inst jobs s₀ ∧
      jobs.toFinset.filter (fun j ↦ cRef j = true) ⊆ earlyJobs inst jobs s₀) :
    ∃ s : List ι, schedAlgo inst jobs cRef = some s ∧
      IsFeasibleSchedule inst jobs s ∧
      jobs.toFinset.filter (fun j ↦ cRef j = true) ⊆ earlyJobs inst jobs s ∧
      ∑ j ∈ jobs.toFinset.filter (fun j ↦ cRef j = true), inst.w j ≤
        earlyWeight inst jobs s := by
  obtain ⟨s₀, hfeas₀, hsub₀⟩ := hex
  have hsome := (schedAlgo_isSome_iff inst hnodup cRef).mpr ⟨s₀, hfeas₀⟩
  dsimp only [schedAlgo] at hsome ⊢
  split_ifs with hcheck
  · let D := effectiveDeadline inst cRef
    let st₀ : SchedState ι := ⟨[], eddSort D jobs, cRef, 0⟩
    have hFrom₀ : IsDeadlineFeasibleFrom inst.p D 0 s₀ := fun x hx ↦ by
      rw [zero_add]; have hxjobs := hfeas₀.1.subset hx; dsimp only [D, effectiveDeadline]
      split_ifs with hcx
      · exact (mem_earlyJobs_iff.mp
          (hsub₀ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hxjobs, hcx⟩))).2
      · exact hfeas₀.2 x hxjobs
    obtain ⟨⟨hperm_f, hfeas_f⟩, hempty_f⟩ := earlyPreservingInv_schedLoop inst hnodup cRef st₀
      ⟨by simpa [st₀] using eddSort_perm D jobs, by
        simpa [st₀] using isDeadlineFeasibleFrom_eddSort_of_perm
          (fun i ↦ le_of_lt (inst.p_pos i)) hfeas₀.1 hnodup hFrom₀⟩
    let s := (schedLoop inst st₀).committed
    have hs_perm : s.Perm jobs := by simpa [s, hempty_f] using hperm_f
    have hs_From : IsDeadlineFeasibleFrom inst.p D 0 s := by simpa [s, hempty_f] using hfeas_f
    have hcomp : ∀ x ∈ jobs, completionTime inst.p s x ≤ D x := fun x hx ↦ by
      simpa [zero_add] using hs_From x (hs_perm.symm.subset hx)
    have hs_sub : jobs.toFinset.filter (fun j ↦ cRef j = true) ⊆ earlyJobs inst jobs s := by
      intro x hx; rw [Finset.mem_filter, List.mem_toFinset] at hx
      have hDx : D x = inst.d x := by simp [D, effectiveDeadline, hx.2]
      exact mem_earlyJobs_iff.mpr ⟨hx.1, hDx ▸ hcomp x hx.1⟩
    exact ⟨s, rfl, ⟨hs_perm,
      fun x hx ↦ (hcomp x hx).trans (effectiveDeadline_le_dTilde inst cRef x)⟩,
      hs_sub, sum_le_earlyWeight_of_subset inst hs_sub⟩
  · simp [hcheck] at hsome

end FastEdfAndEarlyPreservation

/-! ### Section 5.1: Robust Feature Engineering (Equations (4)–(7)) -/

section RobustFeatures

variable {ι : Type*}

/-- Eight base parameters of job `j`:
`w_j, p_j, d_j, \tilde{d}_j, w_j / p_j, d_j / \tilde{d}_j, w_j - p_j, \tilde{d}_j - d_j`. -/
noncomputable def jobBaseFeature (inst : Instance ι) (k : Fin 8) (j : ι) : ℝ :=
  match k with
  | ⟨0, _⟩ => inst.w j | ⟨1, _⟩ => inst.p j | ⟨2, _⟩ => inst.d j
  | ⟨3, _⟩ => inst.dTilde j | ⟨4, _⟩ => inst.w j / inst.p j
  | ⟨5, _⟩ => inst.d j / inst.dTilde j | ⟨6, _⟩ => inst.w j - inst.p j
  | ⟨7, _⟩ => inst.dTilde j - inst.d j

theorem jobBaseFeature_def (inst : Instance ι) (k : Fin 8) (j : ι) :
    jobBaseFeature inst k j = match k with
      | ⟨0, _⟩ => inst.w j | ⟨1, _⟩ => inst.p j | ⟨2, _⟩ => inst.d j
      | ⟨3, _⟩ => inst.dTilde j | ⟨4, _⟩ => inst.w j / inst.p j
      | ⟨5, _⟩ => inst.d j / inst.dTilde j | ⟨6, _⟩ => inst.w j - inst.p j
      | ⟨7, _⟩ => inst.dTilde j - inst.d j := by rfl

@[simp] theorem jobBaseFeature_zero (inst : Instance ι) (j : ι) :
    jobBaseFeature inst 0 j = inst.w j := by rfl
@[simp] theorem jobBaseFeature_one (inst : Instance ι) (j : ι) :
    jobBaseFeature inst 1 j = inst.p j := by rfl
@[simp] theorem jobBaseFeature_two (inst : Instance ι) (j : ι) :
    jobBaseFeature inst 2 j = inst.d j := by rfl
@[simp] theorem jobBaseFeature_three (inst : Instance ι) (j : ι) :
    jobBaseFeature inst 3 j = inst.dTilde j := by rfl
@[simp] theorem jobBaseFeature_four (inst : Instance ι) (j : ι) :
    jobBaseFeature inst 4 j = inst.w j / inst.p j := by rfl
@[simp] theorem jobBaseFeature_five (inst : Instance ι) (j : ι) :
    jobBaseFeature inst 5 j = inst.d j / inst.dTilde j := by rfl
@[simp] theorem jobBaseFeature_six (inst : Instance ι) (j : ι) :
    jobBaseFeature inst 6 j = inst.w j - inst.p j := by rfl
@[simp] theorem jobBaseFeature_seven (inst : Instance ι) (j : ι) :
    jobBaseFeature inst 7 j = inst.dTilde j - inst.d j := by rfl

/-- The strictly positive base job parameters (`k ∈ {1, 2, 3, 5}`) are strictly positive. -/
theorem jobBaseFeature_pos (inst : Instance ι) {k : Fin 8}
    (hk : k ∈ ({1, 2, 3, 5} : Finset (Fin 8))) (j : ι) :
    0 < jobBaseFeature inst k j := by
  have hp : 0 < inst.p j := inst.p_pos j
  have hd : 0 < inst.d j := lt_of_lt_of_le hp (inst.p_le_d j)
  have hdT : 0 < inst.dTilde j := lt_of_lt_of_le hd (inst.d_le_dTilde j)
  fin_cases k <;>
    first | (simp at hk; done) | exact hp | exact hd | exact hdT | exact div_pos hd hdT

/-- Sample mean `avg(x) = (1 / n) ∑_{i ∈ jobs} x_i` over `jobs`. -/
noncomputable def sampleMean (x : ι → ℝ) (jobs : List ι) : ℝ :=
  (jobs.map x).sum / (jobs.length : ℝ)
theorem sampleMean_def (x : ι → ℝ) (jobs : List ι) :
    sampleMean x jobs = (jobs.map x).sum / (jobs.length : ℝ) := by rfl
@[simp] theorem sampleMean_apply (x : ι → ℝ) (jobs : List ι) :
    sampleMean x jobs = (jobs.map x).sum / (jobs.length : ℝ) := by rfl

/-- Sample standard deviation `std(x) = √((1 / n) ∑_{i ∈ jobs} (x_i - avg(x))²)` over `jobs`. -/
noncomputable def sampleStd (x : ι → ℝ) (jobs : List ι) : ℝ :=
  Real.sqrt ((jobs.map (fun i ↦ (x i - sampleMean x jobs) ^ 2)).sum / (jobs.length : ℝ))
theorem sampleStd_def (x : ι → ℝ) (jobs : List ι) : sampleStd x jobs = Real.sqrt
    ((jobs.map (fun i ↦ (x i - sampleMean x jobs) ^ 2)).sum / (jobs.length : ℝ)) := by rfl
@[simp] theorem sampleStd_apply (x : ι → ℝ) (jobs : List ι) : sampleStd x jobs = Real.sqrt
    ((jobs.map (fun i ↦ (x i - sampleMean x jobs) ^ 2)).sum / (jobs.length : ℝ)) := by rfl
theorem sampleStd_nonneg (x : ι → ℝ) (jobs : List ι) : 0 ≤ sampleStd x jobs := Real.sqrt_nonneg _

/-- Z-score standardized feature `x_j^{dev} = (x_j - avg(x)) / std(x)` (Equation (4)). -/
noncomputable def zScoreFeature (x : ι → ℝ) (jobs : List ι) (j : ι) : ℝ :=
  (x j - sampleMean x jobs) / sampleStd x jobs
theorem zScoreFeature_def (x : ι → ℝ) (jobs : List ι) (j : ι) :
    zScoreFeature x jobs j = (x j - sampleMean x jobs) / sampleStd x jobs := by rfl
@[simp] theorem zScoreFeature_apply (x : ι → ℝ) (jobs : List ι) (j : ι) :
    zScoreFeature x jobs j = (x j - sampleMean x jobs) / sampleStd x jobs := by rfl

/-- Log-scale relative difference feature
`x_j^{rel} = (ln(x_j) - avg(ln x)) / std(ln x)` (Equation (5)). -/
noncomputable def logRelFeature (x : ι → ℝ) (jobs : List ι) (j : ι) : ℝ :=
  (Real.log (x j) - sampleMean (fun i ↦ Real.log (x i)) jobs) /
    sampleStd (fun i ↦ Real.log (x i)) jobs
theorem logRelFeature_def (x : ι → ℝ) (jobs : List ι) (j : ι) : logRelFeature x jobs j =
    (Real.log (x j) - sampleMean (fun i ↦ Real.log (x i)) jobs) /
      sampleStd (fun i ↦ Real.log (x i)) jobs := by rfl
@[simp] theorem logRelFeature_apply (x : ι → ℝ) (jobs : List ι) (j : ι) : logRelFeature x jobs j =
    (Real.log (x j) - sampleMean (fun i ↦ Real.log (x i)) jobs) /
      sampleStd (fun i ↦ Real.log (x i)) jobs := by rfl

/-- Sixteen-dimensional robust feature vector for job `j` (`0..7` z-scores, `8..15` log-scale
relative features). -/
noncomputable def robustJobFeatures (inst : Instance ι) (jobs : List ι) (j : ι) (k : Fin 16) : ℝ :=
  if hk : k.val < 8 then zScoreFeature (jobBaseFeature inst ⟨k.val, hk⟩) jobs j
  else logRelFeature (jobBaseFeature inst ⟨k.val - 8, by omega⟩) jobs j
theorem robustJobFeatures_def (inst : Instance ι) (jobs : List ι) (j : ι) (k : Fin 16) :
    robustJobFeatures inst jobs j k = if hk : k.val < 8 then
      zScoreFeature (jobBaseFeature inst ⟨k.val, hk⟩) jobs j
      else logRelFeature (jobBaseFeature inst ⟨k.val - 8, by omega⟩) jobs j := by rfl
@[simp] theorem robustJobFeatures_lt_eight (inst : Instance ι) (jobs : List ι) (j : ι)
    (k : Fin 8) :
    robustJobFeatures inst jobs j ⟨k.val, by omega⟩ =
      zScoreFeature (jobBaseFeature inst k) jobs j := by simp [robustJobFeatures]
@[simp] theorem robustJobFeatures_ge_eight (inst : Instance ι) (jobs : List ι) (j : ι)
    (k : Fin 8) :
    robustJobFeatures inst jobs j ⟨k.val + 8, by omega⟩ =
      logRelFeature (jobBaseFeature inst k) jobs j := by
  have hnot : ¬ (k.val + 8 < 8) := by omega
  simp [robustJobFeatures, hnot]

/-- Logarithmic ratio identity for `x_j^{rel}` (middle equality of Equation (6)). -/
theorem logRelFeature_eq_div_log_exp (x : ι → ℝ) (jobs : List ι) (j : ι)
    (hx : 0 < x j) (hstd : sampleStd (fun i ↦ Real.log (x i)) jobs ≠ 0) :
    logRelFeature x jobs j =
      Real.log (x j / Real.exp (sampleMean (fun i ↦ Real.log (x i)) jobs)) /
        Real.log (Real.exp (sampleStd (fun i ↦ Real.log (x i)) jobs)) := by
  rw [logRelFeature_apply, Real.log_div hx.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp,
    div_eq_div_iff hstd hstd]

/-- Scaled logarithmic ratio identity for `x_j^{rel}` (Equations (6)–(7)). -/
theorem logRelFeature_eq_inv_mul_log_div_exp (x : ι → ℝ) (jobs : List ι) (j : ι)
    (hx : 0 < x j) (hstd : sampleStd (fun i ↦ Real.log (x i)) jobs ≠ 0) :
    logRelFeature x jobs j =
      (sampleStd (fun i ↦ Real.log (x i)) jobs)⁻¹ *
        Real.log (x j / Real.exp (sampleMean (fun i ↦ Real.log (x i)) jobs)) := by
  rw [logRelFeature_eq_div_log_exp x jobs j hx hstd, Real.log_exp, div_eq_inv_mul]

/-- Permutation invariance of the sample mean `sampleMean`. -/
theorem sampleMean_perm (x : ι → ℝ) {jobs₁ jobs₂ : List ι} (hperm : jobs₁.Perm jobs₂) :
    sampleMean x jobs₁ = sampleMean x jobs₂ := by
  rw [sampleMean_apply, sampleMean_apply, (hperm.map x).sum_eq, hperm.length_eq]

/-- Permutation invariance of the sample standard deviation `sampleStd`. -/
theorem sampleStd_perm (x : ι → ℝ) {jobs₁ jobs₂ : List ι} (hperm : jobs₁.Perm jobs₂) :
    sampleStd x jobs₁ = sampleStd x jobs₂ := by
  rw [sampleStd_apply, sampleStd_apply, sampleMean_perm x hperm,
    (hperm.map (fun i ↦ (x i - sampleMean x jobs₂) ^ 2)).sum_eq, hperm.length_eq]

private lemma zScoreFeature_perm (x : ι → ℝ) {jobs₁ jobs₂ : List ι} (hperm : jobs₁.Perm jobs₂)
    (j : ι) : zScoreFeature x jobs₁ j = zScoreFeature x jobs₂ j := by
  rw [zScoreFeature_apply, zScoreFeature_apply, sampleMean_perm x hperm, sampleStd_perm x hperm]

private lemma logRelFeature_perm (x : ι → ℝ) {jobs₁ jobs₂ : List ι} (hperm : jobs₁.Perm jobs₂)
    (j : ι) : logRelFeature x jobs₁ j = logRelFeature x jobs₂ j := by
  rw [logRelFeature_apply, logRelFeature_apply,
    sampleMean_perm (fun i ↦ Real.log (x i)) hperm,
    sampleStd_perm (fun i ↦ Real.log (x i)) hperm]

/-- Permutation invariance of the sixteen-dimensional robust feature vector
`robustJobFeatures`. -/
theorem robustJobFeatures_perm (inst : Instance ι) {jobs₁ jobs₂ : List ι}
    (hperm : jobs₁.Perm jobs₂) (j : ι) (k : Fin 16) :
    robustJobFeatures inst jobs₁ j k = robustJobFeatures inst jobs₂ j k := by
  rw [robustJobFeatures_def, robustJobFeatures_def]
  split_ifs
  · exact zScoreFeature_perm _ hperm j
  · exact logRelFeature_perm _ hperm j

end RobustFeatures

/-! ### Sections 5.2.1 & 6: Marginal Probability, Measure Specialization, and Optimality Gap -/

section MarginalProbAndOptimalityGap

/-- Marginal early probability `Pr(j_E, i) = Pr(j_E | i_E) Pr(i_E) + Pr(j_E | i_T) Pr(i_T)`
(Section 5.2.1, Equation (8)). -/
def marginalEarlyProb (pJGivenIE pIE pJGivenIT pIT : ℝ) : ℝ :=
  pJGivenIE * pIE + pJGivenIT * pIT
theorem marginalEarlyProb_def (pJGivenIE pIE pJGivenIT pIT : ℝ) :
    marginalEarlyProb pJGivenIE pIE pJGivenIT pIT = pJGivenIE * pIE + pJGivenIT * pIT := by rfl
@[simp, grind =] theorem marginalEarlyProb_apply (pJGivenIE pIE pJGivenIT pIT : ℝ) :
    marginalEarlyProb pJGivenIE pIE pJGivenIT pIT = pJGivenIE * pIE + pJGivenIT * pIT := by rfl

theorem marginalEarlyProb_nonneg {pJGivenIE pIE pJGivenIT pIT : ℝ}
    (h1 : 0 ≤ pJGivenIE) (h2 : 0 ≤ pIE) (h3 : 0 ≤ pJGivenIT) (h4 : 0 ≤ pIT) :
    0 ≤ marginalEarlyProb pJGivenIE pIE pJGivenIT pIT := by
  rw [marginalEarlyProb_apply]; positivity

theorem marginalEarlyProb_le_one {pJGivenIE pIE pJGivenIT pIT : ℝ}
    (hIE : 0 ≤ pIE) (hIT : 0 ≤ pIT) (hsum : pIE + pIT ≤ 1)
    (h1 : pJGivenIE ≤ 1) (h2 : pJGivenIT ≤ 1) :
    marginalEarlyProb pJGivenIE pIE pJGivenIT pIT ≤ 1 := by
  rw [marginalEarlyProb_apply]; nlinarith

/-- Under dominance (`Pr(j_E | i_E) = 1`), `marginalEarlyProb` simplifies to
`Pr(i_E) + Pr(j_E | i_T) Pr(i_T)`. -/
theorem marginalEarlyProb_of_dominance {pJGivenIE pIE pJGivenIT pIT : ℝ} (hdom : pJGivenIE = 1) :
    marginalEarlyProb pJGivenIE pIE pJGivenIT pIT = pIE + pJGivenIT * pIT := by
  rw [marginalEarlyProb_apply, hdom, one_mul]

section MeasureSpecialization

variable {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)

section

variable [MeasureTheory.IsFiniteMeasure μ]

private lemma measureReal_inter_div_mul_div (A B : Set Ω) :
    (μ.real (A ∩ B) / μ.real B) * (μ.real B / μ.real Set.univ) =
      μ.real (A ∩ B) / μ.real Set.univ := by
  by_cases hB : μ.real B = 0
  · have hAB : μ.real (A ∩ B) = 0 := le_antisymm
      (hB ▸ MeasureTheory.measureReal_mono Set.inter_subset_right) MeasureTheory.measureReal_nonneg
    simp [hB, hAB]
  · exact div_mul_div_cancel₀ hB

/-- On any finite measure space `(Ω, μ)`, `μ.real Ej / μ.real univ` equals `marginalEarlyProb`
applied to the conditional and prior ratios with respect to `Ei` and `Eiᶜ`. -/
theorem measureReal_eq_marginalEarlyProb {Ei Ej : Set Ω} (hEi : MeasurableSet Ei)
    (hEj : MeasurableSet Ej) :
    μ.real Ej / μ.real Set.univ = marginalEarlyProb
      (μ.real (Ej ∩ Ei) / μ.real Ei) (μ.real Ei / μ.real Set.univ)
      (μ.real (Ej ∩ Eiᶜ) / μ.real Eiᶜ) (μ.real Eiᶜ / μ.real Set.univ) := by
  rw [marginalEarlyProb_apply, measureReal_inter_div_mul_div μ Ej Ei,
    measureReal_inter_div_mul_div μ Ej Eiᶜ, ← add_div]
  have hunion : Ej ∩ Ei ∪ Ej ∩ Eiᶜ = Ej := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  have hdisj : Disjoint (Ej ∩ Ei) (Ej ∩ Eiᶜ) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  rw [← MeasureTheory.measureReal_union hdisj (hEj.inter hEi.compl), hunion]

/-- Dominance specialization (`Ei ⊆ Ej`) of `measureReal_eq_marginalEarlyProb`: the first
conditional ratio simplifies to `1`. -/
theorem measureReal_eq_marginalEarlyProb_of_subset {Ei Ej : Set Ω} (hEi : MeasurableSet Ei)
    (hEj : MeasurableSet Ej) (hsub : Ei ⊆ Ej) :
    μ.real Ej / μ.real Set.univ = marginalEarlyProb 1 (μ.real Ei / μ.real Set.univ)
      (μ.real (Ej ∩ Eiᶜ) / μ.real Eiᶜ) (μ.real Eiᶜ / μ.real Set.univ) := by
  have hEq := measureReal_eq_marginalEarlyProb μ hEi hEj
  rw [Set.inter_eq_right.mpr hsub] at hEq
  by_cases hEi0 : μ.real Ei = 0
  · simpa [hEi0] using hEq
  · simpa [div_self hEi0] using hEq

end

/-- Tardy-dominance conditional probability specialization: when `Ei ⊆ Ej`, the complement
events satisfy `Tj = Ejᶜ ⊆ Eiᶜ = Ti`, so `μ.real (Ti ∩ Tj) / μ.real Tj = 1`. -/
theorem measureReal_tardy_cond_eq_one_of_subset {Ei Ej Ti Tj : Set Ω}
    (hcompl_i : Eiᶜ = Ti) (hcompl_j : Ejᶜ = Tj) (hsub : Ei ⊆ Ej) (hTj_ne : μ.real Tj ≠ 0) :
    μ.real (Ti ∩ Tj) / μ.real Tj = 1 := by
  have hTsub : Tj ⊆ Ti := by
    rw [← hcompl_j, ← hcompl_i]
    exact Set.compl_subset_compl.mpr hsub
  rw [Set.inter_eq_right.mpr hTsub, div_self hTj_ne]

end MeasureSpecialization

/-- Percentage optimality gap `((f* - f(s)) / f*) * 100` (Section 6, Equation (9)). -/
noncomputable def optimalityGap (fStar fS : ℝ) : ℝ := ((fStar - fS) / fStar) * 100
theorem optimalityGap_def (fStar fS : ℝ) :
    optimalityGap fStar fS = ((fStar - fS) / fStar) * 100 := by rfl
@[simp, grind =] theorem optimalityGap_apply (fStar fS : ℝ) :
    optimalityGap fStar fS = ((fStar - fS) / fStar) * 100 := by rfl
theorem optimalityGap_self (fStar : ℝ) : optimalityGap fStar fStar = 0 := by
  simp [optimalityGap]

theorem optimalityGap_nonneg {fStar fS : ℝ} (hfStar : 0 ≤ fStar) (hle : fS ≤ fStar) :
    0 ≤ optimalityGap fStar fS := by
  rw [optimalityGap_apply]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hle) hfStar) (by norm_num)

/-- For any optimal schedule `sStar` and feasible schedule `s`, the percentage optimality gap
`optimalityGap (earlyWeight inst jobs sStar) (earlyWeight inst jobs s)` is nonnegative. -/
theorem optimalityGap_nonneg_of_isOptimalSchedule {ι : Type*} [DecidableEq ι] (inst : Instance ι)
    {jobs sStar s : List ι} (hopt : IsOptimalSchedule inst jobs sStar)
    (hfeas : IsFeasibleSchedule inst jobs s) :
    0 ≤ optimalityGap (earlyWeight inst jobs sStar) (earlyWeight inst jobs s) := by
  have hw_nonneg : 0 ≤ earlyWeight inst jobs sStar := by
    rw [earlyWeight_def]
    exact Finset.sum_nonneg fun i _ ↦ inst.w_nonneg i
  exact optimalityGap_nonneg hw_nonneg (((isOptimalSchedule_def inst jobs sStar).mp hopt).2 s hfeas)

/-- Any two optimal schedules `sStar` and `s` for the same instance and job list have zero
percentage optimality gap. -/
theorem optimalityGap_eq_zero_of_isOptimalSchedule {ι : Type*} [DecidableEq ι] (inst : Instance ι)
    {jobs sStar s : List ι} (hoptStar : IsOptimalSchedule inst jobs sStar)
    (hoptS : IsOptimalSchedule inst jobs s) :
    optimalityGap (earlyWeight inst jobs sStar) (earlyWeight inst jobs s) = 0 := by
  have h1 := ((isOptimalSchedule_def inst jobs sStar).mp hoptStar).2 s
    ((isOptimalSchedule_def inst jobs s).mp hoptS).1
  have h2 := ((isOptimalSchedule_def inst jobs s).mp hoptS).2 sStar
    ((isOptimalSchedule_def inst jobs sStar).mp hoptStar).1
  rw [le_antisymm h2 h1, optimalityGap_self]

end MarginalProbAndOptimalityGap

/-! ### Joint Intended-Domain Optimal-Schedule Witness on `Fin 3` -/

section Witness

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | _, hi⟩ <;>
    (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | omega)

private lemma completionTime_ge_add_of_precedes {ι : Type*} [DecidableEq ι]
    (inst : Instance ι) {s : List ι} (hnodup : s.Nodup) {a b : ι} (hprec : Precedes s a b) :
    inst.p a + inst.p b ≤ completionTime inst.p s b := by
  rcases hprec with ⟨l₁, l₂, l₃, rfl⟩
  have htriple : l₁ ++ [a] ++ l₂ ++ [b] ++ l₃ = (l₁ ++ a :: l₂) ++ [b] ++ l₃ := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [htriple, completionTime_append_singleton inst.p fun hm ↦ by
    have hnd : ((l₁ ++ a :: l₂) ++ [b] ++ l₃).Nodup := htriple ▸ hnodup
    rw [List.append_assoc] at hnd
    exact (List.nodup_append.mp hnd).2.2 b hm b List.mem_cons_self rfl]
  have hmk1 := makespan_nonneg (π := l₁) fun z _ ↦ le_of_lt (inst.p_pos z)
  have hmk2 := makespan_nonneg (π := l₂) fun z _ ↦ le_of_lt (inst.p_pos z)
  simp only [makespan_append, makespan_cons]; linarith

/-- Joint intended-domain optimal-schedule witness on `Fin 3`: constructs the 3-job instance
`(p, d, dTilde, w) = ((2, 3, 4), (4, 3, 9), (6, 7, 10), (5, 3, 2))` and proves simultaneously
that `[0, 1, 2]` is optimal, `schedAlgo` recovers `[0, 1, 2]` from `cRef j = decide (j ≠ 1)`,
and the optimality gap vanishes. -/
theorem fin3_optimal_schedule_witness :
    ∃ inst : Instance (Fin 3),
      IsOptimalSchedule inst [0, 1, 2] [0, 1, 2] ∧
      schedAlgo inst [0, 1, 2] (fun j ↦ decide (j ≠ 1)) = some [0, 1, 2] ∧
      optimalityGap (earlyWeight inst [0, 1, 2] [0, 1, 2])
        (earlyWeight inst [0, 1, 2] [0, 1, 2]) = 0 := by
  let inst : Instance (Fin 3) :=
    { p := fun i ↦ if i = 0 then 2 else if i = 1 then 3 else 4
      d := fun i ↦ if i = 0 then 4 else if i = 1 then 3 else 9
      dTilde := fun i ↦ if i = 0 then 6 else if i = 1 then 7 else 10
      w := fun i ↦ if i = 0 then 5 else if i = 1 then 3 else 2
      p_pos := fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> norm_num
      p_le_d := fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> norm_num
      d_le_dTilde := fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> norm_num
      w_nonneg := fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> norm_num }
  have hfeas : IsFeasibleSchedule inst [0, 1, 2] [0, 1, 2] := ⟨List.Perm.refl _, fun i _ ↦ by
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [inst, completionTime, prefixThrough, makespan] <;> norm_num⟩
  have hE_star : earlyJobs inst [0, 1, 2] [0, 1, 2] = {0, 2} := by
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [inst, earlyJobs, completionTime, prefixThrough, makespan] <;> linarith
  have hw_star : earlyWeight inst [0, 1, 2] [0, 1, 2] = 7 := by
    rw [earlyWeight_def, hE_star, Finset.sum_pair (by decide)]; norm_num [inst]
  have hopt : IsOptimalSchedule inst [0, 1, 2] [0, 1, 2] := by
    refine ⟨hfeas, fun s hs ↦ ?_⟩
    rw [hw_star]
    have hsnodup : s.Nodup := hs.1.nodup_iff.mpr (by decide)
    have hsum2 : ∀ {a b : Fin 3}, a ≠ b → earlyJobs inst [0, 1, 2] s ⊆ {a, b} →
        earlyWeight inst [0, 1, 2] s ≤ inst.w a + inst.w b := fun hab hsub ↦ by
      have h := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ inst.w_nonneg i
      rwa [Finset.sum_pair hab] at h
    by_cases h1E : (1 : Fin 3) ∈ earlyJobs inst [0, 1, 2] s
    · have h0notE : (0 : Fin 3) ∉ earlyJobs inst [0, 1, 2] s := fun h0E ↦ by
        rcases precedes_or_precedes (hs.1.symm.subset (by decide : (0 : Fin 3) ∈ [0, 1, 2]))
          (hs.1.symm.subset (by decide : (1 : Fin 3) ∈ [0, 1, 2])) (by decide) with h01 | h10
        · have h1 := completionTime_ge_add_of_precedes inst hsnodup h01
          have h2 := (mem_earlyJobs_iff.mp h1E).2; norm_num [inst] at h1 h2; linarith
        · have h1 := completionTime_ge_add_of_precedes inst hsnodup h10
          have h2 := (mem_earlyJobs_iff.mp h0E).2; norm_num [inst] at h1 h2; linarith
      have hle := hsum2 (by decide : (1 : Fin 3) ≠ 2) fun x hx ↦ by
        rcases fin3_cases x with rfl | rfl | rfl <;> first | exact (h0notE hx).elim | simp
      norm_num [inst] at hle; linarith
    · have hle := hsum2 (by decide : (0 : Fin 3) ≠ 2) fun x hx ↦ by
        rcases fin3_cases x with rfl | rfl | rfl <;> first | exact (h1E hx).elim | simp
      norm_num [inst] at hle; exact hle
  let cRef : Fin 3 → Bool := fun j ↦ decide (j ≠ 1)
  have hsched : schedAlgo inst [0, 1, 2] cRef = some [0, 1, 2] := by
    have hcheck0 : edfCheck inst [] [0, 1, 2] = true := edfCheck_eq_true_iff.mpr <|
      List.nil_append _ ▸ isDeadlineFeasibleFrom_eddSort_of_perm (fun i ↦ le_of_lt (inst.p_pos i))
        (List.Perm.refl _) (by decide) fun x hx ↦ by rw [zero_add]; exact hfeas.2 x hx
    have hsort : eddSort (effectiveDeadline inst cRef) [0, 1, 2] = [0, 1, 2] :=
      eddSort_eq_of_strict_pairwise (List.Perm.refl _)
        (by simp [List.pairwise_cons, effectiveDeadline, cRef, inst]; norm_num)
    have hcheck1 : edfCheck inst [0] [1, 2] = true := by
      rw [edfCheck_eq_true_iff, eddSort_eq_of_strict_pairwise (List.Perm.refl _)
        (by simp [List.pairwise_cons, inst]; norm_num)]
      intro i hi
      rcases (by simpa using hi : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp [inst, completionTime, prefixThrough, makespan] <;> norm_num
    have hcheck2 : edfCheck inst [0, 1, 2] [] = true := by
      rw [edfCheck_eq_true_iff, eddSort_nil, List.append_nil]
      exact fun i hi ↦ by simpa using hfeas.2 i hi
    dsimp only [schedAlgo]; rw [ite_eq_left_iff.mpr (fun h ↦ (h hcheck0).elim), hsort]; congr 1
    unfold schedLoop; simp only [List.cons_ne_nil, ↓reduceIte, schedStep, cRef, Fin.isValue,
      ne_eq, zero_ne_one, not_false_eq_true, decide_true, List.nil_append, hcheck1]
    unfold schedLoop; simp only [List.cons_ne_nil, ↓reduceIte, schedStep, Fin.isValue,
      not_true_eq_false, decide_false, Bool.false_eq_true, List.singleton_append]
    unfold schedLoop; simp only [List.cons_ne_nil, ↓reduceIte, schedStep, Fin.isValue,
      Fin.reduceEq, not_false_eq_true, decide_true, List.cons_append, List.nil_append, hcheck2]
    unfold schedLoop; simp
  exact ⟨inst, hopt, hsched, optimalityGap_self _⟩

end Witness

end Papers.arxiv_2508_13703

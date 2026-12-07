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

public import «Papers».arxiv_2508_13703.ReductionAndDominance

import Mathlib.Tactic.Linarith

/-!
# Classification and Feasibility-Preserving Scheduling Algorithm for $1|\tilde{d}_i|\sum w_i U_i$

Formalizes Algorithm 1 (`\label{alg:Classify}`, Section 4.1) and Algorithm 3
(`\label{alg:SchedAlgo}`, Sections 4.2–4.3), together with Proposition 1 (feasibility guarantee,
lines 366–388) and Remark 1 (`2n`-step termination bound, lines 390–392) of Antonov, Šůcha,
Janota, and Hůla (`arXiv:2508.13703v2`), plus a joint intended-domain non-vacuity witness on
`Fin 3`.

## Main declarations

- `Papers.«arxiv-2508.13703».classify`: threshold classification rule thresholding a prediction
  score `Pr(j)` at `α` into early (`true`) or tardy (`false`).
- `Papers.«arxiv-2508.13703».effectiveDeadline`, `Papers.«arxiv-2508.13703».edfCheck`,
  `Papers.«arxiv-2508.13703».SchedState`, `Papers.«arxiv-2508.13703».schedStep`,
  `Papers.«arxiv-2508.13703».schedLoop`, `Papers.«arxiv-2508.13703».schedAlgo`:
  feasibility-preserving scheduling algorithm iteratively committing early jobs guarded by an EDF
  extension check or demoting them to tardy and reinserting by `\tilde{d}_j`.
- `Papers.«arxiv-2508.13703».schedAlgo_feasible` and
  `Papers.«arxiv-2508.13703».schedAlgo_isSome_iff`: feasibility guarantee proving that `schedAlgo`
  produces a feasible schedule whenever one exists.
- `Papers.«arxiv-2508.13703».schedAlgo_steps_le_two_mul`: termination bound proving that the main
  loop of `schedAlgo` terminates in at most `2n` steps.
- `Papers.«arxiv-2508.13703».fin3_intended_domain_witness`: concrete `Fin 3` witness verifying
  joint satisfiability of `Instance`, `IsFeasibleSchedule`, `schedAlgo`, `reduction_theorem_early`,
  and `dominance_rule`.

## Source correspondence

Corresponds to `main.tex`:

- Algorithm 1 (`\label{alg:Classify}`, Section 4.1): `classify`, `classify_eq_true_iff`.
- Algorithm 3 (`\label{alg:SchedAlgo}`, Sections 4.2–4.3): `effectiveDeadline`, `edfCheck`,
  `SchedState`, `schedStep`, `schedLoop`, `schedAlgo`.
- Proposition 1 (Section 4.3, lines 366–388): `SchedInvariant`, `schedInvariant_schedStep`,
  `schedInvariant_schedLoop`, `schedAlgo_isSome_iff`, `schedAlgo_feasible`.
- Remark 1 (Section 4.3, lines 390–392): `schedMeasure`, `schedLoop_steps_bound`,
  `schedAlgo_steps_le_two_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2508_13703

open Scheduling

/-! ### Algorithm 1: Threshold Classification (`\label{alg:Classify}`) -/

/-- Threshold classification rule: predicts job `j` as early (`true`) when `α ≤ Pr j` and tardy
(`false`) otherwise. -/
noncomputable def classify {ι : Type*} (Pr : ι → ℝ) (α : ℝ) (j : ι) : Bool :=
  decide (α ≤ Pr j)

lemma classify_def {ι : Type*} (Pr : ι → ℝ) (α : ℝ) (j : ι) :
    classify Pr α j = decide (α ≤ Pr j) := rfl

@[simp, grind =] lemma classify_eq_true_iff {ι : Type*} {Pr : ι → ℝ} {α : ℝ} {j : ι} :
    classify Pr α j = true ↔ α ≤ Pr j := by
  simp [classify]

/-! ### Algorithm 3: Feasibility-Preserving Scheduling Algorithm (`\label{alg:SchedAlgo}`) -/

/-- Effective sorting key `D_j = d_j` if `isEarly j = true`, else `\tilde{d}_j`. -/
def effectiveDeadline {ι : Type*} (inst : Instance ι) (isEarly : ι → Bool) (j : ι) : ℝ :=
  if isEarly j then inst.d j else inst.dTilde j

lemma effectiveDeadline_def {ι : Type*} (inst : Instance ι) (isEarly : ι → Bool) (j : ι) :
    effectiveDeadline inst isEarly j = if isEarly j then inst.d j else inst.dTilde j := rfl

lemma effectiveDeadline_le_dTilde {ι : Type*} (inst : Instance ι) (isEarly : ι → Bool) (j : ι) :
    effectiveDeadline inst isEarly j ≤ inst.dTilde j := by
  dsimp only [effectiveDeadline]
  split_ifs
  · exact inst.d_le_dTilde j
  · exact le_rfl

section SchedAlgo

variable {ι : Type*} [DecidableEq ι]

/-- Boolean EDF feasibility check: returns `true` iff scheduling `committed` followed by
`eddSort inst.dTilde rest` meets every job's hard deadline `\tilde{d}_i`. -/
noncomputable def edfCheck (inst : Instance ι) (committed rest : List ι) : Bool :=
  @decide (IsDeadlineFeasibleFrom inst.p inst.dTilde 0 (committed ++ eddSort inst.dTilde rest))
    (Classical.propDecidable _)

lemma edfCheck_eq_true_iff {inst : Instance ι} {committed rest : List ι} :
    edfCheck inst committed rest = true ↔
      IsDeadlineFeasibleFrom inst.p inst.dTilde 0 (committed ++ eddSort inst.dTilde rest) := by
  dsimp only [edfCheck]
  exact (@decide_eq_true_eq _ (Classical.propDecidable _)).to_iff

/-- Loop state of the feasibility-preserving scheduling algorithm: the committed prefix
`committed`, the sorted unscheduled suffix `unscheduled`, the current early/tardy labels
`isEarly`, and the iteration counter `steps`. -/
structure SchedState (ι : Type*) where
  /-- Already committed prefix of scheduled jobs. -/
  committed : List ι
  /-- Remaining unscheduled jobs, maintained sorted by `effectiveDeadline`. -/
  unscheduled : List ι
  /-- Current predicted early (`true`) / tardy (`false`) status of each job. -/
  isEarly : ι → Bool
  /-- Number of loop iterations executed so far. -/
  steps : ℕ

/-- Potential function `|unscheduled| + |{j ∈ unscheduled | isEarly j}|`, which strictly
decreases on every iteration of `schedStep` and is bounded above by `2n`. -/
def schedMeasure (st : SchedState ι) : ℕ :=
  st.unscheduled.length + (st.unscheduled.filter st.isEarly).length

omit [DecidableEq ι] in
lemma schedMeasure_def (st : SchedState ι) :
    schedMeasure st = st.unscheduled.length + (st.unscheduled.filter st.isEarly).length := rfl

omit [DecidableEq ι] in
theorem schedMeasure_le_two_mul_length (st : SchedState ι) :
    schedMeasure st ≤ 2 * st.unscheduled.length := by
  have hfilter : (st.unscheduled.filter st.isEarly).length ≤ st.unscheduled.length :=
    List.length_filter_le st.isEarly st.unscheduled
  dsimp only [schedMeasure]
  omega

/-- Single iteration of the main loop in `schedAlgo`: commits the head job `j` if it is predicted
tardy or passes the EDF extension check, and otherwise demotes `j` to tardy and reinserts it in
non-descending order of `effectiveDeadline`. -/
noncomputable def schedStep (inst : Instance ι) (st : SchedState ι) : SchedState ι :=
  match st.unscheduled with
  | [] => st
  | j :: rest =>
    if st.isEarly j then
      if edfCheck inst (st.committed ++ [j]) rest then
        { committed := st.committed ++ [j]
          unscheduled := rest
          isEarly := st.isEarly
          steps := st.steps + 1 }
      else
        let isEarly' : ι → Bool := fun i ↦ if i = j then false else st.isEarly i
        { committed := st.committed
          unscheduled := eddSort (effectiveDeadline inst isEarly') (j :: rest)
          isEarly := isEarly'
          steps := st.steps + 1 }
    else
      { committed := st.committed ++ [j]
        unscheduled := rest
        isEarly := st.isEarly
        steps := st.steps + 1 }

omit [DecidableEq ι] in
private lemma filter_sublist_of_imp {p q : ι → Bool} (himp : ∀ x, p x = true → q x = true) :
    ∀ l : List ι, (l.filter p).Sublist (l.filter q)
  | [] => List.Sublist.slnil
  | a :: as => by
    by_cases hpa : p a = true
    · have hqa : q a = true := himp a hpa
      rw [List.filter_cons_of_pos hpa, List.filter_cons_of_pos hqa]
      exact List.Sublist.cons_cons a (filter_sublist_of_imp himp as)
    · by_cases hqa : q a = true
      · rw [List.filter_cons_of_neg hpa, List.filter_cons_of_pos hqa]
        exact List.Sublist.cons a (filter_sublist_of_imp himp as)
      · rw [List.filter_cons_of_neg hpa, List.filter_cons_of_neg hqa]
        exact filter_sublist_of_imp himp as

/-- Every non-terminal step strictly decreases `schedMeasure` by at least `1`. -/
theorem schedMeasure_schedStep_lt (inst : Instance ι) {st : SchedState ι}
    (hne : st.unscheduled ≠ []) :
    schedMeasure (schedStep inst st) < schedMeasure st := by
  cases hun : st.unscheduled with
  | nil => exact (hne hun).elim
  | cons j rest =>
    dsimp only [schedStep]
    rw [hun]
    by_cases hjE : st.isEarly j = true
    · simp only [hjE, ↓reduceIte]
      by_cases hcheck : edfCheck inst (st.committed ++ [j]) rest = true
      · simp only [hcheck, ↓reduceIte, schedMeasure, hun, List.length_cons,
          List.filter_cons_of_pos hjE]
        omega
      · simp only [hcheck, Bool.false_eq_true, ↓reduceIte, schedMeasure, hun]
        set isEarly' : ι → Bool := fun i ↦ if i = j then false else st.isEarly i
        have hperm : (eddSort (effectiveDeadline inst isEarly') (j :: rest)).Perm (j :: rest) :=
          eddSort_perm _ _
        have hlen : (eddSort (effectiveDeadline inst isEarly') (j :: rest)).length =
            (j :: rest).length := hperm.length_eq
        have hfilter_perm :
            ((eddSort (effectiveDeadline inst isEarly') (j :: rest)).filter isEarly').Perm
              ((j :: rest).filter isEarly') := hperm.filter isEarly'
        have hfilter_eq :
            ((j :: rest).filter isEarly').length = (rest.filter isEarly').length := by
          rw [List.filter_cons_of_neg (by simp [isEarly'])]
        have hfilter_le : (rest.filter isEarly').length ≤ (rest.filter st.isEarly).length := by
          refine (filter_sublist_of_imp (fun x hx ↦ ?_) rest).length_le
          dsimp only [isEarly'] at hx
          split_ifs at hx
          exact hx
        rw [hlen, hfilter_perm.length_eq, hfilter_eq, List.filter_cons_of_pos hjE,
          List.length_cons, List.length_cons]
        omega
    · simp only [hjE, Bool.false_eq_true, ↓reduceIte, schedMeasure, hun, List.length_cons,
        List.filter_cons_of_neg hjE]
      omega

/-- Recursive execution of the main loop in `schedAlgo`, terminating structurally via
`schedMeasure st`. -/
noncomputable def schedLoop (inst : Instance ι) (st : SchedState ι) : SchedState ι :=
  if st.unscheduled = [] then
    st
  else
    schedLoop inst (schedStep inst st)
termination_by schedMeasure st
decreasing_by exact schedMeasure_schedStep_lt inst ‹_›

/-- Feasibility-preserving scheduling algorithm: returns `none` if `edfCheck inst [] jobs` fails,
and otherwise runs `schedLoop` from the `effectiveDeadline`-sorted initial job list and returns
`some final.committed`. -/
noncomputable def schedAlgo (inst : Instance ι) (jobs : List ι) (cRef : ι → Bool) :
    Option (List ι) :=
  if edfCheck inst [] jobs then
    let st₀ : SchedState ι :=
      { committed := []
        unscheduled := eddSort (effectiveDeadline inst cRef) jobs
        isEarly := cRef
        steps := 0 }
    some (schedLoop inst st₀).committed
  else
    none

/-! ### Loop Invariant, Proposition 1 (Feasibility), and Remark 1 (`2n`-Step Bound) -/

/-- Loop invariant maintained across every iteration of `schedStep`:
1. `committed ++ unscheduled` is a permutation of `jobs`;
2. `unscheduled` is sorted in non-descending order of `effectiveDeadline inst isEarly`;
3. `committed ++ eddSort inst.dTilde unscheduled` meets all hard deadlines `\tilde{d}_i`. -/
def SchedInvariant (inst : Instance ι) (jobs : List ι) (st : SchedState ι) : Prop :=
  (st.committed ++ st.unscheduled).Perm jobs ∧
    IsEDD (effectiveDeadline inst st.isEarly) st.unscheduled ∧
    IsDeadlineFeasibleFrom inst.p inst.dTilde 0
      (st.committed ++ eddSort inst.dTilde st.unscheduled)

/-- Every iteration of `schedStep` preserves `SchedInvariant`. -/
theorem schedInvariant_schedStep (inst : Instance ι) {jobs : List ι} (hnodup : jobs.Nodup)
    {st : SchedState ι} (hinv : SchedInvariant inst jobs st) :
    SchedInvariant inst jobs (schedStep inst st) := by
  rcases hinv with ⟨hperm, hEDD, hfeas⟩
  cases hun : st.unscheduled with
  | nil =>
    dsimp only [schedStep]
    rw [hun]
    exact ⟨hperm, hEDD, hfeas⟩
  | cons j rest =>
    dsimp only [schedStep]
    rw [hun] at hperm hEDD hfeas ⊢
    by_cases hjE : st.isEarly j = true
    · simp only [hjE, ↓reduceIte]
      by_cases hcheck : edfCheck inst (st.committed ++ [j]) rest = true
      · -- Case 1a: `j` is predicted early and passes the EDF extension check.
        simp only [hcheck, ↓reduceIte]
        refine ⟨?_, (isEDD_cons_iff.mp hEDD).2, edfCheck_eq_true_iff.mp hcheck⟩
        simpa [List.append_assoc] using hperm
      · -- Case 1b: `j` is predicted early and fails the EDF check; demote `j` to tardy.
        simp only [hcheck, Bool.false_eq_true, ↓reduceIte]
        set isEarly' : ι → Bool := fun i ↦ if i = j then false else st.isEarly i
        set u' := eddSort (effectiveDeadline inst isEarly') (j :: rest)
        have hu'_perm : u'.Perm (j :: rest) := eddSort_perm _ _
        refine ⟨(List.Perm.append_left st.committed hu'_perm).trans hperm,
          isEDD_eddSort _ _, ?_⟩
        have hnodup_all : (st.committed ++ eddSort inst.dTilde (j :: rest)).Nodup := by
          have hp : (st.committed ++ eddSort inst.dTilde (j :: rest)).Perm jobs :=
            (List.Perm.append_left st.committed (eddSort_perm inst.dTilde (j :: rest))).trans hperm
          exact hp.nodup_iff.mpr hnodup
        rw [isDeadlineFeasibleFrom_append_iff hnodup_all, zero_add] at hfeas
        have hnodup_new : (st.committed ++ eddSort inst.dTilde u').Nodup := by
          have hp : (st.committed ++ eddSort inst.dTilde u').Perm jobs :=
            (List.Perm.append_left st.committed
              ((eddSort_perm inst.dTilde u').trans hu'_perm)).trans hperm
          exact hp.nodup_iff.mpr hnodup
        rw [isDeadlineFeasibleFrom_append_iff hnodup_new, zero_add]
        refine ⟨hfeas.1, ?_⟩
        have hnodup_jrest : (j :: rest).Nodup :=
          (List.nodup_append.mp (hperm.nodup_iff.mpr hnodup)).2.1
        have hperm_edd : (eddSort inst.dTilde (j :: rest)).Perm (eddSort inst.dTilde u') :=
          (eddSort_perm inst.dTilde (j :: rest)).trans
            (hu'_perm.symm.trans (eddSort_perm inst.dTilde u').symm)
        exact isDeadlineFeasibleFrom_of_isEDD_of_perm
          (fun i ↦ le_of_lt (inst.p_pos i)) hperm_edd
          ((eddSort_perm inst.dTilde (j :: rest)).nodup_iff.mpr hnodup_jrest)
          (isEDD_eddSort inst.dTilde (j :: rest)) (isEDD_eddSort inst.dTilde u') hfeas.2
    · -- Case 2: `j` is predicted tardy; since `D_j = \tilde{d}_j` is minimal among `D_k`,
      -- scheduling `j` next matches the first step of EDF on `j :: rest`.
      simp only [hjE, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simpa [List.append_assoc] using hperm, (isEDD_cons_iff.mp hEDD).2, ?_⟩
      have hnodup_all : (st.committed ++ eddSort inst.dTilde (j :: rest)).Nodup := by
        have hp : (st.committed ++ eddSort inst.dTilde (j :: rest)).Perm jobs :=
          (List.Perm.append_left st.committed (eddSort_perm inst.dTilde (j :: rest))).trans hperm
        exact hp.nodup_iff.mpr hnodup
      have hnodup_jrest : (j :: rest).Nodup :=
        (List.nodup_append.mp (hperm.nodup_iff.mpr hnodup)).2.1
      have hperm_j : (eddSort inst.dTilde (j :: rest)).Perm (j :: eddSort inst.dTilde rest) :=
        (eddSort_perm inst.dTilde (j :: rest)).trans
          (List.Perm.cons j (eddSort_perm inst.dTilde rest).symm)
      have hEDD_j : IsEDD inst.dTilde (j :: eddSort inst.dTilde rest) := by
        rw [isEDD_cons_iff]
        refine ⟨fun k hk ↦ ?_, isEDD_eddSort inst.dTilde rest⟩
        have hkrest : k ∈ rest := (mem_eddSort (d := inst.dTilde)).mp hk
        have hDj_le : effectiveDeadline inst st.isEarly j ≤ effectiveDeadline inst st.isEarly k :=
          (isEDD_cons_iff.mp hEDD).1 k hkrest
        have hDj_eq : effectiveDeadline inst st.isEarly j = inst.dTilde j := by
          dsimp only [effectiveDeadline]
          rw [ite_eq_right_iff]
          intro htrue
          exact (hjE htrue).elim
        rw [← hDj_eq]
        exact hDj_le.trans (effectiveDeadline_le_dTilde inst st.isEarly k)
      rw [isDeadlineFeasibleFrom_append_iff hnodup_all, zero_add] at hfeas
      have hfeas_j : IsDeadlineFeasibleFrom inst.p inst.dTilde
          (makespan inst.p st.committed) (j :: eddSort inst.dTilde rest) :=
        isDeadlineFeasibleFrom_of_isEDD_of_perm
          (fun i ↦ le_of_lt (inst.p_pos i)) hperm_j
          ((eddSort_perm inst.dTilde (j :: rest)).nodup_iff.mpr hnodup_jrest)
          (isEDD_eddSort inst.dTilde (j :: rest)) hEDD_j hfeas.2
      have hnodup_new : ((st.committed ++ [j]) ++ eddSort inst.dTilde rest).Nodup := by
        have hp : ((st.committed ++ [j]) ++ eddSort inst.dTilde rest).Perm jobs := by
          rw [List.append_assoc, List.singleton_append]
          exact (List.Perm.append_left st.committed
            (List.Perm.cons j (eddSort_perm inst.dTilde rest))).trans hperm
        exact hp.nodup_iff.mpr hnodup
      have hnodup_mid : (st.committed ++ (j :: eddSort inst.dTilde rest)).Nodup := by
        simpa [List.append_assoc, List.singleton_append] using hnodup_new
      have hfeas_mid : IsDeadlineFeasibleFrom inst.p inst.dTilde 0
          (st.committed ++ (j :: eddSort inst.dTilde rest)) :=
        (isDeadlineFeasibleFrom_append_iff hnodup_mid).mpr
          ⟨hfeas.1, by simpa [zero_add] using hfeas_j⟩
      rw [isDeadlineFeasibleFrom_append_iff hnodup_new, zero_add]
      refine ⟨?_, ?_⟩
      · have hfeas_mid' : IsDeadlineFeasibleFrom inst.p inst.dTilde 0
            ((st.committed ++ [j]) ++ eddSort inst.dTilde rest) := by
          simpa [List.append_assoc, List.singleton_append] using hfeas_mid
        exact ((isDeadlineFeasibleFrom_append_iff hnodup_new).mp hfeas_mid').1
      · have hjnot_rest : j ∉ rest := (List.nodup_cons.mp hnodup_jrest).1
        have hjnot_edd : j ∉ eddSort inst.dTilde rest := fun hm ↦
          hjnot_rest ((mem_eddSort (d := inst.dTilde)).mp hm)
        have h2 := ((isDeadlineFeasibleFrom_cons_of_not_mem inst.p inst.dTilde
          (makespan inst.p st.committed) hjnot_edd).mp hfeas_j).2
        simpa [makespan_append, makespan_cons, makespan_nil, add_zero] using h2

/-- `schedLoop` preserves `SchedInvariant` and terminates with `unscheduled = []`. -/
theorem schedInvariant_schedLoop (inst : Instance ι) {jobs : List ι} (hnodup : jobs.Nodup)
    (st : SchedState ι) (hinv : SchedInvariant inst jobs st) :
    SchedInvariant inst jobs (schedLoop inst st) ∧ (schedLoop inst st).unscheduled = [] := by
  induction hm : schedMeasure st using Nat.strong_induction_on generalizing st with
  | ind k ih =>
    unfold schedLoop
    split_ifs with hempty
    · exact ⟨hinv, hempty⟩
    · have hlt : schedMeasure (schedStep inst st) < k := hm ▸ schedMeasure_schedStep_lt inst hempty
      exact ih _ hlt (schedStep inst st) (schedInvariant_schedStep inst hnodup hinv) rfl

/-- Step-count bound for `schedLoop`: `(schedLoop inst st).steps ≤ st.steps + schedMeasure st`. -/
theorem schedLoop_steps_bound (inst : Instance ι) (st : SchedState ι) :
    (schedLoop inst st).steps ≤ st.steps + schedMeasure st := by
  induction hm : schedMeasure st using Nat.strong_induction_on generalizing st with
  | ind k ih =>
    unfold schedLoop
    split_ifs with hempty
    · exact Nat.le_add_right st.steps k
    · have hlt : schedMeasure (schedStep inst st) < k := hm ▸ schedMeasure_schedStep_lt inst hempty
      have hstep_eq : (schedStep inst st).steps = st.steps + 1 := by
        cases hun : st.unscheduled with
        | nil => exact (hempty hun).elim
        | cons j rest =>
          dsimp only [schedStep]
          rw [hun]
          dsimp only
          split_ifs <;> rfl
      have hih := ih _ hlt (schedStep inst st) rfl
      omega

/-- `schedAlgo` returns `some s` if and only if there exists a feasible schedule of `jobs`. -/
theorem schedAlgo_isSome_iff (inst : Instance ι) {jobs : List ι} (hnodup : jobs.Nodup)
    (cRef : ι → Bool) :
    (schedAlgo inst jobs cRef).isSome ↔ ∃ s : List ι, IsFeasibleSchedule inst jobs s := by
  rw [exists_isFeasibleSchedule_iff_eddSort inst hnodup]
  dsimp only [schedAlgo]
  split_ifs with hcheck
  · simp only [Option.isSome_some, true_iff]
    have hFrom := edfCheck_eq_true_iff.mp hcheck
    refine ⟨eddSort_perm inst.dTilde jobs, fun i hi ↦ ?_⟩
    have hmem := (mem_eddSort (d := inst.dTilde)).mpr hi
    simpa using hFrom i hmem
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨_, hfeas⟩
    apply hcheck
    rw [edfCheck_eq_true_iff]
    intro i hi
    rw [List.nil_append] at hi ⊢
    rw [zero_add]
    exact hfeas i ((mem_eddSort (d := inst.dTilde)).mp hi)

/-- Whenever there exists a feasible schedule of `jobs`, `schedAlgo` terminates with `some s`
where `s` is a feasible schedule of `jobs`. -/
theorem schedAlgo_feasible (inst : Instance ι) {jobs : List ι} (hnodup : jobs.Nodup)
    (cRef : ι → Bool) (hex : ∃ s : List ι, IsFeasibleSchedule inst jobs s) :
    ∃ s : List ι, schedAlgo inst jobs cRef = some s ∧ IsFeasibleSchedule inst jobs s := by
  have hsome : (schedAlgo inst jobs cRef).isSome :=
    (schedAlgo_isSome_iff inst hnodup cRef).mpr hex
  dsimp only [schedAlgo] at hsome ⊢
  split_ifs with hcheck
  · let st₀ : SchedState ι :=
      { committed := []
        unscheduled := eddSort (effectiveDeadline inst cRef) jobs
        isEarly := cRef
        steps := 0 }
    have hinv₀ : SchedInvariant inst jobs st₀ := by
      refine ⟨by simpa [st₀] using eddSort_perm (effectiveDeadline inst cRef) jobs,
        isEDD_eddSort _ _, ?_⟩
      have hFrom := edfCheck_eq_true_iff.mp hcheck
      have hperm_edd :
          (eddSort inst.dTilde jobs).Perm
            (eddSort inst.dTilde (eddSort (effectiveDeadline inst cRef) jobs)) :=
        (eddSort_perm inst.dTilde jobs).trans
          ((eddSort_perm (effectiveDeadline inst cRef) jobs).symm.trans
            (eddSort_perm inst.dTilde _).symm)
      simpa [st₀] using isDeadlineFeasibleFrom_of_isEDD_of_perm
        (fun i ↦ le_of_lt (inst.p_pos i)) hperm_edd
        ((eddSort_perm inst.dTilde jobs).nodup_iff.mpr hnodup)
        (isEDD_eddSort inst.dTilde jobs) (isEDD_eddSort inst.dTilde _) hFrom
    obtain ⟨⟨hperm_f, _, hfeas_f⟩, hempty_f⟩ := schedInvariant_schedLoop inst hnodup st₀ hinv₀
    refine ⟨(schedLoop inst st₀).committed, rfl, ?_, ?_⟩
    · simpa [hempty_f] using hperm_f
    · intro i hi
      have hmem : i ∈ (schedLoop inst st₀).committed := by
        have hp : (schedLoop inst st₀).committed.Perm jobs := by
          simpa [hempty_f] using hperm_f
        exact hp.symm.subset hi
      have hle := hfeas_f i (by simp [hempty_f, hmem])
      simpa [hempty_f] using hle
  · simp [hcheck] at hsome

/-- The main loop of `schedAlgo` executes at most `2n` steps, where `n = jobs.length`. -/
theorem schedAlgo_steps_le_two_mul (inst : Instance ι) (jobs : List ι) (cRef : ι → Bool) :
    let st₀ : SchedState ι :=
      { committed := []
        unscheduled := eddSort (effectiveDeadline inst cRef) jobs
        isEarly := cRef
        steps := 0 }
    (schedLoop inst st₀).steps ≤ 2 * jobs.length := by
  intro st₀
  have h1 := schedLoop_steps_bound inst st₀
  have h2 := schedMeasure_le_two_mul_length st₀
  have hlen : st₀.unscheduled.length = jobs.length :=
    length_eddSort (effectiveDeadline inst cRef) jobs
  dsimp only [st₀] at h1 h2 hlen ⊢
  omega

/-! ### Joint Intended-Domain Non-Vacuity Witness on `Fin 3` -/

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

/-- Joint intended-domain witness on `Fin 3`: constructs a non-degenerate 3-job instance
`(p, d, dTilde, w) = ((2, 3, 4), (4, 3, 9), (6, 7, 10), (5, 3, 2))` satisfying all standing
hypotheses (`0 < p_i ≤ d_i ≤ \tilde{d}_i`, `w_i ≥ 0`), and verifies simultaneously that:
1. `[0, 1, 2]` is a feasible schedule with `E_s = {0, 2}` and `T_s = {1}`;
2. `schedAlgo` produces a feasible schedule in at most `6` steps;
3. the dominance hypotheses (`w_0 > w_1`, `p_0 ≤ p_1`, `d_0 ≥ d_1`, `\tilde{d}_0 ≤ \tilde{d}_1`)
   hold between jobs `0` and `1`; and
4. the reduced problem for `j = 0` (`D_0 = d_0 = 4`) admits a reduced-feasible schedule with
   `{2} ⊆ E'_{s'}`. -/
theorem fin3_intended_domain_witness :
    ∃ (inst : Instance (Fin 3)) (jobs s : List (Fin 3)),
      jobs.Nodup ∧
      IsFeasibleSchedule inst jobs s ∧
      earlyJobs inst jobs s = {0, 2} ∧
      tardyJobs inst jobs s = {1} ∧
      (∃ sAlgo, schedAlgo inst jobs (fun _ ↦ true) = some sAlgo ∧
        IsFeasibleSchedule inst jobs sAlgo) ∧
      (inst.w 1 < inst.w 0 ∧ inst.p 0 ≤ inst.p 1 ∧
        inst.d 1 ≤ inst.d 0 ∧ inst.dTilde 0 ≤ inst.dTilde 1) ∧
      (∃ s', IsReducedFeasibleSchedule inst 0 true jobs s' ∧
        ({2} : Finset (Fin 3)) ⊆ reducedEarlyJobs inst 0 true jobs s') := by
  let inst : Instance (Fin 3) :=
    { p := fun i ↦ if i = 0 then 2 else if i = 1 then 3 else 4
      d := fun i ↦ if i = 0 then 4 else if i = 1 then 3 else 9
      dTilde := fun i ↦ if i = 0 then 6 else if i = 1 then 7 else 10
      w := fun i ↦ if i = 0 then 5 else if i = 1 then 3 else 2
      p_pos := fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> norm_num
      p_le_d := fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> norm_num
      d_le_dTilde := fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> norm_num
      w_nonneg := fun i ↦ by rcases fin3_cases i with rfl | rfl | rfl <;> norm_num }
  have hfeas : IsFeasibleSchedule inst [0, 1, 2] [0, 1, 2] := by
    refine ⟨List.Perm.refl _, fun i hi ↦ ?_⟩
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [inst, completionTime, prefixThrough, makespan] <;> norm_num
  refine ⟨inst, [0, 1, 2], [0, 1, 2], by decide, hfeas, ?_, ?_, ?_, ?_, ?_⟩
  · ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [inst, earlyJobs, completionTime, prefixThrough, makespan] <;> linarith
  · ext i
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [inst, tardyJobs, completionTime, prefixThrough, makespan] <;> norm_num
  · exact schedAlgo_feasible inst (by decide) (fun _ ↦ true) ⟨[0, 1, 2], hfeas⟩
  · refine ⟨by norm_num [inst], by norm_num [inst], by norm_num [inst], by norm_num [inst]⟩
  · exact (reduction_theorem_early inst (by decide) (j := 0) (by simp) (E' := {2})
      (fun i hi ↦ by rw [Finset.mem_singleton] at hi; subst hi; decide)).mp
      ⟨[0, 1, 2], hfeas, by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;>
          simp [inst, earlyJobs, completionTime, prefixThrough, makespan] <;> linarith⟩

end SchedAlgo

end Papers.arxiv_2508_13703

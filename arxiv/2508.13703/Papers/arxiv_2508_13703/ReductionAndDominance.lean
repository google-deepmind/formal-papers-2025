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

public import «Papers».arxiv_2508_13703.Problem

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Problem Reduction Theorem and Dominance Rule for $1|\tilde{d}_i|\sum w_i U_i$

Formalizes the reduced problem construction and Reduction Theorem (`\label{the:reduction_theorem}`,
Section 4.2, Equations (1)–(3)) and the pairwise Dominance Rule (`\label{the:dominance_theorem}`,
Section 5.2.1) of Antonov, Šůcha, Janota, and Hůla (`arXiv:2508.13703v2`, citing Baptiste et al.,
2010).

## Main declarations

- `Papers.«arxiv-2508.13703».pivotDeadline`, `Papers.«arxiv-2508.13703».reduceThreshold`,
  `Papers.«arxiv-2508.13703».reducedDueDate`, `Papers.«arxiv-2508.13703».reducedDeadline`:
  the modified due dates `d'_i` and hard deadlines `\tilde{d}'_i` on `N' = N \setminus \{j\}`.
- `Papers.«arxiv-2508.13703».IsReducedFeasibleSchedule`,
  `Papers.«arxiv-2508.13703».reducedEarlyJobs`: feasibility and early job sets for the reduced
  instance.
- `Papers.«arxiv-2508.13703».reduction_theorem_early` and
  `Papers.«arxiv-2508.13703».reduction_theorem_tardy`: the repaired Reduction Theorem
  (`\label{the:reduction_theorem}`) characterizing feasible early sets `E' ⊆ N \setminus \{j\}`
  when job `j` is fixed early (`D_j = d_j`) or tardy (`D_j = \tilde{d}_j`).
- `Papers.«arxiv-2508.13703».dominance_rule`: the pairwise Dominance Rule
  (`\label{the:dominance_theorem}`) showing that if `w_j > w_i`, `p_j ≤ p_i`, `d_j ≥ d_i`, and
  `\tilde{d}_j ≤ \tilde{d}_i`, then in any optimal schedule `sStar`, `i ∈ E_{sStar}` implies
  `j ∈ E_{sStar}` and `j ∈ T_{sStar}` implies `i ∈ T_{sStar}`.

## Source correspondence

Corresponds to `main.tex`:

- `\label{the:reduction_theorem}` (Section 4.2, Equations (1)–(3)): `pivotDeadline`,
  `reduceThreshold`, `reducedDueDate`, `reducedDeadline`, `IsReducedFeasibleSchedule`,
  `reducedEarlyJobs`, `reduction_theorem_early`, `reduction_theorem_tardy`.
- `\label{the:dominance_theorem}` (Section 5.2.1): `dominance_rule`.

## Formalization notes

In `main.tex` (`arXiv:2508.13703v2`,
`\label{the:reduction_theorem}`), the prose before Theorem 1 assumes job `j` is fixed as early
(`D_j = d_j`) or tardy (`D_j = \tilde{d}_j`), whereas the theorem statement omits `j ∈ E_s` in
the `D_j = d_j` case and writes exact set equality `E'_s = E_s \setminus \{j\}` rather than
containment `E' ⊆ E_s`.
See `Papers/arxiv-2508.13703/README.md` (`## Formalization Notes`) for a concrete 2-job
counterexample and the repaired equivalences `reduction_theorem_early` and
`reduction_theorem_tardy`.
-/

@[expose] public section

namespace Papers.arxiv_2508_13703

open Scheduling

/-! ### Reduced problem parameters and Reduction Theorem (Section 4.2) -/

/-- Effective deadline `D_j` assigned to pivot job `j` (`d_j` if early, `\tilde{d}_j` if tardy). -/
def pivotDeadline {ι : Type*} (inst : Instance ι) (j : ι) (isEarly : Bool) : ℝ :=
  if isEarly then inst.d j else inst.dTilde j

lemma pivotDeadline_def {ι : Type*} (inst : Instance ι) (j : ι) (isEarly : Bool) :
    pivotDeadline inst j isEarly = if isEarly then inst.d j else inst.dTilde j := rfl

@[simp, grind =] lemma pivotDeadline_true {ι : Type*} (inst : Instance ι) (j : ι) :
    pivotDeadline inst j true = inst.d j := rfl

@[simp, grind =] lemma pivotDeadline_false {ι : Type*} (inst : Instance ι) (j : ι) :
    pivotDeadline inst j false = inst.dTilde j := rfl

/-- Threshold transformation `x ↦ min(x, D_j - p_j)` if `x ≤ D_j` else `x - p_j` for
single-job problem reduction. -/
noncomputable def reduceThreshold (Dj pj x : ℝ) : ℝ :=
  if x ≤ Dj then min x (Dj - pj) else x - pj

lemma reduceThreshold_def (Dj pj x : ℝ) :
    reduceThreshold Dj pj x = if x ≤ Dj then min x (Dj - pj) else x - pj := rfl

/-- Monotonicity of `reduceThreshold` in `x`. -/
theorem reduceThreshold_mono {Dj pj x y : ℝ} (hxy : x ≤ y) :
    reduceThreshold Dj pj x ≤ reduceThreshold Dj pj y := by
  dsimp only [reduceThreshold]
  split_ifs with hx hy hy
  · exact min_le_min hxy le_rfl
  · exact (min_le_right x (Dj - pj)).trans (by linarith)
  · exfalso; exact hx (hxy.trans hy)
  · exact sub_le_sub_right hxy pj

/-- Left-of-pivot bound: if `c ≤ x` and `c ≤ Dj - pj`, then `c ≤ reduceThreshold Dj pj x`. -/
private theorem le_reduceThreshold_of_le_of_le {Dj pj x c : ℝ} (hcx : c ≤ x) (hcD : c ≤ Dj - pj) :
    c ≤ reduceThreshold Dj pj x := by
  dsimp only [reduceThreshold]
  split_ifs with hx
  · exact le_min hcx hcD
  · linarith

/-- Right-of-pivot bound: if `c ≤ x` and `0 ≤ pj`, then `c - pj ≤ reduceThreshold Dj pj x`. -/
private theorem sub_le_reduceThreshold_of_le {Dj pj x c : ℝ} (hpj : 0 ≤ pj) (hcx : c ≤ x) :
    c - pj ≤ reduceThreshold Dj pj x := by
  dsimp only [reduceThreshold]
  split_ifs with hx
  · exact le_min (by linarith) (by linarith)
  · exact sub_le_sub_right hcx pj

/-- Left-of-pivot converse: if `c ≤ reduceThreshold Dj pj x` and `c ≤ Dj - pj` with `0 ≤ pj`,
then `c ≤ x`. -/
private theorem le_of_le_reduceThreshold_of_le_sub {Dj pj x c : ℝ} (hpj : 0 ≤ pj)
    (hc : c ≤ reduceThreshold Dj pj x) (hcD : c ≤ Dj - pj) : c ≤ x := by
  dsimp only [reduceThreshold] at hc
  split_ifs at hc with hx
  · exact hc.trans (min_le_left x (Dj - pj))
  · linarith

/-- Right-of-pivot converse: if `c ≤ reduceThreshold Dj pj x` and `Dj - pj < c`, then
`c + pj ≤ x`. -/
private theorem add_le_of_le_reduceThreshold_of_sub_lt {Dj pj x c : ℝ}
    (hc : c ≤ reduceThreshold Dj pj x) (hcD : Dj - pj < c) : c + pj ≤ x := by
  dsimp only [reduceThreshold] at hc
  split_ifs at hc with hx
  · exfalso; linarith [hc.trans (min_le_right x (Dj - pj))]
  · linarith

/-- Reduced soft due date `d'_i` on `N' = N \setminus \{j\}`. -/
noncomputable def reducedDueDate {ι : Type*} (inst : Instance ι) (j : ι) (isEarly : Bool)
    (i : ι) : ℝ :=
  reduceThreshold (pivotDeadline inst j isEarly) (inst.p j) (inst.d i)

/-- Reduced hard deadline `\tilde{d}'_i` on `N' = N \setminus \{j\}`. -/
noncomputable def reducedDeadline {ι : Type*} (inst : Instance ι) (j : ι) (isEarly : Bool)
    (i : ι) : ℝ :=
  reduceThreshold (pivotDeadline inst j isEarly) (inst.p j) (inst.dTilde i)

lemma reducedDueDate_le_reducedDeadline {ι : Type*} (inst : Instance ι) (j : ι) (isEarly : Bool)
    (i : ι) :
    reducedDueDate inst j isEarly i ≤ reducedDeadline inst j isEarly i :=
  reduceThreshold_mono (inst.d_le_dTilde i)

section Reduction

variable {ι : Type*} [DecidableEq ι]

/-- Feasible schedule `s'` for the reduced problem on `jobs.erase j`. -/
def IsReducedFeasibleSchedule (inst : Instance ι) (j : ι) (isEarly : Bool)
    (jobs s' : List ι) : Prop :=
  s'.Perm (jobs.erase j) ∧
    ∀ i ∈ jobs.erase j, completionTime inst.p s' i ≤ reducedDeadline inst j isEarly i

lemma isReducedFeasibleSchedule_def (inst : Instance ι) (j : ι) (isEarly : Bool)
    (jobs s' : List ι) :
    IsReducedFeasibleSchedule inst j isEarly jobs s' =
      (s'.Perm (jobs.erase j) ∧
        ∀ i ∈ jobs.erase j, completionTime inst.p s' i ≤ reducedDeadline inst j isEarly i) := rfl

/-- Early jobs `E'_{s'}` in the reduced problem on `jobs.erase j`. -/
noncomputable def reducedEarlyJobs (inst : Instance ι) (j : ι) (isEarly : Bool)
    (jobs s' : List ι) : Finset ι :=
  (jobs.erase j).toFinset.filter
    (fun i ↦ completionTime inst.p s' i ≤ reducedDueDate inst j isEarly i)

lemma mem_reducedEarlyJobs_iff {inst : Instance ι} {j : ι} {isEarly : Bool}
    {jobs s' : List ι} {i : ι} :
    i ∈ reducedEarlyJobs inst j isEarly jobs s' ↔
      i ∈ jobs.erase j ∧ completionTime inst.p s' i ≤ reducedDueDate inst j isEarly i := by
  simp [reducedEarlyJobs]

/-- Forward reduction lemma: removing `j` from a feasible schedule `s` with `C_j^s ≤ D_j` yields a
reduced-feasible schedule `s.erase j` preserving any early subset `E' ⊆ E_s \setminus \{j\}`. -/
private theorem forward_reduction (inst : Instance ι) {jobs s : List ι} (hnodup : jobs.Nodup)
    {j : ι} (hj : j ∈ jobs) (isEarly : Bool) (hfeas : IsFeasibleSchedule inst jobs s)
    (hjD : completionTime inst.p s j ≤ pivotDeadline inst j isEarly)
    {E' : Finset ι} (hE'sub : ∀ i ∈ E', i ∈ jobs.erase j)
    (hE'early : ∀ i ∈ E', i ∈ earlyJobs inst jobs s) :
    IsReducedFeasibleSchedule inst j isEarly jobs (s.erase j) ∧
      E' ⊆ reducedEarlyJobs inst j isEarly jobs (s.erase j) := by
  have hsnodup : s.Nodup := hfeas.1.nodup_iff.mpr hnodup
  have hjs : j ∈ s := hfeas.1.symm.subset hj
  obtain ⟨l₁, l₂, hs_eq⟩ := List.append_of_mem hjs
  have hnodup_app : (l₁ ++ j :: l₂).Nodup := hs_eq ▸ hsnodup
  have hjnot₁ : j ∉ l₁ := fun hm ↦
    (List.nodup_append.mp hnodup_app).2.2 j hm j List.mem_cons_self rfl
  have herase_eq : s.erase j = l₁ ++ l₂ := by
    rw [hs_eq, List.erase_append_right (j :: l₂) hjnot₁, List.erase_cons_head]
  have hCj : completionTime inst.p s j = makespan inst.p l₁ + inst.p j := by
    rw [hs_eq]
    simpa [List.append_assoc] using completionTime_append_singleton inst.p hjnot₁
  have hmk₁ : makespan inst.p l₁ ≤ pivotDeadline inst j isEarly - inst.p j := by linarith
  have hbound : ∀ (x : ι → ℝ) (i : ι), i ∈ jobs.erase j →
      completionTime inst.p s i ≤ x i →
      completionTime inst.p (s.erase j) i ≤
        reduceThreshold (pivotDeadline inst j isEarly) (inst.p j) (x i) := by
    intro x i hi hci
    have his : i ∈ s := hfeas.1.symm.subset (List.mem_of_mem_erase hi)
    have hij : i ≠ j := fun hEq ↦ hnodup.not_mem_erase (hEq ▸ hi)
    rw [hs_eq] at his
    rcases List.mem_append.mp his with hil₁ | hil₂
    · have hc_eq : completionTime inst.p (s.erase j) i = completionTime inst.p s i := by
        rw [herase_eq, hs_eq, completionTime_append_of_mem_left inst.p hil₁,
          completionTime_append_of_mem_left inst.p hil₁]
      have hci_mk : completionTime inst.p s i ≤ makespan inst.p l₁ := by
        rw [hs_eq, completionTime_append_of_mem_left inst.p hil₁]
        obtain ⟨a₁, a₂, hl₁_eq⟩ := List.append_of_mem hil₁
        have hnodup_l₁ : (a₁ ++ i :: a₂).Nodup :=
          hl₁_eq ▸ (List.nodup_append.mp hnodup_app).1
        have hinota₁ : i ∉ a₁ := fun hm ↦
          (List.nodup_append.mp hnodup_l₁).2.2 i hm i List.mem_cons_self rfl
        rw [hl₁_eq]
        have hc_a : completionTime inst.p (a₁ ++ i :: a₂) i = makespan inst.p a₁ + inst.p i := by
          simpa [List.append_assoc] using completionTime_append_singleton inst.p hinota₁
        rw [hc_a, makespan_append, makespan_cons]
        have hnonneg : 0 ≤ makespan inst.p a₂ :=
          makespan_nonneg fun z _ ↦ le_of_lt (inst.p_pos z)
        linarith
      rw [hc_eq]
      exact le_reduceThreshold_of_le_of_le hci (hci_mk.trans hmk₁)
    · have hil₂' : i ∈ l₂ := (List.mem_cons.mp hil₂).resolve_left hij
      have hinotl₁ : i ∉ l₁ := fun hm ↦
        (List.nodup_append.mp hnodup_app).2.2 i hm i hil₂ rfl
      have hcs_i : completionTime inst.p s i =
          makespan inst.p l₁ + inst.p j + completionTime inst.p l₂ i := by
        rw [hs_eq, completionTime_append_of_not_mem_left inst.p hinotl₁,
          completionTime_cons_of_ne inst.p hij.symm, ← add_assoc]
      have hcs'_i : completionTime inst.p (s.erase j) i =
          makespan inst.p l₁ + completionTime inst.p l₂ i := by
        rw [herase_eq, completionTime_append_of_not_mem_left inst.p hinotl₁]
      have hdiff : completionTime inst.p (s.erase j) i =
          completionTime inst.p s i - inst.p j := by linarith
      rw [hdiff]
      exact sub_le_reduceThreshold_of_le (le_of_lt (inst.p_pos j)) hci
  refine ⟨⟨hfeas.1.erase j, fun i hi ↦ ?_⟩, fun i hiE' ↦ ?_⟩
  · exact hbound inst.dTilde i hi (hfeas.2 i (List.mem_of_mem_erase hi))
  · rw [mem_reducedEarlyJobs_iff]
    exact ⟨hE'sub i hiE',
      hbound inst.d i (hE'sub i hiE') (mem_earlyJobs_iff.mp (hE'early i hiE')).2⟩

omit [DecidableEq ι] in
/-- Splitting an `IsEDD D'` sequence at threshold `T` preserves order and partitions elements
into prefix `≤ T` and suffix `> T`. -/
private theorem isEDD_partition_le {D' : ι → ℝ} {T : ℝ} {σ : List ι} (hEDD : IsEDD D' σ) :
    σ = σ.filter (fun i ↦ decide (D' i ≤ T)) ++ σ.filter (fun i ↦ decide (¬ D' i ≤ T)) := by
  induction σ with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨ha, has⟩ := isEDD_cons_iff.mp hEDD
    by_cases haT : D' a ≤ T
    · rw [List.filter_cons_of_pos (by simp [haT]),
        List.filter_cons_of_neg (by simp [haT]), List.cons_append]
      exact congrArg (a :: ·) (ih has)
    · have hfilter_nil : as.filter (fun i ↦ decide (D' i ≤ T)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [decide_eq_true_eq]
        exact fun hxT ↦ haT ((ha x hx).trans hxT)
      have h1 : (a :: as).filter (fun i ↦ decide (D' i ≤ T)) = [] := by
        simp [haT, hfilter_nil]
      have h2 : (a :: as).filter (fun i ↦ decide (¬ D' i ≤ T)) =
          a :: as.filter (fun i ↦ decide (¬ D' i ≤ T)) := by
        simp [not_le.mp haT]
      rw [h1, h2, List.nil_append]
      exact congrArg (List.cons a) ((ih has).trans (by rw [hfilter_nil, List.nil_append]))

/-- In a duplicate-free nonempty list `l`, the completion time of `l.getLast` equals
`makespan p l`. -/
private theorem completionTime_getLast_eq_makespan (p : ι → ℝ) :
    ∀ {l : List ι} (hne : l ≠ []), l.Nodup → completionTime p l (l.getLast hne) = makespan p l
  | [], hne, _ => (hne rfl).elim
  | [x], _, _ => by simp [completionTime, prefixThrough]
  | x :: y :: ys, _, hnodup => by
    obtain ⟨hxnot, hnodup'⟩ := List.nodup_cons.mp hnodup
    have hne' : y :: ys ≠ [] := List.cons_ne_nil y ys
    have hxne : x ≠ (y :: ys).getLast hne' := fun hEq ↦
      hxnot (hEq ▸ List.getLast_mem hne')
    rw [List.getLast_cons hne', completionTime_cons_of_ne p hxne,
      completionTime_getLast_eq_makespan p hne' hnodup']
    simp only [makespan_cons]

/-- Backward reduction lemma: any reduced-feasible schedule `s'` on `jobs.erase j` with
`E' ⊆ reducedEarlyJobs` lifts to a feasible schedule `s` of `jobs` with `C_j^s ≤ D_j` and
`E' ⊆ earlyJobs inst jobs s`. -/
private theorem backward_reduction (inst : Instance ι) {jobs : List ι} (hnodup : jobs.Nodup)
    {j : ι} (hj : j ∈ jobs) (isEarly : Bool) {s' : List ι}
    (hfeas' : IsReducedFeasibleSchedule inst j isEarly jobs s')
    {E' : Finset ι} (hE'sub : ∀ i ∈ E', i ∈ jobs.erase j)
    (hE'early : E' ⊆ reducedEarlyJobs inst j isEarly jobs s') :
    ∃ s : List ι, IsFeasibleSchedule inst jobs s ∧
      completionTime inst.p s j ≤ pivotDeadline inst j isEarly ∧
      E' ⊆ earlyJobs inst jobs s := by
  let Dj := pivotDeadline inst j isEarly
  let pj := inst.p j
  let D : ι → ℝ := fun i ↦ if i ∈ E' then inst.d i else inst.dTilde i
  let D' : ι → ℝ := fun i ↦ reduceThreshold Dj pj (D i)
  let N' := jobs.erase j
  have hnodup' : N'.Nodup := hnodup.erase j
  have hFrom' : IsDeadlineFeasibleFrom inst.p D' 0 s' := by
    intro i hi
    rw [zero_add]
    have hiN' : i ∈ N' := hfeas'.1.subset hi
    dsimp only [D', D]
    split_ifs with hiE'
    · exact (mem_reducedEarlyJobs_iff.mp (hE'early hiE')).2
    · exact hfeas'.2 i hiN'
  let σ' := eddSort D' N'
  have hFrom_σ' : IsDeadlineFeasibleFrom inst.p D' 0 σ' :=
    isDeadlineFeasibleFrom_eddSort_of_perm (fun i ↦ le_of_lt (inst.p_pos i)) hfeas'.1 hnodup' hFrom'
  have hEDD_σ' : IsEDD D' σ' := isEDD_eddSort D' N'
  have hnodup_σ' : σ'.Nodup := (eddSort_perm D' N').nodup_iff.mpr hnodup'
  let σ₁ := σ'.filter (fun i ↦ decide (D' i ≤ Dj - pj))
  let σ₂ := σ'.filter (fun i ↦ decide (¬ D' i ≤ Dj - pj))
  have hsplit : σ' = σ₁ ++ σ₂ := isEDD_partition_le hEDD_σ'
  let s := σ₁ ++ [j] ++ σ₂
  have hperm_s : s.Perm jobs := by
    have h1 : (σ₁ ++ [j] ++ σ₂).Perm (j :: (σ₁ ++ σ₂)) := by
      simp only [List.append_assoc]
      exact (List.Perm.append_left σ₁ (List.Perm.refl (j :: σ₂))).trans
        (List.perm_middle (a := j) (l₁ := σ₁) (l₂ := σ₂))
    rw [← hsplit] at h1
    exact h1.trans ((List.Perm.cons j (eddSort_perm D' N')).trans (List.perm_cons_erase hj).symm)
  have hjnot_σ' : j ∉ σ' := fun hm ↦ hnodup.not_mem_erase ((eddSort_perm D' N').subset hm)
  have hjnot_σ₁ : j ∉ σ₁ := fun hm ↦ hjnot_σ' (List.mem_of_mem_filter hm)
  have hmk_σ₁ : makespan inst.p σ₁ ≤ Dj - pj := by
    cases hσ₁ : σ₁ with
    | nil =>
      rw [makespan_nil]
      dsimp only [Dj, pj, pivotDeadline]
      split_ifs
      · linarith [inst.p_le_d j]
      · linarith [inst.p_le_d j, inst.d_le_dTilde j]
    | cons a as =>
      have hne : a :: as ≠ [] := List.cons_ne_nil a as
      have hlast : (a :: as).getLast hne ∈ σ₁ := hσ₁.symm ▸ List.getLast_mem hne
      have hD'_last : D' ((a :: as).getLast hne) ≤ Dj - pj := by
        simpa [σ₁] using (List.mem_filter.mp hlast).2
      have hsplit_σ' : (σ₁ ++ σ₂).Nodup := hsplit ▸ hnodup_σ'
      have hnodup_σ₁ : (a :: as).Nodup := hσ₁ ▸ (List.nodup_append.mp hsplit_σ').1
      have hFrom_σ₁ := ((isDeadlineFeasibleFrom_append_iff hsplit_σ').mp
        (hsplit ▸ hFrom_σ')).1
      have hck : completionTime inst.p (a :: as) ((a :: as).getLast hne) =
          makespan inst.p (a :: as) :=
        completionTime_getLast_eq_makespan inst.p hne hnodup_σ₁
      have hck_le : completionTime inst.p (a :: as) ((a :: as).getLast hne) ≤
          D' ((a :: as).getLast hne) := by
        have := hFrom_σ₁ ((a :: as).getLast hne) hlast
        simpa [hσ₁] using this
      rw [← hck]
      exact hck_le.trans hD'_last
  have hCj_s : completionTime inst.p s j ≤ Dj := by
    dsimp only [s]
    rw [completionTime_append_singleton inst.p hjnot_σ₁]
    linarith
  have hci_D : ∀ i ∈ N', completionTime inst.p s i ≤ D i := by
    intro i hiN'
    have hiσ' : i ∈ σ' := (eddSort_perm D' N').mem_iff.mpr hiN'
    have hsplit_σ' : (σ₁ ++ σ₂).Nodup := hsplit ▸ hnodup_σ'
    have hFrom_app := (isDeadlineFeasibleFrom_append_iff hsplit_σ').mp (hsplit ▸ hFrom_σ')
    rw [hsplit] at hiσ'
    rcases List.mem_append.mp hiσ' with hi₁ | hi₂
    · have hD'_le : D' i ≤ Dj - pj := by
        simpa [σ₁] using (List.mem_filter.mp hi₁).2
      have hci_σ₁ : completionTime inst.p σ₁ i ≤ D' i := by
        simpa using hFrom_app.1 i hi₁
      have hci_s : completionTime inst.p s i = completionTime inst.p σ₁ i := by
        dsimp only [s]
        rw [List.append_assoc, completionTime_append_of_mem_left inst.p hi₁]
      rw [hci_s]
      exact le_of_le_reduceThreshold_of_le_sub (le_of_lt (inst.p_pos j))
        hci_σ₁ (hci_σ₁.trans hD'_le)
    · have hD'_gt : Dj - pj < D' i := by
        have hnot : ¬ D' i ≤ Dj - pj := by
          simpa [σ₂] using (List.mem_filter.mp hi₂).2
        exact lt_of_not_ge hnot
      have hci_σ₂ : makespan inst.p σ₁ + completionTime inst.p σ₂ i ≤ D' i := by
        simpa using hFrom_app.2 i hi₂
      have hinot_σ₁ : i ∉ σ₁ := fun hm ↦
        (List.nodup_append.mp hsplit_σ').2.2 i hm i hi₂ rfl
      have hji : j ≠ i := fun hEq ↦ hjnot_σ' (hEq ▸ ((eddSort_perm D' N').mem_iff.mpr hiN'))
      have hci_s : completionTime inst.p s i =
          makespan inst.p σ₁ + pj + completionTime inst.p σ₂ i := by
        dsimp only [s]
        rw [List.append_assoc, List.singleton_append,
          completionTime_append_of_not_mem_left inst.p hinot_σ₁,
          completionTime_cons_of_ne inst.p hji, ← add_assoc]
      have hci_le : completionTime inst.p s i ≤ D' i + pj := by linarith
      exact hci_le.trans (add_le_of_le_reduceThreshold_of_sub_lt le_rfl hD'_gt)
  refine ⟨s, ⟨hperm_s, ?_⟩, hCj_s, ?_⟩
  · intro i hi
    by_cases hij : i = j
    · subst hij
      exact hCj_s.trans (by
        dsimp only [Dj, pivotDeadline]
        split_ifs
        · exact inst.d_le_dTilde i
        · exact le_rfl)
    · have hiN' : i ∈ N' := (List.mem_erase_of_ne hij).mpr hi
      have hle := hci_D i hiN'
      dsimp only [D] at hle
      split_ifs at hle with hiE'
      · exact hle.trans (inst.d_le_dTilde i)
      · exact hle
  · intro i hiE'
    rw [mem_earlyJobs_iff]
    have hiN' : i ∈ N' := hE'sub i hiE'
    have hle := hci_D i hiN'
    dsimp only [D] at hle
    split_ifs at hle
    exact ⟨List.mem_of_mem_erase hiN', hle⟩

/-- Reduction theorem (early pivot, `D_j = d_j`): for `j ∈ jobs` and `E' ⊆ N \setminus \{j\}`,
there exists a feasible schedule `s` of `jobs` with `E' ∪ {j} ⊆ E_s` if and only if there
exists a feasible schedule `s'` of `jobs.erase j` in the reduced problem with `E' ⊆ E'_{s'}`. -/
theorem reduction_theorem_early (inst : Instance ι) {jobs : List ι} (hnodup : jobs.Nodup)
    {j : ι} (hj : j ∈ jobs) {E' : Finset ι} (hE'sub : ∀ i ∈ E', i ∈ jobs.erase j) :
    (∃ s : List ι, IsFeasibleSchedule inst jobs s ∧
      insert j E' ⊆ earlyJobs inst jobs s) ↔
    (∃ s' : List ι, IsReducedFeasibleSchedule inst j true jobs s' ∧
      E' ⊆ reducedEarlyJobs inst j true jobs s') := by
  constructor
  · rintro ⟨s, hfeas, hsub⟩
    have hjE : j ∈ earlyJobs inst jobs s := hsub (Finset.mem_insert_self j E')
    have hjD : completionTime inst.p s j ≤ pivotDeadline inst j true :=
      (mem_earlyJobs_iff.mp hjE).2
    obtain ⟨hfeas', hE'⟩ := forward_reduction inst hnodup hj true hfeas hjD hE'sub
      (fun i hi ↦ hsub (Finset.mem_insert_of_mem hi))
    exact ⟨s.erase j, hfeas', hE'⟩
  · rintro ⟨s', hfeas', hE'⟩
    obtain ⟨s, hfeas, hjD, hsub⟩ := backward_reduction inst hnodup hj true hfeas' hE'sub hE'
    refine ⟨s, hfeas, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hiE'
    · exact mem_earlyJobs_iff.mpr ⟨hj, hjD⟩
    · exact hsub hiE'

/-- Reduction theorem (tardy pivot, `D_j = \tilde{d}_j`): for `j ∈ jobs` and
`E' ⊆ N \setminus \{j\}`, there exists a feasible schedule `s` of `jobs` with `E' ⊆ E_s` if and
only if there exists a feasible schedule `s'` of `jobs.erase j` in the reduced problem with
`E' ⊆ E'_{s'}`. -/
theorem reduction_theorem_tardy (inst : Instance ι) {jobs : List ι} (hnodup : jobs.Nodup)
    {j : ι} (hj : j ∈ jobs) {E' : Finset ι} (hE'sub : ∀ i ∈ E', i ∈ jobs.erase j) :
    (∃ s : List ι, IsFeasibleSchedule inst jobs s ∧ E' ⊆ earlyJobs inst jobs s) ↔
    (∃ s' : List ι, IsReducedFeasibleSchedule inst j false jobs s' ∧
      E' ⊆ reducedEarlyJobs inst j false jobs s') := by
  constructor
  · rintro ⟨s, hfeas, hsub⟩
    have hjD : completionTime inst.p s j ≤ pivotDeadline inst j false := hfeas.2 j hj
    obtain ⟨hfeas', hE'⟩ := forward_reduction inst hnodup hj false hfeas hjD hE'sub hsub
    exact ⟨s.erase j, hfeas', hE'⟩
  · rintro ⟨s', hfeas', hE'⟩
    obtain ⟨s, hfeas, _, hsub⟩ := backward_reduction inst hnodup hj false hfeas' hE'sub hE'
    exact ⟨s, hfeas, hsub⟩

/-- Counterexample showing why `j ∈ E_s` is required when `D_j = d_j` in the early-pivot
reduction equivalence: on `Fin 2` with `p_0 = p_1 = 3`, `d_0 = d_1 = 3`,
`\tilde{d}_0 = \tilde{d}_1 = 6`, `w_0 = w_1 = 1`, the schedule `[1, 0]` is feasible with
`E_s = {1}` (`0 ∉ E_s`), yet no reduced schedule for `j = 0` (`D_0 = d_0 = 3`) has
`1 ∈ E'_{s'}`. -/
theorem reduction_theorem_unconditional_early_counterexample :
    ∃ (inst : Instance (Fin 2)) (jobs s : List (Fin 2)),
      jobs.Nodup ∧ (0 : Fin 2) ∈ jobs ∧ IsFeasibleSchedule inst jobs s ∧
      ¬ ∃ s' : List (Fin 2), IsReducedFeasibleSchedule inst 0 true jobs s' ∧
        earlyJobs inst jobs s \ {0} ⊆ reducedEarlyJobs inst 0 true jobs s' := by
  let inst : Instance (Fin 2) :=
    { p := fun _ ↦ 3
      d := fun _ ↦ 3
      dTilde := fun _ ↦ 6
      w := fun _ ↦ 1
      p_pos := fun _ ↦ by norm_num
      p_le_d := fun _ ↦ le_rfl
      d_le_dTilde := fun _ ↦ by norm_num
      w_nonneg := fun _ ↦ zero_le_one }
  refine ⟨inst, [0, 1], [1, 0], by decide, by simp, ?_, ?_⟩
  · refine ⟨List.Perm.swap (0 : Fin 2) 1 [], fun i hi ↦ ?_⟩
    fin_cases i <;> simp [inst, completionTime, prefixThrough, makespan] <;> norm_num
  · rintro ⟨s', hfeas', hsub⟩
    have h1E : (1 : Fin 2) ∈ earlyJobs inst [0, 1] [1, 0] \ {0} := by
      simp [inst, earlyJobs, completionTime, prefixThrough, makespan]
    have h1E' := mem_reducedEarlyJobs_iff.mp (hsub h1E)
    have hs'_eq : s' = [1] := by
      have hp : s'.Perm [1] := by simpa using hfeas'.1
      match s', hp.length_eq with
      | [a], _ =>
        have ha : a ∈ ([1] : List (Fin 2)) := hp.subset List.mem_cons_self
        rw [List.mem_singleton.mp ha]
    rw [hs'_eq] at h1E'
    simp [inst, reducedDueDate, reduceThreshold, pivotDeadline, completionTime,
      prefixThrough, makespan] at h1E'
    linarith

/-! ### Pairwise Dominance Rule (Section 5.2.1, Theorem 2) -/

omit [DecidableEq ι] in
private lemma swap_positions_perm (l₁ l₂ l₃ : List ι) (i j : ι) :
    (l₁ ++ [i] ++ l₂ ++ [j] ++ l₃).Perm (l₁ ++ [j] ++ l₂ ++ [i] ++ l₃) := by
  simp only [List.append_assoc, List.singleton_append]
  exact List.Perm.append_left l₁ <|
    (List.Perm.cons i List.perm_middle).trans <|
      (List.Perm.swap j i (l₂ ++ l₃)).trans (List.Perm.cons j List.perm_middle.symm)

/-- Pairwise dominance rule: if two jobs `i, j ∈ jobs` satisfy `w_j > w_i`, `p_j ≤ p_i`,
`d_j ≥ d_i`, and `\tilde{d}_j ≤ \tilde{d}_i`, then in any optimal schedule `sStar` of `jobs`,
if `i` is early in `sStar` then `j` is early in `sStar`, and equivalently if `j` is tardy in
`sStar` then `i` is tardy in `sStar`. -/
theorem dominance_rule (inst : Instance ι) {jobs sStar : List ι} (hnodup : jobs.Nodup)
    (hopt : IsOptimalSchedule inst jobs sStar) {i j : ι} (hi : i ∈ jobs) (hj : j ∈ jobs)
    (hw : inst.w i < inst.w j) (hp : inst.p j ≤ inst.p i)
    (hd : inst.d i ≤ inst.d j) (hdTilde : inst.dTilde j ≤ inst.dTilde i) :
    (i ∈ earlyJobs inst jobs sStar → j ∈ earlyJobs inst jobs sStar) ∧
      (j ∈ tardyJobs inst jobs sStar → i ∈ tardyJobs inst jobs sStar) := by
  have hij : i ≠ j := fun hEq ↦ by subst hEq; exact lt_irrefl _ hw
  have hsnodup : sStar.Nodup := hopt.1.1.nodup_iff.mpr hnodup
  have his : i ∈ sStar := hopt.1.1.symm.subset hi
  have hjs : j ∈ sStar := hopt.1.1.symm.subset hj
  have hnot_both : ¬ (i ∈ earlyJobs inst jobs sStar ∧ j ∉ earlyJobs inst jobs sStar) := by
    rintro ⟨hiE, hjnotE⟩
    have hci_di : completionTime inst.p sStar i ≤ inst.d i := (mem_earlyJobs_iff.mp hiE).2
    rcases precedes_or_precedes his hjs hij with ⟨l₁, l₂, l₃, hs_eq⟩ | ⟨l₁, l₂, l₃, hs_eq⟩
    · -- Case 1: `i` precedes `j` in `sStar`; swapping `i` and `j` strictly improves `earlyWeight`.
      let s' := l₁ ++ [j] ++ l₂ ++ [i] ++ l₃
      have hnodup_app : (l₁ ++ [i] ++ l₂ ++ [j] ++ l₃).Nodup := hs_eq ▸ hsnodup
      have hperm_s' : s'.Perm jobs :=
        (swap_positions_perm l₁ l₂ l₃ i j).symm.trans (hs_eq ▸ hopt.1.1)
      have hsnodup' : s'.Nodup := hperm_s'.nodup_iff.mpr hnodup
      have hinot₁ : i ∉ l₁ := fun hm ↦ by
        have : ¬ (l₁ ++ [i] ++ l₂ ++ [j] ++ l₃).Nodup := by
          simp only [List.append_assoc, List.singleton_append]
          intro hd'
          exact (List.nodup_append.mp hd').2.2 i hm i List.mem_cons_self rfl
        exact this hnodup_app
      have hjnot₁ : j ∉ l₁ := fun hm ↦ by
        have : ¬ (l₁ ++ [i] ++ l₂ ++ [j] ++ l₃).Nodup := by
          simp only [List.append_assoc, List.singleton_append]
          intro hd'
          exact (List.nodup_append.mp hd').2.2 j hm j (by simp) rfl
        exact this hnodup_app
      have hjnot_l₁l₂ : j ∉ l₁ ++ [i] ++ l₂ := fun hm ↦ by
        have : ¬ (l₁ ++ [i] ++ l₂ ++ [j] ++ l₃).Nodup := by
          simp only [List.append_assoc, List.singleton_append] at hm ⊢
          intro hd'
          rw [← List.append_assoc] at hd'
          exact (List.nodup_append.mp hd').2.2 j hm j List.mem_cons_self rfl
        exact this hnodup_app
      have hinot_l₁l₂' : i ∉ l₁ ++ [j] ++ l₂ := fun hm ↦ by
        have : ¬ s'.Nodup := by
          dsimp only [s']
          simp only [List.append_assoc, List.singleton_append] at hm ⊢
          intro hd'
          rw [← List.append_assoc] at hd'
          exact (List.nodup_append.mp hd').2.2 i hm i List.mem_cons_self rfl
        exact this hsnodup'
      have hci_star : completionTime inst.p sStar i = makespan inst.p l₁ + inst.p i := by
        rw [hs_eq]
        simpa [List.append_assoc] using completionTime_append_singleton inst.p hinot₁
      have hcj_star : completionTime inst.p sStar j =
          makespan inst.p l₁ + inst.p i + makespan inst.p l₂ + inst.p j := by
        rw [hs_eq]
        have h := completionTime_append_singleton inst.p hjnot_l₁l₂ (l₂ := l₃)
        simpa [List.append_assoc, makespan_append, makespan_cons, makespan_nil,
          add_zero, add_assoc] using h
      have hcj_s' : completionTime inst.p s' j = makespan inst.p l₁ + inst.p j := by
        dsimp only [s']
        simpa [List.append_assoc] using completionTime_append_singleton inst.p hjnot₁
      have hci_s' : completionTime inst.p s' i =
          makespan inst.p l₁ + inst.p j + makespan inst.p l₂ + inst.p i := by
        dsimp only [s']
        have h := completionTime_append_singleton inst.p hinot_l₁l₂' (l₂ := l₃)
        simpa [List.append_assoc, makespan_append, makespan_cons, makespan_nil,
          add_zero, add_assoc] using h
      have hcj_le_dj : completionTime inst.p s' j ≤ inst.d j := by linarith
      have hci_le_dTi : completionTime inst.p s' i ≤ inst.dTilde i := by
        have hcj_dTj : completionTime inst.p sStar j ≤ inst.dTilde j := hopt.1.2 j hj
        linarith
      have hcomp_le : ∀ x ∈ jobs, x ≠ i →
          completionTime inst.p s' x ≤ completionTime inst.p sStar x := by
        intro x hx hxi
        by_cases hxj : x = j
        · subst hxj
          exact hcj_le_dj.trans (le_of_not_ge fun hle ↦ hjnotE (mem_earlyJobs_iff.mpr ⟨hj, hle⟩))
        · have hxs : x ∈ l₁ ++ [i] ++ l₂ ++ [j] ++ l₃ := hs_eq ▸ hopt.1.1.symm.subset hx
          simp only [List.append_assoc, List.singleton_append, List.mem_append,
            List.mem_cons] at hxs
          rcases hxs with hxl₁ | (rfl | hxl₂) | rfl | hxl₃
          · have h1 : completionTime inst.p s' x = completionTime inst.p l₁ x := by
              dsimp only [s']; simp only [List.append_assoc, List.singleton_append]
              exact completionTime_append_of_mem_left inst.p hxl₁
            have h2 : completionTime inst.p sStar x = completionTime inst.p l₁ x := by
              rw [hs_eq]; simp only [List.append_assoc, List.singleton_append]
              exact completionTime_append_of_mem_left inst.p hxl₁
            rw [h1, h2]
          · exact (hxi rfl).elim
          · have hxnot₁ : x ∉ l₁ := fun hm ↦ by
              have : ¬ (l₁ ++ [i] ++ l₂ ++ [j] ++ l₃).Nodup := by
                simp only [List.append_assoc, List.singleton_append]
                intro hd'
                exact (List.nodup_append.mp hd').2.2 x hm x (List.mem_cons_of_mem i
                  (List.mem_append_left _ hxl₂)) rfl
              exact this hnodup_app
            have h1 : completionTime inst.p s' x =
                makespan inst.p l₁ + inst.p j + completionTime inst.p l₂ x := by
              dsimp only [s']; simp only [List.append_assoc, List.singleton_append]
              rw [completionTime_append_of_not_mem_left inst.p hxnot₁, List.cons_append,
                completionTime_cons_of_ne inst.p (Ne.symm hxj) (l₂ ++ i :: l₃),
                completionTime_append_of_mem_left inst.p hxl₂, ← add_assoc]
            have h2 : completionTime inst.p sStar x =
                makespan inst.p l₁ + inst.p i + completionTime inst.p l₂ x := by
              rw [hs_eq]; simp only [List.append_assoc, List.singleton_append]
              rw [completionTime_append_of_not_mem_left inst.p hxnot₁, List.cons_append,
                completionTime_cons_of_ne inst.p (Ne.symm hxi) (l₂ ++ j :: l₃),
                completionTime_append_of_mem_left inst.p hxl₂, ← add_assoc]
            linarith
          · exact (hxj rfl).elim
          · have htriple : ∀ (u v : ι),
                l₁ ++ [u] ++ l₂ ++ [v] ++ l₃ = (l₁ ++ u :: l₂ ++ [v]) ++ l₃ := fun u v ↦ by
              simp only [List.append_assoc, List.cons_append, List.nil_append]
            have hxnot_pre : x ∉ l₁ ++ i :: l₂ ++ [j] := fun hm ↦ by
              have hnd : ((l₁ ++ i :: l₂ ++ [j]) ++ l₃).Nodup := htriple i j ▸ hnodup_app
              exact (List.nodup_append.mp hnd).2.2 x hm x hxl₃ rfl
            have hxnot_pre' : x ∉ l₁ ++ j :: l₂ ++ [i] := fun hm ↦ by
              have hnd : ((l₁ ++ j :: l₂ ++ [i]) ++ l₃).Nodup := htriple j i ▸ hsnodup'
              exact (List.nodup_append.mp hnd).2.2 x hm x hxl₃ rfl
            have h1 : completionTime inst.p s' x =
                makespan inst.p (l₁ ++ j :: l₂ ++ [i]) + completionTime inst.p l₃ x := by
              change completionTime inst.p (l₁ ++ [j] ++ l₂ ++ [i] ++ l₃) x = _
              rw [htriple j i]
              exact completionTime_append_of_not_mem_left inst.p hxnot_pre'
            have h2 : completionTime inst.p sStar x =
                makespan inst.p (l₁ ++ i :: l₂ ++ [j]) + completionTime inst.p l₃ x := by
              rw [hs_eq, htriple i j]
              exact completionTime_append_of_not_mem_left inst.p hxnot_pre
            have hmk_eq : makespan inst.p (l₁ ++ j :: l₂ ++ [i]) =
                makespan inst.p (l₁ ++ i :: l₂ ++ [j]) := by
              simp only [makespan_append, makespan_cons, makespan_nil]; ring
            rw [h1, h2, hmk_eq]
      have hfeas_s' : IsFeasibleSchedule inst jobs s' := by
        refine ⟨hperm_s', fun x hx ↦ ?_⟩
        by_cases hxi : x = i
        · subst hxi; exact hci_le_dTi
        · exact (hcomp_le x hx hxi).trans (hopt.1.2 x hx)
      have hsub_early : insert j (earlyJobs inst jobs sStar \ {i}) ⊆ earlyJobs inst jobs s' := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact mem_earlyJobs_iff.mpr ⟨hj, hcj_le_dj⟩
        · obtain ⟨hxE, hxi⟩ := Finset.mem_sdiff.mp hx'
          have hxi' : x ≠ i := by simpa using hxi
          obtain ⟨hxjobs, hxle⟩ := mem_earlyJobs_iff.mp hxE
          exact mem_earlyJobs_iff.mpr ⟨hxjobs, (hcomp_le x hxjobs hxi').trans hxle⟩
      have hweight_lt : earlyWeight inst jobs sStar < earlyWeight inst jobs s' := by
        have hsum_le := sum_le_earlyWeight_of_subset inst hsub_early
        have hj_not_sdiff : j ∉ earlyJobs inst jobs sStar \ {i} := fun hm ↦
          hjnotE (Finset.mem_sdiff.mp hm).1
        rw [Finset.sum_insert hj_not_sdiff,
          Finset.sum_sdiff_eq_sub (Finset.singleton_subset_iff.mpr hiE),
          Finset.sum_singleton] at hsum_le
        dsimp only [earlyWeight] at hsum_le ⊢
        linarith
      linarith [hopt.2 s' hfeas_s']
    · -- Case 2: `j` precedes `i` in `sStar`; `j` already completes before `i` and is early.
      have hnodup_app : (l₁ ++ [j] ++ l₂ ++ [i] ++ l₃).Nodup := hs_eq ▸ hsnodup
      have hjnot₁ : j ∉ l₁ := fun hm ↦ by
        have : ¬ (l₁ ++ [j] ++ l₂ ++ [i] ++ l₃).Nodup := by
          simp only [List.append_assoc, List.singleton_append]
          intro hd'
          exact (List.nodup_append.mp hd').2.2 j hm j List.mem_cons_self rfl
        exact this hnodup_app
      have hinot_l₁l₂ : i ∉ l₁ ++ [j] ++ l₂ := fun hm ↦ by
        have : ¬ (l₁ ++ [j] ++ l₂ ++ [i] ++ l₃).Nodup := by
          simp only [List.append_assoc, List.singleton_append] at hm ⊢
          intro hd'
          rw [← List.append_assoc] at hd'
          exact (List.nodup_append.mp hd').2.2 i hm i List.mem_cons_self rfl
        exact this hnodup_app
      have hcj_star : completionTime inst.p sStar j = makespan inst.p l₁ + inst.p j := by
        rw [hs_eq]
        simpa [List.append_assoc] using completionTime_append_singleton inst.p hjnot₁
      have hci_star : completionTime inst.p sStar i =
          makespan inst.p l₁ + inst.p j + makespan inst.p l₂ + inst.p i := by
        rw [hs_eq]
        have h := completionTime_append_singleton inst.p hinot_l₁l₂ (l₂ := l₃)
        simpa [List.append_assoc, makespan_append, makespan_cons, makespan_nil,
          add_zero, add_assoc] using h
      have hmk₂_nonneg : 0 ≤ makespan inst.p l₂ :=
        makespan_nonneg fun z _ ↦ le_of_lt (inst.p_pos z)
      have hpi_pos : 0 < inst.p i := inst.p_pos i
      exact hjnotE (mem_earlyJobs_iff.mpr ⟨hj, by linarith⟩)
  refine ⟨fun hiE ↦ by_contra fun hjnotE ↦ hnot_both ⟨hiE, hjnotE⟩, fun hjT ↦ ?_⟩
  obtain ⟨_, hdj_lt, _⟩ := mem_tardyJobs_iff.mp hjT
  have hjnotE : j ∉ earlyJobs inst jobs sStar := fun hjE ↦
    not_le_of_gt hdj_lt (mem_earlyJobs_iff.mp hjE).2
  have hinotE : i ∉ earlyJobs inst jobs sStar := fun hiE ↦ hnot_both ⟨hiE, hjnotE⟩
  have hdi_lt : inst.d i < completionTime inst.p sStar i :=
    lt_of_not_ge fun hle ↦ hinotE (mem_earlyJobs_iff.mpr ⟨hi, hle⟩)
  exact mem_tardyJobs_iff.mpr ⟨hi, hdi_lt, hopt.1.2 i hi⟩

end Reduction

end Papers.arxiv_2508_13703

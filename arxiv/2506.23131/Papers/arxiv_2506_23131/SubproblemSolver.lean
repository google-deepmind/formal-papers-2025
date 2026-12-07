module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sihong Shao, Chuan Yang, Xinyang Ye,
   "Conductance Estimation in Digraphs: Submodular Transformation, Lovász Extension, and
   Dinkelbach Iteration", arXiv:2506.23131v1, https://arxiv.org/abs/2506.23131v1, DOI:
   https://doi.org/10.1137/25m1772393. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23131.RelaxedDsi

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Exact Closed-Form Solvers for the Relaxed DSI Subproblem

Exact closed-form analytical solvers for `min_{‖x‖_p = 1} (‖x‖_∞ - ⟨x, s⟩)` at `p = ⊤` and `p = 1`
(Appendix A, Algorithm A.1) together with Remark A.1 nonconstancy corollaries and non-binary `p = 1`
output witnesses in Sihong Shao, Chuan Yang, and Xinyang Ye, *Conductance Estimation in Digraphs:
Submodular Transformation, Lovász Extension, and Dinkelbach Iteration* (`arXiv:2506.23131v1`,
`article.tex`, Appendix A), developed in
`namespace Papers.arxiv_2506_23131` on top of `Papers.arxiv_2506_23131.RelaxedDsi`.

## Main declarations

- **Exact `p = ⊤` binary solver**: `solveSubproblemTop`, `solveSubproblemTop_def`,
  `solveSubproblemTop_apply`, `norm_solveSubproblemTop`, `solveSubproblemTop_mem_lpUnitSphere`,
  `dsiSubproblemObj_solveSubproblemTop`, `isMinOn_dsiSubproblemObj_solveSubproblemTop`,
  `dsiSubproblemVal_top_eq`, `isNonconstantVec_solveSubproblemTop`.
- **Exact `p = 1` solver (Algorithm A.1) and Remark A.1 nonconstancy**: `IsSortedAbsPerm`,
  `exists_isSortedAbsPerm`, `sortedAbsExt`, `algA1GapSum`, `monotone_algA1GapSum`,
  `monotoneOn_algA1GapSum`, `algA1M0`, `algA1M1`, `algA1M1_and_algA1M0_bounds`,
  `algA1_threshold_properties`, `IsAlgA1Profile`, `algA1DefaultProfile`,
  `isAlgA1Profile_algA1DefaultProfile`, `algA1Vec`, `algA1Vec_mem_lpUnitSphere_one`,
  `isMinOn_dsiSubproblemObj_algA1Vec`, `isNonconstantVec_algA1Vec`,
  `dsiSubproblemVal_one_eq_of_one_lt_sum_abs`,
  `isMinOn_dsiSubproblemObj_of_forall_card_mul_mem_setSgn`,
  `dsiSubproblemVal_one_eq_of_sum_abs_le_one`, `exists_apply_algA1Vec_eq_zero_of_algA1M0_lt_card`,
  `algA1_fin_witnesses`, `exists_nonbinary_algA1Vec_subdiff_directedPath3`.

## Source correspondence

- `article.tex`:
  - Appendix A, Algorithm A.1 (`\label{alg: exact solution}`,
    lines 1223–1247) and Remark A.1 (`\label{remark: nonconstant}`, lines 1250–1270): Sections 1–2
    below.

## Formalization Notes

- `article.tex`, Section 3.2, Theorem 3.5 proof (line 978,
  `arXiv:2506.23131v1`): claims Algorithm A.1 (`p = 1`) must output binary solutions
  `x^* / ‖x^*‖_∞ ∈ {-1, 1}^n`; in fact, when `algA1M0 s π < Fintype.card V`, Algorithm A.1 outputs
  vectors with zero coordinates (`exists_nonbinary_algA1Vec_subdiff_directedPath3`), unlike `p = ⊤`
  (`solveSubproblemTop`).
-/

public section

open Filter Set Matrix Optimization
open scoped BigOperators Topology

namespace Papers.arxiv_2506_23131

/-! ### 1. Exact binary solver for `p = ⊤` -/

section TopSolver

/-- Exact `p = ⊤` binary minimizer `solveSubproblemTop s i = posSign (s i)` of
`dsiSubproblemObj s` over `lpUnitSphere ⊤ V`. -/
noncomputable def solveSubproblemTop {V : Type*} (s : V → ℝ) (i : V) : ℝ := posSign (s i)

theorem solveSubproblemTop_def {V : Type*} (s : V → ℝ) :
    solveSubproblemTop s = fun i ↦ posSign (s i) := by rfl
@[simp, grind =] theorem solveSubproblemTop_apply {V : Type*} (s : V → ℝ) (i : V) :
    solveSubproblemTop s i = posSign (s i) := by rfl
theorem abs_solveSubproblemTop {V : Type*} (s : V → ℝ) (i : V) :
    |solveSubproblemTop s i| = 1 := by
  rw [solveSubproblemTop_apply]; exact abs_posSign (s i)

variable {V : Type*} [Fintype V] [Nonempty V]

/-- On any nonempty finite vertex set `V`, `solveSubproblemTop s` has unit sup-norm. -/
@[simp] theorem norm_solveSubproblemTop (s : V → ℝ) : ‖solveSubproblemTop s‖ = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_solveSubproblemTop]
  · simpa only [Real.norm_eq_abs, abs_solveSubproblemTop] using
      norm_le_pi_norm (solveSubproblemTop s) i₀

/-- `solveSubproblemTop s` always belongs to `lpUnitSphere ⊤ V`. -/
theorem solveSubproblemTop_mem_lpUnitSphere (s : V → ℝ) :
    solveSubproblemTop s ∈ lpUnitSphere ⊤ V := by
  rw [mem_lpUnitSphere_top_iff, norm_solveSubproblemTop]

/-- Objective evaluation `dsiSubproblemObj s (solveSubproblemTop s) = 1 - ∑ i, |s i|`. -/
theorem dsiSubproblemObj_solveSubproblemTop (s : V → ℝ) :
    dsiSubproblemObj s (solveSubproblemTop s) = 1 - ∑ i, |s i| := by
  rw [dsiSubproblemObj_apply, norm_solveSubproblemTop, dotProduct]
  simp only [solveSubproblemTop_apply, posSign_mul_self]

/-- Exact global optimality of `solveSubproblemTop s` on `lpUnitSphere ⊤ V`. -/
theorem isMinOn_dsiSubproblemObj_solveSubproblemTop (s : V → ℝ) :
    IsMinOn (dsiSubproblemObj s) (lpUnitSphere ⊤ V) (solveSubproblemTop s) := fun y hy ↦ by
  change dsiSubproblemObj s (solveSubproblemTop s) ≤ dsiSubproblemObj s y
  rw [dsiSubproblemObj_solveSubproblemTop]
  simpa only [mem_lpUnitSphere_top_iff.mp hy, one_mul] using
    dsiSubproblemObj_ge_mul_one_sub_sum_abs s y

/-- Closed-form optimal value `dsiSubproblemVal ⊤ s = 1 - ∑ i, |s i|` for `p = ⊤`. -/
theorem dsiSubproblemVal_top_eq (s : V → ℝ) : dsiSubproblemVal ⊤ s = 1 - ∑ i, |s i| :=
  (IsMinOn.dsiSubproblemObj_eq_dsiSubproblemVal (isMinOn_dsiSubproblemObj_solveSubproblemTop s)
    (solveSubproblemTop_mem_lpUnitSphere s)).symm.trans (dsiSubproblemObj_solveSubproblemTop s)

/-- Under `digraphVol W Finset.univ ≠ 0`, `s ∈ vecSubdiff (dinkelbachQ W r) x`, and
`1 < ∑ i, |s i|`, the closed-form `p = ⊤` minimizer `solveSubproblemTop s` is nonconstant. -/
theorem isNonconstantVec_solveSubproblemTop {W : Matrix V V ℝ}
    (hvol : digraphVol W Finset.univ ≠ 0) {r : ℝ} {x s : V → ℝ}
    (hs : s ∈ vecSubdiff (dinkelbachQ W r) x) (hs1 : 1 < ∑ i, |s i|) :
    IsNonconstantVec (solveSubproblemTop s) :=
  isNonconstantVec_of_isMinOn_of_one_lt_sum_abs (p := ⊤) hvol hs hs1
    (solveSubproblemTop_mem_lpUnitSphere s) (isMinOn_dsiSubproblemObj_solveSubproblemTop s)

end TopSolver

/-! ### 2. Exact `p = 1` solver (Appendix A, Algorithm A.1) -/

section L1Solver
section SortingAndDefs
variable {V : Type*} [Fintype V]

/-- Predicate asserting that `π : Fin (Fintype.card V) ≃ V` enumerates `|s|` in nonincreasing
order: `Antitone fun j ↦ |s (π j)|`. -/
def IsSortedAbsPerm (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V) : Prop :=
  Antitone fun j : Fin (Fintype.card V) ↦ |s (π j)|

theorem isSortedAbsPerm_def (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V) :
    IsSortedAbsPerm s π = Antitone fun j : Fin (Fintype.card V) ↦ |s (π j)| := by rfl
@[simp, grind =] theorem isSortedAbsPerm_iff {s : V → ℝ} {π : Fin (Fintype.card V) ≃ V} :
    IsSortedAbsPerm s π ↔ Antitone fun j : Fin (Fintype.card V) ↦ |s (π j)| := by rfl

/-- Every `s : V → ℝ` on a finite vertex set `V` admits a nonincreasing magnitude permutation
`IsSortedAbsPerm s π`. -/
theorem exists_isSortedAbsPerm (s : V → ℝ) :
    ∃ π : Fin (Fintype.card V) ≃ V, IsSortedAbsPerm s π := by
  let e := (Fintype.equivFin V).symm
  exact ⟨(Tuple.sortDesc fun j ↦ |s (e j)|).trans e,
    isSortedAbsPerm_iff.mpr (Tuple.antitone_sortDesc fun j ↦ |s (e j)|)⟩

/-- Zero-extended sorted magnitude sequence: `|s (π ⟨m, hm⟩)|` for `m < Fintype.card V` and `0`
for `Fintype.card V ≤ m` (matching `|s_{n + 1}| = 0`). -/
def sortedAbsExt (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V) (m : ℕ) : ℝ :=
  if hm : m < Fintype.card V then |s (π ⟨m, hm⟩)| else 0

theorem sortedAbsExt_def (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V) (m : ℕ) :
    sortedAbsExt s π m = if hm : m < Fintype.card V then |s (π ⟨m, hm⟩)| else 0 := by rfl
@[simp, grind =] theorem sortedAbsExt_coe (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V)
    (j : Fin (Fintype.card V)) : sortedAbsExt s π j.val = |s (π j)| := by
  simp [sortedAbsExt_def, j.isLt]
theorem sortedAbsExt_of_ge (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V) {m : ℕ}
    (hm : Fintype.card V ≤ m) : sortedAbsExt s π m = 0 := by simp [sortedAbsExt_def, not_lt.mpr hm]
@[simp, grind =] theorem sortedAbsExt_card (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V) :
    sortedAbsExt s π (Fintype.card V) = 0 := sortedAbsExt_of_ge s π le_rfl
theorem sortedAbsExt_nonneg (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V) (m : ℕ) :
    0 ≤ sortedAbsExt s π m := by rw [sortedAbsExt_def]; split_ifs <;> positivity

/-- Under `IsSortedAbsPerm s π`, `sortedAbsExt s π` is `Antitone` on all of `ℕ`. -/
theorem antitone_sortedAbsExt {s : V → ℝ} {π : Fin (Fintype.card V) ≃ V}
    (hπ : IsSortedAbsPerm s π) : Antitone (sortedAbsExt s π) := fun a b hab ↦ by
  by_cases hb : b < Fintype.card V
  · have ha : a < Fintype.card V := lt_of_le_of_lt hab hb
    simp only [sortedAbsExt_def, ha, hb, ↓reduceDIte]
    exact isSortedAbsPerm_iff.mp hπ (Fin.mk_le_mk.mpr hab)
  · rw [sortedAbsExt_of_ge s π (not_lt.mp hb)]; exact sortedAbsExt_nonneg s π a

/-- Summing `sortedAbsExt s π` over `Finset.range (Fintype.card V)` recovers `∑ i, |s i|`. -/
theorem sum_range_sortedAbsExt_card (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V) :
    (∑ j ∈ Finset.range (Fintype.card V), sortedAbsExt s π j) = ∑ i, |s i| := by
  rw [← Fin.sum_univ_eq_sum_range]; simp_rw [sortedAbsExt_coe]; exact Equiv.sum_comp π fun i ↦ |s i|

/-- Cumulative sorted gap sum `A_m = ∑_{j < m} (sortedAbsExt s π j - sortedAbsExt s π m)`. -/
def algA1GapSum (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, (sortedAbsExt s π j - sortedAbsExt s π m)

theorem algA1GapSum_def (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V) (m : ℕ) :
    algA1GapSum s π m = ∑ j ∈ Finset.range m, (sortedAbsExt s π j - sortedAbsExt s π m) := by rfl

/-- Expanded formula for `algA1GapSum` as prefix sum minus `m * sortedAbsExt s π m`. -/
theorem algA1GapSum_eq_sum_sub_mul (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V) (m : ℕ) :
    algA1GapSum s π m =
      (∑ j ∈ Finset.range m, sortedAbsExt s π j) - (m : ℝ) * sortedAbsExt s π m := by
  rw [algA1GapSum_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

@[simp, grind =] theorem algA1GapSum_zero (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V) :
    algA1GapSum s π 0 = 0 := by simp [algA1GapSum_def]

/-- At `m = Fintype.card V`, `algA1GapSum s π (Fintype.card V) = ∑ i, |s i|`. -/
theorem algA1GapSum_card (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V) :
    algA1GapSum s π (Fintype.card V) = ∑ i, |s i| := by
  rw [algA1GapSum_eq_sum_sub_mul, sortedAbsExt_card, mul_zero, sub_zero,
    sum_range_sortedAbsExt_card]

/-- Telescoping increment identity for `algA1GapSum`. -/
theorem algA1GapSum_succ (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V) (m : ℕ) :
    algA1GapSum s π (m + 1) - algA1GapSum s π m =
      ((m : ℝ) + 1) * (sortedAbsExt s π m - sortedAbsExt s π (m + 1)) := by
  rw [algA1GapSum_eq_sum_sub_mul, algA1GapSum_eq_sum_sub_mul, Finset.sum_range_succ]
  push_cast; ring

/-- Under `IsSortedAbsPerm s π`, `algA1GapSum s π` is `Monotone` on `ℕ`. -/
theorem monotone_algA1GapSum {s : V → ℝ} {π : Fin (Fintype.card V) ≃ V}
    (hπ : IsSortedAbsPerm s π) : Monotone (algA1GapSum s π) :=
  monotone_nat_of_le_succ fun m ↦ by
    linarith [algA1GapSum_succ s π m, mul_nonneg (by positivity : 0 ≤ (m : ℝ) + 1)
      (sub_nonneg.mpr (antitone_sortedAbsExt hπ (Nat.le_succ m)))]

/-- Monotonicity of `algA1GapSum s π` on `{m | m ≤ Fintype.card V}` under `IsSortedAbsPerm s π`. -/
theorem monotoneOn_algA1GapSum {s : V → ℝ} {π : Fin (Fintype.card V) ≃ V}
    (hπ : IsSortedAbsPerm s π) : MonotoneOn (algA1GapSum s π) (Set.Iic (Fintype.card V)) :=
  (monotone_algA1GapSum hπ).monotoneOn _

/-- Threshold index `m_0 = min {m ∈ Icc 1 n | 1 < algA1GapSum s π m}` (defaulting to
`Fintype.card V` when `∑ i, |s i| ≤ 1`). -/
noncomputable def algA1M0 (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V) : ℕ := by
  classical
  let S := (Finset.Icc 1 (Fintype.card V)).filter fun m ↦ 1 < algA1GapSum s π m
  exact if h : S.Nonempty then S.min' h else Fintype.card V

/-- Threshold index `m_1 = max {m ∈ Icc 1 n | algA1GapSum s π (m - 1) < 1}` (defaulting to `1` if
empty). -/
noncomputable def algA1M1 (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V) : ℕ := by
  classical
  let S := (Finset.Icc 1 (Fintype.card V)).filter fun m ↦ algA1GapSum s π (m - 1) < 1
  exact if h : S.Nonempty then S.max' h else 1

/-- Predicate characterizing valid profile selections `z : V → ℝ` in the `1 < ∑ i, |s i|` branch of
the exact `p = 1` subproblem solver. -/
def IsAlgA1Profile (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V) (z : V → ℝ) : Prop :=
  ∀ j : Fin (Fintype.card V),
    (j.val + 1 ≤ algA1M1 s π → z (π j) = 1) ∧ (algA1M0 s π < j.val + 1 → z (π j) = 0) ∧
    (algA1M1 s π < j.val + 1 ∧ j.val + 1 ≤ algA1M0 s π → z (π j) ∈ Set.Icc 0 1)

theorem isAlgA1Profile_def (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V) (z : V → ℝ) :
    IsAlgA1Profile s π z = ∀ j : Fin (Fintype.card V),
      (j.val + 1 ≤ algA1M1 s π → z (π j) = 1) ∧ (algA1M0 s π < j.val + 1 → z (π j) = 0) ∧
      (algA1M1 s π < j.val + 1 ∧ j.val + 1 ≤ algA1M0 s π → z (π j) ∈ Set.Icc 0 1) := by rfl

@[simp, grind =] theorem isAlgA1Profile_iff {s : V → ℝ} {π : Fin (Fintype.card V) ≃ V}
    {z : V → ℝ} : IsAlgA1Profile s π z ↔ ∀ j : Fin (Fintype.card V),
      (j.val + 1 ≤ algA1M1 s π → z (π j) = 1) ∧ (algA1M0 s π < j.val + 1 → z (π j) = 0) ∧
      (algA1M1 s π < j.val + 1 ∧ j.val + 1 ≤ algA1M0 s π → z (π j) ∈ Set.Icc 0 1) := by rfl

/-- Canonical `{0, 1}` profile `algA1DefaultProfile s π` setting `z (π j) = 1` for
`j.val + 1 ≤ algA1M1 s π` and `0` otherwise. -/
noncomputable def algA1DefaultProfile (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V) (i : V) : ℝ :=
  if (π.symm i).val + 1 ≤ algA1M1 s π then 1 else 0

theorem algA1DefaultProfile_def (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V) :
    algA1DefaultProfile s π = fun i ↦ if (π.symm i).val + 1 ≤ algA1M1 s π then 1 else 0 := by rfl
@[simp, grind =] theorem algA1DefaultProfile_apply (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V)
    (i : V) :
    algA1DefaultProfile s π i = if (π.symm i).val + 1 ≤ algA1M1 s π then 1 else 0 := by rfl

/-- Whenever `algA1M1 s π ≤ algA1M0 s π`, `algA1DefaultProfile s π` satisfies
`IsAlgA1Profile s π`. -/
theorem isAlgA1Profile_algA1DefaultProfile {s : V → ℝ} {π : Fin (Fintype.card V) ≃ V}
    (hle : algA1M1 s π ≤ algA1M0 s π) :
    IsAlgA1Profile s π (algA1DefaultProfile s π) := by
  rw [isAlgA1Profile_iff]; intro j
  simp only [algA1DefaultProfile_apply, Equiv.symm_apply_apply]
  refine ⟨fun h ↦ by simp only [h, ↓reduceIte], fun h ↦ ?_, fun ⟨h1, _⟩ ↦ ?_⟩ <;>
    have hn : ¬ j.val + 1 ≤ algA1M1 s π := by omega
  · simp only [hn, ↓reduceIte]
  · simp only [hn, ↓reduceIte]; exact ⟨le_rfl, zero_le_one⟩

/-- Normalized signed output `algA1Vec s z i = posSign (s i) * z i / ∑ k, |z k|` of the exact
`p = 1` subproblem solver. -/
noncomputable def algA1Vec (s z : V → ℝ) (i : V) : ℝ := posSign (s i) * z i / ∑ k, |z k|

theorem algA1Vec_def (s z : V → ℝ) :
    algA1Vec s z = fun i ↦ posSign (s i) * z i / ∑ k, |z k| := by rfl
@[simp, grind =] theorem algA1Vec_apply (s z : V → ℝ) (i : V) :
    algA1Vec s z i = posSign (s i) * z i / ∑ k, |z k| := by rfl

private lemma sortedAbsExt_eq_of_algA1GapSum_eq {s : V → ℝ} {π : Fin (Fintype.card V) ≃ V}
    (hπ : IsSortedAbsPerm s π) {j r : ℕ} (hjr : j ≤ r)
    (heq : algA1GapSum s π j = algA1GapSum s π r) :
    sortedAbsExt s π j = sortedAbsExt s π r := by
  induction r with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hjr; rfl
  | succ k ih =>
    rcases hjr.eq_or_lt with rfl | hlt
    · rfl
    · have hjk : j ≤ k := Nat.lt_succ_iff.mp hlt
      have hk1 := monotone_algA1GapSum hπ hjk
      have hk2 := monotone_algA1GapSum hπ (Nat.le_succ k)
      have hstep := algA1GapSum_succ s π k
      have h0 : ((k : ℝ) + 1) * (sortedAbsExt s π k - sortedAbsExt s π (k + 1)) = 0 := by linarith
      have hstep0 : sortedAbsExt s π k = sortedAbsExt s π (k + 1) :=
        sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by positivity))
      exact (ih hjk (by linarith)).trans hstep0

end SortingAndDefs

section AlgA1Optimality
variable {V : Type*} [Fintype V] [Nonempty V]

/-- Specification of `algA1M0 s π` when `1 < ∑ i, |s i|` on nonempty `V`. -/
theorem algA1M0_spec {s : V → ℝ} (π : Fin (Fintype.card V) ≃ V) (hs : 1 < ∑ i, |s i|) :
    1 ≤ algA1M0 s π ∧ algA1M0 s π ≤ Fintype.card V ∧
      1 < algA1GapSum s π (algA1M0 s π) ∧ algA1GapSum s π (algA1M0 s π - 1) ≤ 1 := by
  classical
  let S := (Finset.Icc 1 (Fintype.card V)).filter fun m ↦ 1 < algA1GapSum s π m
  have hne : S.Nonempty := ⟨Fintype.card V, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨Fintype.card_pos, le_rfl⟩, by rwa [algA1GapSum_card]⟩⟩
  have heq : algA1M0 s π = S.min' hne := by
    change (if h : S.Nonempty then S.min' h else Fintype.card V) = S.min' hne
    simp only [hne, ↓reduceDIte]
  obtain ⟨hIcc, hgt⟩ := Finset.mem_filter.mp (heq ▸ Finset.min'_mem S hne)
  obtain ⟨h1, hle_n⟩ := Finset.mem_Icc.mp hIcc
  refine ⟨h1, hle_n, hgt, ?_⟩
  rcases h1.eq_or_lt with hm0_eq | hm0_gt
  · rw [← hm0_eq]; simp
  · by_contra hnot
    have hmin_le : S.min' hne ≤ algA1M0 s π - 1 := Finset.min'_le S _
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, not_le.mp hnot⟩)
    rw [← heq] at hmin_le; omega

/-- Specification of `algA1M1 s π` on nonempty `V`. -/
theorem algA1M1_spec (s : V → ℝ) (π : Fin (Fintype.card V) ≃ V) :
    1 ≤ algA1M1 s π ∧ algA1M1 s π ≤ Fintype.card V ∧
      algA1GapSum s π (algA1M1 s π - 1) < 1 ∧
      (∀ m ∈ Finset.Icc 1 (Fintype.card V), algA1M1 s π < m → 1 ≤ algA1GapSum s π (m - 1)) := by
  classical
  let S := (Finset.Icc 1 (Fintype.card V)).filter fun m ↦ algA1GapSum s π (m - 1) < 1
  have hne : S.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, Fintype.card_pos⟩, by simp⟩⟩
  have heq : algA1M1 s π = S.max' hne := by
    change (if h : S.Nonempty then S.max' h else 1) = S.max' hne
    simp only [hne, ↓reduceDIte]
  have hmem : algA1M1 s π ∈ S := heq ▸ Finset.max'_mem S hne
  obtain ⟨hIcc, hlt⟩ := Finset.mem_filter.mp hmem
  obtain ⟨h1, hle_n⟩ := Finset.mem_Icc.mp hIcc
  refine ⟨h1, hle_n, hlt, fun m hm hgt ↦ ?_⟩
  by_contra hnot
  have hle_max : m ≤ S.max' hne := Finset.le_max' S m (Finset.mem_filter.mpr ⟨hm, not_le.mp hnot⟩)
  rw [← heq] at hle_max; omega

/-- Ordering and range bounds `1 ≤ algA1M1 s π ≤ algA1M0 s π ≤ Fintype.card V` whenever
`IsSortedAbsPerm s π` and `1 < ∑ i, |s i|`. -/
theorem algA1M1_and_algA1M0_bounds {s : V → ℝ} {π : Fin (Fintype.card V) ≃ V}
    (hπ : IsSortedAbsPerm s π) (hs : 1 < ∑ i, |s i|) :
    1 ≤ algA1M1 s π ∧ algA1M1 s π ≤ algA1M0 s π ∧ algA1M0 s π ≤ Fintype.card V := by
  obtain ⟨_, hle_n0, hgt0, _⟩ := algA1M0_spec π hs
  obtain ⟨h1_1, _, hlt1, _⟩ := algA1M1_spec s π
  refine ⟨h1_1, ?_, hle_n0⟩
  by_contra hnot
  linarith [monotone_algA1GapSum hπ (by omega : algA1M0 s π ≤ algA1M1 s π - 1)]

/-- Threshold bounds and plateau equality `|s (π j)| = μ` for `algA1M1 s π < j.val + 1 ≤ m₀`. -/
theorem algA1_threshold_properties {s : V → ℝ} {π : Fin (Fintype.card V) ≃ V}
    (hπ : IsSortedAbsPerm s π) (hs : 1 < ∑ i, |s i|) :
    let m₀ := algA1M0 s π
    let μ := ((∑ j ∈ Finset.range m₀, sortedAbsExt s π j) - 1) / (m₀ : ℝ)
    sortedAbsExt s π m₀ < μ ∧ μ ≤ sortedAbsExt s π (m₀ - 1) ∧
      (∀ j : Fin (Fintype.card V), algA1M1 s π < j.val + 1 ∧ j.val + 1 ≤ m₀ → |s (π j)| = μ) := by
  obtain ⟨hm0_pos, _, hgt0, hle_pred0⟩ := algA1M0_spec π hs
  obtain ⟨_, _, _, hm1_max⟩ := algA1M1_spec s π
  set m₀ := algA1M0 s π
  set μ := ((∑ j ∈ Finset.range m₀, sortedAbsExt s π j) - 1) / (m₀ : ℝ)
  have hm0_cast_pos : 0 < (m₀ : ℝ) := Nat.cast_pos.mpr hm0_pos
  have hgap_m0 := algA1GapSum_eq_sum_sub_mul s π m₀
  have hlt_mu : sortedAbsExt s π m₀ < μ := (lt_div_iff₀ hm0_cast_pos).mpr (by linarith)
  have hm0_succ : m₀ - 1 + 1 = m₀ := Nat.sub_add_cancel hm0_pos
  have hpred_id : algA1GapSum s π (m₀ - 1) =
      (∑ j ∈ Finset.range m₀, sortedAbsExt s π j) - (m₀ : ℝ) * sortedAbsExt s π (m₀ - 1) := by
    rw [algA1GapSum_eq_sum_sub_mul]
    have hrng : (∑ j ∈ Finset.range m₀, sortedAbsExt s π j) =
        (∑ j ∈ Finset.range (m₀ - 1), sortedAbsExt s π j) + sortedAbsExt s π (m₀ - 1) := by
      nth_rw 1 [← hm0_succ]; exact Finset.sum_range_succ _ (m₀ - 1)
    have hcast : ((m₀ - 1 : ℕ) : ℝ) + 1 = (m₀ : ℝ) := by exact_mod_cast hm0_succ
    linarith [show ((m₀ - 1 : ℕ) : ℝ) * sortedAbsExt s π (m₀ - 1) + sortedAbsExt s π (m₀ - 1) =
      (((m₀ - 1 : ℕ) : ℝ) + 1) * sortedAbsExt s π (m₀ - 1) by ring,
      congrArg (· * sortedAbsExt s π (m₀ - 1)) hcast]
  have hmu_le : μ ≤ sortedAbsExt s π (m₀ - 1) := (div_le_iff₀ hm0_cast_pos).mpr (by linarith)
  refine ⟨hlt_mu, hmu_le, fun j ⟨hj_gt, hj_le⟩ ↦ ?_⟩
  have hge1 : 1 ≤ algA1GapSum s π j.val :=
    hm1_max (j.val + 1) (Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩) hj_gt
  have hj_le_pred : j.val ≤ m₀ - 1 := by omega
  have hmono_j := monotone_algA1GapSum hπ hj_le_pred
  have hext_eq := sortedAbsExt_eq_of_algA1GapSum_eq hπ hj_le_pred (by linarith)
  have hpred_eq_mu : sortedAbsExt s π (m₀ - 1) = μ := by
    dsimp only [μ]; rw [eq_div_iff hm0_cast_pos.ne']; linarith
  rw [← sortedAbsExt_coe s π j, hext_eq, hpred_eq_mu]

private lemma sum_fin_if_lt_algA1M0_eq_one {s : V → ℝ} {π : Fin (Fintype.card V) ≃ V}
    (hs : 1 < ∑ i, |s i|) :
    let m₀ := algA1M0 s π
    let μ := ((∑ j ∈ Finset.range m₀, sortedAbsExt s π j) - 1) / (m₀ : ℝ)
    (∑ j : Fin (Fintype.card V), if j.val < m₀ then |s (π j)| - μ else 0) = 1 := by
  dsimp only
  obtain ⟨hm0_pos, hm0_le, _, _⟩ := algA1M0_spec π hs
  set m₀ := algA1M0 s π
  set μ := ((∑ j ∈ Finset.range m₀, sortedAbsExt s π j) - 1) / (m₀ : ℝ)
  have hm0_cast_pos : 0 < (m₀ : ℝ) := Nat.cast_pos.mpr hm0_pos
  let g : ℕ → ℝ := fun k ↦ if k < m₀ then sortedAbsExt s π k - μ else 0
  have h1 : (∑ j : Fin (Fintype.card V), if j.val < m₀ then |s (π j)| - μ else 0) =
      ∑ j : Fin (Fintype.card V), g j.val :=
    Finset.sum_congr rfl fun j _ ↦ by dsimp only [g]; rw [sortedAbsExt_coe]
  rw [h1, Fin.sum_univ_eq_sum_range g (Fintype.card V),
    ← Finset.sum_subset (Finset.range_mono hm0_le)]
  · have h2 : (∑ k ∈ Finset.range m₀, g k) = ∑ k ∈ Finset.range m₀, (sortedAbsExt s π k - μ) :=
      Finset.sum_congr rfl fun k hk ↦ by
        dsimp only [g]; simp only [Finset.mem_range.mp hk, ↓reduceIte]
    rw [h2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [μ]; rw [mul_div_cancel₀ _ hm0_cast_pos.ne']; ring
  · intro k _ hk_not
    dsimp only [g]; simp only [Finset.mem_range.not.mp hk_not, ↓reduceIte]

/-- Pointwise `[0, 1]` bounds, top-entry value `1`, and `1 ≤ ∑ k, |z k|` for `IsAlgA1Profile`. -/
theorem isAlgA1Profile_bounds {s : V → ℝ} {π : Fin (Fintype.card V) ≃ V} {z : V → ℝ}
    (hz : IsAlgA1Profile s π z) :
    (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ z (π ⟨0, Fintype.card_pos⟩) = 1 ∧ 1 ≤ ∑ k, |z k| := by
  obtain ⟨hm1_ge1, _, _, _⟩ := algA1M1_spec s π
  have hz' := isAlgA1Profile_iff.mp hz
  have hj_bounds : ∀ j : Fin (Fintype.card V), 0 ≤ z (π j) ∧ z (π j) ≤ 1 := fun j ↦ by
    obtain ⟨h1, h2, h3⟩ := hz' j
    by_cases hc1 : j.val + 1 ≤ algA1M1 s π
    · rw [h1 hc1]; exact ⟨zero_le_one, le_rfl⟩
    · by_cases hc2 : algA1M0 s π < j.val + 1
      · rw [h2 hc2]; exact ⟨le_rfl, zero_le_one⟩
      · exact h3 ⟨by omega, by omega⟩
  have hall : ∀ i, 0 ≤ z i ∧ z i ≤ 1 := fun i ↦ by
    simpa only [Equiv.apply_symm_apply] using hj_bounds (π.symm i)
  let j₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hz0 : z (π j₀) = 1 := (hz' j₀).1 hm1_ge1
  refine ⟨hall, hz0, ?_⟩
  calc (1 : ℝ) = |z (π j₀)| := by rw [hz0, abs_one]
    _ ≤ ∑ k, |z k| := Finset.single_le_sum (fun k _ ↦ abs_nonneg (z k)) (Finset.mem_univ _)

/-- Every valid profile `IsAlgA1Profile s π z` produces a unit-`ℓ^1` vector
`algA1Vec s z ∈ lpUnitSphere 1 V`. -/
theorem algA1Vec_mem_lpUnitSphere_one {s : V → ℝ} {π : Fin (Fintype.card V) ≃ V} {z : V → ℝ}
    (hz : IsAlgA1Profile s π z) : algA1Vec s z ∈ lpUnitSphere 1 V := by
  obtain ⟨_, _, hsum_ge1⟩ := isAlgA1Profile_bounds hz
  have hZ_pos : 0 < ∑ k, |z k| := lt_of_lt_of_le zero_lt_one hsum_ge1
  rw [mem_lpUnitSphere_one_iff]
  have hterm : ∀ i, |algA1Vec s z i| = |z i| / ∑ k, |z k| := fun i ↦ by
    rw [algA1Vec_apply, abs_div, abs_mul, abs_posSign, one_mul, abs_of_pos hZ_pos]
  simp_rw [hterm, ← Finset.sum_div, div_self hZ_pos.ne']

private lemma dsiSubproblemObj_ge_neg_mu_of_mem_lpUnitSphere_one {s : V → ℝ}
    {π : Fin (Fintype.card V) ≃ V} (hπ : IsSortedAbsPerm s π) (hs : 1 < ∑ i, |s i|)
    {y : V → ℝ} (hy : y ∈ lpUnitSphere 1 V) :
    (1 - ∑ j ∈ Finset.range (algA1M0 s π), sortedAbsExt s π j) / (algA1M0 s π : ℝ) ≤
      dsiSubproblemObj s y := by
  obtain ⟨hlt_mu, hmu_le, _⟩ := algA1_threshold_properties hπ hs
  set m₀ := algA1M0 s π
  set μ := ((∑ j ∈ Finset.range m₀, sortedAbsExt s π j) - 1) / (m₀ : ℝ)
  have hy_sum : (∑ j : Fin (Fintype.card V), |y (π j)|) = 1 :=
    (Equiv.sum_comp π fun i ↦ |y i|).trans (mem_lpUnitSphere_one_iff.mp hy)
  have hcap_sum : (∑ j : Fin (Fintype.card V), if j.val < m₀ then |s (π j)| - μ else 0) = 1 :=
    sum_fin_if_lt_algA1M0_eq_one hs
  have hdot_le : y ⬝ᵥ s ≤ μ + ‖y‖ := by
    have hterm_le : ∀ j : Fin (Fintype.card V),
        y (π j) * s (π j) ≤
          |y (π j)| * μ + ‖y‖ * (if j.val < m₀ then |s (π j)| - μ else 0) := fun j ↦ by
      have h1 : y (π j) * s (π j) ≤ |y (π j)| * μ + |y (π j)| * (|s (π j)| - μ) :=
        (mul_le_abs_mul_abs _ _).trans_eq (by ring)
      by_cases hj : j.val < m₀
      · simp only [hj, ↓reduceIte]
        have ha := antitone_sortedAbsExt hπ (by omega : j.val ≤ m₀ - 1)
        rw [sortedAbsExt_coe] at ha
        have hyj : |y (π j)| ≤ ‖y‖ :=
          by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y (π j)
        linarith [mul_le_mul_of_nonneg_right hyj (by linarith : 0 ≤ |s (π j)| - μ)]
      · simp only [hj, ↓reduceIte, mul_zero, add_zero]
        have ha := antitone_sortedAbsExt hπ (not_lt.mp hj)
        rw [sortedAbsExt_coe] at ha
        linarith [mul_nonpos_of_nonneg_of_nonpos (abs_nonneg (y (π j)))
          (by linarith : |s (π j)| - μ ≤ 0)]
    calc
      y ⬝ᵥ s = ∑ j : Fin (Fintype.card V), y (π j) * s (π j) :=
        (Equiv.sum_comp π fun i ↦ y i * s i).symm
      _ ≤ ∑ j : Fin (Fintype.card V),
            (|y (π j)| * μ + ‖y‖ * (if j.val < m₀ then |s (π j)| - μ else 0)) :=
          Finset.sum_le_sum fun j _ ↦ hterm_le j
      _ = (∑ j : Fin (Fintype.card V), |y (π j)|) * μ +
            ‖y‖ * ∑ j : Fin (Fintype.card V), (if j.val < m₀ then |s (π j)| - μ else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = μ + ‖y‖ := by rw [hy_sum, hcap_sum, one_mul, mul_one]
  rw [show (1 - ∑ j ∈ Finset.range m₀, sortedAbsExt s π j) / (m₀ : ℝ) = -μ by dsimp [μ]; ring,
    dsiSubproblemObj_apply]
  linarith

/-- Objective evaluation of `algA1Vec s z` for any valid profile `IsAlgA1Profile s π z` when
`1 < ∑ i, |s i|`. -/
theorem dsiSubproblemObj_algA1Vec_eq {s : V → ℝ} {π : Fin (Fintype.card V) ≃ V} {z : V → ℝ}
    (hπ : IsSortedAbsPerm s π) (hs : 1 < ∑ i, |s i|) (hz : IsAlgA1Profile s π z) :
    dsiSubproblemObj s (algA1Vec s z) =
      (1 - ∑ j ∈ Finset.range (algA1M0 s π), sortedAbsExt s π j) / (algA1M0 s π : ℝ) := by
  obtain ⟨_, hm1_le_m0, _⟩ := algA1M1_and_algA1M0_bounds hπ hs
  obtain ⟨_, _, hmid_eq⟩ := algA1_threshold_properties hπ hs
  obtain ⟨hz_Icc, hz0, hsum_ge1⟩ := isAlgA1Profile_bounds hz
  have hz' := isAlgA1Profile_iff.mp hz
  set m₀ := algA1M0 s π
  set μ := ((∑ j ∈ Finset.range m₀, sortedAbsExt s π j) - 1) / (m₀ : ℝ)
  set Z := ∑ k, |z k|
  have hZ_pos : 0 < Z := lt_of_lt_of_le zero_lt_one hsum_ge1
  have hZ_eq_sum : Z = ∑ j : Fin (Fintype.card V), z (π j) :=
    (Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (hz_Icc k).1).trans (Equiv.sum_comp π z).symm
  have hnorm : ‖algA1Vec s z‖ = 1 / Z := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_) ?_
    · rw [Real.norm_eq_abs, algA1Vec_apply, abs_div, abs_mul, abs_posSign, one_mul,
        abs_of_nonneg (hz_Icc i).1, abs_of_pos hZ_pos]
      exact div_le_div_of_nonneg_right (hz_Icc i).2 hZ_pos.le
    · let j₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
      have hj₀_abs : |algA1Vec s z (π j₀)| = 1 / Z := by
        rw [algA1Vec_apply, abs_div, abs_mul, abs_posSign, one_mul, hz0, abs_one,
          abs_of_pos hZ_pos]
      simpa only [Real.norm_eq_abs, hj₀_abs] using norm_le_pi_norm (algA1Vec s z) (π j₀)
  have hdot_Z : (algA1Vec s z ⬝ᵥ s) = (∑ j : Fin (Fintype.card V), z (π j) * |s (π j)|) / Z := by
    rw [dotProduct, eq_div_iff hZ_pos.ne', Finset.sum_mul,
      Equiv.sum_comp π fun i ↦ z i * |s i|]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [algA1Vec_apply, show posSign (s i) * z i / Z * s i * Z =
      z i * (posSign (s i) * s i) by field_simp [hZ_pos.ne'], posSign_mul_self]
  have hterm_id : ∀ j : Fin (Fintype.card V),
      z (π j) * (|s (π j)| - μ) = if j.val < m₀ then |s (π j)| - μ else 0 := fun j ↦ by
    obtain ⟨hz1, hz2, _⟩ := hz' j
    by_cases hc1 : j.val + 1 ≤ algA1M1 s π
    · have hj_lt : j.val < m₀ := by omega
      rw [hz1 hc1, one_mul]; simp only [hj_lt, ↓reduceIte]
    · by_cases hc2 : m₀ < j.val + 1
      · have hj_nlt : ¬ j.val < m₀ := by omega
        rw [hz2 hc2, zero_mul]; simp only [hj_nlt, ↓reduceIte]
      · have hj_lt : j.val < m₀ := by omega
        rw [hmid_eq j ⟨by omega, by omega⟩, sub_self, mul_zero]; simp only [hj_lt, ↓reduceIte]
  have hsum_diff : (∑ j : Fin (Fintype.card V), z (π j) * (|s (π j)| - μ)) = 1 := by
    simp_rw [hterm_id]; exact sum_fin_if_lt_algA1M0_eq_one hs
  have hnum_eq : (∑ j : Fin (Fintype.card V), z (π j) * |s (π j)|) = μ * Z + 1 := by
    have hlin : (∑ j : Fin (Fintype.card V), z (π j) * (|s (π j)| - μ)) =
        (∑ j : Fin (Fintype.card V), z (π j) * |s (π j)|) - μ * Z := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hZ_eq_sum]; ring
    linarith
  rw [dsiSubproblemObj_apply, hnorm, hdot_Z, hnum_eq,
    show (1 - ∑ j ∈ Finset.range m₀, sortedAbsExt s π j) / (m₀ : ℝ) = -μ by dsimp [μ]; ring]
  field_simp [hZ_pos.ne']; ring

/-- Exact optimality of `algA1Vec` in the `1 < ∑ i, |s i|` branch: for every sorting permutation
`IsSortedAbsPerm s π` and every valid profile `IsAlgA1Profile s π z`, `algA1Vec s z` globally
minimizes `dsiSubproblemObj s` over `lpUnitSphere 1 V`. -/
theorem isMinOn_dsiSubproblemObj_algA1Vec {s : V → ℝ} {π : Fin (Fintype.card V) ≃ V} {z : V → ℝ}
    (hπ : IsSortedAbsPerm s π) (hs : 1 < ∑ i, |s i|) (hz : IsAlgA1Profile s π z) :
    IsMinOn (dsiSubproblemObj s) (lpUnitSphere 1 V) (algA1Vec s z) := fun y hy ↦ by
  change dsiSubproblemObj s (algA1Vec s z) ≤ dsiSubproblemObj s y
  rw [dsiSubproblemObj_algA1Vec_eq hπ hs hz]
  exact dsiSubproblemObj_ge_neg_mu_of_mem_lpUnitSphere_one hπ hs hy

/-- Under `digraphVol W Finset.univ ≠ 0`, `s ∈ vecSubdiff (dinkelbachQ W r) x`, and
`1 < ∑ i, |s i|`, every valid `p = 1` output `algA1Vec s z` (`IsSortedAbsPerm s π`,
`IsAlgA1Profile s π z`) is nonconstant. -/
theorem isNonconstantVec_algA1Vec {W : Matrix V V ℝ} (hvol : digraphVol W Finset.univ ≠ 0)
    {r : ℝ} {x s : V → ℝ} (hs : s ∈ vecSubdiff (dinkelbachQ W r) x)
    {π : Fin (Fintype.card V) ≃ V} (hπ : IsSortedAbsPerm s π) (hs1 : 1 < ∑ i, |s i|)
    {z : V → ℝ} (hz : IsAlgA1Profile s π z) :
    IsNonconstantVec (algA1Vec s z) :=
  isNonconstantVec_of_isMinOn_of_one_lt_sum_abs (p := 1) hvol hs hs1
    (algA1Vec_mem_lpUnitSphere_one hz) (isMinOn_dsiSubproblemObj_algA1Vec hπ hs1 hz)

/-- Closed-form optimal value of the `p = 1` subproblem when `1 < ∑ i, |s i|` via
`algA1M0 s π` and `sortedAbsExt s π`. -/
theorem dsiSubproblemVal_one_eq_of_one_lt_sum_abs {s : V → ℝ} {π : Fin (Fintype.card V) ≃ V}
    (hπ : IsSortedAbsPerm s π) (hs : 1 < ∑ i, |s i|) :
    dsiSubproblemVal 1 s =
      (1 - ∑ j ∈ Finset.range (algA1M0 s π), sortedAbsExt s π j) / (algA1M0 s π : ℝ) := by
  have hz := isAlgA1Profile_algA1DefaultProfile (algA1M1_and_algA1M0_bounds hπ hs).2.1
  exact (IsMinOn.dsiSubproblemObj_eq_dsiSubproblemVal
    (isMinOn_dsiSubproblemObj_algA1Vec hπ hs hz)
    (algA1Vec_mem_lpUnitSphere_one hz)).symm.trans (dsiSubproblemObj_algA1Vec_eq hπ hs hz)

/-- Exact optimality in the `∑ i, |s i| ≤ 1` branch (`x ∈ sgn(s) / n`): for every
`x ∈ lpUnitSphere 1 V` satisfying `∀ i, (Fintype.card V : ℝ) * x i ∈ setSgn (s i)`, `x` globally
minimizes `dsiSubproblemObj s` over `lpUnitSphere 1 V` with objective value
`(1 - ∑ i, |s i|) / (Fintype.card V : ℝ)`. -/
theorem isMinOn_dsiSubproblemObj_of_forall_card_mul_mem_setSgn {s x : V → ℝ}
    (hs : ∑ i, |s i| ≤ 1) (hx : x ∈ lpUnitSphere 1 V)
    (hsgn : ∀ i, (Fintype.card V : ℝ) * x i ∈ setSgn (s i)) :
    dsiSubproblemObj s x = (1 - ∑ i, |s i|) / (Fintype.card V : ℝ) ∧
      IsMinOn (dsiSubproblemObj s) (lpUnitSphere 1 V) x := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hnorm_ge : ∀ y ∈ lpUnitSphere 1 V, 1 / n ≤ ‖y‖ := fun y hy ↦ by
    rw [div_le_iff₀ hn_pos]
    have hle : (∑ i, |y i|) ≤ ∑ _i : V, ‖y‖ :=
      Finset.sum_le_sum fun i _ ↦ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i
    rw [mem_lpUnitSphere_one_iff.mp hy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_comm] at hle
    exact hle
  have hx_norm : ‖x‖ = 1 / n := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_) (hnorm_ge x hx)
    have hi := abs_le_one_of_mem_setSgn (hsgn i)
    rw [abs_mul, abs_of_pos hn_pos] at hi
    rwa [Real.norm_eq_abs, le_div_iff₀ hn_pos, mul_comm]
  have hx_dot : x ⬝ᵥ s = (∑ i, |s i|) / n := by
    rw [dotProduct, eq_div_iff hn_pos.ne', Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      linarith [mul_eq_abs_of_mem_setSgn (hsgn i),
        show x i * s i * n = (n * x i) * s i by ring]
  have hx_obj : dsiSubproblemObj s x = (1 - ∑ i, |s i|) / n := by
    rw [dsiSubproblemObj_apply, hx_norm, hx_dot, sub_div]
  refine ⟨hx_obj, fun y hy ↦ ?_⟩
  change dsiSubproblemObj s x ≤ dsiSubproblemObj s y
  rw [hx_obj]
  linarith [mul_le_mul_of_nonneg_right (hnorm_ge y hy) (sub_nonneg.mpr hs),
    dsiSubproblemObj_ge_mul_one_sub_sum_abs s y,
    show 1 / n * (1 - ∑ i, |s i|) = (1 - ∑ i, |s i|) / n by ring]

/-- Closed-form optimal value `dsiSubproblemVal 1 s = (1 - ∑ i, |s i|) / (Fintype.card V : ℝ)` of
the `p = 1` subproblem when `∑ i, |s i| ≤ 1`, attained by
`fun i ↦ posSign (s i) / (Fintype.card V : ℝ)`. -/
theorem dsiSubproblemVal_one_eq_of_sum_abs_le_one {s : V → ℝ} (hs : ∑ i, |s i| ≤ 1) :
    (fun i ↦ posSign (s i) / (Fintype.card V : ℝ)) ∈ lpUnitSphere 1 V ∧
      IsMinOn (dsiSubproblemObj s) (lpUnitSphere 1 V)
        (fun i ↦ posSign (s i) / (Fintype.card V : ℝ)) ∧
      dsiSubproblemVal 1 s = (1 - ∑ i, |s i|) / (Fintype.card V : ℝ) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let x₀ : V → ℝ := fun i ↦ posSign (s i) / n
  have hx₀_mem : x₀ ∈ lpUnitSphere 1 V := by
    rw [mem_lpUnitSphere_one_iff]
    have hterm : ∀ i, |x₀ i| = 1 / n := fun i ↦ by
      dsimp only [x₀]; rw [abs_div, abs_posSign, abs_of_pos hn_pos]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hn_pos.ne'
  have hx₀_sgn : ∀ i, n * x₀ i ∈ setSgn (s i) := fun i ↦ by
    dsimp only [x₀]; rw [mul_div_cancel₀ _ hn_pos.ne']; exact posSign_mem_setSgn (s i)
  obtain ⟨hobj, hmin⟩ := isMinOn_dsiSubproblemObj_of_forall_card_mul_mem_setSgn hs hx₀_mem hx₀_sgn
  exact ⟨hx₀_mem, hmin,
    (IsMinOn.dsiSubproblemObj_eq_dsiSubproblemVal hmin hx₀_mem).symm.trans hobj⟩

/-- Whenever `algA1M0 s π < Fintype.card V`, every profile `IsAlgA1Profile s π z` produces an
output `algA1Vec s z` with a vanishing coordinate (`algA1Vec s z i = 0`), hence failing to be
binary (`¬ ∀ i, |algA1Vec s z i| = ‖algA1Vec s z‖`). -/
theorem exists_apply_algA1Vec_eq_zero_of_algA1M0_lt_card {s : V → ℝ}
    {π : Fin (Fintype.card V) ≃ V} {z : V → ℝ} (hlt : algA1M0 s π < Fintype.card V)
    (hz : IsAlgA1Profile s π z) :
    (∃ i, algA1Vec s z i = 0) ∧ ¬ (∀ i, |algA1Vec s z i| = ‖algA1Vec s z‖) := by
  have hc_pos : 0 < Fintype.card V := Fintype.card_pos
  let jLast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt hc_pos zero_lt_one⟩
  have hz_zero : z (π jLast) = 0 :=
    ((isAlgA1Profile_iff.mp hz) jLast).2.1 (by dsimp only [jLast]; omega)
  have hvec_zero : algA1Vec s z (π jLast) = 0 := by
    rw [algA1Vec_apply, hz_zero, mul_zero, zero_div]
  refine ⟨⟨π jLast, hvec_zero⟩, fun hall ↦ ?_⟩
  have hpos := norm_pos_of_mem_lpUnitSphere (algA1Vec_mem_lpUnitSphere_one hz)
  have hlast := hall (π jLast)
  rw [hvec_zero, abs_zero] at hlast; linarith

end AlgA1Optimality

section Witnesses

private lemma isSortedAbsPerm_fin3_of_ge {s : Fin 3 → ℝ}
    (h01 : |s ⟨1, by decide⟩| ≤ |s ⟨0, by decide⟩|)
    (h12 : |s ⟨2, by decide⟩| ≤ |s ⟨1, by decide⟩|) :
    IsSortedAbsPerm s (finCongr (Fintype.card_fin 3)) := fun i j hij ↦ by
  suffices ∀ a b : Fin 3, a ≤ b → |s b| ≤ |s a| from this _ _ hij
  intro a b hab
  fin_cases a <;> fin_cases b <;> dsimp only <;>
    first | (exfalso; revert hab; decide) | exact le_rfl | linarith

private lemma sortedAbsExt_fin3 (s : Fin 3 → ℝ) :
    sortedAbsExt s (finCongr (Fintype.card_fin 3)) 0 = |s 0| ∧
      sortedAbsExt s (finCongr (Fintype.card_fin 3)) 1 = |s 1| ∧
      sortedAbsExt s (finCongr (Fintype.card_fin 3)) 2 = |s 2| := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [sortedAbsExt_def]
  · simp only [show 0 < Fintype.card (Fin 3) by simp, ↓reduceDIte]; rfl
  · simp only [show 1 < Fintype.card (Fin 3) by simp, ↓reduceDIte]; rfl
  · simp only [show 2 < Fintype.card (Fin 3) by simp, ↓reduceDIte]; rfl

/-- Positive and negative witnesses for `IsSortedAbsPerm` and `IsAlgA1Profile` on `Fin 2` and
`Fin 3`, including `algA1M0 ![2, 0, 0] (finCongr (Fintype.card_fin 3)) = 1 < 3`. -/
theorem algA1_fin_witnesses :
    (IsSortedAbsPerm (![(0 : ℝ), 1]) ((finCongr (Fintype.card_fin 2)).trans (Equiv.swap 0 1)) ∧
      ¬ IsSortedAbsPerm (![(0 : ℝ), 1]) (finCongr (Fintype.card_fin 2))) ∧
    (algA1M0 (![(2 : ℝ), 0, 0]) (finCongr (Fintype.card_fin 3)) = 1 ∧
      IsAlgA1Profile (![(2 : ℝ), 0, 0]) (finCongr (Fintype.card_fin 3))
        (algA1DefaultProfile (![(2 : ℝ), 0, 0]) (finCongr (Fintype.card_fin 3))) ∧
      ¬ IsAlgA1Profile (![(2 : ℝ), 0, 0]) (finCongr (Fintype.card_fin 3)) (fun _ ↦ 2)) := by
  let π₃ := finCongr (Fintype.card_fin 3)
  let s₃ : Fin 3 → ℝ := ![(2 : ℝ), 0, 0]
  have hπ₃ : IsSortedAbsPerm s₃ π₃ := isSortedAbsPerm_fin3_of_ge (by norm_num [s₃])
    (by norm_num [s₃])
  have hs₃ : 1 < ∑ i : Fin 3, |s₃ i| := by rw [Fin.sum_univ_three]; norm_num [s₃]
  refine ⟨⟨isSortedAbsPerm_iff.mpr fun i j hij ↦ ?_, fun hbad ↦ ?_⟩, ?_,
    isAlgA1Profile_algA1DefaultProfile (algA1M1_and_algA1M0_bounds hπ₃ hs₃).2.1, fun hbad ↦ ?_⟩
  · suffices ∀ a b : Fin 2, a ≤ b →
        |(![(0 : ℝ), 1] : Fin 2 → ℝ) (Equiv.swap 0 1 b)| ≤
          |(![(0 : ℝ), 1] : Fin 2 → ℝ) (Equiv.swap 0 1 a)| from this _ _ hij
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | (exfalso; revert hab; decide) | norm_num
  · have h01 := isSortedAbsPerm_iff.mp hbad
      (show (⟨0, by simp⟩ : Fin (Fintype.card (Fin 2))) ≤ ⟨1, by simp⟩ by decide)
    change |(![(0 : ℝ), 1] : Fin 2 → ℝ) 1| ≤ |(![(0 : ℝ), 1] : Fin 2 → ℝ) 0| at h01
    norm_num at h01
  · obtain ⟨hm0_ge1, _, _, hpred_le⟩ := algA1M0_spec π₃ hs₃
    obtain ⟨he0, he1, _⟩ := sortedAbsExt_fin3 s₃
    have hgap1 : algA1GapSum s₃ π₃ 1 = 2 := by
      rw [algA1GapSum_def, Finset.sum_range_one, he0, he1]; norm_num [s₃]
    by_contra hne1
    change ¬ algA1M0 s₃ π₃ = 1 at hne1
    linarith [monotone_algA1GapSum hπ₃ (by omega : 1 ≤ algA1M0 s₃ π₃ - 1)]
  · obtain ⟨hm1_ge1, _, _, _⟩ := algA1M1_spec s₃ π₃
    have h0 := ((isAlgA1Profile_iff.mp hbad) ⟨0, by simp⟩).1 hm1_ge1
    norm_num at h0

/-- Counterexample to binary-output preservation for `p = 1` on `directedPath3` (`Fin 3`): at the
nonconstant iterate `x = indVec {0} = ![1, 0, 0]` (`dsiRatio directedPath3 x = 1`), the actual DSI
subgradient
`s = ![1, -1, 0] ∈ vecSubdiff (dinkelbachQ directedPath3 (dsiRatio directedPath3 x)) x`
satisfies `1 < ∑ i, |s i|` and `algA1M0 s (finCongr (Fintype.card_fin 3)) = 2 < 3`, so for every
valid profile `IsAlgA1Profile s (finCongr (Fintype.card_fin 3)) z`, `algA1Vec s z 2 = 0` and
`¬ ∀ i, |algA1Vec s z i| = ‖algA1Vec s z‖`. -/
theorem exists_nonbinary_algA1Vec_subdiff_directedPath3 :
    ∃ (x s : Fin 3 → ℝ),
      IsNonconstantVec x ∧
      s ∈ vecSubdiff (dinkelbachQ directedPath3 (dsiRatio directedPath3 x)) x ∧
      1 < ∑ i, |s i| ∧ IsSortedAbsPerm s (finCongr (Fintype.card_fin 3)) ∧
      algA1M0 s (finCongr (Fintype.card_fin 3)) = 2 ∧
      ∀ z, IsAlgA1Profile s (finCongr (Fintype.card_fin 3)) z →
        algA1Vec s z 2 = 0 ∧ ¬ (∀ i, |algA1Vec s z i| = ‖algA1Vec s z‖) := by
  let x : Fin 3 → ℝ := indVec ({0} : Finset (Fin 3))
  let s : Fin 3 → ℝ := ![(1 : ℝ), -1, 0]
  let π₃ := finCongr (Fintype.card_fin 3)
  have hx := isNonconstantVec_indVec_iff.mpr
    (mem_properBipartitions_iff.mpr ⟨Finset.singleton_nonempty (0 : Fin 3), by decide⟩)
  have hdeg : totalDegree directedPath3 0 = 1 ∧ totalDegree directedPath3 1 = 2 ∧
      totalDegree directedPath3 2 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (rw [totalDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_three, Fin.sum_univ_three];
       norm_num [directedPath3_apply])
  have hvol : digraphVol directedPath3 Finset.univ = 4 := by
    rw [digraphVol_def, Fin.sum_univ_three, hdeg.1, hdeg.2.1, hdeg.2.2]; norm_num
  have hN : weightedMedianDev directedPath3 x = 1 := by
    rw [weightedMedianDev_indVec directedPath3_properties.1]
    have h1 : digraphVol directedPath3 {0} = 1 := by rw [digraphVol_singleton, hdeg.1]
    have h2 : digraphVol directedPath3 ({0} : Finset (Fin 3))ᶜ = 3 := by
      linarith [digraphVol_add_digraphVol_compl directedPath3 ({0} : Finset (Fin 3))]
    rw [h1, h2]; norm_num
  have hr : dsiRatio directedPath3 x = 1 := by
    rw [dsiRatio_def, dsiNumerator_indVec_ne_minDirCut_directedPath3.2.2.1, hN, div_one]
  have hs : s ∈ vecSubdiff (dinkelbachQ directedPath3 (dsiRatio directedPath3 x)) x := by
    rw [mem_vecSubdiff_dinkelbachQ_iff_homog]
    refine ⟨?_, fun y ↦ ?_⟩
    · rw [dinkelbachQ_dsiRatio (by linarith) (by linarith), dotProduct, Fin.sum_univ_three]
      have hx0_norm : ‖x 0‖ = 1 := by simp [x]
      have hnx : ‖x‖ = 1 := le_antisymm
        ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> simp [x])
        (hx0_norm ▸ norm_le_pi_norm x 0)
      rw [hnx]; norm_num [x, s]
    · rw [hr, dinkelbachQ_def, hvol, dotProduct, Fin.sum_univ_three]
      have he : y 0 - y 2 ≤ edgeSumAbs directedPath3 y := by
        rw [edgeSumAbs_def, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
          Fin.sum_univ_three]
        simp only [directedPath3_apply]; norm_num
        linarith [le_abs_self (y 0 + y 1), neg_le_abs (y 1 + y 2)]
      have hj : y 0 - y 2 ≤ absNetImbalance directedPath3 y := by
        rw [absNetImbalance_def, netImbalance_eq_sum_mul_sub, Fin.sum_univ_three,
          Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [directedPath3_apply]; norm_num; linarith [le_abs_self (y 0 - y 2)]
      obtain ⟨α, _, hα⟩ := exists_eq_weightedMedianDev directedPath3_properties.1 y
      have hn : y 0 - 2 * y 1 + y 2 ≤ weightedMedianDev directedPath3 y := by
        rw [← hα, Fin.sum_univ_three, hdeg.1, hdeg.2.1, hdeg.2.2]
        linarith [le_abs_self (y 0 - α), neg_le_abs (y 1 - α), le_abs_self (y 2 - α)]
      simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  have hsum : 1 < ∑ i : Fin 3, |s i| := by rw [Fin.sum_univ_three]; norm_num [s]
  have hπ : IsSortedAbsPerm s π₃ := isSortedAbsPerm_fin3_of_ge (by norm_num [s]) (by norm_num [s])
  have hm0 : algA1M0 s π₃ = 2 := by
    obtain ⟨hm0_ge1, _, hgt0, hpred_le⟩ := algA1M0_spec π₃ hsum
    obtain ⟨hs0, hs1, hs2⟩ := sortedAbsExt_fin3 s
    have hgap1 : algA1GapSum s π₃ 1 = 0 := by
      rw [algA1GapSum_def, Finset.sum_range_one, hs0, hs1]; norm_num [s]
    have hgap2 : algA1GapSum s π₃ 2 = 2 := by
      rw [algA1GapSum_def, Finset.sum_range_succ, Finset.sum_range_one, hs0, hs1, hs2]; norm_num [s]
    by_cases h1 : algA1M0 s π₃ = 1
    · rw [h1, hgap1] at hgt0; norm_num at hgt0
    · by_contra hne2
      change ¬ algA1M0 s π₃ = 2 at hne2
      linarith [monotone_algA1GapSum hπ (by omega : 2 ≤ algA1M0 s π₃ - 1)]
  refine ⟨x, s, hx, hs, hsum, hπ, hm0, fun z hz ↦ ?_⟩
  have hz2 : z 2 = 0 := ((isAlgA1Profile_iff.mp hz) ⟨2, by simp⟩).2.1 (by rw [hm0]; norm_num)
  exact ⟨by rw [algA1Vec_apply, hz2, mul_zero, zero_div],
    (exists_apply_algA1Vec_eq_zero_of_algA1M0_lt_card (by rw [hm0]; simp) hz).2⟩

end Witnesses

end L1Solver

end Papers.arxiv_2506_23131

end

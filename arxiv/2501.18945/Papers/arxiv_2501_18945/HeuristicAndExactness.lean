module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhu, Joschka Boedecker, "Solving
   Inverse Problem for Multi-armed Bandits via Convex Optimization", arXiv:2501.18945 (v3),
   https://arxiv.org/abs/2501.18945. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18945.Model
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sequential Heuristic, Exact-Solution Certificate, Truncation, and Log-Space Step II

Formalization of Sections 3, 4.2, and Appendix A of Hao Zhu and Joschka Boedecker, *"Solving
Inverse Problem for Multi-armed Bandits via Convex Optimization"* (`arXiv:2501.18945v3`),
verified under standard Lean axioms.

## Main declarations

- `stepTwoRowObj`, `stepTwoObj`, `stepTwoObj_nonneg`, `stepTwoObj_eq_zero_iff`: Step II nonlinear
  least-squares objective `L = ∑ᵢ ‖f̃(αᵢ, βᵢ) - gᵢ⋆‖₂²`, its `L^{lb} = 0` lower bound, and
  zero-loss characterization `L = 0 ↔ F = G⋆`.
- `bestRunObj`, `bestRunObj_le`, `exists_bestRun_eq`, `bestRunObj_le_of_exists_le`: multi-start
  best-of-`N` selection and early-exit tolerance certificate in Algorithm 1.
- `IsMonotoneDecayMatrix`, `kernelMatrix_isMonotoneDecayMatrix`, `suboptimality_sandwich`:
  relaxed monotone-decay feasibility and universal suboptimality gap `J^{lb} ≤ J^* ≤ J^{ub}`.
- `exact_solution_neighboring_columns`, `exact_solution_global_optimality`,
  `stepTwoObj_le_entry_abs_le`: exact-solution column ratio identity, global optimality
  certificate `J^{lb} = J^* = J^{ub}`, and entrywise approximation bound
  `|F_{i,j} - G⋆_{i,j}| ≤ √ε`.
- `truncKernelMatrix`, `truncPaddedRewardMatrix`, `truncTrajectory`, `truncTrajectory_apply`,
  `truncTrajectory_eq_valueTrajectory`, `truncTrajectory_one`, `exists_truncRelax_gt_imab`:
  `p`-step truncated polynomial approximation, boundary cases `p = n` and `p = 1`, and an
  explicit `m = 2, n = 2, p = 1` counterexample showing strict relaxation gap for `p < n`.
- `stepTwoLogRowObj`, `stepTwoLogDesignMatrix`, `logParamVec`, `stepTwoLogRowObj_eq_sq_norm`,
  `logParamVec_bijOn`, `convexOn_stepTwoLogCvxObj`, `convex_stepTwoLogCvxDomain`: Appendix A
  convex log-space least-squares reformulation of Step II on `0 < αᵢ < 1, βᵢ > 0`.
- `rewSubreward`, `actSubreward`, `twoSubrewardTrajectory`, `twoSubrewardTrajectory_eq_add`:
  two-subreward testbed specialization (`u^{rew}`, `u^{act}`, `x(t) = z^{rew}(t) + z^{act}(t)`).

## Source correspondence

- `stepTwoRowObj`, `stepTwoObj`, `stepTwoObj_nonneg`, `stepTwoObj_eq_zero_iff`:
  `main.tex`, `\S3` and `\eqref{prob:ls_fn_fitting}`.
- `bestRunObj`, `bestRunObj_le`, `exists_bestRun_eq`, `bestRunObj_le_of_exists_le`:
  `main.tex`, `\S3.1` and Algorithm 1.
- `exact_solution_neighboring_columns`, `exact_solution_global_optimality`,
  `suboptimality_sandwich`: `main.tex`,
  `\S\ref{sec:exact_solution_cond}`, `\eqref{eq:exact_solution_cond_G}`,
  `\eqref{eq:exact_solution_cond}`, and `\S5`.
- `truncKernelMatrix`, `truncPaddedRewardMatrix`, `truncTrajectory`,
  `exists_truncRelax_gt_imab`: `main.tex`, `\S3.3` and
  `\eqref{prob:inv_bandit_trunc}`.
- `rewSubreward`, `actSubreward`, `twoSubrewardTrajectory`:
  `main.tex`, `\S4.2`.
- `stepTwoLogRowObj`, `stepTwoLogDesignMatrix`, `logParamVec`, `convexOn_stepTwoLogCvxObj`:
  `main.tex`, Appendix A (`\S\ref{sec:cvx_stepII}`),
  `\eqref{eq:phi_ls_log}`, and `\eqref{prob:stepII_cvx}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_18945

open scoped Matrix

/-! ### Step II least-squares objective and lower bound -/

/-- Single-arm Step II least-squares fitting objective `‖f̃(α, β) - g‖₂²` for row `g ∈ ℝⁿ`. -/
def stepTwoRowObj {n : ℕ} (g : Fin n → ℝ) (α β : ℝ) : ℝ :=
  ∑ j : Fin n, (rowDecay α β j - g j) ^ 2

lemma stepTwoRowObj_def {n : ℕ} (g : Fin n → ℝ) (α β : ℝ) :
    stepTwoRowObj g α β = ∑ j : Fin n, (rowDecay α β j - g j) ^ 2 := by
  unfold stepTwoRowObj; rfl

/-- Full Step II least-squares objective `L = ∑ᵢ ‖f̃(αᵢ, βᵢ) - gᵢ⋆‖₂²` across all `m` arms. -/
def stepTwoObj {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (α β : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, stepTwoRowObj (G i) (α i) (β i)

lemma stepTwoObj_def {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (α β : Fin m → ℝ) :
    stepTwoObj G α β = ∑ i : Fin m, stepTwoRowObj (G i) (α i) (β i) := by
  unfold stepTwoObj; rfl

/-- Non-negativity of the single-arm Step II least-squares objective. -/
theorem stepTwoRowObj_nonneg {n : ℕ} (g : Fin n → ℝ) (α β : ℝ) :
    0 ≤ stepTwoRowObj g α β := by
  rw [stepTwoRowObj_def]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- Lower bound `L^{lb} = 0 ≤ L` for the Step II least-squares fitting objective. -/
theorem stepTwoObj_nonneg {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (α β : Fin m → ℝ) :
    0 ≤ stepTwoObj G α β := by
  rw [stepTwoObj_def]
  exact Finset.sum_nonneg fun i _ ↦ stepTwoRowObj_nonneg (G i) (α i) (β i)

/-- Single-arm Step II residual vanishes if and only if `rowDecay α β = g`. -/
theorem stepTwoRowObj_eq_zero_iff {n : ℕ} (g : Fin n → ℝ) (α β : ℝ) :
    stepTwoRowObj g α β = 0 ↔ rowDecay α β = g := by
  rw [stepTwoRowObj_def, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)]
  constructor
  · intro h
    ext j
    have hj := sq_eq_zero_iff.mp (h j (Finset.mem_univ j))
    exact sub_eq_zero.mp hj
  · intro h j _
    rw [h, sub_self, sq, mul_zero]

/-- Step II objective vanishes if and only if `kernelMatrix α β = G`. -/
theorem stepTwoObj_eq_zero_iff {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (α β : Fin m → ℝ) :
    stepTwoObj G α β = 0 ↔ kernelMatrix α β = G := by
  rw [stepTwoObj_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ stepTwoRowObj_nonneg (G i) (α i) (β i))]
  constructor
  · intro h
    ext i j
    have hi := (stepTwoRowObj_eq_zero_iff (G i) (α i) (β i)).mp (h i (Finset.mem_univ i))
    rw [kernelMatrix_def]
    exact congrFun hi j
  · intro h i _
    rw [stepTwoRowObj_eq_zero_iff]
    ext j
    have hij := congrFun (congrFun h i) j
    rw [kernelMatrix_def] at hij
    exact hij

/-! ### Multi-start best-of-`N` selection and early-exit tolerance (Algorithm 1) -/

/-- Best Step II objective `L⋆ = min {L⁽¹⁾, …, L⁽ᴺ⁾}` across `N ≥ 1` candidate runs. -/
def bestRunObj {m n N : ℕ} [NeZero N] (GStar : Matrix (Fin m) (Fin n) ℝ)
    (αCand βCand : Fin N → Fin m → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun k : Fin N ↦ stepTwoObj GStar (αCand k) (βCand k))

lemma bestRunObj_def {m n N : ℕ} [NeZero N] (GStar : Matrix (Fin m) (Fin n) ℝ)
    (αCand βCand : Fin N → Fin m → ℝ) :
    bestRunObj GStar αCand βCand =
      Finset.univ.inf' Finset.univ_nonempty
        (fun k : Fin N ↦ stepTwoObj GStar (αCand k) (βCand k)) := by
  unfold bestRunObj; rfl

/-- The best-of-`N` Step II objective is non-negative (`0 ≤ L⋆`). -/
theorem bestRunObj_nonneg {m n N : ℕ} [NeZero N] (GStar : Matrix (Fin m) (Fin n) ℝ)
    (αCand βCand : Fin N → Fin m → ℝ) :
    0 ≤ bestRunObj GStar αCand βCand := by
  rw [bestRunObj_def, Finset.le_inf'_iff]
  intro k _
  exact stepTwoObj_nonneg GStar (αCand k) (βCand k)

/-- The best-of-`N` objective is at most the objective of every candidate run `k : Fin N`. -/
theorem bestRunObj_le {m n N : ℕ} [NeZero N] (GStar : Matrix (Fin m) (Fin n) ℝ)
    (αCand βCand : Fin N → Fin m → ℝ) (k : Fin N) :
    bestRunObj GStar αCand βCand ≤ stepTwoObj GStar (αCand k) (βCand k) := by
  rw [bestRunObj_def]
  exact Finset.inf'_le _ (Finset.mem_univ k)

/-- Attainment of the best-of-`N` objective by at least one run `k : Fin N`. -/
theorem exists_bestRun_eq {m n N : ℕ} [NeZero N] (GStar : Matrix (Fin m) (Fin n) ℝ)
    (αCand βCand : Fin N → Fin m → ℝ) :
    ∃ k : Fin N, stepTwoObj GStar (αCand k) (βCand k) = bestRunObj GStar αCand βCand := by
  rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun k : Fin N ↦ stepTwoObj GStar (αCand k) (βCand k)) with ⟨k, _, hk⟩
  exact ⟨k, hk.symm⟩

/-- Early-exit tolerance certificate: if any run `k` achieves `L⁽ᵏ⁾ ≤ ε`, then `L⋆ ≤ ε`. -/
theorem bestRunObj_le_of_exists_le {m n N : ℕ} [NeZero N] (GStar : Matrix (Fin m) (Fin n) ℝ)
    (αCand βCand : Fin N → Fin m → ℝ) {ε : ℝ}
    (h : ∃ k : Fin N, stepTwoObj GStar (αCand k) (βCand k) ≤ ε) :
    bestRunObj GStar αCand βCand ≤ ε := by
  rcases h with ⟨k, hk⟩
  exact le_trans (bestRunObj_le GStar αCand βCand k) hk

/-- Equivalence between `|L - L^{lb}| ≤ ε` (with `L^{lb} = 0`) and `L ≤ ε`. -/
theorem abs_stepTwoObj_sub_zero_le_iff {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    (α β : Fin m → ℝ) (ε : ℝ) :
    |stepTwoObj G α β - 0| ≤ ε ↔ stepTwoObj G α β ≤ ε := by
  rw [sub_zero, abs_of_nonneg (stepTwoObj_nonneg G α β)]

/-! ### Relaxed feasibility and universal suboptimality sandwich -/

/-- Relaxed Step I feasibility predicate: `G` has non-negative entries and monotonically
non-increasing entries along every row (`gᵢ ≥ 0` and `g̃₁ ≥ ⋯ ≥ g̃ₙ`). -/
def IsMonotoneDecayMatrix {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ G i j) ∧
    ∀ i (j : ℕ) (hj : j + 1 < n), G i ⟨j + 1, hj⟩ ≤ G i ⟨j, Nat.lt_of_succ_lt hj⟩

lemma isMonotoneDecayMatrix_def {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    IsMonotoneDecayMatrix G =
      ((∀ i j, 0 ≤ G i j) ∧
        ∀ i (j : ℕ) (hj : j + 1 < n), G i ⟨j + 1, hj⟩ ≤ G i ⟨j, Nat.lt_of_succ_lt hj⟩) := by
  unfold IsMonotoneDecayMatrix; rfl

lemma isMonotoneDecayMatrix_iff {m n : ℕ} {G : Matrix (Fin m) (Fin n) ℝ} :
    IsMonotoneDecayMatrix G ↔
      (∀ i j, 0 ≤ G i j) ∧
        ∀ i (j : ℕ) (hj : j + 1 < n), G i ⟨j + 1, hj⟩ ≤ G i ⟨j, Nat.lt_of_succ_lt hj⟩ :=
  Iff.rfl

/-- Every feasible parameter pair `(α, β)` induces a monotone-decay matrix
`F = kernelMatrix α β`. -/
theorem kernelMatrix_isMonotoneDecayMatrix {m n : ℕ} {α β : Fin m → ℝ}
    (h : IsParamFeasible α β) :
    IsMonotoneDecayMatrix (kernelMatrix (n := n) α β) := by
  rcases isParamFeasible_iff.mp h with ⟨hα, hβ⟩
  refine ⟨fun i j ↦ ?_, fun i j hj ↦ ?_⟩
  · rcases hα i with ⟨hα0, hα1⟩
    rw [kernelMatrix_apply]
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hα1) j.1) (mul_nonneg hα0 (hβ i))
  · rcases hα i with ⟨hα0, hα1⟩
    have h1m0 : 0 ≤ 1 - α i := sub_nonneg.mpr hα1
    have h1m1 : 1 - α i ≤ 1 := sub_le_self 1 hα0
    have hbase : 0 ≤ (1 - α i) ^ j * (α i * β i) :=
      mul_nonneg (pow_nonneg h1m0 j) (mul_nonneg hα0 (hβ i))
    rw [kernelMatrix_apply, kernelMatrix_apply, pow_succ', mul_assoc]
    exact mul_le_of_le_one_left hbase h1m1

/-- Universal suboptimality sandwich `J^{lb} ≤ J(α, β) ≤ J^{ub}`: if `GStar` minimizes the
relaxed objective `matrixObjective y u` over `IsMonotoneDecayMatrix`, then
`J^{lb} = J_mat(GStar)` lower-bounds every feasible `(α, β)` (in particular any candidate
`(αHat, βHat)` giving `J^{ub}`). -/
theorem suboptimality_sandwich {m n : ℕ} {y u : Fin n → Fin m → ℝ}
    {GStar : Matrix (Fin m) (Fin n) ℝ}
    (hGStar : ∀ G, IsMonotoneDecayMatrix G → matrixObjective y u GStar ≤ matrixObjective y u G)
    {αHat βHat : Fin m → ℝ} (hHat : IsParamFeasible αHat βHat)
    {α β : Fin m → ℝ} (hFeas : IsParamFeasible α β)
    (hBetter : imabObjective y (valueTrajectory α β u) ≤
      imabObjective y (valueTrajectory αHat βHat u)) :
    matrixObjective y u GStar ≤ imabObjective y (valueTrajectory α β u) ∧
      imabObjective y (valueTrajectory α β u) ≤ imabObjective y (valueTrajectory αHat βHat u) ∧
      matrixObjective y u GStar ≤ imabObjective y (valueTrajectory αHat βHat u) := by
  have hlb : matrixObjective y u GStar ≤ imabObjective y (valueTrajectory α β u) := by
    rw [imabObjective_trajectory_eq_matrix]
    exact hGStar _ (kernelMatrix_isMonotoneDecayMatrix hFeas)
  have hlb_ub : matrixObjective y u GStar ≤ imabObjective y (valueTrajectory αHat βHat u) := by
    rw [imabObjective_trajectory_eq_matrix]
    exact hGStar _ (kernelMatrix_isMonotoneDecayMatrix hHat)
  exact ⟨hlb, hBetter, hlb_ub⟩

/-! ### Exact-solution global optimality certificate -/

/-- Exact Step II fit (`L = 0`) implies `kernelMatrix αStar βStar = GStar` and the
neighboring-column geometric decay relation `g̃_{j+1} = diag(1 - αStar) g̃_j`, holding
unconditionally even when `αStar i = 0` or `βStar i = 0`. -/
theorem exact_solution_neighboring_columns {m n : ℕ} {GStar : Matrix (Fin m) (Fin n) ℝ}
    {αStar βStar : Fin m → ℝ} (hZero : stepTwoObj GStar αStar βStar = 0) :
    kernelMatrix αStar βStar = GStar ∧
      ∀ i (j : ℕ) (hj : j + 1 < n),
        GStar i ⟨j + 1, hj⟩ = (1 - αStar i) * GStar i ⟨j, Nat.lt_of_succ_lt hj⟩ := by
  have hF : kernelMatrix αStar βStar = GStar :=
    (stepTwoObj_eq_zero_iff GStar αStar βStar).mp hZero
  refine ⟨hF, fun i j hj ↦ ?_⟩
  rw [← hF, kernelMatrix_apply, kernelMatrix_apply, pow_succ', mul_assoc]

/-- Exact-solution global optimality certificate: if `GStar` minimizes the relaxed objective
over `IsMonotoneDecayMatrix`, `(αStar, βStar)` is parameter-feasible, and
`stepTwoObj GStar αStar βStar = 0`, then `(αStar, βStar)` is feasible, `J^{lb} = J^{ub}`,
and `(αStar, βStar)` is globally optimal for Problem `(5)`. -/
theorem exact_solution_global_optimality {m n : ℕ} {y u : Fin n → Fin m → ℝ}
    {GStar : Matrix (Fin m) (Fin n) ℝ}
    (hGStar : ∀ G, IsMonotoneDecayMatrix G → matrixObjective y u GStar ≤ matrixObjective y u G)
    {αStar βStar : Fin m → ℝ} (hFeas : IsParamFeasible αStar βStar)
    (hZero : stepTwoObj GStar αStar βStar = 0) :
    IsParamFeasible αStar βStar ∧
      matrixObjective y u GStar = imabObjective y (valueTrajectory αStar βStar u) ∧
      ∀ α β, IsParamFeasible α β →
        imabObjective y (valueTrajectory αStar βStar u) ≤
          imabObjective y (valueTrajectory α β u) := by
  have hF : kernelMatrix αStar βStar = GStar :=
    (stepTwoObj_eq_zero_iff GStar αStar βStar).mp hZero
  have heq : matrixObjective y u GStar = imabObjective y (valueTrajectory αStar βStar u) := by
    rw [imabObjective_trajectory_eq_matrix, hF]
  refine ⟨hFeas, heq, fun α β hαβ ↦ ?_⟩
  rw [← heq, imabObjective_trajectory_eq_matrix]
  exact hGStar _ (kernelMatrix_isMonotoneDecayMatrix hαβ)

/-- Entrywise residual bound: if `stepTwoObj GStar αStar βStar ≤ ε`, then every entry satisfies
`|F_{i,j} - G⋆_{i,j}| ≤ √ε`. -/
theorem stepTwoObj_le_entry_abs_le {m n : ℕ} {GStar : Matrix (Fin m) (Fin n) ℝ}
    {αStar βStar : Fin m → ℝ} {ε : ℝ} (hObj : stepTwoObj GStar αStar βStar ≤ ε) :
    ∀ i j, |kernelMatrix αStar βStar i j - GStar i j| ≤ Real.sqrt ε := by
  intro i j
  have hterm_le_row : (rowDecay (αStar i) (βStar i) j - GStar i j) ^ 2 ≤
      stepTwoRowObj (GStar i) (αStar i) (βStar i) := by
    rw [stepTwoRowObj_def]
    exact Finset.single_le_sum
      (f := fun k : Fin n ↦ (rowDecay (αStar i) (βStar i) k - GStar i k) ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hrow_le_tot : stepTwoRowObj (GStar i) (αStar i) (βStar i) ≤
      stepTwoObj GStar αStar βStar := by
    rw [stepTwoObj_def]
    exact Finset.single_le_sum
      (f := fun k : Fin m ↦ stepTwoRowObj (GStar k) (αStar k) (βStar k))
      (fun k _ ↦ stepTwoRowObj_nonneg (GStar k) (αStar k) (βStar k))
      (Finset.mem_univ i)
  have hsq : (kernelMatrix αStar βStar i j - GStar i j) ^ 2 ≤ ε := by
    rw [kernelMatrix_def]
    exact le_trans (le_trans hterm_le_row hrow_le_tot) hObj
  calc
    |kernelMatrix αStar βStar i j - GStar i j|
      = Real.sqrt ((kernelMatrix αStar βStar i j - GStar i j) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ε := Real.sqrt_le_sqrt hsq

/-! ### Truncated polynomial approximation (`p`-step history window) -/

/-- `p`-column truncated exponential-decay kernel matrix `F_p ∈ ℝ^{m × p}`. -/
def truncKernelMatrix {m : ℕ} (p : ℕ) (α β : Fin m → ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  fun i j ↦ rowDecay (α i) (β i) j

lemma truncKernelMatrix_def {m : ℕ} (p : ℕ) (α β : Fin m → ℝ) :
    truncKernelMatrix p α β = fun i j ↦ rowDecay (α i) (β i) j := by
  unfold truncKernelMatrix; rfl

@[simp]
lemma truncKernelMatrix_apply {m : ℕ} (p : ℕ) (α β : Fin m → ℝ) (i : Fin m) (j : Fin p) :
    truncKernelMatrix p α β i j = (1 - α i) ^ j.1 * (α i * β i) := by
  rw [truncKernelMatrix_def]
  dsimp only
  rw [rowDecay_apply]

/-- `p`-row truncated zero-padded reversed reward matrix `Ũ_p(t) ∈ ℝ^{p × m}`. -/
def truncPaddedRewardMatrix {m n : ℕ} (p : ℕ) (u : Fin n → Fin m → ℝ) (t : Fin n) :
    Matrix (Fin p) (Fin m) ℝ :=
  fun j i ↦ if j.1 ≤ t.1 then u ⟨t.1 - j.1, Nat.sub_lt_of_lt t.2⟩ i else 0

lemma truncPaddedRewardMatrix_def {m n : ℕ} (p : ℕ) (u : Fin n → Fin m → ℝ) (t : Fin n) :
    truncPaddedRewardMatrix p u t =
      fun j i ↦ if j.1 ≤ t.1 then u ⟨t.1 - j.1, Nat.sub_lt_of_lt t.2⟩ i else 0 := by
  unfold truncPaddedRewardMatrix; rfl

@[simp]
lemma truncPaddedRewardMatrix_apply_of_le {m n : ℕ} (p : ℕ) (u : Fin n → Fin m → ℝ) (t : Fin n)
    (j : Fin p) (h : j.1 ≤ t.1) (i : Fin m) :
    truncPaddedRewardMatrix p u t j i = u ⟨t.1 - j.1, Nat.sub_lt_of_lt t.2⟩ i := by
  rw [truncPaddedRewardMatrix_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h)

@[simp]
lemma truncPaddedRewardMatrix_apply_of_gt {m n : ℕ} (p : ℕ) (u : Fin n → Fin m → ℝ) (t : Fin n)
    (j : Fin p) (h : t.1 < j.1) (i : Fin m) :
    truncPaddedRewardMatrix p u t j i = 0 := by
  rw [truncPaddedRewardMatrix_def]
  exact ite_eq_right_iff.mpr fun hle ↦ False.elim (not_le.mpr h hle)

/-- Truncated value trajectory `x_p(t) = diag(F_p Ũ_p(t))` keeping only the last `p` steps. -/
def truncTrajectory {m n : ℕ} (p : ℕ) (α β : Fin m → ℝ) (u : Fin n → Fin m → ℝ) (t : Fin n) :
    Fin m → ℝ :=
  Matrix.diag (truncKernelMatrix p α β * truncPaddedRewardMatrix p u t)

lemma truncTrajectory_def {m n : ℕ} (p : ℕ) (α β : Fin m → ℝ) (u : Fin n → Fin m → ℝ)
    (t : Fin n) :
    truncTrajectory p α β u t =
      Matrix.diag (truncKernelMatrix p α β * truncPaddedRewardMatrix p u t) := by
  unfold truncTrajectory; rfl

/-- Closed-form `p`-step history window formula for `truncTrajectory p α β u t i`. -/
theorem truncTrajectory_apply {m n : ℕ} (p : ℕ) (α β : Fin m → ℝ) (u : Fin n → Fin m → ℝ)
    (t : Fin n) (i : Fin m) :
    truncTrajectory p α β u t i =
      ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ s.1 ≤ t.1 ∧ t.1 - s.1 < p),
        (1 - α i) ^ (t.1 - s.1) * (α i * β i) * u s i := by
  cases p with
  | zero =>
    rw [truncTrajectory_def]
    simp [Matrix.diag, Matrix.mul_apply]
  | succ p' =>
    rw [truncTrajectory_def]
    simp only [Matrix.diag, Matrix.mul_apply]
    have hsub : Finset.univ.filter (fun j : Fin (p' + 1) ↦ j.1 ≤ t.1) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_nbij' (fun j : Fin (p' + 1) ↦ ⟨t.1 - j.1, Nat.sub_lt_of_lt t.2⟩)
        (fun s : Fin n ↦
          if h : t.1 - s.1 < p' + 1 then ⟨t.1 - s.1, h⟩ else ⟨0, Nat.zero_lt_succ p'⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, Nat.sub_le t.1 j.1, ?_⟩
        rw [Nat.sub_sub_self hj.2]
        exact j.2
      · intro s hs
        rw [Finset.mem_filter] at hs ⊢
        simp only [hs.2.2, ↓reduceDIte]
        exact ⟨Finset.mem_univ _, Nat.sub_le t.1 s.1⟩
      · intro j hj
        have hjt : j.1 ≤ t.1 := (Finset.mem_filter.mp hj).2
        have hlt : t.1 - (t.1 - j.1) < p' + 1 := by
          rw [Nat.sub_sub_self hjt]
          exact j.2
        simp only [hlt, ↓reduceDIte]
        ext
        exact Nat.sub_sub_self hjt
      · intro s hs
        have hs' := (Finset.mem_filter.mp hs).2
        simp only [hs'.2, ↓reduceDIte]
        ext
        exact Nat.sub_sub_self hs'.1
      · intro j hj
        have hjt : j.1 ≤ t.1 := (Finset.mem_filter.mp hj).2
        rw [truncKernelMatrix_apply, truncPaddedRewardMatrix_apply_of_le _ _ _ _ hjt,
          Nat.sub_sub_self hjt]
    · intro j _ hj
      rw [Finset.mem_filter, not_and] at hj
      have hgt : t.1 < j.1 := not_le.mp (hj (Finset.mem_univ j))
      rw [truncPaddedRewardMatrix_apply_of_gt _ _ _ _ hgt, mul_zero]

/-- For `p = n` (no truncation), `truncTrajectory n α β u` equals the full trajectory
`valueTrajectory α β u`. -/
theorem truncTrajectory_eq_valueTrajectory {m n : ℕ} (α β : Fin m → ℝ) (u : Fin n → Fin m → ℝ) :
    truncTrajectory n α β u = valueTrajectory α β u := by
  ext t i
  rw [truncTrajectory_apply, valueTrajectory_apply]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def,
    and_iff_left_iff_imp]
  intro _
  exact Nat.sub_lt_of_lt t.2

/-- For `p = 1` (memoryless approximation), `truncTrajectory 1 α β u t i = αᵢ βᵢ uᵢ(t)`. -/
theorem truncTrajectory_one {m n : ℕ} (α β : Fin m → ℝ) (u : Fin n → Fin m → ℝ)
    (t : Fin n) (i : Fin m) :
    truncTrajectory 1 α β u t i = α i * β i * u t i := by
  rw [truncTrajectory_def]
  simp only [Matrix.diag, Matrix.mul_apply, Fin.sum_univ_one]
  have h0 : (0 : Fin 1).1 ≤ t.1 := Nat.zero_le t.1
  rw [truncKernelMatrix_apply, truncPaddedRewardMatrix_apply_of_le _ _ _ _ h0]
  simp

private lemma log_one_add_exp_neg_four_add_two_lt_log_two :
    Real.log (1 + Real.exp (-4)) + Real.log (1 + Real.exp (-2)) < Real.log 2 := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hexp1)
  have hexp_neg1_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_neg2 : Real.exp (-2) ≤ 1 / 4 := by
    have h2 : (-2 : ℝ) = (-1) + (-1) := by norm_num
    rw [h2, Real.exp_add]
    nlinarith
  have hexp_neg2_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  have hexp_neg4 : Real.exp (-4) ≤ 1 / 16 := by
    have h4 : (-4 : ℝ) = (-2) + (-2) := by norm_num
    rw [h4, Real.exp_add]
    nlinarith
  have hexp_neg4_pos : 0 < Real.exp (-4) := Real.exp_pos (-4)
  have hprod_pos : 0 < (1 + Real.exp (-4)) * (1 + Real.exp (-2)) := by positivity
  have hprod_lt : (1 + Real.exp (-4)) * (1 + Real.exp (-2)) < 2 := by nlinarith
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_lt_log hprod_pos hprod_lt

/-- Explicit `m = 2, n = 2, p = 1` counterexample showing that for `p < n`, the truncated problem
is not equivalent to Problem `(5)` and its relaxation minimum strictly exceeds the true minimum
of Problem `(5)` (even over unconstrained `G₁ : Matrix (Fin 2) (Fin 1) ℝ`). -/
theorem exists_truncRelax_gt_imab :
    ∃ (y u : Fin 2 → Fin 2 → ℝ) (α β : Fin 2 → ℝ),
      (∀ t : Fin 2, IsOneHotAction (y t)) ∧
      IsParamFeasible α β ∧
      ∀ G₁ : Matrix (Fin 2) (Fin 1) ℝ,
        imabObjective y (valueTrajectory α β u) <
          imabObjective y (fun t ↦ Matrix.diag (G₁ * truncPaddedRewardMatrix 1 u t)) := by
  let y : Fin 2 → Fin 2 → ℝ := fun _ ↦ oneHotAction 2 0
  let u : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![0, 0] ]
  let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let β : Fin 2 → ℝ := ![8, 0]
  have hIic0 : (Finset.Iic (0 : Fin 2)) = {0} := by decide
  have hIic1 : (Finset.Iic (1 : Fin 2)) = Finset.univ := by decide
  refine ⟨y, u, α, β, fun _ ↦ isOneHotAction_oneHotAction 2 0, ?_, fun G₁ ↦ ?_⟩
  · rw [isParamFeasible_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> simp [α] <;> norm_num
    · fin_cases i <;> simp [β]
  · have hy : ∀ t : Fin 2, IsOneHotAction (y t) := fun _ ↦ isOneHotAction_oneHotAction 2 0
    have himab : imabObjective y (valueTrajectory α β u) =
        Real.log (1 + Real.exp (-4)) + Real.log (1 + Real.exp (-2)) := by
      rw [imabObjective_eq_sum_logSumExp_sub hy, Fin.sum_univ_two]
      have hx00 : valueTrajectory α β u 0 0 = 4 := by
        rw [valueTrajectory_apply, hIic0, Finset.sum_singleton]
        simp [α, β, u]
        norm_num
      have hx01 : valueTrajectory α β u 0 1 = 0 := by
        rw [valueTrajectory_apply, hIic0, Finset.sum_singleton]
        simp [α, β, u]
      have hx10 : valueTrajectory α β u 1 0 = 2 := by
        rw [valueTrajectory_apply, hIic1, Fin.sum_univ_two]
        simp [α, β, u]
        norm_num
      have hx11 : valueTrajectory α β u 1 1 = 0 := by
        rw [valueTrajectory_apply, hIic1, Fin.sum_univ_two]
        simp [α, β, u]
      have hlse0 : Finset.univ.logSumExp (valueTrajectory α β u 0) =
          4 + Real.log (1 + Real.exp (-4)) := by
        rw [Finset.logSumExp_def, Fin.sum_univ_two, hx00, hx01]
        have hpos : 0 < 1 + Real.exp (-4) := by positivity
        have heq : Real.exp 4 + Real.exp 0 = Real.exp 4 * (1 + Real.exp (-4)) := by
          rw [mul_add, mul_one, ← Real.exp_add]
          norm_num
        rw [heq, Real.log_mul (Real.exp_ne_zero 4) (ne_of_gt hpos), Real.log_exp]
      have hlse1 : Finset.univ.logSumExp (valueTrajectory α β u 1) =
          2 + Real.log (1 + Real.exp (-2)) := by
        rw [Finset.logSumExp_def, Fin.sum_univ_two, hx10, hx11]
        have hpos : 0 < 1 + Real.exp (-2) := by positivity
        have heq : Real.exp 2 + Real.exp 0 = Real.exp 2 * (1 + Real.exp (-2)) := by
          rw [mul_add, mul_one, ← Real.exp_add]
          norm_num
        rw [heq, Real.log_mul (Real.exp_ne_zero 2) (ne_of_gt hpos), Real.log_exp]
      simp only [y, oneHotAction_dotProduct, hlse0, hlse1, hx00, hx10]
      ring
    have htrunc : Real.log 2 <
        imabObjective y (fun t ↦ Matrix.diag (G₁ * truncPaddedRewardMatrix 1 u t)) := by
      rw [imabObjective_eq_sum_logSumExp_sub hy, Fin.sum_univ_two]
      have ht00 : Matrix.diag (G₁ * truncPaddedRewardMatrix 1 u 0) 0 = G₁ 0 0 := by
        simp [Matrix.diag, Matrix.mul_apply, truncPaddedRewardMatrix_apply_of_le, u]
      have ht01 : Matrix.diag (G₁ * truncPaddedRewardMatrix 1 u 0) 1 = 0 := by
        simp [Matrix.diag, Matrix.mul_apply, truncPaddedRewardMatrix_apply_of_le, u]
      have ht10 : Matrix.diag (G₁ * truncPaddedRewardMatrix 1 u 1) 0 = 0 := by
        simp [Matrix.diag, Matrix.mul_apply, truncPaddedRewardMatrix_apply_of_le, u]
      have ht11 : Matrix.diag (G₁ * truncPaddedRewardMatrix 1 u 1) 1 = 0 := by
        simp [Matrix.diag, Matrix.mul_apply, truncPaddedRewardMatrix_apply_of_le, u]
      have hterm0 : 0 < Finset.univ.logSumExp
          (Matrix.diag (G₁ * truncPaddedRewardMatrix 1 u 0)) -
          y 0 ⬝ᵥ Matrix.diag (G₁ * truncPaddedRewardMatrix 1 u 0) := by
        rw [Finset.logSumExp_def, Fin.sum_univ_two, ht00, ht01]
        simp only [y, oneHotAction_dotProduct, ht00]
        have hlt : Real.exp (G₁ 0 0) < Real.exp (G₁ 0 0) + Real.exp 0 := by
          linarith [Real.exp_pos (0 : ℝ)]
        have hlog := Real.log_lt_log (Real.exp_pos (G₁ 0 0)) hlt
        rw [Real.log_exp] at hlog
        linarith
      have hterm1 : Finset.univ.logSumExp
          (Matrix.diag (G₁ * truncPaddedRewardMatrix 1 u 1)) -
          y 1 ⬝ᵥ Matrix.diag (G₁ * truncPaddedRewardMatrix 1 u 1) = Real.log 2 := by
        rw [Finset.logSumExp_def, Fin.sum_univ_two, ht10, ht11]
        simp only [y, oneHotAction_dotProduct, ht10, Real.exp_zero, sub_zero]
        norm_num
      linarith
    rw [himab]
    exact lt_trans log_one_add_exp_neg_four_add_two_lt_log_two htrunc

/-! ### Appendix A: Convex log-space reformulation of Step II -/

/-- Single-arm log-space Step II least-squares penalty `‖log f̃(α, β) - log g‖₂²`. -/
noncomputable def stepTwoLogRowObj {n : ℕ} (g : Fin n → ℝ) (α β : ℝ) : ℝ :=
  ∑ j : Fin n, (Real.log (rowDecay α β j) - Real.log (g j)) ^ 2

lemma stepTwoLogRowObj_def {n : ℕ} (g : Fin n → ℝ) (α β : ℝ) :
    stepTwoLogRowObj g α β = ∑ j : Fin n, (Real.log (rowDecay α β j) - Real.log (g j)) ^ 2 := by
  unfold stepTwoLogRowObj; rfl

/-- Design matrix `A ∈ ℝ^{n × 2}` with rows `(j, 1)` for `j = 0, …, n - 1` in
`\eqref{prob:stepII_cvx}`. -/
def stepTwoLogDesignMatrix (n : ℕ) : Matrix (Fin n) (Fin 2) ℝ :=
  fun j k ↦ if k.1 = 0 then (j.1 : ℝ) else 1

lemma stepTwoLogDesignMatrix_def (n : ℕ) :
    stepTwoLogDesignMatrix n = fun j k ↦ if k.1 = 0 then (j.1 : ℝ) else 1 := by
  unfold stepTwoLogDesignMatrix; rfl

@[simp]
lemma stepTwoLogDesignMatrix_apply_zero (n : ℕ) (j : Fin n) :
    stepTwoLogDesignMatrix n j 0 = (j.1 : ℝ) := by
  rw [stepTwoLogDesignMatrix_def]
  simp

@[simp]
lemma stepTwoLogDesignMatrix_apply_one (n : ℕ) (j : Fin n) :
    stepTwoLogDesignMatrix n j 1 = 1 := by
  rw [stepTwoLogDesignMatrix_def]
  simp

/-- Log-parameter transformation `x = (log(1 - α), log(α β))ᵀ ∈ ℝ²`. -/
noncomputable def logParamVec (α β : ℝ) : Fin 2 → ℝ :=
  ![Real.log (1 - α), Real.log (α * β)]

lemma logParamVec_def (α β : ℝ) :
    logParamVec α β = ![Real.log (1 - α), Real.log (α * β)] := by
  unfold logParamVec; rfl

@[simp]
lemma logParamVec_apply_zero (α β : ℝ) :
    logParamVec α β 0 = Real.log (1 - α) := by
  rw [logParamVec_def]
  rfl

@[simp]
lemma logParamVec_apply_one (α β : ℝ) :
    logParamVec α β 1 = Real.log (α * β) := by
  rw [logParamVec_def]
  rfl

/-- Inverse log-parameter transformation `x ↦ (1 - exp x₀, exp x₁ / (1 - exp x₀))`. -/
noncomputable def logParamVecInv (x : Fin 2 → ℝ) : ℝ × ℝ :=
  (1 - Real.exp (x 0), Real.exp (x 1) / (1 - Real.exp (x 0)))

lemma logParamVecInv_def (x : Fin 2 → ℝ) :
    logParamVecInv x = (1 - Real.exp (x 0), Real.exp (x 1) / (1 - Real.exp (x 0))) := by
  unfold logParamVecInv; rfl

/-- Algebraic identity equating the log-space Step II penalty `‖log f̃(α, β) - log g‖₂²` with the
linear least-squares residual `‖A x - log g‖₂²` on the interior domain `0 < α < 1, 0 < β`. -/
theorem stepTwoLogRowObj_eq_sq_norm {n : ℕ} (g : Fin n → ℝ) {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    stepTwoLogRowObj g α β =
      ∑ j : Fin n, ((stepTwoLogDesignMatrix n *ᵥ logParamVec α β) j - Real.log (g j)) ^ 2 := by
  rw [stepTwoLogRowObj_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1m_ne : (1 - α) ^ j.1 ≠ 0 := pow_ne_zero j.1 (by linarith)
  have hab_ne : α * β ≠ 0 := mul_ne_zero (ne_of_gt hα0) (ne_of_gt hβ)
  have hlog : Real.log (rowDecay α β j) =
      (stepTwoLogDesignMatrix n *ᵥ logParamVec α β) j := by
    rw [rowDecay_apply, Real.log_mul h1m_ne hab_ne, Real.log_pow]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hlog]

/-- Bijection between the interior parameter domain `{ (α, β) | 0 < α ∧ α < 1 ∧ 0 < β }` and
the convex half-space `{ x : Fin 2 → ℝ | x 0 < 0 }` via `logParamVec` and `logParamVecInv`. -/
theorem logParamVec_bijOn :
    Set.BijOn (fun p : ℝ × ℝ ↦ logParamVec p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2}
      {x : Fin 2 → ℝ | x 0 < 0} := by
  refine Set.InvOn.bijOn (f' := logParamVecInv) ?_ ?_ ?_
  · refine ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩
    · rcases hp with ⟨hα0, hα1, hβ⟩
      dsimp only
      rw [logParamVecInv_def, logParamVec_apply_zero, logParamVec_apply_one,
        Real.exp_log (by linarith), Real.exp_log (mul_pos hα0 hβ)]
      ext
      · dsimp; ring
      · dsimp
        have h1 : 1 - (1 - p.1) = p.1 := by ring
        rw [h1, mul_div_cancel_left₀ _ (ne_of_gt hα0)]
    · have hx' : x 0 < 0 := hx
      have hexp0 : Real.exp (x 0) < 1 := Real.exp_lt_one_iff.mpr hx'
      have hden_ne : 1 - Real.exp (x 0) ≠ 0 := by linarith
      dsimp only
      rw [logParamVecInv_def]
      ext k
      fin_cases k
      · simp only [Fin.zero_eta, Fin.isValue, logParamVec_apply_zero]
        have hsub : 1 - (1 - Real.exp (x 0)) = Real.exp (x 0) := by ring
        rw [hsub, Real.log_exp]
      · simp only [Fin.mk_one, Fin.isValue, logParamVec_apply_one]
        rw [mul_div_cancel₀ _ hden_ne, Real.log_exp]
  · intro p hp
    rcases hp with ⟨hα0, hα1, _⟩
    change logParamVec p.1 p.2 0 < 0
    rw [logParamVec_apply_zero]
    exact Real.log_neg (by linarith) (by linarith)
  · intro x hx
    have hx' : x 0 < 0 := hx
    have hexp0 : Real.exp (x 0) < 1 := Real.exp_lt_one_iff.mpr hx'
    rw [logParamVecInv_def]
    refine ⟨by linarith, by linarith [Real.exp_pos (x 0)], ?_⟩
    exact div_pos (Real.exp_pos (x 1)) (by linarith)

/-- Convex objective `x ↦ ∑ᵢ ‖A xᵢ - bᵢ‖₂²` of the log-space Step II reformulation
`\eqref{prob:stepII_cvx}`. -/
def stepTwoLogCvxObj {m n : ℕ} (b : Fin m → Fin n → ℝ) (x : Fin m → Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, ((stepTwoLogDesignMatrix n *ᵥ x i) j - b i j) ^ 2

lemma stepTwoLogCvxObj_def {m n : ℕ} (b : Fin m → Fin n → ℝ) (x : Fin m → Fin 2 → ℝ) :
    stepTwoLogCvxObj b x =
      ∑ i : Fin m, ∑ j : Fin n, ((stepTwoLogDesignMatrix n *ᵥ x i) j - b i j) ^ 2 := by
  unfold stepTwoLogCvxObj; rfl

/-- Feasible half-space `{ x : Fin m → Fin 2 → ℝ | ∀ i, x i 0 < 0 }` of
`\eqref{prob:stepII_cvx}`. -/
def stepTwoLogCvxDomain (m : ℕ) : Set (Fin m → Fin 2 → ℝ) :=
  {x : Fin m → Fin 2 → ℝ | ∀ i : Fin m, x i 0 < 0}

lemma stepTwoLogCvxDomain_def (m : ℕ) :
    stepTwoLogCvxDomain m = {x : Fin m → Fin 2 → ℝ | ∀ i : Fin m, x i 0 < 0} := by
  unfold stepTwoLogCvxDomain; rfl

/-- Convexity of the log-space Step II least-squares objective on `Set.univ`. -/
theorem convexOn_stepTwoLogCvxObj {m n : ℕ} (b : Fin m → Fin n → ℝ) :
    ConvexOn ℝ Set.univ (stepTwoLogCvxObj b) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  simp only [stepTwoLogCvxObj_def, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (f := fun i : Fin m ↦
    ∑ j : Fin n, ((stepTwoLogDesignMatrix n *ᵥ (a • x + c • y) i) j - b i j) ^ 2) fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (f := fun j : Fin n ↦
    ((stepTwoLogDesignMatrix n *ᵥ (a • x + c • y) i) j - b i j) ^ 2) fun j _ ↦ ?_
  have hlin : (stepTwoLogDesignMatrix n *ᵥ (a • x + c • y) i) j - b i j =
      a * ((stepTwoLogDesignMatrix n *ᵥ x i) j - b i j) +
        c * ((stepTwoLogDesignMatrix n *ᵥ y i) j - b i j) := by
    have hmul : (stepTwoLogDesignMatrix n *ᵥ (a • x + c • y) i) j =
        a * (stepTwoLogDesignMatrix n *ᵥ x i) j + c * (stepTwoLogDesignMatrix n *ᵥ y i) j := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hmul]
    calc
      a * (stepTwoLogDesignMatrix n *ᵥ x i) j + c * (stepTwoLogDesignMatrix n *ᵥ y i) j - b i j
        = a * (stepTwoLogDesignMatrix n *ᵥ x i) j + c * (stepTwoLogDesignMatrix n *ᵥ y i) j -
            (a + c) * b i j := by rw [hac, one_mul]
      _ = a * ((stepTwoLogDesignMatrix n *ᵥ x i) j - b i j) +
            c * ((stepTwoLogDesignMatrix n *ᵥ y i) j - b i j) := by ring
  rw [hlin]
  let u : ℝ := (stepTwoLogDesignMatrix n *ᵥ x i) j - b i j
  let v : ℝ := (stepTwoLogDesignMatrix n *ᵥ y i) j - b i j
  have hsq : (0 : ℝ) ≤ a * c * (u - v) ^ 2 := mul_nonneg (mul_nonneg ha hc) (sq_nonneg _)
  have hid : a * u ^ 2 + c * v ^ 2 - (a * u + c * v) ^ 2 = a * c * (u - v) ^ 2 := by
    calc
      a * u ^ 2 + c * v ^ 2 - (a * u + c * v) ^ 2
        = a * (a + c) * u ^ 2 + c * (a + c) * v ^ 2 - (a * u + c * v) ^ 2 := by
            rw [hac, mul_one, mul_one]
      _ = a * c * (u - v) ^ 2 := by ring
  linarith [hsq, hid]

/-- Convexity of the open half-space `{ x : Fin m → Fin 2 → ℝ | ∀ i, x i 0 < 0 }`. -/
theorem convex_stepTwoLogCvxDomain (m : ℕ) :
    Convex ℝ (stepTwoLogCvxDomain m) := by
  intro x hx y hy a c ha hc hac i
  have hx' : ∀ i : Fin m, x i 0 < 0 := hx
  have hy' : ∀ i : Fin m, y i 0 < 0 := hy
  change (a • x + c • y) i 0 < 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, zero_add] at hac ⊢
    rw [hac, one_mul]
    exact hy' i
  · have h1 : a * x i 0 < 0 := mul_neg_of_pos_of_neg ha_pos (hx' i)
    have h2 : c * y i 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc (le_of_lt (hy' i))
    linarith

/-! ### Two-subreward testbed specialization (`\S4.2`) -/

/-- Reward-coupled subreward vector `u^{rew}(t) ∈ ℝᵐ` (`1` at selected rewarded arm, `0` else). -/
noncomputable def rewSubreward {m : ℕ} (a : Fin m) (rewarded : Bool) : Fin m → ℝ :=
  if rewarded then oneHotAction m a else 0

lemma rewSubreward_def {m : ℕ} (a : Fin m) (rewarded : Bool) :
    rewSubreward a rewarded = if rewarded then oneHotAction m a else 0 := by
  unfold rewSubreward; rfl

@[simp]
lemma rewSubreward_true {m : ℕ} (a : Fin m) :
    rewSubreward a true = oneHotAction m a := by
  rw [rewSubreward_def]; rfl

@[simp]
lemma rewSubreward_false {m : ℕ} (a : Fin m) :
    rewSubreward a false = 0 := by
  rw [rewSubreward_def]; rfl

/-- Action-perseveration subreward vector `u^{act}(t) = e_{a(t)} ∈ ℝᵐ`. -/
noncomputable def actSubreward {m : ℕ} (a : Fin m) : Fin m → ℝ :=
  oneHotAction m a

lemma actSubreward_def {m : ℕ} (a : Fin m) :
    actSubreward a = oneHotAction m a := by
  unfold actSubreward; rfl

/-- Two-channel subreward trajectory (`w = (1, 1)ᵀ`) specializing `multiSubrewardTrajectory` to
`\S4.2`. -/
def twoSubrewardTrajectory {m n : ℕ} (αRew βRew αAct βAct : Fin m → ℝ)
    (uRew uAct : Fin n → Fin m → ℝ) (t : Fin n) : Fin m → ℝ :=
  multiSubrewardTrajectory ![1, 1] ![αRew, αAct] ![βRew, βAct] ![uRew, uAct] t

lemma twoSubrewardTrajectory_def {m n : ℕ} (αRew βRew αAct βAct : Fin m → ℝ)
    (uRew uAct : Fin n → Fin m → ℝ) (t : Fin n) :
    twoSubrewardTrajectory αRew βRew αAct βAct uRew uAct t =
      multiSubrewardTrajectory ![1, 1] ![αRew, αAct] ![βRew, βAct] ![uRew, uAct] t := by
  unfold twoSubrewardTrajectory; rfl

/-- Decomposition `x(t) = z^{rew}(t) + z^{act}(t)` in the two-subreward testbed (`\S4.2`). -/
theorem twoSubrewardTrajectory_eq_add {m n : ℕ} (αRew βRew αAct βAct : Fin m → ℝ)
    (uRew uAct : Fin n → Fin m → ℝ) (t : Fin n) :
    twoSubrewardTrajectory αRew βRew αAct βAct uRew uAct t =
      valueTrajectory αRew βRew uRew t + valueTrajectory αAct βAct uAct t := by
  ext i
  rw [twoSubrewardTrajectory_def, multiSubrewardTrajectory_def]
  dsimp only
  rw [Fin.sum_univ_two]
  simp

/-- Matrix form `x(t) = diag(F^{rew} Ũ^{rew}(t)) + diag(F^{act} Ũ^{act}(t))` in `\S4.2`. -/
theorem twoSubrewardTrajectory_eq_matrix_add {m n : ℕ} (αRew βRew αAct βAct : Fin m → ℝ)
    (uRew uAct : Fin n → Fin m → ℝ) (t : Fin n) :
    twoSubrewardTrajectory αRew βRew αAct βAct uRew uAct t =
      matrixTrajectory (kernelMatrix αRew βRew) uRew t +
        matrixTrajectory (kernelMatrix αAct βAct) uAct t := by
  rw [twoSubrewardTrajectory_eq_add, valueTrajectory_eq_matrixTrajectory,
    valueTrajectory_eq_matrixTrajectory]

/-! ### Joint non-vacuity witnesses on a concrete 2-armed bandit (`m = 2, n = 2`) -/

/-- Joint non-vacuity witness on a strictly interior 2-armed bandit (`m = 2, n = 2`) verifying
that action one-hotness, parameter feasibility, monotone-decay kernel structure, zero Step II
fitting error, neighboring-column decay, and the log-space bijection hold simultaneously. -/
theorem exists_interior_twoArmed_witness :
    ∃ (y u : Fin 2 → Fin 2 → ℝ) (αStar βStar : Fin 2 → ℝ)
      (GStar : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ t : Fin 2, IsOneHotAction (y t)) ∧
      (∀ i : Fin 2, 0 < αStar i ∧ αStar i < 1 ∧ 0 < βStar i) ∧
      IsParamFeasible αStar βStar ∧
      IsMonotoneDecayMatrix GStar ∧
      stepTwoObj GStar αStar βStar = 0 ∧
      (∀ i (j : ℕ) (hj : j + 1 < 2),
        GStar i ⟨j + 1, hj⟩ = (1 - αStar i) * GStar i ⟨j, Nat.lt_of_succ_lt hj⟩) ∧
      valueTrajectory αStar βStar u = matrixTrajectory GStar u ∧
      (∀ i : Fin 2, logParamVec (αStar i) (βStar i) ∈ {x : Fin 2 → ℝ | x 0 < 0}) := by
  let y : Fin 2 → Fin 2 → ℝ := ![oneHotAction 2 0, oneHotAction 2 1]
  let u : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1] ]
  let αStar : Fin 2 → ℝ := ![1 / 2, 1 / 4]
  let βStar : Fin 2 → ℝ := ![2, 4]
  let GStar : Matrix (Fin 2) (Fin 2) ℝ := kernelMatrix αStar βStar
  have hy : ∀ t : Fin 2, IsOneHotAction (y t) := by
    intro t
    fin_cases t <;> exact isOneHotAction_oneHotAction 2 _
  have hint : ∀ i : Fin 2, 0 < αStar i ∧ αStar i < 1 ∧ 0 < βStar i := by
    intro i
    fin_cases i <;> simp [αStar, βStar] <;> norm_num
  have hfeas : IsParamFeasible αStar βStar := by
    rw [isParamFeasible_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ le_of_lt (hint i).2.2⟩
    exact ⟨le_of_lt (hint i).1, le_of_lt (hint i).2.1⟩
  have hzero : stepTwoObj GStar αStar βStar = 0 :=
    (stepTwoObj_eq_zero_iff GStar αStar βStar).mpr rfl
  refine ⟨y, u, αStar, βStar, GStar, hy, hint, hfeas,
    kernelMatrix_isMonotoneDecayMatrix hfeas, hzero,
    (exact_solution_neighboring_columns hzero).2,
    valueTrajectory_eq_matrixTrajectory αStar βStar u, fun i ↦ ?_⟩
  rcases hint i with ⟨hα0, hα1, hβ⟩
  exact logParamVec_bijOn.mapsTo
    (show (αStar i, βStar i) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2} from ⟨hα0, hα1, hβ⟩)

/-- Joint non-vacuity witness for `exact_solution_global_optimality` on a non-trivial 2-armed
bandit (`m = 2, n = 2`, `u ≠ 0`) where `GStar` is a global minimizer of the relaxed problem
and `(αStar, βStar)` achieves `J^{lb} = J^* = J^{ub} = 2 log 2`. -/
theorem exists_global_optimality_twoArmed_witness :
    ∃ (y u : Fin 2 → Fin 2 → ℝ) (αStar βStar : Fin 2 → ℝ)
      (GStar : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ t : Fin 2, IsOneHotAction (y t)) ∧
      (∀ G, IsMonotoneDecayMatrix G → matrixObjective y u GStar ≤ matrixObjective y u G) ∧
      IsParamFeasible αStar βStar ∧
      stepTwoObj GStar αStar βStar = 0 ∧
      matrixObjective y u GStar = imabObjective y (valueTrajectory αStar βStar u) := by
  let y : Fin 2 → Fin 2 → ℝ := ![oneHotAction 2 0, oneHotAction 2 1]
  let u : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![1, 0] ]
  let αStar : Fin 2 → ℝ := ![0, 0]
  let βStar : Fin 2 → ℝ := ![1, 1]
  let GStar : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hy : ∀ t : Fin 2, IsOneHotAction (y t) := by
    intro t
    fin_cases t <;> exact isOneHotAction_oneHotAction 2 _
  have hfeas : IsParamFeasible αStar βStar := by
    rw [isParamFeasible_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> simp [αStar]
    · fin_cases i <;> simp [βStar]
  have hker : kernelMatrix αStar βStar = GStar := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [αStar, βStar, GStar]
  have hzero : stepTwoObj GStar αStar βStar = 0 :=
    (stepTwoObj_eq_zero_iff GStar αStar βStar).mpr hker
  have hGStar_val : matrixObjective y u GStar = 2 * Real.log 2 := by
    rw [matrixObjective_def, imabObjective_eq_sum_logSumExp_sub hy, Fin.sum_univ_two]
    have hx00 : matrixTrajectory GStar u 0 0 = 0 := by simp [GStar]
    have hx01 : matrixTrajectory GStar u 0 1 = 0 := by simp [GStar]
    have hx10 : matrixTrajectory GStar u 1 0 = 0 := by simp [GStar]
    have hx11 : matrixTrajectory GStar u 1 1 = 0 := by simp [GStar]
    rw [Finset.logSumExp_def, Finset.logSumExp_def,
      Fin.sum_univ_two, Fin.sum_univ_two, hx00, hx01, hx10, hx11]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, oneHotAction_dotProduct,
      hx00, hx11, Real.exp_zero, sub_zero]
    norm_num
    ring
  have hmin : ∀ G, IsMonotoneDecayMatrix G →
      matrixObjective y u GStar ≤ matrixObjective y u G := by
    intro G hG
    rcases isMonotoneDecayMatrix_iff.mp hG with ⟨hnonneg, _⟩
    have hb : 0 ≤ G 0 1 := hnonneg 0 1
    rw [hGStar_val, matrixObjective_def, imabObjective_eq_sum_logSumExp_sub hy, Fin.sum_univ_two]
    have hx00 : matrixTrajectory G u 0 0 = G 0 0 := by
      simp [matrixTrajectory_apply, Fin.sum_univ_two, u]
    have hx01 : matrixTrajectory G u 0 1 = 0 := by
      simp [matrixTrajectory_apply, Fin.sum_univ_two, u]
    have hx10 : matrixTrajectory G u 1 0 = G 0 0 + G 0 1 := by
      simp [matrixTrajectory_apply, Fin.sum_univ_two, u]
    have hx11 : matrixTrajectory G u 1 1 = 0 := by
      simp [matrixTrajectory_apply, Fin.sum_univ_two, u]
    rw [Finset.logSumExp_def, Finset.logSumExp_def,
      Fin.sum_univ_two, Fin.sum_univ_two, hx00, hx01, hx10, hx11]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, oneHotAction_dotProduct,
      hx00, hx11, Real.exp_zero, sub_zero]
    have hmon : Real.log (Real.exp (G 0 0) + 1) ≤ Real.log (Real.exp (G 0 0 + G 0 1) + 1) := by
      refine Real.log_le_log (by positivity) ?_
      have hexp_le : Real.exp (G 0 0) ≤ Real.exp (G 0 0 + G 0 1) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    have hamgm : 2 * Real.exp (G 0 0 / 2) ≤ Real.exp (G 0 0) + 1 := by
      have hsq : 0 ≤ (Real.exp (G 0 0 / 2) - 1) ^ 2 := sq_nonneg _
      have hexp_sq : Real.exp (G 0 0) = Real.exp (G 0 0 / 2) * Real.exp (G 0 0 / 2) := by
        rw [← Real.exp_add]
        ring_nf
      nlinarith
    have hlog_amgm : Real.log 2 + G 0 0 / 2 ≤ Real.log (Real.exp (G 0 0) + 1) := by
      have hpos : 0 < 2 * Real.exp (G 0 0 / 2) := by positivity
      have h1 := Real.log_le_log hpos hamgm
      rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at h1
      exact h1
    linarith
  exact ⟨y, u, αStar, βStar, GStar, hy, hmin, hfeas, hzero,
    (exact_solution_global_optimality hmin hfeas hzero).2.1⟩

end Papers.arxiv_2501_18945

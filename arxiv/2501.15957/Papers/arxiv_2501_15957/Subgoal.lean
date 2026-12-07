module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhu, Yuan Zhang, Joschka Boedecker,
   "Inverse Reinforcement Learning via Convex Optimization", arXiv:2501.15957 (v2),
   https://arxiv.org/abs/2501.15957v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15957.Defs
public import Papers.arxiv_2501_15957.Hyperparameters
public import Papers.arxiv_2501_15957.EpigraphLP
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Matrix

/-!
# Convex Inverse Reinforcement Learning: Subgoal Trajectory Relaxation and Renormalization

Formalizes Section 2.5 of Hao Zhu, Yuan Zhang, and Joschka Boedecker,
*Inverse Reinforcement Learning via Convex Optimization* (`arXiv:2501.15957v2`):

1. **Demonstration trajectory partitions and visited states**: contiguous slices
   `subgoalSegment D t j` of an expert trajectory `D : List (S × A)` and visited-state subsets
   `visitedStates seg : Finset S`, with length, nonemptiness, and partition completeness lemmas.
2. **Restricted transition submatrices `P̃_a` and unconditional invertibility**: restriction
   `subgoalSubmatrix P U a` to `↥U`, row-substochasticity (`0 ≤ P̃_a` and row sums `≤ 1`),
   general Neumann series invertibility (`isUnit_one_sub_smul_of_nonneg_rowSum_le_one` and
   `hasSum_pow_smul_inv_one_sub_of_nonneg_rowSum_le_one`), entrywise nonnegativity and `(1 - γ)⁻¹`
   row-sum bounds on `(I - γ • P̃_{aStar})⁻¹`, unconditional invertibility
   `isUnit_one_sub_smul_subgoalSubmatrix` (resolving the concern at `main.tex` line 205 under the
   standing assumptions `P_a ∈ rowStochastic` and `γ ∈ [0, 1)`), and raw relaxed constraints
   `\eqref{eq:relax_margin}` and `\eqref{eq:relax_optimcond}`.
3. **Barrier row-renormalization**: `renormalizeRowStochastic` divides nonzero nonnegative rows by
   their row sum and replaces zero rows with a self-loop `Pi.single i 1`, yielding
   `renormalizeRowStochastic_mem_rowStochastic` and `subgoalNormalizedP_mem_rowStochastic`.
4. **Full CIRL, hyperparameter, and epigraph LP transfer**: transfer of exact MDP optimality,
   constant-reward feasibility, compactness, convexity, minimizer existence, `λ^max` sparsity
   thresholds, bisection invariants, and epigraph LP equivalence to `subgoalNormalizedP`.

## Main declarations

* `Papers.arxiv_2501_15957.subgoalSegment`, `Papers.arxiv_2501_15957.visitedStates`,
  `Papers.arxiv_2501_15957.nonempty_subgoalSegment_of_strictMono`,
  `Papers.arxiv_2501_15957.nonempty_visitedStates_of_ne_nil`.
* `Papers.arxiv_2501_15957.subgoalSubmatrix`,
  `Papers.arxiv_2501_15957.subgoalSubmatrix_rowSum_le_one`,
  `Papers.arxiv_2501_15957.isUnit_one_sub_smul_of_nonneg_rowSum_le_one`,
  `Papers.arxiv_2501_15957.hasSum_pow_smul_inv_one_sub_of_nonneg_rowSum_le_one`,
  `Papers.arxiv_2501_15957.inv_one_sub_smul_nonneg_of_nonneg_rowSum_le_one`,
  `Papers.arxiv_2501_15957.sum_row_inv_one_sub_smul_le_of_nonneg_rowSum_le_one`,
  `Papers.arxiv_2501_15957.isUnit_one_sub_smul_subgoalSubmatrix`,
  `Papers.arxiv_2501_15957.not_exists_singular_subgoalSubmatrix`,
  `Papers.arxiv_2501_15957.subgoalRelaxMargin`,
  `Papers.arxiv_2501_15957.subgoalRelaxOptimCond`,
  `Papers.arxiv_2501_15957.subgoalRawRegLPFeasibleSet`.
* `Papers.arxiv_2501_15957.renormalizeRowStochastic`,
  `Papers.arxiv_2501_15957.renormalizeRowStochastic_mem_rowStochastic`,
  `Papers.arxiv_2501_15957.subgoalNormalizedP`,
  `Papers.arxiv_2501_15957.subgoalNormalizedP_mem_rowStochastic`.
* `Papers.arxiv_2501_15957.subgoal_bellmanOptimal_iff_policyValue_eq_optValue`,
  `Papers.arxiv_2501_15957.subgoal_const_mem_cirlFeasibleSet`,
  `Papers.arxiv_2501_15957.subgoal_isCompact_cirlFeasibleSet`,
  `Papers.arxiv_2501_15957.subgoal_convexOn_cirlObj`,
  `Papers.arxiv_2501_15957.subgoal_exists_isMinOn_cirlObj`,
  `Papers.arxiv_2501_15957.subgoal_isMinOn_cirlFeasibleSet_zero_of_cirlLambdaMax_le`,
  `Papers.arxiv_2501_15957.subgoal_cirlOptVal_eq_zero_iff_isMinOn_zero`,
  `Papers.arxiv_2501_15957.subgoal_isMinOn_cirlFeasibleSet_iff_isMinOn_regLPFeasibleSet`,
  `Papers.arxiv_2501_15957.subgoal_sInf_regLPObj_eq_sInf_cirlObj`,
  `Papers.arxiv_2501_15957.subgoal_slack_nonpos_of_isMinOn_regLPFeasibleSet`.

## Source correspondence

* `main.tex` (`arXiv:2501.15957v2`):
  *  (lines 174–211): trajectory partition `D_j` and visited states `S_j`
    (lines 181–183), relaxed constraints `\eqref{eq:relax_margin}` (lines 185–194) and
    `\eqref{eq:relax_optimcond}` (lines 196–199), submatrix invertibility note (line 205), and
    row-wise barrier renormalization (lines 206–210).

## Formalization Notes

* Under the standing assumptions of `main.tex` Section 2.1 (`P_a ∈ rowStochastic` and `γ ∈ [0, 1)`),
  the submatrix resolvent `I - γ P̃_{aStar}` is always invertible
  (`not_exists_singular_subgoalSubmatrix`), so the singular-matrix failure worried about in
  `main.tex` line 205 cannot occur; barrier renormalization is needed instead to restore
  stochastic row sums (`P̃_a 1 = 1`) and exact MDP constant-reward invariance.
-/

public section

namespace Papers.arxiv_2501_15957

open Filter Topology
open scoped BigOperators Matrix

/-! ### 1. Demonstration trajectory partitions and visited-state subsets -/

section TrajectoryPartitions

/-- Contiguous subgoal segment `D_j` sliced from demonstration trajectory `D : List (S × A)` by
partition index map `t : Fin (p + 1) → ℕ` over the half-open index range `[t j.castSucc, t j.succ)`
(`main.tex` lines 181–182). -/
@[expose] def subgoalSegment {S A : Type*} {p : ℕ} (D : List (S × A)) (t : Fin (p + 1) → ℕ)
    (j : Fin p) : List (S × A) :=
  (D.take (t j.succ)).drop (t j.castSucc)

/-- Definitional equality for `subgoalSegment`. -/
theorem subgoalSegment_def {S A : Type*} {p : ℕ} (D : List (S × A)) (t : Fin (p + 1) → ℕ)
    (j : Fin p) :
    subgoalSegment D t j = (D.take (t j.succ)).drop (t j.castSucc) :=
  rfl

/-- Length of `subgoalSegment D t j` whenever `t j.succ ≤ D.length`. -/
theorem length_subgoalSegment_of_le {S A : Type*} {p : ℕ} (D : List (S × A))
    {t : Fin (p + 1) → ℕ} {j : Fin p} (hb : t j.succ ≤ D.length) :
    (subgoalSegment D t j).length = t j.succ - t j.castSucc := by
  rw [subgoalSegment_def, List.length_drop, List.length_take_of_le hb]

/-- Length of `subgoalSegment D t j` for any monotone bounded partition `t`. -/
theorem length_subgoalSegment {S A : Type*} {p : ℕ} (D : List (S × A)) {t : Fin (p + 1) → ℕ}
    (ht : Monotone t) (hb : t ⟨p, Nat.lt_succ_self p⟩ ≤ D.length) (j : Fin p) :
    (subgoalSegment D t j).length = t j.succ - t j.castSucc :=
  length_subgoalSegment_of_le D ((ht (Fin.le_last j.succ)).trans hb)

/-- Every segment of a strictly monotone bounded partition is nonempty
(`main.tex` line 182). -/
theorem nonempty_subgoalSegment_of_strictMono {S A : Type*} {p : ℕ} (D : List (S × A))
    {t : Fin (p + 1) → ℕ} (ht : StrictMono t) (hb : t ⟨p, Nat.lt_succ_self p⟩ ≤ D.length)
    (j : Fin p) :
    subgoalSegment D t j ≠ [] := by
  have hlen : 0 < (subgoalSegment D t j).length := by
    rw [length_subgoalSegment D ht.monotone hb j]
    exact Nat.sub_pos_of_lt (ht (Fin.castSucc_lt_succ (i := j)))
  exact List.ne_nil_of_length_pos hlen

private theorem drop_take_append_drop_take {α : Type*} (L : List α) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (L.take b).drop a ++ (L.take c).drop b = (L.take c).drop a := by
  have h1 : (L.take c).drop a = ((L.take c).drop a).take (b - a) ++
      ((L.take c).drop a).drop (b - a) :=
    (List.take_append_drop (b - a) ((L.take c).drop a)).symm
  have htake : ((L.take c).drop a).take (b - a) = (L.take b).drop a := by
    rw [List.take_drop, Nat.add_sub_cancel' hab, List.take_take, Nat.min_eq_left hbc]
  have hdrop : ((L.take c).drop a).drop (b - a) = (L.take c).drop b := by
    rw [List.drop_drop, Nat.add_sub_cancel' hab]
  rw [htake, hdrop] at h1
  exact h1.symm

/-- Concatenating all `subgoalSegment D t j` recovers the prefix `D.take (t ⟨p, ...⟩)` whenever `t`
is monotone. -/
theorem flatten_ofFn_subgoalSegment {S A : Type*} {p : ℕ} (D : List (S × A))
    {t : Fin (p + 1) → ℕ} (ht : Monotone t) :
    (List.ofFn fun j : Fin p ↦ subgoalSegment D t j).flatten =
      (D.take (t ⟨p, Nat.lt_succ_self p⟩)).drop (t 0) := by
  induction p with
  | zero => simp
  | succ p ih =>
    let t' : Fin (p + 1) → ℕ := fun k ↦ t k.castSucc
    have ht' : Monotone t' := fun i j hij ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hij)
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_concat,
      show (fun i : Fin p ↦ subgoalSegment D t i.castSucc) =
        fun i : Fin p ↦ subgoalSegment D t' i from rfl, ih ht']
    have hlast : t' ⟨p, Nat.lt_succ_self p⟩ = t ⟨p, Nat.lt_succ_of_lt (Nat.lt_succ_self p)⟩ := rfl
    have h0 : t' 0 = t 0 := rfl
    rw [h0, hlast]
    exact drop_take_append_drop_take D
      (ht (Fin.zero_le ⟨p, Nat.lt_succ_of_lt (Nat.lt_succ_self p)⟩))
      (ht (Fin.castSucc_le_succ ⟨p, Nat.lt_succ_self p⟩))

/-- When `t 0 = 0` and `t ⟨p, ...⟩ = D.length`, the segments partition `D` completely. -/
theorem flatten_ofFn_subgoalSegment_eq_self {S A : Type*} {p : ℕ} (D : List (S × A))
    {t : Fin (p + 1) → ℕ} (ht : Monotone t) (ht0 : t 0 = 0)
    (htp : t ⟨p, Nat.lt_succ_self p⟩ = D.length) :
    (List.ofFn fun j : Fin p ↦ subgoalSegment D t j).flatten = D := by
  rw [flatten_ofFn_subgoalSegment D ht, ht0, htp, List.drop_zero, List.take_length]

/-- Finite set `S_j` of states visited in a trajectory segment `seg` (`main.tex` line 182). -/
@[expose] def visitedStates {S A : Type*} [DecidableEq S] (seg : List (S × A)) : Finset S :=
  (seg.map Prod.fst).toFinset

/-- Definitional equality for `visitedStates`. -/
theorem visitedStates_def {S A : Type*} [DecidableEq S] (seg : List (S × A)) :
    visitedStates seg = (seg.map Prod.fst).toFinset :=
  rfl

/-- Membership characterization for `visitedStates`. -/
@[simp, grind =]
theorem mem_visitedStates_iff {S A : Type*} [DecidableEq S] {seg : List (S × A)} {s : S} :
    s ∈ visitedStates seg ↔ ∃ a : A, (s, a) ∈ seg := by
  simp [visitedStates_def]

/-- Any nonempty trajectory segment visits at least one state. -/
theorem nonempty_visitedStates_of_ne_nil {S A : Type*} [DecidableEq S] {seg : List (S × A)}
    (hseg : seg ≠ []) :
    (visitedStates seg).Nonempty := by
  cases seg with
  | nil => contradiction
  | cons p tl => exact ⟨p.1, mem_visitedStates_iff.mpr ⟨p.2, by simp⟩⟩

/-- Visited-state set of every segment in a strictly monotone bounded partition is nonempty. -/
theorem nonempty_visitedStates_subgoalSegment {S A : Type*} [DecidableEq S] {p : ℕ}
    (D : List (S × A)) {t : Fin (p + 1) → ℕ} (ht : StrictMono t)
    (hb : t ⟨p, Nat.lt_succ_self p⟩ ≤ D.length) (j : Fin p) :
    (visitedStates (subgoalSegment D t j)).Nonempty :=
  nonempty_visitedStates_of_ne_nil (nonempty_subgoalSegment_of_strictMono D ht hb j)

end TrajectoryPartitions

/-! ### 2. Restricted transition submatrices and unconditional resolvent invertibility -/

section RestrictedSubmatrix

variable {S A : Type*}

/-- Principal transition submatrix `P̃_a` obtained by restricting `P a` to states in `U : Finset S`
(`main.tex` line 199). -/
@[expose] def subgoalSubmatrix (P : A → Matrix S S ℝ) (U : Finset S) : A → Matrix U U ℝ :=
  fun a ↦ Matrix.of fun s s' ↦ P a s.1 s'.1

/-- Definitional equality for `subgoalSubmatrix`. -/
theorem subgoalSubmatrix_def (P : A → Matrix S S ℝ) (U : Finset S) :
    subgoalSubmatrix P U = fun a ↦ Matrix.of fun s s' ↦ P a s.1 s'.1 :=
  rfl

/-- Entrywise evaluation of `subgoalSubmatrix`. -/
@[simp, grind =]
theorem subgoalSubmatrix_apply (P : A → Matrix S S ℝ) (U : Finset S) (a : A) (s s' : U) :
    subgoalSubmatrix P U a s s' = P a s.1 s'.1 :=
  rfl

/-- Entrywise nonnegativity of `subgoalSubmatrix P U a` whenever `P a ∈ Matrix.rowStochastic`. -/
theorem subgoalSubmatrix_nonneg [Fintype S] [DecidableEq S] {P : A → Matrix S S ℝ} {a : A}
    (hPa : P a ∈ Matrix.rowStochastic ℝ S) (U : Finset S) (i j : U) :
    0 ≤ subgoalSubmatrix P U a i j :=
  Matrix.nonneg_of_mem_rowStochastic hPa

/-- Row-substochasticity of `subgoalSubmatrix P U a`: every row sum is at most `1` whenever
`P a ∈ Matrix.rowStochastic` (`main.tex` line 204). -/
theorem subgoalSubmatrix_rowSum_le_one [Fintype S] [DecidableEq S] {P : A → Matrix S S ℝ} {a : A}
    (hPa : P a ∈ Matrix.rowStochastic ℝ S) (U : Finset S) (i : U) :
    ∑ j : U, subgoalSubmatrix P U a i j ≤ 1 := by
  calc ∑ j : U, subgoalSubmatrix P U a i j
      = ∑ s ∈ U, P a i.1 s := by
          simpa [subgoalSubmatrix_apply] using Finset.sum_coe_sort U (fun s ↦ P a i.1 s)
    _ ≤ ∑ s : S, P a i.1 s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun s _ _ ↦
          Matrix.nonneg_of_mem_rowStochastic hPa
    _ = 1 := Matrix.sum_row_of_mem_rowStochastic hPa i.1

end RestrictedSubmatrix

section SubstochasticResolvent

variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma matrix_pow_nonneg {M : Matrix X X ℝ} (hnn : ∀ i j, 0 ≤ M i j) (k : ℕ) (i j : X) :
    0 ≤ (M ^ k) i j := by
  induction k generalizing i j with
  | zero => by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hnn i l) (ih l j)

private lemma neumann_inv_one_sub_smul_of_nonneg_rowSum_le_one {M : Matrix X X ℝ}
    (hnn : ∀ i j, 0 ≤ M i j) (hrow : ∀ i, ∑ j, M i j ≤ 1) {γ : ℝ} (hγ : |γ| < 1) :
    IsUnit ((1 : Matrix X X ℝ) - γ • M) ∧
      HasSum (fun k : ℕ ↦ γ ^ k • M ^ k) ((1 : Matrix X X ℝ) - γ • M)⁻¹ := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have heq : (1 : Matrix X X ℝ) - γ • M = 1 := Subsingleton.elim _ _
    have hzero : (fun k : ℕ ↦ γ ^ k • M ^ k) = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
    have hinv : ((1 : Matrix X X ℝ) - γ • M)⁻¹ = 0 := Subsingleton.elim _ _
    rw [heq]
    refine ⟨isUnit_one, ?_⟩
    rw [← heq, hzero, hinv]
    exact hasSum_zero
  · let _ : NormedRing (Matrix X X ℝ) := Matrix.linftyOpNormedRing
    let _ : NormedSpace ℝ (Matrix X X ℝ) := Matrix.linftyOpNormedSpace
    have hMnorm : ‖M‖ ≤ 1 := by
      rw [Matrix.linfty_opNorm_def]
      norm_cast
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_one]
      simpa [Real.norm_of_nonneg (hnn i _)] using hrow i
    have hlt : ‖γ • M‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg γ) hMnorm).trans_lt hγ
    have hsum : Summable (fun k : ℕ ↦ γ ^ k • M ^ k) :=
      Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦
        Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hlt) fun k ↦ by
          rw [← smul_pow]
          exact (Matrix.norm_apply_le_linfty_opNorm _ i j).trans (norm_pow_le _ _)
    have htele : ∀ N : ℕ,
        ((1 : Matrix X X ℝ) - γ • M) * ∑ k ∈ Finset.range N, γ ^ k • M ^ k = 1 - γ ^ N • M ^ N ∧
        (∑ k ∈ Finset.range N, γ ^ k • M ^ k) * ((1 : Matrix X X ℝ) - γ • M) =
          1 - γ ^ N • M ^ N := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        simp only [← smul_pow] at ih ⊢
        rw [Finset.sum_range_succ, mul_add, add_mul, ih.1, ih.2, sub_mul, mul_sub, Matrix.one_mul,
          Matrix.mul_one, ← pow_succ', ← pow_succ]
        exact ⟨by abel, by abel⟩
    let S : Matrix X X ℝ := ∑' k : ℕ, γ ^ k • M ^ k
    have hrhs : Tendsto (fun N : ℕ ↦ (1 : Matrix X X ℝ) - γ ^ N • M ^ N) atTop (𝓝 1) := by
      simpa [sub_zero] using tendsto_const_nhds.sub hsum.tendsto_atTop_zero
    have hl : ((1 : Matrix X X ℝ) - γ • M) * S = 1 :=
      tendsto_nhds_unique (((continuous_const.matrix_mul continuous_id).tendsto S).comp
        hsum.hasSum.tendsto_sum_nat) (by simpa [Function.comp_def, (htele _).1] using hrhs)
    have hr : S * ((1 : Matrix X X ℝ) - γ • M) = 1 :=
      tendsto_nhds_unique (((continuous_id.matrix_mul continuous_const).tendsto S).comp
        hsum.hasSum.tendsto_sum_nat) (by simpa [Function.comp_def, (htele _).2] using hrhs)
    exact ⟨⟨⟨1 - γ • M, S, hl, hr⟩, rfl⟩, Matrix.inv_eq_right_inv hl ▸ hsum.hasSum⟩

/-- Unconditional invertibility of `I - γ • M` for any entrywise nonnegative row-substochastic
matrix `M` and `|γ| < 1` (covering both `IsEmpty X` and `Nonempty X`). -/
theorem isUnit_one_sub_smul_of_nonneg_rowSum_le_one {M : Matrix X X ℝ}
    (hnn : ∀ i j, 0 ≤ M i j) (hrow : ∀ i, ∑ j, M i j ≤ 1) {γ : ℝ} (hγ : |γ| < 1) :
    IsUnit ((1 : Matrix X X ℝ) - γ • M) :=
  (neumann_inv_one_sub_smul_of_nonneg_rowSum_le_one hnn hrow hγ).1

/-- Neumann series convergence `HasSum (fun k ↦ γ ^ k • M ^ k) (1 - γ • M)⁻¹` for any entrywise
nonnegative row-substochastic matrix `M` and `|γ| < 1`. -/
theorem hasSum_pow_smul_inv_one_sub_of_nonneg_rowSum_le_one {M : Matrix X X ℝ}
    (hnn : ∀ i j, 0 ≤ M i j) (hrow : ∀ i, ∑ j, M i j ≤ 1) {γ : ℝ} (hγ : |γ| < 1) :
    HasSum (fun k : ℕ ↦ γ ^ k • M ^ k) ((1 : Matrix X X ℝ) - γ • M)⁻¹ :=
  (neumann_inv_one_sub_smul_of_nonneg_rowSum_le_one hnn hrow hγ).2

/-- Entrywise nonnegativity of `(1 - γ • M)⁻¹` for nonnegative row-substochastic `M` and
`γ ∈ [0, 1)`. -/
theorem inv_one_sub_smul_nonneg_of_nonneg_rowSum_le_one {M : Matrix X X ℝ}
    (hnn : ∀ i j, 0 ≤ M i j) (hrow : ∀ i, ∑ j, M i j ≤ 1) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (i j : X) :
    0 ≤ ((1 : Matrix X X ℝ) - γ • M)⁻¹ i j := by
  have hγ : |γ| < 1 := abs_lt.mpr ⟨by linarith, hγ₁⟩
  have hentry : HasSum (fun k : ℕ ↦ γ ^ k * (M ^ k) i j)
      (((1 : Matrix X X ℝ) - γ • M)⁻¹ i j) := by
    simpa [Matrix.smul_apply, smul_eq_mul] using Pi.hasSum.mp (Pi.hasSum.mp
      (hasSum_pow_smul_inv_one_sub_of_nonneg_rowSum_le_one hnn hrow hγ) i) j
  exact hentry.tsum_eq ▸ tsum_nonneg fun k ↦
    mul_nonneg (pow_nonneg hγ₀ k) (matrix_pow_nonneg hnn k i j)

/-- Row sums of `(1 - γ • M)⁻¹` are bounded above by `(1 - γ)⁻¹` for nonnegative row-substochastic
`M` and `γ ∈ [0, 1)`. -/
theorem sum_row_inv_one_sub_smul_le_of_nonneg_rowSum_le_one {M : Matrix X X ℝ}
    (hnn : ∀ i j, 0 ≤ M i j) (hrow : ∀ i, ∑ j, M i j ≤ 1) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (i : X) :
    ∑ j : X, ((1 : Matrix X X ℝ) - γ • M)⁻¹ i j ≤ (1 - γ)⁻¹ := by
  set A : Matrix X X ℝ := (1 : Matrix X X ℝ) - γ • M
  have hγ : |γ| < 1 := abs_lt.mpr ⟨by linarith, hγ₁⟩
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_one_sub_smul_of_nonneg_rowSum_le_one hnn hrow hγ)
  have hA1 : ∀ j : X, 1 - γ ≤ (A *ᵥ 1) j := fun j ↦ by
    have hrowA : (A *ᵥ 1) j = 1 - γ * ∑ k : X, M j k := by
      simp only [A, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    rw [hrowA]
    have hle : γ * ∑ k : X, M j k ≤ γ * 1 := mul_le_mul_of_nonneg_left (hrow j) hγ₀
    linarith
  have hinv_nn : ∀ j : X, 0 ≤ A⁻¹ i j :=
    inv_one_sub_smul_nonneg_of_nonneg_rowSum_le_one hnn hrow hγ₀ hγ₁ i
  have hbound : (1 - γ) * ∑ j : X, A⁻¹ i j ≤ 1 := by
    calc (1 - γ) * ∑ j : X, A⁻¹ i j
        = ∑ j : X, A⁻¹ i j * (1 - γ) := by rw [Finset.mul_sum]; simp [mul_comm]
      _ ≤ ∑ j : X, A⁻¹ i j * (A *ᵥ 1) j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hA1 j) (hinv_nn j)
      _ = (A⁻¹ *ᵥ (A *ᵥ 1)) i := rfl
      _ = 1 := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]; rfl
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  simpa using (le_inv_mul_iff₀ h1γ).mpr hbound

end SubstochasticResolvent

section SubmatrixInvertibility

variable {S A : Type*} [Fintype S] [DecidableEq S]

/-- Unconditional invertibility of `I - γ • subgoalSubmatrix P U aStar` for any `U : Finset S`,
`P aStar ∈ Matrix.rowStochastic ℝ S`, and `|γ| < 1` (resolving `main.tex` line 205 without needing
renormalization for invertibility). -/
theorem isUnit_one_sub_smul_subgoalSubmatrix {P : A → Matrix S S ℝ} {aStar : A}
    (hPa : P aStar ∈ Matrix.rowStochastic ℝ S) (U : Finset S) {γ : ℝ} (hγ : |γ| < 1) :
    IsUnit ((1 : Matrix U U ℝ) - γ • subgoalSubmatrix P U aStar) :=
  isUnit_one_sub_smul_of_nonneg_rowSum_le_one
    (subgoalSubmatrix_nonneg hPa U) (subgoalSubmatrix_rowSum_le_one hPa U) hγ

/-- Neumann series representation of `(I - γ • subgoalSubmatrix P U aStar)⁻¹`. -/
theorem hasSum_pow_smul_inv_one_sub_subgoalSubmatrix {P : A → Matrix S S ℝ} {aStar : A}
    (hPa : P aStar ∈ Matrix.rowStochastic ℝ S) (U : Finset S) {γ : ℝ} (hγ : |γ| < 1) :
    HasSum (fun k : ℕ ↦ γ ^ k • (subgoalSubmatrix P U aStar) ^ k)
      ((1 : Matrix U U ℝ) - γ • subgoalSubmatrix P U aStar)⁻¹ :=
  hasSum_pow_smul_inv_one_sub_of_nonneg_rowSum_le_one
    (subgoalSubmatrix_nonneg hPa U) (subgoalSubmatrix_rowSum_le_one hPa U) hγ

/-- Entrywise nonnegativity of `(I - γ • subgoalSubmatrix P U aStar)⁻¹` for `γ ∈ [0, 1)`. -/
theorem inv_one_sub_smul_subgoalSubmatrix_nonneg {P : A → Matrix S S ℝ} {aStar : A}
    (hPa : P aStar ∈ Matrix.rowStochastic ℝ S) (U : Finset S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (i j : U) :
    0 ≤ ((1 : Matrix U U ℝ) - γ • subgoalSubmatrix P U aStar)⁻¹ i j :=
  inv_one_sub_smul_nonneg_of_nonneg_rowSum_le_one
    (subgoalSubmatrix_nonneg hPa U) (subgoalSubmatrix_rowSum_le_one hPa U) hγ₀ hγ₁ i j

/-- Row-sum bound `(1 - γ)⁻¹` for `(I - γ • subgoalSubmatrix P U aStar)⁻¹` when `γ ∈ [0, 1)`. -/
theorem sum_row_inv_one_sub_smul_subgoalSubmatrix_le {P : A → Matrix S S ℝ} {aStar : A}
    (hPa : P aStar ∈ Matrix.rowStochastic ℝ S) (U : Finset S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (i : U) :
    ∑ j : U, ((1 : Matrix U U ℝ) - γ • subgoalSubmatrix P U aStar)⁻¹ i j ≤ (1 - γ)⁻¹ :=
  sum_row_inv_one_sub_smul_le_of_nonneg_rowSum_le_one
    (subgoalSubmatrix_nonneg hPa U) (subgoalSubmatrix_rowSum_le_one hPa U) hγ₀ hγ₁ i

/-- Explicit refutation of singular `I - γ • P̃_{aStar}` under standing assumptions
`∀ a, P a ∈ rowStochastic` and `γ ∈ [0, 1)` (`main.tex` line 205). -/
theorem not_exists_singular_subgoalSubmatrix :
    ¬ ∃ (P : A → Matrix S S ℝ) (aStar : A) (U : Finset S) (γ : ℝ),
        (∀ a, P a ∈ Matrix.rowStochastic ℝ S) ∧ 0 ≤ γ ∧ γ < 1 ∧
          ¬ IsUnit ((1 : Matrix U U ℝ) - γ • subgoalSubmatrix P U aStar) := by
  rintro ⟨P, aStar, U, γ, hP, hγ₀, hγ₁, hns⟩
  exact hns (isUnit_one_sub_smul_subgoalSubmatrix (hP aStar) U (abs_lt.mpr ⟨by linarith, hγ₁⟩))

end SubmatrixInvertibility

section RawRelaxedConstraints

variable {S A : Type*} [DecidableEq S]

/-- Raw relaxed epigraph margin constraints `\eqref{eq:relax_margin}` on `subgoalSubmatrix P U`
(`main.tex` lines 185–194). -/
@[expose] def subgoalRelaxMargin (P : A → Matrix S S ℝ) (U : Finset S) (aStar : A) (γ : ℝ)
    (r s : U → ℝ) : Prop :=
  ∀ i : U, ∀ a : A, a ≠ aStar → 0 ≤ cirlMarginDiff (subgoalSubmatrix P U) aStar γ a r i + s i

/-- Definitional formula for `subgoalRelaxMargin`. -/
theorem subgoalRelaxMargin_def (P : A → Matrix S S ℝ) (U : Finset S) (aStar : A) (γ : ℝ)
    (r s : U → ℝ) :
    subgoalRelaxMargin P U aStar γ r s =
      ∀ i : U, ∀ a : A, a ≠ aStar →
        0 ≤ cirlMarginDiff (subgoalSubmatrix P U) aStar γ a r i + s i :=
  rfl

/-- Row-vector form of `subgoalRelaxMargin` matching `\eqref{eq:relax_margin}` directly. -/
theorem subgoalRelaxMargin_iff_row_dot (P : A → Matrix S S ℝ) (U : Finset S) (aStar : A) (γ : ℝ)
    (r s : U → ℝ) :
    subgoalRelaxMargin P U aStar γ r s ↔
      ∀ i : U, ∀ a : A, a ≠ aStar →
        0 ≤ (subgoalSubmatrix P U aStar i - subgoalSubmatrix P U a i) ⬝ᵥ
          (((1 : Matrix U U ℝ) - γ • subgoalSubmatrix P U aStar)⁻¹ *ᵥ r) + s i := by
  simp [subgoalRelaxMargin_def, cirlMarginDiff_eq_row_dot_mdpValue, mdpValue_def]

/-- Raw relaxed Bellman optimality constraints `\eqref{eq:relax_optimcond}` on
`subgoalSubmatrix P U` (`main.tex` lines 196–198). -/
@[expose] def subgoalRelaxOptimCond (P : A → Matrix S S ℝ) (U : Finset S) (aStar : A) (γ : ℝ)
    (r : U → ℝ) : Prop :=
  ∀ a : A, a ≠ aStar →
    0 ≤ (subgoalSubmatrix P U aStar - subgoalSubmatrix P U a) *ᵥ
      mdpValue (subgoalSubmatrix P U) aStar γ r

/-- Definitional formula for `subgoalRelaxOptimCond`. -/
theorem subgoalRelaxOptimCond_def (P : A → Matrix S S ℝ) (U : Finset S) (aStar : A) (γ : ℝ)
    (r : U → ℝ) :
    subgoalRelaxOptimCond P U aStar γ r =
      ∀ a : A, a ≠ aStar →
        0 ≤ (subgoalSubmatrix P U aStar - subgoalSubmatrix P U a) *ᵥ
          mdpValue (subgoalSubmatrix P U) aStar γ r :=
  rfl

/-- Feasible set of the raw unrenormalized relaxed epigraph LP defined by
`\eqref{eq:relax_margin}`, `\eqref{eq:relax_optimcond}`, and box constraints `|r u| ≤ rMax`
(`main.tex` lines 185–200). -/
@[expose] def subgoalRawRegLPFeasibleSet (P : A → Matrix S S ℝ) (U : Finset S) (aStar : A)
    (γ rMax : ℝ) : Set ((U → ℝ) × (U → ℝ)) :=
  {rs | subgoalRelaxMargin P U aStar γ rs.1 rs.2 ∧
    subgoalRelaxOptimCond P U aStar γ rs.1 ∧
    ∀ u : U, -rMax ≤ rs.1 u ∧ rs.1 u ≤ rMax}

/-- Definitional equality for `subgoalRawRegLPFeasibleSet`. -/
theorem subgoalRawRegLPFeasibleSet_def (P : A → Matrix S S ℝ) (U : Finset S) (aStar : A)
    (γ rMax : ℝ) :
    subgoalRawRegLPFeasibleSet P U aStar γ rMax =
      {rs | subgoalRelaxMargin P U aStar γ rs.1 rs.2 ∧
        subgoalRelaxOptimCond P U aStar γ rs.1 ∧
        ∀ u : U, -rMax ≤ rs.1 u ∧ rs.1 u ≤ rMax} :=
  rfl

/-- Membership characterization for `subgoalRawRegLPFeasibleSet`. -/
@[simp, grind =]
theorem mem_subgoalRawRegLPFeasibleSet_iff {P : A → Matrix S S ℝ} {U : Finset S} {aStar : A}
    {γ rMax : ℝ} {rs : (U → ℝ) × (U → ℝ)} :
    rs ∈ subgoalRawRegLPFeasibleSet P U aStar γ rMax ↔
      subgoalRelaxMargin P U aStar γ rs.1 rs.2 ∧
        subgoalRelaxOptimCond P U aStar γ rs.1 ∧
        ∀ u : U, -rMax ≤ rs.1 u ∧ rs.1 u ≤ rMax :=
  Iff.rfl

/-- `subgoalRawRegLPFeasibleSet` coincides identically with `regLPFeasibleSet` evaluated on the
submatrix family `subgoalSubmatrix P U`. -/
theorem subgoalRawRegLPFeasibleSet_eq_regLPFeasibleSet (P : A → Matrix S S ℝ) (U : Finset S)
    (aStar : A) (γ rMax : ℝ) :
    subgoalRawRegLPFeasibleSet P U aStar γ rMax =
      regLPFeasibleSet (subgoalSubmatrix P U) aStar γ rMax := by
  ext rs
  simp [mem_subgoalRawRegLPFeasibleSet_iff, subgoalRelaxMargin_def, subgoalRelaxOptimCond_def,
    mem_regLPFeasibleSet_iff]

/-- `(0, 0)` belongs to `subgoalRawRegLPFeasibleSet` whenever `0 ≤ rMax`. -/
theorem zero_mem_subgoalRawRegLPFeasibleSet (P : A → Matrix S S ℝ) (U : Finset S) (aStar : A)
    (γ : ℝ) {rMax : ℝ} (hrMax : 0 ≤ rMax) :
    (0 : (U → ℝ) × (U → ℝ)) ∈ subgoalRawRegLPFeasibleSet P U aStar γ rMax := by
  rw [subgoalRawRegLPFeasibleSet_eq_regLPFeasibleSet]
  exact zero_mem_regLPFeasibleSet (subgoalSubmatrix P U) aStar γ hrMax

end RawRelaxedConstraints

/-! ### 3. Barrier row-renormalization (`main.tex` lines 206–210) -/

section BarrierRenormalization

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Row-wise barrier renormalization of a matrix `M : Matrix X X ℝ` (`main.tex` lines 207–209):
rows with nonzero sum are normalized by dividing by their row sum, while zero-sum rows receive a
self-loop `Pi.single i 1`. -/
@[expose] noncomputable def renormalizeRowStochastic (M : Matrix X X ℝ) : Matrix X X ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if ∑ k : X, M i k = 0 then (if i = j then 1 else 0) else M i j / ∑ k : X, M i k

/-- Definitional equality for `renormalizeRowStochastic`. -/
theorem renormalizeRowStochastic_def (M : Matrix X X ℝ) :
    renormalizeRowStochastic M = by
      classical
      exact Matrix.of fun i j ↦
        if ∑ k : X, M i k = 0 then (if i = j then 1 else 0) else M i j / ∑ k : X, M i k := by
  classical
  rfl

/-- Entrywise evaluation of `renormalizeRowStochastic`. -/
@[simp, grind =]
theorem renormalizeRowStochastic_apply (M : Matrix X X ℝ) (i j : X) :
    renormalizeRowStochastic M i j = by
      classical
      exact if ∑ k : X, M i k = 0 then (if i = j then 1 else 0) else M i j / ∑ k : X, M i k := by
  classical
  rfl

omit [DecidableEq X] in
/-- For an entrywise nonnegative row `M i`, vanishing of the row sum is equivalent to vanishing of
the entire row `M i = 0`. -/
theorem sum_row_eq_zero_iff_of_nonneg {M : Matrix X X ℝ} {i : X} (hnn : ∀ j : X, 0 ≤ M i j) :
    ∑ j : X, M i j = 0 ↔ M i = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hnn j)]
  simp [funext_iff]

/-- Row-sum nonzero branch of `renormalizeRowStochastic`. -/
theorem renormalizeRowStochastic_eq_div_of_sum_ne_zero {M : Matrix X X ℝ} {i : X}
    (hsum : ∑ k : X, M i k ≠ 0) (j : X) :
    renormalizeRowStochastic M i j = M i j / ∑ k : X, M i k := by
  simp [renormalizeRowStochastic_apply, hsum]

/-- Row-sum zero branch of `renormalizeRowStochastic` as `Pi.single i 1`. -/
theorem renormalizeRowStochastic_eq_single_of_sum_eq_zero {M : Matrix X X ℝ} {i : X}
    (hsum : ∑ k : X, M i k = 0) :
    renormalizeRowStochastic M i = Pi.single i (1 : ℝ) := by
  ext j
  simp [renormalizeRowStochastic_apply, hsum, Pi.single_apply, eq_comm]

/-- For a nonnegative nonzero row `M i ≠ 0`, `renormalizeRowStochastic` normalizes the row by its
row sum (`main.tex` line 207). -/
theorem renormalizeRowStochastic_eq_div_of_row_ne_zero {M : Matrix X X ℝ} {i : X}
    (hnn : ∀ j : X, 0 ≤ M i j) (hne : M i ≠ 0) (j : X) :
    renormalizeRowStochastic M i j = M i j / ∑ k : X, M i k :=
  renormalizeRowStochastic_eq_div_of_sum_ne_zero
    (mt (sum_row_eq_zero_iff_of_nonneg hnn).mp hne) j

/-- For a zero row `M i = 0`, `renormalizeRowStochastic` installs the self-loop barrier
`Pi.single i 1` (`main.tex` line 208). -/
theorem renormalizeRowStochastic_eq_single_of_row_eq_zero {M : Matrix X X ℝ} {i : X}
    (heq : M i = 0) :
    renormalizeRowStochastic M i = Pi.single i (1 : ℝ) :=
  renormalizeRowStochastic_eq_single_of_sum_eq_zero (by simp [heq])

/-- Any entrywise nonnegative matrix becomes row-stochastic after `renormalizeRowStochastic`
(`main.tex` lines 206–209). -/
theorem renormalizeRowStochastic_mem_rowStochastic {M : Matrix X X ℝ}
    (hnn : ∀ i j : X, 0 ≤ M i j) :
    renormalizeRowStochastic M ∈ Matrix.rowStochastic ℝ X := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [renormalizeRowStochastic_apply]
    split_ifs with hsum hij
    · exact zero_le_one
    · exact le_rfl
    · exact div_nonneg (hnn i j) (Finset.sum_nonneg fun k _ ↦ hnn i k)
  · by_cases hsum : ∑ k : X, M i k = 0
    · rw [renormalizeRowStochastic_eq_single_of_sum_eq_zero hsum]
      simp [Pi.single_apply]
    · simp_rw [renormalizeRowStochastic_eq_div_of_sum_ne_zero hsum]
      rw [← Finset.sum_div, div_self hsum]

/-- `renormalizeRowStochastic` acts as the identity on matrices that are already row-stochastic. -/
theorem renormalizeRowStochastic_eq_self_of_mem_rowStochastic {M : Matrix X X ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ X) :
    renormalizeRowStochastic M = M := by
  ext i j
  rw [renormalizeRowStochastic_eq_div_of_sum_ne_zero
    (by rw [Matrix.sum_row_of_mem_rowStochastic hM i]; exact one_ne_zero),
    Matrix.sum_row_of_mem_rowStochastic hM i, div_one]

/-- Barrier-renormalized transition submatrices `P̃_a` on state subset `U : Finset S`
(`main.tex` lines 206–210). -/
@[expose] noncomputable def subgoalNormalizedP {S A : Type*} [DecidableEq S]
    (P : A → Matrix S S ℝ) (U : Finset S) (a : A) : Matrix U U ℝ :=
  renormalizeRowStochastic (subgoalSubmatrix P U a)

/-- Definitional equality for `subgoalNormalizedP`. -/
theorem subgoalNormalizedP_def {S A : Type*} [DecidableEq S]
    (P : A → Matrix S S ℝ) (U : Finset S) (a : A) :
    subgoalNormalizedP P U a = renormalizeRowStochastic (subgoalSubmatrix P U a) :=
  rfl

/-- Every normalized subgoal transition matrix `subgoalNormalizedP P U a` is row-stochastic
whenever `P a ∈ Matrix.rowStochastic ℝ S`. -/
theorem subgoalNormalizedP_mem_rowStochastic {S A : Type*} [Fintype S] [DecidableEq S]
    {P : A → Matrix S S ℝ} {a : A} (hPa : P a ∈ Matrix.rowStochastic ℝ S) (U : Finset S) :
    subgoalNormalizedP P U a ∈ Matrix.rowStochastic ℝ U :=
  renormalizeRowStochastic_mem_rowStochastic (subgoalSubmatrix_nonneg hPa U)

end BarrierRenormalization

/-! ### 4. CIRL, hyperparameter, and epigraph LP theorem transfer to normalized subgoals -/

section SubgoalTransferWithFintype

variable {S A : Type*} [Fintype S] [DecidableEq S]

/-- Resolvent invertibility for `subgoalNormalizedP P (visitedStates seg) aStar`
when `|γ| < 1`. -/
theorem subgoal_isUnit_one_sub_smul {P : A → Matrix S S ℝ} {aStar : A}
    (hPa : P aStar ∈ Matrix.rowStochastic ℝ S) (seg : List (S × A)) {γ : ℝ} (hγ : |γ| < 1) :
    IsUnit ((1 : Matrix (visitedStates seg) (visitedStates seg) ℝ) -
      γ • subgoalNormalizedP P (visitedStates seg) aStar) :=
  isUnit_one_sub_smul_of_mem_rowStochastic
    (subgoalNormalizedP_mem_rowStochastic hPa (visitedStates seg)) hγ

/-- For `0 < γ < 1`, the CIRL Bellman optimality inequalities on
`subgoalNormalizedP P (visitedStates seg)` characterize exact MDP optimality
`policyValue = optValue` on the visited-state sub-MDP. -/
theorem subgoal_bellmanOptimal_iff_policyValue_eq_optValue [Fintype A] [Nonempty A]
    {P : A → Matrix S S ℝ} (hP : ∀ a, P a ∈ Matrix.rowStochastic ℝ S) (seg : List (S × A))
    (aStar : A) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (r : visitedStates seg → ℝ) :
    (∀ a, a ≠ aStar →
        0 ≤ (subgoalNormalizedP P (visitedStates seg) aStar -
          subgoalNormalizedP P (visitedStates seg) a) *ᵥ
            mdpValue (subgoalNormalizedP P (visitedStates seg)) aStar γ r) ↔
      ProbabilityTheory.policyValue
          (toPMF (subgoalNormalizedP P (visitedStates seg))
            fun a ↦ subgoalNormalizedP_mem_rowStochastic (hP a) (visitedStates seg))
          (fun s _ ↦ r s) hγ₀.le hγ₁ (fun _ ↦ aStar) =
        ProbabilityTheory.optValue
          (toPMF (subgoalNormalizedP P (visitedStates seg))
            fun a ↦ subgoalNormalizedP_mem_rowStochastic (hP a) (visitedStates seg))
          (fun s _ ↦ r s) hγ₀.le hγ₁ :=
  bellmanOptimal_iff_policyValue_eq_optValue
    (fun a ↦ subgoalNormalizedP_mem_rowStochastic (hP a) (visitedStates seg)) aStar hγ₀ hγ₁ r

/-- Constant rewards `fun _ ↦ c` with `|c| ≤ rMax` are feasible on `subgoalNormalizedP`. -/
theorem subgoal_const_mem_cirlFeasibleSet {P : A → Matrix S S ℝ}
    (hP : ∀ a, P a ∈ Matrix.rowStochastic ℝ S) (seg : List (S × A)) (aStar : A) {γ : ℝ}
    (hγ : |γ| < 1) {rMax c : ℝ} (hc : |c| ≤ rMax) :
    (fun _ : visitedStates seg ↦ c) ∈
      cirlFeasibleSet (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax :=
  const_mem_cirlFeasibleSet
    (fun a ↦ subgoalNormalizedP_mem_rowStochastic (hP a) (visitedStates seg)) aStar hγ hc

end SubgoalTransferWithFintype

section SubgoalTransfer

variable {S A : Type*} [DecidableEq S]

/-- Compactness of the subgoal CIRL feasible set. -/
theorem subgoal_isCompact_cirlFeasibleSet (P : A → Matrix S S ℝ) (seg : List (S × A))
    (aStar : A) (γ rMax : ℝ) :
    IsCompact (cirlFeasibleSet (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax) :=
  isCompact_cirlFeasibleSet (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax

/-- Global convexity of the subgoal CIRL objective for `0 ≤ λ`. -/
theorem subgoal_convexOn_cirlObj [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (seg : List (S × A)) (aStar : A) (γ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (cirlObj (subgoalNormalizedP P (visitedStates seg)) aStar γ lam) :=
  convexOn_cirlObj (subgoalNormalizedP P (visitedStates seg)) aStar γ hlam

/-- Existence of a global minimizer for the subgoal CIRL problem whenever `0 ≤ rMax`. -/
theorem subgoal_exists_isMinOn_cirlObj [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (seg : List (S × A)) (aStar : A) (γ : ℝ) {rMax : ℝ}
    (hrMax : 0 ≤ rMax) (lam : ℝ) :
    ∃ r ∈ cirlFeasibleSet (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax,
      IsMinOn (cirlObj (subgoalNormalizedP P (visitedStates seg)) aStar γ lam)
        (cirlFeasibleSet (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax) r :=
  exists_isMinOn_cirlObj (subgoalNormalizedP P (visitedStates seg)) aStar γ hrMax lam

/-- Critical threshold `λ^max` for `subgoalNormalizedP`: if `0 ≤ rMax` and `cirlLambdaMax ≤ λ`,
then `r = 0` is feasible and optimal on the subgoal CIRL problem. -/
theorem subgoal_isMinOn_cirlFeasibleSet_zero_of_cirlLambdaMax_le [Fintype A] [DecidableEq A]
    [Nontrivial A] (P : A → Matrix S S ℝ) (seg : List (S × A)) (aStar : A) (γ : ℝ) {rMax lam : ℝ}
    (hrMax : 0 ≤ rMax)
    (hlam : cirlLambdaMax (subgoalNormalizedP P (visitedStates seg)) aStar γ ≤ lam) :
    (0 : visitedStates seg → ℝ) ∈
        cirlFeasibleSet (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax ∧
      IsMinOn (cirlObj (subgoalNormalizedP P (visitedStates seg)) aStar γ lam)
        (cirlFeasibleSet (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax) 0 :=
  isMinOn_cirlFeasibleSet_zero_of_cirlLambdaMax_le
    (subgoalNormalizedP P (visitedStates seg)) aStar γ hrMax hlam

/-- Zero optimal-value characterization for the subgoal CIRL problem. -/
theorem subgoal_cirlOptVal_eq_zero_iff_isMinOn_zero [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (seg : List (S × A)) (aStar : A) (γ : ℝ) {rMax : ℝ}
    (hrMax : 0 ≤ rMax) (lam : ℝ) :
    cirlOptVal (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax lam = 0 ↔
      IsMinOn (cirlObj (subgoalNormalizedP P (visitedStates seg)) aStar γ lam)
        (cirlFeasibleSet (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax) 0 :=
  cirlOptVal_eq_zero_iff_isMinOn_zero
    (subgoalNormalizedP P (visitedStates seg)) aStar γ hrMax lam

/-- Bisection auto-tuning step invariant on the subgoal CIRL problem. -/
theorem subgoal_cirlBisection_step_invariant [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (seg : List (S × A)) (aStar : A) (γ : ℝ) {rMax : ℝ}
    (hrMax : 0 ≤ rMax) {lbdLow lbdUp : ℝ} (hlow₀ : 0 ≤ lbdLow)
    (hlow : lbdLow < cirlConstrainedLambdaMax
      (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax)
    (hup : cirlConstrainedLambdaMax
      (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax ≤ lbdUp) :
    let mid := (lbdLow + lbdUp) / 2
    (cirlOptVal (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax mid = 0 →
      cirlConstrainedLambdaMax (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax ≤ mid ∧
        mid - lbdLow = (lbdUp - lbdLow) / 2) ∧
    (cirlOptVal (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax mid < 0 →
      mid < cirlConstrainedLambdaMax (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax ∧
        lbdUp - mid = (lbdUp - lbdLow) / 2) :=
  cirlBisection_step_invariant
    (subgoalNormalizedP P (visitedStates seg)) aStar γ hrMax hlow₀ hlow hup

/-- Minimizer equivalence between the subgoal CIRL problem and its epigraph LP reformulation
(`main.tex` line 202). -/
theorem subgoal_isMinOn_cirlFeasibleSet_iff_isMinOn_regLPFeasibleSet [Fintype A] [DecidableEq A]
    [Nontrivial A] (P : A → Matrix S S ℝ) (seg : List (S × A)) (aStar : A) (γ rMax lam : ℝ)
    (r : visitedStates seg → ℝ) :
    IsMinOn (cirlObj (subgoalNormalizedP P (visitedStates seg)) aStar γ lam)
        (cirlFeasibleSet (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax) r ↔
      IsMinOn (regLPObj lam)
        (regLPFeasibleSet (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax)
        (r, optSlack (subgoalNormalizedP P (visitedStates seg)) aStar γ r) :=
  isMinOn_cirlFeasibleSet_iff_isMinOn_regLPFeasibleSet
    (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax lam r

/-- Optimal value equivalence between the subgoal epigraph LP and the subgoal CIRL problem. -/
theorem subgoal_sInf_regLPObj_eq_sInf_cirlObj [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (seg : List (S × A)) (aStar : A) (γ : ℝ) {rMax : ℝ}
    (hrMax : 0 ≤ rMax) (lam : ℝ) :
    sInf (regLPObj lam ''
        regLPFeasibleSet (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax) =
      sInf (cirlObj (subgoalNormalizedP P (visitedStates seg)) aStar γ lam ''
        cirlFeasibleSet (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax) :=
  sInf_regLPObj_eq_sInf_cirlObj (subgoalNormalizedP P (visitedStates seg)) aStar γ hrMax lam

/-- Every optimal epigraph slack vector of the subgoal LP satisfies `s ≤ 0` entrywise. -/
theorem subgoal_slack_nonpos_of_isMinOn_regLPFeasibleSet (P : A → Matrix S S ℝ)
    (seg : List (S × A)) (aStar : A) {γ rMax lam : ℝ}
    {rs : (visitedStates seg → ℝ) × (visitedStates seg → ℝ)}
    (hrs : rs ∈ regLPFeasibleSet (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax)
    (hmin : IsMinOn (regLPObj lam)
      (regLPFeasibleSet (subgoalNormalizedP P (visitedStates seg)) aStar γ rMax) rs)
    (i : visitedStates seg) :
    rs.2 i ≤ 0 :=
  slack_nonpos_of_isMinOn_regLPFeasibleSet hrs hmin i

/-- Inequality constraint count `2 * |S_j| * |A|` for the subgoal epigraph LP (`main.tex` lines
169, 202). -/
theorem subgoal_regLP_constraint_count (seg : List (S × A)) [Fintype A] [Nonempty A] :
    Fintype.card (visitedStates seg) * (Fintype.card A - 1) +
        Fintype.card (visitedStates seg) * (Fintype.card A - 1) +
        2 * Fintype.card (visitedStates seg) =
      2 * (visitedStates seg).card * Fintype.card A := by
  rw [regLP_constraint_count (visitedStates seg) A, Fintype.card_coe]

end SubgoalTransfer

end Papers.arxiv_2501_15957

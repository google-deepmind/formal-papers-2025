module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas Mifrani, Dominikus Noll, "Linear
   programming for finite-horizon vector-valued Markov decision processes", arXiv:2502.13697,
   https://arxiv.org/abs/2502.13697v3, DOI: https://doi.org/10.61208/pjo-2025-028. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2502_13697.LPFormulation
public import Papers.arxiv_2502_13697.VectorLP

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consequences of the LP Equivalence, Regular Bases, and Sparsity

This module formalizes Section 4, the regular-basis theory of Sections 5–6, and the Appendix of
Mifrani and Noll's finite-horizon vector-valued Markov decision process (vMDP) framework:

1. **Section 4 — Consequences of the Main Theorem**: bridge `stateActionFreqSet = lpFeasibleSet`,
   Evans–Steuer positive-weight scalarization (Corollary 4.2 `\label{cor3}`), existence of
   efficient policies, LP solutions, and basic feasible solutions (Proposition 4.3 `\label{prop5}`),
   efficient value-set coincidence `efficientValSet lpValueSet = efficientValSet valueSet`, and the
   canonical bijection `regularEfficientPolicyEquivEfficientLP` between regular efficient policies
   and efficient LP solutions.
2. **Regular Bases, Triangular Structure, and Appendix Sparsity**: regular bases
   `regularBasis sel`, canonical reindexing `rowIdxEquivRegularBasis sel`, unit block
   lower-triangular structure and determinant `1` of `A_B`, nonnegativity of `A_B⁻¹`, basic
   feasibility of `stateActionFreq (detPolicy sel)`, Definition 6.2 (`IsRegularBasis`,
   `IsRegularBFS`, `HasRegularBFS`), and Appendix sparsity bounds, positive-transition exact
   nonzero counts, and fill-density simplification.

## Main declarations

- `VMDP.stateActionFreqSet_eq_lpFeasibleSet`, `VMDP.isEfficientLP_iff_exists_pos_weight`,
  `VMDP.isEfficientPolicy_iff_exists_pos_weight`, `VMDP.exists_efficient_isBFS`,
  `VMDP.exists_isEfficientLP`, `VMDP.exists_isEfficientPolicy`,
  `VMDP.efficientValSet_lpValueSet_eq`, `VMDP.regularEfficientPolicyEquivEfficientLP`.
- `VMDP.regularBasisVar`, `VMDP.regularBasis`, `VMDP.rowIdxEquivRegularBasis`,
  `VMDP.regularBasisMatrix`, `VMDP.regularBasis_det_eq_one`, `VMDP.isLPBasis_regularBasis`,
  `VMDP.basicSolution_regularBasis_eq_stateActionFreq`, `VMDP.isBasicFeasibleFor_regularBasis`,
  `VMDP.basisInv_regularBasis_nonneg`, `VMDP.regularBasis_injective`, `VMDP.card_regularBases`,
  `VMDP.IsRegularBasis`, `VMDP.IsRegularBFS`, `VMDP.HasRegularBFS`,
  `VMDP.card_nonzero_constraintMatrix_le`, `VMDP.card_nonzero_constraintMatrix_of_pos`,
  `VMDP.card_nonzero_regularBasisSubmatrix_le`, `VMDP.card_nonzero_regularBasisSubmatrix_of_pos`,
  `VMDP.regularBasis_density_eq`.

## Source correspondence

Corresponds to Section 4, Definition 6.2, and the Appendix of
`pjo-sample_1_.tex` (`arXiv:2502.13697`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_13697

namespace VMDP

variable (M : VMDP)

/-! ### Private Algebraic Helpers -/

private lemma transProbReal_le_one (t : Fin M.numDecisionEpochs) (s : Fin M.numStates)
    (a : Fin (M.numActions s)) (j : Fin M.numStates) : M.transProbReal t s a j ≤ 1 := by
  have hle := Finset.single_le_sum (f := fun j' ↦ M.transProbReal t s a j')
    (fun j' _ ↦ M.transProbReal_nonneg t s a j') (Finset.mem_univ j)
  rwa [M.sum_transProbReal] at hle

/-! ### 1. Section 4 — Consequences of the Main Theorem -/

/-- Exact identification of `stateActionFreqSet` with `lpFeasibleSet constraintMatrix rhsVec`. -/
@[simp]
theorem stateActionFreqSet_eq_lpFeasibleSet :
    M.stateActionFreqSet = lpFeasibleSet M.constraintMatrix M.rhsVec := by
  ext x
  rw [M.mem_stateActionFreqSet_iff_isPrimalFeasible, mem_lpFeasibleSet_iff,
    LinearProgramming.isPrimalFeasible_iff]

/-- The state-action frequency polyhedron `P` is nonempty. -/
theorem stateActionFreqSet_nonempty : M.stateActionFreqSet.Nonempty :=
  ⟨M.stateActionFreq M.uniformPolicy, M.stateActionFreq_mem_stateActionFreqSet M.uniformPolicy⟩

/-- The LP objective values `C *ᵥ x` are uniformly bounded above over `stateActionFreqSet`. -/
theorem exists_upper_bound_lpValueSet :
    ∃ u : Fin M.numObjectives → ℝ, ∀ x ∈ M.stateActionFreqSet, M.rewardMatrix *ᵥ x ≤ u := by
  refine ⟨fun i ↦ ∑ j : M.VarIdx, |M.rewardMatrix i j|, fun x hx i ↦ ?_⟩
  have hnn := (M.mem_stateActionFreqSet_iff_isPrimalFeasible.mp hx).nonneg
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc M.rewardMatrix i j * x j ≤ |M.rewardMatrix i j| * x j :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (hnn j)
    _ ≤ |M.rewardMatrix i j| * 1 :=
        mul_le_mul_of_nonneg_left (M.stateActionFreq_le_one hx j) (abs_nonneg _)
    _ = |M.rewardMatrix i j| := mul_one _

/-- **Corollary 4.2 (`\label{cor3}`, LP form)**: `x` is efficient for `(vLP)` iff `x ∈ P` and
maximizes `(Cᵀ *ᵥ p) ⬝ᵥ ·` over `P` for some strictly positive weight vector `p`. -/
theorem isEfficientLP_iff_exists_pos_weight {x : M.VarIdx → ℝ} :
    M.IsEfficientLP x ↔
      x ∈ M.stateActionFreqSet ∧
        ∃ p : Fin M.numObjectives → ℝ, (∀ i, 0 < p i) ∧
          ∀ y ∈ M.stateActionFreqSet,
            (M.rewardMatrixᵀ *ᵥ p) ⬝ᵥ y ≤ (M.rewardMatrixᵀ *ᵥ p) ⬝ᵥ x := by
  rw [M.isEfficientLP_def, M.stateActionFreqSet_eq_lpFeasibleSet,
    isEfficientSol_vLP_iff_exists_pos_weight]

/-- **Corollary 4.2**: a policy `π` is efficient iff there exist `p_1, …, p_k > 0`
such that `x_π` maximizes `(pᵀ C) x` over `P`. -/
theorem isEfficientPolicy_iff_exists_pos_weight {π : M.Policy} :
    M.IsEfficientPolicy π ↔
      ∃ p : Fin M.numObjectives → ℝ, (∀ i, 0 < p i) ∧
        ∀ y ∈ M.stateActionFreqSet,
          (M.rewardMatrixᵀ *ᵥ p) ⬝ᵥ y ≤ (M.rewardMatrixᵀ *ᵥ p) ⬝ᵥ M.stateActionFreq π := by
  rw [M.isEfficientPolicy_iff_isEfficientLP, M.isEfficientLP_iff_exists_pos_weight]
  exact and_iff_right (M.stateActionFreq_mem_stateActionFreqSet π)

/-- Policy-value scalarization form of Corollary 4.2. -/
theorem isEfficientPolicy_iff_exists_pos_weight_policyValue {π : M.Policy} :
    M.IsEfficientPolicy π ↔
      ∃ p : Fin M.numObjectives → ℝ, (∀ i, 0 < p i) ∧
        ∀ π' : M.Policy, p ⬝ᵥ M.policyValue π' ≤ p ⬝ᵥ M.policyValue π := by
  rw [M.isEfficientPolicy_iff_exists_pos_weight]
  refine exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
  have hdot : ∀ y : M.VarIdx → ℝ, (M.rewardMatrixᵀ *ᵥ p) ⬝ᵥ y = p ⬝ᵥ (M.rewardMatrix *ᵥ y) :=
    fun y ↦ by rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  exact ⟨fun h π' ↦ by
      rw [M.policyValue_eq_rewardMatrix_mulVec π', M.policyValue_eq_rewardMatrix_mulVec π,
        ← hdot, ← hdot]
      exact h _ (M.stateActionFreq_mem_stateActionFreqSet π'),
    fun h y hy ↦ by
      rw [hdot, hdot, ← M.policyValue_eq_rewardMatrix_mulVec π,
        ← M.stateActionFreq_policyOfFreq y hy, ← M.policyValue_eq_rewardMatrix_mulVec]
      exact h (M.policyOfFreq y hy)⟩

/-- **Proposition 4.3 (`\label{prop5}`, BFS existence)**: `(vLP)` admits an efficient BFS. -/
theorem exists_efficient_isBFS :
    ∃ x, IsBFS M.constraintMatrix M.rhsVec x ∧ M.IsEfficientLP x := by
  obtain ⟨x, hbfs, heff⟩ := exists_efficient_isBFS_vLP M.surjective_constraintMatrix_mulVecLin
    (M.stateActionFreqSet_eq_lpFeasibleSet ▸ M.stateActionFreqSet_nonempty)
    (M.stateActionFreqSet_eq_lpFeasibleSet ▸ M.exists_upper_bound_lpValueSet)
  exact ⟨x, hbfs, by rwa [M.isEfficientLP_def, M.stateActionFreqSet_eq_lpFeasibleSet]⟩

/-- **Proposition 4.3 (`\label{prop5}`, LP existence)**: `(vLP)` admits an efficient solution. -/
theorem exists_isEfficientLP : ∃ x, M.IsEfficientLP x :=
  let ⟨x, _, heff⟩ := M.exists_efficient_isBFS; ⟨x, heff⟩

/-- **Proposition 4.3 (`\label{prop5}`, policy existence)**: `(vMDP)` admits an efficient policy. -/
theorem exists_isEfficientPolicy : ∃ π, M.IsEfficientPolicy π := by
  obtain ⟨x, hbfs, heff⟩ := M.exists_efficient_isBFS
  have hx : x ∈ M.stateActionFreqSet :=
    M.stateActionFreqSet_eq_lpFeasibleSet.symm ▸ hbfs.mem_lpFeasibleSet
  exact ⟨M.policyOfFreq x hx, (M.isEfficientPolicy_policyOfFreq_iff hx).mpr heff⟩

/-- **Theorem 3.10 (value-set consequence)**:
`efficientValSet lpValueSet = efficientValSet valueSet`. -/
theorem efficientValSet_lpValueSet_eq :
    efficientValSet M.lpValueSet = efficientValSet M.valueSet := by
  rw [M.lpValueSet_eq_valueSet]

/-- **Theorem 3.10 (policy-LP bijection)**: canonical bijection between regular efficient policies
and efficient solutions of `(vLP)`. -/
noncomputable def regularEfficientPolicyEquivEfficientLP :
    {π : M.Policy // M.IsRegularPolicy π ∧ M.IsEfficientPolicy π} ≃
      {x : M.VarIdx → ℝ // M.IsEfficientLP x} where
  toFun π := ⟨M.stateActionFreq π.1, (M.isEfficientPolicy_iff_isEfficientLP π.1).mp π.2.2⟩
  invFun x :=
    ⟨M.policyOfFreq x.1 (M.isEfficientLP_iff.mp x.2).1,
      M.isRegularPolicy_policyOfFreq x.1 (M.isEfficientLP_iff.mp x.2).1,
      (M.isEfficientPolicy_policyOfFreq_iff (M.isEfficientLP_iff.mp x.2).1).mpr x.2⟩
  left_inv π := Subtype.ext (M.policyOfFreq_stateActionFreq π.2.1)
  right_inv x := Subtype.ext (M.stateActionFreq_policyOfFreq x.1 (M.isEfficientLP_iff.mp x.2).1)

/-- Forward evaluation of `regularEfficientPolicyEquivEfficientLP`. -/
@[simp]
theorem regularEfficientPolicyEquivEfficientLP_apply
    (π : {π : M.Policy // M.IsRegularPolicy π ∧ M.IsEfficientPolicy π}) :
    (M.regularEfficientPolicyEquivEfficientLP π).1 = M.stateActionFreq π.1 := by rfl

/-- Inverse evaluation of `regularEfficientPolicyEquivEfficientLP`. -/
@[simp]
theorem regularEfficientPolicyEquivEfficientLP_symm_apply
    (x : {x : M.VarIdx → ℝ // M.IsEfficientLP x}) :
    (M.regularEfficientPolicyEquivEfficientLP.symm x).1 =
      M.policyOfFreq x.1 (M.isEfficientLP_iff.mp x.2).1 := by rfl

/-! ### 2. Regular Bases, Triangular Structure, and Appendix Sparsity -/

/-- Variable index selected for constraint row `r = (epoch, state)` by a selector `sel`. -/
def regularBasisVar (sel : M.DetSelector) (r : M.RowIdx) : M.VarIdx :=
  Fin.lastCases (.inr r.2) (fun t ↦ .inl (t, ⟨r.2, sel t r.2⟩)) r.1

/-- Definitional equality for `VMDP.regularBasisVar`. -/
theorem regularBasisVar_def (sel : M.DetSelector) (r : M.RowIdx) :
    M.regularBasisVar sel r =
      Fin.lastCases (.inr r.2) (fun t ↦ .inl (t, ⟨r.2, sel t r.2⟩)) r.1 := by rfl

/-- Evaluation of `regularBasisVar` on a non-terminal row `(t.castSucc, s)`. -/
@[simp]
theorem regularBasisVar_castSucc (sel : M.DetSelector) (t : Fin M.numDecisionEpochs)
    (s : Fin M.numStates) :
    M.regularBasisVar sel (t.castSucc, s) = .inl (t, ⟨s, sel t s⟩) := by
  rw [regularBasisVar_def]; simp

/-- Evaluation of `regularBasisVar` on a terminal row `(Fin.last numDecisionEpochs, s)`. -/
@[simp]
theorem regularBasisVar_last (sel : M.DetSelector) (s : Fin M.numStates) :
    M.regularBasisVar sel (Fin.last M.numDecisionEpochs, s) = .inr s := by
  rw [regularBasisVar_def]; simp

/-- `regularBasisVar sel` is injective on `RowIdx`. -/
theorem regularBasisVar_injective (sel : M.DetSelector) :
    Function.Injective (M.regularBasisVar sel) := by
  rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
  induction r₁ using Fin.lastCases <;> induction r₂ using Fin.lastCases
  · simp only [regularBasisVar_last, Sum.inr.injEq] at h; exact Prod.ext rfl h
  · simp only [regularBasisVar_last, regularBasisVar_castSucc, reduceCtorEq] at h
  · simp only [regularBasisVar_castSucc, regularBasisVar_last, reduceCtorEq] at h
  · simp only [regularBasisVar_castSucc, Sum.inl.injEq, Prod.mk.injEq] at h
    exact Prod.ext (congrArg Fin.castSucc h.1) (Sigma.mk.inj h.2).1

/-- The regular basis `B(sel)` of size `m = T · S` selecting column `sel t s` per `(t, s)` block
together with all terminal columns. -/
def regularBasis (sel : M.DetSelector) : Finset M.VarIdx :=
  Finset.univ.image (M.regularBasisVar sel)

/-- Definitional equality for `VMDP.regularBasis`. -/
theorem regularBasis_def (sel : M.DetSelector) :
    M.regularBasis sel = Finset.univ.image (M.regularBasisVar sel) := by rfl

/-- Membership of a non-terminal index in `regularBasis sel`. -/
@[simp]
theorem mem_regularBasis_inl (sel : M.DetSelector) (t : Fin M.numDecisionEpochs)
    (s : Fin M.numStates) (a : Fin (M.numActions s)) :
    .inl (t, ⟨s, a⟩) ∈ M.regularBasis sel ↔ a = sel t s := by
  rw [regularBasis_def, Finset.mem_image]
  refine ⟨?_, fun h ↦ h ▸ ⟨(t.castSucc, s), Finset.mem_univ _, M.regularBasisVar_castSucc sel t s⟩⟩
  rintro ⟨⟨r, s'⟩, _, h⟩
  induction r using Fin.lastCases with
  | last => simp [regularBasisVar_last] at h
  | cast t' =>
    simp only [regularBasisVar_castSucc, Sum.inl.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hsig⟩; rcases Sigma.mk.inj hsig with ⟨rfl, ha⟩
    exact (eq_of_heq ha).symm

/-- Every terminal variable index `.inr s` belongs to `regularBasis sel`. -/
@[simp]
theorem inr_mem_regularBasis (sel : M.DetSelector) (s : Fin M.numStates) :
    .inr s ∈ M.regularBasis sel :=
  (regularBasis_def M sel).symm ▸ Finset.mem_image.mpr
    ⟨(Fin.last M.numDecisionEpochs, s), Finset.mem_univ _, M.regularBasisVar_last sel s⟩

/-- Every regular basis has cardinality `Fintype.card RowIdx = T · S`. -/
theorem card_regularBasis (sel : M.DetSelector) :
    (M.regularBasis sel).card = Fintype.card M.RowIdx := by
  rw [regularBasis_def, Finset.card_image_of_injective _ (M.regularBasisVar_injective sel),
    Finset.card_univ]

/-- Canonical bijection between `RowIdx` and `regularBasis sel`. -/
def rowIdxEquivRegularBasis (sel : M.DetSelector) : M.RowIdx ≃ M.regularBasis sel where
  toFun r := ⟨M.regularBasisVar sel r, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩
  invFun idx := match idx.1 with
    | .inl (t, ⟨s, _⟩) => (t.castSucc, s)
    | .inr s => (Fin.last M.numDecisionEpochs, s)
  left_inv r := by
    rcases r with ⟨r, s⟩
    induction r using Fin.lastCases <;> simp [regularBasisVar_last, regularBasisVar_castSucc]
  right_inv idx := by
    rcases idx with ⟨v, hv⟩; rw [regularBasis_def, Finset.mem_image] at hv
    obtain ⟨⟨r, s⟩, _, rfl⟩ := hv; apply Subtype.ext
    induction r using Fin.lastCases <;> simp [regularBasisVar_last, regularBasisVar_castSucc]

/-- Value of `rowIdxEquivRegularBasis sel r` in `VarIdx`. -/
@[simp]
theorem rowIdxEquivRegularBasis_apply_val (sel : M.DetSelector) (r : M.RowIdx) :
    ((M.rowIdxEquivRegularBasis sel r) : M.VarIdx) = M.regularBasisVar sel r := by rfl

/-- Evaluation of `(rowIdxEquivRegularBasis sel).symm` on a non-terminal basic index. -/
@[simp]
theorem rowIdxEquivRegularBasis_symm_apply_inl (sel : M.DetSelector)
    (t : Fin M.numDecisionEpochs) (s : Fin M.numStates) (a : Fin (M.numActions s))
    (h : .inl (t, ⟨s, a⟩) ∈ M.regularBasis sel) :
    (M.rowIdxEquivRegularBasis sel).symm ⟨.inl (t, ⟨s, a⟩), h⟩ = (t.castSucc, s) := by rfl

/-- Evaluation of `(rowIdxEquivRegularBasis sel).symm` on a terminal basic index. -/
@[simp]
theorem rowIdxEquivRegularBasis_symm_apply_inr (sel : M.DetSelector) (s : Fin M.numStates)
    (h : .inr s ∈ M.regularBasis sel) :
    (M.rowIdxEquivRegularBasis sel).symm ⟨.inr s, h⟩ = (Fin.last M.numDecisionEpochs, s) := by rfl

/-- The `RowIdx × RowIdx` square reindexing of the basic submatrix `A_B` for `regularBasis sel`. -/
noncomputable def regularBasisMatrix (sel : M.DetSelector) : Matrix M.RowIdx M.RowIdx ℝ :=
  (basisSubmatrix M.constraintMatrix (M.regularBasis sel)).submatrix id
    (M.rowIdxEquivRegularBasis sel)

/-- Definitional equality for `VMDP.regularBasisMatrix`. -/
theorem regularBasisMatrix_def (sel : M.DetSelector) :
    M.regularBasisMatrix sel =
      (basisSubmatrix M.constraintMatrix (M.regularBasis sel)).submatrix id
        (M.rowIdxEquivRegularBasis sel) := by rfl

/-- Entrywise evaluation of `regularBasisMatrix`. -/
@[simp]
theorem regularBasisMatrix_apply (sel : M.DetSelector) (r₁ r₂ : M.RowIdx) :
    M.regularBasisMatrix sel r₁ r₂ = M.constraintMatrix r₁ (M.regularBasisVar sel r₂) := by
  rw [regularBasisMatrix_def, Matrix.submatrix_apply, basisSubmatrix_apply]; rfl

/-- Strictly upper-triangular block entries (`r₁.1 < r₂.1`) of `regularBasisMatrix sel` vanish. -/
theorem regularBasisMatrix_apply_of_lt (sel : M.DetSelector) {r₁ r₂ : M.RowIdx}
    (h : r₁.1 < r₂.1) : M.regularBasisMatrix sel r₁ r₂ = 0 := by
  rw [regularBasisMatrix_apply]; rcases r₂ with ⟨e₂, s₂⟩; dsimp only at h
  induction e₂ using Fin.lastCases with
  | last => rw [regularBasisVar_last, constraintMatrix_apply_inr]; simp [h.ne]
  | cast t₂ =>
    rw [regularBasisVar_castSucc, constraintMatrix_apply_inl]
    have h2 : r₁.1 ≠ t₂.succ := (lt_trans h Fin.castSucc_lt_succ).ne
    simp [h.ne, h2]

/-- Diagonal epoch blocks (`r₁.1 = r₂.1`) of `regularBasisMatrix sel` are identity matrices. -/
theorem regularBasisMatrix_apply_of_eq (sel : M.DetSelector) {r₁ r₂ : M.RowIdx}
    (h : r₁.1 = r₂.1) :
    M.regularBasisMatrix sel r₁ r₂ = if r₁.2 = r₂.2 then 1 else 0 := by
  rw [regularBasisMatrix_apply]; rcases r₂ with ⟨e₂, s₂⟩; dsimp only at h
  induction e₂ using Fin.lastCases with
  | last => rw [regularBasisVar_last, constraintMatrix_apply_inr]; simp [h]
  | cast t₂ =>
    rw [regularBasisVar_castSucc, constraintMatrix_apply_inl]
    have hne : t₂.castSucc ≠ t₂.succ := Fin.castSucc_lt_succ.ne
    simp [h, hne]

/-- Strictly lower-triangular block entries (`r₂.1 < r₁.1`) of `regularBasisMatrix sel` lie in
`[-1, 0]` (Appendix). -/
theorem regularBasisMatrix_apply_mem_Icc_of_gt (sel : M.DetSelector) {r₁ r₂ : M.RowIdx}
    (h : r₂.1 < r₁.1) : M.regularBasisMatrix sel r₁ r₂ ∈ Set.Icc (-1 : ℝ) 0 := by
  rw [regularBasisMatrix_apply]; rcases r₂ with ⟨e₂, s₂⟩; dsimp only at h
  induction e₂ using Fin.lastCases with
  | last => exact absurd h (not_lt.mpr (Fin.le_last r₁.1))
  | cast t₂ =>
    rw [regularBasisVar_castSucc, constraintMatrix_apply_inl]
    simp only [h.ne', false_and, ↓reduceIte, zero_sub]
    split_ifs
    · exact ⟨by linarith [M.transProbReal_le_one t₂ s₂ (sel t₂ s₂) r₁.2],
        by linarith [M.transProbReal_nonneg t₂ s₂ (sel t₂ s₂) r₁.2]⟩
    · exact ⟨by norm_num, by norm_num⟩

/-- **Appendix determinant identity**: under `rowIdxEquivRegularBasis`, every regular basic
submatrix `A_B` is unit block lower-triangular and hence has determinant `1`. -/
theorem regularBasis_det_eq_one (sel : M.DetSelector) :
    ((basisSubmatrix M.constraintMatrix (M.regularBasis sel)).submatrix id
      (M.rowIdxEquivRegularBasis sel)).det = 1 := by
  rw [← M.regularBasisMatrix_def]
  let b : M.RowIdx → (Fin (M.numDecisionEpochs + 1))ᵒᵈ := OrderDual.toDual ∘ Prod.fst
  have htri : (M.regularBasisMatrix sel).BlockTriangular b :=
    fun _ _ hlt ↦ M.regularBasisMatrix_apply_of_lt sel hlt
  rw [htri.det_fintype]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  have hblk : (M.regularBasisMatrix sel).toSquareBlock b k = 1 := by
    ext ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
    have heq : r₁.1 = r₂.1 :=
      OrderDual.ofDual_inj.mp (congrArg OrderDual.ofDual (hr₁.trans hr₂.symm))
    simp only [Matrix.toSquareBlock_def, Matrix.of_apply, M.regularBasisMatrix_apply_of_eq sel heq,
      Matrix.one_apply]
    by_cases hs : r₁.2 = r₂.2
    · have hp : (⟨r₁, hr₁⟩ : {r : M.RowIdx // b r = k}) = ⟨r₂, hr₂⟩ :=
        Subtype.ext (Prod.ext heq hs)
      simp [hs, hp]
    · have hp : (⟨r₁, hr₁⟩ : {r : M.RowIdx // b r = k}) ≠ ⟨r₂, hr₂⟩ :=
        fun h ↦ hs (congrArg (fun x : {r : M.RowIdx // b r = k} ↦ x.1.2) h)
      simp [hs, hp]
  rw [hblk, Matrix.det_one]

/-- Every regular basis `regularBasis sel` is an LP basis of `M.constraintMatrix`. -/
theorem isLPBasis_regularBasis (sel : M.DetSelector) :
    IsLPBasis M.constraintMatrix (M.regularBasis sel) := by
  rw [isLPBasis_iff]
  refine ⟨M.card_regularBasis sel, Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_⟩
  let v : M.RowIdx → ℝ := fun r ↦ g (M.rowIdxEquivRegularBasis sel r)
  have hmv : M.regularBasisMatrix sel *ᵥ v = 0 := funext fun r ↦ by
    have hr := congrFun hg r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
    rw [← (M.rowIdxEquivRegularBasis sel).sum_comp fun idx : M.regularBasis sel ↦
      g idx * M.constraintMatrix r idx.1] at hr
    simpa [Matrix.mulVec, dotProduct, v, mul_comm] using hr
  obtain ⟨u, hu⟩ : IsUnit (M.regularBasisMatrix sel) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [regularBasisMatrix_def, M.regularBasis_det_eq_one]; exact isUnit_one)
  have hv0 : v = 0 := by
    have hmul := congrArg ((↑u⁻¹ : Matrix M.RowIdx M.RowIdx ℝ) *ᵥ ·) hmv
    rwa [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
  exact fun idx ↦ by simpa [v] using congrFun hv0 ((M.rowIdxEquivRegularBasis sel).symm idx)

/-- The basic solution associated with `regularBasis sel` is `stateActionFreq (detPolicy sel)`. -/
theorem basicSolution_regularBasis_eq_stateActionFreq (sel : M.DetSelector) :
    basicSolution (M.isLPBasis_regularBasis sel) M.rhsVec =
      M.stateActionFreq (M.detPolicy sel) := by
  refine (eq_basicSolution_of_mulVec_eq_of_support_subset (M.isLPBasis_regularBasis sel)
    (M.mem_stateActionFreqSet_iff_isPrimalFeasible.mp
      (M.stateActionFreq_mem_stateActionFreqSet (M.detPolicy sel))).mulVec_eq ?_).symm
  intro idx hnot; cases idx with
  | inl p =>
    rcases p with ⟨t, ⟨s, a⟩⟩
    have hne : a ≠ sel t s := by simpa [mem_regularBasis_inl] using hnot
    simp [M.stateActionFreq_inl, M.actionProb_detPolicy, hne]
  | inr s => exact absurd (M.inr_mem_regularBasis sel s) hnot

/-- `stateActionFreq (detPolicy sel)` is a basic feasible solution for `regularBasis sel`. -/
theorem isBasicFeasibleFor_regularBasis (sel : M.DetSelector) :
    IsBasicFeasibleFor M.constraintMatrix M.rhsVec (M.regularBasis sel)
      (M.stateActionFreq (M.detPolicy sel)) :=
  isBasicFeasibleFor_iff.mpr ⟨M.isLPBasis_regularBasis sel,
    (M.basicSolution_regularBasis_eq_stateActionFreq sel).symm,
    M.stateActionFreq_nonneg (M.detPolicy sel)⟩

/-- Forward substitution for `regularBasis sel`: solving `A_B *ᵥ u = y` with `y ≥ 0` yields `u ≥ 0`
(Appendix). -/
theorem basisInv_regularBasis_mulVec_nonneg (sel : M.DetSelector) {y : M.RowIdx → ℝ}
    (hy : ∀ r, 0 ≤ y r) (i : M.regularBasis sel) :
    0 ≤ (basisInv (M.isLPBasis_regularBasis sel) *ᵥ y) i := by
  let hB := M.isLPBasis_regularBasis sel
  let w : M.VarIdx → ℝ := basicSolution hB y
  have hAw : M.constraintMatrix *ᵥ w = y := mulVec_basicSolution hB y
  have hw0 : ∀ idx ∉ M.regularBasis sel, w idx = 0 :=
    fun idx h ↦ basicSolution_apply_of_notMem hB y h
  have hsum_w : ∀ (t : Fin M.numDecisionEpochs) (s : Fin M.numStates),
      ∑ a : Fin (M.numActions s), w (.inl (t, ⟨s, a⟩)) = w (.inl (t, ⟨s, sel t s⟩)) := fun t s ↦
    Finset.sum_eq_single (sel t s) (fun a _ ha ↦ hw0 _ (by simp [mem_regularBasis_inl, ha]))
      (by simp)
  have hflow_w : ∀ (t : Fin M.numDecisionEpochs) (j : Fin M.numStates),
      (∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
        M.transProbReal t s a j * w (.inl (t, ⟨s, a⟩))) =
      ∑ s : Fin M.numStates,
        M.transProbReal t s (sel t s) j * w (.inl (t, ⟨s, sel t s⟩)) := fun t j ↦
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_eq_single (sel t s)
      (fun a _ ha ↦ by rw [hw0 _ (by simp [mem_regularBasis_inl, ha]), mul_zero]) (by simp)
  have hnonneg_inl : ∀ (k : ℕ) (hk : k < M.numDecisionEpochs) (s : Fin M.numStates),
      0 ≤ w (.inl (⟨k, hk⟩, ⟨s, sel ⟨k, hk⟩ s⟩)) := by
    intro k; induction k with
    | zero =>
      intro hk j; have h0 := congrFun hAw (0, j)
      rw [M.constraintMatrix_mulVec_zero, hsum_w] at h0; linarith [hy (0, j)]
    | succ k ih =>
      intro hk j; have hk' : k < M.numDecisionEpochs := Nat.lt_of_succ_lt hk
      have h1 := congrFun hAw ((⟨k, hk'⟩ : Fin M.numDecisionEpochs).succ, j)
      rw [M.constraintMatrix_mulVec_succ_of_lt w ⟨k, hk'⟩ hk j, hsum_w, hflow_w] at h1
      have hnn := Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) ↦
        mul_nonneg (M.transProbReal_nonneg ⟨k, hk'⟩ s (sel ⟨k, hk'⟩ s) j) (ih hk' s)
      linarith [hy ((⟨k, hk'⟩ : Fin M.numDecisionEpochs).succ, j)]
  have hnonneg_inr : ∀ j : Fin M.numStates, 0 ≤ w (.inr j) := fun j ↦ by
    let tLast : Fin M.numDecisionEpochs :=
      ⟨M.numDecisionEpochs - 1, Nat.sub_lt M.numDecisionEpochs_pos one_pos⟩
    have hlast := congrFun hAw (Fin.last M.numDecisionEpochs, j)
    rw [M.constraintMatrix_mulVec_last, hflow_w] at hlast
    have hnn := Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) ↦
      mul_nonneg (M.transProbReal_nonneg tLast s (sel tLast s) j)
        (hnonneg_inl tLast.val tLast.isLt s)
    linarith [hy (Fin.last M.numDecisionEpochs, j)]
  rw [← basicSolution_apply_of_mem hB y i.2]; change 0 ≤ w i.1
  rcases i with ⟨idx, hidx⟩; cases idx with
  | inl p =>
    rcases p with ⟨⟨k, hk⟩, ⟨s, a⟩⟩
    have ha : a = sel ⟨k, hk⟩ s := (M.mem_regularBasis_inl sel ⟨k, hk⟩ s a).mp hidx
    subst ha; exact hnonneg_inl k hk s
  | inr j => exact hnonneg_inr j

/-- Every entry of the inverse `A_B⁻¹` of a regular basis submatrix is nonnegative (Appendix). -/
theorem basisInv_regularBasis_nonneg (sel : M.DetSelector) (i : M.regularBasis sel)
    (r : M.RowIdx) : 0 ≤ basisInv (M.isLPBasis_regularBasis sel) i r := by
  have h := M.basisInv_regularBasis_mulVec_nonneg sel (y := Pi.single r 1)
    (fun r' ↦ by by_cases hr : r' = r <;> simp [hr]) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

/-- Distinct deterministic action selectors induce distinct regular bases. -/
theorem regularBasis_injective : Function.Injective M.regularBasis := fun sel₁ sel₂ h ↦ by
  funext t s
  exact (M.mem_regularBasis_inl sel₂ t s (sel₁ t s)).mp (h ▸ by simp)

/-- **Appendix count**: there are `(∏ s, k_s)^(T - 1)` distinct regular bases. -/
theorem card_regularBases :
    (Set.range M.regularBasis).ncard =
      (∏ s : Fin M.numStates, M.numActions s) ^ M.numDecisionEpochs := by
  rw [← Set.image_univ, Set.ncard_image_of_injective _ M.regularBasis_injective, Set.ncard_univ,
    Nat.card_eq_fintype_card, M.card_detSelector]

/-- **Definition 6.2**: a column subset `B` is a regular basis if `B = regularBasis sel`. -/
def IsRegularBasis (B : Finset M.VarIdx) : Prop :=
  ∃ sel : M.DetSelector, B = M.regularBasis sel

/-- Definitional equality for `VMDP.IsRegularBasis`. -/
theorem isRegularBasis_def (B : Finset M.VarIdx) :
    M.IsRegularBasis B = (∃ sel : M.DetSelector, B = M.regularBasis sel) := by rfl

/-- Characterization of `VMDP.IsRegularBasis`. -/
@[simp]
theorem isRegularBasis_iff {B : Finset M.VarIdx} :
    M.IsRegularBasis B ↔ ∃ sel : M.DetSelector, B = M.regularBasis sel := by rfl

/-- **Definition 6.2**: `(B, x)` is a regular basic feasible solution of `(vLP)`. -/
def IsRegularBFS (B : Finset M.VarIdx) (x : M.VarIdx → ℝ) : Prop :=
  M.IsRegularBasis B ∧ IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x

/-- Definitional equality for `VMDP.IsRegularBFS`. -/
theorem isRegularBFS_def (B : Finset M.VarIdx) (x : M.VarIdx → ℝ) :
    M.IsRegularBFS B x =
      (M.IsRegularBasis B ∧ IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x) := by rfl

/-- Characterization of `VMDP.IsRegularBFS`. -/
@[simp]
theorem isRegularBFS_iff {B : Finset M.VarIdx} {x : M.VarIdx → ℝ} :
    M.IsRegularBFS B x ↔
      M.IsRegularBasis B ∧ IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x := by rfl

/-- **Definition 6.2**: `x` admits a representation as a regular basic feasible solution. -/
def HasRegularBFS (x : M.VarIdx → ℝ) : Prop :=
  ∃ B, M.IsRegularBFS B x

/-- Definitional equality for `VMDP.HasRegularBFS`. -/
theorem hasRegularBFS_def (x : M.VarIdx → ℝ) :
    M.HasRegularBFS x = (∃ B, M.IsRegularBFS B x) := by rfl

/-- Characterization of `VMDP.HasRegularBFS`. -/
@[simp]
theorem hasRegularBFS_iff {x : M.VarIdx → ℝ} :
    M.HasRegularBFS x ↔ ∃ B, M.IsRegularBFS B x := by rfl

/-- `x` admits a regular BFS iff `x = stateActionFreq (detPolicy sel)` for some selector `sel`. -/
theorem hasRegularBFS_iff_exists_detSelector {x : M.VarIdx → ℝ} :
    M.HasRegularBFS x ↔ ∃ sel : M.DetSelector, x = M.stateActionFreq (M.detPolicy sel) := by
  constructor
  · rintro ⟨B, ⟨sel, rfl⟩, hbfs⟩
    obtain ⟨hB, rfl, _⟩ := isBasicFeasibleFor_iff.mp hbfs
    exact ⟨sel, M.basicSolution_regularBasis_eq_stateActionFreq sel⟩
  · rintro ⟨sel, rfl⟩
    exact ⟨M.regularBasis sel, ⟨sel, rfl⟩, M.isBasicFeasibleFor_regularBasis sel⟩

/-- Every point admitting a regular BFS is an extreme point of `stateActionFreqSet`. -/
theorem HasRegularBFS.mem_extremePoints {x : M.VarIdx → ℝ} (hx : M.HasRegularBFS x) :
    x ∈ Set.extremePoints ℝ M.stateActionFreqSet := by
  obtain ⟨B, _, hbfs⟩ := hx
  rw [M.stateActionFreqSet_eq_lpFeasibleSet]
  exact (isBFS_iff.mpr ⟨B, hbfs⟩).mem_extremePoints

private lemma col_nonzero_inl_eq [DecidableEq ℝ] (t : Fin M.numDecisionEpochs)
    (s : Fin M.numStates) (a : Fin (M.numActions s)) :
    (∑ r : M.RowIdx, if M.constraintMatrix r (.inl (t, ⟨s, a⟩)) ≠ 0 then (1 : ℕ) else 0) =
      1 + ∑ j : Fin M.numStates, if M.transProbReal t s a j ≠ 0 then (1 : ℕ) else 0 := by
  rw [Fintype.sum_prod_type]
  have hne_ts : t.castSucc ≠ t.succ := Fin.castSucc_lt_succ.ne
  have hsplit : ∀ e : Fin (M.numDecisionEpochs + 1),
      (∑ j : Fin M.numStates,
        if M.constraintMatrix (e, j) (.inl (t, ⟨s, a⟩)) ≠ 0 then (1 : ℕ) else 0) =
      if e = t.castSucc then 1
      else if e = t.succ then
        ∑ j : Fin M.numStates, if M.transProbReal t s a j ≠ 0 then (1 : ℕ) else 0
      else 0 := fun e ↦ by
    by_cases h1 : e = t.castSucc
    · subst h1
      simp only [↓reduceIte, constraintMatrix_apply_inl, hne_ts, true_and, sub_zero]
      rw [Finset.sum_eq_single s (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
    · by_cases h2 : e = t.succ
      · subst h2
        simp only [h1, ↓reduceIte, constraintMatrix_apply_inl, false_and, zero_sub, neg_ne_zero]
      · simp only [h1, h2, ↓reduceIte, constraintMatrix_apply_inl, false_and, sub_self,
          ne_eq, not_true_eq_false, Finset.sum_const_zero]
  simp_rw [hsplit]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t.castSucc), ite_eq_left_iff.mpr (by simp)]
  congr 1
  rw [Finset.sum_eq_single t.succ (fun e he hne2 ↦ by simp [(Finset.mem_erase.mp he).1, hne2])
    (fun hmem ↦ absurd (Finset.mem_erase.mpr ⟨hne_ts.symm, Finset.mem_univ _⟩) hmem)]
  simp [hne_ts.symm]

private lemma col_nonzero_inr_eq [DecidableEq ℝ] (s : Fin M.numStates) :
    (∑ r : M.RowIdx, if M.constraintMatrix r (.inr s) ≠ 0 then (1 : ℕ) else 0) = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (Fin.last M.numDecisionEpochs)
    (fun e _ he ↦ Finset.sum_eq_zero fun j _ ↦ by simp [constraintMatrix_apply_inr, he]) (by simp)]
  rw [Finset.sum_eq_single s (fun j _ hj ↦ by simp [constraintMatrix_apply_inr, hj]) (by simp)]
  simp [constraintMatrix_apply_inr]

private lemma card_nonzero_constraintMatrix_eq [DecidableEq ℝ]
    [DecidablePred fun p : M.RowIdx × M.VarIdx ↦ M.constraintMatrix p.1 p.2 ≠ 0] :
    ((Finset.univ : Finset (M.RowIdx × M.VarIdx)).filter
        fun p ↦ M.constraintMatrix p.1 p.2 ≠ 0).card =
      M.numDecisionEpochs * M.totalActions +
        (∑ t : Fin M.numDecisionEpochs, ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
          ∑ j : Fin M.numStates, if M.transProbReal t s a j ≠ 0 then (1 : ℕ) else 0) +
        M.numStates := by
  have hconv : ((Finset.univ : Finset (M.RowIdx × M.VarIdx)).filter
      fun p ↦ M.constraintMatrix p.1 p.2 ≠ 0).card =
      ∑ c : M.VarIdx, ∑ r : M.RowIdx, if M.constraintMatrix r c ≠ 0 then (1 : ℕ) else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h : M.constraintMatrix r c ≠ 0 <;> simp [h]
  rw [hconv, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp_rw [M.col_nonzero_inr_eq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  congr 1
  simp_rw [Fintype.sum_sigma, M.col_nonzero_inl_eq, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    ← M.totalActions_def]

/-- **Appendix sparsity upper bound for `A`**: at most `(T - 1)(K + S K) + S` nonzeros. -/
theorem card_nonzero_constraintMatrix_le
    [DecidablePred fun p : M.RowIdx × M.VarIdx ↦ M.constraintMatrix p.1 p.2 ≠ 0] :
    ((Finset.univ : Finset (M.RowIdx × M.VarIdx)).filter
        fun p ↦ M.constraintMatrix p.1 p.2 ≠ 0).card ≤
      M.numDecisionEpochs * (M.totalActions + M.numStates * M.totalActions) + M.numStates := by
  classical
  rw [M.card_nonzero_constraintMatrix_eq]
  have hle : (∑ t : Fin M.numDecisionEpochs, ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
      ∑ j : Fin M.numStates, if M.transProbReal t s a j ≠ 0 then (1 : ℕ) else 0) ≤
      M.numDecisionEpochs * (M.numStates * M.totalActions) := by
    calc _ ≤ ∑ _t : Fin M.numDecisionEpochs, ∑ s : Fin M.numStates,
            ∑ _a : Fin (M.numActions s), ∑ _j : Fin M.numStates, (1 : ℕ) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
      _ = M.numDecisionEpochs * (M.numStates * M.totalActions) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
            ← Finset.sum_mul, ← M.totalActions_def]; ring
  calc _ ≤ M.numDecisionEpochs * M.totalActions +
          M.numDecisionEpochs * (M.numStates * M.totalActions) + M.numStates := by omega
    _ = M.numDecisionEpochs * (M.totalActions + M.numStates * M.totalActions) + M.numStates := by
        ring

/-- **Appendix exact nonzero count for `A`** under strictly positive transition probabilities. -/
theorem card_nonzero_constraintMatrix_of_pos
    (hpos : ∀ t s a j, 0 < M.transProbReal t s a j)
    [DecidablePred fun p : M.RowIdx × M.VarIdx ↦ M.constraintMatrix p.1 p.2 ≠ 0] :
    ((Finset.univ : Finset (M.RowIdx × M.VarIdx)).filter
        fun p ↦ M.constraintMatrix p.1 p.2 ≠ 0).card =
      M.numDecisionEpochs * (M.totalActions + M.numStates * M.totalActions) + M.numStates := by
  classical
  rw [M.card_nonzero_constraintMatrix_eq]
  have h1 : ∀ t s a j, (if M.transProbReal t s a j ≠ 0 then (1 : ℕ) else 0) = 1 :=
    fun t s a j ↦ by simp [(hpos t s a j).ne']
  simp_rw [h1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    ← Finset.sum_mul, ← M.totalActions_def]
  ring

private lemma card_nonzero_regularBasisSubmatrix_eq [DecidableEq ℝ] (sel : M.DetSelector)
    [DecidablePred fun p : M.RowIdx × M.regularBasis sel ↦
      basisSubmatrix M.constraintMatrix (M.regularBasis sel) p.1 p.2 ≠ 0] :
    ((Finset.univ : Finset (M.RowIdx × M.regularBasis sel)).filter
        fun p ↦ basisSubmatrix M.constraintMatrix (M.regularBasis sel) p.1 p.2 ≠ 0).card =
      M.numDecisionEpochs * M.numStates +
        (∑ t : Fin M.numDecisionEpochs, ∑ s : Fin M.numStates,
          ∑ j : Fin M.numStates, if M.transProbReal t s (sel t s) j ≠ 0 then (1 : ℕ) else 0) +
        M.numStates := by
  have hconv : ((Finset.univ : Finset (M.RowIdx × M.regularBasis sel)).filter
      fun p ↦ basisSubmatrix M.constraintMatrix (M.regularBasis sel) p.1 p.2 ≠ 0).card =
      ∑ p : M.RowIdx × M.regularBasis sel,
        if M.constraintMatrix p.1 p.2.1 ≠ 0 then (1 : ℕ) else 0 := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun p _ ↦ by
      by_cases h : M.constraintMatrix p.1 p.2.1 ≠ 0 <;> simp [basisSubmatrix_apply, h]
  rw [hconv, Fintype.sum_prod_type_right]
  rw [← (M.rowIdxEquivRegularBasis sel).sum_comp fun c : M.regularBasis sel ↦
    ∑ r : M.RowIdx, if M.constraintMatrix r c.1 ≠ 0 then (1 : ℕ) else 0]
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp_rw [rowIdxEquivRegularBasis_apply_val, regularBasisVar_last, regularBasisVar_castSucc,
    M.col_nonzero_inr_eq, M.col_nonzero_inl_eq, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- **Appendix sparsity upper bound for regular `A_B`**: at most `(S + S²)(T - 1) + S` nonzeros. -/
theorem card_nonzero_regularBasisSubmatrix_le (sel : M.DetSelector)
    [DecidablePred fun p : M.RowIdx × M.regularBasis sel ↦
      basisSubmatrix M.constraintMatrix (M.regularBasis sel) p.1 p.2 ≠ 0] :
    ((Finset.univ : Finset (M.RowIdx × M.regularBasis sel)).filter
        fun p ↦ basisSubmatrix M.constraintMatrix (M.regularBasis sel) p.1 p.2 ≠ 0).card ≤
      (M.numStates + M.numStates ^ 2) * M.numDecisionEpochs + M.numStates := by
  classical
  rw [M.card_nonzero_regularBasisSubmatrix_eq sel]
  have hle : (∑ t : Fin M.numDecisionEpochs, ∑ s : Fin M.numStates,
      ∑ j : Fin M.numStates, if M.transProbReal t s (sel t s) j ≠ 0 then (1 : ℕ) else 0) ≤
      M.numStates ^ 2 * M.numDecisionEpochs := by
    calc _ ≤ ∑ _t : Fin M.numDecisionEpochs, ∑ _s : Fin M.numStates,
            ∑ _j : Fin M.numStates, (1 : ℕ) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
      _ = M.numStates ^ 2 * M.numDecisionEpochs := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          ring
  calc _ ≤ M.numDecisionEpochs * M.numStates + M.numStates ^ 2 * M.numDecisionEpochs +
          M.numStates := by omega
    _ = (M.numStates + M.numStates ^ 2) * M.numDecisionEpochs + M.numStates := by ring

/-- **Appendix exact nonzero count for regular `A_B`** under positive transition probabilities. -/
theorem card_nonzero_regularBasisSubmatrix_of_pos (sel : M.DetSelector)
    (hpos : ∀ t s a j, 0 < M.transProbReal t s a j)
    [DecidablePred fun p : M.RowIdx × M.regularBasis sel ↦
      basisSubmatrix M.constraintMatrix (M.regularBasis sel) p.1 p.2 ≠ 0] :
    ((Finset.univ : Finset (M.RowIdx × M.regularBasis sel)).filter
        fun p ↦ basisSubmatrix M.constraintMatrix (M.regularBasis sel) p.1 p.2 ≠ 0).card =
      (M.numStates + M.numStates ^ 2) * M.numDecisionEpochs + M.numStates := by
  classical
  rw [M.card_nonzero_regularBasisSubmatrix_eq sel]
  have h1 : ∀ t s j, (if M.transProbReal t s (sel t s) j ≠ 0 then (1 : ℕ) else 0) = 1 :=
    fun t s j ↦ by simp [(hpos t s (sel t s) j).ne']
  simp_rw [h1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  ring

/-- **Appendix density identity**: `((S + S²)(T - 1) + S) / (T · S)² = ((S + 1)(T - 1) + 1) /
(S · T²)`. -/
theorem regularBasis_density_eq :
    (((M.numStates + M.numStates ^ 2) * M.numDecisionEpochs + M.numStates : ℝ)) /
        ((M.horizon * M.numStates : ℝ) ^ 2) =
      (((M.numStates + 1) * M.numDecisionEpochs + 1 : ℝ)) /
        (M.numStates * (M.horizon : ℝ) ^ 2) := by
  have hS : (M.numStates : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr M.numStates_pos.ne'
  have hT : (M.horizon : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := M.two_le_horizon; omega)
  field_simp [hS, hT]; ring

end VMDP

end Papers.arxiv_2502_13697

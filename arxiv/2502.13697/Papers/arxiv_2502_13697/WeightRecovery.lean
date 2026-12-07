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

public import Papers.arxiv_2502_13697.ConsequencesAndVertices

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 7: KKT Weight Recovery, Lagrange Multipliers, and Source Discrepancy Witnesses

This module formalizes the weight-recovery and Karush–Kuhn–Tucker (KKT) part of Section 7
(`pjo-sample_1_.tex:1706-1743`) of Mifrani and Noll's finite-horizon vMDP framework, the Section 9
time-aggregated balance projection for stationary variants (`pjo-sample_1_.tex:1903-1908`), and
compiling genuine-`VMDP` counterexamples and sharp repairs for five source discrepancies:

1. **Erratum 1 — Sign Error in Weight-Recovery LP (7.3) (`\label{test2}`,
   `pjo-sample_1_.tex:1725`)**: the printed equality `λ_N + A_Nᵀ A_B⁻ᵀ (pᵀ C)_B - (pᵀ C)_N = 0`
   with `λ_N ≥ 0` forces `reducedCostVec ≤ 0`, characterizing minimization rather than
   maximization (`isMinOn_of_printedWeightLPFeasible`, `erratum1VMDP`).
2. **Erratum 2 — Non-Necessity of (7.2) (`\label{KKT}`, `pjo-sample_1_.tex:1715-1719`,
   `1737-1742`) at Degenerate BFSs**: `erratum2VMDP` exhibits an efficient policy whose degenerate
   regular BFS fails (7.2) for every `p > 0`; adding `λ_B ≥ 0` on `Q` restores equivalence.
3. **Errata 3–5 & Section 9 stationary variant**: `equivCountCeVMDP` refutes the Section 6 count
   `(k_{s₁}-1)⋯(k_{s_r}-1)` (`L1389-1390`); `unreachSwapVMDP` refutes the Section 3 reachability
   quantifier swap (`L636-637`); `termUnreachVMDP` refutes the unrestricted `Π = Π_r` converse
   (`L646-647`); `aggregateStationaryFreq_flow_and_sum` and `stationaryNonstatVMDP` formalize the
   Section 9 stationary projection and its finite-horizon (`T ≥ 3`) non-equivalence (`L1903-1908`).

## Main declarations

- `VMDP.isMaxOn_of_reducedCostVec_nonneg`, `VMDP.isEfficientLP_of_reducedCostVec_nonneg`,
  `VMDP.isEfficientLP_iff_exists_pos_reducedCostVec_of_nondegenerate`,
  `VMDP.IsRegularVMDP.isEfficientLP_iff_exists_pos_reducedCostVec`,
  `VMDP.kkt_multipliers_of_reducedCostVec_nonneg`.
- `VMDP.printedWeightLPFeasible`, `VMDP.repairedWeightLPFeasible`,
  `VMDP.repairedDegenerateWeightLPFeasible`, `VMDP.isMinOn_of_printedWeightLPFeasible`,
  `VMDP.isEfficientLP_iff_exists_repairedWeightLPFeasible_of_nondegenerate`,
  `VMDP.IsRegularVMDP.isEfficientLP_iff_exists_repairedWeightLPFeasible`,
  `VMDP.isEfficientLP_iff_exists_repairedDegenerateWeightLPFeasible`.
- `erratum1VMDP`, `erratum2VMDP`, `equivCountCeVMDP`, `erratum3_equiv_count_counterexample`,
  `unreachSwapVMDP`, `erratum4_unreach_quantifier_counterexample`, `termUnreachVMDP`,
  `erratum5_regular_converse_counterexample`.
- `VMDP.aggregateStationaryFreq`, `VMDP.rewardMatrix_mulVec_of_stationary`,
  `VMDP.aggregateStationaryFreq_flow_and_sum`, `stationaryNonstatVMDP`,
  `stationaryNonstatVMDP_nonstationary_opt_and_unrealizable`.

## Source correspondence

Corresponds to the weight-recovery and KKT discussion at the end of Section 7
(`pjo-sample_1_.tex:1706-1743`), Section 3 (`636-637`, `646-647`), Section 6 (`1389-1390`), and
Section 9 stationary variant (`1903-1908`) of `pjo-sample_1_.tex`
(`arXiv:2502.13697`).

## Formalization Notes

All results are proved under standard Lean axioms. See `Papers/arxiv_2502_13697/README.md`
(`## Formalization Notes`) for full details of the five formalization notes and the Section 9
stationary-model scope note.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2502_13697

namespace VMDP

variable (M : VMDP)

/-! ### 1. KKT Conditions, Lagrange Multipliers, and Weight-Recovery LPs -/

section WeightRecoveryKKT

/-- **Condition (7.2) sufficiency**: if `p` satisfies nonnegativity of the reduced
costs at a BFS `(B, x)`, then `x` maximizes `(P_p)` over `stateActionFreqSet`. -/
theorem isMaxOn_of_reducedCostVec_nonneg {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    {p : Fin M.numObjectives → ℝ}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x)
    (hrc : ∀ j, 0 ≤ reducedCostVec M.rewardMatrix hx.isLPBasis p j) :
    ∀ y ∈ M.stateActionFreqSet,
      (M.rewardMatrixᵀ *ᵥ p) ⬝ᵥ y ≤ (M.rewardMatrixᵀ *ᵥ p) ⬝ᵥ x := by
  intro y hy
  exact Papers.arxiv_2502_13697.isMaxOn_of_reducedCostVec_nonneg hx hrc y
    (M.stateActionFreqSet_eq_lpFeasibleSet ▸ hy)

/-- **Condition (7.2) sufficiency for efficiency**: if `p > 0` satisfies (7.2) at
a BFS `(B, x)`, then `x` is an efficient solution of `(vLP)`. -/
theorem isEfficientLP_of_reducedCostVec_nonneg {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    {p : Fin M.numObjectives → ℝ}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x)
    (hp : ∀ i, 0 < p i)
    (hrc : ∀ j, 0 ≤ reducedCostVec M.rewardMatrix hx.isLPBasis p j) :
    M.IsEfficientLP x := by
  rw [M.isEfficientLP_iff_exists_pos_weight]
  exact ⟨M.stateActionFreqSet_eq_lpFeasibleSet.symm ▸ hx.mem_lpFeasibleSet, p, hp,
    M.isMaxOn_of_reducedCostVec_nonneg hx hrc⟩

/-- **Condition (7.2) exactness on non-degenerate BFSs**: for a non-degenerate BFS
`(B, x)`, efficiency is equivalent to the existence of `p > 0` with nonnegative reduced costs. -/
theorem isEfficientLP_iff_exists_pos_reducedCostVec_of_nondegenerate {B : Finset M.VarIdx}
    {x : M.VarIdx → ℝ}
    (hx : IsNonDegenerateBFS M.constraintMatrix M.rhsVec B x) :
    M.IsEfficientLP x ↔
      ∃ p : Fin M.numObjectives → ℝ,
        (∀ i, 0 < p i) ∧
          ∀ j, 0 ≤ reducedCostVec M.rewardMatrix hx.isBasicFeasibleFor.isLPBasis p j := by
  rw [M.isEfficientLP_iff_exists_pos_weight]
  have hxP : x ∈ M.stateActionFreqSet :=
    M.stateActionFreqSet_eq_lpFeasibleSet.symm ▸ hx.mem_lpFeasibleSet
  constructor
  · rintro ⟨_, p, hp, hmax⟩
    refine ⟨p, hp, ?_⟩
    rw [← isMaxOn_iff_reducedCostVec_nonneg_of_nondegenerate hx]
    intro y hy
    exact hmax y (M.stateActionFreqSet_eq_lpFeasibleSet.symm ▸ hy)
  · rintro ⟨p, hp, hrc⟩
    exact ⟨hxP, p, hp, M.isMaxOn_of_reducedCostVec_nonneg hx.isBasicFeasibleFor hrc⟩

/-- **Condition (7.2) exactness in regular vMDPs**: in a regular vMDP, every BFS
is non-degenerate, so (7.2) with `p > 0` is both necessary and sufficient for efficiency. -/
theorem IsRegularVMDP.isEfficientLP_iff_exists_pos_reducedCostVec {M : VMDP}
    (hreg : M.IsRegularVMDP) {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x) :
    M.IsEfficientLP x ↔
      ∃ p : Fin M.numObjectives → ℝ,
        (∀ i, 0 < p i) ∧ ∀ j, 0 ≤ reducedCostVec M.rewardMatrix hx.isLPBasis p j :=
  M.isEfficientLP_iff_exists_pos_reducedCostVec_of_nondegenerate
    (hreg.isNonDegenerateBFS_of_isBasicFeasibleFor hx)

/-- **Lagrange multipliers for `(P_p)` (lines 1737–1742)**: when `(B, x)` satisfies (7.2) for `p`,
setting `μ = A_B⁻ᵀ (C_Bᵀ p)` and `λ = (0 on B, reducedCostVec on N)` yields exact KKT
stationarity `Aᵀ μ - Cᵀ p = λ`, dual feasibility `λ ≥ 0`, complementary slackness `λ ⬝ᵥ x = 0`,
and strong duality `μ ⬝ᵥ b = p ⬝ᵥ (C x)`. -/
theorem kkt_multipliers_of_reducedCostVec_nonneg {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    {p : Fin M.numObjectives → ℝ}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x)
    (hrc : ∀ j, 0 ≤ reducedCostVec M.rewardMatrix hx.isLPBasis p j) :
    let μ : M.RowIdx → ℝ :=
      (basisInv hx.isLPBasis)ᵀ *ᵥ
        ((M.rewardMatrix.submatrix id (Subtype.val : B → M.VarIdx))ᵀ *ᵥ p)
    let lam : M.VarIdx → ℝ := fun j ↦
      if hj : j ∈ B then 0 else reducedCostVec M.rewardMatrix hx.isLPBasis p ⟨j, hj⟩
    M.constraintMatrixᵀ *ᵥ μ - M.rewardMatrixᵀ *ᵥ p = lam ∧
      (∀ j, 0 ≤ lam j) ∧
      (∀ j, lam j * x j = 0) ∧
      μ ⬝ᵥ M.rhsVec = p ⬝ᵥ (M.rewardMatrix *ᵥ x) := by
  classical
  obtain ⟨hB, rfl, _⟩ := isBasicFeasibleFor_iff.mp hx
  intro μ lam
  have hstat : M.constraintMatrixᵀ *ᵥ μ - M.rewardMatrixᵀ *ᵥ p = lam := by
    ext j
    simp only [Pi.sub_apply, lam]
    by_cases hj : j ∈ B
    · simp only [hj, ↓reduceDIte]
      have hB_inv : (basisSubmatrix M.constraintMatrix B)ᵀ *ᵥ μ =
          (M.rewardMatrix.submatrix id (Subtype.val : B → M.VarIdx))ᵀ *ᵥ p := by
        dsimp only [μ]
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, basisInv_mul_basisSubmatrix,
          Matrix.transpose_one, Matrix.one_mulVec]
      have h1 := congrFun hB_inv ⟨j, hj⟩
      have h2 : (M.constraintMatrixᵀ *ᵥ μ) j =
          ((basisSubmatrix M.constraintMatrix B)ᵀ *ᵥ μ) ⟨j, hj⟩ := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, basisSubmatrix_apply]
      have h3 : (M.rewardMatrixᵀ *ᵥ p) j =
          ((M.rewardMatrix.submatrix id (Subtype.val : B → M.VarIdx))ᵀ *ᵥ p) ⟨j, hj⟩ := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
          id_eq]
      change (M.constraintMatrixᵀ *ᵥ μ) j - (M.rewardMatrixᵀ *ᵥ p) j = 0
      rw [h2, h3, h1, sub_self]
    · simp only [hj, ↓reduceDIte]
      have hrc_eq := congrFun (reducedCostVec_eq M.rewardMatrix hB p) ⟨j, hj⟩
      have h2 : (M.constraintMatrixᵀ *ᵥ μ) j =
          ((nonbasicSubmatrix M.constraintMatrix B)ᵀ *ᵥ μ) ⟨j, hj⟩ := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, nonbasicSubmatrix_apply]
      have h3 : (M.rewardMatrixᵀ *ᵥ p) j =
          ((M.rewardMatrix.submatrix id
            (Subtype.val : {j : M.VarIdx // j ∉ B} → M.VarIdx))ᵀ *ᵥ p) ⟨j, hj⟩ := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
          id_eq]
      change (M.constraintMatrixᵀ *ᵥ μ) j - (M.rewardMatrixᵀ *ᵥ p) j = _
      rw [hrc_eq, h2, h3]
      rfl
  have hlam0 : ∀ j, 0 ≤ lam j := fun j ↦ by
    by_cases hj : j ∈ B
    · simp [lam, hj]
    · simp only [lam, hj, ↓reduceDIte]; exact hrc ⟨j, hj⟩
  have hcs : ∀ j, lam j * basicSolution hB M.rhsVec j = 0 := fun j ↦ by
    by_cases hj : j ∈ B
    · simp [lam, hj]
    · simp [basicSolution_apply_of_notMem hB M.rhsVec hj]
  have hstrong : μ ⬝ᵥ M.rhsVec = p ⬝ᵥ (M.rewardMatrix *ᵥ basicSolution hB M.rhsVec) := by
    have hAx : M.constraintMatrix *ᵥ basicSolution hB M.rhsVec = M.rhsVec :=
      mulVec_basicSolution hB M.rhsVec
    have hdot1 : μ ⬝ᵥ M.rhsVec = (M.constraintMatrixᵀ *ᵥ μ) ⬝ᵥ basicSolution hB M.rhsVec := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      exact congrArg (μ ⬝ᵥ ·) hAx.symm
    have hdot2 : (M.rewardMatrixᵀ *ᵥ p) ⬝ᵥ basicSolution hB M.rhsVec =
        p ⬝ᵥ (M.rewardMatrix *ᵥ basicSolution hB M.rhsVec) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hcs_sum : lam ⬝ᵥ basicSolution hB M.rhsVec = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hcs j
    rw [hdot1, ← hdot2]
    have hsub : (M.constraintMatrixᵀ *ᵥ μ - M.rewardMatrixᵀ *ᵥ p) ⬝ᵥ
        basicSolution hB M.rhsVec = 0 := by
      rw [hstat]; exact hcs_sum
    rw [sub_dotProduct] at hsub
    linarith
  exact ⟨hstat, hlam0, hcs, hstrong⟩

/-- Feasibility of the **printed** auxiliary weight-recovery LP (7.3) (`\label{test2}`,
`pjo-sample_1_.tex:1725`), which has `+ λ_N` on the left-hand side. -/
def printedWeightLPFeasible {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x) (ε : ℝ)
    (lamN : {j : M.VarIdx // j ∉ B} → ℝ) (p : Fin M.numObjectives → ℝ) : Prop :=
  lamN + reducedCostVec M.rewardMatrix hx.isLPBasis p = 0 ∧
    (∀ j, 0 ≤ lamN j) ∧ (∀ i, ε ≤ p i)

/-- Definitional equality for `VMDP.printedWeightLPFeasible`. -/
theorem printedWeightLPFeasible_def {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x) (ε : ℝ)
    (lamN : {j : M.VarIdx // j ∉ B} → ℝ) (p : Fin M.numObjectives → ℝ) :
    M.printedWeightLPFeasible hx ε lamN p =
      (lamN + reducedCostVec M.rewardMatrix hx.isLPBasis p = 0 ∧
        (∀ j, 0 ≤ lamN j) ∧ (∀ i, ε ≤ p i)) := by rfl

/-- Characterization of `VMDP.printedWeightLPFeasible`. -/
@[simp]
theorem printedWeightLPFeasible_iff {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    {hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x} {ε : ℝ}
    {lamN : {j : M.VarIdx // j ∉ B} → ℝ} {p : Fin M.numObjectives → ℝ} :
    M.printedWeightLPFeasible hx ε lamN p ↔
      lamN + reducedCostVec M.rewardMatrix hx.isLPBasis p = 0 ∧
        (∀ j, 0 ≤ lamN j) ∧ (∀ i, ε ≤ p i) := by rfl

/-- Feasibility of the **repaired** auxiliary weight-recovery LP (7.3) with `-λ_N` in place of
`+λ_N`, encoding condition (7.2) (`reducedCostVec ≥ 0`). -/
def repairedWeightLPFeasible {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x) (ε : ℝ)
    (lamN : {j : M.VarIdx // j ∉ B} → ℝ) (p : Fin M.numObjectives → ℝ) : Prop :=
  -lamN + reducedCostVec M.rewardMatrix hx.isLPBasis p = 0 ∧
    (∀ j, 0 ≤ lamN j) ∧ (∀ i, ε ≤ p i)

/-- Definitional equality for `VMDP.repairedWeightLPFeasible`. -/
theorem repairedWeightLPFeasible_def {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x) (ε : ℝ)
    (lamN : {j : M.VarIdx // j ∉ B} → ℝ) (p : Fin M.numObjectives → ℝ) :
    M.repairedWeightLPFeasible hx ε lamN p =
      (-lamN + reducedCostVec M.rewardMatrix hx.isLPBasis p = 0 ∧
        (∀ j, 0 ≤ lamN j) ∧ (∀ i, ε ≤ p i)) := by rfl

/-- Characterization of `VMDP.repairedWeightLPFeasible`. -/
@[simp]
theorem repairedWeightLPFeasible_iff {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    {hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x} {ε : ℝ}
    {lamN : {j : M.VarIdx // j ∉ B} → ℝ} {p : Fin M.numObjectives → ℝ} :
    M.repairedWeightLPFeasible hx ε lamN p ↔
      -lamN + reducedCostVec M.rewardMatrix hx.isLPBasis p = 0 ∧
        (∀ j, 0 ≤ lamN j) ∧ (∀ i, ε ≤ p i) := by rfl

/-- Feasibility of the **general degenerate** weight-recovery LP allowing nonnegative Lagrange
multipliers `lamB` on degenerate basic indices `Q = {i ∈ B : x_i = 0}` together with the
repaired `-λ_N` sign. -/
def repairedDegenerateWeightLPFeasible {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x) (ε : ℝ)
    (lamB : B → ℝ) (lamN : {j : M.VarIdx // j ∉ B} → ℝ)
    (p : Fin M.numObjectives → ℝ) : Prop :=
  -lamN + ((nonbasicSubmatrix M.constraintMatrix B)ᵀ *ᵥ
      ((basisInv hx.isLPBasis)ᵀ *ᵥ
        ((M.rewardMatrix.submatrix id (Subtype.val : B → M.VarIdx))ᵀ *ᵥ p + lamB)) -
      (M.rewardMatrix.submatrix id
        (Subtype.val : {j : M.VarIdx // j ∉ B} → M.VarIdx))ᵀ *ᵥ p) = 0 ∧
    (∀ i, 0 ≤ lamB i) ∧ (∀ i, 0 < x i.1 → lamB i = 0) ∧
    (∀ j, 0 ≤ lamN j) ∧ (∀ i, ε ≤ p i)

/-- Definitional equality for `VMDP.repairedDegenerateWeightLPFeasible`. -/
theorem repairedDegenerateWeightLPFeasible_def {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x) (ε : ℝ)
    (lamB : B → ℝ) (lamN : {j : M.VarIdx // j ∉ B} → ℝ)
    (p : Fin M.numObjectives → ℝ) :
    M.repairedDegenerateWeightLPFeasible hx ε lamB lamN p =
      (-lamN + ((nonbasicSubmatrix M.constraintMatrix B)ᵀ *ᵥ
          ((basisInv hx.isLPBasis)ᵀ *ᵥ
            ((M.rewardMatrix.submatrix id (Subtype.val : B → M.VarIdx))ᵀ *ᵥ p + lamB)) -
          (M.rewardMatrix.submatrix id
            (Subtype.val : {j : M.VarIdx // j ∉ B} → M.VarIdx))ᵀ *ᵥ p) = 0 ∧
        (∀ i, 0 ≤ lamB i) ∧ (∀ i, 0 < x i.1 → lamB i = 0) ∧
        (∀ j, 0 ≤ lamN j) ∧ (∀ i, ε ≤ p i)) := by rfl

/-- Characterization of `VMDP.repairedDegenerateWeightLPFeasible`. -/
@[simp]
theorem repairedDegenerateWeightLPFeasible_iff {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    {hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x} {ε : ℝ}
    {lamB : B → ℝ} {lamN : {j : M.VarIdx // j ∉ B} → ℝ}
    {p : Fin M.numObjectives → ℝ} :
    M.repairedDegenerateWeightLPFeasible hx ε lamB lamN p ↔
      -lamN + ((nonbasicSubmatrix M.constraintMatrix B)ᵀ *ᵥ
          ((basisInv hx.isLPBasis)ᵀ *ᵥ
            ((M.rewardMatrix.submatrix id (Subtype.val : B → M.VarIdx))ᵀ *ᵥ p + lamB)) -
          (M.rewardMatrix.submatrix id
            (Subtype.val : {j : M.VarIdx // j ∉ B} → M.VarIdx))ᵀ *ᵥ p) = 0 ∧
        (∀ i, 0 ≤ lamB i) ∧ (∀ i, 0 < x i.1 → lamB i = 0) ∧
        (∀ j, 0 ≤ lamN j) ∧ (∀ i, ε ≤ p i) := by rfl

/-- **Erratum 1 diagnosis**: any feasible solution `(lamN, p)` of the printed LP (7.3)
(`+ λ_N`) enforces `reducedCostVec ≤ 0`, so `x` *minimizes* `(Cᵀ *ᵥ p) ⬝ᵥ ·` over `P` rather
than maximizing it. -/
theorem isMinOn_of_printedWeightLPFeasible {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    {ε : ℝ} {lamN : {j : M.VarIdx // j ∉ B} → ℝ} {p : Fin M.numObjectives → ℝ}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x)
    (hfeas : M.printedWeightLPFeasible hx ε lamN p) :
    ∀ y ∈ M.stateActionFreqSet,
      (M.rewardMatrixᵀ *ᵥ p) ⬝ᵥ x ≤ (M.rewardMatrixᵀ *ᵥ p) ⬝ᵥ y := by
  obtain ⟨heq, hlam0, _⟩ := hfeas
  have hrc_neg : ∀ j, 0 ≤ reducedCostVec M.rewardMatrix hx.isLPBasis (-p) j := fun j ↦ by
    have hlin : reducedCostVec M.rewardMatrix hx.isLPBasis (-p) =
        -reducedCostVec M.rewardMatrix hx.isLPBasis p := by
      rw [reducedCostVec_def, reducedCostVec_def, Matrix.mulVec_neg]
    have hj := congrFun heq j
    simp only [Pi.add_apply, Pi.zero_apply] at hj
    rw [hlin, Pi.neg_apply]
    linarith [hlam0 j]
  intro y hy
  have hmax := M.isMaxOn_of_reducedCostVec_nonneg hx hrc_neg y hy
  rw [Matrix.mulVec_neg, neg_dotProduct, neg_dotProduct, neg_le_neg_iff] at hmax
  exact hmax

private lemma exists_scale_pos_ge {k : ℕ} {ε : ℝ} (hε : 0 < ε) {p : Fin k → ℝ}
    (hp : ∀ i, 0 < p i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, ε ≤ t * p i := by
  by_cases hk : Nonempty (Fin k)
  · have hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ p hne
    refine ⟨ε / p i₀, div_pos hε (hp i₀), fun i ↦ ?_⟩
    have hle : p i₀ ≤ p i := hi₀ i (Finset.mem_univ i)
    calc ε = (ε / p i₀) * p i₀ := (div_mul_cancel₀ ε (hp i₀).ne').symm
      _ ≤ (ε / p i₀) * p i := mul_le_mul_of_nonneg_left hle (div_pos hε (hp i₀)).le
  · refine ⟨1, zero_lt_one, fun i ↦ False.elim (hk ⟨i⟩)⟩

/-- **Erratum 1 sharp repair (non-degenerate BFS)**: with the corrected sign `-λ_N`, for any
fixed `ε > 0` and any non-degenerate BFS `(B, x)`, efficiency is equivalent to feasibility of
`repairedWeightLPFeasible hx ε`, and every feasible `(lamN, p)` recovers positive weights `p`
for which `x` maximizes `(P_p)`. -/
theorem isEfficientLP_iff_exists_repairedWeightLPFeasible_of_nondegenerate
    {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    (hx : IsNonDegenerateBFS M.constraintMatrix M.rhsVec B x) {ε : ℝ} (hε : 0 < ε) :
    M.IsEfficientLP x ↔
      ∃ lamN p, M.repairedWeightLPFeasible hx.isBasicFeasibleFor ε lamN p := by
  rw [M.isEfficientLP_iff_exists_pos_reducedCostVec_of_nondegenerate hx]
  constructor
  · rintro ⟨p, hp, hrc⟩
    obtain ⟨t, ht, htp⟩ := exists_scale_pos_ge hε hp
    refine ⟨t • reducedCostVec M.rewardMatrix hx.isBasicFeasibleFor.isLPBasis p, t • p, ?_, ?_, ?_⟩
    · rw [reducedCostVec_def, reducedCostVec_def, Matrix.mulVec_smul, neg_add_cancel]
    · intro j; exact mul_nonneg ht.le (hrc j)
    · intro i; exact htp i
  · rintro ⟨lamN, p, heq, hlam0, hpε⟩
    refine ⟨p, fun i ↦ lt_of_lt_of_le hε (hpε i), fun j ↦ ?_⟩
    have hj := congrFun heq j
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hj
    linarith [hlam0 j]

/-- **Erratum 1 sharp repair (regular vMDP)**: in a regular vMDP, for any BFS `(B, x)` and any
`ε > 0`, `x` is efficient if and only if `repairedWeightLPFeasible hx ε` is feasible. -/
theorem IsRegularVMDP.isEfficientLP_iff_exists_repairedWeightLPFeasible {M : VMDP}
    (hreg : M.IsRegularVMDP) {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x) {ε : ℝ} (hε : 0 < ε) :
    M.IsEfficientLP x ↔ ∃ lamN p, M.repairedWeightLPFeasible hx ε lamN p :=
  M.isEfficientLP_iff_exists_repairedWeightLPFeasible_of_nondegenerate
    (hreg.isNonDegenerateBFS_of_isBasicFeasibleFor hx) hε

/-- **Errata 1 & 2 sharp repair (arbitrary possibly degenerate BFS)**: for any BFS `(B, x)` of any
vMDP and any `ε > 0`, `x` is efficient if and only if `repairedDegenerateWeightLPFeasible hx ε`
is feasible. -/
theorem isEfficientLP_iff_exists_repairedDegenerateWeightLPFeasible
    {B : Finset M.VarIdx} {x : M.VarIdx → ℝ}
    (hx : IsBasicFeasibleFor M.constraintMatrix M.rhsVec B x) {ε : ℝ} (hε : 0 < ε) :
    M.IsEfficientLP x ↔
      ∃ lamB lamN p, M.repairedDegenerateWeightLPFeasible hx ε lamB lamN p := by
  rw [M.isEfficientLP_iff_exists_pos_weight]
  have hxP : x ∈ M.stateActionFreqSet :=
    M.stateActionFreqSet_eq_lpFeasibleSet.symm ▸ hx.mem_lpFeasibleSet
  constructor
  · rintro ⟨_, p, hp, hmax⟩
    have hmaxLP : ∀ y ∈ lpFeasibleSet M.constraintMatrix M.rhsVec,
        (M.rewardMatrixᵀ *ᵥ p) ⬝ᵥ y ≤ (M.rewardMatrixᵀ *ᵥ p) ⬝ᵥ x := fun y hy ↦
      hmax y (M.stateActionFreqSet_eq_lpFeasibleSet.symm ▸ hy)
    obtain ⟨lamB, hlamB0, hlamBcs, hrc⟩ :=
      (isMaxOn_iff_exists_degenerateKKT hx).mp hmaxLP
    obtain ⟨t, ht, htp⟩ := exists_scale_pos_ge hε hp
    let rc : {j : M.VarIdx // j ∉ B} → ℝ :=
      (nonbasicSubmatrix M.constraintMatrix B)ᵀ *ᵥ
        ((basisInv hx.isLPBasis)ᵀ *ᵥ
          ((M.rewardMatrix.submatrix id (Subtype.val : B → M.VarIdx))ᵀ *ᵥ p + lamB)) -
        (M.rewardMatrix.submatrix id
          (Subtype.val : {j : M.VarIdx // j ∉ B} → M.VarIdx))ᵀ *ᵥ p
    refine ⟨t • lamB, t • rc, t • p, ?_, fun i ↦ mul_nonneg ht.le (hlamB0 i),
      fun i hi ↦ by simp [hlamBcs i hi], fun j ↦ mul_nonneg ht.le (hrc j), htp⟩
    have hscale :
        (nonbasicSubmatrix M.constraintMatrix B)ᵀ *ᵥ
            ((basisInv hx.isLPBasis)ᵀ *ᵥ
              ((M.rewardMatrix.submatrix id (Subtype.val : B → M.VarIdx))ᵀ *ᵥ (t • p) +
                t • lamB)) -
          (M.rewardMatrix.submatrix id
            (Subtype.val : {j : M.VarIdx // j ∉ B} → M.VarIdx))ᵀ *ᵥ (t • p) = t • rc := by
      simp only [rc, Matrix.mulVec_smul, ← smul_add, ← smul_sub]
    rw [hscale, neg_add_cancel]
  · rintro ⟨lamB, lamN, p, heq, hlamB0, hlamBcs, hlamN0, hpε⟩
    have hrc : ∀ j, 0 ≤ ((nonbasicSubmatrix M.constraintMatrix B)ᵀ *ᵥ
        ((basisInv hx.isLPBasis)ᵀ *ᵥ
          ((M.rewardMatrix.submatrix id (Subtype.val : B → M.VarIdx))ᵀ *ᵥ p + lamB)) -
        (M.rewardMatrix.submatrix id
          (Subtype.val : {j : M.VarIdx // j ∉ B} → M.VarIdx))ᵀ *ᵥ p) j := fun j ↦ by
      have hj := congrFun heq j
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hj
      linarith [hlamN0 j]
    have hmaxLP := (isMaxOn_iff_exists_degenerateKKT hx).mpr ⟨lamB, hlamB0, hlamBcs, hrc⟩
    exact ⟨hxP, p, fun i ↦ lt_of_lt_of_le hε (hpε i), fun y hy ↦
      hmaxLP y (M.stateActionFreqSet_eq_lpFeasibleSet ▸ hy)⟩

end WeightRecoveryKKT

end VMDP

/-! ### 2. Concrete Genuine-`VMDP` Counterexamples for Source Discrepancies 1 and 2 -/

section ErrataCounterexamples

private lemma reducedCostVec_eq_sub_of_col_eq {m n : Type*} [Fintype m] {k : ℕ}
    {A : Matrix m n ℝ} {B : Finset n} (C : Matrix (Fin k) n ℝ) (hB : IsLPBasis A B)
    (p : Fin k → ℝ) (i₀ : B) (j₀ : {j : n // j ∉ B})
    (hcol : ∀ r : m, A r j₀.1 = A r i₀.1) :
    reducedCostVec C hB p j₀ = (Cᵀ *ᵥ p) i₀.1 - (Cᵀ *ᵥ p) j₀.1 := by
  classical
  rw [reducedCostVec_eq, Pi.sub_apply]
  let u : m → ℝ := (basisInv hB)ᵀ *ᵥ ((C.submatrix id (Subtype.val : B → n))ᵀ *ᵥ p)
  have h1 : ((nonbasicSubmatrix A B)ᵀ *ᵥ u) j₀ = ((basisSubmatrix A B)ᵀ *ᵥ u) i₀ := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, nonbasicSubmatrix_apply,
      basisSubmatrix_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hcol r]
  have h2 : (basisSubmatrix A B)ᵀ *ᵥ u = (C.submatrix id (Subtype.val : B → n))ᵀ *ᵥ p := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec]
    have hmul : (basisSubmatrix A B)ᵀ * (basisInv hB)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, basisInv_mul_basisSubmatrix, Matrix.transpose_one]
    rw [hmul, Matrix.one_mulVec]
  change ((nonbasicSubmatrix A B)ᵀ *ᵥ u) j₀ -
      ((C.submatrix id (Subtype.val : {j : n // j ∉ B} → n))ᵀ *ᵥ p) j₀ = _
  rw [h1, h2]
  rfl

/-- Concrete regular `VMDP` (`T = 2`, `S = 1`, `k₀ = 2`, `k = 2`) witnessing the sign error in
the printed weight-recovery LP (7.3): action `0` yields reward `(0, 0)` and
action `1` yields reward `(1, 1)`. -/
noncomputable abbrev erratum1VMDP : VMDP where
  numDecisionEpochs := 1
  numDecisionEpochs_pos := Nat.zero_lt_one
  numStates := 1
  numStates_pos := Nat.zero_lt_one
  numActions := fun _ ↦ 2
  numActions_pos := fun _ ↦ by omega
  exists_two_le_numActions := ⟨0, by omega⟩
  numObjectives := 2
  reward := fun _ _ a _ ↦ if a = 1 then 1 else 0
  termReward := fun _ _ ↦ 0
  transProb := fun _ _ _ ↦ PMF.pure 0
  initDist := fun _ ↦ 1
  initDist_pos := fun _ ↦ zero_lt_one
  sum_initDist := by simp

/-- The efficient deterministic selector in `erratum1VMDP` (always selecting action `1`). -/
noncomputable def erratum1BestSel : erratum1VMDP.DetSelector := fun _ _ ↦ 1

/-- The strictly dominated deterministic selector in `erratum1VMDP` (always selecting action
`0`). -/
noncomputable def erratum1WorstSel : erratum1VMDP.DetSelector := fun _ _ ↦ 0

/-- `erratum1VMDP` is a regular vMDP (its unique state is reachable at every epoch under every
policy). -/
theorem erratum1VMDP_isRegular : erratum1VMDP.IsRegularVMDP := by
  rw [VMDP.isRegularVMDP_iff]
  intro s t
  refine ⟨0, fun a ↦ ?_⟩
  have hs : s = 0 := Subsingleton.elim s 0
  subst hs
  simp [erratum1VMDP, VMDP.transProbReal_def]

/-- In `erratum1VMDP`, `erratum1BestSel` yields an efficient BFS `x₁`, while `erratum1WorstSel`
yields an inefficient BFS `x₀`. -/
theorem erratum1_efficiency :
    erratum1VMDP.IsEfficientLP
        (erratum1VMDP.stateActionFreq (erratum1VMDP.detPolicy erratum1BestSel)) ∧
      ¬ erratum1VMDP.IsEfficientLP
        (erratum1VMDP.stateActionFreq (erratum1VMDP.detPolicy erratum1WorstSel)) := by
  have hval : ∀ π : erratum1VMDP.Policy, ∀ i : Fin 2,
      erratum1VMDP.policyValue π i = erratum1VMDP.actionProb π 0 0 1 := fun π i ↦ by
    rw [VMDP.policyValue_def, Fin.sum_univ_one, VMDP.expectedRewardFrom_eq_sum_state_action]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have h0 : ((0 : Fin 1).castSucc : Fin 2) = 0 := rfl
    rw [h0, VMDP.stateDistGiven_zero]
    change 1 * ((((PMF.pure (0 : Fin 1)) 0).toReal * erratum1VMDP.actionProb π 0 0 0 * (0 : ℝ) +
      ((PMF.pure (0 : Fin 1)) 0).toReal * erratum1VMDP.actionProb π 0 0 1 * (1 : ℝ)) +
      ((erratum1VMDP.stateDistGiven π 0 (Fin.last 1)) 0).toReal * (0 : ℝ)) = _
    simp
  have hbest : erratum1VMDP.IsEfficientPolicy (erratum1VMDP.detPolicy erratum1BestSel) := by
    rw [VMDP.isEfficientPolicy_iff]
    intro π' hle
    ext i
    rw [hval, hval]
    have h1 : erratum1VMDP.actionProb (erratum1VMDP.detPolicy erratum1BestSel) 0 0 1 = 1 := by
      simp [VMDP.actionProb_def, VMDP.detPolicy_apply, erratum1BestSel]
    have h2 : erratum1VMDP.actionProb π' 0 0 1 ≤ 1 := by
      rw [VMDP.actionProb_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
    have h3 := hle i
    rw [hval, hval, h1] at h3
    linarith
  have hworst : ¬ erratum1VMDP.IsEfficientPolicy (erratum1VMDP.detPolicy erratum1WorstSel) := by
    rw [VMDP.isEfficientPolicy_iff]
    intro h
    have hle : erratum1VMDP.policyValue (erratum1VMDP.detPolicy erratum1WorstSel) ≤
        erratum1VMDP.policyValue (erratum1VMDP.detPolicy erratum1BestSel) := fun i ↦ by
      rw [hval, hval]
      simp [VMDP.actionProb_def, VMDP.detPolicy_apply, erratum1WorstSel, erratum1BestSel]
    have heq := congrFun (h _ hle) 0
    rw [hval, hval] at heq
    simp [VMDP.actionProb_def, VMDP.detPolicy_apply, erratum1WorstSel, erratum1BestSel] at heq
  exact ⟨(erratum1VMDP.isEfficientPolicy_iff_isEfficientLP _).mp hbest,
    fun h ↦ hworst ((erratum1VMDP.isEfficientPolicy_iff_isEfficientLP _).mpr h)⟩

/-- **Erratum 1 counterexample (part 1)**: at the non-degenerate efficient regular BFS of
`erratum1VMDP`, the printed weight-recovery LP (7.3) (`+ λ_N`) is infeasible for every `ε > 0`. -/
theorem erratum1_printedWeightLP_infeasible_at_efficient {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ lamN p, erratum1VMDP.printedWeightLPFeasible
      (erratum1VMDP.isBasicFeasibleFor_regularBasis erratum1BestSel) ε lamN p := by
  rintro ⟨lamN, p, heq, hlam0, hpε⟩
  let hB := (erratum1VMDP.isBasicFeasibleFor_regularBasis erratum1BestSel).isLPBasis
  let i₀ : erratum1VMDP.regularBasis erratum1BestSel :=
    ⟨.inl (0, ⟨0, 1⟩), by rw [VMDP.mem_regularBasis_inl]; rfl⟩
  let j₀ : {j : erratum1VMDP.VarIdx // j ∉ erratum1VMDP.regularBasis erratum1BestSel} :=
    ⟨.inl (0, ⟨0, 0⟩), by rw [VMDP.mem_regularBasis_inl]; decide⟩
  have hcol : ∀ r : erratum1VMDP.RowIdx,
      erratum1VMDP.constraintMatrix r j₀.1 = erratum1VMDP.constraintMatrix r i₀.1 := fun r ↦ by
    dsimp only [j₀, i₀]
    rw [VMDP.constraintMatrix_apply_inl, VMDP.constraintMatrix_apply_inl]
    simp only [VMDP.transProbReal_def]
  have hrc := reducedCostVec_eq_sub_of_col_eq erratum1VMDP.rewardMatrix hB p i₀ j₀ hcol
  have hval_i₀ : (erratum1VMDP.rewardMatrixᵀ *ᵥ p) i₀.1 = p 0 + p 1 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, i₀]
    rw [VMDP.rewardMatrix_apply_inl, VMDP.rewardMatrix_apply_inl]
    change (1 : ℝ) * p 0 + (1 : ℝ) * p 1 = p 0 + p 1
    ring
  have hval_j₀ : (erratum1VMDP.rewardMatrixᵀ *ᵥ p) j₀.1 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, j₀]
    rw [VMDP.rewardMatrix_apply_inl, VMDP.rewardMatrix_apply_inl]
    change (0 : ℝ) * p 0 + (0 : ℝ) * p 1 = 0
    ring
  have hj := congrFun heq j₀
  simp only [Pi.add_apply, Pi.zero_apply] at hj
  rw [hrc, hval_i₀, hval_j₀, sub_zero] at hj
  linarith [hlam0 j₀, hpε 0, hpε 1]

/-- **Erratum 1 counterexample (part 2)**: at the strictly dominated (inefficient) regular BFS of
`erratum1VMDP`, the printed weight-recovery LP (7.3) (`+ λ_N`) is feasible for every `ε > 0`. -/
theorem erratum1_printedWeightLP_feasible_at_inefficient {ε : ℝ} :
    ∃ lamN p, erratum1VMDP.printedWeightLPFeasible
      (erratum1VMDP.isBasicFeasibleFor_regularBasis erratum1WorstSel) ε lamN p := by
  let p : Fin 2 → ℝ := fun _ ↦ max ε 1
  let hB := (erratum1VMDP.isBasicFeasibleFor_regularBasis erratum1WorstSel).isLPBasis
  refine ⟨-reducedCostVec erratum1VMDP.rewardMatrix hB p, p, neg_add_cancel _, ?_,
    fun _ ↦ le_max_left ε 1⟩
  intro j
  have hj_eq : j.1 = .inl (0, ⟨0, 1⟩) := by
    cases h : j.1 with
    | inl q =>
      rcases q with ⟨t, ⟨s, a⟩⟩
      have ht : t = 0 := Subsingleton.elim t 0
      have hs : s = 0 := Subsingleton.elim s 0
      subst ht; subst hs
      fin_cases a
      · exact False.elim (j.2 (by rw [h, VMDP.mem_regularBasis_inl]; rfl))
      · rfl
    | inr s =>
      exact False.elim (j.2 (by rw [h]; exact erratum1VMDP.inr_mem_regularBasis _ s))
  let i₀ : erratum1VMDP.regularBasis erratum1WorstSel :=
    ⟨.inl (0, ⟨0, 0⟩), by rw [VMDP.mem_regularBasis_inl]; rfl⟩
  have hcol : ∀ r : erratum1VMDP.RowIdx,
      erratum1VMDP.constraintMatrix r j.1 = erratum1VMDP.constraintMatrix r i₀.1 := fun r ↦ by
    rw [hj_eq]
    dsimp only [i₀]
    rw [VMDP.constraintMatrix_apply_inl, VMDP.constraintMatrix_apply_inl]
    simp only [VMDP.transProbReal_def]
  have hrc := reducedCostVec_eq_sub_of_col_eq erratum1VMDP.rewardMatrix hB p i₀ j hcol
  rw [Pi.neg_apply, hrc, hj_eq]
  have hval_i₀ : (erratum1VMDP.rewardMatrixᵀ *ᵥ p) i₀.1 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, i₀]
    rw [VMDP.rewardMatrix_apply_inl, VMDP.rewardMatrix_apply_inl]
    change (0 : ℝ) * p 0 + (0 : ℝ) * p 1 = 0
    ring
  have hval_j : (erratum1VMDP.rewardMatrixᵀ *ᵥ p) (.inl (0, ⟨0, 1⟩)) = p 0 + p 1 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two]
    rw [VMDP.rewardMatrix_apply_inl, VMDP.rewardMatrix_apply_inl]
    change (1 : ℝ) * p 0 + (1 : ℝ) * p 1 = p 0 + p 1
    ring
  rw [hval_i₀, hval_j]
  have hp0 : 0 ≤ p 0 := zero_le_one.trans (le_max_right ε 1)
  have hp1 : 0 ≤ p 1 := zero_le_one.trans (le_max_right ε 1)
  linarith

/-- **Erratum 1 verification of repair**: in `erratum1VMDP`, the repaired LP (`-λ_N`) is feasible
at the efficient BFS and infeasible at the inefficient BFS for every `ε > 0`. -/
theorem erratum1_repairedWeightLP_feasible_at_efficient {ε : ℝ} (hε : 0 < ε) :
    (∃ lamN p, erratum1VMDP.repairedWeightLPFeasible
        (erratum1VMDP.isBasicFeasibleFor_regularBasis erratum1BestSel) ε lamN p) ∧
    (¬ ∃ lamN p, erratum1VMDP.repairedWeightLPFeasible
        (erratum1VMDP.isBasicFeasibleFor_regularBasis erratum1WorstSel) ε lamN p) := by
  have h1 := (erratum1VMDP_isRegular.isEfficientLP_iff_exists_repairedWeightLPFeasible
    (erratum1VMDP.isBasicFeasibleFor_regularBasis erratum1BestSel) hε).mp erratum1_efficiency.1
  have h2 : ¬ ∃ lamN p, erratum1VMDP.repairedWeightLPFeasible
      (erratum1VMDP.isBasicFeasibleFor_regularBasis erratum1WorstSel) ε lamN p := fun h ↦
    erratum1_efficiency.2 ((erratum1VMDP_isRegular.isEfficientLP_iff_exists_repairedWeightLPFeasible
      (erratum1VMDP.isBasicFeasibleFor_regularBasis erratum1WorstSel) hε).mpr h)
  exact ⟨h1, h2⟩

/-- Concrete general `VMDP` (`T = 3`, `S = 2`, `k_s = 2`, `k = 2`) witnessing failure of
necessity of (7.2) at a degenerate regular BFS: every transition moves
deterministically to state `0`, making `(t = 1, s = 1)` unreachable under all policies, while
reward is `(1, 1)` only at the unreachable triple `(t = 1, s = 1, a = 1)` and `(0, 0)` elsewhere.
-/
noncomputable abbrev erratum2VMDP : VMDP where
  numDecisionEpochs := 2
  numDecisionEpochs_pos := by omega
  numStates := 2
  numStates_pos := by omega
  numActions := fun _ ↦ 2
  numActions_pos := fun _ ↦ by omega
  exists_two_le_numActions := ⟨0, by omega⟩
  numObjectives := 2
  reward := fun t s a _ ↦ if t = 1 ∧ s = 1 ∧ a = 1 then 1 else 0
  termReward := fun _ _ ↦ 0
  transProb := fun _ _ _ ↦ PMF.pure 0
  initDist := fun _ ↦ 1 / 2
  initDist_pos := fun _ ↦ by norm_num
  sum_initDist := by simp

/-- The deterministic selector in `erratum2VMDP` selecting action `0` everywhere. -/
noncomputable def erratum2Sel : erratum2VMDP.DetSelector := fun _ _ ↦ 0

private lemma erratum2_stateDistGiven_one (π : erratum2VMDP.Policy) (s₀ : Fin 2) :
    erratum2VMDP.stateDistGiven π s₀ 1 = PMF.pure 0 := by
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  rw [h1, VMDP.stateDistGiven_succ]
  change (erratum2VMDP.stateDistGiven π s₀ 0).bind
    (fun s ↦ (π 0 s).bind fun _ ↦ PMF.pure 0) = PMF.pure 0
  simp only [PMF.bind_const]

/-- Every policy in `erratum2VMDP` has value `(0, 0)`, so `detPolicy erratum2Sel` is an efficient
deterministic policy and its regular BFS is efficient and degenerate. -/
theorem erratum2_policy_efficient_and_degenerate :
    erratum2VMDP.IsEfficientPolicy (erratum2VMDP.detPolicy erratum2Sel) ∧
      erratum2VMDP.IsEfficientLP
        (erratum2VMDP.stateActionFreq (erratum2VMDP.detPolicy erratum2Sel)) ∧
      ¬ IsNonDegenerateBFS erratum2VMDP.constraintMatrix erratum2VMDP.rhsVec
        (erratum2VMDP.regularBasis erratum2Sel)
        (erratum2VMDP.stateActionFreq (erratum2VMDP.detPolicy erratum2Sel)) := by
  have hval0 : ∀ π : erratum2VMDP.Policy, erratum2VMDP.policyValue π = 0 := fun π ↦ by
    ext i
    rw [VMDP.policyValue_def]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    refine Finset.sum_eq_zero fun s₀ _ ↦ ?_
    rw [VMDP.expectedRewardFrom_eq_sum_state_action]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    have h0 : ((0 : Fin 2).castSucc : Fin 3) = 0 := rfl
    have h1 : ((1 : Fin 2).castSucc : Fin 3) = 1 := rfl
    rw [h0, h1, erratum2_stateDistGiven_one]
    change (1 / 2 : ℝ) *
        ((((erratum2VMDP.stateDistGiven π s₀ 0 0).toReal *
              erratum2VMDP.actionProb π 0 0 0 * (0 : ℝ) +
            (erratum2VMDP.stateDistGiven π s₀ 0 0).toReal *
              erratum2VMDP.actionProb π 0 0 1 * (0 : ℝ)) +
          ((erratum2VMDP.stateDistGiven π s₀ 0 1).toReal *
              erratum2VMDP.actionProb π 0 1 0 * (0 : ℝ) +
            (erratum2VMDP.stateDistGiven π s₀ 0 1).toReal *
              erratum2VMDP.actionProb π 0 1 1 * (0 : ℝ))) +
         ((((PMF.pure (0 : Fin 2)) 0).toReal *
              erratum2VMDP.actionProb π 1 0 0 * (0 : ℝ) +
            ((PMF.pure (0 : Fin 2)) 0).toReal *
              erratum2VMDP.actionProb π 1 0 1 * (0 : ℝ)) +
          (((PMF.pure (0 : Fin 2)) 1).toReal *
              erratum2VMDP.actionProb π 1 1 0 * (0 : ℝ) +
            ((PMF.pure (0 : Fin 2)) 1).toReal *
              erratum2VMDP.actionProb π 1 1 1 * (1 : ℝ))) +
         (((erratum2VMDP.stateDistGiven π s₀ (Fin.last 2) 0).toReal * (0 : ℝ)) +
          ((erratum2VMDP.stateDistGiven π s₀ (Fin.last 2) 1).toReal * (0 : ℝ)))) = 0
    simp
  have heffP : erratum2VMDP.IsEfficientPolicy (erratum2VMDP.detPolicy erratum2Sel) := by
    rw [VMDP.isEfficientPolicy_iff]
    intro π' _
    rw [hval0, hval0]
  have heffLP : erratum2VMDP.IsEfficientLP
      (erratum2VMDP.stateActionFreq (erratum2VMDP.detPolicy erratum2Sel)) :=
    (erratum2VMDP.isEfficientPolicy_iff_isEfficientLP _).mp heffP
  have hdeg : ¬ IsNonDegenerateBFS erratum2VMDP.constraintMatrix erratum2VMDP.rhsVec
      (erratum2VMDP.regularBasis erratum2Sel)
      (erratum2VMDP.stateActionFreq (erratum2VMDP.detPolicy erratum2Sel)) := by
    intro hnd
    have hpos := (isNonDegenerateBFS_iff.mp hnd).2 (.inl (1, ⟨1, 0⟩))
      (by rw [VMDP.mem_regularBasis_inl]; rfl)
    rw [VMDP.stateActionFreq_inl] at hpos
    have h1 : ((1 : Fin 2).castSucc : Fin 3) = 1 := rfl
    rw [h1] at hpos
    simp_rw [erratum2_stateDistGiven_one] at hpos
    simp at hpos
  exact ⟨heffP, heffLP, hdeg⟩

/-- **Erratum 2 counterexample**: at the degenerate regular BFS `(regularBasis erratum2Sel, x_π)`
of the efficient deterministic policy `detPolicy erratum2Sel`, the nonbasic reduced cost at
`(t = 1, s = 1, a = 1)` equals `-(p 0 + p 1) < 0` for EVERY positive weight vector `p > 0`.
Hence condition (7.2) fails for every `p > 0` despite efficiency and optimality
for `(P_p)`. -/
theorem erratum2_kkt_7_2_fails :
    ∀ p : Fin 2 → ℝ, (∀ i, 0 < p i) →
      ¬ ∀ j, 0 ≤ reducedCostVec erratum2VMDP.rewardMatrix
        (erratum2VMDP.isBasicFeasibleFor_regularBasis erratum2Sel).isLPBasis p j := by
  intro p hp hrc
  let hB := (erratum2VMDP.isBasicFeasibleFor_regularBasis erratum2Sel).isLPBasis
  let i₀ : erratum2VMDP.regularBasis erratum2Sel :=
    ⟨.inl (1, ⟨1, 0⟩), by rw [VMDP.mem_regularBasis_inl]; rfl⟩
  let j₀ : {j : erratum2VMDP.VarIdx // j ∉ erratum2VMDP.regularBasis erratum2Sel} :=
    ⟨.inl (1, ⟨1, 1⟩), by rw [VMDP.mem_regularBasis_inl]; decide⟩
  have hcol : ∀ r : erratum2VMDP.RowIdx,
      erratum2VMDP.constraintMatrix r j₀.1 = erratum2VMDP.constraintMatrix r i₀.1 := fun r ↦ by
    dsimp only [j₀, i₀]
    rw [VMDP.constraintMatrix_apply_inl, VMDP.constraintMatrix_apply_inl]
    simp only [VMDP.transProbReal_def]
  have heval := reducedCostVec_eq_sub_of_col_eq erratum2VMDP.rewardMatrix hB p i₀ j₀ hcol
  have hval_i₀ : (erratum2VMDP.rewardMatrixᵀ *ᵥ p) i₀.1 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, i₀]
    rw [VMDP.rewardMatrix_apply_inl, VMDP.rewardMatrix_apply_inl]
    change (0 : ℝ) * p 0 + (0 : ℝ) * p 1 = 0
    ring
  have hval_j₀ : (erratum2VMDP.rewardMatrixᵀ *ᵥ p) j₀.1 = p 0 + p 1 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, j₀]
    rw [VMDP.rewardMatrix_apply_inl, VMDP.rewardMatrix_apply_inl]
    change (1 : ℝ) * p 0 + (1 : ℝ) * p 1 = p 0 + p 1
    ring
  have hge := hrc j₀
  rw [heval, hval_i₀, hval_j₀] at hge
  linarith [hp 0, hp 1]

/-- **Erratum 2 verification of repair**: at the same degenerate regular BFS of `erratum2VMDP`,
the repaired degenerate weight-recovery LP (allowing `lamB` on `Q`) IS feasible for every
`ε > 0`. -/
theorem erratum2_repairedDegenerateWeightLP_feasible {ε : ℝ} (hε : 0 < ε) :
    ∃ lamB lamN p, erratum2VMDP.repairedDegenerateWeightLPFeasible
      (erratum2VMDP.isBasicFeasibleFor_regularBasis erratum2Sel) ε lamB lamN p :=
  (erratum2VMDP.isEfficientLP_iff_exists_repairedDegenerateWeightLPFeasible
    (erratum2VMDP.isBasicFeasibleFor_regularBasis erratum2Sel) hε).mp
    erratum2_policy_efficient_and_degenerate.2.1

/-! ### 3. Counterexamples for Section 3 (`L636–637`, `L646–647`) and Section 6 (`L1389–1390`) -/

/-- **Erratum 3 counterexample (`pjo-sample_1_.tex:1389-1390`)**: concrete vMDP (`T = 3`, `S = 3`,
`k_s = 3`) where every transition goes deterministically to state `0` and initial distribution is
uniform `1 / 3`. Policy `π = detPolicy (fun _ _ ↦ 0)` has `r = 2` unreachable decision-epoch pairs
`(1, 1)` and `(1, 2)` (both with `k_s = 3 > 1`). The printed formula `(k_{s₁} - 1) ⋯ (k_{s_r} - 1)`
predicts `(3 - 1)(3 - 1) = 4`, whereas there are `9` total equivalent deterministic policies and
`8` distinct ones (`π' ≠ π`). -/
noncomputable abbrev equivCountCeVMDP : VMDP where
  numDecisionEpochs := 2
  numDecisionEpochs_pos := by omega
  numStates := 3
  numStates_pos := by omega
  numActions := fun _ ↦ 3
  numActions_pos := fun _ ↦ by omega
  exists_two_le_numActions := ⟨0, by omega⟩
  numObjectives := 2
  reward := fun _ _ _ _ ↦ 0
  termReward := fun _ _ ↦ 0
  transProb := fun _ _ _ ↦ PMF.pure 0
  initDist := fun _ ↦ 1 / 3
  initDist_pos := fun _ ↦ by norm_num
  sum_initDist := by norm_num

/-- Deterministic zero selector on `equivCountCeVMDP`. -/
noncomputable def equivCountCeSel : equivCountCeVMDP.DetSelector := fun _ _ ↦ 0

private lemma equivCountCe_stateDistGiven_one (π : equivCountCeVMDP.Policy) (s₀ : Fin 3) :
    equivCountCeVMDP.stateDistGiven π s₀ 1 = PMF.pure 0 := by
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  rw [h1, VMDP.stateDistGiven_succ]
  change (equivCountCeVMDP.stateDistGiven π s₀ 0).bind
    (fun s ↦ (π 0 s).bind fun _ ↦ PMF.pure 0) = PMF.pure 0
  simp only [PMF.bind_const]

/-- Exact unreachable decision-epoch pairs and count witness refuting
`(k_{s₁} - 1) ⋯ (k_{s_r} - 1)` (`L1389–1390`) on `equivCountCeVMDP`. -/
theorem erratum3_equiv_count_counterexample :
    let π := equivCountCeVMDP.detPolicy equivCountCeSel
    (equivCountCeVMDP.unreachPairs π).card = 2 ∧
    (∀ p ∈ equivCountCeVMDP.unreachPairs π, 1 < equivCountCeVMDP.numActions p.2) ∧
    (∏ p ∈ equivCountCeVMDP.unreachPairs π, (equivCountCeVMDP.numActions p.2 - 1)) = 4 ∧
    {π' : equivCountCeVMDP.Policy |
      equivCountCeVMDP.IsDeterministic π' ∧ equivCountCeVMDP.PolicyEquiv π π'}.ncard = 9 ∧
    {π' : equivCountCeVMDP.Policy |
      equivCountCeVMDP.IsDeterministic π' ∧ equivCountCeVMDP.PolicyEquiv π π' ∧ π' ≠ π}.ncard =
      8 := by
  classical
  dsimp only
  let π := equivCountCeVMDP.detPolicy equivCountCeSel
  have hreach_iff : ∀ t : Fin 2, ∀ s : Fin 3,
      equivCountCeVMDP.IsReachable π t.castSucc s ↔ (t = 0 ∨ s = 0) := by
    intro t s
    fin_cases t
    · have h0 : ((0 : Fin 2).castSucc : Fin 3) = 0 := rfl
      simpa [h0] using equivCountCeVMDP.isReachable_zero π s
    · rw [VMDP.isReachable_iff]
      have h1 : ((fun i ↦ i) (⟨1, by decide⟩ : Fin 2)).castSucc = (1 : Fin 3) := rfl
      constructor
      · rintro ⟨j, hj⟩
        rw [h1, equivCountCe_stateDistGiven_one] at hj
        right
        by_contra hs0
        simp [hs0] at hj
      · rintro (h | rfl)
        · cases h
        · refine ⟨0, ?_⟩
          rw [h1, equivCountCe_stateDistGiven_one]
          simp
  have hunreach_eq : equivCountCeVMDP.unreachPairs π = {(1, 1), (1, 2)} := by
    ext ⟨t, s⟩
    rw [VMDP.mem_unreachPairs_iff, hreach_iff]
    fin_cases t <;> fin_cases s <;> decide
  rw [hunreach_eq,
    equivCountCeVMDP.card_equiv_detPolicies (equivCountCeVMDP.isDeterministic_detPolicy _),
    equivCountCeVMDP.card_other_equiv_detPolicies (equivCountCeVMDP.isDeterministic_detPolicy _),
    hunreach_eq]
  refine ⟨by decide, fun p hp ↦ ?_, by decide, by decide, by decide⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> decide

/-- **Erratum 4 counterexample (`pjo-sample_1_.tex:636-637`)**: concrete vMDP (`T = 3`, `S = 2`,
`k_s = 2`) where epoch-0 transition deterministically moves to state `a.val` and epoch-1 transition
is uniform. Not every policy has unreachable pairs (`uniformPolicy` reaches all pairs), yet at
epoch `1` neither state `0` nor state `1` is reachable by all policies. -/
noncomputable abbrev unreachSwapVMDP : VMDP where
  numDecisionEpochs := 2
  numDecisionEpochs_pos := by omega
  numStates := 2
  numStates_pos := by omega
  numActions := fun _ ↦ 2
  numActions_pos := fun _ ↦ by omega
  exists_two_le_numActions := ⟨0, by omega⟩
  numObjectives := 2
  reward := fun _ _ _ _ ↦ 0
  termReward := fun _ _ ↦ 0
  transProb := fun t _ a ↦
    if t = 0 then PMF.pure a else
      PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹) (by simp [ENNReal.mul_inv_cancel])
  initDist := fun _ ↦ 1 / 2
  initDist_pos := fun _ ↦ by norm_num
  sum_initDist := by simp

private lemma unreachSwap_stateDistGiven_one_det (a₀ : Fin 2) (s₀ : Fin 2) :
    unreachSwapVMDP.stateDistGiven (unreachSwapVMDP.detPolicy (fun _ _ ↦ a₀)) s₀ 1 =
      PMF.pure a₀ := by
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  rw [h1, VMDP.stateDistGiven_succ]
  have h0 : ((0 : Fin 2).castSucc : Fin 3) = 0 := rfl
  rw [h0, VMDP.stateDistGiven_zero, PMF.pure_bind]
  change ((unreachSwapVMDP.detPolicy (fun _ _ ↦ a₀)) 0 s₀).bind (fun a : Fin 2 ↦ PMF.pure a) =
    PMF.pure a₀
  simp [VMDP.detPolicy_apply]

private lemma unreachSwap_transProbReal_zero (s a j : Fin 2) :
    unreachSwapVMDP.transProbReal 0 s a j = if j = a then 1 else 0 := by
  rw [VMDP.transProbReal_def]
  have hp : unreachSwapVMDP.transProb 0 s a = PMF.pure a := rfl
  rw [hp, PMF.pure_apply]; split_ifs <;> simp

private lemma unreachSwap_transProbReal_one (s a j : Fin 2) :
    unreachSwapVMDP.transProbReal 1 s a j = 1 / 2 := by
  rw [VMDP.transProbReal_def]
  change (PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹)
    (by simp [ENNReal.mul_inv_cancel]) j).toReal = 1 / 2
  rw [PMF.ofFintype_apply]
  simp

/-- **Erratum 4 witness (`pjo-sample_1_.tex:636-637`)**: some policies have unreachable pairs and
some do not (`uniformPolicy` reaches every `(r, s)`), yet at epoch `1` no state is reachable by
every policy. -/
theorem erratum4_unreach_quantifier_counterexample :
    (∀ r s, unreachSwapVMDP.IsReachable unreachSwapVMDP.uniformPolicy r s) ∧
    (∃ π r s, ¬ unreachSwapVMDP.IsReachable π r s) ∧
    (¬ ∀ r : Fin 3, ∃ s : Fin 2, ∀ π : unreachSwapVMDP.Policy,
      unreachSwapVMDP.IsReachable π r s) := by
  have hnot_all : ¬ ∀ π : unreachSwapVMDP.Policy,
      ∃ r s, ¬ unreachSwapVMDP.IsReachable π r s := by
    rw [unreachSwapVMDP.forall_exists_unreachable_iff]
    push Not
    intro s t
    fin_cases t
    · refine ⟨0, s, ?_⟩
      change unreachSwapVMDP.transProbReal 0 0 s s ≠ 0
      rw [unreachSwap_transProbReal_zero]; simp
    · refine ⟨0, 0, ?_⟩
      change unreachSwapVMDP.transProbReal 1 0 0 s ≠ 0
      rw [unreachSwap_transProbReal_one]; norm_num
  have hunif : ∀ r s, unreachSwapVMDP.IsReachable unreachSwapVMDP.uniformPolicy r s := by
    push Not at hnot_all
    exact unreachSwapVMDP.isReachable_uniformPolicy_of_exists_forall_isReachable hnot_all
  have hpi0 : ¬ unreachSwapVMDP.IsReachable (unreachSwapVMDP.detPolicy (fun _ _ ↦ 0)) 1 1 := by
    rw [VMDP.isReachable_iff]
    rintro ⟨j, hj⟩
    have h1 : unreachSwapVMDP.stateDistGiven (unreachSwapVMDP.detPolicy (fun _ _ ↦ 0)) j 1 =
        PMF.pure 0 := unreachSwap_stateDistGiven_one_det 0 j
    change 0 < (unreachSwapVMDP.stateDistGiven
        (unreachSwapVMDP.detPolicy (fun _ _ ↦ 0)) j 1 1).toReal at hj
    rw [h1] at hj
    simp at hj
  have hpi1 : ¬ unreachSwapVMDP.IsReachable (unreachSwapVMDP.detPolicy (fun _ _ ↦ 1)) 1 0 := by
    rw [VMDP.isReachable_iff]
    rintro ⟨j, hj⟩
    have h1 : unreachSwapVMDP.stateDistGiven (unreachSwapVMDP.detPolicy (fun _ _ ↦ 1)) j 1 =
        PMF.pure 1 := unreachSwap_stateDistGiven_one_det 1 j
    change 0 < (unreachSwapVMDP.stateDistGiven
        (unreachSwapVMDP.detPolicy (fun _ _ ↦ 1)) j 1 0).toReal at hj
    rw [h1] at hj
    simp at hj
  refine ⟨hunif, ⟨unreachSwapVMDP.detPolicy (fun _ _ ↦ 0), 1, 1, hpi0⟩, fun hall ↦ ?_⟩
  obtain ⟨s, hs⟩ := hall 1
  fin_cases s
  · exact hpi1 (hs _)
  · exact hpi0 (hs _)

/-- **Erratum 5 counterexample (`pjo-sample_1_.tex:646-647`)**: concrete vMDP (`T = 2`, `S = 2`,
`k_s = 2`) where `k_s > 1` for every state `s` and every transition goes deterministically to state
`0`. Every policy is regular (`Π = Π_r`, vacuously since all states are reachable at `t = 0`), yet
`¬ IsRegularVMDP` because state `1` is unreachable at terminal epoch `T = 2`. -/
noncomputable abbrev termUnreachVMDP : VMDP where
  numDecisionEpochs := 1
  numDecisionEpochs_pos := by omega
  numStates := 2
  numStates_pos := by omega
  numActions := fun _ ↦ 2
  numActions_pos := fun _ ↦ by omega
  exists_two_le_numActions := ⟨0, by omega⟩
  numObjectives := 2
  reward := fun _ _ _ _ ↦ 0
  termReward := fun _ _ ↦ 0
  transProb := fun _ _ _ ↦ PMF.pure 0
  initDist := fun _ ↦ 1 / 2
  initDist_pos := fun _ ↦ by norm_num
  sum_initDist := by simp

/-- **Erratum 5 witness (`pjo-sample_1_.tex:646-647`)**: `∀ s, 1 < k_s` and `∀ π, IsRegularPolicy π`
hold, yet `¬ termUnreachVMDP.IsRegularVMDP`. -/
theorem erratum5_regular_converse_counterexample :
    (∀ s : Fin 2, 1 < termUnreachVMDP.numActions s) ∧
    (∀ π : termUnreachVMDP.Policy, termUnreachVMDP.IsRegularPolicy π) ∧
    ¬ termUnreachVMDP.IsRegularVMDP := by
  refine ⟨fun _ ↦ by dsimp [termUnreachVMDP]; omega, ?_, fun hreg ↦ ?_⟩
  · intro π
    rw [VMDP.isRegularPolicy_iff]
    intro t s hnot
    have ht0 : t = 0 := Subsingleton.elim t 0
    have h0 : (t.castSucc : Fin 2) = 0 := by subst ht0; rfl
    exact absurd (h0 ▸ termUnreachVMDP.isReachable_zero π s) hnot
  · rw [VMDP.isRegularVMDP_def] at hreg
    have h1r := hreg (termUnreachVMDP.detPolicy (fun _ _ ↦ 0)) 1 1
    rw [VMDP.isReachable_iff] at h1r
    obtain ⟨j, hj⟩ := h1r
    have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    have h0 : termUnreachVMDP.stateDistGiven (termUnreachVMDP.detPolicy (fun _ _ ↦ 0)) j 1 =
        PMF.pure 0 := by
      rw [h1, VMDP.stateDistGiven_succ]
      have hz : ((0 : Fin 1).castSucc : Fin 2) = 0 := rfl
      rw [hz, VMDP.stateDistGiven_zero, PMF.pure_bind]
      change ((termUnreachVMDP.detPolicy (fun _ _ ↦ 0)) 0 j).bind (fun _ ↦ PMF.pure 0) = PMF.pure 0
      exact PMF.bind_const _ _
    change 0 < (termUnreachVMDP.stateDistGiven
        (termUnreachVMDP.detPolicy (fun _ _ ↦ 0)) j 1 1).toReal at hj
    rw [h0] at hj
    simp at hj

end ErrataCounterexamples

/-! ### 4. Section 9 Stationary-Variant Balance Projection and Scope Witness -/

section StationaryVariant

namespace VMDP

variable (M : VMDP)

/-- Time-aggregated state-action frequency vector `y(s, a) = ∑ t, x_t(s, a)` and terminal
marginal `y_T(s) = x_T(s)` for a stationary finite-horizon vMDP (`L1903-1908`). -/
def aggregateStationaryFreq (x : M.VarIdx → ℝ) :
    ((s : Fin M.numStates) × Fin (M.numActions s)) ⊕ Fin M.numStates → ℝ
  | .inl ⟨s, a⟩ => ∑ t : Fin M.numDecisionEpochs, x (.inl (t, ⟨s, a⟩))
  | .inr s => x (.inr s)

/-- Definitional equality for `VMDP.aggregateStationaryFreq` at non-terminal pairs. -/
@[simp]
theorem aggregateStationaryFreq_inl (x : M.VarIdx → ℝ) (s : Fin M.numStates)
    (a : Fin (M.numActions s)) :
    M.aggregateStationaryFreq x (.inl ⟨s, a⟩) =
      ∑ t : Fin M.numDecisionEpochs, x (.inl (t, ⟨s, a⟩)) := by rfl

/-- Definitional equality for `VMDP.aggregateStationaryFreq` at terminal states. -/
@[simp]
theorem aggregateStationaryFreq_inr (x : M.VarIdx → ℝ) (s : Fin M.numStates) :
    M.aggregateStationaryFreq x (.inr s) = x (.inr s) := by rfl

/-- Stationary objective identity: when `M.reward` does not depend on `t`, `C *ᵥ x` depends on `x`
only through its time-aggregated vector `aggregateStationaryFreq x`. -/
theorem rewardMatrix_mulVec_of_stationary
    (R : (s : Fin M.numStates) → Fin (M.numActions s) → Fin M.numObjectives → ℝ)
    (hR : ∀ t s a i, M.reward t s a i = R s a i) (x : M.VarIdx → ℝ) (i : Fin M.numObjectives) :
    (M.rewardMatrix *ᵥ x) i =
      (∑ p : (s : Fin M.numStates) × Fin (M.numActions s),
        M.aggregateStationaryFreq x (.inl p) * R p.1 p.2 i) +
      (∑ s : Fin M.numStates, M.aggregateStationaryFreq x (.inr s) * M.termReward s i) := by
  rw [M.rewardMatrix_mulVec]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, aggregateStationaryFreq]
  simp_rw [hR]
  congr 1
  rw [Fintype.sum_sigma]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Time-aggregated flow conservation (`L1903-1908`): summing (a)–(c) over `t` for any
`x ∈ stateActionFreqSet` when transitions `M.transProbReal` are stationary yields the Puterman-style
balance `(∑ a, y(j, a)) + y_T(j) - ∑ s a, P(j | s, a) * y(s, a) = α(j)` and total action-mass
normalization `∑ s a, y(s, a) = T - 1`. -/
theorem aggregateStationaryFreq_flow_and_sum
    (P : (s : Fin M.numStates) → Fin (M.numActions s) → Fin M.numStates → ℝ)
    (hP : ∀ t s a j, M.transProbReal t s a j = P s a j)
    {x : M.VarIdx → ℝ} (hx : x ∈ M.stateActionFreqSet) :
    (∀ j : Fin M.numStates,
      (∑ a : Fin (M.numActions j), M.aggregateStationaryFreq x (.inl ⟨j, a⟩)) +
          M.aggregateStationaryFreq x (.inr j) -
        ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
          P s a j * M.aggregateStationaryFreq x (.inl ⟨s, a⟩) = M.initDist j) ∧
    (∑ p : (s : Fin M.numStates) × Fin (M.numActions s),
      M.aggregateStationaryFreq x (.inl p)) = (M.numDecisionEpochs : ℝ) := by
  obtain ⟨_, ha0, hflow, hterm⟩ := M.mem_stateActionFreqSet_iff.mp hx
  let stepSum : Fin M.numDecisionEpochs → Fin M.numStates → ℝ := fun t j ↦
    ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s), P s a j * x (.inl (t, ⟨s, a⟩))
  have hsum_step : ∀ (t : Fin M.numDecisionEpochs) (j : Fin M.numStates),
      ∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
        M.transProbReal t s a j * x (.inl (t, ⟨s, a⟩)) = stepSum t j := fun t j ↦
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [hP]
  have hlast_eq : ∀ j : Fin M.numStates,
      x (.inr j) = stepSum ⟨M.numDecisionEpochs - 1,
        Nat.sub_lt M.numDecisionEpochs_pos one_pos⟩ j := fun j ↦ by
    rw [hterm j, hsum_step]
  have hnext_eq : ∀ (k : ℕ) (hk : k + 1 < M.numDecisionEpochs) (j : Fin M.numStates),
      (∑ a : Fin (M.numActions j), x (.inl (⟨k + 1, hk⟩, ⟨j, a⟩))) =
        stepSum ⟨k, Nat.lt_of_succ_lt hk⟩ j := fun k hk j ↦ by
    rw [hflow ⟨k, Nat.lt_of_succ_lt hk⟩ hk j, hsum_step]
  have htel : ∀ j : Fin M.numStates,
      (∑ t : Fin M.numDecisionEpochs, ∑ a : Fin (M.numActions j), x (.inl (t, ⟨j, a⟩))) +
          x (.inr j) =
        M.initDist j + ∑ t : Fin M.numDecisionEpochs, stepSum t j := fun j ↦ by
    let actN : ℕ → ℝ := fun k ↦
      if hk : k < M.numDecisionEpochs then
        ∑ a : Fin (M.numActions j), x (.inl (⟨k, hk⟩, ⟨j, a⟩))
      else 0
    let stepN : ℕ → ℝ := fun k ↦
      if hk : k < M.numDecisionEpochs then stepSum ⟨k, hk⟩ j else 0
    have hactN_eq : ∀ {k : ℕ} (hk : k < M.numDecisionEpochs),
        actN k = ∑ a : Fin (M.numActions j), x (.inl (⟨k, hk⟩, ⟨j, a⟩)) := fun hk ↦ by
      dsimp only [actN]; split_ifs; rfl
    have hstepN_eq : ∀ {k : ℕ} (hk : k < M.numDecisionEpochs),
        stepN k = stepSum ⟨k, hk⟩ j := fun hk ↦ by
      dsimp only [stepN]; split_ifs; rfl
    have hind : ∀ k : ℕ, k + 1 ≤ M.numDecisionEpochs →
        ∑ t ∈ Finset.range (k + 1), actN t = M.initDist j + ∑ t ∈ Finset.range k, stepN t := by
      intro k
      induction k with
      | zero =>
        intro hk
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
          Finset.sum_empty, add_zero]
        rw [hactN_eq hk]
        exact ha0 j
      | succ k ih =>
        intro hk
        rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk), Finset.sum_range_succ]
        rw [hactN_eq hk, hstepN_eq (Nat.lt_of_succ_lt hk), hnext_eq k hk j]; ring
    have hfull := hind (M.numDecisionEpochs - 1) (by have := M.numDecisionEpochs_pos; omega)
    have hsucc : M.numDecisionEpochs - 1 + 1 = M.numDecisionEpochs := by
      have := M.numDecisionEpochs_pos; omega
    rw [hsucc] at hfull
    have hact_sum :
        (∑ t : Fin M.numDecisionEpochs, ∑ a : Fin (M.numActions j), x (.inl (t, ⟨j, a⟩))) =
          ∑ t ∈ Finset.range M.numDecisionEpochs, actN t := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hactN_eq t.isLt]
    have hstep_sum :
        (∑ t : Fin M.numDecisionEpochs, stepSum t j) =
          ∑ t ∈ Finset.range M.numDecisionEpochs, stepN t := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hstepN_eq t.isLt]
    have hstep_split :
        (∑ t ∈ Finset.range M.numDecisionEpochs, stepN t) =
          (∑ t ∈ Finset.range (M.numDecisionEpochs - 1), stepN t) +
            stepSum ⟨M.numDecisionEpochs - 1, Nat.sub_lt M.numDecisionEpochs_pos one_pos⟩ j := by
      conv_lhs => rw [← hsucc, Finset.sum_range_succ]
      rw [hstepN_eq (Nat.sub_lt M.numDecisionEpochs_pos one_pos)]
    rw [hact_sum, hfull, hlast_eq j, hstep_sum, hstep_split]; ring
  refine ⟨fun j ↦ ?_, ?_⟩
  · simp only [aggregateStationaryFreq_inl, aggregateStationaryFreq_inr]
    have hsum_step_eq : (∑ s : Fin M.numStates, ∑ a : Fin (M.numActions s),
        P s a j * ∑ t : Fin M.numDecisionEpochs, x (.inl (t, ⟨s, a⟩))) =
        ∑ t : Fin M.numDecisionEpochs, stepSum t j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]
    rw [Finset.sum_comm, hsum_step_eq]
    linarith [htel j]
  · simp only [aggregateStationaryFreq]
    rw [Finset.sum_comm]
    simp_rw [Fintype.sum_sigma, M.sum_stateActionFreq_eq_one hx]
    simp

end VMDP

/-- **Section 9 stationary finite-horizon non-equivalence (`L1903-1908`)**: concrete
stationary vMDP (`T = 3`, `S = 2`, `k_s = 2`, `k = 2`) where both `reward` and `transProb` are
independent of the decision epoch `t` (`R(s, a) = (3, 3)` if `s = 0, a = 0` else `0`;
`R_T(s) = (10, 10)` if `s = 1` else `0`; `p(j | s, a) = δ_{ja}`). Every stationary policy is
strictly dominated by the non-stationary policy selecting action `0` at `t = 0` and action `1` at
`t = 1`. Moreover, the `S = 2` (`N`) time-aggregated flow-balance equations together with total
action-mass normalization admit nonnegative solutions not realized by any finite-horizon policy. -/
noncomputable abbrev stationaryNonstatVMDP : VMDP where
  numDecisionEpochs := 2
  numDecisionEpochs_pos := by omega
  numStates := 2
  numStates_pos := by omega
  numActions := fun _ ↦ 2
  numActions_pos := fun _ ↦ by omega
  exists_two_le_numActions := ⟨0, by omega⟩
  numObjectives := 2
  reward := fun _ s a _ ↦ if s = 0 ∧ a = 0 then 3 else 0
  termReward := fun s _ ↦ if s = 1 then 10 else 0
  transProb := fun _ _ a ↦ PMF.pure a
  initDist := fun _ ↦ 1 / 2
  initDist_pos := fun _ ↦ by norm_num
  sum_initDist := by simp

private lemma stationaryNonstat_policyValue_eq (π : stationaryNonstatVMDP.Policy) (i : Fin 2) :
    stationaryNonstatVMDP.policyValue π i =
      (3 / 2 : ℝ) * stationaryNonstatVMDP.actionProb π 0 0 0 +
        (3 / 2 : ℝ) *
          ((stationaryNonstatVMDP.stateDistGiven π 0 1 0).toReal *
              stationaryNonstatVMDP.actionProb π 1 0 0 +
            (stationaryNonstatVMDP.stateDistGiven π 1 1 0).toReal *
              stationaryNonstatVMDP.actionProb π 1 0 0) +
        5 *
          ((stationaryNonstatVMDP.stateDistGiven π 0 (Fin.last 2) 1).toReal +
            (stationaryNonstatVMDP.stateDistGiven π 1 (Fin.last 2) 1).toReal) := by
  rw [VMDP.policyValue_def, Fin.sum_univ_two]
  simp only [Pi.smul_apply, smul_eq_mul,
    VMDP.expectedRewardFrom_eq_sum_state_action, Fin.sum_univ_two, Pi.add_apply]
  have h0 : ((0 : Fin 2).castSucc : Fin 3) = 0 := rfl
  have h1 : ((1 : Fin 2).castSucc : Fin 3) = 1 := rfl
  simp_rw [h0, h1, VMDP.stateDistGiven_zero]
  simp only [PMF.pure_apply, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, and_true, and_false,
    ENNReal.toReal_one, ENNReal.toReal_zero, one_mul, zero_mul, mul_zero, add_zero, zero_add]
  ring

private lemma stationaryNonstat_policyValue_le_23_div_2 (π : stationaryNonstatVMDP.Policy)
    (i : Fin 2) : stationaryNonstatVMDP.policyValue π i ≤ 23 / 2 := by
  rw [stationaryNonstat_policyValue_eq]
  have hstep : ∀ s₀ : Fin 2,
      (stationaryNonstatVMDP.stateDistGiven π s₀ 1 0).toReal *
          stationaryNonstatVMDP.actionProb π 1 0 0 * 3 +
        (stationaryNonstatVMDP.stateDistGiven π s₀ (Fin.last 2) 1).toReal * 10 ≤ 10 := by
    intro s₀
    have h2 : (Fin.last 2 : Fin 3) = (1 : Fin 2).succ := rfl
    have h1 : ((1 : Fin 2).castSucc : Fin 3) = 1 := rfl
    have hdist2 : (stationaryNonstatVMDP.stateDistGiven π s₀ (Fin.last 2) 1).toReal =
        (stationaryNonstatVMDP.stateDistGiven π s₀ 1 0).toReal *
          stationaryNonstatVMDP.actionProb π 1 0 1 +
        (stationaryNonstatVMDP.stateDistGiven π s₀ 1 1).toReal *
          stationaryNonstatVMDP.actionProb π 1 1 1 := by
      rw [h2, VMDP.stateDistGiven_succ_toReal, h1, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]
      have hp0 : stationaryNonstatVMDP.transProbReal 1 0 0 1 = 0 := by
        simp [VMDP.transProbReal_def]
      have hp1 : stationaryNonstatVMDP.transProbReal 1 0 1 1 = 1 := by
        simp [VMDP.transProbReal_def]
      have hp2 : stationaryNonstatVMDP.transProbReal 1 1 0 1 = 0 := by
        simp [VMDP.transProbReal_def]
      have hp3 : stationaryNonstatVMDP.transProbReal 1 1 1 1 = 1 := by
        simp [VMDP.transProbReal_def]
      rw [hp0, hp1, hp2, hp3]; ring
    have ha1 : stationaryNonstatVMDP.actionProb π 1 0 0 +
        stationaryNonstatVMDP.actionProb π 1 0 1 = 1 := by
      simpa [Fin.sum_univ_two] using stationaryNonstatVMDP.sum_actionProb π 1 0
    have ha2 : stationaryNonstatVMDP.actionProb π 1 1 1 ≤ 1 := by
      have := stationaryNonstatVMDP.sum_actionProb π 1 1
      rw [Fin.sum_univ_two] at this
      linarith [stationaryNonstatVMDP.actionProb_nonneg π 1 1 0]
    have hd1 : (stationaryNonstatVMDP.stateDistGiven π s₀ 1 0).toReal +
        (stationaryNonstatVMDP.stateDistGiven π s₀ 1 1).toReal = 1 := by
      have hsum := PMF.sum_toReal_eq_one (stationaryNonstatVMDP.stateDistGiven π s₀ 1)
      rwa [Fin.sum_univ_two] at hsum
    have hnn0 : 0 ≤ (stationaryNonstatVMDP.stateDistGiven π s₀ 1 0).toReal := ENNReal.toReal_nonneg
    have hnn1 : 0 ≤ (stationaryNonstatVMDP.stateDistGiven π s₀ 1 1).toReal := ENNReal.toReal_nonneg
    have hna0 : 0 ≤ stationaryNonstatVMDP.actionProb π 1 0 0 :=
      stationaryNonstatVMDP.actionProb_nonneg π 1 0 0
    have hna1 : 0 ≤ stationaryNonstatVMDP.actionProb π 1 0 1 :=
      stationaryNonstatVMDP.actionProb_nonneg π 1 0 1
    rw [hdist2]
    nlinarith
  have hap0 : stationaryNonstatVMDP.actionProb π 0 0 0 ≤ 1 := by
    have := stationaryNonstatVMDP.sum_actionProb π 0 0
    rw [Fin.sum_univ_two] at this
    linarith [stationaryNonstatVMDP.actionProb_nonneg π 0 0 1]
  linarith [hstep 0, hstep 1]

/-- On `stationaryNonstatVMDP` (whose rewards and transitions are stationary in `t`), every
stationary deterministic policy is strictly dominated by a non-stationary policy, and the `S = 2`
(`N`) time-aggregated flow-balance equations together with total action-mass normalization
`∑_{s, a} y(s, a) = T - 1 = 2` (which also implies `∑_s y_T(s) = 1`) admit a nonnegative solution
not arising from any finite-horizon policy. -/
theorem stationaryNonstatVMDP_nonstationary_opt_and_unrealizable :
    (∀ t s a i, stationaryNonstatVMDP.reward t s a i = if s = 0 ∧ a = 0 then 3 else 0) ∧
    (∀ t s a, stationaryNonstatVMDP.transProb t s a = PMF.pure a) ∧
    (∀ sel : stationaryNonstatVMDP.DetSelector, (∀ s, sel 0 s = sel 1 s) →
      ¬ stationaryNonstatVMDP.IsEfficientPolicy (stationaryNonstatVMDP.detPolicy sel)) ∧
    stationaryNonstatVMDP.IsEfficientPolicy
      (stationaryNonstatVMDP.detPolicy fun t _ ↦ if t = 0 then 0 else 1) ∧
    ∃ (y : (s : Fin 2) → Fin 2 → ℝ) (yT : Fin 2 → ℝ),
      (∀ s a, 0 ≤ y s a) ∧ (∀ s, 0 ≤ yT s) ∧
      (∀ j : Fin 2,
        (∑ a : Fin 2, y j a) + yT j -
          ∑ s : Fin 2, ∑ a : Fin 2, stationaryNonstatVMDP.transProbReal 0 s a j * y s a =
            stationaryNonstatVMDP.initDist j) ∧
      (∑ s : Fin 2, ∑ a : Fin 2, y s a) = 2 ∧
      ¬ ∃ x ∈ stationaryNonstatVMDP.stateActionFreqSet,
        (∀ s a, stationaryNonstatVMDP.aggregateStationaryFreq x (.inl ⟨s, a⟩) = y s a) ∧
        (∀ s, stationaryNonstatVMDP.aggregateStationaryFreq x (.inr s) = yT s) := by
  let selOpt : stationaryNonstatVMDP.DetSelector := fun t _ ↦ if t = 0 then 0 else 1
  have hsd1 : ∀ s₀ : Fin 2,
      stationaryNonstatVMDP.stateDistGiven (stationaryNonstatVMDP.detPolicy selOpt) s₀ 1 =
        PMF.pure 0 := fun s₀ ↦ by
    have hs : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    rw [hs, VMDP.stateDistGiven_succ]
    change (stationaryNonstatVMDP.stateDistGiven (stationaryNonstatVMDP.detPolicy selOpt) s₀ 0).bind
      (fun s ↦ ((stationaryNonstatVMDP.detPolicy selOpt) 0 s).bind
        fun a : Fin 2 ↦ PMF.pure a) = PMF.pure 0
    simp [VMDP.detPolicy_apply, selOpt]
  have hsd2 : ∀ s₀ : Fin 2,
      stationaryNonstatVMDP.stateDistGiven (stationaryNonstatVMDP.detPolicy selOpt) s₀ 2 =
        PMF.pure 1 := fun s₀ ↦ by
    have hs : (2 : Fin 3) = (1 : Fin 2).succ := rfl
    have h1 : ((1 : Fin 2).castSucc : Fin 3) = 1 := rfl
    rw [hs, VMDP.stateDistGiven_succ, h1, hsd1]
    change (PMF.pure (0 : Fin 2)).bind
      (fun s ↦ ((stationaryNonstatVMDP.detPolicy selOpt) 1 s).bind
        fun a : Fin 2 ↦ PMF.pure a) = PMF.pure 1
    simp [VMDP.detPolicy_apply, selOpt]
  have hval_opt : stationaryNonstatVMDP.policyValue (stationaryNonstatVMDP.detPolicy selOpt) =
      fun _ ↦ 23 / 2 := by
    ext i
    rw [stationaryNonstat_policyValue_eq, hsd1 0, hsd1 1]
    have hlast : (Fin.last 2 : Fin 3) = 2 := rfl
    rw [hlast, hsd2 0, hsd2 1]
    simp only [PMF.pure_apply, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, ENNReal.toReal_one,
      VMDP.actionProb_detPolicy, selOpt, show (1 : Fin 2) ≠ 0 by decide]
    norm_num
  have hstat_lt : ∀ sel : stationaryNonstatVMDP.DetSelector, (∀ s, sel 0 s = sel 1 s) →
      stationaryNonstatVMDP.policyValue (stationaryNonstatVMDP.detPolicy sel) 0 < 23 / 2 := by
    intro sel hstat
    have hval_eval : ∀ (s₀ : Fin 2),
        stationaryNonstatVMDP.stateDistGiven (stationaryNonstatVMDP.detPolicy sel) s₀ 1 =
          PMF.pure (sel 0 s₀) := fun s₀ ↦ by
      have hs : (1 : Fin 3) = (0 : Fin 2).succ := rfl
      rw [hs, VMDP.stateDistGiven_succ]
      change (stationaryNonstatVMDP.stateDistGiven (stationaryNonstatVMDP.detPolicy sel) s₀ 0).bind
        (fun s ↦ ((stationaryNonstatVMDP.detPolicy sel) 0 s).bind
          fun a : Fin 2 ↦ PMF.pure a) = PMF.pure (sel 0 s₀)
      simp [VMDP.detPolicy_apply]
    have hval_eval2 : ∀ (s₀ : Fin 2),
        stationaryNonstatVMDP.stateDistGiven (stationaryNonstatVMDP.detPolicy sel) s₀ (Fin.last 2) =
          PMF.pure (sel 1 (sel 0 s₀)) := fun s₀ ↦ by
      have hs : (Fin.last 2 : Fin 3) = (1 : Fin 2).succ := rfl
      have h1 : ((1 : Fin 2).castSucc : Fin 3) = 1 := rfl
      rw [hs, VMDP.stateDistGiven_succ, h1, hval_eval s₀]
      change (PMF.pure (sel 0 s₀)).bind
        (fun s ↦ ((stationaryNonstatVMDP.detPolicy sel) 1 s).bind
          fun a : Fin 2 ↦ PMF.pure a) = PMF.pure (sel 1 (sel 0 s₀))
      simp [VMDP.detPolicy_apply]
    rw [stationaryNonstat_policyValue_eq, hval_eval 0, hval_eval 1, hval_eval2 0, hval_eval2 1]
    have hsel1 : ∀ s : Fin 2, sel 1 s = if s = 0 then sel 0 0 else sel 0 1 := fun s ↦ by
      rw [← hstat s]; fin_cases s <;> rfl
    rw [hsel1 (sel 0 0), hsel1 (sel 0 1)]
    have hs10 : sel 1 0 = sel 0 0 := (hstat 0).symm
    rcases Fin.exists_fin_two.mp ⟨sel 0 0, rfl⟩ with h00 | h00 <;>
      rcases Fin.exists_fin_two.mp ⟨sel 0 1, rfl⟩ with h01 | h01 <;>
      · simp [VMDP.actionProb_detPolicy, PMF.pure_apply, h00, h01, hs10]
        norm_num
  refine ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun sel hstat heff ↦ ?_, ?_, ?_⟩
  · rw [VMDP.isEfficientPolicy_iff] at heff
    have hle : stationaryNonstatVMDP.policyValue (stationaryNonstatVMDP.detPolicy sel) ≤
        stationaryNonstatVMDP.policyValue (stationaryNonstatVMDP.detPolicy selOpt) := fun i ↦ by
      rw [hval_opt]; exact stationaryNonstat_policyValue_le_23_div_2 _ i
    have heq := congrFun (heff _ hle) 0
    linarith [hstat_lt sel hstat, congrFun hval_opt 0]
  · rw [VMDP.isEfficientPolicy_iff]
    intro π' hle
    ext i
    have h1 := hle i
    have h2 := stationaryNonstat_policyValue_le_23_div_2 π' i
    rw [hval_opt] at h1 ⊢
    exact le_antisymm h2 h1
  · let y : Fin 2 → Fin 2 → ℝ := fun s a ↦
      match s, a with
      | ⟨0, _⟩, ⟨0, _⟩ => 3 / 2
      | ⟨0, _⟩, ⟨1, _⟩ => 1 / 2
      | ⟨1, _⟩, _ => 0
    let yT : Fin 2 → ℝ := fun s ↦ if s = 0 then 0 else 1
    refine ⟨y, yT, ?_, ?_, fun j ↦ ?_, ?_, ?_⟩
    · intro s a
      fin_cases s <;> fin_cases a <;> norm_num [y]
    · intro s
      fin_cases s <;> norm_num [yT]
    · have hp : ∀ s a, stationaryNonstatVMDP.transProbReal 0 s a j = if j = a then 1 else 0 :=
        fun s a ↦ by
          rw [VMDP.transProbReal_def]
          change (PMF.pure a j).toReal = _
          rw [PMF.pure_apply]; split_ifs <;> simp
      fin_cases j
      · simp only [Fin.sum_univ_two, y, yT, hp]
        norm_num [stationaryNonstatVMDP]
      · simp only [Fin.sum_univ_two, y, yT, hp]
        norm_num [stationaryNonstatVMDP]
    · simp only [Fin.sum_univ_two, y]; norm_num
    · rintro ⟨x, hx, hy, _⟩
      obtain ⟨hnn, ha0, _, _⟩ := stationaryNonstatVMDP.mem_stateActionFreqSet_iff.mp hx
      have h10 : x (.inl (0, ⟨1, 0⟩)) + x (.inl (0, ⟨1, 1⟩)) = 1 / 2 := by
        simpa [Fin.sum_univ_two] using ha0 1
      have hy1 : x (.inl (0, ⟨1, 0⟩)) + x (.inl (1, ⟨1, 0⟩)) = 0 := by
        have h := hy 1 0
        rw [VMDP.aggregateStationaryFreq_inl, Fin.sum_univ_two] at h
        exact h
      have hy2 : x (.inl (0, ⟨1, 1⟩)) + x (.inl (1, ⟨1, 1⟩)) = 0 := by
        have h := hy 1 1
        rw [VMDP.aggregateStationaryFreq_inl, Fin.sum_univ_two] at h
        exact h
      linarith [hnn (.inl (0, ⟨1, 0⟩)), hnn (.inl (1, ⟨1, 0⟩)),
        hnn (.inl (0, ⟨1, 1⟩)), hnn (.inl (1, ⟨1, 1⟩))]

end StationaryVariant

end Papers.arxiv_2502_13697
